//! Remembers what each action does, so that most states are looked up and not worked out.
//!
//! An action reads a few places of a state (`pc[p]`, `lock`) and changes a few. Two states that hold the
//! same in the places it read have the same steps, whatever else is in them. `Next` is split into its
//! actions, one for each value of a `\E p \in Procs`, and the first time an action meets the values it
//! reads, it is worked out while the evaluator notes each place it asks for. The places and values make a
//! path in a tree that ends in what the action changes; the next state goes down the same path by looking
//! up one value after the other. Which place comes next follows from the values before it, so the path
//! holds just what mattered: a guard that fails ends it at once.
//!
//! An action that is `\E m \in msgs : A` for a variable `msgs` reads all of it, and so is known only where all of it was
//! met before. If too few are, `A` is remembered for each `m` instead, which reads only what `A` asks of the rest.
//!
//! The parts of an invariant are remembered the same way. A step is found as the new rows of the next state
//! ([`crate::states`]): its values are put together only where they are asked for.

use crate::eval::Worker;
use crate::kinds::Kinds;
use crate::lexer::small;
use crate::program::{Act, ActId, FairUse, Lib, NodeId, Op, Program, Root, Temporal};
use crate::states::{Key, Lately, Path, States};
use crate::table::Pairs;
use crate::table::hash;
use crate::value::{Data, FALSE, Out, TRUE, UNSET, Val, Values};
use crate::vars::{Vars, bit};
use std::collections::HashMap;
use std::collections::HashSet;
use std::sync::Arc;
use std::sync::mpsc::{Receiver, Sender, channel};

/// Stands in a next state for a variable that stays as it is, or that has [`Change`]s.
pub(crate) const SAME: Val = Val(u32::MAX - 5);
pub(crate) const CHANGED: Val = Val(u32::MAX - 7);
/// What is read at a place that isn't there: a function without the argument.
pub(crate) const ABSENT: Val = Val(u32::MAX - 9);

/// Which part of a variable's value is asked for.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Part {
    Whole,
    /// `f[x]`
    At(Val),
    /// `f[x][y]`
    In(Val, Val),
    /// `x \in s`
    Has(Val),
    Len,
    Domain,
    /// Whether the next value is the same.
    Unchanged,
    /// Whether it is this value, as `x' = e` asks: most steps give another, and which one makes no difference.
    Is(Val),
}

/// A part of a variable, or of its next value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Place {
    pub(crate) var: u32,
    pub(crate) next: bool,
    pub(crate) part: Part,
}

impl Place {
    /// Whether it is all of the value that the variable `var` has now.
    fn is_all_of(&self, var: u32) -> bool {
        *self == Self { var, next: false, part: Part::Whole }
    }
}

/// What an action does to a variable.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum How {
    Becomes(Val),
    /// `[f EXCEPT ![x] = y]`
    At(Val, Val),
    /// `s \cup {x}`
    Add(Val),
    /// `s \ {x}`
    Drop(Val),
    /// `Append(s, x)`
    Push(Val),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Change {
    pub(crate) var: u32,
    pub(crate) how: How,
}

/// What a worker notes while it works out something to remember.
#[derive(Default)]
pub(crate) struct Notes {
    pub(crate) on: bool,
    /// Whether next values are read too, or are what is being worked out.
    pub(crate) next: bool,
    /// The number of the piece that is worked out.
    pub(crate) work: u64,
    /// The places that were read, each once: what is remembered is found again by them, in this order.
    reads: Vec<(Place, Val)>,
    /// The same places, once there are more than are quick to look through.
    places: HashSet<Place>,
    pub(crate) changes: Vec<Change>,
    /// Every value or change that a variable was given, on ways that end in no step too, if that is wanted.
    pub(crate) given: Option<Vec<Change>>,
}

impl Notes {
    pub(crate) fn read(&mut self, var: u32, next: bool, part: Part, v: Val) {
        let place = Place { var, next, part };
        let new = if self.reads.len() < 64 {
            !self.reads.iter().any(|r| r.0 == place)
        } else {
            if self.places.is_empty() {
                self.places.extend(self.reads.iter().map(|r| r.0));
            }
            self.places.insert(place)
        };
        if new {
            self.reads.push((place, v));
        }
    }

    pub(crate) fn forget_reads(&mut self) {
        self.reads.clear();
        self.places.clear();
    }
}

/// Something to remember: an action or a condition, with the values of the slots it is for.
struct Piece {
    slots: Vec<(u32, Val)>,
    /// The parts of an action, all of them to do; or one node.
    what: What,
    /// For an action: the innermost [`Act::Named`] that it was split out of, if any.
    named: ActId,
    /// The variables it can read, now and next.
    vars: Vars,
    nexts: Vars,
    /// The variables that an action gives values.
    sets: Vars,
    /// The [`bit`]s of variables. A condition of a step holds if none of these changes; one of a state, if it held before. If it is all ones,
    /// a step that changes nothing is asked about too: working it out may be an error.
    when: u128,
    /// Whether it may say something else for the same state.
    unsteady: bool,
    root: u32,
    asked: u32,
    missed: u32,
    /// Worked out each time: it differs from time to time, or too few of its answers were known.
    plain: bool,
    /// How many more times it is worked out before its answers are looked up again, if it is plain because
    /// too few were known: the first questions of a thread are no measure of the later ones.
    rest: u32,
    /// How often that happened.
    rests: u32,
    /// For `<<A>>_v` as it is asked of steps: the variables of `v`, in its order. The piece is `A`, and the
    /// whole holds only of a step that changes one of them.
    moves: Vec<(u32, NodeId)>,
    /// The number of the first literal with these variables in `moves`.
    same_moves: u32,
    /// The number of a literal, whose answers the other threads are told too.
    literal: Option<u32>,
    /// For an action that is `\E x \in v : A` for a variable `v`: how it is remembered for each `x`.
    by: Option<By>,
    /// Whether it is: only once too few of its answers for whole values of `v` were known.
    by_element: bool,
    /// A bit for each [`Tag`] whose action this is a part of.
    tags: u64,
    /// For one with tags: every value or change that it gave a variable.
    given: HashSet<Change>,
}

/// An action for one element of a variable's value.
struct By {
    var: u32,
    /// The slots that the element is in: the one of `x`, and the one of the filter if `x` is of one.
    slots: Vec<u32>,
    acts: Vec<ActId>,
    root: u32,
    living: Option<Box<Living>>,
}

/// The elements for which an action may do something. For most it does nothing, which only a few places say:
/// for the same set with the same values there, those are passed over without a look at each.
struct Living {
    /// What was read for the elements that it did nothing for, at most [`WIDE`] less one.
    spots: Vec<u32>,
    /// The number of a list, by the set and the values at the spots.
    found: Tuples,
    /// Ranges of `elems`.
    lists: Vec<(u32, u32)>,
    /// Elements, each with its node. An element may be there although the action does nothing for it.
    elems: Vec<(Val, u32)>,
    asked: u32,
    missed: u32,
    /// How many elements were passed over.
    saved: u64,
    /// How many more times it isn't asked, if it took longer than it saved, and how often that happened.
    rest: u32,
    rests: u32,
}

impl Living {
    fn new() -> Self {
        let (spots, found) = (Vec::new(), Tuples::new(1));
        Self { spots, found, lists: Vec::new(), elems: Vec::new(), asked: 0, missed: 0, saved: 0, rest: 0, rests: 0 }
    }

    /// Forgets the lists, and which places say what is in them if these are to be numbered anew.
    fn forget(&mut self, spots: bool) {
        if spots {
            self.spots.clear();
        }
        self.found = Tuples::new(self.spots.len() + 1);
        self.lists.clear();
        self.elems.clear();
    }

    /// Whether to ask it. A look-up takes about as long as looking at two elements, and one that finds nothing and
    /// adds a list as long as many.
    fn asks(&mut self) -> bool {
        if self.rest > 0 {
            self.rest -= 1;
            return false;
        }
        if self.asked >= limit::piece() {
            if self.saved < u64::from(self.asked) * 2 + u64::from(self.missed) * 8 {
                self.forget(false);
                self.rest = limit::rest() << self.rests.min(8);
                self.rests += 1;
            }
            (self.asked, self.missed, self.saved) = (0, 0, 0);
        }
        self.rest == 0
    }

    /// Whether all of `spots` are among those that are asked, after adding them if there is room.
    fn knows(&mut self, spots: &[(u32, Val)]) -> bool {
        let had = self.spots.len();
        for &(spot, _) in spots {
            if !self.spots.contains(&spot) {
                if self.spots.len() + 1 == WIDE {
                    self.spots.truncate(had);
                    return false;
                }
                self.spots.push(spot);
            }
        }
        true
    }
}

impl Piece {
    /// Sets how long a piece stays plain that has just become it for the answers that weren't known.
    fn sit_out(&mut self) {
        if self.plain {
            self.rest = limit::rest() << self.rests.min(8);
            self.rests += 1;
        }
    }

    /// Notes that a plain piece was worked out once more. After enough of those it is looked up again.
    fn rested(&mut self) {
        if self.rest > 0 {
            self.rest -= 1;
            self.plain = self.rest > 0;
        }
    }
}

#[derive(Clone)]
enum What {
    Act(Vec<ActId>),
    Test(NodeId),
    /// A condition that is `\A x \in v : P` for a variable `v`: remembered for each `x`. The whole, the
    /// variable, the slot of `x` and `P`.
    Each(NodeId, u32, u32, NodeId),
    /// A condition that is `v \subseteq S` for a variable `v` and a set `S` that is the same in every state:
    /// remembered for each element of `v`. The whole, the variable and `S`.
    Member(NodeId, u32, NodeId),
}

/// A fairness condition whose steps are found from the state as `Next`'s are, and then looked for among the steps that there are,
/// in place of asking its action of each of those.
#[derive(Clone, Copy)]
struct Own {
    /// The number of `<<A>>_v` in [`Memory::actions`].
    action: u32,
    /// The literals that ask whether it can be taken, and whether a step is one of it.
    enabled: Option<u32>,
    taken: u32,
}

/// A fairness condition whose action is a part of `Next`, so that the search itself can say which steps are of it. It finds all steps
/// of each state, and an error of evaluation ends it: what is left to know is that no comparison with a step of another action can
/// fail, which [`Kinds::fit`] says once the states are known.
pub(crate) struct Tag {
    /// The node that asks `<<A>>_v` of a step.
    pub(crate) taken: NodeId,
    /// The number of `A` in [`Program::uses`], and its arguments.
    of: u32,
    args: Vec<Val>,
    /// What must hold of the state too.
    guard: Option<Root>,
}

/// The most of those: each has a bit.
const TAGS: usize = 64;

/// The fairness conditions that may be such, in the same order each time.
pub(crate) fn tags(p: &Program, w: &mut Worker) -> Vec<Tag> {
    let mut all: Vec<_> = p.fair_uses.iter().collect();
    all.sort_unstable_by_key(|u| u.0);
    let tag = |(&taken, used): (&NodeId, &FairUse)| {
        own(p, &(Root { id: taken, frame: 0 }, true))?;
        // Another state is then a change of `v`.
        let (_, moves) = angle(p, taken)?;
        if !(0..small(p.vars.len())).all(|v| moves.iter().any(|m| m.0 == v)) {
            return None;
        }
        let mut value = |root: &Root| is_constant(p, root.id).then(|| p.constant_value(w, root.frame, &[], root.id).ok()).flatten();
        let args = used.args.iter().map(&mut value).collect::<Option<Vec<_>>>()?;
        Some(Tag { taken, of: used.of, args, guard: used.guard })
    };
    all.into_iter().filter_map(tag).take(TAGS).collect()
}

/// The pieces that an action is split into.
#[derive(Default)]
struct Split {
    /// Each with the innermost [`Act::Named`] that it is out of, or [`ActId::MAX`].
    pieces: Vec<(Slots, Vec<ActId>, ActId)>,
    /// Each [`Act::Named`] that is some of these and nothing else, with the values around it, and the first and the end of them.
    named: Vec<(ActId, Slots, usize, usize)>,
}

/// What is left to ask of each step from a state about a literal.
struct Left {
    literal: u32,
    /// How far its tree goes by what it reads of the state alone.
    from: u32,
    /// What it says, if that is as far as it goes.
    says: Option<bool>,
    /// The first of these that is about a change of the same variables.
    moves: u32,
    /// For that one: whether the step changes one.
    moved: bool,
}

/// An answer that one thread worked out: what was read for a literal, and whether that holds.
struct Answer {
    literal: u32,
    reads: Vec<(Place, Val)>,
    holds: bool,
}

/// How threads that ask the same literals, each of its own states, tell each other what they work out: one that is told takes a
/// small part of the time. The values that they have are the same.
pub(crate) struct Talk {
    told: Receiver<Arc<Answer>>,
    others: Vec<Sender<Arc<Answer>>>,
    /// How many answers this one was told.
    heard: u64,
    /// How many places it looked up itself, and [`Memory::walked`] as that was counted last.
    walked: u64,
    before: u32,
}

/// The most answers that a thread is told whatever it looks up itself: the first states ask much that is new.
const TOLD: u64 = 1 << 16;
/// After these, how many places it looks up for each. Where more than that is new, little may be asked again elsewhere, and being
/// told all of it, by many threads, could take longer than it saves.
const LOOKS: u64 = 32;

impl Talk {
    /// One for each of so many threads.
    pub(crate) fn among(threads: usize) -> Vec<Self> {
        let (to, told): (Vec<_>, Vec<_>) = (0..threads).map(|_| channel()).unzip();
        let others = |i: usize| to.iter().enumerate().filter(|o| o.0 != i).map(|o| o.1.clone()).collect();
        told.into_iter().enumerate().map(|(i, told)| Self { told, others: others(i), heard: 0, walked: 0, before: 0 }).collect()
    }
}

/// No node has this number.
const NO_NODE: u32 = u32::MAX;

/// A place in a tree.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Twig {
    /// Not met yet.
    Bud,
    /// The number of the place to read next, and the first two values that were met there, each with the node after it, or
    /// [`NO_NODE`]. The nodes after other values are in [`Memory::edges`]. Most nodes have no others: one value, or whether something
    /// holds. And the nodes of a way are made one after the other: going down it again reads memory that lies together.
    Read(u32, [(Val, u32); 2]),
    /// The steps there are, as a range of [`Memory::steps`]. A condition that holds has none.
    Leaf(u32, u32),
}

/// The pieces that can read the same variables, and what was found for whole values of these. Many states
/// differ only in other variables: then this is one look-up for all the pieces.
struct Whole {
    of: Vars,
    vars: Vec<u32>,
    /// Their [`bit`]s.
    mask: u128,
    pieces: Vec<u32>,
    found: Tuples,
    asked: u32,
    missed: u32,
    /// How many places were read for the answers that weren't known.
    walked: u32,
    /// It takes longer than it saves.
    off: bool,
    /// How many more questions it stays off for, if it was tried and may be tried again: the first states of
    /// a search repeat less than the later ones. Only for conditions: for actions, trying again costs more
    /// than it gains (docs: 8 to 17% of the instructions on two specs).
    rest: u32,
    rests: u32,
}

/// Numbers by a few values each.
struct Tuples {
    keys: Vec<Val>,
    /// The number plus one, or 0 where there is none.
    vals: Vec<u32>,
    len: usize,
}

impl Tuples {
    fn new(width: usize) -> Self {
        Self { keys: vec![UNSET; width << 8], vals: vec![0; 1 << 8], len: 0 }
    }

    #[expect(clippy::cast_possible_truncation, reason = "any bits of a hash do")]
    fn place(&self, key: &[Val]) -> usize {
        hash(2, key.iter().map(|v| v.0)) as usize & (self.vals.len() - 1)
    }

    /// The number of a key, or where it goes.
    fn get(&self, key: &[Val]) -> Result<u32, usize> {
        let mut at = self.place(key);
        loop {
            match self.vals[at] {
                0 => return Err(at),
                n if self.keys[at * key.len()..(at + 1) * key.len()] == *key => return Ok(n - 1),
                _ => at = (at + 1) & (self.vals.len() - 1),
            }
        }
    }

    fn put(&mut self, key: &[Val], n: u32) {
        let width = key.len();
        if self.len * 2 >= self.vals.len() {
            let size = if self.len >= limit::most() >> 4 { 1 << 8 } else { self.vals.len() * 2 };
            let keys = std::mem::replace(&mut self.keys, vec![UNSET; width * size]);
            let vals = std::mem::replace(&mut self.vals, vec![0; size]);
            // When there is too much, it starts again with nothing.
            self.len = 0;
            if size > vals.len() {
                for (key, n) in keys.chunks_exact(width).zip(vals).filter(|e| e.1 != 0) {
                    self.fill(key, n - 1);
                }
            }
        }
        self.fill(key, n);
    }

    fn fill(&mut self, key: &[Val], n: u32) {
        if let Err(at) = self.get(key) {
            self.keys[at * key.len()..(at + 1) * key.len()].copy_from_slice(key);
            self.vals[at] = n + 1;
            self.len += 1;
        }
    }
}

/// The most variables whose whole values are looked up together.
const WIDE: usize = 8;

impl Whole {
    /// The steady pieces, by the variables they can read.
    fn all(pieces: &[Piece]) -> Vec<Self> {
        let mut all: Vec<Self> = Vec::new();
        for (i, piece) in pieces.iter().enumerate() {
            if let Some(w) = all.iter_mut().find(|w| w.of == piece.vars && !piece.unsteady) {
                w.pieces.push(small(i));
                continue;
            }
            let vars: Vec<u32> = piece.vars.iter().collect();
            let off = piece.unsteady || vars.is_empty() || vars.len() > WIDE;
            let found = Tuples::new(vars.len());
            all.push(Self {
                of: piece.vars.clone(),
                vars,
                mask: piece.vars.bits(),
                pieces: vec![small(i)],
                found,
                asked: 0,
                missed: 0,
                walked: 0,
                off,
                rest: 0,
                rests: 0,
            });
        }
        all
    }

    fn key(&self, w: &Worker) -> [Val; WIDE] {
        let mut key = [UNSET; WIDE];
        for (to, &v) in key.iter_mut().zip(&self.vars) {
            *to = w.state[v as usize];
        }
        key
    }

    /// Notes that the answer wasn't known, and took reading `walked` places. A look-up takes about as long as
    /// a few of those, and one that finds nothing and adds an answer as long as many.
    fn miss(&mut self, walked: u32) {
        self.missed += 1;
        self.walked += walked;
        if self.asked >= limit::piece() {
            let (asked, missed) = (u64::from(self.asked), u64::from(self.missed));
            self.off = (asked - missed) * u64::from(self.walked) / missed < asked * 3 + missed * 25;
            (self.asked, self.missed, self.walked) = (0, 0, 0);
            if self.off {
                self.rest = limit::rest() << self.rests.min(8);
                self.rests += 1;
            }
        }
    }

    /// Notes a question that one that is off wasn't asked. After enough of those it is on again.
    fn rested(&mut self) {
        if self.rest > 0 {
            self.rest -= 1;
            self.off = self.rest > 0;
        }
    }
}

/// The parts of the conditions of one kind.
#[derive(Default)]
struct Tests {
    pieces: Vec<Piece>,
    wholes: Vec<Whole>,
}

/// The pieces that read the same place first.
struct Group {
    /// Stands for a node in [`Memory::edges`] to its lists: no two groups ever have the same.
    key: u32,
    place: u32,
    pieces: Vec<u32>,
}

/// The actions of a [`Group`] that do something for one value of its place.
struct Live {
    /// Each with where it is in its tree.
    pieces: Vec<(u32, u32)>,
    /// A tree for all of them together, which reads a place that several ask for once.
    root: u32,
    asked: u32,
    missed: u32,
    /// Together they have too many ways: each goes down its own tree.
    apart: bool,
}

/// A step as it is remembered: what it does to which rows, as a range of [`Memory::rows`].
#[derive(Clone, Copy)]
struct Step {
    from: u32,
    to: u32,
    changed: u128,
    /// See [`Piece::tags`].
    tags: u64,
}

/// The state that steps are asked of, in the store.
pub(crate) struct Here<'a> {
    pub(crate) states: &'a States,
    pub(crate) lately: &'a mut Lately,
    pub(crate) near: &'a Path,
}

/// A step: the key of the state it leads to, the rows that are new with their places, and the variables that
/// may have changed.
pub(crate) struct Next<'a> {
    pub(crate) key: Key,
    pub(crate) rows: &'a [(u32, u32)],
    pub(crate) changed: u128,
    /// A bit for each [`Tag`] whose action it is a step of, but for those in [`Memory::lost`].
    pub(crate) tags: u64,
}

/// The values of some slots.
type Slots = Vec<(u32, Val)>;

type Take<'a> = dyn FnMut(&mut Worker, &Next) -> Out<()> + 'a;

/// A place, and where its value was the last time.
struct Spot {
    place: Place,
    outer: Slot,
    /// In the value there, for [`Part::In`].
    inner: Slot,
    /// The variable's value the last time.
    whole: Val,
    /// The state it was read in last, and what it was.
    stamp: u32,
    val: Val,
}

/// Where an argument was in a function's domain the last time.
struct Slot {
    dom: Val,
    at: u32,
}

impl Spot {
    /// What is at `f[x][y]`. On its own, as most places are read without it.
    #[inline(never)]
    fn within(&mut self, vals: &Values, f: Val, x: Val, y: Val) -> Val {
        match self.outer.at(vals, f, x) {
            ABSENT => ABSENT,
            f => self.inner.at(vals, f, y),
        }
    }
}

impl Slot {
    const NEW: Self = Self { dom: UNSET, at: 0 };

    /// What [`read`] has for `f[x]`.
    #[inline]
    fn at(&mut self, vals: &Values, f: Val, x: Val) -> Val {
        match vals.data(f) {
            // A function's domain is nearly always the one it had.
            Some(Data::Fun(d, v)) if *d == self.dom => v[self.at as usize],
            Some(Data::Seq(v)) if x.is_small() => v.get((x.0 as usize >> 1).wrapping_sub(1)).copied().unwrap_or(ABSENT),
            _ => self.find(vals, f, x),
        }
    }

    fn find(&mut self, vals: &Values, f: Val, x: Val) -> Val {
        if let Some(Data::Fun(d, v)) = vals.data(f)
            && let Some(names) = vals.as_set(*d)
        {
            if let Some(i) = vals.find(names, x) {
                (self.dom, self.at) = (*d, small(i));
                return v[i];
            }
            // `read` would have it be an error first, and write out the message.
            if vals.as_sym(x).is_none() {
                return ABSENT;
            }
        }
        read(vals, f, Part::At(x))
    }
}

/// What one thread remembers.
pub(crate) struct Memory {
    actions: Vec<Piece>,
    /// The parts of the invariants, constraints, action constraints and properties of steps.
    tests: [Tests; 4],
    /// What a temporal property asks of states and steps, one by one.
    literals: Vec<Piece>,
    /// The roots of their trees.
    roots: Vec<u32>,
    /// Those of them that are answered by [`Memory::take_own`], and how many of the actions are `Next`'s.
    own: Vec<Own>,
    of_next: usize,
    /// The tags of which not all steps were noted, or that no part of `Next` is found to be.
    lost: u64,
    /// What the tags ask of the state, each with its bit.
    guards: Vec<(u64, Piece)>,
    kinds: Option<Arc<Kinds>>,
    talk: Option<Talk>,
    /// Those of steps that are still to ask for each step of a state ([`Memory::ahead`]).
    left: Vec<Left>,
    wholes: Vec<Whole>,
    /// The steps for each answer of a [`Whole`].
    answers: Vec<(u32, u32)>,
    groups: Vec<Group>,
    /// The actions to try in every state.
    always: Vec<u32>,
    grouped: bool,
    /// How many groups there have been.
    keys: u32,
    spots: Vec<Spot>,
    spot_of: HashMap<Place, u32>,
    twigs: Vec<Twig>,
    /// The nodes after others, each by the number of the one before and the value.
    edges: Pairs,
    steps: Vec<Step>,
    /// What steps do to one row: which it is, and the number of the changes to it.
    rows: Vec<(u32, u32)>,
    changes: Vec<Box<[Change]>>,
    numbers: HashMap<Box<[Change]>, u32>,
    live: Vec<Live>,
    /// What changes made of a row, by the row and the number of the changes.
    made: Vec<(u32, u32, u32)>,
    /// The place of each variable in the rows.
    places: Vec<u32>,
    /// The way that was gone down last, noted by [`Memory::follow`] and [`Memory::work_out`].
    way: Vec<(u32, Val)>,
    stamp: u32,
    /// How many places were looked up.
    walked: u32,
    frame: u32,
    /// The rows that the step being taken makes anew.
    new_rows: Vec<(u32, u32)>,
}

/// The most pieces `Next` or the invariants are split into.
const PIECES: usize = 4096;
/// The most pieces of `Next` with which a choice that checks follow is split.
const WAYS: usize = 16;
/// One in how many answers for several actions together may be missing for that to be worth it.
const TOGETHER: u32 = 32;

/// How much is remembered, and how often it is asked before it is judged.
#[derive(Clone, Copy)]
struct Limits {
    /// The actions of a group are judged after this many looks.
    live: u32,
    /// An action, a condition or a [`Whole`] after this many.
    piece: u32,
    /// The most that is remembered, in nodes.
    most: usize,
    /// How many rows made by changes are kept.
    made: usize,
    /// How often a piece is worked out, or a [`Whole`] of conditions left out, before it is looked up again,
    /// the first time. Each time after that it is twice as long.
    rest: u32,
}

const LIMITS: Limits = Limits { live: 1 << 12, piece: 1 << 13, most: 1 << 23, made: 1 << 18, rest: 1 << 15 };

#[cfg(not(test))]
mod limit {
    pub(super) const fn live() -> u32 {
        super::LIMITS.live
    }
    pub(super) const fn piece() -> u32 {
        super::LIMITS.piece
    }
    pub(super) const fn most() -> usize {
        super::LIMITS.most
    }
    pub(super) const fn made() -> usize {
        super::LIMITS.made
    }
    pub(super) const fn rest() -> u32 {
        super::LIMITS.rest
    }
}

/// Tests lower the limits, so that what happens past them happens on small specs.
#[cfg(test)]
mod limit {
    use std::cell::Cell;
    thread_local!(pub(super) static NOW: Cell<super::Limits> = const { Cell::new(super::LIMITS) });
    // How often the memory was emptied.
    thread_local!(pub(super) static FORGOTTEN: Cell<u32> = const { Cell::new(0) });
    // How often an action was done for each element.
    thread_local!(pub(super) static BY_ELEMENT: Cell<u32> = const { Cell::new(0) });
    // How often some were passed over, as it was known to do nothing for them.
    thread_local!(pub(super) static PASSED_OVER: Cell<u32> = const { Cell::new(0) });
    pub(super) fn live() -> u32 {
        NOW.get().live
    }
    pub(super) fn piece() -> u32 {
        NOW.get().piece
    }
    pub(super) fn most() -> usize {
        NOW.get().most
    }
    pub(super) fn made() -> usize {
        NOW.get().made
    }
    pub(super) fn rest() -> u32 {
        NOW.get().rest
    }
}

impl Memory {
    pub(crate) fn new(p: &Program, w: &mut Worker, next: Option<Root>, places: &[u32]) -> Self {
        let conditions = [&p.invariants, &p.constraints, &p.action_constraints, &p.steps];
        w.state.fill(UNSET);
        let mut m = Self {
            actions: Vec::new(),
            tests: Default::default(),
            literals: Vec::new(),
            roots: Vec::new(),
            own: Vec::new(),
            of_next: 0,
            lost: 0,
            guards: Vec::new(),
            kinds: None,
            talk: None,
            left: Vec::new(),
            wholes: Vec::new(),
            answers: Vec::new(),
            groups: Vec::new(),
            always: Vec::new(),
            grouped: false,
            keys: 0,
            spots: Vec::new(),
            spot_of: HashMap::new(),
            twigs: ENDS.map(|(from, to)| Twig::Leaf(from, to)).to_vec(),
            edges: Pairs::new(),
            steps: Vec::new(),
            rows: Vec::new(),
            changes: Vec::new(),
            numbers: HashMap::new(),
            live: Vec::new(),
            made: vec![(0, u32::MAX, 0); limit::made()],
            places: places.to_vec(),
            way: Vec::new(),
            stamp: 0,
            walked: 0,
            new_rows: Vec::new(),
            frame: conditions.iter().flat_map(|c| c.iter()).map(|c| c.1.frame).chain(next.map(|r| r.frame)).max().unwrap_or(0),
        };
        let mut found = Split::default();
        if let Some(next) = next {
            m.split(p, w, (vec![next.id], ActId::MAX), &mut Vec::new(), true, &mut found);
            // Each way is looked up in every state, which many ways don't make up for.
            if found.pieces.len() > WAYS {
                found = Split::default();
                m.split(p, w, (vec![next.id], ActId::MAX), &mut Vec::new(), false, &mut found);
            }
        }
        m.actions = found.pieces.into_iter().map(|(slots, acts, named)| Piece { named, ..m.piece(p, slots, What::Act(acts)) }).collect();
        m.of_next = m.actions.len();
        if next.is_some() {
            m.tag(p, w, &found.named);
        }
        m.wholes = Whole::all(&m.actions);
        for (i, all) in conditions.into_iter().enumerate() {
            let mut tests: Vec<(Vec<(u32, Val)>, What)> = Vec::new();
            for (_, root) in all {
                m.split_test(p, w, root.id, &mut Vec::new(), &mut tests);
            }
            let of_step = i == Kind::Step as usize || i == Kind::ActionConstraint as usize;
            // `v \subseteq S` by element never works out `S` for an empty `v`. That `S` is no error is known only of
            // what is asked in the initial states, which conditions of steps are not.
            for (_, what) in tests.iter_mut().filter(|_| of_step) {
                if let What::Member(n, ..) = *what {
                    *what = What::Test(n);
                }
            }
            let mut pieces: Vec<Piece> = tests.into_iter().map(|(slots, what)| m.piece(p, slots, what)).collect();
            for t in pieces.iter_mut().filter(|t| of_step || t.unsteady) {
                let when = match t.what {
                    What::Test(n) if !t.unsteady => idle(p, n).unwrap_or(u128::MAX),
                    _ => u128::MAX,
                };
                // It is asked only if one of them changes, so what is left to ask is `A`. Where that doesn't hold, or is an error, the
                // whole is worked out as it is.
                if let What::Test(n) = t.what
                    && when != u128::MAX
                    && let Some(a) = boxed(p, n)
                {
                    *t = m.piece(p, std::mem::take(&mut t.slots), What::Test(a));
                }
                t.when = when;
            }
            m.tests[i] = Tests { wholes: Whole::all(&pieces), pieces };
        }
        m
    }

    fn piece(&mut self, p: &Program, slots: Vec<(u32, Val)>, what: What) -> Piece {
        let mut reach = Reach::new(p);
        match &what {
            What::Act(acts) => acts.iter().for_each(|&a| reach.act(a)),
            What::Test(n) | What::Each(n, ..) | What::Member(n, ..) => reach.node(*n),
        }
        let by = match &what {
            What::Act(acts) if !reach.unsteady => By::of(p, acts, self.bud()),
            _ => None,
        };
        self.twigs.push(Twig::Bud);
        let vars = reach.reads();
        Piece {
            slots,
            what,
            named: ActId::MAX,
            when: vars.bits(),
            vars,
            sets: reach.set,
            nexts: reach.nexts,
            unsteady: reach.unsteady,
            root: small(self.twigs.len() - 1),
            asked: 0,
            missed: 0,
            plain: reach.unsteady,
            rest: 0,
            rests: 0,
            moves: Vec::new(),
            same_moves: 0,
            literal: None,
            by,
            by_element: false,
            tags: 0,
            given: HashSet::new(),
        }
    }

    /// Gives the actions that the fairness conditions are of their tags.
    fn tag(&mut self, p: &Program, w: &mut Worker, named: &[(ActId, Slots, usize, usize)]) {
        for (i, tag) in tags(p, w).iter().enumerate() {
            let is_it = |&&(act, ref slots, ..): &&(ActId, Slots, usize, usize)| {
                let (Act::Named(_, args, _), Some(&of)) = (&p.acts[act as usize], p.uses.get(&act)) else { return false };
                let mut is = |(&(_, n), &v): (&(String, NodeId), &Val)| {
                    is_constant(p, n) && p.constant_value(w, self.frame, slots, n).is_ok_and(|value| value == v)
                };
                of == tag.of && args.len() == tag.args.len() && args.iter().zip(&tag.args).all(&mut is)
            };
            match named.iter().find(is_it) {
                Some(&(_, _, from, to)) => self.actions[from..to].iter_mut().for_each(|piece| piece.tags |= 1 << i),
                None => self.lost |= 1 << i,
            }
        }
    }

    /// Whether the steps of some fairness condition are noted.
    pub(crate) fn has_tags(&self) -> bool {
        self.actions.iter().any(|piece| piece.tags != 0)
    }

    /// Notes that the steps of a state weren't all found by what is remembered.
    pub(crate) fn lose_tags(&mut self) {
        self.lost = u64::MAX;
    }

    /// The tags whose steps this one can't say, where the values of each variable in all states are of these `kinds`.
    pub(crate) fn lost(&self, p: &Program, kinds: &Kinds) -> u64 {
        let odd = |piece: &&Piece| piece.tags != 0 && !kinds.fit(&p.values, piece.given.iter().copied());
        self.actions.iter().filter(odd).fold(self.lost, |lost, piece| lost | piece.tags)
    }

    /// Takes the tags whose steps are known, and their bits.
    pub(crate) fn set_tags(&mut self, p: &Program, tags: &[Tag], known: u64) {
        self.guards.clear();
        for (i, tag) in tags.iter().enumerate().filter(|t| known >> t.0 & 1 == 1) {
            if let Some(guard) = tag.guard {
                self.frame = self.frame.max(guard.frame);
                let piece = self.piece(p, Vec::new(), What::Test(guard.id));
                self.guards.push((1 << i, piece));
            }
        }
    }

    /// The tags whose condition on the state doesn't hold in the worker's, and those where it can't be worked out.
    pub(crate) fn guarded(&mut self, p: &Program, w: &mut Worker) -> (u64, u64) {
        if self.guards.is_empty() {
            return (0, 0);
        }
        self.another();
        let mut guards = std::mem::take(&mut self.guards);
        let (mut fails, mut unknown) = (0, 0);
        for (bit, piece) in &mut guards {
            match self.holds(p, w, piece, piece.root) {
                Ok(true) => {}
                Ok(false) => fails |= *bit,
                Err(_) => unknown |= *bit,
            }
        }
        self.guards = guards;
        (fails, unknown)
    }

    /// The values that the slots of a bound have, if they are the same in every state.
    fn choices(p: &Program, w: &mut Worker, frame: u32, slots: &[(u32, Val)], first: u32, sets: &[NodeId]) -> Option<Vec<Vec<(u32, Val)>>> {
        let mut all = vec![Vec::new()];
        for (i, &set) in sets.iter().enumerate() {
            let mut reach = Reach::new(p);
            reach.node(set);
            if !reach.constant() {
                return None;
            }
            let set = p.constant_set(w, frame, slots, set)?;
            if set.len() * all.len() > PIECES {
                return None;
            }
            let more = |c: &Vec<(u32, Val)>| {
                let c = c.clone();
                set.iter().map(move |&v| c.iter().copied().chain([(first + small(i), v)]).collect::<Vec<_>>()).collect::<Vec<_>>()
            };
            all = all.iter().flat_map(more).collect();
        }
        Some(all)
    }

    /// Splits the action that does all of `acts`, which are out of the [`Act::Named`] that is given with them, into its ways, as far as
    /// they are the same in every state. `checks` says whether to split a choice that checks follow.
    fn split(&self, p: &Program, w: &mut Worker, acts: (Vec<ActId>, ActId), slots: &mut Slots, checks: bool, out: &mut Split) {
        let (from, mut named) = (out.pieces.len(), Vec::new());
        self.split_on(p, w, acts, slots, checks, &mut named, out);
        let to = out.pieces.len();
        out.named.extend(named.into_iter().map(|act| (act, slots.clone(), from, to)));
    }

    /// The same, with the names of the action as a whole put in `named`.
    #[expect(clippy::too_many_arguments, reason = "only for `split`")]
    fn split_on(
        &self,
        p: &Program,
        w: &mut Worker,
        (mut acts, mut of): (Vec<ActId>, ActId),
        slots: &mut Slots,
        checks: bool,
        named: &mut Vec<ActId>,
        out: &mut Split,
    ) {
        // What only tests, before the part that branches, goes to each of its ways, and so does what follows.
        // An `IF`, or a part that more than tests follow, is split only if one of its ways goes through a variable's
        // elements: ways that aren't remembered better on their own only do what they share more often. No part is
        // split if what its ways share may not say the same each time: `TLCSet` may be done only once.
        let mut lets = Vec::new();
        while let Some(at) = acts.iter().position(|&a| !tests(p, a) && !matches!(p.acts[a as usize], Act::Same(_))) {
            // Not where more branches follow: there would be a piece for each way through all of them.
            let last = !acts[at + 1..].iter().any(|&a| branches(p, a));
            let end = at + 1 == acts.len() && acts[..at].iter().all(|&a| matches!(p.acts[a as usize], Act::Guard(_)));
            let way = |new: &[ActId]| [&acts[..at], new, &acts[at + 1..]].concat();
            // What a `LET` defines is worked out where it is first read, for all that follows.
            let same = || steady(p, &acts[..at]) && (lets.is_empty() || defines_steady(p, &acts, &lets));
            // What the ways share of the current state is worked out once now, and would be for each way: so not with a
            // test or a `LET` before the choice, nor with a check that reads no next value. Such a part inside a check
            // is still worked out for each.
            let of_step = |&a: &ActId| {
                let mut reach = Reach::new(p);
                reach.act(a);
                tests(p, a) && !reach.nexts.is_empty()
            };
            let checked = checks
                && lets.is_empty()
                && !matches!(p.acts[acts[at] as usize], Act::If(..))
                && !acts[..at].iter().any(|&a| tests(p, a))
                && acts[at + 1..].iter().all(of_step);
            let apart = last && (end || checked || goes_through(p, acts[at])) && same();
            match &p.acts[acts[at] as usize] {
                Act::Named(_, _, a) | Act::Inside(_, _, a) => {
                    if acts.len() == 1 {
                        named.push(acts[at]);
                    }
                    if matches!(p.acts[acts[at] as usize], Act::Named(..)) {
                        of = acts[at];
                    }
                    acts[at] = *a;
                }
                Act::Let(slot, a) => {
                    lets.push(*slot);
                    acts[at] = *a;
                }
                Act::All(all) => acts = way(all),
                // With no ways, what comes before would no longer be asked, and it may fail.
                Act::Any(any) if any.is_empty() && at > 0 => break,
                Act::Any(any) if apart && out.pieces.len() + any.len() <= PIECES => {
                    for &a in any {
                        self.split(p, w, (way(&[a]), of), slots, checks, out);
                    }
                    return;
                }
                &Act::If(_, a, b) if apart && goes_through(p, acts[at]) && out.pieces.len() + 2 <= PIECES => {
                    let Some(&[yes, no]) = p.tests.get(&acts[at]) else { break };
                    // The condition is asked in both ways.
                    if !steady(p, &[yes]) {
                        break;
                    }
                    self.split(p, w, (way(&[yes, a]), of), slots, checks, out);
                    self.split(p, w, (way(&[no, b]), of), slots, checks, out);
                    return;
                }
                Act::Exists(first, sets, body) if apart => {
                    let Some(all) = Self::choices(p, w, self.frame, slots, *first, sets) else { break };
                    if out.pieces.len() + all.len() > PIECES || (all.is_empty() && at > 0) {
                        break;
                    }
                    let n = slots.len();
                    for choice in all {
                        slots.extend(choice);
                        self.split(p, w, (way(&[*body]), of), slots, checks, out);
                        slots.truncate(n);
                    }
                    return;
                }
                _ => break,
            }
        }
        out.pieces.push((slots.clone(), acts, of));
    }

    /// Splits a condition into those that must all hold.
    fn split_test(&self, p: &Program, w: &mut Worker, n: NodeId, slots: &mut Vec<(u32, Val)>, out: &mut Vec<(Vec<(u32, Val)>, What)>) {
        let kids = p.kids(n);
        match p.nodes[n as usize].op {
            // A value that all its parts share, and that isn't the same each time, is worked out once for them all.
            Op::Let(s) if shares_unsteady(p, kids[0], s) => out.push((slots.clone(), What::Test(n))),
            Op::Memo(_) | Op::Let(_) => self.split_test(p, w, kids[0], slots, out),
            Op::And if out.len() + kids.len() <= PIECES => kids.iter().for_each(|&k| self.split_test(p, w, k, slots, out)),
            Op::Forall(first) => match (Self::choices(p, w, self.frame, slots, first, &kids[1..]), p.nodes[kids[1] as usize].op) {
                (Some(all), _) if out.len() + all.len() <= PIECES => {
                    let had = slots.len();
                    for choice in all {
                        slots.extend(choice);
                        self.split_test(p, w, kids[0], slots, out);
                        slots.truncate(had);
                    }
                }
                (None, Op::Var(v)) if kids.len() == 2 => out.push((slots.clone(), What::Each(n, v, first, kids[0]))),
                _ => out.push((slots.clone(), What::Test(n))),
            },
            Op::SubsetEq => {
                let mut reach = Reach::new(p);
                reach.node(kids[1]);
                match p.nodes[kids[0] as usize].op {
                    Op::Var(v) if reach.constant() => {
                        out.push((slots.clone(), What::Member(n, v, kids[1])));
                    }
                    _ => out.push((slots.clone(), What::Test(n))),
                }
            }
            _ => out.push((slots.clone(), What::Test(n))),
        }
    }

    /// The variables in an order that puts those that actions change together next to each other.
    pub(crate) fn order(&self, vars: usize) -> Vec<u32> {
        let together = |a: usize, b: usize| self.actions.iter().filter(|t| t.sets.has(small(a)) && t.sets.has(small(b))).count();
        let mut left: Vec<usize> = (0..vars).collect();
        let mut order: Vec<u32> = Vec::new();
        while !left.is_empty() {
            let row = &order[order.len() / 4 * 4..];
            let worth = |v: usize| (row.iter().map(|&u| together(u as usize, v)).sum::<usize>(), together(v, v), usize::MAX - v);
            let best = (0..left.len()).max_by_key(|&i| worth(left[i])).unwrap_or(0);
            order.push(small(left.remove(best)));
        }
        order
    }

    /// The variables of which a change may matter to the conditions of these kinds.
    pub(crate) fn matters(&self, kinds: &[Kind]) -> u128 {
        kinds.iter().flat_map(|&k| &self.tests[k as usize].pieces).fold(0, |all, t| all | t.when)
    }

    // Looking up.

    /// What is at a spot in the worker's state.
    #[expect(clippy::many_single_char_names, reason = "a function, its domain and its values")]
    fn value(&mut self, vals: &Values, w: &Worker, spot: u32) -> Val {
        let s = &mut self.spots[spot as usize];
        if s.stamp == self.stamp {
            return s.val;
        }
        let whole = if s.place.next { w.next[s.place.var as usize] } else { w.state[s.place.var as usize] };
        s.stamp = self.stamp;
        // From one state to the next, most variables stay the same.
        if whole == s.whole && s.place.part != Part::Unchanged {
            return s.val;
        }
        s.whole = whole;
        s.val = match s.place.part {
            Part::Whole => whole,
            // Most often it is this, so it is here too.
            Part::At(x) => match vals.data(whole) {
                Some(Data::Fun(d, v)) if *d == s.outer.dom => v[s.outer.at as usize],
                _ => s.outer.at(vals, whole, x),
            },
            Part::In(x, y) => s.within(vals, whole, x, y),
            Part::Unchanged => Val::bool(w.state[s.place.var as usize] == whole),
            // One that can't be compared is worked out, which says why.
            Part::Is(v) => vals.eq(whole, v).map_or(ABSENT, Val::bool),
            part => read(vals, whole, part),
        };
        s.val
    }

    /// Starts on another state: what was read is of the one before.
    fn another(&mut self) {
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.spots.iter_mut().for_each(|s| s.stamp = 0);
            self.stamp = 1;
        }
    }

    /// Goes down a tree from `node`: where it ends, or nothing if the way isn't known.
    fn walk(&mut self, vals: &Values, w: &Worker, mut node: u32) -> Option<(u32, u32)> {
        loop {
            match self.twigs[node as usize] {
                Twig::Bud => return None,
                Twig::Leaf(from, to) => return Some((from, to)),
                Twig::Read(spot, near) => {
                    self.walked = self.walked.wrapping_add(1);
                    let v = self.value(vals, w, spot);
                    node = after(&self.edges, node, near, v)?;
                }
            }
        }
    }

    /// The same, with the places and values in [`Memory::way`].
    fn follow(&mut self, vals: &Values, w: &Worker, mut node: u32) -> Option<(u32, u32)> {
        loop {
            match self.twigs[node as usize] {
                Twig::Bud => return None,
                Twig::Leaf(from, to) => return Some((from, to)),
                Twig::Read(spot, near) => {
                    let v = self.value(vals, w, spot);
                    self.way.push((spot, v));
                    node = after(&self.edges, node, near, v)?;
                }
            }
        }
    }

    /// Puts what was read in [`Memory::way`], after what is there.
    fn note_way(&mut self, reads: &[(Place, Val)]) {
        for &(place, v) in reads {
            let spot = *self.spot_of.entry(place).or_insert_with(|| {
                self.spots.push(Spot { place, outer: Slot::NEW, inner: Slot::NEW, whole: UNSET, stamp: 0, val: UNSET });
                small(self.spots.len() - 1)
            });
            self.way.push((spot, v));
        }
    }

    /// Adds the places and values of [`Memory::way`] from `from` on to the tree at `root`; whether they fit
    /// there. They always should: what is read next follows from what was read before. If not, nothing is
    /// kept, so the answer is still right, but it is worked out each time.
    fn learn(&mut self, from: usize, root: u32, leaf: (u32, u32)) -> bool {
        // Ways that say the same of a condition end in one node, which is then nearly always at hand.
        let end = ENDS.iter().zip(0..).find(|e| *e.0 == leaf).map(|e| e.1);
        let mut node = root;
        for i in from..self.way.len() {
            let (spot, v) = self.way[i];
            match self.twigs[node as usize] {
                Twig::Bud => self.twigs[node as usize] = Twig::Read(spot, [(UNSET, NO_NODE); 2]),
                Twig::Read(s, _) if s == spot => {}
                _ => {
                    debug_assert!(false, "after the same values, another place is read");
                    return false;
                }
            }
            if let Some(end) = end
                && i + 1 == self.way.len()
                && self.after(node, v).is_none()
            {
                self.link(node, v, end);
                return true;
            }
            node = self.child(node, v);
        }
        if self.twigs[node as usize] != Twig::Bud {
            debug_assert!(false, "after the same values, fewer places are read, or what is known was not found");
            return false;
        }
        self.twigs[node as usize] = Twig::Leaf(leaf.0, leaf.1);
        true
    }

    /// The node after `node` for the value `v`, if it was met there.
    fn after(&self, node: u32, v: Val) -> Option<u32> {
        match self.twigs[node as usize] {
            Twig::Read(_, near) => after(&self.edges, node, near, v),
            _ => self.edges.get((node, v.0)),
        }
    }

    /// The same, or a new one.
    fn child(&mut self, node: u32, v: Val) -> u32 {
        if let Some(n) = self.after(node, v) {
            return n;
        }
        let new = self.bud();
        self.link(node, v, new);
        new
    }

    /// Has the node `to` come after `node` for the value `v`, which wasn't met there.
    fn link(&mut self, node: u32, v: Val, to: u32) {
        if let Twig::Read(_, near) = &mut self.twigs[node as usize]
            && let Some(free) = near.iter_mut().find(|n| n.1 == NO_NODE)
        {
            *free = (v, to);
        } else {
            self.edges.put((node, v.0), to);
        }
    }

    fn bud(&mut self) -> u32 {
        self.twigs.push(Twig::Bud);
        small(self.twigs.len() - 1)
    }

    /// Forgets all, when there is too much of it.
    fn forget(&mut self) {
        #[cfg(test)]
        limit::FORGOTTEN.set(limit::FORGOTTEN.get() + 1);
        self.edges = Pairs::new();
        self.spots.clear();
        self.spot_of.clear();
        self.twigs.clear();
        self.twigs.extend(ENDS.map(|(from, to)| Twig::Leaf(from, to)));
        self.steps.clear();
        self.rows.clear();
        self.changes.clear();
        self.numbers.clear();
        self.live.clear();
        self.answers.clear();
        for whole in self.wholes.iter_mut().chain(self.tests.iter_mut().flat_map(|t| &mut t.wholes)) {
            whole.found = Tuples::new(whole.vars.len());
        }
        self.made.fill((0, u32::MAX, 0));
        let guards = self.guards.iter_mut().map(|g| &mut g.1);
        for piece in
            self.actions.iter_mut().chain(self.tests.iter_mut().flat_map(|t| &mut t.pieces)).chain(&mut self.literals).chain(guards)
        {
            self.twigs.push(Twig::Bud);
            piece.root = small(self.twigs.len() - 1);
            if let Some(by) = &mut piece.by {
                self.twigs.push(Twig::Bud);
                by.root = small(self.twigs.len() - 1);
                if let Some(living) = &mut by.living {
                    living.forget(true);
                }
            }
        }
        self.groups.clear();
        self.always.clear();
        self.grouped = false;
        self.roots.clear();
        self.roots.extend(self.literals.iter().map(|l| l.root));
    }

    /// Works out the action `i` for the worker's state and remembers it: where its steps are. What it read is
    /// put in [`Memory::way`], after what is there.
    fn work_out(&mut self, p: &Program, w: &mut Worker, i: u32) -> Out<(u32, u32)> {
        self.work_out_for(p, w, i, None)
    }

    /// The same, or for one element of the variable that the action goes through, whose tree is at a node.
    fn work_out_for(&mut self, p: &Program, w: &mut Worker, i: u32, one: Option<(Val, u32)>) -> Out<(u32, u32)> {
        let piece = &self.actions[i as usize];
        let (acts, mut slots) = match (&piece.what, &piece.by) {
            (_, Some(by)) if one.is_some() => (&by.acts, piece.slots.clone()),
            (What::Act(acts), _) => (acts, piece.slots.clone()),
            _ => return Ok((0, 0)),
        };
        if let (Some((x, _)), Some(by)) = (one, &piece.by) {
            slots.extend(by.slots.iter().map(|&s| (s, x)));
        }
        let first = small(self.steps.len());
        let vars = p.vars.len();
        let mut all: Vec<Change> = Vec::new();
        let is_own = i as usize >= self.of_next;
        let tags = piece.tags;
        w.notes.given = (is_own || tags != 0).then(Vec::new);
        w.named = piece.named;
        let done = p.note_steps(w, self.frame, &slots, acts, &mut |w| {
            // What is remembered of it is taken again without a note.
            w.took();
            all.clear();
            for var in 0..vars {
                let to = w.next[var];
                if to == CHANGED {
                    all.extend(w.notes.changes.iter().filter(|c| c.var as usize == var));
                } else if to != SAME {
                    all.push(Change { var: small(var), how: How::Becomes(to) });
                }
            }
            let row = |c: &Change| self.places[c.var as usize] / 4;
            all.sort_by_key(row);
            let from = small(self.rows.len());
            for changes in all.chunk_by(|a, b| row(a) == row(b)) {
                let n = self.numbers.get(changes).copied().unwrap_or_else(|| {
                    self.changes.push(changes.into());
                    let n = small(self.changes.len() - 1);
                    self.numbers.insert(changes.into(), n);
                    n
                });
                self.rows.push((row(&changes[0]), n));
            }
            let changed = all.iter().fold(0, |all, c| all | bit(c.var));
            self.steps.push(Step { from, to: small(self.rows.len()), changed, tags });
            Ok(false)
        });
        let given = w.notes.given.take().unwrap_or_default();
        done?;
        debug_assert!(w.notes.reads.iter().all(|r| piece.vars.has(r.0.var)), "reads what it was not known to");
        let root = one.map_or(piece.root, |o| o.1);
        let mut leaf = (first, small(self.steps.len()));
        if !is_own {
            self.actions[i as usize].given.extend(given);
        } else if !self.kinds.as_ref().is_some_and(|kinds| kinds.fit(&p.values, given)) {
            leaf = ODD;
        } else if leaf.0 == leaf.1 {
            leaf = FAILS;
        }
        let from = self.way.len();
        self.note_way(&w.notes.reads);
        if !self.learn(from, root, leaf) {
            self.actions[i as usize].plain = true;
        }
        Ok(leaf)
    }

    /// Puts together the actions that read the same place first.
    fn group(&mut self, p: &Program, w: &mut Worker) -> Out<()> {
        self.groups.clear();
        self.always.clear();
        let mut alone: Vec<u32> = self.wholes.iter().filter(|w| w.off).flat_map(|w| w.pieces.clone()).collect();
        alone.sort_unstable();
        for i in alone {
            let piece = &self.actions[i as usize];
            if piece.plain {
                self.always.push(i);
                continue;
            }
            if self.twigs[piece.root as usize] == Twig::Bud {
                self.work_out(p, w, i)?;
            }
            match self.twigs[self.actions[i as usize].root as usize] {
                // What goes through a variable's elements is looked up on its own: by element, if whole values of it
                // are seldom met again.
                Twig::Read(place, ..)
                    if self.actions[i as usize].by.as_ref().is_some_and(|by| self.spots[place as usize].place.is_all_of(by.var)) =>
                {
                    self.always.push(i);
                }
                Twig::Read(place, ..) => {
                    if let Some(g) = self.groups.iter_mut().find(|g| g.place == place) {
                        g.pieces.push(i);
                    } else {
                        self.keys += 1;
                        self.groups.push(Group { key: u32::MAX - self.keys, place, pieces: vec![i] });
                    }
                }
                // It never does anything.
                Twig::Leaf(from, to) if from == to => {}
                _ => self.always.push(i),
            }
        }
        self.grouped = true;
        Ok(())
    }

    /// The pieces of a group that do something when its place holds `v`: where in [`Memory::live`].
    fn alive(&mut self, p: &Program, w: &mut Worker, group: usize, v: Val) -> Out<usize> {
        let key = self.groups[group].key;
        if let Some(at) = self.edges.get((key, v.0)) {
            return Ok(at as usize);
        }
        let mut pieces = Vec::new();
        for k in 0..self.groups[group].pieces.len() {
            let i = self.groups[group].pieces[k];
            let root = self.actions[i as usize].root;
            if self.after(root, v).is_none() {
                self.work_out(p, w, i)?;
            }
            match self.after(root, v) {
                Some(node) if matches!(self.twigs[node as usize], Twig::Leaf(a, b) if a == b) => {}
                Some(node) => pieces.push((i, node)),
                None => pieces.push((i, root)),
            }
        }
        let root = self.bud();
        self.live.push(Live { apart: pieces.len() == 1, pieces, root, asked: 0, missed: 0 });
        self.edges.put((key, v.0), small(self.live.len() - 1));
        Ok(self.live.len() - 1)
    }

    /// Works out the steps of the actions that are at some nodes of their trees, one after the other. All that
    /// they read is in [`Memory::way`], each place once.
    fn together(&mut self, p: &Program, w: &mut Worker, count: usize, piece: &dyn Fn(&Self, usize) -> (u32, u32)) -> Out<(u32, u32)> {
        let mut leaves = Vec::new();
        self.way.clear();
        for k in 0..count {
            let (i, node) = piece(self, k);
            let had = self.way.len();
            leaves.push(if let Some(leaf) = self.follow(&p.values, w, node) {
                leaf
            } else {
                self.way.truncate(had);
                self.work_out(p, w, i)?
            });
        }
        let mut kept = 0;
        for i in 0..self.way.len() {
            if !self.way[..kept].iter().any(|r| r.0 == self.way[i].0) {
                self.way[kept] = self.way[i];
                kept += 1;
            }
        }
        self.way.truncate(kept);
        let first = small(self.steps.len());
        for (from, to) in leaves {
            self.steps.extend_from_within(from as usize..to as usize);
        }
        Ok((first, small(self.steps.len())))
    }

    /// Gives `found` each step from the worker's state, which is `here` in the store.
    pub(crate) fn steps(&mut self, p: &Program, w: &mut Worker, here: &mut Here, found: &mut Take) -> Out<()> {
        if self.twigs.len() + self.rows.len() + self.steps.len() > limit::most() {
            self.forget();
        }
        self.another();
        // Before the others are looked up: what those give up now is for the next state.
        if !self.grouped {
            self.group(p, w)?;
        }
        for g in 0..self.wholes.len() {
            if !self.wholes[g].off {
                let leaf = self.whole(p, w, g)?;
                self.take(p, w, here, leaf, found)?;
            }
        }
        for k in 0..self.always.len() {
            let i = self.always[k];
            self.go(p, w, here, i, self.actions[i as usize].root, found)?;
        }
        for g in 0..self.groups.len() {
            let v = self.value(&p.values, w, self.groups[g].place);
            let at = self.alive(p, w, g, v)?;
            let live = &mut self.live[at];
            if live.apart {
                for k in 0..live.pieces.len() {
                    let (i, node) = self.live[at].pieces[k];
                    self.go(p, w, here, i, node, found)?;
                }
                continue;
            }
            if live.pieces.is_empty() {
                continue;
            }
            live.asked += 1;
            if live.asked >= limit::live() {
                live.apart = live.missed > live.asked / TOGETHER;
                (live.asked, live.missed) = (0, 0);
            }
            let root = live.root;
            let leaf = if let Some(leaf) = self.walk(&p.values, w, root) {
                leaf
            } else {
                let place = self.groups[g].place;
                let leaf = self.together(p, w, self.live[at].pieces.len(), &|m, k| m.live[at].pieces[k])?;
                self.way.retain(|r| r.0 != place);
                let fits = self.learn(0, root, leaf);
                let live = &mut self.live[at];
                live.missed += 1;
                live.apart |= !fits;
                leaf
            };
            self.take(p, w, here, leaf, found)?;
        }
        Ok(())
    }

    /// The steps of the actions that can read just the variables of `g`: a range of [`Memory::steps`].
    fn whole(&mut self, p: &Program, w: &mut Worker, g: usize) -> Out<(u32, u32)> {
        let whole = &mut self.wholes[g];
        let key = whole.key(w);
        let key = &key[..whole.vars.len()];
        whole.asked += 1;
        if let Ok(n) = whole.found.get(key) {
            return Ok(self.answers[n as usize]);
        }
        let answer = self.together(p, w, self.wholes[g].pieces.len(), &|m, k| {
            let i = m.wholes[g].pieces[k];
            (i, m.actions[i as usize].root)
        })?;
        self.answers.push(answer);
        let walked = small(self.way.len());
        let whole = &mut self.wholes[g];
        whole.found.put(key, small(self.answers.len() - 1));
        whole.miss(walked);
        if whole.off {
            // Its pieces join the others from the next state on.
            self.grouped = false;
        }
        Ok(answer)
    }

    /// Does the action `i`, which is at `node` of its tree.
    fn go(&mut self, p: &Program, w: &mut Worker, here: &mut Here, i: u32, node: u32, found: &mut Take) -> Out<()> {
        let piece = &mut self.actions[i as usize];
        if piece.plain {
            piece.rested();
            // What it gives a variable isn't noted then.
            self.lost |= piece.tags;
            let What::Act(acts) = &piece.what else { return Ok(()) };
            w.named = piece.named;
            return p.piece_steps(w, self.frame, &piece.slots, acts, &mut |w| {
                w.took();
                here.give(w, found).map(|()| false)
            });
        }
        if piece.asked >= limit::piece() {
            let few = piece.missed > piece.asked / 3;
            // First by element, if it goes through some, then not at all.
            piece.plain = few && (piece.by_element || piece.by.is_none());
            piece.by_element = !piece.plain && (piece.by_element || few);
            piece.sit_out();
            (piece.asked, piece.missed) = (0, 0);
        }
        if piece.by_element {
            return self.go_by(p, w, here, i, found);
        }
        piece.asked += 1;
        let leaf = if let Some(leaf) = self.walk(&p.values, w, node) {
            leaf
        } else {
            self.actions[i as usize].missed += 1;
            self.way.clear();
            self.work_out(p, w, i)?
        };
        self.take(p, w, here, leaf, found)
    }

    /// Does the action `i` for each element of the variable that it goes through.
    fn go_by(&mut self, p: &Program, w: &mut Worker, here: &mut Here, i: u32, found: &mut Take) -> Out<()> {
        let piece = &mut self.actions[i as usize];
        let (What::Act(acts), Some(By { var, root, living, .. })) = (&piece.what, piece.by.as_mut()) else { return Ok(()) };
        // What is tested before it may still fail, or say that this isn't a set.
        let set = w.state[*var as usize];
        let all = p.values.elems(set).unwrap_or_default();
        if all.is_empty() {
            w.named = piece.named;
            return p.piece_steps(w, self.frame, &piece.slots, acts, &mut |w| {
                w.took();
                self.lost |= piece.tags;
                here.give(w, found).map(|()| false)
            });
        }
        #[cfg(test)]
        limit::BY_ELEMENT.set(limit::BY_ELEMENT.get() + 1);
        let root = *root;
        let mut living = living.take().unwrap_or_else(|| Box::new(Living::new()));
        let mut missed = 0;
        if !living.asks() {
            for &x in all {
                let node = self.child(root, x);
                missed += self.go_for(p, w, here, i, (x, node), found)?;
            }
        } else if let Ok(n) = living.found.get(&self.living_key(&p.values, w, set, &living.spots)[..=living.spots.len()]) {
            #[cfg(test)]
            limit::PASSED_OVER.set(limit::PASSED_OVER.get() + 1);
            let (from, to) = living.lists[n as usize];
            living.asked += 1;
            living.saved += all.len() as u64 - u64::from(to - from);
            for &one in &living.elems[from as usize..to as usize] {
                missed += self.go_for(p, w, here, i, one, found)?;
            }
        } else {
            let had = living.spots.len();
            let mut alive = Vec::new();
            for &x in all {
                let node = self.child(root, x);
                self.way.clear();
                let leaf = if let Some(leaf) = self.follow(&p.values, w, node) {
                    leaf
                } else {
                    missed += 1;
                    self.way.clear();
                    self.work_out_for(p, w, i, Some((x, node)))?
                };
                if leaf.0 != leaf.1 {
                    self.take(p, w, here, leaf, found)?;
                    alive.push((x, node));
                } else if !living.knows(&self.way) {
                    alive.push((x, node));
                }
            }
            if living.spots.len() > had || living.elems.len() + alive.len() + living.lists.len() > limit::most() >> 4 {
                living.forget(false);
            }
            let from = small(living.elems.len());
            living.elems.extend(alive);
            living.lists.push((from, small(living.elems.len())));
            let key = self.living_key(&p.values, w, set, &living.spots);
            living.found.put(&key[..=living.spots.len()], small(living.lists.len() - 1));
            living.asked += 1;
            living.missed += 1;
        }
        let piece = &mut self.actions[i as usize];
        piece.asked += small(all.len());
        piece.missed += missed;
        if let Some(by) = &mut piece.by {
            by.living = Some(living);
        }
        Ok(())
    }

    /// What says which elements an action may do something for: the set, and what is at the spots.
    fn living_key(&mut self, vals: &Values, w: &Worker, set: Val, spots: &[u32]) -> [Val; WIDE] {
        let mut key = [UNSET; WIDE];
        key[0] = set;
        for (to, &spot) in key[1..].iter_mut().zip(spots) {
            *to = self.value(vals, w, spot);
        }
        key
    }

    /// Does the action `i` for an element, which is at a node of its tree; 1 if what it does wasn't known.
    fn go_for(&mut self, p: &Program, w: &mut Worker, here: &mut Here, i: u32, one: (Val, u32), found: &mut Take) -> Out<u32> {
        let (leaf, missed) = if let Some(leaf) = self.walk(&p.values, w, one.1) {
            (leaf, 0)
        } else {
            self.way.clear();
            (self.work_out_for(p, w, i, Some(one))?, 1)
        };
        if leaf.0 != leaf.1 {
            self.take(p, w, here, leaf, found)?;
        }
        Ok(missed)
    }

    /// Gives `found` the steps in a range of [`Memory::steps`], from the worker's state.
    fn take(&mut self, p: &Program, w: &mut Worker, here: &mut Here, (from, to): (u32, u32), found: &mut Take) -> Out<()> {
        let mut rows = std::mem::take(&mut self.new_rows);
        let mut done = Ok(());
        for s in from..to {
            let step = self.steps[s as usize];
            rows.clear();
            for r in step.from..step.to {
                let (at, changes) = self.rows[r as usize];
                let old = here.near.rows[at as usize];
                match self.make(p, here, at, old, changes) {
                    Ok(new) if new != old => rows.push((at, new)),
                    Ok(_) => {}
                    Err(e) => done = Err(e),
                }
            }
            if done.is_err() {
                break;
            }
            let key = if rows.is_empty() { here.near.key } else { here.states.key_near(here.lately, here.near, &rows) };
            done = found(w, &Next { key, rows: &rows, changed: step.changed, tags: step.tags });
            if done.is_err() {
                break;
            }
        }
        self.new_rows = rows;
        done
    }

    /// The row that some changes make of the row `old`, which is at `at`. The changes say which that is.
    fn make(&mut self, p: &Program, here: &mut Here, at: u32, old: u32, changes: u32) -> Out<u32> {
        #[expect(clippy::cast_possible_truncation, reason = "any bits of a hash do")]
        let made = hash(old, [changes]) as usize % self.made.len();
        let (a, b, new) = self.made[made];
        if a == old && b == changes {
            return Ok(new);
        }
        let mut row = here.states.in_row(at, old);
        for &Change { var, how } in &self.changes[changes as usize] {
            let val = &mut row[self.places[var as usize] as usize % 4];
            *val = apply(&p.values, Val(*val), how)?.0;
        }
        let new = here.states.in_place(here.lately, at as usize, row);
        self.made[made] = (old, changes, new);
        Ok(new)
    }

    /// Whether all conditions of a kind hold in the worker's state and next state. Those that read none of
    /// the variables in `changed` are known to. If not, or if one can't be worked out, asking each says why.
    pub(crate) fn hold(&mut self, p: &Program, w: &mut Worker, kind: Kind, changed: u128) -> bool {
        self.another();
        let mut tests = std::mem::take(&mut self.tests[kind as usize]);
        // Those of steps mostly say no more than that nothing they are about has changed.
        let known = matches!(kind, Kind::Invariant | Kind::Constraint);
        let Tests { pieces, wholes } = &mut tests;
        let hold = wholes.iter_mut().filter(|g| g.mask & changed != 0 || !known || g.off).all(|g| {
            if g.off {
                g.rested();
            }
            let key = g.key(w);
            let key = &key[..g.vars.len().min(WIDE)];
            let known = known && !g.off;
            if known {
                g.asked += 1;
                if g.found.get(key).is_ok() {
                    return true;
                }
            }
            let before = self.walked;
            for &i in &g.pieces {
                let t = &mut pieces[i as usize];
                if (t.when & changed != 0 || t.when == u128::MAX) && !matches!(self.holds(p, w, t, t.root), Ok(true)) {
                    return false;
                }
            }
            if known {
                g.found.put(key, 0);
                g.miss(self.walked.wrapping_sub(before));
            }
            true
        });
        self.tests[kind as usize] = tests;
        hold
    }

    /// Whether a condition holds in the worker's state and next state. What these say leads from its root to `from`.
    fn holds(&mut self, p: &Program, w: &mut Worker, t: &mut Piece, from: u32) -> Out<bool> {
        let (What::Test(n) | What::Each(n, ..) | What::Member(n, ..)) = t.what else { return Ok(false) };
        if !t.plain && t.asked >= limit::piece() {
            t.plain = t.missed > t.asked / 3;
            t.sit_out();
            (t.asked, t.missed) = (0, 0);
        }
        if t.plain {
            t.rested();
            return p.note_test(w, self.frame, &t.slots, n, false);
        }
        if let What::Member(_, var, set) = t.what {
            for &elem in p.values.elems(w.state[var as usize])? {
                let node = self.child(t.root, elem);
                let inside = if let Twig::Leaf(from, to) = self.twigs[node as usize] {
                    (from, to) == HOLDS
                } else {
                    let inside = p.member(w, self.frame, &t.slots, elem, set)?;
                    let leaf = if inside { HOLDS } else { FAILS };
                    self.twigs[node as usize] = Twig::Leaf(leaf.0, leaf.1);
                    inside
                };
                if !inside {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        let What::Each(_, var, slot, body) = t.what else { return self.holds_at(p, w, t, n, (t.root, from)) };
        t.slots.push((slot, UNSET));
        let last = t.slots.len() - 1;
        let hold = p.values.elems(w.state[var as usize]).and_then(|all| {
            for &x in all {
                t.slots[last].1 = x;
                let node = self.child(t.root, x);
                if !self.holds_at(p, w, t, body, (node, node))? {
                    return Ok(false);
                }
            }
            Ok(true)
        });
        t.slots.pop();
        hold
    }

    /// Whether the condition `n` of the piece `t` holds, whose tree is at `root`, and is known to lead to `from`.
    fn holds_at(&mut self, p: &Program, w: &mut Worker, t: &mut Piece, n: NodeId, (root, from): (u32, u32)) -> Out<bool> {
        t.asked += 1;
        if let Some(leaf) = self.walk(&p.values, w, from) {
            return Ok(leaf == HOLDS);
        }
        if t.literal.is_some()
            && self.hear()
            && let Some(leaf) = self.walk(&p.values, w, from)
        {
            return Ok(leaf == HOLDS);
        }
        t.missed += 1;
        let is = p.note_test(w, self.frame, &t.slots, n, true)?;
        debug_assert!(
            w.notes.reads.iter().all(|r| (if r.0.next { &t.nexts } else { &t.vars }).has(r.0.var)),
            "reads what it was not known to"
        );
        self.way.clear();
        self.note_way(&w.notes.reads);
        t.plain |= !self.learn(0, root, if is { HOLDS } else { FAILS });
        if let (Some(literal), Some(talk)) = (t.literal, &self.talk)
            && !talk.others.is_empty()
        {
            let answer = Arc::new(Answer { literal, reads: w.notes.reads.clone(), holds: is });
            // One that has no more states to ask about is gone.
            talk.others.iter().for_each(|to| _ = to.send(answer.clone()));
        }
        Ok(is)
    }

    /// Has the answers of other threads in the trees too, from here on.
    pub(crate) fn listen(&mut self, talk: Talk) {
        self.talk = Some(Talk { before: self.walked, ..talk });
    }

    /// Takes what the other threads have told since the last time; whether that was anything.
    pub(crate) fn hear(&mut self) -> bool {
        let Some(mut talk) = self.talk.take() else { return false };
        talk.walked += u64::from(self.walked.wrapping_sub(talk.before));
        talk.before = self.walked;
        let mut any = false;
        for answer in talk.told.try_iter() {
            any = true;
            talk.heard += 1;
            self.way.clear();
            self.note_way(&answer.reads);
            let root = self.roots[answer.literal as usize];
            // It may have been worked out here as well.
            let known = self.way.iter().try_fold(root, |node, &(_, v)| self.after(node, v));
            if known.is_none_or(|node| self.twigs[node as usize] == Twig::Bud) {
                self.learn(0, root, if answer.holds { HOLDS } else { FAILS });
            }
        }
        // Without it, this one is told nothing more, nor tells.
        if talk.heard <= TOLD + talk.walked / LOOKS {
            self.talk = Some(talk);
        }
        any
    }

    /// Takes what [`Memory::ask`] is to be asked. With the `kinds` of the variables in all states that will be asked about,
    /// [`Memory::take_own`] answers what it can of it, but for the steps that are `tagged`.
    pub(crate) fn set_literals(&mut self, p: &Program, literals: &[(Root, bool)], kinds: Option<Arc<Kinds>>, tagged: &[NodeId]) {
        self.frame = literals.iter().map(|l| l.0.frame).chain([self.frame]).max().unwrap_or(0);
        self.literals.clear();
        self.roots.clear();
        for l in literals {
            let (node, moves) = angle(p, l.0.id).filter(|_| l.1).unwrap_or((l.0.id, Vec::new()));
            let mut piece = self.piece(p, Vec::new(), What::Test(node));
            let same = |l: &Piece| l.moves.iter().map(|m| m.0).eq(moves.iter().map(|m| m.0));
            piece.same_moves = small(self.literals.iter().position(same).unwrap_or(self.literals.len()));
            piece.moves = moves;
            piece.literal = Some(small(self.literals.len()));
            self.roots.push(piece.root);
            self.literals.push(piece);
        }
        self.own.clear();
        self.actions.truncate(self.of_next);
        self.kinds = kinds;
        // Each such action gives every variable a value, or says that it stays the same: then it is compared too.
        if !self.kinds.as_ref().is_some_and(|kinds| kinds.are_known()) {
            return;
        }
        for (i, l) in literals.iter().enumerate() {
            let Some((enabled, act)) = own(p, l).filter(|_| !tagged.contains(&l.0.id)) else { continue };
            let enabled = literals.iter().position(|l| l.0.id == enabled && !l.1).map(small);
            let piece = self.piece(p, Vec::new(), What::Act(vec![act]));
            self.actions.push(piece);
            self.own.push(Own { action: small(self.actions.len() - 1), enabled, taken: small(i) });
        }
    }

    /// Finds the steps of the fairness conditions from the worker's state, which is `here` in the store: puts in `found` the key of
    /// the state that each leads to, with the number of the literal that holds of the step there. Notes in `row` which
    /// conditions can be taken, and in `known` all literals that this answers, which needn't be asked. Where asking one may be
    /// an error, or is quicker, it isn't among them. The worker's next state is another one after this.
    pub(crate) fn take_own(
        &mut self,
        p: &Program,
        w: &mut Worker,
        here: &mut Here,
        (row, known): (&mut [u64], &mut [u64]),
        found: &mut Vec<(Key, u32)>,
    ) {
        found.clear();
        known.fill(0);
        if self.own.is_empty() {
            return;
        }
        if self.twigs.len() + self.rows.len() + self.steps.len() > limit::most() {
            self.forget();
        }
        self.another();
        for k in 0..self.own.len() {
            let Own { action, enabled, taken } = self.own[k];
            let piece = &mut self.actions[action as usize];
            if !piece.plain && piece.asked >= limit::piece() {
                piece.plain = piece.missed > piece.asked / 3;
                piece.sit_out();
                (piece.asked, piece.missed) = (0, 0);
            }
            if piece.plain {
                piece.rested();
                continue;
            }
            piece.asked += 1;
            let root = piece.root;
            let leaf = if let Some(leaf) = self.walk(&p.values, w, root) {
                leaf
            } else {
                self.actions[action as usize].missed += 1;
                self.way.clear();
                let Ok(leaf) = self.work_out(p, w, action) else { continue };
                leaf
            };
            if leaf == ODD {
                continue;
            }
            let had = found.len();
            let taking = self.take(p, w, here, leaf, &mut |_, next| {
                found.push((next.key, taken));
                Ok(())
            });
            if taking.is_err() {
                found.truncate(had);
                continue;
            }
            for l in [Some(taken), enabled].into_iter().flatten() {
                known[l as usize / 64] |= 1 << (l % 64);
            }
            if let Some(l) = enabled {
                row[l as usize / 64] |= u64::from(leaf.0 != leaf.1) << (l % 64);
            }
        }
    }

    /// Notes in `row` which of the literals of states hold in the worker's state.
    pub(crate) fn ask(&mut self, p: &Program, w: &mut Worker, which: &dyn Fn(usize) -> bool, row: &mut [u64]) -> Out<()> {
        if self.twigs.len() > limit::most() {
            self.forget();
        }
        self.another();
        let mut all = std::mem::take(&mut self.literals);
        let done = all.iter_mut().enumerate().filter(|l| which(l.0)).try_for_each(|(i, l)| {
            let holds = self.holds(p, w, l, l.root)?;
            row[i / 64] |= u64::from(holds) << (i % 64);
            Ok(())
        });
        self.literals = all;
        done
    }

    /// Goes as far with the literals that `which` accepts as the worker's state alone says: [`Memory::ask_step`] is then
    /// asked about the steps from there. Most are of an action that can't be taken in the state, which ends it here.
    pub(crate) fn ahead(&mut self, p: &Program, w: &Worker, which: &dyn Fn(usize) -> bool) {
        self.another();
        self.left.clear();
        let mut all = std::mem::take(&mut self.literals);
        for (i, l) in all.iter_mut().enumerate().filter(|l| which(l.0)) {
            let (mut from, mut says) = (l.root, None);
            while !l.plain {
                match self.twigs[from as usize] {
                    Twig::Leaf(a, b) => {
                        l.asked += 1;
                        says = Some((a, b) == HOLDS);
                    }
                    Twig::Read(spot, ..) if !self.spots[spot as usize].place.next => {
                        let v = self.value(&p.values, w, spot);
                        if let Some(to) = self.after(from, v) {
                            from = to;
                            continue;
                        }
                    }
                    _ => {}
                }
                break;
            }
            let same = |k: &Left| k.moves == l.same_moves;
            let asked = l.moves.is_empty() || self.left.iter().any(same);
            // Whether a step changes the variables is asked once though it makes no difference: that may be an error.
            if says != Some(false) || !asked {
                self.left.push(Left { literal: small(i), from, says, moves: l.same_moves, moved: false });
            }
        }
        self.literals = all;
    }

    /// Notes in `row` which of the literals given to [`Memory::ahead`] hold in the worker's state, which is the one that it
    /// was given, and next state.
    pub(crate) fn ask_step(&mut self, p: &Program, w: &mut Worker, changed: u128, row: &mut [u64]) -> Out<()> {
        let (mut all, mut left) = (std::mem::take(&mut self.literals), std::mem::take(&mut self.left));
        if self.twigs.len() > limit::most() {
            self.literals = all;
            self.forget();
            all = std::mem::take(&mut self.literals);
            for l in &mut left {
                l.from = all[l.literal as usize].root;
            }
        }
        self.another();
        let mut ask = || {
            for at in 0..left.len() {
                let Left { literal, from, says, moves, .. } = left[at];
                let l = &mut all[literal as usize];
                if !l.moves.is_empty() {
                    let first = left[..at].iter().find(|k| k.moves == moves).map(|k| k.moved);
                    let moved = first.map_or_else(|| moved(p, w, self.frame, &l.moves, changed), Ok)?;
                    left[at].moved = moved;
                    if !moved {
                        continue;
                    }
                }
                let holds = says.map_or_else(|| self.holds(p, w, l, from), Ok)?;
                row[literal as usize / 64] |= u64::from(holds) << (literal % 64);
            }
            Ok(())
        };
        let done = ask();
        (self.literals, self.left) = (all, left);
        done
    }
}

/// The node after `node` for the value `v`, if it was met there: in `near`, which the node has itself, or in `edges`.
#[inline]
fn after(edges: &Pairs, node: u32, near: [(Val, u32); 2], v: Val) -> Option<u32> {
    match near {
        [(first, to), _] | [_, (first, to)] if first == v && to != NO_NODE => Some(to),
        // There are others only once it has two.
        [_, (_, NO_NODE)] => None,
        _ => edges.get((node, v.0)),
    }
}

/// What is at the end of a condition's way: whether it holds.
const HOLDS: (u32, u32) = (0, 0);
const FAILS: (u32, u32) = (1, 1);
/// What is at the end of an action's way in place of its steps, if what it gives a variable may not be comparable with its value
/// in some state.
const ODD: (u32, u32) = (u32::MAX, u32::MAX);
/// What the first nodes say, whatever is in the trees.
const ENDS: [(u32, u32); 2] = [HOLDS, FAILS];

/// The kinds of conditions, in the order of [`Memory::tests`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kind {
    Invariant,
    Constraint,
    ActionConstraint,
    Step,
}

impl Here<'_> {
    /// Gives `found` the step from the worker's state to its next one.
    pub(crate) fn give(&mut self, w: &mut Worker, found: &mut Take) -> Out<()> {
        let mut changed = 0;
        let mut rows: Vec<(u32, u32)> = Vec::with_capacity(8);
        for (i, _) in w.state.iter().zip(&w.next).enumerate().filter(|(_, (a, b))| a != b) {
            changed |= bit(small(i));
            let at = self.states.places()[i] / 4;
            if !rows.iter().any(|r| r.0 == at) {
                rows.push((at, self.states.row_of(self.lately, at as usize, &w.next)));
            }
        }
        let key = if rows.is_empty() { self.near.key } else { self.states.key_near(self.lately, self.near, &rows) };
        found(w, &Next { key, rows: &rows, changed, tags: 0 })
    }
}

impl By {
    /// How the action that does all of `acts` goes through a variable's elements, if it begins with that but for tests.
    fn of(p: &Program, acts: &[ActId], root: u32) -> Option<Self> {
        let at = acts.iter().position(|&a| !tests(p, a) && !matches!(p.acts[a as usize], Act::Same(_)))?;
        let Act::Exists(slot, sets, body) = &p.acts[acts[at] as usize] else { return None };
        let &[set] = &sets[..] else { return None };
        let (var, slots, test) = match (p.nodes[set as usize].op, p.picked(set)) {
            (Op::Var(v), _) => (v, vec![*slot], None),
            (_, Some((v, inner, _))) => (v, vec![*slot, inner], Some(p.tests.get(&acts[at])?[0])),
            _ => return None,
        };
        let acts = acts[..at].iter().copied().chain(test).chain([*body]).chain(acts[at + 1..].iter().copied()).collect();
        Some(Self { var, slots, acts, root, living: None })
    }
}

/// Whether one of the ways of an action begins with going through a variable's elements, but for tests.
fn goes_through(p: &Program, a: ActId) -> bool {
    match &p.acts[a as usize] {
        Act::Named(_, _, a) | Act::Inside(_, _, a) | Act::Let(_, a) => goes_through(p, *a),
        Act::All(all) => {
            let first = all.iter().find(|&&a| !tests(p, a) && !matches!(p.acts[a as usize], Act::Same(_)));
            first.is_some_and(|&a| goes_through(p, a))
        }
        Act::Any(any) => any.iter().any(|&a| goes_through(p, a)),
        Act::If(_, a, b) => goes_through(p, *a) || goes_through(p, *b),
        Act::Exists(_, _, body) => By::of(p, &[a], 0).is_some() || goes_through(p, *body),
        _ => false,
    }
}

/// Whether working out `root` can change a file or run a program, or read what that may change.
pub(crate) fn goes_outside(p: &Program, root: Root) -> bool {
    let mut reach = Reach::new(p);
    reach.node(root.id);
    reach.nodes.iter().any(|&n| matches!(p.nodes[n as usize].op, Op::Lib(l) if l.is_outside()))
}

/// Whether working out `root` can set a register.
pub(crate) fn sets_registers(p: &Program, root: Root) -> bool {
    let mut reach = Reach::new(p);
    reach.node(root.id);
    reach.nodes.iter().any(|&n| matches!(p.nodes[n as usize].op, Op::Lib(Lib::TlcSet)))
}

/// Whether working out `root` can read a register, or how much of the check is done: not the duration, see [`reads_duration`].
pub(crate) fn reads_progress(p: &Program, root: Root) -> bool {
    let mut reach = Reach::new(p);
    reach.node(root.id);
    reach.progress()
}

/// Whether working out `root` can read the duration by its name. [`reads_progress`] has a name that is worked out.
pub(crate) fn reads_duration(p: &Program, root: Root) -> bool {
    let mut reach = Reach::new(p);
    reach.node(root.id);
    let duration = |n: NodeId| match p.nodes[p.kids(n)[0] as usize].op {
        Op::Const(name) => p.values.as_str(name) == Some("duration"),
        _ => false,
    };
    reach.nodes.iter().any(|&n| matches!(p.nodes[n as usize].op, Op::Lib(Lib::TlcGet)) && duration(n))
}

/// Whether working out `root` can use `TLCGet`.
pub(crate) fn uses_get(p: &Program, root: Root) -> bool {
    let mut reach = Reach::new(p);
    reach.node(root.id);
    reach.nodes.iter().any(|&n| matches!(p.nodes[n as usize].op, Op::Lib(Lib::TlcGet)))
}

/// Whether the steps, the constraints or the `VIEW` ask how much of the check is done. A register, which `TLCSet` can set
/// again, isn't that, nor is a name that is worked out in a spec with registers: it may be one of these.
pub(crate) fn steps_ask_how_much(p: &Program) -> bool {
    let mut reach = Reach::new(p);
    if let Some(next) = p.next {
        reach.act(next.id);
    }
    for (_, root) in p.constraints.iter().chain(&p.action_constraints).chain(&p.view) {
        reach.node(root.id);
    }
    let how_much = |n: NodeId| match p.nodes[p.kids(n)[0] as usize].op {
        Op::Const(name) => matches!(p.values.as_str(name), Some("stats" | "queue" | "distinct" | "generated" | "diameter" | "duration")),
        _ => !p.sets_registers(),
    };
    reach.nodes.iter().any(|&n| matches!(p.nodes[n as usize].op, Op::Lib(Lib::TlcGet)) && how_much(n))
}

/// Whether what the search works out depends on the order in which it does so: it sets registers, changes
/// files or runs programs, or asks how much is done. The assumptions come before it, and the postconditions after it.
pub(crate) fn is_in_order(p: &Program) -> bool {
    if p.sets_registers() || p.goes_outside() {
        return true;
    }
    let mut reach = Reach::new(p);
    for a in [Some(p.init), p.next].into_iter().flatten() {
        reach.act(a.id);
    }
    let conditions = [&p.invariants, &p.first, &p.steps, &p.constraints, &p.action_constraints].into_iter().flatten();
    for (_, root) in conditions.chain(&p.view).chain(&p.alias) {
        reach.node(root.id);
    }
    let mut temporal: Vec<&Temporal> = p.fairness.iter().chain(p.temporal.iter().map(|t| &t.1)).collect();
    while let Some(t) = temporal.pop() {
        match t {
            Temporal::Holds(root, _) => reach.node(root.id),
            Temporal::Not(t) | Temporal::Always(t) | Temporal::Eventually(t) => temporal.push(t),
            Temporal::And(all) | Temporal::Or(all) => temporal.extend(all),
        }
    }
    reach.progress()
}

/// Whether an action may give other states when it is done again: it picks something at random, or asks for the time or for
/// what `TLCGet` has.
pub(crate) fn varies(p: &Program, a: ActId) -> bool {
    let mut reach = Reach::new(p);
    reach.act(a);
    let other = |lib| matches!(lib, Lib::RandomElement | Lib::RandomPick | Lib::JavaTime | Lib::TlcGet);
    reach.nodes.iter().any(|&n| matches!(p.nodes[n as usize].op, Op::Lib(lib) if other(lib)))
}

/// Whether actions do the same each time they are done in one state.
fn steady(p: &Program, acts: &[ActId]) -> bool {
    let mut reach = Reach::new(p);
    for &a in acts {
        reach.act(a);
    }
    !reach.unsteady
}

/// Whether what is defined in these slots, where actions read it, is the same each time in one state.
fn defines_steady(p: &Program, acts: &[ActId], slots: &[u32]) -> bool {
    let mut reach = Reach::new(p);
    for &a in acts {
        reach.act(a);
    }
    !reach.unsteady
        || reach.nodes.iter().all(|&n| {
            let mut of = Reach::new(p);
            if matches!(p.nodes[n as usize].op, Op::Lazy(slot) if slots.contains(&slot)) {
                of.node(n);
            }
            !of.unsteady
        })
}

/// Whether an action only tests, in one way.
fn tests(p: &Program, a: ActId) -> bool {
    match &p.acts[a as usize] {
        Act::Guard(_) => true,
        // One of [`Program::tests`].
        Act::If(_, a, b) => {
            matches!((&p.acts[*a as usize], &p.acts[*b as usize]), (Act::Any(a), Act::All(b)) if a.is_empty() && b.is_empty())
        }
        _ => false,
    }
}

/// Whether an action may have more than one way.
fn branches(p: &Program, a: ActId) -> bool {
    match &p.acts[a as usize] {
        Act::Guard(_) | Act::Set(..) | Act::Same(_) => false,
        Act::All(all) => all.iter().any(|&a| branches(p, a)),
        Act::Let(_, a) | Act::Named(_, _, a) | Act::Inside(_, _, a) => branches(p, *a),
        _ => !tests(p, a),
    }
}

/// The variables that must stay the same for the condition `n` of a step to hold whatever else it says: those
/// of `v` in `[A]_v`.
fn idle(p: &Program, n: NodeId) -> Option<u128> {
    fn same(p: &Program, n: NodeId) -> Option<u128> {
        let kids = p.kids(n);
        match p.nodes[n as usize].op {
            Op::And => kids.iter().try_fold(0, |all, &k| Some(all | same(p, k)?)),
            Op::Eq | Op::Same => match (p.nodes[kids[0] as usize].op, p.nodes[kids[1] as usize].op) {
                (Op::Prime(v), Op::Var(u)) if u == v => Some(bit(v)),
                _ => None,
            },
            _ => None,
        }
    }
    matches!(p.nodes[n as usize].op, Op::Or).then(|| same(p, p.kids(n)[0])).flatten()
}

/// The `A` of `[A]_v` as it is compiled: whether `v` is one value with `v'`, which can't fail, then `A`, and then `v' = v`.
/// Without the first, which a spec may not have written so, `A` may hold where the whole is an error.
fn boxed(p: &Program, n: NodeId) -> Option<NodeId> {
    fn is_one(p: &Program, n: NodeId) -> bool {
        match p.nodes[n as usize].op {
            Op::And => p.kids(n).iter().all(|&k| is_one(p, k)),
            op => op == Op::Same,
        }
    }
    match (p.nodes[n as usize].op, p.kids(n)) {
        (Op::Or, &[same, a, _]) if is_one(p, same) => Some(a),
        _ => None,
    }
}

/// Whether a step that changes the variables in `changed` changes one of `vars`. Each is compared, up to the
/// first that differs, as `~(v' = v)` does: two values that can't be compared are an error, and working out
/// the comparison itself says where.
fn moved(p: &Program, w: &mut Worker, frame: u32, vars: &[(u32, NodeId)], changed: u128) -> Out<bool> {
    for &(v, same) in vars.iter().filter(|m| changed & bit(m.0) != 0) {
        let stays = p.values.eq(w.next[v as usize], w.state[v as usize]);
        if !stays.or_else(|_| p.note_test(w, frame, &[], same, false))? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `<<A>>_v` as it is compiled, `~(v' = v) /\ A` with the tuple compared part by part: `A`, and the variables
/// of `v` in the order in which they are compared, each with its comparison.
fn angle(p: &Program, n: NodeId) -> Option<(NodeId, Vec<(u32, NodeId)>)> {
    fn same(p: &Program, n: NodeId, vars: &mut Vec<(u32, NodeId)>) -> bool {
        let kids = p.kids(n);
        match p.nodes[n as usize].op {
            Op::And => kids.iter().all(|&k| same(p, k, vars)),
            Op::Eq => match (p.nodes[kids[0] as usize].op, p.nodes[kids[1] as usize].op) {
                (Op::Prime(v), Op::Var(u)) if u == v => {
                    vars.push((v, n));
                    true
                }
                _ => false,
            },
            _ => false,
        }
    }
    let kids = p.kids(n);
    if !matches!(p.nodes[n as usize].op, Op::And) || kids.len() != 2 || !matches!(p.nodes[kids[0] as usize].op, Op::Not) {
        return None;
    }
    let mut vars = Vec::new();
    same(p, p.kids(kids[0])[0], &mut vars).then_some((kids[1], vars))
}

/// For a literal that is the `<<A>>_v` of a fairness condition: the node that asks whether that can be taken, and its action, if
/// the steps of that can be found from a state alone, once all values of each variable can be compared with each other.
///
/// Asking it of a step stops at the first part that doesn't hold. Finding its steps works out all that this may come to, in the
/// same order, but for comparing what it gives a variable with the value that is there: so if that can't fail, and finding the steps
/// didn't, asking can't fail either.
fn own(p: &Program, &(root, step): &(Root, bool)) -> Option<(NodeId, ActId)> {
    // With these, a state stands for others, and a step to it isn't the step that an action makes.
    if !step || p.mapped > 0 || p.view.is_some() || !p.symmetry.is_empty() {
        return None;
    }
    let &enabled = p.fair.get(&root.id)?;
    let Op::Enabled(act) = p.nodes[enabled as usize].op else { return None };
    angle(p, root.id)?;
    let mut reach = Reach::new(p);
    reach.act(act);
    let is_plain = |&a: &ActId| {
        !matches!(p.acts[a as usize], Act::In(..) | Act::Forall(..) | Act::Late(..) | Act::Call(..) | Act::Passed(..) | Act::Compose(..))
    };
    let gives_all = || (0..small(p.vars.len())).all(|v| reach.set.has(v) || reach.same.has(v));
    if reach.unsteady || !reach.acts.iter().all(is_plain) || !gives_all() {
        return None;
    }
    Some((enabled, act))
}

/// Whether [`Memory::take_own`] can answer one of the literals.
pub(crate) fn any_own(p: &Program, literals: &[(Root, bool)]) -> bool {
    literals.iter().any(|l| own(p, l).is_some())
}

/// The value of a part of `whole`.
pub(crate) fn read(vals: &Values, whole: Val, part: Part) -> Val {
    let at = |f: Val, x: Val| match vals.data(f) {
        Some(Data::Seq(_) | Data::Fun(..)) => vals.apply(f, x).unwrap_or(ABSENT),
        _ => ABSENT,
    };
    match part {
        Part::Whole | Part::Unchanged | Part::Is(_) => whole,
        Part::At(x) => at(whole, x),
        Part::In(x, y) => match at(whole, x) {
            ABSENT => ABSENT,
            f => at(f, y),
        },
        Part::Has(x) => match vals.contains(whole, x) {
            Ok(true) => TRUE,
            Ok(false) => FALSE,
            Err(_) => ABSENT,
        },
        Part::Len => vals.as_seq(whole).and_then(|s| i32::try_from(s.len()).ok()).map_or(ABSENT, |n| vals.int(n)),
        Part::Domain => vals.domain_of(whole).ok().flatten().unwrap_or(ABSENT),
    }
}

/// What a change makes of a value.
pub(crate) fn apply(vals: &Values, old: Val, how: How) -> Out<Val> {
    match how {
        How::Becomes(v) => Ok(v),
        How::At(x, v) => vals.except(old, x, |_| Ok(v)),
        How::Add(x) => {
            let old = vals.full(old)?;
            if vals.contains(old, x)? { Ok(old) } else { vals.with(vals.elems(old)?, &[x]) }
        }
        How::Drop(x) => {
            let old = vals.full(old)?;
            if !vals.contains(old, x)? {
                return Ok(old);
            }
            Ok(vals.sorted_set(&vals.elems(old)?.iter().copied().filter(|&v| v != x).collect::<Vec<_>>()))
        }
        How::Push(x) => vals.append(old, x),
    }
}

/// Whether `n` has the same value in every state and step.
pub(crate) fn is_constant(p: &Program, n: NodeId) -> bool {
    let mut reach = Reach::new(p);
    reach.node(n);
    reach.constant()
}

/// Whether `n` reads a next value, or isn't the same each time.
pub(crate) fn is_of_step(p: &Program, n: NodeId) -> bool {
    let mut reach = Reach::new(p);
    reach.node(n);
    !reach.nexts.is_empty() || reach.unsteady
}

/// Whether `body` keeps a value in `slot` that isn't the same each time that it is worked out.
fn shares_unsteady(p: &Program, body: NodeId, slot: u32) -> bool {
    let mut reach = Reach::new(p);
    reach.node(body);
    let kept = |n: NodeId| {
        let mut reach = Reach::new(p);
        reach.node(n);
        reach.unsteady
    };
    reach.unsteady && reach.nodes.iter().any(|&n| p.nodes[n as usize].op == Op::Lazy(slot) && kept(n))
}

/// Finds which variables a part of a program can read, and whether it is the same each time.
struct Reach<'p> {
    p: &'p Program,
    nodes: HashSet<NodeId>,
    acts: HashSet<ActId>,
    funcs: HashSet<u32>,
    vars: Vars,
    nexts: Vars,
    /// Variables that an action gives a value, and those that it says stay the same. One that is in both,
    /// or twice in one, is read for the comparison.
    set: Vars,
    same: Vars,
    twice: bool,
    unsteady: bool,
    any_passed: bool,
}

impl<'p> Reach<'p> {
    fn new(p: &'p Program) -> Self {
        Self {
            p,
            nodes: HashSet::new(),
            acts: HashSet::new(),
            funcs: HashSet::new(),
            vars: Vars::default(),
            nexts: Vars::default(),
            set: Vars::default(),
            same: Vars::default(),
            twice: false,
            unsteady: false,
            any_passed: false,
        }
    }

    /// The variables that are read, with those that a step's value is compared with.
    fn reads(&self) -> Vars {
        let mut all = if self.twice { self.same.clone() } else { self.same.both(&self.set) };
        all.add_all(&self.vars);
        all
    }

    /// Whether it can read a register or how much of the check is done: not the level and the time, which don't depend on
    /// what was worked out before.
    fn progress(&self) -> bool {
        let p = self.p;
        let other = |n: NodeId| match p.nodes[p.kids(n)[0] as usize].op {
            Op::Const(name) => !matches!(p.values.as_str(name), Some("level" | "duration")),
            _ => true,
        };
        self.nodes.iter().any(|&n| matches!(p.nodes[n as usize].op, Op::Lib(Lib::TlcGet)) && other(n))
    }

    /// Whether all of it is the same in every state and step.
    fn constant(&self) -> bool {
        self.reads().is_empty() && self.nexts.is_empty() && !self.unsteady
    }

    /// Whether `v` is in a state. What an `ENABLED` gives a variable of an instance has a number too, but isn't.
    fn has(&self, v: u32) -> bool {
        (v as usize) < self.p.vars.len()
    }

    fn node(&mut self, n: NodeId) {
        if !self.nodes.insert(n) {
            return;
        }
        match self.p.nodes[n as usize].op {
            Op::Var(v) if self.has(v) => self.vars.add(v),
            // An instance's, in the state between the actions of a `\cdot`.
            Op::Var(_) => self.unsteady = true,
            // What is read of a next value inside an action may be the variable's own.
            Op::Prime(v) => {
                if self.has(v) {
                    self.nexts.add(v);
                    self.vars.add(v);
                }
            }
            Op::Call(f) | Op::CallSelf(f) => {
                if self.funcs.insert(f) {
                    self.node(self.p.funcs[f as usize].body);
                }
            }
            Op::Passed => self.passed(),
            Op::Lib(l) if !l.is_steady() => self.unsteady = true,
            Op::Enabled(a) | Op::Composed(a) => self.act(a),
            _ => {}
        }
        for &k in self.p.kids(n) {
            self.node(k);
        }
    }

    /// Any operator that is passed may be the one that is used: what it reads isn't noted.
    fn passed(&mut self) {
        if std::mem::replace(&mut self.any_passed, true) {
            return;
        }
        (self.twice, self.unsteady) = (true, true);
        for op in &self.p.passed {
            if self.funcs.insert(op.func) {
                self.node(self.p.funcs[op.func as usize].body);
            }
            if let Some(step) = op.step {
                self.act(self.p.step_funcs[step as usize].body);
            }
        }
    }

    fn act(&mut self, a: ActId) {
        if !self.acts.insert(a) {
            self.twice = true;
            return;
        }
        match &self.p.acts[a as usize] {
            Act::All(all) | Act::Any(all) => all.iter().for_each(|&a| self.act(a)),
            Act::If(c, a, b) => {
                self.node(*c);
                self.act(*a);
                self.act(*b);
            }
            Act::Case(arms, other) => {
                for &(c, a) in arms {
                    self.node(c);
                    self.act(a);
                }
                if let Some(a) = other {
                    self.act(*a);
                }
            }
            Act::Exists(_, sets, body) | Act::Forall(_, sets, body) => {
                self.twice |= matches!(self.p.acts[a as usize], Act::Forall(..));
                for &s in sets {
                    self.node(s);
                }
                self.act(*body);
            }
            // The arguments' values of a named one are only for a counterexample.
            Act::Let(_, a) | Act::Named(_, _, a) | Act::Inside(_, _, a) => self.act(*a),
            Act::Guard(n) => self.node(*n),
            Act::Late(n, a) => {
                self.node(*n);
                self.act(*a);
            }
            Act::Set(v, n) | Act::In(v, n) => {
                if self.set.has(*v) {
                    self.vars.add(*v);
                }
                if self.has(*v) {
                    self.set.add(*v);
                }
                self.node(*n);
            }
            Act::Same(v) => self.same.add(*v),
            // What the second reads is of another state: it isn't noted.
            Act::Compose(a, b) => {
                (self.twice, self.unsteady) = (true, true);
                self.act(*a);
                self.act(*b);
            }
            Act::Passed(of, args) => {
                self.node(*of);
                for &n in args {
                    self.node(n);
                }
                self.passed();
            }
            // It may be done more than once, with other arguments: what it reads isn't noted.
            Act::Call(f, args, _) => {
                (self.twice, self.unsteady) = (true, true);
                for &n in args {
                    self.node(n);
                }
                let body = self.p.step_funcs[*f as usize].body;
                if !self.acts.contains(&body) {
                    self.act(body);
                }
            }
        }
    }
}

/// [`Memory`] against plain evaluation, on every state of a spec.
#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::{compile, config, modules};
    use std::path::Path as File;

    /// What the runs reached, so that the test fails if it no longer gets where the mistakes are.
    #[derive(Default, Debug)]
    struct Reached {
        states: u64,
        forgotten: u32,
        plain: usize,
        apart: usize,
        off: usize,
        by_element: u32,
        passed_over: u32,
        /// States whose steps can't be worked out, asked when an action was remembered by element.
        failed: usize,
        /// Pieces and wholes that were looked up again after a rest.
        again: usize,
        /// What a temporal property asks: how much was asked, of states and of steps, and how often that failed.
        asked: [usize; 2],
        unanswered: usize,
        /// How many answers to that were told from one to the other.
        heard: u64,
        /// How often the steps of a fairness condition were found from a state, those of them that led to one that is known, and how
        /// often a condition had to be asked of steps after all.
        own: [usize; 3],
        /// How often the search said of a step which fairness conditions it is one of, those of them that it was, and how many
        /// conditions it couldn't say that of after all.
        tagged: [usize; 3],
    }

    /// What the fairness and the temporal properties ask, and whether of a step.
    fn literals(p: &Program) -> Vec<(Root, bool)> {
        fn add(t: &Temporal, all: &mut Vec<(Root, bool)>) {
            match t {
                Temporal::Holds(root, step) => all.push((*root, *step)),
                Temporal::Not(t) | Temporal::Always(t) | Temporal::Eventually(t) => add(t, all),
                Temporal::And(every) | Temporal::Or(every) => every.iter().for_each(|t| add(t, all)),
            }
        }
        let mut all = Vec::new();
        p.fairness.iter().chain(p.temporal.iter().map(|t| &t.1)).for_each(|t| add(t, &mut all));
        all
    }

    /// Finds the steps of each fairness condition from a state as `live` does: each has to hold of the same pairs of states as it
    /// does when it is asked, and that may not be an error. `numbers` are of the states to look at, of all `states`.
    fn compare_own(p: &Program, w: &mut Worker, states: &States, numbers: &[u32], at: &str, reached: &mut Reached) {
        let all = literals(p);
        if !any_own(p, &all) {
            return;
        }
        let mut memory = Memory::new(p, w, None, states.places());
        memory.set_literals(p, &all, Some(Arc::new(Kinds::new(&p.values, states))), &[]);
        let has = |row: &[u64], i: usize| row[i / 64] >> (i % 64) & 1 == 1;
        let lately = &mut Lately::new();
        let (mut state, mut near, mut found) = (Vec::new(), Path::default(), Vec::new());
        let (mut row, mut known) = (vec![0; all.len().div_ceil(64)], vec![0; all.len().div_ceil(64)]);
        for &n in numbers {
            states.get_near(n, &mut state, &mut near);
            w.state.clone_from(&state);
            row.fill(0);
            memory.take_own(p, w, &mut Here { states, lately, near: &near }, (&mut row, &mut known), &mut found);
            assert_eq!(w.state, state, "{at}: the state is another one after its steps");
            // Those that come next are the likeliest to be one step away.
            let to = numbers.iter().copied().filter(|&to| to.abs_diff(n) < 24 || (to ^ n) % 16 == 0);
            let to: Vec<(u32, Vec<Val>)> = to.map(|to| (to, states.state(to))).collect();
            for (i, &(root, step)) in all.iter().enumerate() {
                if !has(&known, i) {
                    reached.own[2] += usize::from(step);
                    continue;
                }
                if !step {
                    let is = p.holds(w, root).expect("it was worked out");
                    assert_eq!(has(&row, i), is, "{at}: literal {i} of state {n}");
                    continue;
                }
                reached.own[0] += 1;
                for (to, next) in &to {
                    w.next.clone_from(next);
                    let is = p.holds(w, root).map_err(|e| e.msg).expect("asking it is no error");
                    let said = found.contains(&(states.key_of(*to), small(i)));
                    assert_eq!(said, is, "{at}: literal {i} of the step from state {n} to {to}");
                    reached.own[1] += usize::from(is);
                }
            }
        }
    }

    /// Asks what the fairness and the temporal properties ask of a state and of the steps from it, as `live` does and plainly.
    fn compare_literals(p: &Program, w: &mut Worker, memory: &mut Memory, state: &[Val], to: &[Vec<Val>], at: &str, reached: &mut Reached) {
        let all = literals(p);
        if memory.literals.len() != all.len() {
            memory.set_literals(p, &all, None, &[]);
        }
        let mut same = |w: &mut Worker, step: bool, said: Out<()>, row: &[u64]| {
            let is: Out<Vec<(usize, bool)>> =
                all.iter().enumerate().filter(|l| l.1.1 == step).map(|(i, l)| Ok((i, p.holds(w, l.0)?))).collect();
            match is {
                Err(e) => {
                    assert_eq!(said.err().map(|e| e.msg), Some(e.msg), "{at}: of {state:?}, step {step}");
                    reached.unanswered += 1;
                }
                Ok(is) => {
                    assert!(said.is_ok(), "{at}: of {state:?}, step {step}: only the remembering way fails: {:?}", said.err());
                    for (i, is) in is {
                        assert_eq!(row[i / 64] >> (i % 64) & 1 == 1, is, "{at}: literal {i} of {state:?}, step {step}, to {:?}", w.next);
                    }
                }
            }
            reached.asked[usize::from(step)] += 1;
        };
        let mut row = vec![0; all.len().div_ceil(64)];
        w.state.clear();
        w.state.extend_from_slice(state);
        w.next.clone_from(&w.state);
        let said = memory.ask(p, w, &|i| !all[i].1, &mut row);
        same(w, false, said, &row);
        memory.ahead(p, w, &|i| all[i].1);
        for to in to.iter().map(Vec::as_slice).chain([state]) {
            w.next.clear();
            w.next.extend_from_slice(to);
            row.fill(0);
            let said = memory.ask_step(p, w, crate::vars::changed(state, to), &mut row);
            same(w, true, said, &row);
        }
    }

    /// A place is read as [`read`] has it, whatever function was there the last time.
    #[test]
    fn a_spot_is_what_is_read_there() {
        let vals = Values::new();
        let ints = [-1, 0, 1, 2, 3, 4, i32::MAX].map(|n| vals.int(n));
        let names = ["a", "b", "c"].map(|s| vals.str(s));
        let range = vals.sym(&crate::value::Sym::Range(1, 2));
        let ab = vals.sorted_set(&names[..2]);
        let set = vals.set(&mut vec![ints[2], ints[3]]).expect("a set");
        let record = vals.fun(ab, &[ints[3], ints[4]]);
        let other = vals.fun_of(&[(names[0], ints[5]), (names[2], ints[6])]).expect("a function");
        let one = vals.sorted_set(&ints[4..5]);
        let of_sets = vals.fun_of(&[(set, ints[1]), (one, ints[2])]).expect("a function");
        let all = vals.seq(&[record, other, ints[2], of_sets]);
        let nested = vals.fun(ab, &[all, record]);
        let functions = [record, other, of_sets, all, nested, vals.seq(&[]), set, ab, range, ints[2], names[0], TRUE, record];
        let args: Vec<Val> = ints.into_iter().chain(names).chain([set, one, ab, range, TRUE, all]).collect();
        let mut found = 0;
        for &x in &args {
            for &y in &args {
                let mut nested_in = Spot {
                    place: Place { var: 0, next: false, part: Part::In(x, y) },
                    outer: Slot::NEW,
                    inner: Slot::NEW,
                    whole: UNSET,
                    stamp: 0,
                    val: UNSET,
                };
                let mut slot = Slot::NEW;
                for f in functions.into_iter().chain(functions) {
                    assert_eq!(slot.at(&vals, f, x), read(&vals, f, Part::At(x)), "{}[{}]", vals.show(f), vals.show(x));
                    let is = nested_in.within(&vals, f, x, y);
                    assert_eq!(is, read(&vals, f, Part::In(x, y)), "{}[{}][{}]", vals.show(f), vals.show(x), vals.show(y));
                    found += usize::from(is != ABSENT);
                }
            }
        }
        assert!(found > 20, "only {found} were there");
    }

    pub(crate) fn load(spec: &File, cfg: &File) -> Program {
        let mut config = config::parse(&std::fs::read_to_string(cfg).expect("a config")).expect("a config that parses");
        config.run = Some((1, true));
        let name = spec.file_stem().map(|s| s.to_string_lossy().into_owned());
        let (sources, by_name) = modules::load(spec, name.as_deref(), &[]).ok().expect("a spec that loads");
        compile::compile(&sources, &by_name, &config).expect("a spec that compiles")
    }

    /// Asked of a step that changes `v`, `[A]_v` reads what `A` does, and not each variable of `v` to find one that changes.
    #[test]
    fn a_property_of_steps_reads_only_its_action() {
        let dir = File::new(env!("CARGO_MANIFEST_DIR")).join("tests/checks");
        let p = load(&dir.join("Boxes.tla"), &dir.join("Boxes.Grows.cfg"));
        let memory = Memory::new(&p, &mut Worker::new(&p), p.next, &vec![0; p.vars.len()]);
        let steps = &memory.tests[Kind::Step as usize].pieces;
        let n = small(p.vars.iter().position(|v| v == "n").expect("a variable"));
        assert!(p.vars.len() > 1 && steps.len() == 1);
        assert_eq!((&steps[0].vars, &steps[0].nexts), (&Vars::one(n), &Vars::one(n)));
        assert_eq!(steps[0].when, (0..small(p.vars.len())).fold(0, |all, v| all | bit(v)));
    }

    fn all_hold(p: &Program, w: &mut Worker, named: &[crate::program::Named]) -> Out<bool> {
        for (_, root) in named {
            if !p.holds(w, *root)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Explores up to `most` states breadth first, and asks both ways for the steps of each, and whether
    /// the conditions hold. What is wrong with the spec is left to the search: a state that breaks a
    /// condition, and one whose evaluation fails, goes no further. `by_element` has every action that can be remembered
    /// by element done so from the start, and not only once few of its answers are known.
    #[expect(clippy::too_many_lines, reason = "one state after the other, each asked both ways")]
    fn compare(p: &Program, most: u32, at: &str, by_element: bool, reached: &mut Reached) {
        let w = &mut Worker::new(p);
        let order = Memory::new(p, w, p.next, &vec![0; p.vars.len()]).order(p.vars.len());
        let states = States::new(&order, false, 1);
        let lately = &mut Lately::new();
        let mut first = Vec::new();
        p.initial(w, p.init, &mut |w| {
            first.push(w.state.clone());
            Ok(false)
        })
        .expect("initial states");
        for state in first {
            let key = states.key(lately, &state);
            let keys = states.room(1);
            let (_, new) = states.add(&keys, key, crate::states::NONE, None, None);
            states.done(usize::from(!new));
        }
        let Some(next) = p.next else { return };
        limit::FORGOTTEN.set(0);
        limit::BY_ELEMENT.set(0);
        limit::PASSED_OVER.set(0);
        let memory = &mut Memory::new(p, w, p.next, states.places());
        if by_element {
            if memory.actions.iter().all(|a| a.by.is_none()) {
                return;
            }
            memory.actions.iter_mut().for_each(|a| a.by_element = a.by.is_some());
            memory.wholes.iter_mut().for_each(|w| w.off = true);
        }
        // Two that take turns and tell each other what they work out, as threads do.
        let mut asking = Talk::among(2).into_iter().map(|talk| {
            let mut memory = Memory::new(p, w, None, states.places());
            memory.listen(talk);
            memory
        });
        let mut asking: Vec<Memory> = asking.by_ref().collect();
        let (tags, roots) = (tags(p, w), literals(p));
        // What plain evaluation says that the search said wrongly: an error counts only for the conditions that it can answer.
        let mut said: Vec<(usize, Out<bool>, bool)> = Vec::new();
        let (mut state, mut near) = (Vec::new(), Path::default());
        let mut n = 0;
        // The search stops at a state that breaks an invariant: what holds after one is never asked.
        let mut broken: HashSet<u32> = HashSet::new();
        for first in 0..states.len() {
            w.state = states.state(first);
            if !matches!(all_hold(p, w, &p.invariants), Ok(true)) {
                broken.insert(first);
            }
        }
        while n < states.len() && n < most {
            if broken.contains(&n) {
                n += 1;
                continue;
            }
            states.get(n, &mut state, &mut near);
            w.state.clone_from(&state);
            let mut remembered: Vec<Vec<Val>> = Vec::new();
            let mut here = Here { states: &states, lately, near: &near };
            let (mut wrong_keys, mut steps_tags) = (Vec::new(), Vec::new());
            let done = memory.steps(p, w, &mut here, &mut |w, step| {
                assert_eq!(w.state, state, "{at}: the state is another one after a step");
                let mut to = w.state.clone();
                for &(place, row) in step.rows {
                    states.put_row(place, row, &mut to);
                }
                for (i, (a, b)) in state.iter().zip(&to).enumerate() {
                    assert!(a == b || step.changed & bit(small(i)) != 0, "{at}: `{}` changed and isn't said to", p.vars[i]);
                }
                wrong_keys.push((step.key, to.clone(), step.changed));
                steps_tags.push(step.tags);
                remembered.push(to);
                Ok(())
            });
            for (key, to, _) in &wrong_keys {
                assert_eq!(*key, states.key(lately, to), "{at}: a step with the key of another state");
            }
            w.state.clone_from(&state);
            let mut plain: Vec<Vec<Val>> = Vec::new();
            let plainly = p.steps(w, next, &mut |w| {
                plain.push(w.next.clone());
                Ok(false)
            });
            if plainly.is_err() {
                assert!(done.is_err(), "{at}: state {n}: only plain evaluation fails: {:?}", plainly.err());
                reached.failed += usize::from(memory.actions.iter().any(|a| a.by_element && !a.plain));
                n += 1;
                continue;
            }
            assert!(done.is_ok(), "{at}: state {n}: only the remembering way fails: {:?}", done.err());
            let show = |all: &[Vec<Val>]| all.iter().map(|s| s.iter().map(|&v| p.values.show(v)).collect::<Vec<_>>()).collect::<Vec<_>>();
            remembered.sort_unstable_by_key(|s| s.iter().map(|v| v.0).collect::<Vec<_>>());
            plain.sort_unstable_by_key(|s| s.iter().map(|v| v.0).collect::<Vec<_>>());
            assert!(
                remembered == plain,
                "{at}: state {n} {:?}\nremembered {:?}\nplain {:?}",
                show(&[state.clone()]),
                show(&remembered),
                show(&plain)
            );
            if done.is_err() {
                memory.lose_tags();
            }
            for (i, tag) in tags.iter().enumerate() {
                // A step that stays is none that changes a variable, and two may lead to one state.
                let by =
                    |to: &Vec<Val>| wrong_keys.iter().zip(&steps_tags).any(|(k, tags)| k.1 == *to && *to != state && tags >> i & 1 == 1);
                w.state.clone_from(&state);
                let guard = tag.guard.map_or(Ok(true), |guard| p.holds(w, guard));
                let can = wrong_keys.iter().any(|k| by(&k.1));
                if let Ok(guard) = guard {
                    let root = |id: NodeId| roots.iter().find(|l| l.0.id == id).expect("it is asked").0;
                    said.push((i, p.holds(w, root(p.fair[&tag.taken])), guard && can));
                    for (_, to, _) in &wrong_keys {
                        w.state.clone_from(&state);
                        w.next.clone_from(to);
                        said.push((i, p.holds(w, root(tag.taken)), guard && by(to)));
                    }
                }
            }
            if !p.temporal.is_empty() {
                let to: Vec<Vec<Val>> = wrong_keys.iter().map(|k| k.1.clone()).collect();
                compare_literals(p, w, &mut asking[n as usize % 2], &state, &to, at, reached);
            }
            for (key, to, changed) in wrong_keys {
                let changed_to = &to;
                w.state.clone_from(changed_to);
                let constrained = all_hold(p, w, &p.constraints);
                if !p.constraints.is_empty() && memory.hold(p, w, Kind::Constraint, changed) {
                    assert!(matches!(constrained, Ok(true)), "{at}: state {n}: a constraint is remembered to hold");
                }
                let mut in_model = matches!(constrained, Ok(true));
                w.state.clone_from(&state);
                w.next.clone_from(&to);
                for (kind, named) in [(Kind::ActionConstraint, &p.action_constraints), (Kind::Step, &p.steps)] {
                    if named.is_empty() {
                        continue;
                    }
                    let is = all_hold(p, w, named);
                    if memory.hold(p, w, kind, changed) {
                        assert!(matches!(is, Ok(true)), "{at}: state {n}: {kind:?} is remembered to hold");
                    }
                    in_model &= kind == Kind::Step || matches!(is, Ok(true));
                }
                if !in_model {
                    continue;
                }
                let keys = states.room(1);
                let (number, new) = states.add(&keys, key, n, None, None);
                states.done(usize::from(!new));
                if new {
                    w.state.clone_from(&to);
                    let is = matches!(all_hold(p, w, &p.invariants), Ok(true));
                    assert!(is || !memory.hold(p, w, Kind::Invariant, changed), "{at}: state {n}: an invariant is remembered to hold");
                    if !is {
                        broken.insert(number);
                    }
                }
            }
            n += 1;
        }
        // Those that break an invariant aren't asked about.
        let numbers: Vec<u32> = (0..n.min(400)).filter(|n| !broken.contains(n)).collect();
        if !by_element {
            compare_own(p, w, &states, &numbers, at, reached);
        }
        let lost = memory.lost(p, &Kinds::new(&p.values, &states));
        let has_kinds = Kinds::new(&p.values, &states).are_known();
        for (i, is, said) in said {
            if !has_kinds || lost >> i & 1 == 1 {
                continue;
            }
            assert_eq!(is.map_err(|e| e.msg).expect("asking it is no error"), said, "{at}: what the search says of condition {i}");
            reached.tagged[0] += 1;
            reached.tagged[1] += usize::from(said);
        }
        reached.tagged[2] += (0..tags.len()).filter(|i| lost >> i & 1 == 1).count();
        reached.states += u64::from(n);
        reached.heard += asking.iter().filter_map(|m| m.talk.as_ref()).map(|talk| talk.heard).sum::<u64>();
        reached.forgotten += limit::FORGOTTEN.get();
        reached.plain += memory.actions.iter().filter(|a| a.plain).count();
        reached.apart += memory.live.iter().filter(|l| l.apart && l.pieces.len() > 1).count();
        reached.by_element += limit::BY_ELEMENT.get();
        reached.passed_over += limit::PASSED_OVER.get();
        reached.off += memory.wholes.iter().filter(|w| w.off).count();
        reached.again += memory.actions.iter().filter(|a| a.rests > u32::from(a.plain)).count();
        let tests = || memory.tests.iter();
        reached.again += tests().flat_map(|t| &t.pieces).filter(|t| t.rests > u32::from(t.plain)).count();
        reached.again += memory.wholes.iter().chain(tests().flat_map(|t| &t.wholes)).filter(|w| w.rests > u32::from(w.off)).count();
    }

    /// Limits from the real ones down to ones that a spec of a few states passes many times.
    const TRIED: [Limits; 4] = [
        LIMITS,
        Limits { live: 1 << 5, piece: 1 << 6, most: 1 << 13, made: 1 << 6, rest: 1 << 6 },
        Limits { live: 1 << 2, piece: 1 << 3, most: 1 << 10, made: 2, rest: 1 << 3 },
        Limits { live: 1, piece: 1, most: 1 << 6, made: 1, rest: 1 },
    ];

    /// A piece is found again by what it read, so it may not matter how often it read it.
    #[test]
    fn each_place_is_noted_once() {
        let mut notes = Notes::default();
        for _ in 0..3 {
            for var in 0..100 {
                notes.read(var, false, Part::Whole, TRUE);
                notes.read(var, true, Part::Len, FALSE);
            }
            let places: Vec<_> = notes.reads.iter().map(|r| (r.0.var, r.0.next)).collect();
            assert_eq!(places, (0..100).flat_map(|var| [(var, false), (var, true)]).collect::<Vec<_>>());
        }
        notes.forget_reads();
        notes.read(7, false, Part::Whole, TRUE);
        assert_eq!(notes.reads.len(), 1);
    }

    /// The first two ways on from a node are in it, and only for more is there an edge. Ways that say the same of a condition end
    /// in one node.
    #[test]
    fn two_ways_need_no_edges() {
        let dir = File::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs");
        let p = load(&dir.join("JobLease.tla"), &dir.join("JobLease.cfg"));
        let mut memory = Memory::new(&p, &mut Worker::new(&p), p.next, &vec![0; p.vars.len()]);
        let root = memory.bud();
        let ways =
            [[TRUE, TRUE, TRUE], [TRUE, FALSE, TRUE], [FALSE, TRUE, TRUE], [TRUE, TRUE, FALSE], [TRUE, TRUE, ABSENT], [ABSENT, TRUE, TRUE]];
        let leaf = |i: u32| if i < 2 { HOLDS } else { (i, i + 1) };
        for (i, way) in (0..).zip(ways) {
            memory.way = (0..).zip(way).collect();
            assert!(memory.learn(0, root, leaf(i)));
            assert_eq!(memory.edges.len(), (i as usize).saturating_sub(3), "one edge for each third way on from a node");
        }
        let end = |way: [Val; 3]| way.iter().try_fold(root, |node, &v| memory.after(node, v)).expect("a way that was learned");
        for (i, way) in (0..).zip(ways) {
            let (from, to) = leaf(i);
            assert_eq!(memory.twigs[end(way) as usize], Twig::Leaf(from, to));
        }
        assert_eq!(end(ways[0]), end(ways[1]));
        assert_eq!(memory.after(root, UNSET), None);
    }

    /// What one thread has worked out the others needn't, until they are told more than they look up.
    #[test]
    fn what_is_told_is_not_worked_out_again() {
        let dir = File::new(env!("CARGO_MANIFEST_DIR")).join("tests/checks");
        let p = load(&dir.join("Mail.tla"), &dir.join("Mail.fair.cfg"));
        let w = &mut Worker::new(&p);
        let mut first = Vec::new();
        p.initial(w, p.init, &mut |w| {
            first.push(w.state.clone());
            Ok(false)
        })
        .expect("initial states");
        let mut missed = |told: bool| {
            let mut all = [(); 2].map(|()| Memory::new(&p, w, None, &vec![0; p.vars.len()]));
            if told {
                all.iter_mut().zip(Talk::among(2)).for_each(|(m, talk)| m.listen(talk));
            }
            all.map(|mut m| {
                compare_literals(&p, w, &mut m, &first[0], &[], "told", &mut Reached::default());
                let heard = m.talk.as_ref().map_or(0, |talk| talk.heard);
                let missed = m.literals.iter().map(|l| u64::from(l.missed)).sum::<u64>();
                // Kept, so that the other can still tell it.
                (missed, heard, m)
            })
            .map(|(missed, heard, _)| (missed, heard))
        };
        let [(alone, 0), (again, 0)] = missed(false) else { panic!("none was told anything") };
        assert!(alone > 0 && alone == again);
        assert_eq!(missed(true), [(alone, 0), (0, alone)]);

        let mut m = Memory::new(&p, w, None, &vec![0; p.vars.len()]);
        m.set_literals(&p, &[(Root { id: 0, frame: 0 }, false)], None, &[]);
        let [mine, other] = <[Talk; 2]>::try_from(Talk::among(2)).ok().expect("two");
        m.listen(mine);
        let place = Place { var: 0, next: false, part: Part::Whole };
        for n in 0..=small(usize::try_from(TOLD).expect("few")) {
            let answer = Arc::new(Answer { literal: 0, reads: vec![(place, Val(n))], holds: true });
            other.others[0].send(answer).expect("it listens");
        }
        assert!(m.hear() && m.talk.is_none());
    }

    /// Choices that only checks follow are remembered way by way: a tick, and three things that each process does. Not
    /// after a test or a `LET`, nor before a check of the current state, nor into many ways.
    #[test]
    fn choices_that_only_checks_follow_are_split() {
        let dir = File::new(env!("CARGO_MANIFEST_DIR")).join("tests/checks");
        for (config, pieces) in [
            ("Checked.cfg", 7),
            ("Checked.fails.cfg", 7),
            ("Checked.before.cfg", 1),
            ("Checked.let.cfg", 1),
            ("Checked.now.cfg", 1),
            ("Checked.many.cfg", 1),
        ] {
            let p = load(&dir.join("Checked.tla"), &dir.join(config));
            let memory = Memory::new(&p, &mut Worker::new(&p), p.next, &vec![0; p.vars.len()]);
            assert_eq!(memory.actions.len(), pieces, "{config}");
        }
    }

    #[test]
    fn remembering_finds_the_steps_that_evaluating_does() {
        let dir = File::new(env!("CARGO_MANIFEST_DIR")).join("tests");
        let mut reached = Reached::default();
        for limits in TRIED {
            limit::NOW.set(limits);
            for (spec, cfg, most) in [
                ("JobLease", "JobLease", 10_000),
                ("JobLease", "JobLease.fenced", 8_000),
                ("JobLease", "JobLease.liveness", 500),
                ("ModelSwap", "ModelSwap", 100),
                ("Provenance", "Provenance", 4_000),
            ] {
                let (spec, cfg) = (dir.join(format!("specs/{spec}.tla")), dir.join(format!("specs/{cfg}.cfg")));
                compare(&load(&spec, &cfg), most, &format!("{} live {}", cfg.display(), limits.live), false, &mut reached);
            }
        }
        limit::NOW.set(LIMITS);
        let all = [reached.plain, reached.apart, reached.off, reached.again];
        assert!(reached.heard > 1000 && reached.forgotten > 0 && all.iter().chain(&reached.asked).all(|&n| n > 0), "{reached:?}");
    }

    /// The same on every small spec that TLC finds no error of evaluation in, and on those of `Taking` and
    /// `Checked` that have one.
    /// Not those that are checked in order, where nothing is remembered: what they read depends on what was evaluated before. Nor those that pick something else at random in each step.
    #[test]
    fn remembering_finds_the_steps_of_the_small_specs() {
        let dir = File::new(env!("CARGO_MANIFEST_DIR")).join("tests/checks");
        let table = std::fs::read_to_string(dir.join("expected.tsv")).expect("the answers");
        let (mut specs, mut reached, mut forced) = (0, Reached::default(), Reached::default());
        for line in table.lines().skip(1) {
            let row: Vec<&str> = line.split('\t').collect();
            let (config, name) = (row[0], row[0].split('.').next().expect("a name"));
            let again = name.starts_with("RandomOnce") && (row[1] != "0" || name.starts_with("RandomOnce.sets"));
            if again || (!["Taking", "Checked"].contains(&name) && !["0", "11", "12", "13"].contains(&row[1])) {
                continue;
            }
            let p = load(&dir.join(format!("{name}.tla")), &dir.join(config));
            if is_in_order(&p) {
                continue;
            }
            specs += 1;
            for limits in TRIED {
                limit::NOW.set(limits);
                compare(&p, 300, &format!("{config} live {}", limits.live), false, &mut reached);
            }
            // Those that are looked up together are soon looked up apart: only then is one done by element.
            for most in [LIMITS.most, 1 << 10, 1 << 8] {
                limit::NOW.set(Limits { live: 1, most, ..LIMITS });
                compare(&p, 300, &format!("{config} by element, at most {most}"), true, &mut forced);
            }
        }
        limit::NOW.set(LIMITS);
        assert!(specs > 80, "{specs}");
        assert!(reached.by_element > 0 && reached.passed_over > 0 && reached.asked[1] > 1000, "{reached:?}");
        assert!(reached.own[0] > 1000 && reached.own[1] > 1000 && reached.own[2] > 100, "{reached:?}");
        assert!(reached.tagged[0] > 1000 && reached.tagged[1] > 100 && reached.tagged[2] > 10, "{reached:?}");
        assert!(forced.by_element > reached.by_element && forced.failed > 0 && forced.forgotten > 0, "{forced:?}");
    }

    /// The same on other specs: `TLALA_DIFF` names a file of `spec config` lines, `TLALA_DIFF_STATES` how
    /// far to go in each. A spec that doesn't load or compile is named and passed over.
    #[test]
    #[ignore = "needs TLALA_DIFF"]
    fn remembering_on_the_specs_of_a_list() {
        let list = std::fs::read_to_string(std::env::var("TLALA_DIFF").expect("TLALA_DIFF")).expect("the list");
        let most = std::env::var("TLALA_DIFF_STATES").ok().and_then(|s| s.parse().ok()).unwrap_or(3_000);
        let mut failed = Vec::new();
        let mut reached = Reached::default();
        for line in list.lines() {
            let Some((spec, cfg)) = line.split_once('\t') else { continue };
            for limits in TRIED {
                limit::NOW.set(limits);
                let one = std::panic::catch_unwind(move || {
                    let mut reached = Reached::default();
                    compare(&load(File::new(spec), File::new(cfg)), most, &format!("{cfg} live {}", limits.live), false, &mut reached);
                    reached
                });
                let Ok(one) = one else {
                    failed.push(format!("{cfg} live {}", limits.live));
                    break;
                };
                reached.states += one.states;
                reached.forgotten += one.forgotten;
                reached.plain += one.plain;
                reached.apart += one.apart;
                reached.off += one.off;
                reached.again += one.again;
            }
            println!("done {cfg} {reached:?}");
        }
        println!("{reached:?}\nfailed: {failed:#?}");
    }
}
