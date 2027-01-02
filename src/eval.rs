//! Evaluates a [`Program`]: an expression to its value, and an action to the states it leads to.

#![expect(clippy::many_single_char_names, reason = "short names for the sets, functions and elements of short rules")]

use crate::lexer::small;
use crate::program::{Act, ActId, Arith, INPUTS, Input, Java, Lib, NodeId, Op, PassedOp, Program, Root};
use crate::recall::{self, CHANGED, Change, How, Memory, Notes, Part, SAME};
use crate::symmetry::Renaming;
use crate::value::{
    Data, EMPTY_SEQ, EMPTY_SET, FALSE, Fault, InTlc, Out, SUBSETS_OF, Sym, TRUE, UNSET, Val, Values, each_subset, fault, spec_fault,
};
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::ops::RangeInclusive;
use std::sync::{Arc, PoisonError};

/// An argument whose value couldn't be worked out, an error only if it is read, as in TLC: from here on, by its
/// number in [`Worker::failed`].
const FAILED: u32 = 0xf000_0000;
/// How many of them are kept apart. Past these, what failed can't be asked anything.
const FAILURES: usize = 0x07ff_ff00;

fn failed(v: Val) -> Option<usize> {
    let n = v.0.checked_sub(FAILED)? as usize;
    (n.is_multiple_of(2) && n / 2 <= FAILURES).then_some(n / 2)
}

/// A set as TLC has it: each part worked out once, also where it can't be written out.
#[derive(Clone, Debug)]
pub(crate) enum Held {
    Val(Val),
    /// The elements of a set that can't be put in order, as two can't be compared: `{1, "a"}`. TLC asks each whether it is
    /// the one, and fails once it needs the order.
    List(Arc<[Val]>),
    /// The elements of a set that pass a test, whose slot and frame these are.
    Filter(Arc<Held>, u32, NodeId, Frame),
    /// A `\cup`, `\cap` or `\`, the side that is asked first in front. The sides of a `\cup` may both be written out, if
    /// they can't be put in one order: messages of two sorts.
    Both(Op, Arc<Held>, Arc<Held>),
    /// `UNION {S, T}`.
    Union(Box<[Held]>),
    Subsets(Arc<Held>),
    Seqs(Arc<Held>),
    Functions(Val, Arc<Held>),
    Records(Val, Box<[Held]>),
    Product(Box<[Held]>),
}

/// Why two lists that can't be put in one order make no `\cup`.
const MIXED: &str = "the elements of this set can't be put in order: some can't be compared";

/// TLC keeps the parts of the set, and has no list of its elements.
const APART: u8 = 1;
/// It is a filter of one that is [`APART`].
const TEST: u8 = 2;
/// One of its parts is a [`TEST`], or it is.
const HAS_TEST: u8 = 4;
const DEEPEST_SET: u32 = 24;

/// What goes through a set: TLC asks more of some than of others.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Through {
    /// A loop, for which the two sides of a `\cup` needn't be in one order.
    Any,
    /// `CHOOSE`, which puts them in order first.
    Sorted,
    /// A filter that is written out.
    Written,
}

/// The most values that are gone through to write out a set that is held.
const CHOICES: usize = 1 << 20;

/// The sets that are the parts of one: their values, or what there is of them if one can't be written out.
type Parts = Result<Box<[Val]>, Box<[Held]>>;

/// The slots of a frame, and why those that failed did.
#[derive(Clone, Debug)]
pub(crate) struct Frame {
    slots: Arc<[Val]>,
    failed: Arc<[(usize, Arc<Fault>)]>,
}

impl Held {
    fn val(&self) -> Option<Val> {
        if let Held::Val(v) = *self { Some(v) } else { None }
    }

    /// The failure of what can't be written out, that keeps what it is.
    #[cold]
    fn fault<T>(self, msg: impl Into<String>) -> Out<T> {
        let mut e = Fault::new(msg);
        e.held = Some(Box::new(self));
        Err(e)
    }

    #[cold]
    fn unlisted<T>(self) -> Out<T> {
        self.fault("the elements of this set can't be listed: a part of it is infinite, or too large")
    }
}

/// What one thread keeps while it evaluates.
#[expect(clippy::struct_excessive_bools, reason = "each says something else of what is worked out")]
pub(crate) struct Worker {
    pub(crate) state: Vec<Val>,
    pub(crate) next: Vec<Val>,
    /// For a step, or an initial state, that is looked for: the value each variable must get, or [`UNSET`] for any. Empty
    /// where all are asked for.
    pub(crate) wanted: Vec<Val>,
    slots: Vec<Val>,
    /// Where the frame of the function being evaluated starts in `slots`.
    base: usize,
    /// Values on their way into a set or a sequence.
    stack: Vec<Val>,
    memo: Vec<Remembered>,
    /// What [`Program::part_of`] found.
    part: Val,
    /// For each memo, how often it was asked and how often it knew; then the same for when notes are taken.
    asked: Vec<(u32, u32)>,
    depth: u32,
    /// How many definitions of a filter it is going through, one inside the other.
    through: u32,
    /// Whether a loop over a filter of too many subsets to list goes through those between its bounds. Only in `Init`:
    /// anywhere else, what fails for being too large may be passed over for something else that is found, and going
    /// through it could take forever. And not [`early`](Worker::early).
    narrows: bool,
    /// Whether it works out `Init`, [`early`](Worker::early) or not. What is known there may come of what only it can work out.
    initial: bool,
    /// Why arguments that are in use failed.
    failed: Vec<Arc<Fault>>,
    /// Why the constant definitions that can't be written out have no value, by their number.
    constants: HashMap<u32, Arc<Fault>>,
    /// The constant definitions whose parts TLC keeps, by their number: nothing for one that is all there is of it.
    kept: HashMap<u32, Option<Held>>,
    /// The innermost named action being tried.
    pub(crate) named: ActId,
    /// Whether a step was of each action, by its number, as [`Worker::took`] notes it. Empty but in a search.
    pub(crate) taken: Vec<bool>,
    /// The [`Act::Named`]s and [`Act::Inside`]s that are gone through, with [`Program::coverage`].
    pub(crate) inside_of: Vec<ActId>,
    pub(crate) registers: Registers,
    random: u64,
    /// Whether `Print` and `PrintT` write nothing: what is worked out again has said it before.
    pub(crate) quiet: bool,
    /// Whether it works out once more what it has done, only to say more of it: that changes no file and runs no program.
    pub(crate) again: bool,
    /// Whether it takes steps for a simulation, in the order that TLC has them in.
    pub(crate) simulates: bool,
    /// What `TLCGet("level")` is: how deep the state is that a step is from, and 0 before the first step.
    pub(crate) level: u32,
    renaming: Option<Box<Renaming>>,
    /// What is noted for [`Memory`] while something is worked out.
    pub(crate) notes: Notes,
    pub(crate) memory: Option<Box<Memory>>,
    pub(crate) lately: Option<Box<crate::states::Lately>>,
}

/// What `TLCSet` sets and what `TLCGet` says of the check: with several workers in turn, the one that goes on has them.
#[derive(Clone, Default)]
pub(crate) struct Registers {
    /// The values of `TLCSet`, by their numbers or names.
    set: Vec<(Val, Val)>,
    /// None where no check has started.
    pub(crate) counts: Option<Counts>,
    /// Whether `TLCSet("exit", TRUE)` was done: the check stops before the next state.
    pub(crate) exit: bool,
    /// Whether `TLCSet("pause", TRUE)` waits: not where what the search did is worked out again.
    pub(crate) pauses: bool,
}

/// One of the actions of `Next`, with the values of the `\E`s around it by their slots.
#[derive(Clone)]
pub(crate) struct Choice {
    pub(crate) act: ActId,
    pub(crate) named: ActId,
    slots: Vec<(u32, Val)>,
}

/// How much of a check is done, as `TLCGet` says it.
#[derive(Clone, Copy)]
pub(crate) struct Counts {
    pub(crate) started: std::time::Instant,
    /// The states found whose steps weren't looked at yet.
    pub(crate) queue: u64,
    pub(crate) distinct: u64,
    pub(crate) generated: u64,
    /// The initial states among those that were generated.
    pub(crate) initial: u64,
    /// The deepest level with a state in it.
    pub(crate) diameter: u64,
    /// Whether random behaviors are looked at: then only the time counts.
    pub(crate) simulates: bool,
}

impl Counts {
    pub(crate) fn new(started: std::time::Instant) -> Self {
        Self { started, queue: 0, distinct: 0, generated: 0, initial: 0, diameter: 1, simulates: false }
    }

    /// The number that has a name of its own in `TLCGet`.
    fn named(&self, name: &str) -> Option<u64> {
        Some(match name {
            "queue" => self.queue,
            "distinct" => self.distinct,
            "generated" => self.generated,
            "diameter" => self.diameter,
            "duration" => self.started.elapsed().as_secs(),
            _ => return None,
        })
    }

    /// `TLCGet("stats")`, where TLC cuts a number that is too large.
    fn all(&self, vals: &Values) -> Out<Val> {
        let of = |name: &str| self.named(name).unwrap_or(0);
        let numbers = ["queue", "distinct", "generated", "diameter", "duration"].map(|name| (name, of(name)));
        let fields: Vec<(Val, Val)> = numbers
            .into_iter()
            .chain([("initial", self.initial), ("worker", 0)])
            .map(|(name, n)| (vals.str(name), vals.int(i32::try_from(n).unwrap_or(i32::MAX))))
            .collect();
        vals.fun_of(&fields)
    }
}

#[derive(Clone, Copy)]
struct Remembered {
    memo: u32,
    /// What it was noted in, or 0: see [`Program::noted_in`].
    noted: u64,
    inputs: [Val; INPUTS],
    value: Val,
}

/// What the name of a register starts with.
const NAMED: &str = "s:";

/// `TLCSet("pause", TRUE)`: waits for a byte on the standard input, or its end.
fn pause() -> Out<()> {
    use std::io::{Read, Write};
    println!("Press enter to resume model checking.");
    match std::io::stdout().flush().and_then(|()| std::io::stdin().read(&mut [0])) {
        Ok(_) => Ok(()),
        Err(e) => fault(format!("the check can't wait for a key: {e}")),
    }
}

/// How many answers a thread remembers.
const REMEMBERED: usize = 1 << 15;
/// The most calls inside each other; each takes some of the thread's stack.
const DEEPEST: u32 = 60_000;
/// The most definitions of a filter that are gone through inside each other: one may go through itself.
const THROUGH: u32 = 64;

/// What is left to do of an action once a part of it is done.
struct Rest<'a> {
    act: Todo<'a>,
    then: Option<&'a Rest<'a>>,
}

#[derive(Clone, Copy)]
enum Todo<'a> {
    /// The rest of an [`Act::All`], from this one on.
    All(ActId, usize),
    /// These, one after the other.
    These(&'a [ActId]),
    /// What follows an [`Act::Call`], in the frame that starts here.
    Return(usize),
}

/// Is given each state that an action leads to, in [`Worker::next`]; says whether to stop.
type Found<'a> = dyn FnMut(&mut Worker) -> Out<bool> + 'a;

impl Worker {
    /// Notes that there is a step of the action that was tried last.
    #[inline]
    pub(crate) fn took(&mut self) {
        if let Some(taken) = self.taken.get_mut(self.named as usize) {
            *taken = true;
        }
    }

    /// Has what is picked at random follow from `seed`.
    pub(crate) fn seed(&mut self, seed: i64) {
        // It must not be 0.
        self.random = (self.random ^ seed.cast_unsigned()).max(1);
    }

    pub(crate) fn new(p: &Program) -> Self {
        Self {
            state: vec![UNSET; p.vars.len()],
            next: vec![UNSET; p.vars.len()],
            wanted: Vec::new(),
            slots: Vec::new(),
            base: 0,
            stack: Vec::new(),
            memo: Vec::new(),
            part: UNSET,
            asked: vec![(0, 0); 2 * p.memos.len()],
            depth: 0,
            through: 0,
            narrows: false,
            initial: false,
            failed: Vec::new(),
            constants: HashMap::new(),
            kept: HashMap::new(),
            named: ActId::MAX,
            taken: Vec::new(),
            inside_of: Vec::new(),
            registers: Registers::default(),
            random: 0x9E37_79B9_7F4A_7C15,
            quiet: false,
            again: false,
            simulates: false,
            level: 0,
            renaming: None,
            notes: Notes::default(),
            memory: None,
            lately: None,
        }
    }

    /// The value that is looked for in a variable.
    fn wants(&self, var: u32) -> Option<Val> {
        self.wanted.get(var as usize).copied().filter(|&v| v != UNSET)
    }

    fn slot(&self, s: u32) -> Val {
        self.slots[self.base + s as usize]
    }

    fn put(&mut self, s: u32, v: Val) {
        let at = self.base + s as usize;
        self.slots[at] = v;
    }

    /// Keeps why something failed: the value that stands for it in a slot.
    #[cold]
    fn fail(&mut self, e: Fault) -> Val {
        let i = self.failed.len().min(FAILURES);
        if i < FAILURES {
            self.failed.push(Arc::new(e));
        }
        Val(FAILED + 2 * small(i))
    }

    /// Empties the slot of a definition that is worked out anew, and lets go of why it failed the last time.
    fn forget(&mut self, slot: u32) {
        if failed(self.slot(slot)).is_some_and(|i| i + 1 == self.failed.len()) {
            self.failed.pop();
        }
        self.put(slot, UNSET);
    }

    /// Why what [`fail`](Self::fail) numbered so failed.
    #[cold]
    #[expect(clippy::unnecessary_box_returns, reason = "a fault is kept in a box, so that a result is small")]
    fn why(&self, i: usize) -> Box<Fault> {
        self.failed.get(i).map_or_else(|| Fault::new("an argument failed"), |e| Box::new((**e).clone()))
    }

    /// Does what may not be needed, and whose failure is no error unless it is.
    fn early<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let before = std::mem::replace(&mut self.narrows, false);
        let done = f(self);
        self.narrows = before;
        done
    }

    /// Where the stack and the noted changes end, to go [`back`](Self::back) to when an error is caught.
    fn mark(&self) -> (usize, usize) {
        (self.stack.len(), self.notes.changes.len())
    }

    /// Takes off what was being worked out when it failed, so that it is no part of what goes on.
    fn back(&mut self, (stack, changes): (usize, usize)) {
        self.stack.truncate(stack);
        self.notes.changes.truncate(changes);
    }

    fn enter(&mut self, frame: u32) {
        self.base = 0;
        self.stack.clear();
        self.depth = 0;
        self.through = 0;
        self.narrows = false;
        self.initial = false;
        self.failed.clear();
        self.slots.clear();
        self.slots.resize(frame as usize, UNSET);
    }
}

impl Program {
    /// The value of a root expression in the worker's state, and of its primes in the next one.
    pub(crate) fn value(&self, w: &mut Worker, root: Root) -> Out<Val> {
        w.enter(root.frame);
        let v = self.eval(w, root.id)?;
        self.values.full(v).or(Ok(v))
    }

    fn variable(&self, v: u32) -> &str {
        self.vars.get(v as usize).map_or("a variable of an instance", String::as_str)
    }

    /// The elements of the set that `root` gives, in TLC's order if there is one.
    pub(crate) fn elements(&self, w: &mut Worker, root: Root) -> Out<Vec<Val>> {
        w.enter(root.frame);
        let set = self.operand(w, root.id)?;
        if set.val().is_some() || self.is_listed(&set) || !self.can_list(&set) {
            let set = self.written(w, set)?;
            return Ok(self.values.elems(set)?.to_vec());
        }
        let mut all = Vec::new();
        self.each_held(w, &set, &mut |p, _, v| {
            all.push(p.values.full(v)?);
            Ok(false)
        })?;
        let mut had = std::collections::HashSet::new();
        all.retain(|&v| had.insert(v));
        Ok(all)
    }

    pub(crate) fn holds(&self, w: &mut Worker, root: Root) -> Out<bool> {
        w.enter(root.frame);
        self.test(w, root.id)
    }

    /// Gives `found` each state that the `Init` in `root` allows, in the worker's state.
    pub(crate) fn initial(&self, w: &mut Worker, root: Root, found: &mut Found) -> Out<()> {
        w.enter(root.frame);
        w.state.fill(UNSET);
        w.narrows = true;
        w.initial = true;
        self.act::<true>(w, root.id, None, &mut |w| {
            self.whole::<true>(w)?;
            found(w)
        })
        .map(drop)
    }

    /// Gives `found` each step from the worker's state, in its next one.
    pub(crate) fn steps(&self, w: &mut Worker, root: Root, found: &mut Found) -> Out<()> {
        w.enter(root.frame);
        w.next.fill(UNSET);
        w.named = ActId::MAX;
        self.act::<false>(w, root.id, None, &mut |w| {
            self.whole::<false>(w)?;
            found(w)
        })
        .map(drop)
    }

    /// The actions that TLC takes `Next` apart into before the first state, in its order.
    pub(crate) fn choices(&self, root: Root) -> Vec<Choice> {
        // One of its own: a definition that fails here, for want of a state, has a value later.
        let w = &mut Worker::new(self);
        w.simulates = true;
        w.enter(root.frame);
        let mut all = Vec::new();
        self.take_apart(w, root.id, &Choice { act: root.id, named: ActId::MAX, slots: Vec::new() }, &mut all);
        all
    }

    fn take_apart(&self, w: &mut Worker, a: ActId, around: &Choice, all: &mut Vec<Choice>) {
        match &self.acts[a as usize] {
            Act::Any(any) if self.apart.contains(&a) => any.iter().for_each(|&a| self.take_apart(w, a, around, all)),
            Act::Exists(first, sets, body) if self.apart.contains(&a) => {
                let before = all.len();
                let done = self.nest_steps(w, sets, *first, &mut |p, w| {
                    let mut inside = around.clone();
                    inside.slots.extend((0..sets.len()).map(|i| first + small(i)).map(|s| (s, w.slot(s))));
                    p.take_apart(w, *body, &inside, all);
                    Ok(false)
                });
                // As in TLC, one whose sets can't be listed yet is one action.
                if done.is_err() {
                    all.truncate(before);
                    all.push(Choice { act: a, ..around.clone() });
                }
            }
            Act::Let(slot, body) => {
                w.put(*slot, UNSET);
                self.take_apart(w, *body, around, all);
            }
            Act::Named(_, _, body) if self.apart.contains(&a) => self.take_apart(w, *body, &Choice { named: a, ..around.clone() }, all),
            _ => all.push(Choice { act: a, ..around.clone() }),
        }
    }

    /// Gives `found` each step from the worker's state that is one of `choice`, a part of the `Next` in `root`.
    pub(crate) fn steps_of_choice(&self, w: &mut Worker, root: Root, choice: &Choice, found: &mut Found) -> Out<()> {
        w.enter(root.frame);
        w.next.fill(UNSET);
        for &(slot, v) in &choice.slots {
            w.put(slot, v);
        }
        w.named = choice.named;
        w.inside_of.clear();
        self.act::<false>(w, choice.act, None, &mut |w| {
            self.whole::<false>(w)?;
            found(w)
        })
        .map(drop)
    }

    /// Fails if `Init`, or the action that was just done, gave a variable no value.
    fn whole<const INIT: bool>(&self, w: &Worker) -> Out<()> {
        let vals = if INIT { &w.state } else { &w.next };
        match vals.iter().position(|&v| v == UNSET) {
            Some(v) => Err(self.says_nothing::<INIT>(w.named, &self.vars[v])),
            None => Ok(()),
        }
    }

    #[cold]
    #[expect(clippy::unnecessary_box_returns, reason = "a fault is kept in a box, so that a result is small")]
    fn says_nothing<const INIT: bool>(&self, named: ActId, var: &str) -> Box<Fault> {
        let (what, at) = match (self.acts.get(named as usize), self.defined.get(&named)) {
            _ if INIT => (&self.init_is.0, self.init_is.1),
            (Some(Act::Named(name, ..)), Some(&(def, _))) => (name, def),
            _ => (&self.next_is.0, self.next_is.1),
        };
        let how =
            if INIT { "a first state has a value for each".to_owned() } else { format!("if it stays as it is, say `UNCHANGED {var}`") };
        let mut e = Fault::new(format!("{what} says nothing about the variable `{var}`: {how}"));
        e.at = Some(at);
        e
    }

    /// The state that stands for all that are the same as `state` but for the names of model values.
    pub(crate) fn stands_for(&self, w: &mut Worker, state: &[Val]) -> Out<Vec<Val>> {
        let renaming = w.renaming.get_or_insert_with(|| Box::new(Renaming::new(self.symmetry.len())));
        renaming.stands_for(&self.values, &self.symmetry, &self.order, state)
    }

    /// The arguments that a named action has now, for a counterexample.
    pub(crate) fn arguments(&self, w: &mut Worker, args: &[(String, NodeId)]) -> Vec<(String, Val)> {
        let mark = w.mark();
        let mut value = |n| self.eval(w, n).inspect_err(|_| w.back(mark)).ok();
        args.iter().filter_map(|(name, n)| Some((name.clone(), value(*n)?))).collect()
    }

    /// The failure `e` of the node, or of a part of it. What it holds is the node's own set only if the node made
    /// it, or has the value of that part.
    #[cold]
    #[expect(clippy::unnecessary_box_returns, reason = "a fault is kept in a box, so that a result is small")]
    fn place(&self, n: NodeId, mut e: Box<Fault>) -> Box<Fault> {
        let own = match self.nodes[n as usize].op {
            op if makes_sets(op) => e.fresh,
            op => gives_its_part(op),
        };
        e.in_tlc = self.in_tlc(n, &e);
        if !own {
            e = only_failed(e);
        }
        e.fresh = false;
        e.at.get_or_insert(self.places[n as usize]);
        e
    }

    /// What is known of TLC where `e` is why the node `n` fails.
    #[cold]
    fn in_tlc(&self, n: NodeId, e: &Fault) -> InTlc {
        match (e.in_tlc, self.nodes[n as usize].op) {
            (InTlc::Unsure, _) => InTlc::Unsure,
            // TLC keeps a function that uses itself as it is, and works out what it is applied to.
            (_, Op::Function(_)) if self.by_itself.contains(&n) => InTlc::Unsure,
            (known, Op::SetOf | Op::SeqOf | Op::RecordOf(_)) => known,
            (_, op) if makes_sets(op) || matches!(op, Op::Function(_)) => InTlc::FailsWhole,
            (InTlc::FailsWhole, op) if !gives_its_part(op) => InTlc::Unsure,
            (known, _) => known,
        }
    }

    /// The part of an [`Op::Early`] that has its value: the second if the first fails in TLC too. Any other failure is
    /// left to whatever asks for the first.
    fn early_part(&self, w: &mut Worker, i: u32, kids: &[NodeId]) -> NodeId {
        let known = &self.early_fails[i as usize];
        let fails = known.get().copied().unwrap_or_else(|| {
            let mark = w.mark();
            let fails = match w.early(|w| self.eval(w, kids[0])) {
                Ok(_) => false,
                Err(e) => {
                    w.back(mark);
                    e.held.is_none() && e.in_tlc != InTlc::Unsure
                }
            };
            *known.get_or_init(|| fails)
        });
        kids[usize::from(fails)]
    }

    fn eval(&self, w: &mut Worker, n: NodeId) -> Out<Val> {
        match self.nodes[n as usize].op {
            Op::Const(v) => Ok(v),
            Op::Slot(s) => {
                let v = w.slot(s);
                match failed(v) {
                    Some(i) => Err(w.why(i)),
                    None => Ok(v),
                }
            }
            Op::Var(v) if w.state[v as usize] != UNSET => {
                let is = w.state[v as usize];
                if w.notes.on {
                    w.notes.read(v, false, Part::Whole, is);
                }
                Ok(is)
            }
            Op::Prime(v) if w.next[v as usize] != UNSET => {
                if w.notes.on {
                    self.next_value(w, v)
                } else {
                    Ok(w.next[v as usize])
                }
            }
            op => self.work(w, n, op).map_err(|e| self.place(n, e)),
        }
    }

    fn test(&self, w: &mut Worker, n: NodeId) -> Out<bool> {
        let v = self.eval(w, n).map_err(only_failed)?;
        match v {
            TRUE => Ok(true),
            FALSE => Ok(false),
            v => Err(self.place(n, Fault::of_spec(format!("expected TRUE or FALSE, found {}", self.values.show(v))))),
        }
    }

    #[expect(clippy::too_many_lines, reason = "an arm for each kind of node")]
    fn work(&self, w: &mut Worker, n: NodeId, op: Op) -> Out<Val> {
        let kids = self.kids(n);
        let vals = &self.values;
        Ok(match op {
            Op::Const(v) => v,
            Op::Slot(s) => w.slot(s),
            Op::Lazy(s) => {
                let known = w.slot(s);
                if let Some(i) = failed(known) {
                    return Err(w.why(i));
                }
                if known != UNSET {
                    return Ok(known);
                }
                match self.eval(w, kids[0]) {
                    Ok(v) => {
                        w.put(s, v);
                        v
                    }
                    Err(e) => {
                        // What can still be asked is kept as well: it may take as long to make again.
                        if e.held.is_some() {
                            let v = w.fail((*e).clone());
                            w.put(s, v);
                        }
                        return Err(e);
                    }
                }
            }
            Op::Var(v) => return fault(format!("the variable `{}` has no value yet", self.variable(v))),
            Op::Prime(v) => return fault(format!("`{}'` has no value yet", self.variable(v))),
            Op::Once(i) => {
                if let Some(&v) = self.once[i as usize].get() {
                    return Ok(v);
                }
                if let Some(e) = w.constants.get(&i) {
                    return Err(Box::new((**e).clone()));
                }
                match self.eval(w, kids[0]) {
                    Ok(v) => *self.once[i as usize].get_or_init(|| v),
                    Err(e) => {
                        if e.held.is_some() {
                            w.constants.insert(i, Arc::new((*e).clone()));
                        }
                        return Err(e);
                    }
                }
            }
            Op::Early(i) => {
                let part = self.early_part(w, i, kids);
                return self.eval(w, part);
            }
            Op::OnceEach(i) => {
                let by = kids[1..].iter().map(|&k| self.eval(w, k)).collect::<Out<Box<[Val]>>>()?;
                let known = || self.once_each[i as usize].lock().unwrap_or_else(PoisonError::into_inner);
                if let Some(&v) = known().get(&by) {
                    return Ok(v);
                }
                // What fails with nothing to tell apart is kept as `Once` keeps it, under numbers that `Once` doesn't use.
                let failed = by.is_empty().then_some(!i);
                if let Some(e) = failed.and_then(|f| w.constants.get(&f)) {
                    return Err(Box::new((**e).clone()));
                }
                // Another thread may have come first: its value is the one. The part may ask for this same node of others.
                match self.eval(w, kids[0]) {
                    Ok(v) => *known().entry(by).or_insert(v),
                    Err(e) => {
                        if let Some(f) = failed.filter(|_| e.held.is_some()) {
                            w.constants.insert(f, Arc::new((*e).clone()));
                        }
                        return Err(e);
                    }
                }
            }
            Op::Memo(m) => return self.remembered(w, m, kids[0]),
            Op::Let(s) => {
                w.forget(s);
                return self.eval(w, kids[0]);
            }
            Op::Call(f) => return self.call(w, f, kids, false),
            Op::CallSelf(f) => return self.call(w, f, kids, true),
            Op::Pass(i) => {
                let from = w.slots.len();
                self.given(w, kids);
                // Why one failed is kept only as long as the call that it is an argument of.
                let captured = w.slots.drain(from..).map(|v| if failed(v).is_some() { Val(FAILED + 2 * small(FAILURES)) } else { v });
                let all: Vec<Val> = std::iter::once(vals.int(i32::try_from(i).unwrap_or(i32::MAX))).chain(captured).collect();
                return Ok(vals.seq(&all));
            }
            Op::Passed => {
                let of = self.eval(w, kids[0])?;
                return self.use_passed(w, of, &kids[1..]);
            }
            Op::InDomain => {
                let (x, dom) = (self.eval(w, kids[1])?, self.eval(w, kids[2])?);
                if !vals.contains(dom, x)? {
                    return fault(format!("{} isn't in the domain of the function applied to it, {}", vals.show(x), vals.show(dom)));
                }
                return self.eval(w, kids[0]);
            }
            Op::And => {
                for &k in kids {
                    if !self.test(w, k)? {
                        return Ok(FALSE);
                    }
                }
                TRUE
            }
            Op::Or => {
                for &k in kids {
                    if self.test(w, k)? {
                        return Ok(TRUE);
                    }
                }
                FALSE
            }
            Op::Not => Val::bool(!self.test(w, kids[0])?),
            Op::Implies => Val::bool(!self.test(w, kids[0])? || self.test(w, kids[1])?),
            Op::Iff => Val::bool(self.test(w, kids[0])? == self.test(w, kids[1])?),
            Op::Eq | Op::Same if w.notes.on && self.unchanged(w, op, kids)? => w.part,
            Op::Eq if w.notes.on && w.notes.next && self.next_is(w, kids)? => w.part,
            Op::Same => Val::bool(self.eval(w, kids[0])? == self.eval(w, kids[1])?),
            Op::Eq => {
                let (a, b) = (self.eval(w, kids[0])?, self.eval(w, kids[1])?);
                Val::bool(vals.eq(a, b)?)
            }
            Op::If => {
                let which = if self.test(w, kids[0])? { 1 } else { 2 };
                return self.eval(w, kids[which]);
            }
            Op::Case(other) => {
                for arm in kids.as_chunks::<2>().0 {
                    if self.test(w, arm[0])? {
                        return self.eval(w, arm[1]);
                    }
                }
                if !other {
                    return spec_fault("no condition of this CASE holds, and it has no OTHER");
                }
                return self.eval(w, kids[kids.len() - 1]);
            }
            Op::Forall(s) => Val::bool(!self.nest(w, &kids[1..], s, &mut |p, w| Ok(!p.test(w, kids[0])?))?),
            Op::Exists(s) => Val::bool(self.nest(w, &kids[1..], s, &mut |p, w| p.test(w, kids[0]))?),
            Op::Choose(s) => {
                let mut chosen = UNSET;
                self.each_to(w, kids[1], Through::Sorted, &mut |p, w, v| {
                    w.put(s, v);
                    chosen = v;
                    p.test(w, kids[0])
                })?
                .then_some(chosen)
                .ok_or_else(|| Fault::of_spec("no value in the set of this CHOOSE satisfies it"))?
            }
            Op::Filter(s) => return self.filter(w, kids, s, None),
            Op::Map(s) => {
                let from = w.stack.len();
                self.nest(w, &kids[1..], s, &mut |p, w| {
                    let v = p.eval(w, kids[0])?;
                    w.stack.push(vals.full(v)?);
                    Ok(false)
                })
                .map_err(only_failed)?;
                self.set_of(w, from)?
            }
            Op::Function(s) => return self.function(w, kids, s),
            Op::SelectSeq(s) => {
                let seq = self.eval(w, kids[1])?;
                let from = w.stack.len();
                for &v in self.seq(seq)? {
                    w.put(s, v);
                    if self.test(w, kids[0])? {
                        w.stack.push(v);
                    }
                }
                let v = vals.seq(&w.stack[from..]);
                w.stack.truncate(from);
                v
            }
            Op::SortSeq(s) => {
                // An insertion sort: the order is the spec's, and may not be one.
                let seq = self.eval(w, kids[1])?;
                let mut all: Vec<Val> = Vec::new();
                for &v in self.seq(seq)? {
                    let mut at = all.len();
                    while at > 0 {
                        w.put(s, v);
                        w.put(s + 1, all[at - 1]);
                        if !self.test(w, kids[0])? {
                            break;
                        }
                        at -= 1;
                    }
                    all.insert(at, v);
                }
                vals.seq(&all)
            }
            Op::Apply | Op::Field(_) | Op::Domain | Op::Lib(Lib::Len) if w.notes.on && self.part_of(w, op, kids)? => w.part,
            Op::Apply => {
                let f = self.eval(w, kids[0])?;
                let x = self.eval(w, kids[1])?;
                return vals.apply(f, x);
            }
            Op::Field(name) => {
                let r = self.eval(w, kids[0])?;
                if let Some(Data::Fun(d, x)) = vals.data(r)
                    && let Some(names) = vals.as_set(*d)
                    && let Some(i) = names.iter().position(|&n| n == name)
                {
                    return Ok(x[i]);
                }
                return spec_fault(format!("{} has no field `{}`", vals.show(r), vals.as_str(name).unwrap_or("?")));
            }
            Op::Except(at) => {
                let f = self.eval(w, kids[0])?;
                let from = w.stack.len();
                for &k in &kids[2..] {
                    let v = self.eval(w, k)?;
                    w.stack.push(v);
                }
                let v = self.except(w, f, from, w.stack.len(), at, kids[1])?;
                w.stack.truncate(from);
                v
            }
            Op::Domain => {
                let f = self.eval(w, kids[0])?;
                match vals.domain_of(f)? {
                    Some(d) => d,
                    None => return fault(format!("DOMAIN of {}, which isn't a function", vals.show(f))),
                }
            }
            Op::SetOf => {
                let from = self.push_all(w, kids)?;
                self.set_of(w, from)?
            }
            Op::SeqOf => {
                let from = self.push_all(w, kids)?;
                let v = vals.seq(&w.stack[from..]);
                w.stack.truncate(from);
                v
            }
            Op::RecordOf(names) => {
                let from = self.push_all(w, kids)?;
                let v = vals.fun(names, &w.stack[from..]);
                w.stack.truncate(from);
                v
            }
            Op::In => {
                let v = self.eval(w, kids[0])?;
                Val::bool(self.is_in(w, v, kids[1])?)
            }
            Op::SubsetEq => {
                let (a, b) = (self.eval(w, kids[0]), self.operand(w, kids[1]));
                let (all, b) = match a {
                    Ok(a) => match b? {
                        Held::Val(b) => return Ok(Val::bool(vals.subset(a, b)?)),
                        b => (vals.elems(a)?.to_vec(), b),
                    },
                    Err(e) => match e.held.as_deref() {
                        Some(a) if self.can_list(a) => {
                            let b = b?;
                            return Ok(Val::bool(!self.each_held(w, a, &mut |p, w, v| Ok(!p.has(w, &b, v)?))?));
                        }
                        _ => return Err(e),
                    },
                };
                for e in all {
                    if !self.has(w, &b, e)? {
                        return Ok(FALSE);
                    }
                }
                TRUE
            }
            Op::Cup | Op::Cap | Op::Minus | Op::Subsets | Op::Seqs | Op::Functions | Op::Records(_) | Op::Product => {
                match self.made(w, op, kids)? {
                    Held::Val(v) => v,
                    held => return self.written(w, held),
                }
            }
            Op::Parts(n, longer) => {
                let v = self.eval(w, kids[0])?;
                match vals.as_seq(v) {
                    Some(all) if all.len() == n as usize || longer && all.len() > n as usize => self.eval(w, kids[1])?,
                    _ => return fault(format!("{} isn't a tuple of {n}, as the pattern it is bound to", vals.show(v))),
                }
            }
            Op::Union => {
                let mut parts = None;
                let all = if self.is_union(n) {
                    let sets = match self.set_operands(w, self.kids(kids[0]))? {
                        Ok(sets) => sets,
                        Err(sets) => return Held::Union(sets).unlisted(),
                    };
                    let held = || Held::Union(sets.iter().map(|&s| Held::Val(s)).collect());
                    if let Some(e) = sets.iter().filter(|&&s| vals.as_sym(s).is_some()).find_map(|&s| vals.elems(s).err()) {
                        return held().fault(e.msg);
                    }
                    // TLC makes one list only of lists.
                    if !sets.iter().all(|&s| listed(vals, s)) {
                        parts = Some(held());
                    }
                    let from = w.stack.len();
                    w.stack.extend(&sets);
                    self.set_of(w, from).map_err(only_failed)?
                } else {
                    self.eval(w, kids[0])?
                };
                let from = w.stack.len();
                for &s in vals.elems(all)? {
                    w.stack.extend(vals.elems(s)?);
                }
                match self.set_of(w, from) {
                    Ok(v) => v,
                    Err(e) => return parts.map_or_else(|| Err(only_failed(e.clone())), |held| held.fault(e.msg.clone())),
                }
            }
            Op::Range => {
                let (a, b) = (self.int(w, kids[0])?, self.int(w, kids[1])?);
                vals.sym(&Sym::Range(a, b))
            }
            Op::Between(_) => return self.eval(w, kids[0]),
            Op::Arith(a) => {
                let (x, y) = (self.int(w, kids[0])?, self.int(w, kids[1])?);
                return self.arith(a, x, y);
            }
            Op::Neg => {
                let x = self.int(w, kids[0])?;
                match x.checked_neg() {
                    Some(n) => vals.int(n),
                    None => return spec_fault(format!("-({x}) takes more than 32 bits")),
                }
            }
            Op::Lib(l) => return self.lib(w, l, kids),
            Op::Enabled(a) => {
                let next = std::mem::replace(&mut w.next, vec![UNSET; self.vars.len() + self.mapped as usize]);
                let named = w.named;
                let wanted = std::mem::take(&mut w.wanted);
                let noted = std::mem::replace(&mut w.notes.next, false);
                // What the step around it has changed so far is no change to the next values in here.
                let changes = std::mem::take(&mut w.notes.changes);
                let mut any = false;
                let done = self.act::<false>(w, a, None, &mut |_| {
                    any = true;
                    Ok(true)
                });
                w.next = next;
                w.named = named;
                w.wanted = wanted;
                w.notes.next = noted;
                w.notes.changes = changes;
                done?;
                Val::bool(any)
            }
            Op::Composed(a) => {
                let named = w.named;
                let wanted = std::mem::take(&mut w.wanted);
                let given = w.next.iter().filter(|&&v| v != UNSET).count();
                let mut any = false;
                let done = self.act::<false>(w, a, None, &mut |w| {
                    any = w.next.iter().filter(|&&v| v != UNSET).count() == given;
                    if any { Ok(true) } else { fault("a `\\cdot` is a condition here, and the step gives a variable no value before it") }
                });
                w.named = named;
                w.wanted = wanted;
                done?;
                Val::bool(any)
            }
            Op::Fail(t) => return fault(self.texts[t as usize].clone()),
        })
    }

    // Notes for [`Memory`]: which parts of the state are read, and what is done to a variable.

    /// The next value of a variable, which may be noted as a change of the one it has.
    fn next_value(&self, w: &mut Worker, v: u32) -> Out<Val> {
        let next = w.next[v as usize];
        if next != SAME && next != CHANGED {
            if w.notes.on && w.notes.next {
                w.notes.read(v, true, Part::Whole, next);
            }
            return Ok(next);
        }
        let is = w.state[v as usize];
        w.notes.read(v, false, Part::Whole, is);
        if next == CHANGED { self.changed(w, v) } else { Ok(is) }
    }

    /// A variable's value with the changes that are noted for it.
    fn changed(&self, w: &Worker, v: u32) -> Out<Val> {
        (w.notes.changes.iter().filter(|c| c.var == v)).try_fold(w.state[v as usize], |is, c| recall::apply(&self.values, is, c.how))
    }

    /// Whether this compares a variable with its next value, and it is known if they are the same without
    /// noting what they are: then that is in [`Worker::part`].
    fn unchanged(&self, w: &mut Worker, op: Op, kids: &[NodeId]) -> Out<bool> {
        let (Op::Prime(v), Op::Var(u)) = (self.nodes[kids[0] as usize].op, self.nodes[kids[1] as usize].op) else { return Ok(false) };
        // First, as a variable of an instance has a next value, but none in the state.
        if u != v {
            return Ok(false);
        }
        let (is, next) = (w.state[v as usize], w.next[v as usize]);
        if is == UNSET || next == UNSET {
            return Ok(false);
        }
        if next == SAME {
            w.part = TRUE;
            return Ok(true);
        }
        if !w.notes.next {
            return Ok(false);
        }
        w.part = Val::bool(if op == Op::Same { is == next } else { self.values.eq(is, next)? });
        w.notes.read(v, true, Part::Unchanged, w.part);
        Ok(true)
    }

    /// Whether this compares a variable's next value with one that is written out: then whether they are the same is in
    /// [`Worker::part`], and that is all that is noted of the next value.
    fn next_is(&self, w: &mut Worker, kids: &[NodeId]) -> Out<bool> {
        let Op::Prime(v) = self.nodes[kids[0] as usize].op else { return Ok(false) };
        let next = w.next[v as usize];
        if [UNSET, SAME, CHANGED].contains(&next) {
            return Ok(false);
        }
        let to = self.eval(w, kids[1])?;
        let is = self.values.eq(next, to)?;
        let part = if self.values.as_sym(to).is_some() { Part::Whole } else { Part::Is(to) };
        w.notes.read(v, true, part, if part == Part::Whole { next } else { Val::bool(is) });
        w.part = Val::bool(is);
        Ok(true)
    }

    /// Puts what `op` asks for in [`Worker::part`], if it is a part of a variable, and notes just that.
    fn part_of(&self, w: &mut Worker, op: Op, kids: &[NodeId]) -> Out<bool> {
        let of = |n: NodeId| match self.nodes[n as usize].op {
            Op::Var(v) => Some((v, false)),
            Op::Prime(v) if w.notes.next => Some((v, true)),
            _ => None,
        };
        let inner = kids[0];
        let (var, next, part) = if let Some((var, next)) = of(inner) {
            let part = match op {
                Op::Apply => {
                    let x = self.eval(w, kids[1])?;
                    Part::At(self.values.full(x)?)
                }
                Op::Field(name) => Part::At(name),
                Op::Domain => Part::Domain,
                _ => Part::Len,
            };
            (var, next, part)
        } else {
            let first = self.nodes[inner as usize].op;
            let (Op::Apply | Op::Field(_), Op::Apply | Op::Field(_)) = (op, first) else { return Ok(false) };
            let more = self.kids(inner);
            let Some((var, next)) = of(more[0]) else { return Ok(false) };
            let x = if let Op::Field(name) = first { name } else { self.eval(w, more[1])? };
            let y = if let Op::Field(name) = op { name } else { self.eval(w, kids[1])? };
            (var, next, Part::In(self.values.full(x)?, self.values.full(y)?))
        };
        let whole = if next { w.next[var as usize] } else { w.state[var as usize] };
        let is = recall::read(&self.values, whole, part);
        // The usual way says what is wrong.
        if is == recall::ABSENT {
            return Ok(false);
        }
        w.notes.read(var, next, part, is);
        w.part = is;
        Ok(true)
    }

    /// Gives a variable its next value: noted as what changes, where the expression says that.
    fn note_set(&self, w: &mut Worker, var: u32, mut n: NodeId, rest: Option<&Rest>, found: &mut Found) -> Out<bool> {
        let had = w.notes.changes.len();
        let to = loop {
            let kids = self.kids(n);
            match self.nodes[n as usize].op {
                Op::Memo(_) => n = kids[0],
                Op::Let(s) => {
                    w.forget(s);
                    n = kids[0];
                }
                Op::If => n = kids[if self.test(w, kids[0])? { 1 } else { 2 }],
                Op::Var(v) if v == var => break SAME,
                _ => {
                    if self.changes(w, var, n)? {
                        break CHANGED;
                    }
                    w.notes.changes.truncate(had);
                    let v = self.eval(w, n)?;
                    break self.values.full(v)?;
                }
            }
        };
        if let Some(given) = &mut w.notes.given {
            match to {
                SAME => {}
                CHANGED => given.extend_from_slice(&w.notes.changes[had..]),
                v => given.push(Change { var, how: How::Becomes(v) }),
            }
        }
        w.next[var as usize] = to;
        let stop = self.then::<false>(w, rest, found);
        w.next[var as usize] = UNSET;
        w.notes.changes.truncate(had);
        stop
    }

    /// Notes what `n` changes of the variable; whether that is what it does.
    fn changes(&self, w: &mut Worker, var: u32, n: NodeId) -> Out<bool> {
        /// The most elements that are added or taken one by one.
        const FEW: usize = 8;
        let kids = self.kids(n);
        let vals = &self.values;
        match self.nodes[n as usize].op {
            Op::Var(v) => return Ok(v == var),
            Op::Memo(_) => return self.changes(w, var, kids[0]),
            Op::Except(slot) => {
                if !self.changes(w, var, kids[0])? {
                    return Ok(false);
                }
                let x = self.eval(w, kids[2])?;
                let x = vals.full(x)?;
                let new = if kids.len() > 3 || self.uses(kids[1], slot) {
                    let known = w.notes.changes.iter().rev().filter(|c| c.var == var).find_map(|c| match c.how {
                        How::At(y, _) if y != x => None,
                        How::At(_, v) => Some(Some(v)),
                        _ => Some(None),
                    });
                    let old = match known {
                        Some(Some(v)) => v,
                        Some(None) => return Ok(false),
                        None => {
                            let old = vals.apply(w.state[var as usize], x)?;
                            w.notes.read(var, false, Part::At(x), old);
                            old
                        }
                    };
                    let from = w.stack.len();
                    for &k in &kids[3..] {
                        let v = self.eval(w, k)?;
                        w.stack.push(v);
                    }
                    let v = self.except(w, old, from, w.stack.len(), slot, kids[1])?;
                    w.stack.truncate(from);
                    v
                } else {
                    let v = self.eval(w, kids[1])?;
                    vals.full(v)?
                };
                w.notes.changes.push(Change { var, how: How::At(x, new) });
            }
            op @ (Op::Cup | Op::Minus) => {
                let had = w.notes.changes.len();
                let (base, other) = if self.changes(w, var, kids[0])? {
                    (true, kids[1])
                } else {
                    // What that side noted before it was given up.
                    w.notes.changes.truncate(had);
                    (op == Op::Cup && self.changes(w, var, kids[1])?, kids[0])
                };
                if !base {
                    return Ok(false);
                }
                let Held::Val(other) = self.operand(w, other)? else { return Ok(false) };
                let Ok(all) = vals.elems(other) else { return Ok(false) };
                if all.len() > FEW {
                    return Ok(false);
                }
                w.notes.changes.extend(all.iter().map(|&x| Change { var, how: if op == Op::Cup { How::Add(x) } else { How::Drop(x) } }));
            }
            Op::Lib(Lib::Append) => {
                if !self.changes(w, var, kids[0])? {
                    return Ok(false);
                }
                let x = self.eval(w, kids[1])?;
                w.notes.changes.push(Change { var, how: How::Push(vals.full(x)?) });
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    /// Whether `n` reads the slot.
    fn uses(&self, n: NodeId, slot: u32) -> bool {
        matches!(self.nodes[n as usize].op, Op::Slot(s) if s == slot)
            || matches!(self.nodes[n as usize].op, Op::CallSelf(_))
            || self.kids(n).iter().any(|&k| self.uses(k, slot))
    }

    /// Gets a worker ready to work out a piece with these values in its slots.
    fn ready(w: &mut Worker, frame: u32, slots: &[(u32, Val)], noted: bool) {
        w.enter(frame);
        for &(s, v) in slots {
            w.put(s, v);
        }
        w.notes.on = noted;
        w.notes.work += 1;
        w.notes.forget_reads();
        w.notes.changes.clear();
    }

    /// Gives `found` each way to do all of `acts`, in the worker's next state.
    pub(crate) fn piece_steps(&self, w: &mut Worker, frame: u32, slots: &[(u32, Val)], acts: &[ActId], found: &mut Found) -> Out<()> {
        Self::ready(w, frame, slots, false);
        w.next.clear();
        w.next.resize(self.vars.len(), UNSET);
        self.then::<false>(w, Some(&Rest { act: Todo::These(acts), then: None }), &mut |w| {
            self.whole::<false>(w)?;
            found(w)
        })
        .map(drop)
    }

    /// The same, with what is read and changed in the worker's notes: [`SAME`] and [`CHANGED`] stand in the
    /// next state for what isn't given a value of its own.
    pub(crate) fn note_steps(&self, w: &mut Worker, frame: u32, slots: &[(u32, Val)], acts: &[ActId], found: &mut Found) -> Out<()> {
        Self::ready(w, frame, slots, true);
        w.notes.next = false;
        w.next.clear();
        w.next.resize(self.vars.len(), UNSET);
        let done = self.then::<false>(w, Some(&Rest { act: Todo::These(acts), then: None }), &mut |w| {
            self.whole::<false>(w)?;
            found(w)
        });
        w.notes.on = false;
        done.map(drop)
    }

    /// Whether `v` is in the set `set`, which reads no variable.
    pub(crate) fn member(&self, w: &mut Worker, frame: u32, slots: &[(u32, Val)], v: Val, set: NodeId) -> Out<bool> {
        Self::ready(w, frame, slots, false);
        self.is_in(w, v, set)
    }

    /// Whether the condition `n` holds in the worker's state and next state.
    pub(crate) fn note_test(&self, w: &mut Worker, frame: u32, slots: &[(u32, Val)], n: NodeId, noted: bool) -> Out<bool> {
        Self::ready(w, frame, slots, noted);
        w.notes.next = true;
        let is = self.test(w, n);
        w.notes.on = false;
        is
    }

    /// The elements of a set that doesn't depend on the state.
    pub(crate) fn constant_set(&self, w: &mut Worker, frame: u32, slots: &[(u32, Val)], set: NodeId) -> Option<Vec<Val>> {
        Self::ready(w, frame, slots, false);
        let set = self.eval(w, set).ok()?;
        self.values.elems(set).ok().map(<[Val]>::to_vec)
    }

    /// The value of an expression that doesn't depend on the state.
    pub(crate) fn constant_value(&self, w: &mut Worker, frame: u32, slots: &[(u32, Val)], n: NodeId) -> Out<Val> {
        Self::ready(w, frame, slots, false);
        let v = self.eval(w, n)?;
        self.values.full(v)
    }

    fn push_all(&self, w: &mut Worker, kids: &[NodeId]) -> Out<usize> {
        let from = w.stack.len();
        for &k in kids {
            let v = self.eval(w, k)?;
            let v = self.values.full(v)?;
            w.stack.push(v);
        }
        Ok(from)
    }

    /// The set of what is on the stack from `from` on, which it takes off.
    fn set_of(&self, w: &mut Worker, from: usize) -> Out<Val> {
        let mut all = w.stack.split_off(from);
        // Sorting leaves them in another order where it fails.
        let (mut few, mut many) = ([UNSET; 16], Vec::new());
        if let Some(few) = few.get_mut(..all.len()) {
            few.copy_from_slice(&all);
        } else if !all.iter().all(|v| v.is_small()) {
            many.clone_from(&all);
        }
        let n = all.len();
        self.values.set(&mut all).or_else(|e| Held::List(few.get(..n).unwrap_or(&many).into()).fault(e.msg))
    }

    fn int(&self, w: &mut Worker, n: NodeId) -> Out<i32> {
        let v = self.eval(w, n).map_err(only_failed)?;
        match self.values.as_int(v) {
            Some(n) => Ok(n),
            None => Err(self.place(n, Fault::of_spec(format!("expected an integer, found {}", self.values.show(v))))),
        }
    }

    fn seq(&self, v: Val) -> Out<&[Val]> {
        match self.values.as_seq(v) {
            Some(s) => Ok(s),
            None => spec_fault(format!("expected a sequence, found {}", self.values.show(v))),
        }
    }

    fn arith(&self, op: Arith, x: i32, y: i32) -> Out<Val> {
        let n = match op {
            Arith::Lt => return Ok(Val::bool(x < y)),
            Arith::Gt => return Ok(Val::bool(x > y)),
            Arith::Le => return Ok(Val::bool(x <= y)),
            Arith::Ge => return Ok(Val::bool(x >= y)),
            Arith::Add => x.checked_add(y),
            Arith::Sub => x.checked_sub(y),
            Arith::Mul => x.checked_mul(y),
            Arith::Pow => u32::try_from(y).ok().and_then(|y| x.checked_pow(y)),
            Arith::Div if y == 0 => return spec_fault(format!("{x} \\div 0")),
            // Rounds down, whatever the signs.
            Arith::Div => x.checked_div(y).map(|q| if x % y != 0 && (x < 0) != (y < 0) { q - 1 } else { q }),
            Arith::Mod if y <= 0 => return spec_fault(format!("{x} % {y}: the number after `%` must be positive")),
            Arith::Mod => Some(x.rem_euclid(y)),
        };
        match n {
            Some(n) => Ok(self.values.int(n)),
            None if y < 0 && op == Arith::Pow => spec_fault(format!("{x} ^ {y} isn't an integer")),
            None => spec_fault(format!("{x} {} {y} takes more than 32 bits", op.sign())),
        }
    }

    fn join(&self, op: Op, a: Val, b: Val) -> Out<Val> {
        let vals = &self.values;
        // An infinite set is kept as a name: `Nat \ {0}`.
        let endless = |v: Val| matches!(vals.as_sym(v), Some(s) if !matches!(s, Sym::Range(..))) && vals.elems(v).is_err();
        if endless(a) || endless(b) && op != Op::Minus {
            // As in TLC, the set that is written out is asked first.
            let (a, b) = if op != Op::Minus && listed(vals, b) && !listed(vals, a) { (b, a) } else { (a, b) };
            return Ok(vals.sym(&match op {
                Op::Cup => Sym::Cup(a, b),
                Op::Cap => Sym::Cap(a, b),
                _ => Sym::Minus(a, b),
            }));
        }
        let x = vals.elems(a)?;
        if op == Op::Cup {
            let y = vals.elems(b)?;
            if x.is_empty() || y.is_empty() {
                return vals.full(if x.is_empty() { b } else { a });
            }
            let (long, short) = if x.len() < y.len() { (y, x) } else { (x, y) };
            return if short.len() <= 4 { vals.with(long, short) } else { vals.set(&mut [x, y].concat()) };
        }
        let mut out = Vec::with_capacity(x.len());
        for &v in x {
            if vals.contains(b, v)? == (op == Op::Cap) {
                out.push(v);
            }
        }
        Ok(vals.sorted_set(&out))
    }

    /// Whether a set is all integers from one to another, `Nat`, `Int` or `STRING`: a value that can't be compared with
    /// what is in it isn't in it.
    fn is_plain(&self, w: &mut Worker, set: NodeId) -> bool {
        let mark = w.mark();
        let of = w.early(|w| self.eval(w, set)).inspect_err(|_| w.back(mark));
        of.is_ok_and(|v| matches!(self.values.as_sym(v), Some(Sym::Range(..) | Sym::Nat | Sym::Int | Sym::Strings)))
    }

    /// [`Self::is_in`] where an error is caught: what was being worked out is taken off.
    fn asked_in(&self, w: &mut Worker, v: Val, set: NodeId) -> Out<bool> {
        let mark = w.mark();
        let is = w.early(|w| self.is_in(w, v, set));
        if is.is_err() {
            w.back(mark);
        }
        is
    }

    /// Whether `v` is in the set `set` gives, without making the set where its parts say enough.
    fn is_in(&self, w: &mut Worker, v: Val, set: NodeId) -> Out<bool> {
        self.is_in_set(w, v, set)
    }

    /// Whether `v` is in a set that may not be written out, asked as TLC does.
    fn has(&self, w: &mut Worker, set: &Held, v: Val) -> Out<bool> {
        let vals = &self.values;
        // What isn't a tuple is told from one as for any set of them.
        let strange = |none: Sym| vals.contains(vals.sym(&none), v);
        match set {
            Held::Val(set) => vals.contains(*set, v),
            Held::List(all) => {
                for &e in &**all {
                    if vals.eq(e, v)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Held::Filter(of, slot, test, frame) => Ok(self.has(w, of, v)? && self.passes(w, *slot, *test, frame, v)?),
            Held::Both(op, a, b) => Ok(match op {
                Op::Cup => self.has(w, a, v)? || self.has(w, b, v)?,
                Op::Cap => self.has(w, a, v)? && self.has(w, b, v)?,
                _ => self.has(w, a, v)? && !self.has(w, b, v)?,
            }),
            Held::Union(sets) => match &**sets {
                [one] => self.has(w, one, v),
                all => match all.iter().map(Held::val).collect::<Option<Vec<_>>>() {
                    Some(all) => self.any_has(&self.in_order(&all)?, v),
                    None => fault("the sets of this UNION can't be put in order: one of them can't be listed"),
                },
            },
            Held::Subsets(of) => self.all_in(w, vals.elems(v)?, |_| of),
            // Whether it is a function with that domain, or can't be compared with one.
            Held::Functions(dom, to) => Ok(vals.is_from(v, *dom)? && self.all_in(w, &self.pairs_of(v)?, |_| to)?),
            Held::Seqs(of) => match vals.as_seq(v) {
                Some(parts) => self.all_in(w, parts, |_| of),
                None => strange(Sym::Seqs(EMPTY_SET)),
            },
            Held::Product(sets) => match vals.as_seq(v) {
                Some(parts) => Ok(parts.len() == sets.len() && self.all_in(w, parts, |i| &sets[i])?),
                None => strange(Sym::Product([].into())),
            },
            Held::Records(names, sets) => vals.is_record_of(v, *names, |i, field| self.has(w, &sets[i], field)),
        }
    }

    /// Whether an element passes the test of a filter that is held.
    fn passes(&self, w: &mut Worker, slot: u32, test: NodeId, frame: &Frame, v: Val) -> Out<bool> {
        let v = self.values.full(v)?;
        let (from, failures) = (w.slots.len(), w.failed.len());
        w.slots.extend(&*frame.slots);
        let base = std::mem::replace(&mut w.base, from);
        for (at, e) in &*frame.failed {
            w.slots[from + at] = Val(FAILED + 2 * small(w.failed.len().min(FAILURES)));
            w.failed.push(e.clone());
        }
        w.put(slot, v);
        let is = self.test(w, test);
        w.base = base;
        w.slots.truncate(from);
        w.failed.truncate(failures);
        is
    }

    /// Whether each of `all` is in the set for its place.
    fn all_in<'h>(&self, w: &mut Worker, all: &[Val], set: impl Fn(usize) -> &'h Held) -> Out<bool> {
        for (i, &v) in all.iter().enumerate() {
            if !self.has(w, set(i), v)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The values of a function, in the order of its domain.
    fn pairs_of(&self, f: Val) -> Out<Vec<Val>> {
        Ok(self.pairs(f)?.into_iter().map(|p| p.1).collect())
    }

    fn any_has(&self, sets: &[Val], v: Val) -> Out<bool> {
        for &s in sets {
            if self.values.contains(s, v)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Sets in the order that TLC asks them in, which needs sets that can be compared.
    fn in_order(&self, sets: &[Val]) -> Out<Vec<Val>> {
        let mut order: Vec<Val> = Vec::with_capacity(sets.len());
        for &s in sets {
            let mut at = order.len();
            while at > 0 && self.values.order(s, order[at - 1])? == Ordering::Less {
                at -= 1;
            }
            order.insert(at, s);
        }
        Ok(order)
    }

    fn is_in_value(&self, w: &mut Worker, v: Val, set: NodeId) -> Out<bool> {
        if w.notes.on
            && let Op::Var(var) = self.nodes[set as usize].op
        {
            let v = self.values.full(v)?;
            let is = self.values.contains(w.state[var as usize], v)?;
            w.notes.read(var, false, Part::Has(v), Val::bool(is));
            return Ok(is);
        }
        let set = self.operand(w, set)?;
        self.has(w, &set, v)
    }

    /// Whether `n` is a `UNION {S, T}`, whose parts are there to ask.
    fn is_union(&self, n: NodeId) -> bool {
        let of = |n: NodeId| self.nodes[n as usize].op;
        matches!(of(n), Op::Union) && matches!(of(self.kids(n)[0]), Op::SetOf)
    }

    fn is_in_set(&self, w: &mut Worker, v: Val, set: NodeId) -> Out<bool> {
        let kids = self.kids(set);
        match self.nodes[set as usize].op {
            Op::Range => {
                let (a, b) = (self.int(w, kids[0])?, self.int(w, kids[1])?);
                match self.values.as_int(v) {
                    Some(n) => Ok((a..=b).contains(&n)),
                    None => self.values.contains(self.values.sym(&Sym::Range(a, b)), v),
                }
            }
            op @ (Op::Cup | Op::Cap | Op::Minus) => self.is_in_both(w, v, op, kids),
            Op::Filter(s) => {
                // Over a set that is written out, TLC works the whole filter out.
                let of = self.operand(w, kids[1])?;
                if self.is_listed(&of) {
                    return self.is_in_value(w, v, set);
                }
                if !self.has(w, &of, v)? {
                    return Ok(false);
                }
                let v = self.values.full(v)?;
                w.put(s, v);
                self.test(w, kids[0])
            }
            // `v \in UNION {S, T}`: asks each, as writing them all out may take far longer.
            Op::Union => {
                if matches!(self.nodes[kids[0] as usize].op, Op::SetOf) {
                    return match self.kids(kids[0]) {
                        [] => Ok(false),
                        [one] if matches!(self.operand(w, *one)?, Held::List(_)) => fault(MIXED),
                        [one] => self.is_in(w, v, *one),
                        parts => self.is_in_union(w, v, set, parts),
                    };
                }
                self.is_in_value(w, v, set)
            }
            Op::Once(_) | Op::Memo(_) | Op::Lazy(_) if self.is_union(kids[0]) || self.is_test(kids[0]) => self.is_in(w, v, kids[0]),
            Op::Call(f) if self.is_test(set) => self.called(w, f, kids, false, |p, w, body| p.is_in(w, v, body)),
            Op::Early(i) => {
                let part = self.early_part(w, i, kids);
                self.is_in(w, v, part)
            }
            _ => self.is_in_value(w, v, set),
        }
    }

    /// [`Program::is_in`] of a `UNION {S, T}`. TLC merges parts that are written out, which compares what is in them.
    /// Others it puts in order, which needs parts that can be compared, and asks each in turn.
    fn is_in_union(&self, w: &mut Worker, v: Val, set: NodeId, parts: &[NodeId]) -> Out<bool> {
        let mut sets = Vec::with_capacity(parts.len());
        for &k in parts {
            // One that has no value can't be put in order: this says why.
            sets.push(self.eval(w, k)?);
        }
        if sets.iter().all(|&s| self.values.as_sym(s).is_none()) {
            return self.is_in_value(w, v, set);
        }
        self.any_has(&self.in_order(&sets)?, v)
    }

    /// [`Program::is_in`] of a `\cup`, `\cap` or `\`: both sides are worked out, whatever one of them says.
    fn is_in_both(&self, w: &mut Worker, v: Val, op: Op, kids: &[NodeId]) -> Out<bool> {
        let var = |k: NodeId| match self.nodes[k as usize].op {
            Op::Var(u) => Some(u as usize),
            _ => None,
        };
        let mut side = |k: NodeId| match var(k) {
            // Not noted as read: what is asked of it below is.
            Some(u) if w.state[u] != UNSET => Ok(Held::Val(w.state[u])),
            _ => self.operand(w, k),
        };
        let sides = [side(kids[0])?, side(kids[1])?];
        if sides.iter().any(|side| matches!(side, Held::List(_))) {
            let both = self.both(w, op, kids)?;
            return self.has(w, &both, v);
        }
        let is_listed = [self.is_list(&sides[0], kids[0]), self.is_list(&sides[1], kids[1])];
        let ask = |w: &mut Worker, i: usize| match var(kids[i]) {
            // A variable is asked in the way that notes what is read of it.
            Some(_) => self.is_in(w, v, kids[i]),
            None => self.has(w, &sides[i], v),
        };
        // Past here a variable's elements are looked at, and not only whether `v` is one: it is read whole.
        let whole = |w: &mut Worker| kids.iter().filter(|&&k| var(k).is_some()).try_for_each(|&k| self.eval(w, k).map(|_| ()));
        let made = match (op, is_listed) {
            (Op::Minus | Op::Cap, [true, _]) => Some((0, 1)),
            (Op::Cap, [_, true]) => Some((1, 0)),
            _ => None,
        };
        // TLC makes the set, which asks the other side about each element of the one that is written out, and not
        // only about `v`.
        if let Some((from, other)) = made
            && let Some(list) = sides[from].val()
        {
            whole(w)?;
            if let (true, Some(set)) = (is_listed[other], sides[other].val()) {
                let both = if from == 0 { self.join(op, list, set) } else { self.join(op, set, list) }?;
                return self.values.contains(both, v);
            }
            let kept = self.pick(w, self.values.elems(list)?, &sides[other], op == Op::Cap)?;
            return self.has(w, &kept, v);
        }
        if is_listed == [true, true] {
            // For a union it isn't made here, as that writes out a range: asking each side, after comparing an
            // element of each, comes to the same. Two values that `v` compares with compare with each other, if
            // it has no parts.
            if self.values.as_int(v).is_none() && self.values.as_str(v).is_none() {
                whole(w)?;
            }
            if let (Some(x), Some(y)) = (sides[0].val().and_then(|s| self.first(s)), sides[1].val().and_then(|s| self.first(s))) {
                self.values.eq(x, y)?;
            }
            let (a, b) = (ask(w, 0)?, ask(w, 1)?);
            return Ok(a || b);
        }
        // As in TLC, the side that is written out is asked first.
        let (x, y) = if op != Op::Minus && is_listed[1] { (1, 0) } else { (0, 1) };
        Ok(match op {
            Op::Cup => ask(w, x)? || ask(w, y)?,
            Op::Cap => ask(w, x)? && ask(w, y)?,
            _ => ask(w, x)? && !ask(w, y)?,
        })
    }

    /// An element of a set that is [`listed`], if it has one.
    fn first(&self, set: Val) -> Option<Val> {
        match self.values.as_sym(set) {
            Some(&Sym::Range(a, _)) => Some(self.values.int(a)),
            _ => self.values.as_set(set)?.first().copied(),
        }
    }

    /// The set that a `\cup`, `\cap` or `\` gives.
    fn both(&self, w: &mut Worker, op: Op, kids: &[NodeId]) -> Out<Held> {
        let vals = &self.values;
        let sides = (self.operand(w, kids[0])?, self.operand(w, kids[1])?);
        Ok(match sides {
            (Held::Val(a), Held::Val(b)) => match self.join(op, a, b) {
                Ok(v) => Held::Val(v),
                Err(_) if op == Op::Cup && vals.elems(a).is_ok() && vals.elems(b).is_ok() => {
                    // TLC makes one list only of two that are lists.
                    let (a_is, b_is) = (self.is_list(&Held::Val(a), kids[0]), self.is_list(&Held::Val(b), kids[1]));
                    if a_is && b_is {
                        return self.added(w, &Held::Val(a), b);
                    }
                    let (a, b) = if b_is { (b, a) } else { (a, b) };
                    Held::Both(op, Held::Val(a).into(), Held::Val(b).into())
                }
                // TLC only makes these if it has a list to pick from, and else asks about one value at a time.
                Err(_)
                    if op != Op::Cup
                        && !self.is_list(&Held::Val(a), kids[0])
                        && (op == Op::Minus || !self.is_list(&Held::Val(b), kids[1])) =>
                {
                    self.is_set(a)?;
                    self.is_set(b)?;
                    Held::Both(op, Held::Val(a).into(), Held::Val(b).into())
                }
                Err(e) => return Err(e),
            },
            (Held::List(all), Held::Val(b)) if op == Op::Cup && listed(vals, b) => self.added(w, &Held::List(all), b)?,
            (Held::Val(EMPTY_SET), all @ Held::List(_)) if op == Op::Cup => all,
            (a, Held::List(_)) if op == Op::Cup && self.is_listed(&a) => return fault(MIXED),
            (Held::List(all), b) if op != Op::Cup => self.pick(w, &all, &b, op == Op::Cap)?,
            (a, Held::List(all)) if op == Op::Cap && !self.is_listed(&a) => self.pick(w, &all, &a, true)?,
            (Held::Val(v), _) | (_, Held::Val(v)) if self.is_set(v).is_err() => return self.is_set(v).map(|()| Held::Val(v)),
            // One can't be written out, as `{n \in Nat : n > 0}`: it is asked about each element of the other.
            (Held::Val(a), b) if op != Op::Cup && self.is_list(&Held::Val(a), kids[0]) && vals.elems(a).is_ok() => {
                self.pick(w, vals.elems(a)?, &b, op == Op::Cap)?
            }
            (a, Held::Val(b)) if op == Op::Cap && vals.elems(b).is_ok() && (self.is_list(&Held::Val(b), kids[1]) || !self.can_list(&a)) => {
                self.pick(w, vals.elems(b)?, &a, true)?
            }
            // As in TLC, the set that is written out is asked first.
            (a, b) if op != Op::Minus && self.is_list(&b, kids[1]) => Held::Both(op, b.into(), a.into()),
            (a, b) => Held::Both(op, a.into(), b.into()),
        })
    }

    /// Whether TLC keeps the parts of the set `n`, here written out, and has no list of its elements.
    fn stays_apart(&self, n: NodeId) -> bool {
        self.kept_as(n, DEEPEST_SET) & APART != 0
    }

    /// Whether `n` is a filter of a set that isn't a list in TLC, which is asked about a value and not written out.
    fn is_test(&self, n: NodeId) -> bool {
        self.kept_as(n, DEEPEST_SET) & TEST != 0
    }

    /// Whether a set that [`is_test`](Self::is_test) is a part of `n`.
    fn has_test(&self, n: NodeId) -> bool {
        self.kept_as(n, DEEPEST_SET) & HAS_TEST != 0
    }

    /// Notes how TLC keeps the set of each node: this is asked for each value that a set is asked about.
    pub(crate) fn note_kept(&mut self) {
        for n in 0..small(self.nodes.len()) {
            let kept = self.kept_as(n, DEEPEST_SET);
            self.kept_as.push(kept);
        }
    }

    /// How TLC keeps the set `n`: [`APART`], [`TEST`] and [`HAS_TEST`]. A definition may go through itself, so this goes only so deep.
    fn kept_as(&self, n: NodeId, deep: u32) -> u8 {
        if let Some(&kept) = self.kept_as.get(n as usize) {
            return kept;
        }
        if deep == 0 {
            return 0;
        }
        let kids = self.kids(n);
        let of = |i: usize| self.kept_as(kids[i], deep - 1);
        let tests = || kids.iter().fold(0, |all, &k| all | self.kept_as(k, deep - 1) & HAS_TEST);
        match self.nodes[n as usize].op {
            Op::Records(_) | Op::Product | Op::Functions | Op::Subsets | Op::Seqs => APART | tests(),
            Op::Filter(_) if of(1) & APART != 0 => APART | TEST | HAS_TEST,
            Op::Union if self.is_union(n) => self.kids(kids[0]).iter().fold(0, |all, &k| all | self.kept_as(k, deep - 1) & APART),
            Op::Cup => (of(0) | of(1)) & APART | tests(),
            Op::Cap => of(0) & of(1) & APART | tests(),
            Op::Minus => of(0) & APART | tests(),
            // Both parts of an `Early` are the same definition.
            Op::Once(_) | Op::Lazy(_) | Op::Memo(_) | Op::Early(_) => of(0),
            Op::Let(_) | Op::Between(_) => of(0) & APART,
            // One with parameters may call itself.
            Op::Call(f) if kids.is_empty() => self.kept_as(self.funcs[f as usize].body, deep - 1),
            _ => 0,
        }
    }

    /// The `\cup` of two lists that aren't in one order, as TLC makes it: each of `more` that isn't in `to` is added.
    fn added(&self, w: &mut Worker, to: &Held, more: Val) -> Out<Held> {
        let mut all = match to {
            Held::List(all) => all.to_vec(),
            _ => to.val().map_or(Ok(&[][..]), |to| self.values.elems(to))?.to_vec(),
        };
        for &e in self.values.elems(more)? {
            if !self.has(w, to, e)? {
                all.push(e);
            }
        }
        Ok(self.set_or_list(all))
    }

    fn set_or_list(&self, all: Vec<Val>) -> Held {
        self.values.set(&mut all.clone()).map_or_else(|_| Held::List(all.into()), Held::Val)
    }

    /// The elements of `from` that are in the set `of`, or those that aren't.
    fn pick(&self, w: &mut Worker, from: &[Val], of: &Held, there: bool) -> Out<Held> {
        let mut kept = Vec::new();
        for &e in from {
            if self.has(w, of, e)? == there {
                kept.push(e);
            }
        }
        Ok(self.set_or_list(kept))
    }

    /// Whether TLC has a list of the elements of the set that `n` gives.
    fn is_list(&self, set: &Held, n: NodeId) -> bool {
        self.is_listed(set) && !self.stays_apart(n)
    }

    fn is_listed(&self, set: &Held) -> bool {
        matches!(set, Held::List(_)) || set.val().is_some_and(|s| listed(&self.values, s))
    }

    /// Whether the elements of a set can be gone through, or put in order, if they can be compared.
    fn can_list(&self, set: &Held) -> bool {
        match set {
            Held::Val(v) => self.values.elems(*v).is_ok(),
            Held::List(_) => true,
            Held::Both(Op::Cup, a, b) => self.can_list(a) && self.can_list(b),
            Held::Records(_, sets) | Held::Product(sets) | Held::Union(sets) => sets.iter().all(|set| self.can_list(set)),
            Held::Both(_, of, _) | Held::Subsets(of) | Held::Functions(_, of) | Held::Filter(of, ..) => self.can_list(of),
            Held::Seqs(_) => false,
        }
    }

    /// Goes through a set that is held as TLC does, which puts only lists in order: a filter and a `\cap` ask of each
    /// element as they come to it, and a `\cup` goes through one side, then the other.
    fn each_held(&self, w: &mut Worker, set: &Held, f: &mut dyn FnMut(&Self, &mut Worker, Val) -> Out<bool>) -> Out<bool> {
        match set {
            Held::Val(v) => self.each_of(w, *v, f),
            Held::List(_) => fault(MIXED),
            Held::Filter(of, slot, test, frame) => {
                self.each_held(w, of, &mut |p, w, v| Ok(p.passes(w, *slot, *test, frame, v)? && f(p, w, v)?))
            }
            Held::Both(Op::Cup, a, b) => Ok(self.each_held(w, a, f)? || self.each_held(w, b, f)?),
            Held::Both(op, a, b) => self.each_held(w, a, &mut |p, w, v| Ok(p.has(w, b, v)? == (*op == Op::Cap) && f(p, w, v)?)),
            Held::Records(names, sets) => {
                let sets = sets.iter().collect::<Vec<_>>();
                self.each_choice(w, &sets, |p, w, some| f(p, w, p.values.fun(*names, some)))
            }
            Held::Product(sets) => {
                let sets = sets.iter().collect::<Vec<_>>();
                self.each_choice(w, &sets, |p, w, some| f(p, w, p.values.seq(some)))
            }
            Held::Functions(dom, to) => {
                let sets = vec![&**to; self.values.elems(*dom)?.len()];
                self.each_choice(w, &sets, |p, w, some| f(p, w, p.values.fun(*dom, some)))
            }
            // It puts the sets in order, not what is in them.
            Held::Union(sets) => {
                let Some(sets) = sets.iter().map(Held::val).collect::<Option<Vec<_>>>() else { return fault(MIXED) };
                for set in self.in_order(&sets)? {
                    if self.each_of(w, set, f)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Held::Subsets(of) => {
                let of = self.value_of(w, of)?;
                self.each_of(w, self.values.sym(&Sym::Subsets(of)), f)
            }
            Held::Seqs(_) => fault("Seq(S) is infinite"),
        }
    }

    /// [`Program::each_held`] for a loop, which in TLC has the next element before it looks at one: finding that may fail.
    #[inline(never)]
    fn each_ahead(&self, w: &mut Worker, set: &Held, f: &mut dyn FnMut(&Self, &mut Worker, Val) -> Out<bool>) -> Out<bool> {
        let mut last = None;
        let stopped = self.each_held(w, set, &mut |p, w, v| match last.replace(v) {
            Some(v) => f(p, w, v),
            None => Ok(false),
        })?;
        match last {
            Some(v) if !stopped => f(self, w, v),
            _ => Ok(stopped),
        }
    }

    /// Calls `f` with each choice of one value of each set, the last changing first.
    fn each_choice(&self, w: &mut Worker, sets: &[&Held], mut f: impl FnMut(&Self, &mut Worker, &[Val]) -> Out<bool>) -> Out<bool> {
        let mut from = Vec::with_capacity(sets.len());
        for set in sets {
            let mut all = Vec::new();
            self.each_held(w, set, &mut |p, _, v| {
                all.push(p.values.full(v)?);
                Ok(false)
            })?;
            if all.is_empty() {
                return Ok(false);
            }
            from.push(all);
        }
        let mut at = vec![0; from.len()];
        loop {
            let some: Vec<Val> = from.iter().zip(&at).map(|(all, &i)| all[i]).collect();
            if f(self, w, &some)? {
                return Ok(true);
            }
            let Some(i) = (0..at.len()).rev().find(|&i| at[i] + 1 < from[i].len()) else { return Ok(false) };
            at[i] += 1;
            at[i + 1..].fill(0);
        }
    }

    /// The value of a set that is held, if its elements can be put in one order.
    fn value_of(&self, w: &mut Worker, set: &Held) -> Out<Val> {
        let vals = &self.values;
        let mut all_of = |sets: &[Held]| sets.iter().map(|set| self.value_of(w, set)).collect::<Out<Box<[Val]>>>();
        Ok(match set {
            Held::Val(v) => *v,
            Held::List(_) => return fault(MIXED),
            // As in TLC, what is in the others doesn't matter then.
            Held::Records(_, sets) | Held::Product(sets) if sets.iter().any(|set| set.val() == Some(EMPTY_SET)) => EMPTY_SET,
            // This says which two can't be compared.
            Held::Both(op, a, b) if let (Some(a), Some(b)) = (a.val(), b.val()) => self.join(*op, a, b)?,
            Held::Subsets(of) => vals.sym(&Sym::Subsets(self.value_of(w, of)?)),
            Held::Seqs(of) => vals.sym(&Sym::Seqs(self.value_of(w, of)?)),
            Held::Functions(dom, to) => vals.sym(&Sym::Functions(*dom, self.value_of(w, to)?)),
            Held::Records(names, sets) => vals.sym(&Sym::Records(*names, all_of(sets)?)),
            Held::Product(sets) => vals.sym(&Sym::Product(all_of(sets)?)),
            Held::Filter(..) | Held::Both(..) | Held::Union(_) => {
                let mut all = Vec::new();
                self.each_held(w, set, &mut |p, _, v| {
                    if all.len() == CHOICES {
                        return fault("too many elements to write out");
                    }
                    all.push(p.values.full(v)?);
                    Ok(false)
                })?;
                vals.set(&mut all)?
            }
        })
    }

    /// The value of a set where a value is asked for. If it has none, the failure keeps the set.
    #[inline(never)]
    fn written(&self, w: &mut Worker, set: Held) -> Out<Val> {
        if !self.can_list(&set) {
            return set.unlisted();
        }
        let mark = w.mark();
        self.value_of(w, &set).or_else(|e| {
            w.back(mark);
            set.fault(e.msg)
        })
    }

    /// A set made of others.
    fn made(&self, w: &mut Worker, op: Op, kids: &[NodeId]) -> Out<Held> {
        let vals = &self.values;
        Ok(match op {
            Op::Subsets => match self.operand(w, kids[0])? {
                Held::Val(of) => Held::Val(vals.sym(&Sym::Subsets(of))),
                of => Held::Subsets(of.into()),
            },
            Op::Seqs => match self.operand(w, kids[0])? {
                Held::Val(of) => Held::Val(vals.sym(&Sym::Seqs(of))),
                of => Held::Seqs(of.into()),
            },
            Op::Functions => {
                let dom = self.eval(w, kids[0])?;
                match self.operand(w, kids[1])? {
                    Held::Val(to) => Held::Val(vals.sym(&Sym::Functions(dom, to))),
                    to => {
                        self.is_set(dom)?;
                        Held::Functions(dom, to.into())
                    }
                }
            }
            Op::Records(names) => match self.set_operands(w, kids)? {
                Ok(sets) => Held::Val(vals.sym(&Sym::Records(names, sets))),
                Err(sets) => Held::Records(names, sets),
            },
            Op::Product => match self.set_operands(w, kids)? {
                Ok(sets) => Held::Val(vals.sym(&Sym::Product(sets))),
                Err(sets) => Held::Product(sets),
            },
            _ => self.both(w, op, kids)?,
        })
    }

    /// The value of the filter with the parts `kids`, of `of` if that is worked out already.
    fn filter(&self, w: &mut Worker, kids: &[NodeId], s: u32, of: Option<Val>) -> Out<Val> {
        let vals = &self.values;
        let from = w.stack.len();
        let mut asked = false;
        let mut keep = |p: &Self, w: &mut Worker, v: Val| {
            asked = true;
            w.put(s, v);
            if p.test(w, kids[0])? {
                w.stack.push(v);
            }
            Ok(false)
        };
        let done = match of {
            Some(of) => self.each_of(w, of, &mut keep),
            None => self.each_to(w, kids[1], Through::Written, &mut keep),
        };
        if let Err(mut e) = done {
            // It is of a set that can't be written out, and then neither can this be.
            return match e.held.take() {
                Some(of) if !asked && !self.can_list(&of) => Self::filtered(w, *of, s, kids[0]).fault(e.msg),
                Some(of) if !asked && !matches!(*of, Held::List(_)) => return self.written(w, Self::filtered(w, *of, s, kids[0])),
                Some(_) if !asked => Err(e),
                // The test failed for an element. Of a set that isn't listed, TLC tries it only for what it
                // is asked about.
                _ => {
                    if asked
                        && let Held::Val(of) = of.map_or_else(|| self.operand(w, kids[1]), |of| Ok(Held::Val(of)))?
                        && !listed(vals, of)
                    {
                        e.held = Some(Box::new(Self::filtered(w, Held::Val(of), s, kids[0])));
                        e.fresh = true;
                    }
                    Err(e)
                }
            };
        }
        // In the set's order, so sorted.
        let v = vals.sorted_set(&w.stack[from..]);
        w.stack.truncate(from);
        Ok(v)
    }

    /// The set `n` as TLC keeps it, or `None` for one that is only its value, to be worked out by [`Program::eval`]. Where the
    /// value comes up on the way, this gives it: to work it out again at each level would take twice as long with each. For a
    /// filter that is only if it is `wanted`, as a memo may know it.
    #[inline(never)]
    fn kept(&self, w: &mut Worker, n: NodeId, wanted: bool) -> Out<Option<Held>> {
        let kids = self.kids(n);
        let op = self.nodes[n as usize].op;
        Ok(match op {
            Op::Once(i) if self.has_test(kids[0]) => {
                if let Some(kept) = w.kept.get(&i) {
                    return Ok(kept.clone());
                }
                let kept = self.kept(w, kids[0], false)?;
                w.kept.insert(i, kept.clone());
                kept
            }
            Op::Early(i) if self.has_test(n) => {
                let part = self.early_part(w, i, kids);
                self.kept(w, part, wanted)?
            }
            Op::Memo(_) | Op::Lazy(_) if self.is_test(kids[0]) => self.kept(w, kids[0], false)?,
            Op::Call(f) if kids.is_empty() && self.is_test(n) => self.called(w, f, kids, false, |p, w, body| p.kept(w, body, false))?,
            Op::Filter(s) if self.stays_apart(kids[1]) => match self.operand(w, kids[1])? {
                Held::Val(of) if wanted => Some(Held::Val(self.filter(w, kids, s, Some(of))?)),
                Held::Val(_) | Held::List(_) => None,
                of => Some(Self::filtered(w, of, s, kids[0])),
            },
            Op::Cup | Op::Cap | Op::Minus | Op::Subsets | Op::Seqs | Op::Functions | Op::Records(_) | Op::Product if self.has_test(n) => {
                Some(self.made(w, op, kids)?)
            }
            _ => None,
        })
    }

    /// The value of a set that is a part of another, also where it can't be written out, as `{n \in Nat : n > 0}`:
    /// TLC holds that as it is. Any other failure is the spec's.
    fn operand(&self, w: &mut Worker, set: NodeId) -> Out<Held> {
        let mark = w.mark();
        let kept = if self.has_test(set) { self.kept(w, set, true).map_err(|e| self.place(set, e)) } else { Ok(None) };
        let made = match kept {
            Ok(None) => self.eval(w, set).map(Held::Val),
            Ok(Some(kept)) => Ok(kept),
            Err(e) => Err(e),
        };
        match made {
            Ok(set) => Ok(set),
            Err(mut e) => match e.held.take() {
                Some(held) => {
                    w.back(mark);
                    Ok(*held)
                }
                None => Err(e),
            },
        }
    }

    /// [`Program::operand`] for sets that are the parts of one: beside one that can't be written out, what isn't a
    /// set is the failure.
    fn set_operands(&self, w: &mut Worker, kids: &[NodeId]) -> Out<Parts> {
        let sets = kids.iter().map(|&k| self.operand(w, k)).collect::<Out<Vec<_>>>()?;
        if let Some(all) = sets.iter().map(Held::val).collect() {
            return Ok(Ok(all));
        }
        for v in sets.iter().filter_map(Held::val) {
            self.is_set(v)?;
        }
        Ok(Err(sets.into()))
    }

    /// Fails for what isn't a set.
    fn is_set(&self, v: Val) -> Out<()> {
        if self.values.as_set(v).is_none() && self.values.as_sym(v).is_none() { self.values.elems(v).map(drop) } else { Ok(()) }
    }

    /// Whether `set` is a `SUBSET S` with too many sets in it to list.
    fn is_large(&self, set: Val) -> bool {
        let vals = &self.values;
        matches!(vals.as_sym(set), Some(&Sym::Subsets(of)) if !vals.elems(of).is_ok_and(|all| all.len() <= SUBSETS_OF))
    }

    /// Whether a filter couldn't be written out because it is of [too many](Self::is_large) subsets: its test wasn't asked.
    fn is_too_large(&self, e: &Fault) -> bool {
        matches!(e.held.as_deref(), Some(Held::Filter(of, ..)) if matches!(**of, Held::Val(of) if self.is_large(of)))
    }

    /// Whether `n` is a filter that goes only through the subsets between some bounds, or a definition of one: that is a
    /// function without parameters, which is called once.
    fn is_narrowed(&self, n: NodeId) -> bool {
        let op = |n: NodeId| self.nodes[n as usize].op;
        let inside = |mut n: NodeId| {
            while let Op::Once(_) | Op::Memo(_) | Op::Early(_) = op(n) {
                n = self.kids(n)[0];
            }
            n
        };
        let mut n = inside(n);
        if let (Op::Call(f), []) = (op(n), self.kids(n)) {
            n = inside(self.funcs[f as usize].body);
        }
        matches!(op(n), Op::Filter(_)) && matches!(op(self.kids(n)[1]), Op::Between(_))
    }

    /// [`Program::each`] of the part that the node `n` has the value of, in a function too.
    fn each_part(&self, w: &mut Worker, n: NodeId, f: &mut dyn FnMut(&Self, &mut Worker, Val) -> Out<bool>) -> Out<bool> {
        let kids = self.kids(n);
        let part = match self.nodes[n as usize].op {
            Op::Call(func) => return self.each_called(w, func, f),
            Op::Early(i) => self.early_part(w, i, kids),
            _ => kids[0],
        };
        self.each(w, part, f)
    }

    /// [`Program::each`] of what the function `func`, which has no parameters, gives.
    fn each_called(&self, w: &mut Worker, func: u32, f: &mut dyn FnMut(&Self, &mut Worker, Val) -> Out<bool>) -> Out<bool> {
        let func = &self.funcs[func as usize];
        let from = w.slots.len();
        w.slots.resize(from + func.frame as usize, UNSET);
        let base = std::mem::replace(&mut w.base, from);
        w.through += 1;
        let done = self.each(w, func.body, &mut |p, w, v| {
            let inside = std::mem::replace(&mut w.base, base);
            let stop = f(p, w, v);
            w.base = inside;
            stop
        });
        w.through -= 1;
        w.base = base;
        w.slots.truncate(from);
        // What failed is kept: `f` ran in the caller's frame, whose slots may say so.
        done
    }

    /// Calls `f` with each value of the set `set` gives, in order, until it says to stop; whether it did.
    fn each(&self, w: &mut Worker, set: NodeId, f: &mut dyn FnMut(&Self, &mut Worker, Val) -> Out<bool>) -> Out<bool> {
        self.each_to(w, set, Through::Any, f)
    }

    /// The same, or to write out a filter of `set`: then all of `SUBSET S` is gone through, and it fails if there are too
    /// many to list. The filter is then asked about a value, as in TLC, where `SUBSET S` may fail for it.
    ///
    /// A loop over a filter goes between the filter's bounds only in `Init`, and only if there are too many subsets to
    /// list, which is an error otherwise. Where there are fewer, a bound could ask what the loop never comes to.
    fn each_to(&self, w: &mut Worker, set: NodeId, how: Through, f: &mut dyn FnMut(&Self, &mut Worker, Val) -> Out<bool>) -> Out<bool> {
        let kids = self.kids(set);
        let write = how == Through::Written;
        let range = match self.nodes[set as usize].op {
            Op::Range => Some((self.int(w, kids[0])?, self.int(w, kids[1])?)),
            Op::Filter(s) => {
                // Over a set that is written out, TLC works the whole filter out before anything is asked of
                // it: an element that is never looked at can fail too.
                let of = match self.operand(w, kids[1])? {
                    Held::Val(of) => of,
                    of => return self.each_filtered(w, set, of, how, f),
                };
                if listed(&self.values, of) {
                    let mut kept = Vec::new();
                    self.each_of(w, of, &mut |p, w, v| {
                        w.put(s, v);
                        if p.test(w, kids[0])? {
                            kept.push(v);
                        }
                        Ok(false)
                    })?;
                    for v in kept {
                        w.put(s, v);
                        if f(self, w, v)? {
                            return Ok(true);
                        }
                    }
                    return Ok(false);
                }
                if let Op::Between(_) = self.nodes[kids[1] as usize].op
                    && !write
                    && w.narrows
                    && self.is_large(of)
                    && let Ok(within) = self.bounds(w, of, kids[1])
                {
                    return within.map_or(Ok(false), |(least, free)| {
                        self.each_between(w, of, &least, &free, &mut |p, w, v| {
                            w.put(s, v);
                            Ok(p.test(w, kids[0])? && f(p, w, v)?)
                        })
                    });
                }
                if let Err(e) = self.values.elems(of) {
                    let held = Self::filtered(w, Held::Val(of), s, kids[0]);
                    return if self.is_set(of).is_ok() { held.fault(e.msg) } else { Err(e) };
                }
                return self.each_of(w, of, &mut |p, w, v| {
                    w.put(s, v);
                    Ok(p.test(w, kids[0])? && f(p, w, v)?)
                });
            }
            Op::Between(_) => {
                let of = self.eval(w, kids[0])?;
                if write {
                    return self.each_of(w, of, f);
                }
                return match self.bounds(w, of, set) {
                    Ok(Some((least, free))) => self.each_between(w, of, &least, &free, f),
                    Ok(None) => Ok(false),
                    // What is wrong with a bound may never come up, or first in another way.
                    Err(_) => self.each_of(w, of, f),
                };
            }
            _ => None,
        };
        if how == Through::Any
            && range.is_none()
            && self.has_test(set)
            && let Some(set) = self.kept(w, set, false)?
        {
            match set {
                Held::Val(set) => return self.each_of(w, set, f),
                set if !self.is_listed(&set) && self.can_list(&set) => return self.each_ahead(w, &set, f),
                _ => {}
            }
        }
        let set = if range.is_some() {
            UNSET
        } else {
            let mark = w.mark();
            match self.eval(w, set) {
                Ok(v) => v,
                Err(e) if !write && w.narrows && self.is_too_large(&e) && w.through < THROUGH && self.is_narrowed(set) => {
                    w.back(mark);
                    return self.each_part(w, set, f);
                }
                Err(e) => {
                    if how == Through::Any
                        && let Some(set) = e.held.as_deref()
                        && !self.is_listed(set)
                        && !matches!(set, Held::Filter(of, ..) if of.val().is_some())
                        && self.can_list(set)
                    {
                        w.back(mark);
                        return self.each_ahead(w, set, f);
                    }
                    return Err(e);
                }
            }
        };
        match range {
            Some((a, b)) => self.each_in(w, a..=b, f),
            None => self.each_of(w, set, f),
        }
    }

    /// [`Program::each_to`] for a filter `n` of the set `of`, which is held.
    #[inline(never)]
    fn each_filtered(
        &self,
        w: &mut Worker,
        n: NodeId,
        of: Held,
        how: Through,
        f: &mut dyn FnMut(&Self, &mut Worker, Val) -> Out<bool>,
    ) -> Out<bool> {
        let Op::Filter(s) = self.nodes[n as usize].op else { return of.unlisted() };
        let (can_list, is_listed) = (self.can_list(&of), self.is_listed(&of));
        let set = Self::filtered(w, of, s, self.kids(n)[0]);
        if !can_list {
            return set.unlisted();
        }
        let f = &mut |p: &Self, w: &mut Worker, v: Val| {
            w.put(s, v);
            f(p, w, v)
        };
        if how == Through::Any && !is_listed {
            return self.each_ahead(w, &set, f);
        }
        let set = self.written(w, set)?;
        self.each_of(w, set, f)
    }

    /// [`Program::each`] of a set that there is a value of.
    fn each_of(&self, w: &mut Worker, set: Val, f: &mut dyn FnMut(&Self, &mut Worker, Val) -> Out<bool>) -> Out<bool> {
        if let Some(&Sym::Range(a, b)) = self.values.as_sym(set) {
            return self.each_in(w, a..=b, f);
        }
        let all = match self.values.elems(set) {
            Ok(all) => all,
            Err(e) if self.values.as_sym(set).is_some() => return Held::Val(set).fault(e.msg),
            Err(e) => return Err(e),
        };
        for &v in all {
            if f(self, w, v)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// [`Program::between`] for `n`, an [`Op::Between`] of `set`. If it fails, `set` can still be gone through.
    fn bounds(&self, w: &mut Worker, set: Val, n: NodeId) -> Out<Option<(Vec<Val>, Vec<Val>)>> {
        let Op::Between(above) = self.nodes[n as usize].op else { return fault("no bounds") };
        let mark = w.mark();
        let within = w.early(|w| self.between(w, set, &self.kids(n)[1..], above as usize));
        if within.is_err() {
            w.back(mark);
        }
        within
    }

    /// What every set in `set`, a `SUBSET S`, has in it that is in each of the first `above` sets of `bounds` and has
    /// each of the others in it, and what it may have; nothing if there is none. It fails if a set of `S`'s elements may
    /// not be comparable with one of them.
    fn between(&self, w: &mut Worker, set: Val, bounds: &[NodeId], above: usize) -> Out<Option<(Vec<Val>, Vec<Val>)>> {
        let vals = &self.values;
        let Some(&Sym::Subsets(of)) = vals.as_sym(set) else { return fault("not the subsets of a set") };
        let mut free = vals.elems(of)?.to_vec();
        let mut least = Vec::new();
        for (i, &bound) in bounds.iter().enumerate() {
            let bound = self.eval(w, bound)?;
            if i < above {
                let mut kept = Vec::with_capacity(free.len());
                for &v in &free {
                    if vals.contains(bound, v)? {
                        kept.push(v);
                    }
                }
                free = kept;
            } else {
                for &v in vals.elems(bound)? {
                    // `v` is looked for in each subset, so it may be compared with each element that isn't it.
                    vals.elems(of)?.iter().try_for_each(|&e| vals.lookable(e, v))?;
                    if !vals.contains(of, v)? {
                        return Ok(None);
                    }
                    least.push(v);
                }
            }
        }
        if least.iter().any(|v| !free.contains(v)) {
            return Ok(None);
        }
        free.retain(|v| !least.contains(v));
        if free.len() > SUBSETS_OF { fault("too many sets") } else { Ok(Some((least, free))) }
    }

    /// Calls `f` with the sets that have `least` and some of `free` in them, in the order that they have in `set`.
    fn each_between(
        &self,
        w: &mut Worker,
        set: Val,
        least: &[Val],
        free: &[Val],
        f: &mut dyn FnMut(&Self, &mut Worker, Val) -> Out<bool>,
    ) -> Out<bool> {
        let vals = &self.values;
        let of = if let (Some(&Sym::Subsets(of)), false) = (vals.as_sym(set), least.is_empty()) { vals.elems(of)? } else { &[] };
        let mut all = Vec::new();
        each_subset(free, &mut |some| {
            if least.is_empty() {
                return f(self, w, vals.sorted_set(some));
            }
            all.clear();
            all.extend(of.iter().filter(|v| least.contains(v) || some.contains(v)));
            f(self, w, vals.sorted_set(&all))
        })
    }

    /// The elements of `of` that pass a test, as it is in the frame of now.
    #[cold]
    fn filtered(w: &Worker, of: Held, slot: u32, test: NodeId) -> Held {
        let slots = w.slots.get(w.base..).unwrap_or_default();
        let failed = slots.iter().enumerate().filter_map(|(at, &v)| Some((at, w.failed.get(failed(v)?)?.clone())));
        Held::Filter(of.into(), slot, test, Frame { failed: failed.collect(), slots: slots.into() })
    }

    fn each_in(&self, w: &mut Worker, range: RangeInclusive<i32>, f: &mut dyn FnMut(&Self, &mut Worker, Val) -> Out<bool>) -> Out<bool> {
        for n in range {
            if f(self, w, self.values.int(n))? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Calls `f` with a value of each set in the slots from `slot` on, for every choice of them.
    fn nest(&self, w: &mut Worker, sets: &[NodeId], slot: u32, f: &mut dyn FnMut(&Self, &mut Worker) -> Out<bool>) -> Out<bool> {
        let [set, rest @ ..] = sets else { return f(self, w) };
        self.each(w, *set, &mut |p, w, v| {
            w.put(slot, v);
            if rest.is_empty() { f(p, w) } else { p.nest(w, rest, slot + 1, f) }
        })
    }

    /// [`Program::nest`] for the steps of an action. In a simulation it goes in TLC's order, which says what is drawn: of
    /// `\E x \in S, y \in T` the first name changes the fastest.
    fn nest_steps(&self, w: &mut Worker, sets: &[NodeId], slot: u32, f: &mut dyn FnMut(&Self, &mut Worker) -> Out<bool>) -> Out<bool> {
        let [rest @ .., set] = sets else { return f(self, w) };
        if !w.simulates {
            return self.nest(w, sets, slot, f);
        }
        self.each(w, *set, &mut |p, w, v| {
            w.put(slot + small(rest.len()), v);
            p.nest_steps(w, rest, slot, f)
        })
    }

    fn function(&self, w: &mut Worker, kids: &[NodeId], slot: u32) -> Out<Val> {
        let vals = &self.values;
        let sets = &kids[1..];
        let dom = if let [one] = sets {
            self.eval(w, *one)?
        } else {
            vals.sym(&Sym::Product(sets.iter().map(|&s| self.eval(w, s)).collect::<Out<_>>()?))
        };
        let dom = vals.full(dom)?;
        let from = w.stack.len();
        for &x in vals.elems(dom)? {
            if sets.len() == 1 {
                w.put(slot, x);
            } else {
                for (i, &part) in self.seq(x)?.iter().enumerate() {
                    w.put(slot + small(i), part);
                }
            }
            let v = self.eval(w, kids[0])?;
            let v = vals.full(v)?;
            w.stack.push(v);
        }
        let v = vals.fun(dom, &w.stack[from..]);
        w.stack.truncate(from);
        Ok(v)
    }

    /// `f` with the value of the node `new` at the path on the stack from `at` to `end`.
    fn except(&self, w: &mut Worker, f: Val, at: usize, end: usize, slot: u32, new: NodeId) -> Out<Val> {
        if at == end {
            w.put(slot, f);
            let v = self.eval(w, new)?;
            return self.values.full(v);
        }
        self.values.except(f, w.stack[at], |old| self.except(w, old, at + 1, end, slot, new))
    }

    fn call(&self, w: &mut Worker, f: u32, args: &[NodeId], own: bool) -> Out<Val> {
        self.called(w, f, args, own, Self::eval)
    }

    /// What an [`Op::Pass`] made: which of [`Program::passed`] it is, and the values that it captures.
    fn passed_op(&self, of: Val) -> Out<(PassedOp, &[Val])> {
        let parts = self.values.as_seq(of).and_then(<[Val]>::split_first);
        let known = parts.and_then(|(&i, captured)| Some((*self.passed.get(usize::try_from(self.values.as_int(i)?).ok()?)?, captured)));
        known.map_or_else(|| fault("a value stands for an operator here"), Ok)
    }

    fn use_passed(&self, w: &mut Worker, of: Val, args: &[NodeId]) -> Out<Val> {
        let (op, captured) = self.passed_op(of)?;
        let own = self.funcs[op.func as usize].captured as usize;
        self.called_with(w, op.func, args, |w| w.slots.extend(&captured[..own]), Self::eval)
    }

    /// What `f` gives for the body of a function, called with those arguments.
    fn called<T>(
        &self,
        w: &mut Worker,
        f: u32,
        args: &[NodeId],
        own: bool,
        of: impl FnOnce(&Self, &mut Worker, NodeId) -> Out<T>,
    ) -> Out<T> {
        let func = &self.funcs[f as usize];
        let captured = if own { func.params..func.params + func.captured } else { 0..0 };
        self.called_with(w, f, args, |w| captured.for_each(|s| w.slots.push(w.slot(s))), of)
    }

    /// The same, where `captured` puts the values of what it captures after the slots that are in use.
    fn called_with<T>(
        &self,
        w: &mut Worker,
        f: u32,
        args: &[NodeId],
        captured: impl FnOnce(&mut Worker),
        of: impl FnOnce(&Self, &mut Worker, NodeId) -> Out<T>,
    ) -> Out<T> {
        let func = &self.funcs[f as usize];
        if w.depth >= DEEPEST {
            return fault(format!("`{}` calls itself more than {DEEPEST} times deep", func.name));
        }
        let from = w.slots.len();
        self.given(w, args);
        captured(w);
        w.slots.resize(from + func.frame as usize, UNSET);
        // Not before the arguments: one may be the first to read a definition of the caller, whose slot keeps why it failed.
        let failures = w.failed.len();
        let base = std::mem::replace(&mut w.base, from);
        w.depth += 1;
        let v = of(self, w, func.body);
        w.depth -= 1;
        w.base = base;
        w.slots.truncate(from);
        w.failed.truncate(failures);
        v
    }

    /// Puts the values of a call's arguments after the slots that are in use.
    fn given(&self, w: &mut Worker, args: &[NodeId]) {
        for &a in args {
            // One that failed already is the same here.
            if let Op::Slot(s) = self.nodes[a as usize].op
                && failed(w.slot(s)).is_some()
            {
                w.slots.push(w.slot(s));
                continue;
            }
            let mark = w.mark();
            let v = match w.early(|w| self.eval(w, a)).and_then(|v| self.values.full(v).or(Ok(v))) {
                Ok(v) => v,
                Err(e) => {
                    w.back(mark);
                    w.fail(*e)
                }
            };
            w.slots.push(v);
        }
    }

    /// What a memo's answer holds for while notes are taken: this one piece that is worked out. What was read for the
    /// answer is in its notes already, and the state is the same all through. But what is read of a next value that is
    /// [`SAME`] or [`CHANGED`] is another than of one that was set: so which of these each is, is in it too, and the
    /// values that they stand for are put in `inputs`.
    fn noted_in(&self, w: &Worker, m: u32, inputs: &mut [Val; INPUTS]) -> Out<u64> {
        let mut kinds = u64::from(w.notes.next);
        for (is, from) in inputs.iter_mut().zip(&self.memos[m as usize].inputs) {
            kinds <<= 2;
            let Input::Prime(v) = *from else { continue };
            if *is == SAME {
                kinds |= 1;
                *is = w.state[v as usize];
            } else if *is == CHANGED {
                kinds |= 2;
                *is = self.changed(w, v)?;
            }
        }
        Ok(w.notes.work << (2 * INPUTS + 1) | kinds)
    }

    /// The value of `n`, looked up by the memo's inputs, or worked out and remembered.
    fn remembered(&self, w: &mut Worker, m: u32, n: NodeId) -> Out<Val> {
        // Slots alone are the same in every piece, and nothing that notes are of is read for the answer.
        let memo = &self.memos[m as usize];
        let slots = memo.inputs.iter().all(|i| matches!(i, Input::Slot(_)));
        let in_piece = w.notes.on && !slots;
        let count = memo.like as usize + if in_piece { self.memos.len() } else { 0 };
        let (asked, knew) = w.asked[count];
        // Not worth it here: too few answers were known.
        if asked == u32::MAX {
            return self.eval(w, n);
        }
        let mut inputs = [UNSET; INPUTS];
        for (to, from) in inputs.iter_mut().zip(&memo.inputs) {
            *to = match *from {
                Input::Slot(s) => w.slot(s),
                Input::Var(v) => w.state[v as usize],
                Input::Prime(v) => w.next[v as usize],
            };
        }
        // The answers of `Init` are its own. What is noted is a larger number.
        let noted = if in_piece { self.noted_in(w, m, &mut inputs)? } else { u64::from(w.initial) };
        if w.memo.is_empty() {
            w.memo = vec![Remembered { memo: u32::MAX, noted: 0, inputs: [UNSET; INPUTS], value: UNSET }; REMEMBERED];
        }
        #[expect(clippy::cast_possible_truncation, reason = "any bits do")]
        let hash = crate::table::hash(memo.like ^ noted as u32, inputs.iter().map(|v| v.0));
        #[expect(clippy::cast_possible_truncation, reason = "any bits of a hash do")]
        let at = hash as usize & (REMEMBERED - 1);
        let known = &w.memo[at];
        if known.memo == memo.like && known.noted == noted && known.inputs == inputs {
            let v = known.value;
            w.asked[count] = (asked + 1, knew + 1);
            return Ok(v);
        }
        w.asked[count] = if asked >= 4096 && knew < asked / 8 {
            (u32::MAX, 0)
        } else if asked >= 1 << 20 {
            (asked / 2, knew / 2)
        } else {
            (asked + 1, knew)
        };
        let v = self.eval(w, n)?;
        // An argument that failed says so again only from its own error.
        if !inputs.iter().any(|&v| failed(v).is_some()) {
            w.memo[at] = Remembered { memo: memo.like, noted, inputs, value: v };
        }
        Ok(v)
    }

    #[expect(clippy::too_many_lines, reason = "an arm for each operator")]
    fn lib(&self, w: &mut Worker, l: Lib, kids: &[NodeId]) -> Out<Val> {
        let vals = &self.values;
        // `Print` and `Assert` say what is wrong only when it is.
        if l == Lib::Assert {
            if self.test(w, kids[0])? {
                return Ok(TRUE);
            }
            let said = self.eval(w, kids[1])?;
            return spec_fault(format!("Assert failed: {}", vals.show(said)));
        }
        let through = l == Lib::Cardinality
            && match self.nodes[kids[0] as usize].op {
                Op::Filter(_) => true,
                _ if w.narrows && self.is_narrowed(kids[0]) => {
                    let mark = w.mark();
                    match self.eval(w, kids[0]) {
                        Ok(v) => return Ok(vals.int(i32::try_from(vals.elems(v)?.len()).unwrap_or(i32::MAX))),
                        Err(e) if self.is_too_large(&e) => w.back(mark),
                        Err(e) => return Err(e),
                    }
                    true
                }
                _ => false,
            };
        if through {
            let mut n = 0;
            self.each_to(w, kids[0], Through::Sorted, &mut |_, _, _| {
                n += 1;
                Ok(false)
            })?;
            return Ok(vals.int(n));
        }
        if l == Lib::IsFiniteSet && self.has_test(kids[0]) && self.kept(w, kids[0], false)?.is_some_and(|set| self.can_list(&set)) {
            return Ok(TRUE);
        }
        let mut args = [UNSET; 5];
        for (to, &k) in args.iter_mut().zip(kids) {
            *to = match self.eval(w, k) {
                Err(e) if l == Lib::IsFiniteSet && e.held.as_deref().is_some_and(|set| self.can_list(set)) => return Ok(TRUE),
                v => v?,
            };
        }
        let [a, b, c, ..] = args;
        let size = |n: usize| vals.int(i32::try_from(n).unwrap_or(i32::MAX));
        Ok(match l {
            Lib::Len => match vals.as_str(a) {
                Some(s) => size(s.chars().count()),
                None => size(self.seq(a)?.len()),
            },
            // TLC has the first character of a string, and the rest of it.
            Lib::Head | Lib::Tail if vals.as_str(a).is_some_and(|s| !s.is_empty()) => {
                let s = vals.as_str(a).unwrap_or_default();
                let (first, rest) = s.split_at(s.chars().next().map_or(0, char::len_utf8));
                vals.str(if l == Lib::Head { first } else { rest })
            }
            Lib::Head => match self.seq(a)?.first() {
                Some(&v) => v,
                None => return spec_fault("Head of an empty sequence"),
            },
            Lib::Tail => match self.seq(a)?.split_first() {
                Some((_, rest)) => vals.seq(rest),
                None => return spec_fault("Tail of an empty sequence"),
            },
            Lib::Append => vals.append(a, b)?,
            Lib::Concat => match (vals.as_str(a), vals.as_str(b)) {
                (Some(x), Some(y)) => vals.str(&format!("{x}{y}")),
                _ => vals.seq(&[self.seq(a)?, self.seq(b)?].concat()),
            },
            Lib::SubSeq => {
                let (Some(m), Some(n)) = (vals.as_int(b), vals.as_int(c)) else {
                    return fault(format!("SubSeq from {} to {}, which aren't both integers", vals.show(b), vals.show(c)));
                };
                if let Some(s) = vals.as_str(a) {
                    let from = usize::try_from(m.max(1) - 1).unwrap_or(0);
                    let count = usize::try_from(i64::from(n) - i64::from(m.max(1)) + 1).unwrap_or(0);
                    return Ok(vals.str(&s.chars().skip(from).take(count).collect::<String>()));
                }
                let s = self.seq(a)?;
                if m > n {
                    return Ok(EMPTY_SEQ);
                }
                let part = usize::try_from(m).ok().and_then(|m| m.checked_sub(1)).zip(usize::try_from(n).ok());
                match part.and_then(|(m, n)| s.get(m..n)) {
                    Some(part) => vals.seq(part),
                    None => return fault(format!("SubSeq from {m} to {n} of a sequence of {}", s.len())),
                }
            }
            Lib::Cardinality => match vals.as_sym(a) {
                Some(&Sym::Range(from, to)) => match to.checked_sub(from).and_then(|n| n.checked_add(1)) {
                    Some(n) => vals.int(n),
                    None => return fault("the set is too large to count"),
                },
                _ => size(vals.elems(a)?.len()),
            },
            Lib::IsFiniteSet => Val::bool(vals.is_finite(a)?),
            Lib::ToString => vals.str(&vals.show(a)),
            Lib::Print => {
                if !w.quiet {
                    println!("{}  {}", vals.show(a), vals.show(b));
                }
                b
            }
            Lib::PrintT => {
                if !w.quiet {
                    println!("{}", vals.show(a));
                }
                TRUE
            }
            Lib::Assert => TRUE,
            Lib::Pair => {
                let a = vals.full(a)?;
                vals.fun(vals.sorted_set(&[a]), &[vals.full(b)?])
            }
            Lib::Merge => {
                let mut pairs = self.pairs(a)?;
                let of_a = pairs.len();
                // One pair, or a few, are quicker to look through than to put in a table.
                let table: HashSet<Val> = if of_a > 32 { pairs.iter().map(|p| p.0).collect() } else { HashSet::new() };
                for p in self.pairs(b)? {
                    let had = if of_a > 32 { table.contains(&p.0) } else { pairs[..of_a].iter().any(|q| q.0 == p.0) };
                    if !had {
                        pairs.push(p);
                    }
                }
                vals.fun_of(&pairs)?
            }
            Lib::Permutations => {
                let dom = vals.full(a)?;
                let mut all = Vec::new();
                permute(&mut vals.elems(dom)?.to_vec(), 0, &mut |p| all.push(vals.fun(dom, p)));
                vals.set(&mut all)?
            }
            Lib::TlcEval => vals.full(a)?,
            Lib::TlcGet => {
                if let Some(name) = vals.as_str(a) {
                    if name == "level" {
                        return Ok(vals.int(i32::try_from(w.level).unwrap_or(i32::MAX)));
                    }
                    // With this property TLC checks `\cdot`, which is always done here.
                    if name == "-Dtlc2.tool.impl.Tool.cdot" {
                        return Ok(vals.str("true"));
                    }
                    if let Some(counts) = &w.registers.counts {
                        if counts.simulates && matches!(name, "stats" | "queue" | "distinct" | "generated" | "diameter") {
                            return fault(format!("TLCGet(\"{name}\") has no value in a simulation: it is about a search of all states"));
                        }
                        if name == "stats" {
                            return counts.all(vals);
                        }
                        if let Some(n) = counts.named(name) {
                            return match i32::try_from(n) {
                                Ok(n) => Ok(vals.int(n)),
                                Err(_) => fault(format!("TLCGet(\"{name}\") is {n}, over 2147483647")),
                            };
                        }
                    }
                    if matches!(name, "stats" | "queue" | "distinct" | "generated" | "diameter" | "duration") {
                        return fault(format!("TLCGet(\"{name}\") before the check starts"));
                    }
                    if name == "config" {
                        return fault("`TLCGet(\"config\")` can only be checked with one of its fields: `TLCGet(\"config\").mode`");
                    }
                    if !name.starts_with(NAMED) {
                        return fault(format!("TLCGet(\"{name}\") can't be checked: it is about TLC itself, or no name that it has"));
                    }
                } else if vals.as_int(a).is_none_or(|n| n < 0) {
                    return fault(format!("TLCGet of {}, which isn't a natural number or a name", vals.show(a)));
                }
                match w.registers.set.iter().find(|r| r.0 == a) {
                    Some(r) => r.1,
                    None => return fault(format!("TLCGet({}) before a TLCSet", vals.show(a))),
                }
            }
            Lib::TlcSet => {
                match vals.as_str(a) {
                    // Only TRUE does something, and anything else is no error.
                    Some("exit") => {
                        w.registers.exit |= b == TRUE;
                        return Ok(TRUE);
                    }
                    Some("pause") => {
                        if b == TRUE && w.registers.pauses {
                            pause()?;
                        }
                        return Ok(TRUE);
                    }
                    Some(name) if name.starts_with(NAMED) => {}
                    None if vals.as_int(a).is_some_and(|n| n >= 0) => {}
                    _ => return fault(format!("TLCSet of {}, which isn't a natural number or a name that can be set", vals.show(a))),
                }
                let b = vals.full(b)?;
                match w.registers.set.iter_mut().find(|r| r.0 == a) {
                    Some(r) => r.1 = b,
                    None => w.registers.set.push((a, b)),
                }
                TRUE
            }
            Lib::RandomElement => {
                let all = vals.elems(a)?;
                if all.is_empty() {
                    return fault("RandomElement of an empty set");
                }
                all[crate::value::draw(&mut w.random, all.len())]
            }
            Lib::RandomPick => match vals.as_int(a).and_then(|k| usize::try_from(k).ok()) {
                Some(k) => vals.some_of(k, b, &mut w.random)?,
                None => return fault(format!("{} isn't a number of elements", vals.show(a))),
            },
            Lib::Atoi => match vals.as_str(a).and_then(|s| s.parse().ok()) {
                Some(n) => vals.int(n),
                None => return fault(format!("atoi of {}, which isn't a string that is a number", vals.show(a))),
            },
            Lib::Java(j) => match j {
                Java::ToJson(to) => vals.str(&crate::json::text(vals, a, to)?),
                Java::ToCbor => vals.seq(&crate::cbor::encode(vals, a)?.into_iter().map(|b| vals.int(b.into())).collect::<Vec<_>>()),
                Java::FromCbor => crate::cbor::of_seq(vals, a)?,
                Java::Svg => {
                    let mut out = String::new();
                    crate::drawn::svg(vals, a, &mut out)?;
                    vals.str(&out)
                }
                Java::Ring => crate::drawn::ring(vals, &args)?,
                Java::ChiSquare => Val::bool(crate::drawn::chi_square(vals, a, b, c)?),
            },
            Lib::Read(r, _) => crate::files::read(vals, r, &args)?,
            Lib::Write(to) => crate::files::write(vals, to, &args, w.again)?,
            Lib::Run(_) if !self.may_run => {
                return fault("the spec runs a program here, and may do so only with `--allow-exec`");
            }
            Lib::Run(r) => {
                let given = (r, args.iter().map(|&v| vals.full(v)).collect::<Out<Vec<_>>>()?);
                let ran = || self.ran.lock().unwrap_or_else(PoisonError::into_inner);
                if w.again {
                    let Some(&said) = ran().get(&given) else {
                        return fault("a program isn't run once more to say more of a step");
                    };
                    return Ok(said);
                }
                let said = crate::files::run(vals, r, &given.1)?;
                ran().insert(given, said);
                said
            }
            Lib::JavaTime => {
                let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_secs());
                vals.int(i32::try_from(now & 0x7FFF_FFFF).unwrap_or(0))
            }
        })
    }

    /// A function's arguments, each with its value.
    fn pairs(&self, f: Val) -> Out<Vec<(Val, Val)>> {
        let Some(dom) = self.values.domain_of(f)? else {
            return fault(format!("expected a function, found {}", self.values.show(f)));
        };
        self.values.elems(dom)?.iter().map(|&x| Ok((x, self.values.apply(f, x)?))).collect()
    }

    // Actions. `INIT` says that it is an `Init`, which gives the variables of the state their values.

    fn then<const INIT: bool>(&self, w: &mut Worker, rest: Option<&Rest>, found: &mut Found) -> Out<bool> {
        let Some(rest) = rest else { return found(w) };
        match rest.act {
            Todo::All(a, from) => self.all::<INIT>(w, a, from, rest.then, found),
            Todo::These([]) => self.then::<INIT>(w, rest.then, found),
            Todo::Return(to) => {
                let base = std::mem::replace(&mut w.base, to);
                let stop = self.then::<INIT>(w, rest.then, found);
                w.base = base;
                stop
            }
            Todo::These([first, more @ ..]) => self.act::<INIT>(w, *first, Some(&Rest { act: Todo::These(more), then: rest.then }), found),
        }
    }

    fn all<const INIT: bool>(&self, w: &mut Worker, a: ActId, from: usize, then: Option<&Rest>, found: &mut Found) -> Out<bool> {
        let Act::All(all) = &self.acts[a as usize] else { return Ok(false) };
        // What doesn't branch is done here; the rest waits for each branch of what does.
        for (i, &part) in all.iter().enumerate().skip(from) {
            let last = i + 1 == all.len();
            match &self.acts[part as usize] {
                Act::Guard(n) => {
                    if !self.test(w, *n)? {
                        return Ok(false);
                    }
                }
                _ if last => return self.act::<INIT>(w, part, then, found),
                _ => return self.act::<INIT>(w, part, Some(&Rest { act: Todo::All(a, i + 1), then }), found),
            }
        }
        self.then::<INIT>(w, then, found)
    }

    /// Does the `body` of `a`, which is noted for as long as that and the rest take.
    fn through<const INIT: bool>(&self, w: &mut Worker, a: ActId, body: ActId, rest: Option<&Rest>, found: &mut Found) -> Out<bool> {
        if !self.coverage {
            return self.act::<INIT>(w, body, rest, found);
        }
        w.inside_of.push(a);
        let stop = self.act::<INIT>(w, body, rest, found);
        w.inside_of.pop();
        stop
    }

    /// Does `a` in every way it can be done, each followed by the rest; whether to stop.
    #[expect(clippy::too_many_lines, reason = "an arm for each kind of action")]
    fn act<const INIT: bool>(&self, w: &mut Worker, a: ActId, rest: Option<&Rest>, found: &mut Found) -> Out<bool> {
        match &self.acts[a as usize] {
            Act::All(_) => self.all::<INIT>(w, a, 0, rest, found),
            Act::Any(any) => {
                let named = w.named;
                for &a in any {
                    w.named = named;
                    if self.act::<INIT>(w, a, rest, found)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Act::If(c, a, b) => {
                let which = if self.test(w, *c)? { *a } else { *b };
                self.act::<INIT>(w, which, rest, found)
            }
            Act::Case(arms, other) => {
                for &(c, a) in arms {
                    if self.test(w, c)? {
                        return self.act::<INIT>(w, a, rest, found);
                    }
                }
                match other {
                    Some(o) => self.act::<INIT>(w, *o, rest, found),
                    None => fault("no condition of a CASE in an action holds, and it has no OTHER"),
                }
            }
            Act::Exists(slot, sets, body) => {
                let named = w.named;
                self.nest_steps(w, sets, *slot, &mut |p, w| {
                    w.named = named;
                    p.act::<INIT>(w, *body, rest, found)
                })
            }
            Act::Forall(slot, sets, body) => {
                let mut choices = Vec::new();
                self.nest(w, sets, *slot, &mut |_, w| {
                    choices.push((0..sets.len()).map(|i| w.slot(slot + small(i))).collect::<Vec<_>>());
                    Ok(false)
                })?;
                self.every::<INIT>(w, &choices, *slot, *body, rest, found)
            }
            Act::Let(slot, a) => {
                w.put(*slot, UNSET);
                self.act::<INIT>(w, *a, rest, found)
            }
            Act::Guard(n) => Ok(self.test(w, *n)? && self.then::<INIT>(w, rest, found)?),
            Act::Late(n, a) => {
                let given = if INIT { &w.state } else { &w.next };
                let last = if given.contains(&UNSET) { return self.act::<INIT>(w, *a, rest, found) } else { *n };
                Ok(self.test(w, last)? && self.then::<INIT>(w, rest, found)?)
            }
            Act::Set(var, n) if !INIT && w.notes.on && w.next[*var as usize] == UNSET => self.note_set(w, *var, *n, rest, found),
            Act::Set(var, n) => {
                let v = self.eval(w, *n)?;
                let v = self.values.full(v)?;
                self.give::<INIT>(w, *var, v, rest, found)
            }
            Act::In(var, n) => {
                let given = if INIT { w.state[*var as usize] } else { w.next[*var as usize] };
                if given != UNSET {
                    let given = if INIT { given } else { self.next_value(w, *var)? };
                    return Ok(self.is_in(w, given, *n)? && self.then::<INIT>(w, rest, found)?);
                }
                // Asking whether one value is in a large set is quicker than going through it. Where that can't be said, as of
                // a value of another kind, it is gone through.
                if let Some(v) = w.wants(*var) {
                    match self.asked_in(w, v, *n) {
                        Ok(is) => return Ok(is && self.give::<INIT>(w, *var, v, rest, found)?),
                        Err(_) if self.is_plain(w, *n) => return Ok(false),
                        Err(_) => {}
                    }
                }
                self.each(w, *n, &mut |p, w, v| p.give::<INIT>(w, *var, v, rest, found))
            }
            Act::Same(var) if !INIT && w.notes.on && w.next[*var as usize] == UNSET => {
                w.next[*var as usize] = SAME;
                let stop = self.then::<INIT>(w, rest, found);
                w.next[*var as usize] = UNSET;
                stop
            }
            // Said twice: it is the same already, whatever it is.
            Act::Same(var) if !INIT && w.notes.on && w.next[*var as usize] == SAME => self.then::<INIT>(w, rest, found),
            Act::Same(var) => {
                let v = self.unmoved(w, *var)?;
                if w.notes.on {
                    w.notes.read(*var, false, Part::Whole, v);
                }
                self.give::<INIT>(w, *var, v, rest, found)
            }
            Act::Named(_, _, body) => {
                w.named = a;
                self.through::<INIT>(w, a, *body, rest, found)
            }
            Act::Inside(_, _, body) => self.through::<INIT>(w, a, *body, rest, found),
            Act::Call(f, args, own) => {
                let func = &self.step_funcs[*f as usize];
                let captured = if *own { func.params..func.params + func.captured } else { 0..0 };
                self.step_of::<INIT>(w, *f, args, |w| captured.for_each(|s| w.slots.push(w.slot(s))), rest, found)
            }
            Act::Passed(of, args) => self.step_passed::<INIT>(w, *of, args, rest, found),
            Act::Compose(a, b) => {
                // What is noted of a step is of one state.
                let on = std::mem::replace(&mut w.notes.on, false);
                let stop = self.compose(w, *a, *b, rest, found);
                w.notes.on = on;
                stop
            }
        }
    }

    /// The value that `UNCHANGED` gives a variable: in the second action of a `\cdot` it may have none.
    fn unmoved(&self, w: &Worker, var: u32) -> Out<Val> {
        match w.state[var as usize] {
            UNSET => fault(format!("the variable `{}` has no value yet", self.variable(var))),
            v => Ok(v),
        }
    }

    /// The step that a use of an operator makes that was passed, or what follows if it only tests and holds.
    fn step_passed<const INIT: bool>(
        &self,
        w: &mut Worker,
        of: NodeId,
        args: &[NodeId],
        rest: Option<&Rest>,
        found: &mut Found,
    ) -> Out<bool> {
        let of = self.eval(w, of)?;
        let (op, captured) = self.passed_op(of)?;
        if let Some(step) = op.step {
            let before = self.funcs[op.func as usize].captured as usize;
            return self.step_of::<INIT>(w, step, args, |w| w.slots.extend(&captured[before..]), rest, found);
        }
        match self.use_passed(w, of, args)? {
            TRUE => self.then::<INIT>(w, rest, found),
            FALSE => Ok(false),
            v => fault(format!("expected TRUE or FALSE, found {}", self.values.show(v))),
        }
    }

    /// Each step of `b` from each state that a step of `a` leads to. As in TLC, all those of `a` come first. What has its
    /// next value already is where `b` has to lead. A variable that `a` doesn't mention has no value for `b` to read.
    fn compose(&self, w: &mut Worker, a: ActId, b: ActId, rest: Option<&Rest>, found: &mut Found) -> Out<bool> {
        let mut between = Vec::new();
        // What is looked for is where `b` leads.
        let wanted = std::mem::take(&mut w.wanted);
        let given = std::mem::replace(&mut w.next, vec![UNSET; self.vars.len() + self.mapped as usize]);
        let done = self.act::<false>(w, a, None, &mut |w| {
            between.push(w.next.clone());
            Ok(false)
        });
        (w.wanted, w.next) = (wanted, given);
        done?;
        let (from, level) = (w.state.clone(), w.level);
        for state in between {
            (w.state, w.level) = (state, level + 1);
            let stop = self.act::<false>(w, b, None, &mut |w| {
                let state = std::mem::replace(&mut w.state, from.clone());
                w.level = level;
                let stop = self.then::<false>(w, rest, found);
                (w.state, w.level) = (state, level + 1);
                stop
            });
            w.state.clone_from(&from);
            w.level = level;
            if stop? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The step that a use of the operator `f`, which uses itself or was passed, makes; `captured` is as in `called_with`.
    fn step_of<const INIT: bool>(
        &self,
        w: &mut Worker,
        f: u32,
        args: &[NodeId],
        captured: impl FnOnce(&mut Worker),
        rest: Option<&Rest>,
        found: &mut Found,
    ) -> Out<bool> {
        let func = &self.step_funcs[f as usize];
        if w.depth >= DEEPEST {
            return fault(format!("`{}` calls itself more than {DEEPEST} times deep", func.name));
        }
        let from = w.slots.len();
        self.given(w, args);
        captured(w);
        w.slots.resize(from + func.frame as usize, UNSET);
        let base = w.base;
        let back = Rest { act: Todo::Return(base), then: rest };
        // Where nothing follows in this frame, what follows is in the caller's: else each state that is found at the
        // end of a long recursion would go back through all of it.
        let back = rest.filter(|r| matches!(r.act, Todo::Return(_))).unwrap_or(&back);
        w.base = from;
        w.depth += 1;
        let stop = self.act::<INIT>(w, func.body, Some(back), found);
        w.depth -= 1;
        w.base = base;
        w.slots.truncate(from);
        // What failed is kept: what follows the call ran in the caller's frame, whose slots may hold it.
        stop
    }

    fn give<const INIT: bool>(&self, w: &mut Worker, var: u32, v: Val, rest: Option<&Rest>, found: &mut Found) -> Out<bool> {
        let to = if INIT { &mut w.state } else { &mut w.next };
        let given = to[var as usize];
        if given != UNSET {
            let given = if INIT { given } else { self.next_value(w, var)? };
            return Ok(self.values.eq(given, v)? && self.then::<INIT>(w, rest, found)?);
        }
        // Equal values are one, and one of another kind is just not the one that is looked for.
        if w.wants(var).is_some_and(|wanted| wanted != v) {
            return Ok(false);
        }
        let to = if INIT { &mut w.state } else { &mut w.next };
        to[var as usize] = v;
        let stop = self.then::<INIT>(w, rest, found);
        (if INIT { &mut w.state } else { &mut w.next })[var as usize] = UNSET;
        stop
    }

    /// The body for each of the choices, one after the other, then the rest.
    fn every<const INIT: bool>(
        &self,
        w: &mut Worker,
        choices: &[Vec<Val>],
        slot: u32,
        body: ActId,
        rest: Option<&Rest>,
        found: &mut Found,
    ) -> Out<bool> {
        let [first, more @ ..] = choices else { return self.then::<INIT>(w, rest, found) };
        for (i, &v) in first.iter().enumerate() {
            w.put(slot + small(i), v);
        }
        // The rest runs inside: its slots are its own, and the choice is put back for each way of the body.
        let target = if INIT { w.state.clone() } else { w.next.clone() };
        let mut ways = Vec::new();
        self.act::<INIT>(w, body, None, &mut |w| {
            ways.push((if INIT { w.state.clone() } else { w.next.clone() }, w.notes.changes.clone()));
            Ok(false)
        })?;
        let had = w.notes.changes.clone();
        for (way, changes) in ways {
            *(if INIT { &mut w.state } else { &mut w.next }) = way;
            w.notes.changes = changes;
            if self.every::<INIT>(w, more, slot, body, rest, found)? {
                return Ok(true);
            }
        }
        *(if INIT { &mut w.state } else { &mut w.next }) = target;
        w.notes.changes = had;
        Ok(false)
    }
}

/// The failure of a part whose value is asked for: the set that it holds isn't what is around it.
#[cold]
#[expect(clippy::unnecessary_box_returns, reason = "a fault is kept in a box, so that a result is small")]
fn only_failed(mut e: Box<Fault>) -> Box<Fault> {
    // TLC has a value for what is held.
    if e.held.take().is_some() {
        e.in_tlc = InTlc::Unsure;
    }
    e
}

/// Whether the value of a node of this kind is that of one of its parts.
fn gives_its_part(op: Op) -> bool {
    match op {
        Op::Once(_) | Op::OnceEach(_) | Op::Early(_) | Op::Memo(_) | Op::Lazy(_) | Op::Let(_) | Op::Between(_) => true,
        _ => matches!(op, Op::Call(_) | Op::CallSelf(_) | Op::If | Op::Case(_)),
    }
}

/// Whether a node of this kind may give a set that can't be written out.
fn makes_sets(op: Op) -> bool {
    match op {
        Op::Filter(_) | Op::Map(_) | Op::SetOf | Op::Cup | Op::Cap | Op::Minus | Op::Union | Op::Subsets => true,
        _ => matches!(op, Op::Seqs | Op::Functions | Op::Records(_) | Op::Product),
    }
}

/// Whether TLC holds the set as a list of its elements: one that is written out, or a range.
fn listed(vals: &Values, set: Val) -> bool {
    matches!(vals.as_sym(set), None | Some(Sym::Range(..)))
}

/// Every order of `all[from..]`.
fn permute(all: &mut [Val], from: usize, f: &mut impl FnMut(&[Val])) {
    if from + 1 >= all.len() {
        return f(all);
    }
    for i in from..all.len() {
        all.swap(from, i);
        permute(all, from + 1, f);
        all.swap(from, i);
    }
}
