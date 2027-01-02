//! Checks temporal properties: looks for a behavior that is fair and breaks the property.
//!
//! Such a behavior is a way into a loop of the state graph. What it has to satisfy (the fairness of the
//! spec and the property's negation) is a list of parts. `[]<>P` and `<>[]P` over states and steps are
//! asked of a loop's steps as they are. Any other part is followed along the way: a place in the search is
//! a state and the formulas that must hold from there on. The strongly connected parts of that graph are
//! then where the loops are. A behavior may always repeat a state, as in `[][Next]_v`.

use crate::check::{Lasso, STACK};
use crate::eval::{Registers, Worker};
use crate::kinds::Kinds;
use crate::lexer::small;
use crate::program::{Program, Root, Temporal};
use crate::recall::{self, Here, Memory, Tag, Talk};
use crate::states::{Lately, Path, States};
use crate::table::Pairs;
use crate::value::{Fault, Out, Val, fault};
use std::collections::{HashMap, HashSet, VecDeque};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

/// The steps found from some states: how many from each, and the states they lead to.
#[derive(Default)]
pub(crate) struct Steps {
    pub(crate) from: Vec<(u32, u32)>,
    pub(crate) to: Vec<u32>,
    /// If the search notes that ([`recall::tags`]), which fairness conditions each of the steps is one of, by its number in `sets`, and
    /// those that can be taken in each of the states. A checkpoint doesn't have it: there are fewer then than steps and states.
    of: Vec<u8>,
    sets: Vec<u64>,
    can: Vec<u64>,
}

impl Steps {
    /// Those of which nothing is said.
    pub(crate) fn untagged(from: Vec<(u32, u32)>, to: Vec<u32>) -> Self {
        Self { from, to, ..Self::default() }
    }

    /// Adds the steps from the state `n`, some of which may be to the same state, each with its tags, and the tags of all that can be
    /// taken there.
    pub(crate) fn add(&mut self, n: u32, steps: &mut Vec<(u32, u64)>, can: u64) {
        steps.sort_unstable_by_key(|s| s.0);
        steps.dedup_by(|next, kept| {
            let same = next.0 == kept.0;
            kept.1 |= if same { next.1 } else { 0 };
            same
        });
        self.from.push((n, small(steps.len())));
        self.can.push(can);
        for &(to, tags) in &*steps {
            self.to.push(to);
            // Few are told apart. Past the last number nothing is added, and so nothing is said of any.
            if let Some(set) = number(&mut self.sets, tags) {
                self.of.push(set);
            }
        }
    }
}

/// The number of a set of tags among `sets`, where it is put if there is room.
fn number(sets: &mut Vec<u64>, tags: u64) -> Option<u8> {
    let known = sets.iter().position(|&set| set == tags).unwrap_or(sets.len());
    let number = u8::try_from(known).ok()?;
    if known == sets.len() {
        sets.push(tags);
    }
    Some(number)
}

/// What [`Steps`] has of the fairness conditions, for the steps and the states of a [`Graph`].
struct Tagged {
    of: Vec<u8>,
    sets: Vec<u64>,
    can: Vec<u64>,
}

/// When the search looked at the states: TLC asks what a property says of a state and of the steps from it once these
/// are all found, and `TLCGet` has what it has then.
#[derive(Default)]
pub(crate) struct Looked {
    /// The first state of each level.
    pub(crate) levels: Vec<u32>,
    /// The registers once the steps of each state were found, if the properties read them.
    pub(crate) registers: Vec<Registers>,
    /// The first state whose steps weren't looked at, if the search was told to stop: no behavior goes on from there.
    pub(crate) until: Option<u32>,
    /// The states are those of one random behavior: getting ready for many takes longer than asking so few.
    pub(crate) is_behavior: bool,
}

impl Looked {
    fn at(&self, n: u32) -> bool {
        self.until.is_none_or(|end| n < end)
    }

    fn set_level(&self, w: &mut Worker, n: u32) {
        w.level = small(self.levels.partition_point(|&first| first <= n));
    }

    /// Has `TLCGet` say what it said once the steps of the state `n` were found.
    fn set(&self, w: &mut Worker, n: u32) {
        self.set_level(w, n);
        if let Some(registers) = self.registers.get(n as usize) {
            w.registers.clone_from(registers);
            w.registers.pauses = false;
        }
    }
}

/// Every step between the states: those from state `n` are at `at[n]..at[n + 1]`.
#[derive(Default)]
struct Graph {
    at: Vec<usize>,
    to: Vec<u32>,
    tagged: Option<Tagged>,
    /// See [`Graph::reached`].
    reached: OnceLock<Vec<u32>>,
}

impl Graph {
    fn new(states: u32, found: Vec<Steps>) -> Self {
        let mut at = vec![0; states as usize + 1];
        for s in &found {
            for &(n, count) in &s.from {
                at[n as usize + 1] = count as usize;
            }
        }
        for i in 1..at.len() {
            at[i] += at[i - 1];
        }
        let mut to = vec![0; at[states as usize]];
        let is_whole = found.iter().all(|s| s.of.len() == s.to.len() && s.can.len() == s.from.len());
        let mut tagged = is_whole.then(|| Tagged { of: vec![0; to.len()], sets: Vec::new(), can: vec![0; states as usize] });
        for s in found {
            let numbers: Option<Vec<u8>> = tagged.as_mut().and_then(|t| s.sets.iter().map(|&set| number(&mut t.sets, set)).collect());
            tagged = tagged.filter(|_| numbers.is_some());
            let mut taken = 0;
            for (i, &(n, count)) in s.from.iter().enumerate() {
                let (from, count) = (at[n as usize], count as usize);
                to[from..from + count].copy_from_slice(&s.to[taken..taken + count]);
                if let (Some(tagged), Some(numbers)) = (&mut tagged, &numbers) {
                    tagged.can[n as usize] = s.can[i];
                    for (to, &set) in tagged.of[from..from + count].iter_mut().zip(&s.of[taken..taken + count]) {
                        *to = numbers[set as usize];
                    }
                }
                taken += count;
            }
        }
        Self { at, to, tagged, reached: OnceLock::new() }
    }

    /// The states that the first `initial` ones lead to, in order, if the steps of each were looked at.
    fn reached(&self, initial: u32) -> &[u32] {
        self.reached.get_or_init(|| {
            let mut seen = vec![false; self.at.len() - 1];
            seen[..initial as usize].fill(true);
            let mut todo: Vec<u32> = (0..initial).collect();
            while let Some(n) = todo.pop() {
                for &to in &self.to[self.at[n as usize]..self.at[n as usize + 1]] {
                    if !std::mem::replace(&mut seen[to as usize], true) {
                        todo.push(to);
                    }
                }
            }
            (0..).zip(seen).filter(|(_, seen)| *seen).map(|(n, _)| n).collect()
        })
    }
}

/// `t` with each condition that is the same in every state worked out, as `a # b` in `\A a, b \in S : a # b => WF_v(A(a, b))`:
/// what is left is fairness that is asked of a loop, and isn't followed along the way. True is an `/\` of nothing, and
/// false an `\/` of nothing. A `[]` or `<>` of one of them is the same if `inside`.
fn known(p: &Program, w: &mut Worker, t: &Temporal, inside: bool) -> Temporal {
    let known = |p: &Program, w: &mut Worker, t: &Temporal| known(p, w, t, inside);
    match t {
        // One that fails is asked, and fails, where it was before.
        Temporal::Holds(root, _) if recall::is_constant(p, root.id) => p.holds(w, *root).map_or_else(|_| t.clone(), truth),
        Temporal::Holds(..) => t.clone(),
        Temporal::Not(t) => {
            let t = known(p, w, t);
            is(&t).map_or_else(|| Temporal::Not(Box::new(t)), |is| truth(!is))
        }
        Temporal::And(all) | Temporal::Or(all) => {
            let and = matches!(t, Temporal::And(_));
            let mut parts = Vec::new();
            for t in all {
                let t = known(p, w, t);
                match is(&t) {
                    Some(is) if is == and => {}
                    Some(is) => return truth(is),
                    None => parts.push(t),
                }
            }
            if and { Temporal::And(parts) } else { Temporal::Or(parts) }
        }
        Temporal::Always(of) | Temporal::Eventually(of) => {
            let of = known(p, w, of);
            if inside && is(&of).is_some() {
                of
            } else if matches!(t, Temporal::Always(_)) {
                Temporal::Always(Box::new(of))
            } else {
                Temporal::Eventually(Box::new(of))
            }
        }
    }
}

fn truth(is: bool) -> Temporal {
    if is { Temporal::And(Vec::new()) } else { Temporal::Or(Vec::new()) }
}

/// Whether `t` is one of the two that [`truth`] gives.
fn is(t: &Temporal) -> Option<bool> {
    match t {
        Temporal::And(all) if all.is_empty() => Some(true),
        Temporal::Or(all) if all.is_empty() => Some(false),
        _ => None,
    }
}

/// Refuses temporal properties that hold whatever the states are, as TLC does: they say nothing about the spec. And
/// those that can't be checked for what they ask of the search.
pub(crate) fn can_fail(p: &Program, w: &mut Worker) -> Out<()> {
    let Some((name, _)) = p.temporal.first() else { return Ok(()) };
    if p.fairness.iter().any(|t| is(&known(p, w, t, false)) == Some(false)) {
        return fault(format!(
            "the fairness is FALSE whatever the states are, so the property `{name}` can't be violated: TLC refuses that"
        ));
    }
    if p.temporal.iter().all(|(_, t)| is(&known(p, w, t, false)) == Some(true)) {
        return fault(format!("the property `{name}` is TRUE whatever the states are: TLC refuses that"));
    }
    one_answer(p, w)
}

/// A formula with every `~` at its [`Formula::Is`].
#[derive(Clone, PartialEq, Eq, Hash)]
enum Formula {
    /// The literal with this number, or its opposite.
    Is(u32, bool),
    And(Vec<u32>),
    Or(Vec<u32>),
    Always(u32),
    Eventually(u32),
}

#[derive(Default)]
struct Formulas {
    all: Vec<Formula>,
    numbers: HashMap<Formula, u32>,
    /// What the formulas ask of a state or a step, and whether it is of a step.
    literals: Vec<(Root, bool)>,
}

impl Formulas {
    fn add(&mut self, f: Formula) -> u32 {
        if let Some(&n) = self.numbers.get(&f) {
            return n;
        }
        self.all.push(f.clone());
        let n = small(self.all.len() - 1);
        self.numbers.insert(f, n);
        n
    }

    fn literal(&mut self, root: Root, step: bool) -> u32 {
        let known = self.literals.iter().position(|l| l.0.id == root.id && l.1 == step);
        small(known.unwrap_or_else(|| {
            self.literals.push((root, step));
            self.literals.len() - 1
        }))
    }

    /// `t`, or its opposite when `is` is false.
    fn of(&mut self, t: &Temporal, is: bool) -> u32 {
        let f = match t {
            Temporal::Holds(root, step) => Formula::Is(self.literal(*root, *step), is),
            Temporal::Not(t) => return self.of(t, !is),
            Temporal::And(all) | Temporal::Or(all) => {
                let and = matches!(t, Temporal::And(_)) == is;
                let mut parts = Vec::new();
                for t in all {
                    let part = self.of(t, is);
                    match (&self.all[part as usize], and) {
                        (Formula::And(more), true) | (Formula::Or(more), false) => parts.extend(more.clone()),
                        _ => parts.push(part),
                    }
                }
                parts.sort_unstable();
                parts.dedup();
                match parts[..] {
                    [one] => return one,
                    _ if and => Formula::And(parts),
                    _ => Formula::Or(parts),
                }
            }
            Temporal::Always(t) => {
                let inside = self.of(t, is);
                return if is { self.always(inside) } else { self.eventually(inside) };
            }
            Temporal::Eventually(t) => {
                let inside = self.of(t, is);
                return if is { self.eventually(inside) } else { self.always(inside) };
            }
        };
        self.add(f)
    }

    fn always(&mut self, inside: u32) -> u32 {
        match self.all[inside as usize].clone() {
            // `[][]P` is `[]P`, and `[]<>[]P` is `<>[]P`.
            Formula::Always(_) => inside,
            Formula::Eventually(p) if matches!(self.all[p as usize], Formula::Always(_)) => inside,
            Formula::And(all) if !self.plain(inside) => {
                let all = all.into_iter().map(|p| self.always(p)).collect();
                self.add(Formula::And(all))
            }
            _ => self.add(Formula::Always(inside)),
        }
    }

    fn eventually(&mut self, inside: u32) -> u32 {
        match self.all[inside as usize].clone() {
            Formula::Eventually(_) => inside,
            Formula::Always(p) if matches!(self.all[p as usize], Formula::Eventually(_)) => inside,
            Formula::Or(all) if !self.plain(inside) => {
                let all = all.into_iter().map(|p| self.eventually(p)).collect();
                self.add(Formula::Or(all))
            }
            _ => self.add(Formula::Eventually(inside)),
        }
    }

    /// Whether one step decides `f`.
    fn plain(&self, f: u32) -> bool {
        match &self.all[f as usize] {
            Formula::Is(..) => true,
            Formula::And(all) | Formula::Or(all) => all.iter().all(|&f| self.plain(f)),
            Formula::Always(_) | Formula::Eventually(_) => false,
        }
    }

    fn opposite(&mut self, f: u32) -> u32 {
        let f = match self.all[f as usize].clone() {
            Formula::Is(l, is) => Formula::Is(l, !is),
            Formula::And(all) => Formula::Or(all.into_iter().map(|f| self.opposite(f)).collect()),
            Formula::Or(all) => Formula::And(all.into_iter().map(|f| self.opposite(f)).collect()),
            Formula::Always(f) => Formula::Eventually(self.opposite(f)),
            Formula::Eventually(f) => Formula::Always(self.opposite(f)),
        };
        self.add(f)
    }

    /// The plain formulas that `f` is made of.
    fn plain_parts(&self, f: u32, out: &mut Vec<u32>) {
        match &self.all[f as usize] {
            _ if self.plain(f) => out.push(f),
            Formula::Is(..) => {}
            Formula::And(all) | Formula::Or(all) => all.iter().for_each(|&f| self.plain_parts(f, out)),
            Formula::Always(f) | Formula::Eventually(f) => self.plain_parts(*f, out),
        }
    }

    /// Whether the plain formula `f` asks something of a step, or of a state if not `step`.
    fn asks(&self, f: u32, step: bool) -> bool {
        match &self.all[f as usize] {
            Formula::Is(l, _) => self.literals[*l as usize].1 == step,
            Formula::And(all) | Formula::Or(all) => all.iter().any(|&f| self.asks(f, step)),
            Formula::Always(_) | Formula::Eventually(_) => false,
        }
    }

    /// Whether the plain formula `f` holds for a step with these literals.
    fn holds(&self, f: u32, step: &[u64]) -> bool {
        match &self.all[f as usize] {
            Formula::Is(l, is) => (step[*l as usize / 64] >> (l % 64) & 1 == 1) == *is,
            Formula::And(all) => all.iter().all(|&f| self.holds(f, step)),
            Formula::Or(all) => all.iter().any(|&f| self.holds(f, step)),
            Formula::Always(_) | Formula::Eventually(_) => false,
        }
    }

    /// `P` of `[]<>P` where `P` is plain.
    fn again(&self, f: u32) -> Option<u32> {
        let Formula::Always(e) = self.all[f as usize] else { return None };
        let Formula::Eventually(p) = self.all[e as usize] else { return None };
        self.plain(p).then_some(p)
    }

    /// `P` of `<>[]P` where `P` is plain.
    fn settles(&self, f: u32) -> Option<u32> {
        let Formula::Eventually(a) = self.all[f as usize] else { return None };
        let Formula::Always(p) = self.all[a as usize] else { return None };
        self.plain(p).then_some(p)
    }
}

/// What a behavior that breaks a property satisfies.
#[derive(Default, Clone)]
struct Wanted {
    /// Formulas followed along the way.
    along: Vec<u32>,
    /// Each is of infinitely many steps of the loop.
    again: Vec<u32>,
    /// The first is of no step of the loop, or the second, if there is one, of infinitely many.
    unless: Vec<(u32, Option<u32>)>,
}

impl Wanted {
    fn add(&mut self, f: &mut Formulas, part: u32) {
        if let Some(p) = f.again(part) {
            self.again.push(p);
        } else if let Some(p) = f.settles(part) {
            let not = f.opposite(p);
            self.unless.push((not, None));
        } else if let Formula::And(all) = f.all[part as usize].clone() {
            for p in all {
                self.add(f, p);
            }
        } else if let Formula::Or(all) = f.all[part as usize].clone() {
            let again: Vec<u32> = all.iter().filter_map(|&p| f.again(p)).collect();
            let settles: Vec<u32> = all.iter().filter_map(|&p| f.settles(p)).collect();
            if again.len() + settles.len() < all.len() || settles.len() > 1 || all.is_empty() {
                self.along.push(part);
                return;
            }
            let any = match again[..] {
                [] => None,
                [one] => Some(one),
                _ => Some(f.add(Formula::Or(again))),
            };
            match (settles.first(), any) {
                (Some(&p), any) => {
                    let not = f.opposite(p);
                    self.unless.push((not, any));
                }
                (None, Some(any)) => self.again.push(any),
                (None, None) => {}
            }
        } else {
            self.along.push(part);
        }
    }
}

/// The numbers of the rows that say what holds of a step: the one of the state that it is from, and its own.
type Row = (u32, u32);

/// What is said of each step. Few states are told apart by it, and far fewer steps, but many more pairs of the two: so each says
/// its part, and [`Said::word`] puts them together.
struct Said {
    /// A bit for each of the plain formulas that the properties and the fairness are made of, as they come in [`Sides`].
    of_states: Rows,
    of_steps: Rows,
    /// The bits of the formulas that are an `/\`.
    flips: Vec<u64>,
    /// The number of the row of each state.
    states: Vec<u32>,
    /// The number of its own row, for each step of the graph.
    steps: Vec<u32>,
    /// For the step from each state to itself.
    stays: Vec<u32>,
}

impl Said {
    /// What all threads were told, with one number for each row. The bits `flips` are as in [`Sides`].
    fn new(all: Vec<Told>, flips: Vec<u64>) -> Self {
        let words = flips.len();
        let (mut of_states, mut of_steps, mut parts) = (Rows::new(words), Rows::new(words), Vec::new());
        for told in all {
            let [states, steps] = [(&mut of_states, &told.rows[0]), (&mut of_steps, &told.rows[1])]
                .map(|(all, rows)| (0..rows.len).map(|n| all.number(rows.get(n))).collect::<Vec<_>>());
            parts.extend(told.parts.into_iter().map(|mut part| {
                part.number(&states, &steps);
                part
            }));
        }
        parts.sort_unstable_by_key(|p| p.from);
        let (mut states, mut steps, mut stays) = (Vec::new(), Vec::new(), Vec::new());
        for part in parts {
            states.extend(part.states);
            steps.extend(part.steps);
            stays.extend(part.stays);
        }
        Self { of_states, of_steps, flips, states, steps, stays }
    }

    /// Which of 64 formulas hold for a step.
    fn word(&self, (state, step): Row, i: usize) -> u64 {
        (self.of_states.get(state)[i] | self.of_steps.get(step)[i]) ^ self.flips[i]
    }

    /// Whether the formula with the bit `bit` holds for a step.
    fn holds(&self, bit: u32, row: Row) -> bool {
        self.word(row, bit as usize / 64) >> (bit % 64) & 1 == 1
    }

    /// Whether one of the formulas with these bits does.
    fn any(&self, bits: &[u64], row: Row) -> bool {
        bits.iter().enumerate().any(|(i, bits)| bits & self.word(row, i) != 0)
    }
}

/// A row of so many words that has just these bits.
fn mask(bits: impl Iterator<Item = u32>, words: usize) -> Vec<u64> {
    let mut row = vec![0; words];
    bits.for_each(|bit| row[bit as usize / 64] |= 1 << (bit % 64));
    row
}

fn has(row: &[u64], bit: u32) -> bool {
    row[bit as usize / 64] >> (bit % 64) & 1 == 1
}

/// What a state and a step each say of some formulas. Of an `\/`, that one of its parts holds; of an `/\`, that one doesn't: what
/// both say is then either, and of an `/\` the opposite of that.
struct Sides {
    all: Vec<Side>,
    flips: Vec<u64>,
}

struct Side {
    formula: u32,
    and: bool,
    /// The parts that ask something of a state, and those that do of a step. None if a part asks both: the step says it all then.
    parts: Option<[Vec<u32>; 2]>,
}

impl Sides {
    fn new(f: &Formulas, formulas: &[u32]) -> Self {
        let mut flips = vec![0; formulas.len().div_ceil(64).max(1)];
        let side = |(i, &formula): (usize, &u32)| {
            let (and, parts) = match &f.all[formula as usize] {
                Formula::And(all) => (true, all.clone()),
                Formula::Or(all) => (false, all.clone()),
                _ => (false, vec![formula]),
            };
            if parts.iter().any(|&part| f.asks(part, false) && f.asks(part, true)) {
                return Side { formula, and: false, parts: None };
            }
            flips[i / 64] |= u64::from(and) << (i % 64);
            let (of_step, of_state) = parts.into_iter().partition(|&part| f.asks(part, true));
            Side { formula, and, parts: Some([of_state, of_step]) }
        };
        Self { all: formulas.iter().enumerate().map(side).collect(), flips }
    }

    /// Whether what a step says depends on the state too.
    fn mixed(&self) -> bool {
        self.all.iter().any(|side| side.parts.is_none())
    }

    /// Puts in `row` what a state says, or a step, for which these literals hold: for a step those of its state too, if
    /// some formula is mixed.
    fn say(&self, f: &Formulas, step: bool, literals: &[u64], row: &mut [u64]) {
        row.fill(0);
        for (i, side) in self.all.iter().enumerate() {
            let says = match &side.parts {
                Some(parts) => parts[usize::from(step)].iter().any(|&part| f.holds(part, literals) != side.and),
                None => step && f.holds(side.formula, literals),
            };
            row[i / 64] |= u64::from(says) << (i % 64);
        }
    }
}

/// Rows of bits, numbered.
struct Rows {
    /// How many words each has.
    words: usize,
    all: Vec<u64>,
    len: u32,
    /// The number of each row, at the first free place from the one that its hash says. At most half of it is taken.
    places: Vec<u32>,
    last: u32,
}

impl Rows {
    fn new(words: usize) -> Self {
        Self { words, all: Vec::new(), len: 0, places: vec![NONE; 64], last: NONE }
    }

    fn get(&self, n: u32) -> &[u64] {
        &self.all[n as usize * self.words..][..self.words]
    }

    fn number(&mut self, row: &[u64]) -> u32 {
        // What comes one after the other often says the same.
        if self.last != NONE && self.get(self.last) == row {
            return self.last;
        }
        if self.len as usize * 2 >= self.places.len() {
            self.places = vec![NONE; self.places.len() * 2];
            for n in 0..self.len {
                let at = self.place(self.get(n));
                self.places[at] = n;
            }
        }
        let at = self.place(row);
        if self.places[at] == NONE {
            self.places[at] = self.len;
            self.len = small(self.len as usize + 1);
            self.all.extend(row);
        }
        self.last = self.places[at];
        self.last
    }

    /// Where the number of the row is, or is to be.
    fn place(&self, row: &[u64]) -> usize {
        let h = row.iter().fold(0_u64, |h, &word| (h.rotate_left(23) ^ word ^ word >> 32).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut at = (h >> 32) as usize & (self.places.len() - 1);
        while self.places[at] != NONE && self.get(self.places[at]) != row {
            at = (at + 1) & (self.places.len() - 1);
        }
        at
    }
}

/// How many states a thread takes at a time.
const BATCH: u32 = 256;

/// Whether a step is one that a loop has to have.
type Goal<S> = Box<dyn Fn(&S, &Step) -> bool>;

/// What one thread was told.
struct Told {
    /// What the literals of states say, and those of steps.
    rows: [Rows; 2],
    /// If a formula is mixed, what is said of a step: the row of its state, and its own.
    pairs: Option<(Vec<Row>, Pairs)>,
    parts: Vec<Part>,
    /// The numbers of the rows that some tags make: most steps have those of one of a few actions.
    by_tags: [(u64, u32); 61],
    /// The least of what couldn't be worked out.
    fault: Option<Box<Fault>>,
}

/// The numbers of the rows of [`BATCH`] states, of the steps from there on, and of the states' steps to themselves.
#[derive(Default)]
struct Part {
    from: u32,
    states: Vec<u32>,
    steps: Vec<u32>,
    stays: Vec<u32>,
}

impl Part {
    /// Has each row by another number.
    fn number(&mut self, states: &[u32], steps: &[u32]) {
        self.states.iter_mut().for_each(|n| *n = states[*n as usize]);
        self.steps.iter_mut().chain(&mut self.stays).for_each(|n| *n = steps[*n as usize]);
    }
}

impl Told {
    fn new(words: usize, mixed: bool) -> Self {
        let pairs = mixed.then(|| (Vec::new(), Pairs::new()));
        Self { rows: [Rows::new(words), Rows::new(words)], pairs, parts: Vec::new(), by_tags: [(0, NONE); 61], fault: None }
    }

    /// The number of what is said of a step with this row, from a state with the row `state`. The row may be all that some tags
    /// say.
    fn step(&mut self, state: u32, step: &[u64], tags: Option<u64>) -> u32 {
        let own = self.rows[1].number(step);
        if let Some(tags) = tags {
            self.by_tags[Self::place(tags)] = (tags, own);
        }
        self.pair(state, own)
    }

    /// The same for a step of which only its tags say anything, if their row is at hand.
    fn tagged(&mut self, state: u32, tags: u64) -> Option<u32> {
        let (known, own) = self.by_tags[Self::place(tags)];
        (known == tags && own != NONE).then(|| self.pair(state, own))
    }

    fn place(tags: u64) -> usize {
        (tags % 61).try_into().unwrap_or(0)
    }

    /// The number of what is said of a step whose own row has the number `own`.
    fn pair(&mut self, state: u32, own: u32) -> u32 {
        let Some((all, numbers)) = &mut self.pairs else { return own };
        numbers.get((state, own)).unwrap_or_else(|| {
            let n = small(all.len());
            all.push((state, own));
            numbers.put((state, own), n);
            n
        })
    }

    /// Has the rows be of the formulas and not of the literals: many are the same by these.
    fn say(&mut self, f: &Formulas, sides: &Sides) {
        let words = sides.flips.len();
        let mut row = vec![0; words];
        let [of_states, of_steps] = &self.rows;
        let mut said = [Rows::new(words), Rows::new(words)];
        let mut say = |step: bool, literals: &[u64]| {
            sides.say(f, step, literals, &mut row);
            said[usize::from(step)].number(&row)
        };
        let states: Vec<u32> = (0..of_states.len).map(|n| say(false, of_states.get(n))).collect();
        let steps: Vec<u32> = match &self.pairs {
            None => (0..of_steps.len).map(|n| say(true, of_steps.get(n))).collect(),
            Some((pairs, _)) => {
                let both =
                    |&(state, step): &Row| of_states.get(state).iter().zip(of_steps.get(step)).map(|(a, b)| a | b).collect::<Vec<_>>();
                pairs.iter().map(|pair| say(true, &both(pair))).collect()
            }
        };
        self.parts.iter_mut().for_each(|part| part.number(&states, &steps));
        self.rows = said;
    }

    fn failed(&mut self, fault: Box<Fault>) {
        if self.fault.as_ref().is_none_or(|known| fault.rank() < known.rank()) {
            self.fault = Some(fault);
        }
    }
}

/// With a `VIEW`, the search goes on from the first state that it finds of those with one view, so what is only reached
/// from the others is never seen: a property could pass that the spec breaks. It is checked only if no view has two states.
struct Real<'a> {
    p: &'a Program,
    states: &'a States,
    /// The states' numbers by their views.
    numbers: HashMap<Val, u32>,
    /// The initial states that have the view of one found before, each with that one's number, in the order of these.
    merged: Vec<(u32, Vec<Val>)>,
}

/// Why a `VIEW` that makes one state of two is refused.
const MERGED: &str =
    "the `VIEW` makes one state of two: a temporal property can't be checked with it, as it could pass though the spec breaks it";

impl Real<'_> {
    /// Refuses the state `n`, which is `state`, if it stands for another one, or a step from it leads to one that does. The
    /// steps that the search found are to the states `to`.
    fn check(&self, w: &mut Worker, n: u32, state: &[Val], to: &[u32]) -> Out<()> {
        let from = self.merged.partition_point(|m| m.0 < n);
        if self.merged[from..].iter().take_while(|m| m.0 == n).any(|m| m.1 != state) {
            return fault(MERGED);
        }
        let p = self.p;
        let mut all = Vec::new();
        if let Some(next) = p.next {
            p.steps(w, next, &mut |w| {
                all.push(w.next.clone());
                Ok(false)
            })?;
        }
        let (mut first, mut path) = (Vec::new(), Path::default());
        for next in all {
            let set = |w: &mut Worker, state: &[Val], next: &[Val]| {
                w.state.clear();
                w.state.extend_from_slice(state);
                w.next.clear();
                w.next.extend_from_slice(next);
            };
            let all_hold = |w: &mut Worker, roots: &[(String, Root)]| -> Out<bool> {
                for (_, root) in roots {
                    if !p.holds(w, *root)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            };
            set(w, &next, &next);
            if !all_hold(w, &p.constraints)? {
                continue;
            }
            set(w, state, &next);
            if !all_hold(w, &p.action_constraints)? {
                continue;
            }
            set(w, &next, &next);
            let Some((_, view)) = &p.view else { continue };
            let view = p.value(w, *view)?;
            let Some(at) = self.numbers.get(&view).and_then(|n| to.binary_search(n).ok()) else {
                return fault("the `VIEW` of a state isn't always the same: temporal properties can't be checked with it");
            };
            self.states.get(to[at], &mut first, &mut path);
            if next != first {
                return fault(MERGED);
            }
        }
        Ok(())
    }
}

/// The literals that the search has answered: of fairness conditions whose actions are parts of `Next`.
struct Answered<'a> {
    tagged: &'a Tagged,
    tags: Vec<Tag>,
    /// The bits of the tags that are known, each with the numbers of the literals that ask whether it can be taken, and whether a step
    /// is one of it.
    known: u64,
    literals: Vec<(u32, [Option<u32>; 2])>,
    /// A row with all these literals.
    row: Vec<u64>,
}

impl<'a> Answered<'a> {
    fn new(p: &Program, graph: &'a Graph, literals: &[(Root, bool)], kinds: Option<&Kinds>, workers: &mut [Worker]) -> Option<Self> {
        let (tagged, kinds) = (graph.tagged.as_ref()?, kinds.filter(|kinds| kinds.are_known())?);
        let lost = workers.iter().filter_map(|w| w.memory.as_ref()).fold(0, |lost, memory| lost | memory.lost(p, kinds));
        let tags = recall::tags(p, &mut workers[0]);
        let number_of_words = literals.len().div_ceil(64).max(1);
        let number = |id: u32, step: bool| literals.iter().position(|l| l.0.id == id && l.1 == step).map(small);
        let is_known = |&i: &u32| lost >> i & 1 == 0;
        let literals: Vec<_> = (0..small(tags.len()))
            .filter(is_known)
            .map(|i| {
                let taken = tags[i as usize].taken;
                (i, [p.fair.get(&taken).and_then(|&enabled| number(enabled, false)), number(taken, true)])
            })
            .collect();
        let known = literals.iter().fold(0, |known, l| known | 1 << l.0);
        let all = literals.iter().flat_map(|l| l.1).flatten();
        let row = mask(all, number_of_words);
        (known != 0).then_some(Self { tagged, tags, known, literals, row })
    }

    /// The nodes of the steps that it answers.
    fn taken(&self) -> Vec<u32> {
        self.literals.iter().map(|l| self.tags[l.0 as usize].taken).collect()
    }

    /// Notes what the state `n`, which is the worker's, says: in `row` which conditions can be taken, and in `known` the literals that
    /// are answered. Gives the tags whose steps are ones of the condition.
    fn state(&self, p: &Program, w: &mut Worker, memory: &mut Memory, n: u32, (row, known): (&mut [u64], &mut [u64])) -> u64 {
        let (fails, unknown) = memory.guarded(p, w);
        let answered = self.known & !unknown;
        let can = self.tagged.can[n as usize] & answered & !fails;
        if unknown == 0 {
            known.iter_mut().zip(&self.row).for_each(|(known, all)| *known |= all);
        } else {
            let all = self.literals.iter().filter(|l| answered >> l.0 & 1 == 1).flat_map(|l| l.1).flatten();
            all.for_each(|l| known[l as usize / 64] |= 1 << (l % 64));
        }
        if can != 0 {
            let all = self.literals.iter().filter(|l| can >> l.0 & 1 == 1).filter_map(|l| l.1[0]);
            all.for_each(|l| row[l as usize / 64] |= 1 << (l % 64));
        }
        answered & !fails
    }

    /// Notes in `row` the literals that hold of a step with these tags.
    fn step(&self, tags: u64, row: &mut [u64]) {
        for &(_, all) in self.literals.iter().filter(|l| tags >> l.0 & 1 == 1) {
            all[1].into_iter().for_each(|l| row[l as usize / 64] |= 1 << (l % 64));
        }
    }
}

/// Asks every literal of every step. After one that fails the others are asked too: the fault that is reported
/// is then the same however the threads took turns. One thread finds the `groups` first, if they aren't known: that needs no answer.
#[expect(clippy::too_many_arguments, clippy::too_many_lines, reason = "one state after the other, each asked all")]
fn ask(
    p: &Program,
    states: &States,
    mut merged: Vec<(u32, Vec<Val>)>,
    graph: &Graph,
    (f, formulas): (&Formulas, &[u32]),
    looked: &Looked,
    groups: Option<&OnceLock<Groups>>,
    workers: &mut [Worker],
) -> Out<Said> {
    merged.sort_by_key(|m| m.0);
    let literals = &f.literals;
    let words = literals.len().div_ceil(64).max(1);
    let taken = AtomicU32::new(0);
    let all: Mutex<Vec<Told>> = Mutex::new(Vec::new());
    let (of_state, of_step) = (|i: usize| !literals[i].1, |i: usize| literals[i].1);
    let sides = Sides::new(f, formulas);
    let of_steps = mask((0..small(literals.len())).filter(|&i| literals[i as usize].1), words);
    let kinds = (!looked.is_behavior && recall::any_own(p, literals)).then(|| Arc::new(Kinds::new(&p.values, states)));
    let answered = Answered::new(p, graph, literals, kinds.as_deref(), workers);
    let real = states.by_view().map(|numbers| Real { p, states, numbers, merged });
    let some = |w: &mut Worker, memory: &mut Memory, mut lately: Option<&mut Lately>, told: &mut Told, from: u32| {
        let (mut state, mut path, mut next, mut other) = (Vec::new(), Path::default(), Vec::new(), Path::default());
        let mut part = Part { from, ..Part::default() };
        let (mut row, mut step) = (vec![0; words], vec![0; words]);
        let (mut known, mut own) = (vec![0; words], Vec::new());
        for n in from..(from + BATCH).min(states.len()) {
            if states.hole(n) || !looked.at(n) {
                // No step leads there, or none from there. What is said of it only keeps the numbers in line.
                row.fill(0);
                let of = told.rows[0].number(&row);
                part.states.push(of);
                part.stays.push(told.step(of, &row, None));
                continue;
            }
            looked.set(w, n);
            states.get_near(n, &mut state, &mut path);
            w.state.clone_from(&state);
            row.fill(0);
            if let Some(lately) = lately.as_deref_mut() {
                memory.take_own(p, w, &mut Here { states, lately, near: &path }, (&mut row, &mut known), &mut own);
            }
            let holding = answered.as_ref().map_or(0, |a| a.state(p, w, memory, n, (&mut row, &mut known)));
            w.next.clone_from(&state);
            if let Err(e) = memory.ask(p, w, &|i| of_state(i) && !has(&known, small(i)), &mut row) {
                told.failed(e);
            }
            let to = &graph.to[graph.at[n as usize]..graph.at[n as usize + 1]];
            if let Some(real) = &real {
                w.quiet = true;
                if let Err(e) = real.check(w, n, &state, to) {
                    told.failed(e);
                }
                w.quiet = false;
                w.state.clone_from(&state);
            }
            let any_step = of_steps.iter().zip(&known).any(|(steps, known)| steps & !known != 0);
            if any_step {
                memory.ahead(p, w, &|i| of_step(i) && !has(&known, small(i)));
            }
            let of = told.rows[0].number(&row);
            part.states.push(of);
            let first = graph.at[n as usize];
            for (i, &to) in to.iter().chain([&n]).enumerate() {
                let is_stay = i == graph.at[n as usize + 1] - first;
                // The step that stays is none that changes a variable.
                let tags = answered.as_ref().filter(|_| !is_stay).map_or(0, |a| a.tagged.sets[a.tagged.of[first + i] as usize] & holding);
                let by_tags = (!any_step && own.is_empty()).then_some(tags);
                if let Some(said) = by_tags.and_then(|tags| told.tagged(of, tags)) {
                    if is_stay { &mut part.stays } else { &mut part.steps }.push(said);
                    continue;
                }
                step.fill(0);
                if let Some(answered) = &answered {
                    answered.step(tags, &mut step);
                }
                if any_step {
                    states.get_near(to, &mut next, &mut other);
                    w.state.clone_from(&state);
                    w.next.clone_from(&next);
                    let changed = crate::vars::changed(&state, &next);
                    if let Err(e) = memory.ask_step(p, w, changed, &mut step) {
                        told.failed(e);
                    }
                }
                // One of these changes a variable, so it isn't the one that stays.
                if !own.is_empty() && !is_stay {
                    let key = states.key_of(to);
                    own.iter().filter(|own| own.0 == key).for_each(|own| step[own.1 as usize / 64] |= 1 << (own.1 % 64));
                }
                let said = told.step(of, &step, by_tags);
                if is_stay { &mut part.stays } else { &mut part.steps }.push(said);
            }
        }
        told.parts.push(part);
    };
    let grouped = AtomicBool::new(false);
    let work = |w: &mut Worker, talk: Talk| {
        if let Some(groups) = groups.filter(|_| !grouped.swap(true, Ordering::Relaxed)) {
            groups.get_or_init(|| Groups::new(graph, |n| !states.hole(n)));
        }
        let mut memory = w.memory.take().unwrap_or_else(|| Box::new(Memory::new(p, w, None, states.places())));
        let (tagged, known) = answered.as_ref().map_or((Vec::new(), 0), |a| (a.taken(), a.known));
        memory.set_literals(p, literals, kinds.clone(), &tagged);
        memory.set_tags(p, answered.as_ref().map_or(&[], |a| &a.tags), known);
        let mut lately = kinds.is_some().then(|| w.lately.take().unwrap_or_else(|| Box::new(Lately::new())));
        memory.listen(talk);
        let mut told = Told::new(words, sides.mixed());
        loop {
            let from = taken.fetch_add(BATCH, Ordering::Relaxed);
            if from >= states.len() {
                break;
            }
            // One that finds all that it asks would leave them lying for ever.
            memory.hear();
            some(w, &mut memory, lately.as_deref_mut(), &mut told, from);
        }
        told.say(f, &sides);
        all.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push(told);
    };
    let talks = Talk::among(workers.len());
    std::thread::scope(|s| {
        for (w, talk) in workers.iter_mut().zip(talks) {
            if let Err(e) = std::thread::Builder::new().stack_size(STACK).spawn_scoped(s, || work(w, talk)) {
                panic!("start a thread to check on: {e}");
            }
        }
    });
    let mut all = all.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
    if let Some(fault) = all.iter_mut().filter_map(|told| told.fault.take()).min_by(|a, b| a.rank().cmp(&b.rank())) {
        return Err(fault);
    }
    Ok(Said::new(all, sides.flips))
}

/// What the formulas that must hold become after a step: the ones that must hold next, and which of the
/// eventual ones were put off.
type After = Vec<(u32, u64)>;

/// The ways by a step of each kind, if they are known: a range of [`Search::ways`]. Empty if none is.
type Ways = Vec<Option<(u32, u32)>>;

/// Which of the steps from a place is next.
#[derive(Default)]
struct Cursor {
    step: usize,
    way: u32,
    /// Whether one was to the same state.
    stayed: bool,
    /// If one way is all there is from the place, whatever the step: what [`Search::only`] found.
    only: Option<Only>,
}

/// The one way from a place by any step: the steps of its state, the set that it leads to, and what it puts off.
#[derive(Clone, Copy)]
struct Only {
    state: u32,
    end: usize,
    set: u32,
    put_off: u64,
}

/// A step between two places of the search.
#[derive(Clone, Copy)]
struct Step {
    to: u32,
    said: Row,
    put_off: u64,
}

struct Search<'a> {
    p: &'a Program,
    states: &'a States,
    graph: &'a Graph,
    said: &'a Said,
    looked: &'a Looked,
    f: &'a Formulas,
    wanted: &'a Wanted,
    /// Sets of formulas, by number.
    sets: Vec<Vec<u32>>,
    set_numbers: HashMap<Vec<u32>, u32>,
    /// The formulas `<>P` that were followed, each with a bit in [`Step::put_off`].
    eventual: Vec<u32>,
    /// The kind of each row of a state, and of a step: rows of one kind say the same of the formulas that are followed.
    kinds: [Vec<u32>; 2],
    /// Whether no formula that is followed asks anything of a step: then all steps from a place lead to the same sets.
    same: bool,
    /// The ways from a set, by the kind of the state and then by that of the step: a range of `ways`.
    after: Vec<Vec<Ways>>,
    ways: After,
    /// The bit of each plain formula in a row.
    bits: &'a [u32],
    /// Each place: a state and a set.
    places: Vec<(u32, u32)>,
    /// The number of a place, by set and state. Empty for a set that has none.
    numbers: Vec<Vec<u32>>,
    /// The sets that have a place with each state that is reached.
    everywhere: Vec<u32>,
    /// Whether the steps from a place are taken in the order of what their states say. The numbers of the
    /// states, which are quicker, depend on which thread came first, so a counterexample is looked for so.
    in_order: bool,
    /// Values as they are written, for that order.
    written: HashMap<Val, Rc<str>>,
}

const NONE: u32 = u32::MAX;

impl<'a> Search<'a> {
    #[expect(clippy::too_many_arguments, reason = "all that it looks at, once")]
    fn new(
        p: &'a Program,
        states: &'a States,
        graph: &'a Graph,
        said: &'a Said,
        looked: &'a Looked,
        f: &'a Formulas,
        wanted: &'a Wanted,
        bits: &'a [u32],
    ) -> Self {
        let mut followed = Vec::new();
        wanted.along.iter().for_each(|&n| f.plain_parts(n, &mut followed));
        let followed = mask(followed.iter().map(|&f| bits[f as usize]), said.flips.len());
        let kinds: [Vec<u32>; 2] = [&said.of_states, &said.of_steps].map(|rows| {
            let mut kinds = Rows::new(followed.len());
            let of = |n: u32| rows.get(n).iter().zip(&followed).map(|(row, followed)| row & followed).collect::<Vec<_>>();
            (0..rows.len).map(|n| kinds.number(&of(n))).collect()
        });
        Self {
            p,
            states,
            graph,
            said,
            looked,
            f,
            wanted,
            sets: Vec::new(),
            set_numbers: HashMap::new(),
            eventual: Vec::new(),
            after: Vec::new(),
            same: kinds[1].iter().all(|&kind| kind == 0),
            kinds,
            ways: Vec::new(),
            bits,
            places: Vec::new(),
            numbers: Vec::new(),
            everywhere: Vec::new(),
            in_order: false,
            written: HashMap::new(),
        }
    }

    fn set(&mut self, mut of: Vec<u32>) -> u32 {
        of.sort_unstable();
        of.dedup();
        if let Some(&n) = self.set_numbers.get(&of) {
            return n;
        }
        let n = small(self.sets.len());
        self.sets.push(of.clone());
        self.set_numbers.insert(of, n);
        self.numbers.push(Vec::new());
        n
    }

    fn place(&mut self, state: u32, set: u32) -> u32 {
        let numbers = &mut self.numbers[set as usize];
        if numbers.is_empty() {
            numbers.resize(self.graph.at.len() - 1, NONE);
        }
        let known = &mut numbers[state as usize];
        if *known == NONE {
            *known = small(self.places.len());
            self.places.push((state, set));
        }
        *known
    }

    /// Whether the plain formula `f` holds for a step with this row.
    fn holds(&self, f: u32, row: Row) -> bool {
        self.said.holds(self.bits[f as usize], row)
    }

    /// Every way to satisfy the set's formulas with a step that has this row: a range of [`Search::ways`].
    fn ways(&mut self, set: u32, row: Row) -> Out<(u32, u32)> {
        let kind = (self.kinds[0][row.0 as usize] as usize, self.kinds[1][row.1 as usize] as usize);
        if let Some(&Some(known)) = self.after.get(set as usize).and_then(|a| a[kind.0].get(kind.1)) {
            return Ok(known);
        }
        let [states, steps] = [0, 1].map(|i| self.kinds[i].iter().max().map_or(0, |&kind| kind as usize + 1));
        if self.after.len() <= set as usize {
            self.after.resize(set as usize + 1, vec![Vec::new(); states]);
        }
        self.after[set as usize][kind.0].resize(steps, None);
        let mut done = Vec::new();
        let mut ways = vec![(self.sets[set as usize].clone(), Vec::new(), 0_u64)];
        while let Some((mut todo, mut next, mut put_off)) = ways.pop() {
            let Some(f) = todo.pop() else {
                let way = (self.set(next), put_off);
                if !done.contains(&way) {
                    done.push(way);
                }
                continue;
            };
            if self.f.plain(f) {
                if self.holds(f, row) {
                    ways.push((todo, next, put_off));
                }
                continue;
            }
            match &self.f.all[f as usize] {
                Formula::Is(..) => {}
                Formula::And(all) => {
                    todo.extend(all);
                    ways.push((todo, next, put_off));
                }
                Formula::Or(any) => {
                    for &f in any {
                        let mut todo = todo.clone();
                        todo.push(f);
                        ways.push((todo, next.clone(), put_off));
                    }
                }
                Formula::Always(inside) => {
                    todo.push(*inside);
                    next.push(f);
                    ways.push((todo, next, put_off));
                }
                Formula::Eventually(inside) => {
                    let plain = self.f.plain(*inside);
                    if !plain || self.holds(*inside, row) {
                        let mut todo = todo.clone();
                        todo.push(*inside);
                        ways.push((todo, next.clone(), put_off));
                        if plain {
                            continue;
                        }
                    }
                    let bit = self.eventual.iter().position(|&e| e == f).unwrap_or_else(|| {
                        self.eventual.push(f);
                        self.eventual.len() - 1
                    });
                    if bit >= 64 {
                        return fault("the property has more than 64 parts that must happen in the end: that can't be checked yet");
                    }
                    put_off |= 1 << bit;
                    next.push(f);
                    ways.push((todo, next, put_off));
                }
            }
        }
        let from = small(self.ways.len());
        self.ways.extend(done);
        let range = (from, small(self.ways.len()));
        self.after[set as usize][kind.0][kind.1] = Some(range);
        Ok(range)
    }

    /// A state's values as they are written: an order of all states that has nothing to do with their numbers.
    fn written(&mut self, state: u32) -> Vec<Rc<str>> {
        let vals = &self.p.values;
        self.states.state(state).into_iter().map(|v| self.written.entry(v).or_insert_with(|| vals.show(v).into()).clone()).collect()
    }

    /// Every step from a place, but for those of which a formula in `never` holds.
    fn steps(&mut self, place: u32, never: &[u32], out: &mut Vec<Step>) -> Out<()> {
        let (state, set) = self.places[place as usize];
        out.clear();
        if !self.looked.at(state) {
            return Ok(());
        }
        let from = self.graph.at[state as usize];
        let to = self.graph.at[state as usize + 1];
        let mut order: Vec<usize> = Vec::new();
        if self.in_order && to - from > 1 {
            order.extend(from..to);
            order.sort_by_cached_key(|&at| self.written(self.graph.to[at]));
        }
        let mut stayed = false;
        for i in from..=to {
            let at = order.get(i - from).copied().unwrap_or(i);
            let (next, own) = if at == to { (state, self.said.stays[state as usize]) } else { (self.graph.to[at], self.said.steps[at]) };
            let said = (self.said.states[state as usize], own);
            // A step of `Next` that stays says the same as the one that is always there, unless there is a view.
            if next == state && std::mem::replace(&mut stayed, true) {
                continue;
            }
            if never.iter().any(|&f| self.holds(f, said)) {
                continue;
            }
            if self.sets[set as usize].is_empty() {
                let to = self.place(next, set);
                out.push(Step { to, said, put_off: 0 });
                continue;
            }
            let (from, to) = self.ways(set, said)?;
            for way in from..to {
                let (set, put_off) = self.ways[way as usize];
                let to = self.place(next, set);
                out.push(Step { to, said, put_off });
            }
        }
        Ok(())
    }

    /// The next step from a place for which no formula with a bit in `never` holds, once all places are known. In the order of
    /// the states' numbers.
    #[inline]
    fn next(&self, place: u32, at: &mut Cursor, never: &[u64]) -> Option<Step> {
        if self.same && at.only.is_none() && at.step == 0 && at.way == 0 {
            at.only = self.only(place);
            if let Some(only) = at.only {
                at.step = self.graph.at[only.state as usize];
            }
        }
        match at.only {
            Some(only) => self.next_of(only, at, never),
            None => self.next_way(place, at, never),
        }
    }

    /// The one way there is from a place to others that are known, if all steps lead to the same sets. None if there are more.
    fn only(&self, place: u32) -> Option<Only> {
        let (state, set) = self.places[place as usize];
        if !self.looked.at(state) {
            return None;
        }
        let kind = self.kinds[0][self.said.states[state as usize] as usize];
        let &(from, to) = self.after.get(set as usize)?[kind as usize].first()?.as_ref()?;
        let mut known = self.ways[from as usize..to as usize].iter().filter(|way| !self.numbers[way.0 as usize].is_empty());
        let (&(set, put_off), None) = (known.next()?, known.next()) else { return None };
        Some(Only { state, end: self.graph.at[state as usize + 1], set, put_off })
    }

    /// The next step by the one way.
    fn next_of(&self, Only { state, end, set, put_off }: Only, at: &mut Cursor, never: &[u64]) -> Option<Step> {
        let (numbers, of) = (&self.numbers[set as usize], self.said.states[state as usize]);
        while at.step <= end {
            let step = at.step;
            at.step += 1;
            let (next, own) = if step == end {
                // As in `steps`: of two that stay only the first.
                if at.stayed {
                    return None;
                }
                (state, &self.said.stays[state as usize])
            } else {
                (self.graph.to[step], &self.said.steps[step])
            };
            at.stayed |= next == state;
            let to = numbers[next as usize];
            if to != NONE && (never.is_empty() || !self.said.any(never, (of, *own))) {
                return Some(Step { to, said: (of, *own), put_off });
            }
        }
        None
    }

    /// The same where there may be several ways by a step.
    fn next_way(&self, place: u32, at: &mut Cursor, never: &[u64]) -> Option<Step> {
        let (state, set) = self.places[place as usize];
        let all = &self.graph.to[self.graph.at[state as usize]..self.graph.at[state as usize + 1]];
        let numbers = |set: u32, state: u32| self.numbers[set as usize].get(state as usize).copied().unwrap_or(NONE);
        let of = self.said.states[state as usize];
        let after = self.after.get(set as usize).map_or(&[][..], |after| &after[self.kinds[0][of as usize] as usize]);
        while at.step <= all.len() && self.looked.at(state) {
            let (next, own) = match all.get(at.step) {
                Some(&next) => (next, self.said.steps[self.graph.at[state as usize] + at.step]),
                None => (state, self.said.stays[state as usize]),
            };
            // As in `steps`: of two that stay only the first.
            let said = (of, own);
            if !(next == state && at.stayed)
                && let Some(&Some((from, to))) = after.get(self.kinds[1][own as usize] as usize)
                && !self.said.any(never, said)
            {
                while from + at.way < to {
                    let (set, put_off) = self.ways[(from + at.way) as usize];
                    at.way += 1;
                    let to = numbers(set, next);
                    if to != NONE {
                        return Some(Step { to, said, put_off });
                    }
                }
            }
            at.stayed |= next == state;
            at.way = 0;
            at.step += 1;
        }
        None
    }

    /// Notes the places that a step to `next` with this row leads to from the set `set`.
    fn go(&mut self, next: u32, set: u32, row: Row) -> Out<()> {
        let (from, to) = self.ways(set, row)?;
        for way in from..to {
            let set = self.ways[way as usize].0;
            if !self.everywhere.contains(&set) {
                self.place(next, set);
            }
        }
        Ok(())
    }

    /// Whether any step may leave the set as it is, as it only asks for what may always be put off. In `p ~> q` that is so until
    /// the `p` that no `q` follows.
    fn can_wait(&self, set: u32) -> bool {
        let waits = |&f: &u32| matches!(self.f.all[f as usize], Formula::Eventually(inside) if !self.f.plain(inside));
        let set = &self.sets[set as usize];
        !set.is_empty() && set.iter().all(waits)
    }

    /// Notes the places of each set that can wait in every state, as all initial states come to it by staying as they are: it goes
    /// with every state then, and no step has to be looked at to say so.
    fn wait_everywhere(&mut self, set: u32, initial: u32) -> Out<()> {
        if self.looked.until.is_some() {
            return Ok(());
        }
        let graph = self.graph;
        let (mut found, mut at) = (vec![set], 0);
        while let Some(&set) = found.get(at) {
            at += 1;
            if self.can_wait(set) {
                self.everywhere.push(set);
                graph.reached(initial).iter().for_each(|&state| _ = self.place(state, set));
            }
            let mut all: Option<Vec<u32>> = None;
            for state in 0..initial {
                // As in `steps`: of two that stay only the first.
                let steps = graph.at[state as usize]..graph.at[state as usize + 1];
                let own = steps.into_iter().find(|&step| graph.to[step] == state).map(|step| self.said.steps[step]);
                let row = (self.said.states[state as usize], own.unwrap_or(self.said.stays[state as usize]));
                let (from, to) = self.ways(set, row)?;
                let to = &self.ways[from as usize..to as usize];
                let goes = |set: &u32| to.iter().any(|way| way.0 == *set);
                match &mut all {
                    Some(all) => all.retain(goes),
                    None => all = Some(to.iter().map(|way| way.0).collect()),
                }
            }
            for set in all.into_iter().flatten() {
                if !found.contains(&set) {
                    found.push(set);
                }
            }
        }
        Ok(())
    }

    /// Finds every place from the initial states on, then forgets those with a set that no loop can go through, as each of its steps
    /// there puts off the same formula. In `p ~> q` these are all those before the `p` that no `q` follows.
    fn explore(&mut self, set: u32, initial: u32) -> Out<()> {
        for state in 0..initial {
            self.place(state, set);
        }
        self.wait_everywhere(set, initial)?;
        let mut at = 0;
        while let Some(&(state, set)) = self.places.get(at) {
            at += 1;
            if !self.looked.at(state) {
                continue;
            }
            let steps = self.graph.at[state as usize]..self.graph.at[state as usize + 1];
            let (of, mut stayed) = (self.said.states[state as usize], false);
            // Most often they lead to none.
            if self.same {
                let (from, to) = self.ways(set, (of, self.said.stays[state as usize]))?;
                for way in from..to {
                    let set = self.ways[way as usize].0;
                    if !self.everywhere.contains(&set) {
                        steps.clone().for_each(|step| _ = self.place(self.graph.to[step], set));
                        self.place(state, set);
                    }
                }
                continue;
            }
            for step in steps {
                let next = self.graph.to[step];
                // As in `steps`: of two that stay only the first.
                if next != state || !std::mem::replace(&mut stayed, true) {
                    self.go(next, set, (of, self.said.steps[step]))?;
                }
            }
            if !stayed {
                self.go(state, set, (of, self.said.stays[state as usize]))?;
            }
        }
        let loops = self.loops_of_sets();
        self.places.retain(|p| loops[p.1 as usize]);
        self.places.shrink_to_fit();
        for (numbers, loops) in self.numbers.iter_mut().zip(loops) {
            if loops { numbers.fill(NONE) } else { *numbers = Vec::new() }
        }
        for (n, &(state, set)) in self.places.iter().enumerate() {
            self.numbers[set as usize][state as usize] = small(n);
        }
        Ok(())
    }

    /// Whether a loop may go through places with each set, by the ways that are known: none can if each of its steps there puts off the
    /// same formula.
    fn loops_of_sets(&self) -> Vec<bool> {
        let to = |set: usize| {
            let ranges = self.after.get(set).into_iter().flatten().flatten().flatten();
            ranges.flat_map(|&(from, to)| &self.ways[from as usize..to as usize]).copied().collect::<HashSet<_>>()
        };
        let to: Vec<After> = (0..self.sets.len()).map(|set| to(set).into_iter().collect()).collect();
        let mut loops = vec![false; self.sets.len()];
        let all: Vec<u32> = (0..small(self.sets.len())).collect();
        let mut tarjan = Tarjan::new(self.sets.len());
        tarjan.parts(
            &all,
            |set, at| {
                at.step += 1;
                to[set as usize].get(at.step - 1).map(|way| way.0)
            },
            |of, part, label| {
                let inside = part.iter().flat_map(|&set| &to[set as usize]).filter(|way| of[way.0 as usize] == label);
                let may = inside.fold(None, |all, way| Some(all.unwrap_or(u64::MAX) & way.1)) == Some(0);
                for &set in part {
                    loops[set as usize] = may;
                }
            },
        );
        loops
    }

    /// Every loop that satisfies all that is wanted, as large as it can be: its places, and what its steps must not be.
    fn fair(&self) -> Vec<Loop> {
        let all = vec![((0..small(self.places.len())).collect(), Vec::new())];
        self.sought().loops(all, &mut Tarjan::new(self.places.len()), |place, at, never| self.next(place, at, never))
    }

    fn sought(&self) -> Sought<'a> {
        Sought { said: self.said, wanted: self.wanted, bits: self.bits }
    }

    /// Whether what is wanted may be found, from the loops that the fairness alone allows: false only if [`Search::broken`] finds none.
    /// A loop of places goes around in one of these. Which places a behavior comes to isn't asked, as that takes longer: all are
    /// taken that some row of a state and some row of a step could lead to.
    fn may_break(&mut self, fair: &FairStates) -> bool {
        if self.wanted.along.is_empty() {
            let steps = Bare { graph: self.graph, said: self.said, looked: self.looked };
            return self.sought().any(fair, |state, at, never| steps.next(state, at, never));
        }
        let first = self.set(self.wanted.along.clone());
        let Some(goes) = self.sets_of_loops(first) else { return true };
        let mut labels = Vec::new();
        let mut todo = Vec::new();
        for (label, (states, never)) in (0..).zip(&fair.loops) {
            let from = self.places.len();
            for (set, goes) in (0..).zip(&goes) {
                for &state in states {
                    if goes.get(self.kinds[0][self.said.states[state as usize] as usize] as usize) == Some(&true) {
                        self.place(state, set);
                    }
                }
            }
            labels.resize(self.places.len(), label);
            if from < self.places.len() {
                todo.push(((small(from)..small(self.places.len())).collect(), never.clone()));
            }
        }
        let mut tarjan = Tarjan::new(labels.len());
        (tarjan.of, tarjan.parts) = (labels, small(fair.loops.len()));
        !self.sought().loops(todo, &mut tarjan, |place, at, never| self.next(place, at, never)).is_empty()
    }

    /// For each set that `first` can lead to, whatever the states are, and for each kind of state: whether a loop may go on from there.
    /// None if there is too much to look at, or something that can't be checked.
    fn sets_of_loops(&mut self, first: u32) -> Option<Vec<Vec<bool>>> {
        const MANY: usize = 1 << 12;
        let rows = [0, 1].map(|i| {
            let mut rows: Vec<u32> = Vec::new();
            for (row, &kind) in (0..).zip(&self.kinds[i]) {
                // Kinds are numbered as they come.
                if kind as usize == rows.len() {
                    rows.push(row);
                }
            }
            rows
        });
        let mut set = first;
        while (set as usize) < self.sets.len() {
            if self.sets.len() * rows[0].len() * rows[1].len() > MANY {
                return None;
            }
            for &state in &rows[0] {
                for &step in &rows[1] {
                    self.ways(set, (state, step)).ok()?;
                }
            }
            set += 1;
        }
        let loops = self.loops_of_sets();
        let goes_on = |&(from, to): &(u32, u32)| self.ways[from as usize..to as usize].iter().any(|way| loops[way.0 as usize]);
        let of_kind = |ways: &Ways| ways.iter().flatten().any(goes_on);
        Some(self.after.iter().zip(&loops).map(|(after, &is_loop)| after.iter().map(|ways| is_loop && of_kind(ways)).collect()).collect())
    }

    /// The shortest way of at least one step from `from` to a step that `goal` accepts, within a group.
    fn way(
        &mut self,
        from: &[u32],
        never: &[u32],
        within: Option<&HashMap<u32, u32>>,
        goal: &dyn Fn(&Self, &Step) -> bool,
    ) -> Out<Option<Vec<u32>>> {
        Ok(self
            .way_of_steps(from, never, within, goal)?
            .map(|(first, steps)| [first].into_iter().chain(steps.iter().map(|s| s.to)).collect()))
    }

    /// The same: where it starts, and its steps.
    fn way_of_steps(
        &mut self,
        from: &[u32],
        never: &[u32],
        within: Option<&HashMap<u32, u32>>,
        goal: &dyn Fn(&Self, &Step) -> bool,
    ) -> Out<Option<(u32, Vec<Step>)>> {
        let none = Step { to: NONE, said: (0, 0), put_off: 0 };
        let mut before: HashMap<u32, (u32, Step)> = from.iter().map(|&p| (p, (NONE, none))).collect();
        let mut todo: VecDeque<u32> = from.iter().copied().collect();
        let mut steps = Vec::new();
        while let Some(p) = todo.pop_front() {
            self.steps(p, never, &mut steps)?;
            for s in &steps {
                if within.is_some_and(|w| !w.contains_key(&s.to)) {
                    continue;
                }
                if goal(self, s) {
                    let mut all = vec![*s];
                    let mut at = p;
                    while let Some(&(b, step)) = before.get(&at)
                        && b != NONE
                    {
                        all.push(step);
                        at = b;
                    }
                    all.reverse();
                    return Ok(Some((at, all)));
                }
                if let std::collections::hash_map::Entry::Vacant(e) = before.entry(s.to) {
                    e.insert((p, *s));
                    todo.push_back(s.to);
                }
            }
        }
        Ok(None)
    }

    /// Of some loops, each with what its steps must not be, the one that is the fewest steps from `roots`:
    /// of several, the first in the order of the steps.
    fn nearest(&mut self, roots: &[u32], mut loops: Vec<Loop>) -> Out<Option<Loop>> {
        if loops.len() < 2 {
            return Ok(loops.pop());
        }
        let mut of: HashMap<u32, usize> = HashMap::new();
        for (i, (part, _)) in loops.iter().enumerate() {
            of.extend(part.iter().map(|&p| (p, i)));
        }
        let mut seen: HashSet<u32> = roots.iter().copied().collect();
        let mut todo: VecDeque<u32> = roots.iter().copied().collect();
        let mut steps = Vec::new();
        while let Some(p) = todo.pop_front() {
            if let Some(&i) = of.get(&p) {
                return Ok(Some(loops.swap_remove(i)));
            }
            self.steps(p, &[], &mut steps)?;
            todo.extend(steps.iter().map(|s| s.to).filter(|&to| seen.insert(to)));
        }
        Ok(loops.pop())
    }

    /// The behavior to show that satisfies all that is wanted, if there is one.
    fn broken(mut self, initial: u32) -> Out<Option<(Vec<u32>, Lasso)>> {
        let set = self.set(self.wanted.along.clone());
        self.explore(set, initial)?;
        let found = self.fair();
        if found.is_empty() {
            return Ok(None);
        }
        let roots: Vec<u32> = (0..initial).map(|n| self.place(n, set)).collect();
        self.in_order = true;
        let Some(nearest) = self.nearest(&roots, found)? else { return Ok(None) };
        self.shortest(&roots, &nearest).map(Some)
    }

    /// Steps from `first` back to it, in a group, that do all that is wanted of a loop: of an `unless`, its second if it is `asked`.
    fn round(&mut self, first: u32, inside: &HashMap<u32, u32>, never: &[u32], asked: &[bool]) -> Out<Option<Vec<Step>>> {
        let wanted = self.wanted;
        let mut goals: Vec<Goal<Self>> = Vec::new();
        let seconds = wanted.unless.iter().zip(asked).filter(|(_, asked)| **asked).filter_map(|((_, b), _)| b.as_ref());
        for &f in wanted.again.iter().chain(seconds) {
            goals.push(Box::new(move |s: &Self, step: &Step| s.holds(f, step.said)));
        }
        for bit in 0..self.eventual.len() {
            goals.push(Box::new(move |_: &Self, step: &Step| step.put_off >> bit & 1 == 0));
        }
        // The nearest step that a goal still asks for, again and again: a step on the way to one may be what
        // others ask for. One that no step of the group meets is the second of an `unless` that isn't needed.
        let mut met = vec![false; goals.len()];
        let mut round: Vec<Step> = Vec::new();
        let mut at = first;
        while met.contains(&false) {
            let asked = |s: &Self, step: &Step| goals.iter().zip(&met).any(|(goal, met)| !met && goal(s, step));
            let Some((_, more)) = self.way_of_steps(&[at], never, Some(inside), &asked)? else { break };
            for step in more {
                for (goal, met) in goals.iter().zip(&mut met) {
                    *met = *met || goal(self, &step);
                }
                at = step.to;
                round.push(step);
            }
        }
        if at != first || round.is_empty() {
            let Some((_, more)) = self.way_of_steps(&[at], never, Some(inside), &|_, s| s.to == first)? else { return Ok(None) };
            round.extend(more);
        }
        Ok(Some(round))
    }

    /// How many of the steps from `first` lead to another state: the others aren't shown.
    fn moves(&self, first: u32, steps: &[Step]) -> usize {
        let state = |p: u32| self.places[p as usize].0;
        let from = std::iter::once(first).chain(steps.iter().map(|s| s.to));
        from.zip(steps).filter(|(from, s)| state(*from) != state(s.to)).count()
    }

    /// Whether a behavior may repeat the step `s` alone for ever.
    fn is_fair_alone(&self, s: &Step) -> bool {
        let holds = |f: u32| self.holds(f, s.said);
        s.put_off == 0
            && self.wanted.again.iter().all(|&f| holds(f))
            && self.wanted.unless.iter().all(|&(a, b)| !holds(a) || b.is_some_and(holds))
    }

    /// The states up to the nearest one that a behavior may stay in for ever, if they are fewer than `fewer`.
    fn still(&mut self, roots: &[u32], fewer: usize) -> Out<Option<Vec<u32>>> {
        // How each place was first reached. A step that stays in a state shows none, so what it leads to comes first.
        let mut before: HashMap<u32, u32> = HashMap::new();
        let mut todo: VecDeque<(u32, u32, usize)> = roots.iter().map(|&p| (p, NONE, 1)).collect();
        let mut steps = Vec::new();
        while let Some((p, from, shown)) = todo.pop_front() {
            if shown >= fewer {
                break;
            }
            if before.contains_key(&p) {
                continue;
            }
            before.insert(p, from);
            self.steps(p, &[], &mut steps)?;
            if steps.iter().any(|s| s.to == p && self.is_fair_alone(s)) {
                let way = std::iter::successors(Some(p), |p| before.get(p).copied().filter(|&b| b != NONE));
                let mut states: Vec<u32> = way.map(|p| self.places[p as usize].0).collect();
                states.reverse();
                states.dedup();
                return Ok(Some(states));
            }
            for s in &steps {
                if self.places[s.to as usize].0 == self.places[p as usize].0 {
                    todo.push_front((s.to, p, shown));
                } else {
                    todo.push_back((s.to, p, shown + 1));
                }
            }
        }
        Ok(None)
    }

    /// The behavior to show: the one into the nearest loop, or one that ends in staying in a state if fewer lines show it.
    fn shortest(&mut self, roots: &[u32], (part, never): &Loop) -> Out<(Vec<u32>, Lasso)> {
        let (states, lasso) = self.behavior(roots, part, never)?;
        // That it stays is a line too.
        let fewer = if matches!(lasso, Lasso::Stays) { states.len() } else { states.len() - 1 };
        // Putting steps in order takes long, so first without it: only as far as such a state is there an order to keep.
        self.in_order = false;
        let near = self.still(roots, fewer)?;
        self.in_order = true;
        let Some(near) = near else { return Ok((states, lasso)) };
        Ok(self.still(roots, near.len() + 1)?.map_or((states, lasso), |still| (still, Lasso::Stays)))
    }

    /// The states of a behavior that goes from an initial state into the loop, and where the loop starts.
    fn behavior(&mut self, initial: &[u32], part: &[u32], never: &[u32]) -> Out<(Vec<u32>, Lasso)> {
        let inside: HashMap<u32, u32> = part.iter().map(|&p| (p, 0)).collect();
        let missing = || fault::<(Vec<u32>, Lasso)>("tlala lost the way to a loop that it found: this is a bug in tlala");
        let mut way = match initial.iter().find(|p| inside.contains_key(p)) {
            Some(&p) => vec![p],
            None => match self.way(initial, &[], None, &|_, s| inside.contains_key(&s.to))? {
                Some(way) => way,
                None => return missing(),
            },
        };
        let start = way.len() - 1;
        let first = way[start];
        let wanted = self.wanted;
        // The second of an `unless` is needed only if the loop has a step for its first: asking for all makes most loops
        // longer than they have to be, but a few shorter.
        let Some(mut steps) = self.round(first, &inside, never, &vec![true; wanted.unless.len()])? else { return missing() };
        let mut asked = vec![false; wanted.unless.len()];
        loop {
            let Some(fewer) = self.round(first, &inside, never, &asked)? else { return missing() };
            let mut more = false;
            for (&(a, b), asked) in wanted.unless.iter().zip(&mut asked) {
                let has = |f: u32| fewer.iter().any(|s| self.holds(f, s.said));
                if has(a) && !b.is_some_and(has) {
                    if std::mem::replace(asked, true) {
                        return missing();
                    }
                    more = true;
                }
            }
            if !more {
                if self.moves(first, &fewer) < self.moves(first, &steps) {
                    steps = fewer;
                }
                break;
            }
        }
        way.extend(steps.iter().map(|s| s.to));
        let mut states: Vec<u32> = way.into_iter().map(|p| self.places[p as usize].0).collect();
        // The last is the first of the loop again.
        let mut lasso = Lasso::Back(start);
        if states[start..].iter().all(|&s| s == states[start]) {
            states.truncate(start + 1);
            // Repeats of a state on the way say nothing.
            states.dedup();
            lasso = Lasso::Stays;
        } else {
            states.pop();
            // Repeats of a state on the way say nothing, nor does one at either end of the loop.
            let mut kept: Vec<u32> = Vec::new();
            let mut back = 0;
            for (i, s) in states.into_iter().enumerate() {
                if i == start {
                    back = kept.len();
                }
                if kept.last() == Some(&s) {
                    back = back.min(kept.len() - 1);
                    continue;
                }
                kept.push(s);
            }
            while kept.len() > back + 1 && kept.last() == Some(&kept[back]) {
                kept.pop();
            }
            states = kept;
            if let Lasso::Back(at) = &mut lasso {
                *at = back;
            }
        }
        Ok((states, lasso))
    }
}

/// Finds the strongly connected parts of a graph, again and again in parts of these (Tarjan's algorithm).
struct Tarjan {
    /// The part that each place was last found in.
    of: Vec<u32>,
    parts: u32,
    /// When each place was come to, from 1, and the earliest that it leads to.
    index: Vec<u32>,
    low: Vec<u32>,
}

impl Tarjan {
    fn new(places: usize) -> Self {
        Self { of: vec![0; places], parts: 0, index: vec![0; places], low: vec![0; places] }
    }

    /// Gives each strongly connected part of `places` to `each`, with the part that every place is in and the number of this
    /// one. `places` are all there are, or a part that was found. `next` gives the steps from a place one by one: those that
    /// lead elsewhere are passed over.
    fn parts(&mut self, places: &[u32], mut next: impl FnMut(u32, &mut Cursor) -> Option<u32>, mut each: impl FnMut(&[u32], &[u32], u32)) {
        let Some(&first) = places.first() else { return };
        let here = self.of[first as usize];
        for &p in places {
            self.index[p as usize] = 0;
        }
        let (mut count, mut stack) = (0, Vec::new());
        let mut way: Vec<(u32, Cursor)> = Vec::new();
        for &root in places {
            let mut enter = (self.index[root as usize] == 0).then_some(root);
            loop {
                if let Some(place) = enter.take() {
                    count += 1;
                    (self.index[place as usize], self.low[place as usize]) = (count, count);
                    stack.push(place);
                    way.push((place, Cursor::default()));
                }
                let Some((place, at)) = way.last_mut() else { break };
                let place = *place as usize;
                if let Some(to) = next(small(place), at) {
                    // One that was given to `each` is in another part since.
                    if self.of[to as usize] == here {
                        match self.index[to as usize] {
                            0 => enter = Some(to),
                            i => self.low[place] = self.low[place].min(i),
                        }
                    }
                    continue;
                }
                way.pop();
                let low = self.low[place];
                if let Some((before, _)) = way.last() {
                    let before = &mut self.low[*before as usize];
                    *before = (*before).min(low);
                }
                if low == self.index[place] {
                    let from = stack.iter().rposition(|&p| p as usize == place).unwrap_or(0);
                    self.parts += 1;
                    for &p in &stack[from..] {
                        self.of[p as usize] = self.parts;
                    }
                    each(&self.of, &stack[from..], self.parts);
                    stack.truncate(from);
                }
            }
        }
    }
}

/// The strongly connected parts of the states.
struct Groups {
    /// The number of the part that each state is in, from 1. It is 0 for what is no state.
    of: Vec<u32>,
    /// The states, one part after the other, and where each part ends.
    all: Vec<u32>,
    ends: Vec<usize>,
}

impl Groups {
    /// Those of the states for which `is_state` holds: a number without a state is in none, as what is said of it means nothing.
    fn new(graph: &Graph, is_state: impl Fn(u32) -> bool) -> Self {
        let states: Vec<u32> = (0..small(graph.at.len() - 1)).filter(|&n| is_state(n)).collect();
        let (mut all, mut ends) = (Vec::with_capacity(states.len()), Vec::new());
        let mut tarjan = Tarjan::new(graph.at.len() - 1);
        tarjan.parts(
            &states,
            |state, at| {
                at.step += 1;
                graph.to[graph.at[state as usize]..graph.at[state as usize + 1]].get(at.step - 1).copied()
            },
            |_, part, _| {
                all.extend(part);
                ends.push(all.len());
            },
        );
        Self { of: tarjan.of, all, ends }
    }

    fn part(&self, n: usize) -> &[u32] {
        &self.all[n.checked_sub(1).map_or(0, |before| self.ends[before])..self.ends[n]]
    }
}

/// The steps between the states alone, with nothing that must hold from one on.
struct Bare<'a> {
    graph: &'a Graph,
    said: &'a Said,
    looked: &'a Looked,
}

impl Bare<'_> {
    /// As [`Search::next`], for the places with an empty set, each of which has its state's number.
    fn next(&self, state: u32, at: &mut Cursor, never: &[u64]) -> Option<Step> {
        let steps = self.graph.at[state as usize]..self.graph.at[state as usize + 1];
        while at.step <= steps.len() && self.looked.at(state) {
            let step = steps.start + at.step;
            at.step += 1;
            let (to, own) =
                if step == steps.end { (state, self.said.stays[state as usize]) } else { (self.graph.to[step], self.said.steps[step]) };
            if to == state && std::mem::replace(&mut at.stayed, true) {
                continue;
            }
            let said = (self.said.states[state as usize], own);
            if !self.said.any(never, said) {
                return Some(Step { to, said, put_off: 0 });
            }
        }
        None
    }
}

/// The loops of states that the fairness of the spec allows, each as large as it can be. What breaks a property goes around in one of
/// these, as it is fair too.
struct FairStates {
    loops: Vec<Loop>,
    /// The number of the loop that each state is in, or [`NONE`].
    of: Vec<u32>,
}

impl FairStates {
    fn new(steps: &Bare, groups: &Groups, sought: &Sought, threads: usize) -> Self {
        let next = |state, at: &mut Cursor, never: &[u64]| steps.next(state, at, never);
        let (taken, all) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
        let work = || {
            let (mut found, mut todo, mut seen) = (Vec::new(), Vec::new(), Vec::new());
            loop {
                let from = taken.fetch_add(64, Ordering::Relaxed);
                if from >= groups.ends.len() {
                    break;
                }
                for n in from..(from + 64).min(groups.ends.len()) {
                    sought.judge((groups.part(n), &groups.of, small(n + 1)), (&[], &[]), &next, &mut seen, (&mut found, &mut todo));
                }
            }
            if !todo.is_empty() {
                let mut tarjan = Tarjan::new(groups.of.len());
                (tarjan.of, tarjan.parts) = (groups.of.clone(), small(groups.ends.len()));
                found.extend(sought.loops(todo, &mut tarjan, next));
            }
            all.lock().unwrap_or_else(std::sync::PoisonError::into_inner).extend(found);
        };
        std::thread::scope(|s| {
            (1..threads).for_each(|_| _ = s.spawn(work));
            work();
        });
        let loops: Vec<Loop> = all.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut of = vec![NONE; groups.of.len()];
        for (n, (states, _)) in (0..).zip(&loops) {
            for &state in states {
                of[state as usize] = n;
            }
        }
        Self { loops, of }
    }
}

/// What a loop is looked for that satisfies.
struct Sought<'a> {
    said: &'a Said,
    wanted: &'a Wanted,
    /// As in [`Search`].
    bits: &'a [u32],
}

impl Sought<'_> {
    /// The bits of some formulas, or nothing for none: most often there are none.
    fn mask(&self, never: &[u32]) -> Vec<u64> {
        mask(never.iter().map(|&f| self.bits[f as usize]), if never.is_empty() { 0 } else { self.said.flips.len() })
    }

    /// Looks at a strongly connected part of the places: those that `of` says are in the part `label`. `never` is what its steps must
    /// not be, as formulas and as their bits. Puts it in the first of `to` if it is a loop that satisfies what is wanted. If one may be
    /// in it without some of the steps, puts it in the second, with these.
    fn judge(
        &self,
        (part, of, label): (&[u32], &[u32], u32),
        (never, not): (&[u32], &[u64]),
        next: &impl Fn(u32, &mut Cursor, &[u64]) -> Option<Step>,
        seen: &mut Vec<u64>,
        to: (&mut Vec<Loop>, &mut Vec<Loop>),
    ) {
        let bit = |f: u32| self.bits[f as usize];
        seen.clear();
        seen.resize(self.said.flips.len(), 0);
        let (mut put_off, mut any, mut last) = (u64::MAX, false, (NONE, NONE));
        for &p in part {
            let mut at = Cursor::default();
            while let Some(s) = next(p, &mut at, not) {
                if of[s.to as usize] != label {
                    continue;
                }
                any = true;
                put_off &= s.put_off;
                if s.said != last {
                    last = s.said;
                    seen.iter_mut().enumerate().for_each(|(i, seen)| *seen |= self.said.word(last, i));
                }
            }
        }
        if !any || put_off != 0 || self.wanted.again.iter().any(|&f| !has(seen, bit(f))) {
            return;
        }
        // Without the steps that must not be repeated, the part may fall apart: look in each piece.
        let mut without = never.to_vec();
        let unless = self.wanted.unless.iter().filter(|(a, b)| has(seen, bit(*a)) && !b.is_some_and(|b| has(seen, bit(b))));
        without.extend(unless.map(|w| w.0));
        let to = if without.len() == never.len() { to.0 } else { to.1 };
        to.push((part.to_vec(), without));
    }

    /// Every loop that satisfies what is wanted, as large as it can be, in the places of each of `todo` without the steps there that
    /// must not be. `tarjan` has a part for each of these. `next` gives the steps from a place one by one.
    fn loops(&self, mut todo: Vec<Loop>, tarjan: &mut Tarjan, next: impl Fn(u32, &mut Cursor, &[u64]) -> Option<Step>) -> Vec<Loop> {
        let (mut found, mut seen) = (Vec::new(), Vec::new());
        while let Some((places, never)) = todo.pop() {
            let not = self.mask(&never);
            tarjan.parts(
                &places,
                |place, at| next(place, at, &not).map(|s| s.to),
                |of, part, label| self.judge((part, of, label), (&never, &not), &next, &mut seen, (&mut found, &mut todo)),
            );
        }
        found
    }

    /// Whether there is such a loop in those that the fairness allows.
    fn any(&self, fair: &FairStates, next: impl Fn(u32, &mut Cursor, &[u64]) -> Option<Step>) -> bool {
        let (mut found, mut todo, mut seen) = (Vec::new(), Vec::new(), Vec::new());
        for (label, (states, never)) in (0..).zip(&fair.loops) {
            let not = self.mask(never);
            self.judge((states, &fair.of, label), (never, &not), &next, &mut seen, (&mut found, &mut todo));
            if !found.is_empty() {
                return true;
            }
        }
        if todo.is_empty() {
            return false;
        }
        // The states that are in no loop have a part of their own, which no step goes on to.
        let mut tarjan = Tarjan::new(fair.of.len());
        (tarjan.of, tarjan.parts) = (fair.of.clone(), small(fair.loops.len()));
        !self.loops(todo, &mut tarjan, next).is_empty()
    }
}

/// The places of a loop, and what its steps must not be.
type Loop = (Vec<u32>, Vec<u32>);

/// A property that doesn't hold, the states of a behavior that breaks it, and how that goes on.
pub(crate) type Broken = (String, Vec<u32>, Lasso);

/// How many initial states there are, and those that a `VIEW` makes one with one of these, each with its number.
pub(crate) type Initial = (u32, Vec<(u32, Vec<Val>)>);

/// What the fairness asks, and what the behaviors satisfy that break each property, with its name: one of these for each way to
/// break it.
fn wanted<'p>(p: &'p Program, w: &mut Worker) -> (Formulas, Wanted, Vec<(&'p String, Wanted)>) {
    let mut f = Formulas::default();
    let mut fairness = Wanted::default();
    for t in &p.fairness {
        let part = f.of(&known(p, w, t, true), true);
        fairness.add(&mut f, part);
    }
    let mut each = Vec::new();
    for (name, t) in &p.temporal {
        let broken = f.of(&known(p, w, t, true), false);
        // A behavior breaks one side of an `\/`.
        let ways = if let Formula::Or(any) = &f.all[broken as usize]
            && !f.plain(broken)
        {
            any.clone()
        } else {
            vec![broken]
        };
        for way in ways {
            let mut wanted = fairness.clone();
            wanted.add(&mut f, way);
            each.push((name, wanted));
        }
    }
    (f, fairness, each)
}

/// Whether `asks` holds of an expression in the properties or the fairness.
fn any_asks(p: &Program, asks: fn(&Program, Root) -> bool) -> bool {
    fn any(p: &Program, t: &Temporal, asks: fn(&Program, Root) -> bool) -> bool {
        match t {
            Temporal::Holds(root, _) => asks(p, *root),
            Temporal::Not(t) | Temporal::Always(t) | Temporal::Eventually(t) => any(p, t, asks),
            Temporal::And(all) | Temporal::Or(all) => all.iter().any(|t| any(p, t, asks)),
        }
    }
    !p.temporal.is_empty() && p.fairness.iter().chain(p.temporal.iter().map(|t| &t.1)).any(|t| any(p, t, asks))
}

/// Whether the properties or the fairness read registers, or how much of the check is done but for the duration, which
/// needs no order.
pub(crate) fn reads_progress(p: &Program) -> bool {
    any_asks(p, recall::reads_progress)
}

/// Refuses `TLCGet` in what a simulation asks of the states of a behavior: it says how far a search is.
pub(crate) fn asks_the_search(p: &Program) -> Out<()> {
    if any_asks(p, recall::uses_get) {
        return fault(
            "`TLCGet` in a temporal property or the fairness can't be checked in a simulation: a behavior is looked at once it has ended",
        );
    }
    Ok(())
}

/// Refuses `TLCGet` where it has no one answer: TLC asks what is followed along the way of a state once for each step that
/// leads there, with what `TLCGet` has at that step.
fn one_answer(p: &Program, w: &mut Worker) -> Out<()> {
    if p.view.is_some() && (reads_progress(p) || any_asks(p, recall::reads_duration)) {
        return fault(
            "`TLCGet` of a register or of how much is checked, in a temporal property or the fairness and with a `VIEW`, can't be checked: the steps are worked out once more then",
        );
    }
    if p.view.is_some() && recall::steps_ask_how_much(p) {
        return fault(
            "`TLCGet` of how much is checked, in `Next`, a constraint or the `VIEW`, can't be checked with a `VIEW` and a temporal property: the steps are worked out once more then",
        );
    }
    let (f, _, each) = wanted(p, w);
    let asks = f.literals.iter().map(|l| recall::uses_get(p, l.0)).collect::<Vec<_>>();
    if !asks.contains(&true) {
        return Ok(());
    }
    for (name, wanted) in each {
        let mut todo = wanted.along;
        while let Some(n) = todo.pop() {
            match &f.all[n as usize] {
                Formula::Is(l, _) if asks[*l as usize] => {
                    return fault(format!(
                        "`TLCGet` in the property `{name}` can't be checked: it isn't in a `[]<>` or `<>[]` alone, so TLC asks it of a state once for each step that leads there, and it may say something else each time"
                    ));
                }
                Formula::Is(..) => {}
                Formula::And(all) | Formula::Or(all) => todo.extend(all),
                Formula::Always(f) | Formula::Eventually(f) => todo.push(*f),
            }
        }
    }
    Ok(())
}

/// Checks the temporal properties over the states and the steps that were found.
pub(crate) fn check(
    p: &Program,
    states: &States,
    initial: Initial,
    found: Vec<Steps>,
    looked: &Looked,
    workers: &mut [Worker],
) -> Out<Option<Broken>> {
    let (initial, merged) = initial;
    let graph = Graph::new(states.len(), found);
    let (f, fairness, each) = wanted(p, &mut workers[0]);
    let mut formulas = Vec::new();
    for (_, w) in &each {
        formulas.extend(w.again.iter().copied().chain(w.unless.iter().flat_map(|&(a, b)| [Some(a), b]).flatten()));
        w.along.iter().for_each(|&n| f.plain_parts(n, &mut formulas));
    }
    formulas.sort_unstable();
    formulas.dedup();
    let mut bits = vec![NONE; f.all.len()];
    formulas.iter().zip(0..).for_each(|(&n, bit)| bits[n as usize] = bit);
    // The few states of a behavior are looked at quicker than these would be found.
    let groups = (!looked.is_behavior).then(OnceLock::new);
    let said = ask(p, states, merged, &graph, (&f, &formulas), looked, groups.as_ref(), workers)?;
    let fair = groups.as_ref().and_then(OnceLock::get).map(|groups| {
        let sought = Sought { said: &said, wanted: &fairness, bits: &bits };
        FairStates::new(&Bare { graph: &graph, said: &said, looked }, groups, &sought, workers.len())
    });
    // Each way to break a property by itself. What is reported is of the first that is found broken or can't be checked, so
    // those after that one needn't be looked at.
    let (taken, first) = (AtomicUsize::new(0), AtomicUsize::new(usize::MAX));
    let all = Mutex::new(Vec::new());
    let work = || {
        loop {
            let n = taken.fetch_add(1, Ordering::Relaxed);
            if n >= each.len() || n > first.load(Ordering::Relaxed) {
                return;
            }
            let (name, wanted) = &each[n];
            let search = || Search::new(p, states, &graph, &said, looked, &f, wanted, &bits);
            // Most often there is nothing to find, which this says without a look at which places a behavior comes to.
            if fair.as_ref().is_some_and(|fair| !search().may_break(fair)) {
                continue;
            }
            let found = match search().broken(initial) {
                Ok(None) => continue,
                Ok(Some((states, lasso))) => Ok(Some(((*name).clone(), states, lasso))),
                Err(e) => Err(e),
            };
            first.fetch_min(n, Ordering::Relaxed);
            all.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push((n, found));
        }
    };
    std::thread::scope(|s| {
        for _ in 1..workers.len().min(each.len()) {
            if let Err(e) = std::thread::Builder::new().stack_size(STACK).spawn_scoped(s, work) {
                panic!("start a thread to look for loops on: {e}");
            }
        }
        work();
    });
    let all = all.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
    all.into_iter().min_by_key(|found| found.0).map_or(Ok(None), |found| found.1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path as File;

    /// Numbers that are the same each time.
    struct Draw(u64);

    impl Draw {
        fn below(&mut self, n: u32) -> u32 {
            self.0 = self.0.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
            u32::try_from((self.0 >> 33) % u64::from(n)).expect("less than `n`")
        }

        fn formula(&mut self, f: &mut Formulas, deep: u32) -> u32 {
            match if deep == 0 { 0 } else { self.below(5) } {
                0 => {
                    let is = Formula::Is(self.below(LITERALS), self.below(2) == 0);
                    f.add(is)
                }
                1 => {
                    let inside = self.formula(f, deep - 1);
                    f.always(inside)
                }
                2 => {
                    let inside = self.formula(f, deep - 1);
                    f.eventually(inside)
                }
                n => {
                    let all = vec![self.formula(f, deep - 1), self.formula(f, deep - 1)];
                    f.add(if n == 3 { Formula::And(all) } else { Formula::Or(all) })
                }
            }
        }
    }

    const LITERALS: u32 = 3;

    /// None yet, of literals of which the first asks something of a state and the others do of a step.
    fn formulas_of_literals() -> Formulas {
        let literals = (0..LITERALS).map(|id| (Root { id, frame: 0 }, id > 0)).collect();
        Formulas { literals, ..Formulas::default() }
    }

    /// Draws which literals hold of each state and step, and says it as [`ask`] does: what is read back is what the literals say.
    fn said(draw: &mut Draw, f: &Formulas, sides: &Sides, graph: &Graph) -> Said {
        let words = sides.flips.len();
        let (mut of_states, mut of_steps) = (Rows::new(words), Rows::new(words));
        let (mut states, mut steps, mut stays) = (Vec::new(), Vec::new(), Vec::new());
        let (mut row, mut all) = (vec![0; words], Vec::new());
        for n in 1..graph.at.len() {
            let state = u64::from(draw.below(2));
            sides.say(f, false, &[state], &mut row);
            states.push(of_states.number(&row));
            let count = graph.at[n] - graph.at[n - 1];
            for i in 0..=count {
                let literals = state | u64::from(draw.below(1 << (LITERALS - 1))) << 1;
                // As `Told::say`: a step has the literals of its state only if it needs them.
                sides.say(f, true, &[if sides.mixed() { literals } else { literals & !1 }], &mut row);
                let own = of_steps.number(&row);
                if i < count { &mut steps } else { &mut stays }.push(own);
                all.push(((states[n - 1], own), literals));
            }
        }
        let said = Said { of_states, of_steps, flips: sides.flips.clone(), states, steps, stays };
        for (row, literals) in all {
            for (bit, side) in (0..).zip(&sides.all) {
                assert_eq!(said.holds(bit, row), f.holds(side.formula, &[literals]), "formula {} of {literals:b}", side.formula);
            }
        }
        said
    }

    /// Rows have the numbers that they were given first, also once there are many.
    #[test]
    fn rows_keep_their_numbers() {
        let mut rows = Rows::new(2);
        let row = |n: u32| [u64::from(n % 3) << 40, u64::from(n)];
        for _ in 0..2 {
            for n in 0..1000 {
                assert_eq!(rows.number(&row(n)), n);
                assert_eq!(rows.number(&row(n)), n);
            }
        }
        assert_eq!(rows.len, 1000);
        assert!((0..1000).all(|n| rows.get(n) == row(n)));
    }

    /// What is said isn't a row for each pair of a state and a step: `\/` and `/\` of one of each are put together from two.
    #[test]
    fn a_state_and_a_step_say_their_parts() {
        let mut f = formulas_of_literals();
        let [state, step, other] = [0, 1, 2].map(|l| f.add(Formula::Is(l, true)));
        let fair = f.add(Formula::Or(vec![state, step]));
        let both = f.add(Formula::And(vec![state, step]));
        let deep = f.add(Formula::Or(vec![both, other]));
        let (always, never) = (f.add(Formula::And(vec![])), f.add(Formula::Or(vec![])));
        assert!(!Sides::new(&f, &[state, step, fair, both, always, never]).mixed());
        assert!(Sides::new(&f, &[fair, deep]).mixed());
        let graph = Graph { at: vec![0, 20, 40], to: vec![0; 40], ..Graph::default() };
        for formulas in [vec![state, step, fair, both, always, never], vec![fair, deep, both]] {
            for seed in 0..50 {
                said(&mut Draw(seed), &f, &Sides::new(&f, &formulas), &graph);
            }
        }
    }

    /// The loops that are found are all there are: on small graphs, against a look at each set of places with each choice of
    /// what its steps must not be.
    #[test]
    fn every_fair_loop_is_found() {
        let dir = File::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs");
        let p = crate::recall::tests::load(&dir.join("JobLease.tla"), &dir.join("JobLease.cfg"));
        let states = States::new(&[], false, 1);
        let (mut with, mut without, mut dropped, mut many, mut mixed, mut waits, mut short) = (0, 0, 0, 0, 0, 0, 0);
        let (mut spared, mut in_pieces) = (0, 0);
        for seed in 0..40_000 {
            let draw = &mut Draw(seed);
            let count = 1 + draw.below(4);
            let mut graph = Graph { at: vec![0], ..Graph::default() };
            for _ in 0..count {
                graph.to.extend((0..count).filter(|_| draw.below(3) == 0));
                graph.at.push(graph.to.len());
            }
            let mut f = formulas_of_literals();
            let (mut fairness, mut wanted) = (Wanted::default(), Wanted::default());
            for n in 0..=draw.below(3) {
                let part = draw.formula(&mut f, 3);
                wanted.add(&mut f, part);
                if n == 0 {
                    fairness = wanted.clone();
                }
            }
            let formulas: Vec<u32> = (0..small(f.all.len())).filter(|&n| f.plain(n)).collect();
            let mut bits = vec![NONE; f.all.len()];
            formulas.iter().zip(0..).for_each(|(&n, bit)| bits[n as usize] = bit);
            let sides = Sides::new(&f, &formulas);
            mixed += usize::from(sides.mixed());
            let said = said(draw, &f, &sides, &graph);
            let looked = Looked::default();
            let search = || Search::new(&p, &states, &graph, &said, &looked, &f, &wanted, &bits);

            let mut all = search();
            let set = all.set(wanted.along.clone());
            all.place(0, set);
            let (mut ways, mut at) = (Vec::new(), 0);
            while at < all.places.len() {
                let mut steps = Vec::new();
                all.steps(small(at), &[], &mut steps).expect("few formulas");
                ways.push(steps);
                at += 1;
            }
            if ways.len() > 12 {
                continue;
            }
            let mut expected: HashSet<(u32, Vec<u32>)> = HashSet::new();
            for part in 1..1_u32 << ways.len() {
                for never in 0..1_u32 << wanted.unless.len() {
                    if is_fair(&all, &ways, part, never) {
                        let places = (0..ways.len()).filter(|n| part >> n & 1 == 1).map(|n| all.places[n]);
                        expected.extend(places.map(|(state, set)| (state, all.sets[set as usize].clone())));
                    }
                }
            }

            let mut s = search();
            let set = s.set(wanted.along.clone());
            s.explore(set, 1).expect("few formulas");
            short += usize::from(steps_by_either_path(&s, draw));
            let loops = s.fair();
            let found: Vec<_> = loops.iter().flat_map(|l| &l.0).map(|&n| s.places[n as usize]).collect();
            let found: HashSet<_> = found.into_iter().map(|(state, set)| (state, s.sets[set as usize].clone())).collect();
            assert_eq!(found, expected, "seed {seed}");
            *(if found.is_empty() { &mut without } else { &mut with }) += 1;

            // What the fairness alone allows leaves out no loop, also if it asks nothing or all that is wanted.
            for fairness in [&Wanted::default(), &fairness, &wanted] {
                let sought = Sought { said: &said, wanted: fairness, bits: &bits };
                let steps = Bare { graph: &graph, said: &said, looked: &looked };
                let fair = FairStates::new(&steps, &Groups::new(&graph, |_| true), &sought, 1);
                let is_open = search().may_break(&fair);
                assert!(is_open || found.is_empty(), "seed {seed}");
                spared += usize::from(!is_open);
                in_pieces += usize::from(fair.loops.iter().any(|l| !l.1.is_empty()));
            }
            dropped += usize::from(s.places.len() < ways.len());
            waits += usize::from(!s.everywhere.is_empty());
            many += usize::from(loops.len() > 1 || loops.iter().any(|l| !l.1.is_empty()));
        }
        assert!(
            [with, without, dropped, many, mixed, waits, short, spared, in_pieces].iter().all(|&n| n > 1000),
            "{with} {without} {dropped} {many} {mixed} {waits} {short} {spared} {in_pieces}"
        );
        // Most graphs without a loop are told by that alone.
        assert!(spared > without * 2, "{spared} of {}", without * 3);
    }

    /// What a step must not be in one loop of states doesn't hold in another that it leads to.
    #[test]
    fn each_loop_of_states_is_looked_at_by_itself() {
        let mut f = formulas_of_literals();
        let [asked, once, never] = [0, 1, 2].map(|l| f.add(Formula::Is(l, true)));
        // A loop with a step `once` has to come by the state 1, and no loop has a step `never`.
        let wanted = Wanted { unless: vec![(once, Some(asked)), (never, None)], ..Wanted::default() };
        let sides = Sides::new(&f, &[asked, once, never]);
        let (mut of_states, mut of_steps) = (Rows::new(1), Rows::new(1));
        let mut rows = |step: bool, literals: &[u64]| {
            let (rows, mut row) = (if step { &mut of_steps } else { &mut of_states }, vec![0]);
            let number = |&literal: &u64| {
                sides.say(&f, step, &[literal], &mut row);
                rows.number(&row)
            };
            literals.iter().map(number).collect::<Vec<_>>()
        };
        // 0 leads to 1, and 1 and 2 to each other by steps `once`. 1 stays by a step `never`, and the others by `once`.
        let graph = Graph { at: vec![0, 1, 2, 3], to: vec![1, 2, 1], ..Graph::default() };
        let (states, steps, stays) = (rows(false, &[0, 1, 0]), rows(true, &[0, 2, 2]), rows(true, &[2, 4, 2]));
        let said = Said { of_states, of_steps, flips: sides.flips.clone(), states, steps, stays };
        let (looked, bits, nothing) = (Looked::default(), [0, 1, 2], Wanted::default());
        let bare = Bare { graph: &graph, said: &said, looked: &looked };
        let sought = |wanted| Sought { said: &said, wanted, bits: &bits };
        let fair = FairStates::new(&bare, &Groups::new(&graph, |_| true), &sought(&nothing), 1);
        assert_eq!(fair.loops.len(), 2);
        assert!(sought(&wanted).any(&fair, |state, at, never| bare.next(state, at, never)));
    }

    /// The parts of the states are those that lead to each other, and a number that no state has is in none.
    #[test]
    fn states_that_lead_to_each_other_are_one_part() {
        // 0 and 2 lead to each other, and 2 to 3. No state is 1.
        let graph = Graph { at: vec![0, 1, 1, 3, 3], to: vec![2, 0, 3], ..Graph::default() };
        let groups = Groups::new(&graph, |n| n != 1);
        let mut parts: Vec<Vec<u32>> = (0..groups.ends.len()).map(|n| groups.part(n).to_vec()).collect();
        for (n, part) in (1..).zip(&mut parts) {
            assert!(part.iter().all(|&state| groups.of[state as usize] == n));
            part.sort_unstable();
        }
        assert_eq!(parts, [vec![3], vec![0, 2]]);
        assert_eq!(groups.of[1], 0);
    }

    /// Holds the short path of [`Search::next`] to the one for any number of ways: the same steps in the same order. Says whether some
    /// place has steps by it.
    fn steps_by_either_path(s: &Search, draw: &mut Draw) -> bool {
        let mut any = false;
        for never in [Vec::new(), s.said.flips.iter().map(|_| 1 << draw.below(8)).collect()] {
            for place in 0..small(s.places.len()) {
                let all = |next: &dyn Fn(&mut Cursor) -> Option<Step>| {
                    let mut at = Cursor::default();
                    let steps = std::iter::from_fn(|| next(&mut at)).map(|step| (step.to, step.said, step.put_off)).collect::<Vec<_>>();
                    (steps, at.only.is_some())
                };
                let (steps, is_short) = all(&|at| s.next(place, at, &never));
                assert_eq!(steps, all(&|at| s.next_way(place, at, &never)).0, "place {place} with {never:?}");
                any |= is_short && !steps.is_empty();
            }
        }
        any
    }

    /// Whether a behavior may go around in just the places of `part` for ever, by steps that the first of an `unless` holds of
    /// only if it isn't in `never`.
    fn is_fair(s: &Search, ways: &[Vec<Step>], part: u32, never: u32) -> bool {
        let wanted = s.wanted;
        let unless = || wanted.unless.iter().enumerate().map(|(i, u)| (never >> i & 1 == 1, u));
        let inside = |n: u32| part >> n & 1 == 1;
        let from = (0..small(ways.len())).filter(|&n| inside(n));
        let steps: Vec<(u32, &Step)> = from
            .flat_map(|n| ways[n as usize].iter().map(move |step| (n, step)))
            .filter(|(_, step)| inside(step.to) && unless().all(|(never, u)| !never || !s.holds(u.0, step.said)))
            .collect();
        let reached = |back: bool| {
            let mut seen = 1 << part.trailing_zeros();
            for _ in ways {
                for (from, step) in &steps {
                    let (a, b) = if back { (step.to, *from) } else { (*from, step.to) };
                    if seen >> a & 1 == 1 {
                        seen |= 1 << b;
                    }
                }
            }
            seen == part
        };
        let some = |f: u32| steps.iter().any(|(_, step)| s.holds(f, step.said));
        !steps.is_empty()
            && reached(false)
            && reached(true)
            && steps.iter().fold(u64::MAX, |all, (_, step)| all & step.put_off) == 0
            && wanted.again.iter().all(|&f| some(f))
            && unless().all(|(never, u)| never || u.1.is_some_and(some))
    }
}
