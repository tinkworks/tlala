//! Checks temporal properties: looks for a behavior that is fair and breaks the property.
//!
//! Such a behavior is a way into a loop of the state graph. What it has to satisfy (the fairness of the
//! spec and the property's negation) is a list of parts. `[]<>P` and `<>[]P` over states and steps are
//! asked of a loop's steps as they are. Any other part is followed along the way: a place in the search is
//! a state and the formulas that must hold from there on. The strongly connected parts of that graph are
//! then where the loops are. A behavior may always repeat a state, as in `[][Next]_v`.

use crate::check::{Lasso, STACK};
use crate::eval::{Registers, Worker};
use crate::lexer::small;
use crate::program::{Program, Root, Temporal};
use crate::recall::{self, Memory};
use crate::states::{Path, States};
use crate::value::{Fault, Out, Val, fault};
use std::collections::{HashMap, HashSet, VecDeque};
use std::rc::Rc;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU32, Ordering};

/// The steps found from some states: how many from each, and the states they lead to.
#[derive(Default)]
pub(crate) struct Steps {
    pub(crate) from: Vec<(u32, u32)>,
    pub(crate) to: Vec<u32>,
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
}

impl Looked {
    fn at(&self, n: u32) -> bool {
        self.until.is_none_or(|end| n < end)
    }

    fn set_level(&self, w: &mut Worker, n: u32) {
        w.level = Some(small(self.levels.partition_point(|&first| first <= n)));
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
struct Graph {
    at: Vec<usize>,
    to: Vec<u32>,
}

impl Graph {
    fn new(states: u32, found: &[Steps]) -> Self {
        let mut at = vec![0; states as usize + 1];
        for s in found {
            for &(n, count) in &s.from {
                at[n as usize + 1] = count as usize;
            }
        }
        for i in 1..at.len() {
            at[i] += at[i - 1];
        }
        let mut to = vec![0; at[states as usize]];
        for s in found {
            let mut taken = 0;
            for &(n, count) in &s.from {
                let (from, count) = (at[n as usize], count as usize);
                to[from..from + count].copy_from_slice(&s.to[taken..taken + count]);
                taken += count;
            }
        }
        Self { at, to }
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

    /// Whether the plain formula `f` holds for a step with these literals.
    fn holds(&self, f: u32, step: &[u64]) -> bool {
        match &self.all[f as usize] {
            Formula::Is(l, is) => (step[*l as usize / 64] >> (l % 64) & 1 == 1) == *is,
            Formula::And(all) => all.iter().all(|&f| self.holds(f, step)),
            Formula::Or(all) => all.iter().any(|&f| self.holds(f, step)),
            Formula::Always(_) | Formula::Eventually(_) => false,
        }
    }

    /// Whether `f` asks one of the literals that `some` has a bit for.
    fn asks(&self, f: u32, some: &[u64]) -> bool {
        match &self.all[f as usize] {
            Formula::Is(l, _) => some.get(*l as usize / 64).is_some_and(|bits| bits >> (l % 64) & 1 == 1),
            Formula::And(all) | Formula::Or(all) => all.iter().any(|&f| self.asks(f, some)),
            Formula::Always(f) | Formula::Eventually(f) => self.asks(*f, some),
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
    fn formulas(&self) -> impl Iterator<Item = u32> {
        let unless = self.unless.iter().flat_map(|&(never, or)| [Some(never), or]).flatten();
        self.along.iter().chain(&self.again).copied().chain(unless)
    }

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

/// What the literals say of each step. Few steps are told apart by them: each says one of a few rows.
struct Said {
    rows: Rows,
    /// The row's number, for each step of the graph.
    steps: Vec<u32>,
    /// For the step from each state to itself.
    stays: Vec<u32>,
    /// With a `VIEW`, the graph that the steps are of, in place of the one that the search found ([`Real`]).
    graph: Option<Graph>,
    /// [`Edges::apart`] of all threads.
    apart: Vec<u64>,
}

/// Rows of literals, numbered: a bit for each that holds.
#[derive(Default)]
struct Rows {
    all: Vec<Vec<u64>>,
    numbers: HashMap<Vec<u64>, u32>,
}

impl Rows {
    fn number(&mut self, row: &[u64]) -> u32 {
        // Steps one after the other often say the same.
        if let Some(&n) = self.numbers.get(row) {
            return n;
        }
        let n = small(self.all.len());
        self.all.push(row.to_vec());
        self.numbers.insert(row.to_vec(), n);
        n
    }
}

/// How many states a thread takes at a time.
const BATCH: u32 = 256;

/// Whether a step is one that a loop has to have.
type Goal<S> = Box<dyn Fn(&S, &Step) -> bool>;

/// What one thread was told: its rows, and for each state that it started at, those of the steps from there
/// on and of the states.
#[derive(Default)]
struct Told {
    rows: Rows,
    parts: Vec<(u32, Vec<u32>, Vec<u32>)>,
    /// With a `VIEW`, where the steps lead.
    real: Steps,
    /// With a `VIEW`, those of the state that is looked at.
    edges: Edges,
    /// The least of what couldn't be worked out.
    fault: Option<Box<Fault>>,
}

/// Notes in `apart` which literals two rows differ in.
fn note_apart(apart: &mut Vec<u64>, one: &[u64], other: &[u64]) {
    apart.resize(apart.len().max(one.len()), 0);
    apart.iter_mut().zip(one.iter().zip(other)).for_each(|(all, (a, b))| *all |= a ^ b);
}

impl Told {
    fn failed(&mut self, fault: Box<Fault>) {
        if self.fault.as_ref().is_none_or(|known| fault.rank() < known.rank()) {
            self.fault = Some(fault);
        }
    }
}

#[derive(Default)]
struct Edges {
    /// Steps from one state: where each leads and what the literals say of it.
    all: Vec<(u32, Vec<u64>)>,
    /// The literals, a bit for each, that say one thing of a state or a step and another of the one that the graph has in
    /// its place. It is of all states so far.
    apart: Vec<u64>,
}

/// The steps from the states as they are, where a `VIEW` makes one of several states: the graph has a step to
/// the first that was found of these, and the step itself may lead to another. Of the steps from a state to those with one
/// view TLC has all in its graph, or only the first if it has gone on from the state that they lead to before. It has the
/// state repeated too, after them.
struct Real<'a> {
    p: &'a Program,
    states: &'a States,
    literals: &'a [(Root, bool)],
    looked: &'a Looked,
    /// The states' numbers by their views.
    numbers: HashMap<Val, u32>,
    /// The initial states that have the view of one found before, each with that one's number, in the order of these.
    merged: Vec<(u32, Vec<Val>)>,
    /// Whether it matters what the literals say of those that aren't in the graph. If not they aren't asked, as in TLC.
    compared: bool,
}

impl Real<'_> {
    /// Notes the literals that don't say of `state` what they say of `kept`, the one in the graph for it.
    fn compare(&self, w: &mut Worker, memory: &mut Memory, state: &[Val], kept: &[Val], apart: &mut Vec<u64>) -> Out<()> {
        if state == kept || !self.compared {
            return Ok(());
        }
        let words = self.literals.len().div_ceil(64).max(1);
        let mut said = [vec![0; words], vec![0; words]];
        for (state, said) in [state, kept].into_iter().zip(&mut said) {
            for vals in [&mut w.state, &mut w.next] {
                vals.clear();
                vals.extend_from_slice(state);
            }
            memory.ask(self.p, w, &|i: usize| !self.literals[i].1, 0, said)?;
        }
        note_apart(apart, &said[0], &said[1]);
        Ok(())
    }

    /// The same for each initial state that the state `n`, which is `kept`, stands for.
    fn compare_initial(&self, w: &mut Worker, memory: &mut Memory, n: u32, kept: &[Val], apart: &mut Vec<u64>) -> Out<()> {
        let from = self.merged.partition_point(|m| m.0 < n);
        self.merged[from..].iter().take_while(|m| m.0 == n).try_for_each(|(_, state)| self.compare(w, memory, state, kept, apart))
    }

    /// Puts in `out` the steps from the state `n`, which is the worker's, that are in TLC's graph: where each leads and what
    /// the literals say of it, of which those of a state say `row`. The search found steps to the states `to`.
    fn ask(&self, w: &mut Worker, memory: &mut Memory, n: u32, row: &[u64], to: &[u32], out: &mut Edges) -> Out<()> {
        let (p, state) = (self.p, w.state.clone());
        let of_step = |i: usize| self.literals[i].1;
        let mut all = Vec::new();
        if let Some(next) = p.next {
            p.steps(w, next, &mut |w| {
                all.push(w.next.clone());
                Ok(false)
            })?;
        }
        let mut known: Vec<Option<Vec<u64>>> = vec![None; to.len()];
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
            set(w, &state, &next);
            if !all_hold(w, &p.action_constraints)? {
                continue;
            }
            set(w, &next, &next);
            let Some((_, view)) = &p.view else { continue };
            let view = p.value(w, *view)?;
            let Some(at) = self.numbers.get(&view).and_then(|n| to.binary_search(n).ok()) else {
                return fault("the `VIEW` of a state isn't always the same: temporal properties can't be checked with it");
            };
            let once = to[at] < n && known[at].is_some();
            if once && !self.compared {
                continue;
            }
            self.states.get(to[at], &mut first, &mut path);
            if self.looked.at(to[at]) {
                self.looked.set_level(w, to[at]);
                self.compare(w, memory, &next, &first, &mut out.apart)?;
                self.looked.set_level(w, n);
            }
            set(w, &state, &next);
            let mut said = row.to_vec();
            let changed = crate::vars::changed(&state, &next);
            // Only this is asked for the first time.
            w.quiet = false;
            memory.ask(p, w, &of_step, changed, &mut said)?;
            w.quiet = true;
            if !once {
                out.all.push((to[at], said.clone()));
            }
            match &known[at] {
                Some(first) => note_apart(&mut out.apart, first, &said),
                None => known[at] = Some(said),
            }
        }
        if known.contains(&None) {
            return fault("the `VIEW` of a state isn't always the same: temporal properties can't be checked with it");
        }
        Ok(())
    }
}

/// Asks every literal of every step. After one that fails the others are asked too: the fault that is reported
/// is then the same however the threads took turns.
fn ask(
    p: &Program,
    states: &States,
    mut merged: Vec<(u32, Vec<Val>)>,
    graph: &Graph,
    literals: &[(Root, bool)],
    (looked, compared): (&Looked, bool),
    workers: &mut [Worker],
) -> Out<Said> {
    merged.sort_by_key(|m| m.0);
    let words = literals.len().div_ceil(64).max(1);
    let taken = AtomicU32::new(0);
    let all: Mutex<Vec<Told>> = Mutex::new(Vec::new());
    let (of_state, of_step) = (|i: usize| !literals[i].1, |i: usize| literals[i].1);
    let any_step = literals.iter().any(|l| l.1);
    let real = states.by_view().map(|numbers| Real { p, states, literals, looked, numbers, merged, compared });
    let some = |w: &mut Worker, memory: &mut Memory, told: &mut Told, from: u32| {
        let (mut state, mut path, mut next, mut other) = (Vec::new(), Path::default(), Vec::new(), Path::default());
        let (mut steps, mut stays) = (Vec::new(), Vec::new());
        let (mut row, mut step) = (vec![0; words], vec![0; words]);
        for n in from..(from + BATCH).min(states.len()) {
            if states.hole(n) || !looked.at(n) {
                // No step leads there, or none from there. What is said of it only keeps the numbers in line.
                row.fill(0);
                stays.push(told.rows.number(&row));
                continue;
            }
            looked.set(w, n);
            states.get_near(n, &mut state, &mut path);
            w.state.clone_from(&state);
            w.next.clone_from(&state);
            row.fill(0);
            if let Err(e) = memory.ask(p, w, &of_state, 0, &mut row) {
                told.failed(e);
            }
            let mut to = &graph.to[graph.at[n as usize]..graph.at[n as usize + 1]];
            if let Some(real) = &real {
                w.quiet = true;
                if let Err(e) = real.compare_initial(w, memory, n, &state, &mut told.edges.apart) {
                    told.failed(e);
                }
                w.state.clone_from(&state);
                if let Err(e) = real.ask(w, memory, n, &row, to, &mut told.edges) {
                    told.failed(e);
                }
                w.quiet = false;
                told.real.from.push((n, small(told.edges.all.len()) + 1));
                for (to, row) in told.edges.all.drain(..) {
                    steps.push(told.rows.number(&row));
                    told.real.to.push(to);
                }
                told.real.to.push(n);
                to = &[];
            }
            for (i, &next_state) in to.iter().chain([&n]).enumerate() {
                step.copy_from_slice(&row);
                if any_step {
                    states.get_near(next_state, &mut next, &mut other);
                    w.state.clone_from(&state);
                    w.next.clone_from(&next);
                    let changed = crate::vars::changed(&state, &next);
                    if let Err(e) = memory.ask(p, w, &of_step, changed, &mut step) {
                        told.failed(e);
                    }
                }
                let said = told.rows.number(&step);
                if i == to.len() {
                    stays.push(said);
                }
                if i < to.len() || real.is_some() {
                    steps.push(said);
                }
            }
        }
        told.parts.push((from, steps, stays));
    };
    let work = |w: &mut Worker| {
        let mut memory = w.memory.take().unwrap_or_else(|| Box::new(Memory::new(p, w, None, states.places())));
        memory.set_literals(p, literals);
        let mut told = Told::default();
        loop {
            let from = taken.fetch_add(BATCH, Ordering::Relaxed);
            if from >= states.len() {
                break;
            }
            some(w, &mut memory, &mut told, from);
        }
        all.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push(told);
    };
    std::thread::scope(|s| {
        for w in workers.iter_mut() {
            if let Err(e) = std::thread::Builder::new().stack_size(STACK).spawn_scoped(s, || work(w)) {
                panic!("start a thread to check on: {e}");
            }
        }
    });
    let mut all = all.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
    if let Some(fault) = all.iter_mut().filter_map(|told| told.fault.take()).min_by(|a, b| a.rank().cmp(&b.rank())) {
        return Err(fault);
    }
    let graph = real.is_some().then(|| {
        let found: Vec<Steps> = all.iter_mut().map(|told| std::mem::take(&mut told.real)).collect();
        Graph::new(states.len(), &found)
    });
    Ok(together(all, graph))
}

/// What all threads were told, in the order of the states.
fn together(all: Vec<Told>, graph: Option<Graph>) -> Said {
    let mut said = Said { rows: Rows::default(), steps: Vec::new(), stays: Vec::new(), graph, apart: Vec::new() };
    let mut parts = Vec::new();
    for told in all {
        note_apart(&mut said.apart, &told.edges.apart, &vec![0; told.edges.apart.len()]);
        let numbers: Vec<u32> = told.rows.all.iter().map(|r| said.rows.number(r)).collect();
        parts.extend(told.parts.into_iter().map(|(from, mut steps, mut stays)| {
            steps.iter_mut().chain(&mut stays).for_each(|n| *n = numbers[*n as usize]);
            (from, steps, stays)
        }));
    }
    parts.sort_unstable_by_key(|p| p.0);
    for (_, steps, stays) in parts {
        said.steps.extend(steps);
        said.stays.extend(stays);
    }
    said
}

/// What the formulas that must hold become after a step: the ones that must hold next, and which of the
/// eventual ones were put off.
type After = Vec<(u32, u64)>;

/// A step between two places of the search.
#[derive(Clone, Copy)]
struct Step {
    to: u32,
    /// The row of its literals.
    said: u32,
    put_off: u64,
}

/// Which steps from a state to itself a behavior may take. Without a `VIEW` all say the same.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Still {
    /// Any.
    Any,
    /// As TLC has it if nothing is followed along the way: a loop that never leaves the state must be allowed to take the
    /// first of them, and may then take any.
    First,
    /// None, where they don't all say what the state repeated does.
    Same,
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
    /// The ways from a set, by the row of a step.
    after: Vec<Vec<Option<Rc<After>>>>,
    /// The plain formulas, each with whether it holds for each row.
    holds: Vec<Vec<bool>>,
    /// Each place: a state and a set.
    places: Vec<(u32, u32)>,
    /// The number of a place, by set and state.
    numbers: Vec<Vec<u32>>,
    /// Whether the steps from a place are taken in the order of what their states say. The numbers of the
    /// states, which are quicker, depend on which thread came first, so a counterexample is looked for so.
    in_order: bool,
    still: Still,
    /// Values as they are written, for that order.
    written: HashMap<Val, Rc<str>>,
}

const NONE: u32 = u32::MAX;

impl Search<'_> {
    fn set(&mut self, mut of: Vec<u32>) -> u32 {
        of.sort_unstable();
        of.dedup();
        if let Some(&n) = self.set_numbers.get(&of) {
            return n;
        }
        let n = small(self.sets.len());
        self.sets.push(of.clone());
        self.set_numbers.insert(of, n);
        self.numbers.push(vec![NONE; self.graph.at.len() - 1]);
        n
    }

    fn place(&mut self, state: u32, set: u32) -> u32 {
        let known = &mut self.numbers[set as usize][state as usize];
        if *known == NONE {
            *known = small(self.places.len());
            self.places.push((state, set));
        }
        *known
    }

    /// Whether the plain formula `f` holds for a step with this row.
    fn holds(&self, f: u32, row: u32) -> bool {
        self.holds[f as usize][row as usize]
    }

    /// Every way to satisfy the set's formulas with a step that has these literals.
    fn ways(&mut self, set: u32, row: u32) -> Out<Rc<After>> {
        if self.after.len() <= set as usize {
            self.after.resize(set as usize + 1, vec![None; self.said.rows.all.len()]);
        }
        if let Some(known) = &self.after[set as usize][row as usize] {
            return Ok(known.clone());
        }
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
        let done = Rc::new(done);
        self.after[set as usize][row as usize] = Some(done.clone());
        Ok(done)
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
        let stay = self.said.stays[state as usize];
        let apart = self.still == Still::Same && (from..to).any(|at| self.graph.to[at] == state && self.said.steps[at] != stay);
        let mut stays: Vec<u32> = Vec::new();
        for i in from..=to {
            let at = order.get(i - from).copied().unwrap_or(i);
            let (next, said) = if at == to { (state, self.said.stays[state as usize]) } else { (self.graph.to[at], self.said.steps[at]) };
            if next == state {
                if apart || stays.contains(&said) {
                    continue;
                }
                stays.push(said);
            }
            if never.iter().any(|&f| self.holds(f, said)) {
                continue;
            }
            if self.sets[set as usize].is_empty() {
                let to = self.place(next, set);
                out.push(Step { to, said, put_off: 0 });
                continue;
            }
            for &(set, put_off) in &*self.ways(set, said)? {
                let to = self.place(next, set);
                out.push(Step { to, said, put_off });
            }
        }
        Ok(())
    }

    /// Finds the strongly connected parts that can be reached from `roots` (Tarjan's algorithm) and gives
    /// each to `each` until it says to stop. With `within`, only places in there, which numbers them.
    fn parts(
        &mut self,
        roots: &[u32],
        never: &[u32],
        within: Option<&HashMap<u32, u32>>,
        each: &mut dyn FnMut(&mut Self, &[u32]) -> Out<bool>,
    ) -> Out<bool> {
        let mut index: Vec<u32> = Vec::new();
        let mut low: Vec<u32> = Vec::new();
        let mut on: Vec<bool> = Vec::new();
        let mut stack: Vec<u32> = Vec::new();
        let mut way: Vec<(u32, Vec<u32>)> = Vec::new();
        let mut count = 0;
        let mut found = Vec::new();
        let number = |place: u32| within.map_or(place, |w| w[&place]) as usize;
        for &root in roots {
            let mut enter = Some(root);
            loop {
                if let Some(place) = enter.take() {
                    let at = number(place);
                    let size = within.map_or(self.places.len(), HashMap::len);
                    if index.len() < size {
                        index.resize(size, NONE);
                        low.resize(size, NONE);
                        on.resize(size, false);
                    }
                    if index[at] == NONE {
                        (index[at], low[at], on[at]) = (count, count, true);
                        count += 1;
                        stack.push(place);
                        self.steps(place, never, &mut found)?;
                        let inside = |to: &u32| within.is_none_or(|w| w.contains_key(to));
                        let next: Vec<u32> = found.iter().map(|s| s.to).filter(|t| *t != place && inside(t)).collect();
                        way.push((place, next));
                    }
                }
                let Some((place, next)) = way.last_mut() else { break };
                let at = number(*place);
                if let Some(to) = next.pop() {
                    let to_at = number(to);
                    match index.get(to_at) {
                        Some(&i) if i != NONE => {
                            if on[to_at] {
                                low[at] = low[at].min(i);
                            }
                        }
                        _ => enter = Some(to),
                    }
                    continue;
                }
                let place = *place;
                way.pop();
                if let Some((before, _)) = way.last() {
                    let before = number(*before);
                    low[before] = low[before].min(low[at]);
                }
                if low[at] == index[at] {
                    let from = stack.iter().rposition(|&p| p == place).unwrap_or(0);
                    let part = stack.split_off(from);
                    for &p in &part {
                        on[number(p)] = false;
                    }
                    if each(self, &part)? {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    /// Every loop in `part` that satisfies all that is wanted: its places, and what its steps must not be.
    fn fair(&mut self, part: &[u32], never: &[u32]) -> Out<Vec<Loop>> {
        // A place on its own, as most are, needs no table.
        let mut inside: HashMap<u32, u32> = HashMap::new();
        if part.len() > 1 {
            inside.extend(part.iter().zip(0..).map(|(&p, i)| (p, i)));
        }
        let within = |p: &u32| if part.len() == 1 { *p == part[0] } else { inside.contains_key(p) };
        let wanted = self.wanted;
        let mut again = vec![false; wanted.again.len()];
        let mut unless = vec![(false, false); wanted.unless.len()];
        let mut put_off = u64::MAX;
        let mut steps = Vec::new();
        let mut any = false;
        for &p in part {
            self.steps(p, never, &mut steps)?;
            for s in steps.iter().filter(|s| within(&s.to)) {
                any = true;
                let row = s.said;
                put_off &= s.put_off;
                for (seen, &f) in again.iter_mut().zip(&wanted.again) {
                    *seen = *seen || self.holds(f, row);
                }
                for (seen, &(a, b)) in unless.iter_mut().zip(&wanted.unless) {
                    seen.0 = seen.0 || self.holds(a, row);
                    seen.1 = seen.1 || b.is_some_and(|b| self.holds(b, row));
                }
            }
        }
        if !any || put_off != 0 || again.contains(&false) {
            return Ok(Vec::new());
        }
        // Without the steps that must not be repeated, the part may fall apart: look in each piece.
        let mut without = never.to_vec();
        without.extend(unless.iter().zip(&wanted.unless).filter(|(seen, _)| seen.0 && !seen.1).map(|(_, w)| w.0));
        if without.len() == never.len() {
            if let ([place], Still::First) = (part, self.still)
                && !self.may_stay(*place, never)
            {
                return Ok(Vec::new());
            }
            return Ok(vec![(part.to_vec(), without)]);
        }
        if part.len() == 1 {
            inside.insert(part[0], 0);
        }
        let mut found = Vec::new();
        self.parts(part, &without, Some(&inside), &mut |s, piece| {
            found.extend(s.fair(piece, &without)?);
            Ok(false)
        })?;
        Ok(found)
    }

    /// Whether the first step from a place to its own state is one of which no formula in `never` holds.
    fn may_stay(&self, place: u32, never: &[u32]) -> bool {
        let state = self.places[place as usize].0;
        let (from, to) = (self.graph.at[state as usize], self.graph.at[state as usize + 1]);
        let first = (from..to).find(|&at| self.graph.to[at] == state).map_or(self.said.stays[state as usize], |at| self.said.steps[at]);
        !never.iter().any(|&f| self.holds(f, first))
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
        let none = Step { to: NONE, said: 0, put_off: 0 };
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
        let mut goals: Vec<Goal<Self>> = Vec::new();
        for &f in wanted.again.iter().chain(wanted.unless.iter().filter_map(|(_, b)| b.as_ref())) {
            goals.push(Box::new(move |s: &Self, step: &Step| s.holds(f, step.said)));
        }
        for bit in 0..self.eventual.len() {
            goals.push(Box::new(move |_: &Self, step: &Step| step.put_off >> bit & 1 == 0));
        }
        // The nearest step that a goal still asks for, again and again: a step on the way to one may be what
        // others ask for. One that no step of the loop meets is the second of an `unless` that wasn't needed.
        let mut met = vec![false; goals.len()];
        while met.contains(&false) {
            let from = way[way.len() - 1];
            let asked = |s: &Self, step: &Step| goals.iter().zip(&met).any(|(goal, met)| !met && goal(s, step));
            let Some((_, more)) = self.way_of_steps(&[from], never, Some(&inside), &asked)? else { break };
            for step in more {
                for (goal, met) in goals.iter().zip(&mut met) {
                    *met = *met || goal(self, &step);
                }
                way.push(step.to);
            }
        }
        let from = way[way.len() - 1];
        if from != first || way.len() == start + 1 {
            match self.way(&[from], never, Some(&inside), &|_, s| s.to == first)? {
                Some(more) => way.extend(&more[1..]),
                None => return missing(),
            }
        }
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

/// The places of a loop, and what its steps must not be.
type Loop = (Vec<u32>, Vec<u32>);

/// A property that doesn't hold, the states of a behavior that breaks it, and how that goes on.
pub(crate) type Broken = (String, Vec<u32>, Lasso);

/// How many initial states there are, and those that a `VIEW` makes one with one of these, each with its number.
pub(crate) type Initial = (u32, Vec<(u32, Vec<Val>)>);

/// What the behaviors satisfy that break each property, with its name: one of these for each way to break it.
fn wanted<'p>(p: &'p Program, w: &mut Worker) -> (Formulas, Vec<(&'p String, Wanted)>) {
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
    (f, each)
}

/// Whether the properties or the fairness read registers, or how much of the check is done.
pub(crate) fn reads_progress(p: &Program) -> bool {
    fn reads(p: &Program, t: &Temporal) -> bool {
        match t {
            Temporal::Holds(root, _) => recall::reads_progress(p, *root),
            Temporal::Not(t) | Temporal::Always(t) | Temporal::Eventually(t) => reads(p, t),
            Temporal::And(all) | Temporal::Or(all) => all.iter().any(|t| reads(p, t)),
        }
    }
    !p.temporal.is_empty() && p.fairness.iter().chain(p.temporal.iter().map(|t| &t.1)).any(|t| reads(p, t))
}

/// Refuses `TLCGet` in what a simulation asks of the states of a behavior: it says how far a search is.
pub(crate) fn asks_the_search(p: &Program) -> Out<()> {
    fn asks(p: &Program, t: &Temporal) -> bool {
        match t {
            Temporal::Holds(root, _) => recall::uses_get(p, *root),
            Temporal::Not(t) | Temporal::Always(t) | Temporal::Eventually(t) => asks(p, t),
            Temporal::And(all) | Temporal::Or(all) => all.iter().any(|t| asks(p, t)),
        }
    }
    if !p.temporal.is_empty() && p.fairness.iter().chain(p.temporal.iter().map(|t| &t.1)).any(|t| asks(p, t)) {
        return fault(
            "`TLCGet` in a temporal property or the fairness can't be checked in a simulation: a behavior is looked at once it has ended",
        );
    }
    Ok(())
}

/// Refuses `TLCGet` where it has no one answer: TLC asks what is followed along the way of a state once for each step that
/// leads there, with what `TLCGet` has at that step.
fn one_answer(p: &Program, w: &mut Worker) -> Out<()> {
    if p.view.is_some() && reads_progress(p) {
        return fault(
            "`TLCGet` of a register or of how much is checked, in a temporal property or the fairness and with a `VIEW`, can't be checked: the steps are worked out once more then",
        );
    }
    if p.view.is_some() && recall::steps_ask_how_much(p) {
        return fault(
            "`TLCGet` of how much is checked, in `Next`, a constraint or the `VIEW`, can't be checked with a `VIEW` and a temporal property: the steps are worked out once more then",
        );
    }
    let (f, each) = wanted(p, w);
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
    found: &[Steps],
    looked: &Looked,
    workers: &mut [Worker],
) -> Out<Option<Broken>> {
    let (initial, merged) = initial;
    let graph = Graph::new(states.len(), found);
    let (f, each) = wanted(p, &mut workers[0]);
    let compared = each.iter().any(|(_, wanted)| !wanted.along.is_empty());
    let said = ask(p, states, merged, &graph, &f.literals, (looked, compared), workers)?;
    let holds: Vec<Vec<bool>> =
        (0..small(f.all.len())).map(|n| said.rows.all.iter().map(|row| f.plain(n) && f.holds(n, row)).collect()).collect();
    let graph = said.graph.as_ref().unwrap_or(&graph);
    // With a view and formulas that are followed along the way, which of the states with one view TLC asks, and whether it has
    // a step to one with the same view or the state repeated, depends on what it found first. So a behavior that breaks the
    // property is looked for among all first, and then among those that TLC has in any case.
    let mut unclear = None;
    for (name, wanted) in &each {
        let ways: &[Still] = match (p.view.is_some(), wanted.along.is_empty()) {
            (false, _) => &[Still::Any],
            (true, true) => &[Still::First],
            (true, false) => &[Still::Any, Still::Same],
        };
        if !wanted.along.is_empty() && wanted.formulas().any(|n| f.asks(n, &said.apart)) {
            return fault(format!(
                "the `VIEW` makes one of states or steps that the property `{name}` or the fairness tells apart: with a property that isn't only of what holds again and again or from some point on, that can't be checked"
            ));
        }
        for &still in ways {
            let mut s = Search {
                p,
                states,
                graph,
                said: &said,
                looked,
                f: &f,
                wanted,
                sets: Vec::new(),
                set_numbers: HashMap::new(),
                eventual: Vec::new(),
                after: Vec::new(),
                holds: holds.clone(),
                places: Vec::new(),
                numbers: Vec::new(),
                in_order: false,
                still,
                written: HashMap::new(),
            };
            let set = s.set(wanted.along.clone());
            let roots: Vec<u32> = (0..initial).map(|n| s.place(n, set)).collect();
            // Every loop that breaks it, for the one that is nearest: the first found is the farthest.
            let mut found = Vec::new();
            s.parts(&roots, &[], None, &mut |s, part| {
                found.extend(s.fair(part, &[])?);
                Ok(false)
            })?;
            s.in_order = true;
            if found.is_empty() {
                break;
            }
            if still == Still::Any && ways.len() > 1 {
                unclear = Some(name);
                continue;
            }
            if let Some((part, never)) = s.nearest(&roots, found)? {
                let (states, lasso) = s.behavior(&roots, &part, &never)?;
                return Ok(Some(((*name).clone(), states, lasso)));
            }
        }
    }
    match unclear {
        Some(name) => fault(format!(
            "the property `{name}` is violated only where a step leads to a state with the same `VIEW`, or one is repeated there: that can't be checked"
        )),
        None => Ok(None),
    }
}
