//! `tlala check --simulate`: random behaviors of a spec whose states are too many to look at all. They are those of TLC
//! 1.7.4's `-simulate` with the same seed, depth and number of workers: the same numbers are drawn for the same choices.
//!
//! A behavior starts at one of the initial states. From each state the actions that TLC takes `Next` apart into
//! ([`Program::choices`]) are tried from a random one on, until one has steps. All states that these lead to are checked, and
//! one of them is the next. The temporal properties are asked of the states and steps of each behavior once it ends.

use crate::check::{self, Lasso, STACK, Wrong, broken};
use crate::coverage::Coverage;
use crate::eval::{Choice, Counts, Worker};
use crate::lexer::small;
use crate::live::{self, Looked, Steps};
use crate::program::{Program, Root};
use crate::states::{Lately, NONE, States};
use crate::value::{Fault, Out, Val, fault};
use std::collections::BTreeSet;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

pub(crate) struct Options {
    /// How many behaviors each worker looks at.
    pub(crate) behaviors: u64,
    /// The most states of a behavior.
    pub(crate) depth: u32,
    pub(crate) seed: i64,
    pub(crate) workers: usize,
    pub(crate) deadlock: bool,
    /// Whether to count how often each action is taken.
    pub(crate) coverage: bool,
}

/// The answer to a simulation.
pub(crate) struct Report {
    pub(crate) wrong: Option<Wrong>,
    pub(crate) fault: Option<Box<Fault>>,
    /// The states up to what is wrong, each with the action that led to it.
    pub(crate) trace: check::Trace,
    pub(crate) lasso: Option<Lasso>,
    /// The states that were checked, as often as they were.
    pub(crate) generated: u64,
    /// The behaviors that were looked at to their end.
    pub(crate) behaviors: u64,
    /// Whether `TLCSet("exit", TRUE)` stopped it.
    pub(crate) stopped: bool,
    pub(crate) coverage: Option<Coverage>,
}

/// Why a worker stops before it has looked at all of its behaviors.
enum End {
    Wrong(Wrong),
    /// A temporal property, with how the behavior goes on.
    Temporal(String, Lasso),
    Fault(Box<Fault>),
    Exit,
}

impl From<Box<Fault>> for End {
    fn from(fault: Box<Fault>) -> Self {
        Self::Fault(fault)
    }
}

/// An end with the states that lead to it.
type Ended = (End, Vec<Vec<Val>>);

/// `java.util.Random`, which TLC draws from.
struct Random(u64);

impl Random {
    const MASK: u64 = (1 << 48) - 1;

    fn new(seed: i64) -> Self {
        Self((seed.cast_unsigned() ^ 0x5_DEEC_E66D) & Self::MASK)
    }

    /// The next number of so many bits, up to 32.
    fn bits(&mut self, bits: u32) -> u32 {
        self.0 = self.0.wrapping_mul(0x5_DEEC_E66D).wrapping_add(0xB) & Self::MASK;
        u32::try_from(self.0 >> (48 - bits)).expect("at most 32 bits")
    }

    fn long(&mut self) -> i64 {
        let high = i64::from(self.bits(32).cast_signed()) << 32;
        high.wrapping_add(i64::from(self.bits(32).cast_signed()))
    }

    /// One of the numbers below `n`, or 0 if there is none: TLC's `floor(nextDouble() * n)`.
    #[expect(
        clippy::cast_precision_loss,
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "as in Java: 53 bits fit, and what is cut is the fraction"
    )]
    fn below(&mut self, n: usize) -> usize {
        let high = u64::from(self.bits(26)) << 27;
        let double = (high + u64::from(self.bits(27))) as f64 / (1_u64 << 53) as f64;
        (double * n as f64) as usize
    }
}

/// The table of primes that TLC draws from: all from 1277011 to 1295953.
fn primes() -> Vec<usize> {
    let is_prime = |n: usize| (3..).step_by(2).take_while(|d| d * d <= n).all(|d| !n.is_multiple_of(d));
    (1_277_011..=1_295_953).step_by(2).filter(|&n| is_prime(n)).collect()
}

/// What the workers share.
struct Simulation<'p> {
    p: &'p Program,
    options: &'p Options,
    initial: Vec<Vec<Val>>,
    /// `Next` and the actions that it is taken apart into, if the spec has one.
    next: Option<(Root, Vec<Choice>)>,
    coverage: Option<Coverage>,
    primes: Vec<usize>,
    generated: AtomicU64,
    behaviors: AtomicU64,
    /// The first worker that has an end: those after it need not go on.
    first: AtomicUsize,
}

pub(crate) fn simulate(p: &Program, options: &Options) -> Report {
    check::on_a_large_stack(|| run(p, options))
}

fn run(p: &Program, options: &Options) -> Report {
    let mut w = Worker::new(p);
    w.simulates = true;
    let counts = Counts { simulates: true, ..Counts::new(std::time::Instant::now()) };
    (w.registers.counts, w.registers.pauses) = (Some(counts), true);
    w.seed(options.seed);
    let mut s = Simulation {
        p,
        options,
        initial: Vec::new(),
        next: None,
        coverage: None,
        primes: primes(),
        generated: AtomicU64::new(0),
        behaviors: AtomicU64::new(0),
        first: AtomicUsize::new(usize::MAX),
    };
    let ended = match s.start(&mut w) {
        Err(ended) => Some(ended),
        Ok(()) => s.workers(&mut w),
    };
    let mut report = Report {
        wrong: None,
        fault: None,
        trace: Vec::new(),
        lasso: None,
        generated: s.generated.load(Ordering::Relaxed),
        behaviors: s.behaviors.load(Ordering::Relaxed),
        stopped: false,
        coverage: s.coverage.take(),
    };
    let Some((end, states)) = ended else { return report };
    match end {
        End::Wrong(wrong) => report.wrong = Some(wrong),
        End::Temporal(name, lasso) => (report.wrong, report.lasso) = (Some(Wrong::Temporal(name)), Some(lasso)),
        End::Fault(fault) => report.fault = Some(fault),
        End::Exit => {
            report.stopped = true;
            return report;
        }
    }
    w.registers.pauses = false;
    w.quiet = true;
    let depths: Vec<u32> = (1..=small(states.len())).collect();
    report.trace = check::explain(p, &mut w, &states, &depths);
    report
}

impl Simulation<'_> {
    /// Finds the initial states and checks each.
    fn start(&mut self, w: &mut Worker) -> Result<(), Ended> {
        let p = self.p;
        let no_states = |end: End| (end, Vec::new());
        live::can_fail(p, w).and_then(|()| live::asks_the_search(p)).map_err(|e| no_states(End::Fault(e)))?;
        if let Some(wrong) = check::assumed(p, w).map_err(|e| no_states(End::Fault(e)))? {
            return Err(no_states(End::Wrong(wrong)));
        }
        if p.no_behavior {
            let e: Out<()> = fault("the config names no behavior to simulate: that takes a `SPECIFICATION`, or an `INIT` and a `NEXT`");
            return e.map_err(|e| no_states(End::Fault(e)));
        }
        let mut all = Vec::new();
        let found = p.initial(w, p.init, &mut |w| {
            all.push(w.state.clone());
            Ok(false)
        });
        found.map_err(|e| no_states(End::Fault(e)))?;
        self.generated.fetch_add(all.len() as u64, Ordering::Relaxed);
        for state in &all {
            w.state.clone_from(state);
            let wrong = match broken(p, w, &p.invariants) {
                Ok(Some(name)) => Ok(Some(Wrong::Invariant(name.to_owned()))),
                Ok(None) => broken(p, w, &p.first).map(|name| name.map(|name| Wrong::First(name.to_owned()))),
                Err(e) => Err(e),
            };
            match wrong {
                Ok(None) => {}
                Ok(Some(wrong)) => return Err((End::Wrong(wrong), vec![state.clone()])),
                Err(e) => return Err((End::Fault(e), vec![state.clone()])),
            }
        }
        if w.registers.exit {
            return Err(no_states(End::Exit));
        }
        if all.is_empty() {
            let e: Out<()> = fault("there is no initial state, so there is no behavior to simulate");
            return e.map_err(|e| no_states(End::Fault(e)));
        }
        self.initial = all;
        self.next = p.next.map(|next| (next, p.choices(next)));
        if self.options.coverage {
            let mut coverage = Coverage::new(p, self.next.as_ref().map_or(&[], |n| &n.1));
            // Each is the start of a behavior or may be: none is looked for twice.
            let found = self.initial.len() as u64;
            coverage.initial = (found, found);
            self.coverage = Some(coverage);
        }
        Ok(())
    }

    /// Has each worker look at its behaviors, and gives the end to report.
    fn workers(&self, first: &mut Worker) -> Option<Ended> {
        let mut seeds = Random::new(self.options.seed);
        let mut workers: Vec<(Worker, Random)> = (0..self.options.workers.max(1))
            .map(|_| {
                let (mut w, seed) = (Worker::new(self.p), seeds.long());
                // What `Init` set, all have, as in TLC.
                w.registers.clone_from(&first.registers);
                w.simulates = true;
                w.seed(seed);
                (w, Random::new(seed))
            })
            .collect();
        let ends = Mutex::new(Vec::new());
        // What is in a file depends on the order in which they write: then each waits for the one before it.
        let in_turn = self.p.goes_outside();
        std::thread::scope(|s| {
            for (me, (w, random)) in workers.iter_mut().enumerate() {
                let ends = &ends;
                let work = move || {
                    if let Some(ended) = self.behaviors(w, random, me) {
                        self.first.fetch_min(me, Ordering::Relaxed);
                        ends.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push((me, ended));
                    }
                };
                match std::thread::Builder::new().stack_size(STACK).spawn_scoped(s, work) {
                    Err(e) => panic!("start a thread to simulate on: {e}"),
                    Ok(thread) if in_turn => thread.join().unwrap_or_else(|e| std::panic::resume_unwind(e)),
                    Ok(_) => {}
                }
            }
        });
        reported(ends.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner))
    }

    /// Looks at the behaviors of the worker `me`, up to the first with something wrong.
    fn behaviors(&self, w: &mut Worker, random: &mut Random, me: usize) -> Option<Ended> {
        for _ in 0..self.options.behaviors {
            let mut states = Vec::new();
            match self.behavior(w, random, me, &mut states) {
                Ok(true) => {}
                Ok(false) => return None,
                Err(end) => return Some((end, states)),
            }
            self.behaviors.fetch_add(1, Ordering::Relaxed);
        }
        None
    }

    /// Goes through one behavior and leaves its states in `states`; false if it isn't needed any more.
    fn behavior(&self, w: &mut Worker, random: &mut Random, me: usize, states: &mut Vec<Vec<Val>>) -> Result<bool, End> {
        let p = self.p;
        let mut state = self.initial[random.below(self.initial.len())].clone();
        w.level = 1;
        w.state.clone_from(&state);
        let mut in_model = broken(p, w, &p.constraints)?.is_none();
        for depth in 1..=self.options.depth {
            if self.first.load(Ordering::Relaxed) < me {
                return Ok(false);
            }
            states.push(state.clone());
            let Some((next, choices)) = self.next.as_ref().filter(|_| in_model) else { break };
            w.level = depth;
            let mut steps = self.steps(w, random, (*next, choices), &state)?;
            if steps.is_empty() {
                if self.options.deadlock {
                    return Err(End::Wrong(Wrong::Deadlock));
                }
                break;
            }
            for to in &steps {
                self.generated.fetch_add(1, Ordering::Relaxed);
                if let Err(end) = self.step(w, &state, to) {
                    states.push(to.clone());
                    return Err(end);
                }
            }
            if w.registers.exit {
                return Err(End::Exit);
            }
            let to = steps.swap_remove(random.below(steps.len()));
            w.state.clone_from(&to);
            in_model = broken(p, w, &p.constraints)?.is_none();
            if in_model {
                w.state.clone_from(&state);
                w.next.clone_from(&to);
                in_model = broken(p, w, &p.action_constraints)?.is_none();
            }
            state = to;
        }
        self.temporal(w, states)?;
        Ok(true)
    }

    /// The steps of one action, the first that has any from a random one on. TLC goes on by a random prime, which comes to
    /// all of them as it divides no number of actions there is.
    fn steps(&self, w: &mut Worker, random: &mut Random, (next, choices): (Root, &[Choice]), state: &[Val]) -> Out<Vec<Vec<Val>>> {
        let mut at = random.below(choices.len());
        let by = self.primes[random.below(self.primes.len())];
        let mut steps = Vec::new();
        for _ in choices {
            w.state.clear();
            w.state.extend_from_slice(state);
            self.p.steps_of_choice(w, next, &choices[at], &mut |w| {
                steps.push(w.next.clone());
                if let Some(coverage) = &self.coverage {
                    coverage.take((at, &w.inside_of));
                }
                Ok(false)
            })?;
            if !steps.is_empty() {
                break;
            }
            at = (at + by) % choices.len();
        }
        Ok(steps)
    }

    /// Checks a step and the state it leads to.
    fn step(&self, w: &mut Worker, from: &[Val], to: &[Val]) -> Result<(), End> {
        let p = self.p;
        w.state.clear();
        w.state.extend_from_slice(to);
        if let Some(name) = broken(p, w, &p.invariants)? {
            return Err(End::Wrong(Wrong::Invariant(name.to_owned())));
        }
        if !p.steps.is_empty() {
            w.state.clear();
            w.state.extend_from_slice(from);
            w.next.clear();
            w.next.extend_from_slice(to);
            if let Some(name) = broken(p, w, &p.steps)? {
                return Err(End::Wrong(Wrong::Step(name.to_owned())));
            }
        }
        Ok(())
    }

    /// Asks the temporal properties of what the behavior goes through: of each way to go round in its states for ever. If
    /// one doesn't hold, `behavior` is then a way that shows it.
    fn temporal(&self, w: &mut Worker, behavior: &mut Vec<Vec<Val>>) -> Result<(), End> {
        if self.p.temporal.is_empty() {
            return Ok(());
        }
        let order: Vec<u32> = (0..small(self.p.vars.len())).collect();
        let states = States::new(&order, false, 1);
        let mut lately = Lately::new();
        let mut steps = BTreeSet::new();
        let mut from = NONE;
        for state in &*behavior {
            let key = states.key(&mut lately, state);
            let (at, new) = states.add(&states.room(1), key, from, None, None);
            states.done(usize::from(!new));
            if from != NONE {
                steps.insert((from, at));
            }
            from = at;
        }
        let mut found = Steps::default();
        for n in 0..states.len() {
            let before = found.to.len();
            found.to.extend(steps.range((n, 0)..=(n, NONE)).map(|s| s.1));
            found.from.push((n, small(found.to.len() - before)));
        }
        let looked = Looked { is_behavior: true, ..Looked::default() };
        let broken = live::check(self.p, &states, (1, Vec::new()), vec![found], &looked, std::slice::from_mut(w))?;
        let Some((name, numbers, lasso)) = broken else { return Ok(()) };
        *behavior = numbers.into_iter().map(|n| states.state(n)).collect();
        Err(End::Temporal(name, lasso))
    }
}

/// Of the ends of the workers, each with its number, the one to report: the first worker's, whichever was quicker. That one was
/// told to stop hides nothing that another found.
fn reported(ends: Vec<(usize, Ended)>) -> Option<Ended> {
    ends.into_iter().min_by_key(|(me, (end, _))| (matches!(end, End::Exit), *me)).map(|e| e.1)
}

#[cfg(test)]
mod tests {
    use super::{End, Random, primes, reported};
    use crate::check::Wrong;

    #[test]
    fn an_exit_does_not_hide_what_a_later_worker_found() {
        let (exit, wrong) = (|me| (me, (End::Exit, Vec::new())), |me| (me, (End::Wrong(Wrong::Deadlock), vec![Vec::new(); me])));
        let found = |ends| reported(ends).map(|(end, states)| (matches!(end, End::Exit), states.len()));
        assert_eq!(found(vec![exit(0), wrong(3), wrong(2), exit(1)]), Some((false, 2)));
        assert_eq!(found(vec![exit(1), exit(0)]), Some((true, 0)));
        assert_eq!(found(Vec::new()), None);
    }

    /// What Java says: `new Random(1)` gives these.
    #[test]
    fn draws_what_java_draws() {
        let mut random = Random::new(1);
        assert_eq!([random.long(), random.long()], [-4_964_420_948_893_066_024, 7_564_655_870_752_979_346]);
        let mut random = Random::new(-5);
        assert_eq!([(); 6].map(|()| random.below(1000)), JAVA);
    }

    const JAVA: [usize; 6] = [269, 334, 380, 287, 345, 114];

    #[test]
    fn has_tlcs_table_of_primes() {
        let all = primes();
        assert_eq!((all.len(), all[..3].to_vec(), all.last()), (1341, vec![1_277_011, 1_277_021, 1_277_039], Some(&1_295_953)));
    }
}
