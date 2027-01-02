//! Checks a program: every state that can be reached, breadth first, so that a counterexample is as short
//! as there is. Each level of the search is split among threads, and is done before the next one starts.
//! A level in which something is wrong is done to its end too: what is reported is then the same however
//! the threads took turns ([`Search::sooner`]).

use crate::checkpoint::{Log, Place, Saved};
use crate::coverage::Coverage;
use crate::disk::{Failure, Folder};
use crate::dump::Dump;
use crate::eval::{Choice, Counts, Worker};
use crate::lexer::small;
use crate::live::{self, Looked, Steps};
use crate::program::{Act, ActId, Named, Program, Root};
use crate::progress::Progress;
use crate::recall::{self, Here, Kind, Memory, Next};
use crate::states::{Key, Lately, NONE, Path, States};
use crate::value::{Data, Fault, Out, UNSET, Val};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// What is wrong with a spec.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Wrong {
    Invariant(String),
    /// A property of each step, `[][A]_v`.
    Step(String),
    /// A property of the first state.
    First(String),
    Deadlock,
    /// A property of whole behaviors, such as `<>P`.
    Temporal(String),
    /// An assumption, by its place in the list of them.
    Assumption(usize),
    /// What the config's `POSTCONDITION` names.
    Postcondition(String),
}

/// How a behavior that breaks a temporal property goes on for ever after its last state.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Lasso {
    /// Back to the state at this place in the trace.
    Back(usize),
    /// It stays where it is.
    Stays,
}

/// A state as it is shown: its variables, or the fields of the config's `ALIAS`, with their values.
pub(crate) type Shown = Vec<(String, String)>;

/// The answer to a check.
pub(crate) struct Report {
    pub(crate) wrong: Option<Wrong>,
    /// What stopped the check, if it couldn't be finished.
    pub(crate) fault: Option<Box<Fault>>,
    /// The states up to what is wrong, each with the action that led to it.
    pub(crate) trace: Trace,
    /// How the trace goes on, for a temporal property.
    pub(crate) lasso: Option<Lasso>,
    pub(crate) generated: u64,
    pub(crate) distinct: u32,
    /// The levels of the search: the length of the longest shortest way to a state.
    pub(crate) depth: u32,
    /// If `TLCSet("exit", TRUE)` stopped the search: how many states were found whose steps weren't looked at.
    pub(crate) left: Option<u64>,
    /// With [`Options::goes_on`], what was wrong and didn't stop the search.
    pub(crate) passed_over: Vec<Wrong>,
    pub(crate) coverage: Option<Coverage>,
    /// The actions that no step was of, if all states were found and gone on from.
    pub(crate) never: Vec<String>,
    /// Whether all states were found and gone on from.
    pub(crate) is_whole: bool,
    /// The file that couldn't be written, which stopped the search.
    pub(crate) unwritten: Option<Failure>,
}

/// Where a check keeps its states besides memory.
pub(crate) struct Store {
    pub(crate) folder: Folder,
    /// How many bytes the states may take in memory, if that has an end.
    pub(crate) memory: Option<u64>,
    pub(crate) checkpoints: Option<Checkpoints>,
    /// What to go on from, with the steps that were found.
    pub(crate) saved: Option<(Saved, Vec<Steps>)>,
}

/// The checkpoints that a check makes.
pub(crate) struct Checkpoints {
    /// How long after one the next is made. 0 is at the end of each level.
    pub(crate) every: Duration,
    pub(crate) log: Log,
    /// The text of all that is checked: to go on, it must be the same.
    pub(crate) inputs: String,
    pub(crate) last: Instant,
    /// Stops the search as a file that can't be written does, once so many are made.
    #[cfg(test)]
    pub(crate) until: Option<u32>,
}

impl Checkpoints {
    /// Whether it is time for one, in a level or at its end.
    fn is_due(&self, at_end: bool) -> bool {
        (at_end || !self.every.is_zero()) && self.last.elapsed() >= self.every
    }
}

pub(crate) struct Options {
    pub(crate) workers: usize,
    pub(crate) deadlock: bool,
    /// Whether to count how often each action is taken.
    pub(crate) coverage: bool,
    /// Whether to go on after an invariant or an action property that doesn't hold.
    pub(crate) goes_on: bool,
    /// The files for the states and the steps.
    pub(crate) dump: Mutex<Dump>,
    /// How many numbers there are for states, and for the rows that they are made of: [`crate::states::NUMBERS`].
    pub(crate) numbers: u32,
    /// Where to note how far the check is, if that is shown.
    pub(crate) progress: Option<Progress>,
}

impl Options {
    /// Whether what is asked for is that of a search in TLC's order, on one thread: which action finds a state first, what a
    /// state's number is, and in which order things are wrong would else depend on how the threads take turns.
    pub(crate) fn is_in_order(&self) -> bool {
        self.coverage || self.goes_on || lock(&self.dump).is_wanted()
    }
}

/// What a check that goes on says of each thing that is wrong: that, and the behavior that shows it.
pub(crate) type Tell<'t> = dyn FnMut(&Wrong, &[(Option<String>, Shown)]) + Send + 't;

/// The states of a behavior, each with the action that led to it: none if the step couldn't be worked out once more.
pub(crate) type Trace = Vec<(Option<String>, Shown)>;

fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
}

/// The stack of a thread that evaluates: a spec's recursive operators take it.
pub(crate) const STACK: usize = 1 << 30;
/// A level with fewer states is done by one thread.
const ALONE: u32 = 256;
/// How many states a thread takes at a time.
const BATCH: u32 = 64;

/// How many steps are looked up at once, about.
const FULL: usize = 1 << 12;

/// Ranges of states for threads to take, and how many of them are taken.
type Work = (Vec<(u32, u32)>, AtomicUsize);

/// Steps from some states, to look up together.
#[derive(Default)]
struct Batch {
    /// The states, each with where its steps start.
    from: Vec<(u32, usize)>,
    steps: Vec<Step>,
    /// The keys of the states the steps lead to.
    keys: Vec<Key>,
    /// Their hashes.
    hashes: Vec<u64>,
    /// The values of those that something is asked of before they are looked up, one after the other.
    vals: Vec<Val>,
    /// Steps to new states, and the numbers of these.
    new: Vec<(u32, u32)>,
    /// The values of the states the steps are from, one after the other.
    parents: Vec<Val>,
    /// The rows that steps make anew, each with its place.
    rows: Vec<(u32, u32)>,
    /// The states that one of them leads to, each with the tags of the step.
    tagged: Vec<(u32, u64)>,
    /// The numbers for this thread's new states.
    block: crate::states::Block,
}

struct Step {
    /// The variables it changes.
    changed: u128,
    in_model: bool,
    /// Something is wrong with it, which is noted: its state isn't looked at.
    wrong: bool,
    view: Option<Val>,
    /// Which of the batch's values are its state's, or [`NONE`].
    vals: u32,
    /// Which of the batch's rows are new in its state.
    rows: (u32, u32),
    /// See [`Next::tags`]. A step that changes nothing has none.
    tags: u64,
}

impl Batch {
    fn clear(&mut self) {
        self.from.clear();
        self.steps.clear();
        self.keys.clear();
        self.vals.clear();
        self.parents.clear();
        self.rows.clear();
    }

    /// Adds a step from the worker's state, with the values of the next one if something in it `matters`.
    fn add(&mut self, w: &Worker, states: &States, next: &Next, matters: u128) {
        let mut vals = NONE;
        if next.changed & matters != 0 || matters == u128::MAX {
            let at = self.vals.len();
            vals = small(at / w.state.len());
            self.vals.extend_from_slice(&w.state);
            for &(place, row) in next.rows {
                states.put_row(place, row, &mut self.vals[at..]);
            }
        }
        self.keys.push(next.key);
        let from = small(self.rows.len());
        self.rows.extend_from_slice(next.rows);
        self.steps.push(Step {
            changed: next.changed,
            in_model: true,
            wrong: false,
            view: None,
            vals,
            rows: (from, small(self.rows.len())),
            tags: if next.rows.is_empty() { 0 } else { next.tags },
        });
    }
}

/// What is wrong and didn't stop the search, the last state before it, and the one that shows it.
type PassedOver = (Wrong, u32, Vec<Val>);

/// What the threads of a check share.
struct Search<'p> {
    p: &'p Program,
    next: Option<Root>,
    deadlock: bool,
    states: States,
    generated: AtomicU64,
    stop: AtomicBool,
    found: Mutex<Option<Found>>,
    /// The steps, if a temporal property needs them.
    steps: Option<Mutex<Vec<Steps>>>,
    /// For such a property, the initial states that have the `VIEW` of one found before, each with that one's number.
    merged: Mutex<Vec<(u32, Vec<Val>)>>,
    /// What is wrong and doesn't stop the search, if anything may be, each with the state before it and the one that shows it.
    passed_over: Option<Mutex<Vec<PassedOver>>>,
    /// The steps of each action, with the choices that `Next` is.
    coverage: Option<(Coverage, Vec<Choice>)>,
    dump: Option<&'p Mutex<Dump>>,
    store: Option<Store>,
    /// Has the threads stop between two batches, as one of them saw that the memory is full or a checkpoint is due.
    pausing: AtomicBool,
    /// The file that couldn't be written, which stopped the search.
    failed: Option<Failure>,
    progress: Option<&'p Progress>,
}

/// What a thread stopped for: what is wrong, the last state that was found before it, and the one after it.
struct Found {
    wrong: Result<Wrong, Box<Fault>>,
    from: u32,
    next: Option<Vec<Val>>,
}

/// Why a check stops: what is wrong, or that it can't go on.
type Stop = Result<Wrong, Box<Fault>>;

/// Checks a program. What the `store` has is left there if a file can't be written, and else removed.
pub(crate) fn check(p: &Program, options: &Options, store: Option<Store>, tell: &mut Tell) -> Report {
    on_a_large_stack(|| run(p, options, store, tell))
}

/// Does `run` on a thread that a spec's recursion has room on.
pub(crate) fn on_a_large_stack<T: Send>(run: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| {
        let thread = std::thread::Builder::new().stack_size(STACK).spawn_scoped(s, run);
        match thread.map(std::thread::ScopedJoinHandle::join) {
            Ok(Ok(done)) => done,
            Ok(Err(panic)) => std::panic::resume_unwind(panic),
            Err(e) => panic!("start a thread to check on: {e}"),
        }
    })
}

#[expect(clippy::too_many_lines, reason = "one part of the check after the other")]
fn run(p: &Program, options: &Options, mut store: Option<Store>, tell: &mut Tell) -> Report {
    let started = Instant::now();
    let worker = || {
        let mut w = Worker::new(p);
        (w.registers.counts, w.registers.pauses) = (Some(Counts::new(started)), true);
        w.taken = vec![false; p.acts.len()];
        w
    };
    // Each thread has registers of its own, and what they hold depends on the order in which all is worked out, as does what is
    // in a file.
    let mut in_order = (options.is_in_order() || recall::is_in_order(p)).then(worker);
    let threads = if in_order.is_some() { 1 } else { options.workers.max(1) };
    let mut workers: Vec<Worker> = (0..threads).map(|_| worker()).collect();
    let saved = store.as_mut().and_then(|s| s.saved.take());
    let order = match &saved {
        Some((saved, _)) => saved.order.clone(),
        None => Memory::new(p, &mut workers[0], p.next, &vec![0; p.vars.len()]).order(p.vars.len()),
    };
    let mut states = States::new(&order, p.view.is_some(), threads);
    states.most = options.numbers;
    let mut s = Search {
        p,
        next: p.next,
        deadlock: options.deadlock,
        states,
        generated: AtomicU64::new(0),
        stop: AtomicBool::new(false),
        found: Mutex::new(None),
        steps: (!p.temporal.is_empty()).then(|| Mutex::new(Vec::new())),
        merged: Mutex::default(),
        passed_over: options.goes_on.then(Mutex::default),
        coverage: options.coverage.then(|| {
            let choices = p.next.map_or_else(Vec::new, |next| p.choices(next));
            (Coverage::new(p, &choices), choices)
        }),
        dump: Some(&options.dump).filter(|d| lock(d).is_wanted()),
        store,
        pausing: AtomicBool::new(false),
        failed: None,
        progress: options.progress.as_ref(),
    };
    if let Some(dump) = s.dump {
        lock(dump).start();
    }
    // What a checkpoint has besides the states, and changes only here.
    let mut had = Saved { order, ..Saved::default() };
    let mut depth = 0;
    let mut looked = Looked::default();
    let goes_on = saved.is_some();
    s.failed = s.files(saved, &mut had, &mut looked).err();
    // With little memory the initial states aren't put aside before they are checked, unless they would be others the second time.
    let is_twice = in_order.is_none() && s.store.as_ref().is_some_and(|s| s.memory.is_some()) && !recall::varies(p, p.init.id);
    let mut aside = is_twice.then(worker);
    let first = &mut workers[0];
    if s.failed.is_some() {
    } else if let Err(stop) = live::can_fail(p, first)
        .map_err(Err)
        .and_then(|()| s.assumptions(first))
        .and_then(|()| if p.no_behavior || goes_on { Ok(()) } else { s.initial(first, in_order.as_mut(), aside.as_mut()) })
    {
        s.stopped(stop, NONE, Some(first.state.clone()));
        s.count_initial();
    } else {
        if !goes_on {
            had.initial = (s.states.len(), s.generated.load(Ordering::Relaxed));
        }
        s.count_initial();
        if s.failed.is_none() {
            if let Some(progress) = s.progress {
                progress.steps(s.generated.load(Ordering::Relaxed), (s.states.count(), s.states.len()), &had.place);
            }
            depth = match &mut in_order {
                Some(other) => s.levels_in_order(&mut workers[0], other, &mut looked),
                None => s.levels(&mut workers, &mut looked, &mut had),
            };
        }
    }
    if let Some(progress) = s.progress {
        progress.ending();
    }
    let (initial, first_generated) = had.initial;
    let w = &mut workers[0];
    w.registers.pauses = false;
    if in_order.is_none() {
        // The threads didn't count for each other.
        count(w, |c| (c.initial, c.generated) = (first_generated, s.generated.load(Ordering::Relaxed)));
        count(w, |c| (c.distinct, c.diameter) = (s.states.count().into(), depth.max(1).into()));
        count(w, |c| c.queue = 0);
    }
    let left = w.registers.counts.filter(|_| w.registers.exit).map(|c| c.queue);
    let found = s.found.get_mut().unwrap_or_else(std::sync::PoisonError::into_inner).take();
    let mut report = Report {
        wrong: None,
        fault: None,
        trace: Vec::new(),
        lasso: None,
        generated: s.generated.load(Ordering::Relaxed),
        distinct: s.states.count(),
        depth,
        left,
        passed_over: Vec::new(),
        coverage: s.coverage.take().map(|c| c.0),
        never: Vec::new(),
        is_whole: found.is_none() && left.is_none(),
        unwritten: s.failed.take().or_else(|| s.dump.and_then(|dump| lock(dump).end(s.states.len()).err())),
    };
    if report.is_whole {
        note_taken(&mut had.taken, &workers);
        report.never = crate::coverage::never_taken(p, &had.taken);
    }
    if report.unwritten.is_some() {
        // Without a checkpoint nothing goes on from the files, and the disk may be full.
        if let Some(store) = s.store.as_ref().filter(|s| !s.folder.has_checkpoint()) {
            let _ = store.folder.clear();
        }
        return report;
    }
    for (wrong, from, next) in
        s.passed_over.take().map(|all| all.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner)).into_iter().flatten()
    {
        // What is asked after the search reads the registers as that left them.
        let registers = workers[0].registers.clone();
        tell(&wrong, &s.behavior(&mut workers[0], from, Some(next)));
        workers[0].registers = registers;
        report.passed_over.push(wrong);
    }
    if let Some(found) = found {
        if !matches!(found.wrong, Ok(Wrong::Assumption(_))) {
            report.trace = s.behavior(&mut workers[0], found.from, found.next);
        }
        match found.wrong {
            Ok(wrong) => report.wrong = Some(wrong),
            Err(fault) => report.fault = Some(fault),
        }
    } else if let Some(steps) = s.steps.take() {
        let steps = steps.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
        let merged = std::mem::take(s.merged.get_mut().unwrap_or_else(std::sync::PoisonError::into_inner));
        // They are set to what they were at each state, and with a `VIEW` the steps, which may set them, are worked out again.
        let registers = workers[0].registers.clone();
        if let Some(progress) = s.progress {
            progress.properties();
        }
        let live = live::check(p, &s.states, (initial, merged), steps, &looked, &mut workers);
        workers[0].registers = registers;
        if let Some(progress) = s.progress {
            progress.ending();
        }
        match live {
            Ok(None) => {}
            Ok(Some((name, states, lasso))) => {
                report.wrong = Some(Wrong::Temporal(name));
                report.lasso = Some(lasso);
                let depths: Vec<u32> = states.iter().map(|&n| small(s.states.trace(n).len())).collect();
                let states: Vec<Vec<Val>> = states.into_iter().map(|n| s.states.state(n)).collect();
                report.trace = explain(p, &mut workers[0], &states, &depths);
            }
            Err(fault) => report.fault = Some(fault),
        }
    }
    if report.wrong.is_none() && report.fault.is_none() && !p.postconditions.is_empty() {
        match s.postconditions(&mut workers[0]) {
            Ok(wrong) => report.wrong = wrong,
            Err(fault) => report.fault = Some(fault),
        }
    }
    if let Some(store) = &s.store
        && let Err((path, e)) = store.folder.clear()
    {
        // The answer is no other for it.
        eprintln!("{}: warning: it can't be removed: {e}", path.display());
    }
    report
}

/// Adds the actions that the workers took to `taken`, which stays sorted.
fn note_taken(taken: &mut Vec<ActId>, workers: &[Worker]) {
    for w in workers {
        taken.extend(w.taken.iter().enumerate().filter(|t| *t.1).map(|t| small(t.0)));
    }
    taken.sort_unstable();
    taken.dedup();
}

/// Notes how much of the check is done, for `TLCGet`.
fn count(w: &mut Worker, note: impl FnOnce(&mut Counts)) {
    if let Some(counts) = &mut w.registers.counts {
        note(counts);
    }
}

fn put(place: &mut Vec<Val>, state: &[Val]) {
    place.clear();
    place.extend_from_slice(state);
}

/// The first assumption that doesn't hold.
pub(crate) fn assumptions(p: &Program) -> Out<Option<Wrong>> {
    on_a_large_stack(|| assumed(p, &mut Worker::new(p)))
}

pub(crate) fn assumed(p: &Program, w: &mut Worker) -> Out<Option<Wrong>> {
    for &c in &p.constants {
        // A set that can't be listed is a value too.
        if let Err(e) = p.value(w, c)
            && e.held.is_none()
        {
            return Err(e);
        }
    }
    for &e in &p.early {
        // As in TLC, one that fails is worked out where it is used.
        let _ = p.value(w, e);
    }
    for (i, &a) in p.assumes.iter().enumerate() {
        if !p.holds(w, a)? {
            return Ok(Some(Wrong::Assumption(i)));
        }
    }
    Ok(None)
}

impl Search<'_> {
    fn count_initial(&mut self) {
        if let Some((coverage, _)) = &mut self.coverage {
            coverage.initial = (self.generated.load(Ordering::Relaxed), self.states.len().into());
        }
    }

    /// The behavior up to the state `from`, and `next` after it.
    fn behavior(&self, w: &mut Worker, from: u32, next: Option<Vec<Val>>) -> Trace {
        let numbers = if from == NONE { Vec::new() } else { self.states.trace(from) };
        let mut states: Vec<Vec<Val>> = numbers.into_iter().map(|n| self.states.state(n)).collect();
        states.extend(next.filter(|s| !s.contains(&UNSET)));
        let states = self.real(w, states);
        let depths: Vec<u32> = (1..=small(states.len())).collect();
        explain(self.p, w, &states, &depths)
    }

    /// Stops the search for what is wrong with the state `next`, or notes it if the search is to go on.
    fn wrong(&self, wrong: Wrong, from: u32, next: &[Val]) -> Result<(), Stop> {
        let Some(all) = &self.passed_over else { return Err(Ok(wrong)) };
        lock(all).push((wrong, from, next.to_vec()));
        Ok(())
    }

    /// Writes the new state `n` to the files that are asked for.
    fn dump_state(&self, n: u32, state: &[Val], is_initial: bool) {
        if let Some(dump) = self.dump {
            let vals = &self.p.values;
            let mut shown = String::new();
            for (name, &v) in self.p.vars.iter().zip(state) {
                shown += &format!("/\\ {name} = {}\n", vals.show(v));
            }
            lock(dump).state(n, &shown, is_initial);
        }
    }

    /// Whether a file can't be written, so that going on is of no use.
    fn cannot_write(&self) -> bool {
        self.dump.is_some_and(|d| lock(d).has_failed())
    }

    /// Whether there are numbers left for new states. If not the search stops, which is no answer.
    fn has_numbers(&self) -> bool {
        if !self.states.is_out() {
            return true;
        }
        let most = grouped(self.states.most.into());
        let why = format!("there are too many states: tlala has {most} numbers for them, and as many for the rows that they are made of");
        self.stopped(Err(Fault::new(why)), NONE, None);
        false
    }

    fn assumptions(&self, w: &mut Worker) -> Result<(), Stop> {
        assumed(self.p, w).map_err(Err)?.map_or(Ok(()), |wrong| Err(Ok(wrong)))
    }

    /// The first postcondition that doesn't hold. `TLCGet` has what TLC says of a check that is done, and the registers are
    /// those of the first thread, as in TLC.
    fn postconditions(&self, w: &mut Worker) -> Out<Option<Wrong>> {
        w.registers.pauses = true;
        w.level = 0;
        w.state.clear();
        w.state.resize(self.p.vars.len(), UNSET);
        w.next.clone_from(&w.state);
        Ok(self.broken(w, &self.p.postconditions)?.map(|name| Wrong::Postcondition(name.to_owned())))
    }

    /// Notes why the check stops after this level, unless what another thread found goes before it.
    fn stopped(&self, wrong: Stop, from: u32, next: Option<Vec<Val>>) {
        let mut found = self.found.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        let sooner = |known: &Found| self.sooner(&wrong, next.is_some()) < self.sooner(&known.wrong, known.next.is_some());
        if found.as_ref().is_none_or(sooner) {
            *found = Some(Found { wrong, from, next });
        }
        self.stop.store(true, Ordering::Relaxed);
    }

    /// Of all that is wrong in one level, the least of these is reported: a deadlock, which is a state
    /// sooner than the others, then the invariants and the properties of steps in the config's order,
    /// then what couldn't be worked out: first where no step could be made, which is a state sooner, then by
    /// [`Fault::rank`]. Which thread found what first says nothing.
    fn sooner<'w>(&self, wrong: &'w Stop, next: bool) -> (u8, usize, Option<(u32, u32)>, &'w str) {
        let place = |all: &[Named], name: &str| all.iter().position(|n| n.0 == name).unwrap_or(usize::MAX);
        let (kind, place) = match wrong {
            Ok(Wrong::Assumption(i)) => (0, *i),
            Ok(Wrong::First(name)) => (1, place(&self.p.first, name)),
            Ok(Wrong::Deadlock) => (2, 0),
            Ok(Wrong::Invariant(name)) => (3, place(&self.p.invariants, name)),
            Ok(Wrong::Step(name)) => (4, place(&self.p.steps, name)),
            // These come after the search.
            Ok(Wrong::Temporal(_) | Wrong::Postcondition(_)) => (5, 0),
            Err(fault) => {
                let (at, msg) = fault.rank();
                return (6, usize::from(next), at, msg);
            }
        };
        (kind, place, None, "")
    }

    fn broken<'n>(&self, w: &mut Worker, all: &'n [Named]) -> Out<Option<&'n str>> {
        broken(self.p, w, all)
    }

    /// The key of a state, and its view.
    fn key(&self, w: &mut Worker, lately: &mut Lately, state: &[Val]) -> Out<(Key, Option<Val>)> {
        if let Some((_, view)) = &self.p.view {
            // With a symmetry, that of the least of the states that are the same. The state that is kept is the one that was
            // found, as in TLC: which of those with one view comes next follows from it.
            let least = if self.p.symmetry.is_empty() { None } else { Some(self.p.stands_for(w, state)?) };
            w.state.clear();
            w.state.extend(least.as_deref().unwrap_or(state));
            let view = self.p.value(w, *view)?;
            return Ok((self.states.key(lately, state), Some(view)));
        }
        if !self.p.symmetry.is_empty() {
            return Ok((self.states.key(lately, &self.p.stands_for(w, state)?), None));
        }
        Ok((self.states.key(lately, state), None))
    }

    /// Adds one state: its number, and whether it is new.
    fn add_one(&self, w: &mut Worker, state: &[Val], from: u32) -> Out<(u32, bool)> {
        let mut lately = w.lately.take().unwrap_or_else(|| Box::new(Lately::new()));
        let key = self.key(w, &mut lately, state);
        w.lately = Some(lately);
        let (key, view) = key?;
        let (at, new) = self.states.add(&self.states.room(1), key, from, view, None);
        self.states.done(usize::from(!new));
        Ok((at, new))
    }

    /// Finds the initial states and checks them. In TLC's order the worker `in_order` checks each before the next is made. Else
    /// all are made first, so that an error in `Init` goes before what is wrong with a state. They are put aside for that, or
    /// made once more for the worker `aside`, if there is one, so that they needn't all be in memory.
    fn initial(&mut self, w: &mut Worker, in_order: Option<&mut Worker>, aside: Option<&mut Worker>) -> Result<(), Stop> {
        let p = self.p;
        let is_in_order = in_order.is_some();
        let other = in_order.or(aside);
        if !is_in_order {
            let (mut all, mut made) = (Vec::new(), 0);
            let mut found = |w: &mut Worker| {
                made += 1;
                if other.is_none() {
                    all.push(w.state.clone());
                }
                Ok(false)
            };
            p.initial(w, p.init, &mut found).map_err(Err)?;
            self.generated.fetch_add(made, Ordering::Relaxed);
            for state in &all {
                self.first(w, state)?;
                if self.states.is_full() {
                    self.failed = self.states.spill().err();
                }
                if self.failed.is_some() || !self.has_numbers() {
                    break;
                }
            }
        }
        let Some(other) = other else { return Ok(()) };
        let mut wrong = None;
        let mut found = |w: &mut Worker| {
            if is_in_order {
                self.generated.fetch_add(1, Ordering::Relaxed);
            }
            count(w, |c| (c.generated, c.initial) = (c.generated + 1, c.initial + 1));
            std::mem::swap(&mut w.registers, &mut other.registers);
            let checked = self.first(other, &w.state);
            std::mem::swap(&mut w.registers, &mut other.registers);
            wrong = checked.err().map(|stop| (stop, w.state.clone()));
            if self.states.is_full() {
                self.failed = self.states.spill().err();
            }
            Ok(wrong.is_some() || self.failed.is_some() || !self.has_numbers())
        };
        // What `Init` prints was printed the first time.
        w.quiet = !is_in_order;
        let done = p.initial(w, p.init, &mut found);
        w.quiet = false;
        done.map_err(Err)?;
        let Some((stop, state)) = wrong else { return Ok(()) };
        w.state = state;
        Err(stop)
    }

    /// Adds an initial state and checks it.
    fn first(&self, w: &mut Worker, state: &[Val]) -> Result<(), Stop> {
        put(&mut w.state, state);
        let in_model = self.broken(w, &self.p.constraints).map_err(Err)?.is_none();
        if in_model {
            let (at, new) = self.add_one(w, state, NONE).map_err(Err)?;
            if !new {
                if self.steps.is_some() && self.p.view.is_some() {
                    self.merged.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push((at, state.to_vec()));
                }
                return Ok(());
            }
            count(w, |c| (c.distinct, c.queue) = (c.distinct + 1, c.queue + 1));
            self.dump_state(at, state, true);
        }
        put(&mut w.state, state);
        // As in TLC, all that don't hold in an initial state are told if the search goes on, and in a later one the first.
        for invariant in self.p.invariants.chunks(1) {
            if let Some(name) = self.broken(w, invariant).map_err(Err)? {
                self.wrong(Wrong::Invariant(name.to_owned()), NONE, state)?;
            }
        }
        if let Some(name) = self.broken(w, &self.p.first).map_err(Err)? {
            return Err(Ok(Wrong::First(name.to_owned())));
        }
        Ok(())
    }

    /// Opens the files of the states, and has all as it was in the checkpoint to go on from.
    fn files(&mut self, saved: Option<(Saved, Vec<Steps>)>, had: &mut Saved, looked: &mut Looked) -> Result<(), Failure> {
        let Some(store) = &self.store else { return Ok(()) };
        let folder = &store.folder.path;
        let Some((saved, steps)) = saved else { return self.states.keep_in(folder, store.memory) };
        self.states.recover(folder, store.memory, saved.sizes)?;
        *self.generated.get_mut() = saved.generated;
        looked.levels.clone_from(&saved.levels);
        self.merged = Mutex::new(saved.merged.clone());
        self.steps = self.steps.take().map(|_| Mutex::new(steps));
        *had = saved;
        Ok(())
    }

    /// Whether the threads should stop between two batches, for [`Search::pause`].
    fn is_time(&self) -> bool {
        // With or without files: numbers given out past the limit would wrap.
        if self.states.is_out() {
            return true;
        }
        let Some(store) = &self.store else { return false };
        // Once something is wrong there is no checkpoint to stop for.
        let saves = || !self.stop.load(Ordering::Relaxed) && store.checkpoints.as_ref().is_some_and(|c| c.is_due(false));
        self.states.is_full() || saves()
    }

    /// Frees memory if it is full, and makes a checkpoint if one is due, while no thread is at work.
    fn pause(&mut self, workers: &[Worker], looked: &Looked, had: &mut Saved) -> Result<(), Failure> {
        *self.pausing.get_mut() = false;
        if self.states.is_full() {
            self.states.spill()?;
        }
        let Some(Store { folder, checkpoints: Some(to), .. }) = &mut self.store else { return Ok(()) };
        // What is wrong is told at the end of the level, and a search that goes on from here wouldn't know of it.
        if *self.stop.get_mut() || !to.is_due(had.place.left.iter().all(Vec::is_empty)) {
            return Ok(());
        }
        had.sizes = self.states.sizes();
        had.generated = *self.generated.get_mut();
        had.levels.clone_from(&looked.levels);
        had.merged.clone_from(&lock(&self.merged));
        note_taken(&mut had.taken, workers);
        let steps = self.steps.as_mut().map(|s| s.get_mut().unwrap_or_else(std::sync::PoisonError::into_inner));
        let steps = steps.map_or(&[][..], |s| s);
        to.log.save(&folder.path, &to.inputs, had, (&self.p.values, &mut self.states, steps))?;
        to.last = Instant::now();
        #[cfg(test)]
        if let Some(until) = &mut to.until {
            *until -= 1;
            if *until == 0 {
                return Err((folder.path.clone(), std::io::ErrorKind::Interrupted.into()));
            }
        }
        Ok(())
    }

    /// The same as [`Search::levels`] in the order of TLC with one worker, for a spec that sets registers or changes files: each step is
    /// checked, by the other worker, before the next is made, everything is worked out once, and the first that is wrong is
    /// the last. `TLCSet("exit", TRUE)` stops it before the next state.
    fn levels_in_order(&mut self, w: &mut Worker, other: &mut Worker, looked: &mut Looked) -> u32 {
        let (mut from, mut depth) = (0, 0);
        let mut steps = Steps::default();
        let keeps = live::reads_progress(self.p);
        'search: while from < self.states.len() {
            let to = self.states.len();
            depth += 1;
            looked.levels.push(from);
            if let Some(dump) = self.dump {
                lock(dump).level(to);
            }
            (w.level, other.level) = (depth, depth);
            for n in from..to {
                if w.registers.exit {
                    looked.until = Some(n);
                    break 'search;
                }
                count(w, |c| c.queue -= 1);
                self.expand_in_order(w, other, n, &mut steps);
                if let Some(progress) = self.progress {
                    progress.set(self.generated.load(Ordering::Relaxed), self.states.count(), self.states.len() - n - 1);
                }
                if self.stop.load(Ordering::Relaxed) || self.cannot_write() || !self.has_numbers() {
                    break 'search;
                }
                if keeps {
                    looked.registers.push(w.registers.clone());
                }
                if self.states.is_full()
                    && let Err(e) = self.states.spill()
                {
                    self.failed = Some(e);
                    break 'search;
                }
            }
            self.states.pack();
            from = to;
        }
        // The states that are left may be deeper than those that were looked at.
        if let Some(counts) = w.registers.counts.filter(|_| looked.until.is_some()) {
            depth = u32::try_from(counts.diameter).unwrap_or(depth);
        }
        if let Some(all) = &self.steps {
            all.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push(steps);
        }
        depth
    }

    fn expand_in_order(&self, w: &mut Worker, other: &mut Worker, n: u32, steps: &mut Steps) {
        let state = self.states.state(n);
        let mut to = Vec::new();
        if let Some(next) = self.next {
            let mut any = false;
            put(&mut w.state, &state);
            let mut found = |choice: usize, w: &mut Worker| {
                any = true;
                w.took();
                self.generated.fetch_add(1, Ordering::Relaxed);
                count(w, |c| c.generated += 1);
                std::mem::swap(&mut w.registers, &mut other.registers);
                let checked = self.step(other, (n, &state), &w.next, (choice, w.named, &w.inside_of), &mut to);
                std::mem::swap(&mut w.registers, &mut other.registers);
                let Err(stop) = checked else { return Ok(false) };
                self.stopped(stop, n, Some(w.next.clone()));
                Ok(true)
            };
            let done = if let Some((_, choices)) = &self.coverage {
                // One after the other they are all steps, in the same order.
                choices.iter().enumerate().try_for_each(|(i, choice)| {
                    if self.stop.load(Ordering::Relaxed) {
                        return Ok(());
                    }
                    put(&mut w.state, &state);
                    self.p.steps_of_choice(w, next, choice, &mut |w| found(i, w))
                })
            } else {
                self.p.steps(w, next, &mut |w| found(0, w))
            };
            if let Err(e) = done {
                self.stopped(Err(e), n, None);
            } else if !any && self.deadlock {
                self.stopped(Ok(Wrong::Deadlock), n, None);
            }
        }
        to.sort_unstable();
        to.dedup();
        steps.from.push((n, small(to.len())));
        steps.to.append(&mut to);
    }

    /// Adds the state that a step leads to, and checks it and the step, in TLC's order. The step is given with the choice of
    /// `Next` that it is of, its name, and what it goes through.
    fn step(
        &self,
        w: &mut Worker,
        (n, state): (u32, &[Val]),
        next: &[Val],
        by: (usize, ActId, &[ActId]),
        to: &mut Vec<u32>,
    ) -> Result<(), Stop> {
        let p = self.p;
        if let Some((coverage, _)) = &self.coverage {
            coverage.take((by.0, by.2));
        }
        put(&mut w.state, next);
        let mut in_model = self.broken(w, &p.constraints).map_err(Err)?.is_none();
        put(&mut w.state, state);
        put(&mut w.next, next);
        in_model = in_model && self.broken(w, &p.action_constraints).map_err(Err)?.is_none();
        let mut new = true;
        if in_model {
            let at;
            (at, new) = self.add_one(w, next, n).map_err(Err)?;
            to.push(at);
            if new {
                let level = u64::from(w.level) + 1;
                count(w, |c| (c.distinct, c.diameter) = (c.distinct + 1, c.diameter.max(level)));
                if let Some((coverage, _)) = &self.coverage {
                    coverage.find((by.0, by.2));
                }
                self.dump_state(at, next, false);
            }
            if let Some(dump) = self.dump {
                lock(dump).step(n, at, named(p, by.1).unwrap_or("Next"));
            }
        }
        if new {
            put(&mut w.state, next);
            if let Some(name) = self.broken(w, &p.invariants).map_err(Err)? {
                self.wrong(Wrong::Invariant(name.to_owned()), n, next)?;
            }
        }
        put(&mut w.state, state);
        put(&mut w.next, next);
        if let Some(name) = self.broken(w, &p.steps).map_err(Err)? {
            self.wrong(Wrong::Step(name.to_owned()), n, next)?;
        }
        if in_model && new {
            count(w, |c| c.queue += 1);
        }
        Ok(())
    }

    /// Goes through the levels, from the place that a checkpoint `had` if there was one; how many there were.
    fn levels(&mut self, workers: &mut [Worker], looked: &mut Looked, had: &mut Saved) -> u32 {
        // The states of the level, as the thread that found them has them: a thread goes on from its own
        // first, which are like those it has just worked on. There may be another number of threads now.
        for lists in [&mut had.place.left, &mut had.place.found] {
            let mut each = vec![Vec::new(); workers.len()];
            for (i, mut list) in std::mem::take(lists).into_iter().enumerate() {
                each[i % workers.len()].append(&mut list);
            }
            *lists = each;
        }
        loop {
            if had.place.left.iter().all(Vec::is_empty) {
                let from = had.place.end;
                let to = self.states.len();
                if from == to || self.stop.load(Ordering::Relaxed) {
                    return had.place.depth;
                }
                had.place.depth += 1;
                had.place.end = to;
                looked.levels.push(from);
                std::mem::swap(&mut had.place.left, &mut had.place.found);
                if had.place.left.iter().all(Vec::is_empty) {
                    // They were numbered one by one.
                    had.place.left[0] = (from..to).step_by(BATCH as usize).map(|n| (n, (n + BATCH).min(to))).collect();
                }
            }
            self.some_of_level(workers, &mut had.place);
            self.states.pack();
            if !self.has_numbers() {
                return had.place.depth;
            }
            if let Err(e) = self.pause(workers, looked, had) {
                self.failed = Some(e);
                return had.place.depth;
            }
        }
    }

    /// Goes on from states of a level until none is left or it is time to pause.
    fn some_of_level(&self, workers: &mut [Worker], place: &mut Place) {
        let depth = place.depth;
        let count: u32 = place.left.iter().flatten().map(|r| r.1 - r.0).sum();
        let work: Vec<Work> = place.left.iter_mut().map(|l| (std::mem::take(l), AtomicUsize::new(0))).collect();
        let made: Vec<Mutex<Vec<(u32, u32)>>> = workers.iter().map(|_| Mutex::default()).collect();
        // Of the states with one view the first is kept, and its steps are gone on from: the one that TLC with one worker
        // comes to first, not the one that a thread is quick with. They differ if the view hides what matters.
        if count < ALONE || workers.len() == 1 || self.p.view.is_some() {
            self.level(&mut workers[0], depth, 0, &work, &made);
        } else {
            std::thread::scope(|s| {
                for (me, w) in workers.iter_mut().enumerate() {
                    let (work, made) = (&work, &made);
                    let thread =
                        std::thread::Builder::new().stack_size(STACK).spawn_scoped(s, move || self.level(w, depth, me, work, made));
                    if let Err(e) = thread {
                        panic!("start a thread to check on: {e}");
                    }
                }
            });
        }
        for (list, made) in place.found.iter_mut().zip(made) {
            list.append(&mut made.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner));
        }
        for (list, (mut ranges, taken)) in place.left.iter_mut().zip(work) {
            ranges.drain(..taken.into_inner().min(ranges.len()));
            *list = ranges;
        }
    }

    /// Takes states of a level until none is left or it is time to pause.
    fn level(&self, w: &mut Worker, depth: u32, me: usize, work: &[Work], made: &[Mutex<Vec<(u32, u32)>>]) {
        w.level = depth;
        let mut state = Vec::new();
        let mut path = Path::default();
        let mut generated = 0;
        let mut steps = Steps::default();
        let mut batch = Batch::default();
        let mut lately = w.lately.take().unwrap_or_else(|| Box::new(Lately::new()));
        let mut memory = w.memory.take().unwrap_or_else(|| Box::new(Memory::new(self.p, w, self.next, self.states.places())));
        let mut list = 0;
        while list < work.len() && !self.pausing.load(Ordering::Relaxed) {
            let (ranges, taken) = &work[(me + list) % work.len()];
            let Some(&(from, to)) = ranges.get(taken.fetch_add(1, Ordering::Relaxed)) else {
                list += 1;
                continue;
            };
            batch.clear();
            for n in from..to {
                self.states.get_near(n, &mut state, &mut path);
                if let Err((stop, next)) = self.expand(w, &mut memory, &mut lately, (n, &state, &path), &mut batch) {
                    self.stopped(stop, n, next);
                }
                // Many steps from few states.
                if batch.steps.len() >= FULL {
                    self.finish(w, &mut memory, &mut batch, &mut steps, &mut generated);
                    // The error is noted here, as the rest of the range is lost: there may be numbers again once the threads give back
                    // those that they didn't use.
                    if !self.has_numbers() {
                        break;
                    }
                }
            }
            self.finish(w, &mut memory, &mut batch, &mut steps, &mut generated);
            if self.is_time() {
                self.pausing.store(true, Ordering::Relaxed);
            }
        }
        self.states.close(&mut batch.block);
        let mut mine = made[me].lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        for &(from, to) in &batch.block.taken {
            mine.extend((from..to).step_by(BATCH as usize).map(|n| (n, (n + BATCH).min(to))));
        }
        w.memory = Some(memory);
        w.lately = Some(lately);
        self.generated.fetch_add(generated, Ordering::Relaxed);
        if let Some(all) = &self.steps {
            all.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push(steps);
        }
    }

    /// Finds the steps from a state, given with its number and its rows, and puts them in the batch.
    fn expand(
        &self,
        w: &mut Worker,
        memory: &mut Memory,
        lately: &mut Lately,
        from: (u32, &[Val], &Path),
        batch: &mut Batch,
    ) -> Result<(), (Stop, Option<Vec<Val>>)> {
        let (n, state, near) = from;
        batch.from.push((n, batch.steps.len()));
        batch.parents.extend_from_slice(state);
        let Some(next) = self.next else { return Ok(()) };
        let p = self.p;
        // A step has a key without its values, unless that is of something made of them.
        let other_key = p.view.is_some() || !p.symmetry.is_empty();
        let matters = if other_key { u128::MAX } else { memory.matters(&[Kind::Constraint, Kind::ActionConstraint, Kind::Step]) };
        w.state.clear();
        w.state.extend_from_slice(state);
        let (first, first_val) = (batch.steps.len(), batch.vals.len());
        let mut here = Here { states: &self.states, lately, near };
        let mut found = |w: &mut Worker, next: &Next| {
            batch.add(w, &self.states, next, matters);
            Ok(())
        };
        // With a view the order counts, as in `levels`: what is remembered comes in another.
        if p.view.is_some() || memory.steps(p, w, &mut here, &mut found).is_err() {
            // The usual way says what is wrong, if it is wrong there too.
            batch.vals.truncate(first_val);
            batch.steps.truncate(first);
            batch.keys.truncate(first);
            memory.lose_tags();
            w.state.clear();
            w.state.extend_from_slice(state);
            let mut found = |w: &mut Worker, next: &Next| {
                batch.add(w, &self.states, next, matters);
                Ok(())
            };
            if let Err(e) = p.steps(w, next, &mut |w| {
                w.took();
                here.give(w, &mut found).map(|()| false)
            }) {
                batch.steps.truncate(first);
                batch.keys.truncate(first);
                return Err((Err(e), None));
            }
        }
        if batch.steps.len() == first && self.deadlock {
            return Err((Ok(Wrong::Deadlock), None));
        }
        for i in first..batch.steps.len() {
            let step = &mut batch.steps[i];
            if step.vals == NONE {
                continue;
            }
            let at = step.vals as usize * state.len();
            let next = &batch.vals[at..at + state.len()];
            let mut one = || -> Out<Option<Wrong>> {
                let (wrong, in_model) = self.model(w, memory, state, next, step.changed)?;
                step.in_model = in_model;
                if wrong.is_none() && other_key {
                    (batch.keys[i], step.view) = self.key(w, lately, next)?;
                }
                Ok(wrong)
            };
            let why = match one() {
                Ok(None) => continue,
                Ok(Some(wrong)) => Ok(wrong),
                Err(e) => Err(e),
            };
            // The step leads nowhere, and as in TLC the invariants aren't asked of a state whose constraint
            // fails. The other steps are still looked at, for what is to be reported.
            (step.in_model, step.wrong) = (false, true);
            self.stopped(why, n, Some(next.to_vec()));
        }
        Ok(())
    }

    /// Whether a step is within the constraints, and what is wrong with it.
    fn model(&self, w: &mut Worker, memory: &mut Memory, state: &[Val], next: &[Val], changed: u128) -> Out<(Option<Wrong>, bool)> {
        let p = self.p;
        let mut in_model = true;
        if !p.constraints.is_empty() {
            w.state.clear();
            w.state.extend_from_slice(next);
            in_model = memory.hold(p, w, Kind::Constraint, changed) || self.broken(w, &p.constraints)?.is_none();
        }
        if !p.action_constraints.is_empty() || !p.steps.is_empty() {
            w.state.clear();
            w.state.extend_from_slice(state);
            w.next.clear();
            w.next.extend_from_slice(next);
            in_model = in_model && (memory.hold(p, w, Kind::ActionConstraint, changed) || self.broken(w, &p.action_constraints)?.is_none());
            if !memory.hold(p, w, Kind::Step, changed) {
                let broken = self.broken(w, &p.steps);
                if !matches!(broken, Ok(None)) {
                    // TLC looks at the state it leads to before the step.
                    w.state.clear();
                    w.state.extend_from_slice(next);
                    if let Some(name) = self.broken(w, &p.invariants)? {
                        return Ok((Some(Wrong::Invariant(name.to_owned())), in_model));
                    }
                }
                if let Some(name) = broken? {
                    return Ok((Some(Wrong::Step(name.to_owned())), in_model));
                }
            }
        }
        Ok((None, in_model))
    }

    /// Adds the states that the batch's steps lead to, checks the new ones, and empties the batch.
    fn finish(&self, w: &mut Worker, memory: &mut Memory, batch: &mut Batch, steps: &mut Steps, generated: &mut u64) {
        *generated += batch.keys.len() as u64;
        let vars = self.p.vars.len();
        let matters = memory.matters(&[Kind::Invariant]);
        let has_tags = self.steps.is_some() && memory.has_tags();
        let keys = self.states.room(batch.keys.len());
        std::hint::black_box(self.states.touch(&keys, &batch.keys, &mut batch.hashes));
        let mut known = 0;
        let mut path = Path::default();
        for f in 0..batch.from.len() {
            let (n, first) = batch.from[f];
            let last = batch.from.get(f + 1).map_or(batch.steps.len(), |b| b.1);
            let before = steps.to.len();
            for i in first..last {
                let step = &batch.steps[i];
                let (at, new) = if step.in_model {
                    let (key, block) = (batch.keys[i], Some(&mut batch.block));
                    let (at, new) = match step.view {
                        None => self.states.add_hashed(&keys, (key, batch.hashes[i]), n, None, block),
                        view => self.states.add(&keys, key, n, view, block),
                    };
                    if has_tags {
                        batch.tagged.push((at, step.tags));
                    } else if self.steps.is_some() {
                        steps.to.push(at);
                    }
                    known += usize::from(!new);
                    (at, new)
                } else {
                    known += 1;
                    (NONE, true)
                };
                // What reads more than variables, as the level, can fail after a step that changes none.
                if new && !step.wrong && (step.changed & matters != 0 || matters == u128::MAX) {
                    batch.new.push((small(i), at));
                }
            }
            for (i, at) in batch.new.drain(..) {
                let step = &batch.steps[i as usize];
                // With a symmetry, the state in the store may be another than the one that was found.
                if step.vals == NONE && self.p.symmetry.is_empty() && self.p.view.is_none() {
                    // The state it came from, with the rows that the step made anew.
                    w.state.clear();
                    w.state.extend_from_slice(&batch.parents[f * vars..(f + 1) * vars]);
                    for &(place, row) in &batch.rows[step.rows.0 as usize..step.rows.1 as usize] {
                        self.states.put_row(place, row, &mut w.state);
                    }
                } else if step.vals == NONE {
                    self.states.get(at, &mut w.state, &mut path);
                } else {
                    w.state.clear();
                    w.state.extend_from_slice(&batch.vals[step.vals as usize * vars..(step.vals as usize + 1) * vars]);
                }
                if !memory.hold(self.p, w, Kind::Invariant, step.changed) {
                    let next = &w.state.clone();
                    match self.broken(w, &self.p.invariants) {
                        Ok(None) => {}
                        Ok(Some(name)) => self.stopped(Ok(Wrong::Invariant(name.to_owned())), n, Some(next.clone())),
                        Err(e) => self.stopped(Err(e), n, Some(next.clone())),
                    }
                }
            }
            if has_tags {
                // One that leads out of the model can be taken too.
                let can = batch.steps[first..last].iter().fold(0, |can, step| can | step.tags);
                steps.add(n, &mut batch.tagged, can);
                batch.tagged.clear();
            } else if self.steps.is_some() {
                // A state may be reached in several ways, one after the other or not.
                let to = &mut steps.to[before..];
                to.sort_unstable();
                let mut kept = before;
                for i in before..steps.to.len() {
                    if i == before || steps.to[i] != steps.to[kept - 1] {
                        steps.to[kept] = steps.to[i];
                        kept += 1;
                    }
                }
                steps.to.truncate(kept);
                steps.from.push((n, small(kept - before)));
            }
        }
        drop(keys);
        self.states.done(known);
        if let Some(progress) = self.progress {
            progress.add(batch.from.len(), batch.keys.len(), batch.keys.len() - known);
        }
        batch.clear();
    }

    /// A behavior through `states`, where each may stand for others: with a `SYMMETRY`, a step leads to
    /// a state that is the same but for the names.
    fn real(&self, w: &mut Worker, states: Vec<Vec<Val>>) -> Vec<Vec<Val>> {
        let Some(next) = self.next.filter(|_| !self.p.symmetry.is_empty() && self.p.view.is_none()) else { return states };
        let mut out: Vec<Vec<Val>> = Vec::new();
        for (depth, state) in states.into_iter().enumerate() {
            w.level = small(depth);
            let mut real = state.clone();
            if let (Some(before), Ok(least)) = (out.last(), self.p.stands_for(w, &state)) {
                w.state.clone_from(before);
                w.again = true;
                let found = self.p.steps(w, next, &mut |w| {
                    let to = w.next.clone();
                    let same = self.p.stands_for(w, &to)? == least;
                    if same {
                        real = to;
                    }
                    Ok(same)
                });
                w.again = false;
                // Each step was made before, with what its programs said: an error is of one that comes before the one that is
                // asked for, or of a program that is given another name of the same. `explain` doesn't find the step then either,
                // and gives it no action.
                drop(found);
            }
            out.push(real);
        }
        out
    }
}

/// The first of `all` that doesn't hold in the worker's state.
pub(crate) fn broken<'n>(p: &Program, w: &mut Worker, all: &'n [Named]) -> Out<Option<&'n str>> {
    for (name, root) in all {
        if !p.holds(w, *root)? {
            return Ok(Some(name));
        }
    }
    Ok(None)
}

/// The states of a behavior as they are shown, each with the action that led to it.
/// `depths` says how deep each is, counted from 1.
pub(crate) fn explain(p: &Program, w: &mut Worker, states: &[Vec<Val>], depths: &[u32]) -> Trace {
    let mut out = Vec::new();
    for (i, state) in states.iter().enumerate() {
        let action = match (i.checked_sub(1), p.next) {
            (Some(before), Some(next)) => {
                w.level = depths[before];
                action(p, w, next, states[before].clone(), state)
            }
            _ => Some("Initial predicate".to_owned()),
        };
        let next = states.get(i + 1).unwrap_or(state);
        w.level = small(i) + 1;
        out.push((action, shown(p, w, state, next)));
    }
    out
}

fn shown(p: &Program, w: &mut Worker, state: &[Val], next: &[Val]) -> Shown {
    let vals = &p.values;
    if let Some((_, alias)) = &p.alias {
        w.state = state.to_vec();
        w.next = next.to_vec();
        // An alias that fails, as in the last state of some, leaves the state as it is.
        if let Ok(v) = p.value(w, *alias)
            && let Some(Data::Fun(names, of)) = vals.data(v)
            && let Some(names) = vals.as_set(*names)
            && names.iter().all(|&n| vals.as_str(n).is_some())
        {
            return names.iter().zip(of).map(|(&n, &v)| (vals.as_str(n).unwrap_or("").to_owned(), vals.show(v))).collect();
        }
    }
    p.vars.iter().zip(state).map(|(name, &v)| (name.clone(), vals.show(v))).collect()
}

/// The name of an action that has one.
fn named(p: &Program, a: ActId) -> Option<&str> {
    match p.acts.get(a as usize) {
        Some(Act::Named(name, ..)) => Some(name),
        _ => None,
    }
}

/// The name and the arguments of the action that leads from one state to another, or `None` if no such step is found.
fn action(p: &Program, w: &mut Worker, next: Root, from: Vec<Val>, to: &[Val]) -> Option<String> {
    // Staying in a state needs no action.
    let mut said = (from == to).then(|| "Next".to_owned());
    w.state = from;
    w.again = true;
    let named = p.steps(w, next, &mut |w| {
        if w.next != to {
            return Ok(false);
        }
        said = Some(if let Some(Act::Named(name, args, _)) = p.acts.get(w.named as usize) {
            let args: Vec<String> = p.arguments(w, args).into_iter().map(|(name, v)| format!("{name} = {}", p.values.show(v))).collect();
            if args.is_empty() { name.clone() } else { format!("{name}({})", args.join(", ")) }
        } else {
            "Next".to_owned()
        });
        Ok(true)
    });
    w.again = false;
    // The step was found before, with what its programs said. An error is of a way that wasn't it, or of a program that wasn't
    // given this: with a `SYMMETRY` it was only given the names of the state that stands for this one.
    drop(named);
    said
}

/// How many threads to use when the command line doesn't say.
pub(crate) fn cores() -> usize {
    std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get)
}

/// A number with a `,` between thousands.
pub(crate) fn grouped(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, d) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(d);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::checkpoint;
    use crate::disk::tests::folder;
    use crate::recall::tests::load;
    use crate::states::NUMBERS;
    use std::path::Path;

    fn options(workers: usize) -> Options {
        Options { workers, deadlock: true, coverage: false, goes_on: false, dump: Mutex::default(), numbers: NUMBERS, progress: None }
    }

    /// What doesn't depend on how threads take turns, or on where the search was stopped.
    fn told(r: &Report) -> String {
        let fault = r.fault.as_ref().map(|f| f.msg.clone());
        let counts = r.is_whole.then_some((r.generated, r.distinct, r.depth));
        format!("{:?} {fault:?} {} {} {counts:?} {:?}", r.wrong, r.trace.len(), r.lasso.is_some(), r.never)
    }

    /// A check that is stopped at every checkpoint, and goes on from it with another number of threads each time, until it ends.
    fn in_parts(dir: &Path, load: &dyn Fn() -> Program, memory: Option<u64>) -> (Report, u32) {
        for part in 0_u32.. {
            let p = load();
            let Ok(folder) = Folder::open(dir, part > 0) else { panic!("{}: part {part}", dir.display()) };
            let (log, saved) = if part == 0 {
                (Log::new(dir).ok(), None)
            } else {
                match Log::recover(dir, "", &p.values) {
                    Ok((log, saved, steps)) => (Some(log), Some((saved, steps))),
                    Err(checkpoint::Unfit::Other(why)) => panic!("{why}"),
                    Err(checkpoint::Unfit::Failed((path, e))) => panic!("{}: {e}", path.display()),
                }
            };
            let checkpoints = Checkpoints {
                // In a level and at its end by turns.
                every: Duration::from_nanos(u64::from(part % 2)),
                log: log.expect("its files"),
                inputs: String::new(),
                last: Instant::now(),
                until: Some(1),
            };
            let store = Store { folder, memory, checkpoints: Some(checkpoints), saved };
            let report = check(&p, &options(1 + part as usize % 3), Some(store), &mut |_, _| {});
            match &report.unwritten {
                None => return (report, part),
                Some((_, e)) => assert_eq!(e.kind(), std::io::ErrorKind::Interrupted, "{e}"),
            }
        }
        unreachable!("it ends")
    }

    /// Without a number for the next state the search ends with an error, not with an answer or a panic: in the levels, with
    /// more threads and in TLC's order, and among the initial states, whether they are put aside or not. It ends within a level
    /// too: each thread adds at most the batch that it is at.
    #[test]
    fn a_search_without_numbers_left_is_no_answer() {
        let dir = folder("numbers");
        let spec = |init: &str, next: &str| {
            format!("---- MODULE T ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == {init}\nNext == {next}\n====\n")
        };
        let grid = "\\/ x < 99 /\\ x' = x + 1 /\\ y' = y\n        \\/ y < 99 /\\ y' = y + 1 /\\ x' = x";
        // All but the initial states are in one level.
        let wide = "y = 0 /\\ y' \\in 1..200 /\\ x' = x";
        std::fs::write(dir.join("T.cfg"), "INIT Init\nNEXT Next\n").expect("write the config");
        for (init, next, all) in
            [("x = 0 /\\ y = 0", grid, 10_000), ("x \\in 0..99 /\\ y \\in 0..99", grid, 10_000), ("x \\in 0..299 /\\ y = 0", wide, 60_300)]
        {
            std::fs::write(dir.join("T.tla"), spec(init, next)).expect("write the spec");
            for (workers, coverage, memory) in
                [(1, false, None), (3, false, None), (1, true, None), (2, false, Some(0)), (1, true, Some(0))]
            {
                let p = load(&dir.join("T.tla"), &dir.join("T.cfg"));
                for (numbers, ends) in [(5000, false), (NUMBERS, true)] {
                    let store = memory.map(|_| {
                        let Ok(folder) = Folder::open(&dir.join("states"), false) else { panic!("a folder") };
                        Store { folder, memory, checkpoints: None, saved: None }
                    });
                    let options = Options { coverage, numbers, deadlock: false, ..options(workers) };
                    let report = check(&p, &options, store, &mut |_, _| {});
                    let said = report.fault.as_ref().map_or("", |f| &f.msg);
                    let what = format!("{init}, {workers} workers, {coverage}, {memory:?}, {numbers}: {said}");
                    assert_eq!((report.is_whole, said.is_empty()), (ends, ends), "{what}");
                    assert!(ends && report.distinct == all || said.contains("tlala has 5,000 numbers"), "{what}");
                    let most = 5000 + small(workers * (FULL + 200));
                    assert!(ends || report.distinct <= most, "{what}: {} states", report.distinct);
                    assert!(report.wrong.is_none() && report.trace.is_empty(), "{what}");
                }
            }
        }
        std::fs::remove_dir_all(dir).expect("remove the test directory");
    }

    /// A thread has more numbers than it uses and gives the rest back, so that the limit may be reached only until then. What it
    /// left out of its range at the limit must not be lost: the search ends with the error or has all states.
    #[test]
    fn a_range_that_is_broken_off_at_the_limit_is_no_answer() {
        let dir = folder("broken-off");
        // A full batch from the first state, and one more state from the second.
        let spec = "---- MODULE T ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x \\in 0..1 /\\ y = 0\n\
                    Next == y = 0 /\\ y' \\in 1..(IF x = 0 THEN 5000 ELSE 1) /\\ x' = x\n====\n";
        std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
        std::fs::write(dir.join("T.cfg"), "INIT Init\nNEXT Next\n").expect("write the config");
        let p = load(&dir.join("T.tla"), &dir.join("T.cfg"));
        let mut ends = Vec::new();
        for numbers in (4990..5400).step_by(10) {
            let report = check(&p, &Options { numbers, deadlock: false, ..options(1) }, None, &mut |_, _| {});
            assert_eq!(report.is_whole, report.fault.is_none(), "{numbers}");
            assert!(!report.is_whole || report.distinct == 5003, "{numbers}: {} states", report.distinct);
            ends.push(report.is_whole);
        }
        assert!(ends.contains(&false) && ends.contains(&true), "{ends:?}");
        std::fs::remove_dir_all(dir).expect("remove the test directory");
    }

    /// The actions that were never taken are those that `--coverage` counts no step of, with what is remembered of actions, with
    /// several threads and in TLC's order.
    #[test]
    fn what_was_never_taken_is_what_has_no_step() {
        let checks = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/checks");
        let table = std::fs::read_to_string(checks.join("expected.tsv")).expect("read the answers");
        let (mut some, mut compared) = (0, 0);
        for config in table.lines().skip(1).filter_map(|l| l.split('\t').next()) {
            let spec = checks.join(format!("{}.tla", config.split('.').next().unwrap_or("")));
            // It may have an error that is found before the search.
            let Ok(mut p) = std::panic::catch_unwind(|| load(&spec, &checks.join(config))) else { continue };
            // So that the names inside an action are counted too. A large one runs out of numbers, and isn't whole.
            p.coverage = true;
            let counted = check(&p, &Options { coverage: true, deadlock: false, numbers: 5000, ..options(1) }, None, &mut |_, _| {});
            let mut rows: Vec<&crate::coverage::Row> = counted.coverage.iter().flat_map(Coverage::never).collect();
            // A definition has a row for each place that it is used in.
            let taken = |row: &crate::coverage::Row| {
                counted.coverage.iter().flat_map(|c| &c.rows).any(|r| (&r.name, r.at) == (&row.name, row.at) && r.taken() > 0)
            };
            rows.retain(|row| !taken(row));
            rows.dedup_by_key(|row| (&row.name, row.at));
            // A part of a definition has no name of its own.
            if !counted.is_whole || rows.iter().any(|r| r.is_part) {
                continue;
            }
            let names: Vec<&String> = rows.into_iter().map(|r| &r.name).collect();
            assert_eq!(counted.never.iter().collect::<Vec<_>>(), names, "{config} in order");
            for workers in [1, 3] {
                let found = check(&p, &Options { deadlock: false, ..options(workers) }, None, &mut |_, _| {});
                assert_eq!(found.never, counted.never, "{config} with {workers} workers");
            }
            some += usize::from(!names.is_empty());
            compared += 1;
        }
        assert!(some > 10 && compared > 300, "{compared} compared, {some} with an action that was never taken");
    }

    /// Every small spec that can have a checkpoint has the same answer when the search is stopped over and over.
    #[test]
    fn a_search_in_parts_finds_what_a_whole_one_does() {
        let checks = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/checks");
        let table = std::fs::read_to_string(checks.join("expected.tsv")).expect("read the answers");
        let configs: Vec<&str> = table.lines().skip(1).filter_map(|l| l.split('\t').next()).collect();
        let next = AtomicUsize::new(0);
        let (stopped, checked) = (AtomicUsize::new(0), AtomicUsize::new(0));
        std::thread::scope(|s| {
            for me in 0..4 {
                let (configs, checks, next, stopped, checked) = (&configs, &checks, &next, &stopped, &checked);
                std::thread::Builder::new()
                    .stack_size(STACK)
                    .spawn_scoped(s, move || {
                        while let Some(config) = configs.get(next.fetch_add(1, Ordering::Relaxed)) {
                            let spec = checks.join(format!("{}.tla", config.split('.').next().unwrap_or("")));
                            let Ok(load) = std::panic::catch_unwind(|| {
                                drop(load(&spec, &checks.join(config)));
                                || load(&spec, &checks.join(config))
                            }) else {
                                // It has an error that is found before the search.
                                continue;
                            };
                            let p = load();
                            if checkpoint::refused(&p, false).is_some() {
                                continue;
                            }
                            let whole = check(&p, &options(1), None, &mut |_, _| {});
                            if whole.distinct > 4000 {
                                continue;
                            }
                            for memory in [None, Some(0)] {
                                let dir = folder(&format!("parts-{me}"));
                                let (report, parts) = in_parts(&dir, &load, memory);
                                assert_eq!(told(&report), told(&whole), "{config} in {parts} parts, {memory:?}");
                                assert!(!dir.join(crate::disk::CHECKPOINT).exists(), "{config}");
                                stopped.fetch_add(parts as usize, Ordering::Relaxed);
                                checked.fetch_add(1, Ordering::Relaxed);
                                std::fs::remove_dir_all(dir).expect("remove the test directory");
                            }
                        }
                    })
                    .expect("start a thread");
            }
        });
        let (stopped, checked) = (stopped.into_inner(), checked.into_inner());
        assert!(checked > 400 && stopped > 1000, "{checked} checks, stopped {stopped} times");
    }
}
