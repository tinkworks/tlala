//! How far a check is, said every few seconds on a terminal.
//!
//! Each time is a line of its own, never one that is written over: what a spec prints goes to the same terminal, and the last
//! line stays there if the check is stopped with Ctrl-C.

use crate::check::grouped;
use crate::checkpoint::Place;
use std::io::{IsTerminal, Write};
use std::sync::atomic::{AtomicU8, AtomicU64, Ordering};
use std::sync::{Arc, mpsc};
use std::time::{Duration, Instant};

/// The shortest time between two lines, and the longest.
const GAPS: (Duration, Duration) = (Duration::from_secs(5), Duration::from_secs(60));

/// The parts of a check, in their order. In the last nothing is said.
const INITIAL: u8 = 0;
const STEPS: u8 = 1;
const PROPERTIES: u8 = 2;
const ENDING: u8 = 3;

/// What the threads of a check have done, as far as they have said. They do so for many states at once.
#[derive(Default)]
pub(crate) struct Progress {
    part: AtomicU8,
    generated: AtomicU64,
    distinct: AtomicU64,
    left: AtomicU64,
}

impl Progress {
    /// The search goes through the steps from here, with `states` found, the last with the number before `end`.
    pub(crate) fn steps(&self, generated: u64, (states, end): (u32, u32), place: &Place) {
        let ranges = || place.left.iter().chain(&place.found).flatten();
        // Between two levels all that come after the last one are left.
        let left = if ranges().next().is_none() { end - place.end } else { ranges().map(|r| r.1 - r.0).sum() };
        self.set(generated, states, left);
        self.part.store(STEPS, Ordering::Relaxed);
    }

    /// For a search on one thread: how much there is now.
    pub(crate) fn set(&self, generated: u64, distinct: u32, left: u32) {
        self.generated.store(generated, Ordering::Relaxed);
        self.distinct.store(distinct.into(), Ordering::Relaxed);
        self.left.store(left.into(), Ordering::Relaxed);
    }

    /// A thread has gone on from so many states more: the steps it found, and how many of them led to a new state.
    pub(crate) fn add(&self, states: usize, generated: usize, new: usize) {
        self.generated.fetch_add(generated as u64, Ordering::Relaxed);
        self.distinct.fetch_add(new as u64, Ordering::Relaxed);
        // It wraps to what is less, and never below 0: a state was added before a thread goes on from it.
        self.left.fetch_add((new as u64).wrapping_sub(states as u64), Ordering::Relaxed);
    }

    /// Also after a violation that `--continue` has shown already: the check still goes on.
    pub(crate) fn properties(&self) {
        self.part.store(PROPERTIES, Ordering::Relaxed);
    }

    pub(crate) fn ending(&self) {
        self.part.store(ENDING, Ordering::Relaxed);
    }

    /// What there is to say after `time`.
    fn line(&self, time: Duration) -> Option<String> {
        let count = |n: &AtomicU64| grouped(n.load(Ordering::Relaxed));
        let said = match self.part.load(Ordering::Relaxed) {
            INITIAL => "getting the first states".to_owned(),
            STEPS => format!(
                "{} states generated, {} distinct, {} left to go on from",
                count(&self.generated),
                count(&self.distinct),
                count(&self.left)
            ),
            PROPERTIES => format!("{} states found, checking the temporal properties", count(&self.distinct)),
            _ => return None,
        };
        Some(format!("{}  {said}", clock(time)))
    }
}

/// A time as `1:05`, or `2:01:05` with hours.
fn clock(time: Duration) -> String {
    let s = time.as_secs();
    let (hours, minutes, s) = (s / 3600, s / 60 % 60, s % 60);
    if hours == 0 { format!("{minutes}:{s:02}") } else { format!("{hours}:{minutes:02}:{s:02}") }
}

/// How long after `time` the next line comes: a tenth of it, so that a long check doesn't fill the terminal and a line is never
/// much older than that.
fn gap(time: Duration, (least, most): (Duration, Duration)) -> Duration {
    (time / 10).clamp(least, most)
}

/// Does `run`, and if there is a `progress`, has what it says by then written to the standard error, time after time.
pub(crate) fn shown<T>(progress: Option<&Arc<Progress>>, started: Instant, run: impl FnOnce() -> T) -> T {
    let Some(progress) = progress else { return run() };
    let shared = one_terminal();
    let say = move |line: &str, runs: &dyn Fn() -> bool| {
        // What a spec prints may take several writes, and holds this for all of them: a line comes before it or after it, and
        // never after the answer. What goes elsewhere, to another terminal too, doesn't wait for this one.
        let _printing = shared.then(|| std::io::stdout().lock());
        if runs() {
            // An answer is no other if this can't be written.
            let _ = std::io::stderr().write_all(line.as_bytes());
        }
    };
    told(progress, started, GAPS, say, run)
}

/// Whether the standard output and the standard error are the same terminal.
#[cfg(unix)]
fn one_terminal() -> bool {
    use std::os::fd::{AsFd, BorrowedFd};
    let device = |fd: BorrowedFd| {
        let terminal = fd.is_terminal().then(|| fd.try_clone_to_owned().ok())??;
        let about = std::fs::File::from(terminal).metadata().ok()?;
        Some(std::os::unix::fs::MetadataExt::rdev(&about))
    };
    let out = device(std::io::stdout().as_fd());
    out.is_some() && out == device(std::io::stderr().as_fd())
}

/// Elsewhere a process has one console.
#[cfg(not(unix))]
fn one_terminal() -> bool {
    std::io::stdout().is_terminal() && std::io::stderr().is_terminal()
}

/// Has `say` be given a line time after time while `run` goes on, and a way to ask whether it still does. Nothing waits for
/// `say`: a terminal that takes no more, as after Ctrl-S, would keep the check from its end.
fn told<T>(
    progress: &Arc<Progress>,
    started: Instant,
    gaps: (Duration, Duration),
    say: impl Fn(&str, &dyn Fn() -> bool) + Send + 'static,
    run: impl FnOnce() -> T,
) -> T {
    let (running, ended) = mpsc::channel::<()>();
    let progress = Arc::clone(progress);
    let tell = move || {
        while ended.recv_timeout(gap(started.elapsed(), gaps)) == Err(mpsc::RecvTimeoutError::Timeout) {
            if let Some(line) = progress.line(started.elapsed()) {
                say(&format!("{line}\n"), &|| ended.try_recv() == Err(mpsc::TryRecvError::Empty));
            }
        }
    };
    // Without the thread the check is only silent.
    let _ = std::thread::Builder::new().spawn(tell);
    let done = run();
    // Ends the thread, as a panic in `run` does.
    drop(running);
    done
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::{Options, check};
    use crate::disk::tests::folder;
    use crate::recall::tests::load;
    use crate::states::NUMBERS;

    #[test]
    fn a_line_says_what_the_part_of_the_check_has() {
        let p = Progress::default();
        let at = |s| p.line(Duration::from_secs(s));
        assert_eq!(at(5).as_deref(), Some("0:05  getting the first states"));
        // Going on from a checkpoint within a level: what is left of it, and what was found of the next.
        let place = Place { depth: 3, end: 900, left: vec![vec![(800, 864)], vec![]], found: vec![vec![], vec![(900, 964), (964, 970)]] };
        p.steps(12_000, (1000, 1000), &place);
        assert_eq!(at(65).as_deref(), Some("1:05  12,000 states generated, 1,000 distinct, 134 left to go on from"));
        p.add(64, 300, 10);
        assert_eq!(at(3725).as_deref(), Some("1:02:05  12,300 states generated, 1,010 distinct, 80 left to go on from"));
        // Between two levels.
        p.steps(7, (5, 6), &Place { end: 2, ..Place::default() });
        assert_eq!(at(0).as_deref(), Some("0:00  7 states generated, 5 distinct, 4 left to go on from"));
        p.properties();
        assert_eq!(at(60).as_deref(), Some("1:00  5 states found, checking the temporal properties"));
        p.ending();
        assert_eq!(at(60), None);
    }

    #[test]
    fn lines_come_further_apart_the_longer_a_check_takes() {
        let after = |s| gap(Duration::from_secs(s), GAPS).as_secs();
        assert_eq!([0, 50, 100, 600, 36_000].map(after), [5, 5, 10, 60, 60]);
    }

    /// It is said for as long as the check runs, and the last line is before its end.
    #[test]
    fn a_check_that_runs_is_told_of() {
        let (p, (to, lines)) = (Arc::new(Progress::default()), mpsc::channel());
        let soon = Duration::from_millis(1);
        let say = move |line: &str, _: &dyn Fn() -> bool| drop(to.send(line.to_owned()));
        let done = told(&p, Instant::now(), (soon, soon), say, || {
            let first = lines.recv().expect("a line");
            p.set(3, 2, 1);
            p.part.store(STEPS, Ordering::Relaxed);
            while !lines.recv().expect("a line").ends_with("  3 states generated, 2 distinct, 1 left to go on from\n") {}
            first
        });
        assert_eq!(done, "0:00  getting the first states\n");
    }

    /// A terminal that takes no line doesn't keep the check, nor its end, and a line that had to wait its turn until then can
    /// tell that the check is over.
    #[test]
    fn a_line_that_cant_be_written_keeps_nothing() {
        let p = Arc::new(Progress::default());
        let soon = Duration::from_millis(1);
        let ((begun, at_it), (go_on, stuck), (to, after)) = (mpsc::channel(), mpsc::channel::<()>(), mpsc::channel());
        let say = move |_: &str, runs: &dyn Fn() -> bool| {
            let before = runs();
            let _ = begun.send(());
            let _ = stuck.recv();
            let _ = to.send((before, runs()));
        };
        let (end, ended) = mpsc::channel();
        std::thread::spawn(move || end.send(told(&p, Instant::now(), (soon, soon), say, || at_it.recv().is_ok())));
        let done = ended.recv_timeout(Duration::from_secs(60));
        assert_eq!(done, Ok(true), "the check has ended while a line is being written");
        go_on.send(()).expect("it still waits");
        assert_eq!(after.recv(), Ok((true, false)));
    }

    /// In the end it has what the check says, whichever way the search goes, and nothing is left.
    #[test]
    fn what_is_told_comes_to_what_the_check_found() {
        let dir = folder("progress");
        // Steps to states that are found and that are new, levels that several threads share, and states outside the model.
        let spec = "---- MODULE T ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x \\in 0..999 /\\ y = 0\n\
                    Next == y' \\in 0..(y + 1) /\\ x' = (x + 1) % 1000\nSmall == y < 6\nLow == y # 5\nSeen == x\n====\n";
        std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
        for config in ["CONSTRAINT Small\n", "CONSTRAINT Small\nVIEW Seen\n", "CONSTRAINT Small\nINVARIANT Low\n"] {
            std::fs::write(dir.join("T.cfg"), format!("INIT Init\nNEXT Next\n{config}")).expect("write the config");
            let p = load(&dir.join("T.tla"), &dir.join("T.cfg"));
            for (workers, goes_on) in [(1, false), (4, false), (1, true)] {
                let progress = Progress::default();
                let options = Options {
                    workers,
                    deadlock: false,
                    coverage: false,
                    goes_on,
                    dump: std::sync::Mutex::default(),
                    numbers: NUMBERS,
                    progress: Some(Arc::new(progress)),
                };
                let report = check(&p, &options, None, &mut |_, _| {});
                let told = options.progress.expect("it is there");
                let [generated, distinct, left] = [&told.generated, &told.distinct, &told.left].map(|n| n.load(Ordering::Relaxed));
                assert_eq!((generated, distinct), (report.generated, report.distinct.into()), "{config} {workers} {goes_on}");
                assert!(left == 0 || !report.is_whole, "{config} {workers} {goes_on}: {left} left");
                assert!(report.distinct >= 1000, "{config}: {} states", report.distinct);
            }
        }
        std::fs::remove_dir_all(dir).expect("remove the test directory");
    }
}
