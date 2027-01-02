//! How far a check is, said every few seconds on a terminal.
//!
//! Each time is a line of its own, never one that is written over: what a spec prints goes to the same terminal, and the last
//! line stays there if the check is stopped with Ctrl-C.

use crate::check::grouped;
use crate::checkpoint::Place;
use std::io::Write;
use std::sync::atomic::{AtomicU8, AtomicU64, Ordering};
use std::sync::mpsc;
use std::time::{Duration, Instant};

/// The shortest time between two lines, and the longest.
const GAPS: (Duration, Duration) = (Duration::from_secs(5), Duration::from_secs(60));

/// The parts of a check, in their order. In the last nothing is said.
const INITIAL: u8 = 0;
const STEPS: u8 = 1;
const PROPERTIES: u8 = 2;
const LOOPS: u8 = 3;
const ENDING: u8 = 4;

/// What the threads of a check have done, as far as they have said. They do so for many states at once.
#[derive(Default)]
pub(crate) struct Progress {
    part: AtomicU8,
    generated: AtomicU64,
    distinct: AtomicU64,
    left: AtomicU64,
    /// The states that the temporal properties were asked of, with the numbers that none got.
    asked: AtomicU64,
    /// The searches for loops that found none, and how many there are.
    searched: AtomicU64,
    searches: AtomicU64,
    /// The states that these searches went through, each time that one does.
    followed: AtomicU64,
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

    /// The temporal properties are checked from here. Also after a violation that `--continue` has shown already: the check
    /// still goes on.
    pub(crate) fn properties(&self) {
        self.part.store(PROPERTIES, Ordering::Relaxed);
    }

    /// A thread has asked what the properties need of so many states more.
    pub(crate) fn asked(&self, states: u32) {
        self.asked.fetch_add(states.into(), Ordering::Relaxed);
    }

    /// What the properties need is known, and so many searches look for a loop that breaks one from here.
    pub(crate) fn loops(&self, searches: usize) {
        self.searches.store(searches as u64, Ordering::Relaxed);
        self.part.store(LOOPS, Ordering::Relaxed);
    }

    /// One of these has gone through so many states more, or once more.
    pub(crate) fn followed(&self, states: u32) {
        self.followed.fetch_add(states.into(), Ordering::Relaxed);
    }

    /// One of these found no loop.
    pub(crate) fn searched(&self) {
        self.searched.fetch_add(1, Ordering::Relaxed);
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
            PROPERTIES => {
                let asked = self.asked.load(Ordering::Relaxed).min(self.distinct.load(Ordering::Relaxed));
                format!("temporal properties: {} of {} states looked at", grouped(asked), count(&self.distinct))
            }
            LOOPS => format!(
                "temporal properties: looking for loops that break them, {} of {} searches done, {} states gone through",
                count(&self.searched),
                count(&self.searches),
                count(&self.followed)
            ),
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
pub(crate) fn shown<T>(progress: Option<&Progress>, started: Instant, run: impl FnOnce() -> T) -> T {
    let Some(progress) = progress else { return run() };
    let mut say = |line: &str| {
        // What a spec prints may take several writes, and holds this for all of them: a line comes before it or after it.
        let _printing = std::io::stdout().lock();
        // An answer is no other if this can't be written.
        let _ = std::io::stderr().write_all(line.as_bytes());
    };
    told(progress, started, GAPS, &mut say, run)
}

fn told<T>(
    progress: &Progress,
    started: Instant,
    gaps: (Duration, Duration),
    say: &mut (dyn FnMut(&str) + Send),
    run: impl FnOnce() -> T,
) -> T {
    let (running, ended) = mpsc::channel::<()>();
    std::thread::scope(|s| {
        s.spawn(move || {
            while ended.recv_timeout(gap(started.elapsed(), gaps)) == Err(mpsc::RecvTimeoutError::Timeout) {
                if let Some(line) = progress.line(started.elapsed()) {
                    say(&format!("{line}\n"));
                }
            }
        });
        let done = run();
        // Ends the thread at once, as a panic in `run` does.
        drop(running);
        done
    })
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
        p.set(9000, 1500, 0);
        p.properties();
        p.asked(1024);
        assert_eq!(at(60).as_deref(), Some("1:00  temporal properties: 1,024 of 1,500 states looked at"));
        p.asked(1024);
        assert_eq!(at(60).as_deref(), Some("1:00  temporal properties: 1,500 of 1,500 states looked at"));
        p.loops(3);
        p.searched();
        p.followed(65_536);
        let loops = "temporal properties: looking for loops that break them, 1 of 3 searches done, 65,536 states gone through";
        assert_eq!(at(61), Some(format!("1:01  {loops}")));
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
        let (p, (to, lines)) = (Progress::default(), mpsc::channel());
        let soon = Duration::from_millis(1);
        let mut say = |line: &str| drop(to.send(line.to_owned()));
        let done = told(&p, Instant::now(), (soon, soon), &mut say, || {
            let first = lines.recv().expect("a line");
            p.set(3, 2, 1);
            p.part.store(STEPS, Ordering::Relaxed);
            while !lines.recv().expect("a line").ends_with("  3 states generated, 2 distinct, 1 left to go on from\n") {}
            first
        });
        assert_eq!(done, "0:00  getting the first states\n");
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
                    progress: Some(progress),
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
