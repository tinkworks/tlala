//! `tlala check` with its states on disk: `--memory`, `--checkpoint` and `--recover`.

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

struct Dir(PathBuf);

impl Dir {
    /// A folder of one test, with a spec and its config.
    fn new(test: &str, spec: &str, config: &str) -> Self {
        let dir = Self(Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("disk-{test}")));
        let _ = std::fs::remove_dir_all(&dir.0);
        std::fs::create_dir_all(&dir.0).expect("make the test directory");
        dir.write("T.tla", spec);
        dir.write("T.cfg", config);
        dir
    }

    fn write(&self, name: &str, text: &str) {
        std::fs::write(self.0.join(name), text).expect("write a file");
    }

    fn command(&self, more: &[&str]) -> Command {
        let mut run = Command::new(env!("CARGO_BIN_EXE_tlala"));
        run.current_dir(&self.0).args(["check", "T.tla", "--workers", "2"]).args(more);
        run
    }

    fn check(&self, more: &[&str]) -> (Option<i32>, String) {
        said(&self.command(more).output().expect("run tlala"))
    }

    fn files(&self, folder: &str) -> Vec<String> {
        let all = std::fs::read_dir(self.0.join(folder)).expect("list the folder");
        all.map(|f| f.expect("a file").file_name().to_string_lossy().into_owned()).collect()
    }

    /// Starts a check with `more` and kills it once it has made a checkpoint in `folder`.
    fn kill_after_a_checkpoint(&self, folder: &str, more: &[&str]) {
        let command = &mut self.command(&[&["--metadir", folder, "--checkpoint", "0"], more].concat());
        let mut child = command.stdout(Stdio::null()).spawn().expect("run tlala");
        let started = Instant::now();
        let checkpoint = self.0.join(folder).join("checkpoint");
        while !checkpoint.exists() {
            assert_eq!(child.try_wait().expect("ask for its end"), None, "it ended first");
            assert!(started.elapsed() < Duration::from_secs(20), "no checkpoint");
            std::thread::yield_now();
        }
        child.kill().expect("kill it");
        assert_eq!(child.wait().expect("wait for its end").code(), None, "it was killed");
        assert!(checkpoint.exists());
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn said(out: &Output) -> (Option<i32>, String) {
    (out.status.code(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

/// What is said of the states, which is the same however often the search was stopped.
fn counts(said: &str) -> String {
    let line = said.lines().find(|l| l.contains("distinct states found"));
    line.unwrap_or_else(|| panic!("no count: {said}")).to_owned()
}

/// Two counters, a set and a record: 151 * 151 * 4 states in 303 levels, and at the end a deadlock, which isn't minded.
const SPEC: &str = "---- MODULE T ----\nEXTENDS Naturals, FiniteSets\nCONSTANT N\nVARIABLES x, y, s, r\nvars == <<x, y, s, r>>\n\
    ToStr(n) == IF n % 2 = 0 THEN \"even\" ELSE \"odd\"\n\
    Init == x = 0 /\\ y = 0 /\\ s = {} /\\ r = [a |-> 0, b |-> \"none\"]\n\
    A == x < N /\\ x' = x + 1 /\\ r' = [r EXCEPT !.a = x'] /\\ UNCHANGED <<y, s>>\n\
    B == y < N /\\ y' = y + 1 /\\ r' = [r EXCEPT !.b = ToStr(y')] /\\ UNCHANGED <<x, s>>\n\
    C(i) == i \\notin s /\\ s' = s \\cup {i} /\\ UNCHANGED <<x, y, r>>\n\
    Next == A \\/ B \\/ \\E i \\in 1..2 : C(i)\nSpec == Init /\\ [][Next]_vars /\\ WF_vars(Next)\n\
    Apart == ~(x = N /\\ y = N /\\ Cardinality(s) = 2)\nSane == r.a = x\nEnds == <>(x = N /\\ y = N)\n====\n";

const CONFIG: &str = "SPECIFICATION Spec\nCONSTANT N = 150\nCHECK_DEADLOCK FALSE\nINVARIANT Sane\n";

#[test]
fn a_killed_check_goes_on_from_its_checkpoint() {
    let dir = Dir::new("killed", SPEC, CONFIG);
    let whole = counts(&dir.check(&[]).1);
    assert!(whole.contains("91,204 distinct states found"), "{whole}");
    for more in [&[][..], &["--memory", "1"]] {
        dir.kill_after_a_checkpoint("states", more);
        // Another check would write over it.
        let (code, text) = dir.check(&["--metadir", "states", "--checkpoint", "1"]);
        assert!(code == Some(2) && text.contains("go on from it with --recover"), "{code:?} {text}");
        let (code, text) = dir.check(&[&["--recover", "states"], more].concat());
        assert_eq!(code, Some(0), "{text}");
        assert!(text.contains("Going on from the checkpoint, with "), "{text}");
        assert_eq!(counts(&text), whole);
        assert_eq!(dir.files("states"), ["lock"]);
    }
}

/// A counterexample goes through states from before the checkpoint, and a loop through steps from there.
#[test]
fn what_is_wrong_is_found_after_a_checkpoint() {
    let invariant = CONFIG.replace("Sane", "Apart");
    let unfair = SPEC.replace(" /\\ WF_vars(Next)", "");
    for (name, spec, config, says) in [
        ("invariant", SPEC, invariant, "Error: Invariant Apart is violated."),
        ("temporal", &unfair, format!("{CONFIG}PROPERTY Ends\n"), "Error: Temporal property"),
    ] {
        let dir = Dir::new(name, spec, &config);
        let (code, whole) = dir.check(&[]);
        dir.kill_after_a_checkpoint("states", &["--memory", "1"]);
        let (again, text) = dir.check(&["--recover", "states", "--memory", "1"]);
        assert!(text.contains(says) && again == code, "{again:?} {text}");
        let states = |said: &str| said.lines().filter(|l| l.starts_with("State ")).count();
        assert_eq!(states(&text), states(&whole), "{name}");
    }
}

#[test]
fn a_checkpoint_of_another_check_is_refused() {
    let config = &CONFIG.replace("CHECK_DEADLOCK FALSE\n", "");
    let dir = Dir::new("other", SPEC, config);
    dir.kill_after_a_checkpoint("states", &[]);
    let refused = |more: &[&str], exit: i32, says: &str| {
        let (code, text) = dir.check(&[&["--recover", "states"], more].concat());
        assert!(code == Some(exit) && text.contains(says) && !text.contains("No error"), "{code:?} {text}");
        assert!(dir.files("states").contains(&"checkpoint".to_owned()));
    };
    refused(&["--no-deadlock"], 18, "has changed since");
    dir.write("T.cfg", &config.replace("150", "151"));
    refused(&[], 18, "the checkpoint isn't of this check");
    dir.write("T.cfg", config);
    dir.write("T.tla", &SPEC.replace("r.a = x", "r.a <= x"));
    refused(&[], 18, "the checkpoint isn't of this check");
    dir.write("T.tla", SPEC);

    // Files that aren't whole.
    let at = |name: &str| dir.0.join("states").join(name);
    let whole = std::fs::read(at("checkpoint")).expect("read the checkpoint");
    for len in [0, 10, whole.len() / 2, whole.len() - 1] {
        std::fs::write(at("checkpoint"), &whole[..len]).expect("write the checkpoint");
        refused(&[], 3, "it isn't a whole checkpoint");
    }
    std::fs::write(at("checkpoint"), &whole).expect("write the checkpoint");
    std::fs::write(at("states"), "").expect("write the states");
    refused(&[], 3, "it is shorter than its checkpoint says");
    std::fs::remove_file(at("states")).expect("remove the states");
    refused(&[], 3, "states");
}

#[test]
fn a_folder_that_cannot_be_used_is_an_error() {
    let dir = Dir::new("folder", SPEC, CONFIG);
    let (code, text) = dir.check(&["--recover", "none"]);
    assert!(code == Some(3) && text.contains("there is no checkpoint in it"), "{code:?} {text}");
    assert!(!dir.0.join("none").exists(), "nothing is made");
    let (code, text) = dir.check(&["--metadir", "T.tla", "--memory", "1"]);
    assert_eq!(code, Some(3), "{text}");
    // A folder with somebody's files.
    dir.write("values", "mine");
    let (code, text) = dir.check(&["--metadir", ".", "--memory", "1"]);
    assert!(code == Some(2) && text.contains("values: it isn't a check's"), "{code:?} {text}");
    assert_eq!(std::fs::read_to_string(dir.0.join("values")).expect("read the file"), "mine");
    for more in [
        &["--memory", "1"][..],
        &["--checkpoint", "1"],
        &["--metadir", "states"],
        &["--metadir", "states", "--recover", "states"],
        &["--metadir", "states", "--checkpoint", "1", "--coverage"],
        &["--metadir", "states", "--checkpoint", "1", "--continue"],
        &["--metadir", "states", "--checkpoint", "1", "--dump", "found"],
        &["--recover", "states", "--dot", "found"],
        &["--metadir", "states", "--memory", "1", "--simulate", "1"],
    ] {
        let (code, text) = dir.check(more);
        assert_eq!(code, Some(2), "{more:?}: {text}");
    }
    assert!(!dir.0.join("states").exists() && !dir.0.join("found").exists());
}

/// A disk that is full stops the check, which says so and no more.
#[cfg(target_os = "linux")]
#[test]
fn a_full_disk_is_no_answer() {
    let dir = Dir::new("full", SPEC, CONFIG);
    for (file, more) in [
        ("keys-0", ["--memory", "0"]),
        ("states", ["--memory", "0"]),
        ("values", ["--checkpoint", "0"]),
        ("checkpoint.new", ["--checkpoint", "0"]),
    ] {
        std::fs::create_dir_all(dir.0.join("states")).expect("make the folder");
        dir.write("states/lock", "");
        std::os::unix::fs::symlink("/dev/full", dir.0.join("states").join(file)).expect("link to a full disk");
        let (code, text) = dir.check(&[&["--metadir", "states"], &more[..]].concat());
        assert!(code == Some(3) && text.contains(file) && !text.contains("No error"), "{file}: {code:?} {text}");
        assert_eq!(dir.files("states"), ["lock"], "{file}");
    }
}

/// Many initial states go to disk while they are found, and what is said of them is the same: also if one is wrong, or `Init`
/// has no value after that.
#[test]
fn many_initial_states_are_checked_with_little_memory() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals\nVARIABLES x, y\n\
        Init == x \\in 0..149 /\\ y \\in 0..149\n\
        Bad == Init /\\ (x = 149 => 1 \\div (149 - y) > 0 \\/ y < 149)\n\
        Next == x' = (x + 1) % 150 /\\ y' = y\n\
        Right == x + y < 299\nWrong == x + y /= 200\n====\n";
    let dir = Dir::new("initial", spec, "");
    for (init, invariant, exit) in [("Init", "Right", 0), ("Init", "Wrong", 12), ("Bad", "Right", 5), ("Bad", "Wrong", 5)] {
        dir.write("T.cfg", &format!("INIT {init}\nNEXT Next\nINVARIANT {invariant}\n"));
        for more in [&[][..], &["--coverage"]] {
            let said = |(code, text): (Option<i32>, String)| {
                (code, text.lines().filter(|l| !l.starts_with("Finished in")).map(str::to_owned).collect::<Vec<_>>())
            };
            let whole = said(dir.check(more));
            // In TLC's order a state that is wrong comes before what has no value.
            let exit = if init == "Bad" && invariant == "Wrong" && !more.is_empty() { 12 } else { exit };
            assert_eq!(whole.0, Some(exit), "{init} {invariant} {more:?}: {whole:?}");
            for memory in ["0", "1"] {
                let few = said(dir.check(&[&["--metadir", "states", "--memory", memory], more].concat()));
                assert_eq!(few, whole, "{init} {invariant} {more:?} {memory}");
            }
        }
    }
    // They were on disk before the first level: with a full one that is an error, and no answer.
    #[cfg(target_os = "linux")]
    {
        dir.write("T.cfg", "INIT Init\nNEXT Next\n");
        std::os::unix::fs::symlink("/dev/full", dir.0.join("states/keys-0")).expect("link to a full disk");
        let (code, text) = dir.check(&["--metadir", "states", "--memory", "0"]);
        assert!(code == Some(3) && text.contains("keys-0") && !text.contains("No error"), "{code:?} {text}");
    }
}

/// With little memory `Init` is worked out twice, which isn't to be seen: what it prints is printed once, and the states that
/// are checked are those that were counted, also when it draws them.
#[test]
fn an_init_that_prints_or_draws_says_the_same_with_little_memory() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\n\
        Prints == x \\in 1..3 /\\ PrintT(<<\"found\", x>>) /\\ y = Print(\"again\", x)\n\
        Upto(n) == x \\in 1..n /\\ y = 0\n\
        Draws == Upto(RandomElement(1..1000))\n\
        Keeps == LET n == RandomElement(1..1000) IN Upto(n)\n\
        Both == x \\in 1..40 /\\ y = RandomElement(1..1000) /\\ PrintT(y)\n\
        Next == UNCHANGED <<x, y>>\nSmall == y < 500 /\\ (x = 1 => PrintT(\"checked\"))\nAll == TRUE\n====\n";
    let dir = Dir::new("twice", spec, "");
    for (init, invariant, exit) in
        [("Prints", "Small", 0), ("Draws", "All", 0), ("Keeps", "All", 0), ("Both", "All", 0), ("Both", "Small", 12)]
    {
        dir.write("T.cfg", &format!("INIT {init}\nNEXT Next\nINVARIANT {invariant}\n"));
        let said = |more: &[&str]| {
            let (code, text) = dir.check(more);
            (code, text.lines().filter(|l| !l.starts_with("Finished in")).map(str::to_owned).collect::<Vec<_>>())
        };
        let whole = said(&[]);
        assert_eq!(whole.0, Some(exit), "{init} {invariant}: {whole:?}");
        if init == "Prints" {
            let times = |what: &str| whole.1.iter().filter(|l| l.contains(what)).count();
            assert_eq!((times("\"found\""), times("\"again\""), times("checked")), (3, 3, 1), "{whole:?}");
        }
        assert_eq!(said(&["--metadir", "states", "--memory", "0"]), whole, "{init} {invariant}");
    }
}

/// What a checkpoint would leave out, or would get wrong, is refused by name. The states may go to disk all the same.
#[test]
fn a_spec_that_cannot_have_a_checkpoint_is_refused_by_name() {
    for (name, next, says) in [
        ("register", "x' = (x + 1) % 5 /\\ TLCSet(1, x)", "it sets a register"),
        ("progress", "x' = (x + 1) % 5 /\\ TLCGet(\"distinct\") < 100", "asks how much of the check is done"),
        ("random", "x' = RandomElement(0..4)", "it uses what is random"),
        ("file", "x' = (x + Len(ndJsonDeserialize(\"T.json\"))) % 5", "it reads a file"),
        ("environment", "x' = (x + 1) % 5 /\\ \"PATH\" \\in DOMAIN IOEnv", "it can read `IOEnv`"),
    ] {
        let spec = format!(
            "---- MODULE T ----\nEXTENDS Naturals, Sequences, TLC, Json, IOUtils\nVARIABLE x\nInit == x = 0\nNext == {next}\n====\n"
        );
        let dir = Dir::new(name, &spec, "INIT Init\nNEXT Next\n");
        dir.write("T.json", "1\n");
        for module in ["Json", "IOUtils"] {
            let from = Path::new(ROOT).join("tests/checks/newer").join(format!("{module}.tla"));
            if from.exists() {
                std::fs::copy(from, dir.0.join(format!("{module}.tla"))).expect("copy a module");
            }
        }
        let (code, text) = dir.check(&["--metadir", "states", "--checkpoint", "0"]);
        assert!(code == Some(5) && text.contains(says), "{name}: {code:?} {text}");
        assert!(!dir.0.join("states").exists(), "{name}");
        let (code, text) = dir.check(&["--metadir", "states", "--memory", "0"]);
        assert_eq!(code, Some(0), "{name}: {text}");
    }
}

/// More states than a table's first files and chunks hold, with little memory, also with a `VIEW` and in TLC's order.
#[test]
fn a_spec_with_many_states_is_checked_with_little_memory() {
    let specs = Path::new(ROOT).join("tests/specs");
    let read = |name: &str| std::fs::read_to_string(specs.join(name)).expect("read the spec");
    let dir = Dir::new("many", "", &read("Provenance.cfg"));
    dir.write("Provenance.tla", &read("Provenance.tla"));
    let mut run = Command::new(env!("CARGO_BIN_EXE_tlala"));
    let run = run.current_dir(&dir.0).args(["check", "Provenance.tla", "--config", "T.cfg", "--metadir", "states", "--memory", "0"]);
    let (code, text) = said(&run.output().expect("run tlala"));
    assert!(code == Some(0) && counts(&text).contains("68,642 distinct"), "{text}");

    dir.write("T.tla", &SPEC.replace("====\n", "View == <<x, y, s>>\n====\n"));
    dir.write("T.cfg", &format!("{CONFIG}VIEW View\n"));
    let whole = counts(&dir.check(&[]).1);
    for more in [&["--memory", "1"][..], &["--memory", "1", "--coverage"]] {
        let (code, text) = dir.check(&[&["--metadir", "states"], more].concat());
        assert_eq!((code, counts(&text)), (Some(0), whole.clone()), "{more:?}");
    }
}
