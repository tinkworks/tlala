//! `tlala check` with `--coverage`, `--dump`, `--dot`, `--continue` and `--difftrace`, against what TLC 1.7.4 says with its options
//! of the same names, which `compare/small.py` records in `tests/checks/reports/`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

/// Runs `tlala check` on a config of `tests/checks` or `tests/specs`.
fn check(config: &str, more: &[&str]) -> Output {
    let folder = ["tests/checks", "tests/specs"].map(|f| Path::new(ROOT).join(f)).into_iter().find(|f| f.join(config).exists());
    let folder = folder.unwrap_or_else(|| panic!("there is no {config}"));
    let spec = format!("{}.tla", config.split('.').next().expect("a name"));
    let mut run = Command::new(env!("CARGO_BIN_EXE_tlala"));
    run.current_dir(folder).args(["check", &spec, "--config", config]).args(more).output().expect("run tlala")
}

fn text(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

/// A folder of the test's own, empty.
fn folder(test: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("reports-{test}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("make the test directory");
    dir
}

/// The lines of a table of TLC's answers, by config.
fn recorded(table: &str) -> BTreeMap<String, Vec<Vec<String>>> {
    let path = Path::new(ROOT).join("tests/checks/reports").join(table);
    let text = std::fs::read_to_string(path).expect("read the answers");
    let mut all: BTreeMap<String, Vec<Vec<String>>> = BTreeMap::new();
    for line in text.lines().skip(1) {
        let mut row = line.split('\t').map(str::to_owned);
        all.entry(row.next().expect("a config")).or_default().push(row.collect());
    }
    assert!(!all.is_empty(), "{table} has no line");
    all
}

/// What `--coverage` says of the actions that TLC has: the line and the column, how often each was taken and its new states.
fn coverage(said: &str) -> BTreeSet<Vec<String>> {
    let table = said.lines().skip_while(|l| !l.starts_with("How often each action was taken")).skip(2);
    let rows = table.take_while(|l| l.starts_with(' ')).filter_map(|l| {
        let (counts, action) = l.split_at(29);
        // What is inside of an action, which TLC doesn't have.
        if action.starts_with(' ') {
            return None;
        }
        let mut row: Vec<String> = match action.rsplitn(3, ':').collect::<Vec<_>>()[..] {
            [column, line, _] => vec![line.to_owned(), column.to_owned()],
            _ => vec!["0".to_owned(); 2],
        };
        row.extend(counts.split_whitespace().map(|n| n.replace(',', "")));
        Some(row)
    });
    rows.collect()
}

#[test]
fn actions_are_taken_as_often_as_tlc_says() {
    for (config, rows) in recorded("coverage.tsv") {
        let said = text(&check(&config, &["--coverage"]));
        assert_eq!(coverage(&said), rows.into_iter().collect(), "{config}: {said}");
    }
}

/// A state on one line, its variables in the order of their names.
fn state<'l>(lines: impl Iterator<Item = &'l str>) -> String {
    let mut parts: Vec<&str> = lines.map(|l| l.strip_prefix("/\\ ").unwrap_or_else(|| panic!("{l}"))).collect();
    parts.sort_unstable();
    parts.join(" /\\ ")
}

/// The text of a label, a line for each of its lines.
fn unescaped(label: &str) -> String {
    let mut out = String::new();
    let mut chars = label.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => out.push(chars.next().map_or('\\', |c| if c == 'l' { '\n' } else { c })),
            c => out.push(c),
        }
    }
    out
}

#[test]
fn the_files_have_tlcs_states_and_steps() {
    let dir = folder("graphs");
    let (states, graph) = (dir.join("states.txt"), dir.join("states.dot"));
    for (config, rows) in recorded("graphs.tsv") {
        // Of the files of the check before, nothing is left.
        let (dump, dot) = (states.to_str().expect("a path"), graph.to_str().expect("a path"));
        let out = check(&config, &["--dump", dump, "--dot", dot]);
        // The graph is there whether or not a temporal property holds on it.
        let holds = !text(&out).contains("Error: Temporal property");
        assert_eq!(out.status.code(), Some(if holds { 0 } else { 13 }), "{config}: {}", text(&out));
        let read = |f: &Path| std::fs::read_to_string(f).expect("read what was written");
        let mut listed = BTreeMap::new();
        for (i, one) in read(&states).split_terminator("\n\n").enumerate() {
            let (head, lines) = one.split_once('\n').expect("a state");
            assert_eq!(head, format!("State {}:", i + 1), "{config}");
            listed.insert((i + 1).to_string(), state(lines.lines()));
        }
        let (mut found, mut nodes) = (BTreeSet::new(), 0);
        for line in read(&graph).lines().filter(|l| l.starts_with(|c: char| c.is_ascii_digit())) {
            let (what, rest) = line.split_once(" [label=\"").expect("a label");
            let (label, style) = rest.rsplit_once('"').expect("the label's end");
            if let Some((from, to)) = what.split_once(" -> ") {
                // `Set` is inside an `\E` that TLC doesn't take apart: it has the name of the definition around that.
                let name = if label == "Set" { "Next".to_owned() } else { unescaped(label) };
                let row = vec![listed[from].clone(), name, listed[to].clone()];
                assert!(found.insert(row), "{config}: twice: {line}");
                continue;
            }
            nodes += 1;
            assert_eq!(state(unescaped(label).lines()), listed[what], "{config}: {line}");
            if style.contains("filled") {
                found.insert(vec![String::new(), String::new(), listed[what].clone()]);
            }
        }
        assert_eq!(nodes, listed.len(), "{config}");
        assert_eq!(found, rows.into_iter().collect(), "{config}");
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// The parts of the output that each say what is wrong: its words, and the lines after them.
fn errors(said: &str) -> Vec<(&str, &str)> {
    said.split("Error: ").skip(1).map(|e| e.split_once('\n').expect("a line")).collect()
}

#[test]
fn a_check_that_goes_on_finds_what_tlc_finds_in_its_order() {
    for (config, rows) in recorded("continue.tsv") {
        let [row] = &rows[..] else { panic!("{config}: one line") };
        let out = check(&config, &["--continue"]);
        let said = text(&out);
        let found: Vec<String> = errors(&said)
            .into_iter()
            .map(|(what, after)| {
                let name = match what.split(' ').collect::<Vec<_>>()[..] {
                    ["Invariant" | "Property", name, ..] | ["Action", "property", name, ..] => name,
                    [kind, ..] => kind,
                    [] => "",
                };
                // TLC names the part of the property that is of the first state.
                let name = if what.contains("by the initial state") && what.starts_with("Property") { "Property" } else { name };
                format!("{name} {}", after.lines().filter(|l| l.starts_with("State ")).count())
            })
            .collect();
        let [exit, wanted] = &row[..] else { panic!("{config}: {row:?}") };
        assert_eq!(&found.join(", "), wanted, "{config}: {said}");
        // TLC exits 0 after errors that it went on from, and says that there is none.
        let first_is_a_step = wanted.starts_with("NeverBack");
        let code = if exit != "0" || wanted.is_empty() {
            exit
        } else if first_is_a_step {
            "13"
        } else {
            "12"
        };
        assert_eq!(out.status.code().map(|c| c.to_string()).as_deref(), Some(code), "{config}: {said}");
        assert_eq!(said.contains("No error has been found"), wanted.is_empty(), "{config}: {said}");
    }
}

#[test]
fn a_check_that_goes_on_says_how_often_each_was_wrong() {
    let said = text(&check("Reports.bad.cfg", &["--continue"]));
    assert!(said.contains("The check went on after errors. Violated: Flat 12 times, Low 6 times."), "{said}");
    let said = text(&check("Reports.live.cfg", &["--continue"]));
    assert!(said.contains("Violated: Low once."), "{said}");
}

#[test]
fn only_what_changes_is_shown_where_tlc_does_so() {
    for (config, rows) in recorded("difftrace.tsv") {
        let said = text(&check(&config, &["--difftrace"]));
        let states = said.split("State ").skip(1).filter(|s| s.contains('<'));
        let shown: Vec<String> = states
            .map(|s| {
                let lines = s.lines().skip(1).take_while(|l| !l.is_empty());
                let mut names: Vec<&str> = lines.filter_map(|l| l.strip_prefix("/\\ ")?.split(' ').next()).collect();
                names.sort_unstable();
                names.join(" ")
            })
            .collect();
        // TLC shows the last state whole if there are three or more. Here only what has changed is shown of that one too.
        let mut wanted: Vec<&str> = rows[0][0].split("; ").collect();
        if let [first, _, .., last] = &mut wanted[..]
            && last == first
        {
            *last = shown.last().expect("a state");
        }
        assert_eq!(shown, wanted, "{config}: {said}");
    }
}

/// TLC 1.7.4 counts steps again when it looks for them again: to show a counterexample (`Up` 4 times and 2 new), and with a
/// temporal property (4 initial states, `Climb` 5 times). Here the numbers add up to what the check generated and found.
#[test]
fn a_step_is_counted_once_where_tlc_counts_it_again() {
    for (config, action, counts, all) in [
        ("Reports.bad.cfg", "Up, Reports.tla:9:1", ["2", "2"], "5 states generated, 5 distinct"),
        ("Reports.live.cfg", "Climb, Reports.tla:28:1", ["3", "2"], "5 states generated, 4 distinct"),
        ("Reports.loop.cfg", "Climb, Reports.tla:28:1", ["3", "2"], "6 states generated, 4 distinct"),
        // Nine initial states are two, but for the names.
        ("Ranked.both.cfg", "Initial states", ["9", "2"], " states generated, "),
    ] {
        let said = text(&check(config, &["--coverage"]));
        let line = said.lines().find(|l| l.ends_with(action)).unwrap_or_else(|| panic!("{config}: {said}"));
        assert_eq!(line.split_whitespace().take(2).collect::<Vec<_>>(), counts, "{config}: {said}");
        assert!(said.contains(all), "{config}: {said}");
    }
}

/// An `\E` over a set that differs from state to state is one action to TLC: what is inside it is counted too.
#[test]
fn what_is_never_taken_is_named_inside_an_action_too() {
    let said = text(&check("Reports.cfg", &["--coverage"]));
    let line = |action: &str| said.lines().find(|l| l.ends_with(action)).unwrap_or_else(|| panic!("no {action}: {said}"));
    assert_eq!(line("Next, Reports.tla:26:12").split_whitespace().next(), Some("8"));
    assert!(line("    Set, Reports.tla:18:1").trim_start().starts_with("8 "), "{said}");
    assert!(line("    Lost, Reports.tla:19:1").trim_start().starts_with("0 "), "{said}");
    assert!(said.contains("\nNever taken: Dead, Lost.\n"), "{said}");
    // Where an error ends the check, what is left may be taken later.
    let said = text(&check("Reports.bad.cfg", &["--coverage"]));
    assert!(said.contains("\nNot taken up to there: ") && !said.contains("Never taken"), "{said}");
}

/// Checks a spec of `x` and `y` with `--coverage`: its definitions, a line each from line 5 on, and more of its config.
fn covered(test: &str, definitions: &str, config: &str, more: &[&str]) -> Output {
    let dir = folder(test);
    let spec = format!("---- MODULE T ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n{definitions}\n====\n");
    std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
    std::fs::write(dir.join("T.cfg"), format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{config}\n")).expect("write the config");
    let mut run = Command::new(env!("CARGO_BIN_EXE_tlala"));
    let out = run.current_dir(&dir).args(["check", "T.tla", "--coverage"]).args(more).output().expect("run tlala");
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    out
}

/// Wherever an action is, it is named if it is never taken: TLC's counts of expressions show it there.
#[test]
fn what_is_never_taken_is_named_in_every_part_of_an_action() {
    let actions = "Up == x' = x + 1 /\\ y' = y\nRst == x = 3 /\\ x' = 0 /\\ y' = y\nGhost == x = 9 /\\ x' = 0 /\\ y' = y";
    let forms = [
        ("and", "Next == x < 4 /\\ (Up \\/ Rst \\/ Ghost)"),
        ("if", "Next == IF x < 3 THEN Up ELSE (Rst \\/ Ghost)"),
        ("case", "Next == CASE x < 3 -> Up [] x = 3 -> Rst [] OTHER -> Ghost"),
        ("exists", "Next == \\E v \\in {x} : IF v < 3 THEN Up ELSE (Rst \\/ Ghost)"),
        ("let", "Next == x < 4 /\\ LET n == 3 IN (x < n /\\ Up) \\/ Rst \\/ Ghost"),
        ("deep", "Both == Rst \\/ Ghost\nNext == x < 4 /\\ (Up \\/ (y = 0 /\\ Both))"),
        ("recursive", "RECURSIVE Do(_)\nDo(n) == IF n = 0 THEN Up \\/ Rst \\/ Ghost ELSE Do(n - 1)\nNext == x < 4 /\\ Do(2)"),
    ];
    for (test, next) in forms {
        let said = text(&covered(test, &format!("{actions}\n{next}\nSmall == x < 5"), "CONSTRAINT Small", &[]));
        let row = |name: &str| {
            let line =
                said.lines().find(|l| l.contains(&format!(" {name}, T.tla:"))).unwrap_or_else(|| panic!("{test}: no {name}: {said}"));
            line.split_whitespace().next().expect("a number").to_owned()
        };
        assert_ne!(row("Up"), "0", "{test}: {said}");
        assert_eq!((row("Rst"), row("Ghost")), ("1".to_owned(), "0".to_owned()), "{test}: {said}");
        let never = said.lines().find(|l| l.starts_with("Never taken: ")).unwrap_or_else(|| panic!("{test}: {said}"));
        assert!(never.contains("Ghost") && !never.contains("Up") && !never.contains("Rst"), "{test}: {said}");
    }
    // A definition that uses itself has its parts once, however deep a step is in it.
    let next = forms[6].1;
    let said = text(&covered("once", &format!("{actions}\n{next}\nSmall == x < 5"), "CONSTRAINT Small", &[]));
    assert!(said.contains("\nNever taken: Ghost.\n") && said.matches(" Up, T.tla:").count() == 1, "{said}");
    // What has no name is told by its place.
    let next = "Next == x < 4 /\\ (\\/ x' = x + 1 /\\ y' = y\n                  \\/ x = 9 /\\ x' = 0 /\\ y' = y)";
    let said = text(&covered("unnamed", next, "", &[]));
    assert!(said.contains("\nNever taken: a part of Next (T.tla:6:22).\n"), "{said}");
}

/// Two definitions that one step goes through are both taken, and one that is gone through twice once.
#[test]
fn a_step_counts_for_all_that_it_goes_through() {
    let spec = "A == x < 2 /\\ x' = x + 1\nB == y' = 1 - y\nC == x = 7 /\\ y' = 0\nNext == A /\\ (B \\/ C)";
    let said = text(&covered("through", spec, "", &[]));
    for line in [
        " 2            2  Next, T.tla:8:1",
        " 2            2    A, T.tla:5:1",
        " 2            2    B, T.tla:6:1",
        " 0            0    C, T.tla:7:1",
    ] {
        assert!(said.contains(line), "{line}: {said}");
    }
    assert!(said.contains("\nNever taken: C.\n"), "{said}");
}

/// Checks a spec of `x` and `y` without `--coverage`: its definitions and more of its config.
fn checked(test: &str, definitions: &str, config: &str, more: &[&str]) -> Output {
    let dir = folder(test);
    let spec = format!("---- MODULE T ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n{definitions}\n====\n");
    std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
    std::fs::write(dir.join("T.cfg"), format!("INIT Init\nNEXT Next\n{config}\n")).expect("write the config");
    let mut run = Command::new(env!("CARGO_BIN_EXE_tlala"));
    let out = run.current_dir(&dir).args(["check", "T.tla"]).args(more).output().expect("run tlala");
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    out
}

/// Each check that passes names the actions that were never taken, in a line after all that TLC says too.
#[test]
fn a_pass_names_the_actions_that_were_never_taken() {
    let never = "Up == x' = (x + 1) % 4 /\\ y' = y\nNever == x = 5 /\\ x' = 6 /\\ y' = y\nLost(n) == x = n + 5 /\\ x' = n /\\ y' = y\n";
    let line = |out: &Output| text(out).lines().find(|l| l.starts_with("Never taken: ")).map(str::to_owned);
    for (test, next, config, said) in [
        ("plain", "Next == Up \\/ Never", "", Some("Never")),
        ("each", "Next == Up \\/ \\E n \\in 1..3 : Lost(n) \\/ Never", "", Some("Lost, Never")),
        ("within", "Next == \\E n \\in {x} : Up \\/ Lost(n)", "", Some("Lost")),
        // One that is taken for one value is taken, and of several in one that never is that one is named.
        ("one", "Go(n) == x = n /\\ x' = 0 /\\ y' = y\nNext == Up \\/ Go(3) \\/ Go(9)", "", None),
        ("outer", "Both == Never \\/ Lost(1)\nNext == Up \\/ Both", "", Some("Both")),
        ("view", "Next == Up \\/ Never\nSeen == x", "VIEW Seen", Some("Never")),
        ("register", "Put == x = 0 /\\ TLCSet(1, x) /\\ x' = 1 /\\ y' = y\nNext == Up \\/ Put \\/ Never", "", Some("Never")),
        // Worked out anew each time.
        ("random", "Draw == x = 0 /\\ x' = RandomElement(1..3) /\\ y' = y\nNext == Up \\/ Draw \\/ Never", "", Some("Never")),
        ("all", "Next == Up", "", None),
    ] {
        let out = checked(&format!("never-{test}"), &format!("{never}{next}"), config, &[]);
        assert_eq!(out.status.code(), Some(0), "{test}: {}", text(&out));
        assert_eq!(line(&out), said.map(|names| format!("Never taken: {names}. See --coverage.")), "{test}: {}", text(&out));
        let after = text(&out).lines().skip_while(|l| !l.starts_with("The depth of")).skip(1).count();
        assert_eq!(after, 1 + usize::from(said.is_some()), "{test}: {}", text(&out));
    }
    // What was taken before the end of a check that fails, or that goes on after an error, isn't all that could be.
    let broken = format!("{never}Next == Up \\/ Never\nLow == x < 2");
    for (more, test) in [(&[][..], "fails"), (&["--continue"], "goes-on")] {
        let out = checked(&format!("never-{test}"), &broken, "INVARIANT Low", more);
        assert_eq!((out.status.code(), line(&out)), (Some(12), None), "{test}: {}", text(&out));
    }
    let out = checked("never-stopped", &format!("{never}Next == (Up /\\ TLCSet(\"exit\", TRUE)) \\/ Never"), "", &[]);
    assert_eq!((out.status.code(), line(&out)), (Some(0), None), "{}", text(&out));
}

/// "Never" is said only where nothing was left to look at.
#[test]
fn what_was_not_taken_is_said_by_how_far_the_check_came() {
    let spec = "Up == x < 3 /\\ x' = x + 1 /\\ y' = y\nGhost == x = 9 /\\ x' = 0 /\\ y' = y\nNext == Up \\/ Ghost\nLow == x < 2\nEver == <>(x = 7)";
    let cut = text(&covered("cut", spec, "INVARIANT Low", &["--simulate", "5", "--seed", "1"]));
    assert!(cut.contains("\nNot taken up to there: Ghost.\n"), "{cut}");
    let whole = text(&covered("whole", spec, "", &["--simulate", "5", "--seed", "1"]));
    assert!(whole.contains("\nNever taken: Ghost.\n"), "{whole}");
    // A temporal property is asked once all states are there.
    let temporal = text(&covered("temporal", spec, "PROPERTY Ever", &[]));
    assert!(temporal.contains("Error: Temporal property Ever") && temporal.contains("\nNever taken: Ghost.\n"), "{temporal}");
}

#[test]
fn a_step_that_ends_the_check_with_an_error_was_taken() {
    let out = covered("fault", "Wrong == x' = \"a\" /\\ y' = 0\nNext == Wrong\nSmall == x < 3", "CONSTRAINT Small", &[]);
    let said = text(&out);
    assert_eq!(out.status.code(), Some(5), "{said}");
    let line = said.lines().find(|l| l.ends_with("  Wrong, T.tla:5:1")).unwrap_or_else(|| panic!("{said}"));
    assert_eq!(line.split_whitespace().take(2).collect::<Vec<_>>(), ["1", "0"], "{said}");
    assert!(!said.contains("Not taken up to there") && !said.contains("Never taken"), "{said}");
}

#[test]
fn a_simulation_counts_the_steps_that_tlc_counts() {
    // TLC 1.7.4: -simulate num=20 -depth 30 -seed 1 -coverage 1.
    let said = text(&check("Reports.cfg", &["--simulate", "20", "--depth", "30", "--seed", "1", "--coverage"]));
    let counts: Vec<&str> = said.lines().skip_while(|l| !l.contains("taken  action")).skip(1).take_while(|l| l.starts_with(' ')).collect();
    let found: BTreeMap<&str, &str> =
        counts.iter().filter_map(|l| l.trim_start().split_once("  ")).map(|(n, action)| (action, n)).collect();
    let taken = [
        ("Initial states", "2"),
        ("Up, Reports.tla:9:1", "232"),
        ("Down, Reports.tla:13:1", "162"),
        ("Dead, Reports.tla:14:1", "0"),
        ("a part of Both, Reports.tla:15:12", "73"),
        ("a part of Both, Reports.tla:16:12", "65"),
        ("Stay, Reports.tla:17:1", "17"),
        ("a part of Next, Reports.tla:24:12", "9"),
        ("a part of Next, Reports.tla:26:12", "42"),
        // These are inside the last one.
        ("  Set, Reports.tla:18:1", "42"),
        ("  Lost, Reports.tla:19:1", "0"),
    ];
    assert_eq!(found, taken.into(), "{said}");
}

#[test]
fn the_answer_is_the_same_with_any_threads() {
    let more = ["--coverage", "--continue", "--workers"];
    let without_time = |n: &str| {
        let said = text(&check("Reports.zero.cfg", &[&more[..], &[n]].concat()));
        said.lines().filter(|l| !l.starts_with("Finished in")).map(str::to_owned).collect::<Vec<_>>()
    };
    assert_eq!(without_time("1"), without_time("4"));
}

#[test]
fn a_file_that_is_read_or_cannot_be_written_is_an_error() {
    let dir = folder("files");
    let at = |name: &str| dir.join(name).to_str().expect("a path").to_owned();
    for name in ["Reports.tla", "Reports.cfg"] {
        std::fs::copy(Path::new(ROOT).join("tests/checks").join(name), at(name)).expect("copy the spec");
    }
    let run = |more: &[&str]| {
        let mut run = Command::new(env!("CARGO_BIN_EXE_tlala"));
        run.args(["check", &at("Reports.tla")]).args(more).output().expect("run tlala")
    };
    let before = std::fs::read(at("Reports.tla")).expect("read the spec");
    for more in [["--dump", &at("Reports.tla")], ["--dot", &at("Reports.cfg")]] {
        assert_eq!(run(&more).status.code(), Some(2), "{more:?}");
    }
    assert_eq!(std::fs::read(at("Reports.tla")).expect("read the spec"), before);
    assert_eq!(run(&["--dump", &at("both"), "--dot", &at("both")]).status.code(), Some(2));
    // A command line that is refused leaves the other file as it was.
    std::fs::write(at("keep"), "kept").expect("write a file");
    assert_eq!(run(&["--dump", &at("keep"), "--dot", &at("Reports.tla")]).status.code(), Some(2));
    assert_eq!(std::fs::read(at("keep")).expect("read the file"), b"kept");
    assert_eq!(run(&["--dump", &at("both"), "--dot", &at("./both")]).status.code(), Some(2));
    assert_eq!(run(&["--dump", &at("none/states")]).status.code(), Some(3));
    // A disk that is full.
    if Path::new("/dev/full").exists() {
        let out = run(&["--dump", "/dev/full"]);
        assert_eq!(out.status.code(), Some(3), "{}", text(&out));
        assert!(!text(&out).contains("No error has been found"), "{}", text(&out));
    }
    // Nothing is looked at, so there is nothing to say of it.
    std::fs::write(at("Reports.cfg"), "CONSTANT P = {p1}\n").expect("write the config");
    for more in [&["--coverage"][..], &["--continue"], &["--dump", &at("states")]] {
        assert_eq!(run(more).status.code(), Some(5), "{more:?}");
    }
    assert!(!Path::new(&at("states")).exists());
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

#[test]
fn what_asks_for_all_states_does_not_go_with_a_simulation() {
    for more in [&["--continue"][..], &["--dump", "x"], &["--dot", "x"]] {
        let out = check("Reports.cfg", &[&["--simulate", "1"], more].concat());
        assert_eq!(out.status.code(), Some(2), "{more:?}: {}", text(&out));
    }
}
