//! `tlala trace`: runs written down as JSON lines, against a spec.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use tlala_trace::{Run, ToTla, Value};

/// Writes a spec, its config and runs to a folder of the test's own, and checks the runs.
fn trace(test: &str, spec: &str, config: &str, runs: &[&str]) -> (Option<i32>, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("trace-{test}"));
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
    std::fs::write(dir.join("T.cfg"), config).expect("write the config");
    let files: Vec<PathBuf> = (1..=runs.len()).map(|i| dir.join(format!("{i}.ndjson"))).collect();
    for (file, run) in files.iter().zip(runs) {
        std::fs::write(file, run).expect("write a run");
    }
    let out = tlala(&dir.join("T.tla"), &dir.join("T.cfg"), &files);
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    said(&out)
}

fn tlala(spec: &Path, config: &Path, runs: &[PathBuf]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_tlala")).arg("trace").arg(spec).args(runs).arg("--config").arg(config).output().expect("run tlala")
}

fn said(out: &Output) -> (Option<i32>, String) {
    (out.status.code(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

/// A counter that goes up by one or two or back to 0, with a history that a program wouldn't write down.
const COUNTER: &str = "---- MODULE T ----
EXTENDS Naturals, Sequences
CONSTANT Most
VARIABLES n, had
vars == <<n, had>>
Init == n \\in Nat /\\ n < 2 /\\ had = <<>>
Up(by) == n + by <= Most /\\ n' = n + by /\\ had' = Append(had, by)
Reset == n > 0 /\\ n' = 0 /\\ UNCHANGED had
Next == (\\E by \\in {1, 2} : Up(by)) \\/ Reset
Spec == Init /\\ [][Next]_vars
Small == n < 5
Short == Len(had) < 3
UpToTwo == [][n' <= n + 2]_vars
NotByTwo == [][n' # n + 2]_vars
Ends == <>(n = 0)
Never == n < 0
====
";
const CONFIG: &str = "SPECIFICATION Spec\nCONSTANT Most = 9\nINVARIANT Small\nPROPERTY UpToTwo\n";

#[test]
fn a_run_that_keeps_to_the_spec() {
    let run = "{\"n\": 1, \"had\": []}\n{\"n\": 3, \"had\": [2]}\n\n{\"n\": 3, \"had\": [2]}\r\n{\"n\": 0, \"had\": [2]}\n{\"had\": [2, 1], \"n\": 1}";
    let (code, said) = trace("keeps", COUNTER, CONFIG, &[run]);
    assert_eq!(code, Some(0), "{said}");
    assert!(said.contains("1.ndjson: it keeps to the spec: 5 states, 4 steps, 1 without a change."), "{said}");
    assert!(said.contains("Steps: Reset 1, Up 2."), "{said}");
    assert!(said.contains("Checked 1 invariant, 1 action property."), "{said}");
    assert!(!said.contains("says nothing about"), "{said}");
}

#[test]
fn a_step_that_the_spec_does_not_allow() {
    let (code, said) = trace("strays", COUNTER, CONFIG, &["{\"n\": 1, \"had\": []}\n{\"n\": 3, \"had\": [1]}\n"]);
    assert_eq!(code, Some(15), "{said}");
    for part in [
        "1.ndjson:2: Error: the spec allows no such step.",
        "The state before it, on line 1:\n/\\ n = 1\n/\\ had = <<>>\n",
        "What the run changes:\n/\\ n = 3\n/\\ had = <<1>>\n",
        "Closest to it is Up(by = 1), but for:\n/\\ n = 2\n",
    ] {
        assert!(said.contains(part), "no {part:?} in {said}");
    }
    let (code, said) = trace("strays-first", COUNTER, CONFIG, &["{\"n\": 2, \"had\": []}"]);
    assert_eq!(code, Some(15), "{said}");
    assert!(said.contains("1.ndjson:1: Error: the spec allows no such initial state.\n/\\ n = 2\n"), "{said}");
    // A value of another kind is no step, and no error either.
    let (code, said) = trace("strays-kind", COUNTER, CONFIG, &["{\"n\": 1, \"had\": []}\n{\"n\": \"3\", \"had\": [2]}\n"]);
    assert_eq!(code, Some(15), "{said}");
    let none = COUNTER.replace("Next == ", "Next == n > 99 /\\ n' = 0 /\\ UNCHANGED had\nOther == ");
    let (code, said) = trace("strays-none", &none, CONFIG, &["{\"n\": 1, \"had\": []}\n{\"n\": 0, \"had\": []}\n"]);
    assert_eq!(code, Some(15), "{said}");
    assert!(said.contains("The spec has no step from there."), "{said}");
}

/// A run without `had` stands for each history that leads to it: up by two is one step or none, never two.
#[test]
fn a_run_that_leaves_out_a_variable() {
    let (code, said) = trace("left-out", COUNTER, CONFIG, &["{\"n\": 0}\n{\"n\": 1}\n{\"n\": 3}\n{\"n\": 3}\n"]);
    assert_eq!(code, Some(0), "{said}");
    assert!(said.contains("It says nothing about had: any value that the spec allows was taken."), "{said}");
    // The history is gone on with: a third step up breaks `Short`, which reads only what isn't in the run.
    let config = format!("{CONFIG}INVARIANT Short\n");
    let (code, said) = trace("left-out-bad", COUNTER, &config, &["{\"n\": 0}\n{\"n\": 1}\n{\"n\": 2}\n{\"n\": 3}\n"]);
    assert_eq!(code, Some(12), "{said}");
    assert!(said.contains("1.ndjson:4: Error: Invariant Short is violated.\n/\\ n = 3\n/\\ had = <<1, 1, 1>>\n"), "{said}");
}

/// What the run leaves out can be several things at once, and only what comes later says which. A line that repeats the one
/// before may be a step that changes only what is left out.
#[test]
fn what_is_left_out_can_be_several_things() {
    let spec = "---- MODULE T ----
EXTENDS Naturals
VARIABLES shown, hidden
Init == shown = 0 /\\ hidden = 0
Pick == shown = 0 /\\ shown' = 1 /\\ hidden' \\in 1..3
Turn == shown = 1 /\\ hidden < 5 /\\ hidden' = hidden + 1 /\\ UNCHANGED shown
Show == shown = 1 /\\ shown' = 10 + hidden /\\ UNCHANGED hidden
Next == Pick \\/ Turn \\/ Show
Two == shown # 1 \\/ hidden = 2
====
";
    let config = "INIT Init\nNEXT Next\n";
    let run = |times: usize, last: usize| format!("{{\"shown\": 0}}\n{}{{\"shown\": {last}}}\n", "{\"shown\": 1}\n".repeat(times));
    let runs = [run(1, 13), run(1, 14), run(2, 14), run(2, 15), run(3, 15), run(9, 11)];
    let codes: Vec<_> = runs.iter().map(|r| trace("several", spec, config, &[r]).0).collect();
    assert_eq!(codes, [Some(0), Some(15), Some(0), Some(15), Some(0), Some(0)]);
    assert!(trace("several-said", spec, config, &[&runs[1]]).1.contains("that can be 3 states"));
    // An invariant is violated only if every state that the line can be breaks it.
    assert_eq!(trace("several-holds", spec, &format!("{config}INVARIANT Two\n"), &[&runs[0]]).0, Some(0));
}

#[test]
fn what_the_config_asks_for_is_checked() {
    let run = "{\"n\": 1, \"had\": []}\n{\"n\": 3, \"had\": [2]}\n{\"n\": 5, \"had\": [2, 2]}\n";
    let (code, said) = trace("invariant", COUNTER, CONFIG, &[run]);
    assert_eq!(code, Some(12), "{said}");
    assert!(said.contains("1.ndjson:3: Error: Invariant Small is violated.\n/\\ n = 5\n"), "{said}");
    let (code, said) = trace("property", COUNTER, "SPECIFICATION Spec\nCONSTANT Most = 9\nPROPERTY NotByTwo\n", &[run]);
    assert_eq!(code, Some(13), "{said}");
    assert!(said.contains("1.ndjson:2: Error: Action property NotByTwo is violated."), "{said}");
    // What bounds a search doesn't bound a run, and what is about its end isn't asked.
    let config = "SPECIFICATION Spec\nCONSTANT Most = 9\nCONSTRAINT Never\nACTION_CONSTRAINT Never\nPOSTCONDITION Never\nPROPERTY Ends\n";
    let (code, said) = trace("search", COUNTER, config, &[run]);
    assert_eq!(code, Some(0), "{said}");
    assert!(said.contains("note: `Ends` isn't checked") && said.contains("Checked no invariant and no property."), "{said}");
    let (code, said) = trace("assume", &COUNTER.replace("VARIABLES", "ASSUME Most > 9\nVARIABLES"), CONFIG, &[run]);
    assert_eq!(code, Some(10), "{said}");
}

#[test]
fn a_file_that_is_no_run() {
    for (run, code, part) in [
        ("", 16, "there is no state in it"),
        ("\n  \n", 16, "there is no state in it"),
        ("{\"n\": 1, \"had\": []}\n{\"n\": 3, \"ha", 1, "1.ndjson:2: this isn't JSON"),
        ("[1]", 1, "1.ndjson:1: this isn't a state"),
        ("{}", 1, "none of the spec's variables"),
        ("{\"n\": 1, \"hat\": []}", 1, "the spec has no variable `hat`: it has n, had"),
        ("{\"n\": 1}\n{\"n\": 1, \"had\": []}", 1, "1.ndjson:2: it has a value for `had`, and the first state has none"),
        ("{\"n\": 1, \"had\": []}\n{\"n\": 1}", 1, "1.ndjson:2: it has no value for `had`, and the first state has one"),
        ("{\"n\": 1, \"n\": 1, \"had\": []}", 1, "\"n\" is twice"),
    ] {
        let (is, said) = trace("no-run", COUNTER, CONFIG, &[run]);
        assert!(is == Some(code) && said.contains(part), "{run:?}: {is:?} {said}");
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs");
    let (code, said) = said(&tlala(&dir.join("Provenance.tla"), &dir.join("Provenance.cfg"), &[dir.join("none.ndjson")]));
    assert_eq!(code, Some(3), "{said}");
}

/// Each run is said of, and the highest exit code is the answer.
#[test]
fn several_runs() {
    let (code, said) = trace("runs", COUNTER, CONFIG, &["{\"n\": 5, \"had\": []}", "{\"n\": 1, \"had\": []}", ""]);
    assert_eq!(code, Some(16), "{said}");
    assert!(said.contains("1.ndjson:1: Error") && said.contains("2.ndjson: it keeps") && said.contains("3.ndjson: there is no"), "{said}");
}

#[test]
fn what_a_run_cannot_be_checked_against() {
    let run = &["{\"n\": 1, \"had\": []}"];
    let with = |def: &str| COUNTER.replace("Sequences\n", "Sequences, TLC\n").replace("Reset == ", def);
    for (spec, config, part) in [
        (with("Reset == TLCSet(1, n) /\\ "), CONFIG, "`TLCSet`"),
        (with("Reset == n = RandomElement({0, 1}) /\\ "), CONFIG, "at random"),
        (COUNTER.to_owned(), "CONSTANT Most = 9\n", "names no behavior"),
    ] {
        let (code, said) = trace("refused", &spec, config, run);
        assert!(code == Some(5) && said.contains(part), "{code:?} {said}");
    }
    let (code, said) = trace(
        "fault",
        &COUNTER.replace("Reset == ", "Reset == 1 \\div 0 = 1 /\\ "),
        CONFIG,
        &["{\"n\": 1, \"had\": []}\n{\"n\": 0, \"had\": []}"],
    );
    assert!(code == Some(5) && said.contains("1.ndjson:2: Error:"), "{code:?} {said}");
}

/// A run of mek's log against its spec, with the values that JSON has no way to write.
#[test]
fn a_run_of_a_target_spec() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs");
    let spec = std::fs::read_to_string(dir.join("Provenance.tla")).expect("the spec");
    let config = std::fs::read_to_string(dir.join("Provenance.cfg")).expect("the config").replace("MaxLog = 2", "MaxLog = 9");
    let spec = spec.replace("MODULE Provenance", "MODULE T");
    let model = |s: &str| format!("{{\"#model\": \"{s}\"}}");
    let sent = format!("{{\"#set\": [{{\"id\": {}, \"line\": {}}}]}}", model("r1"), model("a"));
    let entry = |rid: &str| format!("{{\"change\": {}, \"rid\": {}, \"line\": {}}}", model("c1"), model(rid), model("a"));
    let state = |sent: &str, log: &[String], wview: &[String], receipts: &str| {
        format!(
            "{{\"sent\": {sent}, \"log\": [{}], \"wview\": [{}], \"receipts\": {{\"#set\": [{receipts}]}}, \"rewrites\": 0}}\n",
            log.join(","),
            wview.join(",")
        )
    };
    let log = [entry("none"), entry("r1")];
    let receipt = format!("{{\"idx\": 2, \"entry\": {}}}", entry("r1"));
    let start =
        [state("{\"#set\": []}", &[], &[], ""), state(&sent, &[], &[], ""), state(&sent, &log[..1], &[], ""), state(&sent, &log, &[], "")];
    let good = format!("{}{}{}", start.concat(), state(&sent, &log, &log, ""), state(&sent, &log, &log, &receipt));
    let (code, said) = trace("mek", &spec, &config, &[&good]);
    assert_eq!(code, Some(0), "{said}");
    assert!(said.contains("Steps: Cosign 1, Issue 1, ProviderSends 1, Submit 2."), "{said}");
    assert!(said.contains("Checked 5 invariants, 1 action property."), "{said}");
    // A receipt before the witness cosigned the log.
    let (code, said) = trace("mek-early", &spec, &config, &[&format!("{}{}", start.concat(), state(&sent, &log, &[], &receipt))]);
    assert!(code == Some(15) && said.contains("1.ndjson:5: Error: the spec allows no such step."), "{code:?} {said}");
    // One response that backs two entries.
    let twice = [entry("none"), entry("r1"), entry("r1")];
    let (code, said) = trace("mek-twice", &spec, &config, &[&format!("{}{}", start.concat(), state(&sent, &twice, &[], ""))]);
    assert!(code == Some(15) && said.contains("1.ndjson:5:"), "{code:?} {said}");
}

/// A log that gives receipts, as mek's does in `Provenance.tla`. With `early`, it gives one before a witness has cosigned the log.
struct Log {
    sent: Vec<Value>,
    entries: Vec<Value>,
    cosigned: usize,
    receipts: Vec<Value>,
    early: bool,
}

impl Log {
    fn write(&self, run: &mut Run<Vec<u8>>) {
        let vars = [
            ("sent", Value::set(self.sent.iter().cloned())),
            ("log", self.entries.to_tla()),
            ("wview", self.entries[..self.cosigned].to_tla()),
            ("receipts", Value::set(self.receipts.iter().cloned())),
        ];
        run.state(&vars).expect("a state that can be written");
    }

    fn send(&mut self, id: &str, line: &str) {
        self.sent.push(Value::record([("id", Value::model(id)), ("line", Value::model(line))]));
    }

    fn submit(&mut self, id: &str, line: &str) {
        self.entries.push(Value::record([("change", Value::model("c1")), ("rid", Value::model(id)), ("line", Value::model(line))]));
    }

    fn receipt(&mut self, i: usize) {
        if i < self.cosigned || self.early {
            self.receipts.push(Value::record([("idx", (i + 1).to_tla()), ("entry", self.entries[i].clone())]));
        }
    }
}

/// What `tlala-trace` writes is what `tlala trace` reads, and finds the mistake of a program in. How much was rewritten isn't in the run.
#[test]
fn a_run_that_a_program_writes() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs");
    let spec = std::fs::read_to_string(dir.join("Provenance.tla")).expect("the spec").replace("MODULE Provenance", "MODULE T");
    let config = std::fs::read_to_string(dir.join("Provenance.cfg")).expect("the config");
    let run = |early| {
        let mut run = Run::new(Vec::new());
        let mut log = Log { sent: Vec::new(), entries: Vec::new(), cosigned: 0, receipts: Vec::new(), early };
        log.write(&mut run);
        log.send("r1", "a");
        log.write(&mut run);
        log.submit("r1", "a");
        log.write(&mut run);
        log.receipt(0);
        log.write(&mut run);
        log.cosigned = 1;
        log.write(&mut run);
        log.receipt(0);
        log.write(&mut run);
        String::from_utf8(run.into_inner()).expect("text")
    };
    let (code, said) = trace("written", &spec, &config, &[&run(false)]);
    assert_eq!(code, Some(0), "{said}");
    assert!(said.contains("6 states, 5 steps, 1 without a change") && said.contains("nothing about rewrites"), "{said}");
    let (code, said) = trace("written-early", &spec, &config, &[&run(true)]);
    assert!(code == Some(15) && said.contains("1.ndjson:4: Error: the spec allows no such step."), "{code:?} {said}");
}
