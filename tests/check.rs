//! `tlala check` against TLC 1.7.4's answers, which `compare/small.py` records in `tests/checks/`.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn checks() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/checks")
}

fn check(spec: &Path, config: &Path, more: &[&str]) -> Output {
    let mut run = Command::new(env!("CARGO_BIN_EXE_tlala"));
    // A spec that reads a file names it from the folder that the check runs in.
    if let Some(folder) = spec.parent().filter(|f| f.is_absolute()) {
        run.current_dir(folder);
    }
    let workers: &[_] = if more.contains(&"--workers") { &[] } else { &["--workers", "2"] };
    run.arg("check").arg(spec).arg("--config").arg(config).args(workers).args(more).output().expect("run tlala")
}

/// Writes a module and its config to a folder of the test's own, and checks it.
fn check_text(test: &str, spec: &str, config: &str) -> Output {
    check_texts(test, spec, config, &[])
}

/// The same with more modules next to it, each with its name.
fn check_texts(test: &str, spec: &str, config: &str, more: &[(&str, &str)]) -> Output {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("check-{test}"));
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let (tla, cfg) = (dir.join("T.tla"), dir.join("T.cfg"));
    std::fs::write(&tla, spec).expect("write the spec");
    std::fs::write(&cfg, config).expect("write the config");
    for (name, module) in more {
        std::fs::write(dir.join(format!("{name}.tla")), module).expect("write a module");
    }
    let out = check(&tla, &cfg, &[]);
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    out
}

fn text(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

/// The number before ` distinct states found`.
fn distinct(said: &str) -> Option<String> {
    let before = said.split(" distinct states found").next()?;
    Some(before.rsplit(' ').next()?.replace(',', ""))
}

fn trace(said: &str) -> usize {
    said.lines().filter(|l| l.starts_with("State ") && !l.ends_with(": Stuttering")).count()
}

/// The states that a counterexample shows, the line that says it stays in the last one included, as TLC
/// counts them.
fn shown(said: &str) -> usize {
    said.lines().filter(|l| l.starts_with("State ")).count()
}

/// Where an unnamed `INSTANCE` in a nested module has a name that is around it, the module doesn't have it for others:
/// TLC 1.7.4 says `Unknown operator`.
#[test]
fn a_nested_module_has_no_definition_of_what_is_around_it() {
    let spec = "---- MODULE T ----\nVARIABLE x\nTwo == 5\n---- MODULE Nested ----\nINSTANCE Inner\n====\nN == INSTANCE Nested\n\
                Init == x = N!Two\nNext == UNCHANGED x\n====\n";
    let inner = ("Inner", "---- MODULE Inner ----\nTwo == 2\n====\n");
    let out = check_texts("around", spec, "INIT Init\nNEXT Next\n", &[inner]);
    let said = text(&out);
    assert_eq!(out.status.code(), Some(1), "{said}");
    assert!(said.contains("the module of `N` has no `Two`"), "{said}");
}

/// What TLC 1.7.4 gets by without, though a definition names it: `k` has no value, so TLC works the definition out before the
/// first state only where it doesn't take `k`, and then has the 7 of the config for `c` in the instance too. It is refused, as
/// the instance's 5 would be wrong.
#[test]
fn a_constant_without_a_value_that_may_not_be_taken_is_refused() {
    let forms = [
        "IF FALSE THEN k ELSE c",
        "LET y == k IN c",
        "LET f(a) == c IN f(k)",
        "Snd(k, c)",
        "<<c, FALSE /\\ k = 1>>",
        "<<c, TRUE \\/ k = 1>>",
        "<<c, FALSE => k = 1>>",
        "<<c, CASE TRUE -> 1 [] k = 2 -> 2>>",
        "<<c, [i \\in {} |-> k]>>",
        "<<c, {k : i \\in {}}>>",
        "<<c, \\A i \\in {} : k = i>>",
        "<<c, <<[i \\in {1} |-> k], 1>>[2]>>",
        "<<c, SelectSeq(<<>>, LAMBDA q : q = k)>>",
        // There is nothing at 3 to replace.
        "[<<1, c>> EXCEPT ![3] = k]",
        // TLC leaves a function that uses itself as it is written.
        "<<c, LET f[i \\in {0, 1}] == <<k, IF i = 0 THEN 0 ELSE f[i - 1]>> IN f>>",
        // What is bound isn't the definition of that name after it.
        "<<c, \\E i \\in {1} : i = 1>>\ni == k",
        "<<c, {<<i, j>> \\in {<<1, 2>>} : j = 2}>>\nj == k",
        "<<c, [i \\in {1} |-> i]>>\ni == k",
    ];
    // The definition is a function itself, over nothing with the config's `c`, or uses itself.
    let functions = ["D[i \\in 1..7 - c] == k + i", "D[i \\in 0..c] == IF i = k THEN 0 ELSE D[i + 1]"];
    let all = forms.iter().map(|form| format!("D == {form}")).chain(functions.map(String::from));
    let spec = "---- MODULE T ----\nEXTENDS A\nVARIABLE x\nZ == INSTANCE C WITH c <- 5, k <- 2\nInit == x = 2\nNext == UNCHANGED x\n\
                Show == Z!G = Z!G\n====\n";
    for form in all {
        let b = format!("---- MODULE B ----\nEXTENDS Integers, Sequences, A\nCONSTANT k\nSnd(a, b) == b\n{form}\n====\n");
        let more =
            [("A", "---- MODULE A ----\nCONSTANT c\n====\n"), ("B", b.as_str()), ("C", "---- MODULE C ----\nEXTENDS B\nG == D\n====\n")];
        let out = check_texts("may-not-take", spec, "INIT Init\nNEXT Next\nINVARIANT Show\nCONSTANT c = 7\n", &more);
        let said = text(&out);
        assert!(!out.status.success() && said.contains("`D` names a constant that the config gives no value"), "{form}: {said}");
    }
}

/// How much of the check is done, on levels large enough for several threads: with each `--workers` as with one, as only
/// one works then. What reads only the level or the time still has them all.
#[test]
fn how_much_is_done_does_not_depend_on_the_threads() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x \\in 0..999\nNext == x < 3000 /\\ x' = x + 1000\n\
                Under == TLCGet(\"distinct\") < 2500\nEnough == TLCGet(\"distinct\") >= 1700 => TLCSet(\"exit\", TRUE)\n\
                Deep == TLCGet(\"level\") < 9 /\\ TLCGet(\"duration\") < 1000\nLeft == TLCGet(\"queue\") = 1000\n====\n";
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("progress");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
    for (config, says, one) in [
        ("CONSTRAINT Under\n", "2,500 distinct states found", true),
        ("INVARIANT Enough\nPOSTCONDITION Left\n", "No error has been found up to there: 1,000 of the states found were left", true),
        ("INVARIANT Deep\n", "4,000 distinct states found", false),
    ] {
        for workers in ["1", "4"] {
            let config = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{config}");
            std::fs::write(dir.join("T.cfg"), &config).expect("write the config");
            let out = Command::new(env!("CARGO_BIN_EXE_tlala"))
                .arg("check")
                .arg(dir.join("T.tla"))
                .args(["--workers", workers])
                .output()
                .expect("run tlala");
            let said = text(&out);
            assert_eq!(out.status.code(), Some(0), "{config} {workers}: {said}");
            assert!(said.contains(says), "{config} {workers}: {said}");
            assert_eq!(said.contains("Model checking stopped by TLCSet(\"exit\", TRUE)"), config.contains("Enough"), "{said}");
            assert!(said.contains(&format!("with {} workers", if one { "1" } else { workers })), "{config} {workers}: {said}");
        }
    }
}

/// `TLCSet("pause", TRUE)` waits for a key each time that the search comes to it, and not where it shows what it found.
#[test]
fn a_check_waits_for_a_key() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("pause");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let spec = "---- MODULE T ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
                Next == x' = x + 1 /\\ TLCSet(\"pause\", TRUE)\nSmall == x < 2\n====\n";
    std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
    std::fs::write(dir.join("T.cfg"), "INIT Init\nNEXT Next\nINVARIANT Small\n").expect("write the config");
    let mut child = Command::new(env!("CARGO_BIN_EXE_tlala"))
        .arg("check")
        .arg(dir.join("T.tla"))
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("run tlala");
    let mut keys = child.stdin.take().expect("its input");
    let mut lines = std::io::BufRead::lines(std::io::BufReader::new(child.stdout.take().expect("its output")));
    let mut line = || lines.next().expect("a line").expect("text");
    for _ in 0..2 {
        assert_eq!(line(), "Press enter to resume model checking.");
        assert!(child.try_wait().expect("ask for its end").is_none(), "it waits");
        std::io::Write::write_all(&mut keys, b"\n").expect("press a key");
    }
    assert_eq!(line(), "Error: Invariant Small is violated.");
    let rest: Vec<String> = lines.map(|l| l.expect("text")).collect();
    assert!(!rest.iter().any(|l| l.starts_with("Press")), "{rest:?}");
    assert_eq!(child.wait().expect("wait for its end").code(), Some(12));
}

/// Every small spec: TLC's verdict and exit code, the distinct states of a pass, and the states of a
/// counterexample: to a temporal property at most TLC's, as several are as good.
#[test]
fn small_specs_have_tlcs_answers() {
    all_have_tlcs_answers(&checks());
}

/// The same with as few states in memory as can be: all others are looked for in files. Nothing of them is left after an answer.
#[test]
fn small_specs_have_tlcs_answers_with_their_states_on_disk() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("on-disk");
    let _ = std::fs::remove_dir_all(&dir);
    all_have_tlcs_answers_with(&checks(), &["--memory", "0", "--metadir", dir.to_str().expect("a path")]);
    let left: Vec<_> = std::fs::read_dir(&dir).expect("list the folder").map(|f| f.expect("a file").file_name()).collect();
    assert_eq!(left, ["lock"]);
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// What no TLC can check, `\EE` in the specification: the answers are Spot's, which `compare/hidden.py --record` writes.
#[test]
fn hidden_variables_have_spots_answers() {
    all_have_tlcs_answers(&checks().join("hidden"));
}

/// A target spec with one of its variables hidden has the states that TLC finds with it in sight.
#[test]
fn a_hidden_variable_of_a_target_spec_is_searched_like_any_other() {
    let specs = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs");
    let answers = std::fs::read_to_string(specs.join("expected.tsv")).expect("read the answers");
    for (name, hidden) in [("JobLease", "held"), ("Provenance", "receipts"), ("ModelSwap", "decisions")] {
        let module = std::fs::read_to_string(specs.join(format!("{name}.tla"))).expect("read the spec");
        let config = std::fs::read_to_string(specs.join(format!("{name}.cfg"))).expect("read the config");
        // The constants of the module, and its variables, with the comments on their lines left out.
        let declared = |keyword: &str| -> Vec<String> {
            let after = module.split(&format!("\n{keyword}\n")).nth(1).expect("the declarations");
            let lines = after.lines().take_while(|l| l.starts_with(' ') || l.is_empty());
            let code: String = lines.map(|l| l.split("\\*").next().unwrap_or_default()).collect();
            code.split(',').map(str::trim).filter(|n| !n.is_empty()).map(str::to_owned).collect()
        };
        let seen: Vec<_> = declared("VARIABLES").into_iter().filter(|v| v != hidden).collect();
        let constraint = match name {
            "JobLease" => "ClaimBound == lease <= MaxClaims\n",
            "Provenance" => "LogBound == Len(log) <= MaxLog\n",
            _ => "",
        };
        let wrapper = format!(
            "---- MODULE T ----\nEXTENDS Naturals, Sequences, FiniteSets\nCONSTANTS {}\nVARIABLES {}\nI({hidden}) == INSTANCE {name}\n\
             Spec == \\EE {hidden} : I({hidden})!Spec\n{constraint}====\n",
            declared("CONSTANTS").join(", "),
            seen.join(", "),
        );
        // Its constants and constraint, and nothing that asks about a variable.
        let asks = |l: &&str| l.starts_with("INVARIANT") || l.starts_with("PROPERTY");
        let config: String = config.lines().filter(|l| !asks(l)).flat_map(|l| [l, "\n"]).collect();
        let config = format!("{config}CHECK_DEADLOCK FALSE\n");
        let said = text(&check_texts(&format!("hidden-{name}"), &wrapper, &config, &[(name, &module)]));
        let row = answers.lines().find(|l| l.starts_with(&format!("{name}.cfg\t"))).expect("its answer");
        assert_eq!(distinct(&said).as_deref(), row.split('\t').nth(3), "{name}: {said}");
    }
}

/// Each way of a quantifier of temporal logic that isn't checked is refused, and says which it is.
#[test]
fn a_quantifier_that_is_not_checked_is_refused_by_name() {
    let module = |spec: &str, property: &str| {
        format!(
            "---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nA(h) == h = 0 /\\ [][h' = h]_<<x, h>>\n\
             Spec == {spec}\nProp == {property}\nView == x\n====\n"
        )
    };
    let plain = "Init /\\ [][Next]_x";
    let hidden = "\\EE h : h = 0 /\\ Init /\\ [][Next /\\ h' = h]_<<x, h>>";
    let shaped = "can't be checked yet";
    for (property, says) in [
        ("\\EE h : A(h)", "`\\EE h` in a property, which is refinement with hidden state, can't be checked yet"),
        ("\\EE h, k : A(h) /\\ A(k)", "`\\EE h, k` in a property"),
        ("\\EE h : \\EE k : A(h) /\\ A(k) /\\ WF_<<h, k>>(h' = k) /\\ [](k = 0) /\\ \\A i \\in {1} : SF_h(h' = i)", shaped),
        ("\\A i \\in {1, 2} : \\EE h : h = i /\\ [][h' = h]_h", shaped),
        ("(\\EE h : A(h)) => [](x = 0)", "`(\\EE h : A) => C` can't be checked yet"),
        ("\\AA h : A(h) => [](x = h)", "`\\AA h : A => C` can't be checked yet"),
        ("\\AA h : \\AA k : (A(h) /\\ A(k)) => [](h = k)", "`\\AA h : A => C` can't be checked yet"),
        ("[](\\EE h : A(h))", "`\\EE h` under `[]` can't be checked"),
        ("<>(\\EE h : A(h))", "`\\EE h` under `<>` can't be checked"),
        ("(\\EE h : A(h)) ~> (x = 0)", "`\\EE h` under `~>` can't be checked"),
        ("[]((\\EE h : A(h)) => x = 0)", "`\\EE h` under `[]` can't be checked"),
        ("~(\\EE h : A(h))", "`~` of `\\EE h` can't be checked"),
        ("~(\\AA h : A(h) => x = 0)", "`~` of `\\AA h` can't be checked"),
        ("(\\EE h : A(h)) \\/ <>(x = 1)", "`\\EE h` in a `\\/` with other formulas can't be checked"),
        ("(\\EE h : A(h)) <=> <>(x = 1)", "`\\EE h` in a `<=>` with other formulas"),
        ("\\E i \\in {1, 2} : \\EE h : A(h)", "`\\EE h` in a `\\E` with other formulas"),
        ("(\\AA h : A(h) => x = 0) => <>(x = 1)", "`\\AA h` to the left of `=>` can't be checked"),
        ("\\EE h : \\AA k : A(k) => h = k", "`\\AA` and `\\EE` one inside the other"),
        ("\\AA h : \\EE k : A(k)", "`\\AA` and `\\EE` one inside the other"),
        ("\\AA h : A(h) => \\EE k : A(k)", "can't be checked yet"),
        ("\\AA h : (\\EE k : A(k) /\\ \\AA m : A(m)) => x = 0", "`\\AA` and `\\EE` one inside the other"),
        ("\\EE h : A(h) /\\ []<>(h = x)", "what is under `\\EE h` isn't shaped like a specification"),
        ("\\AA h : h = x", "`\\AA h` can only be checked over `A => C`"),
        ("\\AA h : []<>(h = x) => x = 0", "`\\AA h` can only be checked over `A => C`"),
    ] {
        let config = "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
        // With the property alone, and with a specification that hides a variable of its own.
        for spec in [plain, hidden] {
            let out = check_text("quantified", &module(spec, property), config);
            let said = text(&out);
            assert_eq!(out.status.code(), Some(5), "{property}: {said}");
            assert!(said.contains(says) && !said.contains("No error"), "{property}: {said}");
        }
    }
    let spec_config = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n";
    let step = "[][Next /\\ h' = h]_<<x, h>>";
    for (spec, config, says) in [
        (format!("{plain} /\\ \\AA h : A(h)"), spec_config, "`\\AA` in a specification can't be checked"),
        (format!("{plain} /\\ \\EE h : \\AA k : h = k"), spec_config, "`\\AA` and `\\EE` one inside the other"),
        (format!("{plain} /\\ [](\\EE h : h = x)"), spec_config, "`\\EE h` under `[]` can't be checked"),
        (format!("{plain} /\\ ((\\EE h : h = x) \\/ x = 0)"), spec_config, "`\\EE h` in a `\\/`"),
        (
            format!("{plain} /\\ \\A i \\in {{1}} : \\EE h : A(h)"),
            spec_config,
            "`\\EE h` in a specification can only be checked as a conjunct of it",
        ),
        // Nothing says what `h` is after a step that leaves `x` as it is.
        ("\\EE h : h = 0 /\\ Init /\\ [][x' = h /\\ h' = h]_x".to_owned(), spec_config, "nothing says what `h` is after a step"),
        (format!("{plain} /\\ \\EE h : h = 0"), spec_config, "nothing says what `h` is after a step"),
        ("\\EE h : h = 0 /\\ Init /\\ [][x' = h /\\ h' = h]_<<x, {h}>>".to_owned(), spec_config, "nothing says what `h` is after a step"),
        // A visible one too: a step that leaves `h` as it is may give `x` any value.
        ("\\EE h : h = 0 /\\ Init /\\ [][h' = 1 - h /\\ x' = x]_h".to_owned(), spec_config, "nothing says what `x` is after a step"),
        ("\\EE h : h = 0 /\\ Init /\\ [][x' = 1]_<<x, h>>".to_owned(), spec_config, "says nothing about the variable `h`"),
        (format!("\\EE h : Init /\\ {step}"), spec_config, "says nothing about the variable `h`"),
        (
            format!("\\EE h : h = 0 /\\ Init /\\ {step}"),
            "SPECIFICATION Spec\nVIEW View\n",
            "the `VIEW` `View` can't be checked with `\\EE h`",
        ),
        (format!("\\EE h : h = 0 /\\ Init /\\ {step}"), "INIT Spec\nNEXT Next\n", "`\\EE` can only be checked as a conjunct"),
    ] {
        let out = check_text("quantified-spec", &module(&spec, "TRUE"), config);
        let said = text(&out);
        assert_eq!(out.status.code(), Some(5), "{spec}: {said}");
        assert!(said.contains(says) && !said.contains("No error"), "{spec}: {said}");
    }
}

/// Two hidden variables with one name are told apart in a counterexample.
#[test]
fn hidden_variables_with_one_name_are_shown_apart() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\n\
                A(g) == \\EE h : h = 1 /\\ g = 0 /\\ x = 0 /\\ [][x' = h /\\ g' = g /\\ h' = h]_<<x, g, h>>\n\
                Spec == \\EE h : A(h)\nSmall == x = 0\n====\n";
    let said = text(&check_text("hidden-names", spec, "SPECIFICATION Spec\nINVARIANT Small\n"));
    assert!(said.contains("/\\ h = 0") && said.contains("/\\ h_2 = 1"), "{said}");
}

/// With `\EE` in the specification, `SYMMETRY` is left unused, which is said, and a simulation and a run are refused.
#[test]
fn what_does_not_go_with_a_hidden_variable_is_said() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("hidden-and");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let spec = "---- MODULE T ----\nEXTENDS TLC\nCONSTANT C\nVARIABLE x\n\
                Spec == \\EE h : h \\in C /\\ x \\in C /\\ [][x' = h /\\ h' \\in C]_<<x, h>>\nSym == Permutations(C)\n====\n";
    std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
    std::fs::write(dir.join("T.cfg"), "SPECIFICATION Spec\nCONSTANT C = {a, b}\nSYMMETRY Sym\n").expect("write the config");
    std::fs::write(dir.join("run.ndjson"), "{\"x\": \"a\"}\n").expect("write the run");
    let (tla, cfg) = (dir.join("T.tla"), dir.join("T.cfg"));
    let out = check(&tla, &cfg, &[]);
    let said = text(&out);
    assert_eq!(out.status.code(), Some(0), "{said}");
    assert!(said.contains("`Sym` isn't used, as the specification has a `\\EE`") && said.contains("4 distinct states"), "{said}");
    let out = check(&tla, &cfg, &["--simulate", "10"]);
    assert_eq!(out.status.code(), Some(5), "{}", text(&out));
    assert!(text(&out).contains("`\\EE` can't be checked in a simulation yet"), "{}", text(&out));
    let mut trace = Command::new(env!("CARGO_BIN_EXE_tlala"));
    let out = trace.arg("trace").arg(&tla).arg(dir.join("run.ndjson")).output().expect("run tlala");
    assert_eq!(out.status.code(), Some(5), "{}", text(&out));
    assert!(text(&out).contains("a run of a spec with `\\EE` can't be checked yet"), "{}", text(&out));
}

/// What TLC 1.7.4 can't check: the answers are those of a newer TLC, which `compare/small.py --newer` records.
#[test]
fn newer_specs_have_a_newer_tlcs_answers() {
    all_have_tlcs_answers(&checks().join("newer"));
}

/// What `TLCGet("config")` says is of this run, and the rest of it is an error.
#[test]
fn the_config_of_the_run_is_what_the_command_line_says() {
    let spec = "---- MODULE T ----\nEXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\n\
                One == x = 0 /\\ TLCGet(\"config\").worker = 1\nWhere == x = 0 /\\ TLCGet(\"config\").install = \"\"\n====\n";
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-run");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
    for (is, workers, exit, says) in [
        ("One", "1", 0, "1 distinct states found"),
        ("One", "2", 12, "One is violated"),
        ("Where", "1", 5, "TLCGet(\"config\").install can't be checked"),
    ] {
        let cfg = dir.join("T.cfg");
        std::fs::write(&cfg, format!("INIT Init\nNEXT Next\nINVARIANT {is}\n")).expect("write the config");
        let out = Command::new(env!("CARGO_BIN_EXE_tlala"))
            .arg("check")
            .arg(dir.join("T.tla"))
            .arg("--config")
            .arg(&cfg)
            .args(["--workers", workers])
            .output()
            .expect("run tlala");
        let said = text(&out);
        assert_eq!(out.status.code(), Some(exit), "{is}: {said}");
        assert!(said.contains(says), "{is}: {said}");
    }
}

/// TLC 1.8 counts the steps of A as steps of `A \cdot B`, so it says that this has no deadlock.
#[test]
fn a_composition_whose_second_action_never_applies_is_a_deadlock() {
    let spec = "---- MODULE T ----\nVARIABLE x\nInit == x = 0\nNext == (x' = 1) \\cdot (x = 2 /\\ x' = 3)\n====\n";
    let out = check_texts("compose-deadlock", spec, "INIT Init\nNEXT Next\n", &[]);
    assert_eq!(out.status.code(), Some(11), "{}", text(&out));
}

/// Each formula with a `\cdot` against the same with its state in the middle written out: as a condition, in an `ENABLED` and
/// as the steps of `Next`, which must be those that the other allows. In the first ones, TLC (rev. 209da27) has too few steps
/// or fails: it asks what follows a `\cdot`, or a variable that has its next value before it, of the state in the middle, and
/// can't have a state in the middle for what an instance puts in place of its variables.
#[test]
fn a_composition_is_a_step_to_a_state_and_one_from_it() {
    let middle = |a: &str, b: &str| format!("(\\E m \\in 0..3, n \\in 0..1 : {a} /\\ {b})");
    let two = middle("W(x, y, m, n)", "W(m, n, x', y')");
    let odd = |is: &str| format!("({} /\\ {is})", middle("m = (x + 1) % 4 /\\ n = y", "x' = (m * m) % 4 /\\ y' = n"));
    for (is, means) in [
        ("(Turn \\cdot Turn) /\\ x < 2", format!("({two} /\\ x < 2)")),
        ("x' = 1 /\\ (Up \\cdot Square)", odd("x' = 1")),
        ("(Turn \\cdot Turn) /\\ (Turn \\cdot Turn)", two.clone()),
        ("\\A i \\in {1, 2} : Turn \\cdot Turn", two.clone()),
        ("(Turn \\cdot Turn) /\\ ~(Up \\cdot Square)", format!("({two} /\\ ~{})", odd("TRUE"))),
        ("LET d == x + y IN d < 9 /\\ (Turn \\cdot (d < 3 /\\ Turn)) /\\ d > 0", {
            format!("(x + y > 0 /\\ {})", middle("W(x, y, m, n)", "m + n < 3 /\\ W(m, n, x', y')"))
        }),
        // One that is a condition and a step in what uses itself.
        (
            "LET RECURSIVE R(_) R(k) == IF k = 0 THEN Up ELSE R(k - 1) \\cdot Square IN Turn /\\ ~R(1)",
            format!("(W(x, y, x', y') /\\ ~{})", odd("TRUE")),
        ),
        (
            "LET RECURSIVE R(_, _) R(k, e) == IF k = 0 THEN x' = e % 4 /\\ y' = y ELSE Up \\cdot R(k - 1, e + x) IN R(1, x * x)",
            middle("m = (x + 1) % 4 /\\ n = y", "x' = (m * m + m) % 4 /\\ y' = n"),
        ),
        ("(ENABLED (Up \\cdot (x = 3 /\\ Up))) /\\ Turn", "(x = 2 /\\ W(x, y, x', y'))".to_owned()),
        // A function that is first used in the second action has its domain of this state again after it, and in what is beside it.
        (
            "LET d == 0..x f[i \\in d] == IF i = 0 THEN 0 ELSE f[i - 1] + 1 \
             IN (Up \\cdot (f[0] = 0 /\\ x' = x)) /\\ y' = IF x + 1 \\in DOMAIN f THEN 1 ELSE 0",
            "(x' = (x + 1) % 4 /\\ y' = 0)".to_owned(),
        ),
        (
            "LET d == 0..x f[i \\in d] == IF i = 0 THEN 0 ELSE f[i - 1] + 1 \
             IN (Up \\cdot (f[0] = 0 /\\ Up)) \\/ (x' = x /\\ y' = IF x + 1 \\in DOMAIN f THEN 1 ELSE 0)",
            "((x' = (x + 2) % 4 /\\ y' = y) \\/ (x' = x /\\ y' = 0))".to_owned(),
        ),
    ] {
        let module = format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLES x, y\n\
             W(a, b, c, d) == c = (a + 1) % 4 /\\ d = b \\/ c = (a + 2) % 4 /\\ d = 1 - b\n\
             Turn == \\/ x' = (x + 1) % 4 /\\ y' = y\n        \\/ x' = (x + 2) % 4 /\\ y' = 1 - y\n\
             Up == x' = (x + 1) % 4 /\\ y' = y\nSquare == x' = (x * x) % 4 /\\ y' = y\n\
             Is == {is}\nMeans == {means}\nCan == ENABLED Is <=> ENABLED Means\n====\n"
        );
        let module = module.replace(
            "c = (a + 1) % 4 /\\ d = b \\/ c = (a + 2) % 4 /\\ d = 1 - b",
            "(c = (a + 1) % 4 /\\ d = b) \\/ (c = (a + 2) % 4 /\\ d = 1 - b)",
        );
        let alone = "EXTENDS M\nInit == x \\in 0..3 /\\ y \\in 0..1\nAny == x' \\in 0..3 /\\ y' \\in 0..1\n\
                     Same == [][Is <=> Means]_<<x, y>>\nSteps == [][Is]_<<x, y>>\nMeant == [][Means]_<<x, y>>\n";
        let instance = |with: &str| {
            format!(
                "EXTENDS Integers\nVARIABLES a, b\nI == INSTANCE M WITH {with}\nInit == a \\in 0..3 /\\ b \\in 0..1\n\
                 Any == a' \\in 0..3 /\\ b' \\in 0..1\nSame == [][I!Is <=> I!Means]_<<a, b>>\nCan == I!Can\n"
            )
        };
        for (spec, next, property) in [
            (alone.to_owned(), "Any", "Same"),
            (alone.to_owned(), "Is", "Meant"),
            (alone.to_owned(), "Means", "Steps"),
            (instance("x <- a, y <- b"), "Any", "Same"),
            (instance("x <- 3 - a, y <- b"), "Any", "Same"),
            (instance("x <- (a + b) % 4, y <- 1 - b"), "Any", "Same"),
            (instance("x <- a, y <- a % 2"), "Any", "Same"),
        ] {
            // An instance with expressions for its variables, in a step that uses itself: see below.
            if spec.contains("INSTANCE") && is.contains("RECURSIVE") {
                continue;
            }
            let config = format!("INIT Init\nNEXT {next}\nPROPERTY {property}\nINVARIANT Can\nCHECK_DEADLOCK FALSE\n");
            let out = check_texts("compose-means", &format!("---- MODULE T ----\n{spec}====\n"), &config, &[("M", &module)]);
            assert_eq!(out.status.code(), Some(0), "{is}, {next}: {spec}{}", text(&out));
        }
    }
}

/// What a `\cdot` can't be checked with is an error that names it, and not an answer.
#[test]
fn a_composition_that_is_not_checked_is_an_error() {
    for (next, says) in [
        ("A \\cdot B", ""),
        ("(x' = 1) \\cdot (x' = 2 /\\ y' = 0)", ""),
        ("(x' = 1) \\cdot B", "the variable `y` has no value yet"),
        ("(x' = 1) \\cdot (x' = 2 /\\ UNCHANGED y)", "the variable `y` has no value yet"),
        ("A \\cdot (x' = 1)", "T.tla:13:1: Next says nothing about the variable `y`"),
        ("~(A \\cdot B) /\\ B", "the step gives a variable no value before it"),
        ("Do(LAMBDA n : A \\cdot (x' = n % 3 /\\ y' = y), 1, 2)", ""),
        ("Do(LAMBDA n : A \\cdot (x' = n % 3 /\\ y' = y), 1, x)", "can't be given yet to an operator with a `\\cdot`"),
        ("Give(LAMBDA n : A \\cdot (x' = n % 3 /\\ y' = y), 1)", "can't be given yet to an operator with a `\\cdot`"),
        ("LET J(c) == INSTANCE N WITH v <- x IN J(1)!Two /\\ y' = y", ""),
        ("K!Up(1, x) /\\ x < 9 /\\ y' = y", ""),
        ("x' = 1 /\\ y' = y /\\ I!Up(1, x)", "in a `\\cdot` of an instance, in a step that uses itself"),
        ("x' = 1 /\\ y' = y /\\ (LET J(c) == INSTANCE N WITH v <- x IN ~J(1)!Up(1, x))", "a value from around a `\\cdot`"),
        ("x' = 1 /\\ y' = y /\\ I!Loop(1)", ""),
        ("I!Loop(1)", "used inside another one in its LET"),
    ] {
        let spec = format!(
            "---- MODULE T ----\nEXTENDS Integers, TLC\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nA == x' = x + 1 /\\ y' = y\n\
             B == x' = x % 3 /\\ y' = y\nI == INSTANCE N WITH v <- x + 1, c <- 0\nK == INSTANCE N WITH v <- x, c <- 0\n\
             RECURSIVE Do(_, _, _)\nDo(Op(_), k, n) == IF k > 0 THEN Do(Op, k - 1, n) ELSE Op(n)\n\
             RECURSIVE Give(_, _)\nGive(Op(_), k) == IF k > 0 THEN Give(LAMBDA n : Op(n + x), k - 1) ELSE Op(x)\n\
             Next == {next}\n====\n"
        );
        let module = "---- MODULE N ----\nEXTENDS Integers\nVARIABLE v\nCONSTANT c\n\
                      Two == (v' = v + 1) \\cdot (v' = (v + c) % 3)\n\
                      RECURSIVE Up(_, _)\nUp(k, n) == IF k = 0 THEN v' = n ELSE (v' = v + 1) \\cdot Up(k - 1, n)\n\
                      Loop(k) == LET RECURSIVE G(_) G(j) == IF j = 0 THEN v' = v ELSE (v' = v + 1) \\cdot G(j - 1) IN G(k)\n====\n";
        let out = check_texts("compose", &spec, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n", &[("N", module)]);
        let said = text(&out);
        assert_eq!(out.status.success(), says.is_empty(), "{next}: {said}");
        assert!(said.contains(says), "{next}: {said}");
    }
}

/// An argument with primes that an operator given at run time asks about with an `ENABLED` is an error that says so, and not an
/// answer. So is one that is asked for a next value that nothing has given yet.
#[test]
fn an_argument_that_an_enabled_can_not_ask_about_is_an_error() {
    for (holds, says) in [
        ("Give(Can, x' = 5, 2)", "can't be given yet to an operator with a `\\cdot` or an `ENABLED`"),
        ("Give(LAMBDA A : ENABLED (A /\\ x' = 6), x' = 5, 2)", "can't be given yet to an operator with a `\\cdot` or an `ENABLED`"),
        ("Give(LAMBDA A : ~A, x' = 5, 2)", ""),
        ("Give(Can, x < 2, 2)", ""),
        ("Is(x', 2)", "`x'` has no value yet"),
    ] {
        let spec = format!(
            "---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nCan(A) == ENABLED A\n\
             RECURSIVE Give(_, _, _), Is(_, _)\nGive(Op(_), A, n) == IF n = 0 THEN Op(A) ELSE Give(Op, A, n - 1)\n\
             Is(v, n) == IF n = 0 THEN ENABLED (v = 5) ELSE Is(v, n - 1)\nHolds == [][{holds}]_x\n====\n"
        );
        let out = check_texts("asked", &spec, "INIT Init\nNEXT Next\nPROPERTY Holds\n", &[]);
        let said = text(&out);
        assert_eq!(out.status.code(), Some(if says.is_empty() { 0 } else { 5 }), "{holds}: {said}");
        assert!(said.contains(says), "{holds}: {said}");
    }
}

/// The modules of `tests/checks/newer/` that a spec can be given.
fn community(names: &[&str]) -> Vec<(String, String)> {
    let read = |name: &&str| std::fs::read_to_string(checks().join(format!("newer/{name}.tla"))).expect("read the module");
    names.iter().map(|name| ((*name).to_owned(), read(name))).collect()
}

const JAVAS: [&str; 7] = ["CBOR", "CSV", "GraphViz", "IOUtils", "Json", "Statistics", "SVG"];

/// Checks `spec` in an empty folder with the modules that have to do with files and what else TLC works out in Java, and gives
/// what is said and the files that are left, each with its bytes.
fn leaves(test: &str, spec: (&str, &str), config: &str, more: &[&str]) -> (Output, Vec<(String, Vec<u8>)>) {
    fn files(dir: &Path, all: &mut Vec<PathBuf>) {
        for f in std::fs::read_dir(dir).expect("list the folder") {
            let f = f.expect("list the folder").path();
            if f.is_dir() { files(&f, all) } else { all.push(f) }
        }
    }
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("leaves-{test}"));
    // One that failed left its files.
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let (tla, cfg) = (dir.join(format!("{}.tla", spec.0)), dir.join("T.cfg"));
    std::fs::write(&tla, spec.1).expect("write the spec");
    std::fs::write(&cfg, config).expect("write the config");
    for (name, module) in community(&JAVAS) {
        std::fs::write(dir.join(format!("{name}.tla")), module).expect("write a module");
    }
    let mut given = Vec::new();
    files(&dir, &mut given);
    let out = check(&tla, &cfg, more);
    let mut left = Vec::new();
    files(&dir, &mut left);
    left.retain(|f| !given.contains(f));
    left.sort();
    let named = |f: &PathBuf| f.strip_prefix(&dir).expect("it is in the folder").to_string_lossy().replace('\\', "/");
    let left = left.iter().map(|f| (named(f), std::fs::read(f).expect("read a file"))).collect();
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    (out, left)
}

/// A spec that only works out `e`.
fn only(e: &str) -> String {
    format!(
        "---- MODULE T ----\nEXTENDS Integers, Sequences, FiniteSets, TLC, {}\nCONSTANT m1\nASSUME PrintT(\"=\" \\o ToString({e}))\n====\n",
        JAVAS.join(", ")
    )
}

const ONE_MODEL_VALUE: &str = "CONSTANT m1 = m1\n";

/// What TLC works out in Java, and does with files and programs: each expression has its value, or is an error where it is one.
#[test]
fn what_only_java_works_out_has_tlcs_values() {
    let table = std::fs::read_to_string(checks().join("newer/values.tsv")).expect("read the values");
    let rows: Vec<(&str, &str)> = table.lines().filter(|l| !l.starts_with("# ")).filter_map(|l| l.split_once('\t')).collect();
    assert!(rows.len() > 150);
    std::thread::scope(|s| {
        for part in 0..4 {
            let rows = &rows;
            s.spawn(move || {
                for (e, v) in rows.iter().skip(part).step_by(4) {
                    let (out, _) = leaves(&format!("value{part}"), ("T", &only(e)), ONE_MODEL_VALUE, &["--allow-exec"]);
                    let said = text(&out);
                    if *v == "error" {
                        assert_eq!(out.status.code(), Some(5), "{e}: {said}");
                    } else {
                        let is = said.lines().find_map(|l| l.strip_prefix("\"=")?.strip_suffix('"'));
                        assert_eq!(is, Some(*v), "{e}: {said}");
                    }
                }
            });
        }
    });
}

/// What a spec writes is written as often and in the order as by TLC with one worker, and what runs a program runs it as often.
#[test]
fn a_check_leaves_tlcs_files() {
    let folder = checks().join("newer/writes");
    let read = |name: &str| std::fs::read_to_string(folder.join(name)).expect("read a file of the test");
    let (spec, table) = (read("Writes.tla"), read("expected.tsv"));
    let rows: Vec<Vec<&str>> = table.lines().skip(1).map(|l| l.split('\t').collect()).collect();
    let mut seen = 0;
    for f in std::fs::read_dir(&folder).expect("list the configs") {
        let f = f.expect("list the configs").path();
        if f.extension().is_none_or(|e| e != "cfg") {
            continue;
        }
        let name = f.file_name().expect("a name").to_string_lossy().into_owned();
        let (out, left) = leaves(&format!("files-{name}"), ("Writes", &spec), &read(&name), &["--allow-exec"]);
        let code = out.status.code().expect("an exit code").to_string();
        // Only what isn't ASCII, or ends a line, is written with a `\`.
        let shown = |bytes: &[u8]| {
            let each = |&b: &u8| match b {
                b'\n' => "\\n".to_owned(),
                b' '..=b'~' => char::from(b).to_string(),
                b => format!("\\x{b:02x}"),
            };
            bytes.iter().map(each).collect::<String>()
        };
        let is: Vec<_> = left.iter().map(|(f, bytes)| [name.clone(), code.clone(), f.clone(), shown(bytes)]).collect();
        let expected: Vec<_> = rows.iter().filter(|r| r[0] == name).collect();
        assert!(!expected.is_empty(), "{name} has no line in expected.tsv");
        assert_eq!(is, expected.iter().map(|r| r.as_slice()).collect::<Vec<_>>(), "{}", text(&out));
        seen += expected.len();
    }
    assert_eq!(seen, rows.len());
}

/// Where the answer isn't TLC's, as README says.
#[test]
fn what_java_works_out_otherwise_is_as_the_readme_says() {
    for (e, code, says) in [
        // The order of fields is that of `ToString`, and a value has one form however it is written.
        (r#"ToJson("b" :> 1 @@ "a" :> 2)"#, 0, r#"{"a":2,"b":1}"#),
        (r"ToJsonObject([i \in 1..2 |-> i])", 0, r#"{"0":1,"1":2}"#),
        (r#"ToJsonArray([i \in {"a"} |-> 1])"#, 5, "ToJsonArray of [a |-> 1]"),
        (
            "DotDiGraph([node |-> {7, 5}, edge |-> {<<7, 5>>}], LAMBDA v : v, LAMBDA e : <<e>>)",
            0,
            "digraph MyGraph {1[label=5];2[label=7];2->1[label=<<<<7, 5>>>>];}",
        ),
        ("NodesOfDirectedMultiGraph({1}, {}, <<>>)", 5, "a library of Java's"),
        (r#"IOSerialize(1, "f", FALSE)"#, 5, "IOSerialize writes a form of values that is TLC's own"),
        (r#"IODeserialize("f", FALSE)"#, 5, "IODeserialize reads a form of values that is TLC's own"),
        (r#"<<CSVWrite("a|b", <<>>, "f"), CSVRead(<<"a", "b">>, "|", "f")>>"#, 5, "a regular expression"),
        (r#"<<CSVWrite("ab", <<>>, "f"), CSVRead(<<"a", "b">>, "", "f")>>"#, 5, "an empty separator"),
        (r#"<<CSVWrite("a,b", <<>>, "f"), CSVRead(<<"c", "c">>, ",", "f")>>"#, 5, "two columns named \"c\""),
        (r#"Serialize(5, "f", [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<>>])"#, 5, "5 isn't a string"),
        (
            r#"Serialize("a", "f", [format |-> "TXT", charset |-> "UTF-16", openOptions |-> <<>>])"#,
            5,
            "the charset UTF-16 can't be used yet",
        ),
        (r#"IOExec([i \in 1..2 |-> "echo"]).stdout"#, 0, r#""echo\n""#),
    ] {
        let (out, _) = leaves("otherwise", ("T", &only(e)), ONE_MODEL_VALUE, &["--allow-exec"]);
        // A string in a string has more of these.
        let said = text(&out).replace("\\\\\\", "\\").replace("\\\"", "\"").replace("\\\\", "\\");
        assert_eq!(out.status.code(), Some(code), "{e}: {said}");
        assert!(said.contains(says), "{e}: {said}");
    }
}

const WRITES: &str = "---- MODULE T ----\nEXTENDS Integers, TLC, CSV, IOUtils, Json\nVARIABLE x\nInit == x = 0\n\
    Next == x < 3 /\\ x' = x + 1 /\\ CSVWrite(\"%s\", <<x>>, \"f\")\nSpec == Init /\\ [][Next]_x\nFair == Spec /\\ WF_x(Next)\n\
    View == x\nBelow == x < 2\nUp == <>(x > 0)\nLogged == []<>(CSVRecords(\"f\") >= 0)\nUnused == CSVWrite(\"u\", <<>>, \"u\")\n\
    Run == IOExec(<<\"touch\", \"ran\">>).exitValue = 0\nEnv == IOExec(<<\"sh\", \"-c\", \"echo $CARGO_PKG_NAME\">>).stdout = 1\n====\n";

/// A program is run only if the command line says so.
#[test]
fn a_program_is_run_only_if_it_may_be() {
    let config = "SPECIFICATION Spec\nINVARIANT Run\nCHECK_DEADLOCK FALSE\n";
    let (out, left) = leaves("exec", ("T", WRITES), config, &[]);
    assert_eq!(out.status.code(), Some(5), "{}", text(&out));
    assert!(text(&out).contains("may do so only with `--allow-exec`"), "{}", text(&out));
    assert!(left.is_empty(), "{left:?}");
    let (out, left) = leaves("exec", ("T", WRITES), config, &["--allow-exec"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    assert_eq!(left.iter().map(|f| f.0.as_str()).collect::<Vec<_>>(), ["f", "ran"]);
    // It has the environment, which may hold secrets: an error doesn't show what it says of that.
    let config = config.replace("Run", "Env");
    let (out, _) = leaves("exec", ("T", WRITES), &config, &["--allow-exec"]);
    assert_eq!(out.status.code(), Some(5), "{}", text(&out));
    assert!(text(&out).contains("(hidden IOEnv.") && !text(&out).contains("tlala\\n"), "{}", text(&out));
}

/// TLC writes once more what the steps of a counterexample write, and what a constant that nothing uses does. tlala doesn't.
#[test]
fn a_counterexample_writes_nothing_more() {
    let (out, left) = leaves("again", ("T", WRITES), "SPECIFICATION Spec\nINVARIANT Below\n", &[]);
    assert_eq!(out.status.code(), Some(12), "{}", text(&out));
    assert!(text(&out).contains("State 3: <Next>"), "{}", text(&out));
    assert_eq!(left, [("f".to_owned(), b"0\n1\n".to_vec())]);
}

/// A simulation writes and runs what its behaviors do, one worker after the other, and nothing more for the steps it shows.
#[test]
fn a_simulation_writes_what_its_behaviors_do() {
    let config = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n";
    let simulated = ["--simulate", "20", "--seed", "1", "--workers", "4"];
    let (out, left) = leaves("simulated", ("T", WRITES), config, &simulated);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    assert_eq!(left, [("f".to_owned(), b"0\n1\n2\n".repeat(4 * 20))]);
    let (out, left) = leaves("simulated", ("T", WRITES), &format!("{config}INVARIANT Below\n"), &["--simulate", "20"]);
    assert_eq!(out.status.code(), Some(12), "{}", text(&out));
    assert!(text(&out).contains("State 3: <Next>"), "{}", text(&out));
    assert_eq!(left, [("f".to_owned(), b"0\n1\n".to_vec())]);
    // A program is run only if the command line says so here too.
    let config = format!("{config}INVARIANT Run\n");
    let (out, left) = leaves("simulated", ("T", WRITES), &config, &simulated);
    assert_eq!(out.status.code(), Some(5), "{}", text(&out));
    assert!(text(&out).contains("may do so only with `--allow-exec`"), "{}", text(&out));
    assert!(left.is_empty(), "{left:?}");
    let (out, left) = leaves("simulated", ("T", WRITES), &config, &["--simulate", "2", "--allow-exec"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    assert_eq!(left.iter().map(|f| f.0.as_str()).collect::<Vec<_>>(), ["f", "ran"]);
}

/// What TLC asks more often than it says, or in an order that it doesn't say.
#[test]
fn files_where_the_order_is_not_said_are_refused() {
    for (config, says) in [
        ("SPECIFICATION Fair\nPROPERTY Up\n", "fairness that writes files"),
        ("SPECIFICATION Spec\nPROPERTY Logged\n", "a temporal property or fairness that writes files, runs programs, or reads"),
        ("SPECIFICATION Spec\nVIEW View\nPROPERTY Up\n", "a temporal property and a `VIEW` in a spec that writes files"),
    ] {
        let (out, left) = leaves("refused", ("T", WRITES), config, &["--allow-exec"]);
        assert_eq!(out.status.code(), Some(5), "{config}: {}", text(&out));
        assert!(text(&out).contains(says), "{config}: {}", text(&out));
        assert!(left.is_empty(), "{config}: {left:?}");
    }
}

/// Only what is used counts: a spec that names what writes, or has an operator of its own with such a name, isn't one that writes.
#[test]
fn a_writer_that_nothing_uses_changes_nothing() {
    let spec = "---- MODULE T ----\nEXTENDS Integers, TLC, CSV, Json\nVARIABLE x\nSerialize(a) == a\nUnused == JsonSerialize(\"u\", <<x>>)\n\
        Lines == CSVRecords(\"none\")\nInit == x = Lines\nNext == x < Lines + 3 /\\ x' = Serialize(x) + 1\n\
        Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nUp == <>(x > Lines)\nShown == PrintT(\"once\")\n====\n";
    for config in ["SPECIFICATION Spec\nPROPERTY Up\n", "SPECIFICATION Spec\nVIEW x\nINVARIANT Shown\n"] {
        // A line of a config names a definition.
        let (spec, config) = (spec.replace("Up ==", "View == x\nUp =="), config.replace("VIEW x", "VIEW View"));
        let (out, left) = leaves("unused", ("T", &spec), &format!("{config}CHECK_DEADLOCK FALSE\n"), &[]);
        assert_eq!(out.status.code(), Some(0), "{config}: {}", text(&out));
        assert!(left.is_empty(), "{config}: {left:?}");
        // What is worked out to see what is used says nothing.
        let without = spec.replace("Unused == JsonSerialize(\"u\", <<x>>)\n", "").replace("Serialize", "Same");
        let (plain, _) = leaves("unused", ("T", &without), &format!("{config}CHECK_DEADLOCK FALSE\n"), &[]);
        let shown = |out: &Output| text(out).matches("once").count();
        assert_eq!(shown(&out), shown(&plain), "{}", text(&out));
    }
}

/// The steps of a counterexample have their names and are steps, and what they run isn't run once more.
#[test]
fn a_counterexample_knows_what_its_programs_said() {
    let spec = "---- MODULE T ----\nEXTENDS Integers, Sequences, TLC, IOUtils\nCONSTANT P\nVARIABLES at, n\n\
        Runs(what) == IOExec(<<\"sh\", \"-c\", \"echo \" \\o what \\o \" >> ran\">>).exitValue = 0\nInit == at \\in P /\\ n = 0\n\
        Never == Runs(\"never\") /\\ n > 9 /\\ UNCHANGED <<at, n>>\nMove == Runs(\"move\") /\\ at' \\in P \\ {at} /\\ n' = n + 1\n\
        Next == Never \\/ Move\nLow == n < 2\nSame == Permutations(P)\n====\n";
    let config = "INIT Init\nNEXT Next\nINVARIANT Low\nCONSTANTS\n a = a\n b = b\n P = {a, b}\n";
    for (more, runs) in [("", 3), ("SYMMETRY Same\n", 2)] {
        let (out, left) = leaves("said", ("T", spec), &format!("{config}{more}"), &["--allow-exec"]);
        let said = text(&out);
        assert_eq!(out.status.code(), Some(12), "{said}");
        assert_eq!(said.matches(": <Move>").count(), 2, "{said}");
        let at: Vec<&str> = said.lines().filter_map(|l| l.strip_prefix("/\\ at = ")).collect();
        assert!(at.len() == 3 && at[0] != at[1] && at[1] != at[2], "{said}");
        // Once for each state that a step is looked for from, up to the one that breaks the invariant.
        let ran = String::from_utf8_lossy(&left[0].1).lines().filter(|l| *l == "move").count();
        assert_eq!(ran, runs, "{said}");
    }
}

/// With a `SYMMETRY` a program is given only the names of the state that stands for the others. A step from another of them can't be
/// worked out once more, and that is said.
#[test]
fn a_step_whose_program_was_given_another_name_is_said_to_be_lost() {
    let spec = "---- MODULE T ----\nEXTENDS Integers, TLC, IOUtils\nCONSTANT P\nVARIABLES at, n\n\
        Init == at \\in P /\\ n = 0\nMove == IOExec(<<\"echo\", ToString(at)>>).exitValue = 0 /\\ at' \\in P \\ {at} /\\ n' = n + 1\n\
        Low == n < 2\nSame == Permutations(P)\n====\n";
    let config = "INIT Init\nNEXT Move\nINVARIANT Low\nCONSTANTS\n a = a\n b = b\n P = {a, b}\n";
    for (more, actions, lost) in [("", ["Move", "Move"], false), ("SYMMETRY Same\n", ["Move", "Next"], true)] {
        let (out, _) = leaves("lost", ("T", spec), &format!("{config}{more}"), &["--allow-exec"]);
        let said = text(&out);
        assert_eq!(out.status.code(), Some(12), "{said}");
        let shown: Vec<&str> = said.lines().filter_map(|l| l.strip_prefix("State ")?.split_once(": ").map(|s| s.1)).collect();
        assert_eq!(shown, ["<Initial predicate>".to_owned(), format!("<{}>", actions[0]), format!("<{}>", actions[1])], "{said}");
        assert_eq!(said.contains("couldn't be worked out once more, to name their actions: to state 3."), lost, "{said}");
    }
}

/// Where the text of a definition is another than that of the `CommunityModules`, it is what counts.
#[test]
fn a_json_module_with_another_text_is_what_it_says() {
    let module = "---- MODULE Json ----\nToJson(value) == \"mine\"\n====\n";
    let out = check_texts("own-json", &format!("{HEAD}INSTANCE Json\nASSUME ToJson(1) = \"mine\"\n====\n"), "", &[("Json", module)]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
}

/// TLC prints the whole environment in such an error, and with it any secret there. `CARGO_PKG_NAME` is `tlala` here.
#[test]
fn an_error_does_not_show_what_the_environment_has() {
    let module = "---- MODULE IOUtils ----\nIOEnv == CHOOSE r \\in [STRING -> STRING] : TRUE\n====\n";
    let v = "IOEnv.CARGO_PKG_NAME";
    for (is, config) in [
        ("IOEnv.NOT_SET = \"a\"".to_owned(), "INVARIANT Is"),
        ("IOEnv + 1 = 2".to_owned(), "INVARIANT Is"),
        (format!("{v} + 1 = 2"), "INVARIANT Is"),
        (format!("[IOEnv EXCEPT !.a = 1].no = {v}"), "INVARIANT Is"),
        (format!("{{{v}}} + 1 = 2"), "INVARIANT Is"),
        (format!("Assert(FALSE, ToString({v}))"), "INVARIANT Is"),
        // Found before the spec is checked, as it is compiled.
        ("IOEnv".to_owned(), "INVARIANT Is"),
        (v.to_owned(), "CONSTRAINT Is"),
    ] {
        let spec =
            format!("---- MODULE T ----\nEXTENDS Integers, TLC, IOUtils\nVARIABLE x\nInit == x = 0\nNext == x' = x\nIs == {is}\n====\n");
        let out = check_texts("environment", &spec, &format!("INIT Init\nNEXT Next\n{config}\n"), &[("IOUtils", module)]);
        let said = text(&out);
        assert_eq!(out.status.code(), Some(5), "{is}: {said}");
        assert!(!said.contains("\\\"tlala") && !said.contains("\"tlala\""), "{is}: {said}");
    }
}

/// tlala's definitions are only for the text that the `CommunityModules` have: another module of the name says what it says.
#[test]
fn a_graphs_module_with_another_text_is_what_it_says() {
    let graphs = std::fs::read_to_string(checks().join("newer/Graphs.tla")).expect("read the module");
    let spec = "---- MODULE T ----\nEXTENDS Graphs\nVARIABLE x\nInit == x = AreConnectedIn(1, 1, [node |-> {1}, edge |-> {}])\n\
                Next == x' = x\nIs == x\n====\n";
    let (seq, holds) = ("Seq(G.node)", "(p[Len(p)] = n)");
    for (from, to, exit) in [
        ("", "", 0),
        (holds, "(p[Len(p)] = n)\\* the last one\n", 0),
        (seq, "{<<1>>}", 0),
        (seq, "{<<2>>}", 12),
        (holds, "(p[Len(p)] = n) /\\ m # n", 5),
        (holds, "(p[Len(p)] # n)", 5),
    ] {
        let out = check_texts("graphs", spec, "INIT Init\nNEXT Next\nINVARIANT Is\n", &[("Graphs", &graphs.replacen(from, to, 1))]);
        assert_eq!(out.status.code(), Some(exit), "{from}, {to}: {}", text(&out));
    }
}

/// Of the modules in one file, a later one is found where no file has its name, and its errors have their own line.
#[test]
fn a_later_module_of_the_file_is_the_last_that_is_looked_for() {
    let spec = |second: &str| {
        format!(
            "---- MODULE T ----\nEXTENDS Second\nVARIABLE x\nInit == x = second\nNext == x' = x\nIs == x = 1\n====\n\n\
             -----  MODULE Second ----\n{second}\n====\nnot TLA+\n"
        )
    };
    let config = "INIT Init\nNEXT Next\nINVARIANT Is\n";
    for (second, more, exit, says) in [
        ("second == 1", None, 0, "1 distinct states found"),
        ("second == 1", Some("---- MODULE Second ----\nsecond == 2\n====\n"), 12, "Is is violated"),
        ("second == == 1", None, 1, "T.tla:10:"),
        ("second == third", None, 1, "T.tla:10:"),
    ] {
        let more: Vec<_> = more.into_iter().map(|m| ("Second", m)).collect();
        let out = check_texts("later", &spec(second), config, &more);
        let said = text(&out);
        assert_eq!(out.status.code(), Some(exit), "{second}: {said}");
        assert!(said.contains(says), "{second}: {said}");
    }
    for (line, exit) in
        [("---- MODULE Second --", 4), ("--- MODULE Second ----", 4), ("  ---- MODULE Second ----", 4), ("----MODULE\tSecond----\r", 0)]
    {
        let spec = spec("second == 1").replace("-----  MODULE Second ----", line);
        let out = check_text("later-line", &spec, config);
        assert_eq!(out.status.code(), Some(exit), "{line}: {}", text(&out));
    }
}

/// The same for the specs that tlala is for, in tests/specs. Not here, as it takes seconds: reseetz's
/// `ReceiptProtocol`, and mek's `Provenance.deep.cfg` (compare/README.md).
#[test]
fn target_specs_have_tlcs_answers() {
    all_have_tlcs_answers(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs"));
}

/// Of the loops that break a property, the one nearest the start is shown, whatever the threads did: here
/// TLC goes up to the last, in 8 states.
#[test]
fn a_counterexample_takes_the_nearest_loop() {
    for workers in ["1", "2", "8"] {
        let mut run = Command::new(env!("CARGO_BIN_EXE_tlala"));
        run.arg("check").arg(checks().join("Loops.tla")).args(["--workers", workers]);
        let out = run.output().expect("run tlala");
        let said = text(&out);
        assert!(said.contains("Error: Temporal property Ends is violated."), "{said}");
        assert!(said.contains("Back to state 1.") && shown(&said) == 2, "{workers} workers: {said}");
    }
}

/// Staying in a state for ever is fair where no fair action can be taken, though that state is in a loop too: here in
/// the first state, and with `Leaves` in the second.
#[test]
fn a_counterexample_stays_in_a_state_if_that_is_shorter() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nStart == x = 0 /\\ x' = 1\nLeave == x = 1 /\\ x' = 2\n\
        Go == x > 1 /\\ x' = (x + 1) % 5\nNext == Start \\/ Leave \\/ Go\nSpec == Init /\\ [][Next]_x /\\ WF_x(Go)\n\
        Leaves == Spec /\\ WF_x(Start)\nEnds == <>(x = 9)\n====\n";
    for (name, lines) in [("Spec", 2), ("Leaves", 3)] {
        let said = same_by_any_threads(&format!("stays-{name}"), spec, &format!("SPECIFICATION {name}\nPROPERTY Ends\n"));
        assert!(said.contains("Error: Temporal property Ends is violated.") && shown(&said) == lines, "{name}: {said}");
        assert!(said.contains(&format!("State {lines}: Stuttering")), "{name}: {said}");
    }
}

/// A loop needn't take a fair action that can't be taken in it: here `Down`, which only 2 has, a state that the loop
/// could go through too.
#[test]
fn a_counterexample_leaves_out_what_its_loop_need_not_do() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nUp == x = 0 /\\ x' = 1\n\
        Turn == \\/ x = 0 /\\ x' = 2\n        \\/ x = 1 /\\ x' = 0\nDown == x = 2 /\\ x' \\in {0, 1}\nNext == Up \\/ Turn \\/ Down\n\
        Spec == Init /\\ [][Next]_x /\\ WF_x(Up) /\\ WF_x(Turn) /\\ SF_x(Down)\nEnds == <>(x = 9)\n====\n";
    let said = same_by_any_threads("leaves-out", spec, "SPECIFICATION Spec\nPROPERTY Ends\n");
    assert!(said.contains("Back to state 1.") && shown(&said) == 2, "{said}");
}

/// Two invariants break in the same level, in states that different threads come to: the one that the config
/// lists first is named, and the counts are the same, whatever the threads did. TLC with one worker names
/// the one it comes to first, `Early`, and with several either.
#[test]
fn what_is_wrong_is_named_the_same_by_any_threads() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
        Next == \\/ x = 0 /\\ x' \\in 1..600 /\\ y' = 0\n        \\/ x > 0 /\\ y = 0 /\\ y' = 1 /\\ x' = x\n\
        Late == ~(y = 1 /\\ x = 600)\nEarly == ~(y = 1 /\\ x = 1)\n====\n";
    let config = "INIT Init\nNEXT Next\nINVARIANTS Late Early\nCHECK_DEADLOCK FALSE\n";
    let said = same_by_any_threads("named", spec, config);
    assert!(said.contains("Error: Invariant Late is violated."), "{said}");
}

/// Of the errors in one level, the one where no step could be made is reported, as it is a state sooner, and of
/// others the first in the spec: here states 1 and 600 can't be worked out, by different threads.
#[test]
fn an_error_is_the_same_by_any_threads() {
    let spec = |step: &str, bad: &str| {
        format!(
            "---- MODULE T ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
             Next == \\/ x = 0 /\\ x' \\in 1..600 /\\ y' = 0\n        \\/ x > 0 /\\ y = 0 /\\ y' = ({step}) /\\ x' = x\n\
             Bad == y = 1 => {bad}\nSpec == Init /\\ [][Next]_<<x, y>>\nEnds == []<>Bad\n====\n"
        )
    };
    let two = "CASE x = 600 -> x < \"late\" [] x = 1 -> x < \"early\" [] OTHER -> TRUE";
    let config = "INIT Init\nNEXT Next\nINVARIANT Bad\nCHECK_DEADLOCK FALSE\n";
    let said = same_by_any_threads("error-step", &spec("IF x = 600 THEN x + \"step\" ELSE 1", "x # 1 \\/ x < \"early\""), config);
    assert!(said.contains("\"step\"") && trace(&said) == 2, "{said}");
    let said = same_by_any_threads("error-invariant", &spec("1", two), config);
    assert!(said.contains("\"late\"") && trace(&said) == 3, "{said}");
    let config = "SPECIFICATION Spec\nPROPERTY Ends\nCHECK_DEADLOCK FALSE\n";
    let said = same_by_any_threads("error-temporal", &spec("1", two), config);
    assert!(said.contains("\"late\""), "{said}");
}

/// What gives a variable no value is named with its place, and what to write if the variable stays as it is.
#[test]
fn what_says_nothing_about_a_variable_is_named() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
                Inc == x < 3 /\\ x' = x + 1 /\\ UNCHANGED y\nReset == x = 3 /\\ x' = 0\nNext == Inc \\/ Reset\n\
                Part == x = 0\nMove(i) == x' = i\nMoves == \\E i \\in 1..2 : Move(i)\nBoth == (Inc \\/ Reset) /\\ x < 9\n\
                Spec == Init /\\ [][Next]_<<x, y>>\nFirst == Part /\\ [][Next]_<<x, y>>\n\
                Halves == Part /\\ x < 9 /\\ [][Next]_<<x, y>>\nBare == Init /\\ [][x' = 1]_<<x, y>>\n\
                Whole(i) == x' = i /\\ y' = y\nMixed == \\E i \\in 1..2 : (i = 2 /\\ x' = 0) \\/ Whole(i)\n\
                Named == \\E i \\in 1..2 : (i = 2 /\\ x' = 5 /\\ y' = y) \\/ Whole(i)\nSmall == x < 5\n====\n";
    let step = "says nothing about the variable `y`: if it stays as it is, say `UNCHANGED y`";
    let first = "says nothing about the variable `y`: a first state has a value for each";
    for (config, says) in [
        ("SPECIFICATION Spec\n", format!("T.tla:6:1: Reset {step}\n")),
        ("INIT Init\nNEXT Next\n", format!("T.tla:6:1: Reset {step}\n")),
        ("INIT Init\nNEXT Moves\n", format!("T.tla:9:1: Move {step}\n")),
        ("INIT Init\nNEXT Both\n", format!("T.tla:11:1: Both {step}\n")),
        // What is done for 1 leaves no name for what is done for 2.
        ("INIT Init\nNEXT Mixed\n", format!("T.tla:17:1: Mixed {step}\n")),
        ("SPECIFICATION Bare\n", format!("T.tla:15:20: a step of Next {step}\n")),
        ("INIT Part\nNEXT Next\n", format!("T.tla:8:1: Part {first}\n")),
        ("SPECIFICATION First\n", format!("T.tla:8:1: Part {first}\n")),
        ("SPECIFICATION Halves\n", format!("T.tla:14:11: the initial predicate {first}\n")),
    ] {
        let out = check_text("says-nothing", spec, config);
        let said = text(&out);
        assert_eq!(out.status.code(), Some(5), "{config}: {said}");
        assert!(said.contains(&says), "{config}: {said}");
    }
    let said = text(&check_text("says-nothing", spec, "INIT Init\nNEXT Named\nINVARIANT Small\n"));
    assert!(said.contains("State 2: <Named>") && !said.contains("<Whole"), "{said}");
}

/// Two loops as near as each other, of 2 and of 3 states, that different threads come to first: the same one is
/// shown. Half of the 600 states before them step to one first, and half to the other; one thread alone comes to
/// the loop of 3 first, which isn't the one that is first by its values.
#[test]
fn of_equally_near_loops_the_same_is_shown_by_any_threads() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nFirst == (x - 1) \\div 64 % 2 = 1\n\
        Next == \\/ x = 0 /\\ x' \\in 1..600\n        \\/ x \\in 1..600 /\\ First /\\ x' = 1000\n\
        \u{20}       \\/ x \\in 1..600 /\\ x' = 2000\n        \\/ x \\in 1..600 /\\ ~First /\\ x' = 1000\n\
        \u{20}       \\/ x = 1000 /\\ x' = 1001\n        \\/ x = 1001 /\\ x' = 1000\n\
        \u{20}       \\/ x \\in {2000, 2001} /\\ x' = x + 1\n        \\/ x = 2002 /\\ x' = 2000\n\
        Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nEnds == <>(x = 5000)\n====\n";
    let said = same_by_any_threads("loops", spec, "SPECIFICATION Spec\nPROPERTY Ends\n");
    assert!(said.contains("Error: Temporal property Ends is violated.") && shown(&said) == 4, "{said}");
    assert!(said.contains("Back to state 3."), "{said}");
}

/// What `tlala check` says of a spec, which must be the same but for the time it took and the states on the way,
/// of which several are as good: what is wrong, the counts, and the states that are shown.
fn same_by_any_threads(test: &str, spec: &str, config: &str) -> String {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("check-{test}"));
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let (tla, cfg) = (dir.join("T.tla"), dir.join("T.cfg"));
    std::fs::write(&tla, spec).expect("write the spec");
    std::fs::write(&cfg, config).expect("write the config");
    let mut all: Vec<(String, Vec<String>)> = Vec::new();
    for workers in ["1", "2", "8", "8", "8", "8"] {
        let mut run = Command::new(env!("CARGO_BIN_EXE_tlala"));
        let out = run.arg("check").arg(&tla).args(["--workers", workers]).output().expect("run tlala");
        let said = text(&out);
        let mut what: Vec<String> = said.lines().filter(|l| l.starts_with("Error")).map(str::to_owned).collect();
        what.extend(said.lines().find_map(|l| Some(l.split_once(" distinct states found")?.0.to_owned())));
        what.push(shown(&said).to_string());
        assert!(what.len() == 3, "{workers} workers: {said}");
        all.push((said, what));
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    assert!(all.iter().all(|a| a.1 == all[0].1), "{all:?}");
    all.swap_remove(0).0
}

fn all_have_tlcs_answers(folder: &Path) {
    all_have_tlcs_answers_with(folder, &[]);
}

fn all_have_tlcs_answers_with(folder: &Path, more: &[&str]) {
    let table = std::fs::read_to_string(folder.join("expected.tsv")).expect("read the answers");
    let mut seen = 0;
    for line in table.lines().skip(1) {
        let row: Vec<&str> = line.split('\t').collect();
        let [config, exit, verdict, states, length] = row[..] else { panic!("{line}") };
        let spec = format!("{}.tla", config.split('.').next().expect("a name"));
        let out = check(&folder.join(spec), &folder.join(config), more);
        let said = text(&out);
        let code = out.status.code().expect("an exit code").to_string();
        let found = match verdict {
            "pass" => said.contains("No error has been found") && distinct(&said).as_deref() == Some(states),
            "deadlock" => said.contains("Deadlock reached") && trace(&said).to_string() == length,
            "action property" => said.contains("Error: Action property") && trace(&said).to_string() == length,
            "property at once" => said.contains("is violated by the initial state") && trace(&said).to_string() == length,
            "temporal property" => said.contains("Error: Temporal property") && shown(&said) <= length.parse().expect("a length"),
            "postcondition" => said.contains("Error: Postcondition"),
            // TLC has other codes for an error in evaluating, and for a config that names nothing.
            "error" if exit == "10" && !config.starts_with("After.") => said.contains("Error: assumption"),
            "error" => {
                assert_eq!(code, "5", "{config}: {said}");
                seen += 1;
                continue;
            }
            _ => {
                said.to_lowercase().contains(&format!("error: {} is violated", verdict.to_lowercase()))
                    && trace(&said).to_string() == length
            }
        };
        assert!(found && code == exit, "{line}, but tlala exits {code}: {said}");
        seen += 1;
    }
    let configs = std::fs::read_dir(folder)
        .expect("list the checks")
        .filter(|f| f.as_ref().is_ok_and(|f| f.path().extension().is_some_and(|e| e == "cfg")));
    assert_eq!(seen, configs.count(), "each config has a line in expected.tsv");
}

/// How many states a behavior has, but for those that are like the one before, which TLC leaves out.
fn moves(said: &str) -> usize {
    let states: Vec<Vec<&str>> = said.split("State ").skip(1).map(|s| s.lines().skip(1).take_while(|l| !l.is_empty()).collect()).collect();
    states.len() - states.windows(2).filter(|two| two[0] == two[1]).count()
}

/// Random behaviors with TLC's seeds: as many states are generated, and what is wrong is found after as many steps.
#[test]
fn simulations_have_tlcs_answers() {
    let table = std::fs::read_to_string(checks().join("simulate.tsv")).expect("read the answers");
    for line in table.lines().skip(1) {
        let row: Vec<&str> = line.split('\t').collect();
        let [config, behaviors, depth, seed, workers, exit, verdict, length, generated] = row[..] else { panic!("{line}") };
        let config = checks().join(config);
        let name = config.file_name().and_then(|n| n.to_str()).and_then(|n| n.split('.').next()).expect("a name");
        let more = ["--simulate", behaviors, "--depth", depth, "--seed", seed, "--workers", workers];
        let out = check(&config.with_file_name(format!("{name}.tla")), &config, &more);
        let said = text(&out);
        let found = match verdict {
            "pass" => {
                said.contains("No error has been found") && said.replace(',', "").contains(&format!("\n{generated} states generated"))
            }
            "deadlock" => said.contains("Deadlock reached") && moves(&said).to_string() == length,
            // Of several ways to break it, TLC shows one that needn't be the nearest.
            "temporal property" => said.contains("Error: Temporal property"),
            _ => {
                said.to_lowercase().contains(&format!("error: {} is violated", verdict.to_lowercase()))
                    && moves(&said).to_string() == length
            }
        };
        assert!(found && out.status.code().map(|c| c.to_string()).as_deref() == Some(exit), "{line}, but tlala says: {said}");
    }
    assert!(table.lines().count() > 60);
}

/// Runs a simulation of a module and its config in a folder of the test's own.
fn simulate_text(test: &str, spec: &str, config: &str, more: &[&str]) -> Output {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("simulate-{test}"));
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let (tla, cfg) = (dir.join("T.tla"), dir.join("T.cfg"));
    std::fs::write(&tla, format!("---- MODULE T ----\nEXTENDS Naturals, TLC\n{spec}====\n")).expect("write the spec");
    std::fs::write(&cfg, config).expect("write the config");
    let out = check(&tla, &cfg, more);
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    out
}

const COUNTS: &str = "VARIABLE x\nInit == x = 0\nNext == (x < 6 /\\ x' = x + 1) \\/ (x = 6 /\\ x' = 3)\n\
                      Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n";

/// Where a simulation answers other than TLC 1.7.4's, on purpose, and what it can't answer.
#[test]
fn what_a_simulation_says_otherwise_is_as_the_readme_says() {
    for (test, more, config, code, says) in [
        // TLC asks of each state what holds in the one before it, and finds this violated. Newer ones don't.
        ("settles", "P == <>[](x > 2)\n", "PROPERTY P\n", 0, "Checked 1 temporal property."),
        ("first", "P == x = 1\n", "PROPERTY P\n", 13, "Property P is violated by the initial state"),
        // To TLC all states are one with this.
        ("view", "V == 0 * x\nP == []<>(x = 0)\n", "VIEW V\nPROPERTY P\n", 13, "Temporal property P is violated"),
        ("exit", "Q == x < 3 \\/ TLCSet(\"exit\", TRUE)\n", "INVARIANT Q\n", 0, "Simulation stopped by TLCSet(\"exit\", TRUE)"),
        ("mode", "I == TLCGet(\"config\").mode = \"simulate\"\n", "INVARIANT I\n", 0, "Checked 1 invariant."),
        ("time", "I == TLCGet(\"duration\") < 1000\n", "INVARIANT I\n", 0, "Checked 1 invariant."),
        ("counts", "I == TLCGet(\"distinct\") > 0\n", "INVARIANT I\n", 5, "it is about a search of all states"),
        ("asked", "P == []<>(TLCGet(\"level\") > 0)\n", "PROPERTY P\n", 5, "can't be checked in a simulation"),
        ("post", "P == FALSE\n", "POSTCONDITION P\n", 0, "note: `P` isn't checked"),
    ] {
        let config = format!("SPECIFICATION Spec\n{config}");
        let out = simulate_text(test, &format!("{COUNTS}{more}"), &config, &["--simulate", "5", "--depth", "20", "--seed", "1"]);
        let said = text(&out);
        assert_eq!(out.status.code(), Some(code), "{test}: {said}");
        assert!(said.contains(says), "{test}: {said}");
    }
    for (test, spec, config, says) in [
        ("nothing", "VARIABLE x\nInit == x \\in {}\nNext == x' = x\n", "INIT Init\nNEXT Next\n", "there is no initial state"),
        ("nobehavior", "ASSUME 1 = 1\n", "", "names no behavior to simulate"),
    ] {
        let out = simulate_text(test, spec, config, &["--simulate", "5"]);
        assert_eq!(out.status.code(), Some(5), "{test}: {}", text(&out));
        assert!(text(&out).contains(says), "{test}: {}", text(&out));
    }
}

/// What it says to run again gives the same behavior, whichever of its threads is quicker.
#[test]
fn a_simulation_can_be_done_again() {
    let (spec, config) = (checks().join("Drawn.tla"), checks().join("Drawn.unlike.cfg"));
    let behavior = |more: &[&str]| {
        let out = check(&spec, &config, more);
        assert_eq!(out.status.code(), Some(12), "{}", text(&out));
        let said = text(&out);
        let again = said.lines().find_map(|l| l.strip_prefix("The same again: ")).expect("how to do it again").to_owned();
        (said.split(" states generated").next().and_then(|s| s.rsplit_once('\n')).expect("a behavior").0.to_owned(), again)
    };
    for workers in ["1", "4"] {
        let (first, again) = behavior(&["--simulate", "50", "--workers", workers]);
        let again: Vec<&str> = again.split(' ').collect();
        for _ in 0..3 {
            assert_eq!(behavior(&again).0, first, "{again:?}");
        }
    }
}

#[test]
fn a_depth_or_a_seed_is_only_for_a_simulation() {
    let (spec, config) = (checks().join("Drawn.tla"), checks().join("Drawn.ways.cfg"));
    for more in [&["--depth", "5"][..], &["--seed", "5"], &["--simulate", "0"], &["--simulate", "5", "--depth", "0"]] {
        assert_eq!(check(&spec, &config, more).status.code(), Some(2), "{more:?}");
    }
}

/// What README says `cargo t` holds tlala to is as many as the tables have: a new row there changes that sentence too.
#[test]
fn the_readme_counts_the_recorded_answers() {
    let rows = |table: &str| -> Vec<String> {
        let text = std::fs::read_to_string(checks().join(table)).expect("read the table");
        text.lines().filter(|l| !l.starts_with("# ")).map(str::to_owned).collect()
    };
    let values = rows("values.tsv");
    let errors = values.iter().filter(|l| l.ends_with("\terror")).count();
    // The first line of `expected.tsv` names its columns.
    let configs = rows("expected.tsv").len() - 1;
    let readme = Path::new(env!("CARGO_MANIFEST_DIR")).join("README.md");
    let readme = std::fs::read_to_string(readme).expect("read the README").replace(',', "");
    let readme = readme.split_whitespace().collect::<Vec<_>>().join(" ");
    for said in [
        format!("the value of {} expressions {errors} of them errors {configs} small configs in `tests/checks`", values.len()),
        format!("which of {} small modules it refuses for a name that is used twice", rows("names.tsv").len()),
        format!("which of {} for one that isn't known", rows("levels.tsv").len()),
    ] {
        assert!(readme.contains(&said), "README.md doesn't say (without commas): {said}");
    }
}

/// A name that is used twice is refused where TLC refuses it, as a syntax error, and taken where TLC takes it.
#[test]
fn names_are_refused_where_tlc_refuses_them() {
    let table = std::fs::read_to_string(checks().join("names.tsv")).expect("read the modules");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-names");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    for f in std::fs::read_dir(checks()).expect("list the checks").flatten() {
        if f.file_name().to_string_lossy().starts_with("Names") {
            std::fs::copy(f.path(), dir.join(f.file_name())).expect("copy a module");
        }
    }
    let mut seen = [0, 0];
    for line in table.lines().filter(|l| !l.starts_with("# ")) {
        let row: Vec<&str> = line.split('\t').collect();
        let [extends, units, answer] = row[..] else { panic!("{line}") };
        let units = units.replace(" ;; ", "\n");
        let spec = format!("---- MODULE T ----\nEXTENDS {extends}\nVARIABLE x\n{units}\nInit == x = 0\nNext == x' = x\n====\n");
        std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
        std::fs::write(dir.join("T.cfg"), "INIT Init\nNEXT Next\n").expect("write the config");
        let out = check(&dir.join("T.tla"), &dir.join("T.cfg"), &[]);
        let refused = answer == "refused";
        assert_eq!(out.status.code(), Some(i32::from(refused)), "{line}: {}", text(&out));
        seen[usize::from(refused)] += 1;
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    assert!(seen.iter().all(|&n| n > 25), "{seen:?}");
}

/// So is a name that isn't known, a wrong number of arguments, and an expression whose level doesn't fit.
#[test]
fn levels_are_refused_where_tlc_refuses_them() {
    let table = std::fs::read_to_string(checks().join("levels.tsv")).expect("read the modules");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-levels");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    for module in ["LevelsBelow.tla", "LevelsConstant.tla", "LevelsFacts.tla", "LevelsState.tla"] {
        std::fs::copy(checks().join(module), dir.join(module)).expect("copy a module");
    }
    std::fs::write(dir.join("T.cfg"), "INIT Init\nNEXT Next\n").expect("write the config");
    let mut seen = [0, 0];
    for line in table.lines().filter(|l| !l.starts_with("# ")) {
        let (units, answer) = line.split_once('\t').unwrap_or_else(|| panic!("{line}"));
        let units = units.replace(" ;; ", "\n");
        let spec = format!("{HEAD}CONSTANT C, K(_)\nVARIABLE x, y\n{units}\nInit == x = 0 /\\ y = 0\nNext == UNCHANGED <<x, y>>\n====\n");
        std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
        let out = check(&dir.join("T.tla"), &dir.join("T.cfg"), &[]);
        // The config leaves `C` without a value, so one that is taken isn't checked further.
        let refused = answer == "refused";
        assert_eq!(out.status.code() == Some(1), refused, "{line}: {}", text(&out));
        assert!(out.status.code().is_some_and(|c| c < 6), "{line}: {}", text(&out));
        seen[usize::from(refused)] += 1;
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    assert!(seen.iter().all(|&n| n > 150), "{seen:?}");
}

/// What is wrong in a proof, or with a part of a definition, is said with its place and its name.
#[test]
fn an_error_in_a_proof_or_a_part_says_where_and_what() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-proofs");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("T.cfg"), "INIT Init\nNEXT Next\n").expect("write the config");
    for (units, place, name) in [
        ("THEOREM TRUE\n<1>1. x = 0\n  <2> QED BY <1>2\n<1> QED", ":6:14: ", "`<1>2`"),
        ("THEOREM TRUE\n<1>1. USE x = 0\n<1> QED BY <1>1", ":6:12: ", "`<1>1`"),
        ("THEOREM TRUE\n<1> PICK k \\in {1} : k = j\n<1> QED", ":5:26: ", "`j`"),
        ("THEOREM TRUE\n<1> TAKE k \\in {1}\n<1> DEFINE k == 2\n<1> QED", ":6:12: ", "`k`"),
        ("A == x = 0 /\\ x = 1\nB == A!3", ":5:8: ", "`!3`"),
        ("A == L :: x = 0\nB == A!M", ":5:8: ", "`M`"),
    ] {
        let spec = format!("---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\n{units}\nInit == x = 0\nNext == x' = x\n====\n");
        std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
        let out = check(&dir.join("T.tla"), &dir.join("T.cfg"), &[]);
        let said = text(&out);
        assert_eq!(out.status.code(), Some(1), "{units}: {said}");
        assert!(said.contains(place) && said.contains(name), "{units}: {said}");
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// What README says SANY refuses in a proof and tlala doesn't: a name that may be from `TLAPS`, which tlala knows only by
/// name, and `@` after a step in parentheses, which the tree doesn't have.
#[test]
fn what_is_not_found_in_a_proof_yet_is_taken() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-proof-gaps");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("T.cfg"), "INIT Init\nNEXT Next\n").expect("write the config");
    for (extends, proof, code) in [
        ("TLAPS", "BY Unknown", 0),
        ("Naturals", "BY Unknown", 1),
        // A step is never from there.
        ("TLAPS", "<1> QED BY <1>1", 1),
        ("Naturals", "<1>1 (1 = 2)\n<1>2 @ = 3\n<1> QED", 0),
        ("Naturals", "<1>1 ~(1 = 2)\n<1>2 @ = 3\n<1> QED", 1),
    ] {
        let units = format!("EXTENDS {extends}\nVARIABLE x\nInit == x = 0\nNext == x' = x\nTHEOREM TRUE\n{proof}");
        std::fs::write(dir.join("T.tla"), format!("---- MODULE T ----\n{units}\n====\n")).expect("write the spec");
        let out = check(&dir.join("T.tla"), &dir.join("T.cfg"), &[]);
        assert_eq!(out.status.code(), Some(code), "{extends}, {proof}: {}", text(&out));
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// SANY loads no module that needs itself, directly or by way of others.
#[test]
fn modules_that_need_each_other_in_a_circle_are_refused() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-circle");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("T.cfg"), "INIT Init\nNEXT Next\n").expect("write the config");
    let module = |name: &str, units: &str| {
        std::fs::write(dir.join(format!("{name}.tla")), format!("---- MODULE {name} ----\n{units}\n====\n")).expect("write a module");
    };
    let init = "VARIABLE x\nInit == x = 0\nNext == UNCHANGED x";
    for (uses, a, b) in [
        ("EXTENDS A", "EXTENDS T", ""),
        ("EXTENDS A", "I == INSTANCE T", ""),
        ("I == INSTANCE A", "EXTENDS T", ""),
        ("EXTENDS A", "EXTENDS B", "EXTENDS A"),
        ("EXTENDS T", "", ""),
        ("D == LET I == INSTANCE A IN 1", "EXTENDS T", ""),
    ] {
        module("T", &format!("{uses}\n{init}"));
        module("A", a);
        module("B", b);
        let out = check(&dir.join("T.tla"), &dir.join("T.cfg"), &[]);
        assert_eq!(out.status.code(), Some(1), "{uses} {a} {b}: {}", text(&out));
        assert!(text(&out).contains("in a circle"), "{uses} {a} {b}: {}", text(&out));
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// A spec with the name of a standard module that it uses, itself or by way of others, needs itself. The codes are TLC
/// 1.7.4's answers: it refuses the first group with 150, as a circular dependency, and takes the second.
#[test]
fn a_spec_named_like_a_standard_module_that_it_uses_is_refused() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-like-standard");
    let init = "VARIABLE x\nInit == x = 0\nNext == x' = x";
    let nested = "---- MODULE Naturals ----\nQ == 1\n====";
    for (name, extends, units, other, used) in [
        ("Naturals", "EXTENDS Naturals", "", "", Some("Naturals")),
        ("Naturals", "EXTENDS Integers", "", "", Some("Integers")),
        ("Naturals", "EXTENDS Bags", "", "", Some("Bags")),
        ("Naturals", "", "I == INSTANCE Sequences", "", Some("Sequences")),
        ("Naturals", "", "F == LET I == INSTANCE Naturals IN 1", "", Some("Naturals")),
        ("Naturals", "", "---- MODULE N ----\nEXTENDS Integers\n====", "", Some("Integers")),
        ("Naturals", "EXTENDS Helper", "", "EXTENDS Integers", Some("Helper")),
        ("Naturals", "EXTENDS Naturals, Helper", "", nested, Some("Naturals")),
        ("Integers", "", "I == INSTANCE Reals", "", Some("Reals")),
        ("FiniteSets", "EXTENDS Naturals, Randomization", "", "", Some("Randomization")),
        ("TLC", "EXTENDS Bags", "", "", Some("Bags")),
        ("Naturals", "", "", "", None),
        ("Integers", "EXTENDS Naturals, TLC", "", "", None),
        ("FiniteSets", "EXTENDS Integers, Sequences", "I == INSTANCE Reals", "", None),
        ("TLC", "EXTENDS Randomization", "", "", None),
        // These are the nested one.
        ("Naturals", "EXTENDS Helper, Naturals", "I == INSTANCE Naturals", nested, None),
        ("Naturals", "", "---- MODULE Integers ----\nQ == 1\n====\nI == INSTANCE Integers", "", None),
    ] {
        // One that is left from another case would be found.
        _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("make the test directory");
        let module = |name: &str, units: &str| {
            std::fs::write(dir.join(format!("{name}.tla")), format!("---- MODULE {name} ----\n{units}\n====\n")).expect("write a module");
        };
        module(name, &format!("{extends}\n{init}\n{units}"));
        module("Helper", other);
        let config = dir.join("T.cfg");
        std::fs::write(&config, "INIT Init\nNEXT Next\n").expect("write the config");
        let out = check(&dir.join(format!("{name}.tla")), &config, &[]);
        let case = format!("{name}, {extends}, {units}, {other}: {}", text(&out));
        assert_eq!(out.status.code(), Some(i32::from(used.is_some())), "{case}");
        if let Some(used) = used {
            assert!(text(&out).contains(&format!("`{used}` and this module extend or instantiate each other in a circle")), "{case}");
            assert!(text(&out).contains(&format!("named like the standard module `{name}`")), "{case}");
        }
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// A nested module has a name of its own, also beside those that come with an `EXTENDS`, and is in scope only where that
/// is. TLC 1.7.4 refuses all but the last two with 150: "Multiply-defined module" for the first seven, and "Cannot find
/// source file" for the two after them. It takes a nested module for a file's only when it is done with that first, and is
/// done with what a module instantiates before what those nested in it do.
#[test]
fn a_nested_module_that_is_taken_or_out_of_scope_is_refused() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-inherited");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("T.cfg"), "INIT Init\nNEXT Next\n").expect("write the config");
    let nested = |name: &str, units: &str| format!("---- MODULE {name} ----\n{units}\n====\n");
    let module = |name: &str, units: &str| std::fs::write(dir.join(format!("{name}.tla")), nested(name, units)).expect("write a module");
    module("Outer", &nested("Nested", "Two == 2"));
    module("OfFile", &nested("File", "Two == 2"));
    module("File", "Two == 22");
    module("Lib", "L == INSTANCE File");
    let two = |name: &str| nested(name, "Two == 3");
    for (units, code, says) in [
        (format!("EXTENDS Outer\n{}", two("Nested")), 1, "there is a module `Nested` already"),
        (format!("EXTENDS Outer\n{}", nested("In", &two("Nested"))), 1, "there is a module `Nested` already"),
        (nested("In", &format!("EXTENDS Outer\n{}", two("Nested"))), 1, "there is a module `Nested` already"),
        ("EXTENDS Lib, OfFile".to_owned(), 1, "there is a module `File` already"),
        ("EXTENDS File, OfFile".to_owned(), 1, "there is a module `File` already"),
        (format!("EXTENDS Lib\n{}", nested("In", "EXTENDS OfFile")), 1, "there is a module `File` already"),
        (format!("{}B == INSTANCE Lib", nested("In", "A == INSTANCE OfFile")), 1, "there is a module `File` already"),
        ("M == INSTANCE Outer\nN == INSTANCE Nested".to_owned(), 4, "there is no `Nested.tla`"),
        (format!("{}N == INSTANCE Nested", nested("In", "EXTENDS Outer")), 4, "there is no `Nested.tla`"),
        ("EXTENDS OfFile, Lib".to_owned(), 0, ""),
        (format!("{}B == INSTANCE OfFile", nested("In", "A == INSTANCE Lib")), 0, ""),
    ] {
        module("T", &format!("{units}\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x"));
        let out = check(&dir.join("T.tla"), &dir.join("T.cfg"), &[]);
        assert_eq!(out.status.code(), Some(code), "{units}: {}", text(&out));
        assert!(text(&out).contains(says), "{units}: {}", text(&out));
    }
    // TLC finds one that is nested two deep only if there is a file of its name, which it then doesn't use: 2, not 3. The
    // README says so.
    module("Outer", &nested("Nested", &nested("Deep", "Two == 2")));
    let deep = format!(
        "{}M == INSTANCE In\nVARIABLE x\nInit == x = M!N!Two\nNext == UNCHANGED x\nKept == x = 2",
        nested("In", "EXTENDS Nested\nN == INSTANCE Deep")
    );
    module("T", &format!("EXTENDS Outer\n{deep}"));
    std::fs::write(dir.join("T.cfg"), "INIT Init\nNEXT Next\nINVARIANT Kept\n").expect("write the config");
    for file in [false, true] {
        if file {
            module("Deep", "Two == 3");
        }
        let out = check(&dir.join("T.tla"), &dir.join("T.cfg"), &[]);
        assert_eq!(out.status.code(), Some(0), "{file}: {}", text(&out));
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// TLC has 7 for `D` in each of these but the last, though the instance says 8, as no `INSTANCE` names the module that `D` is
/// in: one of a module beside it or around it in the file doesn't matter. In the last it has 8.
#[test]
fn a_constant_that_tlc_keeps_through_a_nested_module_is_refused() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-kept-nested");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let nested = |name: &str, units: &str| format!("---- MODULE {name} ----\n{units}\n====\n");
    let module = |name: &str, units: &str| std::fs::write(dir.join(format!("{name}.tla")), nested(name, units)).expect("write a module");
    std::fs::write(dir.join("T.cfg"), "CONSTANT K = 7\nINIT Init\nNEXT Next\nINVARIANT Is8\n").expect("write the config");
    let two = format!("CONSTANT K\nD == K\n{}", nested("Nested", "Two == D"));
    let user = format!("{two}{}", nested("User", "M == INSTANCE Nested"));
    let own = format!("{two}N == INSTANCE Nested");
    let beside = format!("CONSTANT K\n{}{}", nested("Nested", "D == K"), nested("Z", "EXTENDS Nested\nTwo == D"));
    for (outer, mid, spec, value, code) in [
        (&two, "N == INSTANCE Nested", "Mid", "P!N!Two", 5),
        (&user, "N == INSTANCE Nested", "Mid", "P!N!Two", 5),
        (&own, "", "Outer", "P!N!Two", 5),
        (&beside, "N == INSTANCE Z", "Mid", "P!N!Two", 5),
        (&user, "N == INSTANCE Nested", "Mid", "P!D", 0),
    ] {
        module("Outer", outer);
        module("Mid", &format!("EXTENDS Outer\n{mid}"));
        module(
            "T",
            &format!("EXTENDS {spec}\nP == INSTANCE Mid WITH K <- 8\nVARIABLE x\nInit == x = {value}\nNext == UNCHANGED x\nIs8 == x = 8"),
        );
        let out = check(&dir.join("T.tla"), &dir.join("T.cfg"), &[]);
        assert_eq!(out.status.code(), Some(code), "{outer}{mid}: {}", text(&out));
        let says = "`D` reads a constant that this instance has something else for";
        assert_eq!(text(&out).contains(says), code == 5, "{outer}{mid}: {}", text(&out));
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// TLC has `<<1, 7>>` for `E` here: the module that declares `c` is one that the spec extends, and no instance's.
#[test]
fn a_constant_that_tlc_keeps_is_refused_through_an_instance_with_arguments_too() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-kept-arguments");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let module = |name: &str, units: &str| {
        std::fs::write(dir.join(format!("{name}.tla")), format!("---- MODULE {name} ----\n{units}\n====\n")).expect("write a module");
    };
    module("A", "CONSTANT c\nD == c");
    module("B", "EXTENDS A\nE == <<D, c>>");
    std::fs::write(dir.join("T.cfg"), "CONSTANT c = 1\nINIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write the config");
    for (instance, used) in [("P(z) == INSTANCE B WITH c <- z", "P(7)!E"), ("P == INSTANCE B WITH c <- 7", "P!E")] {
        let spec = format!("EXTENDS A\nVARIABLE x\n{instance}\nInit == x = 2\nNext == UNCHANGED x\nInv == {used} = <<7, 7>>");
        module("T", &spec);
        let out = check(&dir.join("T.tla"), &dir.join("T.cfg"), &[]);
        assert_eq!(out.status.code(), Some(5), "{instance}: {}", text(&out));
        assert!(text(&out).contains("`D` reads a constant that this instance has something else for"), "{}", text(&out));
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// TLC has 1, the spec's value, for what has arguments or reads a variable here, though the instance says 5: it has
/// worked `P` out before the first state. What is worked out then itself has 5, as tlala has.
#[test]
fn what_reads_a_nested_definition_that_tlc_has_worked_out_is_refused() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-nested-arguments");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let lib = "---- MODULE A ----\nCONSTANT c\nVARIABLE x\n---- MODULE N ----\nP == c\nQ == P\nR(a) == P\nV == <<P, x>>\n====\nI == INSTANCE N\nD == I!Q\n====\n";
    std::fs::write(dir.join("A.tla"), lib).expect("write a module");
    std::fs::write(dir.join("T.cfg"), "CONSTANT c = 1\nINIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write the config");
    let z = "Z == INSTANCE A WITH c <- 5";
    for (units, inv, code) in [
        (z.to_string(), "<<Z!I!R(0), x>> = <<5, 2>>", 5),
        (z.to_string(), "Z!I!V = <<5, 2>>", 5),
        (z.to_string(), "<<Z!D, x>> = <<5, 2>>", 0),
        (format!("{z}\nF(a) == Z!I!R(a)"), "<<F(0), x>> = <<5, 2>>", 5),
        (format!("{z}\nG == <<Z!I!R(0), x>>"), "G = <<5, 2>>", 5),
        ("Y(p) == INSTANCE A WITH c <- p".to_string(), "<<Y(5)!I!Q, x>> = <<5, 2>>", 5),
        ("H == LET L == INSTANCE A WITH c <- 5 IN <<L!I!R(0), x>>".to_string(), "H = <<5, 2>>", 5),
        ("H == LET L == INSTANCE A WITH c <- 5 IN <<L!D, x>>".to_string(), "H = <<5, 2>>", 5),
        ("H == LET k == 5 L == INSTANCE A WITH c <- k IN <<L!I!R(0), x>>".to_string(), "H = <<5, 2>>", 5),
        ("H == LET L(p) == INSTANCE A WITH c <- p IN <<L(5)!I!R(0), x>>".to_string(), "H = <<5, 2>>", 5),
        ("H == LET L == INSTANCE A WITH c <- 5 G == <<L!I!R(0), x>> IN G".to_string(), "H = <<5, 2>>", 5),
        ("H == LET L == INSTANCE A WITH c <- 5 W(a) == L!I!R(a) IN <<W(0), x>>".to_string(), "H = <<5, 2>>", 5),
        ("H == LET L == INSTANCE A WITH c <- 5 a ++ b == L!I!R(a) IN <<0 ++ 1, x>>".to_string(), "H = <<5, 2>>", 5),
        ("H == LET L == INSTANCE A WITH c <- 5 X == L!I!R(0) IN x".to_string(), "H = 2", 0),
        (z.to_string(), "<<Z!I!Q, x>> = <<5, 2>>", 0),
        (z.to_string(), "Z!I!R(0) = 5", 0),
        (z.to_string(), "<<I!R(0), x>> = <<1, 2>>", 0),
    ] {
        let spec = format!("---- MODULE T ----\nEXTENDS A\n{units}\nInit == x = 2\nNext == UNCHANGED x\nInv == {inv}\n====\n");
        std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
        let out = check(&dir.join("T.tla"), &dir.join("T.cfg"), &[]);
        assert_eq!(out.status.code(), Some(code), "{units} {inv}: {}", text(&out));
        assert_eq!(text(&out).contains("of a nested module, is read by"), code == 5, "{units} {inv}: {}", text(&out));
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// A definition that fails with the spec's constant is worked out again where a nested module uses it only if TLC fails at it
/// too. In the first ones here TLC does, and then has 4 for `c`. In the others it has 0, the spec's
/// value, as it never comes to what fails here: 4 would be wrong, so they stay errors.
#[test]
fn what_tlc_may_not_fail_at_is_not_worked_out_again() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-fails-early");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("C.tla"), "---- MODULE C ----\nCONSTANT c\n====\n").expect("write a module");
    std::fs::write(dir.join("T.cfg"), "CONSTANT c = 0\nINIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write the config");
    for (units, code) in [
        ("D == <<12 \\div c, c>>", 0),
        ("D == <<[i \\in {1} |-> 12 \\div c], c>>", 0),
        ("D == <<{i \\in {1} : 12 \\div c > i}, c>>", 0),
        ("D == <<[i \\in {1, 2} |-> IF i = 1 THEN 12 \\div c ELSE 1][2], c>>", 5),
        ("D == LET f == [i \\in {1, 2} |-> IF i = 1 THEN 12 \\div c ELSE 1] IN <<f[2], c>>", 5),
        ("F[i \\in 0..1] == IF i = 0 THEN 12 \\div c ELSE F[i - 1]\nD == <<F, c>>", 5),
        ("D == <<[i \\in Nat |-> 12 \\div c], c>>", 5),
        ("D == <<{i \\in Nat : 12 \\div c > i}, c>>", 5),
        ("D == <<{i \\in Nat : i > c}, c>>", 5),
        ("D == <<{s \\in SUBSET {1} : 12 \\div c > 0}, c>>", 5),
        // These have a value with the spec's constant, so `Inv` is false.
        ("D == <<Head(IF c = 0 THEN \"ab\" ELSE <<1, 2>>), c>>", 12),
        ("D == <<Tail(IF c = 0 THEN \"ab\" ELSE <<1, 2>>), c>>", 12),
        ("D == <<Append(IF c = 0 THEN \"a\" ELSE <<1>>, \"b\"), c>>", 12),
        // TLC fails at the first of an empty string.
        ("D == <<Head(IF c = 0 THEN \"\" ELSE <<1, 2>>), c>>", 0),
    ] {
        let nested = "---- MODULE N ----\nEXTENDS C, Naturals\nG == D[2]\n====\nJ == INSTANCE N WITH c <- 4";
        let rest = "Init == x = 1\nNext == UNCHANGED x\nInv == <<J!G, x>> = <<4, 1>>";
        let spec = format!("---- MODULE T ----\nEXTENDS C, Naturals, Sequences\nVARIABLE x\n{units}\n{nested}\n{rest}\n====\n");
        std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
        let out = check(&dir.join("T.tla"), &dir.join("T.cfg"), &[]);
        assert_eq!(out.status.code(), Some(code), "{units}: {}", text(&out));
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// The walk that refuses follows only what is read of an instance in a `LET`: it ends where that leads to an instance
/// with arguments, and doesn't mind what an unused definition of the instanced module says.
#[test]
fn only_what_is_read_of_an_instance_in_a_let_is_followed() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-let-walk");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let module = |name: &str, units: &str| {
        let text = format!("---- MODULE {name} ----\n{units}\n====\n");
        std::fs::write(dir.join(format!("{name}.tla")), text).expect("write a module");
    };
    module("A", "VARIABLE v\n---- MODULE N ----\nR(a) == <<a, v>>\n====\nI(p) == INSTANCE N");
    module("Lib", "VARIABLE v\n---- MODULE N ----\nR(a) == <<a, v>>\n====\nI(p) == INSTANCE N\nG == <<v>>");
    module("B", "VARIABLE v\n---- MODULE N ----\nP == v\n====\nJ == INSTANCE N\nUnused == LET L == INSTANCE N IN L!P\nG == <<v>>");
    std::fs::write(dir.join("T.cfg"), "INIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write the config");
    for (head, init, next, says) in [
        ("EXTENDS A, TLC\nD == LET L == INSTANCE N IN L!R(4)", "v = 1", "v", "<<4, 1>>"),
        ("EXTENDS TLC\nVARIABLES x, v\nD == LET L == INSTANCE Lib WITH v <- x IN L!G", "x = 1 /\\ v = 2", "<<x, v>>", "<<1>>"),
        ("EXTENDS TLC\nVARIABLES x, v\nD == LET K == INSTANCE B WITH v <- x IN K!G", "x = 2 /\\ v = 1", "<<x, v>>", "<<2>>"),
    ] {
        module("T", &format!("{head}\nInit == {init}\nNext == UNCHANGED {next}\nInv == PrintT(<<\"V\", D>>)"));
        let out = check(&dir.join("T.tla"), &dir.join("T.cfg"), &[]);
        assert_eq!(out.status.code(), Some(0), "{head}: {}", text(&out));
        assert!(text(&out).contains(&format!("<<\"V\", {says}>>")), "{head}: {}", text(&out));
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// TLC goes through all subsets of a set this large, so it doesn't finish this one. `D` has a value with the spec's constant.
#[test]
fn a_large_filter_that_may_be_worked_out_again_is_gone_through_between_its_bounds() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-large-again");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("C.tla"), "---- MODULE C ----\nCONSTANT c\n====\n").expect("write a module");
    std::fs::write(dir.join("T.cfg"), "CONSTANT c = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\n").expect("write the config");
    let nested = "---- MODULE N ----\nEXTENDS C\nVARIABLE y\nI == y \\in D /\\ 1 \\in y\n====\nJ == INSTANCE N WITH c <- 4, y <- x";
    let spec = format!(
        "---- MODULE T ----\nEXTENDS C, Naturals\nVARIABLE x\nD == {{s \\in SUBSET (1..60) : s \\subseteq {{1, c}}}}\n{nested}\n\
        Init == J!I\nNext == UNCHANGED x\nInv == x \\in {{{{1}}, {{1, 2}}}}\n====\n"
    );
    std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
    let out = check(&dir.join("T.tla"), &dir.join("T.cfg"), &[]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    assert!(text(&out).contains("2 distinct states found"), "{}", text(&out));
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

const HEAD: &str = "---- MODULE T ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\n";

/// TLC goes through all subsets, so it doesn't finish this one.
#[test]
fn a_set_with_too_many_subsets_to_list_is_gone_through_between_its_bounds() {
    let spec = format!(
        "{HEAD}VARIABLE got\nInit == got = {{}}\nNext == \\E s \\in SUBSET (1..60) : s \\subseteq 7..9 /\\ got \\subseteq s /\\ got' = s\n\
        Inv == \\E s \\in SUBSET (1..60) : got \\subseteq s /\\ s \\subseteq got \\cup {{60}} /\\ s # got\n====\n"
    );
    let out = check_text("bounds", &spec, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert!(out.status.success(), "{}", text(&out));
    assert!(text(&out).contains("8 distinct states found"), "{}", text(&out));
}

/// TLC goes through all 2^32 sets of sets here, which takes it minutes: these are the 2^10 sets of pairs.
#[test]
fn a_filter_of_too_many_subsets_to_list_is_gone_through_between_its_bounds() {
    let spec = "---- MODULE T ----\nEXTENDS FiniteSets, Integers\nVARIABLE x\nNodes == 1..5\n\
        Pairs == {E \\in SUBSET (SUBSET Nodes) : \\A e \\in E : Cardinality(e) = 2}\n\
        Init == x \\in Pairs /\\ Cardinality(Pairs) = 1024\nNext == UNCHANGED x\nKept == x \\in Pairs\n====\n";
    let out = check_text("filter-between", spec, "INIT Init\nNEXT Next\nINVARIANT Kept\n");
    assert_eq!((out.status.code(), distinct(&text(&out)).as_deref()), (Some(0), Some("1024")), "{}", text(&out));
}

/// TLC doesn't get through these in time. A bound may read what is bound around the filter, and use a recursive
/// definition.
#[test]
fn a_large_filter_in_init_has_bounds_of_any_kind() {
    let spec = format!(
        "{HEAD}VARIABLES x, n\nRECURSIVE Down(_)\nDown(i) == IF i = 0 THEN {{}} ELSE Down(i - 1) \\cup {{i}}\n\
        Upto(i) == Cardinality({{E \\in SUBSET (1..30) : E \\subseteq Down(i)}})\n\
        Init == \\E i \\in 1..3 : /\\ x \\in {{E \\in SUBSET (1..30) : E \\subseteq Down(i) /\\ i \\in E}}\n\
        \x20                       /\\ n = Upto(i)\n\
        Next == UNCHANGED <<x, n>>\nInv == n = 2 ^ (CHOOSE i \\in x : \\A j \\in x : j <= i)\n====\n"
    );
    let out = check_text("filter-any-bound", &spec, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    assert!(out.status.success() && text(&out).contains("7 distinct states"), "{}", text(&out));
}

/// TLC doesn't get through these in time. What the loop's body works out first, and is asked again after it, is still
/// its own. And a definition that goes through itself is an error, not the end of the stack.
#[test]
fn a_definition_of_a_large_filter_is_gone_through_where_it_is_used() {
    let spec = format!(
        "{HEAD}VARIABLE x\nNext == UNCHANGED x\nPairs == {{E \\in SUBSET (1..30) : E \\subseteq 1..2}}\n\
        Kept == LET D == {{n \\in Nat : n > x}}\n            G == {{n \\in Nat : n > x + 5}}\n\
        \x20       IN (\\A E \\in Pairs : x + 1 \\in D) /\\ x + 1 \\notin G /\\ x + 1 \\in D\n\
        Nested == Cardinality({{<<E, F>> : E \\in Pairs, F \\in Pairs}}) = 16 /\\ Cardinality(Pairs) = 4 + x\n\
        Init == x = 0 /\\ Kept /\\ Nested\n\
        RECURSIVE Own\nOwn == {{E \\in SUBSET (1..30) : E \\subseteq 1..2 /\\ \\E F \\in Own : F = E}}\n\
        Itself == x = 0 /\\ \\E E \\in Own : x = 0\n====\n"
    );
    let out = check_text("kept-in-place", &spec, "INIT Init\nNEXT Next\n");
    assert!(out.status.success() && text(&out).contains("1 distinct state"), "{}", text(&out));
    let out = check_text("kept-itself", &spec, "INIT Itself\nNEXT Next\n");
    assert!(text(&out).contains("Error: ") && out.status.code().is_some_and(|c| c > 0), "{}", text(&out));
}

/// `Init` goes through this set between its bounds, and nothing else can: an invariant doesn't take the answer of `Init`,
/// or what comes out would depend on which thread asks.
#[test]
fn an_answer_that_only_init_can_work_out_stays_there() {
    let spec = format!(
        "{HEAD}VARIABLES x, y\nHas(n) == \\E T \\in {{U \\in SUBSET (1..40) : U \\subseteq 1..n}} : Cardinality(T) = n\n\
        Init == x \\in 1..3 /\\ y = 0 /\\ Has(x)\nNext == x' = x /\\ y' = y + 1 /\\ y < 3\nInv == y = 3 => Has(x)\n====\n"
    );
    let out = check_text("answer-of-init", &spec, "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n");
    assert!(out.status.code() == Some(5) && text(&out).contains("too many elements"), "{}", text(&out));
}

/// The same where `Init` works it out for an argument: that is done early, and reads what was there before.
#[test]
fn an_answer_that_init_works_out_early_stays_there() {
    let spec = format!(
        "{HEAD}VARIABLES x, y\nHas(n) == \\E T \\in {{U \\in SUBSET (1..40) : U \\subseteq 1..n}} : Cardinality(T) = n\n\
        RECURSIVE G(_, _)\nG(b, n) == IF n = 0 THEN b ELSE G(b, n - 1)\n\
        Init == x \\in 1..3 /\\ y = 0 /\\ LET S == Has(x) IN S /\\ G(\\E i, j \\in 1..3 : S /\\ i + j > 2, 1)\n\
        Next == x' = x /\\ y' = y + 1 /\\ y < 2\nInv == y = 2 => \\E i, j \\in 1..3 : Has(x) /\\ i + j > 2\n====\n"
    );
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-answer-of-init-early");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let (tla, cfg) = (dir.join("T.tla"), dir.join("T.cfg"));
    std::fs::write(&tla, spec).expect("write the spec");
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n").expect("write the config");
    let out = check(&tla, &cfg, &["--workers", "1"]);
    assert!(out.status.code() == Some(5) && text(&out).contains("too many elements"), "{}", text(&out));
}

/// A definition has one value in the whole check, so a random one that would be drawn again for each use is refused.
#[test]
fn a_large_filter_that_is_random_is_refused() {
    for of in ["(1..30) \\cup {RandomElement(31..1000000)}", "RandomSubset(30, 1..1000000)"] {
        let spec = format!(
            "---- MODULE T ----\nEXTENDS Integers, TLC, Randomization\nVARIABLE x\n\
            P == {{E \\in SUBSET ({of}) : E \\subseteq 31..1000000 /\\ \\A e \\in E : e > 30}}\n\
            Init == x \\in P\nNext == UNCHANGED x\nInv == x \\in P\n====\n"
        );
        let out = check_text("random-filter", &spec, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
        assert!(out.status.code() == Some(5) && text(&out).contains("too many elements"), "{of}: {}", text(&out));
    }
}

/// Each expression has TLC's value, and is an error where it is one in TLC.
#[test]
fn expressions_have_tlcs_values() {
    let table = std::fs::read_to_string(checks().join("values.tsv")).expect("read the values");
    let rows: Vec<(&str, &str)> = table.lines().filter(|l| !l.starts_with("# ")).filter_map(|l| l.split_once('\t')).collect();
    assert!(rows.len() > 150);
    // TLC's value is TLA+ too. An assumption that is false is named by its number.
    let head = format!("{HEAD}CONSTANTS m1, m2\n");
    let config = "CONSTANTS\nm1 = m1\nm2 = m2\n";
    let good: Vec<_> = rows.iter().filter(|r| r.1 != "error").collect();
    let all = good.iter().fold(String::new(), |all, (e, v)| all + "ASSUME (" + e + ") = (" + v + ")\n");
    let out = check_text("values", &format!("{head}{all}====\n"), config);
    let said = text(&out);
    let wrong = said.lines().find(|l| l.starts_with("Error")).unwrap_or_default();
    let number = wrong.split(' ').find_map(|w| w.parse::<usize>().ok());
    assert!(out.status.success(), "{wrong} {:?}", number.and_then(|n| good.get(n - 1)));
    for (i, (e, _)) in rows.iter().filter(|r| r.1 == "error").enumerate() {
        let out = check_text(&format!("error{i}"), &format!("{head}ASSUME PrintT(ToString({e}))\n====\n"), config);
        assert_eq!(out.status.code(), Some(5), "{e}: {}", text(&out));
    }
}

const SPEC: &str = "---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nOK == x < 2\n====\n";
/// Two modules with a module `Z` of their own.
const TWINS: &str = "---- MODULE A ----\n---- MODULE Z ----\nF == 1\n====\nI == INSTANCE Z\n====\n\
                     ---- MODULE B ----\n---- MODULE Z ----\nF == 2\n====\nI == INSTANCE Z\n====\n";
const CONFIG: &str = "INIT Init\nNEXT Next\nINVARIANT OK\n";

/// A pass says how many invariants and properties were checked, whatever comments and constraints the config has.
#[test]
fn a_pass_says_what_was_checked() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
                OK == x < 2\nToo == x >= 0\nStep == [][x' # x]_x\nLive == []<>(x = 1)\nAll == x = 0 /\\ []OK /\\ []Too /\\ Step /\\ Live\nTrue == 1 = 1\n====\n";
    for (test, config, said) in [
        ("none", "", "no invariant and no property"),
        ("comment", "(* (* nested *) INVARIANT OK *)\n\\* PROPERTY Live\n", "no invariant and no property"),
        ("constraint", "CONSTRAINT OK\nACTION_CONSTRAINT Next\n", "no invariant and no property"),
        ("one", "INVARIANT OK\n", "1 invariant"),
        ("two", "INVARIANTS OK Too\nPROPERTY Live\n", "2 invariants, 1 temporal property"),
        ("first", "PROPERTY Init\n", "1 property of the initial state"),
        ("post", "INVARIANT OK\nPOSTCONDITION True\n", "1 invariant, 1 postcondition"),
        ("all", "PROPERTIES All Step\n", "1 invariant, 2 action properties, 1 temporal property, 1 property of the initial state"),
    ] {
        let out = check_text(&format!("checked-{test}"), spec, &format!("SPECIFICATION Spec\n{config}"));
        assert_eq!(out.status.code(), Some(0), "{test}: {}", text(&out));
        assert!(text(&out).lines().any(|l| l == format!("Checked {said}.")), "{test}: {}", text(&out));
    }
    let out = check_text("checked-wrong", spec, "SPECIFICATION Spec\nINVARIANT Init\n");
    assert_eq!(out.status.code(), Some(12), "{}", text(&out));
    assert!(!text(&out).contains("Checked "), "{}", text(&out));
}

/// Where nothing is checked there is no pass. TLC 1.7.4 refuses a config without a behavior too if the spec has a variable
/// (exit 151), whatever it assumes; for a spec without one it checks the assumptions, and passes if there are none.
#[test]
fn a_config_that_gives_nothing_to_check_is_an_error() {
    let assumes = SPEC.replace("OK ==", "ASSUME 1 < 2\nOK ==");
    for (test, spec, config, hint) in [
        ("empty", SPEC, "", "Add `SPECIFICATION Spec`"),
        ("constraint", SPEC, "CONSTRAINT OK\n", "Add `SPECIFICATION Spec`"),
        ("deadlock", SPEC, "CHECK_DEADLOCK FALSE\n", "Add `SPECIFICATION Spec`"),
        ("assumed", &assumes, "", "Add `SPECIFICATION Spec`"),
        ("constant", "---- MODULE T ----\nF == 1\n====\n", "", "no variable and no `ASSUME`"),
    ] {
        let out = check_text(&format!("nothing-{test}"), spec, config);
        let said = text(&out);
        assert_eq!(out.status.code(), Some(5), "{test}: {said}");
        assert!(said.contains("nothing to check: ") && said.contains(hint), "{test}: {said}");
        assert!(!said.contains("No error has been found"), "{test}: {said}");
    }
    let out = check_text("only-assumed", "---- MODULE T ----\nEXTENDS Naturals\nASSUME 1 < 2\n====\n", "");
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    assert!(text(&out).contains("\nChecked only the assumptions: the spec has no variable.\n"), "{}", text(&out));
}

/// A specification that no state begins passes, as in TLC, and the answer says that it means nothing. First states that a
/// constraint leaves out were checked.
#[test]
fn a_pass_without_a_first_state_says_so() {
    let warned = |spec: &str, config: &str| {
        let out = check_text("no-first-state", spec, config);
        assert_eq!(out.status.code(), Some(0), "{}", text(&out));
        text(&out).contains("\nChecked 1 invariant. Warning: the specification allows no first state")
    };
    assert!(warned(&SPEC.replace("Init == x = 0", "Init == x = 0 /\\ x = 1"), CONFIG));
    assert!(!warned(SPEC, CONFIG));
    assert!(!warned(&SPEC.replace("OK ==", "Big == x > 7\nOK =="), &format!("{CONFIG}CONSTRAINT Big\n")));
}

/// One of an instance with arguments that passes itself on is refused by name, whether it uses a name from around it or not:
/// it was opened without end.
#[test]
fn an_operator_of_an_instance_with_arguments_that_passes_itself_on_is_refused() {
    let module = "---- MODULE In ----\nEXTENDS Integers\nVARIABLE x\nCONSTANT c\nRECURSIVE R(_, _), S(_)\n\
                  R(T(_), n) == IF n > 0 THEN R(S, n - 1) ELSE T(0)\nS(a) == IF a = 0 THEN x ELSE R(S, a - 1)\n\
                  RECURSIVE Q(_, _), P(_)\nQ(T(_), n) == IF n > 0 THEN Q(P, n - 1) ELSE T(0)\n\
                  P(a) == IF a = 0 THEN x' = (x + 1) % 3 ELSE Q(P, a - 1)\n====\n";
    let spec = "---- MODULE T ----\nEXTENDS Integers\nVARIABLE x\nI(k) == INSTANCE In WITH c <- k\nInit == x = 0\n\
                Next == x' = (x + 1) % 3\nStep == I(1)!P(2)\nInv == I(1)!S(2) = x\n====\n";
    for (config, name) in [("INIT Init\nNEXT Step\n", "P"), ("INIT Init\nNEXT Next\nINVARIANT Inv\n", "S")] {
        for module in [module.to_owned(), module.replace("THEN x ", "THEN x + c - 1 ").replace("x + 1", "x + c")] {
            let out = check_texts("passes-itself-on", spec, config, &[("In", &module)]);
            assert_eq!(out.status.code(), Some(5), "{name}: {}", text(&out));
            let says = format!("`{name}`, of an instance in a LET or with arguments, is passed on in its own body");
            assert!(text(&out).contains(&says), "{name}: {}", text(&out));
        }
    }
}

/// Definitions around a nested module that use each other are those of the spec in an instance of it with arguments only if they
/// read nothing that the instance has something else for, by any way: then `AroundEachOther.tla` has them, else they are refused
/// by name. In the comments is what TLC 1.7.4 has for `P(5)!G`, where the spec's `c` is 1: none of these is a value to guess.
#[test]
fn definitions_that_use_each_other_and_read_what_an_instance_changes_are_refused() {
    let con = ("Con", "---- MODULE Con ----\nCONSTANT c\n====\n");
    let library = "---- MODULE Lib ----\nEXTENDS Naturals\nCONSTANT k\nRECURSIVE R(_), S(_)\nR(n) == IF n = 0 THEN k ELSE S(n - 1)\n\
                   S(n) == IF n = 0 THEN 8 ELSE R(n - 1)\nQ(a) == k\n====\n";
    let pair =
        |end: &str| format!("RECURSIVE R(_), S(_)\nR(n) == IF n = 0 THEN {end} ELSE S(n - 1)\nS(n) == IF n = 0 THEN 8 ELSE R(n - 1)\n");
    let given = |name: &str, units: String| units + &format!("---- MODULE N ----\nEXTENDS Con\nG == <<{name}(2), c>>\n====\n");
    for (test, units, config) in [
        // <<5, 5>>
        ("itself", given("R", pair("c")), ""),
        // <<5, 5>>
        ("through-another", given("R", "Via(a) == c\n".to_owned() + &pair("Via(n)")), ""),
        // <<1, 5>>: TLC works `Top` out before the first state. It would have the 5 if that failed.
        ("worked-out", given("R", "Top == c\n".to_owned() + &pair("Top")), ""),
        // <<5, 5>>, through what the config has in place of a constant.
        ("config-operator", given("R", "CONSTANT H(_)\nOwn(a) == a + c\n".to_owned() + &pair("H(n)")), "CONSTANT H <- Own\n"),
        // <<9, 5>>
        ("config-constant", given("R", "CONSTANT d\nOwn == c + 4\n".to_owned() + &pair("d")), "CONSTANT d <- Own\n"),
        // <<5, 5>>, by what an instance has for its constant.
        ("named", given("J!R", "J == INSTANCE Lib WITH k <- c\n".to_owned()), ""),
        ("unnamed", given("R", "INSTANCE Lib WITH k <- c\n".to_owned()), ""),
        ("let", given("R", pair("LET J == INSTANCE Lib2 WITH k <- c IN J!Q(1)")), ""),
    ] {
        let spec = format!(
            "---- MODULE T ----\nEXTENDS Con, Naturals\nVARIABLE x\n{units}P(z) == INSTANCE N WITH c <- z\nInit == x = 0\n\
             Next == UNCHANGED x\nInv == P(5)!G # 0\n====\n"
        );
        let other = "---- MODULE Lib2 ----\nCONSTANT k\nQ(a) == k\n====\n";
        let config = format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT c = 1\n{config}");
        let out = check_texts(&format!("each-other-{test}"), &spec, &config, &[con, ("Lib", library), ("Lib2", other)]);
        let said = text(&out);
        assert_eq!(out.status.code(), Some(5), "{test}: {said}");
        assert!(said.contains("the recursive `R` of an instance in a LET can't be checked yet"), "{test}: {said}");
    }
}

/// To find what an instance in a `LET` puts for a constant may take a look at what another definition reads. What the `LET` has is
/// still found after that: `Top` reads `c` through `y`, so TLC, which can't work it out with the spec's `c`, has it with the 5.
#[test]
fn what_a_let_has_is_still_found_after_its_instance_puts_in_another_definition() {
    let con = ("Con", "---- MODULE Con ----\nCONSTANT c\n====\n");
    let library = ("Lib", "---- MODULE Lib ----\nCONSTANTS k, m\nQ == m\n====\n");
    // Of a state, and of constant level.
    for (test, other) in [("state", "x"), ("constant", "c")] {
        let spec = format!(
            "---- MODULE T ----\nEXTENDS Con, Naturals\nVARIABLE x\nf == {other}\n\
             Top == LET y == 12 \\div c\n           J == INSTANCE Lib WITH k <- f, m <- y\n       IN J!Q\n\
             ---- MODULE N ----\nEXTENDS Con\nG == Top\n====\nP(z) == INSTANCE N WITH c <- z\n\
             Init == x = 0\nNext == UNCHANGED x\nInv == P(5)!G = 2\n====\n"
        );
        let config = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT c = 0\n";
        let out = check_texts(&format!("let-after-{test}"), &spec, config, &[con, library]);
        assert_eq!(out.status.code(), Some(0), "{test}: {}", text(&out));
    }
}

/// A nested module that can't be seen where it is used is said with its place, also where there is a file of that name: SANY
/// reads that and then refuses the nested one. Where a file that is extended there has one of that name too, it is that one,
/// and an `EXTENDS` somewhere else doesn't help.
#[test]
fn a_nested_module_that_cannot_be_seen_is_never_used() {
    let spec_after = |before, extends| {
        format!(
            "---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\n{before}---- MODULE A ----\n---- MODULE N ----\nV == 1\n====\n====\n\
             ---- MODULE B ----\n{extends}I == INSTANCE N\nW == I!V\n====\nM == INSTANCE B\nInit == x = 0\nNext == x' = 1 - x\n\
             One == M!W = 1\nTwo == M!W = 2\n====\n"
        )
    };
    let spec = |extends| spec_after("", extends);
    let config = "INIT Init\nNEXT Next\n";
    let more = [("N", "---- MODULE N ----\nV == 2\n====\n"), ("O", "---- MODULE O ----\n---- MODULE N ----\nV == 2\n====\n====\n")];
    let out = check_texts("nested-hidden", &spec(""), config, &more);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(text(&out).contains("T.tla:10:15: the module `N` of line 5 can't be seen here"), "{}", text(&out));
    let out = check_texts("nested-elsewhere", &spec("EXTENDS O\n"), &format!("{config}INVARIANT Two\n"), &more[1..]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    let out = check_texts("nested-beside", &spec_after("---- MODULE C ----\nEXTENDS O\n====\n", ""), config, &more[1..]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(text(&out).contains("T.tla:13:15: the module `N` of line 8 can't be seen here"), "{}", text(&out));
    let out = check_texts("nested-seen", &spec("EXTENDS A\n"), &format!("{config}INVARIANT One\n"), &[]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
}

/// A name in an `EXTENDS` isn't that of a module that comes with what a file before it there extends, unless there is a file of
/// that name, which SANY reads and doesn't use. tlala takes one more than SANY, by way of a nested module, as the README says.
#[test]
fn a_module_from_further_away_is_extended_only_with_a_file_of_its_name() {
    let nested = |name: &str, body: &str| format!("---- MODULE {name} ----\n{body}\n====\n");
    let spec = |modules: &str| {
        format!("---- MODULE T ----\nEXTENDS Naturals\n{modules}VARIABLE x\nInit == x = 0\nNext == x' = x\nOne == M!V = 1\n====\n")
    };
    let config = "INIT Init\nNEXT Next\nINVARIANT One\n";
    let far = nested("Q", &nested("A", "V == 1"));
    let more = [("O", "---- MODULE O ----\nEXTENDS Q\n====\n"), ("Q", far.as_str()), ("A", "---- MODULE A ----\nV == 2\n====\n")];
    let itself = spec(&(nested("A", "EXTENDS O, A") + "M == INSTANCE A\n"));
    let other = spec(&(nested("B", "EXTENDS O, A") + "M == INSTANCE B\n"));
    let twice = spec(&(nested("D", "EXTENDS O") + &nested("C", "EXTENDS O") + &nested("B", "EXTENDS C, A") + "M == INSTANCE B\n"));
    let circle = [more[0], ("Q", &nested("Q", &nested("T", "V == 1")))];
    for (test, spec, more, code, said) in [
        ("far-itself", &itself, &more[..2], 1, "T.tla:4:12: the module `A` in "),
        ("far-itself-file", &itself, &more, 1, "T.tla:3:13: there is a module `A` already: that of "),
        ("far-other", &other, &more[..2], 1, "T.tla:4:12: the module `A` in "),
        ("far-other-file", &other, &more, 0, "No error"),
        ("far-twice", &twice, &more[..2], 0, "No error"),
        ("far-circle", &spec(&(nested("B", "EXTENDS O, T") + "M == INSTANCE B\n")), &circle, 1, "which is in a circle with this one"),
    ] {
        let out = check_texts(test, spec, config, more);
        assert_eq!(out.status.code(), Some(code), "{test}: {}", text(&out));
        assert!(text(&out).contains(said), "{test}: {}", text(&out));
    }
}

/// The file that SANY reads for such a name is refused where it needs the one that asks, by way of others too, though nothing
/// of it is used. The codes are TLC 1.7.4's answers: it refuses the first group with 150, as a circular dependency, and takes
/// the second.
#[test]
fn a_file_read_for_a_module_from_further_away_is_not_in_a_circle() {
    let nested = |name: &str, body: &str| format!("---- MODULE {name} ----\n{body}\n====\n");
    let asks = nested("B", "EXTENDS O, A");
    let inner = nested("Z", "EXTENDS P");
    for (test, uses, p, a, r, said) in [
        ("extends", "EXTENDS A", asks.as_str(), "EXTENDS P", "", Some("P.tla:3:12")),
        ("from-the-other", "EXTENDS P", &asks, "EXTENDS P", "", Some("P.tla:3:12")),
        ("instance", "EXTENDS A", &asks, "I == INSTANCE P", "", Some("P.tla:3:12")),
        ("let", "EXTENDS A", &asks, "D == LET I == INSTANCE P IN 1", "", Some("P.tla:3:12")),
        ("nested", "EXTENDS P", &asks, &inner, "", Some("P.tla:3:12")),
        ("through-another", "EXTENDS P", &asks, "EXTENDS R", "EXTENDS P", Some("P.tla:3:12")),
        ("not-nested", "EXTENDS P", "EXTENDS O, A", "EXTENDS R", "EXTENDS P", Some("P.tla:2:12")),
        ("spec", &asks, "", "EXTENDS R", "EXTENDS T", Some("T.tla:3:12")),
        ("none", "EXTENDS P", &asks, "EXTENDS R", "W == 2", None),
        ("same-file", "EXTENDS P", &asks, "EXTENDS O", "", None),
        ("unread", &format!("EXTENDS O\n{asks}"), "", "EXTENDS R", "EXTENDS T", None),
    ] {
        let spec = nested("T", &format!("{uses}\nVARIABLE x\nInit == x = 0\nNext == x' = x"));
        let far = nested("Q", &nested("A", "V == 1"));
        let more = [("O", &nested("O", "EXTENDS Q")), ("Q", &far), ("P", &nested("P", p)), ("A", &nested("A", a)), ("R", &nested("R", r))];
        let more = more.map(|(name, text)| (name, text.as_str()));
        let out = check_texts(&format!("far-circle-{test}"), &spec, "INIT Init\nNEXT Next\n", &more);
        assert_eq!(out.status.code(), Some(i32::from(said.is_some())), "{test}: {}", text(&out));
        if let Some(place) = said {
            assert!(text(&out).contains(&format!("{place}: the module `A` in ")), "{test}: {}", text(&out));
            assert!(text(&out).contains("which is in a circle with this one"), "{test}: {}", text(&out));
        }
    }
}

/// What can't be checked is never a pass: each kind has its exit code, and says where.
#[test]
fn what_cannot_be_checked_has_its_own_exit_code() {
    for (test, spec, config, code, said) in [
        ("fine", SPEC.to_owned(), CONFIG, 0, "2 distinct states found"),
        ("syntax", SPEC.replace("x < 2", "x < "), CONFIG, 1, "T.tla:7:1: "),
        ("config", SPEC.to_owned(), "INIT Init\nNEXT Next\nINVARIANTE OK\n", 1, "T.cfg:3: "),
        ("module", SPEC.replace("Naturals", "Naturals, Bags2"), CONFIG, 4, "no `Bags2.tla`"),
        ("temporal", SPEC.replace("x < 2", "\\EE y : y = x"), CONFIG, 5, "names `OK`, a temporal formula"),
        (
            "temporal-property",
            SPEC.replace("OK ==", "S == Init /\\ [][Next]_x\nAny == [](x < 2) /\\ \\EE y : [](y = x)\nOK =="),
            "SPECIFICATION S\nPROPERTY Any\n",
            5,
            "T.tla:7:21: `\\EE y` in a property",
        ),
        ("temporal-unused", SPEC.replace("OK ==", "Any == \\EE y : [](y = x)\nOK =="), CONFIG, 0, "2 distinct states found"),
        ("twins", SPEC.replace("OK ==", &format!("{TWINS}OK ==")), CONFIG, 4, "T.tla:13:13: two modules in this file are named `Z`"),
        ("name", SPEC.to_owned(), "INIT Init\nNEXT Nxt\n", 5, "`Nxt`"),
        ("value", SPEC.replace("x < 2", "x < \"a\""), CONFIG, 5, "T.tla:6:11: expected an integer, found \"a\""),
        ("unassigned", SPEC.replace("Init == x = 0", "Init == x = x"), CONFIG, 5, "x"),
        (
            "nested",
            SPEC.replace("OK ==", "---- MODULE N ----\nA == 1\n====\nOK == (LET I == INSTANCE N IN I!A = 1) /\\"),
            CONFIG,
            1,
            "T.tla:9:26: the module `N` of line 6 is inside this one",
        ),
        (
            "through-another",
            SPEC.replace(
                "OK ==",
                "---- MODULE N ----\nCONSTANT D\nRECURSIVE R(_), S(_)\nR(n) == IF n = 0 THEN D ELSE S(n - 1)\n\
                 S(n) == IF n = 0 THEN D ELSE R(n - 1)\n====\nP(D) == INSTANCE N\nOK == P(x)!R(2) = x /\\",
            ),
            CONFIG,
            5,
            "the recursive `R` of an instance in a LET can't be checked yet",
        ),
        ("no-init", SPEC.replace("Init == x = 0", "Init == TRUE"), CONFIG, 5, "no variable in it"),
        ("post", SPEC.to_owned(), "INIT Init\nNEXT Next\nPOSTCONDITION Ok\n", 5, "`Ok`, which the spec doesn't define"),
        ("set-name", format!("{HEAD}ASSUME TLCSet(\"paws\", TRUE)\n====\n"), "", 5, "TLCSet of \"paws\", which isn't"),
        ("get-spec", format!("{HEAD}ASSUME TLCGet(\"spec\") = 1\n====\n"), "", 5, "TLCGet(\"spec\") can't be checked: it is about TLC"),
        ("get-config", format!("{HEAD}ASSUME TLCGet(\"config\") = 1\n====\n"), "", 5, "only be checked with one of its fields"),
        ("post-alone", SPEC.to_owned(), "POSTCONDITION OK\n", 5, "no behavior to check it after"),
        ("post-reads", SPEC.to_owned(), "INIT Init\nNEXT Next\nPOSTCONDITION OK\n", 5, "T.tla:6:7: "),
    ] {
        let out = check_text(test, &spec, config);
        let all = text(&out);
        assert_eq!(out.status.code(), Some(code), "{test}: {all}");
        assert!(all.contains(said), "{test}: {all}");
        assert_eq!(all.contains("No error has been found"), code == 0, "{test}: {all}");
    }
    let out = check(Path::new("no-such-file.tla"), &checks().join("Clock.cfg"), &[]);
    assert_eq!(out.status.code(), Some(3), "{}", text(&out));
    let out = check(&checks().join("Clock.tla"), Path::new("no-such-file.cfg"), &[]);
    assert_eq!(out.status.code(), Some(3), "{}", text(&out));
}

/// TLC 1.7.4 refuses a decimal number in each of these places, before it works anything out. What it takes is in
/// `DecimalProof.tla`.
#[test]
fn a_decimal_number_is_refused_wherever_tlc_refuses_it() {
    let refused = |test: &str, units: &str, more: &[(&str, &str)], place: &str| {
        let spec = format!("---- MODULE T ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\n{units}\n====\n");
        let out = check_texts(&format!("decimal-{test}"), &spec, "INIT Init\nNEXT Next\n", more);
        let said = text(&out);
        assert_eq!(out.status.code(), Some(5), "{test}: {said}");
        assert!(said.contains(&format!("{place}: decimal numbers can't be checked")), "{test}: {said}");
        assert!(!said.contains("No error has been found"), "{test}: {said}");
    };
    for (test, units, place) in [
        ("whole", "D == 1.0", "T.tla:6:6"),
        ("spaced", "D == 1 . 5", "T.tla:6:6"),
        ("first", "D == <<x, 2.5>>\nE == 1.5", "T.tla:6:11"),
        ("argument", "D(a) == <<a, 1.5>>", "T.tla:6:14"),
        ("local", "LOCAL D == 1.5", "T.tla:6:12"),
        ("function", "f[i \\in {1.5}] == 1", "T.tla:6:10"),
        ("let", "D == LET a(b) == 1.5 IN 1", "T.tla:6:18"),
        ("lambda", "F(G(_)) == 1\nD == F(LAMBDA a : 1.5)", "T.tla:7:19"),
        ("bound", "D == \\A i \\in {1.5} : TRUE", "T.tla:6:16"),
        ("except", "D == [[a |-> 1] EXCEPT !.a = 1.5]", "T.tla:6:30"),
        ("index", "D == [[a \\in {1} |-> 1] EXCEPT ![1.5] = 1]", "T.tla:6:34"),
        ("case", "D == CASE TRUE -> 1 [] OTHER -> 1.5", "T.tla:6:33"),
        ("label", "D == a:: 1.5", "T.tla:6:10"),
        ("theorem", "THEOREM P == 1.5 = 1", "T.tla:6:14"),
        // It isn't the assumption that is false which is told.
        ("assumed", "ASSUME FALSE\nD == 1.5", "T.tla:7:6"),
        ("nested", "---- MODULE M ----\nD == 1.5\n====", "T.tla:7:6"),
        ("instance-argument", "---- MODULE M ----\nE == 1\n====\nI(a) == INSTANCE M\nD == I(1.5)!E", "T.tla:10:8"),
    ] {
        refused(test, units, &[], place);
    }
    let other = |body: &str| format!("---- MODULE M ----\n{body}\n====\n");
    refused("file", "I == INSTANCE M", &[("M", &other("D == 1.5"))], "M.tla:2:6");
    let takes = other("CONSTANT c\nE == 1");
    refused("replaced", "INSTANCE M WITH c <- 1.5", &[("M", &takes)], "T.tla:6:22");
    refused("replaced-named", "I == INSTANCE M WITH c <- 1.5", &[("M", &takes)], "T.tla:6:27");
    refused("replaced-let", "D == LET I == INSTANCE M WITH c <- 1.5 IN 1", &[("M", &takes)], "T.tla:6:36");
    // The module that a proof names is read too.
    let proof = "THEOREM P == TRUE\n<1> I == INSTANCE M\n<1> QED OBVIOUS";
    refused("proof-file", proof, &[("M", &other("D == 1.5"))], "M.tla:2:6");
}

/// Instances and lines of a config where TLC's answer isn't what the spec says are refused by name. Of each, TLC's
/// answer is in the comment.
#[test]
fn what_tlc_reads_otherwise_is_refused() {
    let head = "EXTENDS Naturals, Shared\nVARIABLE x\nInit == x = 0\nNext == x < 4 /\\ x' = x + 1\n";
    let config = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT N = 1\n";
    let shared =
        "CONSTANT N\nA == N\nC == A\nThree == 3\nOk == TRUE\nIsOk == Ok\nSum == IF Ok THEN 2 ELSE 0\nUses == IF Ok THEN Sum ELSE 0\n";
    for (test, spec, other, more, said) in [
        // Violated: `C` is what `A` is in the spec's module, 1.
        ("shared", "I == INSTANCE Other WITH N <- 9\nInv == I!C = 9\n", "EXTENDS Shared\n", "", "`A` reads a constant"),
        // Violated: `Mine` is of what the instance has for `N`.
        (
            "moved",
            "Mine == N < 5\nI == INSTANCE Shared WITH N <- 9\nInv == I!IsOk\n",
            "",
            "CONSTANT Ok <- Mine\n",
            "in an instance that has something else for what it reads",
        ),
        // Violated: `Nat` is what the text of Naturals.tla says, `{}`.
        ("standard", "Inv == LET L == INSTANCE Naturals IN x \\in L!Nat\n", "", "", "of an instance in a LET"),
        // An error: `Three` can't be worked out.
        (
            "let",
            "Big == 0\nInv == LET L == INSTANCE Shared IN L!Three # 3\n",
            "",
            "CONSTANT Three <- [Shared]Big\n",
            "of an instance in a LET",
        ),
        // Violated: `Sum` is 2, as it is written, but in `Uses`, worked out before `Ten` is, it is 3.
        ("undone", "Ten == 10\nInv == Sum = 3\n", "", "CONSTANT Ten <- [T]Sum\nCONSTANT Sum <- [Shared]Three\n", "`Sum`, which a line"),
        // Holds, for that reason.
        ("undone-inside", "Ten == 10\nInv == Uses = 3\n", "", "CONSTANT Ten <- Sum\nCONSTANT Sum = [Shared]3\n", "`Sum`, which a line"),
        // Violated: an instance that is given `Sum` has 2 for it.
        (
            "undone-with",
            "Ten == 10\nI == INSTANCE Other WITH M <- Sum\nInv == I!Above(x) = x + 3\n",
            "EXTENDS Naturals\nCONSTANT M\nAbove(n) == n + M\n",
            "CONSTANT Ten <- [T]Sum\nCONSTANT Sum <- [Shared]Three\n",
            "`Sum`, which a line",
        ),
        // Violated: the same, where the instance has it for its constant of that name.
        (
            "undone-same",
            "Ten == 10\nI == INSTANCE Other\nInv == I!Above(x) = x + 3\n",
            "EXTENDS Naturals\nCONSTANT Sum\nAbove(n) == n + Sum\n",
            "CONSTANT Ten <- Sum\nCONSTANT Sum = [Shared]3\n",
            "`Sum`, which a line",
        ),
        // An error: the `N` of one of them has no value.
        ("twice", "INSTANCE Other\nInv == TRUE\n", "EXTENDS Shared, Again\n", "", "declare `N`"),
    ] {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("check-otherwise-{test}"));
        std::fs::create_dir_all(&dir).expect("make the test directory");
        let again = "CONSTANT N\nD == N\n";
        for (name, units) in [("T", format!("{head}{spec}").as_str()), ("Shared", shared), ("Other", other), ("Again", again)] {
            let text = format!("---- MODULE {name} ----\n{units}====\n");
            std::fs::write(dir.join(format!("{name}.tla")), text).expect("write a module");
        }
        std::fs::write(dir.join("T.cfg"), format!("{config}{more}")).expect("write the config");
        let out = check(&dir.join("T.tla"), &dir.join("T.cfg"), &[]);
        std::fs::remove_dir_all(&dir).expect("remove the test directory");
        let all = text(&out);
        assert_eq!(out.status.code(), Some(5), "{test}: {all}");
        assert!(all.contains(said), "{test}: {all}");
    }
}

/// #278: a definition that the config puts in place of another may read a constant that the config has a definition for
/// too. In an instance that gives something else for that constant, TLC 1.7.4 reads what the instance has. What each `Inv`
/// says holds there.
#[test]
fn a_replaced_definition_that_reads_a_replaced_constant_is_refused_where_an_instance_has_another() {
    let constants = "---- MODULE Ch ----\nCONSTANT H(_), N\nFoo == 1\n====\n";
    let lib = "---- MODULE Lib ----\nEXTENDS Ch\nOne == <<H(1), N, Foo>>\n====\n";
    let own = "---- MODULE Own ----\nCONSTANT H(_)\nOwnFoo == H(2)\n====\n";
    let head = "EXTENDS Ch\nVARIABLE x\nHDef(a) == <<a>>\nG(a) == <<a, a>>\nNDef == 5\n";
    let refused = "in an instance that has something else for what it reads";
    let holds = "No error has been found";
    for (test, foo, units, code, said) in [
        ("operator", "FooDef", "FooDef == H(2)\nI == INSTANCE Lib WITH H <- G\nInv == I!One = <<<<1, 1>>, 5, <<2, 2>>>>", 5, refused),
        ("value", "FooDef", "FooDef == <<N>>\nI == INSTANCE Lib WITH N <- 9\nInv == I!One = <<<<1>>, 9, <<9>>>>", 5, refused),
        // Another module's constant of that name, which is the spec's.
        ("through", "OwnFoo", "INSTANCE Own\nI == INSTANCE Lib WITH H <- G\nInv == I!One = <<<<1, 1>>, 5, <<2, 2>>>>", 5, refused),
        // One that isn't.
        (
            "other",
            "OwnFoo",
            "INSTANCE Own WITH H <- G\nI == INSTANCE Lib WITH H <- LAMBDA a : 7\nInv == I!One = <<7, 5, <<2, 2>>>>",
            0,
            holds,
        ),
        ("same", "FooDef", "FooDef == H(2)\nI == INSTANCE Lib WITH H <- HDef\nInv == I!One = <<<<1>>, 5, <<2>>>>", 0, holds),
        ("unread", "FooDef", "FooDef == <<N>>\nI == INSTANCE Lib WITH H <- G\nInv == I!One = <<<<1, 1>>, 5, <<5>>>>", 0, holds),
    ] {
        let spec = format!("---- MODULE T ----\n{head}{units}\nInit == x = 2\nNext == UNCHANGED x\n====\n");
        let config = format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT H <- HDef\nCONSTANT N <- NDef\nCONSTANT Foo <- {foo}\n");
        let out = check_texts(&format!("replaced-constant-{test}"), &spec, &config, &[("Ch", constants), ("Lib", lib), ("Own", own)]);
        let all = text(&out);
        assert_eq!(out.status.code(), Some(code), "{test}: {all}");
        assert!(all.contains(said), "{test}: {all}");
    }
}

/// #312: the same where the replacement reads the constant under the name that a `WITH` gives it, or in what one says. What
/// each `Inv` says holds in TLC 1.7.4.
#[test]
fn a_replaced_definition_that_reads_a_constant_by_another_name_is_refused_where_an_instance_has_another() {
    let constants = "---- MODULE Ch ----\nCONSTANT H(_), N\nFoo == 1\n====\n";
    let lib = "---- MODULE Lib ----\nEXTENDS Ch\nOne == <<Foo>>\n====\n";
    let head = "EXTENDS Ch, Naturals\nVARIABLE x\nHDef(a) == <<a>>\nG(a) == <<a, a>>\nNDef == 5\n";
    let operator = "CONSTANT P(_)\nOwnFoo == P(2)";
    let value = "CONSTANT M\nOwnFoo == <<M>>";
    let nested = "CONSTANT P(_)\n---- MODULE In ----\nCONSTANT R(_)\nInFoo == R(2)\n====\nINSTANCE In WITH R <- P\nOwnFoo == InFoo";
    let around = "CONSTANT P(_)\n---- MODULE In ----\nInFoo == P(2)\n====\nINSTANCE In\nOwnFoo == InFoo";
    let (refused, holds) = ((5, "in an instance that has something else for what it reads"), (0, "No error has been found"));
    for (test, own, with, lib_with, foo, (code, said)) in [
        ("operator", operator, "P <- H", "H <- G", "<<2, 2>>", refused),
        ("lambda", operator, "P <- LAMBDA a : H(a)", "H <- G", "<<2, 2>>", refused),
        ("twice", nested, "P <- H", "H <- G", "<<2, 2>>", refused),
        ("around", around, "P <- H", "H <- G", "<<2, 2>>", refused),
        ("value", value, "M <- N", "N <- 9", "<<9>>", refused),
        ("expression", value, "M <- N + 1", "N <- 9", "<<10>>", refused),
        // The name that the other module has for it is not what counts.
        ("crossed", "CONSTANT N, M\nOwnFoo == <<M>>", "N <- 3, M <- N", "N <- 9", "<<9>>", refused),
        ("other-value", "CONSTANT N\nOwnFoo == <<N>>", "N <- 4", "N <- 9", "<<4>>", holds),
        ("other-operator", operator, "P <- G", "H <- LAMBDA a : 7", "<<2, 2>>", holds),
        ("same", operator, "P <- H", "H <- HDef", "<<2>>", holds),
        ("unread", operator, "P <- H", "N <- 9", "<<2>>", holds),
    ] {
        let own = format!("---- MODULE Own ----\n{own}\n====\n");
        let units = format!("INSTANCE Own WITH {with}\nI == INSTANCE Lib WITH {lib_with}\nInv == I!One = <<{foo}>>");
        let spec = format!("---- MODULE T ----\n{head}{units}\nInit == x = 2\nNext == UNCHANGED x\n====\n");
        // A constant with a plain value is no different from one that the config has a definition for.
        for (kind, n) in [("plain", "N = 5"), ("defined", "N <- NDef")] {
            let config = format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT H <- HDef\nCONSTANT {n}\nCONSTANT Foo <- OwnFoo\n");
            let files = [("Ch", constants), ("Lib", lib), ("Own", own.as_str())];
            let out = check_texts(&format!("renamed-constant-{test}-{kind}"), &spec, &config, &files);
            let all = text(&out);
            assert_eq!(out.status.code(), Some(code), "{test}, {kind}: {all}");
            assert!(all.contains(said), "{test}, {kind}: {all}");
        }
    }
}

/// #313: where the replacement reads the constant only through a constant definition that TLC has worked out before it comes
/// to the instance, that has the spec's value there. What each `Inv` says holds in TLC 1.7.4.
#[test]
fn a_replaced_definition_that_reads_a_constant_through_what_is_worked_out_has_the_specs_value() {
    let constants = "---- MODULE Ch ----\nCONSTANT H(_), N\nFoo == 1\n====\n";
    let lib = "---- MODULE Lib ----\nEXTENDS Ch\nOne == <<Foo>>\n====\n";
    let inside = "GM(a) == <<a, a>>\nL == INSTANCE Lib WITH H <- GM, N <- 9\nZ == L!One\nY == <<Z>>\n====\n";
    let mid = format!("---- MODULE Mid ----\n{inside}");
    let ext = format!("---- MODULE Ext ----\nEXTENDS Ch\nE == <<H(3), N>>\nBar == 0\n---- MODULE Inner ----\n{inside}====\n");
    let head = "VARIABLE x\nHDef(a) == <<a>>\nG(a) == <<a, a>>\nNDef == 5\n";
    let i = "I == INSTANCE Lib WITH H <- G, N <- 9\n";
    let unnamed = &i["I == ".len()..];
    let k = "K == <<H(3), N>>\n";
    let files = [("Ch", constants), ("Lib", lib), ("Ext", &ext), ("Mid", &mid)];
    let (refused, holds) = ((5, "in an instance that has something else for what it reads"), (0, "No error has been found"));
    let (specs, instances) = ("<<<<3>>, 5>>", "<<<<3, 3>>, 9>>");
    for (test, units, foo, (code, said)) in [
        ("before", format!("{k}FooDef == K\n{i}"), specs, holds),
        ("between", format!("{k}{i}FooDef == K\n"), specs, holds),
        ("through-another", format!("K0 == <<H(3), N>>\nK == K0\nFooDef == K\n{i}"), specs, holds),
        ("through-arguments", format!("{k}A(a) == <<a, K>>\nFooDef == A(2)\n{i}"), "<<2, <<<<3>>, 5>>>>", holds),
        ("extended", format!("FooDef == E\n{i}"), specs, holds),
        ("function", format!("K[j \\in {{1}}] == <<H(3), N>>\nFooDef == K[1]\n{i}"), specs, holds),
        // What has no value, and reads nothing that the instance changes, is no matter where it isn't asked for.
        ("unread", format!("K == 12 \\div 0\nFooDef == IF x = 2 THEN 1 ELSE K\n{i}"), "1", holds),
        // TLC comes to `I!One` before `K`, and has the instance's there.
        ("after", format!("{i}{k}FooDef == K\n"), instances, refused),
        // It fails at these with the spec's constant, and then works them out where they are used.
        ("fails", format!("K == 12 \\div (N - 5)\nFooDef == K\n{i}"), "3", refused),
        ("fails-in-part", format!("K == [j \\in 1..N |-> 12 \\div (N - 5)]\nFooDef == DOMAIN K\n{i}"), "1..9", refused),
        // These aren't worked out before.
        ("arguments", format!("K(a) == <<H(a), N>>\nFooDef == K(3)\n{i}"), instances, refused),
        ("let", format!("FooDef == LET K == <<H(3), N>> IN K\n{i}"), instances, refused),
        ("itself", format!("K == N\nFooDef == <<K, H(3)>>\n{i}"), "<<5, <<3, 3>>>>", refused),
        // It works `Z` out with the file that it is in, which it comes to before the spec's module.
        ("file", format!("{k}FooDef == K\nINSTANCE Mid\nRead == Z\n"), instances, refused),
        ("file-named", format!("{k}FooDef == K\nM == INSTANCE Mid\nRead == M!Y[1]\n"), instances, refused),
        ("nested-in-file", format!("{k}FooDef == K\nINSTANCE Inner\nRead == Z\n"), instances, refused),
        // It comes to a module that is nested in the spec's after `K`.
        ("nested", format!("{k}FooDef == K\n---- MODULE In ----\n{inside}INSTANCE In\nRead == Z\n"), specs, holds),
        // For a line of the config it works the instance out where it comes to `Bar`, or to a constant.
        ("line", format!("{k}FooDef == K\n{i}Read == I!One\n\\* Bar <- Read\n"), instances, refused),
        ("line-unnamed", format!("{k}FooDef == K\n{unnamed}Read == One\n\\* Bar <- Read\n"), instances, refused),
        ("line-constant", format!("CONSTANT C\n{k}FooDef == K\n{i}Read == I!One\n\\* C <- Read\n"), instances, refused),
        ("line-of-none", format!("{k}FooDef == K\n{i}BarDef == 7\n\\* Bar <- BarDef\n"), specs, holds),
    ] {
        let one = if units.contains("Read ==") { "Read" } else { "I!One" };
        let line = units.split_once("\\* ").map_or(String::new(), |(_, line)| format!("CONSTANT {line}"));
        let spec = format!(
            "---- MODULE T ----\nEXTENDS Ext, Naturals\n{head}{units}Inv == {one} = <<{foo}>>\nInit == x = 2\nNext == UNCHANGED x\n====\n"
        );
        for (kind, n) in [("plain", "N = 5"), ("defined", "N <- NDef")] {
            let config = format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT H <- HDef\nCONSTANT {n}\nCONSTANT Foo <- FooDef\n{line}");
            let out = check_texts(&format!("settled-constant-{test}-{kind}"), &spec, &config, &files);
            let all = text(&out);
            assert_eq!(out.status.code(), Some(code), "{test}, {kind}: {all}");
            assert!(all.contains(said), "{test}, {kind}: {all}");
        }
    }
}

#[test]
fn a_file_that_is_not_utf_8_is_an_error() {
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("not-utf-8.json");
    std::fs::write(&file, b"[\"\xff\"]").expect("write the file");
    let json = std::fs::read_to_string(checks().join("newer/Json.tla")).expect("read the module");
    let spec = format!("{HEAD}INSTANCE Json\nASSUME JsonDeserialize({:?}) = <<>>\n====\n", file.display().to_string());
    let out = check_texts("not-utf-8", &spec, "", &[("Json", &json)]);
    let said = text(&out);
    assert!(out.status.code() == Some(5) && said.contains("isn't UTF-8"), "{said}");
}

/// Where README.md says that tlala's answer isn't TLC's.
#[test]
fn what_differs_from_tlc_is_as_the_readme_says() {
    let clocks = std::fs::read_to_string(checks().join("newer/VectorClocks.tla")).expect("read the module");
    let svg = std::fs::read_to_string(checks().join("newer/SVG.tla")).expect("read the module");
    for (test, spec, config, code) in [
        ("itself", "ASSUME (Nat \\cup {1}) = (Nat \\cup {1}) /\\ [{} -> {}] = [{} -> {1}]\n", "", 0),
        ("always", "VARIABLE x\nS == x = 0 /\\ [][x' = 1 - x]_x\nP == <>TRUE\n", "SPECIFICATION S\nPROPERTY P\n", 0),
        (
            "lambda",
            "VARIABLE x\nS == x = 0 /\\ [][x' = 1 - x]_x\nF(P(_)) == {n \\in Nat : P(n)}\nV == F(LAMBDA n : n > x)\nI == 9 \\in V\n",
            "SPECIFICATION S\nINVARIANT I\n",
            0,
        ),
        ("empty", "ASSUME [[i \\in {} |-> 1] EXCEPT ![\"a\"] = 1] = <<>>\n", "", 5),
        ("record", "ASSUME [i \\in {\"a\", \"b\"} |-> 1] # <<1>>\n", "", 5),
        ("is-a-bag", "INSTANCE Bags\nASSUME ~IsABag(3)\n", "", 5),
        ("bag-union", "INSTANCE Bags\nASSUME BagUnion({3}) = 3\n", "", 5),
        ("stays", "VARIABLE x\nS == x = 0 /\\ [][UNCHANGED x]_x\nP == [][Head(<<>>) = 1]_x\n", "SPECIFICATION S\nPROPERTY P\n", 0),
        ("no-action", "VARIABLE x\nInit == x = 0\nNext == \\E i \\in {} : x' = i\n", "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n", 0),
        (
            "point-exact",
            "INSTANCE SVG\nASSUME PointOnLine([x |-> -2000000000, y |-> 0], [x |-> -1999999999, y |-> 0], 2000000000).x = -1999999999\n",
            "",
            0,
        ),
        (
            "point-function",
            "INSTANCE SVG\nASSUME PointOnLine([i \\in {\"x\", \"y\"} |-> 0], [x |-> -5, y |-> 4], 2) = [x |-> -2, y |-> 2]\n",
            "",
            0,
        ),
        (
            "point-half-exact",
            "INSTANCE SVG\nASSUME PointOnLine([x |-> 5000000, y |-> 0], [x |-> -2142483646, y |-> 0], -2147483647).x = 5000000\n",
            "",
            0,
        ),
        (
            "point-far-by-none",
            "INSTANCE SVG\nASSUME PointOnLine([x |-> -2000000000, y |-> 0], [x |-> 2000000000, y |-> 0], 0).x = 2147483647\n",
            "",
            5,
        ),
        ("point-sum", "INSTANCE SVG\nASSUME PointOnLine([x |-> 2147483647, y |-> 0], [x |-> 0, y |-> 0], -1).x = 2147483647\n", "", 5),
        ("point-segment", "INSTANCE SVG\nASSUME PointOnLine([x |-> 5, y |-> 0], [x |-> 0, y |-> 0], -2147483647 - 1).x = 5\n", "", 5),
        ("point-too-far", "INSTANCE SVG\nASSUME PointOnLine([x |-> -2000000000, y |-> 0], [x |-> 2000000000, y |-> 0], 2).x = 0\n", "", 5),
        (
            "concurrent-by-sums",
            "INSTANCE VectorClocks\nASSUME CausalOrder(<<[a |-> 2], [b |-> 1], [c |-> 1]>>, LAMBDA l : l, LAMBDA l : \"a\", LAMBDA c : {}) = <<[b |-> 1], [c |-> 1], [a |-> 2]>>\n",
            "",
            0,
        ),
        (
            "clock-with-a-gap",
            "INSTANCE VectorClocks\nASSUME CausalOrder(<<[a |-> 3, b |-> 1], [a |-> 1]>>, LAMBDA l : l, LAMBDA l : \"a\", LAMBDA c : {}) = <<[a |-> 1], [a |-> 3, b |-> 1]>>\n",
            "",
            0,
        ),
        (
            "clock-without-its-node",
            "INSTANCE VectorClocks\nASSUME CausalOrder(<<[b |-> 1]>>, LAMBDA l : l, LAMBDA l : \"a\", LAMBDA c : {}) = <<[b |-> 1]>>\n",
            "",
            0,
        ),
        (
            "large-clock",
            "INSTANCE VectorClocks\nASSUME CausalOrder(<<[a |-> 2000000000, b |-> 2000000000]>>, LAMBDA l : l, LAMBDA l : \"a\", LAMBDA c : {}) = <<>>\n",
            "",
            5,
        ),
        (
            "equal-clocks",
            "INSTANCE VectorClocks\nASSUME CausalOrder(<<1, 2>>, LAMBDA l : <<1>>, LAMBDA l : 1, LAMBDA c : {1}) # <<>>\n",
            "",
            5,
        ),
        (
            "generated",
            "VARIABLE x\nInit == x = 0\nNext == LET a == x < 5 \\/ x < 4 IN a /\\ x' = x + 1\nP == TLCGet(\"stats\").generated = 6\n",
            "INIT Init\nNEXT Next\nPOSTCONDITION P\nCHECK_DEADLOCK FALSE\n",
            0,
        ),
        (
            "failed-argument",
            "VARIABLE x\nInit == x = {}\nT(a, b) == Cardinality(x) < 3 /\\ x' = x \\cup {a}\n\
             Next == T(RandomElement(1..1000000), Head(<<>>))\nOne == Cardinality(x) <= 1\n",
            "INIT Init\nNEXT Next\nINVARIANT One\nCHECK_DEADLOCK FALSE\n",
            0,
        ),
        ("random-subsets", "INSTANCE Randomization\nASSUME Cardinality(RandomSubset(9, SUBSET (1..100))) = 9\n", "", 0),
        ("random-tuples", "INSTANCE Randomization\nASSUME Cardinality(RandomSubset(9, (1..10000) \\X (1..10000))) = 9\n", "", 0),
        ("random-listed", "INSTANCE Randomization\nASSUME RandomSubset(9, (1..100000000) \\cup {0}) # {}\n", "", 5),
        // TLC doesn't read what an instance replaces in a module that defines nothing.
        ("decimal-for-nothing", "---- MODULE M ----\nCONSTANT c\n====\nINSTANCE M WITH c <- 1.5\n", "", 5),
        ("bag-of-all", "INSTANCE Bags\nASSUME BagOfAll(LAMBDA q : \"k\", <<2, 1>>) = [k |-> 3]\n", "", 0),
    ] {
        let out =
            check_texts(&format!("differs-{test}"), &format!("{HEAD}{spec}====\n"), config, &[("VectorClocks", &clocks), ("SVG", &svg)]);
        assert_eq!(out.status.code(), Some(code), "{test}: {}", text(&out));
    }
}

/// Listing the union fails halfway, and the other side has the answer: what was listed by then is no part of the
/// set around it.
#[test]
fn a_set_that_cannot_be_listed_leaves_nothing_behind() {
    let sum = "ASSUME {i \\in 1..2 : i \\in ({1, 2} \\cup (UNION {{0, 1}, {n \\in Nat : n > 2}}))} = {1, 2}\n";
    let out = check_text("caught", &format!("{HEAD}{sum}====\n"), "");
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
}

/// `[]<><<A>>_v` compares `v` without working out the comparison, and an error in it still says where it is.
#[test]
fn an_error_in_comparing_a_subscript_has_its_place() {
    let out = check(&checks().join("Unlike.tla"), &checks().join("Unlike.turned.cfg"), &[]);
    assert!(text(&out).contains("Unlike.tla:9:47: can't compare"), "{}", text(&out));
}

/// Registers are the same whatever `--workers` says, on levels large enough for several threads.
#[test]
fn registers_do_not_depend_on_the_threads() {
    let spec = format!(
        "{HEAD}VARIABLE x\nASSUME TLCSet(1, 0) /\\ TLCSet(2, FALSE)\nInit == x \\in 0..999\nNext == x < 1000 /\\ x' = x + 1000\n\
         Spec == Init /\\ [][Next]_x\nMark == TLCSet(1, TLCGet(1) + 1) /\\ IF x = 1999 THEN TLCSet(2, TRUE) ELSE TRUE\n\
         Seen == TLCGet(2) /\\ TLCGet(1) = 2000\nNotSeen == ~TLCGet(2)\n\
         Steps == x < 1000 /\\ x' = x + 1000 /\\ TLCSet(1, TLCGet(1) + 1)\nTimes == Init /\\ [][Steps]_x\nStepped == TLCGet(1) = 1000\n\
         Stays == <>[](x >= 0)\nShown == x\nFair == Times /\\ WF_x(Steps)\nReads == <>[](x < TLCGet(1) + 1000)\nSets == <>[](x >= 0 /\\ TLCSet(1, 0))\n====\n"
    );
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("registers");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("T.tla"), spec).expect("write the spec");
    for (config, code, says) in [
        ("SPECIFICATION Spec\nINVARIANT Mark\nPOSTCONDITION Seen\n", 0, "No error"),
        ("SPECIFICATION Spec\nINVARIANT Mark\nPOSTCONDITION NotSeen\n", 10, "Postcondition NotSeen is false"),
        ("SPECIFICATION Times\nPOSTCONDITION Stepped\n", 0, "No error"),
        // The view has the steps worked out once more for the property.
        ("SPECIFICATION Times\nVIEW Shown\nPROPERTY Stays\nPOSTCONDITION Stepped\n", 0, "No error"),
        // TLC does it again for each step that it compares.
        ("SPECIFICATION Fair\nPROPERTY Stays\n", 5, "`TLCSet` in a temporal property or the fairness"),
        ("SPECIFICATION Spec\nPROPERTY Sets\nPOSTCONDITION Seen\n", 5, "`TLCSet` in a temporal property"),
        // It reads what was there once the steps of each state were found, and leaves the registers as they were.
        ("SPECIFICATION Spec\nINVARIANT Mark\nPROPERTY Reads\nPOSTCONDITION Seen\n", 0, "No error"),
        ("SPECIFICATION Spec\nINVARIANT Mark\nPROPERTY Reads\nVIEW Shown\n", 5, "with a `VIEW`"),
    ] {
        std::fs::write(dir.join("T.cfg"), format!("{config}CHECK_DEADLOCK FALSE\n")).expect("write the config");
        for workers in ["1", "4"] {
            let out = Command::new(env!("CARGO_BIN_EXE_tlala"))
                .arg("check")
                .arg(dir.join("T.tla"))
                .args(["--workers", workers])
                .output()
                .expect("run tlala");
            let said = text(&out);
            assert_eq!(out.status.code(), Some(code), "{config} {workers}: {said}");
            assert!(said.contains(says), "{config} {workers}: {said}");
        }
    }
}

/// How many threads look makes no difference to the answer, nor to how much there is.
#[test]
fn threads_do_not_change_the_answer() {
    for config in ["Names.cfg", "Names.few.cfg", "Names.symmetry.cfg", "Clock.cfg"] {
        let spec = checks().join(format!("{}.tla", config.split('.').next().expect("a name")));
        let answers: Vec<_> = ["1", "3", "8"]
            .iter()
            .map(|n| {
                let out = Command::new(env!("CARGO_BIN_EXE_tlala"))
                    .arg("check")
                    .arg(&spec)
                    .arg("--config")
                    .arg(checks().join(config))
                    .args(["--workers", n])
                    .output()
                    .expect("run tlala");
                let said = text(&out);
                // A search that stops at a violation has seen more or fewer states by then.
                let states = if out.status.success() { distinct(&said) } else { None };
                (out.status.code(), said.lines().next().map(str::to_owned), trace(&said), states)
            })
            .collect();
        assert!(answers.iter().all(|a| *a == answers[0]), "{config}: {answers:?}");
    }
}

#[test]
fn no_deadlock_is_the_configs_check_deadlock() {
    let (spec, config) = (checks().join("Clock.tla"), checks().join("Clock.stops.cfg"));
    assert_eq!(check(&spec, &config, &[]).status.code(), Some(11));
    assert_eq!(check(&spec, &config, &["--no-deadlock"]).status.code(), Some(0));
}

/// A recursive operator has its arguments' values, so one that primes a parameter is refused by name where
/// an argument reads variables, never taken for the value in the present state. TLC refuses these too:
/// "Argument 1 of recursive operator R is primed".
#[test]
fn a_recursive_operator_that_primes_its_parameter_is_refused() {
    let held = "---- MODULE Held ----\nEXTENDS Naturals\nSame(v) == v' = v\n====\n";
    for (test, units, last) in [
        ("direct", "", "v' = v"),
        ("member", "I == INSTANCE Held\n", "I!Same(v)"),
        ("parameter", "I(k) == INSTANCE Held\n", "I(1)!Same(v)"),
        ("let-member", "", "LET J == INSTANCE Held IN J!Same(v)"),
        ("let-bound", "", "LET f[i \\in 1..v'] == i IN DOMAIN f = 1..v"),
        ("minus", "-. a == a' = a\n", "-v"),
    ] {
        let spec = format!(
            "---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\n{units}RECURSIVE R(_, _)\n\
             R(v, n) == IF n = 0 THEN {last} ELSE R(v, n - 1)\n\
             Init == x = 0\nNext == x' \\in 0..3 /\\ ~R(x, 1)\nInv == x < 3\n====\n"
        );
        let config = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let out = check_texts(&format!("primed-{test}"), &spec, config, &[("Held", held)]);
        let said = text(&out);
        assert_eq!(out.status.code(), Some(1), "{test}: {said}");
        assert!(said.contains("argument 1 of the recursive `R` is primed"), "{test}: {said}");
    }
}

/// What tlala can't work out as TLC does is refused, never answered with something else of the same name or place.
#[test]
fn what_would_be_read_wrong_is_refused() {
    let held = "---- MODULE Held ----\nEXTENDS Naturals\nCONSTANT c\n\
                f[n \\in 0..1] == IF n = 0 THEN (IF \\A k \\in {0} : k = 0 THEN c ELSE 0) ELSE f[n - 1]\nIs == c\n====\n";
    for (defs, config, says) in [
        (
            "P == [][LET f[n \\in 0..1] == IF n = 0 THEN x ELSE f[n - 1]' IN f[1] = x']_x\nInv == TRUE",
            "PROPERTY P\n",
            "a prime or an `ENABLED` of a recursive definition of a LET in itself",
        ),
        (
            "G(m) == LET RECURSIVE A(_), B(_)\n A(n) == IF n = 0 THEN 0 ELSE B(n - 1)\n B(n) == IF n = 0 THEN 1 ELSE A(n - 1)\n \
             IN A(m)\nB(n) == 0\nInv == G(x) = 0",
            "",
            "`B` is used in its LET before",
        ),
        (
            "J(c) == INSTANCE Held\nG(m) == LET f[n \\in 0..1] == IF n = 0 THEN 1 ELSE J(f[n - 1])!Is IN f[m]\n\
             f[n \\in 0..1] == 0\nInv == x = 1 => G(x) = 0",
            "",
            "`f` is used in its LET before",
        ),
        (
            "Inv == LET RECURSIVE R(_, _)\n R(T(_), n) == IF n = 0 THEN T(x) ELSE R(LAMBDA a : R(T, n - 1) + a, 0)\n IN R(LAMBDA a : a, 1) = x",
            "",
            "a recursive definition is used inside another one in its LET",
        ),
        (
            "RECURSIVE R(_, _)\nUse == R(1, 2)\nR(T(_), n) == IF n = 0 THEN T(x) ELSE R(T, n - 1)\nInv == Use = x",
            "",
            "a value stands for an operator here",
        ),
        ("E == ENABLED (x = 0)\nP == [][E']_x\nInv == TRUE", "PROPERTY P\n", "`ENABLED` in the next state"),
        ("Op == x = 0 /\\ TRUE\nOther == TRUE /\\ TRUE\nInv == Op!1", "CONSTANT Op <- Other\n", "a part of `Op`, which the config"),
    ] {
        let spec = format!("---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\n{held}{defs}\nInit == x = 0\nNext == x' = 1 - x\n====\n");
        let out = check_text("wrong", &spec, &format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{config}"));
        let said = text(&out);
        assert_eq!(out.status.code(), Some(5), "{defs}: {said}");
        assert!(said.contains(says), "{defs}: {said}");
    }
}

/// Named in the README: a `LAMBDA` that a recursive operator gives itself says what it says where it is written. TLC 1.7.4
/// reads its names where it is used, `n` as the last call has it, and doesn't come to an end where it uses the operator that it
/// takes the place of.
#[test]
fn a_lambda_that_a_recursive_operator_gives_itself_has_the_names_around_it() {
    for (defs, states) in [
        // TLC says 0 for both.
        (
            "R(T(_), n) == IF n = 0 THEN T(x) ELSE R(LAMBDA a : a + n, n - 1)\nInv == R(LAMBDA a : 9, 1) = x + 1 /\\ R(LAMBDA a : 9, 2) = x + 1",
            2,
        ),
        // TLC finds a step to 2 where the spec has one to 3 and to 6, and one that isn't there: `n` is 0 or 1 in it.
        ("To(k) == x' = k\nR(T(_), n) == IF n = 0 THEN T(5) ELSE T(n) \\/ R(LAMBDA a : x' = a + n, n - 1)\nNext == x < 2 /\\ R(To, 2)", 4),
        // TLC runs out of stack.
        ("R(T(_), n) == IF n = 0 THEN T(x) ELSE R(LAMBDA a : T(a) + n, n - 1)\nInv == R(LAMBDA a : a * 2, 3) = x * 2 + 6", 2),
        (
            "Ap(T(_), a) == T(a)\nR(T(_), n) == IF n = 0 THEN T(x) ELSE Ap(LAMBDA a : R(LAMBDA b : T(b), a), n - 1)\nInv == R(LAMBDA a : a, 2) = x",
            2,
        ),
        ("To(k) == x' = k % 5\nR(T(_), n) == IF n = 0 THEN T(0) ELSE T(n) \\/ R(LAMBDA a : T(a + 1), n - 1)\nNext == R(To, 2)", 2),
    ] {
        let next = if defs.contains("Next ==") { "" } else { "Next == x' = 1 - x\n" };
        let spec = format!("---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\nRECURSIVE R(_, _)\n{defs}\nInit == x = 0\n{next}====\n");
        let invariant = if defs.contains("Inv ==") { "INVARIANT Inv\n" } else { "" };
        let out = check_text("lambda", &spec, &format!("INIT Init\nNEXT Next\n{invariant}CHECK_DEADLOCK FALSE\n"));
        let said = text(&out);
        assert_eq!((out.status.code(), distinct(&said)), (Some(0), Some(states.to_string())), "{defs}: {said}");
    }
}

/// Named in the README: in a condition of an `Init`, TLC 1.7.4 reads the register again at the second `c`, and finds no
/// initial state.
#[test]
fn a_register_read_with_a_variable_in_an_init_is_read_once() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
                Init == TLCSet(1, 0) /\\ x = 1 /\\ LET c == x + TLCGet(1) IN c = 1 /\\ TLCSet(1, 3) /\\ c = 1\nNext == UNCHANGED x\n====\n";
    let out = check_text("register", spec, "INIT Init\nNEXT Next\n");
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    assert!(text(&out).contains("1 distinct states found"), "{}", text(&out));
}

/// tlala knows the modules for proofs only by name, so it can't say that one of them doesn't have a name: not in an
/// instance with a name of its own either, nor in one of a module that has it from there. `compare/small.py` can't
/// record these, as TLC doesn't come with those modules.
#[test]
fn names_of_a_module_for_proofs_are_taken() {
    let more = [
        ("Uses", "---- MODULE Uses ----\nEXTENDS NaturalsInduction\nCONSTANT N\nA == N\n====\n"),
        ("Holds", "---- MODULE Holds ----\nW == INSTANCE WellFoundedInduction\nA == 1\n====\n"),
        ("Plain", "---- MODULE Plain ----\nA == 1\n====\n"),
    ];
    for (units, refused) in [
        ("W == INSTANCE WellFoundedInduction\nD(R, S) == W!IsWellFoundedOn(R, S)", None),
        ("W == INSTANCE TLAPS\nD == W!SMT", None),
        ("F == INSTANCE FiniteSetTheorems\nD == F!Any(LAMBDA a : a, 1)", None),
        ("S == INSTANCE SequenceTheorems\nD == LET T == INSTANCE SequenceTheorems IN T!Any(S!Other)", None),
        ("I(N) == INSTANCE Uses\nD == I(1)!NatInductiveDefHypothesis(1, 2, 3)", None),
        ("H == INSTANCE Holds\nD(R, S) == H!W!IsWellFoundedOn(R, S)", None),
        // What is known of them is still looked at.
        ("I(N) == INSTANCE Uses\nD == I(1, 2)!Any", Some("`I` takes one argument")),
        ("I(N) == INSTANCE Uses\nD == I(1)!A(2)", Some("`I!A` takes one argument")),
        ("H == INSTANCE Holds\nD == H!Any", Some("the module of `H` has no `Any`")),
        ("W == INSTANCE WellFoundedInduction\nP == INSTANCE Plain\nD == P!Any", Some("the module of `P` has no `Any`")),
        ("W == INSTANCE WellFoundedInduction\nD == IsWellFoundedOn(1, 2)", Some("`IsWellFoundedOn` isn't defined")),
    ] {
        let spec = SPEC.replace("OK ==", &format!("{units}\nOK =="));
        let out = check_texts("proofs", &spec, CONFIG, &more);
        let said = text(&out);
        assert_eq!(out.status.code(), Some(i32::from(refused.is_some())), "{units}: {said}");
        assert!(said.contains(refused.unwrap_or("2 distinct states found")), "{units}: {said}");
    }
}

/// `--library`: a module beside the spec comes first, then the first folder that has it.
#[test]
fn modules_are_found_in_a_library() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("check-library");
    for (file, text) in [
        (
            "spec/T.tla",
            "---- MODULE T ----\nEXTENDS Near, Far, Deep\nVARIABLE x\nInit == x = <<near, far, deep>>\nNext == x' = x\nIs == x = <<1, 2, 3>>\n====\n",
        ),
        ("spec/T.cfg", "INIT Init\nNEXT Next\nINVARIANT Is\n"),
        ("spec/Near.tla", "---- MODULE Near ----\nnear == 1\n====\n"),
        ("one/Near.tla", "---- MODULE Near ----\nnear == 9\n====\n"),
        ("one/Far.tla", "---- MODULE Far ----\nEXTENDS Deep\nfar == 2\n====\n"),
        ("two/Far.tla", "---- MODULE Far ----\nfar == 9\n====\n"),
        ("two/Deep.tla", "---- MODULE Deep ----\ndeep == 3\n====\n"),
    ] {
        let path = dir.join(file);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("make the test directory");
        std::fs::write(path, text).expect("write a module");
    }
    let run = |folders: &[&str]| {
        let mut run = Command::new(env!("CARGO_BIN_EXE_tlala"));
        run.arg("check").arg(dir.join("spec/T.tla"));
        for f in folders {
            run.arg("--library").arg(dir.join(f));
        }
        let out = run.output().expect("run tlala");
        (out.status.code(), text(&out))
    };
    let (both, one, none) = (run(&["one", "two"]), run(&["one"]), run(&["one", "three"]));
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    assert_eq!(both.0, Some(0), "{}", both.1);
    assert!(one.0 == Some(4) && one.1.contains("no `Deep.tla` beside it or in a `--library`"), "{}", one.1);
    assert!(none.0 == Some(3) && none.1.contains("three: `--library` takes a folder"), "{}", none.1);
}

/// The search goes on from one state of those with one view, so what only the others reach is never seen: TLC passes
/// the properties here that the specs break.
#[test]
fn a_view_that_makes_one_state_of_two_is_refused_with_a_temporal_property() {
    for (init, next, view, property) in [
        ("x = 0 /\\ y = 0", "x' = 1 - x /\\ y' = y", "0", "[]<>(x = 1)"),
        // No step leads to the initial state that isn't kept, though the property says the same of both.
        ("x = 0 /\\ y \\in 0..2", "x' = 1 - x /\\ y' = y", "x", "<>(x = 0)"),
        // The two states say the same, and only what comes after the one that isn't kept breaks it.
        ("x = 0 /\\ y = 0", "x' = x /\\ y < 3 /\\ y' = y + 1", "x", "[]<>(y < 2)"),
        ("x = 0 /\\ y = 0", "x' = (IF x < 3 THEN x + 1 ELSE 3) /\\ y' = 1 - y", "y", "<>[](x < 3)"),
    ] {
        let spec = format!(
            "---- MODULE T ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == {init}\nNext == {next}\nV == {view}\nP == {property}\n====\n"
        );
        let out = check_text("view", &spec, "INIT Init\nNEXT Next\nVIEW V\nPROPERTY P\nCHECK_DEADLOCK FALSE\n");
        let said = text(&out);
        assert_eq!(out.status.code(), Some(5), "{property}: {said}");
        assert!(said.contains("the `VIEW` makes one state of two"), "{property}: {said}");
    }
}

/// A `VIEW` with which no two states are one is checked as without it.
#[test]
fn a_view_that_tells_all_states_apart_is_checked_with_a_temporal_property() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x' = 1 - x /\\ y' = y\n\
                V == <<y, x>>\nP == []<>(x = 1)\nQ == <>[](x = 1)\n====\n";
    for property in ["P", "Q"] {
        let config = format!("INIT Init\nNEXT Next\nVIEW V\nPROPERTY {property}\n");
        let out = check_text("view-apart", spec, &config);
        assert_eq!(out.status.code(), Some(13), "{property}: {}", text(&out));
    }
}

/// The order that TLC has the variables in follows from how many names there are, and tlala doesn't know those of `TLAPS`.
#[test]
fn a_view_with_a_symmetry_needs_to_know_every_name() {
    let spec = "---- MODULE T ----\nEXTENDS TLC, TLAPS\nCONSTANT P\nVARIABLES x, y\nInit == x \\in P /\\ y \\in P\nNext == UNCHANGED <<x, y>>\n\
                V == x\nS == Permutations(P)\n====\n";
    let config = "CONSTANT P = {a, b}\nINIT Init\nNEXT Next\nVIEW V\nSYMMETRY S\n";
    let out = check_text("view-names", spec, config);
    let said = text(&out);
    assert_eq!(out.status.code(), Some(5), "{said}");
    assert!(said.contains("in a spec that uses `TLAPS`"), "{said}");
}

/// The steps are worked out again for a temporal property with a `VIEW`.
#[test]
fn what_next_prints_is_printed_once_with_a_view() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == PrintT(<<\"from\", x>>) /\\ x' = 1 - x\nV == x\nP == []<>(x = 0) \\/ <>[](x = 0)\nF == Init /\\ [][Next]_x /\\ WF_x(Next)\n====\n";
    let count = |config: &str| {
        let said = text(&check_text("view-prints", spec, config));
        assert!(said.contains("No error has been found"), "{said}");
        said.matches("\"from\"").count()
    };
    assert_eq!(count("SPECIFICATION F\nVIEW V\nPROPERTY P\n"), count("SPECIFICATION F\nPROPERTY P\n"));
}

#[test]
fn a_step_that_uses_itself_in_a_way_that_is_not_checked_is_refused() {
    for (defs, config, says) in [
        // Each of its steps is found on the way: with a walk back through all the calls this would take minutes.
        ("RECURSIVE R(_)\nR(n) == x' = 0 \\/ R(n + 1)\nNext == R(1)", "", "`R` calls itself more than 60000 times deep"),
        (
            "Next == LET RECURSIVE R(_, _)\n R(T(_), n) == IF n = 0 THEN T(1) ELSE R(LAMBDA a : R(T, n - 1), 0)\n IN R(LAMBDA a : x' = a, 1)",
            "",
            "a recursive definition is used inside another one in its LET",
        ),
        (
            "Next == LET RECURSIVE A(_), B(_)\n A(n) == IF n = 0 THEN x' = 0 ELSE B(n - 1)\n \
             B(n) == IF n = 0 THEN x' = 1 ELSE A(n - 1)\n IN A(1)",
            "",
            "`B` is used in its LET before",
        ),
        (
            "Next == LET RECURSIVE A(_)\n A(n) == LET RECURSIVE B(_)\n B(m) == IF m = 0 THEN A(n - 1) ELSE B(m - 1)\n \
             IN IF n = 0 THEN x' = 1 - x ELSE B(1)\n IN A(1)",
            "",
            "a recursive definition is used inside another one in its LET",
        ),
        ("RECURSIVE R(_)\nR(n) == IF n = 0 THEN x' = 0 ELSE R(n + 1)\nNext == R(1)", "", "`R` calls itself more than 60000 times deep"),
    ] {
        let spec = format!("---- MODULE T ----\nEXTENDS Naturals\nVARIABLE x\n{defs}\nInit == x = 0\n====\n");
        let out = check_text("step", &spec, &format!("INIT Init\nNEXT Next\n{config}"));
        let said = text(&out);
        assert_eq!(out.status.code(), Some(5), "{defs}: {said}");
        assert!(said.contains(says), "{defs}: {said}");
    }
}

#[test]
fn tlcget_is_refused_where_it_has_no_one_answer() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\n\
                Late == <>(TLCGet(\"level\") > 2)\nSteps == [][TLCGet(\"level\") = x + 1]_x\nEnds == <>(x = 3)\nSeen == <<x, TLCGet(\"level\")>>\n\
                Fair == Init /\\ [][Next]_x /\\ WF_x(TLCGet(\"level\") < 9 /\\ Next)\nCount == TLCGet(\"distinct\") > 0\n\
                Leads == x = 0 ~> TLCGet(\"queue\") = 0\nStill == <>[](TLCGet(\"queue\") = 0)\nFew == TLCGet(\"distinct\") < 3\n\
                Reads == Next /\\ Few\nPlain == x\nQuick == TLCGet(\"duration\") < 1000\n\
                Timed == Next /\\ Quick\nTimes == <<x, Quick>>\nSoon == []<>Quick\nName == \"duration\"\nNamed == <>[](TLCGet(Name) < 1000)\n\
                Hurry == Init /\\ [][Next]_x /\\ WF_x(Quick /\\ Next)\n====\n";
    let along = "it isn't in a `[]<>` or `<>[]` alone";
    for (config, code, says) in [
        ("INIT Init\nNEXT Next\nPROPERTY Late\n", 5, along),
        ("INIT Init\nNEXT Next\nPROPERTY Leads\n", 5, along),
        ("SPECIFICATION Fair\nPROPERTY Ends\n", 0, "No error has been found"),
        ("INIT Init\nNEXT Next\nPROPERTY Steps\n", 0, "No error has been found"),
        ("SPECIFICATION Fair\nVIEW Seen\nPROPERTY Ends\n", 0, "No error has been found"),
        ("SPECIFICATION Fair\nVIEW Seen\nPROPERTY Still\n", 5, "with a `VIEW`, can't be checked"),
        ("SPECIFICATION Fair\nVIEW Plain\nPROPERTY Soon\n", 5, "in a temporal property or the fairness and with a `VIEW`"),
        ("SPECIFICATION Fair\nVIEW Plain\nPROPERTY Named\n", 5, "in a temporal property or the fairness and with a `VIEW`"),
        ("SPECIFICATION Hurry\nVIEW Plain\nPROPERTY Ends\n", 5, "in a temporal property or the fairness and with a `VIEW`"),
        ("SPECIFICATION Fair\nPROPERTY Soon\n", 0, "No error has been found"),
        ("SPECIFICATION Hurry\nPROPERTY Ends\n", 0, "No error has been found"),
        // The search ends within `Few`, and the steps are worked out again after it.
        ("INIT Init\nNEXT Next\nVIEW Plain\nPROPERTY Ends\nCONSTRAINT Few\n", 5, "in `Next`, a constraint or the `VIEW`"),
        ("INIT Init\nNEXT Next\nVIEW Plain\nPROPERTY Ends\nACTION_CONSTRAINT Few\n", 5, "in `Next`, a constraint or the `VIEW`"),
        ("INIT Init\nNEXT Reads\nVIEW Plain\nPROPERTY Ends\n", 5, "in `Next`, a constraint or the `VIEW`"),
        ("INIT Init\nNEXT Next\nVIEW Plain\nPROPERTY Ends\nCONSTRAINT Quick\n", 5, "in `Next`, a constraint or the `VIEW`"),
        ("INIT Init\nNEXT Next\nVIEW Plain\nPROPERTY Ends\nACTION_CONSTRAINT Quick\n", 5, "in `Next`, a constraint or the `VIEW`"),
        ("INIT Init\nNEXT Timed\nVIEW Plain\nPROPERTY Ends\n", 5, "in `Next`, a constraint or the `VIEW`"),
        ("INIT Init\nNEXT Next\nVIEW Times\nPROPERTY Ends\n", 5, "in `Next`, a constraint or the `VIEW`"),
        ("INIT Init\nNEXT Next\nVIEW Plain\nCONSTRAINT Quick\n", 0, "No error has been found"),
        ("SPECIFICATION Fair\nPROPERTY Ends\nCONSTRAINT Quick\n", 0, "No error has been found"),
        ("INIT Init\nNEXT Next\nVIEW Plain\nCONSTRAINT Few\n", 0, "No error has been found"),
        ("INIT Init\nNEXT Next\nPROPERTY Ends\nCONSTRAINT Few\n", 13, "Ends is violated"),
        ("INIT Init\nNEXT Next\nVIEW Seen\n", 0, "No error has been found"),
        ("INIT Init\nNEXT Next\nINVARIANT Count\n", 0, "No error has been found"),
    ] {
        let out = check_text("level", spec, &format!("{config}CHECK_DEADLOCK FALSE\n"));
        let said = text(&out);
        assert_eq!(out.status.code(), Some(code), "{config}: {said}");
        assert!(said.contains(says), "{config}: {said}");
    }
}

#[test]
fn a_view_without_a_variable_is_refused() {
    let spec = "---- MODULE T ----\nCONSTANT P\nVARIABLE x\nInit == x \\in P\nNext == x' \\in P\nSame == P\nZero == 0\nWord == \"a\"\nAlso == Zero\n====\n";
    for (view, code) in [("Same", 5), ("Zero", 0), ("Word", 0), ("Also", 5)] {
        let out = check_text("same-view", spec, &format!("CONSTANT P = {{a, b}}\nINIT Init\nNEXT Next\nVIEW {view}\n"));
        assert_eq!(out.status.code(), Some(code), "{view}: {}", text(&out));
    }
}

/// Such a step leads to a state of its own if the `VIEW` has the level in it. TLC says the same, but fails to write
/// the whole behavior: `Idle` in `tests/checks` has the cases that it has an answer for.
#[test]
fn an_invariant_with_the_level_is_asked_after_a_step_that_changes_nothing() {
    let spec = "---- MODULE T ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSeen == <<x, TLCGet(\"level\")>>\n\
                Short == TLCGet(\"level\") < 5\nFew == TLCGet(\"level\") < 3\n====\n";
    let out = check_text("level-idle", spec, "INIT Init\nNEXT Next\nVIEW Seen\nCONSTRAINT Short\nINVARIANT Few\n");
    let said = text(&out);
    assert_eq!(out.status.code(), Some(12), "{said}");
    assert!(said.contains("Few is violated"), "{said}");
    assert_eq!(trace(&said), 4, "{said}");
}

/// Specs of a few modules that print what they read, and TLC's answer to each or why it is refused.
mod nests {
    use super::{check_texts, text};

    pub(super) fn module(name: &str, units: &str) -> String {
        format!("---- MODULE {name} ----\n{units}\n====\n")
    }

    pub(super) fn spec(head: &str, units: &str, show: &str) -> String {
        module("T", &format!("EXTENDS TLC, {head}\nVARIABLE x\n{units}\nInit == x = 2\nNext == UNCHANGED x\nShow == PrintT({show})"))
    }

    pub(super) fn run(test: &str, cfg: &str, t: String, more: &[(&str, String)], want: Result<&str, &str>) {
        let cfg = format!("{cfg}\nINIT Init\nNEXT Next\nINVARIANT Show\n");
        let more: Vec<_> = more.iter().map(|(name, units)| (*name, module(name, units))).collect();
        let more: Vec<_> = more.iter().map(|(name, text)| (*name, text.as_str())).collect();
        let out = check_texts(test, &t, &cfg, &more);
        let said = text(&out);
        match want {
            Ok(value) => assert!(out.status.success() && said.lines().any(|l| l == value), "{test}: {said}"),
            Err(why) => assert!(out.status.code() == Some(5) && said.contains(why), "{test}: {said}"),
        }
    }
}

#[test]
fn an_operator_constant_given_to_an_instance_is_found_where_it_is_used() {
    use nests::{module, run, spec};

    // An operator constant that the config replaces, given to an instance before the spec's module has what replaces it (#246).
    let lib = ("Lib", "CONSTANT H(_)\nOne == H(1)\nTwo(a) == H(a)".to_owned());
    let base = ("Base", "CONSTANT Hash(_)\nINSTANCE Lib WITH H <- Hash".to_owned());
    let hash = "CONSTANT Hash <- HashDef";
    let t = spec("Base", "HashDef(a) == <<a>>", "<<One, Two(2), x>>");
    run("operator-replaced", hash, t.clone(), &[lib.clone(), base.clone()], Ok("<<<<1>>, <<2>>, 2>>"));
    let same = [("Lib", lib.1.replace('H', "Hash")), ("Base", "CONSTANT Hash(_)\nINSTANCE Lib".to_owned())];
    run("operator-by-name", hash, t.clone(), &same, Ok("<<<<1>>, <<2>>, 2>>"));
    let twice = [
        ("Low", lib.1.clone()),
        ("Lib", "CONSTANT G(_)\nINSTANCE Low WITH H <- G".to_owned()),
        ("Base", "CONSTANT Hash(_)\nINSTANCE Lib WITH G <- Hash".to_owned()),
    ];
    run("operator-passed-on", hash, t, &twice, Ok("<<<<1>>, <<2>>, 2>>"));
    let more = [("Lib", "CONSTANT C\nOne == C".to_owned()), ("Base", "CONSTANT C\nINSTANCE Lib".to_owned())];
    run("value-by-name", "CONSTANT C <- CDef", spec("Base", "CDef == 3", "<<One, x>>"), &more, Ok("<<3, 2>>"));
    // What it reads is looked up where it is used: also where the module with the constant doesn't see that.
    let con = ("Con", "CONSTANT k".to_owned());
    let low = ("Low", "EXTENDS Base, Con".to_owned());
    let more = [lib.clone(), base.clone(), con, low];
    let cfg = "CONSTANT Hash <- HashDef\nCONSTANT k = 1";
    let units = "CONSTANT Hash(_)\nHashDef(a) == <<a, k>>\nINSTANCE Low WITH k <- 5";
    run("operator-reads", cfg, spec("Con", units, "<<One, Two(2), x>>"), &more, Ok("<<<<1, 5>>, <<2, 5>>, 2>>"));
    let units = format!("HashDef(a) == <<a, k>>\n{}J == INSTANCE N WITH k <- 4", module("N", "EXTENDS Con\nGot == <<Two(3), k>>"));
    run("operator-unseen", cfg, spec("Con, Base", &units, "<<J!Got, Two(3), x>>"), &more, Ok("<<<<<<3, 4>>, 4>>, <<3, 1>>, 2>>"));
    // One that the spec gives, through two unnamed instances.
    let gives = "HashDef(a) == <<a>>\nINSTANCE Low WITH k <- k + 1, Hash <- LAMBDA z : <<z, k>>";
    let t = spec("Con, Naturals", &format!("CONSTANT Hash(_)\n{gives}"), "<<One, Two(2), x>>");
    run("lambda-passed-on", cfg, t, &more, Ok("<<<<1, 2>>, <<2, 2>>, 2>>"));
    // Read from a nested module, where all have the same constant: this made contexts without end.
    let n = module("N", "EXTENDS Con\nGot == <<Two(3), k>>");
    let more = [
        lib,
        ("Hs", "CONSTANT Hash(_)".to_owned()),
        ("Base", "EXTENDS Hs\nINSTANCE Lib WITH H <- Hash".to_owned()),
        ("Con", "CONSTANT k".to_owned()),
        ("Low", "EXTENDS Con, Base".to_owned()),
    ];
    let t = spec("Con, Hs, Naturals", &format!("{gives}\n{n}J == INSTANCE N WITH k <- 4"), "<<J!Got, x>>");
    run("lambda-nested", cfg, t, &more, Ok("<<<<<<3, 5>>, 4>>, 2>>"));
    // An instance that leaves it alone has nothing else for what a definition reads that the config replaces too.
    let more = [
        ("Ch", "CONSTANT H(_)\nFoo == 1".to_owned()),
        ("Lib", "EXTENDS Ch\nOne == <<H(1), Foo>>".to_owned()),
        ("N", "Val == 7".to_owned()),
    ];
    let t = spec("Ch", "HDef(a) == <<a>>\nJ == INSTANCE N\nFooDef == J!Val\nI == INSTANCE Lib", "<<I!One, x>>");
    run("operator-left-alone", "CONSTANT H <- HDef\nCONSTANT Foo <- FooDef", t, &more, Ok("<<<<<<1>>, 7>>, 2>>"));
}

/// What TLC 1.7.4 prints for each of these. `I!Op` is the instance's own copy, which has what the `WITH` says in itself and in
/// what it goes through that has arguments; what it reads without arguments by its name TLC has worked out (#328).
#[test]
fn a_copy_has_what_its_instance_says_through_what_has_arguments() {
    use nests::{module, run, spec};
    let nested = "R(a) == c\nX == R(0)\nS(a) == R(a)\nXS == S(0)\nO == W0\nL == LET z == R(0) IN z\nFn[i \\in {1}] == R(i)\nP == c\nK == P\nXP == <<R(0), P>>";
    let lib = ("A", format!("CONSTANT c\nW0 == c\n{}INSTANCE N", module("N", nested)));
    let user = ("B", "EXTENDS A\nM0 == INSTANCE A WITH c <- 27".to_owned());
    let through = ("C", "CONSTANT d1\nINSTANCE B WITH c <- d1".to_owned());
    for (read, value) in
        [("X", "27"), ("XS", "27"), ("O", "27"), ("L", "27"), ("Fn[1]", "27"), ("P", "27"), ("K", "1"), ("XP", "<<27, 1>>")]
    {
        let show = format!("<<M0!{read}, 2>>");
        let value = format!("<<{value}, 2>>");
        run("copy", "CONSTANT c = 1", spec("B", "", &show), &[lib.clone(), user.clone()], Ok(&value));
        // The same through another instance; but there the order of TLC's modules counts for a mix of both (#301).
        if read != "XP" {
            let more = [lib.clone(), user.clone(), through.clone()];
            run("copy-through", "CONSTANT c = 1\nCONSTANT d1 = 5", spec("A, C", "", &show), &more, Ok(&value));
        }
    }

    // Through an instance in a `LET` too, and a function that uses itself is the copy there; but what reads a function by its
    // name has what TLC has worked out.
    let nested = "R(a) == c\nP == c\nW == LET J == INSTANCE Q0 WITH q <- R(0) IN J!q0\nWc == LET J == INSTANCE Q0 WITH q <- c IN J!q0\n\
        WP == LET J == INSTANCE Q0 WITH q <- P IN J!q0\nWm == LET J == INSTANCE Q0 WITH q <- R(0) IN <<J!q0, P>>\n\
        Wa == LET J(y) == INSTANCE Q0 WITH q <- R(y) IN J(3)!q0\nWn == LET J == INSTANCE Q2 WITH q <- R(0) IN J!n0\n\
        G[i \\in 0..1] == IF i = 0 THEN c ELSE G[i-1]\nH == G[1]\nHG == G";
    let lib = ("A", format!("EXTENDS Integers\nCONSTANT c\n{}INSTANCE N", module("N", nested)));
    let q0 = ("Q0", "CONSTANT q\nq0 == q".to_owned());
    let q2 = ("Q2", format!("CONSTANT q\n{}INSTANCE M", module("M", "n0 == q")));
    let more = [q0, q2, lib, user, through];
    for (read, value) in [
        ("W", "27"),
        ("Wc", "27"),
        ("WP", "1"),
        ("Wm", "<<27, 1>>"),
        ("Wa", "27"),
        ("G[0]", "27"),
        ("G[1]", "27"),
        ("G", "(0 :> 27 @@ 1 :> 27)"),
        ("H", "1"),
        ("HG[1]", "1"),
    ] {
        let show = format!("<<M0!{read}, 2>>");
        let value = format!("<<{value}, 2>>");
        run("copy-let", "CONSTANT c = 1", spec("B", "", &show), &more, Ok(&value));
        // There the order of TLC's modules counts for what reads another one by its name (#301).
        if !["WP", "Wm", "H", "HG[1]"].contains(&read) {
            run("copy-let-through", "CONSTANT c = 1\nCONSTANT d1 = 5", spec("A, C", "", &show), &more, Ok(&value));
        }
    }
    let t = spec("B", "V == INSTANCE A WITH c <- x", "<<V!G[1], V!W, M0!G[1], G[1]>>");
    run("copy-state", "CONSTANT c = 1", t, &more, Ok("<<2, 2, 27, 1>>"));
    // One of a module nested in the instanced one isn't followed. TLC has 27.
    run("copy-let-nested", "CONSTANT c = 1", spec("B", "", "<<M0!Wn, 2>>"), &more, Err("`Wn` of an instance reads what can't be followed"));

    // What the module `B` works out before the first state was read there, whatever instance of a module that extends `B`
    // it is then read through, and whether or not that puts anything else in place.
    let lib = ("A", format!("CONSTANT c\n{}LOCAL INSTANCE N\nE == Q\nF == <<c, Q>>", module("N", "P == c\nQ == P")));
    let user = ("B", "EXTENDS A\nCONSTANT d0\nM0 == INSTANCE A WITH c <- d0\nU0 == M0!E\nU1 == M0!F".to_owned());
    let more = [lib, user, ("C", "EXTENDS B".to_owned())];
    for with in ["c <- c, d0 <- d0", "c <- 7, d0 <- 8"] {
        for (read, value) in [("U0", "<<4, 2>>"), ("Z!U0", "<<4, 2>>"), ("Z!U1", "<<<<4, 4>>, 2>>"), ("Z!M0!E", "<<1, 2>>")] {
            let t = spec("C", &format!("Z == INSTANCE C WITH {with}"), &format!("<<{read}, 2>>"));
            run("copy-of-file", "CONSTANT c = 1\nCONSTANT d0 = 4", t, &more, Ok(value));
        }
    }
}

/// What TLC 1.7.4 prints for each of these, or a refusal where tlala can't have that (#259, #262).
#[test]
fn nested_modules_and_instances_are_read_as_tlc_reads_them_or_refused() {
    use nests::{module, run, spec};
    let nested = module;
    let waits = "`P`, of a nested module, is read by what has arguments or reads a variable";

    // An unnamed instance around the one that is read.
    let a = format!("CONSTANT c\n{}I == INSTANCE N", nested("N", "P == c\nR(a) == <<a, P, c>>"));
    let t = spec("A", "Z == INSTANCE D", "<<Z!I!R(4), x>>");
    let more = [("A", a), ("D", "INSTANCE A WITH c <- 27".to_owned())];
    run("unnamed-around", "CONSTANT c = 7", t, &more, Err(waits));

    // The same two deep: TLC has the spec's `c` in `P` and in `Q` too.
    let a = format!("CONSTANT c\n{}INSTANCE N", nested("N", "P == c\nQ == <<c, P>>"));
    let more = [("A", a), ("B", "CONSTANT d\nINSTANCE A WITH c <- d".to_owned())];
    let t = spec("A", "CONSTANT d\nZ == INSTANCE B WITH d <- 29", "<<Z!Q, x>>");
    run("unnamed-two-deep", "CONSTANT c = 1\nCONSTANT d = 4", t, &more, Ok("<<<<1, 1>>, 2>>"));

    // Through `I!`, a nested definition is the instance's copy: TLC has `<<2, 2>>`.
    let a = format!("CONSTANT c\n{}I == INSTANCE N\nD == I!P", nested("N", "P == c"));
    run("through-name", "CONSTANT c = 1", spec("A", "Z == INSTANCE A WITH c <- x", "<<Z!D, x>>"), &[("A", a)], Ok("<<2, 2>>"));

    // A variable put for the constant that a nested definition reads.
    let a = format!("CONSTANT c\n{}J == INSTANCE O", nested("O", "P == c\nQ == <<c, P>>"));
    let more = [("A", a)];
    run("variable-put", "CONSTANT c = 1", spec("A", "Z == INSTANCE A WITH c <- x", "Z!J!Q"), &more, Err(waits));
    run("value-put", "CONSTANT c = 1", spec("A", "Z == INSTANCE A WITH c <- 5", "Z!J!Q"), &more, Ok("<<5, 5>>"));

    // A nested definition that reads one around it: TLC has the spec's `k` where `F` is read (#245).
    for around in ["A1[i \\in {1, 2}] == k", "A1 == k", "A1[i \\in {k}] == 3", "A1[i \\in {0, 1}] == IF i = 0 THEN k ELSE A1[0]"] {
        let a = format!("CONSTANT k\n{around}\n{}P(b) == INSTANCE N\nI == INSTANCE N", nested("N", "D == A1\nF(a) == D"));
        let more = [("A", a)];
        let refused = "`D`, of a nested module, is read by what has arguments or reads a variable";
        for show in ["<<Z!P(2)!F(2), x>>", "<<Z!I!F(2), x>>"] {
            let t = spec("A, Integers", "Z == INSTANCE A WITH k <- 5", show);
            run("around-read", "CONSTANT k = 1", t, &more, Err(refused));
        }
    }
    // It has the instance's in the copy, and in what it works out before the first state.
    let a = format!("CONSTANT k\nA1[i \\in {{1, 2}}] == k\n{}I == INSTANCE N", nested("N", "D == A1\nF(a) == D"));
    let more = [("A", a)];
    let t = |show: &str| spec("A, Integers", "Z == INSTANCE A WITH k <- 5", show);
    run("around-copy", "CONSTANT k = 1", t("<<Z!I!D, x>>"), &more, Ok("<<<<5, 5>>, 2>>"));
    run("around-early", "CONSTANT k = 1", t("Z!I!F(2)"), &more, Ok("<<5, 5>>"));

    // The other shapes of #245.
    let n4 = nested("N4", "EXTENDS Naturals\nD5 == D2");
    let a = format!(
        "CONSTANT c\nVARIABLE x\nCONSTANT O(_)\n{}INSTANCE N1\nP(b) == INSTANCE N1",
        nested("N1", &format!("D2 == c\n{n4}INSTANCE N4"))
    );
    let t =
        "EXTENDS TLC, A\nI == INSTANCE A WITH c <- 5\nInit == x = 2\nNext == UNCHANGED x\nShow == PrintT(<<x, I!P(2)!D5>>)\nCfgO(z) == z";
    run("nested-in-unnamed", "CONSTANT c = 1\nCONSTANT O <- CfgO", module("T", t), &[("A", a)], Ok("<<2, 1>>"));
    let n1 = nested("N1", "CONSTANT c2\nVARIABLE v3\nD9 == O(k)");
    let a = format!("CONSTANT k\nCONSTANT O(_)\n{n1}P(b) == INSTANCE N1 WITH c2 <- 5, v3 <- 5");
    let t = spec("A", "I == INSTANCE A WITH k <- 5, O <- LAMBDA z : <<z, k>>\nCfgO(z) == z", "<<x, I!P(2)!D9>>");
    run("lambda-put", "CONSTANT k = 1\nCONSTANT O <- CfgO", t, &[("A", a)], Ok("<<2, <<5, 5>>>>"));
    let n9 = nested("N9", "CONSTANT c10\nD17 == c\nD19 == A7");
    let a = format!(
        "EXTENDS Naturals\nCONSTANT c\nCONSTANT O(_)\nD1 == O(c)\nD3 == D1\nA7[i \\in {{1, 2}}] == 1\n{n9}I28 == INSTANCE N9 WITH c10 <- c"
    );
    let c = "EXTENDS A\nD54 == LET Z == INSTANCE A WITH c <- I28!D19 IN <<Z!I28!D17, Z!D3>>";
    let more = [("A", a), ("B", "EXTENDS A\nF33(a) == c".to_owned()), ("C", c.to_owned())];
    let t = spec("B", "INSTANCE C WITH O <- F33\nCfgO(z) == z", "<<x, D54>>");
    run("operator-in-let", "CONSTANT c = 1\nCONSTANT O <- CfgO", t, &more, Ok("<<2, <<<<1, 1>>, <<1, 1>>>>>>"));

    // A nested definition that an unnamed instance gives its module.
    let a = format!("CONSTANT c\n{}INSTANCE N\nD == P\nF(a) == P", nested("N", "P == c"));
    let more = [("A", a)];
    let units = format!("{}Z == INSTANCE M", nested("M", "I == INSTANCE A WITH c <- 29"));
    run("shared-nested", "CONSTANT c = 1", spec("A", &units, "Z!I!D"), &more, Ok("1"));
    let units = "Y == INSTANCE A WITH c <- 29";
    let t = spec("A", units, "<<Y!P, Y!D, Y!F(0), x>>");
    run("shared-direct", "CONSTANT c = 1", t, &more, Ok("<<29, 1, 1, 2>>"));

    // Another `INSTANCE` of the module in a `LET`.
    let a = format!("CONSTANT c\nD2 == c\n{}I == INSTANCE N", nested("N", "D14 == D2\nD19 == D14"));
    let lets = "L == INSTANCE B WITH c <- 3 O == INSTANCE A WITH c <- 7";
    let c = format!("D48 == LET {lets} IN <<L!I!D19, L!I!D14, L!D2, L!D19, L!D14>>");
    let more = [("A", a), ("B", "EXTENDS A\nINSTANCE N".to_owned()), ("C", c)];
    run("second-in-let", "CONSTANT c = 100", spec("B", "V == INSTANCE C", "V!D48"), &more, Ok("<<100, 3, 3, 100, 3>>"));

    // An operator put for a constant reads its constants where it is used.
    let b = "CONSTANT c\nCONSTANT H(_)\nD == H(2)\nW(a) == <<a, c>>";
    let more = [("B", b.to_owned()), ("C", "EXTENDS B\nCONSTANT d\nI == INSTANCE B WITH c <- d, H <- H".to_owned())];
    let units = format!("TOp(a) == <<>>\n{}V == INSTANCE N", nested("N", "G == LET L == INSTANCE C WITH c <- c, H <- W, d <- 3 IN L!I!D"));
    run("operator-twice", "CONSTANT c = 7\nCONSTANT d = 1\nCONSTANT H <- TOp", spec("C", &units, "V!G"), &more, Ok("<<2, 3>>"));
    let a = "CONSTANT c\nW(a) == c";
    let b = "EXTENDS A\nCONSTANT H(_)\nU == LET L(p) == INSTANCE A IN L(1)!W(4)\nD == H(2)";
    let more = [("A", a.to_owned()), ("B", b.to_owned())];
    let units = format!("TOp(a) == 1\nZ == INSTANCE B WITH c <- 5, H <- W\n{}V == INSTANCE N", nested("N", "S == Z!D"));
    let cfg = "CONSTANT c = 7\nCONSTANT H <- TOp";
    run("operator-nested", cfg, spec("B", &units, "V!S"), &more, Ok("5"));
    let units = "TOp(a) == 1\nM(a) == <<a, c>>\nZ == INSTANCE B WITH c <- 5, H <- M\nY(p) == INSTANCE B WITH c <- p, H <- W\n\
        Q == INSTANCE B WITH c <- x, H <- LAMBDA a : c";
    run("operator-plain", cfg, spec("B", units, "<<Z!D, Y(9)!D, Q!D, x>>"), &more, Ok("<<<<2, 5>>, 9, 2, 2>>"));
    let units = "TOp(a) == 1\nZ == INSTANCE B WITH c <- 5";
    let cfg = "CONSTANT c = 7\nCONSTANT H <- W";
    run("operator-config", cfg, spec("B", units, "<<Z!D, D>>"), &more, Ok("<<5, 7>>"));
}

/// An unnamed instance doesn't put its constants in what SANY has of a module without any, and a named one does, as TLC
/// 1.7.4 has it (#276).
#[test]
fn what_an_unnamed_instance_puts_is_refused_where_tlc_does_not_have_it() {
    use nests::{module, run, spec};
    let waits = "of a nested module, is read by what has arguments or reads a variable";

    // What an unnamed instance shares, read by what has it from the one around: the spec's value (#264).
    let nested = module("N", "P == <<c>>\nQ == <<c, P>>");
    let more = [
        ("A", format!("CONSTANT c\n{nested}INSTANCE N")),
        ("B", format!("CONSTANT k\n{}INSTANCE M\nD == <<Q>>", module("M", "INSTANCE A WITH c <- 25"))),
    ];
    let units = format!("{}J == INSTANCE O", module("O", "I == INSTANCE B WITH k <- 27"));
    run("read-by-the-reader", "CONSTANT c = 7", spec("A", &units, "<<J!I!D, x>>"), &more, Ok("<<<<<<7, <<7>>>>>>, 2>>"));

    // `I!F` is of `M`, which has no constants, so the 27 of the unnamed instance of `B` doesn't reach it: TLC has `<<<<7>>, 2>>`.
    let inner = module("M", &format!("{}I == INSTANCE N", module("N", "F[i \\in {1}] == P")));
    let more = [
        ("A", "CONSTANT c\nP == <<c>>".to_owned()),
        ("B", format!("EXTENDS A\n{inner}INSTANCE M")),
        ("C", format!("{}J == INSTANCE O", module("O", "INSTANCE B WITH c <- 27"))),
    ];
    let units = "INSTANCE C\nINSTANCE A WITH c <- x";
    run("passed-by-unnamed", "CONSTANT c = 7", spec("B", units, "<<J!I!F[1], x>>"), &more, Err(waits));

    // What a named instance puts there does reach it, whatever is around.
    let inner = module("M", &format!("{}I == INSTANCE N\nD(a) == <<a, I!J!P>>", module("N", "J == INSTANCE A WITH c <- 27")));
    let more = [
        ("A", "CONSTANT c\nP == <<c>>".to_owned()),
        ("B", "EXTENDS A\nCONSTANT k".to_owned()),
        ("C", format!("EXTENDS B\n{inner}K(p) == INSTANCE M")),
    ];
    let units = "Z == INSTANCE C WITH c <- 27, k <- 27";
    run("put-by-named", "CONSTANT c = 7\nCONSTANT k = 8", spec("C", units, "<<Z!K(4)!D(3), x>>"), &more, Ok("<<<<3, <<27>>>>, 2>>"));
}

/// What TLC 1.7.4 prints for each of these, which were refused (#251), and a refusal for what is like them where TLC has
/// the spec's value.
#[test]
fn what_tlc_has_from_the_instance_is_not_refused() {
    let module = |name: &str, units: &str| format!("---- MODULE {name} ----\n{units}\n====\n");
    let spec = |head: &str, units: &str, show: &str| {
        module("T", &format!("EXTENDS TLC, {head}\nVARIABLE x\n{units}\nInit == x = 2\nNext == UNCHANGED x\nShow == PrintT({show})"))
    };
    let run = |test: &str, cfg: &str, t: String, more: &[(&str, String)], want: Result<&str, &str>| {
        let cfg = format!("{cfg}\nINIT Init\nNEXT Next\nINVARIANT Show\n");
        let more: Vec<_> = more.iter().map(|(name, units)| (*name, module(name, units))).collect();
        let more: Vec<_> = more.iter().map(|(name, text)| (*name, text.as_str())).collect();
        let out = check_texts(test, &t, &cfg, &more);
        let said = text(&out);
        match want {
            Ok(value) => assert!(out.status.success() && said.lines().any(|l| l == value), "{test}: {said}"),
            Err(why) => assert!(out.status.code() == Some(5) && said.contains(why), "{test}: {said}"),
        }
    };
    let waits = "of a nested module, is read by what has arguments or reads a variable";
    let kept = "`D` reads a constant that this instance has something else for";

    // An unnamed instance of `A` copies what `A` has of instances of its nested modules.
    let lib = format!("CONSTANT c\n{}J(p) == INSTANCE N\nI == INSTANCE N", module("N", "P == <<c>>"));
    let reader = "VARIABLE v\nINSTANCE A WITH c <- 22\nF[i \\in {1}] == <<J(v)!P, I!P>>\nD == F[1]";
    let top =
        "---- MODULE T ----\nEXTENDS TLC, C\nVARIABLE x\nInit == v = 1 /\\ x = 2\nNext == UNCHANGED <<v, x>>\nShow == PrintT(D)\n====\n";
    let more = [("A", lib), ("B", reader.to_owned()), ("C", "EXTENDS A, B".to_owned())];
    run("copied-by-unnamed", "CONSTANT c = 7", top.to_owned(), &more, Ok("<<<<22>>, <<22>>>>"));

    // But one of a module without constants gives `I!P` itself, which the spec has too: TLC has 7 (#264).
    let mid = module("M", &format!("{}I == INSTANCE N", module("N", "P == c")));
    let more = [("A", format!("CONSTANT c\n{mid}INSTANCE M\nF[i \\in {{1}}] == I!P"))];
    run("shared-by-unnamed", "CONSTANT c = 7", spec("A", "Z(p) == INSTANCE A WITH c <- p", "Z(x)!F[1]"), &more, Err(waits));

    // `I!Q` is of the module with the `INSTANCE`, though the one that it is of is instanced, or has `Q` from another.
    let nested = module("N", "P == <<c>>");
    let more = [
        ("A", format!("CONSTANT c\n{nested}")),
        ("C", format!("{}I == INSTANCE M WITH c <- 25", module("M", "EXTENDS A\nJ == INSTANCE N\nQ == <<J!P>>"))),
    ];
    run("of-the-reader", "CONSTANT c = 1", spec("A, C", "", "<<I!Q, x>>"), &more, Ok("<<<<<<25>>>>, 2>>"));
    let nested = module("N", "P == <<c>>\nQ == <<P>>");
    let more =
        [("A", format!("CONSTANT c\n{nested}INSTANCE N")), ("B", "I == INSTANCE A WITH c <- 27".to_owned()), ("C", "EXTENDS B".to_owned())];
    run("through-a-file", "CONSTANT c = 1", spec("A, C", "", "<<I!Q, x>>"), &more, Ok("<<<<<<27>>>>, 2>>"));

    // TLC comes to the nested `O` from `C` before `T`, as a module nested there extends `A`: it has `<<<<7, 9>>, 2>>`.
    let inner = module("N", &format!("{}INSTANCE O\nQ == <<P, c>>", module("O", "P == c")));
    let more = [
        ("A", format!("CONSTANT c\n{inner}I == INSTANCE N\nD == I!Q")),
        ("C", module("M", "EXTENDS A\nZ(p) == INSTANCE A WITH c <- p\nE == Z(9)!D")),
    ];
    run("come-to-before", "CONSTANT c = 7", spec("A, C", "K == INSTANCE M", "<<K!E, x>>"), &more, Err(waits));

    // `I!P` of an unnamed instance is of the module `N`, which has no constants: TLC has `<<<<5, <<7>>>>, 2>>`.
    let inner = module("N", &format!("{}I == INSTANCE O", module("O", "P == <<c>>")));
    let more = [("A", format!("CONSTANT c\n{inner}INSTANCE N\nD == <<c, I!P>>"))];
    let units = format!("{}INSTANCE M", module("M", "Z == INSTANCE A WITH c <- 5"));
    run("given-before", "CONSTANT c = 7", spec("A", &units, "<<Z!D, x>>"), &more, Err(waits));

    // So it is through an unnamed instance that puts something else, as `I` is of `M`, which has no constants: TLC has 7.
    let mid = module("M", &format!("{}I == INSTANCE N", module("N", "P == c")));
    let more = [("A", format!("CONSTANT c\n{mid}INSTANCE M")), ("C", "VARIABLE v\nINSTANCE A WITH c <- 27\nD == <<I!P>>".to_owned())];
    run("shared-by-copying", "CONSTANT c = 7", spec("A", "Z == INSTANCE C WITH v <- x", "<<Z!D, x>>"), &more, Err(waits));

    // What `D` reads of `A` is worked out with that, which the spec extends: no instance's constant is there.
    let more = [("A", format!("CONSTANT c\n{}I == INSTANCE N\nD == I!Q", module("N", "P == c\nQ == P"))), ("B", "EXTENDS A".to_owned())];
    run("of-the-spec", "CONSTANT c = 3", spec("A", "Z == INSTANCE B WITH c <- 5", "<<Z!D, x>>"), &more, Ok("<<3, 2>>"));

    // Of an instance in a `LET`, only what is read of it counts.
    let lib = ("A", "CONSTANT c\nE == <<>>\nU == c".to_owned());
    for (test, body, want) in [
        ("let-unread", "LET L == INSTANCE A WITH c <- 25 IN <<L!E>>", Ok("<<<<>>>>")),
        ("let-unread-put", "LET L == INSTANCE A WITH c <- k IN <<L!E>>", Ok("<<<<>>>>")),
        ("let-own-value", "LET L == INSTANCE A WITH c <- 25 IN <<L!U>>", Ok("<<25>>")),
        ("let-read", "LET L == INSTANCE A WITH c <- k IN <<L!U>>", Err(kept)),
        ("let-read-by-name", "LET y == k L == INSTANCE A WITH c <- y IN <<L!U>>", Err(kept)),
        ("let-read-unsaid", "LET c == k L == INSTANCE A IN <<L!U>>", Err(kept)),
        ("let-read-given", "LET L(p) == INSTANCE A WITH c <- p IN <<L(k)!U>>", Err(kept)),
        ("let-read-extended", "LET L == INSTANCE O WITH c <- k IN <<L!U>>", Err(kept)),
    ] {
        let more =
            [lib.clone(), ("O", "EXTENDS A".to_owned()), ("B", format!("CONSTANT k\nD == {body}\nG == D")), ("C", "EXTENDS B".to_owned())];
        run(test, "CONSTANT k = 1", spec("B", "I == INSTANCE C WITH k <- 5", "I!G"), &more, want);
    }

    let nested = module("N", "P == x");
    let units =
        format!("VARIABLE z\n{nested}D(a) == LET c == a L == INSTANCE A IN <<L!U>>\nE == {{LET L == INSTANCE A IN L!U : c \\in {{3}}}}");
    let top = module(
        "T",
        &format!("EXTENDS TLC\nVARIABLE x\n{units}\nInit == x = 2 /\\ z = 1\nNext == UNCHANGED <<x, z>>\nShow == PrintT(<<D(x), E>>)"),
    );
    run("let-unsaid", "", top, &[lib], Ok("<<<<2>>, {3}>>"));

    // TLC doesn't come to the modules nested in files that are only instanced, so none of them is looked for.
    let chain = (0..12).map(|i| {
        let mut units = format!("CONSTANT c\n{}I{i} == INSTANCE N{i}\n", module(&format!("N{i}"), &format!("P{i} == c\nQ{i} == P{i}")));
        units += &if i == 0 {
            "D0 == <<I0!Q0>>".to_owned()
        } else {
            let j = i - 1;
            let below = format!("INSTANCE M{j} WITH c <- p");
            format!("A{i}(p) == {below}\nB{i}(p) == {below}\nD{i} == <<I{i}!Q{i}, A{i}(1)!D{j}[1], B{i}(2)!D{j}[1]>>")
        };
        (format!("M{i}"), units)
    });
    let chain: Vec<_> = chain.collect();
    let more: Vec<_> = chain.iter().map(|(name, units)| (name.as_str(), units.clone())).collect();
    run("chain", "", spec("Naturals", "Z == INSTANCE M11 WITH c <- 5", "<<Z!D11, x>>"), &more, Ok("<<<<5, 1, 2>>, 2>>"));
}

/// What a nested module has is also the file's own where that has an unnamed `INSTANCE` of it, and TLC 1.7.4 works it out
/// before what the nested `N` has: it has the instance's value, 22 (#283). Where `P` is worked out before that it has the
/// spec's, 7, and that is refused.
#[test]
fn what_an_unnamed_instance_gives_the_file_is_worked_out_first() {
    let module = |name: &str, units: &str| format!("---- MODULE {name} ----\n{units}\n====\n");
    let lib = module("A", &format!("CONSTANT c\n{}I == INSTANCE N", module("N", "P == c\nQ == P\nR(a) == <<a, P>>")));
    let holder = module("M", "J == INSTANCE A WITH c <- 22");
    let given = format!("{holder}INSTANCE M");
    let extends = |units: &str| format!("EXTENDS A\n{units}");
    let through_two = format!("{}INSTANCE O", module("O", &given));
    let local = format!("{}INSTANCE M", module("M", "LOCAL J == INSTANCE A WITH c <- 22\nK(a) == <<a, J!I!Q>>"));
    let copier = module("O", "CONSTANT d\nJ == INSTANCE A WITH c <- d");
    let local_copy = format!("{copier}{}INSTANCE M", module("M", "LOCAL INSTANCE O WITH d <- 22\nK(a) == <<a, J!I!Q>>"));
    let through_a_copy = format!("{}INSTANCE O WITH c <- 27", module("O", &extends(&given)));
    // `Z` has no arguments, so TLC works it out before `K` reads it: where the module that has it is come to (#321).
    let reads = |j: &str, z: &str| module("M", &format!("{j}J == INSTANCE A WITH c <- 22\n{z}Z == J!I!Q\nK(a) == <<a, Z>>"));
    let (read, read_local) = (reads("", ""), reads("LOCAL ", "LOCAL "));
    let above = format!("INSTANCE N\n{read}INSTANCE M\nE == Z\nG(a) == <<a, E>>");
    let below = format!("{read}INSTANCE M\nE == Z\nG(a) == <<a, E>>\nINSTANCE N");
    for (test, b, head, units, show, is_first) in [
        ("given-to-the-spec", String::new(), "A", given.as_str(), "J!I!Q", true),
        ("given-to-a-file", extends(&given), "B", "", "J!I!Q", true),
        ("given-through-two", extends(&through_two), "B", "", "J!I!Q", true),
        ("given-through-a-copy", through_a_copy, "A, B", "", "J!I!Q", true),
        // What has arguments is worked out where it is used.
        ("given-with-arguments", extends(&given), "B", "", "J!I!R(3)", false),
        // TLC comes to `M` and `N` with `B`, and only the spec is given `J`.
        ("given-later", extends(&holder), "B", "INSTANCE M", "J!I!Q", false),
        // It comes to `N` with `C` before.
        ("given-after-another", extends(&given), "C, B", "", "J!I!Q", false),
        // The spec isn't given what is `LOCAL` in `M`: TLC comes to that with `M`, after `N`.
        ("given-but-local", String::new(), "A", &local, "K(3)", false),
        ("given-but-of-a-local-copy", String::new(), "A", &local_copy, "K(3)", false),
        // `B` is given `P` itself before.
        ("given-after-what-it-reads", extends(&format!("INSTANCE N\n{given}")), "B", "", "J!I!Q", false),
        // `K` reads the `Z` of `M`, and the spec has its own copy of that, or is given it.
        ("read-in-a-local", String::new(), "A", &format!("{read}LOCAL INSTANCE M"), "K(3)[2]", false),
        ("read-in-a-local-of-a-file", extends(&format!("{read}LOCAL INSTANCE M\nH(a) == K(a)")), "B", "", "H(3)[2]", false),
        ("read-in-a-named", String::new(), "A", &format!("{read}W == INSTANCE M"), "W!K(3)[2]", false),
        ("read-and-local", String::new(), "A", &format!("{read_local}INSTANCE M"), "K(3)[2]", false),
        ("read-by-the-spec-above", String::new(), "A", &above, "G(3)[2]", false),
        ("read-of-a-local", String::new(), "A", &format!("{read}LOCAL INSTANCE M"), "Z", true),
        ("read-in-what-is-given", String::new(), "A", &format!("{read}INSTANCE M"), "K(3)[2]", true),
        ("read-by-the-spec-below", String::new(), "A", &below, "G(3)[2]", true),
    ] {
        let units = format!("EXTENDS TLC, {head}\nVARIABLE x\n{units}\nInit == x = 2\nNext == UNCHANGED x\nShow == PrintT(<<{show}, x>>)");
        let more = [("A", lib.as_str()), ("B", &module("B", &b)), ("C", &module("C", "EXTENDS A"))];
        let out = check_texts(test, &module("T", &units), "CONSTANT c = 7\nINIT Init\nNEXT Next\nINVARIANT Show\n", &more);
        let said = text(&out);
        if is_first {
            assert!(out.status.success() && said.lines().any(|l| l == "<<22, 2>>"), "{test}: {said}");
        } else {
            assert!(out.status.code() == Some(5) && said.contains("`P`, of a nested module, is read by what has"), "{test}: {said}");
        }
    }
}

/// What TLC 1.7.4 has where several instances lead to a nested module that declares nothing (#283). Without a value, TLC has
/// the one in the comment and that is refused.
#[test]
fn what_several_instances_lead_to_is_as_in_tlc_or_refused() {
    let module = |name: &str, units: &str| format!("---- MODULE {name} ----\n{units}\n====\n");
    let nested = module("N", "P == c\nQ == P\nS == Q\nR(a) == <<a, P>>\nV == <<Q, c>>");
    let holder = module("M", "I == INSTANCE N");
    let only = format!("CONSTANT c\n{nested}");
    let given = format!("{only}{holder}INSTANCE M");
    let holds = format!("EXTENDS A\n{holder}INSTANCE M");
    // A `LET` whose definition names itself is followed once.
    let with_let = |q: &str| format!("CONSTANT c\n{}", module("N", &format!("EXTENDS Naturals\nP == c\nQ == {q}")));
    let calls_itself = with_let("LET RECURSIVE f(_) f(n) == IF n = 0 THEN 0 ELSE f(n-1) IN <<f(3), P>>");
    let calls_itself_to_read = with_let("LET RECURSIVE f(_) f(n) == IF n = 0 THEN P ELSE f(n-1) IN f(3)");
    let function_of_itself = with_let("LET f[n \\in 0..3] == IF n = 0 THEN P ELSE f[n-1] IN f[3]");
    let calls_itself_to_name_it = with_let("LET RECURSIVE f(_) f(n) == IF n = 0 THEN c ELSE f(n-1) IN <<f(3), P>>");
    let by_name = "INSTANCE B WITH c <- 25";
    let instance = "J == INSTANCE A WITH c <- 25";
    let inner = module("O", "INSTANCE N");
    for (test, a, b, head, units, show, want) in [
        // The unnamed instance gives `I!Q` itself, and what it puts for `c` doesn't reach that. `P` is read by its name.
        ("passed-on", &only, &holds, "A", by_name.to_owned(), "I!Q", Some("7")),
        ("passed-on-through-two", &only, &holds, "A", by_name.to_owned(), "I!S", Some("7")),
        ("passed-on-with-arguments", &only, &holds, "A", by_name.to_owned(), "I!R(3)", Some("<<3, 7>>")),
        ("passed-on-recursive", &calls_itself, &holds, "A", by_name.to_owned(), "I!Q", Some("<<0, 7>>")),
        ("passed-on-recursive-and-reads", &calls_itself_to_read, &holds, "A", by_name.to_owned(), "I!Q", Some("7")),
        ("passed-on-recursive-function", &function_of_itself, &holds, "A", by_name.to_owned(), "I!Q", Some("7")),
        // <<7, 7>>: it names `c` itself.
        ("passed-on-recursive-and-read", &calls_itself_to_name_it, &holds, "A", by_name.to_owned(), "I!Q", None),
        // 7 and <<7, 7>>: these name `c` themselves.
        ("passed-on-and-read", &only, &holds, "A", by_name.to_owned(), "I!P", None),
        ("passed-on-and-read-too", &only, &holds, "A", by_name.to_owned(), "I!V", None),
        // TLC goes through the spec's own definitions as they are written, and then through its nested modules.
        ("given-below", &given, &holds, "A", format!("{instance}\nINSTANCE N"), "J!I!Q", Some("25")),
        ("given-to-a-nested-one", &given, &holds, "A", format!("{inner}{instance}"), "J!I!Q", Some("25")),
        ("given-by-a-nested-one-below", &given, &holds, "A", format!("{inner}{instance}\nINSTANCE O"), "J!I!Q", Some("25")),
        // 7, 7 and 25: the last is of a file that the spec extends.
        ("given-above", &given, &holds, "A", format!("INSTANCE N\n{instance}"), "J!I!Q", None),
        ("given-by-a-nested-one-above", &given, &holds, "A", format!("{inner}INSTANCE O\n{instance}"), "J!I!Q", None),
        ("given-below-in-a-file", &given, &format!("EXTENDS A\n{instance}\nINSTANCE N"), "A, B", String::new(), "J!I!Q", None),
    ] {
        let units = format!("EXTENDS TLC, {head}\nVARIABLE x\n{units}\nInit == x = 2\nNext == UNCHANGED x\nShow == PrintT(<<{show}, x>>)");
        let more = [("A", module("A", a)), ("B", module("B", b))];
        let more: Vec<_> = more.iter().map(|(name, text)| (*name, text.as_str())).collect();
        let out = check_texts(test, &module("T", &units), "CONSTANT c = 7\nINIT Init\nNEXT Next\nINVARIANT Show\n", &more);
        let said = text(&out);
        if let Some(want) = want {
            assert!(out.status.success() && said.lines().any(|l| l == format!("<<{want}, 2>>")), "{test}: {said}");
        } else {
            assert!(out.status.code() == Some(5) && said.contains(", of a nested module, is read by what has"), "{test}: {said}");
        }
    }
}

/// TLC 1.7.4 goes through the spec's own units in their order, also for what an unnamed `INSTANCE` gives the spec of a nested
/// module, and a `LOCAL` one makes copies, so it doesn't work out what the nested module itself has (#283). Without a value,
/// TLC has the one in the comment and that is refused.
#[test]
fn what_comes_before_an_instance_in_the_spec_is_as_in_tlc_or_refused() {
    let module = |name: &str, units: &str| format!("---- MODULE {name} ----\n{units}\n====\n");
    let lib = module("A", &format!("CONSTANT c\n{}I == INSTANCE N", module("N", "P == c\nQ == P")));
    let instance = "J == INSTANCE A WITH c <- 25";
    let holder = module("M", instance);
    let inner = module("O", "INSTANCE N");
    let inner_local = module("O", "LOCAL INSTANCE N");
    let through_two = format!("{holder}{}", module("M2", "INSTANCE M"));
    for (test, units, want) in [
        ("local-above", format!("LOCAL INSTANCE N\n{instance}"), Some("25")),
        ("local-in-a-nested-one-above", format!("{inner_local}INSTANCE O\n{instance}"), Some("25")),
        ("local-of-a-nested-one-above", format!("{inner}LOCAL INSTANCE O\n{instance}"), Some("25")),
        ("held-and-given-below", format!("{holder}INSTANCE M\nINSTANCE N"), Some("25")),
        ("held-and-given-by-a-nested-one-below", format!("{holder}{inner}INSTANCE M\nINSTANCE O"), Some("25")),
        ("held-through-two", format!("{through_two}INSTANCE M2\nINSTANCE N"), Some("25")),
        ("held-and-local-above", format!("{holder}LOCAL INSTANCE N\nINSTANCE M"), Some("25")),
        // 7 and 7.
        ("held-and-given-above", format!("{holder}INSTANCE N\nINSTANCE M"), None),
        ("held-and-given-by-a-nested-one-above", format!("{holder}{inner}INSTANCE O\nINSTANCE M"), None),
        // 25: one unit gives both, and which comes first isn't followed.
        ("held-with-it", format!("{}INSTANCE M", module("M", &format!("{instance}\nINSTANCE N"))), None),
    ] {
        let units = format!("EXTENDS TLC, A\nVARIABLE x\n{units}\nInit == x = 2\nNext == UNCHANGED x\nShow == PrintT(<<J!I!Q, x>>)");
        let out = check_texts(test, &module("T", &units), "CONSTANT c = 7\nINIT Init\nNEXT Next\nINVARIANT Show\n", &[("A", &lib)]);
        let said = text(&out);
        if let Some(want) = want {
            assert!(out.status.success() && said.lines().any(|l| l == format!("<<{want}, 2>>")), "{test}: {said}");
        } else {
            assert!(out.status.code() == Some(5) && said.contains("`P`, of a nested module, is read by what has"), "{test}: {said}");
        }
    }
}

/// What TLC 1.7.4 prints for each of these: a definition of a nested module that declares nothing is shared through an
/// unnamed `INSTANCE`, whose `WITH` isn't put in place in it (#264).
#[test]
fn what_an_unnamed_instance_shares_is_read_as_tlc_reads_it() {
    let module = |name: &str, units: &str| format!("---- MODULE {name} ----\n{units}\n====\n");
    let spec = |head: &str, units: &str, show: &str| {
        module(
            "T",
            &format!("EXTENDS TLC, Naturals, {head}\nVARIABLE x\n{units}\nInit == x = 2\nNext == UNCHANGED x\nShow == PrintT({show})"),
        )
    };
    let run = |test: &str, cfg: &str, t: String, more: &[(&str, &str)], want: &str| {
        let cfg = format!("{cfg}\nINIT Init\nNEXT Next\nINVARIANT Show\n");
        let more: Vec<_> = more.iter().map(|(name, units)| (*name, module(name, units))).collect();
        let more: Vec<_> = more.iter().map(|(name, text)| (*name, text.as_str())).collect();
        let out = check_texts(test, &t, &cfg, &more);
        let said = text(&out);
        assert!(out.status.success() && said.lines().any(|l| l == want), "{test}: {said}");
    };
    let nested = module("N", "P == c\nQ == <<c, P>>\nR(a) == <<a, c, P>>");
    let a = format!("CONSTANT c\n{nested}INSTANCE N");
    let b = "CONSTANT d\nINSTANCE A WITH c <- d";
    let both = [("A", a.as_str()), ("B", b)];
    let cfg = "CONSTANT c = 1\nCONSTANT d = 29";
    let shown = "<<Z!P, Z!Q, Z!R(0), x>>";
    let spec_own = "<<1, <<1, 1>>, <<0, 1, 1>>, 2>>";
    for (test, with) in [("shared-named", ""), ("shared-named-with", " WITH d <- 7")] {
        let units = format!("CONSTANT d\nZ == INSTANCE B{with}");
        run(test, cfg, spec("A", &units, shown), &both, spec_own);
    }
    // Through a named instance of the module itself everything is substituted.
    let t = spec("A", "Z == INSTANCE A WITH c <- 29", shown);
    run("named-wraps", cfg, t, &both, "<<29, <<29, 1>>, <<0, 29, 1>>, 2>>");
    let units = "CONSTANT d\nR0 == LET L == INSTANCE B WITH d <- 29 IN <<L!P, L!Q, L!R(0)>>\nF(a) == R0";
    run("shared-in-let", cfg, spec("A", units, "<<F(0), x>>"), &both, "<<<<1, <<1, 1>>, <<0, 1, 1>>>>, 2>>");
    let more = [("A", a.as_str()), ("B", "EXTENDS A"), ("C", "CONSTANT e\nINSTANCE B WITH c <- e")];
    let t = spec("A", "Z == INSTANCE C WITH e <- 29", shown);
    run("shared-through-a-third", "CONSTANT c = 1", t, &more, spec_own);

    // Two unnamed instances of nested modules, one in the other.
    let two = format!("CONSTANT c\n{}INSTANCE N\nD == P", module("N", &format!("{}INSTANCE O", module("O", "P == c"))));
    let t = spec("A", "Z == INSTANCE A WITH c <- 29", "<<Z!D, Z!P, x>>");
    run("shared-two-deep", "CONSTANT c = 1", t, &[("A", &two)], "<<1, 29, 2>>");

    // The instance in between doesn't see `c`: the substitution above it still holds.
    let a = format!("EXTENDS A0\n{nested}INSTANCE N\nD == P");
    let more = [
        ("A0", "CONSTANT c"),
        ("A", &a),
        ("B", "CONSTANT d\nINSTANCE A WITH c <- d\nU == <<R(0), P>>"),
        ("C", "EXTENDS A0\nCONSTANT e\nINSTANCE B WITH d <- e"),
    ];
    let units = "CONSTANT e\nZ == INSTANCE C WITH e <- 29, c <- 29";
    let t = spec("A0", units, "<<Z!U, Z!D, x>>");
    run("shared-dynamic", "CONSTANT c = 1\nCONSTANT e = 4", t, &more, "<<<<<<0, 29, 29>>, 29>>, 29, 2>>");
}

/// What TLC 1.7.4 prints for each of these: a constant or a variable that a module in between declares under the instanced
/// module's name is another one, which a shared definition doesn't read (the review of #277, #282).
#[test]
fn another_constant_of_the_same_name_is_not_the_one_a_shared_definition_reads() {
    let module = |name: &str, units: &str| format!("---- MODULE {name} ----\n{units}\n====\n");
    let spec = |units: &str, show: &str| {
        module("T", &format!("EXTENDS TLC, A\nVARIABLE x\n{units}\nInit == x = 2\nNext == UNCHANGED x\nShow == PrintT({show})"))
    };
    let run = |test: &str, cfg: &str, t: String, more: &[(&str, &str)], want: &str| {
        let cfg = format!("{cfg}\nINIT Init\nNEXT Next\nINVARIANT Show\n");
        let more: Vec<_> = more.iter().map(|(name, units)| (*name, module(name, units))).collect();
        let more: Vec<_> = more.iter().map(|(name, text)| (*name, text.as_str())).collect();
        let out = check_texts(test, &t, &cfg, &more);
        let said = text(&out);
        assert!(out.status.success() && said.lines().any(|l| l == want), "{test}: {said}");
    };
    let instanced = format!("CONSTANT c\n{}INSTANCE N", module("N", "P == c\nQ == <<c, P>>"));
    let one = "CONSTANT c\nINSTANCE A WITH c <- 1";
    let five = "CONSTANT c\nINSTANCE A WITH c <- 5";
    let named = "Z == INSTANCE B WITH c <- 7";
    let cfg_c = "CONSTANT c = 1";
    run("own-constant", cfg_c, spec(named, "<<Z!P, x>>"), &[("A", &instanced), ("B", one)], "<<1, 2>>");
    run("own-constant-read", cfg_c, spec(named, "<<Z!Q, x>>"), &[("A", &instanced), ("B", five)], "<<<<1, 1>>, 2>>");
    let units = "R0 == LET L == INSTANCE B WITH c <- 7 IN <<L!P, L!Q>>";
    run("own-constant-let", cfg_c, spec(units, "<<R0, x>>"), &[("A", &instanced), ("B", five)], "<<<<1, <<1, 1>>>>, 2>>");
    let units = "Z(p) == INSTANCE B WITH c <- p";
    run("own-constant-argument", cfg_c, spec(units, "<<Z(7)!P, Z(8)!Q, x>>"), &[("A", &instanced), ("B", five)], "<<1, <<1, 1>>, 2>>");
    let between = "VARIABLE c\nINSTANCE A WITH c <- 5";
    run("own-variable", cfg_c, spec(named, "<<Z!P, Z!Q, x>>"), &[("A", &instanced), ("B", between)], "<<1, <<1, 1>>, 2>>");
    let between = "CONSTANT c\nE0 == INSTANCE E WITH d <- c\nINSTANCE A WITH c <- 5";
    let more = [("A", instanced.as_str()), ("B", between), ("E", "CONSTANT d")];
    run("own-constant-beside", cfg_c, spec(named, "<<Z!P, Z!Q, x>>"), &more, "<<1, <<1, 1>>, 2>>");

    // An operator constant of its own.
    let instanced = format!("CONSTANTS c, H(_)\n{}INSTANCE N", module("N", "P == H(c)\nR(a) == H(a)"));
    let between = "CONSTANTS d, H(_)\nINSTANCE A WITH c <- d, H <- H";
    let units = "K(a) == <<\"K\", a>>\nTH(a) == <<a>>\nZ == INSTANCE B WITH d <- 29, H <- K";
    let main = spec(units, "<<Z!P, Z!R(2), x>>");
    run("own-operator", "CONSTANT c = 1\nCONSTANT H <- TH", main, &[("A", &instanced), ("B", between)], "<<<<1>>, <<2>>, 2>>");
    // The same name as a constant that the spec gives a value.
    let instanced = format!("CONSTANT k\n{}INSTANCE N", module("N", "P == k"));
    let between = "CONSTANT k\nINSTANCE A WITH k <- 5";
    let main = spec("Z == INSTANCE B WITH k <- 7", "<<Z!P, x>>");
    run("own-constant-282", "CONSTANT k = 1", main, &[("A", &instanced), ("B", between)], "<<1, 2>>");
}

/// What TLC 1.7.4 prints for each of these: a variable that no instance on the way puts anything for is the spec's
/// variable of that name, wherever it is declared (the second review of #277).
#[test]
fn a_variable_that_a_shared_definition_reads_is_the_specs_of_that_name() {
    use nests::{module, run, spec};
    let more = [
        ("A", format!("VARIABLE v\n{}INSTANCE N", module("N", "P == v\nQ == <<v, P>>"))),
        ("B", "VARIABLE d\nINSTANCE A WITH v <- d".to_owned()),
        ("C", "VARIABLE d\nINSTANCE B WITH d <- d".to_owned()),
    ];
    let read = |test: &str, head: &str, units: &str, show: &str, want: &str| {
        let text = spec(head, units, show).replace("Init == x = 2", "Init == x = 2 /\\ v = 57 /\\ d = 54");
        let text = text.replace("UNCHANGED x", "UNCHANGED <<x, v, d>>");
        run(test, "", text, &more, Ok(want));
    };
    read("variable-through-a-chain", "B", "VARIABLE v\nZed == INSTANCE C WITH d <- v", "<<Zed!Q, x>>", "<<<<57, 57>>, 2>>");
    let own = "VARIABLE v, d\n";
    let units = format!("{own}Zed == INSTANCE C WITH d <- v");
    read("variable-of-the-spec", "Naturals", &units, "<<Zed!Q, Zed!P, x>>", "<<<<57, 57>>, 57, 2>>");
    let units = format!("{own}Z == INSTANCE B WITH d <- d");
    read("variable-beside", "Naturals", &units, "<<Z!Q, x>>", "<<<<57, 57>>, 2>>");
    let units = "VARIABLE d\nZ == INSTANCE B WITH d <- d\nVARIABLE v";
    read("variable-declared-after", "Naturals", units, "<<Z!Q, x>>", "<<<<57, 57>>, 2>>");
    let units = format!("{own}R0 == LET L == INSTANCE C WITH d <- d IN <<L!Q, L!P>>");
    read("variable-in-let", "Naturals", &units, "<<R0, x>>", "<<<<<<57, 57>>, 57>>, 2>>");
}
