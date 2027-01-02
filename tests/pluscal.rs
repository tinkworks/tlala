//! `tlala translate` against `pcal.trans` 1.7.4: on each algorithm of `tests/pluscal/`, a check of tlala's translation
//! gives what TLC gives of `pcal.trans`'s, which `compare/pluscal.py` records.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn algorithms() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/pluscal")
}

/// A folder of the test's own with a copy of every module and config.
fn copied(test: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("pluscal-{test}"));
    std::fs::create_dir_all(&dir).expect("make the test directory");
    for entry in std::fs::read_dir(algorithms()).expect("read tests/pluscal") {
        let path = entry.expect("read tests/pluscal").path();
        if path.is_dir() {
            continue;
        }
        std::fs::copy(&path, dir.join(path.file_name().expect("a file"))).expect("copy");
    }
    dir
}

fn tlala(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_tlala")).current_dir(dir).args(args).output().expect("run tlala")
}

fn text(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

/// The number before `what`.
fn count(said: &str, what: &str) -> Option<String> {
    let before = said.split_once(what)?.0;
    Some(before.rsplit([' ', '\n']).next()?.replace(',', ""))
}

#[test]
fn translations_check_as_pcals_do() {
    let dir = copied("answers");
    let expected = std::fs::read_to_string(algorithms().join("expected.tsv")).expect("read the answers");
    let mut configs = 0;
    for row in expected.lines().skip(1) {
        let [config, exit, verdict, generated, distinct, shown] = row.split('\t').collect::<Vec<_>>()[..] else {
            panic!("a row of six: {row}");
        };
        let module = config.split('.').next().expect("a name");
        // A config of `MCName` checks the algorithm of `Name`, which that module extends.
        let algorithm = format!("{}.tla", module.strip_prefix("MC").unwrap_or(module));
        let out = tlala(&dir, &["translate", &algorithm]);
        assert_eq!(out.status.code(), Some(0), "{config}: {}", text(&out));
        let out = tlala(&dir, &["check", &format!("{module}.tla"), "--config", config, "--workers", "2"]);
        let said = text(&out);
        let code = out.status.code();
        if verdict == "assert" {
            // An assertion that fails has TLC's code 14; to tlala it is an expression without a value.
            assert!(code == Some(5) && said.contains("Failure of assertion"), "{config}: {said}");
        } else {
            assert_eq!(code.map(|c| c.to_string()).as_deref(), Some(exit), "{config}: {said}");
        }
        let states = said.lines().filter(|l| l.starts_with("State ")).count();
        match verdict.split_once(' ') {
            _ if verdict == "pass" => {
                assert_eq!(count(&said, " states generated").as_deref(), Some(generated), "{config}: {said}");
                assert_eq!(count(&said, " distinct states found").as_deref(), Some(distinct), "{config}: {said}");
            }
            Some(("invariant", name)) => {
                assert!(said.contains(&format!("Invariant {name} is violated")), "{config}: {said}");
                assert_eq!(states.to_string(), shown, "{config}: {said}");
            }
            _ if verdict == "deadlock" => assert_eq!(states.to_string(), shown, "{config}: {said}"),
            // Which fair loop is shown is `check`'s to choose, but not one that takes longer to show than TLC's.
            _ if verdict == "temporal property" => {
                assert!(states > 0 && states <= shown.parse().expect("a length"), "{config}: TLC shows {shown}: {said}");
            }
            _ => assert_eq!(verdict, "assert", "{config}: a verdict that this test doesn't know"),
        }
        configs += 1;
    }
    let found = std::fs::read_dir(algorithms())
        .expect("read tests/pluscal")
        .filter(|e| e.as_ref().is_ok_and(|e| e.path().extension().is_some_and(|x| x == "cfg")));
    assert_eq!(configs, found.count(), "every config has its answer");
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

#[test]
fn what_cannot_be_translated_leaves_the_module_as_it_was() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("pluscal-refused");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    for (name, body, code, says) in [
        ("None", "x == 1", 17, "no `--algorithm`"),
        ("Calls", "(* --algorithm C variables x = 0; begin L: call p(); end algorithm *)", 1, "T.tla:3:49: there is no procedure `p`"),
        ("Option", "\\* PlusCal options (version 1.5)\n(* --algorithm C { variables x = 0; { L: skip } } *)", 4, "T.tla:3:21: the option"),
        ("Twice", "(* --algorithm C variables x = 0; begin L: x := 1; x := 2; end algorithm *)", 1, "assigned twice"),
        ("Expression", "(* --algorithm C variables x = 0; begin L: x := 1 + ; end algorithm *)", 1, "doesn't parse"),
    ] {
        let module = format!("---- MODULE T ----\nEXTENDS Naturals\n{body}\n====\n");
        std::fs::write(dir.join("T.tla"), &module).expect("write the module");
        let out = tlala(&dir, &["translate", "T.tla"]);
        assert_eq!(out.status.code(), Some(code), "{name}: {}", text(&out));
        assert!(text(&out).contains(says), "{name}: {}", text(&out));
        assert_eq!(std::fs::read_to_string(dir.join("T.tla")).expect("read it"), module, "{name}");
    }
    let out = tlala(&dir, &["translate", "Absent.tla"]);
    assert_eq!(out.status.code(), Some(3), "{}", text(&out));
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// `check` takes what `pcal.trans` wrote for the translation that it is, and says so when it no longer is, or isn't there.
#[test]
fn check_says_when_the_translation_is_old_or_missing() {
    let dir = copied("stale");
    let mut modules = 0;
    for entry in std::fs::read_dir(algorithms().join("translated")).expect("read what pcal.trans wrote") {
        let path = entry.expect("read what pcal.trans wrote").path();
        let name = path.file_name().and_then(|n| n.to_str()).expect("a name");
        let module = std::fs::read_to_string(&path).expect("read a module");
        // Nothing is checked: only what comes before counts.
        std::fs::write(dir.join("Nothing.cfg"), "INIT NoSuchInit\nNEXT Next\n").expect("write a config");
        let check = |module: &str| {
            std::fs::write(dir.join(name), module).expect("write the module");
            text(&tlala(&dir, &["check", name, "--config", "Nothing.cfg"]))
        };
        let said = check(&module);
        // A module with constants comes to those first.
        let ends = ["Nothing.cfg:1: this names `NoSuchInit`", "the config gives the constant `"];
        assert!(!said.contains("warning") && ends.iter().any(|e| said.contains(e)), "{name}: {said}");

        let (algorithm, rest) = module.split_once("\\* BEGIN TRANSLATION").expect("a translation");
        let line = algorithm.lines().count() + 1;
        let said = check(&format!(
            "{algorithm}\\* BEGIN TRANSLATION{}",
            rest.replacen("pc' = ", "pc' # ", 1).replacen("Next == ", "Next == FALSE \\/ ", 1)
        ));
        assert!(said.contains(&format!("{name}:{line}: warning: this isn't the translation")), "{name}: {said}");

        let said = check(&format!("{algorithm}===="));
        assert!(said.contains("warning: the PlusCal algorithm isn't translated"), "{name}: {said}");
        assert!(said.contains(&format!("`tlala translate {name}` first")), "{name}: {said}");
        modules += 1;
    }
    assert!(modules > 10, "{modules} modules");

    // It is said of a module that the spec extends too, and changes no answer.
    let spec = "MCPublishCrates.tla";
    let out = tlala(&dir, &["check", spec, "--config", "Nothing.cfg"]);
    let said = text(&out);
    // The spec's own name ends the same way.
    assert!(
        said.lines().any(|l| l.starts_with("PublishCrates.tla:") && l.contains("warning: the PlusCal algorithm isn't translated")),
        "{said}"
    );
    assert!(said.contains("`tlala translate PublishCrates.tla` first"), "{said}");
    std::fs::copy(algorithms().join("translated/Peterson.tla"), dir.join("Peterson.tla")).expect("copy");
    let module = std::fs::read_to_string(dir.join("Peterson.tla")).expect("read it");
    std::fs::write(dir.join("Peterson.tla"), module.replacen("Terminating == ", "Terminating == TRUE /\\ ", 1)).expect("write it");
    let out = tlala(&dir, &["check", "Peterson.tla"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

#[test]
fn an_algorithm_between_the_lines_of_a_translation_is_kept() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("pluscal-kept");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let module = "---- MODULE T ----\n\\* BEGIN TRANSLATION\nOld == 1\n\
                  (* --algorithm a variables x = 0; begin A: x := 1; end algorithm *)\n\\* END TRANSLATION\n====\n";
    std::fs::write(dir.join("T.tla"), module).expect("write the module");
    let out = tlala(&dir, &["translate", "T.tla"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert_eq!(std::fs::read_to_string(dir.join("T.tla")).expect("read it"), module);
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// The file that is written is the one that a link leads to, with the permissions it had.
#[cfg(unix)]
#[test]
fn writing_keeps_a_link_and_permissions() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("pluscal-link");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("real")).expect("make the test directory");
    let (real, link) = (dir.join("real/T.tla"), dir.join("T.tla"));
    let module = "---- MODULE T ----\n(* --algorithm a variables x = 0; begin A: x := 1; end algorithm *)\n====\n";
    std::fs::write(&real, module).expect("write the module");
    let mode = |m| std::fs::set_permissions(&real, std::fs::Permissions::from_mode(m)).expect("set the mode");
    std::os::unix::fs::symlink(&real, &link).expect("make the link");

    mode(0o400);
    let out = tlala(&dir, &["translate", "T.tla"]);
    assert_eq!(out.status.code(), Some(3), "{}", text(&out));
    assert_eq!(std::fs::read_to_string(&real).expect("read it"), module);

    mode(0o600);
    let out = tlala(&dir, &["translate", "T.tla"]);
    assert_eq!(out.status.code(), Some(0), "{}", text(&out));
    assert!(std::fs::symlink_metadata(&link).expect("the link").file_type().is_symlink());
    assert!(std::fs::read_to_string(&real).expect("read it").contains("BEGIN TRANSLATION"));
    assert_eq!(std::fs::metadata(&real).expect("the file").permissions().mode() & 0o777, 0o600);
    assert_eq!(std::fs::read_dir(dir.join("real")).expect("list").count(), 1, "nothing is left beside it");
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}
