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
            // Several loops are as good, and tlala's is the nearest.
            _ if verdict == "temporal property" => {
                assert!(states <= shown.parse().expect("a number"), "{config}: {said}");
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
        ("Calls", "(* --algorithm C variables x = 0; begin L: call p(); end algorithm *)", 4, "T.tla:3:43: `call`"),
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
