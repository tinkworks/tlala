//! `tlala prove`: with stand-ins for Lean's programs, as CI has no Lean, and with Lean itself where it is installed:
//! `cargo test --test prove -- --ignored`.
#![cfg(unix)]

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// An empty directory for one test.
fn dir(test: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("prove-{test}"));
    let _ = std::fs::remove_dir_all(&dir);
    for d in ["bin", "tmp"] {
        std::fs::create_dir_all(dir.join(d)).expect("make the test directory");
    }
    dir
}

fn stand_in(dir: &Path, name: &str, script: &str) {
    let path = dir.join("bin").join(name);
    std::fs::write(&path, format!("#!/bin/sh\n{script}\n")).expect("write the stand-in");
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).expect("make it a program");
}

fn write(dir: &Path, name: &str, text: &str) -> PathBuf {
    let path = dir.join(name);
    std::fs::create_dir_all(path.parent().expect("in a directory")).expect("make its directory");
    std::fs::write(&path, text).expect("write the file");
    path
}

fn prove(dir: &Path, path: &str, args: &[&str]) -> Output {
    let mut c = Command::new(env!("CARGO_BIN_EXE_tlala"));
    c.arg("prove").args(args).current_dir(dir).env("PATH", path).env("TMPDIR", dir.join("tmp")).env_remove("LEAN_PATH");
    let out = c.output().expect("run tlala");
    let left = std::fs::read_dir(dir.join("tmp")).expect("list the temporary directory").count();
    assert_eq!(left, 0, "tlala left something behind");
    out
}

fn with_stand_ins(dir: &Path, args: &[&str]) -> (Option<i32>, String) {
    let out = prove(dir, &format!("{}:/usr/bin:/bin", dir.join("bin").display()), args);
    (out.status.code(), String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned())
}

/// Compiles any file (`-o`), and says of it that it has one theorem.
const LEAN: &str = r#"case "$*" in
  *" -o "*) : ;;
  *) printf 'tlala\ttheorem\tt\ntlala\trests\ttheorem\tt\tpropext\ntlala\tend\n' ;;
esac"#;

#[test]
fn a_proof_is_compiled_then_audited_then_checked_again() {
    let d = dir("steps");
    let log = |what: &str| format!("echo \"{what} $PWD\" >> \"{}\"", d.join("log").display());
    stand_in(&d, "lean", &format!("{}\n{LEAN}", log("lean")));
    stand_in(&d, "leanchecker", &format!("[ \"$1\" = TlalaProof ] && [ -d \"$LEAN_PATH\" ] || exit 1\n{}", log("checker")));
    write(&d, "specs/A.lean", "");
    let (code, said) = with_stand_ins(&d, &["specs/A.lean"]);
    assert_eq!((code, said.trim()), (Some(0), "specs/A.lean: 1 theorem proved, resting on propext"));
    // Beside the file, for elan to find its `lean-toolchain`.
    let at = d.join("specs").canonicalize().expect("the directory");
    let at = at.display();
    let steps = std::fs::read_to_string(d.join("log")).expect("read the log");
    assert_eq!(steps, format!("lean {at}\nlean {at}\nchecker {at}\n"));
}

#[test]
fn a_file_of_a_lake_project_goes_through_lake() {
    let d = dir("lake");
    stand_in(&d, "lake", r#"case "$1" in lean) [ -f lakefile.toml ] ;; env) shift; exec "$@" ;; *) exit 9 ;; esac"#);
    stand_in(&d, "lean", LEAN);
    stand_in(&d, "leanchecker", "exit 0");
    write(&d, "p/lakefile.toml", "name = \"p\"\n");
    write(&d, "p/Deep/A.lean", "");
    let (code, said) = with_stand_ins(&d, &["p/Deep/A.lean"]);
    assert_eq!(code, Some(0), "{said}");
    // Without lake, Lean alone isn't tried: it wouldn't find what the file imports.
    std::fs::remove_file(d.join("bin/lake")).expect("remove lake");
    let (code, said) = with_stand_ins(&d, &["p/Deep/A.lean"]);
    assert_eq!(code, Some(6), "{said}");
    assert!(said.contains("`lake` isn't on the PATH"), "{said}");
}

#[test]
fn what_stops_a_proof_has_its_own_exit_code() {
    let d = dir("codes");
    write(&d, "A.lean", "");
    let (code, said) = with_stand_ins(&d, &["A.lean"]);
    assert_eq!(code, Some(6), "{said}");
    assert!(said.contains("install Lean"), "{said}");

    stand_in(&d, "lean", LEAN);
    stand_in(&d, "leanchecker", "echo no; exit 1");
    let (code, said) = with_stand_ins(&d, &["A.lean"]);
    assert_eq!(code, Some(14), "{said}");
    assert!(said.contains("leanchecker doesn't accept it"), "{said}");
    assert_eq!(with_stand_ins(&d, &["None.lean"]).0, Some(3));

    // An audit that says nothing is no answer.
    stand_in(&d, "lean", "exit 0");
    assert_eq!(with_stand_ins(&d, &["A.lean"]).0, Some(6));
    stand_in(&d, "lean", "echo wrong; exit 1");
    let (code, said) = with_stand_ins(&d, &["A.lean"]);
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("Lean finds an error:\nwrong"), "{said}");
}

/// Files, the exit code of each, and what is said of it.
const REAL: &[(&str, &str, i32, &str)] = &[
    ("Good.lean", "theorem good (a b : Nat) : a + b = b + a := Nat.add_comm a b\n", 0, "1 theorem proved, resting on no axiom"),
    ("Sorry.lean", "set_option warn.sorry false\ntheorem bad : 1 = 2 := sorry\n", 14, "`bad` rests on `sorry`"),
    ("Example.lean", "theorem ok : 1 = 1 := rfl\nexample : 1 = 2 := sorry\n", 14, "an `example` in it is unfinished"),
    ("Axiom.lean", "axiom cheat : 1 = 3\ntheorem worse : 1 = 3 := cheat\n", 14, "`worse` rests on the axiom `cheat`"),
    ("Error.lean", "theorem no : 1 = 2 := rfl\n", 1, "Lean finds an error"),
    ("Empty.lean", "def f := 1\n", 14, "it has no theorem"),
    // Lean has a theorem for `ok`, which only says what every `S` was made with.
    ("Field.lean", "structure S where\n  n : Nat\n  ok : n ≠ 0\n", 14, "it has no theorem"),
    (
        "Kernel.lean",
        "import Lean\nopen Lean Elab Command\nset_option debug.skipKernelTC true in\nrun_cmd liftCoreM do\n  addDecl <| \
         .thmDecl { name := `fake, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }\n\
         theorem uses : False := fake\n",
        14,
        "leanchecker doesn't accept it",
    ),
    // What the project's other file leaves unfinished counts only where it is used.
    ("p/Use.lean", "import Dep\ntheorem use : 1 = 2 := dep\n", 14, "`use` rests on `sorry`"),
    ("p/Fine.lean", "import Dep\ntheorem ok : 1 = 1 := fine\n", 0, "1 theorem proved"),
];

#[test]
#[ignore = "needs Lean 4"]
fn lean_itself_accepts_and_refuses_what_it_should() {
    let d = dir("real");
    write(&d, "p/lakefile.toml", "name = \"p\"\n[[lean_lib]]\nname = \"Dep\"\n");
    write(&d, "p/Dep.lean", "theorem dep : 1 = 2 := sorry\ntheorem fine : 1 = 1 := rfl\n");
    let path = std::env::var("PATH").expect("a PATH");
    for &(file, text, code, says) in REAL {
        write(&d, file, text);
        let out = prove(&d, &path, &[file]);
        let said = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
        assert_eq!(out.status.code(), Some(code), "{file}: {said}");
        assert!(said.contains(says), "{file}: {said}");
    }
    let out = prove(&d, &path, &["Axiom.lean", "--allow-axiom", "cheat"]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
}
