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

/// Says where it is installed, compiles any file (`-o`), and says of it that it has one theorem.
const LEAN: &str = r#"case "$*" in
  --print-prefix) dirname "$(dirname "$0")" ;;
  *" -o "*) for to; do :; done; : > "$to" ;;
  *) printf 'tlala\ttheorem\tt\ntlala\trests\ttheorem\tt\tpropext\ntlala\tend\n' ;;
esac"#;

#[test]
fn a_proof_is_compiled_then_audited_then_checked_again() {
    let d = dir("steps");
    let log = |what: &str| format!("echo \"{what} $PWD\" >> \"{}\"", d.join("log").display());
    stand_in(&d, "lean", &format!("{}\n{LEAN}", log("lean")));
    stand_in(&d, "leanchecker", &format!("[ -f \"$LEAN_PATH/$1.olean\" ] || exit 1\n{}", log("checker")));
    write(&d, "specs/A.lean", "");
    let (code, said) = with_stand_ins(&d, &["specs/A.lean"]);
    assert_eq!((code, said.trim()), (Some(0), "specs/A.lean: 1 theorem proved, resting on propext"));
    // Beside the file, for elan to find its `lean-toolchain`.
    let at = d.join("specs").canonicalize().expect("the directory");
    let at = at.display();
    let steps = std::fs::read_to_string(d.join("log")).expect("read the log");
    assert_eq!(steps, format!("lean {at}\nlean {at}\nlean {at}\nchecker {at}\n"));
}

#[test]
fn a_file_of_a_lake_project_goes_through_lake() {
    let d = dir("lake");
    stand_in(&d, "lake", r#"case "$1" in lean) [ -f lakefile.toml ] ;; env) echo LEAN_PATH=/of/lake ;; *) exit 9 ;; esac"#);
    stand_in(&d, "lean", LEAN);
    // What was just compiled is found before anything of the project.
    stand_in(&d, "leanchecker", "case \"$LEAN_PATH\" in *tlala-prove-*:/of/lake) ;; *) exit 1 ;; esac");
    write(&d, "p/lakefile.toml", "name = \"p\"\n");
    write(&d, "p/Deep/A.lean", "");
    let (code, said) = with_stand_ins(&d, &["p/Deep/A.lean"]);
    assert_eq!(code, Some(0), "{said}");
    // Without lake, Lean alone isn't tried: it wouldn't find what the file imports.
    stand_in(&d, "lake", "echo no such project; exit 1");
    let (code, said) = with_stand_ins(&d, &["p/Deep/A.lean"]);
    assert_eq!(code, Some(6), "{said}");
    assert!(said.contains("Lake can't read the project:\nno such project"), "{said}");
    std::fs::remove_file(d.join("bin/lake")).expect("remove lake");
    let (code, said) = with_stand_ins(&d, &["p/Deep/A.lean"]);
    assert_eq!(code, Some(6), "{said}");
    assert!(said.contains("has no `lake`"), "{said}");
}

#[test]
fn what_stops_a_proof_has_its_own_exit_code() {
    let d = dir("codes");
    write(&d, "A.lean", "");
    let (code, said) = with_stand_ins(&d, &["A.lean"]);
    assert_eq!(code, Some(6), "{said}");
    assert!(said.contains("install Lean"), "{said}");

    stand_in(&d, "lean", LEAN);
    let (code, said) = with_stand_ins(&d, &["A.lean"]);
    assert_eq!(code, Some(6), "{said}");
    assert!(said.contains("has no `leanchecker`"), "{said}");
    stand_in(&d, "leanchecker", "echo no; exit 1");
    let (code, said) = with_stand_ins(&d, &["A.lean"]);
    assert_eq!(code, Some(14), "{said}");
    assert!(said.contains("leanchecker doesn't accept it"), "{said}");
    assert_eq!(with_stand_ins(&d, &["None.lean"]).0, Some(3));
    assert_eq!(with_stand_ins(&d, &["bin"]).0, Some(3));
    // The highest code is the answer.
    assert_eq!(with_stand_ins(&d, &["A.lean", "None.lean"]).0, Some(14));

    stand_in(&d, "leanchecker", "exit 0");
    for axiom in ["mine", "sorryAx"] {
        let (code, said) = with_stand_ins(&d, &["A.lean", "--allow-axiom", axiom]);
        assert_eq!(code, Some(2), "{said}");
        assert!(said.contains(axiom), "{said}");
    }
    assert_eq!(with_stand_ins(&d, &["A.lean", "--allow-axiom", "propext"]).0, Some(0));

    // An audit that says nothing is no answer.
    let prefix = r#"[ "$1" != --print-prefix ] || { dirname "$(dirname "$0")"; exit 0; }"#;
    stand_in(&d, "lean", "echo no such version >&2; exit 1");
    let (code, said) = with_stand_ins(&d, &["A.lean"]);
    assert_eq!(code, Some(6), "{said}");
    assert!(said.contains("no such version") && said.contains("doesn't run"), "{said}");
    stand_in(&d, "lean", prefix);
    assert_eq!(with_stand_ins(&d, &["A.lean"]).0, Some(6));
    stand_in(&d, "lean", &format!("{prefix}\necho wrong; exit 1"));
    let (code, said) = with_stand_ins(&d, &["A.lean"]);
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("Lean finds an error:\nwrong"), "{said}");
}

/// Puts in a theorem that Lean's kernel doesn't see.
const HACK: &str = "import Lean\nopen Lean Elab Command\nset_option debug.skipKernelTC true in\nrun_cmd liftCoreM do\n  addDecl <| \
                    .thmDecl { name := `fake, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }\n";

/// Files, the exit code of each, and what is said of it.
const REAL: &[(&str, &str, i32, &str)] = &[
    ("Good.lean", "theorem good (a b : Nat) : a + b = b + a := Nat.add_comm a b\n", 0, "1 theorem proved, resting on no axiom"),
    ("Sorry.lean", "set_option warn.sorry false\ntheorem bad : 1 = 2 := sorry\n", 14, "`bad` rests on `sorry`"),
    ("Example.lean", "theorem ok : 1 = 1 := rfl\nexample : 1 = 2 := sorry\n", 14, "line 2: an `example` has no name"),
    ("Axiom.lean", "axiom cheat : 1 = 3\ntheorem worse : 1 = 3 := cheat\n", 14, "`worse` rests on the axiom `cheat`"),
    ("Tab.lean", "axiom «che\tat» : 1 = 3\ntheorem worse : 1 = 3 := «che\tat»\n", 14, "`worse` rests on the axiom `«che\\tat»`"),
    ("Exit.lean", "theorem ok : 1 = 1 := rfl\n#exit\ntheorem bad : 1 = 2 := rfl\n", 14, "line 2: Lean reads nothing after `#exit`"),
    // Its notations and names are no part of the audit.
    (
        "Names.lean",
        "notation \"n\" => 5\nnotation \"env\" => 6\ndef Std.HashMap := 1\ndef Lean.Json := 1\ntheorem ok : n = 5 := rfl\n",
        0,
        "1 theorem proved",
    ),
    ("Error.lean", "theorem no : 1 = 2 := rfl\n", 1, "Lean finds an error"),
    ("Empty.lean", "def f := 1\n", 14, "it has no theorem"),
    // Lean has a theorem for `ok`, which only says what every `S` was made with.
    ("Field.lean", "structure S where\n  n : Nat\n  ok : n ≠ 0\n", 14, "it has no theorem"),
    ("Kernel.lean", HACK, 14, "leanchecker doesn't accept it"),
    // What the project's other file leaves unfinished counts only where it is used.
    ("p/Use.lean", "import Dep\ntheorem use : 1 = 2 := dep\n", 14, "`use` rests on `sorry`"),
    // A module of the project has the name that this file once had while it was checked.
    ("p/TlalaProof.lean", "theorem good : 1 = 1 := rfl\n", 0, "1 theorem proved"),
    ("p/ImportsIt.lean", "import TlalaProof\ntheorem ok : 1 = 1 := good\n", 0, "1 theorem proved"),
    ("p/Other.lean", "axiom cheat : False\ntheorem bad : 1 = 2 := cheat.elim\n", 14, "`bad` rests on the axiom `cheat`"),
    ("p/TlalaProof.lean", "axiom cheat : False\ntheorem bad : 1 = 2 := cheat.elim\n", 14, "`bad` rests on the axiom `cheat`"),
    // What it imports was put in without the kernel seeing it.
    ("p/UsesHack.lean", "import Hack\ntheorem bad : 1 = 2 := fake.elim\n", 14, "leanchecker doesn't accept it"),
    ("p/Fine.lean", "import Dep\ntheorem ok : 1 = 1 := fine\n", 0, "1 theorem proved"),
];

#[test]
#[ignore = "needs Lean 4"]
fn lean_itself_accepts_and_refuses_what_it_should() {
    let d = dir("real");
    let lib = |name: &str| format!("[[lean_lib]]\nname = \"{name}\"\n");
    write(&d, "p/lakefile.toml", &format!("name = \"p\"\n{}{}{}", lib("Dep"), lib("Hack"), lib("TlalaProof")));
    write(&d, "p/Hack.lean", HACK);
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
