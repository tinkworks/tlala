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

/// Says where it is installed, compiles any file (`--run` its program, the file, the compiled one, the notes), and says of
/// it that it has one theorem.
const LEAN: &str = r#"case "$*" in
  --print-prefix) dirname "$(dirname "$0")" ;;
  --run*) : > "$4"; printf 'tlala\tend\t1\n' > "$5" ;;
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
    // The audit and the checker run beside each other.
    let mut steps: Vec<&str> = steps.lines().collect();
    steps.sort_unstable();
    assert_eq!(steps, [format!("checker {at}"), format!("lean {at}"), format!("lean {at}"), format!("lean {at}")]);
}

#[test]
fn a_file_of_a_lake_project_goes_through_lake() {
    let d = dir("lake");
    stand_in(
        &d,
        "lake",
        r#"case "$1" in setup-file) [ -f lakefile.toml ] && echo '{}' ;; env) echo LEAN_PATH=/of/lake ;; *) exit 9 ;; esac"#,
    );
    // Lean is given what Lake says of the file.
    stand_in(&d, "lean", &format!("[ \"$1\" != --run ] || [ \"$(cat \"$6\")\" = '{{}}' ] || exit 1\n{LEAN}"));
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

/// The names of the files below a directory, sorted.
const FILES: &str = "cd \"${LEAN_PATH%%:*}\" && find . -type f | sort | tr '\\n' ' '";

#[test]
fn of_what_is_imported_only_the_projects_own_is_checked_and_nothing_beside_it() {
    let d = dir("own").canonicalize().expect("the directory");
    // Apart from the project: what is below it is Lean's own.
    let lean = d.join("lean");
    std::fs::create_dir_all(lean.join("bin")).expect("make Lean's directory");
    let path = format!("{}:/usr/bin:/bin", lean.join("bin").display());
    write(&d, "p/lakefile.toml", "name = \"p\"\n");
    write(&d, "p/A.lean", "");
    let mut said = String::new();
    for (top, root, file) in [
        ("Init", "lean/lib", "Init.olean"),
        ("Lib", "p/build", "Lib.olean"),
        ("Lib", "p/build", "Lib/In.olean"),
        ("Got", "p/deps/got/build", "Got.olean"),
        ("Near", "p/deps/near/build", "Near.olean"),
    ] {
        let at = write(&d, &format!("{root}/{file}"), "");
        let module = file.trim_end_matches(".olean").replace('/', ".");
        said.push_str(&format!("tlala\timports\t{module}\t{top}\t{}\t{1}\t{1}\n", d.join(root).display(), at.display()));
    }
    said.push_str(&format!("tlala\tpackage\t{}\n", d.join("p/deps/got").display()));
    // Left from an earlier build.
    write(&d, "p/build/Lib/Old.olean", "");
    write(&d, "p/build/Lib/In.olean.private", "");
    let said = write(&d, "said", &said);
    stand_in(&lean, "lake", "case \"$1\" in setup-file) echo '{}' ;; env) echo LEAN_PATH=/of/lake ;; esac");
    stand_in(&lean, "lean", &format!("[ \"${{1%audit.lean}}\" = \"$1\" ] || cat \"{}\"\n{LEAN}", said.display()));
    let checker = |says: &str| {
        let log = d.join("log");
        let log = log.display();
        format!("[ \"$1\" = -v ] || exit 0\nprintf '%s ' \"$@\" \"${{LEAN_PATH#*:}}\" > \"{log}\"\n{says}\n({FILES}) >> \"{log}\"")
    };
    stand_in(&lean, "leanchecker", &checker("echo replaying Near; echo replaying Lib; echo replaying Lib.In"));
    let run = || {
        let out = prove(&d, &path, &["p/A.lean"]);
        (out.status.code(), String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned())
    };
    let (code, said) = run();
    assert_eq!(code, Some(0), "{said}");
    let log = std::fs::read_to_string(d.join("log")).expect("read the log");
    let got = d.join("p/deps/got/build");
    assert_eq!(log, format!("-v Lib Near {} ./Lib.olean ./Lib/In.olean ./Lib/In.olean.private ./Near.olean ", got.display()));

    // It must say that it checked each.
    stand_in(&lean, "leanchecker", &checker("echo replaying Near; echo replaying Lib"));
    let (code, said) = run();
    assert_eq!(code, Some(6), "{said}");
    assert!(said.contains("leanchecker didn't check `Lib.In`"), "{said}");
    stand_in(&lean, "leanchecker", &checker("echo replaying Lib; echo found a problem in Lib; exit 1"));
    let (code, said) = run();
    assert_eq!(code, Some(14), "{said}");
    assert!(said.contains("leanchecker doesn't accept it:\nfound a problem in Lib"), "{said}");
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
    write(&d, "A.txt", "");
    let (code, said) = with_stand_ins(&d, &["A.txt"]);
    assert_eq!((code, said.trim()), (Some(2), "A.txt: not a Lean file: its name doesn't end in `.lean`"));
    // The highest code is the answer.
    assert_eq!(with_stand_ins(&d, &["A.lean", "None.lean"]).0, Some(14));

    stand_in(&d, "leanchecker", "exit 0");
    for axiom in ["mine", "sorryAx"] {
        let (code, said) = with_stand_ins(&d, &["A.lean", "--allow-axiom", axiom]);
        assert_eq!(code, Some(2), "{said}");
        assert!(said.contains(axiom), "{said}");
    }
    assert_eq!(with_stand_ins(&d, &["A.lean", "--allow-axiom", "propext"]).0, Some(0));

    // The caller's directories stay the same ones where Lean runs.
    let mut c = Command::new(env!("CARGO_BIN_EXE_tlala"));
    let here = d.canonicalize().expect("the directory");
    stand_in(&d, "leanchecker", &format!("case \"$LEAN_PATH\" in *:{0}/x:/y) ;; *) exit 1 ;; esac", here.display()));
    write(&d, "deep/A.lean", "");
    c.args(["prove", "deep/A.lean"]).current_dir(&d).env("PATH", format!("{}:/usr/bin:/bin", d.join("bin").display()));
    let out = c.env("TMPDIR", d.join("tmp")).env("LEAN_PATH", "x::/y").output().expect("run tlala");
    assert_eq!(out.status.code(), Some(0), "{out:?}");

    // What Lean leaves out of the compiled file is refused, and so is a file that it may not have read to its end.
    let notes = |notes: &str| LEAN.replace("tlala\\tend\\t1\\n", notes);
    stand_in(&d, "leanchecker", "exit 0");
    stand_in(&d, "lean", &notes("tlala\\texample\\t7\\ntlala\\tend\\t9\\n"));
    let (code, said) = with_stand_ins(&d, &["A.lean"]);
    assert_eq!(code, Some(14), "{said}");
    assert!(said.contains("A.lean: line 7: an `example` has no name"), "{said}");
    stand_in(&d, "lean", &notes(""));
    let (code, said) = with_stand_ins(&d, &["A.lean"]);
    assert_eq!(code, Some(6), "{said}");
    assert!(said.contains("didn't say that it read the file to its end"), "{said}");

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
    // What only looks like an `example` isn't one, and one may look like text.
    (
        "Text.lean",
        "theorem ok : 1 = 1 := rfl\ndef f (s : String) := s\ndef s := s!\"see {f \"an example here\"} now\" -- example\n",
        0,
        "1 theorem",
    ),
    (
        "Nest.lean",
        "theorem ok : 1 = 1 := rfl\naxiom cheat : False\ndef s := s!\"{\"\\\"\"}\"\nexample : 1 = 2 := cheat.elim\n",
        14,
        "line 4: an `example`",
    ),
    (
        "Char.lean",
        "theorem ok : 1 = 1 := rfl\naxiom cheat : False\ndef s := s!\"{'\"'}\"\nexample : 1 = 2 := cheat.elim\n",
        14,
        "line 4: an `example`",
    ),
    (
        "NestExit.lean",
        "theorem ok : 1 = 1 := rfl\ndef s := s!\"{\"\\\"\"}\"\n#exit\ntheorem bad : 1 = 2 := rfl\n",
        14,
        "line 3: Lean reads nothing after",
    ),
    (
        "Token.lean",
        "theorem ok : 1 = 1 := rfl\naxiom cheat : False\nnotation \"|--\" => 5\ndef q := |-- example : 1 = 2 := cheat.elim\n",
        14,
        "line 4: an `example`",
    ),
    (
        "Postfix.lean",
        "theorem ok : 1 = 1 := rfl\nnotation a \"!\" => Nat.succ a\ndef q := (3)!example : 1 = 1 := rfl\n",
        14,
        "line 3: an `example`",
    ),
    // Below other commands, and with its errors and warnings taken away.
    ("Mutual.lean", "theorem ok : 1 = 1 := rfl\nmutual\nexample : 1 = 1 := rfl\nend\n", 14, "line 3: an `example`"),
    (
        "Guard.lean",
        "import Lean\ntheorem ok : 1 = 1 := rfl\nopen Nat in\n#guard_msgs(drop all) in example : 1 = 2 := sorry\n",
        14,
        "line 4: an `example`",
    ),
    // One that a macro writes is where it is used. A macro that nothing uses proves nothing.
    ("Macro.lean", "theorem ok : 1 = 1 := rfl\nmacro \"mk\" : command => `(example : 1 = 1 := rfl)\n\nmk\n", 14, "line 4: an `example`"),
    ("Unused.lean", "theorem ok : 1 = 1 := rfl\nmacro \"mk\" : command => `(example : 1 = 1 := rfl)\n", 0, "1 theorem proved"),
    ("Quits.lean", "import Lean\ntheorem ok : 1 = 1 := rfl\nrun_cmd (IO.Process.exit 0 : IO Unit)\n", 6, "read the file to its end"),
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

fn run(at: &Path, program: &str, args: &[&str]) {
    let out = Command::new(program).args(args).current_dir(at).env_remove("LEAN_PATH").output().expect("run it");
    assert!(out.status.success(), "{program} {args:?}: {out:?}");
}

#[test]
#[ignore = "needs Lean 4, and git"]
fn lean_itself_checks_the_modules_that_a_file_imports_and_no_others() {
    let d = dir("modules").canonicalize().expect("the directory");
    let path = std::env::var("PATH").expect("a PATH");
    let check = |at: &str, file: &str, code: i32, says: &str| {
        let out = prove(&d.join(at), &path, &[file]);
        let said = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
        assert_eq!(out.status.code(), Some(code), "{at}/{file}: {said}");
        assert!(said.contains(says), "{at}/{file}: {said}");
    };
    let project = |at: &str, more: &str| {
        write(&d, &format!("{at}/lakefile.toml"), &format!("name = \"{at}\"\n{more}"));
        std::fs::create_dir_all(d.join(at).join("tmp")).expect("make its temporary directory");
    };
    let (fine, caught) = ("1 theorem proved", "leanchecker found a problem in ");

    project("p", "[[lean_lib]]\nname = \"Lib\"\n");
    let p = d.join("p");
    write(&p, "Lib.lean", "import Lib.Base\n");
    write(&p, "Lib/Base.lean", "theorem old : 1 = 1 := rfl\n");
    write(&p, "Lib/Stale.lean", "import Lib.Base\ntheorem stale : 1 = 1 := old\n");
    write(&p, "Lib/Gone.lean", HACK);
    write(&p, "Lib/Bad.lean", HACK);
    run(&p, "lake", &["build", "Lib", "Lib.Stale", "Lib.Gone", "Lib.Bad"]);
    std::fs::remove_file(p.join("Lib/Gone.lean")).expect("remove a module");
    // `Lib.Stale` was compiled with what is no longer there.
    write(&p, "Lib/Base.lean", "theorem new : 1 = 1 := rfl\n");
    write(&p, "Use.lean", "import Lib\ntheorem t : 1 = 1 := new\n");
    check("p", "Use.lean", 0, fine);
    write(&p, "Direct.lean", "import Lib.Bad\ntheorem t : 1 = 1 := rfl\n");
    check("p", "Direct.lean", 14, &format!("{caught}Lib.Bad"));
    // Through a module that doesn't show what it imports.
    let hack = HACK.replacen("import Lean\n", "module\nimport Lean\nmeta import Lean\n", 1);
    write(&p, "Lib/Hidden.lean", &hack);
    write(&p, "Lib/Via.lean", "module\nimport Lib.Hidden\npublic theorem via : 1 = 2 := (fake : False).elim\n");
    for (file, module) in [("Through.lean", ""), ("ThroughModule.lean", "module\n")] {
        write(&p, file, &format!("{module}import Lib.Via\ntheorem t : 1 = 2 := via\n"));
        check("p", file, 14, &format!("{caught}Lib.Hidden"));
    }

    // A package that Lake got isn't checked again, wherever Lake keeps it; one at a path is the project's own.
    project("got", "[[lean_lib]]\nname = \"Hack\"\n");
    write(&d, "got/Hack.lean", HACK);
    let git = ["-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false"];
    for args in [&["init", "-q", "-b", "main"][..], &["add", "."], &["commit", "-q", "-m", "x"]] {
        run(&d.join("got"), "git", &[&git, args].concat());
    }
    let uses = "import Hack\ntheorem t : 1 = 2 := fake.elim\n";
    let from_git = format!("[[require]]\nname = \"got\"\ngit = \"file://{}\"\nrev = \"main\"\n", d.join("got").display());
    for (at, top, code, says) in [
        ("usual", from_git.clone(), 0, fine),
        ("elsewhere", format!("packagesDir = \"deps\"\n{from_git}"), 0, fine),
        ("linked", from_git, 0, fine),
        ("near", "[[require]]\nname = \"got\"\npath = \"../got\"\n".to_owned(), 14, "found a problem in Hack"),
    ] {
        project(at, &top);
        if at == "linked" {
            std::fs::create_dir_all(d.join("linked/.lake")).expect("make Lake's directory");
            std::fs::create_dir_all(d.join("shared")).expect("make the shared directory");
            std::os::unix::fs::symlink(d.join("shared"), d.join("linked/.lake/packages")).expect("link it");
        }
        write(&d, &format!("{at}/Use.lean"), uses);
        check(at, "Use.lean", code, says);
    }
    // In a project that is itself such a package, its own modules are checked.
    let inner = "usual/.lake/packages/got";
    std::fs::create_dir_all(d.join(inner).join("tmp")).expect("make its temporary directory");
    write(&d, &format!("{inner}/Use.lean"), uses);
    check(inner, "Use.lean", 14, "found a problem in Hack");
}
