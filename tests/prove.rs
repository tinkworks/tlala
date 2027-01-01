//! `tlala prove`: with stand-ins for Lean's programs, as CI has no Lean, and with Lean itself where it is installed:
//! `cargo test --test prove -- --ignored`.
#![cfg(unix)]

use std::io::{BufRead, BufReader, Read};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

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
    // For the projects that turn Lake's artifact cache on.
    c.env("LAKE_CACHE_DIR", dir.join("cache"));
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

#[test]
fn outside_a_lake_project_a_missing_import_says_what_to_do() {
    let d = dir("sibling");
    let missing = r#"--run*) : > "$5"; echo "$3:1:0: error: unknown module prefix 'Dep'"; exit 1 ;;"#;
    stand_in(&d, "lean", &LEAN.replace("--run*) ", &format!("{missing}\n  --never) ")));
    stand_in(&d, "leanchecker", "exit 0");
    stand_in(&d, "lake", r#"case "$1" in setup-file) echo '{}' ;; env) echo LEAN_PATH=/of/lake ;; esac"#);
    write(&d, "A.lean", "import Dep\n");
    let (code, said) = with_stand_ins(&d, &["A.lean"]);
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("unknown module prefix 'Dep'\n\nThe file is in no Lake project"), "{said}");
    assert!(said.contains("`lakefile.toml`") && said.contains("LEAN_PATH"), "{said}");
    // Beside the file is the wrong place for `import Proofs.Dep` in `Proofs/Main.lean`.
    assert!(said.contains("in the directory that their names start from") && !said.contains("beside"), "{said}");
    // In a project the advice would be wrong.
    write(&d, "p/lakefile.toml", "name = \"p\"\n");
    write(&d, "p/A.lean", "import Dep\n");
    let (code, said) = with_stand_ins(&d, &["p/A.lean"]);
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("unknown module prefix") && !said.contains("no Lake project"), "{said}");
    // `--help` says it before anything fails.
    let (code, said) = with_stand_ins(&d, &["--help"]);
    assert!(code == Some(0) && said.contains("LEAN_PATH"), "{said}");
}

#[test]
fn what_lake_gets_and_builds_is_told_while_it_does() {
    let d = dir("told").canonicalize().expect("the directory");
    write(&d, "p/lakefile.toml", "name = \"p\"\n");
    write(&d, "p/A.lean", "");
    write(&d, "p/.lake/packages/mathlib/Mathlib.lean", "");
    write(&d, "p/.lake/packages/batteries/Batteries/Logic.lean", "");
    write(&d, "p/.lake/packages/doc-gen4/DocGen4/Load.lean", "");
    write(&d, "p/.lake/packages/foo/Foo/Basic.lean", "");
    // As Lake writes it: `foo` is a package of the project's that Mathlib doesn't need.
    let manifest = r#"{"version": "1.1.0", "packagesDir": ".lake/packages", "packages":
 [{"url": "https://github.com/leanprover-community/batteries", "type": "git", "subDir": null, "name": "batteries"},
  {"url": "https://github.com/leanprover/doc-gen4", "type": "git", "subDir": null, "name": "«doc-gen4»"}],
 "name": "mathlib"}"#;
    write(&d, "p/.lake/packages/mathlib/lake-manifest.json", manifest);
    // At each step Lake goes on only when the test has read what was told of the one before.
    let wait = |step: &str| {
        let file = d.join(step);
        format!("n=0; until [ -e '{}' ]; do n=$((n+1)); [ $n -lt 1000 ] || exit 1; sleep 0.01; done", file.display())
    };
    let lake = format!(
        r#"case "$1" in
  env) echo 'info: mathlib: checking out revision' >&2; {}; echo LEAN_PATH=/of/lake
    echo LEAN_SRC_PATH=.:.lake/packages/batteries:.lake/packages/doc-gen4:.lake/packages/foo:.lake/packages/mathlib ;;
  setup-file) [ "$3" = -v ] || exit 1
    echo '✔ [1/9] Ran p:extraDep' >&2; echo 'ℹ [2/9] Built Batteries.Logic (1s)' >&2; {}; echo '{{}}' ;;
esac"#,
        wait("got"),
        wait("built")
    );
    stand_in(&d, "lake", &lake);
    stand_in(&d, "lean", LEAN);
    stand_in(&d, "leanchecker", "exit 0");
    let mut c = Command::new(env!("CARGO_BIN_EXE_tlala"));
    c.args(["prove", "p/A.lean"]).current_dir(&d).env("PATH", format!("{}:/usr/bin:/bin", d.join("bin").display()));
    c.env("TMPDIR", d.join("tmp")).env_remove("LEAN_PATH").stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = c.spawn().expect("run tlala");
    let mut told = BufReader::new(child.stderr.take().expect("its error output"));
    let mut line = || {
        let mut line = String::new();
        told.read_line(&mut line).expect("read a line");
        line
    };
    assert_eq!(line(), "p/A.lean: Lake: mathlib: checking out revision\n");
    write(&d, "got", "");
    assert_eq!(line(), "p/A.lean: Lake is building what it imports: Batteries.Logic [2/9]\n");
    let hint = line();
    assert!(hint.contains("run `lake exe cache get` first"), "{hint}");
    write(&d, "built", "");
    let mut rest = String::new();
    told.read_to_string(&mut rest).expect("read the rest");
    let out = child.wait_with_output().expect("wait for tlala");
    // The answer is on the standard output alone.
    assert_eq!((out.status.code(), rest.as_str()), (Some(0), ""));
    assert_eq!(String::from_utf8_lossy(&out.stdout), "p/A.lean: 1 theorem proved, resting on propext\n");

    // Mathlib is there: the advice is only for what comes with it.
    write(&d, "p/Own.lean", "");
    for (module, comes) in [("Own", false), ("Foo.Basic", false), ("DocGen4.Load", true), ("Mathlib.Logic", true)] {
        stand_in(&d, "lake", &lake.replace("Batteries.Logic", module));
        let (code, said) = with_stand_ins(&d, &["p/A.lean"]);
        assert_eq!(code, Some(0), "{said}");
        assert!(said.contains(&format!("Lake is building what it imports: {module} [2/9]")), "{said}");
        assert_eq!(said.contains("cache get"), comes, "{said}");
    }
}

/// Notes the arguments, all but the first directory of the search path, and the files below that one.
const NOTES: &str = "printf '%s ' \"$@\" \"${LEAN_PATH#*:}\" > \"$LOG\"
(cd \"${LEAN_PATH%%:*}\" && find . -type f -o -type l | grep -v tlala | sort | tr '\\n' ' ') >> \"$LOG\"";

#[test]
fn of_what_is_imported_only_the_projects_own_is_checked_and_nothing_beside_it() {
    let d = dir("own").canonicalize().expect("the directory");
    let path = format!("{}:/usr/bin:/bin", d.join("bin").display());
    write(&d, "p/lakefile.toml", "name = \"p\"\n");
    write(&d, "p/A.lean", "");
    let at = |file: &str| d.join(file).display().to_string();
    // What the audit says of a module: where it belongs, the directory that has it, and its files.
    let import = |by: &str, module: &str, root: &str, files: &[(&str, &str)]| {
        let within = module.replace('.', "/");
        let top = module.split('.').next().expect("a first part");
        let root = if root.is_empty() { String::new() } else { at(root) };
        let files: Vec<String> = files.iter().map(|(part, file)| format!("\t{part}\t{}", write(&d, file, "").display())).collect();
        let files = files.concat();
        format!("tlala\timports\t{module}\t{top}\t./{within}.olean\t{by}\t{root}{files}\n")
    };
    let lake = format!(
        "case \"$1\" in setup-file) echo '{{}}' ;; env) echo LEAN_PATH=/of/lake; echo LEAN_SRC_PATH={}:{} ;; esac",
        at("p/got"),
        at("p")
    );
    stand_in(&d, "lake", &lake);
    stand_in(&d, "lean", &format!("[ \"${{1%audit.lean}}\" = \"$1\" ] || cat \"{}\"\n{LEAN}", at("said")));
    let checker = |says: &str| {
        let notes = NOTES.replace("$LOG", &at("log"));
        stand_in(&d, "leanchecker", &format!("[ \"$1\" = -v ] || exit 0\n{notes}\nfor m in {says}; do echo \"replaying $m\"; done"));
    };
    let run = || {
        let out = prove(&d, &path, &["p/A.lean"]);
        let log = std::fs::read_to_string(d.join("log")).expect("read the log");
        (out.status.code(), String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned(), log)
    };
    let package = format!("tlala\tpackage\t{}\n", at("p/got"));
    let lib = import("lake", "Lib", "p/build", &[("olean", "p/build/Lib.olean")]);
    let inner =
        import("lake", "Lib.In", "p/build", &[("olean", "p/build/Lib/In.olean"), ("olean.private", "p/build/Lib/In.olean.private")]);
    let got = import("lake", "Got", "p/got/build", &[("olean", "p/got/build/Got.olean")]);
    // Left from an earlier build.
    write(&d, "p/build/Lib/Old.olean", "");

    write(&d, "said", &format!("{lib}{inner}{got}{package}"));
    checker("Lib Lib.In");
    let (code, said, log) = run();
    assert_eq!((code, said.trim()), (Some(0), "p/A.lean: 1 theorem proved, resting on propext (1 module of packages not checked again)"));
    assert_eq!(log, format!("-v Lib {} ./Lib.olean ./Lib/In.olean ./Lib/In.olean.private ", at("p/got/build")));
    // It must say that it checked each.
    checker("Lib");
    let (code, said, _) = run();
    assert_eq!(code, Some(6), "{said}");
    assert!(said.contains("leanchecker didn't check `Lib.In`"), "{said}");
    checker("Lib; do echo found a problem in Lib; exit 1; done; for m in");
    let (code, said, _) = run();
    assert_eq!(code, Some(14), "{said}");
    assert!(said.contains("leanchecker doesn't accept it:\nfound a problem in Lib"), "{said}");

    // Lake's cache has them, by other names. Which is of a package is known by its source, and the file itself is checked
    // where it finds them: the search path has older ones, or none.
    let cached = import("lake", "Lib", "", &[("olean", "cache/1.olean"), ("ir", "cache/2.ir")]);
    let got = import("lake", "Got", "", &[("olean", "cache/3.olean")]);
    write(&d, "p/Lib.lean", "");
    write(&d, "p/got/Got.lean", "");
    write(&d, "said", &format!("{cached}{got}{package}"));
    checker("$2 $3");
    let (code, said, log) = run();
    assert_eq!(code, Some(0), "{said}");
    assert!(said.contains("(1 module of packages not checked again)"), "{said}");
    assert!(log.starts_with("-v Lib tlala_prove_") && log.ends_with("/imports ./Got.olean ./Lib.ir ./Lib.olean "), "{log}");
    // A source in the project too, and it isn't taken for a package's.
    write(&d, "p/Got.lean", "");
    checker("$2 $3 $4");
    let (code, said, log) = run();
    assert_eq!((code, said.trim()), (Some(0), "p/A.lean: 1 theorem proved, resting on propext"));
    assert!(log.starts_with("-v Got Lib tlala_prove_"), "{log}");

    // One that Lake doesn't know of isn't trusted.
    write(&d, "said", &import("path", "Lib", "p/build", &[("olean", "p/build/Lib.olean")]));
    let (code, said, _) = run();
    assert_eq!(code, Some(6), "{said}");
    assert!(said.contains("Lake doesn't say where `Lib` is"), "{said}");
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
    // Without notes it isn't the file that Lean finds an error in.
    let (code, said) = with_stand_ins(&d, &["A.lean"]);
    assert_eq!(code, Some(6), "{said}");
    assert!(said.contains("Lean didn't come to an answer:\nwrong"), "{said}");
    stand_in(&d, "lean", &format!("{prefix}\n: > \"$5\"; echo wrong; exit 1"));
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
    ("Lang.lean", "#lang lean4\ntheorem ok : 1 = 1 := rfl\n", 0, "1 theorem proved"),
    ("LangLine.lean", "#lang lean4\ntheorem ok : 1 = 1 := rfl\nexample : 1 = 1 := rfl\n", 14, "line 3: an `example`"),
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

/// The two ways that README has for a file that imports the one beside it.
#[test]
#[ignore = "needs Lean 4"]
fn lean_itself_finds_the_module_beside_a_file_as_the_readme_says() {
    let d = dir("beside");
    write(&d, "proofs/Dep.lean", "theorem one : 1 = 1 := rfl\n");
    write(&d, "proofs/Main.lean", "import Dep\ntheorem two : 1 = 1 := one\n");
    check(&d, "", "proofs/Main.lean", 1, "The file is in no Lake project");
    run(&d.join("proofs"), "lean", &["-o", "Dep.olean", "Dep.lean"]);
    let mut c = Command::new(env!("CARGO_BIN_EXE_tlala"));
    c.args(["prove", "proofs/Main.lean"]).current_dir(&d).env("TMPDIR", d.join("tmp")).env("LEAN_PATH", "proofs");
    let out = c.output().expect("run tlala");
    assert!(out.status.success() && String::from_utf8_lossy(&out.stdout).contains(FINE), "{out:?}");
    std::fs::remove_file(d.join("proofs/Dep.olean")).expect("remove the compiled file");
    write(&d, "proofs/lakefile.toml", "name = \"proofs\"\n[[lean_lib]]\nname = \"Dep\"\n");
    check(&d, "", "proofs/Main.lean", 0, FINE);
}

/// A dotted name starts from the directory above, so that is where the lakefile or the search path has to be.
#[test]
#[ignore = "needs Lean 4"]
fn lean_itself_finds_a_dotted_module_from_where_its_name_starts() {
    let d = dir("dotted");
    write(&d, "Proofs/Dep.lean", "theorem one : 1 = 1 := rfl\n");
    write(&d, "Proofs/Main.lean", "import Proofs.Dep\ntheorem two : 1 = 1 := one\n");
    check(&d, "", "Proofs/Main.lean", 1, "in the directory that their names start from");
    run(&d, "lean", &["-o", "Proofs/Dep.olean", "Proofs/Dep.lean"]);
    for (path, code) in [("Proofs", 1), (".", 0)] {
        let mut c = Command::new(env!("CARGO_BIN_EXE_tlala"));
        c.args(["prove", "Proofs/Main.lean"]).current_dir(&d).env("TMPDIR", d.join("tmp")).env("LEAN_PATH", path);
        let out = c.output().expect("run tlala");
        assert_eq!(out.status.code(), Some(code), "{path}: {out:?}");
    }
    std::fs::remove_file(d.join("Proofs/Dep.olean")).expect("remove the compiled file");
    let lakefile = "name = \"p\"\n[[lean_lib]]\nname = \"Proofs\"\n";
    write(&d, "Proofs/lakefile.toml", lakefile);
    check(&d, "", "Proofs/Main.lean", 1, "Proofs");
    std::fs::remove_file(d.join("Proofs/lakefile.toml")).expect("remove the misplaced lakefile");
    write(&d, "lakefile.toml", lakefile);
    check(&d, "", "Proofs/Main.lean", 0, FINE);
}

const FINE: &str = "1 theorem proved";
const CAUGHT: &str = "leanchecker found a problem in ";
/// Of the package that `package` makes.
const USES: &str = "import Hack\ntheorem t : 1 = 2 := fake.elim\n";

/// Checks a file of the project at `at`: its exit code, and what is said of it.
fn check(d: &Path, at: &str, file: &str, code: i32, says: &str) {
    let out = prove(&d.join(at), &std::env::var("PATH").expect("a PATH"), &[file]);
    let said = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
    assert_eq!(out.status.code(), Some(code), "{at}/{file}: {said}");
    assert!(said.contains(says), "{at}/{file}: {said}");
}

/// Makes a Lake project.
fn project(d: &Path, at: &str, more: &str) {
    write(d, &format!("{at}/lakefile.toml"), &format!("name = \"{at}\"\n{more}"));
    std::fs::create_dir_all(d.join(at).join("tmp")).expect("make its temporary directory");
}

/// Makes a package `got` in git, whose module `Hack` Lean's kernel doesn't accept, and returns how a project requires it.
fn package(d: &Path) -> String {
    project(d, "got", "[[lean_lib]]\nname = \"Hack\"\n");
    write(d, "got/Hack.lean", HACK);
    let git = ["-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false"];
    for args in [&["init", "-q", "-b", "main"][..], &["add", "."], &["commit", "-q", "-m", "x"]] {
        run(&d.join("got"), "git", &[&git, args].concat());
    }
    format!("[[require]]\nname = \"got\"\ngit = \"file://{}\"\nrev = \"main\"\n", d.join("got").display())
}

fn run(at: &Path, program: &str, args: &[&str]) {
    let out = Command::new(program).args(args).current_dir(at).env_remove("LEAN_PATH").output().expect("run it");
    assert!(out.status.success(), "{program} {args:?}: {out:?}");
}

#[test]
#[ignore = "needs Lean 4"]
fn lake_itself_says_what_it_builds_only_when_it_does() {
    let d = dir("builds").canonicalize().expect("the directory");
    project(&d, "p", "[[lean_lib]]\nname = \"Lib\"\n");
    write(&d, "p/Lib/A.lean", "theorem a : 1 = 1 := rfl\n");
    write(&d, "p/Lib/Wrong.lean", "import Lib.A\ntheorem b : 1 = 2 := rfl\n");
    write(&d, "p/Use.lean", "import Lib.A\ntheorem t : 1 = 1 := a\n");
    write(&d, "p/UseWrong.lean", "import Lib.Wrong\ntheorem t : 1 = 2 := b\n");
    let path = std::env::var("PATH").expect("a PATH");
    let said = |file: &str| String::from_utf8(prove(&d.join("p"), &path, &[file]).stderr).expect("UTF-8");
    let first = said("Use.lean");
    assert!(first.contains("Use.lean: Lake is building what it imports: Lib.A ["), "{first}");
    assert_eq!(said("Use.lean"), "");
    // Of an error, nothing that only `-v` has Lake say.
    let wrong = said("UseWrong.lean");
    assert!(wrong.contains("error: Lib/Wrong.lean:2:") && !wrong.contains("Ran "), "{wrong}");
}

#[test]
#[ignore = "needs Lean 4, and git"]
fn lean_itself_refuses_a_file_with_its_own_basics() {
    let d = dir("bare").canonicalize().expect("the directory");
    let own = "inductive False : Prop\naxiom propext : False\ntheorem bad : False := propext\n";
    let says = "starts with `prelude` and has its own";
    check(&d, "", &write_in(&d, "Bare.lean", &format!("prelude\n{own}")), 14, &format!("it {says} `False`, `propext`"));
    // With a part of `Init`, there is no `propext` yet.
    let part = "prelude\nimport Init.Prelude\naxiom propext : False\ntheorem bad : False := propext\n";
    check(&d, "", &write_in(&d, "Part.lean", part), 14, &format!("it {says} `propext`:"));
    let less = "prelude\nimport Init.Prelude\ntheorem t : True := True.intro\n";
    check(&d, "", &write_in(&d, "Less.lean", less), 0, FINE);
    check(&d, "", &write_in(&d, "Whole.lean", "prelude\nimport Init\ntheorem t : 1 = 1 := rfl\n"), 0, FINE);
    check(&d, "", &write_in(&d, "Module.lean", "module\ntheorem t : 1 = 1 := rfl\n"), 0, FINE);
    // Through a module of the project.
    project(&d, "p", "[[lean_lib]]\nname = \"Dep\"\n");
    write(&d, "p/Dep.lean", &format!("prelude\n{own}"));
    write(&d, "p/Use.lean", "prelude\nimport Dep\ntheorem t : False := bad\n");
    check(&d, "p", "Use.lean", 14, &format!("`Dep` {says} `False`, `propext`"));
    // Lean's own files import only the parts of `Init` that they need, and so does this one of Aeneas's.
    let grind = "module\nprelude\npublic import Lean.Meta.Tactic.Grind.Types\nmeta import Lean.Meta.Tactic.Grind.Attr\npublic section\n";
    write(&d, "p/Dep.lean", &format!("{grind}namespace Lean.Meta.Grind\ntheorem made : 1 = 1 := rfl\n"));
    write(&d, "p/Use.lean", "import Dep\ntheorem t : 1 = 1 := Lean.Meta.Grind.made\n");
    check(&d, "p", "Use.lean", 0, FINE);
    // Those don't have `Erased`, so the file can. The name counts, whatever is allowed or uses it.
    write(&d, "p/Dep.lean", &format!("{grind}axiom Erased : False\n"));
    write(&d, "p/Use.lean", "prelude\nimport Dep\ntheorem t : True := True.intro\n");
    check(&d, "p", "Use.lean", 14, &format!("`Dep` {says} `Erased`:"));
}

fn write_in(d: &Path, name: &str, text: &str) -> String {
    write(d, name, text);
    name.to_owned()
}

#[test]
#[ignore = "needs Lean 4, and git"]
fn lean_itself_checks_the_modules_that_a_file_imports_and_no_others() {
    let d = dir("modules").canonicalize().expect("the directory");
    project(&d, "p", "[[lean_lib]]\nname = \"Lib\"\n");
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
    check(&d, "p", "Use.lean", 0, FINE);
    write(&p, "Direct.lean", "import Lib.Bad\ntheorem t : 1 = 1 := rfl\n");
    check(&d, "p", "Direct.lean", 14, &format!("{CAUGHT}Lib.Bad"));
    // The leanchecker of Lean 4.36.0 crashes on these two together.
    write(&p, "Lib/Big.lean", "import Lean\nimport Lib.Base\ntheorem big : 1 = 1 := new\n");
    write(&p, "Both.lean", "import Lib.Big\ntheorem t : 1 = 1 := big\n");
    check(&d, "p", "Both.lean", 0, FINE);
    write(&p, "BothBad.lean", "import Lib.Big\nimport Lib.Bad\ntheorem t : 1 = 2 := fake.elim\n");
    check(&d, "p", "BothBad.lean", 14, &format!("{CAUGHT}Lib.Bad"));
    // Through a module that doesn't show what it imports.
    let hack = HACK.replacen("import Lean\n", "module\nimport Lean\nmeta import Lean\n", 1);
    write(&p, "Lib/Hidden.lean", &hack);
    write(&p, "Lib/Via.lean", "module\nimport Lib.Hidden\npublic theorem via : 1 = 2 := (fake : False).elim\n");
    for (file, module) in [("Through.lean", ""), ("ThroughModule.lean", "module\n")] {
        write(&p, file, &format!("{module}import Lib.Via\ntheorem t : 1 = 2 := via\n"));
        check(&d, "p", file, 14, &format!("{CAUGHT}Lib.Hidden"));
    }

    // A package that Lake got isn't checked again, wherever Lake keeps it; one at a path is the project's own.
    let from_git = package(&d);
    for (at, top, code, says) in [
        ("usual", from_git.clone(), 0, "(1 module of packages not checked again)"),
        ("elsewhere", format!("packagesDir = \"deps\"\n{from_git}"), 0, "(1 module of packages not checked again)"),
        ("linked", from_git.clone(), 0, "(1 module of packages not checked again)"),
        ("near", "[[require]]\nname = \"got\"\npath = \"../got\"\n".to_owned(), 14, "found a problem in Hack"),
    ] {
        project(&d, at, &top);
        if at == "linked" {
            std::fs::create_dir_all(d.join("linked/.lake")).expect("make Lake's directory");
            std::fs::create_dir_all(d.join("shared")).expect("make the shared directory");
            std::os::unix::fs::symlink(d.join("shared"), d.join("linked/.lake/packages")).expect("link it");
        }
        write(&d, &format!("{at}/Use.lean"), USES);
        check(&d, at, "Use.lean", code, says);
    }
    // In a project that is itself such a package, its own modules are checked.
    let inner = "usual/.lake/packages/got";
    std::fs::create_dir_all(d.join(inner).join("tmp")).expect("make its temporary directory");
    write(&d, &format!("{inner}/Use.lean"), USES);
    check(&d, inner, "Use.lean", 14, "found a problem in Hack");
}

// The compiled modules may be in the cache only, and older ones in the build directory.
#[test]
#[ignore = "needs Lean 4, and git"]
fn lean_itself_checks_what_is_in_lakes_artifact_cache() {
    let d = dir("cache").canonicalize().expect("the directory");
    let from_git = package(&d);
    let libs = ["Own", "Bad", "Hides", "Shows"].map(|l| format!("[[lean_lib]]\nname = \"{l}\"\n")).concat();
    project(&d, "cached", &format!("enableArtifactCache = true\n{from_git}{libs}"));
    write(&d, "cached/Bad.lean", HACK);
    write(
        &d,
        "cached/Hides.lean",
        "module\nset_option warn.sorry false\ntheorem hid : 1 = 3 := sorry\npublic theorem shown : 1 = 3 := hid\n",
    );
    write(&d, "cached/Shows.lean", "module\nimport Hides\npublic theorem shows : 1 = 3 := shown\n");
    write(&d, "cached/Use.lean", "import Own\ntheorem t : 1 = 1 := own\n");
    write(&d, "cached/UseBad.lean", "import Bad\ntheorem t : 1 = 2 := fake.elim\n");
    write(&d, "cached/UseShows.lean", "module\nimport Shows\ntheorem t : 1 = 3 := shows\n");
    write(&d, "cached/UseGot.lean", USES);
    let (good, bad) = ("theorem own : 1 = 1 := rfl\n", "theorem own : 1 = 1 := sorry\n");
    for (own, code, says) in [(bad, 14, "rests on `sorry`"), (good, 0, FINE), (bad, 14, "rests on `sorry`"), (good, 0, FINE)] {
        write(&d, "cached/Own.lean", own);
        check(&d, "cached", "Use.lean", code, says);
    }
    // First built, then from the cache alone, then with older files where the search path looks.
    for again in 0..3 {
        if again > 0 {
            for built in ["cached/.lake/build", "cached/.lake/packages/got/.lake/build"] {
                std::fs::remove_dir_all(d.join(built))
                    .or_else(|e| if again == 2 { Ok(()) } else { Err(e) })
                    .expect("remove what was built");
            }
        }
        if again == 2 {
            let old = d.join("cached/.lake/build/lib/lean");
            std::fs::create_dir_all(&old).expect("make the build directory");
            let old_file =
                write(&d, "old/Old.lean", "axiom fake : False\ntheorem own : 1 = 1 := rfl\ntheorem shows : 1 = 3 := fake.elim\n");
            for module in ["Bad", "Hides", "Shows", "Hack"] {
                run(
                    &d.join("old"),
                    "lean",
                    &[&old_file.display().to_string(), "-o", &old.join(module).with_extension("olean").display().to_string()],
                );
            }
        }
        check(&d, "cached", "Use.lean", 0, FINE);
        check(&d, "cached", "UseBad.lean", 14, &format!("{CAUGHT}Bad"));
        check(&d, "cached", "UseShows.lean", 14, "`t` rests on `sorry`");
        check(&d, "cached", "UseGot.lean", 0, "(1 module of packages not checked again)");
    }
}
