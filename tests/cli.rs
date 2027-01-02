//! Runs the built binary the way CI does.

use std::path::Path;
use std::process::Command;

#[test]
fn prints_its_version() {
    let out = Command::new(env!("CARGO_BIN_EXE_tlala")).arg("--version").output().expect("run tlala");
    assert!(out.status.success());
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), concat!("tlala ", env!("CARGO_PKG_VERSION")));
}

fn tlala_parse(name: &str, src: impl AsRef<[u8]>) -> std::process::Output {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("cli");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let file = dir.join(name);
    std::fs::write(&file, src).expect("write the spec");
    let out = Command::new(env!("CARGO_BIN_EXE_tlala")).arg("parse").arg(&file).output().expect("run tlala");
    std::fs::remove_file(&file).expect("remove the spec");
    out
}

#[test]
fn parse_exits_0_and_says_what_the_module_holds() {
    let out = tlala_parse("Ok.tla", "---- MODULE Ok ----\nVARIABLE x\nInit == x = 0\n====\n");
    assert_eq!(out.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&out.stdout).contains("module Ok, 0 constants, 1 variables, 1 definitions"));
}

#[test]
fn parse_names_the_line_and_column_of_an_error() {
    let out = tlala_parse("Bad.tla", "---- MODULE Bad ----\nInit == x = \n====\n");
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("Bad.tla:3:1: expected an expression"));
}

#[test]
fn parse_reads_temporal_quantifiers_and_on() {
    let out = tlala_parse("Inst.tla", "---- MODULE Inst ----\nX == \\AA y : y\n====\n");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let out = tlala_parse("Late.tla", "---- MODULE Late ----\nX == \\AA y : y\nY == (1 +\n====\n");
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("Late.tla:4:1: expected an expression"), "{out:?}");
}

/// A module is named as its `.tla` file, letter case too, and ends with `====` (#31).
#[test]
fn parse_holds_a_module_to_its_file() {
    for (file, module, code) in [
        ("Name.tla", "Name", 0),
        ("NameUpper.TLA", "NameUpper", 0),
        ("Other.tla", "Name", 1),
        ("lower.tla", "Lower", 1),
        ("Name.old.tla", "Name", 1),
        (".tla", "Name", 1),
        ("Name.txt", "Other", 0),
        ("tla", "Other", 0),
    ] {
        let out = tlala_parse(file, format!("---- MODULE {module} ----\nx == 1\n====\n"));
        assert_eq!(out.status.code(), Some(code), "{file}: {out:?}");
        assert_eq!(out.stdout.is_empty(), code == 1, "{file}: {out:?}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(err.contains(&format!(":1:13: module `{module}` is in a file named `{file}`")), code == 1, "{file}: {err}");
    }
    let out = tlala_parse("Cut.tla", "---- MODULE Cut ----\nx == 1\n");
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("Cut.tla:3:1: module `Cut` has no end"), "{out:?}");
}

/// A config in place of the spec is named as one, and isn't asked for a `MODULE` line (#169). A module may be in a file
/// with any ending, so one in a `.cfg` is still read.
#[test]
fn a_config_given_as_the_spec_is_named_as_one() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("config-as-spec");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let [lower, upper, other, module] = ["Spec.cfg", "Upper.CFG", "Spec.txt", "Module.cfg"].map(|name| dir.join(name));
    for file in [&lower, &upper, &other] {
        std::fs::write(file, "INIT Init\nNEXT Next\n").expect("write a config");
    }
    std::fs::write(&module, "---- MODULE Any ----\nx == 1\n====\n").expect("write a module");
    let run = |args: &[&std::ffi::OsStr]| {
        let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args(args).output().expect("run tlala");
        (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    for file in [&lower, &upper] {
        let said =
            format!("{}: this is a config, not a spec: give the spec's `.tla` file here, and a config with `--config`\n", file.display());
        for args in [
            &["check".as_ref(), file.as_os_str()][..],
            &["trace".as_ref(), file.as_os_str(), "run.ndjson".as_ref()],
            &["parse".as_ref(), file.as_os_str()],
        ] {
            let config: &[&std::ffi::OsStr] = if args[0] == "parse" { &[] } else { &["--config".as_ref(), file.as_os_str()] };
            assert_eq!(run(&[args, config].concat()), (Some(1), said.clone()), "{args:?}");
        }
    }
    // Without `--config` too: the config is then looked for where the spec is said to be.
    let (code, err) = run(&["check".as_ref(), lower.as_os_str()]);
    assert_eq!(code, Some(1), "{err}");
    assert!(err.contains("this is a config, not a spec"), "{err}");

    let (code, err) = run(&["parse".as_ref(), other.as_os_str()]);
    assert_eq!(code, Some(1), "{err}");
    assert!(err.contains("Spec.txt:1:1: no module: "), "{err}");
    assert_eq!(run(&["parse".as_ref(), module.as_os_str()]), (Some(0), String::new()));
}

/// A file with a byte order mark, or with bytes that aren't UTF-8 in comments, is read; elsewhere such a
/// byte is a syntax error at its place, not a file that can't be read (#34).
#[test]
fn parse_reads_files_that_are_not_plain_utf8() {
    let out = tlala_parse("Bom.tla", b"\xEF\xBB\xBF---- MODULE Bom ----\nx == 1\n====\n");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    // The mark takes no column.
    let out = tlala_parse("BomOther.tla", b"\xEF\xBB\xBF---- MODULE Bom ----\nx == 1\n====\n");
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("BomOther.tla:1:13: module `Bom`"), "{out:?}");

    let out = tlala_parse("Latin.tla", b"\xE9\n---- MODULE Latin ----\n\\* abc\xE9\nx == (* \xE9 *) 1\n====\n\xE9\n");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    for (src, place) in [(&b"abc\xE9 == 1"[..], "2:4"), (b"x == (* \xE9 *) \"abc\xE9\"", "2:18")] {
        let out = tlala_parse("Latin.tla", [b"---- MODULE Latin ----\n", src, b"\n====\n"].concat());
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(out.stdout.is_empty(), "{out:?}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains(&format!("Latin.tla:{place}: byte 0xE9 isn't UTF-8")), "{err}");
    }
}

/// Standard input has no name to hold the module to.
#[cfg(unix)]
#[test]
fn parse_of_standard_input_takes_any_module_name() {
    use std::io::Write as _;
    let mut child = Command::new(env!("CARGO_BIN_EXE_tlala"))
        .args(["parse", "/dev/stdin"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("run tlala");
    child.stdin.take().expect("its stdin").write_all(b"---- MODULE Any ----\n====\n").expect("write the spec");
    let out = child.wait_with_output().expect("wait for tlala");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stdout).contains("module Any"), "{out:?}");
}

#[test]
fn parse_of_a_missing_file_is_its_own_exit_code() {
    let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args(["parse", "no-such-file.tla"]).output().expect("run tlala");
    assert_eq!(out.status.code(), Some(3));
}

/// The spec is named when it is the one that is missing, not the config that would be beside it.
#[test]
fn a_missing_spec_or_config_is_named_with_what_to_do() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("missing-files");
    std::fs::create_dir_all(dir.join("Folder.tla")).expect("make the test directory");
    std::fs::write(dir.join("Alone.tla"), "---- MODULE Alone ----\nVARIABLE x\n====\n").expect("write a file");
    for (args, says) in [
        (&["check", "Nope.tla"][..], "Nope.tla: there is no such file\n"),
        (&["trace", "Nope.tla", "run.jsonl"], "Nope.tla: there is no such file\n"),
        (&["check", "Alone.tla", "--config", "other.cfg"], "other.cfg: there is no such file\n"),
        (
            &["check", "Alone.tla"],
            "Alone.cfg: there is no such file. A config says what to check, with the spec's own names: `SPECIFICATION Spec`, or",
        ),
        (&["check", "Folder.tla"], "Folder.tla: this is a folder, not a spec\n"),
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args(args).current_dir(&dir).output().expect("run tlala");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.code() == Some(3) && err.starts_with(says), "{args:?}: {err}");
    }
}

/// Past the parser's 4,000 levels, nesting is a syntax error at the token that passes them, and
/// nothing is printed as parsed (#36).
#[test]
fn parse_of_too_deep_nesting_is_an_error_at_its_place() {
    let n = 100_000;
    let out = tlala_parse("Deep.tla", format!("---- MODULE Deep ----\nX == {}1{}\n====\n", "(".repeat(n), ")".repeat(n)));
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(out.stdout.is_empty(), "{out:?}");
    // The module is one level and the body another, so the 4,000th parenthesis, at column 4,005,
    // opens the 4,001st.
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("Deep.tla:2:4005: nesting more than 4000 levels deep"), "{err}");
}

/// A flat chain is a tree as deep as it is long: it parses, and the tree drops (#36).
#[test]
fn parse_of_a_million_terms_succeeds() {
    let out = tlala_parse("Long.tla", format!("---- MODULE Long ----\nX == 1{}\n====\n", " + 1".repeat(1_000_000)));
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stdout).contains("module Long, 0 constants, 0 variables, 1 definitions"));
}

/// Operators whose precedence ranges overlap need parentheses, as in SANY (#30): exit 1, at the
/// second operator, naming both.
#[test]
fn parse_of_a_precedence_conflict_names_both_operators() {
    let out = tlala_parse("Conflict.tla", "---- MODULE Conflict ----\nX == TRUE /\\ FALSE \\/ TRUE\n====\n");
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(out.stdout.is_empty(), "{out:?}");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("Conflict.tla:2:20: precedence conflict between `/\\` and `\\/`: add parentheses"), "{err}");
}

#[test]
fn parse_reads_number_forms_and_closure_postfixes() {
    let forms =
        [r"\b101", r"\o17", r"\hFF", "1.5", "1 .5", "1. 5", r"\b1.5", "1..5", "r.1a", "1.5e3", "S^+", "S^*", "S^#", r"S^+ \cup T^*"];
    for e in forms {
        let out = tlala_parse("Num.tla", format!("---- MODULE Num ----\nX == {e}\n====\n"));
        assert_eq!(out.status.code(), Some(0), "{e}: {}", String::from_utf8_lossy(&out.stderr));
    }
    for e in [".5", "1.", "1.5.6", "r.1", r"\b102"] {
        let out = tlala_parse("Num.tla", format!("---- MODULE Num ----\nX == {e}\n====\n"));
        assert_eq!(out.status.code(), Some(1), "{e}: {}", String::from_utf8_lossy(&out.stderr));
    }
}

/// `--table`: one line for each file, whatever becomes of it, and the highest exit code of all.
#[test]
fn parse_table_has_a_line_for_every_file() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("table");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("Good.tla"), "---- MODULE Good ----\nx == 1\n====\n").expect("write the spec");
    std::fs::write(dir.join("Bad.tla"), "---- MODULE Bad ----\nx == \n====\n").expect("write the spec");
    let out = Command::new(env!("CARGO_BIN_EXE_tlala"))
        .current_dir(&dir)
        .args(["parse", "--table", "Good.tla", "Bad.tla", "None.tla"])
        .output()
        .expect("run tlala");
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    assert_eq!(out.status.code(), Some(3), "{out:?}");
    let said = String::from_utf8_lossy(&out.stdout);
    let rows: Vec<Vec<&str>> = said.lines().map(|l| l.split('\t').collect()).collect();
    let short: Vec<_> = rows.iter().map(|r| (r[0], r[1], r.len())).collect();
    assert_eq!(short, [("Good.tla", "0", 3), ("Bad.tla", "1", 3), ("None.tla", "3", 3)], "{said}");
}

/// Commits `files` to a new repository `name` in `dir`, and returns its line of a pins file.
#[cfg(unix)]
fn pinned_repo(dir: &std::path::Path, name: &str, files: &[(&str, &str)]) -> String {
    let repo = dir.join(name);
    std::fs::create_dir_all(&repo).expect("make the repository");
    for (file, src) in files {
        std::fs::write(repo.join(file), src).expect("write a file");
    }
    let git = |args: &[&str]| {
        let out = Command::new("git")
            .args(["-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgsign=false"])
            .args(args)
            .current_dir(&repo)
            .output()
            .expect("run git");
        assert!(out.status.success(), "git {args:?}: {out:?}");
        String::from_utf8(out.stdout).expect("git prints UTF-8").trim().to_owned()
    };
    git(&["init", "-q"]);
    git(&["add", "."]);
    git(&["commit", "-q", "-m", "specs"]);
    format!("repo\t{name}\tfile://{}\t{}\n", repo.display(), git(&["rev-parse", "HEAD"]))
}

/// `compare/parse.sh` records every file's exit code and says what is wrong. It fails on a syntax
/// error, and on a repository it can't fetch or that has no spec, where it writes no table (#18).
#[cfg(unix)]
#[test]
fn compare_parse_records_each_file_and_its_exit_code() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("compare-parse");
    if dir.exists() {
        std::fs::remove_dir_all(&dir).expect("clear the test directory");
    }
    let ok = ("Ok.tla", "---- MODULE Ok ----\n====\n");
    let too = ("Too.tla", "---- MODULE Too ----\nX == \\AA y : y\n====\n");
    let good = pinned_repo(&dir, "good", &[ok, too, ("Ok.cfg", "INIT Init\n")]);
    let bad = pinned_repo(&dir, "bad", &[("Bad.tla", "---- MODULE Bad ----\nX ==\n====\n")]);
    let none = pinned_repo(&dir, "none", &[("README.md", "no specs\n")]);
    let gone = format!("repo\tgone\tfile://{}\t{}\n", dir.join("gone").display(), "0".repeat(40));

    // The exit code, the table if there is one, and what went to stderr.
    let run = |pins: &str| {
        std::fs::write(dir.join("pins.tsv"), pins).expect("write the pins");
        let out = Command::new("bash")
            .arg(concat!(env!("CARGO_MANIFEST_DIR"), "/compare/parse.sh"))
            .args([env!("CARGO_BIN_EXE_tlala"), "pins.tsv", "table.tsv"])
            .current_dir(&dir)
            .env("COMPARE_DIR", "work")
            .output()
            .expect("run compare/parse.sh");
        let table = std::fs::read_to_string(dir.join("table.tsv")).ok();
        if table.is_some() {
            std::fs::remove_file(dir.join("table.tsv")).expect("remove the table");
        }
        (out.status.code(), table, String::from_utf8_lossy(&out.stderr).into_owned())
    };

    let read = "file\texit\tsaid\ngood/Ok.tla\t0\t\ngood/Too.tla\t0\t\n";
    let (code, table, err) = run(&good);
    assert_eq!((code, table.as_deref()), (Some(0), Some(read)), "{err}");

    let (code, table, err) = run(&format!("{good}{bad}"));
    let table = table.expect("a table with the failure in it");
    assert_eq!(code, Some(1), "{err}");
    assert!(table.starts_with(read) && table.contains("\nbad/Bad.tla\t1\t3:1: expected an expression"), "{table}");

    for (pins, says) in [
        (format!("{good}{none}"), "none has no .tla file"),
        (format!("{good}{gone}"), "gone can't be fetched"),
        ("# nothing\n".to_owned(), "names no repository"),
    ] {
        let (code, table, err) = run(&pins);
        assert_eq!((code, table), (Some(1), None), "{err}");
        assert!(err.contains(says), "{err}");
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// `compare/run.sh setup` takes a jar out of the archive that `compare/pins.tsv` names, and holds the jar to its
/// SHA-256. No jar is pinned at the `v1.8.0` release, where upstream replaces it (#295). Scripts stand for what
/// `setup` needs and the test doesn't, and for `curl`: it gives the archive.
#[cfg(unix)]
#[test]
fn compare_setup_takes_a_pinned_jar_out_of_an_archive() {
    use std::os::unix::fs::PermissionsExt;

    const EMPTY: &str = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
    let pinned = include_str!("../compare/pins.tsv");
    assert!(pinned.lines().any(|line| line.starts_with("jar\ttlc-1.8.0\t")), "{pinned}");
    assert!(!pinned.contains("/releases/download/v1.8.0/"), "{pinned}");

    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("compare-setup");
    if dir.exists() {
        std::fs::remove_dir_all(&dir).expect("clear the test directory");
    }
    let write = |file: &str, text: &str| {
        let file = dir.join(file);
        std::fs::create_dir_all(file.parent().expect("a parent")).expect("make a directory");
        std::fs::write(&file, text).expect("write a file");
        std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o755)).expect("make it executable");
    };
    write("compare/run.sh", include_str!("../compare/run.sh"));
    for tool in ["java", "cargo", "cc"] {
        write(&format!("bin/{tool}"), "#!/bin/sh\n");
    }
    // The archive goes to the file after `-o`.
    write(
        "bin/curl",
        "#!/bin/sh\nwhile [ \"$1\" != -o ]; do shift; done\nexec python3 -I -c \
         'import sys, zipfile; zipfile.ZipFile(sys.argv[1], \"w\").writestr(\"in/a.jar\", b\"\")' \"$2\"\n",
    );
    let path = format!("{}:{}", dir.join("bin").display(), std::env::var("PATH").expect("a PATH"));

    for (file, sha, code, says) in [
        ("in/a.jar", EMPTY, 0, format!("jar a {EMPTY}")),
        ("in/b.jar", EMPTY, 1, "compare: a: no in/b.jar in https://none".to_owned()),
        ("in/a.jar", "0", 1, format!("compare: a: sha256 {EMPTY}, pinned 0")),
    ] {
        write("compare/pins.tsv", &format!("jar\ta\thttps://none\t{sha}\t{file}\n"));
        let out = Command::new("bash")
            .arg(dir.join("compare/run.sh"))
            .arg("setup")
            .env("COMPARE_DIR", dir.join("work"))
            .env("PATH", &path)
            .output()
            .expect("run compare/run.sh");
        let said = String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned();
        assert_eq!(out.status.code(), Some(code), "{said}");
        assert!(said.contains(&says), "{said}");
        assert_eq!(dir.join("work/tools/a.jar").exists(), code == 0, "{said}");
        std::fs::remove_dir_all(dir.join("work")).expect("clear what it fetched");
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// `scripts/sany-compare.sh` checks the cached jar's SHA-256 on every run, refuses a gap that is listed
/// twice or without its issue, and holds a probe's `Bad` name to SANY's verdict (#40). An empty file
/// stands for the jar and a script for `java`: this SANY accepts every file but `BadEnd.tla`.
#[cfg(unix)]
#[test]
fn sany_compare_checks_the_jar_the_gaps_and_the_probes_names() {
    use std::os::unix::fs::PermissionsExt;

    const EMPTY: &str = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("sany-compare");
    if dir.exists() {
        std::fs::remove_dir_all(&dir).expect("clear the test directory");
    }
    let write = |file: &str, text: &str| {
        let file = dir.join(file);
        std::fs::create_dir_all(file.parent().expect("a parent")).expect("make a directory");
        std::fs::write(&file, text).expect("write a file");
        std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o755)).expect("make it executable");
    };
    write("scripts/sany-compare.sh", include_str!("../scripts/sany-compare.sh"));
    write("scripts/precedence-cases.sh", "#!/bin/sh\n");
    write(
        "bin/java",
        "#!/bin/sh\ncase \"$*\" in\n  *Tree.java) cat ;;\n  *) while read -r f; do case $f in \
         */BadEnd.tla) printf '%s\\treject\\tno end\\n' \"$f\" ;; *) printf '%s\\taccept\\t\\n' \"$f\" ;; esac; done ;;\nesac\n",
    );
    write("sany/pins.tsv", &format!("jar\tjar\tfile:///none\t{EMPTY}\n"));
    write("sany/trees.tsv", "a\ta\n");
    write("tests/specs/Ok.tla", "---- MODULE Ok ----\n====\n");
    write("sany/corpus/BadEnd.tla", "---- MODULE BadEnd ----\n");
    let path = format!("{}:{}", dir.join("bin").display(), std::env::var("PATH").expect("a PATH"));

    // The exit code, and all the script said.
    let run = |jar: &str, gaps: &str| {
        write(&format!("work/cache/jar-{EMPTY}.jar"), jar);
        write("sany/known-gaps.tsv", gaps);
        let out = Command::new("bash")
            .arg(dir.join("scripts/sany-compare.sh"))
            .arg(env!("CARGO_BIN_EXE_tlala"))
            .env("SANY_DIR", dir.join("work"))
            .env("PATH", &path)
            .output()
            .expect("run scripts/sany-compare.sh");
        (out.status.code(), String::from_utf8_lossy(&[out.stdout, out.stderr].concat()).into_owned())
    };

    let (code, said) = run("", "# none\n");
    assert_eq!(code, Some(0), "{said}");
    assert!(said.contains("2 agree, 0 known gaps, 0 problems"), "{said}");

    let gap = "tests/specs/Ok.tla\t1\t#1\n";
    for (jar, gaps, says) in [
        ("changed", String::new(), "jar: SHA-256"),
        ("", format!("{gap}{gap}"), "known-gaps.tsv:2: tests/specs/Ok.tla is on line 1 too"),
        ("", format!("{gap}tests/specs/Ok.tla\t1\n"), "known-gaps.tsv:2: not a path, an exit code and an issue"),
    ] {
        let (code, said) = run(jar, &gaps);
        assert_eq!(code, Some(1), "{said}");
        assert!(said.contains(says) && !said.contains("agree"), "{said}");
    }

    write("sany/corpus/BadValid.tla", "---- MODULE BadValid ----\n====\n");
    let (code, said) = run("", "");
    assert_eq!(code, Some(1), "{said}");
    assert!(said.contains("misnamed probe: sany/corpus/BadValid.tla: SANY says accept"), "{said}");
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
}

/// Writes a list and a small spec with its configs to a folder of the test's own, and runs `check-all` on the list.
fn check_all(test: &str, list: &str, more: &[&str]) -> (Option<i32>, String, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("all-{test}"));
    std::fs::create_dir_all(&dir).expect("make the test directory");
    let spec = "---- MODULE Up ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0 /\\ PrintT(\"Error: Invariant Said is violated.\")\n\
        Next == x < 3 /\\ x' = x + 1\nLow == x < 2\nSmall == x < 9\nWrong == x = \"a\"\n\
        Quit == x = 1 => TLCSet(\"exit\", TRUE)\nNowhere == x = 0 /\\ x = 1\n====\n";
    let write = |name: &str, holds: &str| std::fs::write(dir.join(name), holds).expect("write a file");
    write("Up.tla", spec);
    write("pass.cfg", "INIT Init\nNEXT Next\nINVARIANT Small\nCHECK_DEADLOCK FALSE\n");
    write("low.cfg", "INIT Init\nNEXT Next\nINVARIANT Low\n");
    write("ends.cfg", "INIT Init\nNEXT Next\n");
    write("none.cfg", "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
    write("quit.cfg", "INIT Init\nNEXT Next\nINVARIANTS Quit Small\n");
    write("nowhere.cfg", "INIT Nowhere\nNEXT Next\nINVARIANT Small\n");
    write("fault.cfg", "INIT Init\nNEXT Next\nINVARIANT Wrong\n");
    write("list.tsv", list);
    // The files are found from the list's folder, not from this one.
    let out = Command::new(env!("CARGO_BIN_EXE_tlala"))
        .arg("check-all")
        .arg(dir.join("list.tsv"))
        .args(["--workers", "2"])
        .args(more)
        .output()
        .expect("run tlala");
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    let said = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
    (out.status.code(), said(&out.stdout), said(&out.stderr))
}

/// Violations that the list expects are no error, and only what isn't as expected is shown in full (#172).
#[test]
fn check_all_holds_each_config_to_its_result() {
    let list =
        "# spec\tconfig\tresult\nUp.tla\tpass.cfg\tpass\nUp.tla\tlow.cfg\tinvariant Low\tit is too low\n\nUp.tla\tends.cfg\tdeadlock\n";
    let (code, out, err) = check_all("good", list, &[]);
    assert_eq!(code, Some(0), "{out}{err}");
    assert_eq!(out.lines().filter(|l| l.starts_with("ok: ")).count(), 3, "{out}");
    assert!(out.contains("low.cfg: invariant Low, ") && out.contains("3 of 3 configs") && !out.contains("State 1"), "{out}");
    assert_eq!(err.lines().count(), 4, "{err}");
    assert!(["fault.cfg", "none.cfg", "nowhere.cfg", "quit.cfg"].iter().all(|c| err.contains(&format!("{c}: note: "))), "{err}");
}

/// A pass says how much was checked, and that the search was stopped: neither is an error, so nothing else would show it (#226).
#[test]
fn check_all_shows_a_pass_that_checked_nothing_or_was_stopped() {
    let list = "Up.tla\tpass.cfg\tpass\nUp.tla\tnone.cfg\tpass\nUp.tla\tquit.cfg\tpass\nUp.tla\tlow.cfg\tinvariant\n";
    let (code, out, err) = check_all("how-much", list, &[]);
    assert_eq!(code, Some(0), "{out}{err}");
    let line = |config: &str| out.lines().find(|l| l.starts_with("ok: ") && l.contains(config)).expect("a line for the config");
    assert!(line("pass.cfg").ends_with(" s. Checked 1 invariant."), "{out}");
    assert!(line("none.cfg").ends_with(" s. Checked no invariant and no property."), "{out}");
    let quit = line("quit.cfg");
    assert!(quit.contains(" s. Model checking stopped by TLCSet(\"exit\", TRUE). ") && quit.contains(" left on the queue. "), "{out}");
    assert!(quit.ends_with(" Checked 2 invariants."), "{out}");
    assert!(line("low.cfg").ends_with(" s"), "{out}");
}

/// The warning of a check that no state begins is on the line of its config.
#[test]
fn check_all_shows_the_warning_of_a_pass_without_a_first_state() {
    let (code, out, err) = check_all("nowhere", "Up.tla\tnowhere.cfg\tpass\n", &[]);
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(out.contains(" s. Checked 1 invariant. Warning: the specification allows no first state"), "{out}{err}");
}

#[test]
fn check_all_fails_for_any_other_result() {
    for (test, config, expected, code, found) in [
        ("passes", "pass.cfg", "invariant Small", 19, "pass"),
        ("fails", "low.cfg", "pass", 19, "invariant Low"),
        ("other", "low.cfg", "invariant Small", 19, "invariant Low"),
        ("kind", "ends.cfg", "invariant", 19, "deadlock"),
        ("fault", "fault.cfg", "invariant Wrong", 5, "no answer"),
        ("gone", "gone.cfg", "pass", 3, "no answer"),
    ] {
        let list = format!("Up.tla\t{config}\t{expected}\nUp.tla\tpass.cfg\tpass\n");
        let (exit, out, err) = check_all(test, &list, &[]);
        assert_eq!(exit, Some(code), "{test}: {out}{err}");
        assert!(out.contains(&format!("{config}: {found}")) && out.contains(&format!("list.tsv:1 expects {expected}.")), "{test}: {out}");
        // The next one is checked all the same.
        assert!(out.contains("\nok: ") && out.contains("1 of 2 configs"), "{test}: {out}");
        assert_eq!(out.contains("State 1"), !matches!(test, "passes" | "gone"), "{test}: {out}");
    }
}

#[test]
fn check_all_gives_its_options_to_each_check() {
    let (code, out, err) = check_all("options", "Up.tla\tends.cfg\tpass\n", &["--no-deadlock"]);
    assert_eq!(code, Some(0), "{out}{err}");
    let (code, out, err) = check_all("library", "Up.tla\tends.cfg\tdeadlock\n", &["--library", "no-such-folder"]);
    assert_eq!(code, Some(3), "{out}{err}");
}

/// A list that says nothing, or something that isn't a result, is no success, and nothing is checked.
#[test]
fn check_all_refuses_a_list_that_is_wrong() {
    for (test, list, code, says) in [
        ("empty", "# nothing\n", 16, "list.tsv: there is no config in it"),
        ("line", "Up.tla\tpass.cfg\tpass\nUp.tla pass.cfg pass\n", 1, "list.tsv:2: expected a spec, a config and a result"),
        ("result", "Up.tla\tpass.cfg\tfails\n", 1, "found `fails`"),
    ] {
        let (exit, out, err) = check_all(test, list, &[]);
        assert_eq!((exit, out.as_str()), (Some(code), ""), "{test}: {err}");
        assert!(err.contains(says), "{test}: {err}");
    }
    let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args(["check-all", "no-such-list.tsv"]).output().expect("run tlala");
    assert_eq!(out.status.code(), Some(3), "{out:?}");
}

/// A spec for who is new to all this, and what `check` says with `config`, if there is one, and `args`, from the spec's folder.
fn newcomer(test: &str, spec: &str, config: Option<&str>, args: &[&str]) -> (Option<i32>, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("newcomer-{test}"));
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("Up.tla"), spec).expect("write the spec");
    if let Some(config) = config {
        std::fs::write(dir.join("Up.cfg"), config).expect("write the config");
    }
    let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args(args).current_dir(&dir).output().expect("run tlala");
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    (out.status.code(), format!("{}{}", String::from_utf8_lossy(&out.stderr), String::from_utf8_lossy(&out.stdout)))
}

const UP: &str = "---- MODULE Up ----\nEXTENDS Naturals\nCONSTANTS Max, Step, Op(_)\nVARIABLE x\nInit == x = 0\n\
    Next == x < Max /\\ x' = x + Step\nSpec == Init /\\ [][Next]_x\nTypeOK == x \\in Nat\nId(a) == a\n====\n";
const GIVEN: &str = "CONSTANTS Max = 3 Step = 1 Op <- Id\n";

/// What an algorithm's translation would define is missing without it, and that is said too (#168), also where the lines
/// that a translation goes between are there.
#[test]
fn an_error_names_the_algorithm_that_is_not_translated() {
    let algorithm = "---- MODULE Up ----\n(* --algorithm up\nvariables x = 0;\nbegin A: x := 1;\nend algorithm; *)\n";
    for (test, rest, code, says) in [
        ("name", "Small == x < 2\n====\n", 1, "`x` isn't defined"),
        ("spec", "====\n", 5, "names `Spec`"),
        ("lines", "\\* BEGIN TRANSLATION\n\\* END TRANSLATION\n====\n", 5, "names `Spec`"),
    ] {
        let (exit, said) =
            newcomer(&format!("pluscal-{test}"), &format!("{algorithm}{rest}"), Some("SPECIFICATION Spec\n"), &["check", "Up.tla"]);
        let warning = said.lines().find(|l| l.contains("warning: ")).unwrap_or_default();
        assert!(exit == Some(code) && said.contains(says), "{test}: {exit:?} {said}");
        assert!(warning.starts_with("Up.tla:2: warning: the PlusCal algorithm isn't translated"), "{test}: {said}");
        assert!(warning.ends_with("`tlala translate Up.tla` first"), "{test}: {said}");
    }
}

#[test]
fn a_deadlock_says_how_to_allow_it() {
    let config = format!("SPECIFICATION Spec\n{GIVEN}");
    for args in [&["check", "Up.tla"][..], &["check", "Up.tla", "--simulate", "9"]] {
        let (exit, said) = newcomer("deadlock", UP, Some(&config), args);
        assert!(exit == Some(11) && said.contains("`CHECK_DEADLOCK FALSE`") && said.contains("`--no-deadlock`"), "{exit:?} {said}");
    }
    let (exit, said) = newcomer("deadlock", UP, Some(&config), &["check", "Up.tla", "--no-deadlock"]);
    assert!(exit == Some(0) && !said.contains("CHECK_DEADLOCK"), "{exit:?} {said}");
}

/// The line of `said` that starts so, without that.
fn line_of<'a>(said: &'a str, starts: &str) -> Option<&'a str> {
    said.lines().find_map(|l| l.strip_prefix(starts))
}

/// A wrong command line is still refused. The one that is named in its place is taken, and checks the spec.
#[test]
fn the_command_line_that_is_suggested_is_right() {
    let config = format!("SPECIFICATION Spec\nINVARIANT TypeOK\n{GIVEN}");
    for (args, code) in [
        ("Up.tla", 11),
        ("check Up.tla Up.cfg", 11),
        ("check -deadlock -config Up.cfg Up.tla", 0),
        ("check -config=Up.cfg Up.tla -workers 2", 11),
        ("check -workers auto -nowarning Up.tla", 11),
        ("check -nowarning -cleanup -gzip -terse -tool -view -debug -modelcheck -deadlock Up.tla", 0),
        ("check -fp 3 -fpbits 1 -fpmem 0.5 -lncheck final -generateSpecTE nomonolith Up.tla", 11),
        ("check -generateSpecTE Up.tla -difftrace -continue", 11),
        ("check -coverage 1 -deadlock Up.tla", 0),
        ("check -checkpoint 0 -metadir states Up.tla", 11),
        ("check -checkpoint 5 -metadir states Up.tla", 11),
        ("check -dump states.txt Up.tla", 11),
        ("check -dump dot,colorize states.dot Up.tla", 11),
        ("check -simulate num=5 -depth 9 -seed 3 -workers auto Up.tla", 11),
        ("check --simulate 5 -workers auto -deadlock Up.tla", 0),
        ("check -simulate num=5 -seed -4 Up.tla", 11),
        // TLC adds what these files end with.
        ("check -deadlock Up", 0),
        ("check -config Up -deadlock Up", 0),
    ] {
        let args: Vec<&str> = args.split(' ').collect();
        let (exit, said) = newcomer("right-wrong", UP, Some(&config), &args);
        assert!(exit == Some(2) && !said.contains("No error"), "{args:?}: {exit:?} {said}");
        let help = line_of(&said, "help: ").unwrap_or_else(|| panic!("{args:?}: {said}"));
        let found = help.split('`').nth(1).unwrap_or_else(|| panic!("{args:?}: {said}"));
        // One names the whole line, and one only what is missing in it.
        let line = match found.strip_prefix("tlala ") {
            Some(line) => line.to_owned(),
            None => format!("check Up.tla {found}"),
        };
        let line: Vec<&str> = line.split(' ').collect();
        let (exit, said) = newcomer("right", UP, Some(&config), &line);
        assert_eq!(exit, Some(code), "{args:?}: {line:?}: {said}");
    }
}

/// With `--workers auto` what is said depends on whether there is a simulation, which takes one thread if nothing is said.
#[test]
fn what_is_said_of_automatic_workers_is_so() {
    let config = format!("SPECIFICATION Spec\n{GIVEN}");
    let cores = std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
    let run = |args: &[&str]| newcomer("auto", UP, Some(&config), args).1;
    let said = run(&["check", "Up.tla", "--workers", "auto"]);
    assert!(said.contains("invalid value 'auto'") && said.contains("leave `--workers` out for one thread for each core"), "{said}");
    assert!(run(&["check", "Up.tla"]).contains(&format!(" with {cores} worker")), "{said}");
    let said = run(&["check", "Up.tla", "--simulate", "5", "--workers", "auto"]);
    assert!(said.contains(&format!("help: for one thread for each core here: `--workers {cores}`")) && !said.contains("leave"), "{said}");
    let said = run(&["check", "Up.tla", "--simulate", "5", "--workers", &cores.to_string()]);
    assert!(said.contains(&format!(" with {cores} worker")), "{said}");
}

/// What can't be said for sure gets no whole line, and what neither has is named too.
#[test]
fn a_command_line_that_is_not_sure_gets_no_suggestion() {
    for (args, says) in [
        ("check --nonsense -deadlock Up.tla", "unexpected argument '--nonsense'"),
        ("check -nonsense -deadlock Up.tla", "tlala has no option `-nonsense`"),
        (
            "check -postCondition M!Op Up.tla",
            "`-postCondition M!Op` is an option of TLC's: here there is a line `POSTCONDITION` of the config",
        ),
        ("check -seed 5 Up.tla", "`--seed SEED`, which goes with `--simulate`"),
        ("check -simulate Up.tla", "`--simulate N`, which takes how many behaviors"),
        ("check -checkpoint 5 Up.tla", "`--checkpoint MINUTES`, which goes with a folder for them"),
        ("check -recover states Up.tla", "what a check of tlala's wrote"),
        ("check -simulate num=5 -continue Up.tla", "cannot be used with"),
        ("check -config Up.tla", "`--config FILE`"),
        ("check -config Other -deadlock Up.tla", "here there is `--config FILE`"),
        ("check -deadlock Up.cfg", "here it is `--no-deadlock`"),
        ("check -deadlock Up.TLA", "here it is `--no-deadlock`"),
        ("check -deadlock Other", "here it is `--no-deadlock`"),
        ("check -maxSetSize 5 -deadlock Up.tla", "tlala has no option `-maxSetSize`"),
    ] {
        let args: Vec<&str> = args.split(' ').collect();
        let (exit, said) = newcomer("unsure", UP, None, &args);
        assert!(exit == Some(2) && said.contains(says) && !said.contains("help: "), "{args:?}: {exit:?} {said}");
        assert!(!said.contains("'Up.tla'"), "{args:?}: {said}");
    }
}

/// Each correction of a config that is suggested is made here, and gets past the error; where none is sure, none is said.
#[test]
fn what_is_suggested_for_a_config_is_right() {
    let spec = UP.replace("Id(a)", "MyMax == 1 + 2\nFew == x < 2\nId(a)");
    let run = |config: &str| newcomer("config", &spec, Some(config), &["check", "Up.tla", "--no-deadlock"]);
    let begin = "SPECIFICATION Spec\n";
    let rest = "CONSTANT Step = 1 Op <- Id\n";
    // What is wrong, what is said of it, and the same lines as that has them.
    for (wrong, says, right) in [
        ("CONSTANT Max := 3", "after a `=`, as in `Max = 3`", "CONSTANT Max = 3"),
        ("CONSTANT Max: 3", "after a `=`, as in `Max = 3`", "CONSTANT Max = 3"),
        ("CONSTANT: Max = 3", "only a space after `CONSTANT`: leave it out", "CONSTANT Max = 3"),
        ("CONSTANT Max = 3;", "nothing ends a line of a config: leave it out", "CONSTANT Max = 3"),
        ("CONSTANT Max = 1+2", "define it in the spec, as in `MyMax == ...`, and write `Max <- MyMax`", "CONSTANT Max <- MyMax"),
        ("CONSTANT Max = 1..2", "and write `Max <- MyMax`", "CONSTANT Max <- MyMax"),
        ("CONSTANTS Max = 3, Step = 1", "between two constants: leave it out", "CONSTANTS Max = 3 Step = 1"),
        ("# all\nCONSTANT Max = 3", "a comment starts with `\\*`", "\\* all\nCONSTANT Max = 3"),
        ("CONSTANT Max = 3\nINVARAINT TypeOK", "did you mean `INVARIANT`?", "CONSTANT Max = 3\nINVARIANT TypeOK"),
        ("invariant TypeOK\nCONSTANT Max = 3", "did you mean `INVARIANT`?", "INVARIANT TypeOK\nCONSTANT Max = 3"),
        ("CONSTANT Max = 3\nINVARIANT: TypeOK", "only a space after `INVARIANT`", "CONSTANT Max = 3\nINVARIANT TypeOK"),
        ("CONSTANT Max = 3\nCONSTRAINT x < 2", "`CONSTRAINT` takes the name of a definition", "CONSTANT Max = 3\nCONSTRAINT Few"),
    ] {
        let (exit, said) = run(&format!("{wrong}\n{begin}{rest}"));
        assert!(exit == Some(1) && said.contains(says), "{wrong}: {exit:?} {said}");
        let (exit, said) = run(&format!("{right}\n{begin}{rest}"));
        assert_eq!(exit, Some(0), "{right}: {said}");
    }
    // In a list of names a key that is misspelled is one of them, and known only from the spec.
    let (exit, said) = run(&format!("INVARIANT TypeOK\nCONSTRAIN Few\nCONSTANT Max = 3\n{begin}{rest}"));
    assert!(
        exit == Some(5) && said.ends_with("Up.cfg:2: this names `CONSTRAIN`, which the spec doesn't define: did you mean `CONSTRAINT`?\n"),
        "{said}"
    );
    let (exit, said) = run(&format!("INVARIANT TypeOK\nCONSTRAINT Few\nCONSTANT Max = 3\n{begin}{rest}"));
    assert_eq!(exit, Some(0), "{said}");
    let (_, said) = run(&format!("INVARIANT TypeOK\nCONSTRAIN\nCONSTANT Max = 3\n{begin}{rest}"));
    assert!(said.contains("Up.cfg:2: this names `CONSTRAIN`, which the spec doesn't define\n") && !said.contains("did you mean"), "{said}");
    let (exit, said) = run(&format!("INIT x = 0\nNEXT Next\nCONSTANT Max = 3\n{rest}"));
    assert!(exit == Some(1) && said.contains("`INIT` takes the name of a definition, and no expression"), "{said}");
    let (exit, said) = run(&format!("INIT Init\nNEXT Next\nCONSTANT Max = 3\n{rest}"));
    assert_eq!(exit, Some(0), "{said}");

    // A key that TLC has and tlala refuses is no misspelled one, nor is one that is near to two, or to one that is refused.
    for (wrong, ends) in [
        ("TYPE_CONSTRAINT Few", "that tlala reads\n"),
        ("TYPE TypeOK", "that tlala reads\n"),
        ("TYPES TypeOK", "that tlala reads\n"),
        ("SPECIFICATION Spec TypeOK", "that tlala reads\n"),
        ("CONSTRAINTZ Few", "that tlala reads\n"),
        ("CONSTANT Max = 1.5", "unexpected `.`\n"),
        ("CONSTANT Max = 3 // three", "unexpected `/`\n"),
        ("CONSTANT Max = 'a'", "unexpected `'`\n"),
    ] {
        let (exit, said) = run(&format!("{wrong}\n{rest}"));
        assert!(exit == Some(1) && said.ends_with(ends), "{wrong}: {exit:?} {said}");
    }
}

/// What only a spec can have as a value is said to go there, and a check has the value once it does (#322).
#[test]
fn a_tuple_or_a_record_in_a_config_goes_to_the_spec() {
    let begin = "SPECIFICATION Spec\nCONSTANT\n";
    for value in ["{<<\"a\", TRUE>>}", "<<1, 2>>", "[n |-> 1]", "{[n |-> 1]}", "[i \\in {1, 2} |-> i]", "[{1} -> {2}]", "(1)", "Id(1)"] {
        let spec = |more: &str| {
            let has_it = format!("Id(a) == a\nHasIt == S = {value}\n{more}");
            UP.replace("Max, Step", "S, Max, Step").replace("Id(a) == a\n", &has_it)
        };
        let run = |more: &str, line: &str| {
            let config = format!("{begin}{line}\n{GIVEN}INVARIANT HasIt\n");
            newcomer("value", &spec(more), Some(&config), &["check", "Up.tla", "--no-deadlock"])
        };
        let (exit, said) = run("", &format!("S = {value}"));
        let advice = "define it in the spec, as in `MyS == ...`, and write `S <- MyS`\n";
        assert!(exit == Some(1) && said.contains("Up.cfg:3: ") && said.ends_with(advice), "{value}: {exit:?} {said}");
        let (exit, said) = run(&format!("MyS == {value}\n"), "S <- MyS");
        assert_eq!(exit, Some(0), "{value}: {said}");
    }
}

/// The advice to translate is given only where it works: not for a spec that is written by hand beside an algorithm (#291).
#[test]
fn an_algorithm_beside_a_spec_by_hand_is_not_to_be_translated() {
    let algorithm = "---- MODULE Up ----\nEXTENDS Naturals\n(* --algorithm up\nvariables x = 0;\nbegin A: x := 1;\nend algorithm; *)\n";
    let by_hand = format!("{algorithm}VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nSpec == Init /\\ [][Next]_x\n====\n");
    let (exit, said) = newcomer("by-hand", &by_hand, Some("SPECIFICATION Spec\n"), &["check", "Up.tla"]);
    assert!(exit == Some(0) && said.contains("Up.tla:3: warning: the PlusCal algorithm isn't translated"), "{said}");
    assert!(said.contains("only what is written outside it is checked") && !said.contains("tlala translate"), "{said}");

    // A name of its own may be bound after the translation, in which it is declared, and then it wouldn't be read.
    for (after, advised) in
        [("F(x) == x", false), ("F == \\E x \\in {1} : TRUE", false), ("F == LET x == 1 IN x", false), ("F(y) == y", true)]
    {
        let spec = format!("{algorithm}{after}\n====\n");
        let (_, said) = newcomer("bound", &spec, Some("SPECIFICATION Spec\n"), &["check", "Up.tla"]);
        assert_eq!(said.contains("`tlala translate Up.tla` first"), advised, "{after}: {said}");
        let (_, said) = newcomer("bound", &spec, None, &["translate", "Up.tla"]);
        assert!(said.contains("translated"), "{after}: {said}");
    }
    let spec = algorithm.replace("(* --alg", "F(x) == x\n(* --alg") + "====\n";
    let (_, said) = newcomer("bound", &spec, Some("SPECIFICATION Spec\n"), &["check", "Up.tla"]);
    assert!(said.contains("`tlala translate Up.tla` first"), "{said}");

    // Nor may it have the name of a parameter of a `LAMBDA`, a constant, a theorem, or of a module that it extends (#302).
    let base = "---- MODULE Base ----\nInit == TRUE\n====\n";
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("newcomer-names");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("Base.tla"), base).expect("write the module");
    std::fs::write(dir.join("Up.cfg"), "SPECIFICATION Spec\n").expect("write the config");
    for (extends, after, advised) in [
        ("Naturals", "Ap(f(_), a) == f(a)\nC == Ap(LAMBDA x : x, 1)", false),
        ("Naturals", "Ap(f(_), a) == f(a)\nC == Ap(LAMBDA y : y, 1)", true),
        ("Naturals", "CONSTANT x", false),
        ("Naturals", "THEOREM Init == TRUE", false),
        ("Naturals", "THEOREM Other == TRUE", true),
        ("Naturals, Base", "", false),
    ] {
        let spec = format!("{}{after}\n====\n", algorithm.replace("Naturals", extends));
        std::fs::write(dir.join("Up.tla"), spec).expect("write the spec");
        let run = |command: &str| {
            let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args([command, "Up.tla"]).current_dir(&dir).output().expect("run tlala");
            String::from_utf8_lossy(&out.stderr).into_owned()
        };
        let said = run("check");
        assert!(said.contains("Up.tla:3: warning: the PlusCal algorithm isn't translated"), "{said}");
        assert_eq!(said.contains("`tlala translate Up.tla` first"), advised, "{extends} {after}: {said}");
        run("translate");
        assert_eq!(!run("check").contains("already defined or declared"), advised, "{extends} {after}");
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");

    // Where it is given, it is done here, and what was missing is there.
    for lines in ["", "\\* BEGIN TRANSLATION\n\\* END TRANSLATION\n"] {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("newcomer-translated");
        std::fs::create_dir_all(&dir).expect("make the test directory");
        std::fs::write(dir.join("Up.tla"), format!("{algorithm}{lines}Small == x < 2\n====\n")).expect("write the spec");
        std::fs::write(dir.join("Up.cfg"), "SPECIFICATION Spec\nINVARIANT Small\n").expect("write the config");
        let run = |command: &str| {
            let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args([command, "Up.tla"]).current_dir(&dir).output().expect("run tlala");
            (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
        };
        let (exit, said) = run("check");
        assert!(exit == Some(1) && said.contains("`tlala translate Up.tla` first"), "{said}");
        assert_eq!(run("translate").0, Some(0));
        assert_eq!(run("check"), (Some(0), String::new()));
        std::fs::remove_dir_all(&dir).expect("remove the test directory");
    }
}

/// No thread is no way to check, as in TLC (#290).
#[test]
fn zero_workers_are_a_wrong_command_line() {
    for args in [&["check", "Any.tla"][..], &["check", "Any.tla", "--simulate", "1"], &["check-all", "any.tsv"]] {
        let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args(args).args(["--workers", "0"]).output().expect("run tlala");
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{args:?}: {err}");
        assert!(err.contains("invalid value '0'") && err.contains("without `--workers` there is one for each core"), "{args:?}: {err}");
    }
}

/// What isn't ASCII, as from a document that it is pasted from, is an error as any other (#299).
#[test]
fn symbols_that_are_not_ascii_are_errors_and_no_panic() {
    for c in ['–', '”', '≤'] {
        for (config, line) in [
            (format!("SPECIFICATION Spec\n{GIVEN}{c}\n"), 3),
            (format!("SPECIFICATION Spec {c}\n{GIVEN}"), 1),
            (format!("SPECIFICATION Spec\nCONSTANT Max = 3 {c} three\n"), 2),
            (format!("SPECIFICATION Spec\nCONSTANT Max {c} 3\n"), 2),
            (format!("{c}SPECIFICATION Spec\n"), 1),
        ] {
            let (exit, said) = newcomer("symbol", UP, Some(&config), &["check", "Up.tla"]);
            assert_eq!((exit, said), (Some(1), format!("Up.cfg:{line}: unexpected `{c}`\n")), "{config}");
        }
        let (one, glued) = (c.to_string(), format!("{c}deadlock"));
        let (setting, file) = (format!("-config={c}"), format!("{c}.cfg"));
        for args in [
            vec!["check", &one, "Up.tla"],
            vec!["check", &glued, "Up.tla"],
            vec!["check", "-deadlock", &glued, "Up.tla"],
            vec!["check", "-deadlock", &one],
            vec!["check", "-config", &one, "Up.tla"],
            vec!["check", &setting, "Up.tla"],
            vec!["check", "Up.tla", &file],
            vec!["check", "-workers", &one, "Up.tla"],
            vec!["check", "-dump", &one, &one, "Up.tla"],
            vec!["check", "Up.tla", "--workers", &one],
            vec![&one],
        ] {
            let (exit, said) = newcomer("symbol", UP, None, &args);
            assert!(exit == Some(2) && said.contains("error: "), "{args:?}: {exit:?} {said}");
        }
    }
}

/// What a config names and the spec doesn't have, or the other way round, keeps its words and its exit code, and the line after
/// them says what to do. Done as it says, the error is gone.
#[test]
fn what_is_suggested_for_names_is_right() {
    let rest = "CONSTANTS Max = 3 Step = 1 Op <- Id\n";
    for (test, wrong, says, help, right) in [
        (
            "invariant",
            format!("SPECIFICATION Spec\nINVARIANT TypeOk\n{rest}"),
            "Up.cfg:2: this names `TypeOk`, which the spec doesn't define\n",
            "help: did you mean `TypeOK`? The check then uses `TypeOK`, not `TypeOk`.\n",
            format!("SPECIFICATION Spec\nINVARIANT TypeOK\n{rest}"),
        ),
        (
            "constants",
            "SPECIFICATION Spec\n".to_owned(),
            "no value\n",
            "help: give a value to `Max`, `Step`, `Op` in Up.cfg, such as `CONSTANT Max = 3`, or `CONSTANT Max = {a, b}` if it is a set\n",
            "SPECIFICATION Spec\nCONSTANT Max = 3\nStep = 1\nOp <- Id\n".to_owned(),
        ),
        (
            "operator",
            "SPECIFICATION Spec\nCONSTANTS Max = 3 Step = 1\n".to_owned(),
            "no value\n",
            "help: give a value to `Op` in Up.cfg, such as `CONSTANT Op <- MyOp`, where the spec defines `MyOp(a)`\n",
            format!("SPECIFICATION Spec\n{rest}"),
        ),
        (
            "misspelled-and-missing",
            "SPECIFICATION Spec\nCONSTANT Stpe = 1\n".to_owned(),
            "Up.tla:3:11: the config gives the constant `Max` no value\n",
            "help: did you mean `Step` where line 2 of Up.cfg has `Stpe`? It gives no value to `Max`, `Op` either.\n",
            format!("SPECIFICATION Spec\n{rest}"),
        ),
        (
            "misspelled-first",
            "SPECIFICATION Spec\nCONSTANT Maxx = 3\n".to_owned(),
            "no value\n",
            "help: did you mean `Max` where line 2 of Up.cfg has `Maxx`? It gives no value to `Step`, `Op` either.\n",
            format!("SPECIFICATION Spec\n{rest}"),
        ),
        (
            "misspelled",
            "SPECIFICATION Spec\nCONSTANTS Max = 3\nStpe = 1\nOp <- Id\n".to_owned(),
            "no value\n",
            "help: did you mean `Step` where line 3 of Up.cfg has `Stpe`?\n",
            "SPECIFICATION Spec\nCONSTANTS Max = 3\nStep = 1\nOp <- Id\n".to_owned(),
        ),
    ] {
        let (exit, said) = newcomer(&format!("names-{test}"), UP, Some(&wrong), &["check", "Up.tla", "--no-deadlock"]);
        assert!(exit == Some(5) && said.contains(says) && said.contains(help), "{test}: {exit:?} {said}");
        let (exit, said) = newcomer(&format!("names-{test}"), UP, Some(&right), &["check", "Up.tla", "--no-deadlock"]);
        assert!(exit == Some(0) && !said.contains("help: "), "{test}: {exit:?} {said}");
    }
    // What a translation would define isn't misspelled.
    let algorithm = "---- MODULE Up ----\n(* --algorithm up\nvariables x = 0;\nbegin A: x := 1;\nend algorithm; *)\nSpac == 1\n====\n";
    let (exit, said) = newcomer("names-pluscal", algorithm, Some("SPECIFICATION Spec\n"), &["check", "Up.tla"]);
    assert!(exit == Some(5) && !said.contains("help: "), "{exit:?} {said}");
}

/// #288: what is wrong in a config is said at its line there, and not at a line of the spec that has nothing to do with it.
#[test]
fn what_is_wrong_in_a_config_is_said_at_its_line() {
    let spec = UP.replace(
        "Id(a)",
        "NoStep == Init\nNoInit == [][Next]_x\nTwo == Spec /\\ [][Init]_x\nNo == 1 = 2\nOne == {1}\nLate == <>(x = 1)\nId(a)",
    );
    for (test, lines, says) in [
        ("specification", "SPECIFICATION Spce", "2: this names `Spce`, which the spec doesn't define"),
        ("init", "INIT Inti\nNEXT Next", "2: this names `Inti`, which the spec doesn't define"),
        ("next", "INIT Init\nNEXT Nxet", "3: this names `Nxet`, which the spec doesn't define"),
        ("temporal", "SPECIFICATION Spec\nINVARIANT Spec", "3: this names `Spec`, a temporal formula: that can only be a `PROPERTY`"),
        ("list", "SPECIFICATION Spec\nINVARIANTS\nTypeOK\nId", "5: this names `Id`, which takes arguments"),
        ("property", "SPECIFICATION Spec\nPROPERTY Later", "3: this names `Later`, which the spec doesn't define"),
        ("none", "INVARIANT TypeOK", "2: the config has no `SPECIFICATION`, and not both `INIT` and `NEXT`"),
        ("half", "INVARIANT TypeOK\nINIT Init", "2: the config has no `SPECIFICATION`, and not both `INIT` and `NEXT`"),
        ("both", "SPECIFICATION Spec\nNEXT Next", "3: the config has both `SPECIFICATION` and `INIT` or `NEXT`"),
        ("step", "SPECIFICATION NoStep", "2: `NoStep` has no `[][Next]_v`"),
        ("first", "SPECIFICATION NoInit", "2: the specification says nothing about the first state"),
        ("two", "SPECIFICATION Two", "2: the specification has two `[][Next]_v`"),
        ("constant", "INIT No\nNEXT Next", "2: the first state follows from an `INIT` that has no variable"),
        ("false", "SPECIFICATION Spec\nINVARIANT No", "3: `No` is FALSE whatever the state"),
        ("symmetry", "SPECIFICATION Spec\nSYMMETRY One", "3: `One` holds 1, which isn't a function"),
        ("view", "SPECIFICATION Spec\nVIEW One", "3: the `VIEW` `One` has no variable in it"),
        ("replaces", "SPECIFICATION Spec\nCONSTANT Foo <- Id", "3: this replaces `Foo`, which the spec's module doesn't have"),
        ("by", "SPECIFICATION Spec\nCONSTANT Nat <- Foo", "3: this has `Foo`, which the spec doesn't define, in place of `Nat`\n"),
        ("after", "POSTCONDITION No", "2: this has the `POSTCONDITION` `No`, and no behavior to check it after"),
    ] {
        let (exit, said) = newcomer(&format!("place-{test}"), &spec, Some(&format!("{GIVEN}{lines}\n")), &["check", "Up.tla"]);
        assert!(exit == Some(5) && said.starts_with(&format!("Up.cfg:{says}")), "{test}: {exit:?} {said}");
    }
}

/// For a file or a module that isn't there, the one that may have been meant is named, if there is one.
#[test]
fn what_is_suggested_for_files_is_right() {
    let good = format!("SPECIFICATION Spec\n{GIVEN}");
    let after = ["check", "Up.tla", "--config", "Up.cfg"];
    for (test, args, says, help) in [
        ("other", &["check", "Up.tla", "--config", "Upp.cfg"][..], "Upp.cfg: there is no such file\n", "did you mean `Up.cfg`?"),
        ("spec", &["check", "Upp.tla", "--config", "Up.cfg"], "Upp.tla: there is no such file\n", "did you mean `Up.tla`?"),
        ("ending", &["check", "Up"], "Up: there is no such file\n", "did you mean `Up.tla`?"),
        ("none", &["check", "Else.tla"], "Else.tla: there is no such file\n", ""),
    ] {
        let (exit, said) = newcomer(&format!("files-{test}"), UP, Some(&good), args);
        let wanted = if help.is_empty() { says.to_owned() } else { format!("{says}help: {help}\n") };
        assert_eq!((exit, said), (Some(3), wanted), "{test}");
    }
    assert_eq!(newcomer("files-right", UP, Some(&good), &after).0, Some(11));
    for (module, help) in [
        ("SequencesX", "help: did you mean `Sequences`?\n"),
        (
            "FiniteSetsExt",
            "help: get the CommunityModules with `git clone https://github.com/tlaplus/CommunityModules`, and add `--library CommunityModules/modules`\n",
        ),
        ("Nothing", "has no module `Nothing`\n"),
    ] {
        let (exit, said) = newcomer(module, &UP.replace("Naturals", module), Some(&good), &["check", "Up.tla"]);
        assert!(exit == Some(4) && said.contains(&format!("there is no `{module}.tla`")) && said.contains(help), "{exit:?} {said}");
        assert_eq!(said.contains("help: "), module != "Nothing", "{said}");
    }

    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("newcomer-configs");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("Up.tla"), UP).expect("write the spec");
    std::fs::write(dir.join("Up.small.cfg"), &good).expect("write the config");
    let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args(["check", "Up.tla"]).current_dir(&dir).output().expect("run tlala");
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.code() == Some(3) && said.ends_with("help: name one with `--config`: `Up.small.cfg`\n"), "{said}");
}

/// Where it can't be told which one is meant, or another would be checked in its place, none is suggested.
#[test]
fn a_name_that_is_not_sure_gets_no_suggestion() {
    let spec = UP.replace("Id(a)", "Safe1 == x < 9\nAllSafe == x < 9\nLock == x < 9\nRock == x < 9\nId(a)");
    for (test, lines) in [
        ("digit", "INVARIANT Safe2"),
        ("two", "INVARIANT Sock"),
        ("named", "INVARIANTS AllSafe AllSave"),
        ("symbols", "INVARIANT Ünsäfe≤"),
        ("arguments", "INVARIANT Idd"),
    ] {
        let config = format!("SPECIFICATION Spec\n{GIVEN}{lines}\n");
        let (exit, said) = newcomer(&format!("sure-{test}"), &spec, Some(&config), &["check", "Up.tla"]);
        assert!(matches!(exit, Some(1 | 5)) && !said.contains("did you mean"), "{test}: {exit:?} {said}");
    }
    // Two names in the config for one constant, and the config of another spec.
    let (_, said) =
        newcomer("sure-constants", UP, Some("SPECIFICATION Spec\nCONSTANTS Max = 3 Stepp = 1 Steep = 2\n"), &["check", "Up.tla"]);
    assert!(said.contains("give a value to `Step`, `Op`") && !said.contains("did you mean"), "{said}");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("newcomer-others");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    for (file, text) in
        [("Upper.tla", UP), ("Uppers.tla", UP), ("Upper.cfg", ""), ("Uppers.x.cfg", ""), ("Upper_two.tla", UP), ("Upper_two.cfg", "")]
    {
        std::fs::write(dir.join(file), text).expect("write a file");
    }
    let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args(["check", "Uppers.tla", "--config", "Uppe.cfg"]).current_dir(&dir).output();
    let said = String::from_utf8_lossy(&out.expect("run tlala").stderr).into_owned();
    std::fs::remove_file(dir.join("Upper.cfg")).expect("remove the config");
    let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args(["check", "Upper.tla"]).current_dir(&dir).output();
    let other = String::from_utf8_lossy(&out.expect("run tlala").stderr).into_owned();
    std::fs::remove_dir_all(&dir).expect("remove the test directory");
    assert!(said.ends_with("Uppe.cfg: there is no such file\n"), "{said}");
    assert!(other.contains("there is no such file") && !other.contains("help: "), "{other}");
}

/// Only a check that is misspelled by a slip gets a name, and one that is sure to be usable in its place: never another check, and
/// nothing that could make a run pass that fails without it.
#[test]
fn what_is_suggested_fits_the_key() {
    let spec = UP.replace(
        "Id(a)",
        "Forward == x' = x\nBounds == 3\nLiveness == <>(x = 3)\nBase == INSTANCE Naturals\nInvB == x < 9\nSafe == x < 9\nDeadlock == x < 9\n\
         Count == x + 1\nFixed == 1 < 2\nWaiting == x < 9\nSmall == x < 2\nFair == WF_x(Next)\nLOCAL INSTANCE FiniteSets\nId(a)",
    );
    let run = |config: &str| newcomer("fits", &spec, Some(&format!("{GIVEN}CHECK_DEADLOCK FALSE\n{config}\n")), &["check", "Up.tla"]);
    for (key, wrong, right) in [
        ("INVARIANT", "TyypeOK", "TypeOK"),
        ("INVARIANT", "typeok", "TypeOK"),
        ("PROPERTY", "Livness", "Liveness"),
        ("PROPERTY", "Livenes", "Liveness"),
    ] {
        let (exit, said) = run(&format!("SPECIFICATION Spec\n{key} {wrong}"));
        let help = format!("help: did you mean `{right}`? The check then uses `{right}`, not `{wrong}`.\n");
        assert!(exit == Some(5) && said.ends_with(&format!("names `{wrong}`, which the spec doesn't define\n{help}")), "{key}: {said}");
        let (exit, said) = run(&format!("SPECIFICATION Spec\n{key} {right}"));
        assert!(matches!(exit, Some(0 | 13)) && !said.contains("help: "), "{key}: {exit:?} {said}");
    }
    let spec = "SPECIFICATION Spec\n";
    let init = "INIT Init\nNEXT Next\n";
    for config in [
        // Another level, no TRUE or FALSE, an instance.
        format!("{spec}INVARIANT Forwadr"),
        format!("{spec}INVARIANT Boundss"),
        format!("{spec}INVARIANT Livenses"),
        format!("{spec}INVARIANT Bsae"),
        format!("{spec}INVARIANT Conut"),
        format!("{spec}INVARIANT Fixde"),
        format!("{spec}PROPERTY TyypeOK"),
        // Names that aren't this one misspelled.
        format!("{spec}INVARIANT InvA"),
        format!("{spec}INVARIANT Unsafe"),
        format!("{spec}INVARIANT NoDeadlock"),
        format!("{spec}INVARIANT Writing"),
        format!("{spec}INVARIANT Other"),
        // One that the config has already, and what it makes something else of.
        format!("{init}INVARIANT Inti"),
        format!("{spec}INVARIANTS TypeOK TyypeOK"),
        format!("{spec}INVARIANT TyypeOK\nCONSTANT TypeOK <- Count"),
        // These say what is looked at: another one could make a run pass that fails.
        format!("{spec}INVARIANT Small\nCONSTRAINT StateLimit"),
        format!("{spec}INVARIANT Small\nCONSTRAINT Inti"),
        format!("{spec}ACTION_CONSTRAINT Nxet"),
        "SPECIFICATION LiveSpec".to_owned(),
        "SPECIFICATION Fiar".to_owned(),
        "SPECIFICATION Spce".to_owned(),
        "INIT Smalll\nNEXT Next".to_owned(),
        "INIT Init\nNEXT Nxet".to_owned(),
        format!("{spec}SYMMETRY Boundss"),
        format!("{spec}VIEW Conut"),
    ] {
        let (exit, said) = run(&config);
        assert!(exit == Some(5) && said.ends_with("which the spec doesn't define\n"), "{config}: {exit:?} {said}");
    }
}

/// #305: for a name that the config has in place of another and the spec doesn't define, the definition that is sure to be meant, or
/// else those that can be there. With any of those in its place, the error is gone.
#[test]
fn what_is_suggested_in_place_of_a_name_is_right() {
    let base = "---- MODULE Base ----\nFromBase == 4\nLOCAL Hidden == 5\n====\n";
    let spec = UP.replace("EXTENDS Naturals", "EXTENDS Naturals, Base").replace(
        "Id(a)",
        "Small == 2\nAlso == Max + 1\nOver == LET y == Also IN y\nLater == x + 1\nNats == 0..3\nMore == Nat \\cup {1}\nTwice(a) == a + a\n\
         Both(a, b) == a\nAp(f(_)) == f(1)\na ++ b == a\nI == INSTANCE Base\nOf == I!FromBase\nId(a)",
    );
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("newcomer-in-place");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    std::fs::write(dir.join("Base.tla"), base).expect("write the module");
    std::fs::write(dir.join("Up.tla"), &spec).expect("write the spec");
    let run = |constants: &str| {
        let config = format!("SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nCONSTANTS\n{constants}\n");
        std::fs::write(dir.join("Up.cfg"), config).expect("write the config");
        let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args(["check", "Up.tla"]).current_dir(&dir).output().expect("run tlala");
        (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    for (name, wrong, rest, help, fit) in [
        ("Max", "Smalll", "Step = 1 Op <- Id", "did you mean `Small`? The check then has `Small` in place of `Max`.", &["Small"][..]),
        ("Op", "Twcie", "Max = 3 Step = 1", "did you mean `Twice`? The check then has `Twice` in place of `Op`.", &["Twice"]),
        (
            "Max",
            "Limit",
            "Step = 1 Op <- Id",
            "the spec defines `Small`, `Nats`, `More`, `FromBase`, which can be in place of `Max`",
            &["Small", "FromBase"],
        ),
        // It is there for another one already.
        (
            "Max",
            "Smalll",
            "Step <- Small Op <- Id",
            "the spec defines `Small`, `Nats`, `More`, `FromBase`, which can be in place of `Max`",
            &["Small", "FromBase"],
        ),
        // Near to one that takes another number of arguments, or reads what it would be in place of.
        ("Op", "Smalll", "Max = 3 Step = 1", "the spec defines `Twice`, `Id`, which can be in place of `Op`", &["Twice", "Id"]),
        (
            "Max",
            "ALSO",
            "Step = 1 Op <- Id",
            "the spec defines `Small`, `Nats`, `More`, `FromBase`, which can be in place of `Max`",
            &["Small", "FromBase"],
        ),
    ] {
        let (exit, said) = run(&format!("{rest}\n{name} <- {wrong}"));
        let says = format!("Up.cfg:5: this has `{wrong}`, which the spec doesn't define, in place of `{name}`\nhelp: {help}\n");
        assert_eq!((exit, said), (Some(5), says), "{name} <- {wrong}");
        for right in fit {
            let (exit, said) = run(&format!("{rest}\n{name} <- {right}"));
            assert!(exit == Some(0) && !said.contains("help: "), "{name} <- {right}: {exit:?} {said}");
        }
    }
    // A definition has others in its place too, but for those that are made of it.
    let (exit, said) = run("Max = 3 Step = 1 Op <- Id\nNat <- Finite");
    assert!(exit == Some(5) && said.contains("help: the spec defines `") && said.contains("`Nats`") && !said.contains("`More`"), "{said}");
    std::fs::remove_dir_all(&dir).expect("remove the test directory");

    // What reads it through an instance without a name, of a file's module or a nested one, isn't one of them, and a name is listed once.
    let helper = "---- MODULE Helper ----\nEXTENDS Naturals, Deeper\nBig == N + 1\nLOCAL Few == 1\n====\n";
    let deeper = "---- MODULE Deeper ----\nEXTENDS Naturals\nCONSTANT N\nBigger == N + 2\n====\n";
    let twice = "---- MODULE Twice ----\nLOCAL Few == 1\n====\n";
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("newcomer-in-place-instance");
    std::fs::create_dir_all(&dir).expect("make the test directory");
    for (module, text) in [("Helper", helper), ("Twice", twice), ("Deeper", deeper)] {
        std::fs::write(dir.join(module).with_extension("tla"), text).expect("write the module");
    }
    let nested = "---- MODULE Inner ----\nLess == Max + 3\n====\nINSTANCE Inner\n";
    let spec = UP.replace("EXTENDS Naturals", "EXTENDS Naturals, Twice").replace(
        "Id(a)",
        &format!("INSTANCE Helper WITH N <- Max\n{nested}Limit == Big\nLeast == Less\nMost == Bigger\nLast == Limit\nFew == 2\nId(a)"),
    );
    std::fs::write(dir.join("Up.tla"), &spec).expect("write the spec");
    let run = |constants: &str| {
        let config = format!("SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nCONSTANTS\n{constants}\n");
        std::fs::write(dir.join("Up.cfg"), config).expect("write the config");
        let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args(["check", "Up.tla"]).current_dir(&dir).output().expect("run tlala");
        (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    for wrong in ["Limitt", "Leasts", "Unlike"] {
        let (exit, said) = run(&format!("Step = 1 Op <- Id\nMax <- {wrong}"));
        let help = "help: the spec defines `Few`, which can be in place of `Max`\n";
        assert!(exit == Some(5) && said.ends_with(help), "{wrong}: {exit:?} {said}");
    }
    for (right, fits) in [("Few", true), ("Limit", false), ("Least", false), ("Last", false), ("Most", false)] {
        let (exit, said) = run(&format!("Step = 1 Op <- Id\nMax <- {right}"));
        assert_eq!(exit == Some(0), fits, "{right}: {exit:?} {said}");
    }
    std::fs::remove_dir_all(&dir).expect("remove the test directory");

    // Nothing that it takes.
    let (exit, said) =
        newcomer("in-place-none", UP, Some("SPECIFICATION Spec\nCONSTANTS Step = 1 Op <- Id\nMax <- Limit\n"), &["check", "Up.tla"]);
    assert_eq!((exit, said), (Some(5), "Up.cfg:3: this has `Limit`, which the spec doesn't define, in place of `Max`\n".to_owned()));
}

/// A constant that is a set has an example too, and what a config can't give, or what isn't misspelled, has none.
#[test]
fn what_is_suggested_for_constants_is_right() {
    let sets = "---- MODULE Up ----\nCONSTANT Proc\nVARIABLE x\nInit == x \\in Proc\nNext == \\A p \\in Proc : x' = x\n====\n";
    let behavior = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let (exit, said) = newcomer("constants-set", sets, Some(behavior), &["check", "Up.tla"]);
    let set = "CONSTANT Proc = {a, b}";
    assert!(exit == Some(5) && said.contains(&format!("such as `CONSTANT Proc = 3`, or `{set}` if it is a set\n")), "{said}");
    let (exit, said) = newcomer("constants-set", sets, Some(&format!("{behavior}{set}\n")), &["check", "Up.tla"]);
    assert_eq!(exit, Some(0), "{said}");

    let symbol = sets.replace("CONSTANT Proc", "CONSTANTS Proc, _++_").replace("x' = x", "x' = x ++ x");
    let (exit, said) = newcomer("constants-symbol", &symbol, Some(&format!("{behavior}{set}\n")), &["check", "Up.tla"]);
    assert!(exit == Some(5) && said.contains("no value\n") && !said.contains("help: "), "{exit:?} {said}");

    let naturals =
        sets.replace("CONSTANT Proc", "EXTENDS Naturals\nCONSTANT Mat").replace("Proc", "{1}").replace("====", "My == {1}\n====");
    let (exit, said) = newcomer("constants-nat", &naturals, Some(&format!("{behavior}CONSTANT Nat <- My\n")), &["check", "Up.tla"]);
    assert!(exit == Some(5) && said.contains("help: give a value to `Mat` in Up.cfg") && !said.contains("did you mean"), "{said}");
}

/// A file is named as it has to be given from the folder that the command was run in, and is there.
#[test]
fn what_is_suggested_has_its_folder() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("newcomer-folder");
    std::fs::create_dir_all(dir.join("specs")).expect("make the test directory");
    std::fs::write(dir.join("specs/Up.tla"), UP).expect("write the spec");
    let good = format!("SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n{GIVEN}");
    std::fs::write(dir.join("specs/Up.small.cfg"), good).expect("write the config");
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args(args).current_dir(&dir).output().expect("run tlala");
        (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    let (exit, said) = run(&["check", "specs/Up.tla"]);
    assert!(exit == Some(3) && said.ends_with("help: name one with `--config`: `specs/Up.small.cfg`\n"), "{said}");
    for config in ["specs/Up.small", "specs/Up.smalll.cfg"] {
        let (exit, said) = run(&["check", "specs/Up.tla", "--config", config]);
        assert!(exit == Some(3) && said.ends_with("help: did you mean `specs/Up.small.cfg`?\n"), "{config}: {said}");
    }
    let (exit, said) = run(&["check", "specs/Up.tla", "-config", "Up.small"]);
    let missing = "error: `-config Up.small` is an option of TLC's: here there is `--config FILE`, and there is no `Up.small.cfg`\n";
    assert!(exit == Some(2) && said.starts_with(missing), "{said}");
    assert_eq!(run(&["check", "specs/Up.tla", "--config", "specs/Up.small.cfg"]), (Some(0), String::new()));
    let (exit, said) = run(&["check", "specs/Upp.tla"]);
    assert!(exit == Some(3) && !said.contains("`Up.tla`"), "{said}");
    std::fs::remove_dir_all(&dir).expect("remove the test directory");

    // It needs a module that the CommunityModules don't have.
    let (exit, said) = newcomer("shiviz", &UP.replace("Naturals", "Naturals, ShiViz"), Some(GIVEN), &["check", "Up.tla"]);
    assert!(exit == Some(4) && !said.contains("help: "), "{said}");
}

/// `x != -1` parses, as the part `=` of `x`, and the error says what `x` is and what there is for `!=` (#300).
#[test]
fn an_unequal_sign_that_parses_is_named_in_the_error() {
    let hint = " (there is no operator `!=`: write `#` or `/=`)\n";
    for (next, says) in [
        ("x != -1", "`x` is a variable and no definition, so it has no parts"),
        ("x != (x)", "`x` is a variable and no definition, so it has no parts"),
        ("Max != -1", "`Max` is a constant and no definition, so it has no parts"),
        ("\\E k \\in {1} : k != (x)", "`k` isn't a definition, so it has no parts"),
        ("Init != (x)", "nothing in `Init` has the name `=`"),
    ] {
        let spec = UP.replace("Next == x < Max", &format!("Next == {next}"));
        let (exit, said) = newcomer("unequal", &spec, Some(&format!("SPECIFICATION Spec\n{GIVEN}")), &["check", "Up.tla"]);
        assert!(exit == Some(1) && said.ends_with(&format!("{says}{hint}")), "{next}: {exit:?} {said}");
    }
    for next in ["x!Op", "x!(1)"] {
        let spec = UP.replace("Next == x < Max", &format!("Next == {next}"));
        let (exit, said) = newcomer("unequal", &spec, Some(&format!("SPECIFICATION Spec\n{GIVEN}")), &["check", "Up.tla"]);
        assert!(exit == Some(1) && said.ends_with("`x` is a variable and no definition, so it has no parts\n"), "{next}: {exit:?} {said}");
    }
}
