//! Runs the built binary the way CI does.

use std::process::Command;

#[test]
fn prints_its_version() {
    let out = Command::new(env!("CARGO_BIN_EXE_tlala")).arg("--version").output().expect("run tlala");
    assert!(out.status.success());
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), concat!("tlala ", env!("CARGO_PKG_VERSION")));
}

fn tlala_parse(name: &str, src: &str) -> std::process::Output {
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
fn parse_says_when_tla_is_valid_but_not_read_yet() {
    let out = tlala_parse("Inst.tla", "---- MODULE Inst ----\nI == INSTANCE Other\nX == I!Y\n====\n");
    assert_eq!(out.status.code(), Some(4));
    assert!(String::from_utf8_lossy(&out.stderr).contains("doesn't read yet"));
}

#[test]
fn parse_of_a_missing_file_is_its_own_exit_code() {
    let out = Command::new(env!("CARGO_BIN_EXE_tlala")).args(["parse", "no-such-file.tla"]).output().expect("run tlala");
    assert_eq!(out.status.code(), Some(3));
}
