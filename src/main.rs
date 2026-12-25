//! Checks TLA+ specifications, and checks that a Rust program's runs keep to them.

#[expect(dead_code, reason = "the evaluator (#3) reads the tree; parse only counts it")]
mod ast;
mod lexer;
mod parser;
#[cfg_attr(not(test), expect(dead_code, reason = "trace validation and tear models (#7, #8) show a spec's state with it"))]
mod print;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, Subcommand};

/// Exit codes: 0 every file parsed; 1 a spec has a syntax error, nests too deep, isn't named as its
/// file or has bytes that aren't UTF-8 outside its comments; 2 the command line is wrong (clap's); 3 a file
/// can't be read; 4 a spec uses TLA+ that tlala doesn't read yet, and has no error.
const SYNTAX: u8 = 1;
const UNREADABLE: u8 = 3;
const UNSUPPORTED: u8 = 4;

#[derive(Parser)]
#[command(name = "tlala", version, about)]
struct Cli {
    #[command(subcommand)]
    cmd: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Parse specs and say what each module holds, or where the first error is.
    Parse {
        /// `.tla` files.
        #[arg(required = true)]
        files: Vec<PathBuf>,
    },
}

fn main() -> ExitCode {
    let Cli { cmd: Cmd::Parse { files } } = Cli::parse();
    let mut worst = 0;
    for file in &files {
        worst = worst.max(parse_one(file));
    }
    ExitCode::from(worst)
}

/// What the module in `file` must be named, as SANY has it: the file's name as given, without its
/// `.tla`. A file with another ending, or standard input as `/dev/stdin`, may hold a module of any name:
/// SANY reads neither.
fn module_name(file: &Path) -> Option<String> {
    let name = file.file_name()?.to_string_lossy();
    let stem = name.len().checked_sub(".tla".len())?;
    name.get(stem..)?.eq_ignore_ascii_case(".tla").then(|| name[..stem].to_owned())
}

/// Parses one file and prints what it holds; returns its exit code.
fn parse_one(file: &Path) -> u8 {
    let shown = file.display();
    let src = match std::fs::read(file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{shown}: {e}");
            return UNREADABLE;
        }
    };
    let m = match parser::parse(&src, module_name(file).as_deref()) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("{shown}:{}:{}: {}", e.line, e.col, e.msg);
            return if e.unsupported { UNSUPPORTED } else { SYNTAX };
        }
    };
    let said = format!(
        "{shown}: module {}, {} constants, {} variables, {} definitions",
        m.text(m.module().name),
        m.constants().count(),
        m.variables().count(),
        m.defs().count()
    );
    println!("{said}");
    0
}

/// The specs tlala must read: copies of tinkworks' own (tests/specs/README.md).
#[cfg(test)]
pub(crate) const SPECS: &[&str] = &[
    include_str!("../tests/specs/JobLease.tla"),
    include_str!("../tests/specs/ModelSwap.tla"),
    include_str!("../tests/specs/Provenance.tla"),
    include_str!("../tests/specs/ReceiptProtocol.tla"),
];

#[cfg(test)]
mod tests {
    #[test]
    fn every_target_spec_parses() {
        for src in super::SPECS {
            if let Err(e) = super::parser::parse(src.as_bytes(), None) {
                let line = src.lines().nth(e.line - 1).unwrap_or("");
                panic!("{}:{}: {}\n{line}", e.line, e.col, e.msg);
            }
        }
    }
}
