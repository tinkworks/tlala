//! Checks TLA+ specifications, and checks that a Rust program's runs keep to them.

#[expect(dead_code, reason = "the evaluator (#3) reads the tree; parse only counts it")]
mod ast;
mod lexer;
mod parser;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, Subcommand};

/// Exit codes: 0 every file parsed; 1 a spec has a syntax error or nests too deep; 2 the command
/// line is wrong (clap's); 3 a file can't be read; 4 a spec uses TLA+ that tlala doesn't read yet.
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

/// Parses one file and prints what it holds; returns its exit code.
fn parse_one(file: &Path) -> u8 {
    let shown = file.display();
    let src = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{shown}: {e}");
            return UNREADABLE;
        }
    };
    let m = match parser::parse(&src) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("{shown}:{}:{}: {}", e.line, e.col, e.msg);
            return if e.unsupported { UNSUPPORTED } else { SYNTAX };
        }
    };
    let said = format!(
        "{shown}: module {}, {} constants, {} variables, {} definitions",
        m.name,
        m.constants().count(),
        m.variables().count(),
        m.defs().count()
    );
    // Done with the tree before saying it parsed.
    drop(m);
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
            if let Err(e) = super::parser::parse(src) {
                let line = src.lines().nth(e.line - 1).unwrap_or("");
                panic!("{}:{}: {}\n{line}", e.line, e.col, e.msg);
            }
        }
    }
}
