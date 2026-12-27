//! Checks TLA+ specifications, and checks that a Rust program's runs keep to them.

#[expect(dead_code, reason = "proofs are read but not checked")]
mod ast;
mod check;
mod compile;
mod config;
mod eval;
mod inputs;
mod json;
mod levels;
mod lexer;
mod live;
mod modules;
mod names;
mod parser;
#[cfg_attr(not(test), expect(dead_code, reason = "trace validation and tear models (#7, #8) show a spec's state with it"))]
mod print;
mod program;
mod prove;
mod recall;
mod states;
mod symmetry;
mod table;
mod value;

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, Subcommand};

/// Exit codes: 0 every file parsed; 1 a spec has a syntax error, nests too deep, isn't named as its
/// file or has bytes that aren't UTF-8 outside its comments; 2 the command line is wrong (clap's); 3 a file
/// can't be read; 4 a module isn't there, or two in a file have one
/// name.
const SYNTAX: u8 = 1;
const UNREADABLE: u8 = 3;
const UNSUPPORTED: u8 = 4;
/// For `check`: the spec or its config asks for something that has no value.
const EVALUATION: u8 = 5;
/// A wrong command line, as clap has it.
const USAGE: u8 = 2;
/// For `prove`: Lean isn't there or didn't do its work.
const TOOL: u8 = 6;
/// For `prove`: Lean takes the file, but it doesn't prove what it says.
const UNPROVED: u8 = 14;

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
        /// Print one line for each file: its path, the exit code it alone would give, and what is said of
        /// it, with tabs between them.
        #[arg(long)]
        table: bool,
    },
    /// Check a spec as a TLC config says: every state it can reach, or a shortest way to one that is wrong.
    Check {
        /// The `.tla` file.
        spec: PathBuf,
        /// The config; without one, the spec's name with `.cfg`.
        #[arg(long)]
        config: Option<PathBuf>,
        /// How many threads to use; without it, one for each core.
        #[arg(long)]
        workers: Option<usize>,
        /// Don't mind a state without a next one, as `CHECK_DEADLOCK FALSE` in a config.
        #[arg(long)]
        no_deadlock: bool,
        /// A folder with modules that aren't beside the spec, such as TLA+'s community modules. May be given again: the
        /// first that has a module is used.
        #[arg(long, value_name = "DIR")]
        library: Vec<PathBuf>,
    },
    /// Check Lean 4 proofs with the Lean that is installed: no error, no `sorry`, and no axiom but Lean's own.
    Prove {
        /// `.lean` files. One in a Lake project has what it imports built first.
        #[arg(required = true)]
        files: Vec<PathBuf>,
        /// An axiom that the proofs may use too, by its full name.
        #[arg(long, value_name = "NAME")]
        allow_axiom: Vec<String>,
    },
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    ExitCode::from(match cli.cmd {
        Cmd::Parse { files, table } => files.iter().map(|f| tell(f, table)).max().unwrap_or(0),
        Cmd::Check { spec, config, workers, no_deadlock, library } => {
            let config = config.unwrap_or_else(|| spec.with_extension("cfg"));
            check_one(&spec, &config, workers.unwrap_or_else(check::cores), no_deadlock, &library)
        }
        Cmd::Prove { files, allow_axiom } => prove_all(&files, &allow_axiom),
    })
}

/// Checks each file of proofs; the highest exit code is the answer.
fn prove_all(files: &[PathBuf], allowed: &[String]) -> u8 {
    if allowed.iter().any(|a| a == "sorryAx") {
        eprintln!("`sorryAx` is what an unfinished proof rests on: it can't be allowed");
        return USAGE;
    }
    let mut used = std::collections::BTreeSet::new();
    let code = files.iter().map(|f| prove_one(f, allowed, &mut used)).max().unwrap_or(0);
    let unused: Vec<&str> = allowed.iter().filter(|a| !used.contains(*a)).map(String::as_str).collect();
    if code == 0 && !unused.is_empty() {
        eprintln!("nothing rests on what --allow-axiom names: {}", unused.join(", "));
        return USAGE;
    }
    code
}

/// Checks one file of proofs and prints the answer; returns its exit code, and adds the axioms it rests on to `used`.
fn prove_one(file: &Path, allowed: &[String], used: &mut std::collections::BTreeSet<String>) -> u8 {
    let shown = file.display();
    match prove::prove(file, allowed) {
        Ok(p) => {
            let axioms: Vec<&str> = p.axioms.iter().map(String::as_str).collect();
            let axioms = if axioms.is_empty() { "no axiom".to_owned() } else { axioms.join(", ") };
            let s = if p.theorems == 1 { "" } else { "s" };
            let unchecked = match p.unchecked {
                0 => String::new(),
                1 => " (1 module of packages not checked again)".to_owned(),
                n => format!(" ({n} modules of packages not checked again)"),
            };
            println!("{shown}: {} theorem{s} proved, resting on {axioms}{unchecked}", p.theorems);
            used.extend(p.axioms);
            0
        }
        Err(prove::Failure::NotLean) => {
            eprintln!("{shown}: not a Lean file: its name doesn't end in `.lean`");
            USAGE
        }
        Err(prove::Failure::Unreadable(e)) => {
            eprintln!("{shown}: {e}");
            UNREADABLE
        }
        Err(prove::Failure::Tool(e)) => {
            eprintln!("{shown}: {}", e.trim_end());
            TOOL
        }
        Err(prove::Failure::Wrong(said)) => {
            eprintln!("{shown}: Lean finds an error:\n{}", said.trim_end());
            SYNTAX
        }
        Err(prove::Failure::Unproved(why)) => {
            for w in why {
                eprintln!("{shown}: {w}");
            }
            UNPROVED
        }
    }
}

/// Checks one spec and prints the answer as TLC does; returns its exit code.
fn check_one(spec: &Path, config: &Path, workers: usize, no_deadlock: bool, library: &[PathBuf]) -> u8 {
    let started = std::time::Instant::now();
    if let Some(dir) = library.iter().find(|d| !d.is_dir()) {
        eprintln!("{}: `--library` takes a folder", dir.display());
        return UNREADABLE;
    }
    let text = match std::fs::read_to_string(config) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("{}: {e}", config.display());
            return UNREADABLE;
        }
    };
    let config_file = config;
    let mut config = match config::parse(&text) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("{}:{}: {}", config.display(), e.line, e.msg);
            return SYNTAX;
        }
    };
    let deadlock = !no_deadlock && config.check_deadlock.unwrap_or(true);
    config.run = Some((workers, deadlock));
    let (sources, by_name) = match modules::load(spec, module_name(spec).as_deref(), library) {
        Ok(s) => s,
        Err(modules::LoadError::Unreadable(path, e)) => {
            eprintln!("{}: {e}", path.display());
            return UNREADABLE;
        }
        Err(modules::LoadError::Wrong(path, e)) => {
            eprintln!("{}:{}:{}: {}", path.display(), e.line, e.col, e.msg);
            return if e.unsupported { UNSUPPORTED } else { SYNTAX };
        }
        Err(modules::LoadError::Missing(name, path)) => {
            eprintln!("{}: there is no `{name}.tla` beside it or in a `--library`, and tlala has no module `{name}`", path.display());
            return UNSUPPORTED;
        }
    };
    let misnamed = |w: &names::Wrong| {
        let s = &sources[w.source];
        let (line, col) = s.tree.place(w.at);
        eprintln!("{}:{line}:{col}: {}", s.path.display(), w.msg);
        SYNTAX
    };
    if let Err(w) = names::check(&sources, &by_name) {
        return misnamed(&w);
    }
    let show = |e: &value::Fault| match e.at {
        Some((tree, at)) => {
            let s = &sources[tree as usize];
            let (line, col) = s.tree.place(at);
            format!("{}:{line}:{col}: {}", s.path.display(), e.msg)
        }
        None => format!("{}: {}", spec.display(), e.msg),
    };
    // Compiling goes as deep as the spec nests.
    let program = std::thread::scope(|s| {
        let run = || levels::check(&sources, &by_name).map(|()| compile::compile(&sources, &by_name, &config));
        match std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, run).map(std::thread::ScopedJoinHandle::join) {
            Ok(Ok(p)) => p,
            Ok(Err(panic)) => std::panic::resume_unwind(panic),
            Err(e) => panic!("start a thread to compile on: {e}"),
        }
    });
    let p = match program {
        Err(w) => return misnamed(&w),
        Ok(Ok(p)) => p,
        Ok(Err(e)) => {
            eprintln!("{}", show(&e));
            return EVALUATION;
        }
    };
    for (name, line) in &p.unused {
        eprintln!("{}:{line}: warning: the spec has no `{name}`", config_file.display());
    }
    if let Some((name, line)) = &config.symmetry
        && !p.temporal.is_empty()
    {
        eprintln!("{}:{line}: note: `{name}` isn't used, as there is a temporal property", config_file.display());
    }
    let report = check::check(&p, &check::Options { workers, deadlock });
    let code = if let Some(fault) = &report.fault {
        println!("Error: {}", show(fault));
        EVALUATION
    } else {
        answer(report.wrong.as_ref())
    };
    if code == 0 {
        println!("{}", checked(&p));
    }
    print_rest(&report);
    let workers = if p.sets_registers() { 1 } else { workers };
    println!("Finished in {:.2} s with {workers} workers.", started.elapsed().as_secs_f64());
    code
}

/// Prints what was found, and returns its exit code: TLC's.
fn answer(wrong: Option<&check::Wrong>) -> u8 {
    let (code, text) = match wrong {
        None => (0, "Model checking completed. No error has been found.".to_owned()),
        Some(check::Wrong::Assumption(i)) => (10, format!("Error: assumption {} is false.", i + 1)),
        Some(check::Wrong::Postcondition(name)) => (10, format!("Error: Postcondition {name} is false.")),
        Some(check::Wrong::Deadlock) => (11, "Error: Deadlock reached.".to_owned()),
        Some(check::Wrong::Invariant(name)) => (12, format!("Error: Invariant {name} is violated.")),
        Some(check::Wrong::First(name)) => (13, format!("Error: Property {name} is violated by the initial state.")),
        Some(check::Wrong::Temporal(name)) => (13, format!("Error: Temporal property {name} is violated.")),
        Some(check::Wrong::Step(name)) => (13, format!("Error: Action property {name} is violated.")),
    };
    println!("{text}");
    code
}

/// How many of the config's names were checked, by kind, so that a run that checked nothing can be told from one that
/// found nothing wrong. A property counts as each kind that a part of it is: `[]P` is an invariant.
fn checked(p: &program::Program) -> String {
    let count = |names: &mut dyn Iterator<Item = &String>| names.collect::<std::collections::HashSet<_>>().len();
    let kinds = [
        (count(&mut p.invariants.iter().map(|n| &n.0)), "invariant", "invariants"),
        (count(&mut p.steps.iter().map(|n| &n.0)), "action property", "action properties"),
        (count(&mut p.temporal.iter().map(|n| &n.0)), "temporal property", "temporal properties"),
        (count(&mut p.first.iter().map(|n| &n.0)), "property of the initial state", "properties of the initial state"),
        (count(&mut p.postconditions.iter().map(|n| &n.0)), "postcondition", "postconditions"),
    ];
    let said: Vec<_> = kinds.iter().filter(|k| k.0 > 0).map(|(n, one, many)| format!("{n} {}", if *n == 1 { one } else { many })).collect();
    if said.is_empty() { "Checked no invariant and no property.".to_owned() } else { format!("Checked {}.", said.join(", ")) }
}

/// Prints the behavior that shows what is wrong, and how much was looked at.
fn print_rest(report: &check::Report) {
    for (i, (action, state)) in report.trace.iter().enumerate() {
        println!("State {}: <{action}>", i + 1);
        for (name, value) in state {
            println!("/\\ {name} = {value}");
        }
        println!();
    }
    match report.lasso {
        Some(check::Lasso::Stays) => println!("State {}: Stuttering\n", report.trace.len() + 1),
        Some(check::Lasso::Back(at)) => println!("Back to state {}.\n", at + 1),
        None => {}
    }
    println!(
        "{} states generated, {} distinct states found.",
        check::grouped(report.generated),
        check::grouped(u64::from(report.distinct))
    );
    println!("The depth of the complete state graph search is {}.", report.depth);
}

/// What the module in `file` must be named, as SANY has it: the file's name as given, without its
/// `.tla`. A file with another ending, or standard input as `/dev/stdin`, may hold a module of any name:
/// SANY reads neither.
fn module_name(file: &Path) -> Option<String> {
    let name = file.file_name()?.to_string_lossy();
    let stem = name.len().checked_sub(".tla".len())?;
    name.get(stem..)?.eq_ignore_ascii_case(".tla").then(|| name[..stem].to_owned())
}

/// Parses one file and prints what [`parse_one`] says of it; returns its exit code.
fn tell(file: &Path, table: bool) -> u8 {
    let (code, said) = parse_one(file);
    if table {
        println!("{}\t{code}\t{}", file.display(), said.replace(['\t', '\n'], " "));
    } else if code == 0 {
        println!("{said}");
    } else {
        eprintln!("{said}");
    }
    code
}

/// What a file's module holds, or its first error, with the exit code.
fn parse_one(file: &Path) -> (u8, String) {
    let shown = file.display();
    let src = match std::fs::read(file) {
        Ok(s) => s,
        Err(e) => return (UNREADABLE, format!("{shown}: {e}")),
    };
    match parser::parse(src, module_name(file).as_deref()) {
        Ok(m) => {
            let (constants, variables, defs) = (m.constants().count(), m.variables().count(), m.defs().count());
            let name = m.text(m.module().name);
            (0, format!("{shown}: module {name}, {constants} constants, {variables} variables, {defs} definitions"))
        }
        Err(e) => (SYNTAX, format!("{shown}:{}:{}: {}", e.line, e.col, e.msg)),
    }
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
