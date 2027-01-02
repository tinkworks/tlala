//! Checks TLA+ specifications, and checks that a Rust program's runs keep to them.

mod advice;
mod all;
#[expect(dead_code, reason = "proofs are read but not checked")]
mod ast;
mod cbor;
mod check;
mod checkpoint;
mod compile;
mod config;
mod coverage;
mod disk;
mod drawn;
mod dump;
mod eval;
mod files;
mod inputs;
mod json;
mod kinds;
mod levels;
mod lexer;
mod live;
mod modules;
mod names;
mod nested;
mod order;
mod parser;
mod pluscal;
mod print;
mod program;
mod progress;
mod prove;
mod recall;
mod simulate;
mod states;
mod symmetry;
mod table;
mod trace;
mod value;
mod vars;

use std::io::IsTerminal;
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
/// For `trace`: the run does what the spec doesn't allow.
const STRAYS: u8 = 15;
/// For `trace`: a run without a state in it. For `check-all`: a list without a config.
const EMPTY: u8 = 16;
/// For `translate`: a module without a `PlusCal` algorithm.
const NO_ALGORITHM: u8 = 17;
/// For `check --recover`: the checkpoint is of another check.
const OTHER_CHECK: u8 = 18;
/// For `check-all`: a check came to something else than the list says.
const UNEXPECTED: u8 = 19;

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
    /// Write the TLA+ of a module's `PlusCal` algorithm into it, between `\* BEGIN TRANSLATION` and `\* END TRANSLATION`.
    Translate {
        /// The `.tla` file, which is changed.
        spec: PathBuf,
    },
    /// Check a spec as a TLC config says: every state it can reach, or a shortest way to one that is wrong.
    Check {
        /// The `.tla` file.
        spec: PathBuf,
        /// The config; without one, the spec's name with `.cfg`.
        #[arg(long)]
        config: Option<PathBuf>,
        /// How many threads to use; without it, one for each core, or one with `--simulate`.
        #[arg(long, value_parser = threads)]
        workers: Option<usize>,
        /// Look at so many random behaviors for each worker, and not at every state: for a spec with too many. What is
        /// wrong may not be found.
        #[arg(long, value_name = "BEHAVIORS", value_parser = clap::value_parser!(u64).range(1..))]
        simulate: Option<u64>,
        /// The most states of a random behavior.
        #[arg(long, value_name = "STATES", default_value_t = 100, value_parser = clap::value_parser!(u32).range(1..), requires = "simulate")]
        depth: u32,
        /// What the random behaviors follow from: the same number gives the same ones. Without it, another each time.
        #[arg(long, allow_negative_numbers = true, requires = "simulate")]
        seed: Option<i64>,
        /// Don't mind a state without a next one, as `CHECK_DEADLOCK FALSE` in a config.
        #[arg(long)]
        no_deadlock: bool,
        /// A folder with modules that aren't beside the spec, such as TLA+'s community modules. May be given again: the
        /// first that has a module is used.
        #[arg(long, value_name = "DIR")]
        library: Vec<PathBuf>,
        /// Let the spec run programs with the community modules' `IOExec` and the like. Without it that is an error.
        #[arg(long)]
        allow_exec: bool,
        /// Don't say on a terminal every few seconds how far the check is.
        #[arg(long)]
        no_progress: bool,
        #[command(flatten)]
        reports: Reports,
        #[command(flatten)]
        storage: Storage,
    },
    /// Check every config of a list, and that each comes to the result that the list says, such as an invariant that is violated.
    CheckAll {
        /// The list: on each line a spec, a config and its result, with a tab between them. The files are found from the list's folder.
        list: PathBuf,
        /// How many threads to use, as for `check`.
        #[arg(long, value_parser = threads)]
        workers: Option<usize>,
        /// Don't mind a state without a next one, as for `check`, in all of them.
        #[arg(long)]
        no_deadlock: bool,
        /// A folder with modules that aren't beside the spec, as for `check`.
        #[arg(long, value_name = "DIR")]
        library: Vec<PathBuf>,
        /// Let the specs run programs, as for `check`.
        #[arg(long)]
        allow_exec: bool,
    },
    /// Check that runs of a program keep to a spec: the first state is one that `Init` allows, and each next one a step of `Next`.
    Trace {
        /// The `.tla` file.
        spec: PathBuf,
        /// The runs: files with a state on each line, as a JSON object with the spec's variables.
        #[arg(required = true)]
        runs: Vec<PathBuf>,
        /// The config; without one, the spec's name with `.cfg`.
        #[arg(long)]
        config: Option<PathBuf>,
        /// A folder with modules that aren't beside the spec, as for `check`.
        #[arg(long, value_name = "DIR")]
        library: Vec<PathBuf>,
    },
    /// Check Lean 4 proofs with the Lean that is installed: no error, no `sorry`, and no axiom but Lean's own.
    Prove {
        /// `.lean` files. One in a Lake project has what it imports built first. For one outside of any, `LEAN_PATH` names the
        /// directories that have what it imports, compiled (`lean -o Dep.olean Dep.lean`).
        #[arg(required = true)]
        files: Vec<PathBuf>,
        /// An axiom that the proofs may use too, by its full name.
        #[arg(long, value_name = "NAME")]
        allow_axiom: Vec<String>,
    },
}

/// What a check says besides its answer: TLC's options of the same names. All but `--difftrace` have it search on one thread, in
/// TLC's order, so that what they say is the same each time.
#[derive(clap::Args)]
struct Reports {
    /// Say how often each action was taken and how many new states it found, and name those that never were.
    #[arg(long)]
    coverage: bool,
    /// Go on after an invariant or an action property that doesn't hold, and show each state or step that breaks one.
    #[arg(long = "continue", conflicts_with = "simulate")]
    goes_on: bool,
    /// Of each state of a counterexample but the first, show only what has changed.
    #[arg(long)]
    difftrace: bool,
    /// Write each state that is found to a file, which is replaced.
    #[arg(long, value_name = "FILE", conflicts_with = "simulate")]
    dump: Option<PathBuf>,
    /// Write the graph of the states and the steps between them to a file, which is replaced, in the language of Graphviz.
    #[arg(long, value_name = "FILE", conflicts_with = "simulate")]
    dot: Option<PathBuf>,
}

/// Where the states of a check go besides memory. The names are those of TLC's options, but for `--memory`.
#[derive(clap::Args)]
struct Storage {
    /// About how many megabytes the states may take in memory: what is more goes to files in the `--metadir`. 0 keeps as few there
    /// as it can. The values that states are made of, and the steps between them if a temporal property needs them, stay in memory.
    #[arg(long, value_name = "MB", requires = "folder", conflicts_with = "simulate")]
    memory: Option<u64>,
    /// Write what the search has found to the `--metadir` every so many minutes, or with 0 after each level of the search, so that
    /// `--recover` can go on from there.
    #[arg(long, value_name = "MINUTES", requires = "folder", conflicts_with_all = Self::IN_ORDER)]
    checkpoint: Option<u64>,
    /// The folder for `--memory` and `--checkpoint`, for this check alone. Its files are removed when the check is done.
    #[arg(long, value_name = "DIR", group = "folder", conflicts_with = "simulate")]
    metadir: Option<PathBuf>,
    /// Go on from the last checkpoint in this folder, which was the `--metadir` of a check of the same spec and config that didn't
    /// come to its end.
    #[arg(long, value_name = "DIR", group = "folder", conflicts_with_all = Self::IN_ORDER)]
    recover: Option<PathBuf>,
}

impl Storage {
    /// The options that a checkpoint doesn't go with: what they say is of the whole search.
    const IN_ORDER: [&str; 5] = ["simulate", "coverage", "goes_on", "dump", "dot"];

    /// Opens the folder that is asked for, or says why not and gives the exit code.
    fn open(&self, loaded: &Loaded, deadlock: bool) -> Result<Option<check::Store>, u8> {
        let Some(path) = self.metadir.as_ref().or(self.recover.as_ref()) else { return Ok(None) };
        let shown = path.display();
        if self.recover.is_none() && self.memory.is_none() && self.checkpoint.is_none() {
            eprintln!("--metadir is only used with --memory or --checkpoint");
            return Err(USAGE);
        }
        let failed = |(path, e): disk::Failure| {
            eprintln!("{}: {e}", path.display());
            UNREADABLE
        };
        let saves = self.checkpoint.is_some() || self.recover.is_some();
        let reads_environment = loaded.sources.iter().any(|s| s.tree.source().contains("IOEnv"));
        if saves && let Some(why) = checkpoint::refused(&loaded.p, reads_environment) {
            eprintln!("{}: it can't be checked with checkpoints: {why}", loaded.spec.display());
            return Err(EVALUATION);
        }
        let folder = disk::Folder::open(path, self.recover.is_some()).map_err(|why| match why {
            disk::Refused::Failed(e) => failed(e),
            disk::Refused::InUse => {
                eprintln!("{shown}: another check is using it");
                USAGE
            }
            disk::Refused::Strays(file) => {
                eprintln!("{}: it isn't a check's, and would be written over: name another folder", file.display());
                USAGE
            }
            disk::Refused::Holds => {
                eprintln!(
                    "{shown}: it has the checkpoint of a check that didn't end: go on from it with --recover, or name another folder"
                );
                USAGE
            }
            disk::Refused::Without => {
                eprintln!("{shown}: there is no checkpoint in it");
                UNREADABLE
            }
        })?;
        let mut store = check::Store { folder, memory: self.memory.map(|mb| mb.saturating_mul(1 << 20)), checkpoints: None, saved: None };
        let folder = &store.folder.path;
        let mut log = None;
        let inputs = if saves { loaded.inputs(deadlock) } else { String::new() };
        if self.recover.is_some() {
            let (files, found, steps) = checkpoint::Log::recover(folder, &inputs, &loaded.p.values).map_err(|e| match e {
                checkpoint::Unfit::Failed(e) => failed(e),
                checkpoint::Unfit::Other(why) => {
                    eprintln!("{shown}: the checkpoint isn't of this check: {why}");
                    OTHER_CHECK
                }
            })?;
            let [_, states, holes] = found.sizes;
            println!("Going on from the checkpoint, with {} distinct states.", check::grouped((states - holes).into()));
            log = Some(files);
            store.saved = Some((found, steps));
        }
        if let Some(minutes) = self.checkpoint {
            let log = log.map_or_else(|| checkpoint::Log::new(folder), Ok).map_err(failed)?;
            store.checkpoints = Some(check::Checkpoints {
                every: std::time::Duration::from_secs(minutes.saturating_mul(60)),
                log,
                inputs,
                last: std::time::Instant::now(),
                #[cfg(test)]
                until: None,
            });
        }
        Ok(Some(store))
    }
}

impl Reports {
    /// Makes the files that are asked for, or says why not and gives the exit code. None may be a file that the check reads.
    fn files(&self, loaded: &Loaded, config: &Path) -> Result<dump::Dump, u8> {
        let mut read: Vec<PathBuf> = loaded.sources.iter().map(|s| s.path.clone()).chain([config.to_owned()]).collect();
        // One that isn't there yet is known by its folder.
        let whole = |path: &Path| {
            let folder = path.parent().filter(|f| !f.as_os_str().is_empty()).unwrap_or(Path::new("."));
            let named = || Some(std::fs::canonicalize(folder).ok()?.join(path.file_name()?));
            std::fs::canonicalize(path).ok().or_else(named).unwrap_or_else(|| path.to_owned())
        };
        // Nothing is written over before it is certain that both may be.
        for path in [&self.dump, &self.dot].into_iter().flatten() {
            let same = |other: &PathBuf| whole(other) == whole(path);
            if read.iter().any(same) {
                eprintln!("{}: not written over: the check reads it, or it is asked for twice", path.display());
                return Err(USAGE);
            }
            read.push(path.clone());
        }
        let make = |path: &Option<PathBuf>| -> Result<Option<(PathBuf, std::io::BufWriter<std::fs::File>)>, u8> {
            let Some(path) = path else { return Ok(None) };
            let file = std::fs::File::create(path).map_err(|e| {
                eprintln!("{}: {e}", path.display());
                UNREADABLE
            })?;
            Ok(Some((path.clone(), std::io::BufWriter::new(file))))
        };
        Ok(dump::Dump::new(make(&self.dump)?, make(&self.dot)?))
    }
}

fn main() -> ExitCode {
    let cli = Cli::try_parse().unwrap_or_else(|e| {
        let args: Vec<_> = std::env::args_os().collect();
        match advice::usage(&args, &e) {
            said if said.is_empty() => e.exit(),
            said => {
                eprint!("{said}");
                std::process::exit(e.exit_code())
            }
        }
    });
    ExitCode::from(match cli.cmd {
        Cmd::Parse { files, table } => files.iter().map(|f| tell(f, table)).max().unwrap_or(0),
        Cmd::Translate { spec } => translate_one(&spec),
        Cmd::Check { spec, config, workers, simulate, depth, seed, no_deadlock, library, allow_exec, no_progress, reports, storage } => {
            let config = config.unwrap_or_else(|| spec.with_extension("cfg"));
            if let Some(behaviors) = simulate {
                let seed = seed.unwrap_or_else(any_seed);
                let options = simulate::Options {
                    behaviors,
                    depth,
                    seed,
                    workers: workers.unwrap_or(1).max(1),
                    deadlock: !no_deadlock,
                    coverage: reports.coverage,
                };
                return ExitCode::from(simulate_one(&spec, &config, options, &library, allow_exec, reports.difftrace));
            }
            check_one(
                &spec,
                &config,
                workers.unwrap_or_else(check::cores),
                no_deadlock,
                &library,
                allow_exec,
                (&reports, &storage, !no_progress),
            )
        }
        Cmd::CheckAll { list, workers, no_deadlock, library, allow_exec } => {
            let mut options: Vec<std::ffi::OsString> = Vec::new();
            options.extend(workers.map(|n| format!("--workers={n}").into()));
            options.extend(no_deadlock.then(|| "--no-deadlock".into()));
            options.extend(allow_exec.then(|| "--allow-exec".into()));
            for folder in library {
                let mut option = std::ffi::OsString::from("--library=");
                option.push(folder);
                options.push(option);
            }
            all::check_all(&list, &options)
        }
        Cmd::Trace { spec, runs, config, library } => {
            let config = config.unwrap_or_else(|| spec.with_extension("cfg"));
            trace_all(&spec, &config, &runs, &library)
        }
        Cmd::Prove { files, allow_axiom } => prove_all(&files, &allow_axiom),
    })
}

/// What `--workers` is given. TLC refuses 0 too.
fn threads(given: &str) -> Result<usize, String> {
    match given.parse() {
        Ok(0) => Err("at least one is needed; without `--workers` there is one for each core, or one with `--simulate`".to_owned()),
        Ok(n) => Ok(n),
        Err(e) => Err(e.to_string()),
    }
}

/// Writes a module's translation into it; returns the exit code.
fn translate_one(spec: &Path) -> u8 {
    let shown = spec.display();
    let unreadable = |e: std::io::Error| {
        eprintln!("{shown}: {e}");
        UNREADABLE
    };
    let bytes = match std::fs::read(spec) {
        Ok(b) => b,
        Err(e) => return unreadable(e),
    };
    let Ok(module) = String::from_utf8(bytes) else {
        eprintln!("{shown}: it can't be translated: it has bytes that aren't UTF-8");
        return SYNTAX;
    };
    let new = match pluscal::translate(&module) {
        Ok(new) => new,
        Err(pluscal::Fail::NoAlgorithm) => {
            eprintln!("{shown}: there is no `--algorithm` or `--fair algorithm` in it");
            return NO_ALGORITHM;
        }
        Err(pluscal::Fail::Wrong(line, col, msg)) => {
            eprintln!("{shown}:{line}:{col}: {msg}");
            return SYNTAX;
        }
        Err(pluscal::Fail::Unsupported(line, col, msg)) => {
            eprintln!("{shown}:{line}:{col}: {msg}");
            return UNSUPPORTED;
        }
    };
    if let Err(e) = parser::parse(new.as_str(), module_name(spec).as_deref()) {
        // A wrong expression of the algorithm is a wrong one of the translation, and the place is there.
        eprintln!("{shown}: not written: the translation doesn't parse, at line {} of it: {}", e.line, e.msg);
        return SYNTAX;
    }
    if new == module {
        println!("{shown}: the translation is already there");
        return 0;
    }
    if let Err(e) = rewrite(spec, new.as_bytes()) {
        return unreadable(e);
    }
    println!("{shown}: translated");
    0
}

/// Says what to do about an error that was just printed.
fn help(advice: Option<String>) {
    if let Some(advice) = advice {
        eprintln!("help: {advice}");
    }
}

/// Says so if a module has a `PlusCal` algorithm and not its translation, which is all of it that is checked.
fn translated(sources: &mut [modules::Source], by_name: &std::collections::HashMap<String, usize>) {
    // Those that are to be translated, as they are without it.
    let mut before = Vec::new();
    for at in 0..sources.len() {
        if sources[at].own {
            continue;
        }
        let shown = sources[at].path.display().to_string();
        let anew = format!("`tlala translate {shown}`");
        match pluscal::kept(&sources[at].tree) {
            pluscal::Kept::NoAlgorithm | pluscal::Kept::Translation | pluscal::Kept::Unknown(pluscal::Fail::NoAlgorithm) => {}
            pluscal::Kept::Nothing(line) => {
                let what = "warning: the PlusCal algorithm isn't translated, and is read as a comment";
                // Not where the spec has a name of the translation's, as one that is written by hand beside an algorithm that
                // explains it (#291).
                let has_room = pluscal::with_translation(&sources[at].tree).is_some_and(|new| {
                    let old = std::mem::replace(&mut sources[at].tree, new);
                    let fits = names::check(sources, by_name).is_ok();
                    if fits {
                        before.push((at, old));
                    } else {
                        sources[at].tree = old;
                    }
                    fits
                });
                if has_room {
                    eprintln!("{shown}:{line}: {what}, so what it declares and defines isn't there: {anew} first");
                } else {
                    eprintln!("{shown}:{line}: {what}: only what is written outside it is checked");
                }
            }
            pluscal::Kept::Other(line) => {
                eprintln!(
                    "{shown}:{line}: warning: this isn't the translation of the PlusCal algorithm, which may have changed since: {anew} writes it"
                );
            }
            pluscal::Kept::Unknown(pluscal::Fail::Wrong(line, col, msg) | pluscal::Fail::Unsupported(line, col, msg)) => {
                eprintln!(
                    "{shown}:{line}:{col}: warning: tlala can't translate the PlusCal algorithm to see if this is its translation: {msg}"
                );
            }
        }
    }
    for (at, tree) in before {
        sources[at].tree = tree;
    }
}

/// Gives a file new contents, whole or not at all, as it may be the only copy of what is in it. A link stays a link to
/// the file that is changed, which keeps its permissions; one that is read-only is left alone.
fn rewrite(file: &Path, contents: &[u8]) -> std::io::Result<()> {
    use std::io::Write;
    let file = std::fs::canonicalize(file)?;
    let permissions = std::fs::metadata(&file)?.permissions();
    if permissions.readonly() {
        return Err(std::io::Error::new(std::io::ErrorKind::PermissionDenied, "it is read-only"));
    }
    let mut name = file.clone().into_os_string();
    name.push(format!(".translating-{}", std::process::id()));
    let beside = PathBuf::from(name);
    // A new file: one that is there is someone else's.
    let mut new = std::fs::File::create_new(&beside)?;
    let done = new
        .write_all(contents)
        .and_then(|()| new.set_permissions(permissions))
        .and_then(|()| new.sync_all())
        .and_then(|()| std::fs::rename(&beside, &file));
    if done.is_err() {
        let _ = std::fs::remove_file(&beside);
    }
    done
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
    match prove::prove(file, allowed, &|doing| eprintln!("{shown}: {doing}")) {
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

/// A spec that is ready to check, with its config.
struct Loaded {
    spec: PathBuf,
    sources: Vec<modules::Source>,
    config: config::Config,
    /// The config as it was read.
    config_text: String,
    p: program::Program,
}

impl Loaded {
    /// Reads a spec and its config, which `set` may change, or prints what is wrong and gives the exit code.
    fn new(spec: &Path, config_file: &Path, library: &[PathBuf], set: impl FnOnce(&mut config::Config)) -> Result<Self, u8> {
        if let Some(dir) = library.iter().find(|d| !d.is_dir()) {
            eprintln!("{}: `--library` takes a folder", dir.display());
            return Err(UNREADABLE);
        }
        let missing = |e: &std::io::Error| e.kind() == std::io::ErrorKind::NotFound;
        // Before the config, whose name comes from the spec's: a misspelled spec has none either.
        let wrong = match std::fs::metadata(spec) {
            Ok(found) => found.is_dir().then(|| "this is a folder, not a spec".to_owned()),
            Err(e) if missing(&e) => Some("there is no such file".to_owned()),
            Err(e) => Some(e.to_string()),
        };
        if let Some(wrong) = wrong {
            eprintln!("{}: {wrong}", spec.display());
            help(if spec.exists() { None } else { advice::no_spec(spec) });
            return Err(UNREADABLE);
        }
        let text = std::fs::read_to_string(config_file).map_err(|e| {
            if !missing(&e) {
                eprintln!("{}: {e}", config_file.display());
            } else if config_file == spec.with_extension("cfg") {
                eprintln!(
                    "{}: there is no such file. A config says what to check, with the spec's own names: `SPECIFICATION Spec`, or \
                     `INIT Init` and `NEXT Next`, and for example `INVARIANT TypeOK`. `tlala check` takes one with another name as \
                     `--config FILE`",
                    config_file.display()
                );
            } else {
                eprintln!("{}: there is no such file", config_file.display());
            }
            help(if missing(&e) { advice::no_config(spec, config_file) } else { None });
            UNREADABLE
        })?;
        let mut config = config::parse(&text).map_err(|e| {
            eprintln!("{}:{}: {}", config_file.display(), e.line, e.msg);
            SYNTAX
        })?;
        set(&mut config);
        let (mut sources, by_name) = modules::load(spec, module_name(spec).as_deref(), library).map_err(|e| match e {
            modules::LoadError::Unreadable(path, e) => {
                eprintln!("{}: {e}", path.display());
                UNREADABLE
            }
            modules::LoadError::Wrong(path, e) => {
                eprintln!("{}", misread(&path, &e));
                if e.unsupported { UNSUPPORTED } else { SYNTAX }
            }
            modules::LoadError::Missing(name, path) => {
                eprintln!("{}: there is no `{name}.tla` beside it or in a `--library`, and tlala has no module `{name}`", path.display());
                help(advice::no_module(&name, &path, library));
                UNSUPPORTED
            }
        })?;
        translated(&mut sources, &by_name);
        let misnamed = |w: &names::Wrong| {
            let s = &sources[w.source];
            let (line, col) = s.tree.place(w.at);
            eprintln!("{}:{line}:{col}: {}", s.path.display(), w.msg);
            SYNTAX
        };
        names::check(&sources, &by_name).map_err(|w| misnamed(&w))?;
        // Compiling goes as deep as the spec nests.
        let program = std::thread::scope(|s| {
            let run = || levels::check(&sources, &by_name).map(|()| compile::compile(&sources, &by_name, &config));
            match std::thread::Builder::new().stack_size(1 << 30).spawn_scoped(s, run).map(std::thread::ScopedJoinHandle::join) {
                Ok(Ok(p)) => p,
                Ok(Err(panic)) => std::panic::resume_unwind(panic),
                Err(e) => panic!("start a thread to compile on: {e}"),
            }
        });
        let p = program.map_err(|w| misnamed(&w))?.map_err(|e| {
            let placed = match e.line {
                Some(line) => format!("{}:{line}: {}", config_file.display(), said(&sources, &e.msg)),
                None => placed(spec, &sources, &e),
            };
            let of = |line: usize| {
                e.line == Some(line) && e.msg.starts_with("this names `") && e.msg.ends_with(", which the spec doesn't define")
            };
            let meant = config.meant.iter().find(|m| of(m.0)).map_or("", |m| &m.1);
            eprintln!("{placed}{meant}");
            // What isn't there for want of a translation isn't misspelled.
            let untranslated = |s: &modules::Source| !s.own && matches!(pluscal::kept(&s.tree), pluscal::Kept::Nothing(_));
            if meant.is_empty() && !sources.iter().any(untranslated) {
                help(advice::unfit(&e, &config, config_file, &sources, &by_name));
            }
            EVALUATION
        })?;
        for (name, line) in &p.unused {
            eprintln!("{}:{line}: warning: the spec has no `{name}`", config_file.display());
        }
        Ok(Self { spec: spec.to_owned(), sources, config, config_text: text, p })
    }

    /// All that the states of a check follow from, for a checkpoint: a search goes on only if it is the same.
    fn inputs(&self, deadlock: bool) -> String {
        let mut all = format!("{} {} {deadlock}\n{}", env!("CARGO_PKG_NAME"), env!("CARGO_PKG_VERSION"), self.config_text);
        for s in &self.sources {
            all.push('\0');
            all.push_str(s.tree.source());
        }
        all
    }

    fn show(&self, e: &value::Fault) -> String {
        placed(&self.spec, &self.sources, e)
    }
}

/// What went wrong, with its place in the text.
fn placed(spec: &Path, sources: &[modules::Source], e: &value::Fault) -> String {
    match e.at {
        Some((tree, at)) => {
            let s = &sources[tree as usize];
            let (line, col) = s.tree.place(at);
            format!("{}:{line}:{col}: {}", s.path.display(), said(sources, &e.msg))
        }
        None => format!("{}: {}", spec.display(), said(sources, &e.msg)),
    }
}

/// An error's words, which may quote a value. Where the spec can read `IOEnv`, or run a program, which has the environment too,
/// that one's values are left out: they may hold secrets, and the error ends up in the log of a CI run. They are looked for in
/// the words themselves, so that it doesn't matter how the spec came by one, or whether it was compiled yet. What stands in a
/// value's place names its variable, so that a file whose name came from there can still be found.
fn said(sources: &[modules::Source], msg: &str) -> String {
    if !sources.iter().any(|s| ["IOEnv", "IOExec"].iter().any(|name| s.tree.source().contains(name))) {
        return msg.to_owned();
    }
    let vars = std::env::vars_os().map(|(n, v)| (n.to_string_lossy().into_owned(), v.to_string_lossy().into_owned()));
    hidden(vars.collect(), msg)
}

/// Words that errors are made of: a variable with one of these as its value hides only a string in quotes.
const OWN_WORDS: &str = "action argument arguments boolean bound compare condition constant define defined empty expected \
    expression fails field file first found function functions holds infinite instance integer integers invariant model \
    module name names needs number operator parameter part primed property record records sequence sets state states string \
    strings takes than that them this tuple twice value values variable variables where with without";

/// `msg` with `(hidden IOEnv.NAME)` wherever it has the value of one of `vars`.
fn hidden(mut vars: Vec<(String, String)>, msg: &str) -> String {
    // Of variables with one value the first by name is named. A shorter value than this is no secret, and is in any message.
    vars.retain(|(_, v)| v.len() >= 4);
    vars.sort();
    // The places to hide, with the variable of each.
    let mut found: Vec<(usize, usize, &str)> = Vec::new();
    for (name, value) in &vars {
        let own = OWN_WORDS.split_whitespace().any(|w| w == value);
        // As it is, as a string is shown, and as `ToString` of one is shown, once or more.
        let mut form = value.clone();
        for escaped in 0..4 {
            let quoted = |before: &str| before.trim_end_matches('\\').len() < before.len() || before.ends_with('"');
            let places = msg.match_indices(&form).filter(|&(at, _)| {
                let after = &msg[at + form.len()..];
                !own || (quoted(&msg[..at]) && (after.starts_with('"') || after.starts_with('\\')))
            });
            found.extend(places.map(|(at, _)| (at, at + form.len(), name.as_str())));
            let next = value::quoted(&form);
            let next = &next[1..next.len() - 1];
            if next == form && escaped > 0 {
                break;
            }
            next.clone_into(&mut form);
        }
    }
    // Places that overlap are hidden as one, named for the longest.
    found.sort_by_key(|&(start, end, name)| (start, std::cmp::Reverse(end), name));
    let mut out = String::new();
    let mut done = 0;
    let mut i = 0;
    while let Some(&(start, mut end, mut name)) = found.get(i) {
        let mut longest = end - start;
        i += 1;
        while let Some(&(s, e, other)) = found.get(i)
            && s < end
        {
            if e - s > longest {
                (longest, name) = (e - s, other);
            }
            end = end.max(e);
            i += 1;
        }
        out.push_str(&msg[done..start]);
        // A name can have another variable's value in it.
        if vars.iter().any(|(_, v)| name.contains(v.as_str())) {
            out.push_str("(hidden)");
        } else {
            out.push_str("(hidden IOEnv.");
            out.push_str(name);
            out.push(')');
        }
        done = end;
    }
    out.push_str(&msg[done..]);
    out
}

/// Checks one spec and prints the answer as TLC does; returns its exit code.
fn check_one(
    spec: &Path,
    config: &Path,
    workers: usize,
    no_deadlock: bool,
    library: &[PathBuf],
    allow_exec: bool,
    (reports, storage, may_tell): (&Reports, &Storage, bool),
) -> u8 {
    let started = std::time::Instant::now();
    let mut deadlock = true;
    let loaded = Loaded::new(spec, config, library, |c| {
        deadlock = !no_deadlock && c.check_deadlock.unwrap_or(true);
        c.run = Some((workers, deadlock));
        c.may_run = allow_exec;
        c.coverage = reports.coverage;
    });
    let loaded = match loaded {
        Ok(l) => l,
        Err(code) => return code,
    };
    let p = &loaded.p;
    if let Some((name, line)) = &loaded.config.symmetry
        && (!p.temporal.is_empty() || !p.hidden.is_empty())
    {
        let why = if p.temporal.is_empty() { "the specification has a `\\EE`" } else { "there is a temporal property" };
        eprintln!("{}:{line}: note: `{name}` isn't used, as {why}", config.display());
    }
    if p.no_behavior && (reports.coverage || reports.goes_on || reports.dump.is_some() || reports.dot.is_some()) {
        eprintln!("{}: it names no behavior, so there is no state or action to report on", config.display());
        return EVALUATION;
    }
    // As TLC has it, the assumptions alone are checked only for a spec without variables.
    if p.no_behavior && !p.vars.is_empty() {
        eprintln!(
            "{}: nothing to check: it names no behavior. Add `SPECIFICATION Spec`, or `INIT Init` and `NEXT Next`, with the spec's own names",
            config.display()
        );
        return EVALUATION;
    }
    if p.no_behavior && p.assumes.is_empty() {
        eprintln!("{}: nothing to check: it has no variable and no `ASSUME`", spec.display());
        return EVALUATION;
    }
    let store = match storage.open(&loaded, deadlock) {
        Ok(store) => store,
        Err(code) => return code,
    };
    let dump = match reports.files(&loaded, config) {
        Ok(dump) => dump,
        Err(code) => return code,
    };
    let options = check::Options {
        workers,
        deadlock,
        coverage: reports.coverage,
        goes_on: reports.goes_on,
        dump: dump.into(),
        numbers: states::NUMBERS,
        progress: (may_tell && std::io::stderr().is_terminal()).then(progress::Progress::default),
    };
    let report = progress::shown(options.progress.as_ref(), started, || {
        check::check(p, &options, store, &mut |wrong, trace| {
            answer(Some(wrong));
            print_trace(trace, None, reports.difftrace);
        })
    });
    if let Some((path, e)) = &report.unwritten {
        eprintln!("{}: {e}", path.display());
        return UNREADABLE;
    }
    let code = if let Some(fault) = &report.fault {
        println!("Error: {}", loaded.show(fault));
        EVALUATION
    } else if let (None, Some(left)) = (&report.wrong, report.left) {
        println!(
            "Model checking stopped by TLCSet(\"exit\", TRUE). {}: {} of the states found {} left on the queue.",
            if report.passed_over.is_empty() { "No error has been found up to there" } else { "It didn't come to the end" },
            check::grouped(left),
            if left == 1 { "was" } else { "were" }
        );
        0
    } else if report.wrong.is_none() && !report.passed_over.is_empty() {
        println!("Model checking completed.");
        0
    } else {
        answer(report.wrong.as_ref())
    };
    if code == 0 {
        // On one line, which `check-all` shows.
        let nowhere = if report.generated == 0 && !p.no_behavior {
            " Warning: the specification allows no first state, so that is in no state."
        } else {
            ""
        };
        println!("{}{nowhere}", checked(p));
    }
    print_rest(&report, reports.difftrace);
    print_actions(&loaded, &report, code == 0);
    // What stopped the check says how it ends, and else the first thing that was wrong.
    let code = match report.passed_over.first() {
        Some(first) => {
            println!("{}", passed_over(&report.passed_over));
            if code == 0 { said_of(first).0 } else { code }
        }
        None => code,
    };
    let workers = if options.is_in_order() || recall::is_in_order(p) { 1 } else { workers };
    println!("Finished in {:.2} s with {workers} workers.", started.elapsed().as_secs_f64());
    code
}

/// A seed that nobody asked for.
fn any_seed() -> i64 {
    use std::hash::{BuildHasher, Hasher};
    std::collections::hash_map::RandomState::new().build_hasher().finish().cast_signed()
}

/// Looks at random behaviors of one spec and prints the answer; returns its exit code.
fn simulate_one(
    spec: &Path,
    config: &Path,
    mut options: simulate::Options,
    library: &[PathBuf],
    allow_exec: bool,
    only_changes: bool,
) -> u8 {
    let started = std::time::Instant::now();
    let mut unasked = Vec::new();
    let loaded = Loaded::new(spec, config, library, |c| {
        options.deadlock = options.deadlock && c.check_deadlock.unwrap_or(true);
        (c.run, c.simulates) = (Some((options.workers, options.deadlock)), true);
        c.may_run = allow_exec;
        c.coverage = options.coverage;
        // These say which states are the same, and no state is left out here for being like another.
        (c.symmetry, c.view) = (None, None);
        unasked = std::mem::take(&mut c.postconditions);
    });
    let loaded = match loaded {
        Ok(l) => l,
        Err(code) => return code,
    };
    for (name, line) in unasked {
        eprintln!("{}:{line}: note: `{name}` isn't checked, as it is asked once all states are found", config.display());
    }
    let report = simulate::simulate(&loaded.p, &options);
    let code = if let Some(fault) = &report.fault {
        println!("Error: {}", loaded.show(fault));
        EVALUATION
    } else if report.wrong.is_some() {
        answer(report.wrong.as_ref())
    } else {
        let stopped = if report.stopped { "stopped by TLCSet(\"exit\", TRUE)" } else { "completed" };
        println!("Simulation {stopped}. No error has been found in the behaviors that were looked at; others may have one.");
        println!("{}", checked(&loaded.p));
        0
    };
    print_trace(&report.trace, report.lasso, only_changes);
    if report.wrong == Some(check::Wrong::Deadlock) {
        println!("{}", advice::DEADLOCK);
    }
    if let Some(coverage) = &report.coverage {
        print_coverage(&loaded, coverage, false, report.wrong.is_none() && report.fault.is_none() && !report.stopped);
    }
    let s = |n: u64| if n == 1 { "" } else { "s" };
    println!(
        "{} state{} generated, {} random behavior{} of at most {} state{} looked at to the end.",
        check::grouped(report.generated),
        s(report.generated),
        check::grouped(report.behaviors),
        s(report.behaviors),
        check::grouped(options.depth.into()),
        s(options.depth.into())
    );
    println!(
        "The same again: --simulate {} --depth {} --seed {} --workers {}",
        options.behaviors, options.depth, options.seed, options.workers
    );
    println!("Finished in {:.2} s with {} worker{}.", started.elapsed().as_secs_f64(), options.workers, s(options.workers as u64));
    code
}

/// Checks runs against a spec; the highest exit code is the answer.
fn trace_all(spec: &Path, config: &Path, runs: &[PathBuf], library: &[PathBuf]) -> u8 {
    let loaded = Loaded::new(spec, config, library, |c| {
        c.run = Some((1, false));
        // These are about a search: how far it goes, and what it says at its end.
        (c.symmetry, c.view, c.alias) = (None, None, None);
        c.constraints.clear();
        c.action_constraints.clear();
        c.postconditions.clear();
    });
    let mut loaded = match loaded {
        Ok(l) => l,
        Err(code) => return code,
    };
    if let Some(why) = trace::refused(&loaded.p) {
        eprintln!("{}: {why}", spec.display());
        return EVALUATION;
    }
    match check::assumptions(&loaded.p) {
        Ok(None) => {}
        Ok(Some(wrong)) => return answer(Some(&wrong)),
        Err(fault) => {
            println!("Error: {}", loaded.show(&fault));
            return EVALUATION;
        }
    }
    let ends: std::collections::BTreeSet<String> = loaded.p.temporal.drain(..).map(|t| t.0).collect();
    for name in ends {
        eprintln!("{}: note: what `{name}` says of behaviors that go on for ever isn't checked, as a run ends", config.display());
    }
    runs.iter().map(|run| trace_one(&loaded, run)).max().unwrap_or(0)
}

/// Checks one run and prints the answer; returns its exit code.
fn trace_one(loaded: &Loaded, run: &Path) -> u8 {
    let shown = run.display();
    let done = match std::fs::File::open(run) {
        Ok(f) => trace::trace(&loaded.p, &mut std::io::BufReader::new(f)),
        Err(e) => Err(trace::Wrong::Unreadable(e)),
    };
    let print = |state: &check::Shown| state.iter().for_each(|(name, value)| println!("/\\ {name} = {value}"));
    match done {
        Ok(kept) => {
            let steps = kept.states - 1;
            let count = |n: usize, what: &str| format!("{n} {what}{}", if n == 1 { "" } else { "s" });
            println!(
                "{shown}: it keeps to the spec: {}, {}, {} without a change.",
                count(kept.states, "state"),
                count(steps, "step"),
                kept.still
            );
            if !kept.actions.is_empty() {
                let actions: Vec<_> = kept.actions.iter().map(|(name, n)| format!("{name} {n}")).collect();
                println!("Steps: {}.", actions.join(", "));
            }
            if !kept.left_out.is_empty() {
                println!("It says nothing about {}: any value that the spec allows was taken.", kept.left_out.join(", "));
            }
            println!("{}", checked(&loaded.p));
            0
        }
        Err(trace::Wrong::Unreadable(e)) => {
            eprintln!("{shown}: {e}");
            UNREADABLE
        }
        Err(trace::Wrong::Line(line, msg)) => {
            eprintln!("{shown}:{line}: {msg}");
            SYNTAX
        }
        Err(trace::Wrong::Empty) => {
            eprintln!("{shown}: there is no state in it");
            EMPTY
        }
        Err(trace::Wrong::Fault(line, fault)) => {
            println!("{shown}:{line}: Error: {}", loaded.show(&fault));
            EVALUATION
        }
        Err(trace::Wrong::Broken { line, broken, others }) => {
            let (what, how, code) = match broken.what {
                trace::Asked::Invariant => ("Invariant", "", 12),
                trace::Asked::First => ("Property", " by the initial state", 13),
                trace::Asked::Step => ("Action property", "", 13),
            };
            println!("{shown}:{}: Error: {what} {} is violated{how}.", broken.line, broken.name);
            print(&broken.state);
            if others {
                println!(
                    "So does every behavior that fits the run up to line {line} break an invariant or a property; this one goes the furthest."
                );
            }
            code
        }
        Err(trace::Wrong::Strays(s)) => {
            match &s.before {
                None => println!("{shown}:{}: Error: the spec allows no such initial state.", s.line),
                Some((line, before)) => {
                    println!("{shown}:{}: Error: the spec allows no such step.", s.line);
                    println!("The state before it, on line {line}:");
                    print(before);
                    if s.ways > 1 {
                        println!("With what the run doesn't say, that can be {} states.", s.ways);
                    }
                    println!("What the run changes:");
                }
            }
            print(&s.changed);
            match &s.closest {
                trace::Closest::Nothing if s.before.is_none() => println!("The spec has no initial state."),
                trace::Closest::Nothing => println!("The spec has no step from there."),
                trace::Closest::Unknown(e) => println!("What is closest to it can't be worked out: {}", loaded.show(e)),
                trace::Closest::Is(name, state) => {
                    println!("Closest to it is {name}, but for:");
                    print(state);
                }
            }
            STRAYS
        }
    }
}

/// Prints what was found, and returns its exit code: TLC's.
fn answer(wrong: Option<&check::Wrong>) -> u8 {
    let (code, text) = match wrong {
        None => (0, "Model checking completed. No error has been found.".to_owned()),
        Some(wrong) => said_of(wrong),
    };
    println!("{text}");
    code
}

/// The exit code for what is wrong, and what is said of it.
fn said_of(wrong: &check::Wrong) -> (u8, String) {
    match wrong {
        check::Wrong::Assumption(i) => (10, format!("Error: assumption {} is false.", i + 1)),
        check::Wrong::Postcondition(name) => (10, format!("Error: Postcondition {name} is false.")),
        check::Wrong::Deadlock => (11, "Error: Deadlock reached.".to_owned()),
        check::Wrong::Invariant(name) => (12, format!("Error: Invariant {name} is violated.")),
        check::Wrong::First(name) => (13, format!("Error: Property {name} is violated by the initial state.")),
        check::Wrong::Temporal(name) => (13, format!("Error: Temporal property {name} is violated.")),
        check::Wrong::Step(name) => (13, format!("Error: Action property {name} is violated.")),
    }
}

/// How often each thing was wrong that the check went on after, in the order in which they were found.
fn passed_over(all: &[check::Wrong]) -> String {
    let mut each: Vec<(&check::Wrong, u64)> = Vec::new();
    for wrong in all {
        match each.iter_mut().find(|e| e.0 == wrong) {
            Some(known) => known.1 += 1,
            None => each.push((wrong, 1)),
        }
    }
    let times = |n: u64| if n == 1 { "once".to_owned() } else { format!("{} times", check::grouped(n)) };
    let said: Vec<String> = each
        .into_iter()
        .filter_map(|(wrong, n)| match wrong {
            check::Wrong::Invariant(name) | check::Wrong::Step(name) => Some(format!("{name} {}", times(n))),
            _ => None,
        })
        .collect();
    format!("The check went on after errors. Violated: {}.", said.join(", "))
}

/// Prints the coverage if it was asked for, and else names the actions that were never taken in a check that passed, for who
/// doesn't know of it. TLC has no such line: it comes after those that are read for the answer.
fn print_actions(loaded: &Loaded, report: &check::Report, passed: bool) {
    if let Some(coverage) = &report.coverage {
        print_coverage(loaded, coverage, true, report.is_whole);
    } else if passed && report.passed_over.is_empty() && report.generated > 0 && !report.never.is_empty() {
        // Without a first state the warning says more.
        println!("Never taken: {}. See --coverage.", report.never.join(", "));
    }
}

/// Prints how often each action was taken, and which never were.
fn print_coverage(loaded: &Loaded, coverage: &coverage::Coverage, new: bool, whole: bool) {
    let place = |row: &coverage::Row| {
        row.at.map(|(source, at)| {
            let s = &loaded.sources[source as usize];
            let (line, col) = s.tree.place(at);
            format!("{}:{line}:{col}", s.path.display())
        })
    };
    let line = |taken: u64, found: u64, what: &str| {
        let found = if new { format!(" {:>12}", check::grouped(found)) } else { String::new() };
        println!("{:>14}{found}  {what}", check::grouped(taken));
    };
    println!("How often each action was taken{}:", if new { ", and how many new states it found" } else { "" });
    println!("{:>14}{}  action", "taken", if new { format!(" {:>12}", "new") } else { String::new() });
    line(coverage.initial.0, coverage.initial.1, "Initial states");
    for (depth, row) in coverage.in_order() {
        let part = if row.is_part { "a part of " } else { "" };
        let at = place(row).map_or_else(String::new, |at| format!(", {at}"));
        line(row.taken(), row.found(), &format!("{}{part}{}{at}", "  ".repeat(depth), row.name));
    }
    let never: Vec<String> = coverage
        .never()
        .map(|row| match place(row) {
            Some(at) if row.is_part => format!("a part of {} ({at})", row.name),
            _ => row.name.clone(),
        })
        .collect();
    if !never.is_empty() {
        println!("{}: {}.", if whole { "Never taken" } else { "Not taken up to there" }, never.join(", "));
    }
}

/// How many of the config's names were checked, by kind, so that a run that checked nothing can be told from one that
/// found nothing wrong. A property counts as each kind that a part of it is: `[]P` is an invariant.
fn checked(p: &program::Program) -> String {
    if p.no_behavior {
        return "Checked only the assumptions: the spec has no variable.".to_owned();
    }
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

/// Prints the behavior that shows what is wrong:
/// with `only_changes`, a state after the first without what is as before.
fn print_trace(trace: &[(Option<String>, check::Shown)], lasso: Option<check::Lasso>, only_changes: bool) {
    for (i, (action, state)) in trace.iter().enumerate() {
        println!("State {}: <{}>", i + 1, action.as_deref().unwrap_or("Next"));
        let before = i.checked_sub(1).filter(|_| only_changes).map(|before| &trace[before].1);
        for shown in state.iter().filter(|s| before.is_none_or(|b| !b.contains(s))) {
            println!("/\\ {} = {}", shown.0, shown.1);
        }
        println!();
    }
    match lasso {
        Some(check::Lasso::Stays) => println!("State {}: Stuttering\n", trace.len() + 1),
        Some(check::Lasso::Back(at)) => println!("Back to state {}.\n", at + 1),
        None => {}
    }
    let lost: Vec<String> = (1..).zip(trace).filter(|(_, (action, _))| action.is_none()).map(|(n, _)| format!("{n}")).collect();
    if !lost.is_empty() {
        println!(
            "Steps that couldn't be worked out once more, to name their actions: to state {}. With a `SYMMETRY`, such a state may not \
             follow from the one before.\n",
            lost.join(", ")
        );
    }
}

/// Prints the behavior that shows what is wrong, and how much was looked at.
fn print_rest(report: &check::Report, only_changes: bool) {
    print_trace(&report.trace, report.lasso, only_changes);
    if report.wrong == Some(check::Wrong::Deadlock) {
        println!("{}\n", advice::DEADLOCK);
    }
    println!(
        "{} states generated, {} distinct states found.",
        check::grouped(report.generated),
        check::grouped(u64::from(report.distinct))
    );
    let search = if report.left.is_some() { "search up to there" } else { "complete state graph search" };
    println!("The depth of the {search} is {}.", report.depth);
}

/// What the module in `file` must be named, as SANY has it: the file's name as given, without its
/// `.tla`. A file with another ending, or standard input as `/dev/stdin`, may hold a module of any name:
/// SANY reads neither.
fn module_name(file: &Path) -> Option<String> {
    let name = file.file_name()?.to_string_lossy();
    let stem = name.len().checked_sub(".tla".len())?;
    name.get(stem..)?.eq_ignore_ascii_case(".tla").then(|| name[..stem].to_owned())
}

/// What is said of a spec that doesn't parse. A config in its place is named as one: a `MODULE` line in it wouldn't help.
fn misread(file: &Path, e: &parser::ParseError) -> String {
    let shown = file.display();
    if e.msg == lexer::NO_MODULE && file.extension().is_some_and(|ending| ending.eq_ignore_ascii_case("cfg")) {
        return format!("{shown}: this is a config, not a spec: give the spec's `.tla` file here, and a config with `--config`");
    }
    format!("{shown}:{}:{}: {}", e.line, e.col, e.msg)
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
        Err(e) => (SYNTAX, misread(file, &e)),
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
    fn hides_the_environment_but_not_an_errors_own_words() {
        let vars = |all: &[(&str, &str)]| all.iter().map(|&(n, v)| (n.to_owned(), v.to_owned())).collect::<Vec<_>>();
        for (env, msg, says) in [
            (&[("P", "integer")][..], "expected an integer, found \"integer\"", "expected an integer, found \"(hidden IOEnv.P)\""),
            (&[("IN", "/tmp/a.json"), ("Z", "/tmp/a.json")], "/tmp/a.json: no such file", "(hidden IOEnv.IN): no such file"),
            (&[("S", "a\"b\\c")], r#""a\"b\\c" "\"a\\\"b\\\\c\"""#, r#""(hidden IOEnv.S)" "\"(hidden IOEnv.S)\"""#),
            (&[("A", "abcd"), ("B", "cdefgh")], "abcdefgh!", "(hidden IOEnv.B)!"),
            (&[("SHORT", "abc")], "abc", "abc"),
            (&[("KEY_xyzzy", "wxyz9"), ("S", "xyzzy")], "wxyz9", "(hidden)"),
        ] {
            assert_eq!(super::hidden(vars(env), msg), says, "{msg}");
        }
    }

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
