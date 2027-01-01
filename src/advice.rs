//! What to do about an error, for who is new to TLA+, TLC's configs or tlala: a few words with
//! the error or after it. None of it changes an answer or an exit code.

use std::ffi::OsString;
use std::fmt::Write as _;
use std::path::Path;

use clap::error::{Error, ErrorKind};

/// The one of `names` that `name` is most likely meant to be: with as few letters to change as there are, and not many.
pub(crate) fn nearest<'a>(name: &str, names: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    let low = name.to_lowercase();
    // A word of two letters is near to too many.
    let most = low.chars().count() / 3;
    let all = names.into_iter().filter(|other| *other != name).map(|other| (changes(&low, &other.to_lowercase()), other));
    all.filter(|&(n, _)| n <= most).min().map(|(_, other)| other)
}

/// How many letters have to be put in, left out, replaced or swapped with the next to make `b` of `a`.
fn changes(a: &str, b: &str) -> usize {
    let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    // The rows of the table of all beginnings of both: the one before the last, the last and the new one.
    let (mut older, mut old) = (Vec::new(), (0..=b.len()).collect::<Vec<usize>>());
    for i in 1..=a.len() {
        let mut new = vec![i];
        for j in 1..=b.len() {
            let mut least = (old[j] + 1).min(new[j - 1] + 1).min(old[j - 1] + usize::from(a[i - 1] != b[j - 1]));
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                least = least.min(older[j - 2] + 1);
            }
            new.push(least);
        }
        older = std::mem::replace(&mut old, new);
    }
    old[b.len()]
}

/// What a state without a next one is, if it isn't a mistake.
pub(crate) const DEADLOCK: &str = "The last state has no next one. If the spec may end there, say so with `CHECK_DEADLOCK FALSE` in the \
     config, or with `--no-deadlock`.";

/// TLC's options, and what tlala has for each: nothing where it needs none.
const TLCS: &[(&str, &str)] = &[
    ("-aril", ""),
    ("-checkpoint", "`--checkpoint MINUTES`, with a folder as `--metadir DIR`"),
    ("-cleanup", ""),
    ("-config", "`--config FILE`"),
    ("-continue", "`--continue`"),
    ("-coverage", "`--coverage`, without a number of minutes"),
    ("-deadlock", "`--no-deadlock`: it has TLC not look for deadlocks"),
    ("-debug", ""),
    ("-depth", "`--depth STATES`"),
    ("-dfid", ""),
    ("-difftrace", "`--difftrace`"),
    ("-dump", "`--dump FILE`, or `--dot FILE` for `-dump dot FILE`"),
    ("-dumpTrace", ""),
    ("-fp", ""),
    ("-fpbits", ""),
    ("-fpmem", ""),
    ("-generateSpecTE", ""),
    ("-gzip", ""),
    ("-lncheck", ""),
    ("-maxSetSize", ""),
    ("-metadir", "`--metadir DIR`, and only for `--memory` or `--checkpoint`"),
    ("-noGenerateSpecTE", ""),
    ("-noTE", ""),
    ("-noTESpecBin", ""),
    ("-nowarning", ""),
    ("-recover", "`--recover DIR`"),
    ("-seed", "`--seed SEED`"),
    ("-simulate", "`--simulate BEHAVIORS`"),
    ("-teSpecOutDir", ""),
    ("-terse", ""),
    ("-tool", ""),
    ("-userFile", ""),
    ("-view", ""),
    ("-workers", "`--workers N`; without it there is one for each core, as with TLC's `auto`"),
];

/// What is said of a wrong command line in place of clap's words, or after them: most often it is TLC's.
pub(crate) fn usage(args: &[OsString], e: &Error) -> String {
    let said = e.to_string();
    let args: Vec<&str> = args.iter().skip(1).filter_map(|a| a.to_str()).collect();
    let ends = |arg: &str, ending: &str| Path::new(arg).extension().is_some_and(|e| e.eq_ignore_ascii_case(ending));
    let mut out = String::new();
    match (e.kind(), args.as_slice()) {
        (ErrorKind::InvalidSubcommand, [file, ..]) if ends(file, "tla") => {
            let _ = writeln!(out, "{said}\nhelp: to check a spec: `tlala check {file}`");
        }
        (ErrorKind::UnknownArgument, ["check", rest @ ..]) => {
            for &(tlcs, ours) in TLCS.iter().filter(|(tlcs, _)| rest.contains(tlcs)) {
                let _ = if ours.is_empty() {
                    writeln!(out, "error: `{tlcs}` is an option of TLC's that tlala doesn't have: leave it out, with what it is given")
                } else {
                    writeln!(out, "error: `{tlcs}` is an option of TLC's: here it is {ours}")
                };
            }
            if !out.is_empty() {
                let _ = writeln!(out, "\nFor more information, try `tlala check --help`.");
            } else if let Some(at) = rest.iter().position(|a| ends(a, "cfg") && said.contains(&format!("'{a}'"))) {
                let _ = writeln!(out, "{said}\nhelp: a config is named with `--config {}`", rest[at]);
            }
        }
        (ErrorKind::ValueValidation, ["check" | "check-all", rest @ ..])
            if rest.contains(&"--workers=auto") || rest.windows(2).any(|w| w == ["--workers", "auto"]) =>
        {
            let _ = writeln!(out, "{said}\nhelp: leave `--workers` out for one thread for each core");
        }
        _ => {}
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_the_name_that_was_meant() {
        for (name, names, near) in [
            ("TypeOk", &["Small", "TypeOK"][..], Some("TypeOK")),
            ("Spce", &["Spec", "Step"], Some("Spec")),
            ("INVARAINT", &["INVARIANT", "INIT"], Some("INVARIANT")),
            ("Sequence", &["Sequences", "SequencesExt"], Some("Sequences")),
            ("N", &["M"], None),
            ("Safety", &["TypeOK"], None),
            ("Same", &["Same"], None),
        ] {
            assert_eq!(nearest(name, names.iter().copied()), near, "{name}");
        }
    }

    /// Every option that is named in place of one of TLC's is one that `check` has.
    #[test]
    fn names_only_options_that_there_are() {
        use clap::CommandFactory as _;
        let cli = crate::Cli::command();
        let check = cli.find_subcommand("check").expect("the command");
        let has: Vec<&str> = check.get_arguments().filter_map(clap::Arg::get_long).collect();
        for (tlcs, ours) in TLCS {
            for word in ours.split(['`', ' ']).filter_map(|w| w.strip_prefix("--")) {
                assert!(has.contains(&word), "{tlcs}: --{word}");
            }
        }
    }
}
