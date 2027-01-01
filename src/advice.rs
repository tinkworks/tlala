//! What to do about an error, for who is new to TLA+, TLC's configs or tlala: a few words with
//! the error or after it. None of it changes an answer or an exit code.

use std::ffi::OsString;
use std::fmt::Write as _;
use std::path::Path;

use clap::error::{Error, ErrorKind};

/// The one of `names` that `name` is sure enough to be meant for: with a letter or two to change, and less than any other.
pub(crate) fn nearest<'a>(name: &str, names: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    let low = name.to_lowercase();
    // A word of two letters is near to too many.
    let most = (low.chars().count() / 3).min(2);
    let mut near: Vec<(usize, &str)> = names.into_iter().map(|other| (changes(&low, &other.to_lowercase()), other)).collect();
    near.retain(|&(n, other)| n <= most && other != name);
    near.sort_unstable();
    near.dedup();
    match near[..] {
        [(_, one)] => Some(one),
        [(n, one), (next, _), ..] if n < next => Some(one),
        _ => None,
    }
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

/// TLC's options that only change how it goes about its work or what it prints, whether each takes a value, or a word that may be
/// left out: nothing is checked less without them. They are those of TLC 1.7.4 and of 1.8.
const NEEDLESS: &[(&str, Takes)] = &[
    ("-cleanup", Takes::Nothing),
    ("-debug", Takes::Nothing),
    ("-fp", Takes::Value),
    ("-fpbits", Takes::Value),
    ("-fpmem", Takes::Value),
    ("-generateSpecTE", Takes::Word("nomonolith")),
    ("-gzip", Takes::Nothing),
    ("-lncheck", Takes::Value),
    ("-modelcheck", Takes::Nothing),
    ("-noGenerateSpecTE", Takes::Nothing),
    ("-nowarning", Takes::Nothing),
    ("-teSpecOutDir", Takes::Value),
    ("-terse", Takes::Nothing),
    ("-tool", Takes::Nothing),
    ("-view", Takes::Nothing),
];

#[derive(Clone, Copy)]
enum Takes {
    Nothing,
    Value,
    Word(&'static str),
}

/// What there is here for an option of TLC's, as it was given.
enum Here {
    /// This does the same.
    Is(Vec<String>),
    /// Without it tlala does the same, or nothing that it says is missing.
    Without,
    /// What there is takes more than a word in its place.
    Says(&'static str),
}

fn ends(arg: &str, ending: &str) -> bool {
    Path::new(arg).extension().is_some_and(|e| e.eq_ignore_ascii_case(ending))
}

/// The option of TLC's that `args` start with, and how many of them it takes.
fn tlcs(args: &[&str], all: &[&str]) -> Option<(usize, Here)> {
    let given = |option: &str| all.iter().position(|a| *a == option).map(|i| all.get(i + 1).copied().unwrap_or_default());
    let simulates = given("-simulate").is_some() || all.iter().any(|a| a.starts_with("--simulate"));
    let needs_folder = given("-checkpoint").is_some_and(|minutes| minutes.parse::<u64>().is_ok_and(|n| n > 0))
        || all.iter().any(|a| a.starts_with("--checkpoint") || a.starts_with("--memory"));
    // The spec isn't one, if the value was forgotten.
    let below = |v: &str| args[0] == "-seed" && v.parse::<i64>().is_ok();
    let value = args.get(1).copied().filter(|v| (!v.starts_with('-') || below(v)) && !ends(v, "tla"));
    let number = value.filter(|v| v.parse::<u64>().is_ok_and(|n| n > 0));
    let with = |option: &str, value: &str| Here::Is(vec![option.to_owned(), value.to_owned()]);
    let taken = 1 + usize::from(value.is_some());
    Some(match (*args.first()?, value) {
        ("-deadlock", _) => (1, Here::Is(vec!["--no-deadlock".to_owned()])),
        (option @ ("-continue" | "-difftrace"), _) => (1, Here::Is(vec![format!("-{option}")])),
        // TLC adds the ending where there is none.
        ("-config", Some(file)) if ends(file, "cfg") => (2, with("--config", file)),
        ("-config", Some(file)) => (2, with("--config", &format!("{file}.cfg"))),
        ("-config", None) => (1, Here::Says("`--config FILE`")),
        // TLC takes its number of minutes for how often to say it.
        ("-coverage", _) => (taken, Here::Is(vec!["--coverage".to_owned()])),
        ("-workers", Some("auto")) if simulates => (2, with("--workers", &crate::check::cores().to_string())),
        // To TLC no minutes are never.
        ("-workers", Some("auto")) | ("-checkpoint", Some("0")) => (2, Here::Without),
        ("-workers", _) => (taken, number.map_or(Here::Says("`--workers N`"), |n| with("--workers", n))),
        ("-dump", Some(dot)) if dot == "dot" || dot.starts_with("dot,") => match args.get(2) {
            Some(file) => (3, with("--dot", file)),
            None => (2, Here::Says("`--dot FILE`")),
        },
        ("-dump", Some(file)) => (2, with("--dump", file)),
        ("-dump", None) => (1, Here::Says("`--dump FILE`")),
        ("-simulate", _) => {
            let many = value.filter(|v| v.contains('='));
            let number = many.and_then(|v| v.strip_prefix("num=")).filter(|n| n.parse::<u64>().is_ok_and(|n| n > 0));
            let here = number.map_or(Here::Says("`--simulate N`, which takes how many behaviors to look at"), |n| with("--simulate", n));
            (1 + usize::from(many.is_some()), here)
        }
        (option @ ("-depth" | "-seed"), Some(n)) if simulates && n.parse::<i64>().is_ok() => (2, with(&format!("-{option}"), n)),
        ("-depth", _) => (taken, Here::Says("`--depth STATES`, which goes with `--simulate`")),
        ("-seed", _) => (taken, Here::Says("`--seed SEED`, which goes with `--simulate`")),
        ("-checkpoint", _) => match number.filter(|_| given("-metadir").is_some()) {
            Some(minutes) => (2, with("--checkpoint", minutes)),
            None => (taken, Here::Says("`--checkpoint MINUTES`, which goes with a folder for them, `--metadir DIR`")),
        },
        ("-metadir", Some(dir)) if needs_folder => (2, with("--metadir", dir)),
        // Nothing is written to it here.
        ("-metadir", Some(_)) => (2, Here::Without),
        ("-metadir", None) => (1, Here::Says("`--metadir DIR`")),
        ("-recover", _) => (taken, Here::Says("`--recover DIR`, for what a check of tlala's wrote with `--checkpoint`")),
        ("-postCondition", _) => (taken, Here::Says("a line `POSTCONDITION` of the config, with the name of a definition")),
        ("-inv", _) => (taken, Here::Says("a line `INVARIANT` of the config, with the name of a definition")),
        (option, _) => {
            let needless = NEEDLESS.iter().find(|n| n.0 == option)?;
            let taken = match needless.1 {
                Takes::Nothing => 1,
                Takes::Value => taken,
                Takes::Word(word) => 1 + usize::from(value == Some(word)),
            };
            (taken, Here::Without)
        }
    })
}

/// What is said of a command line of TLC's: each of its options as it is here and, if that is sure to be all, the whole line.
fn from_tlc(args: &[&str]) -> Option<String> {
    let mut out = String::new();
    let mut line = vec!["tlala".to_owned(), "check".to_owned()];
    let mut whole = true;
    // `-config=FILE` is no option to TLC either, but it is clear what it is for.
    let split: Vec<&str> = args
        .iter()
        .flat_map(|a| match a.split_once('=') {
            Some((option, value)) if matches!(option, "-config" | "-workers" | "-depth" | "-seed") => vec![option, value],
            _ => vec![*a],
        })
        .collect();
    let mut rest = split.as_slice();
    while let Some(&first) = rest.first() {
        let Some((taken, here)) = tlcs(rest, &split) else {
            if first.starts_with('-') && !first.starts_with("--") && first.len() > 2 && first.parse::<f64>().is_err() {
                whole = false;
                let _ = writeln!(out, "error: tlala has no option `{first}`");
                rest = &rest[1..];
                continue;
            }
            line.push(first.to_owned());
            rest = &rest[1..];
            continue;
        };
        let (given, after) = rest.split_at(taken);
        rest = after;
        let _ = match here {
            Here::Is(ours) => {
                let said = writeln!(out, "error: `{}` is an option of TLC's: here it is `{}`", given.join(" "), ours.join(" "));
                line.extend(ours);
                said
            }
            Here::Without => writeln!(out, "error: `{}` is an option of TLC's that isn't needed here: leave it out", given.join(" ")),
            Here::Says(ours) => {
                whole = false;
                writeln!(out, "error: `{}` is an option of TLC's: here there is {ours}", given.join(" "))
            }
        };
    }
    if out.is_empty() {
        return None;
    }
    let parsed = <crate::Cli as clap::Parser>::try_parse_from(&line);
    // TLC takes a spec without its `.tla`.
    if let Ok(crate::Cli { cmd: crate::Cmd::Check { spec, .. } }) = &parsed
        && !spec.as_os_str().to_string_lossy().ends_with(".tla")
    {
        let mut named = line.iter_mut().filter(|a| spec.as_os_str() == a.as_str());
        match (named.next(), named.next()) {
            (Some(one), None) => one.push_str(".tla"),
            _ => whole = false,
        }
        // `-` is a spec, and `-.tla` is none.
        whole &= <crate::Cli as clap::Parser>::try_parse_from(&line).is_ok();
    }
    match parsed {
        Ok(_) if whole && line.iter().all(|a| a.chars().all(|c| c.is_alphanumeric() || "-_./=,+:@".contains(c))) => {
            let _ = writeln!(out, "help: that is `{}`", line.join(" "));
        }
        // What else is wrong, as an option that neither has, or two that don't go together here.
        Err(e) if whole || e.to_string().starts_with("error: unexpected argument '-") => {
            let _ = writeln!(out, "{}", e.to_string().lines().next().unwrap_or_default());
        }
        _ => {}
    }
    let _ = writeln!(out, "\nFor more information, try `tlala check --help`.");
    Some(out)
}

/// What is said of a wrong command line in place of clap's words, or after them: most often it is TLC's. Nothing if clap's are all.
pub(crate) fn usage(args: &[OsString], e: &Error) -> String {
    let said = e.to_string();
    // Without one that isn't text, a line would be another.
    let Some(args) = args.iter().skip(1).map(|a| a.to_str()).collect::<Option<Vec<&str>>>() else { return String::new() };
    let helped = |help: String| format!("{said}\nhelp: {help}\n");
    match (e.kind(), args.as_slice()) {
        (ErrorKind::InvalidSubcommand, [file]) if ends(file, "tla") => helped(format!("to check a spec: `tlala check {file}`")),
        (ErrorKind::UnknownArgument, ["check", rest @ ..]) => from_tlc(rest).unwrap_or_else(|| {
            let config = rest.iter().find(|a| ends(a, "cfg") && said.contains(&format!("'{a}'")));
            let named = rest.iter().any(|a| a.starts_with("--config"));
            config.filter(|_| !named).map_or_else(String::new, |file| helped(format!("a config is named with `--config {file}`")))
        }),
        (ErrorKind::ValueValidation, ["check" | "check-all", rest @ ..])
            if rest.contains(&"--workers=auto") || rest.windows(2).any(|w| w == ["--workers", "auto"]) =>
        {
            helped(if rest.iter().any(|a| a.starts_with("--simulate")) {
                format!("for one thread for each core here: `--workers {}`", crate::check::cores())
            } else {
                "leave `--workers` out for one thread for each core".to_owned()
            })
        }
        _ => String::new(),
    }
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
            ("CONSTRAINTZ", &["CONSTRAINT", "CONSTRAINTS"], None),
            ("TYPE_CONSTRAINTS", &["ACTION_CONSTRAINTS", "CONSTRAINTS"], None),
        ] {
            assert_eq!(nearest(name, names.iter().copied()), near, "{name}");
        }
    }

    /// None of TLC's options is without an answer, and none that is taken to be needless is mapped to something too.
    #[test]
    fn knows_the_options_of_tlc() {
        for option in "-checkpoint -cleanup -config -continue -coverage -deadlock -debug -depth -difftrace -dump -fp -fpbits -fpmem \
                       -generateSpecTE -gzip -lncheck -metadir -modelcheck -nowarning -recover -seed -simulate -terse -tool -view -workers"
            .split_whitespace()
        {
            let (taken, _) = tlcs(&[option, "-other"], &[option, "-other"]).unwrap_or_else(|| panic!("{option}"));
            assert_eq!(taken, 1, "{option}");
        }
        // Without these something else is checked or kept: nothing is said that could be wrong.
        for option in ["-aril", "-maxSetSize", "-messagesAsErrors", "-userFile", "-nonsense"] {
            assert!(tlcs(&[option, "1"], &[option, "1"]).is_none(), "{option}");
        }
    }

    mod props {
        use super::super::*;
        use tear_pbt::prelude::*;

        /// No command line makes what is said of it panic, and a line that is named is one that is taken.
        #[test]
        fn any_command_line_has_an_answer() {
            let symbols =
                ["-", "=", ",", ".", "0", "dot", "num=3", "auto", "a.tla", "b.cfg", "--", "é", "–", "”", "≤", "\u{1f980}", "\u{a0}"];
            let options =
                NEEDLESS.iter().map(|n| n.0).chain(["-config", "-deadlock", "-workers", "-dump", "-seed", "-simulate", "-checkpoint"]);
            let pieces: Vec<&str> = symbols.into_iter().chain(options).collect();
            let arg = gens::frequency([
                (2, gens::vec(gens::constant_from(pieces.clone()), 1..=3).map(|p| p.concat())),
                (3, gens::constant_from(pieces).map(str::to_owned)),
                (3, gens::constant_from(vec!["Up.tla", "-deadlock", "-nowarning"]).map(str::to_owned)),
            ]);
            property(gens::vec(arg, 0..=7), |cx, args: Vec<String>| {
                let args: Vec<&str> = args.iter().map(String::as_str).collect();
                let _ = nearest(args.first().unwrap_or(&""), ["a–", "b”"]);
                let said = from_tlc(&args).unwrap_or_default();
                if let Some(line) = said.lines().find_map(|l| l.strip_prefix("help: that is `")) {
                    let line = line.trim_end_matches('`').split(' ');
                    prop_assert!(<crate::Cli as clap::Parser>::try_parse_from(line).is_ok(), "{said}");
                }
                cx.collect(if said.contains("help: ") { "a whole line" } else { "none" });
            })
            .cover("a whole line", 1.0)
            .cover("none", 10.0)
            .runs(2_000)
            .seed(299)
            .failure_dir("none")
            .check();
        }
    }
}
