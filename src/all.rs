//! `tlala check-all`: every config of a list, each held to the answer that the list says it has.

use std::collections::BTreeSet;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use crate::{EMPTY, SYNTAX, UNEXPECTED, UNREADABLE};

/// What a check is to come to. Without a name, any of its kind will do.
#[derive(Debug, PartialEq)]
enum Expected {
    Pass,
    Deadlock,
    Wrong(Kind, Option<String>),
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Assumption,
    Postcondition,
    Invariant,
    Property,
}

const KINDS: [(Kind, &str); 4] = [
    (Kind::Assumption, "assumption"),
    (Kind::Postcondition, "postcondition"),
    (Kind::Invariant, "invariant"),
    (Kind::Property, "property"),
];

impl Expected {
    fn parse(text: &str) -> Option<Self> {
        let mut words = text.split_whitespace();
        let (kind, name) = (words.next()?, words.next());
        if words.next().is_some() {
            return None;
        }
        match (kind, name) {
            ("pass", None) => Some(Self::Pass),
            ("deadlock", None) => Some(Self::Deadlock),
            _ => {
                let (kind, _) = KINDS.iter().find(|k| k.1 == kind)?;
                Some(Self::Wrong(*kind, name.map(str::to_owned)))
            }
        }
    }

    /// What a check came to, by its exit code and the last error that it printed: what a spec prints itself comes before
    /// that. None if it came to no answer.
    fn found(code: Option<i32>, printed: &str) -> Option<Self> {
        if code == Some(0) {
            return Some(Self::Pass);
        }
        let said = printed.lines().rev().find_map(|l| l.strip_prefix("Error: "))?;
        let between = |before: &str, after: &str| said.strip_prefix(before)?.strip_suffix(after).map(str::to_owned);
        let (kind, name) = match code? {
            11 => return Some(Self::Deadlock),
            10 => match between("assumption ", " is false.") {
                Some(number) => (Kind::Assumption, number),
                None => (Kind::Postcondition, between("Postcondition ", " is false.")?),
            },
            12 => (Kind::Invariant, between("Invariant ", " is violated.")?),
            13 => {
                let name = between("Property ", " is violated by the initial state.")
                    .or_else(|| between("Temporal property ", " is violated."))
                    .or_else(|| between("Action property ", " is violated."))?;
                (Kind::Property, name)
            }
            _ => return None,
        };
        Some(Self::Wrong(kind, Some(name)))
    }

    fn allows(&self, found: &Self) -> bool {
        match (self, found) {
            (Self::Wrong(kind, None), Self::Wrong(other, _)) => kind == other,
            _ => self == found,
        }
    }
}

impl std::fmt::Display for Expected {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Self::Pass => f.write_str("pass"),
            Self::Deadlock => f.write_str("deadlock"),
            Self::Wrong(kind, name) => {
                f.write_str(KINDS.iter().find(|k| k.0 == *kind).map_or("", |k| k.1))?;
                name.iter().try_for_each(|name| write!(f, " {name}"))
            }
        }
    }
}

#[derive(Debug, PartialEq)]
struct Row {
    line: usize,
    spec: String,
    config: String,
    expected: Expected,
}

/// The rows of a list, or the line of the first that isn't one, and why.
fn rows(text: &str) -> Result<Vec<Row>, (usize, String)> {
    let mut all = Vec::new();
    for (i, text) in text.lines().enumerate() {
        let line = i + 1;
        if text.trim().is_empty() || text.starts_with('#') {
            continue;
        }
        let mut columns = text.split('\t').map(str::trim);
        let mut next = || columns.next().filter(|c| !c.is_empty());
        let (Some(spec), Some(config), Some(expected)) = (next(), next(), next()) else {
            return Err((line, "expected a spec, a config and a result, with a tab between them".to_owned()));
        };
        let expected = Expected::parse(expected).ok_or_else(|| {
            let why = "expected `pass`, `deadlock`, or `assumption`, `postcondition`, `invariant` or `property` with or without a name";
            (line, format!("{why}, found `{expected}`"))
        })?;
        all.push(Row { line, spec: spec.to_owned(), config: config.to_owned(), expected });
    }
    Ok(all)
}

/// Checks each config of a list, one after the other, each with `options` in a process of its own: what one leaves in memory,
/// or that it fails, is nothing to the next. Returns the exit code.
pub(crate) fn check_all(list: &Path, options: &[OsString]) -> u8 {
    let shown = list.display();
    let read = std::fs::read_to_string(list).and_then(|text| Ok((text, std::env::current_exe()?)));
    let (text, tlala) = match read {
        Ok(read) => read,
        Err(e) => {
            eprintln!("{shown}: {e}");
            return UNREADABLE;
        }
    };
    let rows = match rows(&text) {
        Ok(rows) => rows,
        Err((line, why)) => {
            eprintln!("{shown}:{line}: {why}");
            return SYNTAX;
        }
    };
    if rows.is_empty() {
        eprintln!("{shown}: there is no config in it");
        return EMPTY;
    }
    let folder = list.parent().unwrap_or(Path::new(""));
    for config in unlisted(folder, &rows) {
        eprintln!("{}: note: {shown} doesn't have it, so it isn't checked", config.display());
    }
    let (mut good, mut worst) = (0, 0);
    for row in &rows {
        let code = check_row(&tlala, folder, list, row, options);
        good += usize::from(code == 0);
        worst = worst.max(code);
    }
    println!("{good} of {} configs came to the result that {shown} says.", rows.len());
    worst
}

/// The configs that are beside those of a list and not in it, which may have been forgotten.
fn unlisted(folder: &Path, rows: &[Row]) -> BTreeSet<PathBuf> {
    let listed: BTreeSet<PathBuf> = rows.iter().filter_map(|row| std::fs::canonicalize(folder.join(&row.config)).ok()).collect();
    let folders: BTreeSet<&Path> = listed.iter().filter_map(|config| config.parent()).collect();
    let files = folders.into_iter().filter_map(|f| std::fs::read_dir(f).ok()).flatten().filter_map(|file| Some(file.ok()?.path()));
    files.filter(|file| file.extension().is_some_and(|e| e == "cfg") && !listed.contains(file)).collect()
}

/// What a check that passed says of how much it checked, and before that whether the search was stopped. What a spec prints
/// itself comes before both, so only the last such line is the check's own, and only the line right before it.
fn how_much(printed: &str) -> String {
    let mut lines = printed.lines().rev().skip_while(|l| !l.starts_with("Checked "));
    let checked = lines.next();
    let stopped = lines.next().filter(|l| l.starts_with("Model checking stopped by "));
    stopped.into_iter().chain(checked).flat_map(|l| [" ", l]).collect()
}

/// Checks one config and prints a line, and all that the check said if it isn't what was expected. Returns 0 if it is, the
/// check's own exit code if it couldn't be done, and else [`UNEXPECTED`].
fn check_row(tlala: &Path, folder: &Path, list: &Path, row: &Row, options: &[OsString]) -> u8 {
    let started = std::time::Instant::now();
    let (spec, config): (PathBuf, PathBuf) = (folder.join(&row.spec), folder.join(&row.config));
    let what = format!("{} {}", spec.display(), config.display());
    let mut named = OsString::from("--config=");
    named.push(&config);
    // Its warnings are shown whatever it comes to, on this one's terminal: how far it is would stand between the answers there.
    let run = Command::new(tlala)
        .args(["check", "--no-progress"])
        .args(options)
        .arg(named)
        .arg("--")
        .arg(&spec)
        .stderr(Stdio::inherit())
        .output();
    let out = match run {
        Ok(out) => out,
        Err(e) => {
            eprintln!("{what}: the check can't be started: {e}");
            return UNREADABLE;
        }
    };
    let printed = String::from_utf8_lossy(&out.stdout);
    let found = Expected::found(out.status.code(), &printed);
    let (line, expected, seconds) = (row.line, &row.expected, started.elapsed().as_secs_f64());
    if let Some(found) = &found
        && expected.allows(found)
    {
        let more = if *found == Expected::Pass { format!(".{}", how_much(&printed)) } else { String::new() };
        println!("ok: {what}: {found}, {seconds:.2} s{more}");
        return 0;
    }
    let found = found.map_or_else(|| format!("no answer ({})", out.status), |found| found.to_string());
    println!("WRONG: {what}: {found}, {seconds:.2} s, but {}:{line} expects {expected}. The check said:", list.display());
    print!("{printed}");
    match out.status.code().map(u8::try_from) {
        Some(Ok(code @ 1..=5)) => code,
        _ => UNEXPECTED,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::Wrong;

    /// Each answer of `check` is read back as what it is, whatever the spec printed before it.
    #[test]
    fn finds_what_a_check_says() {
        let name = || "Inv".to_owned();
        for (wrong, expected) in [
            (Wrong::Assumption(1), "assumption 2"),
            (Wrong::Postcondition(name()), "postcondition Inv"),
            (Wrong::Deadlock, "deadlock"),
            (Wrong::Invariant(name()), "invariant Inv"),
            (Wrong::First(name()), "property Inv"),
            (Wrong::Temporal(name()), "property Inv"),
            (Wrong::Step(name()), "property Inv"),
        ] {
            let (code, said) = crate::said_of(&wrong);
            let printed = format!("Error: Invariant Other is violated.\n{said}\nState 1: Init\n/\\ x = 1\n");
            let found = Expected::found(Some(code.into()), &printed).expect("an answer");
            assert_eq!(found.to_string(), expected);
            assert_eq!(Expected::parse(expected).as_ref(), Some(&found));
            let any = expected.split(' ').next().and_then(Expected::parse).expect("a kind");
            assert!(any.allows(&found), "{expected}");
            assert!(!Expected::Pass.allows(&found), "{expected}");
        }
        assert_eq!(Expected::found(Some(0), ""), Some(Expected::Pass));
        for code in [None, Some(5), Some(101)] {
            assert_eq!(Expected::found(code, "Error: Invariant Inv is violated.\n"), None, "{code:?}");
        }
    }

    /// A spec can print what looks like the check's own lines, but only before them.
    #[test]
    fn finds_how_much_a_check_says_it_checked() {
        let stopped = "Model checking stopped by TLCSet(\"exit\", TRUE). No error has been found up to there: 1 of the states found was left on the queue.";
        let spoofed = format!("{stopped}\nChecked 7 invariants.\n");
        let ends = "9 states generated, 4 distinct states found.\nFinished in 0.01 s with 1 workers.\n";
        let whole = format!("{spoofed}No error has been found.\nChecked no invariant and no property.\n{ends}");
        assert_eq!(how_much(&whole), " Checked no invariant and no property.");
        let partial = format!("{spoofed}{stopped}\nChecked 1 invariant.\n{ends}");
        assert_eq!(how_much(&partial), format!(" {stopped} Checked 1 invariant."));
    }

    #[test]
    fn reads_a_list_or_names_the_line_that_is_wrong() {
        let read = rows("# spec\tconfig\n\na b.tla\ta.cfg\tinvariant  Inv\ta note\tmore\r\n").expect("a list");
        let expected = Expected::Wrong(Kind::Invariant, Some("Inv".to_owned()));
        assert_eq!(read, [Row { line: 3, spec: "a b.tla".to_owned(), config: "a.cfg".to_owned(), expected }]);
        for wrong in [
            "a.tla a.cfg pass",
            "a.tla\ta.cfg",
            "a.tla\t\tpass",
            "a.tla\ta.cfg\tfails",
            "a.tla\ta.cfg\tpass Inv",
            "a.tla\ta.cfg\tinvariant A B",
        ] {
            assert_eq!(rows(&format!("a.tla\ta.cfg\tpass\n{wrong}\n")).expect_err(wrong).0, 2, "{wrong}");
        }
    }
}
