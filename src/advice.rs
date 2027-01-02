//! What to do about an error, for who is new to TLA+, TLC's configs or tlala: a few words with
//! the error or after it. None of it changes an answer or an exit code.

use std::collections::{HashMap, HashSet};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use clap::error::{Error, ErrorKind};

use crate::ast::{Decl, Expr, Tree, Unit};
use crate::compile::{symbol, undefined_in_place};
use crate::config::{Config, Constant};
use crate::levels::{self, CONSTANT, Named, STATE, TEMPORAL};
use crate::lexer::Tok;
use crate::modules::{Source, find};
use crate::value::Fault;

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

/// The only one of `names` that `name` is by a slip of the hand. Names that are someone's own are often near to each other and not
/// the same: `InvA` and `InvB`, `Safe` and `Unsafe`.
fn slipped<'a>(name: &str, names: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    let all: HashSet<&str> = names.into_iter().filter(|other| is_slip(name, other)).collect();
    let mut all = all.into_iter();
    all.next().filter(|_| all.next().is_none())
}

/// Whether two names are the same but for upper and lower case, or for one slip in a word of small letters: a letter doubled or
/// not, or, in a longer word and not at its ends, two swapped or one left out.
fn is_slip(a: &str, b: &str) -> bool {
    if a.to_lowercase() == b.to_lowercase() {
        return a != b;
    }
    let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    let (long, short) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let Some(at) = (0..long.len()).find(|&i| short.get(i) != Some(&long[i])) else { return false };
    let before = long[..at].iter().rev().take_while(|c| c.is_lowercase()).count();
    let after = long[at..].iter().take_while(|c| c.is_lowercase()).count();
    // The word may start with a large letter.
    let before = before + usize::from(at > before && long[at - before - 1].is_uppercase());
    if long.len() == short.len() + 1 && long[at + 1..] == short[at..] {
        let doubled = before >= 2 && after >= 1 && long[at - 1] == long[at];
        return doubled || before >= 1 && after >= 2 && before + after >= 5;
    }
    let swapped = long.len() == short.len() && after >= 2 && [long[at + 1], long[at]] == short[at..at + 2];
    swapped && before + after >= 4 && long[at + 2..] == short[at + 2..]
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

/// Each in backquotes, up to eight of them.
fn listed(names: &[&str]) -> String {
    let mut out = names.iter().take(8).map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ");
    if names.len() > 8 {
        let _ = write!(out, " and {} more", names.len() - 8);
    }
    out
}

/// The files in the folder of `path` with this ending, but for itself and those whose names a terminal wouldn't show.
fn beside(path: &Path, ending: &str) -> Vec<String> {
    let folder = path.parent().filter(|f| !f.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let names = std::fs::read_dir(folder).into_iter().flatten().filter_map(|f| f.ok()?.file_name().into_string().ok());
    let mut names: Vec<String> = names
        .filter(|n| n.ends_with(ending) && !n.contains(char::is_control) && path.file_name().is_none_or(|own| own != n.as_str()))
        .collect();
    names.sort();
    names
}

/// For a spec that isn't there.
pub(crate) fn no_spec(spec: &Path) -> Option<String> {
    let mut whole = spec.as_os_str().to_owned();
    whole.push(".tla");
    let whole = PathBuf::from(whole);
    if whole.is_file() {
        return Some(format!("did you mean `{}`?", whole.display()));
    }
    let name = spec.file_name()?.to_str()?;
    let there = beside(spec, ".tla");
    let near = slipped(name, there.iter().map(String::as_str))?;
    Some(format!("did you mean `{}`?", spec.with_file_name(near).display()))
}

/// For a config that isn't there: those beside it that may have been meant, and aren't another spec's.
pub(crate) fn no_config(spec: &Path, config: &Path) -> Option<String> {
    let stem = spec.file_stem()?.to_str()?;
    let others = |name: &str| {
        let ends = name.match_indices('.').map(|(at, _)| &name[..at]);
        ends.filter(|s| *s != stem).any(|s| [config, spec].iter().any(|p| p.with_file_name(format!("{s}.tla")).exists()))
    };
    let mut there = beside(config, ".cfg");
    there.retain(|n| !others(n));
    let of_spec: Vec<&str> =
        there.iter().map(String::as_str).filter(|n| n.strip_prefix(stem).is_some_and(|rest| rest.starts_with(['.', '_', '-']))).collect();
    if config == spec.with_extension("cfg") && !of_spec.is_empty() {
        // With the folder, as it is given to `--config`.
        let paths: Vec<String> = of_spec.iter().map(|n| config.with_file_name(n).display().to_string()).collect();
        return Some(format!("name one with `--config`: {}", listed(&paths.iter().map(String::as_str).collect::<Vec<_>>())));
    }
    let name = config.file_name()?.to_str()?;
    let whole = format!("{name}.cfg");
    let near = there.iter().map(String::as_str).find(|n| *n == whole).or_else(|| slipped(name, there.iter().map(String::as_str)))?;
    Some(format!("did you mean `{}`?", config.with_file_name(near).display()))
}

/// The modules whose definitions a spec has as its own: itself and those that it extends, but for tlala's own.
fn extended<'a>(sources: &'a [Source], by_name: &HashMap<String, usize>) -> Vec<&'a Tree> {
    let mut all = vec![0];
    let mut i = 0;
    while i < all.len() {
        let tree = &sources[all[i]].tree;
        let names = tree.module().extends.iter().map(|&m| tree.text(m)).filter(|m| !OWN.contains(m));
        // In the order that they are written in, for the same words on each run.
        for at in names.filter_map(|m| by_name.get(m).copied()) {
            if !all.contains(&at) {
                all.push(at);
            }
        }
        i += 1;
    }
    all.into_iter().map(|at| &sources[at].tree).collect()
}

/// The names of the definitions that a spec has from instances without a name, `INSTANCE M WITH ...`, and not from tlala's own modules.
fn given<'a>(sources: &'a [Source], by_name: &HashMap<String, usize>) -> Vec<&'a str> {
    let mut names = Vec::new();
    // Each module, and whether it is there by an instance: one may be extended too.
    let mut all = vec![(0, sources[0].tree.main_module(), false)];
    let mut i = 0;
    while let Some(&(at, module, is_given)) = all.get(i) {
        i += 1;
        let tree = &sources[at].tree;
        let mut uses: Vec<_> = tree[module].extends.iter().map(|&m| (m, is_given)).collect();
        for unit in &tree[module].units {
            match unit {
                // What is `LOCAL` in an instance isn't given.
                Unit::Instance { local, instance } if !(is_given && *local) => uses.push((tree[*instance].module, true)),
                Unit::Def(d) if is_given && !tree[*d].local => names.push(tree.name(tree[*d].name)),
                _ => {}
            }
        }
        for (name, is_given) in uses {
            let text = tree.text(name);
            let Some((at, module)) = find(sources, by_name, at, text, name.from) else { continue };
            // A nested module may have the name of one of tlala's.
            let is_own = OWN.contains(&text) && module == sources[at].tree.main_module();
            if !is_own && !all.contains(&(at, module, is_given)) {
                all.push((at, module, is_given));
            }
        }
    }
    names
}

/// For a spec that can't be checked as its config asks, `why` being the error: what the config names and the spec doesn't have, or the
/// other way round.
pub(crate) fn unfit(why: &Fault, config: &Config, file: &Path, sources: &[Source], by_name: &HashMap<String, usize>) -> Option<String> {
    let msg = why.msg.as_str();
    let known = levels::names(sources, by_name).ok()?;
    let trees = extended(sources, by_name);

    let constants: Vec<(&str, &Decl)> = trees.iter().flat_map(|t| t.constants().map(|c| (t.name(c.name), c))).collect();
    let missing: Vec<(&str, &Decl)> = constants.iter().copied().filter(|c| !config.constants.iter().any(|g| g.0 == c.0)).collect();
    if let Some(&(name, constant)) = missing.iter().find(|c| msg == format!("the config gives the constant `{}` no value", c.0)) {
        // A config can't name a symbol.
        let is_word = |name: &str| name.chars().all(|c| c.is_alphanumeric() || c == '_');
        if !is_word(name) {
            return None;
        }
        let mut names: Vec<&str> = missing.iter().map(|c| c.0).filter(|n| is_word(n)).collect();
        let strange: Vec<_> = config.constants.iter().filter(|c| !known.iter().any(|k| k.0 == c.0)).collect();
        // The first of them that one line of the config, and no other, may have misspelled.
        let misspelled = names.iter().find_map(|&name| {
            let mut like = strange.iter().filter(|c| slipped(&c.0, missing.iter().map(|m| m.0)) == Some(name));
            like.next().filter(|_| like.next().is_none()).map(|(other, _, line)| (name, other, line))
        });
        if let Some((name, other, line)) = misspelled {
            let mut help = format!("did you mean `{name}` where line {line} of {} has `{other}`?", file.display());
            names.retain(|n| *n != name);
            if !names.is_empty() {
                let _ = write!(help, " It gives no value to {} either.", listed(&names));
            }
            return Some(help);
        }
        let how = if constant.arity == 0 {
            format!("`CONSTANT {name} = 3`, or `CONSTANT {name} = {{a, b}}` if it is a set")
        } else {
            let params = ('a'..='z').take(constant.arity as usize).map(String::from).collect::<Vec<_>>().join(", ");
            format!("`CONSTANT {name} <- My{name}`, where the spec defines `My{name}({params})`")
        };
        return Some(format!("give a value to {} in {}, such as {how}", listed(&names), file.display()));
    }

    let replaces = config.constants.iter().find_map(|(name, c, line)| match c {
        Constant::Is { module: None, name: other } if why.line == Some(*line) && msg == undefined_in_place(other, name) => {
            Some((name, other))
        }
        _ => None,
    });
    if let Some((name, other)) = replaces {
        return in_place(name, other, config, &trees, &given(sources, by_name), &known);
    }

    // Only for a check, which can't make a run pass that fails without it, as a wrong constraint or another behavior can.
    let invariants = config.invariants.iter().map(|a| (&a.0, a.1, STATE));
    let checks: Vec<(&String, usize, u8)> = invariants.chain(config.properties.iter().map(|a| (&a.0, a.1, TEMPORAL))).collect();
    let &(name, _, level) =
        checks.iter().find(|a| why.line == Some(a.1) && msg == format!("this names `{}`, which the spec doesn't define", a.0))?;
    let near = slipped(name, known.iter().map(|k| k.0.as_str()))?;
    // One that the config names already isn't this one misspelled: that would leave out what this one is for.
    let one = [&config.specification, &config.init, &config.next];
    let is_used = checks.iter().any(|c| c.0 == near) || one.into_iter().flatten().any(|o| o.0 == near || o.0 == *name);
    // A definition that the config replaces may make another of this one.
    let is_replaced = config.constants.iter().any(|c| !constants.iter().any(|k| k.0 == c.0));
    let (tree, def) = trees.iter().find_map(|t| t.defs().find(|d| t.name(d.name) == near).map(|d| (t, d)))?;
    let is_boolean = match tree[def.body] {
        Expr::And(_) | Expr::Or(_) | Expr::Forall(..) | Expr::Exists(..) | Expr::Fair(..) => true,
        Expr::Prefix(op, _) => matches!(op, Tok::Not | Tok::Always | Tok::Eventually),
        Expr::Infix(op, ..) => {
            use Tok::{And, Eq, Ge, Gt, Iff, Implies, In, Le, LeadsTo, Lt, Ne, NotIn, Or, SubsetEq};
            matches!(op, And | Or | Implies | Iff | LeadsTo | Eq | Ne | In | NotIn | SubsetEq | Lt | Gt | Le | Ge)
        }
        _ => false,
    };
    let fits = is_boolean && def.fn_bounds.is_empty() && known.iter().any(|k| k.0 == near && k.1 == Some((0, level)));
    (fits && !is_used && !is_replaced).then(|| format!("did you mean `{near}`? The check then uses `{near}`, not `{name}`."))
}

/// For a line `name <- other` of the config where the spec has no `other`: the definition that was meant, or else those that can be there.
fn in_place(name: &str, other: &str, config: &Config, trees: &[&Tree], given: &[&str], known: &[Named]) -> Option<String> {
    let op_of = |name: &str| known.iter().find(|k| k.0 == name).and_then(|k| k.1);
    let mut declared = trees.iter().flat_map(|t| t.constants().map(move |c| (t.name(c.name), c.arity as usize)));
    let (arity, most) = declared.find(|c| c.0 == name).map(|c| (c.1, CONSTANT)).or_else(|| op_of(name))?;
    let readers = readers(name, config, trees, given);
    let fits = |other: &str| {
        // A config can't name a symbol, and a line for what another line replaces is an error.
        other.chars().all(|c| c.is_alphanumeric() || c == '_')
            && op_of(other).is_some_and(|(takes, level)| takes == arity && level <= most)
            && !config.constants.iter().any(|c| c.0 == other)
            && !readers.contains(other)
    };
    let mut defined: Vec<&str> = trees.iter().flat_map(|t| t.defs().map(|d| t.name(d.name))).filter(|n| fits(n)).collect();
    // A module that is extended may have a `LOCAL` one of the same name.
    let mut seen = HashSet::new();
    defined.retain(|n| seen.insert(*n));
    // One that the config names already is there for something else.
    let is_used = |near: &str| {
        let one = [&config.specification, &config.init, &config.next, &config.symmetry, &config.view, &config.alias].into_iter().flatten();
        let lists = [&config.invariants, &config.properties, &config.constraints, &config.action_constraints].into_iter().flatten();
        one.chain(lists).any(|n| n.0 == near) || config.constants.iter().any(|c| matches!(&c.1, Constant::Is { name, .. } if name == near))
    };
    let near = slipped(other, known.iter().map(|k| k.0.as_str())).filter(|near| defined.contains(near) && !is_used(near));
    if let Some(near) = near {
        return Some(format!("did you mean `{near}`? The check then has `{near}` in place of `{name}`."));
    }
    (!defined.is_empty()).then(|| format!("the spec defines {}, which can be in place of `{name}`", listed(&defined)))
}

/// `name` and the definitions that may read it, by the names in them and in what they use: none can be in place of it. What is in an
/// instance isn't looked at, and may: so may each of `given`, the names that one without a name gives.
fn readers<'a>(name: &'a str, config: &'a Config, trees: &[&'a Tree], given: &[&'a str]) -> HashSet<&'a str> {
    let mut read_by: HashMap<&str, Vec<&str>> = HashMap::new();
    for (of, c, _) in &config.constants {
        if let Constant::Is { name: other, .. } = c {
            read_by.entry(other).or_default().push(of);
        }
    }
    let mut todo = vec![name];
    todo.extend(given);
    for &t in trees {
        for def in t.defs() {
            let of = t.name(def.name);
            let mut parts: Vec<_> = t.list(def.fn_bounds).filter_map(|b| t[b].set).chain([def.body]).collect();
            while let Some(e) = parts.pop() {
                t.parts(e, &mut |p| parts.push(p));
                match t[e] {
                    Expr::Member(..) | Expr::Instance(_) => todo.push(of),
                    Expr::Name(_) => read_by.entry(t.word(e)).or_default().push(of),
                    Expr::Call(head, _) => parts.push(head),
                    Expr::Let(defs, _) => parts.extend(t.let_defs(defs).flat_map(|d| t.inside(d))),
                    ref e => {
                        if let Some(op) = symbol(e) {
                            read_by.entry(op).or_default().push(of);
                        }
                    }
                }
            }
        }
    }
    let mut all = HashSet::new();
    while let Some(of) = todo.pop() {
        if all.insert(of) {
            todo.extend(read_by.get(of).into_iter().flatten());
        }
    }
    all
}

/// The modules of TLA+'s `CommunityModules`, but for `ShiViz`, which needs one that isn't there.
const COMMUNITY: &[&str] = &[
    "BagsExt",
    "Bitwise",
    "CBOR",
    "CSV",
    "Combinatorics",
    "DifferentialEquations",
    "DyadicRationals",
    "FiniteSetsExt",
    "FiniteSetsExtTheorems",
    "Folds",
    "FoldsTheorems",
    "FunctionTheorems",
    "Functions",
    "GraphTheorems",
    "GraphViz",
    "Graphs",
    "HTML",
    "IOUtils",
    "Json",
    "Quorum",
    "QuorumTheorems",
    "Relation",
    "SVG",
    "SequencesExt",
    "SequencesExtTheorems",
    "Statistics",
    "UndirectedGraphs",
    "VectorClocks",
];

/// The modules that tlala has itself.
const OWN: &[&str] = &[
    "Bags",
    "FiniteSetTheorems",
    "FiniteSets",
    "Integers",
    "Naturals",
    "NaturalsInduction",
    "Randomization",
    "Reals",
    "SequenceTheorems",
    "Sequences",
    "TLAPS",
    "TLC",
    "WellFoundedInduction",
];

/// For a module that isn't there, which the one in `asks` names.
pub(crate) fn no_module(name: &str, asks: &Path, library: &[PathBuf]) -> Option<String> {
    let get =
        "the CommunityModules with `git clone https://github.com/tlaplus/CommunityModules`, and add `--library CommunityModules/modules`";
    if COMMUNITY.contains(&name) {
        return Some(format!("get {get}"));
    }
    let mut files = beside(asks, ".tla");
    files.extend(library.iter().flat_map(|dir| beside(&dir.join("-"), ".tla")));
    let files: Vec<&str> = files.iter().filter_map(|f| f.strip_suffix(".tla")).collect();
    let near = nearest(name, files.iter().chain(OWN).chain(COMMUNITY).copied())?;
    let is_known = OWN.contains(&near) || COMMUNITY.contains(&near);
    if !is_known && !is_slip(name, near) {
        return None;
    }
    Some(if files.contains(&near) || OWN.contains(&near) {
        format!("did you mean `{near}`?")
    } else {
        format!("did you mean `{near}`? Get {get}.")
    })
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
    /// The same, with what is wrong beside.
    Lacks(String),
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
        ("-config", Some(file)) if Path::new(&format!("{file}.cfg")).is_file() => (2, with("--config", &format!("{file}.cfg"))),
        ("-config", Some(file)) => (2, Here::Lacks(format!("`--config FILE`, and there is no `{file}.cfg`"))),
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
            Here::Lacks(ours) => {
                whole = false;
                writeln!(out, "error: `{}` is an option of TLC's: here there is {ours}", given.join(" "))
            }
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
    // TLC takes a spec without its `.tla`. What else it may be, as the config in its place, isn't known.
    if let Ok(crate::Cli { cmd: crate::Cmd::Check { spec, .. } }) = &parsed
        && !spec.as_os_str().to_string_lossy().ends_with(".tla")
    {
        let mut named = line.iter_mut().filter(|a| spec.as_os_str() == a.as_str());
        match (named.next(), named.next()) {
            (Some(one), None) if Path::new(&format!("{one}.tla")).is_file() => one.push_str(".tla"),
            _ => whole = false,
        }
        // `-` is a spec, and `-.tla` is an option that there isn't.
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

    #[test]
    fn tells_a_slip_from_another_name() {
        for (a, b) in [
            ("TypeOk", "TypeOK"),
            ("Spce", "Spec"),
            ("TyypeOK", "TypeOK"),
            ("TypeeOK", "TypeOK"),
            ("Spec", "Specc"),
            ("Livness", "Liveness"),
            ("no_lsos", "no_loss"),
        ] {
            assert!(is_slip(a, b) && is_slip(b, a), "{a} {b}");
        }
        for (a, b) in [
            ("InvA", "InvB"),
            ("SafetyA", "SafetyB"),
            ("InvXY", "InvYX"),
            ("InvA", "InvAA"),
            ("Unsafe", "Safe"),
            ("NoDeadlock", "Deadlock"),
            ("NotDone", "Done"),
            ("Safe1", "Safe2"),
            ("Safe1", "Safe11"),
            ("Safe12", "Safe21"),
            ("Node", "Nodes"),
            ("Lock", "Rock"),
            ("Read", "Reed"),
            ("Read", "Red"),
            ("Writing", "Waiting"),
            ("Started", "Starved"),
            ("Granted", "Grunted"),
            ("MinSize", "MaxSize"),
            ("is_on", "is_no"),
            ("Liveness", "Safety"),
            ("Same", "Same"),
            ("", "a"),
            ("≤≤", "≤"),
        ] {
            assert!(!is_slip(a, b) && !is_slip(b, a), "{a} {b}");
        }
        assert_eq!(slipped("Spce", ["Spec", "SPCE"]), None);
        assert_eq!(slipped("Spce", ["Spec", "Spec", "Next"]), Some("Spec"));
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

        /// A name that is misspelled, with any symbol in it, has one answer: the only one that is as near, or none.
        #[test]
        fn any_misspelled_name_has_one_answer_or_none() {
            let letter = || gens::constant_from(vec!["a", "b", "A", "É", "é", "ß", "İ", "–", "≤", "1", "2", "\u{301}", "\u{1f980}", "_"]);
            let name = gens::vec(letter(), 0..=9).map(|l| l.concat());
            let case = gens::tuple((gens::vec(name, 1..=5), gens::vec(gens::tuple((gens::usize_range(0..=9), letter())), 0..=3)));
            property(case, |cx, (names, slips): (Vec<String>, Vec<(usize, &str)>)| {
                let mut given: Vec<char> = names[0].chars().collect();
                for (at, l) in slips {
                    let at = at.min(given.len());
                    given.splice(at..given.len().min(at + 1), l.chars());
                }
                let given: String = given.into_iter().collect();
                if let Some(one) = slipped(&given, names.iter().map(String::as_str)) {
                    prop_assert!(names.iter().all(|n| n == one || !is_slip(&given, n)) && is_slip(one, &given), "{given}: {one}");
                }
                let near = nearest(&given, names.iter().map(String::as_str));
                cx.collect(if near.is_some() { "one" } else { "none" });
                if let Some(near) = near {
                    let far = |other: &str| changes(&given.to_lowercase(), &other.to_lowercase());
                    prop_assert!(near != given && far(near) <= 2, "{given}: {near}");
                    prop_assert!(names.iter().all(|n| n == near || *n == given || far(n) > far(near)), "{given}: {near}");
                }
            })
            .cover("one", 5.0)
            .cover("none", 10.0)
            .runs(2_000)
            .seed(168)
            .failure_dir("none")
            .check();
        }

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
