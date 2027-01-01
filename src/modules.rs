//! The modules of a spec: the files it extends and instantiates, and the standard modules, whose operators
//! are part of tlala, or written in TLA+ (`src/modules/`).

use crate::ast::{Def, DefId, Tree, Unit};
use crate::config::{Config, Constant, Given};
use crate::json::As;
use crate::lexer::{self, Tok, Token, Tokens};
use crate::nested;
use crate::parser::{self, ParseError};
use crate::program::{Arith, Java, Lib, Read, Run, Write};
use crate::value::Values;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

/// A module's text, parsed, and the file it is from.
pub(crate) struct Source {
    pub(crate) path: PathBuf,
    pub(crate) tree: Tree,
    /// Whether it is one of tlala's own, for what TLC has in Java, and not a file or a module whose text is all that TLC
    /// has too ([`bundled`]).
    pub(crate) own: bool,
    /// The one with tlala's code for some of its definitions ([`code_for`]).
    code: Option<usize>,
}

pub(crate) enum LoadError {
    Unreadable(PathBuf, std::io::Error),
    Wrong(PathBuf, ParseError),
    /// The module's name and the module that asks for it.
    Missing(String, PathBuf),
}

/// An operator of a standard module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Builtin {
    Arith(Arith),
    Neg,
    Range,
    Nat,
    Int,
    Seqs,
    SelectSeq,
    SortSeq,
    /// The variables of the environment, as a record.
    Env,
    Lib(Lib),
}

impl Builtin {
    /// How many arguments it takes.
    pub(crate) fn takes(self) -> usize {
        match self {
            Self::Nat | Self::Int | Self::Env => 0,
            Self::Neg | Self::Seqs => 1,
            Self::Lib(l) => l.takes(),
            _ => 2,
        }
    }
}

const NATURALS: &[(&str, Builtin)] = &[
    ("+", Builtin::Arith(Arith::Add)),
    ("-", Builtin::Arith(Arith::Sub)),
    ("*", Builtin::Arith(Arith::Mul)),
    ("^", Builtin::Arith(Arith::Pow)),
    ("\\div", Builtin::Arith(Arith::Div)),
    ("%", Builtin::Arith(Arith::Mod)),
    ("<", Builtin::Arith(Arith::Lt)),
    (">", Builtin::Arith(Arith::Gt)),
    ("<=", Builtin::Arith(Arith::Le)),
    (">=", Builtin::Arith(Arith::Ge)),
    ("..", Builtin::Range),
    ("Nat", Builtin::Nat),
];
const INTEGERS: &[(&str, Builtin)] = &[("Int", Builtin::Int), ("-.", Builtin::Neg)];
const SEQUENCES: &[(&str, Builtin)] = &[
    ("Seq", Builtin::Seqs),
    ("Len", Builtin::Lib(Lib::Len)),
    ("Head", Builtin::Lib(Lib::Head)),
    ("Tail", Builtin::Lib(Lib::Tail)),
    ("Append", Builtin::Lib(Lib::Append)),
    ("\\o", Builtin::Lib(Lib::Concat)),
    ("SubSeq", Builtin::Lib(Lib::SubSeq)),
    ("SelectSeq", Builtin::SelectSeq),
];
const FINITE_SETS: &[(&str, Builtin)] = &[("Cardinality", Builtin::Lib(Lib::Cardinality)), ("IsFiniteSet", Builtin::Lib(Lib::IsFiniteSet))];
const TLC: &[(&str, Builtin)] = &[
    ("ToString", Builtin::Lib(Lib::ToString)),
    ("Print", Builtin::Lib(Lib::Print)),
    ("PrintT", Builtin::Lib(Lib::PrintT)),
    ("Assert", Builtin::Lib(Lib::Assert)),
    (":>", Builtin::Lib(Lib::Pair)),
    ("@@", Builtin::Lib(Lib::Merge)),
    ("Permutations", Builtin::Lib(Lib::Permutations)),
    ("SortSeq", Builtin::SortSeq),
    ("TLCEval", Builtin::Lib(Lib::TlcEval)),
    ("TLCGet", Builtin::Lib(Lib::TlcGet)),
    ("TLCSet", Builtin::Lib(Lib::TlcSet)),
    ("RandomElement", Builtin::Lib(Lib::RandomElement)),
    ("JavaTime", Builtin::Lib(Lib::JavaTime)),
];

/// The operators of a standard module, and which others it extends.
pub(crate) fn standard(name: &str) -> Option<&'static [&'static [(&'static str, Builtin)]]> {
    Some(match name {
        "Naturals" => &[NATURALS],
        "Integers" => &[NATURALS, INTEGERS],
        "Sequences" => &[SEQUENCES],
        "FiniteSets" => &[FINITE_SETS],
        "TLC" => &[TLC],
        // Only proofs use what these define.
        "TLAPS" | "FiniteSetTheorems" | "SequenceTheorems" | "NaturalsInduction" | "WellFoundedInduction" => &[],
        _ => return None,
    })
}

/// The text of a standard module that is written in TLA+, and whether TLC has it in Java. A file of that name beside the
/// spec comes first.
fn bundled(name: &str) -> Option<(&'static str, bool)> {
    match name {
        "Bags" => Some((include_str!("modules/Bags.tla"), true)),
        "Randomization" => Some((include_str!("modules/Randomization.tla"), true)),
        // What the config says of `Real` counts inside it too, and its names are met in the order of its text.
        "Reals" => Some((include_str!("modules/Reals.tla"), false)),
        _ => None,
    }
}

/// The code that tlala has for a definition in one of its own modules, whose text says only what it means.
///
/// `changing` says that the spec changes files, so that they are read each time.
pub(crate) fn in_code(source: &Source, name: &str, changing: bool) -> Option<Builtin> {
    if !source.own {
        return None;
    }
    let read = |r| Lib::Read(r, changing);
    Some(Builtin::Lib(match name {
        "RandomPick" => Lib::RandomPick,
        "IOEnvCode" => return Some(Builtin::Env),
        "atoiCode" => Lib::Atoi,
        "ToJsonCode" => Lib::Java(Java::ToJson(As::Any)),
        "ToJsonArrayCode" => Lib::Java(Java::ToJson(As::Array)),
        "ToJsonObjectCode" => Lib::Java(Java::ToJson(As::Object)),
        "ToCBORCode" => Lib::Java(Java::ToCbor),
        "FromCBORCode" => Lib::Java(Java::FromCbor),
        "SVGElemToStringCode" => Lib::Java(Java::Svg),
        "NodeOfRingNetworkCode" => Lib::Java(Java::Ring),
        "ChiSquareCode" => Lib::Java(Java::ChiSquare),
        "JsonDeserializeCode" => read(Read::Json),
        "ndJsonDeserializeCode" => read(Read::JsonLines),
        "CBORDeserializeCode" => read(Read::Cbor),
        "CSVReadCode" => read(Read::Csv),
        "CSVRecordsCode" => read(Read::CsvRecords),
        "DeserializeCode" => read(Read::Text),
        "JsonSerializeCode" => Lib::Write(Write::Json),
        "ndJsonSerializeCode" => Lib::Write(Write::JsonLines),
        "CBORSerializeCode" => Lib::Write(Write::Cbor),
        "CSVWriteCode" => Lib::Write(Write::Csv),
        "CSVWriteRecordCode" => Lib::Write(Write::CsvRecord),
        "SerializeCode" => Lib::Write(Write::Text),
        "IOExecCode" => Lib::Run(Run::Plain),
        "IOEnvExecCode" => Lib::Run(Run::Env),
        "IOExecTemplateCode" => Lib::Run(Run::Template),
        "IOEnvExecTemplateCode" => Lib::Run(Run::EnvTemplate),
        _ => return None,
    }))
}

/// What changes files, or may do so.
const CHANGERS: &[&str] = &[
    "JsonSerialize",
    "ndJsonSerialize",
    "CBORSerialize",
    "CSVWrite",
    "CSVWriteRecord",
    "Serialize",
    "IOExec",
    "IOEnvExec",
    "IOExecTemplate",
    "IOEnvExecTemplate",
];

/// Whether a spec or its config names anything that changes files, used or not. The modules that define those don't count.
pub(crate) fn names_changers(sources: &[Source], config: &Config) -> bool {
    let named = |name: &str| CHANGERS.contains(&name);
    config.constants.iter().any(|(_, c, _)| matches!(c, Constant::Is { name, .. } if named(name)))
        || sources.iter().filter(|s| !s.own && s.code.is_none()).any(|s| {
            let source = lexer::Source::new(s.tree.source().as_bytes());
            tokens(&source).any(|t| t.tok == Tok::Ident && named(t.text(&source.text)))
        })
}

/// tlala's module for one of the `CommunityModules` that TLC has code for: it says in definitions of its own what those of
/// the file say of a set without end or of the world outside.
fn code_for(name: &str) -> Option<&'static str> {
    match name {
        "Graphs" => Some(include_str!("modules/Graphs.tla")),
        "UndirectedGraphs" => Some(include_str!("modules/UndirectedGraphs.tla")),
        "IOUtils" => Some(include_str!("modules/IOUtils.tla")),
        "CSV" => Some(include_str!("modules/CSV.tla")),
        "Json" => Some(include_str!("modules/Json.tla")),
        "CBOR" => Some(include_str!("modules/CBOR.tla")),
        "Statistics" => Some(include_str!("modules/Statistics.tla")),
        "GraphViz" => Some(include_str!("modules/GraphViz.tla")),
        "SVG" => Some(include_str!("modules/SVG.tla")),
        "VectorClocks" => Some(include_str!("modules/VectorClocks.tla")),
        _ => None,
    }
}

/// tlala's definition to use for `def` of the module `at`, which says the same: only where the text is the one it is for.
pub(crate) fn coded(sources: &[Source], at: usize, def: &Def) -> Option<(usize, DefId)> {
    let code = sources[at].code?;
    let (theirs, ours) = (&sources[at].tree, &sources[code].tree);
    let name = theirs.name(def.name);
    let id = ours.module().units.iter().find_map(|u| match u {
        Unit::Def(d) if ours.name(ours[*d].name).strip_suffix("Code") == Some(name) => Some(*d),
        _ => None,
    })?;
    let main = theirs.defs().any(|d| d.at == def.at);
    let same = |n| said(ours, n).is_some_and(|s| said(theirs, n) == Some(s));
    let paths = ours.defs().any(|d| ours.name(d.name) == "Path");
    (main && same(name) && (!paths || same("Path"))).then_some((code, id))
}

/// The tokens of the definition of `name`, up to the next one, a `LOCAL` or a line.
fn said(tree: &Tree, name: &str) -> Option<Vec<String>> {
    let at = tree.defs().find(|d| tree.name(d.name) == name)?.at;
    let next = tree.defs().map(|d| d.at).filter(|&a| a > at).min().unwrap_or(u32::MAX);
    let source = lexer::Source::new(tree.source().as_bytes());
    let all = tokens(&source).skip_while(|t| t.span.from < at);
    let all = all.take_while(|t| t.span.from < next && !matches!(t.tok, Tok::Dashes | Tok::End | Tok::Local));
    Some(all.map(|t| t.text(&source.text).to_owned()).collect())
}

/// The names in the standard modules, in the order they are in TLC's: it meets these too.
pub(crate) fn standard_names(name: &str) -> (&'static str, &'static [&'static str]) {
    match name {
        "Naturals" => ("Naturals Nat a b n", &[]),
        "Integers" => ("Integers Naturals Int a 0", &["Naturals"]),
        "Sequences" => ("Sequences Naturals Seq S 1 n Nat Len s t i Append e Head Tail SubSeq m SelectSeq Test F 0", &["Naturals"]),
        "FiniteSets" => ("FiniteSets Naturals Sequences IsFiniteSet S seq Seq s n 1 Len Cardinality CS T 0 x", &["Naturals", "Sequences"]),
        "TLC" => (
            "TLC Naturals Sequences FiniteSets Print out val PrintT Assert v JavaTime n Nat TLCGet i TLCSet d e x f g \
             Permutations S w SortSeq s Op Perm p 1 Len j RandomElement Any ToString a b STRING TLCEval",
            &["Naturals", "Sequences", "FiniteSets"],
        ),
        "Bags" => (
            "Bags TLC Naturals IsABag B n Nat 0 BagToSet SetToBag S e 1 BagIn EmptyBag B1 B2 d Sum f DSum elt \
             BagUnion SubBag RemoveFromDom x y Combine BagSet i Biggest Range r s RSB BB BagOfAll F \
             BagCardinality CopiesIn",
            &["TLC", "Naturals"],
        ),
        "Randomization" => (
            "Randomization Naturals FiniteSets RandomSubset k S T Cardinality RandomSetOfSubsets n TestRandomSetOfSubsets i 1 5",
            &["Naturals", "FiniteSets"],
        ),
        _ => ("", &[]),
    }
}

fn given(values: &Values, g: &Given) {
    match g {
        Given::Str(s) => _ = values.str(s),
        Given::Model(s) => {
            values.str(s);
            values.model(s);
        }
        Given::Set(all) => all.iter().for_each(|g| given(values, g)),
        Given::Int(_) | Given::Bool(_) => {}
    }
}

/// The tokens of a module's text.
fn tokens(source: &lexer::Source) -> impl Iterator<Item = Token> {
    let mut all = Tokens::new(source);
    std::iter::from_fn(move || {
        let t = *all.get(0);
        (t.tok != Tok::Eof).then(|| {
            all.skip(1);
            t
        })
    })
}

/// The values of a spec, with its strings and model values made in the order TLC first meets them, which is
/// the order it has them in, in a set and for `CHOOSE`: those of the config, then every name and number of
/// the modules as they are read, and then their strings, a module's after those of the modules it uses.
pub(crate) fn values(sources: &[Source], by_name: &HashMap<String, usize>, config: &Config) -> Values {
    let values = Values::new();
    // TLC has these before it reads anything.
    for name in ["STRING", "FALSE", "TRUE", "BOOLEAN"] {
        values.str(name);
    }

    let mut constants: Vec<_> = config.constants.iter().collect();
    constants.sort_by_key(|c| c.2);
    for (name, constant, _) in constants {
        values.str(name);
        match constant {
            Constant::Value { value, .. } => given(&values, value),
            Constant::Is { name, .. } => _ = values.str(name),
        }
    }

    // The modules as they are read: the main one, those it extends and instantiates, and so on.
    let mut read: Vec<&str> = vec![sources[0].tree.text(sources[0].tree.module().name)];
    let mut uses: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut at = 0;
    while at < read.len() {
        let file = by_name.get(read[at]).copied();
        if let Some(i) = file.filter(|&i| sources[i].own) {
            uses.insert(i, Vec::new());
        }
        let more: Vec<&str> = if let Some(i) = file.filter(|&i| !sources[i].own) {
            let tree = &sources[i].tree;
            let source = lexer::Source::new(tree.source().as_bytes());
            for t in tokens(&source) {
                if matches!(t.tok, Tok::Ident | Tok::Num) {
                    values.str(t.text(&source.text));
                }
            }
            let more = used(tree);
            uses.insert(i, more.iter().filter_map(|&m| by_name.get(m).copied()).collect());
            more
        } else {
            let (names, more) = standard_names(read[at]);
            names.split_whitespace().for_each(|n| _ = values.str(n));
            more.to_vec()
        };
        for m in more {
            if !read.contains(&m) {
                read.push(m);
            }
        }
        at += 1;
    }

    // Strings, each module's after those of the modules it uses.
    let mut seen = vec![false; sources.len()];
    let mut todo = vec![(0, false)];
    while let Some((i, ready)) = todo.pop() {
        if ready {
            let tree = &sources[i].tree;
            let source = lexer::Source::new(tree.source().as_bytes());
            for t in tokens(&source) {
                if t.tok == Tok::Str {
                    values.str(&lexer::unescaped(t.span.of(&source.text)));
                }
            }
        } else if !std::mem::replace(&mut seen[i], true) {
            todo.push((i, true));
            todo.extend(uses.get(&i).into_iter().flatten().rev().map(|&m| (m, false)));
        }
    }
    values
}

/// The names of the modules that a tree's modules extend or instantiate, standard ones and nested ones too.
/// Those extended come first, and then, as SANY looks for them, those instantiated anywhere, in a `LET` too.
fn used(tree: &Tree) -> Vec<&str> {
    let mut names = Vec::new();
    for module in tree.modules() {
        names.extend(module.extends.iter().map(|&m| tree.text(m)));
    }
    let mut instanced: Vec<_> = tree.instances().iter().map(|i| i.module).collect();
    instanced.sort_unstable_by_key(|m| m.from);
    names.extend(instanced.into_iter().map(|m| tree.text(m)));
    names
}

/// The names of the modules of a spec in the order in which TLC goes through them: each after those that it uses.
pub(crate) fn in_order<'t>(sources: &'t [Source], by_name: &HashMap<String, usize>) -> Vec<&'t str> {
    let uses = |name: &str| match by_name.get(name).map(|&i| &sources[i]).filter(|s| !s.own) {
        Some(s) => used(&s.tree),
        None => standard_names(name).1.to_vec(),
    };
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    let mut todo = vec![(sources[0].tree.text(sources[0].tree.module().name), false)];
    while let Some((name, ready)) = todo.pop() {
        if ready {
            out.push(name);
        } else if seen.insert(name) {
            todo.push((name, true));
            todo.extend(uses(name).into_iter().rev().map(|m| (m, false)));
        }
    }
    out
}

/// Whether a spec's modules use the standard module `name`, or one of those that they use does.
pub(crate) fn uses(sources: &[Source], name: &str) -> bool {
    // What tlala has in place of a module's definitions isn't the spec's.
    let ours = |at| sources.iter().any(|s| s.code == Some(at));
    let mut all: Vec<&str> = sources.iter().enumerate().filter(|&(at, _)| !ours(at)).flat_map(|(_, s)| used(&s.tree)).collect();
    let mut at = 0;
    while at < all.len() {
        let more = standard_names(all[at]).1.iter().filter(|m| !all.contains(m)).copied().collect::<Vec<_>>();
        all.extend(more);
        at += 1;
    }
    all.contains(&name)
}

/// The names of the modules that are to be read from files for a tree's.
fn wanted(tree: &Tree) -> Vec<&str> {
    let mut names = used(tree);
    let nested: Vec<&str> = tree.modules().iter().map(|m| tree.text(m.name)).collect();
    names.retain(|n| standard(n).is_none() && !nested.contains(n));
    names
}

/// The lines of the module `name` in a file of several, or nothing: as TLC 1.8 finds one, by a line that starts it and
/// has nothing else, up to a line that starts with `====`. The lines before it are empty, so that each keeps its number.
fn later(file: &[u8], name: &str) -> Option<Vec<u8>> {
    let lines: Vec<&[u8]> = file.split_inclusive(|&b| b == b'\n').collect();
    let from = lines.iter().position(|l| starts(l, name))?;
    let to = lines[from..].iter().position(|l| l.starts_with(b"====")).map_or(lines.len(), |n| from + n + 1);
    Some([vec![b'\n'; from], lines[from..to].concat()].concat())
}

/// Whether the line is `---- MODULE name ----` and no more.
fn starts(line: &[u8], name: &str) -> bool {
    let Ok(line) = std::str::from_utf8(line) else { return false };
    let line = line.strip_suffix('\n').unwrap_or(line);
    let line = line.strip_suffix('\r').unwrap_or(line);
    let space = |c: char| matches!(c, ' ' | '\t' | '\x0b' | '\x0c');
    let inside = line.trim_start_matches('-');
    let Some(named) = inside.trim_start_matches(space).strip_prefix("MODULE") else { return false };
    let Some(after) = named.trim_start_matches(space).strip_prefix(name) else { return false };
    let end = after.trim_start_matches(space);
    line.len() - inside.len() >= 4 && named.starts_with(space) && end.len() >= 3 && end.bytes().all(|b| b == b'-')
}

fn bytes(path: &Path) -> Result<Vec<u8>, LoadError> {
    std::fs::read(path).map_err(|e| LoadError::Unreadable(path.to_owned(), e))
}

fn read(path: &Path, name: Option<&str>, src: Vec<u8>) -> Result<Tree, LoadError> {
    let tree = parser::parse(src, name).map_err(|e| LoadError::Wrong(path.to_owned(), e))?;
    // One is looked for by its name alone.
    let all = tree.modules();
    if let Some(m) = all.iter().enumerate().find(|(i, m)| all[..*i].iter().any(|o| tree.text(o.name) == tree.text(m.name))) {
        let (line, col) = tree.place(m.1.name.from);
        let msg = format!("two modules in this file are named `{}`, and tlala can't tell them apart", tree.text(m.1.name));
        return Err(LoadError::Wrong(path.to_owned(), ParseError { line, col, msg, unsupported: true }));
    }
    Ok(tree)
}

/// The spec in `path`, first, and every module it needs, by name: from the same folder, or else from the first
/// of the folders of `library` that has it, or else from further down in `path` itself.
pub(crate) fn load(path: &Path, name: Option<&str>, library: &[PathBuf]) -> Result<(Vec<Source>, HashMap<String, usize>), LoadError> {
    let main = bytes(path)?;
    let mut sources = vec![Source { path: path.to_owned(), tree: read(path, name, main.clone())?, own: false, code: None }];
    let mut by_name = HashMap::new();
    by_name.insert(sources[0].tree.text(sources[0].tree.module().name).to_owned(), 0);
    let mut at = 0;
    while at < sources.len() {
        let names: Vec<String> = wanted(&sources[at].tree).into_iter().map(str::to_owned).collect();
        for name in names {
            if by_name.contains_key(&name) {
                continue;
            }
            let file = format!("{name}.tla");
            let mut files = std::iter::once(path.with_file_name(&file)).chain(library.iter().map(|dir| dir.join(&file)));
            let source = if let Some(file) = files.find(|f| f.exists()) {
                let tree = read(&file, Some(&name), bytes(&file)?)?;
                Source { path: file, tree, own: false, code: None }
            } else if let Some((text, own)) = bundled(&name) {
                let path = PathBuf::from(format!("tlala's {name}.tla"));
                let tree = parser::parse(text, Some(&name)).map_err(|e| LoadError::Wrong(path.clone(), e))?;
                Source { path, tree, own, code: None }
            } else if let Some(text) = later(&main, &name) {
                Source { path: path.to_owned(), tree: read(path, Some(&name), text)?, own: false, code: None }
            } else {
                return Err(LoadError::Missing(name, sources[at].path.clone()));
            };
            by_name.insert(name.clone(), sources.len());
            sources.push(source);
            // It has no name that a spec could use.
            if let Some(text) = code_for(&name).filter(|_| !sources[sources.len() - 1].own) {
                let path = PathBuf::from(format!("tlala's {name}.tla"));
                let tree = parser::parse(text, Some(&name)).map_err(|e| LoadError::Wrong(path.clone(), e))?;
                let at = sources.len();
                sources[at - 1].code = Some(at);
                sources.push(Source { path, tree, own: true, code: None });
            }
        }
        at += 1;
    }
    nested::check(&sources, &by_name).map_err(|h| {
        let s = &sources[h.source];
        let (line, col) = s.tree.place(h.at);
        let more = if h.elsewhere { ". A file that is extended has one of that name, which tlala can't find yet" } else { "" };
        LoadError::Wrong(s.path.clone(), ParseError { line, col, msg: h.msg + more, unsupported: h.elsewhere })
    })?;
    Ok((sources, by_name))
}
