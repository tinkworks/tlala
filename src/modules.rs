//! The modules of a spec: the files it extends and instantiates, and the standard modules, whose operators
//! are part of tlala, or written in TLA+ (`src/modules/`).

use crate::ast::{Def, DefId, Id, ModuleId, Tree, Unit};
use crate::config::{Config, Constant, Given};
use crate::json::As;
use crate::lexer::{self, Tok, Token, Tokens};
use crate::nested;
use crate::parser::{self, ParseError};
use crate::program::{Arith, Java, Lib, Read, Run, Write};
use crate::value::Values;
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// A module's text, parsed, and the file it is from.
pub(crate) struct Source {
    pub(crate) path: PathBuf,
    pub(crate) tree: Tree,
    /// Whether it is one of tlala's own, for what TLC has in Java, and not a file or a module whose text is all that TLC
    /// has too ([`bundled`]).
    pub(crate) own: bool,
    /// The one with tlala's code for some of its definitions ([`code_for`]).
    code: Option<usize>,
    /// The nested modules that its `EXTENDS` and `INSTANCE` name, by where the name is, that come with an `EXTENDS` of the
    /// module that they are nested in, most often one of another file.
    inherited: HashMap<u32, Nested>,
    /// Those of them, in an `EXTENDS`, for which SANY reads a file of that name all the same ([`Loader::resolve`]).
    read_too: HashSet<u32>,
}

/// A nested module, by its file's place in the sources.
type Nested = (usize, ModuleId);
/// Nested modules by name.
type Scope = HashMap<String, Nested>;

impl Source {
    fn new(path: PathBuf, tree: Tree, own: bool) -> Self {
        Self { path, tree, own, code: None, inherited: HashMap::new(), read_too: HashSet::new() }
    }

    /// The module that is named at `place`, if it is a nested one that comes with an `EXTENDS`.
    pub(crate) fn inherited(&self, place: u32) -> Option<(usize, ModuleId)> {
        self.inherited.get(&place).copied()
    }

    /// [`standard`] of the module that `name` is where it is at `place`: nothing where that is a nested one, which comes
    /// before a standard one of its name, as it does before a file's.
    pub(crate) fn standard(&self, name: &str, place: u32) -> Option<Operators> {
        standard(name).filter(|_| !self.inherited.contains_key(&place) && nested(&self.tree, name).is_none())
    }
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

/// Those of a standard module, and of each that it extends.
type Operators = &'static [&'static [(&'static str, Builtin)]];

/// The operators of a standard module, and which others it extends. [`Source::standard`] is for a name that is in a spec.
pub(crate) fn standard(name: &str) -> Option<Operators> {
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
            let more = used(&sources[i]);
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

/// The module that `name` is where it is at `place` in the text of the source `at`: one that comes with an `EXTENDS`, one
/// nested in the same file, or a file's.
pub(crate) fn find(sources: &[Source], by_name: &HashMap<String, usize>, at: usize, name: &str, place: u32) -> Option<(usize, ModuleId)> {
    let source = &sources[at];
    let here = || nested(&source.tree, name).map(|m| (at, m));
    let file = || by_name.get(name).map(|&i| (i, sources[i].tree.main_module()));
    source.inherited.get(&place).copied().or_else(here).or_else(file)
}

fn nested(tree: &Tree, name: &str) -> Option<ModuleId> {
    tree.module_ids().find(|&m| m != tree.main_module() && tree.text(tree[m].name) == name)
}

/// The names of the modules that a source's modules extend or instantiate, standard ones too, but not nested ones.
/// Those extended come first, and then, as SANY looks for them, those instantiated anywhere, in a `LET` too: a module's
/// before those of the modules nested in it.
fn used(source: &Source) -> Vec<&str> {
    let tree = &source.tree;
    let itself = tree.text(tree.module().name);
    let all = used_at(source).into_iter();
    all.filter(|m| source.read_too.contains(&m.from) || tree.text(*m) != itself).map(|m| tree.text(m)).collect()
}

/// Where those names are, and that of the file's own module where it is used in it.
fn used_at(source: &Source) -> Vec<lexer::Span> {
    let tree = &source.tree;
    let mut names: Vec<_> = tree.modules().iter().flat_map(|m| m.extends.iter().copied()).collect();
    names.sort_unstable_by_key(|m| m.from);
    let mut instanced: Vec<_> = tree.instances().iter().map(|i| i.module).collect();
    instanced.sort_unstable_by_key(|m| m.from);
    if tree.modules().len() > 1 {
        instanced.sort_by_cached_key(|m| inside(tree, m.from).map(|m| tree[m].name.from));
    }
    names.extend(instanced);
    let nested: HashSet<&str> = tree.module_ids().filter(|&m| m != tree.main_module()).map(|m| tree.text(tree[m].name)).collect();
    let is_file = |m: &lexer::Span| !source.inherited.contains_key(&m.from) && !nested.contains(tree.text(*m));
    names.retain(|m| source.read_too.contains(&m.from) || is_file(m));
    names
}

/// The module of this file with that name that is before the module `m`, in one that is around `m`.
fn before(tree: &Tree, name: &str, m: ModuleId) -> Option<ModuleId> {
    let at = tree[m].name.from;
    let around = |x: ModuleId| inside(tree, tree[x].name.from).is_some_and(|o| tree[o].name.from < at && at < tree[o].end);
    nested(tree, name).filter(|&x| tree[x].end < at && around(x))
}

/// The names of the modules that are directly in the one that a file is.
fn directly(tree: &Tree) -> impl Iterator<Item = String> {
    let inner = tree.module().units.iter().filter_map(|u| if let Unit::Module(i) = u { Some(*i) } else { None });
    inner.map(|i| tree.text(tree[i].name).to_owned())
}

/// The innermost module that the text at `place` is in.
pub(crate) fn inside(tree: &Tree, place: u32) -> Option<ModuleId> {
    // Nested ones come first.
    tree.module_ids().find(|&m| tree[m].name.from < place && place < tree[m].end)
}

/// The names of the modules that the file's or standard module `name` extends or instantiates.
fn used_by<'t>(sources: &'t [Source], by_name: &HashMap<String, usize>, name: &str) -> Vec<&'t str> {
    match by_name.get(name).map(|&i| &sources[i]).filter(|s| !s.own) {
        Some(s) => used(s),
        None => standard_names(name).1.to_vec(),
    }
}

/// The names of the modules of a spec in the order in which TLC goes through them: each after those that it uses.
pub(crate) fn in_order<'t>(sources: &'t [Source], by_name: &HashMap<String, usize>) -> Vec<&'t str> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    let mut todo = vec![(sources[0].tree.text(sources[0].tree.module().name), false)];
    while let Some((name, ready)) = todo.pop() {
        if ready {
            out.push(name);
        } else if seen.insert(name) {
            todo.push((name, true));
            todo.extend(used_by(sources, by_name, name).into_iter().rev().map(|m| (m, false)));
        }
    }
    out
}

/// Whether a spec's modules use the standard module `name`, or one of those that they use does.
pub(crate) fn uses(sources: &[Source], name: &str) -> bool {
    // What tlala has in place of a module's definitions isn't the spec's.
    let ours = |at| sources.iter().any(|s| s.code == Some(at));
    let mut all: Vec<&str> = sources.iter().enumerate().filter(|&(at, _)| !ours(at)).flat_map(|(_, s)| used(s)).collect();
    let mut at = 0;
    while at < all.len() {
        let more = standard_names(all[at]).1.iter().filter(|m| !all.contains(m)).copied().collect::<Vec<_>>();
        all.extend(more);
        at += 1;
    }
    all.contains(&name)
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

/// The error that the nested module `inner` has a name that is taken.
fn taken(source: &Source, inner: ModuleId, by: &str) -> LoadError {
    let tree = &source.tree;
    let name = tree[inner].name;
    let (line, col) = tree.place(name.from);
    let msg = format!("there is a module `{}` already: {by}", tree.text(name));
    LoadError::Wrong(source.path.clone(), ParseError { line, col, msg, unsupported: false })
}

/// Why SANY reads a file for a name that is a nested module's.
const BY_NAME: &str = "it comes with what a module before it extends, and SANY looks for a file of its name";

/// The error that the `EXTENDS` at `place` names a module of `other` that SANY doesn't find there.
fn far(source: &Source, place: u32, name: &str, other: &Source, why: &str) -> LoadError {
    let (line, col) = source.tree.place(place);
    let msg = format!("the module `{name}` in {} can't be seen here: {why}", other.path.display());
    LoadError::Wrong(source.path.clone(), ParseError { line, col, msg, unsupported: false })
}

/// Refuses a nested module with the name of a file's or a standard one that SANY is done with by then: it takes it for the
/// same one.
fn unlike_files(sources: &[Source], by_name: &HashMap<String, usize>) -> Result<(), LoadError> {
    let mut done = HashMap::new();
    for name in in_order(sources, by_name) {
        let Some(at) = by_name.get(name).copied() else {
            done.insert(name, "the standard module".to_owned());
            continue;
        };
        let tree = &sources[at].tree;
        for m in tree.module_ids().filter(|&m| m != tree.main_module()) {
            if let Some(by) = done.get(tree.text(tree[m].name)) {
                return Err(taken(&sources[at], m, by));
            }
        }
        done.insert(name, format!("that of {}", sources[at].path.display()));
    }
    Ok(())
}

/// Whether the file's or standard module `name` is `other`, or extends or instantiates it, itself or by way of others.
fn needs(sources: &[Source], by_name: &HashMap<String, usize>, name: &str, other: &str) -> bool {
    let mut seen = HashSet::new();
    let mut todo = vec![name];
    while let Some(name) = todo.pop() {
        if name == other {
            return true;
        }
        if seen.insert(name) {
            todo.extend(used_by(sources, by_name, name));
        }
    }
    false
}

/// Refuses a file that SANY reads only for its name ([`Loader::same_name`]) where that needs the one that asks for it. Any
/// other circle is found where the modules are gone through, but those go by the nested module and never see this file.
fn unlike_circles(sources: &[Source], by_name: &HashMap<String, usize>) -> Result<(), LoadError> {
    for source in sources.iter().filter(|s| !s.read_too.is_empty()) {
        let tree = &source.tree;
        let itself = tree.text(tree.module().name);
        for m in used_at(source).into_iter().filter(|m| source.read_too.contains(&m.from)) {
            let name = tree.text(m);
            if let Some(&(other, _)) = source.inherited.get(&m.from).filter(|_| needs(sources, by_name, name, itself)) {
                return Err(far(source, m.from, name, &sources[other], &format!("{BY_NAME}, which is in a circle with this one")));
            }
        }
    }
    Ok(())
}

/// Refuses a spec with the name of a standard module that it uses, itself or by way of others: SANY takes the spec for that
/// one, so it needs itself. With any other name that is found where the modules are gone through.
fn unlike_standard(sources: &[Source], by_name: &HashMap<String, usize>) -> Result<(), LoadError> {
    let spec = &sources[0];
    let tree = &spec.tree;
    let itself = tree.text(tree.module().name);
    if standard(itself).is_none() {
        return Ok(());
    }
    let Some(at) = used_at(spec).into_iter().find(|&m| needs(sources, by_name, tree.text(m), itself)) else { return Ok(()) };
    let (line, col) = tree.place(at.from);
    let msg = format!(
        "`{}` and this module extend or instantiate each other in a circle: this one is named like the standard module \
         `{itself}`, and is taken for it",
        tree.text(at)
    );
    Err(LoadError::Wrong(spec.path.clone(), ParseError { line, col, msg, unsupported: false }))
}

/// The spec in `path`, first, and every module it needs, by name: from the same folder, or else from the first
/// of the folders of `library` that has it, or else from further down in `path` itself.
pub(crate) fn load(path: &Path, name: Option<&str>, library: &[PathBuf]) -> Result<(Vec<Source>, HashMap<String, usize>), LoadError> {
    let main = bytes(path)?;
    let source = Source::new(path.to_owned(), read(path, name, main.clone())?, false);
    let by_name = HashMap::from([(source.tree.text(source.tree.module().name).to_owned(), 0)]);
    let mut l = Loader { path, main, library, sources: vec![source], by_name, resolved: HashSet::new(), gives: HashMap::new() };
    let mut at = 0;
    while at < l.sources.len() {
        l.resolve(at)?;
        let names: Vec<String> = used(&l.sources[at]).into_iter().filter(|n| standard(n).is_none()).map(str::to_owned).collect();
        for name in names {
            l.file(&name, at)?;
        }
        at += 1;
    }
    unlike_standard(&l.sources, &l.by_name)?;
    unlike_circles(&l.sources, &l.by_name)?;
    nested::check(&l.sources).map_err(|h| {
        let s = &l.sources[h.source];
        let (line, col) = s.tree.place(h.at);
        LoadError::Wrong(s.path.clone(), ParseError { line, col, msg: h.msg, unsupported: false })
    })?;
    unlike_files(&l.sources, &l.by_name)?;
    Ok((l.sources, l.by_name))
}

struct Loader<'a> {
    path: &'a Path,
    /// The bytes of the file `path`.
    main: Vec<u8>,
    library: &'a [PathBuf],
    sources: Vec<Source>,
    by_name: HashMap<String, usize>,
    /// The sources that [`Loader::resolve`] has been at.
    resolved: HashSet<usize>,
    /// The nested modules that come with an `EXTENDS` of each module, by its file's place and its number.
    gives: HashMap<(usize, u32), Rc<Scope>>,
}

impl Loader<'_> {
    /// Reads the module `name`, which the source `asks` uses, unless it is there, and gives its place.
    fn file(&mut self, name: &str, asks: usize) -> Result<usize, LoadError> {
        if let Some(&at) = self.by_name.get(name) {
            return Ok(at);
        }
        let path = self.path;
        let there = self.places(name).find(|f| f.exists());
        let source = if let Some(file) = there {
            let tree = read(&file, Some(name), bytes(&file)?)?;
            Source::new(file, tree, false)
        } else if let Some((text, own)) = bundled(name) {
            let path = PathBuf::from(format!("tlala's {name}.tla"));
            let tree = parser::parse(text, Some(name)).map_err(|e| LoadError::Wrong(path.clone(), e))?;
            Source::new(path, tree, own)
        } else if let Some(text) = later(&self.main, name) {
            Source::new(path.to_owned(), read(path, Some(name), text)?, false)
        } else {
            return Err(LoadError::Missing(name.to_owned(), self.sources[asks].path.clone()));
        };
        let at = self.sources.len();
        let own = source.own;
        self.by_name.insert(name.to_owned(), at);
        self.sources.push(source);
        // It has no name that a spec could use.
        if let Some(text) = code_for(name).filter(|_| !own) {
            let path = PathBuf::from(format!("tlala's {name}.tla"));
            let tree = parser::parse(text, Some(name)).map_err(|e| LoadError::Wrong(path.clone(), e))?;
            self.sources[at].code = Some(at + 1);
            self.sources.push(Source::new(path, tree, true));
        }
        Ok(at)
    }

    /// Reads the file that SANY reads for the `name` at `place` in the source `at`, which is that of a module nested in `other`.
    /// A standard one is always there.
    fn same_name(&mut self, at: usize, place: u32, name: &str, other: usize) -> Result<Option<usize>, LoadError> {
        if standard(name).is_some() {
            return Ok(None);
        }
        // What is nested in the spec isn't further down in its file.
        if !self.by_name.contains_key(name) && nested(&self.sources[0].tree, name).is_some() && !self.is_beside(name) {
            return Err(far(&self.sources[at], place, name, &self.sources[other], BY_NAME));
        }
        match self.file(name, at) {
            Err(LoadError::Missing(..)) => Err(far(&self.sources[at], place, name, &self.sources[other], BY_NAME)),
            file => file.map(Some),
        }
    }

    /// The places where a file with the module `name` can be.
    fn places(&self, name: &str) -> impl Iterator<Item = PathBuf> {
        let file = format!("{name}.tla");
        std::iter::once(self.path.with_file_name(&file)).chain(self.library.iter().map(move |dir| dir.join(&file)))
    }

    /// Whether there is a file with the module `name`, or tlala has its text.
    fn is_beside(&self, name: &str) -> bool {
        self.places(name).any(|f| f.exists()) || bundled(name).is_some()
    }

    /// Finds which of the names in the source `at` are of modules nested in those that it extends, which it reads first, as
    /// SANY does.
    ///
    /// When SANY decides which files to read, a name in an `EXTENDS` can be that of a module directly in a file that is named
    /// before it there, but not yet of one that comes with what that file extends. It reads a file of that name for it, which
    /// there must be, and then uses the nested one.
    fn resolve(&mut self, at: usize) -> Result<(), LoadError> {
        if !self.resolved.insert(at) {
            return Ok(());
        }
        let tree = &self.sources[at].tree;
        // As they are in the text: each after the one that it is nested in, and after those before it.
        let mut modules: Vec<ModuleId> = tree.module_ids().collect();
        modules.sort_unstable_by_key(|&m| tree[m].name.from);
        let mut around: HashMap<u32, Rc<Scope>> = HashMap::new();
        let mut scopes: HashMap<u32, Rc<Scope>> = HashMap::new();
        for m in modules {
            let tree = &self.sources[at].tree;
            let extends: Vec<(u32, String)> = tree[m].extends.iter().map(|&e| (e.from, tree.text(e).to_owned())).collect();
            let outer = around.remove(&m.number().get()).unwrap_or_default();
            let mut extended = Scope::new();
            // The names in `extended` that SANY has found by the time it gets to the next name.
            let mut found: HashSet<String> = HashSet::new();
            for (place, name) in extends {
                let of = if let Some(&of) = extended.get(&name).or_else(|| outer.get(&name)) {
                    self.sources[at].inherited.insert(place, of);
                    // What SANY has for the name by then may be another module, and it goes on with what is in that.
                    if let Some(other) = before(&self.sources[at].tree, &name, m) {
                        found.extend(self.gives.get(&(at, other.number().get())).iter().flat_map(|g| g.keys().cloned()));
                    } else if !found.contains(&name) && !outer.contains_key(&name) {
                        if let Some(file) = self.same_name(at, place, &name, of.0)? {
                            found.extend(directly(&self.sources[file].tree));
                        }
                        self.sources[at].read_too.insert(place);
                    }
                    of
                } else if let Some(here) = nested(&self.sources[at].tree, &name) {
                    (at, here)
                } else if standard(&name).is_some() {
                    continue;
                } else {
                    let file = self.file(&name, at)?;
                    self.resolve(file)?;
                    (file, self.sources[file].tree.main_module())
                };
                let tree = &self.sources[of.0].tree;
                let is_file = of.1 == tree.main_module();
                if is_file {
                    found.extend(directly(tree));
                }
                // One that extends itself has nothing yet: it is refused later.
                for (name, &of) in self.gives.get(&(of.0, of.1.number().get())).iter().flat_map(|g| g.iter()) {
                    extended.entry(name.clone()).or_insert(of);
                    // SANY may have been through a nested one and what that extends, or not yet: it is taken either way.
                    if !is_file {
                        found.insert(name.clone());
                    }
                }
            }
            let mut seen = extended.clone();
            for (name, &of) in outer.iter() {
                seen.entry(name.clone()).or_insert(of);
            }
            let seen = Rc::new(seen);
            let source = &self.sources[at];
            let tree = &source.tree;
            for unit in &tree[m].units {
                let Unit::Module(inner) = unit else { continue };
                let name = tree.text(tree[*inner].name);
                if let Some(&(other, _)) = seen.get(name) {
                    return Err(taken(
                        source,
                        *inner,
                        &format!("one that comes with `EXTENDS`, in {}", self.sources[other].path.display()),
                    ));
                }
                extended.insert(name.to_owned(), (at, *inner));
                around.insert(inner.number().get(), seen.clone());
            }
            scopes.insert(m.number().get(), seen);
            self.gives.insert((at, m.number().get()), Rc::new(extended));
        }
        if scopes.values().all(|s| s.is_empty()) {
            return Ok(());
        }
        let source = &mut self.sources[at];
        let tree = &source.tree;
        for name in tree.instances().iter().map(|i| i.module) {
            let seen = inside(tree, name.from).and_then(|m| scopes.get(&m.number().get()));
            if let Some(&of) = seen.and_then(|s| s.get(tree.text(name))) {
                source.inherited.insert(name.from, of);
            }
        }
        Ok(())
    }
}
