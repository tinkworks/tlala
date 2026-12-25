//! The modules of a spec: the files it extends and instantiates, and the standard modules, whose operators
//! are part of tlala.

use crate::ast::{Expr, Tree, Unit};
use crate::lexer::decoded;
use crate::parser::{self, ParseError};
use crate::program::{Arith, Lib};
use std::collections::HashMap;
use std::path::{Path, PathBuf};

/// A module's text, parsed, and the file it is from.
pub(crate) struct Source {
    pub(crate) path: PathBuf,
    pub(crate) tree: Tree,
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
    Lib(Lib),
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

/// The names of the modules that a tree's modules extend or instantiate.
fn wanted(tree: &Tree) -> Vec<&str> {
    let mut names = Vec::new();
    for module in tree.modules() {
        names.extend(module.extends.iter().map(|&m| tree.text(m)));
        for unit in &module.units {
            match unit {
                Unit::Instance { instance, .. } => names.push(tree.text(tree[*instance].module)),
                Unit::Def(d) => {
                    if let Expr::Instance(i) = tree[tree[*d].body] {
                        names.push(tree.text(tree[i].module));
                    }
                }
                _ => {}
            }
        }
    }
    let nested: Vec<&str> = tree.modules().iter().map(|m| tree.text(m.name)).collect();
    names.retain(|n| standard(n).is_none() && !nested.contains(n));
    names
}

fn read(path: &Path, name: Option<&str>) -> Result<Tree, LoadError> {
    let src = decoded(std::fs::read(path).map_err(|e| LoadError::Unreadable(path.to_owned(), e))?);
    parser::parse(&src, name).map_err(|e| LoadError::Wrong(path.to_owned(), e))
}

/// The spec in `path`, first, and every module it needs from the same folder, by name.
pub(crate) fn load(path: &Path, name: Option<&str>) -> Result<(Vec<Source>, HashMap<String, usize>), LoadError> {
    let mut sources = vec![Source { path: path.to_owned(), tree: read(path, name)? }];
    let mut by_name = HashMap::new();
    by_name.insert(sources[0].tree.text(sources[0].tree.module().name).to_owned(), 0);
    let mut at = 0;
    while at < sources.len() {
        let names: Vec<String> = wanted(&sources[at].tree).into_iter().map(str::to_owned).collect();
        for name in names {
            if by_name.contains_key(&name) {
                continue;
            }
            let file = path.with_file_name(format!("{name}.tla"));
            if !file.exists() {
                return Err(LoadError::Missing(name, sources[at].path.clone()));
            }
            let tree = read(&file, Some(&name))?;
            by_name.insert(name, sources.len());
            sources.push(Source { path: file, tree });
        }
        at += 1;
    }
    Ok((sources, by_name))
}
