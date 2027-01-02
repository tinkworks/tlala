//! What each name stands for, and whether it may stand there: SANY's checks once a text is read. A name must be
//! known where it is used, an operator takes as many arguments as it was defined with, and an expression's level (a
//! constant, a state, a step or a temporal formula) must be one that what is around it takes: there is no `x''`, and no
//! `[]P` of a step but `[][A]_v`. It looks at all definitions, used or not.
//!
//! The levels are worked out as SANY does, so that it refuses the same specs. Where a definition takes parameters
//! its level depends on theirs, so with it goes what it asks of them ([`Op`]). What isn't known here, as what a module has
//! that tlala knows only by name, is taken for right ([`Symbol::Open`]).
//!
//! [`parts`] finds what `Op!1` is, and [`proofs`] looks at proofs.

mod parts;
mod proofs;

use crate::ast::{AssumeId, Assumption, Bound, BoundId, Decl, DefId, Expr, ExprId, Id, InstanceId, LetPart, List, ModuleId, Tree, Unit};
use crate::lexer::Tok;
use crate::modules::{Source, standard};
use crate::names::Wrong;
use crate::parser;
use parts::{Body, Form, Known, Layer, Of, Picked, Want};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

pub(crate) const CONSTANT: u8 = 0;
pub(crate) const STATE: u8 = 1;
const STEP: u8 = 2;
pub(crate) const TEMPORAL: u8 = 3;
/// What is nested deeper isn't looked at.
const DEEPEST: usize = 10_000;

/// The number of a symbol.
type Sym = u32;
/// The position of an argument.
type Pos = u32;

/// What is known of an expression.
#[derive(Clone, Default, PartialEq)]
struct Info {
    level: u8,
    /// The parameters and declared names whose level is in this one's.
    from: BTreeSet<Sym>,
    /// The highest level that such a name may be given.
    most: BTreeMap<Sym, u8>,
    /// The level that an argument of a parameter that is an operator must be allowed to have.
    takes: BTreeMap<(Sym, Pos), u8>,
    /// The names whose level is in an argument of such a parameter.
    within: BTreeSet<(Sym, Pos, Sym)>,
    /// All names in it, and those that can't be replaced by something equal, as they are in a `'` or an `ENABLED`.
    all: BTreeSet<Sym>,
    fixed: BTreeSet<Sym>,
}

fn at_most<K: Ord>(all: &mut BTreeMap<K, u8>, key: K, level: u8) {
    all.entry(key).and_modify(|l| *l = level.min(*l)).or_insert(level);
}

fn at_least<K: Ord>(all: &mut BTreeMap<K, u8>, key: K, level: u8) {
    all.entry(key).and_modify(|l| *l = level.max(*l)).or_insert(level);
}

impl Info {
    fn of_level(level: u8) -> Self {
        Self { level, ..Self::default() }
    }

    /// Takes what `other` asks of the names in it, but not its level.
    fn asks(&mut self, other: &Self) {
        other.most.iter().for_each(|(&s, &l)| at_most(&mut self.most, s, l));
        other.takes.iter().for_each(|(&k, &l)| at_least(&mut self.takes, k, l));
        self.within.extend(&other.within);
    }

    fn names(&mut self, other: &Self) {
        self.all.extend(&other.all);
        self.fixed.extend(&other.fixed);
    }

    fn leveled(&mut self, other: &Self) {
        self.level = self.level.max(other.level);
        self.from.extend(&other.from);
    }

    /// Leaves out what is bound here.
    fn without(&mut self, bound: &[Sym]) {
        for s in bound {
            self.from.remove(s);
            self.most.remove(s);
            self.all.remove(s);
            self.fixed.remove(s);
        }
        if !bound.is_empty() {
            self.within.retain(|w| !bound.contains(&w.2));
        }
    }
}

/// A definition.
#[derive(Clone)]
struct Op {
    params: Vec<(Sym, u32)>,
    /// What is in it but for the parameters.
    info: Info,
    /// The same with them: an instance's operators are made of this.
    body: Info,
    /// For each argument, the highest level it may have, whether its level counts, and whether it may be replaced by
    /// something equal.
    most: Vec<u8>,
    counts: Vec<bool>,
    free: Vec<bool>,
    /// What it says, for those that have parts.
    of: Body,
    /// For `f[x \in S, y \in T] == ...`, how many arguments it takes. As in SANY, `<<x, y>>` is one.
    binds: Option<usize>,
    /// Whether it is a theorem or an assumption of an instance, of which SANY asks less.
    fact: bool,
}

impl Op {
    fn new(params: Vec<(Sym, u32)>, body: Info) -> Self {
        let mut info = body.clone();
        let own: Vec<Sym> = params.iter().map(|p| p.0).collect();
        let most = own.iter().map(|s| body.most.get(s).copied().unwrap_or(TEMPORAL)).collect();
        let counts = own.iter().map(|s| body.from.contains(s)).collect();
        let free = own.iter().map(|s| !body.fixed.contains(s)).collect();
        for s in &own {
            info.from.remove(s);
            info.most.remove(s);
            info.all.remove(s);
            info.fixed.remove(s);
        }
        info.takes.retain(|k, _| !own.contains(&k.0));
        info.within.retain(|w| !own.contains(&w.0) || !own.contains(&w.2));
        Self { params, info, body, most, counts, free, of: Body::unknown(), binds: None, fact: false }
    }

    /// The level that argument `k` of the operator given for argument `i` must be allowed to have.
    fn takes(&self, i: usize, k: Pos) -> u8 {
        self.body.takes.get(&(self.params[i].0, k)).copied().unwrap_or(CONSTANT)
    }

    /// Whether argument `j` is in argument `k` of the operator given for argument `i`.
    fn within(&self, i: usize, j: usize, k: Pos) -> bool {
        self.body.within.contains(&(self.params[i].0, k, self.params[j].0))
    }

    fn position(&self, s: Sym) -> Option<usize> {
        self.params.iter().position(|p| p.0 == s)
    }
}

#[derive(Clone)]
enum Symbol {
    /// Declared, a parameter, or bound: its level, and how many arguments it takes.
    Declared {
        level: u8,
        arity: u32,
        is: Is,
    },
    Op(Rc<Op>),
    /// `I == INSTANCE M`: only what it has is an operator.
    Instance {
        arity: u32,
        /// Whether `M` may have names that tlala doesn't know ([`Has::open`]).
        open: bool,
    },
    /// The name of a step that says nothing: one that defines, or one that only uses, hides or has an instance.
    Step {
        defines: bool,
    },
    /// Nothing is known of it, so nothing about it is wrong.
    Open,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Is {
    Constant,
    Variable,
    Param,
    /// What an `ASSUME NEW` declares that isn't a constant.
    New,
}

/// An argument: an expression, or an operator.
#[derive(Clone)]
struct Arg {
    info: Info,
    op: Option<Given>,
}

impl Arg {
    /// SANY takes all names in an operator along, but not that some of them are in a `'` or an `ENABLED`.
    fn operator(op: Rc<Op>) -> Self {
        Self { info: Info { fixed: BTreeSet::new(), ..op.info.clone() }, op: Some(Given::Op(op)) }
    }
}

#[derive(Clone)]
enum Given {
    Op(Rc<Op>),
    Param(Sym),
    Open,
}

/// A name, and how many arguments it takes.
type Declared = (Rc<str>, Sym, u32);

/// What a module has for those that use it.
#[derive(Default)]
struct Has {
    names: Vec<(Rc<str>, Sym)>,
    declared: Vec<Declared>,
    /// What it asks of its own names, for its instances.
    asks: Info,
    /// Whether nothing in it reads a variable.
    constant: bool,
    /// Whether it has names from a module that tlala knows only by name.
    open: bool,
}

type Out<T> = Result<T, Wrong>;

/// What the operators of the standard modules ask of their arguments: these have the levels of TLC's modules.
const STANDARD: &[(&str, &str)] = &[
    (
        "Naturals",
        "Nat == {}\na + b == {a, b}\na - b == {a, b}\na * b == TRUE\na ^ b == {a, b}\na < b == {a, b}\na > b == {a, b}\n\
         a <= b == {a, b}\na >= b == {a, b}\na % b == {a, b}\na \\div b == {a, b}\na .. b == {a, b}",
    ),
    ("Integers", "Int == {}\n-. a == {a}"),
    (
        "Sequences",
        "Seq(S) == {S}\nLen(s) == {s}\ns \\o t == {s, t}\nAppend(s, e) == {s, e}\nHead(s) == {s}\nTail(s) == {s}\n\
         SubSeq(s, m, n) == {s, m, n}\nSelectSeq(s, Test(_)) == {s, Test(s)}",
    ),
    ("FiniteSets", "IsFiniteSet(S) == {S}\nCardinality(S) == {S}"),
    (
        "TLC",
        "Print(out, val) == val\nPrintT(out) == TRUE\nAssert(val, out) == {val}\nJavaTime == 0\nTLCGet(i) == TRUE\n\
         TLCSet(i, v) == TRUE\nd :> e == [x \\in {d} |-> e]\nf @@ g == {f, g}\nPermutations(S) == {S}\n\
         SortSeq(s, Op(_, _)) == {s, Op(s, s)}\nRandomElement(s) == {s}\nAny == {}\nToString(v) == {v}\nTLCEval(v) == v",
    ),
];

/// Checks every module.
pub(crate) fn check(sources: &[Source], by_name: &HashMap<String, usize>) -> Out<()> {
    checked(sources, by_name, |_| ())
}

/// A name, and if it is an operator how many arguments it takes and its level without them. Of one that takes an operator, or is of a
/// module that is known only by name, nothing is said.
pub(crate) type Named = (String, Option<(usize, u8)>);

/// The names that the spec has in the end, its own and those of other modules.
pub(crate) fn names(sources: &[Source], by_name: &HashMap<String, usize>) -> Out<Vec<Named>> {
    checked(sources, by_name, |c| {
        let has = &c.modules[&(0, c.trees[0].main_module().number().get())];
        let defined = has.names.iter().map(|(name, s)| {
            let op = if let Symbol::Op(op) = &c.symbols[*s as usize] { Some(op) } else { None };
            let op = op.filter(|op| op.params.iter().all(|p| p.1 == 0));
            (name.to_string(), op.map(|op| (op.params.len(), op.info.level)))
        });
        defined.chain(has.declared.iter().map(|d| (d.0.to_string(), None))).collect()
    })
}

fn checked<T>(sources: &[Source], by_name: &HashMap<String, usize>, then: impl FnOnce(&Checker<'_>) -> T) -> Out<T> {
    let known: Vec<(&str, Tree)> = STANDARD
        .iter()
        .map(|&(name, text)| {
            let text = format!("---- MODULE {name} ----\n{text}\n====\n");
            (name, parser::parse(text.into_bytes(), None).unwrap_or_else(|e| panic!("{name}:{}:{}: {}", e.line, e.col, e.msg)))
        })
        .collect();
    let mut trees: Vec<&Tree> = sources.iter().map(|s| &s.tree).collect();
    trees.extend(known.iter().map(|k| &k.1));
    let kept_parts = Known::needed(&trees);
    let standard = known.iter().enumerate().map(|(i, k)| (k.0, sources.len() + i)).collect();
    let mut c = Checker {
        trees,
        sources,
        by_name,
        standard,
        modules: HashMap::new(),
        busy: HashSet::new(),
        symbols: vec![Symbol::Open],
        instances: 0,
        facts: HashSet::new(),
        unnamed: HashSet::new(),
        local: HashSet::new(),
        names: HashMap::new(),
        around: HashMap::new(),
        tree: 0,
        open: false,
        at_sign: Vec::new(),
        depth: 0,
        floor: None,
        kept: HashMap::new(),
        module_asks: Info::default(),
        known: kept_parts,
        new: HashSet::new(),
        reachable: HashMap::new(),
        free: HashSet::new(),
        proof_level: -1,
        loaded: HashSet::new(),
    };
    c.loaded = c.loaded();
    (0..sources.len()).try_for_each(|i| c.file(i, 0).map(drop))?;
    Ok(then(&c))
}

type Names = HashMap<Rc<str>, Sym>;
/// The names that a definition gives: its own, and for an instance those of what is in it.
type Made = Vec<(Rc<str>, Sym)>;
/// A `RECURSIVE` declaration, by where it is in memory: an operator's symbol has no place in the text.
type Declaration = *const Decl;

struct Checker<'t> {
    trees: Vec<&'t Tree>,
    /// The spec's, which are the first of the trees.
    sources: &'t [Source],
    by_name: &'t HashMap<String, usize>,
    standard: HashMap<&'static str, usize>,
    modules: HashMap<(usize, u32), Rc<Has>>,
    busy: HashSet<usize>,
    symbols: Vec<Symbol>,
    instances: u32,
    /// The names of assumptions and theorems.
    facts: HashSet<Sym>,
    /// What unnamed instances have from their modules. Of an instance there SANY has what that has, not its name.
    unnamed: HashSet<Sym>,
    /// What a module has for itself.
    local: HashSet<Sym>,
    /// What is in scope, in the tree that is looked at.
    names: Names,
    /// What was in scope where the nested module that is looked at starts.
    around: Names,
    tree: usize,
    /// Whether a name that isn't known may be from a module that tlala knows only by name.
    open: bool,
    /// What `@` stands for, the innermost last.
    at_sign: Vec<Info>,
    depth: usize,
    /// While definitions that may use each other are looked at: what any of them may have by way of another.
    floor: Option<Floor>,
    /// What was found of a `RECURSIVE` operator the first time.
    kept: HashMap<Declaration, Rc<Op>>,
    /// What the instances in the module that is looked at ask.
    module_asks: Info,
    /// What parts of definitions are, if the spec takes one.
    known: Option<Known>,
    /// What an `ASSUME NEW` declares.
    new: HashSet<Sym>,
    /// Whether the parts of a named `ASSUME` after a `NEW` may be taken where the walk is.
    reachable: HashMap<(usize, u32), bool>,
    /// Those of modules that declare nothing: an instance has them as they are.
    free: HashSet<Sym>,
    /// The level of the steps of the proof that is looked at.
    proof_level: i64,
    /// The modules that a proof may name.
    loaded: HashSet<String>,
}

/// The least that each definition of a recursive section has, and what its operators had when looked at first.
#[derive(Clone, Default)]
struct Floor {
    least: Info,
    found: Info,
    /// Whether this is the second time.
    again: bool,
    /// The symbols of what is bound in it, the same both times.
    bound: HashMap<Place, Sym>,
    /// The definitions that are looked at once: those in a `LET` with no `RECURSIVE` operator still to be defined.
    once: HashMap<(usize, u32), Made>,
    /// The same for each `LAMBDA`.
    lambdas: HashMap<(usize, u32), Rc<Op>>,
}

/// Where a name is bound: its tree, what binds it, and which of those that binds it is.
type Place = (usize, Binder, usize);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Binder {
    Def(u32),
    Function(u32),
    Expr(u32),
}

/// The highest level that the arguments of a part of the language may have, whether theirs count, and its own.
struct Part {
    name: &'static str,
    level: u8,
    most: &'static [u8],
    counts: bool,
}

const VALUES: &[u8] = &[STEP];
const ANY: &[u8] = &[TEMPORAL];

const fn part(name: &'static str, level: u8, most: &'static [u8], counts: bool) -> Part {
    Part { name, level, most, counts }
}

/// Whether a name is a step's: `<1>2`.
fn is_step(name: &str) -> bool {
    name.starts_with('<') && name.len() > 3 && name.contains('>')
}

/// What the language has for an operator's symbol, and how many arguments it takes.
fn language(op: Tok) -> Option<(Part, u32)> {
    Some(match op {
        Tok::Eq | Tok::Ne | Tok::In | Tok::NotIn | Tok::Cup | Tok::Cap | Tok::SubsetEq | Tok::Setminus | Tok::Times => {
            (part(op.text(), CONSTANT, &[STEP], true), 2)
        }
        Tok::Implies | Tok::Iff | Tok::And | Tok::Or => (part(op.text(), CONSTANT, &[TEMPORAL], true), 2),
        Tok::Not => (part("~", CONSTANT, &[TEMPORAL], true), 1),
        Tok::LeadsTo | Tok::PlusArrow => (part(op.text(), TEMPORAL, &[TEMPORAL], false), 2),
        Tok::Cdot => (part(op.text(), STEP, &[STEP], false), 2),
        Tok::Subset | Tok::Union | Tok::Domain => (part(op.text(), CONSTANT, &[STEP], true), 1),
        Tok::Enabled => (part("ENABLED", STATE, &[STEP], false), 1),
        Tok::Unchanged => (part("UNCHANGED", STEP, &[STATE], false), 1),
        Tok::Prime => (part("'", STEP, &[STATE], false), 1),
        Tok::Always | Tok::Eventually => (part(op.text(), TEMPORAL, &[TEMPORAL], false), 1),
        _ => return None,
    })
}

fn called(level: u8) -> &'static str {
    match level {
        CONSTANT => "a constant",
        STATE => "a state",
        STEP => "a step (it has a prime)",
        _ => "a temporal formula",
    }
}

fn taken(level: u8) -> &'static str {
    match level {
        CONSTANT => "only a constant",
        STATE => "nothing with a prime or a temporal operator",
        _ => "no temporal formula",
    }
}

fn arguments(n: usize) -> String {
    match n {
        0 => "no arguments".to_owned(),
        1 => "one argument".to_owned(),
        _ => format!("{n} arguments"),
    }
}

impl<'t> Checker<'t> {
    fn t(&self) -> &'t Tree {
        self.trees[self.tree]
    }

    fn wrong<T>(&self, at: u32, msg: String) -> Out<T> {
        Err(Wrong { source: self.tree, at, msg })
    }

    fn symbol(&mut self, s: Symbol) -> Sym {
        self.symbols.push(s);
        crate::lexer::small(self.symbols.len() - 1)
    }

    /// Puts a name in scope, and gives what it stood for.
    fn give(&mut self, name: &str, s: Sym) -> (Rc<str>, Option<Sym>) {
        let name: Rc<str> = name.into();
        let before = self.names.insert(name.clone(), s);
        (name, before)
    }

    fn take_back(&mut self, given: Vec<(Rc<str>, Option<Sym>)>) {
        for (name, before) in given.into_iter().rev() {
            match before {
                Some(s) => _ = self.names.insert(name, s),
                None => _ = self.names.remove(&name),
            }
        }
    }

    /// The module of a file or a standard one, which is used at `at`.
    fn file(&mut self, source: usize, at: u32) -> Out<Rc<Has>> {
        let main = self.trees[source].main_module();
        if let Some(m) = self.modules.get(&(source, main.number().get())) {
            return Ok(m.clone());
        }
        if !self.busy.insert(source) {
            let tree = self.trees[source];
            let name = tree.text(tree[main].name);
            return self.wrong(at, format!("`{name}` and this module extend or instantiate each other in a circle"));
        }
        let (names, around) = (std::mem::take(&mut self.names), std::mem::take(&mut self.around));
        let (tree, open) = (std::mem::replace(&mut self.tree, source), std::mem::take(&mut self.open));
        let floor = self.floor.take();
        let made = self.module(main);
        (self.names, self.around, self.tree, self.open, self.floor) = (names, around, tree, open, floor);
        self.busy.remove(&source);
        made
    }

    /// The module `name` stands for in the tree that is looked at, where it is at `at`.
    fn named(&mut self, name: &str, at: u32) -> Out<Rc<Has>> {
        // The trees after the spec's are of standard modules, which extend none.
        if self.sources.get(self.tree).map_or_else(|| standard(name), |s| s.standard(name, at)).is_some() {
            return match self.standard.get(name) {
                Some(&i) => {
                    let own = self.file(i, at)?;
                    if name != "Integers" {
                        return Ok(own);
                    }
                    let mut names = self.named("Naturals", at)?.names.clone();
                    names.extend(own.names.iter().cloned());
                    Ok(Rc::new(Has { names, constant: true, ..Has::default() }))
                }
                // Its operators are only for proofs.
                None => Ok(Rc::new(Has { open: true, constant: true, ..Has::default() })),
            };
        }
        if let Some((source, m)) = self.sources.get(self.tree).and_then(|s| s.inherited(at)) {
            let key = (source, m.number().get());
            // One of this file's own comes before, and this file isn't done yet.
            if !self.modules.contains_key(&key) {
                self.file(source, at)?;
            }
            if let Some(m) = self.modules.get(&key) {
                return Ok(m.clone());
            }
        }
        let t = self.t();
        let nested = t.module_ids().filter(|&m| m != t.main_module() && t.text(t[m].name) == name);
        if let Some(m) = nested.into_iter().find_map(|m| self.modules.get(&(self.tree, m.number().get()))) {
            return Ok(m.clone());
        }
        match self.by_name.get(name) {
            Some(&i) => self.file(i, at),
            None => Ok(Rc::new(Has { open: true, ..Has::default() })),
        }
    }

    fn module(&mut self, id: ModuleId) -> Out<Rc<Has>> {
        let t = self.t();
        let m = &t[id];
        let mut given = Has { constant: true, ..Has::default() };
        let before = std::mem::take(&mut self.module_asks);
        for &e in &m.extends {
            let from = self.named(t.text(e), e.from)?;
            self.import(&from.names);
            for d in &from.declared {
                self.names.entry(d.0.clone()).or_insert(d.1);
                if !given.declared.iter().any(|o| o.1 == d.1) {
                    given.declared.push(d.clone());
                }
            }
            given.names.extend(from.names.iter().cloned());
            given.constant &= from.constant;
            given.asks.asks(&from.asks);
            self.open |= from.open;
        }
        let mut at = 0;
        while at < m.units.len() {
            let Unit::Recursive(_) = &m.units[at] else {
                self.unit(&m.units[at], &mut given)?;
                at += 1;
                continue;
            };
            // Up to where all that is declared is defined.
            let mut waiting = HashSet::new();
            let mut end = at;
            while end < m.units.len() && (end == at || !waiting.is_empty()) {
                match &m.units[end] {
                    Unit::Recursive(all) => waiting.extend(all.iter().map(|d| t.name(d.name))),
                    Unit::Def(d) => _ = waiting.remove(t.name(t[*d].name)),
                    _ => {}
                }
                end += 1;
            }
            self.floor = Some(Floor::default());
            for u in &m.units[at..end] {
                self.unit(u, &mut Has::default())?;
            }
            self.again();
            for u in &m.units[at..end] {
                self.unit(u, &mut given)?;
            }
            self.floor = None;
            at = end;
        }
        let asks = std::mem::replace(&mut self.module_asks, before);
        given.asks.asks(&asks);
        given.constant &= !given.declared.iter().any(|d| matches!(self.symbols[d.1 as usize], Symbol::Declared { is: Is::Variable, .. }));
        if !given.constant {
            for d in &given.declared {
                if let Symbol::Declared { is: Is::Constant, .. } = self.symbols[d.1 as usize] {
                    given.asks.most.insert(d.1, CONSTANT);
                }
            }
        }
        given.open = self.open;
        given.names = self.firsts(std::mem::take(&mut given.names));
        if given.declared.is_empty() {
            self.free.extend(given.names.iter().map(|n| n.1));
        }
        let given = Rc::new(given);
        self.modules.insert((self.tree, id.number().get()), given.clone());
        Ok(given)
    }

    /// The second time a recursive section is looked at, each definition has at least what any had the first time.
    fn again(&mut self) {
        if let Some(f) = &mut self.floor {
            f.least = std::mem::take(&mut f.found);
            f.again = true;
        }
    }

    fn import(&mut self, names: &[(Rc<str>, Sym)]) {
        for (name, s) in names {
            if self.names.get(name).is_none_or(|&old| self.leaves(old, *s)) {
                self.names.insert(name.clone(), *s);
            }
        }
    }

    /// Whether `s` is an instance that an unnamed one has from its module.
    fn is_unnamed(&self, s: Sym) -> bool {
        self.unnamed.contains(&s) && matches!(self.symbols[s as usize], Symbol::Instance { .. })
    }

    /// Whether `old` leaves its name to `new`, though it had it first.
    fn leaves(&self, old: Sym, new: Sym) -> bool {
        self.is_unnamed(old) && !self.is_unnamed(new)
    }

    /// What counts of all that a module gives, by name.
    fn firsts(&self, names: Made) -> Made {
        let mut places: HashMap<Rc<str>, usize> = HashMap::new();
        let mut all: Made = Vec::new();
        for (name, s) in names {
            match places.get(&name) {
                Some(&i) if self.leaves(all[i].1, s) => all[i].1 = s,
                Some(_) => {}
                None => {
                    places.insert(name.clone(), all.len());
                    all.push((name, s));
                }
            }
        }
        all
    }

    /// What unnamed instances, or the modules around this one, have under the name `name` of what the instance `own` has:
    /// that was first.
    fn first(&self, own: &str, name: &str) -> Option<Sym> {
        self.names.get(name).copied().filter(|s| name != own && (self.unnamed.contains(s) || self.around.get(name) == Some(s)))
    }

    fn unit(&mut self, unit: &'t Unit, given: &mut Has) -> Out<()> {
        let t = self.t();
        match unit {
            Unit::Constants(all) => {
                for d in all {
                    self.declare(t.name(d.name), 0, d.arity, Is::Constant, given);
                }
            }
            Unit::Variables(all) => all.iter().for_each(|&v| self.declare(t.text(v), STATE, 0, Is::Variable, given)),
            Unit::Recursive(all) => all.iter().for_each(|d| _ = self.recursive(d)),
            Unit::Def(d) => {
                let def = &t[*d];
                let name = t.name(def.name);
                let made = self.def(*d)?;
                if let Expr::Instance(i) = t[def.body] {
                    self.agrees(&made, t[i].module.from)?;
                    // One around a nested module may have its name, but not with another number of arguments.
                    if let Some(&old) = self.around.get(name).filter(|&&s| !self.is_unnamed(s))
                        && let Symbol::Instance { arity, .. } = self.symbols[old as usize]
                        && arity as usize != def.params.len()
                    {
                        return self.wrong(
                            t[i].module.from,
                            format!("`{name}` takes {}, and here are {}", arguments(arity as usize), def.params.len()),
                        );
                    }
                }
                for (name, s) in made {
                    if let Symbol::Op(op) = &self.symbols[s as usize] {
                        given.constant &= op.body.level == CONSTANT;
                        given.asks.asks(&op.info);
                    }
                    let first = self.first(t.name(def.name), &name);
                    if def.local {
                        self.local.insert(s);
                    } else if first.is_none_or(|f| !self.local.contains(&f) && self.around.get(&name) != Some(&f)) {
                        given.names.push((name.clone(), s));
                    }
                    if first.is_none() {
                        self.names.insert(name, s);
                    }
                }
                debug_assert!(self.names.contains_key(name), "{name} is given");
            }
            Unit::Assume(name, e) => {
                let info = self.expr(*e)?;
                if info.level != CONSTANT {
                    return self.wrong(t.at(*e), format!("an assumption is about constants, and this is {}", called(info.level)));
                }
                given.asks.asks(&info);
                info.from.iter().for_each(|&s| at_most(&mut given.asks.most, s, STEP));
                if let Some(n) = name {
                    self.fact(t.text(*n), info, Of::Expr(self.tree, *e), given);
                }
            }
            Unit::Theorem(theorem) => self.theorem(theorem.name, theorem.stmt, theorem.proof.as_ref(), given)?,
            Unit::Instance { local, instance } => {
                let names = self.instance(*instance, &[], None)?;
                self.agrees(&names, t[*instance].module.from)?;
                self.unnamed.extend(names.iter().map(|n| n.1));
                self.import(&names);
                for (_, s) in &names {
                    if let Symbol::Op(op) = &self.symbols[*s as usize] {
                        given.constant &= op.body.level == CONSTANT;
                        given.asks.asks(&op.info);
                    }
                }
                if *local {
                    self.local.extend(names.iter().map(|n| n.1));
                } else {
                    // What only this module has, or what is around it where it starts, comes before what has the same name
                    // here, but for an instance's own.
                    let hidden = |n: &str| {
                        self.names.get(n).is_some_and(|s| self.local.contains(s))
                            || self.around.get(n).is_some_and(|&s| !self.is_unnamed(s))
                    };
                    given.names.extend(names.into_iter().filter(|(n, s)| self.is_unnamed(*s) || !hidden(n)));
                }
            }
            Unit::Module(inner) => {
                let around = std::mem::replace(&mut self.around, self.names.clone());
                let (open, floor) = (self.open, self.floor.take());
                let made = self.module(*inner);
                self.names = std::mem::replace(&mut self.around, around);
                (self.open, self.floor) = (open, floor);
                made?;
            }
            Unit::Use(facts) => _ = self.used(facts)?,
        }
        Ok(())
    }

    fn declare(&mut self, name: &str, level: u8, arity: u32, is: Is, given: &mut Has) {
        // Said twice, it is still one.
        if let Some(&s) = self.names.get(name)
            && matches!(self.symbols[s as usize], Symbol::Declared { .. })
        {
            return;
        }
        let s = self.symbol(Symbol::Declared { level, arity, is });
        let (name, _) = self.give(name, s);
        given.declared.push((name, s, arity));
    }

    /// The name of an assumption or a theorem, which stands for what it says.
    fn fact(&mut self, name: &str, info: Info, of: Of, given: &mut Has) {
        let mut op = Op::new(Vec::new(), info);
        op.of = Body::new(of);
        let s = self.symbol(Symbol::Op(Rc::new(op)));
        self.facts.insert(s);
        let (name, _) = self.give(name, s);
        given.names.push((name, s));
    }

    /// Whether what an instance gives may stand beside what has the same name here: SANY takes another of the same
    /// kind with as many arguments, and nothing else.
    fn agrees(&self, names: &[(Rc<str>, Sym)], at: u32) -> Out<()> {
        for (name, s) in names {
            let Some(&old) = self.names.get(name).filter(|&&s| !self.is_unnamed(s)) else { continue };
            // An instance doesn't give the names of the instances in its module, only what these have.
            if matches!(self.symbols[*s as usize], Symbol::Instance { .. }) {
                continue;
            }
            let same = match (&self.symbols[old as usize], &self.symbols[*s as usize]) {
                (Symbol::Open, _) | (_, Symbol::Open) => true,
                (Symbol::Op(a), Symbol::Op(b)) => a.params.len() == b.params.len() && self.facts.contains(&old) == self.facts.contains(s),
                _ => false,
            };
            if !same {
                return self.wrong(at, format!("`{name}` of this module isn't what `{name}` is here already"));
            }
        }
        Ok(())
    }

    /// Declares a `RECURSIVE` operator: until it is defined any argument may matter to it, and none may be primed.
    fn recursive(&mut self, d: &'t Decl) -> (Rc<str>, Option<Sym>) {
        let key: Declaration = d;
        let known = self.kept.get(&key).map(|op| (**op).clone());
        let mut op = known.unwrap_or_else(|| {
            let params: Vec<_> = (0..d.arity).map(|_| self.param(0)).collect();
            let from = params.iter().map(|p| p.0).collect();
            let most = params.iter().map(|p| (p.0, STEP)).collect();
            Op::new(params, Info { from, most, ..Info::default() })
        });
        // Which parameters are operators isn't known before its definition.
        op.params.iter_mut().for_each(|p| p.1 = 0);
        op.of = Body::new(Of::Undefined);
        if let Some(f) = &self.floor {
            f.raise(&mut op);
        }
        let op = Rc::new(op);
        self.kept.insert(key, op.clone());
        let s = self.symbol(Symbol::Op(op));
        self.give(self.t().name(d.name), s)
    }

    fn param(&mut self, arity: u32) -> (Sym, u32) {
        (self.symbol(Symbol::Declared { level: CONSTANT, arity, is: Is::Param }), arity)
    }

    /// The symbol of the `i`th name that `binder` binds.
    fn bound(&mut self, binder: Binder, i: usize, arity: u32) -> (Sym, u32) {
        let place = (self.tree, binder, i);
        if let Some(&s) = self.floor.as_ref().and_then(|f| f.bound.get(&place)) {
            return (s, arity);
        }
        let s = self.param(arity).0;
        if let Some(f) = &mut self.floor {
            f.bound.insert(place, s);
        }
        (s, arity)
    }

    fn def(&mut self, d: DefId) -> Out<Made> {
        let t = self.t();
        let def = &t[d];
        let name = t.name(def.name);
        let mut given = Vec::new();
        let number = d.number().get();
        let params: Vec<_> = def.params.iter().enumerate().map(|(i, p)| self.bound(Binder::Def(number), i, p.arity)).collect();
        self.shaped(name, &params);
        for (p, &(s, _)) in def.params.iter().zip(&params) {
            given.push(self.give(t.name(p.name), s));
        }
        if let Expr::Instance(i) = t[def.body] {
            let made = self.instance(i, &params, Some(name));
            self.take_back(given);
            self.instances += 1;
            return made;
        }
        let mut binds = None;
        let mut of = Of::Expr(self.tree, def.body);
        let body = if def.fn_bounds.is_empty() {
            self.expr(def.body)
        } else {
            // In its own definition a function is a value like those it binds.
            let own = self.bound(Binder::Function(number), 0, 0).0;
            let ranges = self.ranges(def.fn_bounds);
            ranges.and_then(|(ranges, mut bound, names)| {
                binds = Some(t.list(def.fn_bounds).map(|b| t.list(t[b].vars).count()).sum());
                given.extend(names);
                given.push(self.give(name, own));
                let vars = bound.clone();
                bound.push(own);
                let body = self.expr(def.body)?;
                let info = self.apply_part(def.at, &part("this function", CONSTANT, ANY, true), vec![body], &ranges, &bound)?;
                let form = Form { word: "", tree: self.tree, args: vec![def.body], bounds: def.fn_bounds, vars, info: info.clone() };
                of = Of::Form(Rc::new(form));
                Ok(info)
            })
        };
        self.take_back(given);
        let mut op = self.defined(def.at, name, params, body?, Body::new(of))?;
        if binds.is_some() {
            Rc::make_mut(&mut op).binds = binds;
        }
        Ok(vec![(name.into(), self.symbol(Symbol::Op(op)))])
    }

    /// The `RECURSIVE` declaration that `name` is of here.
    fn declared(&self, name: &str) -> Option<Declaration> {
        let s = *self.names.get(name)?;
        self.kept.iter().find(|k| matches!(&self.symbols[s as usize], Symbol::Op(o) if Rc::ptr_eq(o, k.1))).map(|k| *k.0)
    }

    /// In its own definition a `RECURSIVE` operator has the operators among its parameters.
    fn shaped(&mut self, name: &str, params: &[(Sym, u32)]) {
        if params.iter().all(|p| p.1 == 0) {
            return;
        }
        if let Some(key) = self.declared(name)
            && let Some(op) = self.kept.get(&key)
        {
            let mut op = (**op).clone();
            op.params.iter_mut().zip(params).for_each(|(own, p)| own.1 = p.1);
            let op = Rc::new(op);
            self.kept.insert(key, op.clone());
            let s = self.symbol(Symbol::Op(op));
            self.give(name, s);
        }
    }

    /// Makes the operator, and if it is `RECURSIVE` checks what that asks.
    fn defined(&mut self, at: u32, name: &str, params: Vec<(Sym, u32)>, body: Info, of: Body) -> Out<Rc<Op>> {
        let mut op = Op::new(params, body);
        op.of = of;
        if self.floor.is_none() {
            return Ok(Rc::new(op));
        }
        let recursive = self.declared(name);
        if recursive.is_some() {
            if let Some(i) = op.most.iter().position(|&l| l < STEP)
                && self.floor.as_ref().is_some_and(|f| !f.again)
            {
                return self.wrong(at, format!("argument {} of the recursive `{name}` is primed", i + 1));
            }
            op.most.iter_mut().for_each(|l| *l = STEP.min(*l));
            op.counts.iter_mut().for_each(|c| *c = true);
        }
        if let Some(f) = &mut self.floor {
            f.raise(&mut op);
            if recursive.is_some() {
                f.found.leveled(&op.info);
                f.found.all.extend(&op.info.all);
            }
        }
        let op = Rc::new(op);
        if let Some(key) = recursive {
            self.kept.insert(key, op.clone());
        }
        Ok(op)
    }

    /// The sets of `bounds`, and what they bind, which is then in scope.
    #[expect(clippy::type_complexity, reason = "used right away")]
    fn ranges(&mut self, bounds: List<BoundId>) -> Out<(Vec<Info>, Vec<Sym>, Vec<(Rc<str>, Option<Sym>)>)> {
        let t = self.t();
        let bounds: Vec<Bound> = t.list(bounds).map(|b| t[b]).collect();
        self.bind(&bounds)
    }

    #[expect(clippy::type_complexity, reason = "used right away")]
    fn bind(&mut self, bounds: &[Bound]) -> Out<(Vec<Info>, Vec<Sym>, Vec<(Rc<str>, Option<Sym>)>)> {
        let t = self.t();
        let ranges = bounds.iter().filter_map(|b| b.set).map(|s| self.expr(s)).collect::<Out<Vec<_>>>()?;
        let mut names: Vec<ExprId> = Vec::new();
        for v in bounds.iter().flat_map(|b| t.list(b.vars)) {
            match t[v] {
                Expr::Tuple(all) => names.extend(t.list(all)),
                _ => names.push(v),
            }
        }
        let mut bound = Vec::new();
        let mut given = Vec::new();
        for n in names {
            let s = self.bound(Binder::Expr(n.number().get()), 0, 0).0;
            bound.push(s);
            given.push(self.give(t.word(n), s));
        }
        Ok((ranges, bound, given))
    }

    fn bounded(&mut self, e: ExprId, p: &Part, bounds: &[Bound], body: ExprId) -> Out<Info> {
        let (ranges, bound, given) = self.bind(bounds)?;
        self.note_vars(e, &bound);
        let body = self.expr(body);
        self.take_back(given);
        self.apply_part(self.t().at(e), p, vec![body?], &ranges, &bound)
    }

    /// A part of the language with these arguments.
    fn apply_part(&mut self, at: u32, p: &Part, args: Vec<Info>, ranges: &[Info], bound: &[Sym]) -> Out<Info> {
        for (i, a) in args.iter().enumerate() {
            let most = p.most[i.min(p.most.len() - 1)];
            if a.level > most {
                return self.wrong(at, format!("`{}` takes {} here, and this is {}", p.name, taken(most), called(a.level)));
            }
        }
        if ranges.iter().any(|r| r.level > STEP) {
            return self.wrong(at, "what a name is bound to can't be a temporal formula".to_owned());
        }
        let mut whole = Info::of_level(p.level);
        for (i, a) in args.iter().enumerate() {
            whole.names(a);
            whole.asks(a);
            if p.counts {
                whole.leveled(a);
            } else {
                whole.fixed.extend(&a.all);
            }
            let most = p.most[i.min(p.most.len() - 1)];
            a.from.iter().for_each(|&s| at_most(&mut whole.most, s, most));
        }
        for r in ranges {
            whole.names(r);
            whole.leveled(r);
        }
        whole.without(bound);
        for r in ranges {
            whole.asks(r);
        }
        Ok(whole)
    }

    /// What `s` with these arguments is.
    fn apply(&mut self, at: u32, name: &str, s: Sym, args: &[Arg]) -> Out<Info> {
        match self.symbols[s as usize].clone() {
            Symbol::Open | Symbol::Instance { .. } | Symbol::Step { .. } => Ok(Info::default()),
            Symbol::Op(op) => self.apply_op(at, name, &op, args),
            Symbol::Declared { level, .. } => {
                let mut whole = Info::of_level(level);
                whole.from.insert(s);
                whole.all.insert(s);
                for (i, a) in (0..).zip(args) {
                    whole.names(&a.info);
                    whole.leveled(&a.info);
                    whole.asks(&a.info);
                    at_least(&mut whole.takes, (s, i), a.info.level);
                    whole.within.extend(a.info.from.iter().map(|&p| (s, i, p)));
                }
                Ok(whole)
            }
        }
    }

    fn apply_op(&mut self, at: u32, name: &str, op: &Op, args: &[Arg]) -> Out<Info> {
        let given = |a: &Arg| if let Some(Given::Op(o)) = &a.op { Some(o.clone()) } else { None };
        let too_high =
            |i: usize, most: u8, level: u8| format!("argument {} of `{name}` is {}, and it takes {}", i + 1, called(level), taken(most));
        for (i, a) in args.iter().enumerate() {
            if a.info.level > op.most[i] {
                return self.wrong(at, too_high(i, op.most[i], a.info.level));
            }
            let Some(o) = given(a) else { continue };
            for (k, &most) in (0..).zip(&o.most) {
                let needed = op.takes(i, k);
                if most < needed {
                    return self
                        .wrong(at, format!("`{name}` gives its argument {} {}, and that takes {}", i + 1, called(needed), taken(most)));
                }
                for (j, b) in args.iter().enumerate() {
                    if op.within(i, j, k) && b.info.level > most {
                        return self.wrong(at, too_high(j, most, b.info.level));
                    }
                }
            }
        }
        let mut whole = Info::of_level(op.info.level);
        whole.leveled(&op.info);
        whole.names(&op.info);
        for (i, a) in args.iter().enumerate() {
            if op.counts[i] {
                whole.leveled(&a.info);
            }
            whole.names(&a.info);
            if !op.free[i] {
                whole.fixed.extend(&a.info.all);
            }
        }
        op.info.most.iter().for_each(|(&s, &l)| at_most(&mut whole.most, s, l));
        op.info.takes.iter().for_each(|(&k, &l)| at_least(&mut whole.takes, k, l));
        for (i, a) in args.iter().enumerate() {
            whole.asks(&a.info);
            a.info.from.iter().for_each(|&s| at_most(&mut whole.most, s, op.most[i]));
            match &a.op {
                Some(Given::Op(o)) => {
                    for (j, b) in args.iter().enumerate() {
                        for (k, &most) in (0..).zip(&o.most) {
                            if op.within(i, j, k) {
                                b.info.from.iter().for_each(|&s| at_most(&mut whole.most, s, most));
                                if !o.free[k as usize] {
                                    whole.fixed.extend(&b.info.all);
                                }
                            }
                        }
                    }
                }
                Some(Given::Param(p)) => {
                    for k in 0..op.params[i].1 {
                        at_least(&mut whole.takes, (*p, k), op.takes(i, k));
                        for (j, b) in args.iter().enumerate() {
                            if op.within(i, j, k) {
                                at_least(&mut whole.takes, (*p, k), b.info.level);
                                whole.within.extend(b.info.from.iter().map(|&s| (*p, k, s)));
                            }
                        }
                    }
                }
                Some(Given::Open) | None => {}
            }
        }
        // What is left in the definition: one of the two is a parameter of it, or neither.
        for &(f, k, s) in &op.info.within {
            match (op.position(f).map(|i| &args[i]), op.position(s).map(|j| &args[j])) {
                (None, None) => _ = whole.within.insert((f, k, s)),
                (None, Some(b)) => whole.within.extend(b.info.from.iter().map(|&s| (f, k, s))),
                (Some(a), _) => match &a.op {
                    Some(Given::Op(o)) => at_most(&mut whole.most, s, o.most.get(k as usize).copied().unwrap_or(TEMPORAL)),
                    Some(Given::Param(p)) => _ = whole.within.insert((*p, k, s)),
                    Some(Given::Open) | None => {}
                },
            }
        }
        Ok(whole)
    }

    /// The name that `e` is: of a step `<*>1`, that with the level of its proof.
    fn word(&self, e: ExprId) -> Cow<'t, str> {
        let word = self.t().word(e);
        match self.t()[e] {
            Expr::Step(_) if let Some(name) = word.strip_prefix("<*>") => format!("<{}>{name}", self.proof_level).into(),
            _ => word.into(),
        }
    }

    /// The symbol a name stands for; without one it is an error, unless it may be of a module that isn't known.
    fn find(&self, name: &str, at: u32) -> Out<Sym> {
        match self.names.get(name) {
            Some(&s) => Ok(s),
            // Only a proof has steps.
            None if self.open && !is_step(name) => Ok(0),
            None => {
                let from = STANDARD.iter().find(|m| standard(m.0).is_some_and(|all| all.iter().copied().flatten().any(|n| n.0 == name)));
                let hint = from.map_or(String::new(), |m| format!(": the module `{}` has it", m.0));
                self.wrong(at, format!("`{name}` isn't defined or declared before this{hint}"))
            }
        }
    }

    /// What an operator is called with, and the symbol it stands for: `I(a)!Op` takes the arguments of both.
    /// As an argument (`whole`), `I!Op` with no arguments at all takes those of both.
    fn head(&mut self, e: ExprId, args: &mut Vec<ExprId>, whole: bool) -> Out<Option<(String, Sym)>> {
        let t = self.t();
        match t[e] {
            Expr::Name(_) | Expr::Step(_) => {
                let name = self.word(e);
                let s = self.find(&name, t.at(e))?;
                Ok(Some((name.into_owned(), s)))
            }
            Expr::Op(op) => Ok(match self.names.get(op.text()) {
                Some(&sym) => Some((op.text().to_owned(), sym)),
                None if language(op).is_some() => None,
                None => Some((op.text().to_owned(), self.find(op.text(), t.at(e))?)),
            }),
            Expr::Call(of, list) => {
                let found = self.head(of, args, false)?;
                args.extend(t.list(list));
                Ok(found)
            }
            Expr::Member(of, part) => {
                let Some((name, sym)) = self.head(of, args, whole)? else { return Ok(Some((String::new(), 0))) };
                let open = match &self.symbols[sym as usize] {
                    Symbol::Instance { arity: n, .. } if args.len() != *n as usize && !(whole && args.is_empty()) => {
                        return self.wrong(t.at(e), format!("`{name}` takes {}, and here are {}", arguments(*n as usize), args.len()));
                    }
                    Symbol::Instance { open, .. } => *open,
                    // [`Checker::picks`] is asked first.
                    _ => {
                        args.clear();
                        return Ok(Some((name, 0)));
                    }
                };
                let name_of = format!("{name}!{}", t.word(part));
                match self.names.get(name_of.as_str()) {
                    Some(&sym) => Ok(Some((name_of, sym))),
                    None if open || self.open => Ok(Some((name_of, 0))),
                    None => self.wrong(t.at(e), format!("the module of `{name}` has no `{}`", t.word(part))),
                }
            }
            _ => Ok(Some((String::new(), 0))),
        }
    }

    /// How many arguments `s` takes, and how many each of these does; nothing if that isn't known.
    fn arities(&self, s: Sym) -> Option<Vec<u32>> {
        match &self.symbols[s as usize] {
            Symbol::Open => None,
            Symbol::Step { .. } => Some(Vec::new()),
            Symbol::Op(op) => Some(op.params.iter().map(|p| p.1).collect()),
            Symbol::Instance { arity, .. } | Symbol::Declared { arity, .. } => Some(vec![0; *arity as usize]),
        }
    }

    /// `head` with `args`.
    fn call(&mut self, e: ExprId, head: ExprId, args: &[ExprId]) -> Out<Info> {
        let t = self.t();
        let at = t.at(e);
        if self.picks(e) {
            return Ok(match self.select(e, Want::Value)? {
                Picked::Value(info) | Picked::Fact(info) => info,
                Picked::Operator(_) | Picked::Definition | Picked::Unknown => Info::default(),
            });
        }
        let mut all = Vec::new();
        let found = self.head(head, &mut all, false)?;
        all.extend(args);
        let Some((name, sym)) = found else {
            let Expr::Op(op) = t[head] else { return Ok(Info::default()) };
            let Some((part, count)) = language(op) else { return Ok(Info::default()) };
            if all.len() != count as usize {
                return self.wrong(at, format!("`{}` takes {}, and here are {}", op.text(), arguments(count as usize), all.len()));
            }
            self.note_call(e, 0, &all, &vec![0; all.len()]);
            return self.language(at, op, &part, &all);
        };
        let Some(arities) = self.arities(sym) else {
            // Its arguments may be operators.
            for a in all {
                if !matches!(t[a], Expr::Op(_) | Expr::Lambda(..) | Expr::Name(_) | Expr::Member(..)) {
                    self.expr(a)?;
                }
            }
            return Ok(Info::default());
        };
        if let Symbol::Instance { .. } = self.symbols[sym as usize] {
            return self.wrong(at, format!("`{name}` is an instance, not a value"));
        }
        self.has_value(at, &name, sym)?;
        if arities.len() != all.len() {
            return self.wrong(at, format!("`{name}` takes {}, and here are {}", arguments(arities.len()), all.len()));
        }
        self.note_call(e, sym, &all, &arities);
        let args = all.iter().zip(&arities).map(|(&a, &takes)| self.argument(a, takes, &name)).collect::<Out<Vec<_>>>()?;
        self.apply(at, &name, sym, &args)
    }

    /// Whether a theorem or a step says something that is an expression.
    fn has_value(&self, at: u32, name: &str, s: Sym) -> Out<()> {
        match &self.symbols[s as usize] {
            Symbol::Step { .. } => self.wrong(at, format!("the step `{name}` says nothing that can be used")),
            Symbol::Op(op) if let Some(why) = op.of.no_value() => self.wrong(at, format!("`{name}` {why}")),
            _ => Ok(()),
        }
    }

    /// An argument where one that takes `arity` arguments belongs.
    fn argument(&mut self, e: ExprId, arity: u32, of: &str) -> Out<Arg> {
        if arity == 0 {
            return Ok(Arg { info: self.expr(e)?, op: None });
        }
        let arg = if self.picks(e) {
            match self.select(e, Want::Operator(arity as usize))? {
                Picked::Operator(arg) => arg,
                _ => Arg { info: Info::default(), op: Some(Given::Open) },
            }
        } else {
            self.operator(e, arity, of)?
        };
        self.note_operator(e, &arg);
        Ok(arg)
    }

    /// The operator that an argument is.
    fn operator(&mut self, e: ExprId, arity: u32, of: &str) -> Out<Arg> {
        let t = self.t();
        let at = t.at(e);
        let needs = |c: &Self| c.wrong(at, format!("`{of}` takes an operator of {} here", arguments(arity as usize)));
        let open = Arg { info: Info::default(), op: Some(Given::Open) };
        match t[e] {
            Expr::Lambda(names, body) => {
                let names: Vec<&str> = t.list(names).map(|count| t.word(count)).collect();
                if names.len() != arity as usize {
                    return needs(self);
                }
                let key = (self.tree, e.number().get());
                if let Some(op) = self.floor.as_ref().filter(|f| f.again).and_then(|f| f.lambdas.get(&key)).cloned() {
                    return Ok(Arg::operator(op));
                }
                let params: Vec<_> = names.iter().map(|_| self.param(0)).collect();
                self.note_vars(e, &params.iter().map(|p| p.0).collect::<Vec<_>>());
                let given = names.iter().zip(&params).map(|(count, part)| self.give(count, part.0)).collect();
                let body = self.expr(body);
                self.take_back(given);
                let op = Rc::new(Op::new(params, body?));
                if let Some(f) = &mut self.floor {
                    f.lambdas.insert(key, op.clone());
                }
                Ok(Arg::operator(op))
            }
            Expr::Name(_) | Expr::Op(_) | Expr::Member(..) => {
                let mut args = Vec::new();
                let Some((name, s)) = self.head(e, &mut args, true)? else {
                    let Expr::Op(op) = t[e] else { return Ok(open) };
                    let Some((part, count)) = language(op) else { return Ok(open) };
                    if count != arity {
                        return needs(self);
                    }
                    let params: Vec<_> = (0..count).map(|_| self.param(0)).collect();
                    let args = params.iter().map(|&(s, _)| Info { from: [s].into(), all: [s].into(), ..Info::default() }).collect();
                    let body = self.apply_part(at, &part, args, &[], &[])?;
                    let op = Rc::new(Op::new(params, body));
                    return Ok(Arg::operator(op));
                };
                if !args.is_empty() && s != 0 {
                    return self.wrong(at, format!("`{name}` has some of its arguments here, and an operator is given without any"));
                }
                match self.symbols[s as usize].clone() {
                    Symbol::Open => Ok(open),
                    Symbol::Op(op) if op.params.len() == arity as usize && op.params.iter().all(|part| part.1 == 0) => {
                        Ok(Arg::operator(op))
                    }
                    Symbol::Declared { level, arity: count, is } if count == arity => {
                        let own = if matches!(is, Is::Constant | Is::Param) { BTreeSet::from([s]) } else { BTreeSet::new() };
                        Ok(Arg { info: Info { level, from: own.clone(), all: own, ..Info::default() }, op: Some(Given::Param(s)) })
                    }
                    Symbol::Op(_) | Symbol::Declared { .. } | Symbol::Instance { .. } | Symbol::Step { .. } => {
                        self.wrong(at, format!("`{of}` takes an operator of {} here, and `{name}` isn't one", arguments(arity as usize)))
                    }
                }
            }
            _ => needs(self),
        }
    }

    /// An operator of the language, with what SANY asks beside the levels of its arguments.
    fn language(&mut self, at: u32, op: Tok, p: &Part, args: &[ExprId]) -> Out<Info> {
        let infos = args.iter().map(|&a| self.expr(a)).collect::<Out<Vec<_>>>()?;
        self.language_of(at, op, p, args, infos)
    }

    fn language_of(&mut self, at: u32, op: Tok, p: &Part, args: &[ExprId], infos: Vec<Info>) -> Out<Info> {
        let t = self.t();
        let mixed = infos.iter().any(|i| i.level == TEMPORAL) && infos.iter().any(|i| i.level == STEP);
        let step = infos.iter().any(|i| i.level == STEP);
        let whole = self.apply_part(at, p, infos, &[], &[])?;
        match op {
            Tok::Always | Tok::Eventually if step => {
                // Behind a `LET` or a label SANY doesn't see one.
                let right = match t[args[0]] {
                    Expr::BoxAction(..) => op == Tok::Always,
                    Expr::AngleAction(..) => op == Tok::Eventually,
                    Expr::Let(..) | Expr::Label(..) | Expr::At => true,
                    _ => false,
                };
                if !right {
                    let form = if op == Tok::Always { "[][A]_v" } else { "<><<A>>_v" };
                    return self.wrong(at, format!("`{}` of a step must have the form `{form}`", op.text()));
                }
            }
            Tok::LeadsTo | Tok::PlusArrow if step => {
                return self.wrong(at, format!("`{}` takes states and temporal formulas, and this is a step (it has a prime)", op.text()));
            }
            Tok::And | Tok::Or | Tok::Implies | Tok::Iff if mixed => {
                return self.wrong(at, format!("`{}` is between a step (it has a prime) and a temporal formula", op.text()));
            }
            _ => {}
        }
        Ok(whole)
    }

    fn all(&mut self, at: u32, p: &Part, args: impl IntoIterator<Item = ExprId>) -> Out<Info> {
        let args = args.into_iter().map(|a| self.expr(a)).collect::<Out<Vec<_>>>()?;
        self.apply_part(at, p, args, &[], &[])
    }

    fn expr(&mut self, e: ExprId) -> Out<Info> {
        if self.depth > DEEPEST {
            return Ok(Info::default());
        }
        self.depth += 1;
        let info = self.expr_here(e);
        self.depth -= 1;
        if let Ok(info) = &info {
            self.note(e, info);
        }
        info
    }

    /// `left` is what is known of the first operand, if that is known already.
    fn infix(&mut self, e: ExprId, left: Option<Info>) -> Out<Info> {
        // A chain, as `a + b + c`, is as deep as it is long on its left.
        let t = self.t();
        let mut chain = Vec::new();
        let mut first = e;
        while let Expr::Infix(op, a, b) = t[first] {
            chain.push((first, op, b));
            first = a;
        }
        let mut whole = left.map_or_else(|| self.expr(first), Ok)?;
        let mut left = first;
        for (e, op, b) in chain.into_iter().rev() {
            let right = self.expr(b)?;
            let at = t.at(e);
            whole = match self.names.get(op.text()) {
                None if let Some((p, _)) = language(op) => self.language_of(at, op, &p, &[left, b], vec![whole, right])?,
                _ => {
                    let s = self.find(op.text(), at)?;
                    if self.arities(s).is_some_and(|a| a.len() != 2) {
                        return self.wrong(at, format!("`{}` doesn't take two arguments", op.text()));
                    }
                    self.apply(at, op.text(), s, &[Arg { info: whole, op: None }, Arg { info: right, op: None }])?
                }
            };
            self.note(e, &whole);
            left = e;
        }
        Ok(whole)
    }

    fn unary(&mut self, e: ExprId, name: &str, a: ExprId) -> Out<Info> {
        let at = self.t().at(e);
        let s = self.find(name, at)?;
        let a = self.argument(a, 0, name)?;
        if self.arities(s).is_some_and(|a| a.len() != 1) {
            return self.wrong(at, format!("`{name}` doesn't take one argument"));
        }
        self.apply(at, name, s, &[a])
    }

    fn expr_here(&mut self, e: ExprId) -> Out<Info> {
        let t = self.t();
        let at = t.at(e);
        Ok(match t[e] {
            Expr::Num(_) | Expr::Decimal(..) | Expr::Str(_) | Expr::Bool(_) | Expr::Instance(_) => Info::default(),
            Expr::Name(_) if matches!(t.word(e), "BOOLEAN" | "STRING" | "TRUE" | "FALSE") => Info::default(),
            Expr::Name(_) | Expr::Step(_) | Expr::Member(..) | Expr::Op(_) => self.call(e, e, &[])?,
            Expr::Call(head, args) => self.call(e, head, &t.list(args).collect::<Vec<_>>())?,
            Expr::At => match self.at_sign.last() {
                Some(info) => info.clone(),
                None => return self.wrong(at, "`@` is only for the new value in an `EXCEPT`".to_owned()),
            },
            Expr::Apply(f, args) => {
                let args = t.list(args).collect::<Vec<_>>();
                // One argument may be a tuple of them all.
                if let Expr::Name(_) = t[f]
                    && let Some(Symbol::Op(op)) = self.names.get(t.word(f)).map(|&s| &self.symbols[s as usize])
                    && op.binds.is_some_and(|n| args.len() > 1 && args.len() != n)
                {
                    let n = op.binds.unwrap_or_default();
                    return self.wrong(at, format!("the function `{}` takes {}, and here are {}", t.word(f), arguments(n), args.len()));
                }
                let f = self.expr(f)?;
                let args = if let [one] = args[..] { self.expr(one)? } else { self.all(at, &part("<<", CONSTANT, VALUES, true), args)? };
                self.apply_part(at, &part("[", CONSTANT, VALUES, true), vec![f, args], &[], &[])?
            }
            Expr::Field(a, _) => self.all(at, &part(".", CONSTANT, VALUES, true), [a])?,
            Expr::Prefix(Tok::Minus | Tok::NegDot, a) => self.unary(e, "-.", a)?,
            Expr::Prefix(op, a) => match language(op) {
                Some((p, _)) => self.language(at, op, &p, &[a])?,
                None => self.unary(e, op.text(), a)?,
            },
            Expr::Prime(a) => self.all(at, &part("'", STEP, &[STATE], false), [a])?,
            Expr::Postfix(op, a) => self.unary(e, op.text(), a)?,
            Expr::Infix(..) => self.infix(e, None)?,
            Expr::And(all) | Expr::Or(all) => {
                let op = if matches!(t[e], Expr::And(_)) { Tok::And } else { Tok::Or };
                self.language(at, op, &part(op.text(), CONSTANT, ANY, true), &t.list(all).collect::<Vec<_>>())?
            }
            Expr::Times(all) => self.all(at, &part("\\X", CONSTANT, VALUES, true), t.list(all))?,
            Expr::SetEnum(all) => self.all(at, &part("{", CONSTANT, VALUES, true), t.list(all))?,
            Expr::Tuple(all) => self.all(at, &part("<<", CONSTANT, VALUES, true), t.list(all))?,
            Expr::If(all) => self.all(at, &part("IF", CONSTANT, ANY, true), t.list(all))?,
            Expr::Case(arms, other) => self.all(at, &part("CASE", CONSTANT, ANY, true), t.list(arms).chain(other))?,
            Expr::Record(all) | Expr::RecordSet(all) if let Some(twice) = self.twice(all) => {
                return self.wrong(t.at(twice), format!("the field `{}` is given twice", t.word(twice)));
            }
            Expr::Record(all) => self.all(at, &part("[", CONSTANT, ANY, true), t.pairs(all).map(|p| p.1))?,
            Expr::RecordSet(all) => self.all(at, &part("[", CONSTANT, VALUES, true), t.pairs(all).map(|p| p.1))?,
            Expr::FunctionSet(a, b) => self.all(at, &part("->", CONSTANT, VALUES, true), [a, b])?,
            Expr::BoxAction(a, v) => self.all(at, &part("[A]_v", STEP, &[STEP, STATE], false), [a, v])?,
            Expr::AngleAction(a, v) => self.all(at, &part("<<A>>_v", STEP, &[STEP, STATE], false), [a, v])?,
            Expr::Fair(strong, v, a) => self.all(at, &part(if strong { "SF_" } else { "WF_" }, TEMPORAL, &[STATE, STEP], false), [v, a])?,
            Expr::Label(label, a) => {
                if self.known.is_some()
                    && let Expr::Call(_, args) = t[label]
                {
                    let vars: Vec<Sym> = t.list(args).filter_map(|a| self.names.get(t.word(a)).copied()).collect();
                    self.note_vars(e, &vars);
                }
                self.expr(a)?
            }
            Expr::Forall(bounds, body) | Expr::Exists(bounds, body) => {
                let name = if matches!(t[e], Expr::Forall(..)) { "\\A" } else { "\\E" };
                let bounds: Vec<Bound> = t.list(bounds).map(|b| t[b]).collect();
                let (ranges, bound, given) = self.bind(&bounds)?;
                self.note_vars(e, &bound);
                let body = self.expr(body);
                self.take_back(given);
                let whole = self.apply_part(at, &part(name, CONSTANT, ANY, true), vec![body?], &ranges, &bound)?;
                if whole.level == TEMPORAL
                    && let Some((set, _)) = bounds.iter().filter_map(|b| b.set).zip(&ranges).find(|r| r.1.level == STEP)
                {
                    return self.wrong(t.at(set), format!("a set with a prime is the bound of a `{name}` of a temporal formula"));
                }
                whole
            }
            Expr::Temporal(op, bounds, body) => {
                let bounds: Vec<Bound> = t.list(bounds).map(|b| t[b]).collect();
                self.bounded(e, &part(op.text(), TEMPORAL, ANY, false), &bounds, body)?
            }
            Expr::Choose(b, body) => self.bounded(e, &part("CHOOSE", CONSTANT, VALUES, true), &[t[b]], body)?,
            Expr::SetFilter(b, body) => self.bounded(e, &part("{", CONSTANT, VALUES, true), &[t[b]], body)?,
            Expr::SetMap(body, bounds) => {
                let bounds: Vec<Bound> = t.list(bounds).map(|b| t[b]).collect();
                self.bounded(e, &part("{", CONSTANT, VALUES, true), &bounds, body)?
            }
            Expr::Function(bounds, body) => {
                let bounds: Vec<Bound> = t.list(bounds).map(|b| t[b]).collect();
                self.bounded(e, &part("[", CONSTANT, ANY, true), &bounds, body)?
            }
            Expr::Except(f, updates) => self.except(at, f, updates)?,
            Expr::Let(parts, body) => self.lets(e, parts, body)?,
            Expr::Lambda(..) => return self.wrong(at, "a LAMBDA is only for an argument that is an operator".to_owned()),
        })
    }

    /// A field that is there before.
    fn twice(&self, fields: List<ExprId>) -> Option<ExprId> {
        let t = self.t();
        let mut seen = HashSet::new();
        t.pairs(fields).map(|p| p.0).find(|&f| !seen.insert(t.word(f)))
    }

    fn except(&mut self, at: u32, f: ExprId, updates: List<crate::ast::UpdateId>) -> Out<Info> {
        let t = self.t();
        let p = part("EXCEPT", CONSTANT, &[STEP], true);
        let whole = self.expr(f)?;
        let mut whole = self.apply_part(at, &p, vec![whole], &[], &[])?;
        for u in t.list(updates) {
            let mut all = vec![whole.clone()];
            // Of `.c` the step is the name.
            for step in t.list(t[u].path).filter(|&s| !matches!(t[s], Expr::Name(_))) {
                all.push(self.expr(step)?);
            }
            // `@` is of the value before this update.
            self.at_sign.push(whole);
            let value = self.expr(t[u].value);
            self.at_sign.pop();
            all.push(value?);
            whole = self.apply_part(at, &p, all, &[], &[])?;
        }
        Ok(whole)
    }

    fn lets(&mut self, e: ExprId, parts: List<crate::ast::LetPartId>, body: ExprId) -> Out<Info> {
        let mut given = Vec::new();
        let whole = self.lets_here(e, parts, body, &mut given);
        self.take_back(given);
        whole
    }

    fn lets_here(
        &mut self,
        e: ExprId,
        parts: List<crate::ast::LetPartId>,
        body: ExprId,
        given: &mut Vec<(Rc<str>, Option<Sym>)>,
    ) -> Out<Info> {
        let t = self.t();
        let parts: Vec<&'t LetPart> = t.list(parts).map(|p| &t[p]).collect();
        let mut asks = Info::default();
        if self.floor.is_some() {
            // One in a recursive section is a part of that.
            self.let_parts(&parts, false, given, &mut asks)?;
        } else {
            let mut at = 0;
            while at < parts.len() {
                let Some(end) = self.section(&parts[at..]) else {
                    self.let_parts(&parts[at..=at], false, given, &mut asks)?;
                    at += 1;
                    continue;
                };
                self.floor = Some(Floor::default());
                self.let_parts(&parts[at..at + end], true, given, &mut Info::default())?;
                self.again();
                self.let_parts(&parts[at..at + end], true, given, &mut asks)?;
                self.floor = None;
                at += end;
            }
        }
        self.note_let(e, given);
        let mut whole = self.expr(body)?;
        // As in SANY, which doesn't see through a `LET` here.
        whole.fixed.clear();
        whole.asks(&asks);
        Ok(whole)
    }

    /// If `parts` starts with a `RECURSIVE` declaration, how many there are until all that is declared is defined.
    fn section(&self, parts: &[&LetPart]) -> Option<usize> {
        let t = self.t();
        let mut waiting = HashSet::new();
        for (i, p) in parts.iter().enumerate() {
            match p {
                LetPart::Recursive(all) => waiting.extend(all.iter().map(|d| t.name(d.name))),
                LetPart::Def(d) => _ = waiting.remove(t.name(t[*d].name)),
            }
            if waiting.is_empty() {
                return (i > 0).then_some(i + 1);
            }
        }
        Some(parts.len())
    }

    /// Definitions in a `LET`: `own` is whether they are a recursive section by themselves.
    fn let_parts(&mut self, parts: &[&'t LetPart], own: bool, given: &mut Vec<(Rc<str>, Option<Sym>)>, asks: &mut Info) -> Out<()> {
        let t = self.t();
        // What is declared `RECURSIVE` here, and what of it isn't defined yet.
        let mut declared = HashSet::new();
        let mut waiting = HashSet::new();
        for p in parts {
            let d = match p {
                LetPart::Recursive(all) => {
                    for d in all {
                        given.push(self.recursive(d));
                        declared.insert(t.name(d.name));
                        waiting.insert(t.name(d.name));
                    }
                    continue;
                }
                LetPart::Def(d) => *d,
            };
            let name = t.name(t[d].name);
            let once = waiting.is_empty();
            waiting.remove(name);
            let made = if once { self.once(d)? } else { self.def(d)? };
            // The first time, SANY looks at these after what they are in, which doesn't see what they ask.
            if !own && declared.contains(name) && self.floor.as_ref().is_some_and(|f| !f.again) {
                continue;
            }
            if let Expr::Instance(i) = t[t[d].body] {
                self.agrees(&made, t[i].module.from)?;
            }
            for (part, s) in made {
                if let Symbol::Op(op) = &self.symbols[s as usize] {
                    asks.asks(&op.info);
                }
                if self.first(name, &part).is_none() {
                    given.push(self.give(&part, s));
                }
            }
        }
        Ok(())
    }

    /// A definition that SANY looks at once in a recursive section, though it has what others there have after that.
    fn once(&mut self, d: DefId) -> Out<Made> {
        let key = (self.tree, d.number().get());
        let known = self.floor.as_ref().filter(|f| f.again).and_then(|f| f.once.get(&key)).cloned();
        let Some(known) = known else {
            let made = self.def(d)?;
            if let Some(f) = &mut self.floor {
                f.once.insert(key, made.clone());
            }
            return Ok(made);
        };
        if let Expr::Instance(_) = self.t()[self.t()[d].body] {
            // What it puts in place of the module's names is looked at again.
            self.def(d)?;
        }
        let mut made = Vec::new();
        for (name, s) in known {
            let s = match self.symbols[s as usize].clone() {
                Symbol::Op(op) => {
                    let mut op = (*op).clone();
                    if let Some(f) = &self.floor {
                        f.raise(&mut op);
                    }
                    self.symbol(Symbol::Op(Rc::new(op)))
                }
                _ => s,
            };
            made.push((name, s));
        }
        Ok(made)
    }

    /// `ASSUME ... PROVE ...`: what it declares stays in scope, with what it was before in `given`.
    fn assume(&mut self, a: AssumeId, given: &mut Vec<(Rc<str>, Option<Sym>)>) -> Out<Info> {
        let t = self.t();
        let mut whole = Info::default();
        for (i, part) in t[a].assume.iter().enumerate() {
            let info = match part {
                Assumption::Expr(e) => self.expr(*e)?,
                Assumption::Nested(inner) => {
                    let mut names = Vec::new();
                    let info = self.assume(*inner, &mut names);
                    self.take_back(names);
                    info?
                }
                Assumption::New(new) => {
                    let set = new.set.map(|s| self.expr(s)).transpose()?;
                    if set.as_ref().is_some_and(|s| s.level == TEMPORAL) {
                        return self.wrong(t.at(t[a].prove), "a set can't be a temporal formula".to_owned());
                    }
                    let (level, is) = match new.level {
                        "VARIABLE" => (STATE, Is::Variable),
                        "STATE" => (STATE, Is::New),
                        "ACTION" => (STEP, Is::New),
                        "TEMPORAL" => (TEMPORAL, Is::New),
                        _ => (CONSTANT, Is::Constant),
                    };
                    let s = self.symbol(Symbol::Declared { level, arity: new.decl.arity, is });
                    self.new.insert(s);
                    given.push(self.give(t.name(new.decl.name), s));
                    let mut info = set.unwrap_or_default();
                    info.level = info.level.max(level);
                    info
                }
            };
            self.note_assumed(a, Some(i), &info);
            whole.leveled(&info);
            whole.asks(&info);
        }
        let prove = self.expr(t[a].prove)?;
        whole.leveled(&prove);
        whole.asks(&prove);
        // As in SANY: in an instance these take what a constant does.
        for &s in &whole.from {
            if matches!(self.symbols[s as usize], Symbol::Declared { is: Is::Constant, .. }) && !self.new.contains(&s) {
                at_most(&mut whole.most, s, STEP);
            }
        }
        self.note_assumed(a, None, &whole);
        Ok(whole)
    }

    /// The operators that an `INSTANCE` with these parameters gives, named `I!Op` with a name of its own, which then
    /// comes last.
    fn instance(&mut self, id: InstanceId, params: &[(Sym, u32)], own: Option<&str>) -> Out<Made> {
        let t = self.t();
        let instance = &t[id];
        let at = instance.module.from;
        let module = t.text(instance.module);
        let m = self.named(module, at)?;
        self.open |= m.open && own.is_none();
        let mut with: HashMap<&str, ExprId> = HashMap::new();
        for &(name, e) in &instance.with {
            let name = t.name(name);
            if !m.declared.iter().any(|d| &*d.0 == name) {
                if m.open {
                    continue;
                }
                return self.wrong(t.at(e), format!("`{module}` declares no `{name}` to put this in place of"));
            }
            if with.insert(name, e).is_some() {
                return self.wrong(t.at(e), format!("`{name}` is given twice"));
            }
        }
        let mut subs: Vec<(Sym, Arg)> = Vec::new();
        for (name, s, arity) in &m.declared {
            let arg = if let Some(&e) = with.get(&**name) {
                // SANY looks at what has the name here all the same, unless it is a parameter.
                if *arity == 0
                    && let Some(&own) = self.names.get(name)
                    && !matches!(self.symbols[own as usize], Symbol::Declared { is: Is::Param, .. })
                {
                    self.same(own, 0, name, module, at)?;
                }
                self.argument(e, *arity, module)?
            } else {
                let Some(&own) = self.names.get(name) else {
                    if self.open {
                        subs.push((*s, Arg { info: Info::default(), op: Some(Given::Open) }));
                        continue;
                    }
                    return self.wrong(at, format!("`{module}` declares `{name}`, and there is none here to put in its place"));
                };
                self.same(own, *arity, name, module, at)?
            };
            self.fits(at, module, &m, name, *s, &arg)?;
            subs.push((*s, arg));
        }
        self.fit_together(at, module, &m, &subs)?;
        let whole = m.asks.with(&subs, m.constant, &self.symbols);
        self.module_asks.asks(&Op::new(params.to_vec(), whole).info);
        for (_, a) in &subs {
            let info = Op::new(params.to_vec(), a.info.clone()).info;
            self.module_asks.asks(&info);
        }
        let layer = (!subs.is_empty()).then(|| Rc::new(Layer { subs: subs.clone(), constant: m.constant }));
        let mut made = Vec::new();
        for (name, s) in &m.names {
            let name: Rc<str> = own.map_or_else(|| name.clone(), |own| format!("{own}!{name}").into());
            let given = match self.symbols[*s as usize].clone() {
                Symbol::Op(op) => {
                    let all = params.iter().chain(&op.params).copied().collect();
                    let body = op.body.with(&subs, m.constant, &self.symbols);
                    let mut of = op.of.clone();
                    // An unnamed instance has what a module without declarations defines as it is there.
                    if own.is_some() || !self.free.contains(s) {
                        of.layers.splice(0..0, layer.clone());
                    }
                    let mut op = self.defined(at, &name, all, body, of)?;
                    if self.facts.contains(s) {
                        // SANY doesn't count the levels of a theorem's arguments, and takes each but the last for one in a `'`.
                        let op = Rc::make_mut(&mut op);
                        op.fact = true;
                        op.counts.fill(false);
                        if let Some((_, others)) = op.free.split_last_mut() {
                            others.fill(false);
                        }
                    }
                    Symbol::Op(op)
                }
                Symbol::Instance { arity, open } => Symbol::Instance { arity: arity + crate::lexer::small(params.len()), open },
                other => other,
            };
            let given = self.symbol(given);
            if self.facts.contains(s) {
                self.facts.insert(given);
            }
            if own.is_none() && self.free.contains(s) {
                self.free.insert(given);
            }
            made.push((name, given));
        }
        if let Some(own) = own {
            let s = self.symbol(Symbol::Instance { arity: crate::lexer::small(params.len()), open: m.open });
            made.push((own.into(), s));
        }
        Ok(made)
    }

    /// A name of the module around an instance, for the one of the same name that is declared in its module.
    fn same(&mut self, s: Sym, arity: u32, name: &str, module: &str, at: u32) -> Out<Arg> {
        // In place of an operator SANY takes one with another number of arguments.
        if arity == 0 && self.arities(s).is_some_and(|a| !a.is_empty()) {
            return self.wrong(at, format!("`{name}` takes no arguments in `{module}`, and here it does"));
        }
        Ok(match self.symbols[s as usize].clone() {
            Symbol::Declared { level, .. } if arity > 0 => {
                Arg { info: Info { level, from: [s].into(), all: [s].into(), ..Info::default() }, op: Some(Given::Param(s)) }
            }
            Symbol::Op(op) if arity > 0 => Arg::operator(op),
            Symbol::Open => Arg { info: Info::default(), op: Some(Given::Open) },
            Symbol::Instance { .. } => return self.wrong(at, format!("`{name}` is declared in `{module}`, and here it is an instance")),
            _ => Arg { info: self.apply(at, name, s, &[])?, op: None },
        })
    }

    /// Whether `arg` may be put in place of `name`.
    fn fits(&self, at: u32, module: &str, m: &Has, name: &str, s: Sym, arg: &Arg) -> Out<()> {
        let level = arg.info.level;
        let own = if let Symbol::Declared { level, .. } = self.symbols[s as usize] { level } else { TEMPORAL };
        let most = m.asks.most.get(&s).copied().unwrap_or(TEMPORAL).min(if m.constant { TEMPORAL } else { own });
        if level > most {
            let what = if most == TEMPORAL { "" } else { taken(most) };
            return self.wrong(at, format!("what is put in place of `{name}` of `{module}` is {}, and it takes {what}", called(level)));
        }
        let Some(Given::Op(op)) = &arg.op else { return Ok(()) };
        if op.fact {
            return Ok(());
        }
        if op.free.contains(&false) {
            return self.wrong(at, format!("what is put in place of `{name}` of `{module}` has its parameter in a `'` or an `ENABLED`"));
        }
        for (k, &most) in (0..).zip(&op.most) {
            if m.asks.takes.get(&(s, k)).is_some_and(|&l| most < l) {
                return self.wrong(at, format!("what is put in place of `{name}` of `{module}` takes {}, and is given more", taken(most)));
            }
        }
        Ok(())
    }

    fn fit_together(&self, at: u32, module: &str, m: &Has, subs: &[(Sym, Arg)]) -> Out<()> {
        let put = |s: Sym| subs.iter().find(|p| p.0 == s).map(|p| &p.1);
        for &(f, k, s) in &m.asks.within {
            let (Some(op), Some(b)) = (put(f), put(s)) else { continue };
            if let Some(Given::Op(op)) = &op.op
                && !op.fact
                && op.most.get(k as usize).is_some_and(|&most| b.info.level > most)
            {
                return self.wrong(at, format!("what is put in place of an operator of `{module}` takes less than it is given"));
            }
        }
        Ok(())
    }
}

impl Floor {
    /// Not its body, of which SANY makes an instance's operators.
    fn raise(&self, op: &mut Op) {
        op.info.leveled(&self.least);
        op.info.all.extend(&self.least.all);
    }
}

impl Info {
    /// This in an instance: `subs` are what its module's names stand for.
    fn with(&self, subs: &[(Sym, Arg)], constant: bool, symbols: &[Symbol]) -> Self {
        let put = |s: Sym| subs.iter().find(|p| p.0 == s).map(|p| &p.1);
        let mut whole = Self::of_level(self.level);
        for &s in &self.from {
            match put(s) {
                Some(a) => whole.leveled(&a.info),
                None => _ = whole.from.insert(s),
            }
        }
        for &s in &self.all {
            let own = Self { all: [s].into(), ..Self::default() };
            let put = put(s).map_or(&own, |a| &a.info);
            whole.names(put);
            if self.fixed.contains(&s) {
                whole.fixed.extend(&put.all);
            }
        }
        let mut limit = |s: Sym, level: u8| match put(s) {
            Some(a) => a.info.from.iter().for_each(|&s| at_most(&mut whole.most, s, level)),
            None => at_most(&mut whole.most, s, level),
        };
        for (&s, &level) in &self.most {
            limit(
                s,
                match symbols[s as usize] {
                    Symbol::Declared { is: Is::Constant, .. } if !constant => CONSTANT,
                    Symbol::Declared { is: Is::Variable, .. } if !constant => STATE,
                    _ => level,
                },
            );
        }
        for &(f, k, s) in &self.within {
            if let Some(Arg { op: Some(Given::Op(op)), .. }) = put(f) {
                limit(s, op.most.get(k as usize).copied().unwrap_or(TEMPORAL));
            }
        }
        for (&(f, k), &level) in &self.takes {
            match put(f).map(|a| &a.op) {
                None => at_least(&mut whole.takes, (f, k), level),
                Some(Some(Given::Param(p))) => at_least(&mut whole.takes, (*p, k), level),
                Some(_) => {}
            }
        }
        for &(f, k, s) in &self.within {
            let op = put(f).map(|a| &a.op);
            let f = match op {
                None => f,
                Some(Some(Given::Param(p))) => *p,
                Some(_) => continue,
            };
            match put(s) {
                Some(a) => {
                    at_least(&mut whole.takes, (f, k), a.info.level);
                    if op.is_some() {
                        whole.within.extend(a.info.from.iter().map(|&s| (f, k, s)));
                    }
                }
                None => _ = whole.within.insert((f, k, s)),
            }
            // SANY keeps this as it was for a parameter of the definition.
            if op.is_none() {
                whole.within.insert((f, k, s));
            }
        }
        whole
    }
}
