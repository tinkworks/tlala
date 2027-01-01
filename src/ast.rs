//! A parsed module: what the parser gives the evaluator.
//!
//! A [`Tree`] is a few flat tables. An expression is a node of 16 bytes that names its parts by their
//! numbers in a table ([`ExprId`], [`BoundId`], …), lists of parts are runs of numbers in one more table
//! ([`List`]), and a name or a literal is its place in the text, which the tree keeps. So a tree is built
//! with a handful of allocations, however many nodes it has, and is dropped without a walk.
//!
//! It is as deep as a chain is long: `1 + 1 + …` with a million terms is a million levels of
//! [`Expr::Infix`], from a parser that doesn't recurse to read it. So a walk over the tree keeps a stack
//! of its own, or stays in what the parser's limit on nesting bounds (#36).
//!
//! The tree has no node for parentheses: what they group is its shape, but for [`Fact::Grouped`]. So text written from a tree
//! needs them wherever a part would read differently without, which is `src/print.rs`'s work.

use crate::lexer::{Span, Tok, place, small, step_level, unescaped};
use std::borrow::Cow;
use std::marker::PhantomData;
use std::num::NonZeroU32;
use std::ops::Index;

/// `n` as the tables hold it: from 1, so that an `Option` of an id takes no more room.
fn number(n: usize) -> NonZeroU32 {
    NonZeroU32::MIN.saturating_add(small(n))
}

/// The `n` that [`number`] was given.
fn index(number: NonZeroU32) -> usize {
    number.get() as usize - 1
}

/// The number of an item in one of a tree's tables.
pub(crate) trait Id: Copy {
    fn from_number(number: NonZeroU32) -> Self;
    fn number(self) -> NonZeroU32;
}

/// What one of a tree's tables holds.
pub(crate) trait Item: Sized {
    type Id: Id;
    fn table(tree: &mut Tree) -> &mut Vec<Self>;
}

macro_rules! tables {
    ($($id:ident $item:ident $table:ident $what:literal)*) => { $(
        #[doc = concat!("The number of ", $what, " in its [`Tree`].")]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub(crate) struct $id(NonZeroU32);

        impl Id for $id {
            fn from_number(number: NonZeroU32) -> Self {
                Self(number)
            }
            fn number(self) -> NonZeroU32 {
                self.0
            }
        }

        impl Item for $item {
            type Id = $id;
            fn table(tree: &mut Tree) -> &mut Vec<Self> {
                &mut tree.$table
            }
        }
    )* };
}

tables! {
    ExprId Node nodes "an expression"
    BoundId Bound bounds "a bound"
    DefId Def defs "a definition"
    UpdateId Update updates "an update of an `EXCEPT`"
    InstanceId Instance instances "an `INSTANCE`"
    AssumeId AssumeProve assumes "an `ASSUME ... PROVE ...`"
    LetPartId LetPart lets "a part of a `LET`"
    ModuleId Module modules "a module"
}

/// Items in the order they were written; [`Tree::list`] gives them.
#[derive(Clone, Copy, Debug)]
pub(crate) struct List<T> {
    /// Where its length is in [`Tree::lists`]; the items are after it.
    start: u32,
    of: PhantomData<T>,
}

impl<T> List<T> {
    /// The list of nothing, at the start of the table: every empty list is this one.
    pub(crate) const EMPTY: Self = Self { start: 0, of: PhantomData };

    pub(crate) fn is_empty(self) -> bool
    where
        T: Copy,
    {
        self.start == 0
    }
}

/// One module of a text, and all that is in it.
pub(crate) struct Tree {
    src: String,
    nodes: Vec<Node>,
    lists: Vec<NonZeroU32>,
    bounds: Vec<Bound>,
    defs: Vec<Def>,
    updates: Vec<Update>,
    instances: Vec<Instance>,
    assumes: Vec<AssumeProve>,
    lets: Vec<LetPart>,
    /// The nested modules, and last the one that holds them.
    modules: Vec<Module>,
}

/// An expression, and the byte it is at: its operator's if it is an infix or postfix one, else its first.
pub(crate) struct Node {
    at: u32,
    expr: Expr,
}

const _: () = assert!(size_of::<Node>() == 16);

impl Index<ExprId> for Tree {
    type Output = Expr;
    fn index(&self, id: ExprId) -> &Expr {
        &self.nodes[index(id.0)].expr
    }
}

macro_rules! indexed {
    ($($id:ident $item:ident $table:ident)*) => { $(
        impl Index<$id> for Tree {
            type Output = $item;
            fn index(&self, id: $id) -> &$item {
                &self.$table[index(id.0)]
            }
        }
    )* };
}

indexed! {
    BoundId Bound bounds
    DefId Def defs
    UpdateId Update updates
    InstanceId Instance instances
    AssumeId AssumeProve assumes
    LetPartId LetPart lets
    ModuleId Module modules
}

/// Making a tree.
impl Tree {
    /// A tree without a module yet, with room for the expressions of most texts of `len` bytes. Room that
    /// isn't used takes no memory, and tables that grow would be copied.
    pub(crate) fn new(len: usize) -> Self {
        let mut lists = Vec::with_capacity(len / 8 + 1);
        lists.push(number(0));
        Self {
            src: String::new(),
            nodes: Vec::with_capacity(len / 8),
            lists,
            bounds: Vec::new(),
            defs: Vec::new(),
            updates: Vec::new(),
            instances: Vec::new(),
            assumes: Vec::new(),
            lets: Vec::new(),
            modules: Vec::new(),
        }
    }

    /// Gives the tree the text its names are in.
    pub(crate) fn with_text(mut self, src: String) -> Self {
        self.src = src;
        self
    }

    pub(crate) fn add<T: Item>(&mut self, item: T) -> T::Id {
        let table = T::table(self);
        let id = T::Id::from_number(number(table.len()));
        table.push(item);
        id
    }

    pub(crate) fn node(&mut self, at: u32, expr: Expr) -> ExprId {
        self.add(Node { at, expr })
    }

    /// The list of the items with these numbers.
    pub(crate) fn add_list<T: Id>(&mut self, items: impl ExactSizeIterator<Item = NonZeroU32>) -> List<T> {
        if items.len() == 0 {
            return List::EMPTY;
        }
        let start = small(self.lists.len());
        self.lists.push(number(items.len()));
        self.lists.extend(items);
        List { start, of: PhantomData }
    }
}

/// Reading a tree. An id's item is `tree[id]`.
impl Tree {
    fn items<T>(&self, list: List<T>) -> &[NonZeroU32] {
        let at = list.start as usize;
        &self.lists[at + 1..][..index(self.lists[at])]
    }

    pub(crate) fn list<T: Id>(&self, list: List<T>) -> impl ExactSizeIterator<Item = T> + DoubleEndedIterator {
        self.items(list).iter().map(|&n| T::from_number(n))
    }

    /// A list that holds pairs: a record's fields and their values, a `CASE`'s conditions and theirs.
    pub(crate) fn pairs(&self, list: List<ExprId>) -> impl ExactSizeIterator<Item = (ExprId, ExprId)> {
        self.items(list).as_chunks().0.iter().map(|&[a, b]| (ExprId(a), ExprId(b)))
    }

    /// The one item of a list that has no other.
    pub(crate) fn only<T: Id>(&self, list: List<T>) -> Option<T> {
        let mut items = self.list(list);
        items.next().filter(|_| items.len() == 0)
    }

    /// The line and column an expression, a definition or a step is at (see [`Tree::at`]).
    pub(crate) fn place(&self, at: u32) -> (usize, usize) {
        place(&self.src, at)
    }

    /// The byte an expression is at.
    pub(crate) fn at(&self, e: ExprId) -> u32 {
        self.nodes[index(e.0)].at
    }

    /// The byte an expression starts at, but for parentheses around it, which the tree doesn't have.
    pub(crate) fn start(&self, mut e: ExprId) -> u32 {
        while let Expr::Infix(_, first, _) | Expr::Postfix(_, first) | Expr::Prime(first) = self[e] {
            e = first;
        }
        self.at(e)
    }

    pub(crate) fn text(&self, span: Span) -> &str {
        span.of(&self.src)
    }

    /// The whole file.
    pub(crate) fn source(&self) -> &str {
        &self.src
    }

    /// What a string holds.
    pub(crate) fn string(&self, inside: Span) -> Cow<'_, str> {
        unescaped(self.text(inside))
    }

    pub(crate) fn name(&self, name: Name) -> &str {
        match name {
            Name::Word(span) => self.text(span),
            Name::Op(op) => op.text(),
        }
    }

    /// The name of what a [`Expr::Call`] calls, a [`Expr::Label`] names or a [`Expr::Field`] picks; of any
    /// other expression, nothing.
    pub(crate) fn word(&self, e: ExprId) -> &str {
        match self[e] {
            Expr::Name(span) | Expr::Step(span) | Expr::Num(span) => self.text(span),
            Expr::Member(_, part) => self.word(part),
            Expr::Bool(b) => if b { Tok::True } else { Tok::False }.text(),
            Expr::At => Tok::At.text(),
            Expr::Op(op) => op.text(),
            _ => "",
        }
    }

    /// The definitions of a `LET`, without what it declares `RECURSIVE`.
    pub(crate) fn let_defs(&self, parts: List<LetPartId>) -> impl Iterator<Item = DefId> {
        self.list(parts).filter_map(|p| if let LetPart::Def(d) = self[p] { Some(d) } else { None })
    }

    /// The expressions in a definition: what a function's is over, and what it says.
    pub(crate) fn inside(&self, d: DefId) -> impl Iterator<Item = ExprId> {
        self.list(self[d].fn_bounds).filter_map(|b| self[b].set).chain([self[d].body])
    }

    /// Every module, nested ones first.
    pub(crate) fn modules(&self) -> &[Module] {
        &self.modules
    }

    /// Every `INSTANCE`, wherever it is.
    pub(crate) fn instances(&self) -> &[Instance] {
        &self.instances
    }

    pub(crate) fn module_ids(&self) -> impl Iterator<Item = ModuleId> {
        (0..self.modules.len()).map(|n| ModuleId(number(n)))
    }

    pub(crate) fn main_module(&self) -> ModuleId {
        ModuleId(number(self.modules.len() - 1))
    }

    /// Calls `f` with each expression directly in `e`, but for the names it binds and what it calls, and
    /// for a `LET` without its definitions.
    pub(crate) fn parts(&self, e: ExprId, f: &mut impl FnMut(ExprId)) {
        let bounds = |bounds: List<BoundId>, f: &mut dyn FnMut(ExprId)| self.list(bounds).filter_map(|b| self[b].set).for_each(f);
        match self[e] {
            Expr::Name(_)
            | Expr::Num(_)
            | Expr::Decimal(..)
            | Expr::Str(_)
            | Expr::Bool(_)
            | Expr::At
            | Expr::Step(_)
            | Expr::Op(_)
            | Expr::Member(..)
            | Expr::Instance(_) => {}
            Expr::Call(_, list)
            | Expr::Times(list)
            | Expr::And(list)
            | Expr::Or(list)
            | Expr::SetEnum(list)
            | Expr::Tuple(list)
            | Expr::If(list) => self.list(list).for_each(f),
            Expr::Apply(a, list) => {
                f(a);
                self.list(list).for_each(f);
            }
            Expr::Field(a, _)
            | Expr::Prefix(_, a)
            | Expr::Prime(a)
            | Expr::Postfix(_, a)
            | Expr::Label(_, a)
            | Expr::Lambda(_, a)
            | Expr::Let(_, a) => {
                f(a);
            }
            Expr::Infix(_, a, b) | Expr::FunctionSet(a, b) | Expr::BoxAction(a, b) | Expr::AngleAction(a, b) | Expr::Fair(_, a, b) => {
                f(a);
                f(b);
            }
            Expr::Forall(b, a) | Expr::Exists(b, a) | Expr::Temporal(_, b, a) | Expr::SetMap(a, b) | Expr::Function(b, a) => {
                bounds(b, f);
                f(a);
            }
            Expr::Choose(b, a) | Expr::SetFilter(b, a) => {
                if let Some(set) = self[b].set {
                    f(set);
                }
                f(a);
            }
            Expr::Record(pairs) | Expr::RecordSet(pairs) => self.pairs(pairs).for_each(|(_, a)| f(a)),
            Expr::Case(arms, other) => self.list(arms).chain(other).for_each(f),
            Expr::Except(a, updates) => {
                f(a);
                for u in self.list(updates) {
                    self.list(self[u].path).filter(|&s| !matches!(self[s], Expr::Name(_))).for_each(&mut *f);
                    f(self[u].value);
                }
            }
        }
    }

    /// Calls `f` with each name that `e` itself binds in its parts, but not those of a `LET`.
    pub(crate) fn binds<'a>(&'a self, e: ExprId, f: &mut impl FnMut(&'a str)) {
        let mut all = |bound: BoundId| self.list(self[bound].vars).for_each(|v| f(self.word(v)));
        match self[e] {
            Expr::Forall(b, _) | Expr::Exists(b, _) | Expr::Temporal(_, b, _) | Expr::SetMap(_, b) | Expr::Function(b, _) => {
                self.list(b).for_each(all);
            }
            Expr::Choose(b, _) | Expr::SetFilter(b, _) => all(b),
            Expr::Lambda(names, _) => self.list(names).for_each(|n| f(self.word(n))),
            _ => {}
        }
    }

    /// The level of a proof with these steps in one of level `outer`, or -1 for the outermost: the number in its first
    /// step, or the next.
    pub(crate) fn proof_level(&self, steps: &[Step], outer: i64) -> i64 {
        steps.first().and_then(|s| step_level(self.text(s.name))).filter(|&l| l >= 0).unwrap_or(outer + 1)
    }

    /// The name of a step in a proof of this level, as an expression has it: `<1>2` for `<01>2.`; nothing for `<1>`.
    pub(crate) fn step_name(&self, name: Span, level: i64) -> Option<String> {
        let (_, name) = self.text(name).split_once('>')?;
        let end = name.find(|c: char| !c.is_ascii_alphanumeric() && c != '_').unwrap_or(name.len());
        (end > 0).then(|| format!("<{level}>{}", &name[..end]))
    }

    /// Whether some expression is so.
    pub(crate) fn has(&self, f: impl Fn(&Expr) -> bool) -> bool {
        self.nodes.iter().any(|n| f(&n.expr))
    }

    /// Whether some `ASSUME` has a label.
    pub(crate) fn has_labeled_assume(&self) -> bool {
        self.assumes.iter().any(|a| !a.labels.is_empty())
    }

    /// Whether `e` has at most `n` expressions in it.
    pub(crate) fn at_most(&self, e: ExprId, n: usize) -> bool {
        let mut todo = vec![e];
        let mut seen = 0;
        while let Some(e) = todo.pop() {
            seen += 1;
            if seen > n {
                return false;
            }
            self.parts(e, &mut |p| todo.push(p));
            if let Expr::Let(defs, _) = self[e] {
                todo.extend(self.let_defs(defs).map(|d| self[d].body));
            }
        }
        true
    }

    /// The first decimal number that isn't in a proof, a `USE`, a `HIDE` or an `ASSUME ... PROVE`, in any module, whether or
    /// not something uses it.
    pub(crate) fn decimal(&self) -> Option<ExprId> {
        // Few specs have one, and only then is it worth asking where.
        if !self.nodes.iter().any(|n| matches!(n.expr, Expr::Decimal(..))) {
            return None;
        }
        let replaced = |i: InstanceId| self[i].with.iter().map(|w| w.1);
        let mut todo = Vec::new();
        for unit in self.modules.iter().flat_map(|m| &m.units) {
            match unit {
                Unit::Assume(_, e) => todo.push(*e),
                Unit::Theorem(t) => {
                    if let Stmt::Expr(e) = t.stmt {
                        todo.push(e);
                    }
                }
                Unit::Def(d) => todo.extend(self.inside(*d)),
                Unit::Instance { instance, .. } => todo.extend(replaced(*instance)),
                Unit::Constants(_) | Unit::Variables(_) | Unit::Recursive(_) | Unit::Use(_) | Unit::Module(_) => {}
            }
        }
        let mut first: Option<ExprId> = None;
        while let Some(e) = todo.pop() {
            self.parts(e, &mut |p| todo.push(p));
            match self[e] {
                Expr::Decimal(..) if first.is_none_or(|f| self.at(e) < self.at(f)) => first = Some(e),
                Expr::Let(parts, _) => todo.extend(self.let_defs(parts).flat_map(|d| self.inside(d))),
                Expr::Instance(i) => todo.extend(replaced(i)),
                // An instance has its arguments in what is called: `I(1.5)!Op(a)`.
                Expr::Call(called, _) => todo.push(called),
                Expr::Member(instance, _) => todo.push(instance),
                _ => {}
            }
        }
        first
    }

    /// The module that holds all else.
    pub(crate) fn module(&self) -> &Module {
        &self.modules[self.modules.len() - 1]
    }

    /// Its definitions.
    pub(crate) fn defs(&self) -> impl Iterator<Item = &Def> {
        self.module().units.iter().filter_map(|u| if let Unit::Def(d) = u { Some(&self[*d]) } else { None })
    }

    pub(crate) fn variables(&self) -> impl Iterator<Item = &str> {
        let names = self.module().units.iter().flat_map(|u| if let Unit::Variables(v) = u { v.as_slice() } else { &[] });
        names.map(|&v| self.text(v))
    }

    /// Whether a parameter, a bound name or a definition in a `LET` has the name of a variable, a constant or a definition of the
    /// module that comes before it.
    pub(crate) fn binds_declared(&self) -> bool {
        let word = |name: Name| if let Name::Word(span) = name { Some(span) } else { None };
        let declared = self.module().units.iter().flat_map(|u| match u {
            Unit::Variables(all) => all.clone(),
            Unit::Constants(all) => all.iter().filter_map(|d| word(d.name)).collect(),
            Unit::Def(d) => word(self[*d].name).into_iter().collect(),
            _ => Vec::new(),
        });
        let mut first = std::collections::HashMap::new();
        for span in declared {
            first.entry(self.text(span)).or_insert(span.from);
        }
        let defs = self.defs.iter().flat_map(|d| d.params.iter().map(|p| p.name).chain([d.name])).filter_map(word);
        let bound = self.bounds.iter().flat_map(|b| self.list(b.vars)).flat_map(|v| match self[v] {
            Expr::Name(span) => vec![span],
            Expr::Tuple(all) => self.list(all).filter_map(|v| if let Expr::Name(span) = self[v] { Some(span) } else { None }).collect(),
            _ => Vec::new(),
        });
        defs.chain(bound).any(|span| first.get(self.text(span)).is_some_and(|&at| at < span.from))
    }

    pub(crate) fn constants(&self) -> impl Iterator<Item = &Decl> {
        self.module().units.iter().flat_map(|u| if let Unit::Constants(c) = u { c.as_slice() } else { &[] })
    }
}

/// One module.
pub(crate) struct Module {
    pub(crate) name: Span,
    pub(crate) extends: Vec<Span>,
    pub(crate) units: Vec<Unit>,
    /// Where the `====` that ends it starts.
    pub(crate) end: u32,
}

pub(crate) enum Unit {
    Constants(Vec<Decl>),
    Variables(Vec<Span>),
    /// `ASSUME e`, `ASSUMPTION` or `AXIOM`, with its name if it has one: `ASSUME Name == e`.
    Assume(Option<Span>, ExprId),
    /// In a box, as `Use` is: they are large and rare, and every unit takes as much as the largest.
    Theorem(Box<Theorem>),
    Recursive(Vec<Decl>),
    Def(DefId),
    /// `USE` or `HIDE` outside a proof.
    Use(Box<Use>),
    /// `INSTANCE M WITH ...`, or `LOCAL INSTANCE ...`.
    Instance {
        local: bool,
        instance: InstanceId,
    },
    /// A module nested in this one.
    Module(ModuleId),
}

const _: () = assert!(size_of::<Unit>() <= 32);

/// `INSTANCE M WITH a <- e, + <- F`: the module, and what each of its constants and variables is
/// replaced by (a name, or an operator's symbol).
pub(crate) struct Instance {
    pub(crate) module: Span,
    pub(crate) with: Vec<(Name, ExprId)>,
}

/// `THEOREM Name == statement`, `LEMMA`, `PROPOSITION` or `COROLLARY`, with its proof if it has one.
/// tlala reads proofs but doesn't check them.
pub(crate) struct Theorem {
    pub(crate) name: Option<Span>,
    pub(crate) stmt: Stmt,
    pub(crate) proof: Option<Proof>,
}

/// What a theorem or a step asserts.
#[derive(Clone, Copy)]
pub(crate) enum Stmt {
    Expr(ExprId),
    AssumeProve(AssumeId),
}

/// `ASSUME a, NEW x, ... PROVE e`, with the labels written before it (`L :: ASSUME ...`).
pub(crate) struct AssumeProve {
    pub(crate) labels: Vec<Span>,
    /// Its two words as written: each with a `[]` before it (`[]ASSUME`, `[]PROVE`) or without.
    pub(crate) words: (Tok, Tok),
    pub(crate) assume: Vec<Assumption>,
    pub(crate) prove: ExprId,
}

pub(crate) enum Assumption {
    Expr(ExprId),
    /// `NEW x \in S`, `NEW VARIABLE v`, `STATE s`, `NEW F(_)`.
    New(NewDecl),
    Nested(AssumeId),
}

/// A symbol an `ASSUME` declares: its level (`CONSTANT`, `VARIABLE`, `STATE`, `ACTION` or `TEMPORAL`),
/// and for a constant the set it is in, if given.
pub(crate) struct NewDecl {
    pub(crate) level: &'static str,
    pub(crate) decl: Decl,
    pub(crate) set: Option<ExprId>,
}

/// A proof; they nest at most 100 deep, as in SANY.
pub(crate) enum Proof {
    Obvious,
    Omitted,
    By(Use),
    Steps(Vec<Step>),
}

/// The facts and definitions of a `BY`, `USE` or `HIDE`.
pub(crate) struct Use {
    /// The byte it starts at.
    pub(crate) at: u32,
    pub(crate) hide: bool,
    pub(crate) only: bool,
    pub(crate) facts: Vec<Fact>,
    pub(crate) defs: Vec<Fact>,
}

#[derive(Clone, Copy)]
pub(crate) enum Fact {
    Expr(ExprId),
    /// A name, a step or a part in parentheses, `(TT)`: SANY takes it for an expression, not for what it names.
    Grouped(ExprId),
    /// `MODULE Name`.
    Module(Span),
    /// An operator by its symbol: `DEF +`.
    Op(Tok),
}

/// One step of a proof: its number as written (`<1>2.`), what it says, and its proof.
pub(crate) struct Step {
    pub(crate) name: Span,
    pub(crate) body: StepBody,
    pub(crate) proof: Option<Proof>,
}

pub(crate) enum StepBody {
    Use(Use),
    Define(Vec<DefId>),
    Have(ExprId),
    /// `TAKE x, y` (bounds without a set) or `TAKE x \in S`.
    Take(List<BoundId>),
    Witness(List<ExprId>),
    Instance(InstanceId),
    Pick(List<BoundId>, ExprId),
    Case(ExprId),
    Assert {
        suffices: bool,
        stmt: Stmt,
    },
    Qed,
}

/// What a definition or a declaration names, or an `INSTANCE` replaces: a word, or an operator's symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Name {
    Word(Span),
    Op(Tok),
}

/// A declared operator: a constant, or a `RECURSIVE` one, with how many arguments it takes. An
/// operator symbol (`CONSTANT _**_`, `F(-. _)`) is named by its symbol.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Decl {
    pub(crate) name: Name,
    pub(crate) arity: u32,
}

/// `Name == body`, `Name(p, q) == body` or `f[x \in S] == body`; an operator symbol's definition
/// (`a ++ b ==`, `-. a ==`, `a ^+ ==`) is named by its symbol, with its operands as parameters.
pub(crate) struct Def {
    pub(crate) name: Name,
    pub(crate) params: Vec<Decl>,
    /// The bounds of a function definition `f[x \in S] == ...`; empty for an operator.
    pub(crate) fn_bounds: List<BoundId>,
    pub(crate) body: ExprId,
    pub(crate) local: bool,
    /// The byte it starts at, after `LOCAL`.
    pub(crate) at: u32,
}

/// What a `LET` holds, in the order written.
pub(crate) enum LetPart {
    /// `RECURSIVE f(_), g(_)`.
    Recursive(Vec<Decl>),
    Def(DefId),
}

/// What a quantifier, a set or a function binds, from a set or not: names, each a [`Expr::Name`], or
/// one tuple of names, an [`Expr::Tuple`].
#[derive(Clone, Copy)]
pub(crate) struct Bound {
    pub(crate) vars: List<ExprId>,
    pub(crate) set: Option<ExprId>,
}

/// `![a, b].c = e` in an `EXCEPT`.
#[derive(Clone, Copy)]
pub(crate) struct Update {
    /// Its steps: `[a, b]` is an [`Expr::Tuple`], `.c` an [`Expr::Name`].
    pub(crate) path: List<ExprId>,
    pub(crate) value: ExprId,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Expr {
    Name(Span),
    Num(Span),
    /// `1.5`: the numbers before and after the point, which may have spaces around it.
    Decimal(ExprId, ExprId),
    /// What is inside the quotes, escapes as written: [`Tree::string`] gives what it holds.
    Str(Span),
    Bool(bool),
    /// `@` in an `EXCEPT`: the value being replaced.
    At,
    /// A step of the proof it is in: `<1>2`, `<*>a`.
    Step(Span),
    /// `Op(a, b)`: what is called has a name ([`Tree::word`]), which may be a symbol: `+(a, b)`.
    Call(ExprId, List<ExprId>),
    /// `I!Op`: what an instance's module defines. The instance is a name, or an [`Expr::Call`] with its
    /// arguments, and what it has a name or a symbol.
    Member(ExprId, ExprId),
    /// `f[a, b]`.
    Apply(ExprId, List<ExprId>),
    /// An operator by its symbol, as an argument: `F(+, 0)`.
    Op(Tok),
    /// `r.field`, the field an [`Expr::Name`].
    Field(ExprId, ExprId),
    /// `~`, `-`, `SUBSET`, `UNION`, `DOMAIN`, `ENABLED`, `UNCHANGED`, `[]`, `<>`.
    Prefix(Tok, ExprId),
    /// Two operands and the operator between them; `\X` is [`Expr::Times`].
    Infix(Tok, ExprId, ExprId),
    /// `S \X T \X U`: a set of triples, all in one, as in SANY. `(S \X T) \X U` is a set of pairs,
    /// so its first set is a `Times` of its own.
    Times(List<ExprId>),
    Prime(ExprId),
    /// `a^+`, `a^*`, `a^#`.
    Postfix(Tok, ExprId),
    /// `P0:: e` or `P(x, y):: e`: a label, which is a name or a [`Expr::Call`] with names for arguments.
    Label(ExprId, ExprId),
    /// The body of `I == INSTANCE M`, which is all it can be.
    Instance(InstanceId),
    /// A `/\` junction list, or bullets of one.
    And(List<ExprId>),
    /// A `\/` junction list.
    Or(List<ExprId>),
    Forall(List<BoundId>, ExprId),
    Exists(List<BoundId>, ExprId),
    /// `\AA x, y : p` and `\EE x : p`, whose names are variables and have no set.
    Temporal(Tok, List<BoundId>, ExprId),
    /// Its bound has one variable or tuple, and a set or none.
    Choose(BoundId, ExprId),
    SetEnum(List<ExprId>),
    /// `{x \in S : P}`.
    SetFilter(BoundId, ExprId),
    /// `{e : x \in S}`.
    SetMap(ExprId, List<BoundId>),
    Tuple(List<ExprId>),
    /// Pairs of a field, an [`Expr::Name`], and its value ([`Tree::pairs`]).
    Record(List<ExprId>),
    /// `[a : S, b : T]`: pairs of a field and its set.
    RecordSet(List<ExprId>),
    /// `[x \in S |-> e]`.
    Function(List<BoundId>, ExprId),
    /// `[S -> T]`.
    FunctionSet(ExprId, ExprId),
    Except(ExprId, List<UpdateId>),
    /// The condition, then what follows `THEN` and `ELSE`.
    If(List<ExprId>),
    /// Pairs of a condition and its value, and `OTHER`'s value.
    Case(List<ExprId>, Option<ExprId>),
    Let(List<LetPartId>, ExprId),
    /// Its parameters, each an [`Expr::Name`], and its body.
    Lambda(List<ExprId>, ExprId),
    /// `[A]_v`.
    BoxAction(ExprId, ExprId),
    /// `<<A>>_v`.
    AngleAction(ExprId, ExprId),
    /// `WF_v(A)` (false) or `SF_v(A)` (true).
    Fair(bool, ExprId, ExprId),
}

/// Shows the module's name and how many units it has, not its tree, which may be too deep to
/// print by recursion.
impl std::fmt::Debug for Tree {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let m = self.module();
        f.debug_struct("Tree").field("name", &self.text(m.name)).field("units", &m.units.len()).finish_non_exhaustive()
    }
}
