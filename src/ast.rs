//! A parsed module: what the parser gives the evaluator.

/// One module.
#[derive(Debug)]
pub(crate) struct Module {
    pub(crate) name: String,
    pub(crate) extends: Vec<String>,
    pub(crate) units: Vec<Unit>,
}

impl Module {
    pub(crate) fn defs(&self) -> impl Iterator<Item = &Def> {
        self.units.iter().filter_map(|u| if let Unit::Def(d) = u { Some(d) } else { None })
    }

    pub(crate) fn variables(&self) -> impl Iterator<Item = &String> {
        self.units.iter().flat_map(|u| if let Unit::Variables(v) = u { v.as_slice() } else { &[] })
    }

    pub(crate) fn constants(&self) -> impl Iterator<Item = &Decl> {
        self.units.iter().flat_map(|u| if let Unit::Constants(c) = u { c.as_slice() } else { &[] })
    }
}

#[derive(Debug)]
pub(crate) enum Unit {
    Constants(Vec<Decl>),
    Variables(Vec<String>),
    Assume(Expr),
    Theorem(Expr),
    Recursive(Vec<Decl>),
    Def(Def),
}

/// A declared operator: a constant, or a `RECURSIVE` one, with how many arguments it takes.
#[derive(Debug)]
pub(crate) struct Decl {
    pub(crate) name: String,
    pub(crate) arity: usize,
}

/// `Name == body`, `Name(p, q) == body` or `f[x \in S] == body`.
#[derive(Debug)]
pub(crate) struct Def {
    pub(crate) name: String,
    pub(crate) params: Vec<Decl>,
    /// The bounds of a function definition `f[x \in S] == ...`; empty for an operator.
    pub(crate) fn_bounds: Vec<Bound>,
    pub(crate) body: Expr,
    pub(crate) local: bool,
    pub(crate) line: usize,
}

/// What a quantifier, a set or a function binds: names or a tuple of names, from a set or not.
#[derive(Debug)]
pub(crate) struct Bound {
    pub(crate) vars: Vec<Pattern>,
    pub(crate) set: Option<Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Pattern {
    Name(String),
    Tuple(Vec<String>),
}

/// One step of an `EXCEPT` path: `[a, b]` or `.field`.
#[derive(Debug)]
pub(crate) enum Sel {
    Index(Vec<Expr>),
    Field(String),
}

#[derive(Debug)]
pub(crate) enum Expr {
    Name(String),
    Num(String),
    Str(String),
    Bool(bool),
    /// `@` in an `EXCEPT`: the value being replaced.
    At,
    /// `Op(a, b)`.
    Call(String, Vec<Expr>),
    /// `f[a, b]`.
    Apply(Box<Expr>, Vec<Expr>),
    /// `r.field`.
    Field(Box<Expr>, String),
    /// `~`, `-`, `SUBSET`, `UNION`, `DOMAIN`, `ENABLED`, `UNCHANGED`, `[]`, `<>`.
    Prefix(&'static str, Box<Expr>),
    Infix(&'static str, Box<Expr>, Box<Expr>),
    Prime(Box<Expr>),
    /// A `/\` junction list, or bullets of one.
    And(Vec<Expr>),
    /// A `\/` junction list.
    Or(Vec<Expr>),
    Forall(Vec<Bound>, Box<Expr>),
    Exists(Vec<Bound>, Box<Expr>),
    Choose(Pattern, Option<Box<Expr>>, Box<Expr>),
    SetEnum(Vec<Expr>),
    /// `{x \in S : P}`.
    SetFilter(Box<Bound>, Box<Expr>),
    /// `{e : x \in S}`.
    SetMap(Box<Expr>, Vec<Bound>),
    Tuple(Vec<Expr>),
    Record(Vec<(String, Expr)>),
    /// `[a : S, b : T]`.
    RecordSet(Vec<(String, Expr)>),
    /// `[x \in S |-> e]`.
    Function(Vec<Bound>, Box<Expr>),
    /// `[S -> T]`.
    FunctionSet(Box<Expr>, Box<Expr>),
    Except(Box<Expr>, Vec<(Vec<Sel>, Expr)>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Case(Vec<(Expr, Expr)>, Option<Box<Expr>>),
    Let(Vec<Def>, Box<Expr>),
    Lambda(Vec<String>, Box<Expr>),
    /// `[A]_v`.
    BoxAction(Box<Expr>, Box<Expr>),
    /// `<<A>>_v`.
    AngleAction(Box<Expr>, Box<Expr>),
    /// `WF_v(A)` (false) or `SF_v(A)` (true).
    Fair(bool, Box<Expr>, Box<Expr>),
}
