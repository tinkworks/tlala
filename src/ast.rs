//! A parsed module: what the parser gives the evaluator.
//!
//! A tree is as deep as a chain is long: `1 + 1 + …` with a million terms is a million levels of
//! [`Expr::Infix`], from a parser that doesn't recurse to read it. So nothing here walks the tree
//! by recursion: [`Expr`], [`Module`] and [`AssumeProve`] drop with a stack of their own, and no
//! type that holds an expression derives `Debug`, `PartialEq` or `Clone`, which would recurse. A
//! walk over the tree keeps its own stack too (#36).
//!
//! The tree has no node for parentheses: what they group is its shape. So text written from a tree
//! needs them wherever a part would read differently without: around an operand by precedence, around
//! a [`Expr::Times`] that is a set of another, first or not, and after a label under an operator
//! (`a * L:: (b + c)`), as the parser's tests do (#48).

/// One module.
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

pub(crate) enum Unit {
    Constants(Vec<Decl>),
    Variables(Vec<String>),
    Assume(Expr),
    Theorem(Theorem),
    Recursive(Vec<Decl>),
    Def(Def),
    /// `USE` or `HIDE` outside a proof.
    Use(Use),
    /// `INSTANCE M WITH ...`, or `LOCAL INSTANCE ...`.
    Instance {
        local: bool,
        instance: Instance,
    },
    /// A module nested in this one.
    Module(Module),
}

/// `INSTANCE M WITH a <- e, + <- F`: the module, and what each of its constants and variables is
/// replaced by (a name, or an operator's symbol).
pub(crate) struct Instance {
    pub(crate) module: String,
    pub(crate) with: Vec<(String, Expr)>,
}

/// `THEOREM Name == statement`, `LEMMA`, `PROPOSITION` or `COROLLARY`, with its proof if it has one.
/// tlala reads proofs but doesn't check them.
pub(crate) struct Theorem {
    pub(crate) name: Option<String>,
    pub(crate) stmt: Stmt,
    pub(crate) proof: Option<Proof>,
}

/// What a theorem or a step asserts.
pub(crate) enum Stmt {
    Expr(Expr),
    AssumeProve(AssumeProve),
}

/// `ASSUME a, NEW x, ... PROVE e`, with the labels written before it (`L :: ASSUME ...`).
pub(crate) struct AssumeProve {
    pub(crate) labels: Vec<String>,
    pub(crate) assume: Vec<Assumption>,
    pub(crate) prove: Expr,
}

pub(crate) enum Assumption {
    Expr(Expr),
    /// `NEW x \in S`, `NEW VARIABLE v`, `STATE s`, `NEW F(_)`.
    New(NewDecl),
    Nested(AssumeProve),
}

/// A symbol an `ASSUME` declares: its level (`CONSTANT`, `VARIABLE`, `STATE`, `ACTION` or `TEMPORAL`),
/// and for a constant the set it is in, if given.
pub(crate) struct NewDecl {
    pub(crate) level: &'static str,
    pub(crate) decl: Decl,
    pub(crate) set: Option<Expr>,
}

pub(crate) enum Proof {
    Obvious,
    Omitted,
    By(Use),
    Steps(Vec<Step>),
}

/// The facts and definitions of a `BY`, `USE` or `HIDE`.
pub(crate) struct Use {
    pub(crate) hide: bool,
    pub(crate) only: bool,
    pub(crate) facts: Vec<Fact>,
    pub(crate) defs: Vec<Fact>,
}

pub(crate) enum Fact {
    Expr(Expr),
    /// `MODULE Name`.
    Module(String),
    /// An operator by its symbol: `DEF +`.
    Op(&'static str),
}

/// One step of a proof: its number as written (`<1>2.`), what it says, and its proof.
pub(crate) struct Step {
    pub(crate) name: String,
    pub(crate) line: usize,
    pub(crate) body: StepBody,
    pub(crate) proof: Option<Proof>,
}

pub(crate) enum StepBody {
    Use(Use),
    Define(Vec<Def>),
    Have(Expr),
    /// `TAKE x, y` (bounds without a set) or `TAKE x \in S`.
    Take(Vec<Bound>),
    Witness(Vec<Expr>),
    Instance(Instance),
    Pick(Vec<Bound>, Expr),
    Case(Expr),
    Assert {
        suffices: bool,
        stmt: Stmt,
    },
    Qed,
}

/// A declared operator: a constant, or a `RECURSIVE` one, with how many arguments it takes. An
/// operator symbol (`CONSTANT _**_`, `F(-. _)`) is named by its symbol.
#[derive(Debug)]
pub(crate) struct Decl {
    pub(crate) name: String,
    pub(crate) arity: usize,
}

/// `Name == body`, `Name(p, q) == body` or `f[x \in S] == body`; an operator symbol's definition
/// (`a ++ b ==`, `-. a ==`, `a ^+ ==`) is named by its symbol, with its operands as parameters.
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
pub(crate) enum Sel {
    Index(Vec<Expr>),
    Field(String),
}

pub(crate) enum Expr {
    Name(String),
    Num(String),
    Str(String),
    Bool(bool),
    /// `@` in an `EXCEPT`: the value being replaced.
    At,
    /// A step of the proof it is in: `<1>2`, `<*>a`.
    Step(String),
    /// `Op(a, b)`.
    Call(String, Vec<Expr>),
    /// `f[a, b]`.
    Apply(Box<Expr>, Vec<Expr>),
    /// An operator by its symbol, as an argument: `F(+, 0)`.
    Op(&'static str),
    /// `r.field`.
    Field(Box<Expr>, String),
    /// `~`, `-`, `SUBSET`, `UNION`, `DOMAIN`, `ENABLED`, `UNCHANGED`, `[]`, `<>`.
    Prefix(&'static str, Box<Expr>),
    /// Two operands and the operator between them; `\X` is [`Expr::Times`].
    Infix(&'static str, Box<Expr>, Box<Expr>),
    /// `S \X T \X U`: a set of triples, all in one, as in SANY. `(S \X T) \X U` is a set of pairs,
    /// so its first set is a `Times` of its own.
    Times(Vec<Expr>),
    Prime(Box<Expr>),
    /// `a^+`, `a^*`, `a^#`.
    Postfix(&'static str, Box<Expr>),
    /// `P0:: e` or `P(x, y):: e`: a label and its arguments.
    Label(String, Vec<String>, Box<Expr>),
    /// The body of `I == INSTANCE M`, which is all it can be.
    Instance(Instance),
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

/// Shows the module's name and how many units it has, not its tree, which may be too deep to
/// print by recursion.
impl std::fmt::Debug for Module {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Module").field("name", &self.name).field("units", &self.units.len()).finish_non_exhaustive()
    }
}

/// Nested modules drop one at a time: each is taken out of its parent first.
impl Drop for Module {
    fn drop(&mut self) {
        let inner =
            |units: &mut Vec<Unit>| std::mem::take(units).into_iter().filter_map(|u| if let Unit::Module(m) = u { Some(m) } else { None });
        let mut stack: Vec<Module> = inner(&mut self.units).collect();
        while let Some(mut m) = stack.pop() {
            stack.extend(inner(&mut m.units));
        }
    }
}

/// Nested `ASSUME`s drop one at a time, as modules do.
impl Drop for AssumeProve {
    fn drop(&mut self) {
        let inner = |assume: &mut Vec<Assumption>| {
            std::mem::take(assume).into_iter().filter_map(|a| if let Assumption::Nested(ap) = a { Some(ap) } else { None })
        };
        let mut stack: Vec<AssumeProve> = inner(&mut self.assume).collect();
        while let Some(mut ap) = stack.pop() {
            stack.extend(inner(&mut ap.assume));
        }
    }
}

/// An expression drops with a stack of its own: each one popped gives up the expressions it
/// holds, through definitions, bounds and `EXCEPT` paths too, before it drops.
impl Drop for Expr {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        self.give_up_parts(&mut stack);
        while let Some(mut e) = stack.pop() {
            e.give_up_parts(&mut stack);
        }
    }
}

impl Expr {
    /// Moves every expression this one holds into `out`, leaving [`Expr::At`] or nothing in its
    /// place.
    fn give_up_parts(&mut self, out: &mut Vec<Expr>) {
        fn take(e: &mut Expr) -> Expr {
            std::mem::replace(e, Expr::At)
        }
        fn bounds(bs: &mut [Bound], out: &mut Vec<Expr>) {
            out.extend(bs.iter_mut().filter_map(|b| b.set.take()));
        }
        fn named(fields: &mut Vec<(String, Expr)>, out: &mut Vec<Expr>) {
            out.extend(fields.drain(..).map(|(_, e)| e));
        }
        match self {
            Expr::Name(_) | Expr::Num(_) | Expr::Str(_) | Expr::Bool(_) | Expr::At | Expr::Step(_) | Expr::Op(_) => {}
            Expr::Call(_, es) | Expr::Times(es) | Expr::And(es) | Expr::Or(es) | Expr::SetEnum(es) | Expr::Tuple(es) => out.append(es),
            Expr::Apply(e, es) => {
                out.push(take(e));
                out.append(es);
            }
            Expr::Field(e, _) | Expr::Prefix(_, e) | Expr::Prime(e) | Expr::Postfix(_, e) | Expr::Label(_, _, e) | Expr::Lambda(_, e) => {
                out.push(take(e));
            }
            Expr::Infix(_, a, b) | Expr::FunctionSet(a, b) | Expr::BoxAction(a, b) | Expr::AngleAction(a, b) | Expr::Fair(_, a, b) => {
                out.push(take(a));
                out.push(take(b));
            }
            Expr::Instance(i) => named(&mut i.with, out),
            Expr::Forall(bs, e) | Expr::Exists(bs, e) | Expr::Function(bs, e) | Expr::SetMap(e, bs) => {
                bounds(bs, out);
                out.push(take(e));
            }
            Expr::Choose(_, set, e) => {
                out.extend(set.take().map(|s| *s));
                out.push(take(e));
            }
            Expr::SetFilter(b, e) => {
                out.extend(b.set.take());
                out.push(take(e));
            }
            Expr::Record(fields) | Expr::RecordSet(fields) => named(fields, out),
            Expr::Except(e, updates) => {
                out.push(take(e));
                for (path, value) in updates.drain(..) {
                    for sel in path {
                        if let Sel::Index(es) = sel {
                            out.extend(es);
                        }
                    }
                    out.push(value);
                }
            }
            Expr::If(c, t, e) => {
                out.push(take(c));
                out.push(take(t));
                out.push(take(e));
            }
            Expr::Case(arms, other) => {
                for (c, v) in arms.drain(..) {
                    out.push(c);
                    out.push(v);
                }
                out.extend(other.take().map(|o| *o));
            }
            Expr::Let(defs, e) => {
                for d in defs.iter_mut() {
                    bounds(&mut d.fn_bounds, out);
                    out.push(take(&mut d.body));
                }
                out.push(take(e));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Runs `f` on a thread with a 2 MiB stack, as a test thread has.
    fn on_2_mib(f: impl FnOnce() + Send) {
        std::thread::scope(|s| std::thread::Builder::new().stack_size(2 << 20).spawn_scoped(s, f).unwrap().join().unwrap());
    }

    fn name() -> Expr {
        Expr::Name("x".to_owned())
    }

    fn bound() -> Bound {
        Bound { vars: vec![Pattern::Name("x".to_owned())], set: Some(name()) }
    }

    fn def(body: Expr) -> Def {
        Def { name: "D".to_owned(), params: Vec::new(), fn_bounds: vec![bound()], body, local: false, line: 1 }
    }

    /// The `k`th way an expression holds another, holding `e`; `None` past the last.
    fn wrap(k: usize, e: Expr) -> Option<Expr> {
        let x = name;
        Some(match k {
            0 => Expr::Call("F".to_owned(), vec![e]),
            1 => Expr::Apply(Box::new(e), vec![x()]),
            2 => Expr::Apply(Box::new(x()), vec![e]),
            3 => Expr::Field(Box::new(e), "f".to_owned()),
            4 => Expr::Prefix("~", Box::new(e)),
            5 => Expr::Infix("+", Box::new(e), Box::new(x())),
            6 => Expr::Infix("=>", Box::new(x()), Box::new(e)),
            7 => Expr::Prime(Box::new(e)),
            8 => Expr::Postfix("^+", Box::new(e)),
            9 => Expr::Label("L".to_owned(), Vec::new(), Box::new(e)),
            10 => Expr::Instance(Instance { module: "M".to_owned(), with: vec![("a".to_owned(), e)] }),
            11 => Expr::And(vec![e]),
            12 => Expr::Or(vec![e]),
            13 => Expr::Forall(vec![bound()], Box::new(e)),
            14 => Expr::Exists(vec![Bound { vars: Vec::new(), set: Some(e) }], Box::new(x())),
            15 => Expr::Choose(Pattern::Name("x".to_owned()), Some(Box::new(e)), Box::new(x())),
            16 => Expr::Choose(Pattern::Name("x".to_owned()), None, Box::new(e)),
            17 => Expr::SetEnum(vec![e]),
            18 => Expr::SetFilter(Box::new(Bound { vars: Vec::new(), set: Some(e) }), Box::new(x())),
            19 => Expr::SetFilter(Box::new(bound()), Box::new(e)),
            20 => Expr::SetMap(Box::new(e), vec![bound()]),
            21 => Expr::SetMap(Box::new(x()), vec![Bound { vars: Vec::new(), set: Some(e) }]),
            22 => Expr::Tuple(vec![e]),
            23 => Expr::Record(vec![("a".to_owned(), e)]),
            24 => Expr::RecordSet(vec![("a".to_owned(), e)]),
            25 => Expr::Function(vec![bound()], Box::new(e)),
            26 => Expr::FunctionSet(Box::new(x()), Box::new(e)),
            27 => Expr::Except(Box::new(e), Vec::new()),
            28 => Expr::Except(Box::new(x()), vec![(vec![Sel::Field("f".to_owned())], e)]),
            29 => Expr::Except(Box::new(x()), vec![(vec![Sel::Index(vec![e])], x())]),
            30 => Expr::If(Box::new(e), Box::new(x()), Box::new(x())),
            31 => Expr::If(Box::new(x()), Box::new(x()), Box::new(e)),
            32 => Expr::Case(vec![(x(), e)], None),
            33 => Expr::Case(Vec::new(), Some(Box::new(e))),
            34 => Expr::Let(vec![def(e)], Box::new(x())),
            35 => Expr::Let(vec![def(x())], Box::new(e)),
            36 => Expr::Let(vec![Def { fn_bounds: vec![Bound { vars: Vec::new(), set: Some(e) }], ..def(x()) }], Box::new(x())),
            37 => Expr::Lambda(vec!["x".to_owned()], Box::new(e)),
            38 => Expr::BoxAction(Box::new(e), Box::new(x())),
            39 => Expr::AngleAction(Box::new(x()), Box::new(e)),
            40 => Expr::Fair(false, Box::new(x()), Box::new(e)),
            41 => Expr::Times(vec![e, x()]),
            _ => return None,
        })
    }

    /// Every way an expression holds another drops 100,000 levels of it on a 2 MiB stack, as do
    /// 100,000 nested modules and `ASSUME`s.
    #[test]
    fn deep_trees_drop_on_a_small_stack() {
        let n = 100_000;
        for k in 0.. {
            let Some(mut e) = wrap(k, name()) else { break };
            for _ in 1..n {
                e = wrap(k, e).unwrap();
            }
            on_2_mib(move || drop(e));
        }
        let mut m = Module { name: "M".to_owned(), extends: Vec::new(), units: Vec::new() };
        let mut ap = AssumeProve { labels: Vec::new(), assume: Vec::new(), prove: name() };
        for _ in 0..n {
            m = Module { name: "M".to_owned(), extends: Vec::new(), units: vec![Unit::Module(m), Unit::Assume(name())] };
            ap = AssumeProve { labels: Vec::new(), assume: vec![Assumption::Nested(ap), Assumption::Expr(name())], prove: name() };
        }
        on_2_mib(move || drop((m, ap)));
    }
}
