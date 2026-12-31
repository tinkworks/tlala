//! A tree as TLA+ text, which parses to the same tree: `parse(module(t))` is `t`, but for where things are.
//!
//! What the tree doesn't hold isn't printed: comments, `----` lines, which of its spellings an operator had
//! (`\leq` comes out as `<=`), and which of `THEOREM` and its like a theorem was.
//!
//! Operands are in parentheses unless precedence ([`order`]) groups them as the tree does, or they can't
//! read differently. Where SANY's grammar has a form of its own (`{x \in S : p}`, a step's `CASE`), what
//! would be taken for it is in parentheses too ([`Place`]). They count as nesting: a tree within a few
//! levels of the parser's limit may print as text past it.
//!
//! A tree is as deep as a chain is long (`src/ast.rs`), so nothing here recurses: what is left to print is
//! on a stack of [`Piece`]s, and one that has parts puts them there in its place.

use crate::ast::{
    AssumeId, Assumption, BoundId, Decl, DefId, Expr, ExprId, Fact, Id, InstanceId, LetPart, List, Module, ModuleId, Name, Proof, Step,
    StepBody, Stmt, Tree, Unit, UpdateId, Use,
};
use crate::lexer::{Span, Tok};
use crate::parser::{Order, Prec, infix, order, postfix, postfix_prec, prefix_prec};

/// The module that holds all else, and all that is in it.
#[cfg_attr(not(test), expect(dead_code, reason = "tear models (#8) show a spec's state with it"))]
pub(crate) fn module(tree: &Tree) -> String {
    print(tree, Piece::Units(tree.module()))
}

/// Text that two modules have the same of exactly if they say the same but for how `/\` and `\/` are written: as a list or
/// between operands, and in which of the two an item is that is a list itself. `v' = v` is `UNCHANGED v`, and the place that
/// an `assert` of `PlusCal` says it is at doesn't count. It isn't TLA+.
pub(crate) fn meaning(tree: &Tree) -> String {
    print_as(tree, Piece::Units(tree.module()), true)
}

/// One expression, as it can stand after a definition's `==`. Lines after its first are laid out for it to
/// start in the first column.
#[cfg_attr(not(test), expect(dead_code, reason = "tear models (#8) show a spec's state with it"))]
pub(crate) fn expr(tree: &Tree, e: ExprId) -> String {
    print(tree, Piece::Expr(e, Place::Alone))
}

fn print(tree: &Tree, all: Piece<'_>) -> String {
    print_as(tree, all, false)
}

fn print_as(tree: &Tree, all: Piece<'_>, flat: bool) -> String {
    let mut p = Printer { t: tree, out: String::new(), col: 0, flat, todo: vec![all] };
    while let Some(piece) = p.todo.pop() {
        let mark = p.todo.len();
        p.piece(piece);
        // The parts of a piece are added in the order they are read, and taken from the end.
        p.todo[mark..].reverse();
    }
    p.out
}

/// Where an expression stands, for whether it needs parentheses.
#[derive(Clone, Copy)]
enum Place {
    /// An operand of nothing: it ends at a word, a bracket, a comma or a new line.
    Alone,
    /// After a bracket or a comma where the parser takes `x \in` or `<<x, y>> \in` for a bound.
    Unbound,
    /// What a proof's step says, where `CASE` would be a step of its own kind.
    Step,
    /// An operator's argument, which may be any operator's symbol but `\X`: that one is an argument only
    /// in parentheses, or last in an instance's `WITH` before some units (`Parser::arg`).
    Arg,
    /// In parentheses already.
    Parenthesized,
    /// The operand to the left of an infix operator.
    Left(Prec),
    /// And to its right.
    Right(Prec),
    /// The operand of a prefix operator.
    Prefixed(Tok),
    /// The operand of a postfix operator.
    Postfixed,
    /// What `[x]` or `.f` applies to.
    Applied,
}

/// Something left to print.
enum Piece<'a> {
    Text(&'a str),
    /// A part of the source as written.
    Span(Span),
    /// An operator with a space on each side: `(+)` is an operator of its own, and `(*` starts a comment.
    Spaced(Tok),
    /// A new line, up to this many spaces.
    Line(usize),
    Expr(ExprId, Place),
    Bound(BoundId),
    Update(UpdateId),
    Decl(Decl),
    Def(DefId),
    Instance(InstanceId),
    Units(&'a Module),
    Module(ModuleId),
    Unit(&'a Unit),
    Stmt(Stmt),
    AssumeProve(AssumeId),
    Assumption(&'a Assumption),
    Use(&'a Use),
    Fact(Fact),
    /// A proof or a step, and how far in it is.
    Proof(&'a Proof, usize),
    Step(&'a Step, usize),
}

struct Printer<'a> {
    t: &'a Tree,
    out: String,
    /// How many characters the last line has: a junction list's bullets go under each other.
    col: usize,
    /// For [`meaning`].
    flat: bool,
    todo: Vec<Piece<'a>>,
}

impl<'a> Printer<'a> {
    /// Writes `s`, which has no line break.
    fn write(&mut self, s: &str) {
        // `[]ASSUME` is one token, whatever letters follow it.
        if self.out.ends_with("[]") && (s.starts_with("ASSUME") || s.starts_with("PROVE")) {
            self.write(" ");
        }
        self.out.push_str(s);
        self.col += s.chars().count();
    }

    /// A string's text in quotes; a tab is escaped, so that a column is a count of characters.
    fn string(&mut self, inside: Span) {
        let (t, mut quoted) = (self.t, String::from("\""));
        if self.flat && t.string(inside).starts_with("Failure of assertion at line ") {
            return self.write("\"Failure of assertion\"");
        }
        for c in t.string(inside).chars() {
            match c {
                '"' => quoted.push_str("\\\""),
                '\\' => quoted.push_str("\\\\"),
                '\n' => quoted.push_str("\\n"),
                '\t' => quoted.push_str("\\t"),
                c => quoted.push(c),
            }
        }
        quoted.push('"');
        self.write(&quoted);
    }

    // Adding pieces.

    fn text(&mut self, s: &'a str) {
        self.todo.push(Piece::Text(s));
    }

    fn alone(&mut self, e: ExprId) {
        self.todo.push(Piece::Expr(e, Place::Alone));
    }

    /// Pieces with `, ` between.
    fn commas(&mut self, pieces: impl Iterator<Item = Piece<'a>>) {
        for (i, piece) in pieces.enumerate() {
            if i > 0 {
                self.text(", ");
            }
            self.todo.push(piece);
        }
    }

    fn list<T: Id>(&mut self, items: List<T>, piece: impl Fn(T) -> Piece<'a>) {
        self.commas(self.t.list(items).map(piece));
    }

    fn exprs(&mut self, es: List<ExprId>, place: Place) {
        self.list(es, |e| Piece::Expr(e, place));
    }

    fn bounds(&mut self, bs: List<BoundId>) {
        self.list(bs, Piece::Bound);
    }

    /// `a |-> e, b |-> f`, with `sep` between a name and what it goes with.
    fn fields(&mut self, open: &'a str, fields: List<ExprId>, sep: &'a str) {
        self.text(open);
        for (i, (name, e)) in self.t.pairs(fields).enumerate() {
            self.text(if i > 0 { ", " } else { "" });
            self.text(self.t.word(name));
            self.text(sep);
            self.alone(e);
        }
        self.text("]");
    }

    /// `name(a, b)`, and only the name if there are no arguments.
    fn applied(&mut self, name: ExprId, args: List<ExprId>) {
        match self.t[name] {
            Expr::Op(op) => {
                self.text(" ");
                self.text(symbol(op));
            }
            Expr::Member(..) => self.todo.push(Piece::Expr(name, Place::Arg)),
            _ => self.text(self.t.word(name)),
        }
        if !args.is_empty() {
            self.text("(");
            self.exprs(args, Place::Arg);
            self.text(")");
        }
    }

    /// The subscript of an action, which is a name or in brackets of its own.
    fn subscript(&mut self, v: ExprId) {
        let bare = named(&self.t[v]) || matches!(self.t[v], Expr::Tuple(_));
        self.text(if bare { "" } else { "(" });
        self.alone(v);
        self.text(if bare { "" } else { ")" });
    }

    /// The variable that `v' = v` or `UNCHANGED v` leaves as it is.
    fn unchanged(&self, e: ExprId) -> Option<&'a str> {
        let t = self.t;
        let name = |e: ExprId| if let Expr::Name(v) = t[e] { Some(t.text(v)) } else { None };
        match t[e] {
            Expr::Infix(Tok::Eq, a, b) if let Expr::Prime(a) = t[a] => name(a).filter(|&v| name(b) == Some(v)),
            Expr::Prefix(Tok::Unchanged, a) => name(a),
            _ => None,
        }
    }

    /// Whether an expression is a `/\` or `\/` of others, and which.
    fn joins(&self, e: ExprId) -> Option<Tok> {
        match self.t[e] {
            Expr::And(_) | Expr::Infix(Tok::And, ..) => Some(Tok::And),
            Expr::Or(_) | Expr::Infix(Tok::Or, ..) => Some(Tok::Or),
            _ => None,
        }
    }

    /// The items of a `/\` or `\/`, and of those that are the same themselves, in brackets that nothing else has. A list
    /// of one item is that item.
    fn flattened(&mut self, e: ExprId, op: Tok) {
        let t = self.t;
        let (mut todo, mut items) = (vec![e], Vec::new());
        while let Some(e) = todo.pop() {
            match t[e] {
                Expr::And(list) | Expr::Or(list) if self.joins(e) == Some(op) || t.only(list).is_some() => todo.extend(t.list(list).rev()),
                Expr::Infix(_, a, b) if self.joins(e) == Some(op) => todo.extend([b, a]),
                _ => items.push(e),
            }
        }
        if let [only] = items[..] {
            return self.alone(only);
        }
        self.text(if op == Tok::And { "/\\(" } else { "\\/(" });
        self.commas(items.into_iter().map(|e| Piece::Expr(e, Place::Alone)));
        self.text(")");
    }

    #[expect(clippy::too_many_lines, reason = "one arm for each kind of piece")]
    fn piece(&mut self, piece: Piece<'a>) {
        let t = self.t;
        match piece {
            Piece::Text(s) => self.write(s),
            Piece::Span(span) => self.write(t.text(span)),
            Piece::Spaced(op) => {
                self.write(" ");
                self.write(symbol(op));
                self.write(" ");
            }
            Piece::Line(col) => {
                self.out.truncate(self.out.trim_end_matches(' ').len());
                self.out.push('\n');
                self.out.extend(std::iter::repeat_n(' ', col));
                self.col = col;
            }
            Piece::Expr(e, _)
                if self.flat
                    && let Some(op) = self.joins(e) =>
            {
                self.flattened(e, op);
            }
            Piece::Expr(e, _)
                if self.flat
                    && let Some(v) = self.unchanged(e) =>
            {
                self.text("UNCHANGED ");
                self.text(v);
            }
            Piece::Expr(e, place) if self.in_parentheses(e, place) => {
                self.text("(");
                self.todo.push(Piece::Expr(e, Place::Parenthesized));
                self.text(")");
            }
            Piece::Expr(e, _) => self.expr(e),
            Piece::Bound(b) => {
                self.exprs(t[b].vars, Place::Alone);
                if let Some(set) = t[b].set {
                    self.text(" \\in ");
                    self.alone(set);
                }
            }
            Piece::Update(u) => {
                self.text("!");
                for step in t.list(t[u].path) {
                    if let Expr::Tuple(args) = t[step] {
                        self.text("[");
                        self.exprs(args, Place::Alone);
                        self.text("]");
                    } else {
                        self.text(".");
                        self.text(t.word(step));
                    }
                }
                self.text(" = ");
                self.alone(t[u].value);
            }
            Piece::Decl(d) => self.decl(d),
            Piece::Def(d) => self.def(d),
            Piece::Instance(i) => {
                self.text("INSTANCE ");
                self.text(t.text(t[i].module));
                for (n, &(name, e)) in t[i].with.iter().enumerate() {
                    self.text(if n == 0 { " WITH " } else { ", " });
                    self.text(t.name(name));
                    self.text(" <- ");
                    self.todo.push(Piece::Expr(e, Place::Arg));
                }
            }
            Piece::Module(m) => self.todo.push(Piece::Units(&t[m])),
            Piece::Units(m) => self.units(m),
            Piece::Unit(u) => self.unit(u),
            Piece::Stmt(Stmt::Expr(e)) => self.alone(e),
            Piece::Stmt(Stmt::AssumeProve(a)) => self.todo.push(Piece::AssumeProve(a)),
            Piece::AssumeProve(a) => {
                for &label in &t[a].labels {
                    self.text(t.text(label));
                    self.text(" :: ");
                }
                self.text(t[a].words.0.text());
                self.text(" ");
                self.commas(t[a].assume.iter().map(Piece::Assumption));
                self.text(" ");
                self.text(t[a].words.1.text());
                self.text(" ");
                self.alone(t[a].prove);
            }
            Piece::Assumption(a) => match a {
                Assumption::Expr(e) => self.alone(*e),
                Assumption::Nested(a) => self.todo.push(Piece::AssumeProve(*a)),
                Assumption::New(new) => {
                    self.text("NEW ");
                    self.text(new.level);
                    self.text(" ");
                    self.todo.push(Piece::Decl(new.decl));
                    if let Some(set) = new.set {
                        self.text(" \\in ");
                        self.alone(set);
                    }
                }
            },
            Piece::Use(u) => {
                self.text(if u.only { " ONLY" } else { "" });
                self.text(if u.facts.is_empty() { "" } else { " " });
                self.commas(u.facts.iter().map(|&f| Piece::Fact(f)));
                self.text(if u.defs.is_empty() { "" } else { " DEF " });
                self.commas(u.defs.iter().map(|&f| Piece::Fact(f)));
            }
            Piece::Fact(f) => match f {
                Fact::Expr(e) => self.alone(e),
                Fact::Grouped(e) => {
                    self.text("(");
                    self.todo.push(Piece::Expr(e, Place::Parenthesized));
                    self.text(")");
                }
                Fact::Module(m) => {
                    self.text("MODULE ");
                    self.todo.push(Piece::Span(m));
                }
                // `\X` is no expression, so it takes no parentheses; any other could start a definition
                // with the name after it (`BY -.` and then `x == 1`).
                Fact::Op(Tok::Times) => self.text(Tok::Times.text()),
                Fact::Op(op) => {
                    self.text("(");
                    self.todo.push(Piece::Spaced(op));
                    self.text(")");
                }
            },
            Piece::Proof(proof, col) => match proof {
                Proof::Obvious => self.text("OBVIOUS"),
                Proof::Omitted => self.text("OMITTED"),
                Proof::By(u) => {
                    self.text("BY");
                    self.todo.push(Piece::Use(u));
                }
                // Without the word, steps that start with `<*>` aren't a proof inside another.
                Proof::Steps(steps) => {
                    self.text("PROOF");
                    for step in steps {
                        self.todo.extend([Piece::Line(col), Piece::Step(step, col)]);
                    }
                }
            },
            Piece::Step(step, col) => self.step(step, col),
        }
    }

    /// `x`, `F(_, _)`, `_ + _`, `-. _` or `_ ^+`.
    fn decl(&mut self, d: Decl) {
        let name = self.t.name(d.name);
        match d.name {
            Name::Op(op) if postfix(op) => self.text("_ "),
            Name::Op(_) if d.arity == 2 => self.text("_ "),
            _ => {}
        }
        self.text(name);
        match d.name {
            Name::Op(op) if postfix(op) => {}
            Name::Op(_) => self.text(" _"),
            Name::Word(_) => {
                for i in 0..d.arity {
                    self.text(if i == 0 { "(_" } else { ", _" });
                }
                self.text(if d.arity > 0 { ")" } else { "" });
            }
        }
    }

    fn def(&mut self, d: DefId) {
        let t = self.t;
        let d = &t[d];
        self.text(if d.local { "LOCAL " } else { "" });
        let params = d.params.iter().map(|&p| Piece::Decl(p));
        match (d.name, &d.params[..]) {
            (Name::Op(op), &[a, b]) => self.todo.extend([Piece::Decl(a), Piece::Spaced(op), Piece::Decl(b)]),
            (Name::Op(op), _) if postfix(op) => {
                self.todo.extend(params);
                self.text(" ");
                self.text(op.text());
            }
            (Name::Op(op), _) => {
                self.text(op.text());
                self.text(" ");
                self.todo.extend(params);
            }
            (Name::Word(name), names) => {
                self.text(t.text(name));
                if !names.is_empty() {
                    self.text("(");
                    self.commas(params);
                    self.text(")");
                }
                if !d.fn_bounds.is_empty() {
                    self.text("[");
                    self.bounds(d.fn_bounds);
                    self.text("]");
                }
            }
        }
        self.text(" == ");
        self.alone(d.body);
    }

    fn units(&mut self, m: &'a Module) {
        self.text("---- MODULE ");
        self.todo.push(Piece::Span(m.name));
        self.text(" ----");
        for (i, &name) in m.extends.iter().enumerate() {
            if i == 0 {
                self.todo.push(Piece::Line(0));
            }
            self.text(if i == 0 { "EXTENDS " } else { ", " });
            self.todo.push(Piece::Span(name));
        }
        let mut before: Option<&Unit> = None;
        for unit in &m.units {
            self.todo.push(Piece::Line(0));
            // SANY needs a `----` between a nested module and a named theorem, and between
            // `WITH x <- -` and `USE`.
            let apart = match before {
                Some(Unit::Module(_)) => matches!(unit, Unit::Theorem(_)),
                Some(Unit::Instance { .. } | Unit::Def(_)) => matches!(unit, Unit::Use(_)),
                _ => false,
            };
            if apart {
                self.text("----");
                self.todo.push(Piece::Line(0));
            }
            self.todo.push(Piece::Unit(unit));
            before = Some(unit);
        }
        self.todo.push(Piece::Line(0));
        self.text("====");
    }

    fn unit(&mut self, unit: &'a Unit) {
        match unit {
            Unit::Constants(names) => {
                self.text("CONSTANTS ");
                self.commas(names.iter().map(|&d| Piece::Decl(d)));
            }
            Unit::Variables(names) => {
                self.text("VARIABLES ");
                self.commas(names.iter().map(|&v| Piece::Span(v)));
            }
            Unit::Recursive(names) => {
                self.text("RECURSIVE ");
                self.commas(names.iter().map(|&d| Piece::Decl(d)));
            }
            Unit::Assume(name, e) => {
                self.text("ASSUME ");
                self.name_of(*name);
                self.alone(*e);
            }
            Unit::Theorem(th) => {
                self.text("THEOREM ");
                self.name_of(th.name);
                self.todo.push(Piece::Stmt(th.stmt));
                self.proof(th.proof.as_ref(), 0);
            }
            Unit::Def(d) => self.todo.push(Piece::Def(*d)),
            Unit::Use(u) => {
                self.text(if u.hide { "HIDE" } else { "USE" });
                self.todo.push(Piece::Use(u));
            }
            Unit::Instance { local, instance } => {
                self.text(if *local { "LOCAL " } else { "" });
                self.todo.push(Piece::Instance(*instance));
            }
            Unit::Module(m) => self.todo.push(Piece::Module(*m)),
        }
    }

    /// `Name == ` before a theorem or an assumption that has one.
    fn name_of(&mut self, name: Option<Span>) {
        if let Some(name) = name {
            self.todo.push(Piece::Span(name));
            self.text(" == ");
        }
    }

    /// The proof of what is `col` in, on lines of its own.
    fn proof(&mut self, proof: Option<&'a Proof>, col: usize) {
        if let Some(proof) = proof {
            self.todo.extend([Piece::Line(col + 2), Piece::Proof(proof, col + 2)]);
        }
    }

    fn step(&mut self, step: &'a Step, col: usize) {
        self.todo.push(Piece::Span(step.name));
        self.text(" ");
        match &step.body {
            StepBody::Use(u) => {
                self.text(if u.hide { "HIDE" } else { "USE" });
                self.todo.push(Piece::Use(u));
            }
            StepBody::Define(defs) => {
                self.text("DEFINE");
                for &d in defs {
                    self.todo.extend([Piece::Line(col + 2), Piece::Def(d)]);
                }
            }
            StepBody::Have(e) => {
                self.text("HAVE ");
                self.alone(*e);
            }
            StepBody::Take(bounds) => {
                self.text("TAKE ");
                self.bounds(*bounds);
            }
            StepBody::Witness(es) => {
                self.text("WITNESS ");
                self.exprs(*es, Place::Alone);
            }
            StepBody::Instance(i) => self.todo.push(Piece::Instance(*i)),
            StepBody::Pick(bounds, e) => {
                self.text("PICK ");
                self.bounds(*bounds);
                self.text(" : ");
                self.alone(*e);
            }
            StepBody::Case(e) => {
                self.text("CASE ");
                self.alone(*e);
            }
            StepBody::Assert { suffices, stmt } => {
                self.text(if *suffices { "SUFFICES " } else { "" });
                self.todo.push(match *stmt {
                    Stmt::Expr(e) => Piece::Expr(e, Place::Step),
                    stmt @ Stmt::AssumeProve(_) => Piece::Stmt(stmt),
                });
            }
            StepBody::Qed => self.text("QED"),
        }
        self.proof(step.proof.as_ref(), col);
    }

    #[expect(clippy::too_many_lines, reason = "one arm for each form of expression")]
    fn expr(&mut self, e: ExprId) {
        let t = self.t;
        match t[e] {
            Expr::Name(s) | Expr::Num(s) | Expr::Step(s) => self.todo.push(Piece::Span(s)),
            Expr::Decimal(a, b) => {
                self.alone(a);
                self.text(".");
                self.alone(b);
            }
            Expr::Str(s) => self.string(s),
            Expr::Bool(_) | Expr::At => self.text(t.word(e)),
            Expr::Op(op) => self.todo.push(Piece::Spaced(op)),
            Expr::Call(name, args) => self.applied(name, args),
            Expr::Member(head, part) => {
                // `Arg`: what `!` picks from takes no parentheses, and is a name, a step or a symbol, or one of
                // them with arguments, or a part of it.
                match t[head] {
                    Expr::Op(_) => self.applied(head, List::EMPTY),
                    _ => self.todo.push(Piece::Expr(head, Place::Arg)),
                }
                self.text("!");
                match t[part] {
                    // `M!(x)`: the arguments follow, with their parentheses.
                    Expr::Op(Tok::LParen) => {}
                    Expr::Op(op) => self.text(symbol(op)),
                    _ => self.text(t.word(part)),
                }
            }
            Expr::Apply(f, args) => {
                self.todo.push(Piece::Expr(f, Place::Applied));
                self.text("[");
                self.exprs(args, Place::Unbound);
                self.text("]");
            }
            Expr::Field(r, name) => {
                self.todo.push(Piece::Expr(r, Place::Applied));
                self.text(".");
                self.text(t.word(name));
            }
            Expr::Prefix(op, a) => {
                self.text(op.text());
                self.text(if op.text().starts_with(char::is_alphabetic) { " " } else { "" });
                self.todo.push(Piece::Expr(a, Place::Prefixed(op)));
            }
            Expr::Prime(a) => {
                self.todo.push(Piece::Expr(a, Place::Postfixed));
                self.text("'");
            }
            Expr::Postfix(op, a) => {
                self.todo.push(Piece::Expr(a, Place::Postfixed));
                self.text(op.text());
            }
            Expr::Infix(op, a, b) => {
                let prec = binds(op);
                self.todo.push(Piece::Expr(a, Place::Left(prec)));
                self.text(" ");
                self.text(op.text());
                self.text(" ");
                self.todo.push(Piece::Expr(b, Place::Right(prec)));
            }
            Expr::Times(sets) => {
                let prec = binds(Tok::Times);
                for (i, set) in t.list(sets).enumerate() {
                    self.text(if i > 0 { " \\X " } else { "" });
                    self.todo.push(Piece::Expr(set, if i > 0 { Place::Right(prec) } else { Place::Left(prec) }));
                }
            }
            Expr::Label(label, e) => {
                match t[label] {
                    Expr::Call(name, args) => self.applied(name, args),
                    _ => self.applied(label, List::EMPTY),
                }
                self.text(" :: ");
                self.alone(e);
            }
            Expr::Instance(i) => self.todo.push(Piece::Instance(i)),
            Expr::And(items) => self.junction("/\\ ", items),
            Expr::Or(items) => self.junction("\\/ ", items),
            Expr::Forall(bounds, p) => self.binder("\\A ", bounds, p),
            Expr::Exists(bounds, p) => self.binder("\\E ", bounds, p),
            Expr::Temporal(op, bounds, p) => self.binder(if op == Tok::ForallTemporal { "\\AA " } else { "\\EE " }, bounds, p),
            Expr::Choose(bound, p) => {
                self.text("CHOOSE ");
                self.todo.push(Piece::Bound(bound));
                self.text(" : ");
                self.alone(p);
            }
            Expr::SetEnum(es) => {
                self.text("{");
                self.exprs(es, Place::Unbound);
                self.text("}");
            }
            Expr::SetFilter(bound, p) => {
                self.text("{");
                self.todo.push(Piece::Bound(bound));
                self.text(" : ");
                self.alone(p);
                self.text("}");
            }
            Expr::SetMap(e, bounds) => {
                self.text("{");
                self.todo.push(Piece::Expr(e, Place::Unbound));
                self.text(" : ");
                self.bounds(bounds);
                self.text("}");
            }
            Expr::Tuple(es) => {
                self.text("<<");
                self.exprs(es, Place::Alone);
                self.text(">>");
            }
            Expr::Record(fields) => self.fields("[", fields, " |-> "),
            Expr::RecordSet(fields) => self.fields("[", fields, " : "),
            Expr::Function(bounds, e) => {
                self.text("[");
                self.bounds(bounds);
                self.text(" |-> ");
                self.alone(e);
                self.text("]");
            }
            Expr::FunctionSet(a, b) => {
                self.text("[");
                self.todo.push(Piece::Expr(a, Place::Unbound));
                self.text(" -> ");
                self.alone(b);
                self.text("]");
            }
            Expr::Except(f, updates) => {
                self.text("[");
                self.todo.push(Piece::Expr(f, Place::Unbound));
                self.text(" EXCEPT ");
                self.list(updates, Piece::Update);
                self.text("]");
            }
            Expr::If(parts) => {
                for (word, part) in ["IF ", " THEN ", " ELSE "].into_iter().zip(t.list(parts)) {
                    self.text(word);
                    self.alone(part);
                }
            }
            Expr::Case(arms, other) => {
                self.text("CASE ");
                for (i, (condition, value)) in t.pairs(arms).enumerate() {
                    self.text(if i > 0 { " [] " } else { "" });
                    self.alone(condition);
                    self.text(" -> ");
                    self.alone(value);
                }
                if let Some(other) = other {
                    self.text(" [] OTHER -> ");
                    self.alone(other);
                }
            }
            Expr::Let(parts, e) => {
                let col = self.col;
                self.text("LET ");
                for (i, part) in t.list(parts).enumerate() {
                    if i > 0 {
                        self.todo.push(Piece::Line(col + 4));
                    }
                    match &t[part] {
                        LetPart::Recursive(names) => {
                            self.text("RECURSIVE ");
                            self.commas(names.iter().map(|&d| Piece::Decl(d)));
                        }
                        LetPart::Def(d) => self.todo.push(Piece::Def(*d)),
                    }
                }
                self.todo.push(Piece::Line(col));
                self.text("IN ");
                self.alone(e);
            }
            Expr::Lambda(names, e) => self.lambda(names, e),
            Expr::BoxAction(a, v) => {
                self.text("[");
                self.todo.push(Piece::Expr(a, Place::Unbound));
                self.text("]_");
                self.subscript(v);
            }
            Expr::AngleAction(a, v) => {
                self.text("<<");
                self.alone(a);
                self.text(">>_");
                self.subscript(v);
            }
            Expr::Fair(strong, v, a) => {
                self.text(if strong { "SF_" } else { "WF_" });
                self.subscript(v);
                self.text("(");
                // After a name the action is read as the name's argument.
                self.todo.push(Piece::Expr(a, if named(&t[v]) { Place::Arg } else { Place::Alone }));
                self.text(")");
            }
        }
    }

    fn binder(&mut self, word: &'a str, bounds: List<BoundId>, p: ExprId) {
        self.text(word);
        self.bounds(bounds);
        self.text(" : ");
        self.alone(p);
    }

    fn lambda(&mut self, names: List<ExprId>, e: ExprId) {
        self.text("LAMBDA ");
        self.exprs(names, Place::Alone);
        self.text(" : ");
        self.alone(e);
    }

    /// Bullets under each other from here on, with every line of an item right of its bullet.
    fn junction(&mut self, bullet: &'a str, items: List<ExprId>) {
        let col = self.col;
        for (i, item) in self.t.list(items).enumerate() {
            if i > 0 {
                self.todo.push(Piece::Line(col));
            }
            self.text(bullet);
            self.alone(item);
        }
    }

    // Parentheses.

    fn in_parentheses(&self, e: ExprId, place: Place) -> bool {
        let t = self.t;
        let expr = &t[e];
        // After a `CASE` without an `OTHER`, a `[]` that starts a definition, or another `CASE`'s arm, would
        // be one more arm. An operator's symbol could be taken for one applied to what follows.
        let alone = matches!(expr, Expr::Case(_, None) | Expr::Op(_)) || self.picks_symbol(e);
        // `r.SUBSET` and then `y == 1` would be a definition of `SUBSET y`.
        if let Expr::Field(_, name) = *expr
            && matches!(t.word(name), "SUBSET" | "UNION" | "DOMAIN" | "ENABLED" | "UNCHANGED")
        {
            return !matches!(place, Place::Applied | Place::Parenthesized);
        }
        match place {
            Place::Arg => matches!(expr, Expr::Op(Tok::Times)),
            Place::Parenthesized => false,
            Place::Alone => alone,
            Place::Unbound => alone || self.reads_as_bound(e),
            Place::Step => alone || matches!(expr, Expr::Case(..)),
            Place::Left(op) => match operator(expr) {
                Some(p) => is_times(expr, op) || order(p, op) != Order::Left,
                None => !self.whole(e),
            },
            Place::Right(op) => match operator(expr) {
                Some(p) => order(op, p) != Order::Right,
                None => !self.whole(e),
            },
            Place::Prefixed(op) => match *expr {
                Expr::Prime(_) | Expr::Postfix(..) => order(prefix_prec(op), postfix_prec(Tok::Prime)) != Order::Right,
                // `[]<>p` and `~~p`, but `- -a`, whose operators would be one.
                Expr::Prefix(inner, _) => {
                    let (a, b) = (prefix_prec(op), prefix_prec(inner));
                    inner == Tok::Minus || (a.lo, a.hi) != (b.lo, b.hi)
                }
                _ => !self.whole(e),
            },
            Place::Postfixed => !self.bracketed(e) && !matches!(expr, Expr::Prime(_) | Expr::Postfix(..)),
            // The dot of `<1>2.f` would be the step's.
            Place::Applied => {
                !self.bracketed(e)
                    || matches!(expr, Expr::Step(_))
                    // The dot of `M!1.f` would be the number's.
                    || matches!(*expr, Expr::Member(_, part) if matches!(t[part], Expr::Num(_)))
            }
        }
    }

    /// Whether an operand is one with no parentheses, whatever operators are around it.
    fn whole(&self, e: ExprId) -> bool {
        self.bracketed(e)
            || matches!(self.t[e], Expr::Prime(_) | Expr::Postfix(..) | Expr::BoxAction(..) | Expr::AngleAction(..) | Expr::Fair(..))
    }

    /// Whether what follows an expression, `[x]` and `.f` too, applies to all of it: it is a name or a
    /// literal, or ends with a bracket of its own.
    fn bracketed(&self, e: ExprId) -> bool {
        match self.t[e] {
            // `+(a, b)` after another symbol could be one with it.
            Expr::Call(name, _) => !self.starts_with_symbol(name),
            Expr::Member(..) => !self.starts_with_symbol(e) && !self.picks_symbol(e),
            Expr::Name(_)
            | Expr::Num(_)
            | Expr::Decimal(..)
            | Expr::Str(_)
            | Expr::Bool(_)
            | Expr::At
            | Expr::Step(_)
            | Expr::Apply(..)
            | Expr::Field(..)
            | Expr::SetEnum(_)
            | Expr::SetFilter(..)
            | Expr::SetMap(..)
            | Expr::Tuple(_)
            | Expr::Record(_)
            | Expr::RecordSet(_)
            | Expr::Function(..)
            | Expr::FunctionSet(..)
            | Expr::Except(..) => true,
            _ => false,
        }
    }

    /// Whether `e` is `M!+`, which could be taken for a symbol applied to what follows.
    fn picks_symbol(&self, e: ExprId) -> bool {
        matches!(self.t[e], Expr::Member(_, part) if matches!(self.t[part], Expr::Op(_)))
    }

    /// Whether what is called, or picked from, starts with an operator's symbol: `+`, or `+(a, b)!1`.
    fn starts_with_symbol(&self, mut e: ExprId) -> bool {
        loop {
            e = match self.t[e] {
                Expr::Op(_) => return true,
                Expr::Member(head, _) | Expr::Call(head, _) => head,
                _ => return false,
            }
        }
    }

    /// Whether an expression starts with an operand and `\in`. A name or a tuple there is a bound, and SANY
    /// takes more for one: `[TRUE \in S -> T]` and `{1 \in S : x \in T}` are errors to it.
    fn reads_as_bound(&self, mut e: ExprId) -> bool {
        loop {
            e = match self.t[e] {
                Expr::Infix(Tok::In, ..) => return true,
                Expr::Infix(_, a, _) => a,
                _ => return false,
            }
        }
    }
}

/// An operator's symbol where it stands for itself: `/\` and `\/` would start a list.
fn symbol(op: Tok) -> &'static str {
    match op {
        Tok::And => "\\land",
        Tok::Or => "\\lor",
        op => op.text(),
    }
}

/// How tight an infix operator binds.
fn binds(op: Tok) -> Prec {
    infix(op).unwrap_or_else(|| unreachable!("`{}` is not an infix operator", op.text()))
}

/// The operator an expression applies, if it is an infix or prefix one.
fn operator(e: &Expr) -> Option<Prec> {
    match *e {
        Expr::Infix(op, ..) => infix(op),
        Expr::Times(_) => infix(Tok::Times),
        Expr::Prefix(op, _) => Some(prefix_prec(op)),
        _ => None,
    }
}

/// Whether `e` is a product and `op` is `\X`: in a chain of it, a product in parentheses is a set of its own.
fn is_times(e: &Expr, op: Prec) -> bool {
    matches!(e, Expr::Times(_)) && op == binds(Tok::Times)
}

/// What a subscript can be without brackets.
fn named(e: &Expr) -> bool {
    matches!(e, Expr::Name(_) | Expr::Bool(_) | Expr::At)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::NewDecl;
    use crate::parser::parse;

    /// A tree written out in full, each node with its kind, so that two trees are the same if and only if
    /// this is. It shares nothing with the printer, and says all the tree holds but places in the text.
    struct Shape<'a>(&'a Tree);

    /// `kind(part, part)`.
    fn node(kind: &str, parts: impl IntoIterator<Item = String>) -> String {
        format!("{kind}({})", parts.into_iter().collect::<Vec<_>>().join(", "))
    }

    impl Shape<'_> {
        fn text(&self, span: Span) -> String {
            self.0.text(span).to_owned()
        }

        fn all(&self, es: List<ExprId>) -> String {
            node("", self.0.list(es).map(|e| self.expr(e)))
        }

        fn bounds(&self, bs: List<BoundId>) -> String {
            node("", self.0.list(bs).map(|b| self.bound(b)))
        }

        fn bound(&self, b: BoundId) -> String {
            node("Bound", [self.all(self.0[b].vars), format!("{:?}", self.0[b].set.map(|s| self.expr(s)))])
        }

        fn decl(&self, d: Decl) -> String {
            let word = matches!(d.name, Name::Word(_));
            format!("{word} {}/{}", self.0.name(d.name), d.arity)
        }

        fn decls(&self, ds: &[Decl]) -> String {
            node("Decls", ds.iter().map(|&d| self.decl(d)))
        }

        fn expr(&self, e: ExprId) -> String {
            let (t, sx) = (self.0, |e| self.expr(e));
            match t[e] {
                Expr::Name(s) => node("Name", [self.text(s)]),
                Expr::Num(s) => node("Num", [self.text(s)]),
                Expr::Step(s) => node("Step", [self.text(s)]),
                Expr::Decimal(a, b) => node("Decimal", [sx(a), sx(b)]),
                Expr::Str(s) => format!("{:?}", t.string(s)),
                Expr::Bool(b) => b.to_string(),
                Expr::At => "@".to_owned(),
                Expr::Op(op) => format!("Op({op:?})"),
                Expr::Call(f, a) => node("Call", [sx(f), self.all(a)]),
                Expr::Member(head, part) => node("Member", [sx(head), sx(part)]),
                Expr::Apply(f, a) => node("Apply", [sx(f), self.all(a)]),
                Expr::Field(r, f) => node("Field", [sx(r), sx(f)]),
                Expr::Prefix(op, a) => node("Prefix", [format!("{op:?}"), sx(a)]),
                Expr::Postfix(op, a) => node("Postfix", [format!("{op:?}"), sx(a)]),
                Expr::Infix(op, a, b) => node("Infix", [format!("{op:?}"), sx(a), sx(b)]),
                Expr::Times(es) => node("Times", [self.all(es)]),
                Expr::Prime(a) => node("Prime", [sx(a)]),
                Expr::Label(l, e) => node("Label", [sx(l), sx(e)]),
                Expr::Instance(i) => self.instance(i),
                Expr::And(es) => node("And", [self.all(es)]),
                Expr::Or(es) => node("Or", [self.all(es)]),
                Expr::Forall(bs, e) => node("Forall", [self.bounds(bs), sx(e)]),
                Expr::Exists(bs, e) => node("Exists", [self.bounds(bs), sx(e)]),
                Expr::Temporal(op, bs, e) => {
                    node(if op == Tok::ForallTemporal { "ForallTemporal" } else { "ExistsTemporal" }, [self.bounds(bs), sx(e)])
                }
                Expr::Choose(b, e) => node("Choose", [self.bound(b), sx(e)]),
                Expr::SetEnum(es) => node("SetEnum", [self.all(es)]),
                Expr::SetFilter(b, e) => node("SetFilter", [self.bound(b), sx(e)]),
                Expr::SetMap(e, bs) => node("SetMap", [sx(e), self.bounds(bs)]),
                Expr::Tuple(es) => node("Tuple", [self.all(es)]),
                Expr::Record(es) => node("Record", [self.all(es)]),
                Expr::RecordSet(es) => node("RecordSet", [self.all(es)]),
                Expr::Function(bs, e) => node("Function", [self.bounds(bs), sx(e)]),
                Expr::FunctionSet(a, b) => node("FunctionSet", [sx(a), sx(b)]),
                Expr::Except(f, us) => {
                    let update = |u: UpdateId| node("Update", [self.all(t[u].path), sx(t[u].value)]);
                    node("Except", std::iter::once(sx(f)).chain(t.list(us).map(update)))
                }
                Expr::If(es) => node("If", [self.all(es)]),
                Expr::Case(arms, other) => node("Case", [self.all(arms), format!("{:?}", other.map(sx))]),
                Expr::Let(parts, e) => {
                    let part = |p| match &t[p] {
                        LetPart::Recursive(names) => self.decls(names),
                        LetPart::Def(d) => self.def(*d),
                    };
                    node("Let", t.list(parts).map(part).chain([sx(e)]))
                }
                Expr::Lambda(names, e) => node("Lambda", [self.all(names), sx(e)]),
                Expr::BoxAction(a, v) => node("BoxAction", [sx(a), sx(v)]),
                Expr::AngleAction(a, v) => node("AngleAction", [sx(a), sx(v)]),
                Expr::Fair(strong, v, a) => node("Fair", [strong.to_string(), sx(v), sx(a)]),
            }
        }

        fn def(&self, d: DefId) -> String {
            let d = &self.0[d];
            let head = Decl { name: d.name, arity: 0 };
            node("Def", [d.local.to_string(), self.decl(head), self.decls(&d.params), self.bounds(d.fn_bounds), self.expr(d.body)])
        }

        fn instance(&self, i: InstanceId) -> String {
            let i = &self.0[i];
            let with = i.with.iter().map(|&(name, e)| format!("{} <- {}", self.decl(Decl { name, arity: 0 }), self.expr(e)));
            node("Instance", std::iter::once(self.text(i.module)).chain(with))
        }

        fn stmt(&self, s: Stmt) -> String {
            match s {
                Stmt::Expr(e) => self.expr(e),
                Stmt::AssumeProve(a) => self.assume_prove(a),
            }
        }

        fn assume_prove(&self, a: AssumeId) -> String {
            let a = &self.0[a];
            let assumption = |a: &Assumption| match a {
                Assumption::Expr(e) => self.expr(*e),
                Assumption::Nested(a) => self.assume_prove(*a),
                Assumption::New(NewDecl { level, decl, set }) => {
                    node("New", [(*level).to_owned(), self.decl(*decl), format!("{:?}", set.map(|s| self.expr(s)))])
                }
            };
            let labels = a.labels.iter().map(|&l| self.text(l));
            node(&format!("{:?}", a.words), labels.chain(a.assume.iter().map(assumption)).chain([self.expr(a.prove)]))
        }

        fn used(&self, u: &Use) -> String {
            let fact = |f: &Fact| match *f {
                // `M!+` is printed in parentheses either way, for what follows it.
                Fact::Grouped(e) if !matches!(self.0[e], Expr::Member(_, part) if matches!(self.0[part], Expr::Op(_))) => {
                    node("Grouped", [self.expr(e)])
                }
                Fact::Expr(e) | Fact::Grouped(e) => self.expr(e),
                Fact::Module(m) => node("Module", [self.text(m)]),
                Fact::Op(op) => format!("{op:?}"),
            };
            format!("Use {} {} {} {}", u.hide, u.only, node("", u.facts.iter().map(fact)), node("", u.defs.iter().map(fact)))
        }

        fn proof(&self, p: Option<&Proof>) -> String {
            match p {
                None => "None".to_owned(),
                Some(Proof::Obvious) => "Obvious".to_owned(),
                Some(Proof::Omitted) => "Omitted".to_owned(),
                Some(Proof::By(u)) => self.used(u),
                Some(Proof::Steps(steps)) => node("Steps", steps.iter().map(|s| self.step(s))),
            }
        }

        fn step(&self, s: &Step) -> String {
            let body = match &s.body {
                StepBody::Use(u) => self.used(u),
                StepBody::Define(defs) => node("Define", defs.iter().map(|&d| self.def(d))),
                StepBody::Have(e) => node("Have", [self.expr(*e)]),
                StepBody::Take(bs) => node("Take", [self.bounds(*bs)]),
                StepBody::Witness(es) => node("Witness", [self.all(*es)]),
                StepBody::Instance(i) => self.instance(*i),
                StepBody::Pick(bs, e) => node("Pick", [self.bounds(*bs), self.expr(*e)]),
                StepBody::Case(e) => node("StepCase", [self.expr(*e)]),
                StepBody::Assert { suffices, stmt } => node("Assert", [suffices.to_string(), self.stmt(*stmt)]),
                StepBody::Qed => "Qed".to_owned(),
            };
            node("Step", [self.text(s.name), body, self.proof(s.proof.as_ref())])
        }

        fn module(&self, m: &Module) -> String {
            let name = |n: Option<Span>| format!("{:?}", n.map(|n| self.text(n)));
            let unit = |u: &Unit| match u {
                Unit::Constants(ds) => node("Constants", [self.decls(ds)]),
                Unit::Variables(vs) => node("Variables", vs.iter().map(|&v| self.text(v))),
                Unit::Recursive(ds) => node("Recursive", [self.decls(ds)]),
                Unit::Assume(n, e) => node("Assume", [name(*n), self.expr(*e)]),
                Unit::Theorem(th) => node("Theorem", [name(th.name), self.stmt(th.stmt), self.proof(th.proof.as_ref())]),
                Unit::Def(d) => self.def(*d),
                Unit::Use(u) => self.used(u),
                Unit::Instance { local, instance } => format!("{local} {}", self.instance(*instance)),
                Unit::Module(m) => self.module(&self.0[*m]),
            };
            let extends = node("Extends", m.extends.iter().map(|&e| self.text(e)));
            format!("Module {} {extends}\n{}", self.text(m.name), m.units.iter().map(unit).collect::<Vec<_>>().join("\n"))
        }
    }

    /// Why `tree` isn't what its text parses to, if it isn't.
    fn differs(tree: &Tree) -> Option<String> {
        let text = module(tree);
        let want = Shape(tree).module(tree.module());
        let got = match parse(text.as_bytes(), None) {
            Ok(again) => Shape(&again).module(again.module()),
            Err(e) => format!("{e:?}"),
        };
        let first = want.lines().zip(got.lines()).find(|(a, b)| a != b);
        (want != got).then(|| format!("first difference: {first:#?}\nprinted as\n{text}"))
    }

    #[track_caller]
    fn round_trips(src: &str) -> String {
        let tree = parse(src.as_bytes(), None).unwrap_or_else(|e| panic!("{src}\n{e:?}"));
        if let Some(why) = differs(&tree) {
            panic!("{src}\n{why}");
        }
        module(&tree)
    }

    /// `X == {body}`, printed, from after its `==`.
    #[track_caller]
    fn body(src: &str) -> String {
        let text = round_trips(&format!("---- MODULE M ----\nX ==\n{src}\n===="));
        text.strip_prefix("---- MODULE M ----\nX == ").unwrap().strip_suffix("\n====").unwrap().to_owned()
    }

    #[test]
    fn real_specs_round_trip() {
        let corpus = [
            include_str!("../sany/corpus/proofs/ProofForms.tla"),
            include_str!("../sany/corpus/proofs/ProofNested100.tla"),
            include_str!("../sany/corpus/operators/OperatorForms.tla"),
            include_str!("../sany/corpus/operators/InstanceSymbolBeforeDefinition.tla"),
            include_str!("../sany/corpus/operators/InstanceSymbolBeforeProof.tla"),
            include_str!("../sany/corpus/operators/LocalInLet.tla"),
            include_str!("../sany/corpus/operators/NumberForms.tla"),
            include_str!("../sany/corpus/operators/TheoremAfterNested.tla"),
            include_str!("../sany/corpus/precedence/Junctions.tla"),
            include_str!("../sany/corpus/precedence/TabStops.tla"),
            include_str!("../sany/corpus/nesting/Parens300.tla"),
        ];
        for src in crate::SPECS.iter().chain(&corpus) {
            round_trips(src);
        }
    }

    /// Parentheses are where precedence needs them, and few other places.
    #[test]
    fn parentheses_follow_precedence() {
        for same in [
            "a + b * c - d",
            "~p /\\ q => r",
            "[][Next]_vars /\\ WF_vars(Next)",
            "[]<>p",
            "x' = [x EXCEPT ![a].b = @ + 1, !.c = 2]",
            "a \\X b \\X c",
            "F(( \\X ), 1)",
            "{( \\X )}",
            "(a \\X b) \\X c",
            "a - (b - c)",
            "-(-a)",
            "{x \\in S : x > 1}",
            "{(x \\in S)}",
            "f[(x \\in S)]",
            "F( + , LAMBDA x : x, -1)",
            "[A]_<<x, y>>",
            "(<1>2).f",
            "(\\A x \\in S : p) /\\ q",
            "\"a\\\"b\\\\\"",
        ] {
            // A step's number can only be in a proof.
            if same.contains("<1>") {
                round_trips(&format!("---- MODULE M ----\nTHEOREM p\n<1>2. p\n<1> QED BY {same}\n===="));
            } else {
                assert_eq!(body(same), same);
            }
        }
    }

    #[test]
    fn lists_and_lets_are_laid_out_in_columns() {
        let src = "/\\ a\n     /\\ \\/ b\n        \\/ LET RECURSIVE f(_)\n               f(n) == n\n           IN f(1)\n     /\\ c";
        assert_eq!(body(&format!("     {src}")), src);
    }

    /// What the parser once read and left out of the tree, so that no text of it could say it.
    #[test]
    fn names_of_assumptions_and_recursive_in_let_are_kept() {
        let src = "---- MODULE M ----\nASSUME A == TRUE\nX == LET RECURSIVE f(_), g(_)\n         f(n) == g(n)\n         g(n) == f(n)\n     \
                   IN f(1)\nTHEOREM []ASSUME a []PROVE b\n====";
        assert_eq!(round_trips(src), src);
    }

    /// A chain as long as the tree is deep prints without recursion, on a test thread's stack, and so do
    /// nested bullets.
    #[test]
    fn deep_trees_print() {
        let nested = |open: &str, close: &str, n: usize| format!("{}x{}", open.repeat(n), close.repeat(n));
        for src in [
            format!("x{}", " + x".repeat(100_000)),
            format!("x{}", "'".repeat(100_000)),
            format!("x{}", "[1]".repeat(100_000)),
            nested("/\\ ", "", 3_000),
            nested("<<", ">>", 3_000),
        ] {
            let module_of = |src: &str| parse(format!("---- MODULE M ----\nX == {src}\n====").as_bytes(), None).unwrap();
            let text = expr(&module_of(&src), module_of(&src).defs().next().unwrap().body);
            assert!(text == src, "{}…", &src[..20]);
        }
    }

    /// `BY (TT)` isn't `BY TT` to SANY.
    #[test]
    fn a_fact_keeps_its_parentheses() {
        let text = round_trips("---- MODULE M ----\nTHEOREM TT == TRUE\nTHEOREM TRUE BY (TT), TT, ( (* c *) TT!1), (TT /\\ TT)\n====");
        assert!(text.contains("BY (TT), TT, (TT!1), TT /\\ TT"), "{text}");
    }

    /// A field named as a prefix operator needs parentheses where a definition comes next (#50).
    #[test]
    fn a_field_named_as_an_operator_is_no_definition() {
        for word in ["SUBSET", "UNION", "DOMAIN", "ENABLED", "UNCHANGED"] {
            for body in ["(r.W)", "1 + (r.W)", "IF a THEN b ELSE (r.W)", "r.W.b", "\\A z \\in S : (r.W)", "LET q == (r.W) t == 1 IN t"] {
                let src = format!("---- MODULE M ----\nx == {}\ny == 1\n====", body.replace('W', word));
                round_trips(&src);
            }
        }
    }

    /// Generated modules: every form the parser reads, as text, for it reads more than the printer writes.
    mod props {
        use super::*;
        use tear_pbt::prelude::*;
        use tear_pbt::{ChoiceSource, DrawAbort};

        type Drawn = std::result::Result<String, DrawAbort>;

        const NAMES: &[&str] = &["x", "y", "Next", "v_1", "1a", "_v", "ASSUME_x", "PROVE_n"];
        const FIELDS: &[&str] = &["x", "Next", "v_1", "SUBSET", "ENABLED", "IN", "TRUE", "_", "THEN"];
        const ATOMS: &[&str] = &[
            "x",
            "y",
            "0",
            "12",
            "1.5",
            "\\b10",
            "@",
            "TRUE",
            "FALSE",
            "BOOLEAN",
            "\"a\\\"\\\\\"",
            "\"é\t\\n\"",
            "ASSUME_x",
            "<<>>",
            "{}",
        ];
        const INFIX: &[&str] = &[
            "=", "/\\", "\\/", "\\land", "=>", "<=>", "~>", "#", "<", "\\in", "\\in", "\\cup", "\\", "..", "+", "-", "--", "*", "\\X",
            "\\X", "/", "^", "%", "\\cdot", "(+)", "@@", ":>", "$", "|-", "\\o",
        ];
        const PREFIX: &[&str] = &["~", "-", "[]", "<>", "SUBSET ", "UNION ", "DOMAIN ", "ENABLED ", "UNCHANGED "];
        const POSTFIX: &[&str] = &["'", "^+", "^*", "^#"];
        /// Symbols that are an argument or an expression of their own.
        const ALONE: &[&str] = &[" + ", " * ", " \\land ", " ' ", " -. ", " > ", " (+) ", " ^+ "];

        /// Draws a module's text.
        struct Draw<'a> {
            src: &'a mut ChoiceSource,
            /// Whether a step can be named here.
            in_proof: bool,
        }

        /// `s` with each line after its first moved right by `n`.
        fn indented(s: &str, n: usize) -> String {
            s.replace('\n', &format!("\n{}", " ".repeat(n)))
        }

        impl Draw<'_> {
            fn below(&mut self, n: usize) -> std::result::Result<usize, DrawAbort> {
                Ok(usize::try_from(self.src.draw_atom(n as u64, 0)?).expect("less than n"))
            }

            fn pick(&mut self, of: &[&str]) -> Drawn {
                Ok(of[self.below(of.len())?].to_owned())
            }

            fn name(&mut self) -> Drawn {
                self.pick(NAMES)
            }

            /// One to three of `item`, with `sep` between.
            fn some(&mut self, sep: &str, mut item: impl FnMut(&mut Self) -> Drawn) -> Drawn {
                let mut out = item(self)?;
                for _ in 0..self.below(3)? {
                    out = format!("{out}{sep}{}", item(self)?);
                }
                Ok(out)
            }

            /// Mostly in parentheses or an atom, so that most modules have no precedence conflict.
            fn operand(&mut self, d: usize) -> Drawn {
                match self.below(8)? {
                    0..=2 => self.pick(ATOMS),
                    3 => self.expr(d),
                    _ => Ok(format!("({})", indented(&self.expr(d)?, 1))),
                }
            }

            fn exprs(&mut self, d: usize) -> Drawn {
                self.some(", ", |g| g.expr(d))
            }

            fn arg(&mut self, d: usize) -> Drawn {
                match self.below(8)? {
                    0 => Ok(format!("LAMBDA {} : {}", self.some(", ", Self::name)?, self.expr(d)?)),
                    1 => self.pick(ALONE),
                    2 => self.pick(&[" - ", " ~ ", " [] ", " /\\ ", " SUBSET "]),
                    _ => self.expr(d),
                }
            }

            fn args(&mut self, d: usize) -> Drawn {
                self.some(", ", |g| g.arg(d))
            }

            fn vars(&mut self) -> Drawn {
                let names = self.some(", ", Self::name)?;
                Ok(if self.below(4)? == 1 { format!("<<{names}>>") } else { names })
            }

            fn bounds(&mut self, d: usize) -> Drawn {
                self.some(", ", |g| Ok(format!("{} \\in {}", g.vars()?, g.expr(d)?)))
            }

            fn names_or_bounds(&mut self, d: usize) -> Drawn {
                if self.below(4)? == 0 { self.some(", ", Self::name) } else { self.bounds(d) }
            }

            fn one_var(&mut self) -> Drawn {
                if self.below(4)? == 0 { Ok("<<x, y>>".to_owned()) } else { self.name() }
            }

            fn subscript(&mut self, d: usize) -> Drawn {
                match self.below(4)? {
                    0 => self.pick(&["x", "_v", "TRUE", "@"]),
                    1 => Ok(format!("<<{}>>", self.exprs(d)?)),
                    2 => Ok(format!("F({})", self.exprs(d)?)),
                    _ => Ok(format!("({})", self.expr(d)?)),
                }
            }

            fn fields(&mut self, d: usize, sep: &str) -> Drawn {
                self.some(", ", |g| Ok(format!("{} {sep} {}", g.name()?, g.expr(d)?)))
            }

            fn junction(&mut self, d: usize) -> Drawn {
                let bullet = self.pick(&["/\\", "\\/"])?;
                let items = self.some("\n", |g| Ok(format!("{bullet} {}", indented(&g.expr(d)?, 3))))?;
                Ok(format!("\n{items}"))
            }

            fn update(&mut self, d: usize) -> Drawn {
                let path =
                    self.some("", |g| Ok(if g.below(2)? == 0 { format!(".{}", g.pick(FIELDS)?) } else { format!("[{}]", g.exprs(d)?) }))?;
                Ok(format!("!{path} = {}", self.expr(d)?))
            }

            fn case(&mut self, d: usize) -> Drawn {
                let arms = self.some(" [] ", |g| Ok(format!("{} -> {}", g.expr(d)?, g.expr(d)?)))?;
                Ok(match self.below(2)? {
                    0 => format!("CASE {arms}"),
                    _ => format!("CASE {arms} [] OTHER -> {}", self.expr(d)?),
                })
            }

            fn expr(&mut self, depth: usize) -> Drawn {
                if depth == 0 {
                    return self.pick(ATOMS);
                }
                let d = depth - 1;
                Ok(match self.below(39)? {
                    0 => self.pick(ATOMS)?,
                    1 => format!("({})", indented(&self.expr(d)?, 1)),
                    2..=6 => format!("{} {} {}", self.operand(d)?, self.pick(INFIX)?, self.operand(d)?),
                    7 | 8 => format!("{}{}", self.pick(PREFIX)?, self.operand(d)?),
                    9 | 10 => format!("{}{}", self.operand(d)?, self.pick(POSTFIX)?),
                    11 | 12 => self.junction(d)?,
                    13 => format!("{}[{}]", self.operand(d)?, self.exprs(d)?),
                    14 => format!("{}.{}", self.operand(d)?, self.pick(FIELDS)?),
                    15 => format!("F({})", self.args(d)?),
                    16 => format!("{}({}, {})", self.pick(ALONE)?, self.arg(d)?, self.arg(d)?),
                    17 => format!("({})", self.pick(ALONE)?),
                    18 => format!("{} {} : {}", self.pick(&["\\A", "\\E"])?, self.names_or_bounds(d)?, self.expr(d)?),
                    19 => format!("CHOOSE {} : {}", self.one_var()?, self.expr(d)?),
                    20 => format!("CHOOSE {} \\in {} : {}", self.one_var()?, self.expr(d)?, self.expr(d)?),
                    21 => format!("{{{}}}", self.exprs(d)?),
                    22 => format!("{{{} \\in {} : {}}}", self.one_var()?, self.expr(d)?, self.expr(d)?),
                    23 => format!("{{{} : {}}}", self.expr(d)?, self.bounds(d)?),
                    24 => format!("<<{}>>", self.exprs(d)?),
                    25 => format!("[{}]", self.fields(d, "|->")?),
                    26 => format!("[{}]", self.fields(d, ":")?),
                    27 => format!("[{} |-> {}]", self.bounds(d)?, self.expr(d)?),
                    28 => format!("[{} -> {}]", self.expr(d)?, self.expr(d)?),
                    29 => format!("[{} EXCEPT {}]", self.expr(d)?, self.some(", ", |g| g.update(d))?),
                    30 => format!("IF {} THEN {} ELSE {}", self.expr(d)?, self.expr(d)?, self.expr(d)?),
                    31 => self.case(d)?,
                    32 => {
                        let defs = self.some(" ", |g| if g.below(4)? == 3 { g.decls("RECURSIVE") } else { g.def(d) })?;
                        format!("LET {defs} IN {}", self.expr(d)?)
                    }
                    33 => match self.below(2)? {
                        0 => format!("[{}]_{}", self.expr(d)?, self.subscript(d)?),
                        _ => format!("<<{}>>_{}", self.expr(d)?, self.subscript(d)?),
                    },
                    35 | 36 => self.member(d)?,
                    37 => format!("{} {} : {}", self.pick(&["\\AA", "\\EE"])?, self.some(", ", Self::name)?, self.expr(d)?),
                    34 => format!("{}{}({})", self.pick(&["WF_", "SF_"])?, self.subscript(d)?, self.arg(d)?),
                    _ if self.in_proof && self.below(2)? == 0 => self.pick(&["<1>2", "<1>2(x)", "(<1>a).f"])?,
                    _ => format!("{} :: {}", self.pick(&["L", "L(x, y)", " + ", "TRUE"])?, self.operand(d)?),
                })
            }

            /// `M!Op(x)!1` and its like.
            fn member(&mut self, d: usize) -> Drawn {
                let head = if self.in_proof { self.pick(&["M", "F", " + ", "<1>2"])? } else { self.pick(&["M", "F", " + "])? };
                let args = if self.below(3)? == 0 { format!("({})", self.args(d)?) } else { String::new() };
                let parts = self.some("", |g| {
                    let part = g.pick(&["Op", "TRUE", "+", "/\\", "SUBSET", "^+", "1", "<<", ">>", ":", "@", ""])?;
                    let takes = matches!(part.as_str(), "Op" | "TRUE" | "+" | "/\\" | "SUBSET" | "^+") && g.below(3)? == 0;
                    Ok(if takes || part.is_empty() { format!("!{part}({})", g.args(d)?) } else { format!("!{part}") })
                })?;
                Ok(format!("{head}{args}{parts}"))
            }

            fn decls(&mut self, word: &str) -> Drawn {
                let of = &["x", "F(_, _)", "_ + _", "-. _", "_ ^+", "[] _", "_ \\/ _", "G(_)"];
                Ok(format!("{word} {}", self.some(", ", |g| g.pick(of))?))
            }

            fn def(&mut self, d: usize) -> Drawn {
                let head =
                    self.pick(&["x", "Next", "F(x, y)", "G(H(_, _), _ + _, -. _)", "x ++ y", "-. x", "[] x", "x ^+", "x \\/ y", "f["])?;
                let head = if head == "f[" { format!("f[{}]", self.bounds(d)?) } else { head };
                let named = head.starts_with(char::is_alphabetic) && !head.contains([' ', '[']);
                let body = if named && self.below(5)? == 4 { self.instance(d)? } else { self.expr(d)? };
                Ok(format!("{head} == {body}\n"))
            }

            fn instance(&mut self, d: usize) -> Drawn {
                if self.below(3)? == 0 {
                    return Ok("INSTANCE M".to_owned());
                }
                let with = self.some(", ", |g| Ok(format!("{} <- {}", g.pick(&["x", "+", "-", "/\\", "^+"])?, g.arg(d)?)))?;
                Ok(format!("INSTANCE M WITH {with}"))
            }

            fn assume_prove(&mut self, d: usize) -> Drawn {
                let assumes = self.some(", ", |g| {
                    Ok(match g.below(6)? {
                        0 => "NEW x".to_owned(),
                        1 => format!("CONSTANT x \\in {}", g.expr(d)?),
                        2 => g.pick(&["NEW VARIABLE x", "STATE x", "NEW ACTION F(_)", "TEMPORAL _ + _"])?,
                        3 if d > 0 => format!("{}{}", g.pick(&["", "L :: ", "L :: K :: "])?, g.assume_prove(d - 1)?),
                        _ => g.expr(d)?,
                    })
                })?;
                let (assume, prove) = (self.pick(&["ASSUME", "[]ASSUME"])?, self.pick(&["PROVE", "[]PROVE"])?);
                Ok(format!("{assume} {assumes} {prove} {}", self.expr(d)?))
            }

            fn stmt(&mut self, d: usize) -> Drawn {
                if self.below(4)? == 0 { self.assume_prove(d) } else { self.expr(d) }
            }

            /// What follows `BY`, `USE` or `HIDE`.
            fn used(&mut self, d: usize) -> Drawn {
                let fact = |g: &mut Self| match g.below(4)? {
                    0 => Ok("MODULE M".to_owned()),
                    1 => g.pick(&["+", "\\X", "(-.)", "^+", "\\land"]),
                    _ => g.expr(d),
                };
                let facts = if self.below(4)? == 0 { String::new() } else { self.some(", ", fact)? };
                Ok(if self.below(2)? == 0 { facts } else { format!("{facts} DEF {}", self.some(", ", fact)?) })
            }

            /// A proof whose steps are at `level`.
            fn proof(&mut self, level: usize, d: usize) -> Drawn {
                Ok(match self.below(6)? {
                    0 => self.pick(&["OBVIOUS", "OMITTED", "PROOF OBVIOUS"])?,
                    1 => format!("BY {}", self.used(d)?),
                    2 if self.in_proof => format!("BY ONLY {}", self.used(d)?),
                    _ if level > 3 => "BY x".to_owned(),
                    _ => {
                        let around = std::mem::replace(&mut self.in_proof, true);
                        let steps = self.some("\n", |g| g.step(level, d))?;
                        let qed = if self.below(2)? == 0 { String::new() } else { self.proof(level + 1, d)? };
                        self.in_proof = around;
                        let word = self.pick(&["PROOF", ""])?;
                        format!("{word} {steps}\n<{level}> QED {qed}")
                    }
                })
            }

            fn step(&mut self, level: usize, d: usize) -> Drawn {
                let number = self.pick(&["1.", "a.", "2", "", "*"])?;
                let number = if number == "*" { "<*>1.".to_owned() } else { format!("<{level}>{number}") };
                let (says, proved) = match self.below(11)? {
                    0 => (format!("USE {}", self.used(d)?), false),
                    1 => (format!("HIDE {}", self.used(d)?), false),
                    2 => (format!("DEFINE {}", self.some(" ", |g| g.def(d))?), false),
                    3 => (format!("HAVE {}", self.expr(d)?), false),
                    4 => (format!("TAKE {}", self.names_or_bounds(d)?), false),
                    5 => (format!("WITNESS {}", self.exprs(d)?), false),
                    6 => (self.instance(d)?, false),
                    7 => (format!("PICK {} : {}", self.names_or_bounds(d)?, self.expr(d)?), true),
                    8 => (format!("CASE {}", self.expr(d)?), true),
                    9 => (format!("SUFFICES {}", self.stmt(d)?), true),
                    _ => (self.stmt(d)?, true),
                };
                let proof = if proved && self.below(3)? == 1 { self.proof(level + 1, d)? } else { String::new() };
                Ok(format!("{number} {says}\n{proof}"))
            }

            fn unit(&mut self, d: usize) -> Drawn {
                Ok(match self.below(16)? {
                    0..=6 => format!("{}{}", self.pick(&["", "", "LOCAL "])?, self.def(d)?),
                    7 => self.decls("CONSTANTS")?,
                    8 => "VARIABLES x, y".to_owned(),
                    9 => self.decls("RECURSIVE")?,
                    10 => format!("ASSUME {}{}", self.pick(&["", "A == "])?, self.expr(d)?),
                    11 => format!("{} {}", self.pick(&["USE", "HIDE"])?, self.used(d)?),
                    12 => format!("{}{}", self.pick(&["", "LOCAL "])?, self.instance(d)?),
                    13 if d > 0 => format!("{}\n----", self.module(d - 1)?),
                    _ => {
                        let proof = if self.below(4)? == 0 { String::new() } else { self.proof(1, d)? };
                        format!("THEOREM {}{}\n{proof}", self.pick(&["", "T == "])?, self.stmt(d)?)
                    }
                })
            }

            fn module(&mut self, d: usize) -> Drawn {
                let extends = self.pick(&["", "EXTENDS Naturals, TLC\n"])?;
                Ok(format!("---- MODULE M ----\n{extends}{}\n====", self.some("\n", |g| g.unit(d))?))
            }
        }

        /// What [`Shape`] writes for each form of the tree: the generator must reach them all.
        const KINDS: &[&str] = &[
            "And(",
            "AngleAction(",
            "Apply(",
            "Assert(false",
            "Assert(true",
            "Assume(",
            "BoxAction(",
            "BoxAssume",
            "BoxProve",
            "Call(Member",
            "Call(Name",
            "Call(Op",
            "Call(Step",
            "Case((",
            "Choose(",
            "Constants(",
            "Decimal(",
            "Decls(",
            "Def(false",
            "Def(true",
            "Define(",
            "Except(",
            "Exists(",
            "ExistsTemporal(",
            "Extends(Naturals",
            "Fair(false",
            "Fair(true",
            "Field(",
            "Forall(",
            "ForallTemporal(",
            "Function(",
            "FunctionSet(",
            "Grouped(",
            "Have(",
            "If(",
            "Infix(",
            "Instance(",
            "Label(Call",
            "Label(Name",
            "Label(Op",
            "Lambda(",
            "Let(Decls",
            "Let(Def",
            "Member(Call",
            "Member(Member",
            "Member(Name",
            "Member(Op",
            "Member(Step",
            "Module M",
            "New(ACTION",
            "New(CONSTANT",
            "New(STATE",
            "New(TEMPORAL",
            "New(VARIABLE",
            "Obvious",
            "Omitted",
            "Op(",
            "Or(",
            "Pick(",
            "Postfix(",
            "Prefix(",
            "Prime(",
            "Record(",
            "RecordSet(",
            "Recursive(",
            "SetEnum(",
            "SetFilter(",
            "SetMap(",
            "StepCase(",
            "Steps(",
            "Take(",
            "Theorem(",
            "Times(",
            "Tuple(",
            "Use false false",
            "Use false true",
            "Use true false",
            "Variables(",
            "Witness(",
        ];

        /// A module that parses is printed as text that parses to the same tree, and is printed the same
        /// again. What the generator makes that isn't TLA+, such as a precedence conflict, is refused.
        #[test]
        fn a_printed_module_parses_back_to_the_same_tree() {
            let modules = Gen::from_fn(|src| Draw { src, in_proof: false }.module(3));
            let round_trips = property(modules, |cx, src: String| {
                let Ok(tree) = parse(src.as_bytes(), None) else {
                    cx.collect("refused");
                    return;
                };
                cx.collect("read");
                let shape = Shape(&tree).module(tree.module());
                for kind in KINDS.iter().filter(|kind| shape.contains(*kind)) {
                    cx.collect(kind);
                }
                if let Some(why) = differs(&tree) {
                    panic!("{why}");
                }
                let text = module(&tree);
                prop_assert_eq!(parse(text.as_bytes(), None).map(|again| module(&again)), Ok(text));
            })
            .cover("read", 60.0);
            // At least once each.
            KINDS.iter().fold(round_trips, |p, kind| p.cover(*kind, 0.0)).runs(1_000).seed(19).failure_dir("none").check();
        }
    }
}
