//! Tokens to a [`Module`]. Expressions are parsed by precedence, with SANY's ranges and its rule
//! that operators whose ranges overlap need parentheses (see [`order`]); a junction list ends where
//! a token sits at or left of its bullets' column.

use crate::ast::{
    AssumeProve, Assumption, Bound, Decl, Def, Expr, Fact, Instance, Module, NewDecl, Pattern, Proof, Sel, Step, StepBody, Stmt, Theorem,
    Unit, Use,
};
use crate::lexer::{Tok, Token, lex, step_is_ref, step_level};
use std::sync::{OnceLock, mpsc};

/// Why a module didn't parse, and where.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct ParseError {
    pub(crate) line: usize,
    pub(crate) col: usize,
    pub(crate) msg: String,
    /// Valid TLA+ that tlala doesn't read yet, rather than a mistake in the spec.
    pub(crate) unsupported: bool,
}

type Result<T> = std::result::Result<T, ParseError>;

/// Parses the first module in `src`; a file's must be named `file`, its name without `.tla`.
///
/// The whole module is read before the answer: a syntax error anywhere in it comes before a wrong name,
/// as in SANY, and both before TLA+ that tlala doesn't read yet (#35).
///
/// It runs on the parser's thread: its stack holds [`MAX_DEPTH`] levels,
/// whatever the caller's stack is. One thread serves every parse: a new thread for each made a
/// parse of a target spec take twice as long (#36).
pub(crate) fn parse(src: &str, file: Option<&str>) -> Result<Module> {
    static JOBS: OnceLock<mpsc::Sender<Job>> = OnceLock::new();
    let jobs = JOBS.get_or_init(|| {
        let (jobs, todo) = mpsc::channel::<Job>();
        let parser = std::thread::Builder::new().name("parse".to_owned()).stack_size(STACK);
        parser
            .spawn(move || {
                for (src, file, answer) in todo {
                    // A caller that is gone wants no answer, and the next one still gets its own.
                    let _ = answer.send(std::panic::catch_unwind(|| parse_here(&src, file.as_deref())));
                }
            })
            .unwrap_or_else(|e| panic!("start a thread with a {STACK}-byte stack to parse on: {e}"));
        jobs
    });
    let (answer, answered) = mpsc::channel();
    jobs.send((src.to_owned(), file.map(str::to_owned), answer)).expect("the parser's thread runs as long as the program");
    match answered.recv().expect("the parser's thread answers every parse") {
        Ok(parsed) => parsed,
        Err(panic) => std::panic::resume_unwind(panic),
    }
}

/// A text to parse, the name its file gives it, and where its module, its error or the parser's panic goes.
type Job = (String, Option<String>, mpsc::Sender<std::thread::Result<Result<Module>>>);

fn parse_here(src: &str, file: Option<&str>) -> Result<Module> {
    let (toks, bad) = lex(src);
    let mut p = Parser {
        toks,
        pos: 0,
        fences: Vec::new(),
        levels: Vec::new(),
        defbreaks: None,
        depth: 0,
        last_op: VOID,
        open: false,
        unread: None,
    };
    let parsed = p.module();
    // The tokens stop at text that is no token, so a syntax error is before it or there.
    if let Some(bad) = bad
        && !parsed.as_ref().is_err_and(|e| (e.line, e.col) < (bad.line, bad.col))
    {
        return Err(ParseError { line: bad.line, col: bad.col, msg: bad.msg, unsupported: false });
    }
    let module = parsed?;
    if let Some(file) = file
        && file != module.name
    {
        let name = &module.name;
        let case = if file.eq_ignore_ascii_case(name) { " (upper and lower case differ)" } else { "" };
        // The name is the token after the module's first.
        let at = &p.toks[1];
        return Err(ParseError {
            line: at.line,
            col: at.col,
            msg: format!(
                "module `{name}` is in a file named `{file}.tla`{case}: rename the file to `{name}.tla`, or the module to `{file}`"
            ),
            unsupported: false,
        });
    }
    match p.unread {
        Some(e) => Err(e),
        None => Ok(module),
    }
}

/// How deep the parser goes: modules, `ASSUME`s, proofs and expressions, each a level, and in an
/// expression each part that is an expression of its own (a parenthesis' inside, an operand, an
/// argument, a quantifier's body). A definition holds 3,998 nested parentheses, as the module and
/// the definition's body take a level each; SANY's limit is its JVM's stack, which gave out at
/// 1,300 with the default and held 5,000 with `-Xss8m` (README). Deeper is a syntax error at the
/// token that starts the level past this one (#36).
const MAX_DEPTH: usize = 4_000;

/// The parser's stack: [`MAX_DEPTH`] levels at 32 KiB each, and 1 MiB more. It is reserved, and
/// takes memory only as deep as a parse goes; what one did take, it keeps. A level took 23 KiB at
/// most in the debug build and 3 KiB in the release build (an `EXCEPT` path's index, measured for
/// #36). The test that every kind of nesting stops at the limit goes that deep on this stack, so
/// it fails if a level grows past 32 KiB.
const STACK: usize = (MAX_DEPTH * 32 + 1024) << 10;

static EOF: Tok = Tok::Eof;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Assoc {
    Left,
    None,
}

/// Where an operator binds: its precedence range, from `lo` to `hi` (higher binds tighter), and its
/// associativity. The numbers are SANY 1.7.4's own (`defaultConfig` in
/// `tla2sany/configuration/ConfigConstants.java`, copied to `sany/operators.txt`, which a test
/// checks this table against). They are the "Precedence Ranges of Operators" table of Lamport's
/// Summary of TLA+ at ten times its scale, but for `SUBSET` and `UNION` (8 to 8 there) and `DOMAIN`
/// (9 to 9), which SANY puts at 100 to 130, and `\X`, which that table leaves out. Where they
/// differ, tlala follows SANY: `SUBSET a + b` is a conflict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Prec {
    op: &'static str,
    lo: u8,
    hi: u8,
    assoc: Assoc,
}

const fn prec(op: &'static str, lo: u8, hi: u8, assoc: Assoc) -> Prec {
    Prec { op, lo, hi, assoc }
}

/// What a whole expression's operand starts after: no operator, so every operator goes on.
const VOID: Prec = prec("", 0, 0, Assoc::None);

/// The prefix minus, `-` in an expression and `-.` where it is defined.
const NEG: Prec = prec("-.", 120, 120, Assoc::None);

/// What follows `[A]_`, `<<A>>_`, `WF_` or `SF_` (see [`Parser::subscript`]). Not from SANY's table.
const SUBSCRIPT: Prec = prec("_", 180, 180, Assoc::None);

/// Function application, `f[x]`: SANY's `[`.
const APPLY: Prec = prec("[", 160, 160, Assoc::Left);

/// An infix operator. `\X` is SANY's only `nfix` operator: it binds as an infix one, and a chain of
/// it is one node.
fn infix(tok: &Tok) -> Option<Prec> {
    let Tok::Op(op) = tok else { return None };
    let (lo, hi, assoc) = match *op {
        "=>" => (10, 10, Assoc::None),
        "<=>" | "~>" | "-+->" => (20, 20, Assoc::None),
        "/\\" | "\\/" => (30, 30, Assoc::Left),
        "=" | "#" | "<" | ">" | "<=" | ">=" | "\\in" | "\\notin" | "\\subseteq" | "\\subset" | "\\supseteq" | "\\supset" | "\\prec"
        | "\\preceq" | "\\succ" | "\\succeq" | "\\sqsubseteq" | "\\sqsubset" | "\\sqsupset" | "\\sqsupseteq" | "\\sim" | "\\simeq"
        | "\\ll" | "\\gg" | "\\asymp" | "\\approx" | "\\cong" | "\\doteq" | "\\propto" | "|-" | "|=" | "-|" | "=|" | ":=" | "::=" => {
            (50, 50, Assoc::None)
        }
        "\\cdot" => (50, 140, Assoc::Left),
        "@@" => (60, 60, Assoc::Left),
        ":>" | "<:" => (70, 70, Assoc::None),
        "\\cup" | "\\cap" => (80, 80, Assoc::Left),
        "\\" => (80, 80, Assoc::None),
        ".." | "..." => (90, 90, Assoc::None),
        "$" | "$$" | "??" | "##" | "\\uplus" | "\\sqcap" | "\\sqcup" => (90, 130, Assoc::Left),
        "!!" => (90, 130, Assoc::None),
        "\\wr" => (90, 140, Assoc::None),
        "|" | "||" | "%%" => (100, 110, Assoc::Left),
        "%" => (100, 110, Assoc::None),
        "+" | "++" | "(+)" => (100, 100, Assoc::Left),
        "\\X" => (100, 130, Assoc::Left),
        "-" | "--" | "(-)" => (110, 110, Assoc::Left),
        "*" | "**" | "&" | "&&" | "(.)" | "(\\X)" | "\\o" | "\\star" | "\\bigcirc" | "\\bullet" => (130, 130, Assoc::Left),
        "/" | "//" | "(/)" | "\\div" => (130, 130, Assoc::None),
        "^" | "^^" => (140, 140, Assoc::None),
        _ => return None,
    };
    Some(prec(op, lo, hi, assoc))
}

/// A prefix operator applied in an expression; `-` is [`NEG`].
fn prefix_prec(op: &'static str) -> Prec {
    match op {
        "~" => prec(op, 40, 40, Assoc::Left),
        "[]" | "<>" | "ENABLED" | "UNCHANGED" => prec(op, 40, 150, Assoc::None),
        "SUBSET" | "UNION" | "DOMAIN" => prec(op, 100, 130, Assoc::None),
        "-" => NEG,
        _ => unreachable!("`{op}` is not a prefix operator"),
    }
}

/// A postfix operator: `'`, `^+`, `^*`, `^#`.
fn postfix(tok: &Tok) -> Option<&'static str> {
    match tok {
        Tok::Op(op @ ("'" | "^+" | "^*" | "^#")) => Some(op),
        _ => None,
    }
}

/// Every postfix operator is at 150. Function application (`f[x]`, SANY's 160) and a record's
/// field (`r.a`, 170) bind tighter than any operator, so they always go first.
fn postfix_prec(op: &'static str) -> Prec {
    prec(op, 150, 150, Assoc::None)
}

/// Where an operator binds, by its symbol alone. `-` is the infix one, as SANY reads it even where it
/// then turns out to be a prefix.
fn symbol_prec(op: &'static str) -> Prec {
    let tok = Tok::Op(op);
    infix(&tok).or_else(|| postfix(&tok).map(postfix_prec)).unwrap_or_else(|| if op == "-." { NEG } else { prefix_prec(op) })
}

/// What happens when the operator `right` follows an operand of the operator `left`.
#[derive(Debug, PartialEq, Eq)]
enum Order {
    /// `left` takes the operand: `a * b + c` is `(a * b) + c`.
    Left,
    /// `right` does: `a + b * c` is `a + (b * c)`.
    Right,
    /// Neither: the ranges overlap and the operators aren't one left-associative operator, so
    /// parentheses must say (SANY's "Precedence conflict").
    Conflict,
}

/// SANY's rule (`OperatorStack.reduceStack`): `left` goes first if all its range is above all of
/// `right`'s, or both are one left-associative operator; `right` does if all its range is above.
fn order(left: Prec, right: Prec) -> Order {
    if left.lo > right.hi || (left.op == right.op && left.assoc == Assoc::Left) {
        Order::Left
    } else if left.hi < right.lo {
        Order::Right
    } else {
        Order::Conflict
    }
}

/// A prefix operator a definition, a parameter or a declaration can name: every one but `-`, which
/// is written `-.` there.
fn definable_prefix(tok: &Tok) -> Option<&'static str> {
    match tok {
        Tok::Op(op @ ("-." | "~" | "[]" | "<>")) | Tok::Kw(op @ ("SUBSET" | "UNION" | "DOMAIN" | "ENABLED" | "UNCHANGED")) => Some(op),
        _ => None,
    }
}

/// An operator's symbol where it stands alone, as an argument (`F(+, 0)`) or in an instance's
/// `WITH`: infix (but `\X`), prefix (`-` too) or postfix.
fn op_symbol(tok: &Tok) -> Option<&'static str> {
    match tok {
        Tok::Op("\\X") => None,
        Tok::Op("-") => Some("-"),
        _ => infix(tok).map(|p| p.op).or_else(|| postfix(tok)).or_else(|| definable_prefix(tok)),
    }
}

/// A bullet of the junction list being read.
struct Fence {
    /// Its column with tab stops: the item ends at a token at or left of it.
    stop: usize,
    line: usize,
    col: usize,
}

struct Parser {
    toks: Vec<Token>,
    pos: usize,
    /// The bullets of the junction lists being read, innermost last. Brackets inside an item don't lift
    /// its fence: SANY rejects a token of an item that isn't right of its bullet, a closing bracket
    /// included (`checkIndentation`).
    fences: Vec<Fence>,
    /// The levels of the proofs being read, innermost last: a proof's step number `<n>`, or `-1`
    /// before its first step (SANY's `proofLevelStack`).
    levels: Vec<i64>,
    /// Where a definition starts, by token index, sorted; worked out the first time it is asked for.
    defbreaks: Option<Vec<usize>>,
    /// How many levels deep the parser is (see [`MAX_DEPTH`]).
    depth: usize,
    /// The operator symbol read last, wherever it stood but on the left of a definition's `==`, or
    /// [`APPLY`]: SANY's `lastOp`, which its rule for labels goes by (see [`Parser::labeled`]).
    last_op: Prec,
    /// Whether the expression read last is an infix (not `\X`) or postfix operator's with no
    /// parentheses around it. The tree doesn't say, and only [`Parser::labeled`] asks.
    open: bool,
    /// The first place with TLA+ that tlala doesn't read yet. The parser goes on after it, as SANY's
    /// grammar has it, so that a syntax error later on is found; the tree holds something else there,
    /// and nobody gets it.
    unread: Option<ParseError>,
}

/// Proofs nest at most this deep, as in SANY.
const MAX_PROOF_DEPTH: usize = 100;

/// Where each definition starts: the token before which SANY's lexer puts its `DEFBREAK`, worked
/// back from each `==` as SANY's `belchDEF` does. A proof step that starts there is a definition.
fn defbreaks(toks: &[Token]) -> Vec<usize> {
    let is = |i: usize, f: fn(&Tok) -> bool| toks.get(i).is_some_and(|t| f(&t.tok));
    let ident = |t: &Tok| matches!(t, Tok::Ident(_));
    let mut out = Vec::new();
    for eq in 1..toks.len() {
        if toks[eq].tok != Tok::Op("==") {
            continue;
        }
        let mut t = eq - 1;
        match &toks[t].tok {
            Tok::Op(")" | "]") => {
                let mut depth = 1;
                while let Some(prev) = t.checked_sub(1) {
                    t = prev;
                    match toks[t].tok {
                        Tok::Op("(" | "[") if depth == 1 => break,
                        Tok::Op("(" | "[") => depth -= 1,
                        Tok::Op(")" | "]") => depth += 1,
                        _ => {}
                    }
                }
                if t > 0 && is(t - 1, ident) {
                    t -= 1;
                }
            }
            Tok::Ident(_) => {
                if t > 0
                    && is(t - 1, operator)
                    && postfix(&toks[t - 1].tok).is_none()
                    && (infix(&toks[t - 1].tok).is_none() || (t > 1 && is(t - 2, ident)))
                {
                    let name = t;
                    t -= 1;
                    if t > 0 && toks[t - 1].tok == Tok::Op("<-") {
                        t = name;
                    } else if infix(&toks[t].tok).is_some() {
                        t -= 1;
                    }
                }
            }
            tok if operator(tok) => t = t.saturating_sub(1),
            _ => {}
        }
        out.push(t);
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// An operator symbol, as opposed to punctuation.
fn operator(tok: &Tok) -> bool {
    match tok {
        Tok::Op(op) => !matches!(
            *op,
            "(" | ")" | "[" | "]" | "{" | "}" | "," | ":" | "::" | "." | "!" | "@" | "_" | "==" | "<<" | ">>" | "->" | "|->" | "<-"
        ),
        Tok::Kw(kw) => matches!(*kw, "SUBSET" | "UNION" | "DOMAIN" | "ENABLED" | "UNCHANGED"),
        _ => false,
    }
}

/// An operator that can be applied as a prefix: `-x`, `~p`, `[]p`, `SUBSET S`.
fn prefix_operator(tok: &Tok) -> bool {
    matches!(tok, Tok::Op("-" | "~" | "[]" | "<>") | Tok::Kw("SUBSET" | "UNION" | "DOMAIN" | "ENABLED" | "UNCHANGED"))
}

/// What can start an expression, as SANY's parser decides whether a list of facts follows `BY`.
fn starts_expr(tok: &Tok) -> bool {
    match tok {
        Tok::Ident(_) | Tok::Num(_) | Tok::Str(_) => true,
        Tok::Step(s) => step_is_ref(s),
        Tok::Op(op) => operator(tok) || matches!(*op, "(" | "[" | "{" | "<<" | "@"),
        Tok::Kw(kw) => {
            operator(tok)
                || matches!(*kw, "TRUE" | "FALSE" | "BOOLEAN" | "STRING" | "CHOOSE" | "LAMBDA" | "IF" | "CASE" | "LET" | "WF_" | "SF_")
        }
        _ => false,
    }
}

fn assume_kw(tok: &Tok) -> bool {
    matches!(tok, Tok::Kw("ASSUME" | "[]ASSUME"))
}

impl Parser {
    fn raw(&self) -> &Token {
        &self.toks[self.pos.min(self.toks.len() - 1)]
    }

    /// The next token, or `Eof` when it sits at or left of the innermost junction list's bullets.
    fn peek(&self) -> &Tok {
        self.peek_at(0)
    }

    /// The token `k` after the next, or `Eof` where [`Parser::peek`] would say so.
    fn peek_at(&self, k: usize) -> &Tok {
        let t = &self.toks[(self.pos + k).min(self.toks.len() - 1)];
        if self.fenced(t) { &EOF } else { &t.tok }
    }

    /// Whether `t` can't belong to the junction item being read, for its column.
    fn fenced(&self, t: &Token) -> bool {
        self.fences.last().is_some_and(|f| t.stop <= f.stop)
    }

    /// The next token for an error message; one that its column keeps out of a junction item says so.
    fn found(&self) -> String {
        let t = self.raw();
        match self.fences.last() {
            Some(f) if self.fenced(t) && !matches!(t.tok, Tok::Begin | Tok::Dashes | Tok::End | Tok::Eof) => format!(
                "{}, which isn't right of the bullet at {}:{}: finish that bullet's item before it, or indent it more",
                t.tok, f.line, f.col
            ),
            _ => t.tok.to_string(),
        }
    }

    fn next(&mut self) -> Tok {
        let t = self.peek().clone();
        if t != Tok::Eof {
            self.pos += 1;
        }
        t
    }

    fn is(&self, tok: &Tok) -> bool {
        self.peek() == tok
    }

    fn eat(&mut self, tok: &Tok) -> bool {
        let yes = self.is(tok);
        if yes {
            self.pos += 1;
        }
        yes
    }

    fn fail<T>(&self, msg: impl Into<String>) -> Result<T> {
        let t = self.raw();
        Err(ParseError { line: t.line, col: t.col, msg: msg.into(), unsupported: false })
    }

    /// Notes that `what`, at the next token, isn't read yet, unless something before it wasn't.
    fn unsupported(&mut self, what: &str) {
        let t = self.raw();
        let e =
            ParseError { line: t.line, col: t.col, msg: format!("{what} is valid TLA+ that tlala doesn't read yet"), unsupported: true };
        self.unread.get_or_insert(e);
    }

    fn expect(&mut self, tok: &Tok) -> Result<()> {
        if self.eat(tok) { Ok(()) } else { self.fail(format!("expected {tok}, found {}", self.found())) }
    }

    fn ident(&mut self) -> Result<String> {
        let Tok::Ident(s) = self.peek() else {
            return self.fail(format!("expected a name, found {}", self.found()));
        };
        let s = s.clone();
        self.pos += 1;
        Ok(s)
    }

    /// Runs `f` a level deeper, or fails at the next token if that is past [`MAX_DEPTH`].
    fn deeper<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.depth == MAX_DEPTH {
            return self.fail(format!("nesting more than {MAX_DEPTH} levels deep"));
        }
        self.depth += 1;
        let r = f(self);
        self.depth -= 1;
        r
    }

    // Module and units.

    /// A module, through the `====` that ends it; modules nested in it are among its units.
    fn module(&mut self) -> Result<Module> {
        self.deeper(Self::module_here)
    }

    fn module_here(&mut self) -> Result<Module> {
        self.expect(&Tok::Begin)?;
        let name = self.ident()?;
        self.expect(&Tok::Dashes)?;
        let mut extends = Vec::new();
        if self.eat(&Tok::Kw("EXTENDS")) {
            extends = self.comma_list(Self::ident)?;
        }
        let mut units = Vec::new();
        // Whether the last unit was a nested module: SANY's parser then rejects a named theorem
        // (`THEOREM T == e`) as the next unit, unless a `----` comes between.
        let mut after_module = false;
        loop {
            let nested = after_module;
            after_module = false;
            match self.peek() {
                Tok::End => {
                    self.pos += 1;
                    return Ok(Module { name, extends, units });
                }
                Tok::Eof => return self.fail(format!("module `{name}` has no end: add a `====` line after its last definition")),
                Tok::Begin => {
                    units.push(Unit::Module(self.module()?));
                    after_module = true;
                }
                Tok::Dashes => self.pos += 1,
                Tok::Kw("THEOREM" | "LEMMA" | "PROPOSITION" | "COROLLARY")
                    if nested && matches!(self.peek_at(1), Tok::Ident(_)) && self.peek_at(2) == &Tok::Op("==") =>
                {
                    return self.fail("a named theorem right after a nested module's `====`: put `----` between, as SANY needs");
                }
                _ => units.push(self.unit()?),
            }
        }
    }

    fn unit(&mut self) -> Result<Unit> {
        match self.peek().clone() {
            Tok::Kw("CONSTANT" | "CONSTANTS") => {
                self.pos += 1;
                Ok(Unit::Constants(self.comma_list(Self::decl)?))
            }
            Tok::Kw("VARIABLE" | "VARIABLES") => {
                self.pos += 1;
                Ok(Unit::Variables(self.comma_list(Self::ident)?))
            }
            Tok::Kw("ASSUME" | "ASSUMPTION" | "AXIOM") => {
                self.pos += 1;
                self.label();
                Ok(Unit::Assume(self.expr()?))
            }
            Tok::Kw("THEOREM" | "LEMMA" | "PROPOSITION" | "COROLLARY") => {
                self.pos += 1;
                let name = self.label();
                let stmt = self.statement()?;
                let proof = if self.begins_proof()? { Some(self.proof()?) } else { None };
                Ok(Unit::Theorem(Theorem { name, stmt, proof }))
            }
            Tok::Kw("USE") if self.peek_at(1) == &Tok::Kw("ONLY") => self.fail("`USE ONLY` is only for a step of a proof"),
            Tok::Kw(kw @ ("USE" | "HIDE")) => {
                self.pos += 1;
                Ok(Unit::Use(self.use_body(kw == "HIDE")?))
            }
            Tok::Kw("RECURSIVE") => {
                self.pos += 1;
                Ok(Unit::Recursive(self.comma_list(Self::decl)?))
            }
            Tok::Kw("LOCAL") => {
                self.pos += 1;
                if self.is(&Tok::Kw("INSTANCE")) {
                    return Ok(Unit::Instance { local: true, instance: self.instance()? });
                }
                let mut d = self.def()?;
                d.local = true;
                Ok(Unit::Def(d))
            }
            Tok::Kw("INSTANCE") => Ok(Unit::Instance { local: false, instance: self.instance()? }),
            Tok::Ident(_) => Ok(Unit::Def(self.def()?)),
            t if definable_prefix(&t).is_some() && matches!(self.peek_at(1), Tok::Ident(_)) => Ok(Unit::Def(self.def()?)),
            t => self.fail(format!("expected a definition or a declaration, found {t}")),
        }
    }

    /// `Name ==` before an assumption or a theorem.
    fn label(&mut self) -> Option<String> {
        if let Tok::Ident(name) = self.peek().clone()
            && self.peek_at(1) == &Tok::Op("==")
        {
            self.pos += 2;
            return Some(name);
        }
        None
    }

    fn comma_list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let mut out = vec![item(self)?];
        while self.eat(&Tok::Op(",")) {
            out.push(item(self)?);
        }
        Ok(out)
    }

    /// `Name`, `Name(_, _)`, or an operator symbol: `_+_`, `-. _`, `_^+`.
    fn decl(&mut self) -> Result<Decl> {
        if let Some(d) = self.op_decl() {
            return Ok(d);
        }
        let name = self.ident()?;
        let mut arity = 0;
        if self.eat(&Tok::Op("(")) {
            loop {
                self.expect(&Tok::Op("_"))?;
                arity += 1;
                if !self.eat(&Tok::Op(",")) {
                    break;
                }
            }
            self.expect(&Tok::Op(")"))?;
        }
        Ok(Decl { name, arity })
    }

    /// An operator symbol declared with `_` for its operands: `_+_`, `-. _`, `_^+`.
    fn op_decl(&mut self) -> Option<Decl> {
        let blank = Tok::Op("_");
        let (a, b) = (self.peek(), self.peek_at(1));
        let (name, arity, len) = if *a == blank {
            match (infix(b), postfix(b)) {
                (Some(p), _) if self.peek_at(2) == &blank => (p.op, 2, 3),
                (_, Some(op)) => (op, 1, 2),
                _ => return None,
            }
        } else {
            (definable_prefix(a).filter(|_| *b == blank)?, 1, 2)
        };
        self.pos += len;
        self.last_op = symbol_prec(name);
        Some(Decl { name: name.to_owned(), arity })
    }

    /// A parameter of a definition: `x`, `F(_, _)` or an operator symbol (`_+_`).
    fn param(&mut self) -> Result<Decl> {
        if let Some(d) = self.op_decl() {
            return Ok(d);
        }
        if matches!(self.peek(), Tok::Ident(_)) && self.peek_at(1) == &Tok::Op("(") {
            return self.decl();
        }
        Ok(Decl { name: self.ident()?, arity: 0 })
    }

    /// `Name == e`, `Name(p, q) == e`, `f[x \in S] == e`, `Name == INSTANCE M`, or an operator
    /// symbol's definition: `a ++ b == e`, `-. a == e`, `a ^+ == e`.
    fn def(&mut self) -> Result<Def> {
        let line = self.raw().line;
        let mut params = Vec::new();
        let mut fn_bounds = Vec::new();
        let mut symbol = true;
        let name = if let Some(op) = definable_prefix(self.peek()) {
            self.pos += 1;
            params.push(Decl { name: self.ident()?, arity: 0 });
            op.to_owned()
        } else {
            let first = self.ident()?;
            let (op, next) = (self.peek(), self.peek_at(1));
            if let (Some(p), Tok::Ident(_)) = (infix(op), next) {
                self.pos += 1;
                params = vec![Decl { name: first, arity: 0 }, Decl { name: self.ident()?, arity: 0 }];
                p.op.to_owned()
            } else if let Some(op) = postfix(op) {
                self.pos += 1;
                params.push(Decl { name: first, arity: 0 });
                op.to_owned()
            } else {
                symbol = false;
                if self.eat(&Tok::Op("(")) {
                    params = self.comma_list(Self::param)?;
                    self.expect(&Tok::Op(")"))?;
                } else if self.eat(&Tok::Op("[")) {
                    fn_bounds = self.quant_bounds()?;
                    self.expect(&Tok::Op("]"))?;
                }
                first
            }
        };
        if !self.eat(&Tok::Op("==")) {
            return self.fail(format!("expected `==` after `{name}`, found {}", self.found()));
        }
        let body = if self.is(&Tok::Kw("INSTANCE")) {
            if symbol || !fn_bounds.is_empty() {
                return self.fail("only a name, with or without parameters, can be defined as an `INSTANCE`");
            }
            Expr::Instance(self.instance()?)
        } else {
            self.expr()?
        };
        Ok(Def { name, params, fn_bounds, body, local: false, line })
    }

    /// `INSTANCE M WITH a <- e, + <- F`.
    fn instance(&mut self) -> Result<Instance> {
        self.expect(&Tok::Kw("INSTANCE"))?;
        let module = self.ident()?;
        let mut with = Vec::new();
        if self.eat(&Tok::Kw("WITH")) {
            with = self.comma_list(|p| {
                let name = match p.peek() {
                    Tok::Ident(name) => name.clone(),
                    t => match op_symbol(t) {
                        Some(op) => {
                            p.last_op = symbol_prec(op);
                            op.to_owned()
                        }
                        None => return p.fail(format!("expected a name or an operator to replace, found {}", p.found())),
                    },
                };
                p.pos += 1;
                p.expect(&Tok::Op("<-"))?;
                Ok((name, p.arg()?))
            })?;
        }
        Ok(Instance { module, with })
    }

    // Theorems and proofs, as SANY 1.7.4's parser reads them (`Theorem`, `Proof` and `Step` in its
    // grammar, `tla+.jj`), step numbering rules included.

    /// What a theorem or a step asserts: `ASSUME ... PROVE ...` or an expression.
    fn statement(&mut self) -> Result<Stmt> {
        Ok(if assume_kw(self.peek()) { Stmt::AssumeProve(self.assume_prove()?) } else { Stmt::Expr(self.expr()?) })
    }

    /// `L :: ASSUME a, NEW x, ASSUME b PROVE c PROVE e`.
    fn assume_prove(&mut self) -> Result<AssumeProve> {
        self.deeper(Self::assume_prove_here)
    }

    fn assume_prove_here(&mut self) -> Result<AssumeProve> {
        let mut labels = Vec::new();
        while matches!(self.peek(), Tok::Ident(_)) && self.peek_at(1) == &Tok::Op("::") {
            labels.push(self.ident()?);
            self.pos += 1;
        }
        if !assume_kw(self.peek()) {
            return self.fail(format!("expected `ASSUME`, found {}", self.found()));
        }
        self.pos += 1;
        let assume = self.comma_list(|p| {
            let nested = assume_kw(p.peek()) || (p.peek_at(1) == &Tok::Op("::") && assume_kw(p.peek_at(2)));
            Ok(match p.peek() {
                _ if nested => Assumption::Nested(p.assume_prove()?),
                Tok::Kw(
                    "NEW" | "CONSTANT" | "CONSTANTS" | "VARIABLE" | "VARIABLES" | "STATE" | "ACTION" | "ACTIONS" | "TEMPORAL" | "TEMPORALS",
                ) => Assumption::New(p.new_decl()?),
                _ => Assumption::Expr(p.expr()?),
            })
        })?;
        if !matches!(self.peek(), Tok::Kw("PROVE" | "[]PROVE")) {
            return self.fail(format!("expected `PROVE` or `,`, found {}", self.found()));
        }
        self.pos += 1;
        Ok(AssumeProve { labels, assume, prove: self.expr()? })
    }

    /// `NEW x`, `NEW x \in S`, `CONSTANT F(_)`, `NEW VARIABLE v`, `STATE s`, `NEW ACTION A`, `TEMPORAL T`.
    fn new_decl(&mut self) -> Result<NewDecl> {
        let new = self.eat(&Tok::Kw("NEW"));
        let level = match self.peek() {
            Tok::Kw("CONSTANT" | "CONSTANTS") => "CONSTANT",
            Tok::Kw("VARIABLE" | "VARIABLES") => "VARIABLE",
            Tok::Kw("STATE") => "STATE",
            Tok::Kw("ACTION" | "ACTIONS") => "ACTION",
            Tok::Kw("TEMPORAL" | "TEMPORALS") => "TEMPORAL",
            _ => "",
        };
        if level.is_empty() {
            if !new {
                return self.fail(format!("expected `NEW`, found {}", self.found()));
            }
        } else {
            self.pos += 1;
        }
        let level = if level.is_empty() { "CONSTANT" } else { level };
        if level == "VARIABLE" {
            return Ok(NewDecl { level, decl: Decl { name: self.ident()?, arity: 0 }, set: None });
        }
        let decl = self.decl()?;
        let mut set = None;
        if level == "CONSTANT" && self.is(&Tok::Op("\\in")) {
            if decl.arity > 0 {
                return self.fail(format!("`{}` takes arguments, so it can't be in a set", decl.name));
            }
            self.pos += 1;
            set = Some(self.expr()?);
        }
        Ok(NewDecl { level, decl, set })
    }

    /// The level of a step number: `<3>` is 3, `<*>` -1, `<+>` -2.
    fn level(&self, image: &str) -> Result<i64> {
        match step_level(image) {
            Some(l) => Ok(l),
            None => self.fail(format!("the level of `{image}` is too large")),
        }
    }

    /// Whether a step number can be named here: inside a proof that has a level, or nested in one.
    fn in_proof(&self) -> bool {
        self.levels.len() > 1 || self.levels.last().is_some_and(|&l| l >= 0)
    }

    /// Whether the next token starts a proof (SANY's `beginsProof`): `BY`, `PROOF`, `OBVIOUS`,
    /// `OMITTED`, `<+>`, `<*>` outside a proof, or a step whose level is above the current proof's.
    fn begins_proof(&self) -> Result<bool> {
        Ok(match self.peek() {
            Tok::Kw("BY" | "PROOF" | "OBVIOUS" | "OMITTED") => true,
            Tok::Step(image) => match image.as_bytes()[1] {
                b'*' => self.levels.is_empty(),
                b'+' => true,
                _ => match self.levels.last() {
                    None => true,
                    Some(&level) => {
                        let mine = self.level(image)?;
                        level >= 0 && mine > level
                    }
                },
            },
            _ => false,
        })
    }

    /// Whether a step's number fits the proof it is in (SANY's `correctLevel`); the first step sets
    /// the proof's level, which must be above the level of the proof around it.
    fn correct_level(&mut self, image: &str) -> Result<bool> {
        let mine = self.level(image)?;
        let n = self.levels.len();
        let outer = if n > 1 { self.levels[n - 2] } else { -1 };
        let Some(level) = self.levels.last_mut() else { return Ok(false) };
        Ok(match mine {
            -1 => {
                if *level < 0 {
                    *level = outer + 1;
                }
                true
            }
            -2 if *level < 0 => {
                *level = outer + 1;
                true
            }
            -2 => false,
            _ if *level < 0 => {
                *level = mine;
                mine > outer
            }
            _ => *level == mine,
        })
    }

    fn proof(&mut self) -> Result<Proof> {
        self.levels.push(-1);
        let proof = if self.levels.len() > MAX_PROOF_DEPTH {
            self.fail(format!("proofs nest more than {MAX_PROOF_DEPTH} deep"))
        } else {
            self.deeper(Self::proof_body)
        };
        self.levels.pop();
        proof
    }

    /// `BY ...`, `OBVIOUS`, `OMITTED` (each after an optional `PROOF`), or steps that end with `QED`.
    fn proof_body(&mut self) -> Result<Proof> {
        let terminal = |t: &Tok| matches!(t, Tok::Kw("OBVIOUS" | "OMITTED"));
        let (first, second) = (self.peek().clone(), self.peek_at(1).clone());
        if first == Tok::Kw("BY") || second == Tok::Kw("BY") {
            self.eat(&Tok::Kw("PROOF"));
            self.expect(&Tok::Kw("BY"))?;
            return Ok(Proof::By(self.use_body(false)?));
        }
        if terminal(&first) || (first == Tok::Kw("PROOF") && terminal(&second)) {
            self.eat(&Tok::Kw("PROOF"));
            return Ok(if self.next() == Tok::Kw("OBVIOUS") { Proof::Obvious } else { Proof::Omitted });
        }
        self.eat(&Tok::Kw("PROOF"));
        let mut steps = Vec::new();
        loop {
            let qed = self.peek_at(1) == &Tok::Kw("QED");
            steps.push(self.step(qed)?);
            if qed {
                return Ok(Proof::Steps(steps));
            }
        }
    }

    /// One step, or with `qed` the `QED` step that ends a proof.
    fn step(&mut self, qed: bool) -> Result<Step> {
        let line = self.raw().line;
        let Tok::Step(name) = self.peek().clone() else {
            let found = self.found();
            return self.fail(format!("expected a step like `<1>2.`{}, found {found}", if qed { "" } else { " or the `QED` step" }));
        };
        if !self.correct_level(&name)? {
            let what = if qed { "the `QED` step" } else { "this step" };
            return self.fail(format!("{what} has the wrong level for its proof: `{name}`"));
        }
        self.pos += 1;
        let (body, takes_proof) = if qed {
            self.expect(&Tok::Kw("QED"))?;
            (StepBody::Qed, true)
        } else {
            self.step_body()?
        };
        let mut proof = None;
        if self.begins_proof()? {
            if !takes_proof {
                return self.fail(format!("step `{name}` takes no proof"));
            }
            proof = Some(self.proof()?);
        }
        Ok(Step { name, line, body, proof })
    }

    /// What a step says, and whether it may have a proof.
    fn step_body(&mut self) -> Result<(StepBody, bool)> {
        let tok = self.peek().clone();
        if tok == Tok::Kw("DEFINE") || self.at_defbreak() {
            self.eat(&Tok::Kw("DEFINE"));
            let mut defs = Vec::new();
            while self.at_defbreak() {
                defs.push(self.def()?);
            }
            if defs.is_empty() {
                return self.fail(format!("expected a definition, found {}", self.found()));
            }
            return Ok((StepBody::Define(defs), false));
        }
        if !matches!(tok, Tok::Kw("USE" | "HIDE" | "INSTANCE" | "HAVE" | "TAKE" | "WITNESS" | "PICK" | "CASE")) {
            let suffices = self.eat(&Tok::Kw("SUFFICES"));
            return Ok((StepBody::Assert { suffices, stmt: self.statement()? }, true));
        }
        if tok == Tok::Kw("INSTANCE") {
            return Ok((StepBody::Instance(self.instance()?), false));
        }
        self.pos += 1;
        Ok(match tok {
            Tok::Kw(kw @ ("USE" | "HIDE")) => (StepBody::Use(self.use_body(kw == "HIDE")?), false),
            Tok::Kw("HAVE") => (StepBody::Have(self.expr()?), false),
            Tok::Kw("TAKE") => {
                let bounded = self.is(&Tok::Op("<<")) || self.names_then(&Tok::Op("\\in"));
                (StepBody::Take(if bounded { self.quant_bounds()? } else { self.names()? }), false)
            }
            Tok::Kw("WITNESS") => (StepBody::Witness(self.comma_list(Self::expr)?), false),
            Tok::Kw("PICK") => {
                let bounds = self.names_or_bounds()?;
                self.expect(&Tok::Op(":"))?;
                (StepBody::Pick(bounds, self.expr()?), true)
            }
            _ => (StepBody::Case(self.expr()?), true),
        })
    }

    /// Whether `x, y, z` and then `tok` come next.
    fn names_then(&self, tok: &Tok) -> bool {
        let mut k = 0;
        loop {
            if !matches!(self.peek_at(k), Tok::Ident(_)) {
                return false;
            }
            match self.peek_at(k + 1) {
                Tok::Op(",") => k += 2,
                t => return t == tok,
            }
        }
    }

    /// `x, y` as bounds without a set.
    fn names(&mut self) -> Result<Vec<Bound>> {
        let names = self.comma_list(Self::ident)?;
        Ok(vec![Bound { vars: names.into_iter().map(Pattern::Name).collect(), set: None }])
    }

    /// `x, y` before `:`, or bounds that each have a set, as SANY has it: `x \in S, y` is neither.
    fn names_or_bounds(&mut self) -> Result<Vec<Bound>> {
        if self.names_then(&Tok::Op(":")) { self.names() } else { self.quant_bounds() }
    }

    /// `x, y \in S, <<a, b>> \in T`: each bound a tuple or a list of names, then its set.
    fn quant_bounds(&mut self) -> Result<Vec<Bound>> {
        self.comma_list(|p| {
            let vars = if p.eat(&Tok::Op("<<")) {
                let names = if p.is(&Tok::Op(">>")) { Vec::new() } else { p.comma_list(Self::ident)? };
                p.expect(&Tok::Op(">>"))?;
                vec![Pattern::Tuple(names)]
            } else {
                p.comma_list(Self::ident)?.into_iter().map(Pattern::Name).collect()
            };
            p.expect(&Tok::Op("\\in"))?;
            Ok(Bound { vars, set: Some(p.expr()?) })
        })
    }

    /// What follows `BY`, `USE` or `HIDE`: `ONLY` (not after `HIDE`), facts, then `DEF` and names.
    fn use_body(&mut self, hide: bool) -> Result<Use> {
        let only = !hide && self.eat(&Tok::Kw("ONLY"));
        let mut facts = Vec::new();
        if self.is(&Tok::Kw("MODULE")) || (starts_expr(self.peek()) && !self.at_defbreak()) {
            facts = self.comma_list(Self::fact)?;
        }
        let mut defs = Vec::new();
        if matches!(self.peek(), Tok::Kw("DEF" | "DEFS")) {
            self.pos += 1;
            defs = self.comma_list(Self::fact)?;
        }
        Ok(Use { hide, only, facts, defs })
    }

    /// A fact or a definition named in `BY`, `USE` or `HIDE`: an expression, `MODULE M`, or an
    /// operator's symbol.
    fn fact(&mut self) -> Result<Fact> {
        if self.eat(&Tok::Kw("MODULE")) {
            return Ok(Fact::Module(self.ident()?));
        }
        // An infix or postfix operator's symbol is an expression of its own; a prefix one (`-`, `~`,
        // `SUBSET`), a bullet or a quantifier starts one, as in SANY, so `DEF -` is an error.
        if self.eat(&Tok::Op("\\X")) {
            return Ok(Fact::Op("\\X"));
        }
        Ok(match self.expr()? {
            Expr::Op(op) => Fact::Op(op),
            e => Fact::Expr(e),
        })
    }

    /// The arguments in parentheses after a name or an operator's symbol, or none.
    fn op_args(&mut self) -> Result<Vec<Expr>> {
        if !self.eat(&Tok::Op("(")) {
            return Ok(Vec::new());
        }
        let args = self.comma_list(Self::arg)?;
        self.expect(&Tok::Op(")"))?;
        Ok(args)
    }

    /// What follows the name or operator's symbol `name` at token `at`, whose expression alone is
    /// `alone`: arguments, then any number of `!` parts, then `::` if it is a label.
    ///
    /// The parts are SANY's `BangExt`: `!Op`, `!Op(x)` or `!+(x, y)`, `!(x)`, and `!1`, `!<<`, `!>>`,
    /// `!:` or `!@`. `what` names them where they aren't read yet.
    fn applied(&mut self, name: String, alone: Expr, at: usize, left: Prec, what: &str) -> Result<Expr> {
        let mut args = self.op_args()?;
        let mut label_at = Some(at);
        while self.is(&Tok::Op("!")) {
            self.unsupported(what);
            self.pos += 1;
            // SANY's parser takes `M!L(x) ::` for a label, but not `M!L ::`.
            label_at = None;
            let part = self.pos;
            let tok = self.peek().clone();
            let symbol = op_symbol(&tok).or((tok == Tok::Op("\\X")).then_some("\\X"));
            args = Vec::new();
            // A subscript takes only `!Op` and `!Op(x)`: SANY's `NoOpExtension`.
            let named = matches!(tok, Tok::Ident(_) | Tok::Kw("TRUE" | "FALSE" | "BOOLEAN" | "STRING"));
            if left == SUBSCRIPT && !named && tok != Tok::Op("@") {
                let found = self.found();
                return self.fail(format!("expected a name after `!` in a subscript, found {found}: add parentheses, `_(...)`"));
            }
            match tok {
                Tok::Op("(") => args = self.op_args()?,
                Tok::Num(_) | Tok::Op("<<" | ">>" | ":") => self.pos += 1,
                Tok::Op("@") if left != SUBSCRIPT => self.pos += 1,
                _ if named || left == SUBSCRIPT => {
                    self.pos += 1;
                    args = self.op_args()?;
                    label_at = (!args.is_empty()).then_some(part);
                }
                _ => {
                    let Some(op) = symbol else {
                        let found = self.found();
                        return self.fail(format!(
                            "expected what `!` picks (a name, an operator, a number, `(`, `<<`, `>>`, `:` or `@`), found {found}"
                        ));
                    };
                    // `x == M!SUBSET` and then `y == 1`: SANY's lexer finds `SUBSET y ==`.
                    if self.at_defbreak() {
                        return self.fail(format!(
                            "SANY reads `{op}` and the name after it as a definition's start: put `(...)` around the expression it ends"
                        ));
                    }
                    self.pos += 1;
                    self.last_op = symbol_prec(op);
                    args = self.op_args()?;
                    label_at = (!args.is_empty()).then_some(part);
                }
            }
        }
        if self.is(&Tok::Op("::")) {
            return match label_at {
                Some(at) => self.labeled(name, &args, at, left),
                None => self.fail("a label is a name, not `M!Op`: `L::`"),
            };
        }
        Ok(if args.is_empty() { alone } else { Expr::Call(name, args) })
    }

    /// Whether a definition starts at the next token (see [`defbreaks`]).
    fn at_defbreak(&mut self) -> bool {
        self.defbreak_at(0)
    }

    /// Whether a definition starts `k` tokens ahead.
    fn defbreak_at(&mut self, k: usize) -> bool {
        let at = self.pos.saturating_add(k);
        let starts = self.defbreaks.get_or_insert_with(|| defbreaks(&self.toks));
        starts.binary_search(&at).is_ok()
    }

    // Expressions.

    /// An expression that stands alone: an operand of no operator.
    fn expr(&mut self) -> Result<Expr> {
        self.operand(VOID)
    }

    /// The operand to the right of `left`: it ends at an operator that `left` takes first, and
    /// overlapping ranges are an error (see [`order`]).
    fn operand(&mut self, left: Prec) -> Result<Expr> {
        self.deeper(|p| p.operand_here(left))
    }

    fn operand_here(&mut self, left: Prec) -> Result<Expr> {
        // SANY compares a prefix minus with the operator right before it: after one whose range is
        // all above the minus's, it is a conflict, so `a * -b` is an error and `a + -b` isn't.
        if self.is(&Tok::Op("-")) && order(left, NEG) == Order::Left {
            return self.conflict(left, NEG);
        }
        let mut e = self.prefix(left)?;
        // Whether `e` is a `\X` read here, so that a further set joins it; one in parentheses comes
        // from `prefix` and stays a set of its own.
        let mut times = false;
        let mut open = false;
        loop {
            e = match self.peek() {
                Tok::Op(op @ ("'" | "^+" | "^*" | "^#")) => {
                    let op: &'static str = op;
                    let right = postfix_prec(op);
                    match order(left, right) {
                        Order::Left => break,
                        Order::Conflict => return self.conflict(left, right),
                        Order::Right => {}
                    }
                    self.pos += 1;
                    self.last_op = right;
                    (times, open) = (false, true);
                    if op == "'" { Expr::Prime(Box::new(e)) } else { Expr::Postfix(op, Box::new(e)) }
                }
                Tok::Op("[") => {
                    self.pos += 1;
                    if self.binds_next() {
                        return self.fail("SANY can't read `f[x \\in S]`: add parentheses, `f[(x \\in S)]`");
                    }
                    let args = self.comma_list(Self::expr)?;
                    self.expect(&Tok::Op("]"))?;
                    self.last_op = APPLY;
                    (times, open) = (false, false);
                    Expr::Apply(Box::new(e), args)
                }
                Tok::Op(".") => {
                    self.pos += 1;
                    (times, open) = (false, false);
                    Expr::Field(Box::new(e), self.ident()?)
                }
                tok => {
                    let Some(right) = infix(tok) else { break };
                    match order(left, right) {
                        Order::Left => break,
                        Order::Conflict => return self.conflict(left, right),
                        Order::Right => {}
                    }
                    self.pos += 1;
                    self.last_op = right;
                    let operand = self.operand(right)?;
                    let joins = times;
                    times = right.op == "\\X";
                    open = !times;
                    match &mut e {
                        Expr::Times(sets) if times && joins => {
                            sets.push(operand);
                            continue;
                        }
                        _ if times => Expr::Times(vec![e, operand]),
                        _ => Expr::Infix(right.op, Box::new(e), Box::new(operand)),
                    }
                }
            };
        }
        self.open = open;
        Ok(e)
    }

    /// What may follow `[A]_`, `<<A>>_`, `WF_` or `SF_`, as in SANY's grammar (`ReducedExpression`): a
    /// name, applied or not, or something in brackets of its own: `(e)`, `{…}`, `[…]`, `<<…>>`. What
    /// comes after it (an infix or postfix operator, `[x]`, `.f`) applies to the whole action, so
    /// `[A]_v'` is `([A]_v)'`. It is a level of its own.
    ///
    /// Where SANY's parser reads more, all of SANY gives an error or worse, so it is an error here:
    /// `[A]_[x]`, a function application with no function; `WF_[A]_v(B)`, a condition on `[A]_v`;
    /// and `<<A, B>>_v`, for which it takes `B` as the subscript. SANY's parser drops the arguments of
    /// `[A]_F(x)`, and then says that `F` needs them; the tree has them here. It rejects
    /// `WF_F(x)([A]_v)`, which is read here too; both read `WF_(F(x))([A]_v)`.
    fn subscript(&mut self) -> Result<Expr> {
        let ok =
            matches!(self.peek(), Tok::Ident(_) | Tok::Kw("TRUE" | "FALSE" | "BOOLEAN" | "STRING") | Tok::Op("@" | "(" | "{" | "[" | "<<"));
        if !ok {
            return self.fail(format!("a subscript is a name or in brackets, found {}: add parentheses, `_(...)`", self.peek()));
        }
        self.deeper(|p| p.prefix(SUBSCRIPT))
    }

    /// `WF_v(A)` or, if `strong`, `SF_v(A)`. In `WF_f(x)(A)` the subscript is `f(x)`.
    fn fair(&mut self, strong: bool) -> Result<Expr> {
        self.pos += 1;
        let named = matches!(self.peek(), Tok::Ident(_) | Tok::Op("@") | Tok::Kw(_));
        let mut sub = self.subscript()?;
        let action = match &mut sub {
            // The one pair of parentheses after a name holds the action.
            Expr::Call(name, args) if named && !self.is(&Tok::Op("(")) => {
                let (name, action) = (std::mem::take(name), args.pop());
                let (Some(action), true) = (action, args.is_empty()) else {
                    return self.fail("`WF_v(A)` and `SF_v(A)` take one action");
                };
                // As `prefix` reads these without arguments.
                sub = match name.as_str() {
                    "TRUE" | "FALSE" => Expr::Bool(name == "TRUE"),
                    "@" => Expr::At,
                    _ => Expr::Name(name),
                };
                action
            }
            _ => {
                self.expect(&Tok::Op("("))?;
                let action = self.expr()?;
                self.expect(&Tok::Op(")"))?;
                action
            }
        };
        Ok(Expr::Fair(strong, Box::new(sub), Box::new(action)))
    }

    /// The expression after the label `name(args)`, which started at token `at`, with `::` next.
    ///
    /// A label takes all that follows, so under an operator it can change how the expression groups:
    /// `a * b + c` is a sum, `a * L:: b + c` a product. SANY rejects that, and so does tlala. As in
    /// SANY's `labelDoesNotChangeParse`, it is an error where the labeled expression is an infix
    /// (not `\X`) or postfix operator's, without parentheses, and the range of the operator before
    /// the label isn't all below that of the operator symbol *read last* in the expression. That is
    /// mostly its own operator, but not in `a * L:: b + c ^ d`, which SANY and tlala read as
    /// `a * (b + (c ^ d))`.
    fn labeled(&mut self, name: String, args: &[Expr], at: usize, left: Prec) -> Result<Expr> {
        if left == SUBSCRIPT {
            return self.fail("a subscript takes no label: add parentheses, `_(L:: v)`");
        }
        let names: Option<Vec<String>> = args
            .iter()
            .map(|a| match a {
                Expr::Name(n) | Expr::Step(n) => Some(n.clone()),
                Expr::Bool(b) => Some(if *b { "TRUE" } else { "FALSE" }.to_owned()),
                Expr::At => Some("@".to_owned()),
                _ => None,
            })
            .collect();
        // A name each and nothing more, parentheses either: `L(x, y)` is one token, then two for each.
        let Some(args) = names.filter(|n| n.is_empty() || self.pos - at == 2 * n.len() + 2) else {
            return self.fail("a label's arguments are names: `P(x, y) ::`");
        };
        self.pos += 1;
        let e = self.expr()?;
        // SANY takes the operator before the label as it first read it, a prefix minus as infix.
        let before = if left == NEG { symbol_prec("-") } else { left };
        if self.open && before.hi >= self.last_op.lo {
            self.pos = at;
            let op = if left == NEG { "-" } else { left.op };
            return self.fail(format!("the label `{name}` changes what `{op}` applies to: add parentheses after it, `{name}:: (...)`"));
        }
        Ok(Expr::Label(name, args, Box::new(e)))
    }

    /// The error for operators whose ranges overlap, at the second.
    fn conflict<T>(&self, left: Prec, right: Prec) -> Result<T> {
        // The prefix minus is written `-` in an expression.
        let name = |p: Prec| if p == NEG { "-" } else { p.op };
        self.fail(format!("precedence conflict between `{}` and `{}`: add parentheses", name(left), name(right)))
    }

    #[expect(clippy::too_many_lines, reason = "one arm per form: TLA+ has many")]
    fn prefix(&mut self, left: Prec) -> Result<Expr> {
        let tok = self.peek().clone();
        let at = self.pos;
        match tok {
            Tok::Ident(name) => {
                self.pos += 1;
                self.applied(name.clone(), Expr::Name(name), at, left, "`!`, as in an instance's operator `M!Op`,")
            }
            Tok::Step(name) if step_is_ref(&name) => {
                if !self.in_proof() {
                    return self.fail("a step number outside a proof");
                }
                if name.as_bytes()[1] == b'+' {
                    return self.fail("`<+>` can't name a step: write its level");
                }
                self.pos += 1;
                self.applied(name.clone(), Expr::Step(name), at, left, "a part of a step `<1>2!1`")
            }
            Tok::Num(n) => {
                self.pos += 1;
                // A decimal, which SANY reads here and not in its lexer: `1 . 5` is one, `.5` isn't.
                if let (Tok::Op("."), Tok::Num(after)) = (self.peek(), self.peek_at(1)) {
                    let decimal = format!("{n}.{after}");
                    self.pos += 2;
                    return Ok(Expr::Num(decimal));
                }
                Ok(Expr::Num(n))
            }
            Tok::Str(s) => {
                self.pos += 1;
                Ok(Expr::Str(s))
            }
            // Names to SANY's parser, so a label may be one.
            Tok::Kw(name @ ("TRUE" | "FALSE" | "BOOLEAN" | "STRING")) | Tok::Op(name @ "@") => {
                self.pos += 1;
                let alone = match name {
                    "@" => Expr::At,
                    "BOOLEAN" | "STRING" => Expr::Name(name.to_owned()),
                    _ => Expr::Bool(name == "TRUE"),
                };
                self.applied(name.to_owned(), alone, at, left, "`!`")
            }
            Tok::Op("(") => {
                self.pos += 1;
                let e = self.expr()?;
                self.expect(&Tok::Op(")"))?;
                Ok(e)
            }
            Tok::Op(op @ ("/\\" | "\\/")) if self.raw().bullet => self.junction(op),
            Tok::Op(op @ ("~" | "-" | "[]" | "<>")) | Tok::Kw(op @ ("SUBSET" | "UNION" | "DOMAIN" | "ENABLED" | "UNCHANGED")) => {
                self.unary(op)
            }
            Tok::Op(q @ ("\\A" | "\\E")) => {
                self.pos += 1;
                let bounds = self.names_or_bounds()?;
                self.expect(&Tok::Op(":"))?;
                let body = Box::new(self.expr()?);
                Ok(if q == "\\A" { Expr::Forall(bounds, body) } else { Expr::Exists(bounds, body) })
            }
            Tok::Op(op @ ("\\AA" | "\\EE")) => {
                self.unsupported("temporal quantification");
                self.pos += 1;
                let bounds = self.names()?;
                if self.is(&Tok::Op("\\in")) {
                    return self.fail(format!("`{op}` takes names without a set: `{op} x : P`"));
                }
                self.expect(&Tok::Op(":"))?;
                Ok(Expr::Forall(bounds, Box::new(self.expr()?)))
            }
            Tok::Kw("CHOOSE") => {
                self.pos += 1;
                let var = self.pattern()?;
                let set = if self.eat(&Tok::Op("\\in")) { Some(Box::new(self.expr()?)) } else { None };
                self.expect(&Tok::Op(":"))?;
                Ok(Expr::Choose(var, set, Box::new(self.expr()?)))
            }
            Tok::Kw("LAMBDA") => self.fail(
                "`LAMBDA` can only be a whole argument of an operator, `F(LAMBDA x : e)`, or what an instance's `WITH` puts in: \
                 define an operator instead, `Op(x) == e`",
            ),
            Tok::Kw("IF") => {
                self.pos += 1;
                let c = self.expr()?;
                self.expect(&Tok::Kw("THEN"))?;
                let t = self.expr()?;
                self.expect(&Tok::Kw("ELSE"))?;
                let e = self.expr()?;
                Ok(Expr::If(Box::new(c), Box::new(t), Box::new(e)))
            }
            Tok::Kw("CASE") => self.case(),
            Tok::Kw("LET") => {
                self.pos += 1;
                let mut defs = Vec::new();
                while !self.is(&Tok::Kw("IN")) {
                    if self.eat(&Tok::Kw("RECURSIVE")) {
                        self.comma_list(Self::decl)?;
                    } else {
                        defs.push(self.def()?);
                    }
                }
                self.pos += 1;
                Ok(Expr::Let(defs, Box::new(self.expr()?)))
            }
            Tok::Kw(kw @ ("WF_" | "SF_")) => self.fair(kw == "SF_"),
            Tok::Op("{") => self.braces(),
            Tok::Op("[") => self.brackets(),
            Tok::Op("<<") => self.angle(),
            Tok::Kw("INSTANCE") => self.fail("`INSTANCE` is a definition's whole body (`I == INSTANCE M`), or a unit of its own"),
            // An infix or postfix operator's symbol, or `-.`, as SANY's parser reads it in an expression:
            // alone (`F(+, 0)`) or applied (`+(a, b)`). So is `\\land` or `\\lor`, which is no bullet.
            Tok::Op(op) if op_symbol(&tok).is_some() => {
                self.pos += 1;
                self.last_op = symbol_prec(op);
                self.applied(op.to_owned(), Expr::Op(op), at, left, "`!`")
            }
            _ => self.fail(format!("expected an expression, found {}", self.found())),
        }
    }

    /// `<<a, b>>` or `<<A>>_v`.
    fn angle(&mut self) -> Result<Expr> {
        self.pos += 1;
        let items = if self.is(&Tok::Op(">>")) { Vec::new() } else { self.comma_list(Self::expr)? };
        self.expect(&Tok::Op(">>"))?;
        if self.eat(&Tok::Op("_")) {
            let Ok([action]) = <[Expr; 1]>::try_from(items) else {
                return self.fail("`<<A>>_v` takes one action");
            };
            return Ok(Expr::AngleAction(Box::new(action), Box::new(self.subscript()?)));
        }
        Ok(Expr::Tuple(items))
    }

    /// An argument of an operator, or what an instance's `WITH` puts in: `LAMBDA x, y : e`, which can
    /// stand nowhere else, or an expression, which may be an operator's symbol (`F(+, 0)`). A symbol
    /// that can also start an expression (`-`, `~`, `/\`) stands alone only where no expression
    /// follows it: the next token can't start one, or a definition starts there
    /// (`INSTANCE M WITH x <- -` then `Y == 1`).
    fn arg(&mut self) -> Result<Expr> {
        if self.eat(&Tok::Kw("LAMBDA")) {
            let params = self.comma_list(Self::ident)?;
            self.expect(&Tok::Op(":"))?;
            return Ok(Expr::Lambda(params, Box::new(self.expr()?)));
        }
        let tok = self.peek();
        if let Some(op) = op_symbol(tok)
            && (prefix_operator(tok) || self.raw().bullet)
            && (!starts_expr(self.peek_at(1)) || self.defbreak_at(1))
        {
            self.pos += 1;
            self.last_op = symbol_prec(op);
            return Ok(Expr::Op(op));
        }
        self.expr()
    }

    fn unary(&mut self, op: &'static str) -> Result<Expr> {
        self.pos += 1;
        self.last_op = symbol_prec(op);
        Ok(Expr::Prefix(op, Box::new(self.operand(prefix_prec(op))?)))
    }

    /// Bullets of `op`, all in the column of the next token: each item ends at a token at or left of it.
    fn junction(&mut self, op: &'static str) -> Result<Expr> {
        let stop = self.raw().stop;
        let mut items = Vec::new();
        loop {
            let t = self.raw();
            self.fences.push(Fence { stop, line: t.line, col: t.col });
            self.pos += 1;
            let item = self.expr();
            self.fences.pop();
            items.push(item?);
            let t = self.raw();
            if self.fenced(t) || t.stop != stop || !t.bullet || t.tok != Tok::Op(op) {
                break;
            }
        }
        Ok(if op == "/\\" { Expr::And(items) } else { Expr::Or(items) })
    }

    fn case(&mut self) -> Result<Expr> {
        self.pos += 1;
        let mut arms = Vec::new();
        let mut other = None;
        loop {
            if self.eat(&Tok::Kw("OTHER")) {
                self.expect(&Tok::Op("->"))?;
                other = Some(Box::new(self.expr()?));
                break;
            }
            let cond = self.expr()?;
            self.expect(&Tok::Op("->"))?;
            arms.push((cond, self.expr()?));
            if !self.eat(&Tok::Op("[]")) {
                break;
            }
        }
        Ok(Expr::Case(arms, other))
    }

    fn pattern(&mut self) -> Result<Pattern> {
        if self.eat(&Tok::Op("<<")) {
            let names = self.comma_list(Self::ident)?;
            self.expect(&Tok::Op(">>"))?;
            return Ok(Pattern::Tuple(names));
        }
        Ok(Pattern::Name(self.ident()?))
    }

    /// Whether names or a tuple of names, and then `\in`, come next. After `{` or `[` SANY takes that
    /// for the start of `{x \in S : p}` or `[x \in S |-> e]` whatever follows, and so does tlala.
    fn binds_next(&self) -> bool {
        let tuple = self.is(&Tok::Op("<<"));
        let mut k = usize::from(tuple);
        loop {
            // After a comma comes a name: `{a, \in(x, S)}` binds nothing. `<<>>` is a tuple too.
            if matches!(self.peek_at(k), Tok::Ident(_)) {
                k += 1;
            } else if !tuple || k > 1 {
                return false;
            }
            if self.peek_at(k) != &Tok::Op(",") {
                break;
            }
            k += 1;
        }
        if tuple {
            if self.peek_at(k) != &Tok::Op(">>") {
                return false;
            }
            k += 1;
        }
        self.peek_at(k) == &Tok::Op("\\in")
    }

    fn braces(&mut self) -> Result<Expr> {
        self.pos += 1;
        if self.eat(&Tok::Op("}")) {
            return Ok(Expr::SetEnum(Vec::new()));
        }
        // As in SANY, what follows `{x \in` is a set up to the `:`, `,` or `}`, whatever operators are in
        // it: `{x \in S = T}` is `{x \in (S = T)}`. Read once, so nesting takes no more time (#44).
        let first = if self.binds_next() {
            let var = self.pattern()?;
            if self.is(&Tok::Op(",")) {
                return self.fail("SANY can't read `{a, x \\in S}`: add parentheses, `{a, (x \\in S)}`");
            }
            self.expect(&Tok::Op("\\in"))?;
            let set = self.expr()?;
            if self.eat(&Tok::Op(":")) {
                let pred = self.expr()?;
                self.expect(&Tok::Op("}"))?;
                return Ok(Expr::SetFilter(Box::new(Bound { vars: vec![var], set: Some(set) }), Box::new(pred)));
            }
            let member = match var {
                Pattern::Name(x) => Expr::Name(x),
                Pattern::Tuple(xs) => Expr::Tuple(xs.into_iter().map(Expr::Name).collect()),
            };
            Expr::Infix("\\in", Box::new(member), Box::new(set))
        } else {
            self.expr()?
        };
        if self.eat(&Tok::Op(":")) {
            let bounds = self.quant_bounds()?;
            self.expect(&Tok::Op("}"))?;
            return Ok(Expr::SetMap(Box::new(first), bounds));
        }
        let mut items = vec![first];
        while self.eat(&Tok::Op(",")) {
            items.push(self.expr()?);
        }
        self.expect(&Tok::Op("}"))?;
        Ok(Expr::SetEnum(items))
    }

    fn brackets(&mut self) -> Result<Expr> {
        self.pos += 1;
        if matches!(self.peek(), Tok::Ident(_)) && matches!(self.peek_at(1), Tok::Op("|->" | ":")) {
            let set = self.peek_at(1) == &Tok::Op(":");
            let sep = Tok::Op(if set { ":" } else { "|->" });
            let fields = self.comma_list(|p| {
                let name = p.ident()?;
                p.expect(&sep)?;
                Ok((name, p.expr()?))
            })?;
            self.expect(&Tok::Op("]"))?;
            return Ok(if set { Expr::RecordSet(fields) } else { Expr::Record(fields) });
        }
        // So `[x \in S]_v` is an error, and `[(x \in S)]_v` isn't.
        if self.binds_next() {
            let bounds = self.quant_bounds()?;
            self.expect(&Tok::Op("|->"))?;
            let body = self.expr()?;
            self.expect(&Tok::Op("]"))?;
            return Ok(Expr::Function(bounds, Box::new(body)));
        }
        let first = self.expr()?;
        if self.eat(&Tok::Op("->")) {
            let range = self.expr()?;
            self.expect(&Tok::Op("]"))?;
            return Ok(Expr::FunctionSet(Box::new(first), Box::new(range)));
        }
        if self.eat(&Tok::Kw("EXCEPT")) {
            let updates = self.comma_list(Self::update)?;
            self.expect(&Tok::Op("]"))?;
            return Ok(Expr::Except(Box::new(first), updates));
        }
        self.expect(&Tok::Op("]"))?;
        if self.eat(&Tok::Op("_")) {
            return Ok(Expr::BoxAction(Box::new(first), Box::new(self.subscript()?)));
        }
        self.fail("`[A]` needs a subscript: `[A]_vars`")
    }

    /// `![a][b].c = e` in an `EXCEPT`.
    fn update(&mut self) -> Result<(Vec<Sel>, Expr)> {
        self.expect(&Tok::Op("!"))?;
        let mut path = Vec::new();
        loop {
            if self.eat(&Tok::Op("[")) {
                path.push(Sel::Index(self.comma_list(Self::expr)?));
                self.expect(&Tok::Op("]"))?;
            } else if self.eat(&Tok::Op(".")) {
                path.push(Sel::Field(self.ident()?));
            } else {
                break;
            }
        }
        if path.is_empty() {
            return self.fail("expected `[` or `.` after `!`");
        }
        self.expect(&Tok::Op("="))?;
        Ok((path, self.expr()?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{NewDecl, Step};

    fn parse(src: &str) -> Result<Module> {
        super::parse(src, None)
    }

    /// An expression as an s-expression with all it holds, but the names a `LET` defines: the
    /// notation of `sany/Tree.java`.
    fn sx(e: &Expr) -> String {
        let all = |es: &[Expr]| es.iter().map(sx).collect::<Vec<_>>().join(" ");
        let fields = |fs: &[(String, Expr)]| fs.iter().map(|(n, e)| format!("({n} {})", sx(e))).collect::<Vec<_>>().join(" ");
        let var = |v: &Pattern| match v {
            Pattern::Name(n) => n.clone(),
            Pattern::Tuple(ns) => format!("<<{}>>", ns.join(" ")),
        };
        let bound = |b: &Bound| {
            let vars = b.vars.iter().map(var).collect::<Vec<_>>().join(" ");
            b.set.as_ref().map_or(format!("({vars})"), |s| format!("({vars} \\in {})", sx(s)))
        };
        let bounds = |bs: &[Bound]| bs.iter().map(bound).collect::<Vec<_>>().join(" ");
        match e {
            Expr::Name(s) | Expr::Num(s) | Expr::Step(s) => s.clone(),
            Expr::Str(s) => format!("{s:?}"),
            Expr::Bool(b) => b.to_string(),
            Expr::At => "@".into(),
            Expr::Call(f, a) => format!("({f} {})", all(a)),
            Expr::Apply(f, a) => format!("([] {} {})", sx(f), all(a)),
            Expr::Field(r, f) => format!("(. {} {f})", sx(r)),
            Expr::Prefix(op, a) | Expr::Postfix(op, a) => format!("({op} {})", sx(a)),
            Expr::Infix(op, a, b) => format!("({op} {} {})", sx(a), sx(b)),
            Expr::Times(es) => format!("(\\X {})", all(es)),
            Expr::Prime(a) => format!("(' {})", sx(a)),
            Expr::Op(op) => format!("`{op}`"),
            Expr::Label(l, args, e) => format!("({l}{args:?}:: {})", sx(e)),
            Expr::Instance(i) => format!("(instance {} {})", i.module, fields(&i.with)),
            Expr::And(es) => format!("(and {})", all(es)),
            Expr::Or(es) => format!("(or {})", all(es)),
            Expr::Forall(bs, b) => format!("(A {} {})", bounds(bs), sx(b)),
            Expr::Exists(bs, b) => format!("(E {} {})", bounds(bs), sx(b)),
            Expr::Choose(v, None, p) => format!("(choose ({}) {})", var(v), sx(p)),
            Expr::Choose(v, Some(s), p) => format!("(choose ({} \\in {}) {})", var(v), sx(s), sx(p)),
            Expr::If(c, t, f) => format!("(if {} {} {})", sx(c), sx(t), sx(f)),
            Expr::Case(arms, other) => {
                let mut arms: Vec<String> = arms.iter().map(|(c, v)| format!("({} {})", sx(c), sx(v))).collect();
                arms.extend(other.as_ref().map(|o| format!("(other {})", sx(o))));
                format!("(case {})", arms.join(" "))
            }
            Expr::Tuple(es) => format!("(<< {})", all(es)),
            Expr::SetEnum(es) => format!("({{}} {})", all(es)),
            Expr::SetFilter(b, p) => format!("(filter {} {})", bound(b), sx(p)),
            Expr::SetMap(e, bs) => format!("(map {} {})", sx(e), bounds(bs)),
            Expr::Except(f, updates) => {
                let sel = |s: &Sel| match s {
                    Sel::Index(es) => format!("[{}]", all(es)),
                    Sel::Field(f) => format!(".{f}"),
                };
                let update = |(path, e): &(Vec<Sel>, Expr)| format!("({} {})", path.iter().map(sel).collect::<String>(), sx(e));
                format!("(except {} {})", sx(f), updates.iter().map(update).collect::<Vec<_>>().join(" "))
            }
            Expr::BoxAction(a, v) => format!("([]_ {} {})", sx(a), sx(v)),
            Expr::AngleAction(a, v) => format!("(<<>>_ {} {})", sx(a), sx(v)),
            Expr::Fair(strong, v, a) => format!("({} {} {})", if *strong { "SF_" } else { "WF_" }, sx(v), sx(a)),
            Expr::Let(ds, b) => format!("(let {} {})", ds.iter().map(|d| sx(&d.body)).collect::<Vec<_>>().join(" "), sx(b)),
            Expr::Lambda(ps, b) => format!("(lambda ({}) {})", ps.join(" "), sx(b)),
            Expr::Function(bs, b) => format!("(fn {} {})", bounds(bs), sx(b)),
            Expr::Record(fs) => format!("(rec {})", fields(fs)),
            Expr::RecordSet(fs) => format!("(recs {})", fields(fs)),
            Expr::FunctionSet(a, b) => format!("(-> {} {})", sx(a), sx(b)),
        }
    }

    fn body(src: &str) -> String {
        let m = parse(&format!("---- MODULE M ----\nX ==\n{src}\n====")).unwrap();
        sx(&m.defs().next().unwrap().body)
    }

    #[test]
    fn precedence_follows_the_book() {
        assert_eq!(body("a /\\ b => c \\/ d"), "(=> (/\\ a b) (\\/ c d))");
        assert_eq!(body("~a = b /\\ c"), "(/\\ (~ (= a b)) c)");
        assert_eq!(body("a \\in S \\cup T"), "(\\in a (\\cup S T))");
        assert_eq!(body("1..n - 1"), "(.. 1 (- n 1))");
        assert_eq!(body("a - b - c"), "(- (- a b) c)");
        assert_eq!(body("x' = f[i].g + 1"), "(= (' x) (+ (. ([] f i) g) 1))");
        assert_eq!(body("Len(s) > 0 => (s[1] = 0 => p)"), "(=> (> (Len s) 0) (=> (= ([] s 1) 0) p))");
        assert_eq!(body("\\A x \\in S : x = 1 /\\ y"), "(A (x \\in S) (/\\ (= x 1) y))");
    }

    /// Asserts that `X == {src}` is a precedence conflict between `left` and `right`, at the start
    /// of `at`, the end of `src` from the second operator on.
    fn conflict(src: &str, left: &str, right: &str, at: &str) {
        let e = parse(&format!("---- MODULE M ----\nX == {src}\n====")).unwrap_err();
        assert!(src.ends_with(at), "{src} ends with {at}");
        let col = "X == ".len() + src.len() - at.len() + 1;
        let msg = format!("precedence conflict between `{left}` and `{right}`: add parentheses");
        assert_eq!((e.line, e.col, e.msg.as_str(), e.unsupported), (2, col, msg.as_str(), false), "{src}");
    }

    // The cases of #30, which SANY 1.7.4 rejects, each with the grouping parentheses make legal.

    #[test]
    fn conjunction_and_disjunction_conflict() {
        conflict("TRUE /\\ FALSE \\/ TRUE", "/\\", "\\/", "\\/ TRUE");
        conflict("TRUE \\/ FALSE /\\ TRUE", "\\/", "/\\", "/\\ TRUE");
        assert_eq!(body("(TRUE /\\ FALSE) \\/ TRUE"), "(\\/ (/\\ true false) true)");
        assert_eq!(body("a /\\ b \\land c"), "(/\\ (/\\ a b) c)");
    }

    #[test]
    fn union_and_intersection_conflict() {
        conflict("{1} \\cup {2} \\cap {3}", "\\cup", "\\cap", "\\cap {3}");
        assert_eq!(body("{1} \\cup ({2} \\cap {3})"), "(\\cup ({} 1) (\\cap ({} 2) ({} 3)))");
        assert_eq!(body("S \\cup T \\union U"), "(\\cup (\\cup S T) U)");
    }

    #[test]
    fn set_difference_does_not_chain() {
        conflict("{1} \\ {2} \\ {3}", "\\", "\\", "\\ {3}");
        assert_eq!(body("({1} \\ {2}) \\ {3}"), "(\\ (\\ ({} 1) ({} 2)) ({} 3))");
    }

    #[test]
    fn times_and_div_conflict() {
        conflict("1 * 2 \\div 3", "*", "\\div", "\\div 3");
        conflict("1 \\div 2 * 3", "\\div", "*", "* 3");
        assert_eq!(body("1 * 2 * 3"), "(* (* 1 2) 3)");
        assert_eq!(body("1 + 2 \\div 3"), "(+ 1 (\\div 2 3))");
    }

    #[test]
    fn implication_does_not_chain() {
        conflict("TRUE => FALSE => TRUE", "=>", "=>", "=> TRUE");
        assert_eq!(body("TRUE => (FALSE => TRUE)"), "(=> true (=> false true))");
        // However long the chain, the error is at the second `=>`.
        let long = format!("---- MODULE M ----\nX == y{}\n====", " => y".repeat(100_000));
        assert_eq!(on_2_mib(|| parse(&long).unwrap_err().col), 13);
    }

    #[test]
    fn unchanged_and_equals_conflict() {
        conflict("UNCHANGED a = a", "UNCHANGED", "=", "= a");
        assert_eq!(body("UNCHANGED (a = a)"), "(UNCHANGED (= a a))");
        assert_eq!(body("UNCHANGED a /\\ b"), "(/\\ (UNCHANGED a) b)");
    }

    /// A prefix operator's range is compared with the infix or postfix operator after its operand,
    /// and the prefix minus with the operator before it, as in SANY.
    #[test]
    fn prefix_and_postfix_operators_have_ranges() {
        for (src, left, right, at) in [
            ("[]a = b", "[]", "=", "= b"),
            ("SUBSET a + b", "SUBSET", "+", "+ b"),
            ("DOMAIN f \\X S", "DOMAIN", "\\X", "\\X S"),
            ("[]x'", "[]", "'", "'"),
            ("ENABLED x^+", "ENABLED", "^+", "^+"),
            ("a * -b", "*", "-", "-b"),
            ("a ^ - - b", "^", "-", "- - b"),
            ("- a ^ - b", "^", "-", "- b"),
            ("a \\cdot b + c", "\\cdot", "+", "+ c"),
            ("a + b \\cdot c", "+", "\\cdot", "\\cdot c"),
            ("[][A]_v'", "[]", "'", "'"),
            ("ENABLED <<A>>_v^+", "ENABLED", "^+", "^+"),
        ] {
            conflict(src, left, right, at);
        }
        for (src, sx) in [
            ("~a = b /\\ c", "(/\\ (~ (= a b)) c)"),
            ("~a + b", "(~ (+ a b))"),
            ("[]a /\\ <>b", "(/\\ ([] a) (<> b))"),
            ("SUBSET S \\cup T", "(\\cup (SUBSET S) T)"),
            ("a + -b", "(+ a (- b))"),
            ("- - a", "(- (- a))"),
            ("-a^b", "(- (^ a b))"),
            ("-a - b", "(- (- a) b)"),
            ("a * ~b", "(* a (~ b))"),
            ("-x' + ~y'", "(+ (- (' x)) (~ (' y)))"),
            ("SUBSET x^+", "(SUBSET (^+ x))"),
            ("[](x')", "([] (' x))"),
            ("x^+' = f[1]'", "(= (' (^+ x)) (' ([] f 1)))"),
            ("[]f[x]", "([] ([] f x))"),
            ("UNCHANGED r.a", "(UNCHANGED (. r a))"),
            ("a \\cdot b \\cdot c", "(\\cdot (\\cdot a b) c)"),
            ("[A]_x' /\\ <<A>>_v", "(/\\ (' ([]_ A x)) (<<>>_ A v))"),
            ("[A]_v[1]", "([] ([]_ A v) 1)"),
            ("[A]_v.f", "(. ([]_ A v) f)"),
            ("[A]_(v')", "([]_ A (' v))"),
        ] {
            assert_eq!(body(src), sx, "{src}");
        }
    }

    /// A bullet's item is an expression of its own, so a list of `/\` items holds `\/`; inside one
    /// item, mixing them is a conflict.
    #[test]
    fn junction_lists_hold_the_other_junction() {
        assert_eq!(body("  /\\ a \\/ b\n  /\\ c\n  /\\ \\/ d /\\ e\n     \\/ f"), "(and (\\/ a b) c (or (/\\ d e) f))");
        assert_eq!(body("  \\/ a /\\ b\n  \\/ c => d"), "(or (/\\ a b) (=> c d))");
        assert_eq!(body("a \\/ /\\ b\n     /\\ c"), "(\\/ a (and b c))");
        let e = parse("---- MODULE M ----\nX ==\n  /\\ a\n  /\\ c \\/ d /\\ e\n====").unwrap_err();
        assert_eq!((e.line, e.col), (4, 13), "{e:?}");
        assert_eq!(e.msg, "precedence conflict between `\\/` and `/\\`: add parentheses");
    }

    /// The token the lexer makes of an operator's name.
    fn token(name: &str) -> Tok {
        let (toks, _) = lex(&format!("---- MODULE M ----\n{name}\n===="));
        assert_eq!(toks.len(), 6, "{name} is one token: {toks:?}");
        toks[3].tok.clone()
    }

    fn op_name(tok: &Tok) -> &'static str {
        match tok {
            Tok::Op(op) | Tok::Kw(op) => op,
            t => panic!("not an operator: {t}"),
        }
    }

    /// tlala's ranges and associativity are SANY's (`sany/operators.txt`), operator by operator
    /// both ways, synonyms included.
    #[test]
    fn the_operator_table_is_sanys() {
        let mut sany = Vec::new();
        for line in include_str!("../sany/operators.txt").lines().filter(|l| !l.starts_with('#')) {
            match line.split_whitespace().collect::<Vec<_>>()[..] {
                // Application and fields bind tighter than any operator (see `postfix_prec`); SANY's
                // lexer doesn't read `\mod`, which the table names (see the lexer's tests).
                ["operator", "[" | ".", ..] | ["synonym", "\\mod", "%"] => {}
                ["operator", name, lo, hi, assoc, fix] => {
                    let assoc = if assoc == "Left" { Assoc::Left } else { Assoc::None };
                    let want = (lo.parse::<u8>().unwrap(), hi.parse::<u8>().unwrap(), assoc);
                    let tok = token(name);
                    let got = match fix {
                        "infix" | "nfix" => infix(&tok),
                        "prefix" if name == "-." => Some(NEG),
                        "prefix" => Some(prefix_prec(op_name(&tok))),
                        _ => postfix(&tok).map(postfix_prec),
                    };
                    assert_eq!(got.map(|p| (p.lo, p.hi, p.assoc)), Some(want), "{line}");
                    sany.push((tok, fix != "infix" && fix != "nfix"));
                }
                ["synonym", a, b] => assert_eq!(token(a), token(b), "{line}"),
                _ => panic!("a line of sany/operators.txt that isn't an operator or a synonym: {line}"),
            }
        }
        // Every infix operator tlala reads is in SANY's table.
        let lexed = crate::lexer::SYMBOLS.iter().map(|&(_, op)| op).chain(crate::lexer::BACKSLASH.iter().map(|&(_, op)| op));
        for op in lexed {
            if infix(&Tok::Op(op)).is_some() {
                assert!(sany.contains(&(Tok::Op(op), false)), "`{op}` is not an infix operator in SANY's table");
            }
        }
    }

    #[test]
    fn junction_lists_end_at_their_column() {
        let src = "  /\\ a\n  /\\ \\/ b\n     \\/ c\n  /\\ d";
        assert_eq!(body(src), "(and a (or b c) d)");
        let src = "  \\/ p\n  \\/ \\E m \\in S :\n       \\/ q\n       \\/ r\n  \\/ s";
        assert_eq!(body(src), "(or p (E (m \\in S) (or q r)) s)");
        // A conjunction written inline in a bullet is an infix, not a new list.
        assert_eq!(body("  /\\ a /\\ b => c\n  /\\ d"), "(and (=> (/\\ a b) c) d)");
    }

    #[test]
    fn brackets_braces_and_actions() {
        assert_eq!(body("[x \\in S |-> 0]"), "(fn (x \\in S) 0)");
        assert_eq!(body("[a |-> 1, b |-> 2]"), "(rec (a 1) (b 2))");
        assert_eq!(body("[a : S, b : T]"), "(recs (a S) (b T))");
        assert_eq!(body("[S -> T]"), "(-> S T)");
        assert_eq!(body("[f EXCEPT ![a] = @ + 1, !.b = 2]"), "(except f ([a] (+ @ 1)) (.b 2))");
        assert_eq!(body("{x \\in S : x > 1}"), "(filter (x \\in S) (> x 1))");
        assert_eq!(body("{s.id : s \\in S}"), "(map (. s id) (s \\in S))");
        assert_eq!(body("{x \\in S}"), "({} (\\in x S))");
        assert_eq!(body("Init /\\ [][Next]_vars"), "(/\\ Init ([] ([]_ Next vars)))");
        assert_eq!(body("<<>>"), "(<< )");
    }

    #[test]
    fn let_case_and_if() {
        assert_eq!(body("LET a == 1\n    b == 2\nIN a + b"), "(let 1 2 (+ a b))");
        assert_eq!(body("CASE x = 1 -> a [] OTHER -> b"), "(case ((= x 1) a) (other b))");
        assert_eq!(body("IF a THEN b ELSE c + 1"), "(if a b (+ c 1))");
    }

    #[test]
    fn errors_name_the_place_and_unsupported_forms_say_so() {
        let e = parse("---- MODULE M ----\nX == (a + \n====").unwrap_err();
        assert_eq!((e.line, e.col, e.unsupported), (3, 1, false));
        let e = parse("---- MODULE M ----\nX == M!Op\n====").unwrap_err();
        assert!(e.unsupported, "{e:?}");
        let e = parse("---- MODULE M ----\nX == a = b = c\n====").unwrap_err();
        assert_eq!((e.line, e.col, e.msg.as_str()), (2, 12, "precedence conflict between `=` and `=`: add parentheses"));
    }

    /// The error in `src` after a module's header line: its place, and what it says.
    fn error(src: &str) -> (usize, usize, String, bool) {
        let e = parse(&format!("---- MODULE M ----\n{src}\n====")).expect_err(src);
        (e.line, e.col, e.msg, e.unsupported)
    }

    /// Brackets don't lift a list's column: a token of an item at or left of its bullet is an error at
    /// that token, which names the bullet (#33).
    #[test]
    fn a_list_in_brackets_stays_right_of_the_bullet_around_it() {
        for (src, line, col, found, bullet) in [
            // The three cases of #33.
            ("x == /\\ ( TRUE\n   /\\ FALSE )", 3, 4, "`/\\`", "2:6"),
            ("x == /\\ ( \\/ A\n  \\/ B )", 3, 3, "`\\/`", "2:6"),
            ("x ==\n    /\\ a\n    /\\ (b\n  \\/ c)", 5, 3, "`\\/`", "4:5"),
            // The bullet named is the item's own, and a closing bracket counts.
            ("x ==\n  /\\ a\n  /\\ ( b\n  )", 5, 3, "`)`", "4:3"),
            ("x == /\\ [y |-> 1\n].y", 3, 1, "`]`", "2:6"),
            ("x == /\\ F(1,\n 2)", 3, 2, "`2`", "2:6"),
            ("x == /\\ LET F(\n _+_) == 1 IN 1", 3, 2, "`_`", "2:6"),
            ("x == /\\ r.\nf = 1", 3, 1, "`f`", "2:6"),
        ] {
            let (l, c, msg, unsupported) = error(src);
            assert_eq!((l, c, unsupported), (line, col, false), "{src}: {msg}");
            assert!(msg.contains(&format!("found {found}, which isn't right of the bullet at {bullet}: ")), "{src}: {msg}");
        }
        // What ends the module isn't indented wrong.
        assert_eq!(error("x == /\\ ( TRUE").2, "expected `)`, found the module's end `====`");
    }

    /// A list's column counts tab stops, as SANY does, and an error's place counts characters.
    #[test]
    fn a_list_is_laid_out_by_tab_stops() {
        assert_eq!(body("\t/\\ a \\/ b\n        /\\ c"), "(and (\\/ a b) c)");
        assert_eq!(body("        /\\ a \\/ b\n  \t/\\ c"), "(and (\\/ a b) c)");
        let (line, col, msg, _) = error("x ==\n    \t/\\ (a\n       b)");
        assert_eq!((line, col), (4, 8), "{msg}");
        assert!(msg.contains("the bullet at 3:6"), "{msg}");
    }

    /// `LAMBDA` anywhere but as a whole argument says where it can be (#32); what SANY makes of each place
    /// is in `sany/trees.tsv`.
    #[test]
    fn lambda_is_only_an_argument() {
        for (src, line, col) in [
            ("x == LAMBDA y : 2", 2, 6),
            ("x == <<1, LAMBDA x : 2>>", 2, 11),
            ("x == F(LAMBDA y : LAMBDA z : 1)", 2, 19),
            ("THEOREM TRUE BY LAMBDA y : y", 2, 17),
            ("THEOREM TRUE BY DEF LAMBDA y : y", 2, 21),
        ] {
            let (l, c, msg, unsupported) = error(src);
            assert_eq!((l, c, unsupported), (line, col, false), "{src}: {msg}");
            assert!(msg.starts_with("`LAMBDA` can only be a whole argument of an operator"), "{src}: {msg}");
        }
        let m = module("I == INSTANCE N WITH F <- LAMBDA y : y\nTHEOREM TRUE\n<1>1. TRUE\n<1> QED BY <1>1(LAMBDA y : y)");
        assert_eq!(sx(&m.defs().next().unwrap().body), "(instance N (F (lambda (y) y)))");
    }

    /// What tlala doesn't read yet is reported only where the rest of the module has no syntax error
    /// (#35), and then the first of it.
    #[test]
    fn a_syntax_error_wins_over_what_isnt_read_yet() {
        assert_eq!(error("x = 1"), (2, 3, "expected `==` after `x`, found `=`".to_owned(), false));
        for unread in ["M!Op", "F(1)!2!<<", "M!+(1, 2)", "\\AA y, z : y", "M!F(LAMBDA y : y)!(1)", "[M!a]_M!v", "@!a", "+!1", "M!L(y) :: 1"]
        {
            let (line, col, msg, unsupported) = error(&format!("x == {unread}\ny == \\EE z : 1"));
            assert!(unsupported && line == 2, "{unread}: {line}:{col}: {msg}");
            for (bad, line, col) in
                [("y == (1 +", 4, 1), ("y == \\foo", 3, 6), ("y == \"a", 3, 6), ("INSTANCE Naturals\ny == (1 +", 5, 1), ("y == 1 2", 3, 8)]
            {
                let (l, c, msg, unsupported) = error(&format!("x == {unread}\n{bad}"));
                assert_eq!((l, c, unsupported), (line, col, false), "{unread}, {bad}: {msg}");
            }
        }
        for (src, col) in [("x == M!Op +", 1), ("THEOREM TRUE\n<1>1. TRUE\n<1> QED BY <1>1!1 1", 19)] {
            let (_, c, msg, unsupported) = error(src);
            assert_eq!((c, unsupported), (col, false), "{src}: {msg}");
        }
        // `SUBSET y ==` is a definition to SANY's lexer.
        assert!(!error("x == M!SUBSET\ny == 1").3);
        assert!(error("x == (M!SUBSET)\ny == 1").3);
        // But a postfix operator's symbol starts none: `a^+` ends there.
        for op in ["^+", "^*", "^#"] {
            assert!(error(&format!("x == M!{op}\ny == 1")).3, "{op}");
            module(&format!("THEOREM TRUE\n<1>1. DEFINE D0 == a{op}\n D1 == b\n<1> QED"));
        }
    }

    /// The first error in the text is the one to say, whether it is in a token or between tokens.
    #[test]
    fn a_syntax_error_wins_over_bad_text_after_it() {
        assert_eq!(error("x = = 1\ny == \\foo"), (2, 3, "expected `==` after `x`, found `=`".to_owned(), false));
        let (line, col, msg, _) = error("x == 1 +\ny == \\foo z = ");
        assert_eq!((line, col), (3, 3), "{msg}");
        let (line, col, msg, _) = error("x == 1 + \\foo\ny = 2");
        assert_eq!((line, col, msg.as_str()), (2, 10, "an operator tlala doesn't know: `\\foo`"));
        assert_eq!(error("x == 1 (* a\n* b").2, "a `(*` comment that never ends");
    }

    /// A module is named as its file, as far as the file's module goes; a syntax error anywhere, and
    /// nothing less, comes first (#31).
    #[test]
    fn a_module_is_named_as_its_file() {
        let says = |src: &str, file: &str| {
            super::parse(src, Some(file)).map(|m| m.name.clone()).map_err(|e| (e.line, e.col, e.unsupported, e.msg))
        };
        let src = "text\n---- MODULE Foo ----\n---- MODULE Inner ----\n====\n====\n---- MODULE Bar ----\n====";
        assert_eq!(says(src, "Foo"), Ok("Foo".to_owned()));
        for file in ["Bar", "Inner", "", "Foo.old", "Foo "] {
            let (line, col, unsupported, msg) = says(src, file).unwrap_err();
            assert_eq!((line, col, unsupported), (2, 13, false), "{msg}");
            assert_eq!(
                msg,
                format!("module `Foo` is in a file named `{file}.tla`: rename the file to `Foo.tla`, or the module to `{file}`")
            );
        }
        assert!(says(src, "foo").unwrap_err().3.contains("`foo.tla` (upper and lower case differ): "));
        let e = says("---- MODULE Foo ----\nx = 1\n====", "Bar").unwrap_err();
        assert_eq!((e.0, e.1), (2, 3), "{}", e.3);
        let e = says("---- MODULE Foo ----\nx == M!a\n====", "Bar").unwrap_err();
        assert_eq!((e.0, e.1, e.2), (1, 13, false), "{}", e.3);
        let e = says("---- MODULE Foo ----\nx == 1\n", "Foo").unwrap_err();
        assert_eq!((e.0, e.1, e.3.as_str()), (3, 1, "module `Foo` has no end: add a `====` line after its last definition"));
    }

    #[test]
    fn a_module_lists_its_parts() {
        let m = parse("---- MODULE M ----\nEXTENDS Naturals\nCONSTANT N, F(_, _)\nVARIABLES x, y\n----\nRECURSIVE G(_)\nG(n) == IF n = 0 THEN 0 ELSE G(n - 1)\nf[i \\in 1..3] == i\n====").unwrap();
        assert_eq!(m.name, "M");
        assert_eq!(m.extends, ["Naturals"]);
        assert_eq!(m.constants().map(|c| (c.name.as_str(), c.arity)).collect::<Vec<_>>(), [("N", 0), ("F", 2)]);
        assert_eq!(m.variables().collect::<Vec<_>>(), ["x", "y"]);
        assert_eq!(m.defs().map(|d| d.name.as_str()).collect::<Vec<_>>(), ["G", "f"]);
    }

    fn module(src: &str) -> Module {
        parse(&format!("---- MODULE M ----\n{src}\n====")).unwrap_or_else(|e| panic!("{src}: {e:?}"))
    }

    /// What each definition defines: its name or symbol, and its parameters with their arities.
    fn heads(src: &str) -> Vec<String> {
        let m = module(src);
        let decl = |d: &Decl| if d.arity == 0 { d.name.clone() } else { format!("{}/{}", d.name, d.arity) };
        m.defs().map(|d| format!("{} {}", d.name, d.params.iter().map(decl).collect::<Vec<_>>().join(" "))).collect()
    }

    /// Infix, prefix and postfix definitions, as in BNFGrammars.tla (`L & M ==`), AddTwo.tla
    /// (`a|b ==`), Prob.tla (`a \odot b ==`), ProtoReals.tla (`_+_`) and FiniteSets.tla (`LOCAL
    /// INSTANCE`).
    #[test]
    fn operator_symbols_are_defined_and_declared() {
        let src = "CONSTANTS _**_, -. _, _^#, C(_)\nRECURSIVE _++_\nL & M == L\na|b == a\na \\odot b == a\n\
                   -. a == a\n~ a == a\nSUBSET a == a\na ^+ == a\na' == a\n\
                   F(_+_, -. _, _^*, G(_, _), x) == x\nLOCAL a (+) b == a";
        assert_eq!(heads(src), ["& L M", "| a b", "(.) a b", "-. a", "~ a", "SUBSET a", "^+ a", "' a", "F +/2 -./1 ^*/1 G/2 x", "(+) a b"]);
        let m = module(src);
        assert_eq!(m.constants().map(|c| (c.name.as_str(), c.arity)).collect::<Vec<_>>(), [("**", 2), ("-.", 1), ("^#", 1), ("C", 1)]);
        assert!(m.defs().last().is_some_and(|d| d.local));
        // `-` is written `-.` where it is defined; `F(_ +)` declares nothing.
        for bad in ["- a == a", "F(- _) == 1", "F(_ +) == 1", "CONSTANT - _", "a . b == a", "LOCAL LOCAL X == 1", "LOCAL CONSTANT C"] {
            assert!(parse(&format!("---- MODULE M ----\n{bad}\n====")).is_err(), "{bad}");
        }
    }

    #[test]
    fn operator_symbols_have_sanys_precedence() {
        assert_eq!(body("a ++ b ** c = d"), "(= (++ a (** b c)) d)");
        assert_eq!(body("a & b \\oplus c"), "((+) (& a b) c)");
        assert_eq!(body("a | b .. c ^^ d"), "(.. (| a b) (^^ c d))");
        assert_eq!(body("a $ b $ c"), "($ ($ a b) c)");
        assert_eq!(body("a := b \\/ c |- d"), "(\\/ (:= a b) (|- c d))");
        assert_eq!(body("x^+^* ' = y^#"), "(= (' (^* (^+ x))) (^# y))");
        assert!(parse("---- MODULE M ----\nX == a |- b |- c\n====").unwrap_err().msg.contains("precedence conflict between `|-` and `|-`"));
        // `-.` names the prefix minus; it doesn't apply it.
        assert!(parse("---- MODULE M ----\nX == -. 1\n====").is_err());
    }

    /// Operators passed as arguments, as in Util.tla (`ReduceSet(\intersect, ...)`), EWD998.tla
    /// (`FoldFunctionOnSet(+, 0, f, S)`) and btree.tla (`IsStrictlyTotallyOrderedUnder(<, Keys)`).
    #[test]
    fn operators_are_arguments() {
        assert_eq!(body("F(+, 0, \\intersect, <, ', ^+, -., (+))"), "(F `+` 0 `\\cap` `<` `'` `^+` `-.` `(+)`)");
        assert_eq!(body("F(-, ~, SUBSET, /\\, [])"), "(F `-` `~` `SUBSET` `/\\` `[]`)");
        assert_eq!(body("F(- x, ~ y)"), "(F (- x) (~ y))");
        assert_eq!(body("+(1, 2)"), "(+ 1 2)");
        for bad in ["F(\\X, 1)", "F(+ +)", "F(0, + 1)", "F(~ ~)"] {
            assert!(parse(&format!("---- MODULE M ----\nX == {bad}\n====")).is_err(), "{bad}");
        }
    }

    /// tlala makes of each expression in `sany/trees.tsv` the tree SANY makes of it, or rejects it as
    /// SANY does; and that tree written back as TLA+, with parentheses only where [`text`] says they
    /// are needed, is the same tree again (#48).
    #[test]
    fn trees_are_sanys() {
        let module = |src: &str| parse(&format!("---- MODULE M ----\nX ==\n{src}\n===="));
        let mut wrong = Vec::new();
        let (mut trees, mut rejected) = (0, 0);
        for line in include_str!("../sany/trees.tsv").lines().filter(|l| !l.is_empty() && !l.starts_with('#')) {
            let (src, want) = line.split_once('\t').unwrap_or_else(|| panic!("no tree: {line}"));
            let got = match module(&src.replace('¶', "\n")) {
                Err(e) if e.unsupported => format!("unsupported: {}", e.msg),
                Err(_) => "reject".to_owned(),
                Ok(m) => {
                    let e = &m.defs().next().unwrap().body;
                    let (tree, back) = (sx(e), text(e, VOID));
                    let again = module(&back).map(|m| sx(&m.defs().next().unwrap().body));
                    if again.as_ref() != Ok(&tree) {
                        wrong.push(format!("{src}\n  tlala {tree}\n  as text {back}\n  again {again:?}"));
                    }
                    tree
                }
            };
            // SANY's tree keeps the spelling; tlala has one name for each operator.
            let want = want.replace("(\\land ", "(/\\ ").replace("(\\lor ", "(\\/ ");
            *(if want == "reject" { &mut rejected } else { &mut trees }) += 1;
            if got != want {
                wrong.push(format!("{src}\n  tlala {got}\n  SANY  {want}"));
            }
        }
        assert!(wrong.is_empty(), "{} of {} differ:\n{}", wrong.len(), trees + rejected, wrong[..wrong.len().min(40)].join("\n"));
        assert!(trees > 100 && rejected > 100, "{trees} trees and {rejected} rejected");
    }

    /// `e` as TLA+, to the right of the operator `left` or on its own ([`VOID`]). A definition in a
    /// `LET` is written `D == …`, as the tree notation leaves its name out.
    fn text(e: &Expr, left: Prec) -> String {
        let alone = |e: &Expr| text(e, VOID);
        let all = |es: &[Expr]| es.iter().map(alone).collect::<Vec<_>>().join(", ");
        // An operand is in parentheses unless it is a name or a number.
        let atom = |e: &Expr| match e {
            Expr::Name(_) | Expr::Num(_) | Expr::Str(_) | Expr::Bool(_) | Expr::At | Expr::Call(..) => alone(e),
            _ => format!("({})", alone(e)),
        };
        // `f[(x \in S)]`: SANY reads `[x \in S` as the start of a function (see `binds_next`).
        let atoms = |es: &[Expr]| es.iter().map(atom).collect::<Vec<_>>().join(", ");
        let fields =
            |fs: &[(String, Expr)], sep: &str| fs.iter().map(|(n, e)| format!("{n} {sep} {}", alone(e))).collect::<Vec<_>>().join(", ");
        let var = |v: &Pattern| match v {
            Pattern::Name(n) => n.clone(),
            Pattern::Tuple(ns) => format!("<<{}>>", ns.join(", ")),
        };
        let bound = |b: &Bound| {
            let vars = b.vars.iter().map(var).collect::<Vec<_>>().join(", ");
            b.set.as_ref().map_or(vars.clone(), |s| format!("{vars} \\in {}", alone(s)))
        };
        let bounds = |bs: &[Bound]| bs.iter().map(bound).collect::<Vec<_>>().join(", ");
        // An item's lines are right of its bullet.
        let item = |op: &str, e: &Expr| format!("\n{op} ({})", alone(e).replace('\n', "\n   "));
        let list = |op: &str, es: &[Expr]| es.iter().map(|e| item(op, e)).collect::<Vec<_>>().concat();
        match e {
            Expr::Name(s) | Expr::Num(s) | Expr::Step(s) => s.clone(),
            Expr::Str(s) => format!("{s:?}"),
            Expr::Bool(b) => if *b { "TRUE" } else { "FALSE" }.to_owned(),
            Expr::At => "@".to_owned(),
            // Spaced: `(+)` is an operator of its own, and `(*` starts a comment.
            Expr::Op(op) => format!(" {op} "),
            // `/\ (a, b)` would start a list.
            Expr::Call(f, a) if f == "/\\" => format!("\\land ({})", all(a)),
            Expr::Call(f, a) if f == "\\/" => format!("\\lor ({})", all(a)),
            Expr::Call(f, a) => format!("{f} ({})", all(a)),
            Expr::Apply(f, a) => format!("{}[{}]", atom(f), atoms(a)),
            Expr::Field(r, f) => format!("{}.{f}", atom(r)),
            Expr::Prefix(op, a) => format!("{op} {}", if matches!(**a, Expr::Label(..)) { text(a, symbol_prec(op)) } else { atom(a) }),
            Expr::Prime(a) => format!("{}'", atom(a)),
            Expr::Postfix(op, a) => format!("{}{op}", atom(a)),
            Expr::Infix(op, a, b) => {
                let b = if matches!(**b, Expr::Label(..)) { text(b, symbol_prec(op)) } else { atom(b) };
                format!("{} {op} {b}", atom(a))
            }
            // A set that is itself a product gets its parentheses from `atom`.
            Expr::Times(es) => es.iter().map(atom).collect::<Vec<_>>().join(" \\X "),
            Expr::Label(l, args, e) => {
                let args = if args.is_empty() { String::new() } else { format!("({})", args.join(", ")) };
                // Under an operator, a label's expression needs its own.
                format!("{l}{args} :: {}", if left == VOID { alone(e) } else { format!("({})", alone(e)) })
            }
            Expr::Instance(_) => unreachable!("not in an expression"),
            Expr::And(es) => list("/\\", es),
            Expr::Or(es) => list("\\/", es),
            Expr::Forall(bs, b) => format!("\\A {} : {}", bounds(bs), alone(b)),
            Expr::Exists(bs, b) => format!("\\E {} : {}", bounds(bs), alone(b)),
            Expr::Choose(v, None, p) => format!("CHOOSE {} : {}", var(v), alone(p)),
            Expr::Choose(v, Some(s), p) => format!("CHOOSE {} \\in {} : {}", var(v), alone(s), alone(p)),
            Expr::If(c, t, f) => format!("IF {} THEN {} ELSE {}", alone(c), alone(t), alone(f)),
            Expr::Case(arms, other) => {
                let mut arms: Vec<String> = arms.iter().map(|(c, v)| format!("{} -> {}", atom(c), atom(v))).collect();
                arms.extend(other.as_ref().map(|o| format!("OTHER -> {}", alone(o))));
                format!("CASE {}", arms.join(" [] "))
            }
            Expr::Tuple(es) => format!("<<{}>>", all(es)),
            Expr::SetEnum(es) => format!("{{{}}}", atoms(es)),
            Expr::SetFilter(b, p) => format!("{{{} : {}}}", bound(b), alone(p)),
            Expr::SetMap(e, bs) => format!("{{{} : {}}}", atom(e), bounds(bs)),
            Expr::Except(f, updates) => {
                let sel = |s: &Sel| match s {
                    Sel::Index(es) => format!("[{}]", all(es)),
                    Sel::Field(f) => format!(".{f}"),
                };
                let update = |(path, e): &(Vec<Sel>, Expr)| format!("!{} = {}", path.iter().map(sel).collect::<String>(), alone(e));
                format!("[{} EXCEPT {}]", atom(f), updates.iter().map(update).collect::<Vec<_>>().join(", "))
            }
            Expr::BoxAction(a, v) => format!("[{}]_({})", atom(a), alone(v)),
            Expr::AngleAction(a, v) => format!("<<{}>>_({})", alone(a), alone(v)),
            Expr::Fair(strong, v, a) => {
                let fair = if *strong { "SF" } else { "WF" };
                // A `LAMBDA` can be the action only after a name's own parentheses, `WF_v(…)`.
                match &**v {
                    Expr::Name(v) => format!("{fair}_{v}({})", alone(a)),
                    v => format!("{fair}_({})({})", alone(v), alone(a)),
                }
            }
            Expr::Let(ds, b) => {
                let defs = ds.iter().map(|d| format!("D == {}\n", alone(&d.body))).collect::<Vec<_>>().concat();
                format!("LET {defs}IN {}", alone(b))
            }
            Expr::Lambda(ps, b) => format!("LAMBDA {} : {}", ps.join(", "), alone(b)),
            Expr::Function(bs, b) => format!("[{} |-> {}]", bounds(bs), alone(b)),
            Expr::Record(fs) => format!("[{}]", fields(fs, "|->")),
            Expr::RecordSet(fs) => format!("[{}]", fields(fs, ":")),
            Expr::FunctionSet(a, b) => format!("[{} -> {}]", atom(a), alone(b)),
        }
    }

    /// A chain of `\X` is one node, and a product in parentheses a set of its own (#48).
    #[test]
    fn a_chain_of_products_is_one_node() {
        assert_eq!(body("a \\X b \\X c \\times d"), "(\\X a b c d)");
        assert_eq!(body("(a \\X b) \\X c"), "(\\X (\\X a b) c)");
        assert_eq!(body("a \\X (b \\X c)"), "(\\X a (\\X b c))");
        assert_eq!(body("((a \\X b)) \\X (c)"), "(\\X (\\X a b) c)");
        assert_eq!(body("(a \\X b \\X c) = d \\X e'"), "(= (\\X a b c) (\\X d (' e)))");
        conflict("a \\X b + c", "\\X", "+", "+ c");
    }

    /// A label under an operator that would take in an operator the first one goes before is an error
    /// at the label, which says to add parentheses; with them it is read (#48).
    #[test]
    fn labels_dont_change_the_grouping() {
        for (before, label, op, after) in [
            ("a * ", "L", "*", "b + c"),
            ("a /\\ ", "L", "/\\", "b /\\ c"),
            ("a => ", "L(x, y)", "=>", "b => c"),
            ("[] ", "L", "[]", "a'"),
            ("- ", "L", "-", "a - b"),
            ("\\A x \\in S : a \\/ ", "L(x)", "\\/", "b \\/ c"),
            ("a /\\ \\E x : b = ", "L(x)", "=", "c = d"),
            ("/\\ a\n/\\ \\/ b\n   \\/ c /\\ ", "L", "/\\", "d => e"),
            ("a + ", "TRUE", "+", "b + c"),
            ("a + ", "+", "+", "b + c"),
        ] {
            let src = format!("---- MODULE M ----\nX ==\n{before}{label} :: {after}\n====");
            let e = parse(&src).unwrap_err();
            let last = before.rsplit('\n').next().unwrap();
            assert_eq!((e.line, e.col), (3 + before.matches('\n').count(), last.chars().count() + 1), "{src}: {e:?}");
            let name = label.split('(').next().unwrap();
            assert_eq!(
                (e.msg, e.unsupported),
                (format!("the label `{name}` changes what `{op}` applies to: add parentheses after it, `{name}:: (...)`"), false)
            );
            let with = format!("---- MODULE M ----\nX ==\n{before}{label} :: ({after})\n====");
            assert!(parse(&with).is_ok(), "{with}");
        }
    }

    /// `[A]_`, `<<A>>_`, `WF_` and `SF_` take the same subscripts (#46, #48).
    #[test]
    fn subscripts_are_names_or_in_brackets() {
        for sub in
            ["-x", "~x", "SUBSET x", "[]x", "1", "\"s\"", "IF a THEN b ELSE c", "\\A x : x", "/\\ a", "+", "WF_v(A)", "LET a == 1 IN a", ""]
        {
            for (open, close) in [("[A]_", ""), ("<<A>>_", ""), ("WF_", "(A)"), ("SF_", "(A)")] {
                let e = parse(&format!("---- MODULE M ----\nX ==\n{open}{sub}{close}\n====")).unwrap_err();
                assert!(!e.unsupported, "{open}{sub}{close}: {e:?}");
                // `WF_` before `(A)` alone has that as its subscript, and no action.
                if !sub.is_empty() || close.is_empty() {
                    assert!(e.msg.starts_with("a subscript is a name or in brackets, found"), "{open}{sub}{close}: {e:?}");
                    assert_eq!((e.line, e.col), if sub.is_empty() { (4, 1) } else { (3, open.len() + 1) }, "{open}{sub}{close}: {e:?}");
                }
                if !sub.is_empty() && sub != "+" {
                    let with = format!("---- MODULE M ----\nX ==\n{open}({sub}){close}\n====");
                    assert!(parse(&with).is_ok(), "{with}");
                }
            }
        }
        // SANY's parser drops the `(x)` of the first, and all of SANY then rejects it.
        assert_eq!(body("[A]_F(x)"), "([]_ A (F x))");
        assert_eq!(body("WF_F(x)(A)"), "(WF_ (F x) A)");
        for bad in [
            "[A]_[x]",
            "<<A, B>>_v",
            "<<>>_v",
            "WF_[A]_v(B)",
            "WF_[x](A)",
            "WF_v",
            "WF_v(A, B)",
            "WF_(v)",
            "WF_(F(x))",
            "[A]_v :: 1",
            "[A]_L(x) :: 1",
        ] {
            assert!(parse(&format!("---- MODULE M ----\nX == {bad}\n====")).is_err(), "{bad}");
        }
    }

    /// Labels, as in EWD840.tla (`\/ P0:: \A i \in Node : ...`): before an expression, never a
    /// definition.
    #[test]
    fn labels_name_expressions() {
        assert_eq!(
            body("\\/ P0:: \\A i \\in S : i > 0\n\\/ P1(a, b):: a + b"),
            "(or (P0[]:: (A (i \\in S) (> i 0))) (P1[\"a\", \"b\"]:: (+ a b)))"
        );
        assert_eq!(body("L:: M :: 1 + 2"), "(L[]:: (M[]:: (+ 1 2)))");
        // A symbol an `INSTANCE` replaces is one read too.
        let with = |op| format!("---- MODULE M ----\nX == a * L :: b + LET q == INSTANCE M WITH {op} <- F IN c\n====");
        assert!(parse(&with("^")).is_ok() && parse(&with("+")).is_err());
        // A label's `::` is in the bullet its name is in, whatever the name.
        for name in ["TRUE", "STRING", "@", "L"] {
            assert_eq!(body(&format!("/\\ a = {name}\n :: b")), format!("(and (= a ({name}[]:: b)))"));
            assert!(parse(&format!("---- MODULE M ----\nX ==\n/\\ a = {name}\n:: b\n====")).is_err(), "{name}");
        }
        for bad in ["L:: X == 1", "X == LET L:: Y == 1 IN Y", "X == L(1):: 1", "THEOREM L:: ASSUME TRUE PROVE TRUE"] {
            assert!(parse(&format!("---- MODULE M ----\n{bad}\n====")).is_err(), "{bad}");
        }
    }

    /// Nested modules, as in RTMemory.tla, and instances of them.
    #[test]
    fn modules_nest_and_instances_are_read() {
        let m = module(
            "LOCAL INSTANCE Naturals\nINSTANCE Seq WITH a <- 1, + <- -, -. <- F, b <- +\n\
             \x20 ---- MODULE Inner ----\n  VARIABLE t\n  a ++ b == a\n  ======\n\
             I(t) == INSTANCE Inner\nLOCAL J == INSTANCE Inner WITH t <- LAMBDA x : x",
        );
        let kinds: Vec<String> = m
            .units
            .iter()
            .map(|u| match u {
                Unit::Instance { local, instance } => format!("{local} {} {}", instance.module, instance.with.len()),
                Unit::Module(inner) => format!("module {} {}", inner.name, inner.units.len()),
                Unit::Def(d) => format!("{} {} {}", d.name, d.local, matches!(d.body, Expr::Instance(_))),
                _ => "other".to_owned(),
            })
            .collect();
        assert_eq!(kinds, ["true Naturals 0", "false Seq 4", "module Inner 2", "I false true", "J true true"]);
        for bad in [
            "---- MODULE Inner ----\nY == 1",
            "----\nMODULE Inner ----\n====",
            "a ++ b == INSTANCE M",
            "f[x \\in S] == INSTANCE M",
            "X == 1 + INSTANCE M",
            "INSTANCE M WITH",
            "INSTANCE M WITH a = 1",
        ] {
            assert!(parse(&format!("---- MODULE M ----\n{bad}\n====")).is_err(), "{bad}");
        }
        assert!(parse("---- MODULE M ----\nX == 1\n").is_err(), "a module ends with `====`");
    }

    /// A prefix symbol put in by `WITH` stands alone before a definition, as SANY reads it.
    #[test]
    fn instance_symbol_stands_alone_before_a_definition() {
        for sym in ["-", "~", "[]", "<>", "/\\", "\\/", "-."] {
            for next in ["Y == 1", "Y(a) == 1", "a ++ b == 1", "f[a \\in S] == 1"] {
                for src in [format!("INSTANCE M WITH x <- {sym}\n{next}"), format!("I == INSTANCE M WITH x <- {sym}\n{next}")] {
                    let m = parse(&format!("---- MODULE M ----\n{src}\n====")).unwrap_or_else(|e| panic!("{src}: {e:?}"));
                    assert_eq!(m.units.len(), 2, "{src}");
                }
            }
        }
        for bad in ["INSTANCE M WITH x <- -\n== 1", "INSTANCE M WITH x <- - -\nY == 1", "INSTANCE M WITH x <- /\\\nY"] {
            assert!(parse(&format!("---- MODULE M ----\n{bad}\n====")).is_err(), "{bad}");
        }
    }

    /// SANY's parser rejects a named theorem right after a nested module, and a label written
    /// `L!M::`.
    #[test]
    fn sany_rejects_these_neighbors() {
        let inner = "---- MODULE Inner ----\nZ == 1\n====\n";
        for kw in ["THEOREM", "LEMMA", "PROPOSITION", "COROLLARY"] {
            for (between, ok) in [("", false), ("\n", false), ("----\n", true), ("Y == 1\n", true)] {
                let src = format!("---- MODULE M ----\n{inner}{between}{kw} T == TRUE\n====");
                assert_eq!(parse(&src).is_ok(), ok, "{src}");
            }
            assert!(parse(&format!("---- MODULE M ----\n{inner}{kw} TRUE\n====")).is_ok(), "{kw}");
        }
        assert!(parse(&format!("---- MODULE M ----\n{inner}ASSUME A == TRUE\n====")).is_ok());
        for bad in ["X == L!M:: 1", "X == L(x)!M:: 1", "X == L!M!N:: 1", "X == L!1:: 1"] {
            let e = parse(&format!("---- MODULE M ----\n{bad}\n====")).unwrap_err();
            assert!(!e.unsupported, "{bad}: {e:?}");
        }
    }

    /// A proof step defines operator symbols as a module does (#42).
    #[test]
    fn steps_define_operator_symbols() {
        let ts = theorems("THEOREM TRUE\n<1> a ++ b == a\n<1> -. a == a\n<1> DEFINE a \\oplus b == a  c ^+ == c\n<1> INSTANCE M\n<1> QED");
        let names: Vec<String> = steps(ts[0].proof.as_ref())
            .iter()
            .map(|s| match &s.body {
                StepBody::Define(defs) => defs.iter().map(|d| d.name.as_str()).collect::<Vec<_>>().join(" "),
                StepBody::Instance(i) => i.module.clone(),
                _ => String::new(),
            })
            .collect();
        assert_eq!(names, ["++", "-.", "(+) ^+", "M", ""]);
    }

    fn theorems(src: &str) -> Vec<Theorem> {
        let mut m = parse(&format!("---- MODULE M ----\n{src}\n====")).unwrap();
        std::mem::take(&mut m.units).into_iter().filter_map(|u| if let Unit::Theorem(t) = u { Some(t) } else { None }).collect()
    }

    fn steps(proof: Option<&Proof>) -> Vec<&Step> {
        match proof {
            Some(Proof::Steps(s)) => s.iter().collect(),
            _ => Vec::new(),
        }
    }

    #[test]
    fn proofs_are_read() {
        let src = "THEOREM T == ASSUME NEW x \\in S, VARIABLE v, ASSUME P PROVE P PROVE x = x\n\
                   <1>1. x = x\n  OBVIOUS\n\
                   <1>2. SUFFICES ASSUME NEW y PROVE y = y\n  BY <1>1 DEF Inv\n\
                   <1> DEFINE A == 1\n           B(k) == k\n\
                   <1>3. PICK z \\in S : z = x\n\
                   \x20 <2>1. TAKE a, b \\in S\n  <2> QED\n\
                   <1> QED BY <1>2, <1>3\n\
                   LEMMA TRUE OMITTED";
        let ts = theorems(src);
        assert_eq!(ts.len(), 2);
        assert_eq!(ts[0].name.as_deref(), Some("T"));
        let Stmt::AssumeProve(ap) = &ts[0].stmt else { panic!("not ASSUME ... PROVE") };
        assert!(matches!(
            ap.assume[..],
            [
                Assumption::New(NewDecl { level: "CONSTANT", set: Some(_), .. }),
                Assumption::New(NewDecl { level: "VARIABLE", .. }),
                Assumption::Nested(_)
            ]
        ));
        let top = steps(ts[0].proof.as_ref());
        assert_eq!(top.iter().map(|s| s.name.as_str()).collect::<Vec<_>>(), ["<1>1.", "<1>2.", "<1>", "<1>3.", "<1>"]);
        assert!(matches!(top[0].proof, Some(Proof::Obvious)));
        assert!(matches!(&top[1].proof, Some(Proof::By(u)) if u.facts.len() == 1 && u.defs.len() == 1));
        assert!(matches!(&top[2].body, StepBody::Define(d) if d.len() == 2));
        assert_eq!(steps(top[3].proof.as_ref()).len(), 2);
        assert!(matches!(top[4].body, StepBody::Qed));
        assert!(matches!(ts[1].proof, Some(Proof::Omitted)));
    }

    /// The step numbering SANY's parser checks: each mistake is an error, at the token that makes it.
    #[test]
    fn step_numbers_follow_sanys_rules() {
        let err = |src: &str| parse(&format!("---- MODULE M ----\nTHEOREM TRUE\n{src}\n====")).unwrap_err();
        let cases = [
            ("<1>1. TRUE\nQED", (4, 1), "expected a step"),
            ("<1>1. TRUE", (4, 1), "expected a step"),
            ("<2>1. TRUE\n<1>2. QED", (4, 1), "wrong level"),
            ("<2>1. TRUE\n  PROOF <1>1. QED\n<2>2. QED", (4, 9), "wrong level"),
            ("<1>1. TRUE\n<1>2. QED BY <+>1", (4, 14), "`<+>`"),
            ("<1>1. USE TRUE\n  OBVIOUS\n<1>2. QED", (4, 3), "takes no proof"),
            ("<1>1. HAVE TRUE\n  BY TRUE\n<1>2. QED", (4, 3), "takes no proof"),
            ("<99999999999>1. QED", (3, 1), "too large"),
            ("BY <1>1", (3, 4), "outside a proof"),
        ];
        for (src, at, says) in cases {
            let e = err(src);
            assert_eq!(((e.line, e.col), e.unsupported), (at, false), "{src}: {e:?}");
            assert!(e.msg.contains(says), "{src}: {e:?}");
        }
        // The first step of a proof sets its level, which must be above the outer proof's; `<*>`
        // starts a proof only outside one; `<+>` only starts one.
        assert!(parse("---- MODULE M ----\nTHEOREM TRUE\n<3>1. TRUE\n  <5>1. QED\n<3>2. QED\n====").is_ok());
        assert!(parse("---- MODULE M ----\nTHEOREM TRUE\n<+>1. TRUE\n  <+>1. QED\n<*>2. QED BY <*>1\n====").is_ok());
        assert!(parse("---- MODULE M ----\nTHEOREM TRUE\n<1>1. TRUE\n  <*>1. QED\n<1>2. QED\n====").is_err());
    }

    /// Runs `f` on a thread with the 2 MiB stack Rust gives a spawned thread, the test threads
    /// among them, whatever `RUST_MIN_STACK` says.
    fn on_2_mib<T: Send>(f: impl FnOnce() -> T + Send) -> T {
        std::thread::scope(|s| std::thread::Builder::new().stack_size(2 << 20).spawn_scoped(s, f).unwrap().join().unwrap())
    }

    /// Each way one expression holds another, as `open`, the inner expression, then `close`.
    const NESTINGS: &[(&str, &str)] = &[
        ("(", ")"),
        ("F(", ")"),
        ("+(1, ", ")"),
        ("f[", "]"),
        ("{", "}"),
        ("<<", ">>"),
        ("[a |-> ", "]"),
        ("[a : ", "]"),
        ("[y \\in S |-> ", "]"),
        ("[y \\in ", " |-> 1]"),
        ("[S -> ", "]"),
        ("[", " -> S]"),
        ("[", " EXCEPT ![1] = 1]"),
        ("[f EXCEPT ![1] = ", "]"),
        ("[f EXCEPT ![", "] = 1]"),
        ("[", "]_v"),
        ("[A]_", ""),
        ("<<", ">>_v"),
        ("<<A>>_", ""),
        ("{y \\in S : ", "}"),
        ("{y \\in ", " : TRUE}"),
        ("{", " : y \\in S}"),
        ("{y : y \\in ", "}"),
        ("~", ""),
        ("- ", ""),
        ("[]", ""),
        ("<>", ""),
        ("SUBSET ", ""),
        ("UNION ", ""),
        ("DOMAIN ", ""),
        ("ENABLED ", ""),
        ("UNCHANGED ", ""),
        ("/\\ ", ""),
        ("\\/ ", ""),
        ("\\A y : ", ""),
        ("\\E y \\in S : ", ""),
        ("\\A y \\in ", " : TRUE"),
        ("CHOOSE y : ", ""),
        ("CHOOSE y \\in ", " : TRUE"),
        ("F(LAMBDA y : ", ")"),
        ("M!F(", ")"),
        ("M!(", ")"),
        ("\\AA y : ", ""),
        ("IF ", " THEN 1 ELSE 1"),
        ("IF c THEN ", " ELSE 1"),
        ("IF c THEN 1 ELSE ", ""),
        ("CASE ", " -> 1"),
        ("CASE c -> ", ""),
        ("CASE OTHER -> ", ""),
        ("LET a == ", " IN 1"),
        ("LET a == 1 IN ", ""),
        ("WF_v(", ")"),
        ("SF_<<", ">>(A)"),
        ("L :: ", ""),
        ("P(y) :: ", ""),
        ("1 + (", ")"),
        ("y \\in (", ")"),
    ];

    /// `n` of a nesting around `x`, as a module, then what comes before the first `open`.
    fn nested(open: &str, close: &str, n: usize) -> (String, usize) {
        let before = "---- MODULE M ----\nX == ";
        (format!("{before}{}x{}\n====", open.repeat(n), close.repeat(n)), before.len())
    }

    /// Nesting past [`MAX_DEPTH`] is an error at the token that passes it, whatever nests, and
    /// nesting short of it parses, on a 2 MiB stack and in a debug build (#36). Past the limit
    /// by 1,000 is enough: the parser stops there however long the input is.
    #[test]
    fn every_kind_of_nesting_stops_at_the_limit() {
        for &(open, close) in NESTINGS {
            for (n, ok) in [(MAX_DEPTH / 4, true), (MAX_DEPTH + 1_000, false)] {
                let (src, _) = nested(open, close, n);
                let r = on_2_mib(|| parse(&src).map(|m| m.name.len()));
                match r {
                    Ok(_) => assert!(ok, "{open}…{close} {n} deep parsed"),
                    Err(e) if ok && e.unsupported => {}
                    Err(e) => {
                        assert!(!ok, "{open}…{close} {n} deep: {e:?}");
                        assert!(e.msg.contains(&format!("more than {MAX_DEPTH} levels")), "{open}…{close}: {e:?}");
                        assert_eq!((e.line, e.unsupported), (2, false), "{open}…{close}: {e:?}");
                    }
                }
            }
        }
    }

    /// The error names the token where the level past the limit starts: the module is one level,
    /// the definition's body another, and each parenthesis one more.
    #[test]
    fn the_depth_error_is_at_the_token_that_passes_it() {
        let (src, before) = nested("(", ")", 100_000);
        let e = on_2_mib(|| parse(&src).unwrap_err());
        let col = before - "---- MODULE M ----\n".len() + MAX_DEPTH;
        assert_eq!((e.line, e.col), (2, col), "{e:?}");
        assert_eq!(&src[before + MAX_DEPTH - 1..][..2], "((", "the column names a parenthesis");
        // SANY parses 3,000 parentheses; so does tlala, the most a definition holds.
        for n in [3_000, MAX_DEPTH - 2] {
            let (src, _) = nested("(", ")", n);
            assert!(on_2_mib(|| parse(&src).is_ok()), "{n} parentheses");
        }
        let (src, _) = nested("(", ")", MAX_DEPTH - 1);
        assert!(on_2_mib(|| parse(&src).is_err()));
    }

    /// Modules, `ASSUME`s and proofs nest too.
    #[test]
    fn modules_assumptions_and_proofs_stop_at_the_limit() {
        let modules = |n: usize| format!("{}X == 1\n{}", "---- MODULE M ----\n".repeat(n), "====\n".repeat(n));
        let assume = |n: usize| format!("---- MODULE M ----\nTHEOREM {}x{}\n====", "ASSUME ".repeat(n), " PROVE x".repeat(n));
        let step =
            |n: usize| format!("---- MODULE M ----\nTHEOREM TRUE\n<1>1. TRUE\n<1>2. QED BY {}x{}\n====", "<1>1(".repeat(n), ")".repeat(n));
        for make in [modules as fn(usize) -> String, assume, step] {
            let (short, deep) = (make(MAX_DEPTH / 4), make(100_000));
            assert!(on_2_mib(|| parse(&short).is_ok()), "{}", make(1));
            let e = on_2_mib(|| parse(&deep).unwrap_err());
            assert!(e.msg.contains(&format!("more than {MAX_DEPTH} levels")), "{}: {e:?}", make(1));
        }
        let proofs = |n: usize| {
            let steps = (1..=n).map(|l| format!("<{l}>1. TRUE\n")).collect::<Vec<_>>().concat();
            let qeds = (1..=n).rev().map(|l| format!("<{l}>2. QED\n")).collect::<Vec<_>>().concat();
            format!("---- MODULE M ----\nTHEOREM TRUE\n{steps}{qeds}====")
        };
        let (short, deep) = (proofs(MAX_PROOF_DEPTH - 1), proofs(100_000));
        assert!(on_2_mib(|| parse(&short).is_ok()));
        assert!(on_2_mib(|| parse(&deep).unwrap_err().msg.contains("proofs nest more than")));
    }

    /// A chain written flat is as deep a tree as it is long; it parses and drops on a 2 MiB stack.
    /// `tests/cli.rs` parses a million terms; 100,000 overflowed this stack before #36.
    #[test]
    fn long_chains_parse_and_drop() {
        for (first, more) in [
            ("1", " + 1"),
            ("a", " /\\ a"),
            ("S", " \\cup S"),
            ("S", " \\X S"),
            ("1", " - 1"),
            ("f", "[1]"),
            ("r", ".a"),
            ("x", "'"),
            ("x", "^+"),
        ] {
            let src = format!("---- MODULE M ----\nX == {first}{}\n====", more.repeat(100_000));
            assert!(on_2_mib(|| parse(&src).is_ok()), "{first}{more}…");
        }
    }

    /// Nested sets and functions are read once, in time that grows with their length: 40 levels, cut
    /// short or not, would take days if each level were read twice (#44).
    #[test]
    fn nested_bounds_are_read_once() {
        for open in ["{y \\in ", "[y \\in ", "{<<y, z>> \\in ", "[<<y, z>> \\in "] {
            let close = if open.starts_with('{') { " : TRUE}" } else { " |-> 1]" };
            assert!(parse(&nested(open, close, 40).0).is_ok(), "{open}");
            assert!(parse(&nested(open, "", 40).0).is_err(), "{open}");
        }
    }

    /// Every prefix of a real spec is an error or a module, never a panic.
    #[test]
    fn truncated_specs_never_panic() {
        let proofs = include_str!("../sany/corpus/proofs/ProofForms.tla");
        let operators = include_str!("../sany/corpus/operators/OperatorForms.tla");
        let bangs = include_str!("../sany/corpus/operators/SelectorForms.tla");
        let trees = include_str!("../sany/trees.tsv")
            .lines()
            .filter_map(|l| l.split_once('\t').filter(|(_, tree)| *tree != "reject"))
            .map(|(src, _)| format!("X == {}\n", src.replace('¶', "\n")))
            .collect::<Vec<_>>()
            .concat();
        let trees = format!("---- MODULE M ----\n{trees}====");
        for src in crate::SPECS.iter().chain([&proofs, &operators, &bangs, &trees.as_str()]) {
            let chars: Vec<char> = src.chars().collect();
            for end in (0..chars.len()).step_by(if [&proofs, &operators, &bangs].contains(&src) { 7 } else { 61 }) {
                let cut: String = chars[..end].iter().collect();
                let _ = parse(&cut);
            }
        }
    }
}
