//! Tokens to a [`Tree`]. Expressions are parsed by precedence, with SANY's ranges and its rule
//! that operators whose ranges overlap need parentheses (see [`order`]); a junction list ends where
//! a token sits at or left of its bullets' column.

use crate::ast::{
    AssumeId, AssumeProve, Assumption, Bound, BoundId, Decl, Def, DefId, Expr, ExprId, Fact, Id, Instance, InstanceId, LetPart, List,
    Module, ModuleId, Name, NewDecl, Proof, Step, StepBody, Stmt, Theorem, Tree, Unit, Update, UpdateId, Use,
};
use crate::lexer::{Source, Span, Tok, Token, Tokens, place, step_is_ref, step_level};
use std::num::NonZeroU32;
use std::sync::{OnceLock, mpsc};

/// Why a module didn't parse, and where.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct ParseError {
    pub(crate) line: usize,
    pub(crate) col: usize,
    pub(crate) msg: String,
    /// Valid TLA+ that tlala can't use, rather than a mistake in the spec: two modules of one name in a file.
    pub(crate) unsupported: bool,
}

/// A [`ParseError`] at a byte of the text.
struct Fail {
    at: u32,
    msg: String,
}

/// In a box, so that what every step of the parser returns fits in two registers.
type Result<T> = std::result::Result<T, Box<Fail>>;

/// Parses the first module in `src`, a file's bytes; it must be named `file`, its name without `.tla`.
///
/// The whole module is read before the answer: a syntax error anywhere in it comes before a wrong name,
/// as in SANY.
///
/// It runs on the parser's thread: its stack holds [`MAX_DEPTH`] levels,
/// whatever the caller's stack is. One thread serves every parse: a new thread for each made a
/// parse of a target spec take twice as long (#36).
pub(crate) fn parse(src: impl Into<Vec<u8>>, file: Option<&str>) -> std::result::Result<Tree, ParseError> {
    static JOBS: OnceLock<mpsc::Sender<Job>> = OnceLock::new();
    let jobs = JOBS.get_or_init(|| {
        let (jobs, todo) = mpsc::channel::<Job>();
        let parser = std::thread::Builder::new().name("parse".to_owned()).stack_size(STACK);
        parser
            .spawn(move || {
                for (src, file, answer) in todo {
                    // A caller that is gone wants no answer, and the next one still gets its own.
                    let _ = answer.send(std::panic::catch_unwind(move || parse_here(src, file.as_deref())));
                }
            })
            .unwrap_or_else(|e| panic!("start a thread with a {STACK}-byte stack to parse on: {e}"));
        jobs
    });
    let (answer, answered) = mpsc::channel();
    jobs.send((Source::new(src), file.map(str::to_owned), answer)).expect("the parser's thread runs as long as the program");
    match answered.recv().expect("the parser's thread answers every parse") {
        Ok(parsed) => parsed,
        Err(panic) => std::panic::resume_unwind(panic),
    }
}

/// A text to parse, the name its file gives it, and where its module, its error or the parser's panic goes.
type Job = (Source, Option<String>, mpsc::Sender<std::thread::Result<std::result::Result<Tree, ParseError>>>);

fn parse_here(src: Source, file: Option<&str>) -> std::result::Result<Tree, ParseError> {
    match parse_text(&src, file) {
        Ok(tree) => Ok(tree.with_text(src.text)),
        Err(e) => {
            let (line, col) = place(&src.text, e.at);
            Err(ParseError { line, col, msg: e.msg, unsupported: false })
        }
    }
}

/// The tree of `source`, but for its text.
fn parse_text(source: &Source, file: Option<&str>) -> Result<Tree> {
    let src = source.text.as_str();
    let mut p = Parser {
        src,
        toks: Tokens::new(source),
        fence: NO_FENCE,
        levels: Vec::new(),
        defbreaks: None,
        depth: 0,
        last_op: VOID,
        bare: false,
        opened: 0,
        in_domain: false,
        angle_actions: 0,
        tree: Tree::new(src.len()),
        pending: Vec::new(),
        source,
    };
    let mut parsed = p.module();
    if let Err(e) = &mut parsed {
        unknown_operator(source, e);
    }
    // The tokens stop at text that is no token, so a syntax error is before it or there. A module that
    // parsed is read to its end.
    if let Some(bad) = p.toks.bad()
        && !parsed.as_ref().is_err_and(|e| e.at < bad.at)
    {
        return Err(Box::new(Fail { at: bad.at, msg: bad.msg }));
    }
    let name = p.tree[parsed?].name;
    if let Some(file) = file
        && file != name.of(src)
    {
        let (at, name) = (name.from, name.of(src));
        let case = if file.eq_ignore_ascii_case(name) { " (upper and lower case differ)" } else { "" };
        let msg =
            format!("module `{name}` is in a file named `{file}.tla`{case}: rename the file to `{name}.tla`, or the module to `{file}`");
        return Err(Box::new(Fail { at, msg }));
    }
    Ok(p.tree)
}

/// Adds to `e` what the lexer made of `\mod`, if that is what was read last before it but for a name on the
/// same line: SANY reads `x \mod y` as `x \ mod` and then `y`, which starts a definition (#50). Or of `!=`, if that is at `e`,
/// as in `1 != 2`, or a little before it: `x != y /\ x' = 1` is read as the part `=` of `x`, and a definition of `/\` up to the
/// `'` (#287), and `x != Len(y)` as that and one of `Len(y)`, up to the next line (#300).
#[cold]
fn unknown_operator(source: &Source, e: &mut Fail) {
    let src = source.text.as_str();
    let mut toks = Tokens::new(source);
    // An `=` that is meant, as in `M!=(a, b)` and `F(M!=, 1)`, has one of these after it.
    let is_unequal = |bang: &Token, eq: &Token, next: &Token| {
        let is_one = bang.tok == Tok::Bang && eq.tok == Tok::Eq && bang.span.to == eq.span.from;
        let is_meant = matches!(next.tok, Tok::LParen | Tok::RParen | Tok::Comma | Tok::Bang);
        is_one && !is_meant && !src[eq.span.to as usize..next.span.from as usize].contains('\n')
    };
    // The token at `e` and the three before it, the last first.
    let mut last = [*toks.get(0); 4];
    // How many tokens there are from what follows the last `!=` on, but for names and arguments, as far as no definition
    // starts there.
    let mut since = None;
    while last[0].at() < e.at && last[0].tok != Tok::Eof {
        toks.skip(1);
        last = [*toks.get(0), last[0], last[1], last[2]];
        let [next, eq, bang, _] = &last;
        since = match next.tok {
            _ if is_unequal(bang, eq, next) => Some(0),
            Tok::DefEq => None,
            Tok::Ident | Tok::LParen | Tok::RParen | Tok::Comma => since,
            _ => since.map(|n| n + 1),
        };
    }
    if is_unequal(toks.get(0), toks.get(1), toks.get(2)) || since.is_some_and(|n| n <= 3) {
        e.msg = format!("{} (there is no operator `!=`: write `#` or `/=`)", e.msg);
        return;
    }
    let [here, one, two, three] = last;
    let glued = |slash: Token, name: Token| slash.tok == Tok::Setminus && name.tok == Tok::Ident && slash.span.to == name.span.from;
    let name = if glued(one, here) {
        here
    } else if glued(two, one) {
        one
    } else if glued(three, two) && one.tok == Tok::Ident && !src[two.span.to as usize..one.span.from as usize].contains('\n') {
        two
    } else {
        return;
    };
    let name = name.span.of(src);
    e.msg = format!("{} (there is no operator `\\{name}`: it is read as `\\ {name}`)", e.msg);
}

/// How deep the parser goes: modules, `ASSUME`s, proofs and expressions, each a level, and in an
/// expression each part that is an expression of its own (a parenthesis' inside, an operand, an
/// argument, a quantifier's body). A definition holds 3,998 nested parentheses, as the module and
/// the definition's body take a level each; SANY's limit is its JVM's stack, which gave out at
/// 1,300 with the default and held 5,000 with `-Xss8m` (README). Deeper is a syntax error at the
/// token that starts the level past this one (#36).
const MAX_DEPTH: usize = 4_000;

/// The parser's stack: [`MAX_DEPTH`] levels at 8 KiB each, and 1 MiB more. It is reserved, and
/// takes memory only as deep as a parse goes; what one did take, it keeps. A level took 2.5 KiB at
/// most in the debug build and 0.4 KiB in the release build (measured 2026-12-24 on an Apple M3 Max: the
/// least with which the tests of the limit passed). The test that every kind of nesting stops at the
/// limit goes that deep on this stack, so it fails if a level grows past 8 KiB.
const STACK: usize = (MAX_DEPTH * 8 + 1024) << 10;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Assoc {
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
pub(crate) struct Prec {
    op: Tok,
    pub(crate) lo: u8,
    pub(crate) hi: u8,
    assoc: Assoc,
}

const fn prec(op: Tok, lo: u8, hi: u8, assoc: Assoc) -> Prec {
    Prec { op, lo, hi, assoc }
}

/// What a whole expression's operand starts after: no operator, so every operator goes on.
const VOID: Prec = prec(Tok::Eof, 0, 0, Assoc::None);

/// The prefix minus, `-` in an expression and `-.` where it is defined.
const NEG: Prec = prec(Tok::NegDot, 120, 120, Assoc::None);

/// What follows `[A]_`, `<<A>>_`, `WF_` or `SF_` (see [`Parser::subscript`]). Not from SANY's table.
const SUBSCRIPT: Prec = prec(Tok::Underscore, 180, 180, Assoc::None);

/// Function application, `f[x]`: SANY's `[`.
const APPLY: Prec = prec(Tok::LBracket, 160, 160, Assoc::Left);

/// An infix operator. `\X` is SANY's only `nfix` operator: it binds as an infix one, and a chain of
/// it is one node.
pub(crate) fn infix(tok: Tok) -> Option<Prec> {
    let (lo, hi, assoc) = match tok {
        Tok::Implies => (10, 10, Assoc::None),
        Tok::Iff | Tok::LeadsTo | Tok::PlusArrow => (20, 20, Assoc::None),
        Tok::And | Tok::Or => (30, 30, Assoc::Left),
        Tok::Eq
        | Tok::Ne
        | Tok::Lt
        | Tok::Gt
        | Tok::Le
        | Tok::Ge
        | Tok::In
        | Tok::NotIn
        | Tok::SubsetEq
        | Tok::ProperSubset
        | Tok::SupsetEq
        | Tok::ProperSupset
        | Tok::Prec
        | Tok::PrecEq
        | Tok::Succ
        | Tok::SuccEq
        | Tok::SqSubsetEq
        | Tok::SqSubset
        | Tok::SqSupset
        | Tok::SqSupsetEq
        | Tok::Sim
        | Tok::SimEq
        | Tok::MuchLt
        | Tok::MuchGt
        | Tok::Asymp
        | Tok::Approx
        | Tok::Cong
        | Tok::DotEq
        | Tok::PropTo
        | Tok::BarDash
        | Tok::BarEq
        | Tok::DashBar
        | Tok::EqBar
        | Tok::ColonEq
        | Tok::ColonColonEq => (50, 50, Assoc::None),
        Tok::Cdot => (50, 140, Assoc::Left),
        Tok::AtAt => (60, 60, Assoc::Left),
        Tok::ColonGt | Tok::LtColon => (70, 70, Assoc::None),
        Tok::Cup | Tok::Cap => (80, 80, Assoc::Left),
        Tok::Setminus => (80, 80, Assoc::None),
        Tok::DotDot | Tok::Ellipsis => (90, 90, Assoc::None),
        Tok::Dollar | Tok::DollarDollar | Tok::QuestionQuestion | Tok::HashHash | Tok::UPlus | Tok::SqCap | Tok::SqCup => {
            (90, 130, Assoc::Left)
        }
        Tok::BangBang => (90, 130, Assoc::None),
        Tok::Wr => (90, 140, Assoc::None),
        Tok::Bar | Tok::BarBar | Tok::PercentPercent => (100, 110, Assoc::Left),
        Tok::Percent => (100, 110, Assoc::None),
        Tok::Plus | Tok::PlusPlus | Tok::OPlus => (100, 100, Assoc::Left),
        Tok::Times => (100, 130, Assoc::Left),
        Tok::Minus | Tok::MinusMinus | Tok::OMinus => (110, 110, Assoc::Left),
        Tok::Star
        | Tok::StarStar
        | Tok::Amp
        | Tok::AmpAmp
        | Tok::ODot
        | Tok::OTimes
        | Tok::Circ
        | Tok::BigStar
        | Tok::BigCirc
        | Tok::Bullet => (130, 130, Assoc::Left),
        Tok::Slash | Tok::SlashSlash | Tok::OSlash | Tok::Div => (130, 130, Assoc::None),
        Tok::Hat | Tok::HatHat => (140, 140, Assoc::None),
        _ => return None,
    };
    Some(prec(tok, lo, hi, assoc))
}

/// A prefix operator applied in an expression; `-` is [`NEG`].
pub(crate) fn prefix_prec(op: Tok) -> Prec {
    match op {
        Tok::Not => prec(op, 40, 40, Assoc::Left),
        Tok::Always | Tok::Eventually | Tok::Enabled | Tok::Unchanged => prec(op, 40, 150, Assoc::None),
        Tok::Subset | Tok::Union | Tok::Domain => prec(op, 100, 130, Assoc::None),
        Tok::Minus => NEG,
        _ => unreachable!("`{}` is not a prefix operator", op.text()),
    }
}

/// A postfix operator: `'`, `^+`, `^*`, `^#`.
pub(crate) fn postfix(tok: Tok) -> bool {
    matches!(tok, Tok::Prime | Tok::HatPlus | Tok::HatStar | Tok::HatHash)
}

/// Every postfix operator is at 150. Function application (`f[x]`, SANY's 160) and a record's
/// field (`r.a`, 170) bind tighter than any operator, so they always go first.
pub(crate) fn postfix_prec(op: Tok) -> Prec {
    prec(op, 150, 150, Assoc::None)
}

/// Where an operator binds, by its symbol alone. `-` is the infix one, as SANY reads it even where it
/// then turns out to be a prefix.
fn symbol_prec(op: Tok) -> Prec {
    match infix(op) {
        Some(p) => p,
        None if postfix(op) => postfix_prec(op),
        None if op == Tok::NegDot => NEG,
        None => prefix_prec(op),
    }
}

/// What happens when the operator `right` follows an operand of the operator `left`.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Order {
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
pub(crate) fn order(left: Prec, right: Prec) -> Order {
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
fn definable_prefix(tok: Tok) -> bool {
    tok == Tok::NegDot || (tok != Tok::Minus && prefix_operator(tok))
}

/// An operator's symbol where it stands alone, as an argument (`F(+, 0)`) or in an instance's
/// `WITH`: infix (but `\X`, see [`Parser::symbol_ends`]), prefix (`-` too) or postfix.
fn op_symbol(tok: Tok) -> bool {
    tok != Tok::Times && (infix(tok).is_some() || postfix(tok) || prefix_operator(tok) || tok == Tok::NegDot)
}

/// The error for `{<<1, 2>> \in S}` and its like.
const TUPLE_BINDS: &str = "SANY takes `<<…>> \\in` after `{` or `[` for names and their set: add parentheses, `(<<1, 2>> \\in S)`";

/// A bullet of the junction list being read.
#[derive(Clone, Copy)]
struct Fence {
    /// Its column with tab stops: the item ends at a token at or left of it.
    stop: u32,
    /// The byte it is at.
    at: u32,
}

/// Outside every list: no token is at column 0.
const NO_FENCE: Fence = Fence { stop: 0, at: 0 };

struct Parser<'a> {
    src: &'a str,
    source: &'a Source,
    /// The tokens from the next one on.
    toks: Tokens<'a>,
    /// The bullet of the innermost junction list being read. Brackets inside an item don't lift its
    /// fence: SANY rejects a token of an item that isn't right of its bullet, a closing bracket
    /// included (`checkIndentation`).
    fence: Fence,
    /// The levels of the proofs being read, innermost last: a proof's step number `<n>`, or `-1`
    /// before its first step (SANY's `proofLevelStack`).
    levels: Vec<i64>,
    /// The byte each definition starts at, sorted; worked out the first time it is asked for.
    defbreaks: Option<Vec<u32>>,
    /// How many levels deep the parser is (see [`MAX_DEPTH`]).
    depth: usize,
    /// The operator symbol read last, wherever it stood but on the left of a definition's `==`, or
    /// [`APPLY`]: SANY's `lastOp`, which its rule for labels goes by (see [`Parser::labeled`]).
    last_op: Prec,
    /// Whether the expression read last is an infix (not `\X`) or postfix operator's with no
    /// parentheses around it. The tree doesn't say, and only [`Parser::labeled`] asks.
    bare: bool,
    /// Where the expression after the last `{` or `[` starts: a tuple there, and then `\in`, is only read as
    /// names (see [`Parser::angle`]).
    opened: u32,
    /// Whether the sets in the brackets of a function's definition (`f[i \in S] == e`) are being read: a `LET` there
    /// defines nothing (see [`Parser::let_in`]).
    in_domain: bool,
    /// How many `<<A>>_v` were read.
    angle_actions: u32,
    tree: Tree,
    /// The items of the lists being read, by their numbers; a list goes to the tree when it ends.
    pending: Vec<NonZeroU32>,
}

/// Proofs nest at most this deep, as in SANY.
const MAX_PROOF_DEPTH: usize = 100;

/// Where each definition starts: the token before which SANY's lexer puts its `DEFBREAK`, worked
/// back from each `==` as SANY's `belchDEF` does. A proof step that starts there is a definition.
///
/// It reads the text again, and keeps of it only the last three tokens and the brackets that are open.
fn defbreaks(source: &Source) -> Vec<u32> {
    let mut toks = Tokens::new(source);
    let start = *toks.get(0);
    // The three tokens before `t`, the last first.
    let (mut a, mut b, mut c) = (start, start, start);
    // For each `(` and `[` that is open, where a definition starts whose parameters it opens: at the name
    // before it, if there is one.
    let mut open = Vec::new();
    // The same for the last `)` or `]`; the start of the module if nothing opened it.
    let mut closed = start.at();
    let mut out = Vec::new();
    loop {
        let t = *toks.get(0);
        match t.tok {
            Tok::Eof => break,
            Tok::LParen | Tok::LBracket => open.push(if a.tok == Tok::Ident { a.at() } else { t.at() }),
            Tok::RParen | Tok::RBracket => closed = open.pop().unwrap_or(start.at()),
            Tok::DefEq => out.push(match a.tok {
                Tok::RParen | Tok::RBracket => closed,
                // `x ++ y ==` or `-. x ==`, but not `WITH - <- x` and the like.
                Tok::Ident if operator(b.tok) && !postfix(b.tok) && (infix(b.tok).is_none() || c.tok == Tok::Ident) => {
                    if c.tok == Tok::LeftArrow {
                        a.at()
                    } else if infix(b.tok).is_some() {
                        c.at()
                    } else {
                        b.at()
                    }
                }
                tok if operator(tok) => b.at(),
                _ => a.at(),
            }),
            _ => {}
        }
        (a, b, c) = (t, a, b);
        toks.skip(1);
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// An operator symbol, as opposed to punctuation: any that binds, and `\A` and its like.
fn operator(tok: Tok) -> bool {
    infix(tok).is_some()
        || postfix(tok)
        || prefix_operator(tok)
        || matches!(tok, Tok::NegDot | Tok::Forall | Tok::Exists | Tok::ForallTemporal | Tok::ExistsTemporal)
}

/// An operator that can be applied as a prefix: `-x`, `~p`, `[]p`, `SUBSET S`.
fn prefix_operator(tok: Tok) -> bool {
    matches!(
        tok,
        Tok::Minus | Tok::Not | Tok::Always | Tok::Eventually | Tok::Subset | Tok::Union | Tok::Domain | Tok::Enabled | Tok::Unchanged
    )
}

/// A reserved word that is a name to SANY's parser.
fn name_kw(tok: Tok) -> bool {
    matches!(tok, Tok::True | Tok::False | Tok::Boolean | Tok::String)
}

/// A reserved word that starts a form of expression.
fn form_kw(tok: Tok) -> bool {
    matches!(tok, Tok::Choose | Tok::Lambda | Tok::If | Tok::Case | Tok::Let | Tok::WeakFair | Tok::StrongFair)
}

fn assume_kw(tok: Tok) -> bool {
    matches!(tok, Tok::Assume | Tok::BoxAssume)
}

impl<'a> Parser<'a> {
    fn raw(&self) -> &Token {
        self.toks.get(0)
    }

    /// The byte the next token is at.
    fn at(&self) -> u32 {
        self.raw().at()
    }

    /// The next token, or `Eof` when it sits at or left of the innermost junction list's bullets.
    fn peek(&self) -> Tok {
        self.peek_at(0)
    }

    /// The token `k` after the next, or `Eof` where [`Parser::peek`] would say so.
    fn peek_at(&self, k: usize) -> Tok {
        let t = self.toks.get(k);
        if self.fenced(t) { Tok::Eof } else { t.tok }
    }

    /// [`Parser::peek_at`] for a `k` that grows with the text, as in a list of names.
    fn look(&mut self, k: usize) -> Tok {
        self.toks.reach(k);
        self.peek_at(k)
    }

    /// Whether `t` can't belong to the junction item being read, for its column.
    fn fenced(&self, t: &Token) -> bool {
        t.stop <= self.fence.stop
    }

    /// The next token for an error message; one that its column keeps out of a junction item says so.
    fn found(&self) -> String {
        let t = self.raw();
        let shown = t.tok.shown(t.span.of(self.src));
        if !self.fenced(t) || matches!(t.tok, Tok::Begin | Tok::Dashes | Tok::End | Tok::Eof) {
            return shown;
        }
        let (line, col) = place(self.src, self.fence.at);
        format!("{shown}, which isn't right of the bullet at {line}:{col}: finish that bullet's item before it, or indent it more")
    }

    fn is(&self, tok: Tok) -> bool {
        self.peek() == tok
    }

    fn eat(&mut self, tok: Tok) -> bool {
        let yes = self.is(tok);
        if yes {
            self.toks.skip(1);
        }
        yes
    }

    #[cold]
    fn fail<T>(&self, msg: impl Into<String>) -> Result<T> {
        Self::fail_at(self.at(), msg)
    }

    #[cold]
    fn fail_at<T>(at: u32, msg: impl Into<String>) -> Result<T> {
        Err(Box::new(Fail { at, msg: msg.into() }))
    }

    fn expect(&mut self, tok: Tok) -> Result<()> {
        if self.eat(tok) { Ok(()) } else { self.fail(format!("expected {}, found {}", tok.shown(""), self.found())) }
    }

    fn ident(&mut self) -> Result<Span> {
        if !self.is(Tok::Ident) {
            return self.fail(format!("expected a name, found {}", self.found()));
        }
        let name = self.raw().span;
        self.toks.skip(1);
        Ok(name)
    }

    /// The text of a [`Name`], while the tree has none yet.
    fn name(&self, name: Name) -> &str {
        match name {
            Name::Word(span) => span.of(self.src),
            Name::Op(op) => op.text(),
        }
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

    /// Items with a `,` between, as a list of the tree.
    fn listed<T: Id>(&mut self, mut item: impl FnMut(&mut Self) -> Result<T>) -> Result<List<T>> {
        let mark = self.pending.len();
        loop {
            let item = item(self)?;
            self.pending.push(item.number());
            if !self.eat(Tok::Comma) {
                return Ok(self.close(mark));
            }
        }
    }

    /// Ends the list whose items are pending from the `mark`th on.
    fn close<T: Id>(&mut self, mark: usize) -> List<T> {
        self.tree.add_list(self.pending.drain(mark..))
    }

    // Module and units.

    /// A module, through the `====` that ends it; modules nested in it are among its units.
    fn module(&mut self) -> Result<ModuleId> {
        self.deeper(Self::module_here)
    }

    fn module_here(&mut self) -> Result<ModuleId> {
        self.expect(Tok::Begin)?;
        let name = self.ident()?;
        self.expect(Tok::Dashes)?;
        let mut extends = Vec::new();
        if self.eat(Tok::Extends) {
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
                    let end = self.at();
                    self.toks.skip(1);
                    return Ok(self.tree.add(Module { name, extends, units, end }));
                }
                Tok::Eof => {
                    let name = name.of(self.src);
                    return self.fail(format!("module `{name}` has no end: add a `====` line after its last definition"));
                }
                Tok::Begin => {
                    units.push(Unit::Module(self.module()?));
                    after_module = true;
                }
                Tok::Dashes => self.toks.skip(1),
                Tok::Theorem | Tok::Lemma | Tok::Proposition | Tok::Corollary
                    if nested && self.peek_at(1) == Tok::Ident && self.peek_at(2) == Tok::DefEq =>
                {
                    return self.fail("a named theorem right after a nested module's `====`: put `----` between, as SANY needs");
                }
                _ => units.push(self.unit()?),
            }
        }
    }

    fn unit(&mut self) -> Result<Unit> {
        match self.peek() {
            Tok::Constant | Tok::Constants => {
                self.toks.skip(1);
                Ok(Unit::Constants(self.comma_list(Self::decl)?))
            }
            Tok::Variable | Tok::Variables => {
                self.toks.skip(1);
                Ok(Unit::Variables(self.comma_list(Self::ident)?))
            }
            Tok::Assume | Tok::Assumption | Tok::Axiom => {
                self.toks.skip(1);
                let name = self.label();
                Ok(Unit::Assume(name, self.expr()?))
            }
            Tok::Theorem | Tok::Lemma | Tok::Proposition | Tok::Corollary => {
                self.toks.skip(1);
                let name = self.label();
                let stmt = self.statement()?;
                let proof = if self.begins_proof()? { Some(self.proof()?) } else { None };
                Ok(Unit::Theorem(Box::new(Theorem { name, stmt, proof })))
            }
            Tok::Use if self.peek_at(1) == Tok::Only => self.fail("`USE ONLY` is only for a step of a proof"),
            kw @ (Tok::Use | Tok::Hide) => {
                let at = self.at();
                self.toks.skip(1);
                Ok(Unit::Use(Box::new(self.use_body(at, kw == Tok::Hide)?)))
            }
            Tok::Recursive => {
                self.toks.skip(1);
                Ok(Unit::Recursive(self.comma_list(Self::decl)?))
            }
            Tok::Local => {
                self.toks.skip(1);
                if self.is(Tok::Instance) {
                    return Ok(Unit::Instance { local: true, instance: self.instance()? });
                }
                Ok(Unit::Def(self.def(true)?))
            }
            Tok::Instance => Ok(Unit::Instance { local: false, instance: self.instance()? }),
            Tok::Ident => Ok(Unit::Def(self.def(false)?)),
            t if definable_prefix(t) && self.peek_at(1) == Tok::Ident => Ok(Unit::Def(self.def(false)?)),
            t => self.fail(format!("expected a definition or a declaration, found {}", t.shown(self.raw().span.of(self.src)))),
        }
    }

    /// `Name ==` before an assumption or a theorem.
    fn label(&mut self) -> Option<Span> {
        if !self.is(Tok::Ident) || self.peek_at(1) != Tok::DefEq {
            return None;
        }
        let name = self.raw().span;
        self.toks.skip(2);
        Some(name)
    }

    fn comma_list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let mut out = vec![item(self)?];
        while self.eat(Tok::Comma) {
            out.push(item(self)?);
        }
        Ok(out)
    }

    /// `Name`, `Name(_, _)`, or an operator symbol: `_+_`, `-. _`, `_^+`.
    fn decl(&mut self) -> Result<Decl> {
        if let Some(d) = self.op_decl() {
            return Ok(d);
        }
        let name = Name::Word(self.ident()?);
        let mut arity = 0;
        if self.eat(Tok::LParen) {
            loop {
                self.expect(Tok::Underscore)?;
                arity += 1;
                if !self.eat(Tok::Comma) {
                    break;
                }
            }
            self.expect(Tok::RParen)?;
        }
        Ok(Decl { name, arity })
    }

    /// An operator symbol declared with `_` for its operands: `_+_`, `-. _`, `_^+`.
    fn op_decl(&mut self) -> Option<Decl> {
        let (a, b) = (self.peek(), self.peek_at(1));
        let (op, arity, len) = if a == Tok::Underscore {
            if infix(b).is_some() && self.peek_at(2) == Tok::Underscore {
                (b, 2, 3)
            } else if postfix(b) {
                (b, 1, 2)
            } else {
                return None;
            }
        } else if definable_prefix(a) && b == Tok::Underscore {
            (a, 1, 2)
        } else {
            return None;
        };
        self.toks.skip(len);
        self.last_op = symbol_prec(op);
        Some(Decl { name: Name::Op(op), arity })
    }

    /// A parameter of a definition: `x`, `F(_, _)` or an operator symbol (`_+_`).
    fn param(&mut self) -> Result<Decl> {
        if let Some(d) = self.op_decl() {
            return Ok(d);
        }
        if self.is(Tok::Ident) && self.peek_at(1) == Tok::LParen {
            return self.decl();
        }
        self.word()
    }

    /// A name that takes no arguments.
    fn word(&mut self) -> Result<Decl> {
        Ok(Decl { name: Name::Word(self.ident()?), arity: 0 })
    }

    /// `Name == e`, `Name(p, q) == e`, `f[x \in S] == e`, `Name == INSTANCE M`, or an operator
    /// symbol's definition: `a ++ b == e`, `-. a == e`, `a ^+ == e`.
    fn def(&mut self, local: bool) -> Result<DefId> {
        let at = self.at();
        let mut params = Vec::new();
        let mut fn_bounds = List::EMPTY;
        // The `=` of `x = y`, which is the definition of it that it looks like only if a `==` comes next.
        let mut equals = None;
        let first = self.peek();
        let name = if definable_prefix(first) {
            self.toks.skip(1);
            params.push(self.word()?);
            Name::Op(first)
        } else {
            let first = self.word()?;
            let op = self.peek();
            if infix(op).is_some() && self.peek_at(1) == Tok::Ident {
                if op == Tok::Eq {
                    equals = Some((self.at(), first.name));
                }
                self.toks.skip(1);
                params = vec![first, self.word()?];
                Name::Op(op)
            } else if postfix(op) {
                self.toks.skip(1);
                params.push(first);
                Name::Op(op)
            } else {
                if self.eat(Tok::LParen) {
                    params = self.comma_list(Self::param)?;
                    self.expect(Tok::RParen)?;
                } else if self.eat(Tok::LBracket) {
                    // No other definition starts in there, and an error ends the parse: nothing to put back.
                    self.in_domain = true;
                    fn_bounds = self.quant_bounds()?;
                    self.in_domain = false;
                    self.expect(Tok::RBracket)?;
                }
                first.name
            }
        };
        if !self.eat(Tok::DefEq) {
            if let Some((at, name)) = equals {
                return Self::fail_at(at, format!("expected `==` after `{}`, found `=`", self.name(name)));
            }
            return self.fail(format!("expected `==` after `{}`, found {}", self.name(name), self.found()));
        }
        let body = if self.is(Tok::Instance) {
            if matches!(name, Name::Op(_)) || !fn_bounds.is_empty() {
                return self.fail("only a name, with or without parameters, can be defined as an `INSTANCE`");
            }
            let at = self.at();
            let instance = self.instance()?;
            self.tree.node(at, Expr::Instance(instance))
        } else {
            self.expr()?
        };
        Ok(self.tree.add(Def { name, params, fn_bounds, body, local, at }))
    }

    /// A definition in a `LET` or a proof step. A `LOCAL` before it says nothing there, and SANY allows it.
    fn local_def(&mut self) -> Result<DefId> {
        let local = self.eat(Tok::Local);
        self.def(local)
    }

    /// `INSTANCE M WITH a <- e, + <- F`.
    fn instance(&mut self) -> Result<InstanceId> {
        self.expect(Tok::Instance)?;
        let module = self.ident()?;
        let mut with = Vec::new();
        if self.eat(Tok::With) {
            with = self.comma_list(|p| {
                let name = match p.peek() {
                    Tok::Ident => Name::Word(p.raw().span),
                    op if op_symbol(op) => {
                        p.last_op = symbol_prec(op);
                        Name::Op(op)
                    }
                    _ => return p.fail(format!("expected a name or an operator to replace, found {}", p.found())),
                };
                p.toks.skip(1);
                p.expect(Tok::LeftArrow)?;
                Ok((name, p.arg()?))
            })?;
        }
        Ok(self.tree.add(Instance { module, with }))
    }

    // Theorems and proofs, as SANY 1.7.4's parser reads them (`Theorem`, `Proof` and `Step` in its
    // grammar, `tla+.jj`), step numbering rules included.

    /// What a theorem or a step asserts: `ASSUME ... PROVE ...` or an expression.
    fn statement(&mut self) -> Result<Stmt> {
        Ok(if assume_kw(self.peek()) { Stmt::AssumeProve(self.assume_prove()?) } else { Stmt::Expr(self.expr()?) })
    }

    /// `L :: ASSUME a, NEW x, ASSUME b PROVE c PROVE e`.
    fn assume_prove(&mut self) -> Result<AssumeId> {
        self.deeper(Self::assume_prove_here)
    }

    fn assume_prove_here(&mut self) -> Result<AssumeId> {
        let mut labels = Vec::new();
        while self.is(Tok::Ident) && self.peek_at(1) == Tok::ColonColon {
            labels.push(self.ident()?);
            self.toks.skip(1);
        }
        if !assume_kw(self.peek()) {
            return self.fail(format!("expected `ASSUME`, found {}", self.found()));
        }
        let word = self.peek();
        self.toks.skip(1);
        let assume = self.comma_list(|p| {
            let nested = assume_kw(p.peek()) || (p.peek_at(1) == Tok::ColonColon && assume_kw(p.peek_at(2)));
            Ok(match p.peek() {
                _ if nested => Assumption::Nested(p.assume_prove()?),
                Tok::New
                | Tok::Constant
                | Tok::Constants
                | Tok::Variable
                | Tok::Variables
                | Tok::State
                | Tok::Action
                | Tok::Actions
                | Tok::Temporal
                | Tok::Temporals => Assumption::New(p.new_decl()?),
                _ => Assumption::Expr(p.expr()?),
            })
        })?;
        if !matches!(self.peek(), Tok::Prove | Tok::BoxProve) {
            return self.fail(format!("expected `PROVE` or `,`, found {}", self.found()));
        }
        let words = (word, self.peek());
        self.toks.skip(1);
        let prove = self.expr()?;
        Ok(self.tree.add(AssumeProve { labels, words, assume, prove }))
    }

    /// `NEW x`, `NEW x \in S`, `CONSTANT F(_)`, `NEW VARIABLE v`, `STATE s`, `NEW ACTION A`, `TEMPORAL T`.
    fn new_decl(&mut self) -> Result<NewDecl> {
        let new = self.eat(Tok::New);
        let level = match self.peek() {
            Tok::Constant | Tok::Constants => "CONSTANT",
            Tok::Variable | Tok::Variables => "VARIABLE",
            Tok::State => "STATE",
            Tok::Action | Tok::Actions => "ACTION",
            Tok::Temporal | Tok::Temporals => "TEMPORAL",
            _ => "",
        };
        if level.is_empty() {
            if !new {
                return self.fail(format!("expected `NEW`, found {}", self.found()));
            }
        } else {
            self.toks.skip(1);
        }
        let level = if level.is_empty() { "CONSTANT" } else { level };
        if level == "VARIABLE" {
            return Ok(NewDecl { level, decl: self.word()?, set: None });
        }
        let decl = self.decl()?;
        let mut set = None;
        if level == "CONSTANT" && self.is(Tok::In) {
            if decl.arity > 0 {
                return self.fail(format!("`{}` takes arguments, so it can't be in a set", self.name(decl.name)));
            }
            self.toks.skip(1);
            set = Some(self.expr()?);
        }
        Ok(NewDecl { level, decl, set })
    }

    /// The text of the next token, a step's number.
    fn step_name(&self) -> &'a str {
        self.raw().span.of(self.src)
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
            Tok::By | Tok::Proof | Tok::Obvious | Tok::Omitted => true,
            Tok::Step => match self.step_name().as_bytes()[1] {
                b'*' => self.levels.is_empty(),
                b'+' => true,
                _ => match self.levels.last() {
                    None => true,
                    Some(&level) => {
                        let mine = self.level(self.step_name())?;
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
        let terminal = |t: Tok| matches!(t, Tok::Obvious | Tok::Omitted);
        let (first, second) = (self.peek(), self.peek_at(1));
        if first == Tok::By || second == Tok::By {
            self.eat(Tok::Proof);
            let at = self.at();
            self.expect(Tok::By)?;
            return Ok(Proof::By(self.use_body(at, false)?));
        }
        if terminal(first) || (first == Tok::Proof && terminal(second)) {
            self.eat(Tok::Proof);
            let obvious = self.is(Tok::Obvious);
            self.toks.skip(1);
            return Ok(if obvious { Proof::Obvious } else { Proof::Omitted });
        }
        self.eat(Tok::Proof);
        let mut steps = Vec::new();
        loop {
            let qed = self.peek_at(1) == Tok::Qed;
            steps.push(self.step(qed)?);
            if qed {
                return Ok(Proof::Steps(steps));
            }
        }
    }

    /// One step, or with `qed` the `QED` step that ends a proof.
    fn step(&mut self, qed: bool) -> Result<Step> {
        if !self.is(Tok::Step) {
            let found = self.found();
            return self.fail(format!("expected a step like `<1>2.`{}, found {found}", if qed { "" } else { " or the `QED` step" }));
        }
        let (span, name) = (self.raw().span, self.step_name());
        if !self.correct_level(name)? {
            let what = if qed { "the `QED` step" } else { "this step" };
            return self.fail(format!("{what} has the wrong level for its proof: `{name}`"));
        }
        self.toks.skip(1);
        let (body, takes_proof) = if qed {
            self.expect(Tok::Qed)?;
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
        Ok(Step { name: span, body, proof })
    }

    /// What a step says, and whether it may have a proof.
    fn step_body(&mut self) -> Result<(StepBody, bool)> {
        let tok = self.peek();
        if tok == Tok::Define || self.at_defbreak() {
            self.eat(Tok::Define);
            let mut defs = Vec::new();
            loop {
                // SANY takes a `LOCAL` here, but not as the start of a step without `DEFINE`.
                let local = self.is(Tok::Local) && self.defbreak_at(1);
                if !local && !self.at_defbreak() {
                    break;
                }
                defs.push(self.local_def()?);
            }
            if defs.is_empty() {
                return self.fail(format!("expected a definition, found {}", self.found()));
            }
            return Ok((StepBody::Define(defs), false));
        }
        if !matches!(tok, Tok::Use | Tok::Hide | Tok::Instance | Tok::Have | Tok::Take | Tok::Witness | Tok::Pick | Tok::Case) {
            let suffices = self.eat(Tok::Suffices);
            return Ok((StepBody::Assert { suffices, stmt: self.statement()? }, true));
        }
        if tok == Tok::Instance {
            return Ok((StepBody::Instance(self.instance()?), false));
        }
        let at = self.at();
        self.toks.skip(1);
        Ok(match tok {
            kw @ (Tok::Use | Tok::Hide) => (StepBody::Use(self.use_body(at, kw == Tok::Hide)?), false),
            Tok::Have => (StepBody::Have(self.expr()?), false),
            Tok::Take => {
                let bounded = self.is(Tok::LAngle) || self.names_then(Tok::In);
                (StepBody::Take(if bounded { self.quant_bounds()? } else { self.names()? }), false)
            }
            Tok::Witness => (StepBody::Witness(self.listed(Self::expr)?), false),
            Tok::Pick => {
                let bounds = self.names_or_bounds()?;
                self.expect(Tok::Colon)?;
                (StepBody::Pick(bounds, self.expr()?), true)
            }
            _ => (StepBody::Case(self.expr()?), true),
        })
    }

    /// Whether `x, y, z` and then `tok` come next.
    fn names_then(&mut self, tok: Tok) -> bool {
        let mut k = 0;
        loop {
            if self.look(k) != Tok::Ident {
                return false;
            }
            match self.look(k + 1) {
                Tok::Comma => k += 2,
                t => return t == tok,
            }
        }
    }

    /// `x, y` as bounds without a set.
    fn names(&mut self) -> Result<List<BoundId>> {
        let vars = self.listed(Self::named)?;
        let bound = self.tree.add(Bound { vars, set: None });
        Ok(self.tree.add_list([bound.number()].into_iter()))
    }

    /// `x, y` before `:`, or bounds that each have a set, as SANY has it: `x \in S, y` is neither.
    fn names_or_bounds(&mut self) -> Result<List<BoundId>> {
        if self.names_then(Tok::Colon) { self.names() } else { self.quant_bounds() }
    }

    /// `x, y \in S, <<a, b>> \in T`: each bound a tuple or a list of names, then its set.
    fn quant_bounds(&mut self) -> Result<List<BoundId>> {
        self.listed(|p| {
            let at = p.at();
            let vars = if p.eat(Tok::LAngle) {
                let names = if p.is(Tok::RAngle) { List::EMPTY } else { p.listed(Self::named)? };
                p.expect(Tok::RAngle)?;
                let tuple = p.tree.node(at, Expr::Tuple(names));
                p.tree.add_list([tuple.number()].into_iter())
            } else {
                p.listed(Self::named)?
            };
            p.expect(Tok::In)?;
            let set = Some(p.expr()?);
            Ok(p.tree.add(Bound { vars, set }))
        })
    }

    /// What follows `BY`, `USE` or `HIDE`: `ONLY` (not after `HIDE`), facts, then `DEF` and names.
    fn use_body(&mut self, at: u32, hide: bool) -> Result<Use> {
        let only = !hide && self.eat(Tok::Only);
        let mut facts = Vec::new();
        if self.is(Tok::Module) || (self.starts_expr(0) && !self.at_defbreak()) {
            facts = self.comma_list(Self::fact)?;
        }
        let mut defs = Vec::new();
        if matches!(self.peek(), Tok::Def | Tok::Defs) {
            self.toks.skip(1);
            defs = self.comma_list(Self::fact)?;
        }
        Ok(Use { at, hide, only, facts, defs })
    }

    /// A fact or a definition named in `BY`, `USE` or `HIDE`: an expression, `MODULE M`, or an
    /// operator's symbol.
    fn fact(&mut self) -> Result<Fact> {
        if self.eat(Tok::Module) {
            return Ok(Fact::Module(self.ident()?));
        }
        // An infix or postfix operator's symbol is an expression of its own; a prefix one (`-`, `~`,
        // `SUBSET`), a bullet or a quantifier starts one, as in SANY, so `DEF -` is an error.
        let grouped = self.is(Tok::LParen);
        let e = self.expr()?;
        Ok(match self.tree[e] {
            Expr::Op(op) => Fact::Op(op),
            Expr::Name(_) | Expr::Step(_) | Expr::Member(..) if grouped => Fact::Grouped(e),
            _ => Fact::Expr(e),
        })
    }

    /// The arguments in parentheses after a name or an operator's symbol, or none.
    fn op_args(&mut self) -> Result<List<ExprId>> {
        if !self.eat(Tok::LParen) {
            return Ok(List::EMPTY);
        }
        let args = self.listed(Self::arg)?;
        self.expect(Tok::RParen)?;
        Ok(args)
    }

    /// What follows the name or operator's symbol `head`, the token `first`: arguments, then any number of
    /// `!` parts, then `::` if it is a label.
    ///
    /// The parts are SANY's `BangExt`: `!Op`, `!Op(x)` or `!+(x, y)`, `!(x)`, and `!1`, `!<<`, `!>>`,
    /// `!:` or `!@`.
    fn applied(&mut self, mut head: ExprId, first: Token, left: Prec) -> Result<ExprId> {
        // Where a label starts, and where its arguments do.
        let mut label = Some((first, self.toks.count()));
        let mut args = self.op_args()?;
        while self.is(Tok::Bang) {
            self.toks.skip(1);
            if !args.is_empty() {
                head = self.tree.node(first.at(), Expr::Call(head, args));
            }
            let (part, after) = (*self.raw(), self.toks.count() + 1);
            let picked = match part.tok {
                Tok::Num => Expr::Num(part.span),
                tok if op_symbol(tok) || matches!(tok, Tok::LParen | Tok::LAngle | Tok::RAngle | Tok::Colon | Tok::At) => Expr::Op(tok),
                _ => Expr::Name(part.span),
            };
            let picked = self.tree.node(part.at(), picked);
            head = self.tree.node(first.at(), Expr::Member(head, picked));
            args = self.bang_part(left)?;
            // SANY's parser takes `M!L(x) ::` for a label, but not `M!L ::`.
            label = (!args.is_empty() && part.tok != Tok::LParen).then_some((part, after));
        }
        if self.is(Tok::ColonColon) {
            return match label {
                Some((at, after)) => {
                    let len = self.toks.count() - after;
                    self.labeled(head, args, len, first, at, left)
                }
                None => self.fail("a label is a name, not `M!Op`: `L::`"),
            };
        }
        if args.is_empty() {
            return Ok(head);
        }
        Ok(self.tree.node(first.at(), Expr::Call(head, args)))
    }

    /// What `!` picks, and the arguments after it.
    fn bang_part(&mut self, left: Prec) -> Result<List<ExprId>> {
        let tok = self.peek();
        // A subscript takes only `!Op` and `!Op(x)`: SANY's `NoOpExtension`.
        let named = tok == Tok::Ident || name_kw(tok);
        if left == SUBSCRIPT && !named && tok != Tok::At {
            let found = self.found();
            return self.fail(format!("expected a name after `!` in a subscript, found {found}: add parentheses, `_(...)`"));
        }
        match tok {
            Tok::LParen => return self.op_args(),
            Tok::Num | Tok::LAngle | Tok::RAngle | Tok::Colon => {
                self.toks.skip(1);
                return Ok(List::EMPTY);
            }
            Tok::At if left != SUBSCRIPT => {
                self.toks.skip(1);
                return Ok(List::EMPTY);
            }
            _ if named || left == SUBSCRIPT => self.toks.skip(1),
            _ => {
                if !op_symbol(tok) && tok != Tok::Times {
                    let found = self.found();
                    return self.fail(format!(
                        "expected what `!` picks (a name, an operator, a number, `(`, `<<`, `>>`, `:` or `@`), found {found}"
                    ));
                }
                // `x == M!SUBSET` and then `y == 1`: SANY's lexer finds `SUBSET y ==`.
                if self.at_defbreak() {
                    return self.fail(format!(
                        "SANY reads `{}` and the name after it as a definition's start: put `(...)` around the expression it ends",
                        tok.text()
                    ));
                }
                self.toks.skip(1);
                self.last_op = symbol_prec(tok);
            }
        }
        self.op_args()
    }

    /// Whether the token `k` ahead can start an expression, as SANY's parser decides whether a list of
    /// facts follows `BY`.
    fn starts_expr(&self, k: usize) -> bool {
        let tok = self.peek_at(k);
        match tok {
            Tok::Step => step_is_ref(self.toks.get(k).span.of(self.src)),
            Tok::Ident | Tok::Num | Tok::Str | Tok::At | Tok::LParen | Tok::LBracket | Tok::LBrace | Tok::LAngle => true,
            _ => name_kw(tok) || form_kw(tok) || operator(tok),
        }
    }

    /// Whether a definition starts at the next token (see [`defbreaks`]).
    fn at_defbreak(&mut self) -> bool {
        self.defbreak_at(0)
    }

    /// Whether a definition starts `k` tokens ahead.
    fn defbreak_at(&mut self, k: usize) -> bool {
        let at = self.toks.get(k).at();
        let starts = self.defbreaks.get_or_insert_with(|| defbreaks(self.source));
        starts.binary_search(&at).is_ok()
    }

    // Expressions.

    /// An expression that stands alone: an operand of no operator.
    fn expr(&mut self) -> Result<ExprId> {
        self.operand(VOID)
    }

    /// The operand to the right of `left`: it ends at an operator that `left` takes first, and
    /// overlapping ranges are an error (see [`order`]).
    fn operand(&mut self, left: Prec) -> Result<ExprId> {
        self.deeper(|p| p.operand_here(left))
    }

    fn operand_here(&mut self, left: Prec) -> Result<ExprId> {
        // SANY compares a prefix minus with the operator right before it: after one whose range is
        // all above the minus's, it is a conflict, so `a * -b` is an error and `a + -b` isn't.
        if self.is(Tok::Minus) && order(left, NEG) == Order::Left {
            return self.conflict(left, NEG);
        }
        let mut e = self.prefix(left)?;
        let mut bare = false;
        loop {
            let (tok, at) = (self.peek(), self.at());
            let right = match tok {
                Tok::LBracket => {
                    e = self.apply(e, at)?;
                    bare = false;
                    continue;
                }
                Tok::Dot => {
                    self.toks.skip(1);
                    let field = self.field()?;
                    e = self.tree.node(at, Expr::Field(e, field));
                    bare = false;
                    continue;
                }
                _ => match infix(tok) {
                    Some(right) => right,
                    None if postfix(tok) => postfix_prec(tok),
                    None => break,
                },
            };
            match order(left, right) {
                Order::Left => break,
                Order::Conflict => return self.conflict(left, right),
                Order::Right => {}
            }
            self.toks.skip(1);
            self.last_op = right;
            bare = tok != Tok::Times;
            let expr = match tok {
                Tok::Prime => Expr::Prime(e),
                Tok::HatPlus | Tok::HatStar | Tok::HatHash => Expr::Postfix(tok, e),
                Tok::Times => Expr::Times(self.times(e, right)?),
                _ => Expr::Infix(tok, e, self.operand(right)?),
            };
            e = self.tree.node(at, expr);
        }
        self.bare = bare;
        Ok(e)
    }

    /// The sets of a chain of `\X`, all in one list, after `first` and its `\X`. A set that is a product in
    /// parentheses stays one of its own.
    fn times(&mut self, first: ExprId, times: Prec) -> Result<List<ExprId>> {
        let mark = self.pending.len();
        self.pending.push(first.number());
        loop {
            let set = self.operand(times)?;
            self.pending.push(set.number());
            if !self.eat(Tok::Times) {
                return Ok(self.close(mark));
            }
            self.last_op = times;
        }
    }

    /// `f[a, b]`, from its `[`.
    fn apply(&mut self, f: ExprId, at: u32) -> Result<ExprId> {
        self.toks.skip(1);
        if self.binds_next() {
            return self.fail("SANY can't read `f[x \\in S]`: add parentheses, `f[(x \\in S)]`");
        }
        self.opened = self.at();
        let args = self.listed(Self::expr)?;
        self.expect(Tok::RBracket)?;
        self.last_op = APPLY;
        Ok(self.tree.node(at, Expr::Apply(f, args)))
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
    fn subscript(&mut self) -> Result<ExprId> {
        let tok = self.peek();
        if !(name_kw(tok) || matches!(tok, Tok::Ident | Tok::At | Tok::LParen | Tok::LBrace | Tok::LBracket | Tok::LAngle)) {
            let found = tok.shown(self.raw().span.of(self.src));
            return self.fail(format!("a subscript is a name or in brackets, found {found}: add parentheses, `_(...)`"));
        }
        self.deeper(|p| p.prefix(SUBSCRIPT))
    }

    /// `WF_v(A)` or, if `strong`, `SF_v(A)`. In `WF_f(x)(A)` the subscript is `f(x)`.
    fn fair(&mut self, strong: bool) -> Result<ExprId> {
        let at = self.at();
        self.toks.skip(1);
        let named = !matches!(self.peek(), Tok::LParen | Tok::LBrace | Tok::LBracket | Tok::LAngle);
        let sub = self.subscript()?;
        let (sub, action) = match self.tree[sub] {
            // The one pair of parentheses after a name holds the action.
            Expr::Call(name, args) if named && !self.is(Tok::LParen) => {
                let Some(action) = self.tree.only(args) else {
                    return self.fail("`WF_v(A)` and `SF_v(A)` take one action");
                };
                (name, action)
            }
            _ => {
                self.expect(Tok::LParen)?;
                let action = self.expr()?;
                self.expect(Tok::RParen)?;
                (sub, action)
            }
        };
        Ok(self.tree.node(at, Expr::Fair(strong, sub, action)))
    }

    /// The expression after the label `head(args)`, with `::` next. `head` is the token `first`; the label
    /// starts at the token `at`, the same but after a `!`. Its arguments take `len` tokens, parentheses too.
    ///
    /// A label takes all that follows, so under an operator it can change how the expression groups:
    /// `a * b + c` is a sum, `a * L:: b + c` a product. SANY rejects that, and so does tlala. As in
    /// SANY's `labelDoesNotChangeParse`, it is an error where the labeled expression is an infix
    /// (not `\X`) or postfix operator's, without parentheses, and the range of the operator before
    /// the label isn't all below that of the operator symbol *read last* in the expression. That is
    /// mostly its own operator, but not in `a * L:: b + c ^ d`, which SANY and tlala read as
    /// `a * (b + (c ^ d))`.
    fn labeled(&mut self, head: ExprId, args: List<ExprId>, len: usize, first: Token, at: Token, left: Prec) -> Result<ExprId> {
        if left == SUBSCRIPT {
            return self.fail("a subscript takes no label: add parentheses, `_(L:: v)`");
        }
        // A name each and nothing more, parentheses either: `L(x, y)` is one token, then two for each.
        let names = self.tree.list(args).all(|a| matches!(self.tree[a], Expr::Name(_) | Expr::Step(_) | Expr::Bool(_) | Expr::At));
        if !names || (!args.is_empty() && len != 2 * self.tree.list(args).len() + 1) {
            return self.fail("a label's arguments are names: `P(x, y) ::`");
        }
        self.toks.skip(1);
        let e = self.expr()?;
        // SANY takes the operator before the label as it first read it, a prefix minus as infix.
        let before = if left == NEG { symbol_prec(Tok::Minus) } else { left };
        if self.bare && before.hi >= self.last_op.lo {
            let (name, op) = (first.text(self.src), if left == NEG { Tok::Minus } else { left.op }.text());
            return Self::fail_at(
                at.at(),
                format!("the label `{name}` changes what `{op}` applies to: add parentheses after it, `{name}:: (...)`"),
            );
        }
        let first = first.at();
        let label = if args.is_empty() { head } else { self.tree.node(first, Expr::Call(head, args)) };
        Ok(self.tree.node(first, Expr::Label(label, e)))
    }

    /// The error for operators whose ranges overlap, at the second.
    fn conflict<T>(&self, left: Prec, right: Prec) -> Result<T> {
        // The prefix minus is written `-` in an expression.
        let name = |p: Prec| if p == NEG { Tok::Minus } else { p.op }.text();
        self.fail(format!("precedence conflict between `{}` and `{}`: add parentheses", name(left), name(right)))
    }

    /// What starts an expression: all of it, but for the operators, `[...]` and `.field` after it.
    fn prefix(&mut self, left: Prec) -> Result<ExprId> {
        let (tok, at, first) = (self.peek(), self.at(), *self.raw());
        let span = first.span;
        match tok {
            Tok::Ident => {
                self.toks.skip(1);
                let name = self.tree.node(at, Expr::Name(span));
                // Most names stand alone.
                if !matches!(self.peek(), Tok::LParen | Tok::Bang | Tok::ColonColon) {
                    return Ok(name);
                }
                self.applied(name, first, left)
            }
            Tok::Num => Ok(self.number()),
            Tok::Str => {
                self.toks.skip(1);
                Ok(self.tree.node(at, Expr::Str(span)))
            }
            Tok::LParen => {
                self.toks.skip(1);
                let e = self.expr()?;
                self.expect(Tok::RParen)?;
                Ok(e)
            }
            Tok::And | Tok::Or if self.raw().bullet => self.junction(tok),
            _ if prefix_operator(tok) => {
                self.toks.skip(1);
                self.last_op = symbol_prec(tok);
                let operand = self.operand(prefix_prec(tok))?;
                Ok(self.tree.node(at, Expr::Prefix(tok, operand)))
            }
            Tok::LBrace => self.braces(),
            Tok::LBracket => self.brackets(),
            Tok::LAngle => self.angle(),
            Tok::Forall | Tok::Exists | Tok::ForallTemporal | Tok::ExistsTemporal => self.quantifier(tok),
            Tok::If => self.if_then_else(),
            Tok::Let => self.let_in(),
            Tok::Choose => self.choose(),
            Tok::Case => self.case(),
            Tok::WeakFair | Tok::StrongFair => self.fair(tok == Tok::StrongFair),
            Tok::Step if step_is_ref(span.of(self.src)) => {
                if !self.in_proof() {
                    return self.fail("a step number outside a proof");
                }
                if span.of(self.src).as_bytes()[1] == b'+' {
                    return self.fail("`<+>` can't name a step: write its level");
                }
                self.toks.skip(1);
                let step = self.tree.node(at, Expr::Step(span));
                self.applied(step, first, left)
            }
            Tok::Lambda => self.fail(
                "`LAMBDA` can only be a whole argument of an operator, `F(LAMBDA x : e)`, or what an instance's `WITH` puts in: \
                 define an operator instead, `Op(x) == e`",
            ),
            Tok::Instance => self.fail("`INSTANCE` is a definition's whole body (`I == INSTANCE M`), or a unit of its own"),
            _ => {
                let alone = match tok {
                    // Names to SANY's parser, so a label may be one.
                    Tok::At => Expr::At,
                    Tok::True | Tok::False => Expr::Bool(tok == Tok::True),
                    Tok::Boolean | Tok::String => Expr::Name(span),
                    // An infix or postfix operator's symbol, or `-.`, as SANY's parser reads it in an
                    // expression: alone (`F(+, 0)`) or applied (`+(a, b)`, `\X(S, T)`). So is `\land` or
                    // `\lor`, which is no bullet.
                    _ if op_symbol(tok) || tok == Tok::Times => {
                        self.last_op = symbol_prec(tok);
                        Expr::Op(tok)
                    }
                    _ => return self.fail(format!("expected an expression, found {}", self.found())),
                };
                self.toks.skip(1);
                let head = self.tree.node(at, alone);
                self.applied(head, first, left)
            }
        }
    }

    /// `12` or `1.5`.
    fn number(&mut self) -> ExprId {
        let one = |p: &mut Self| {
            let (at, span) = (p.at(), p.raw().span);
            p.toks.skip(1);
            p.tree.node(at, Expr::Num(span))
        };
        let at = self.at();
        let whole = one(self);
        // A decimal, which SANY reads here and not in its lexer: `1 . 5` is one, `.5` isn't.
        if self.is(Tok::Dot) && self.peek_at(1) == Tok::Num {
            self.toks.skip(1);
            let after = one(self);
            return self.tree.node(at, Expr::Decimal(whole, after));
        }
        whole
    }

    /// `\A x \in S : p`, `\E x, y : p`, `\AA x : p` and `\EE x, y : p`.
    fn quantifier(&mut self, tok: Tok) -> Result<ExprId> {
        let at = self.at();
        let temporal = matches!(tok, Tok::ForallTemporal | Tok::ExistsTemporal);
        self.toks.skip(1);
        let bounds = if temporal { self.names()? } else { self.names_or_bounds()? };
        if temporal && self.is(Tok::In) {
            let op = tok.text();
            return self.fail(format!("`{op}` takes names without a set: `{op} x : P`"));
        }
        self.expect(Tok::Colon)?;
        let body = self.expr()?;
        let whole = match tok {
            Tok::Exists => Expr::Exists(bounds, body),
            Tok::Forall => Expr::Forall(bounds, body),
            _ => Expr::Temporal(tok, bounds, body),
        };
        Ok(self.tree.node(at, whole))
    }

    fn choose(&mut self) -> Result<ExprId> {
        let at = self.at();
        self.toks.skip(1);
        let var = self.pattern()?;
        let set = if self.eat(Tok::In) { Some(self.expr()?) } else { None };
        self.expect(Tok::Colon)?;
        let bound = self.bound_one(var, set);
        let body = self.expr()?;
        Ok(self.tree.node(at, Expr::Choose(bound, body)))
    }

    fn if_then_else(&mut self) -> Result<ExprId> {
        let at = self.at();
        self.toks.skip(1);
        let condition = self.expr()?;
        self.expect(Tok::Then)?;
        let then = self.expr()?;
        self.expect(Tok::Else)?;
        let other = self.expr()?;
        let parts = self.tree.add_list([condition, then, other].into_iter().map(Id::number));
        Ok(self.tree.node(at, Expr::If(parts)))
    }

    /// `LET a == 1 IN a`. Not in the brackets of a function's definition: SANY knows that a definition starts at `f`
    /// only if the next `==` is its own (`belchDEF`), so it takes no `==` before that one (#332). `RECURSIVE` alone has none.
    fn let_in(&mut self) -> Result<ExprId> {
        let at = self.at();
        self.toks.skip(1);
        let (mark, start) = (self.pending.len(), self.toks.count());
        while !self.is(Tok::LetIn) {
            if self.in_domain && !self.is(Tok::Recursive) {
                return Self::fail_at(
                    at,
                    "`LET` can't define anything between the `[` and `]` of a function's definition, as in SANY: \
                     define it before the function, or write `f == [x \\in S |-> e]`",
                );
            }
            let part =
                if self.eat(Tok::Recursive) { LetPart::Recursive(self.comma_list(Self::decl)?) } else { LetPart::Def(self.local_def()?) };
            let part = self.tree.add(part);
            self.pending.push(part.number());
        }
        if self.toks.count() == start {
            return self.fail("expected a definition after `LET`, found `IN`");
        }
        self.toks.skip(1);
        let parts = self.close(mark);
        let body = self.expr()?;
        Ok(self.tree.node(at, Expr::Let(parts, body)))
    }

    /// `<<a, b>>` or `<<A>>_v`.
    ///
    /// Right after `{` or `[`, SANY takes `<<…>> \in` for names and their set, as [`Parser::binds_next`]
    /// does, whatever is in the tuple. It looks for the `>>` that ends the tuple without counting the one of
    /// an `<<A>>_v` inside, so with one of those it finds none.
    fn angle(&mut self) -> Result<ExprId> {
        let at = self.at();
        let (opens, actions) = (at == self.opened, self.angle_actions);
        self.toks.skip(1);
        let items = if self.is(Tok::RAngle) { List::EMPTY } else { self.listed(Self::expr)? };
        self.expect(Tok::RAngle)?;
        if self.eat(Tok::Underscore) {
            let Some(action) = self.tree.only(items) else {
                return self.fail("`<<A>>_v` takes one action");
            };
            self.angle_actions += 1;
            let sub = self.subscript()?;
            return Ok(self.tree.node(at, Expr::AngleAction(action, sub)));
        }
        if opens && actions == self.angle_actions && self.is(Tok::In) {
            return self.fail(TUPLE_BINDS);
        }
        Ok(self.tree.node(at, Expr::Tuple(items)))
    }

    /// An argument of an operator, or what an instance's `WITH` puts in: `LAMBDA x, y : e`, which can
    /// stand nowhere else, or an expression, which may be an operator's symbol (`F(+, 0)`). A symbol
    /// that can also start an expression (`-`, `~`, `/\`) stands alone only where
    /// [`Parser::symbol_ends`] says so.
    fn arg(&mut self) -> Result<ExprId> {
        let (tok, at) = (self.peek(), self.at());
        if self.eat(Tok::Lambda) {
            let params = self.listed(Self::named)?;
            self.expect(Tok::Colon)?;
            let body = self.expr()?;
            return Ok(self.tree.node(at, Expr::Lambda(params, body)));
        }
        if (prefix_operator(tok) || self.raw().bullet || tok == Tok::Times) && self.symbol_ends() {
            if tok == Tok::Times {
                return self.fail("SANY doesn't take `\\X` as an operator here: put `LAMBDA a, b : a \\X b`");
            }
            self.toks.skip(1);
            self.last_op = symbol_prec(tok);
            return Ok(self.tree.node(at, Expr::Op(tok)));
        }
        self.expr()
    }

    /// Whether the operator's symbol that is next stands alone as an argument, by the token after it: one
    /// that can't go on an expression, or a definition's start (`INSTANCE M WITH x <- -` then `Y == 1`).
    ///
    /// Before `USE`, `HIDE`, `LEMMA` and its like, a proof step or a `LET`'s `IN`, SANY's parser reads the
    /// symbol as an expression all the same. So there `-` lacks its operand, and `\X`, which it takes for
    /// no argument elsewhere, is one (#44).
    fn symbol_ends(&mut self) -> bool {
        let next = self.peek_at(1);
        let read_on = matches!(
            next,
            Tok::Use
                | Tok::Hide
                | Tok::Lemma
                | Tok::Proposition
                | Tok::Corollary
                | Tok::Step
                | Tok::LetIn
                | Tok::Dot
                | Tok::Bang
                | Tok::ColonColon
        );
        !read_on && (!self.starts_expr(1) || self.defbreak_at(1))
    }

    /// Bullets of `op`, all in the column of the next token: each item ends at a token at or left of it.
    fn junction(&mut self, op: Tok) -> Result<ExprId> {
        let (at, stop, around) = (self.at(), self.raw().stop, self.fence);
        let mark = self.pending.len();
        loop {
            self.fence = Fence { stop, at: self.at() };
            self.toks.skip(1);
            let item = self.expr()?;
            self.fence = around;
            self.pending.push(item.number());
            let t = self.raw();
            if self.fenced(t) || t.stop != stop || !t.bullet || t.tok != op {
                break;
            }
        }
        let items = self.close(mark);
        Ok(self.tree.node(at, if op == Tok::And { Expr::And(items) } else { Expr::Or(items) }))
    }

    fn case(&mut self) -> Result<ExprId> {
        let at = self.at();
        self.toks.skip(1);
        let mark = self.pending.len();
        let mut other = None;
        loop {
            // SANY's grammar has an arm before `OTHER`.
            if self.pending.len() > mark && self.eat(Tok::Other) {
                self.expect(Tok::Arrow)?;
                other = Some(self.expr()?);
                break;
            }
            let condition = self.expr()?;
            self.pending.push(condition.number());
            self.expect(Tok::Arrow)?;
            let value = self.expr()?;
            self.pending.push(value.number());
            if !self.eat(Tok::Always) {
                break;
            }
        }
        let arms = self.close(mark);
        Ok(self.tree.node(at, Expr::Case(arms, other)))
    }

    /// A name as a node of its own.
    fn named(&mut self) -> Result<ExprId> {
        let at = self.at();
        let name = self.ident()?;
        Ok(self.tree.node(at, Expr::Name(name)))
    }

    /// A field's name as a node of its own: a name, `@` or a reserved word, as in SANY (#50).
    fn field(&mut self) -> Result<ExprId> {
        let (at, span) = (self.at(), self.raw().span);
        if self.peek().names_theorem() {
            return self.fail(format!(
                "a field can't be named `{0}`: SANY takes the next definition's `==` for the name of a `{0}`",
                span.of(self.src)
            ));
        }
        // SANY's lexer finds `SUBSET y ==` in `x == r.SUBSET` and then `y == 1`.
        if !self.peek().names_field() || (operator(self.peek()) && self.at_defbreak()) {
            return self.fail(format!("expected a field's name, found {}", self.found()));
        }
        self.toks.skip(1);
        Ok(self.tree.node(at, Expr::Name(span)))
    }

    /// `x` or `<<x, y>>`.
    fn pattern(&mut self) -> Result<ExprId> {
        let at = self.at();
        if self.eat(Tok::LAngle) {
            let names = self.listed(Self::named)?;
            self.expect(Tok::RAngle)?;
            return Ok(self.tree.node(at, Expr::Tuple(names)));
        }
        self.named()
    }

    /// What [`Parser::binds_next`] found after `{`: `x` or `<<x, y>>`, or a reserved word or `@`, and then the
    /// token too: `{TRUE \in S}` is a set, but `{TRUE \in S : p}` binds no name.
    fn member(&mut self) -> Result<(ExprId, Option<Token>)> {
        let word = *self.raw();
        let alone = match self.peek() {
            Tok::At => Expr::At,
            tok @ (Tok::True | Tok::False) => Expr::Bool(tok == Tok::True),
            Tok::Boolean | Tok::String => Expr::Name(word.span),
            _ => return Ok((self.pattern()?, None)),
        };
        self.toks.skip(1);
        Ok((self.tree.node(word.at(), alone), Some(word)))
    }

    /// A bound of one name or tuple.
    fn bound_one(&mut self, var: ExprId, set: Option<ExprId>) -> BoundId {
        let vars = self.tree.add_list([var.number()].into_iter());
        self.tree.add(Bound { vars, set })
    }

    /// Whether names or a tuple of names, and then `\in`, come next. After `{` or `[` SANY takes that
    /// for the start of `{x \in S : p}` or `[x \in S |-> e]` whatever follows, and so does tlala.
    fn binds_next(&mut self) -> bool {
        let tuple = self.is(Tok::LAngle);
        let mut k = usize::from(tuple);
        loop {
            // After a comma comes a name: `{a, \in(x, S)}` binds nothing. `<<>>` is a tuple too.
            let next = self.look(k);
            if next == Tok::Ident || next == Tok::At || name_kw(next) {
                k += 1;
            } else if !tuple || k > 1 {
                return false;
            }
            if self.look(k) != Tok::Comma {
                break;
            }
            k += 1;
        }
        if tuple {
            if self.look(k) != Tok::RAngle {
                return false;
            }
            k += 1;
        }
        self.look(k) == Tok::In
    }

    fn braces(&mut self) -> Result<ExprId> {
        let at = self.at();
        self.toks.skip(1);
        if self.eat(Tok::RBrace) {
            return Ok(self.tree.node(at, Expr::SetEnum(List::EMPTY)));
        }
        // As in SANY, what follows `{x \in` is a set up to the `:`, `,` or `}`, whatever operators are in
        // it: `{x \in S = T}` is `{x \in (S = T)}`. Read once, so nesting takes no more time (#44).
        let first = if self.binds_next() {
            let (var, word) = self.member()?;
            if self.is(Tok::Comma) {
                return self.fail("SANY can't read `{a, x \\in S}`: add parentheses, `{a, (x \\in S)}`");
            }
            let member_at = self.at();
            self.expect(Tok::In)?;
            let set = self.expr()?;
            if let (Some(word), true) = (word, self.is(Tok::Colon)) {
                return Self::fail_at(word.at(), format!("`{}` can't be bound: write a name", word.text(self.src)));
            }
            if self.eat(Tok::Colon) {
                let bound = self.bound_one(var, Some(set));
                let pred = self.expr()?;
                self.expect(Tok::RBrace)?;
                return Ok(self.tree.node(at, Expr::SetFilter(bound, pred)));
            }
            // SANY's parser takes it, and all of SANY then says "Unexpected token found".
            if matches!(self.tree[var], Expr::Tuple(_)) {
                return Self::fail_at(member_at, TUPLE_BINDS);
            }
            self.tree.node(member_at, Expr::Infix(Tok::In, var, set))
        } else {
            self.opened = self.at();
            self.expr()?
        };
        if self.is(Tok::Colon) && self.bare && matches!(self.tree[first], Expr::Infix(Tok::In, ..)) {
            return self.fail("SANY can't read `{e \\in S : x \\in T}`: add parentheses, `{(e \\in S) : x \\in T}`");
        }
        if self.eat(Tok::Colon) {
            let bounds = self.quant_bounds()?;
            self.expect(Tok::RBrace)?;
            return Ok(self.tree.node(at, Expr::SetMap(first, bounds)));
        }
        let mark = self.pending.len();
        self.pending.push(first.number());
        while self.eat(Tok::Comma) {
            let item = self.expr()?;
            self.pending.push(item.number());
        }
        self.expect(Tok::RBrace)?;
        let items = self.close(mark);
        Ok(self.tree.node(at, Expr::SetEnum(items)))
    }

    fn brackets(&mut self) -> Result<ExprId> {
        let at = self.at();
        self.toks.skip(1);
        let (first, sep) = (self.peek(), self.peek_at(1));
        // As in SANY, any reserved word can name the first field of a record, but not a later one.
        let name = first == Tok::Ident || first == Tok::At || name_kw(first);
        if (name && sep == Tok::Colon) || ((first.names_field() || first.names_theorem()) && sep == Tok::MapsTo) {
            let fields = self.fields(sep)?;
            self.expect(Tok::RBracket)?;
            return Ok(self.tree.node(at, if sep == Tok::Colon { Expr::RecordSet(fields) } else { Expr::Record(fields) }));
        }
        // So `[x \in S]_v` is an error, and `[(x \in S)]_v` isn't.
        if self.binds_next() {
            let bounds = self.quant_bounds()?;
            self.expect(Tok::MapsTo)?;
            let body = self.expr()?;
            self.expect(Tok::RBracket)?;
            return Ok(self.tree.node(at, Expr::Function(bounds, body)));
        }
        self.opened = self.at();
        let first = self.expr()?;
        if self.eat(Tok::Arrow) {
            let range = self.expr()?;
            self.expect(Tok::RBracket)?;
            return Ok(self.tree.node(at, Expr::FunctionSet(first, range)));
        }
        if self.eat(Tok::Except) {
            let updates = self.listed(Self::update)?;
            self.expect(Tok::RBracket)?;
            return Ok(self.tree.node(at, Expr::Except(first, updates)));
        }
        self.expect(Tok::RBracket)?;
        if self.eat(Tok::Underscore) {
            let sub = self.subscript()?;
            return Ok(self.tree.node(at, Expr::BoxAction(first, sub)));
        }
        // SANY's parser takes `[A]` and `[A, B]` alone, and all of SANY then rejects them ("Unsupported
        // expression type"), so they are errors here (#44).
        self.fail("`[A]` needs a subscript: `[A]_vars`")
    }

    /// `a |-> e, b |-> f` or `a : S, b : T`: pairs of a name and an expression. The caller looked at the first
    /// name.
    fn fields(&mut self, sep: Tok) -> Result<List<ExprId>> {
        let mark = self.pending.len();
        loop {
            let first = self.pending.len() == mark;
            let name = if first || self.is(Tok::At) || name_kw(self.peek()) { self.field()? } else { self.named()? };
            self.pending.push(name.number());
            self.expect(sep)?;
            let value = self.expr()?;
            self.pending.push(value.number());
            if !self.eat(Tok::Comma) {
                return Ok(self.close(mark));
            }
        }
    }

    /// `![a][b].c = e` in an `EXCEPT`.
    fn update(&mut self) -> Result<UpdateId> {
        self.expect(Tok::Bang)?;
        let mark = self.pending.len();
        loop {
            let at = self.at();
            let step = if self.eat(Tok::LBracket) {
                let args = self.listed(Self::expr)?;
                self.expect(Tok::RBracket)?;
                self.tree.node(at, Expr::Tuple(args))
            } else if self.eat(Tok::Dot) {
                if self.is(Tok::At) {
                    return self.fail("a field in `EXCEPT` can't be named `@`");
                }
                self.field()?
            } else {
                break;
            };
            self.pending.push(step.number());
        }
        let path = self.close(mark);
        if path.is_empty() {
            return self.fail("expected `[` or `.` after `!`");
        }
        self.expect(Tok::Eq)?;
        let value = self.expr()?;
        Ok(self.tree.add(Update { path, value }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Def;

    fn parse(src: &str) -> std::result::Result<Tree, ParseError> {
        super::parse(src.as_bytes(), None)
    }

    /// A tree's expressions as s-expressions.
    struct Sx<'a>(&'a Tree);

    impl<'a> Sx<'a> {
        fn all(&self, es: List<ExprId>) -> String {
            self.0.list(es).map(|e| self.of(e)).collect::<Vec<_>>().join(" ")
        }

        fn bound(&self, b: BoundId) -> String {
            let Bound { vars, set } = self.0[b];
            let var = |v| match self.0[v] {
                Expr::Tuple(names) => format!("<<{}>>", self.all(names)),
                _ => self.of(v),
            };
            let vars = self.0.list(vars).map(var).collect::<Vec<_>>().join(" ");
            set.map_or(format!("({vars})"), |s| format!("({vars} \\in {})", self.of(s)))
        }

        fn bounds(&self, bs: List<BoundId>) -> String {
            self.0.list(bs).map(|b| self.bound(b)).collect::<Vec<_>>().join(" ")
        }

        fn fields(&self, fs: List<ExprId>) -> String {
            self.0.pairs(fs).map(|(n, e)| format!("({} {})", self.0.word(n), self.of(e))).collect::<Vec<_>>().join(" ")
        }

        fn update(&self, u: UpdateId) -> String {
            let step = |s| match self.0[s] {
                Expr::Tuple(es) => format!("[{}]", self.all(es)),
                _ => format!(".{}", self.0.word(s)),
            };
            let Update { path, value } = self.0[u];
            format!("({} {})", self.0.list(path).map(step).collect::<String>(), self.of(value))
        }

        /// An expression as an s-expression with all it holds, but the names a `LET` defines: the
        /// notation of `sany/Tree.java`.
        fn of(&self, e: ExprId) -> String {
            let (t, sx) = (self.0, |e| self.of(e));
            match t[e] {
                Expr::Name(s) | Expr::Num(s) | Expr::Step(s) => t.text(s).to_owned(),
                Expr::Decimal(a, b) => format!("{}.{}", sx(a), sx(b)),
                Expr::Str(s) => format!("{:?}", t.string(s)),
                Expr::Bool(b) => b.to_string(),
                Expr::At => "@".into(),
                Expr::Call(f, a) => {
                    let name = if let Expr::Member(..) = t[f] { sx(f) } else { t.word(f).to_owned() };
                    format!("({name} {})", self.all(a))
                }
                Expr::Member(head, part) => format!("(! {} {})", sx(head), t.word(part)),
                Expr::Apply(f, a) => format!("([] {} {})", sx(f), self.all(a)),
                Expr::Field(r, f) => format!("(. {} {})", sx(r), t.word(f)),
                Expr::Prefix(op, a) | Expr::Postfix(op, a) => format!("({} {})", op.text(), sx(a)),
                Expr::Infix(op, a, b) => format!("({} {} {})", op.text(), sx(a), sx(b)),
                Expr::Times(es) => format!("(\\X {})", self.all(es)),
                Expr::Prime(a) => format!("(' {})", sx(a)),
                Expr::Op(op) => format!("`{}`", op.text()),
                Expr::Label(l, e) => {
                    let (l, args) = self.label(l);
                    format!("({l}{args:?}:: {})", sx(e))
                }
                Expr::Instance(i) => {
                    let with = t[i].with.iter().map(|&(n, e)| format!("({} {})", t.name(n), sx(e))).collect::<Vec<_>>().join(" ");
                    format!("(instance {} {with})", t.text(t[i].module))
                }
                Expr::And(es) => format!("(and {})", self.all(es)),
                Expr::Or(es) => format!("(or {})", self.all(es)),
                Expr::Forall(bs, b) => format!("(A {} {})", self.bounds(bs), sx(b)),
                Expr::Exists(bs, b) => format!("(E {} {})", self.bounds(bs), sx(b)),
                Expr::Temporal(op, bs, b) => format!("({} {} {})", &op.text()[1..], self.bounds(bs), sx(b)),
                Expr::Choose(b, p) => format!("(choose {} {})", self.bound(b), sx(p)),
                Expr::If(es) => format!("(if {})", self.all(es)),
                Expr::Case(arms, other) => {
                    let mut arms: Vec<String> = t.pairs(arms).map(|(c, v)| format!("({} {})", sx(c), sx(v))).collect();
                    arms.extend(other.map(|o| format!("(other {})", sx(o))));
                    format!("(case {})", arms.join(" "))
                }
                Expr::Tuple(es) => format!("(<< {})", self.all(es)),
                Expr::SetEnum(es) => format!("({{}} {})", self.all(es)),
                Expr::SetFilter(b, p) => format!("(filter {} {})", self.bound(b), sx(p)),
                Expr::SetMap(e, bs) => format!("(map {} {})", sx(e), self.bounds(bs)),
                Expr::Except(f, us) => {
                    format!("(except {} {})", sx(f), t.list(us).map(|u| self.update(u)).collect::<Vec<_>>().join(" "))
                }
                Expr::BoxAction(a, v) => format!("([]_ {} {})", sx(a), sx(v)),
                Expr::AngleAction(a, v) => format!("(<<>>_ {} {})", sx(a), sx(v)),
                Expr::Fair(strong, v, a) => format!("({} {} {})", if strong { "SF_" } else { "WF_" }, sx(v), sx(a)),
                Expr::Let(parts, b) => {
                    let body = |p| if let LetPart::Def(d) = t[p] { Some(sx(t[d].body)) } else { None };
                    format!("(let {} {})", t.list(parts).filter_map(body).collect::<Vec<_>>().join(" "), sx(b))
                }
                Expr::Lambda(ps, b) => format!("(lambda ({}) {})", self.all(ps), sx(b)),
                Expr::Function(bs, b) => format!("(fn {} {})", self.bounds(bs), sx(b)),
                Expr::Record(fs) => format!("(rec {})", self.fields(fs)),
                Expr::RecordSet(fs) => format!("(recs {})", self.fields(fs)),
                Expr::FunctionSet(a, b) => format!("(-> {} {})", sx(a), sx(b)),
            }
        }

        /// A label's name and its arguments.
        fn label(&self, l: ExprId) -> (&'a str, Vec<&'a str>) {
            match self.0[l] {
                Expr::Call(name, args) => (self.0.word(name), self.0.list(args).map(|a| self.0.word(a)).collect()),
                _ => (self.0.word(l), Vec::new()),
            }
        }
    }

    /// The first definition.
    fn first(t: &Tree) -> &Def {
        t.defs().next().unwrap()
    }

    fn sx(t: &Tree) -> String {
        Sx(t).of(first(t).body)
    }

    fn body(src: &str) -> String {
        sx(&parse(&format!("---- MODULE M ----\nX ==\n{src}\n====")).unwrap())
    }

    /// The tokens are read a batch at a time (#37): what the parser looks ahead for, and where a definition
    /// or a label starts, is found wherever a batch ends.
    #[test]
    fn a_batch_of_tokens_can_end_anywhere() {
        let names = (0..3000).map(|i| format!("x{i}")).collect::<Vec<_>>().join(", ");
        for pad in 1000..1050 {
            let pad = "+ 1 ".repeat(pad / 2) + if pad % 2 == 0 { "" } else { "'" };
            let src = format!(
                "---- MODULE M ----\nP == 1 {pad}\nA == L(a, b):: c\nB == [x, y \\in S |-> <<{{x \\in S : y}}, {{x, y}}>>]\n\
                 THEOREM T == 1\n<1>1. f[x \\in S] == 2\n<1> a ++ b == 3\n<1>2. QED BY <1>1 DEF P, A\n\
                 C == \\A {names} \\in S : x0\nD == \\E {names} : x0\n===="
            );
            let m = parse(&src).unwrap_or_else(|e| panic!("{}:{}: {}", e.line, e.col, e.msg));
            assert_eq!(m.defs().count(), 5);
        }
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
        let (toks, _) = crate::lexer::lex(&Source::new(format!("---- MODULE M ----\n{name}\n====").as_bytes()));
        assert_eq!(toks.len(), 6, "{name} is one token: {toks:?}");
        toks[3].tok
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
                        "infix" | "nfix" => infix(tok),
                        "prefix" if name == "-." => Some(NEG),
                        "prefix" => Some(prefix_prec(tok)),
                        _ => postfix(tok).then(|| postfix_prec(tok)),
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
            if infix(op).is_some() {
                assert!(sany.contains(&(op, false)), "`{}` is not an infix operator in SANY's table", op.text());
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
    fn errors_name_the_place() {
        let e = parse("---- MODULE M ----\nX == (a + \n====").unwrap_err();
        assert_eq!((e.line, e.col, e.unsupported), (3, 1, false));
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
        assert_eq!(sx(&m), "(instance N (F (lambda (y) y)))");
    }

    /// The names of `\AA` and `\EE` have no set, and what is after them is read on (#35).
    #[test]
    fn temporal_quantifiers_take_names_alone() {
        assert_eq!(body("\\AA y, z : y = z"), "(AA (y z) (= y z))");
        assert_eq!(body("a /\\ \\EE y : []y"), "(/\\ a (EE (y) ([] y)))");
        for (src, col) in [("x == \\EE y \\in S : y", 12), ("x == \\AA <<y, z>> : y", 10), ("x == \\EE : y", 10)] {
            let (l, c, msg, _) = error(src);
            assert_eq!((l, c), (2, col), "{src}: {msg}");
        }
    }

    #[test]
    fn a_syntax_error_is_found_after_any_form() {
        assert_eq!(error("x = 1"), (2, 3, "expected `==` after `x`, found `=`".to_owned(), false));
        for form in ["\\AA y, z : y", "1 + (\\EE y : y)", "[a]_v /\\ \\AA y : M!F(LAMBDA x : x)!(1)"] {
            module(&format!("x == {form}\ny == \\EE z : 1"));
            for (bad, line, col) in
                [("y == (1 +", 4, 1), ("y == ;", 3, 6), ("y == \"a", 3, 6), ("INSTANCE Naturals\ny == (1 +", 5, 1), ("y == 1 2", 3, 8)]
            {
                let (l, c, msg, _) = error(&format!("x == {form}\n{bad}"));
                assert_eq!((l, c), (line, col), "{form}, {bad}: {msg}");
            }
        }
        for (src, col) in [("x == M!Op +", 1), ("x == M!L ::  1", 10), ("THEOREM TRUE\n<1>1. TRUE\n<1> QED BY <1>1!1 1", 19)] {
            let (_, c, msg, unsupported) = error(src);
            assert_eq!((c, unsupported), (col, false), "{src}: {msg}");
        }
        // `SUBSET y ==` is a definition to SANY's lexer.
        assert!(!error("x == M!SUBSET\ny == 1").3);
        module("x == (M!SUBSET)\ny == 1");
        // But a postfix operator's symbol starts none: `a^+` ends there.
        for op in ["^+", "^*", "^#"] {
            module(&format!("x == M!{op}\ny == 1"));
            module(&format!("THEOREM TRUE\n<1>1. DEFINE D0 == a{op}\n D1 == b\n<1> QED"));
        }
    }

    /// What `!` picks is a name, an operator, a number, `<<`, `>>`, `:`, `@`, or arguments for what is bound.
    #[test]
    fn an_exclamation_mark_picks_a_part() {
        for (src, tree) in [
            ("M!Op", "(! M Op)"),
            ("M(1)!Op(2, 3)", "((! (M 1) Op) 2 3)"),
            ("F(1)!2!<<", "(! (! (F 1) 2) <<)"),
            ("M!+(1, 2)", "((! M +) 1 2)"),
            ("M!F(LAMBDA y : y)!(1)", ""),
            ("[M!a]_M!v", "([]_ (! M a) (! M v))"),
            ("Op!:", "(! Op :)"),
        ] {
            let found = body(src);
            assert!(tree.is_empty() || found == tree, "{src}: {found}");
        }
    }

    /// The first error in the text is the one to say, whether it is in a token or between tokens.
    #[test]
    fn a_syntax_error_wins_over_bad_text_after_it() {
        assert_eq!(error("x = = 1\ny == ;"), (2, 3, "expected `==` after `x`, found `=`".to_owned(), false));
        let (line, col, msg, _) = error("x == 1 +\ny == ; z = ");
        assert_eq!((line, col), (3, 3), "{msg}");
        let (line, col, msg, _) = error("x == 1 + ;\ny = 2");
        assert_eq!((line, col, msg.as_str()), (2, 10, "unexpected character `;`"));
        assert_eq!(error("x == 1 (* a\n* b").2, "a `(*` comment that never ends");
    }

    /// `x = y` starts a definition of `=`, but without a `==` after it the mistake is the `=` (#287).
    #[test]
    fn a_definition_written_with_one_equals_sign_says_so() {
        for src in ["x = y = 0", "x = y", "x = y /\\ z", "x = y\nz == 1"] {
            assert_eq!(error(src), (2, 3, "expected `==` after `x`, found `=`".to_owned(), false), "{src}");
        }
        assert_eq!(error("x == LET a = b IN a").1, 12);
        module("a = b == TRUE");
    }

    /// `!=` is a `!` and the `=` that it picks, and the error says what there is for it (#287).
    #[test]
    fn an_unequal_sign_of_other_languages_is_named_in_the_error() {
        let hint = "(there is no operator `!=`: write `#` or `/=`)";
        let all = [
            "a != 3",
            "a != b",
            "a!=b",
            "(a != 3)",
            "a != b + 1",
            "a != b[1]",
            "a != f(1)",
            "a != b /\\ c' = 1",
            "IF a != b THEN 1 ELSE 2",
            "1 != 2",
            "a' != a",
            "a[1] != 2",
            "{a} != {}",
            "a != Len(b)",
            "a != Op(b, c) /\\ c = 1",
            "a != IF b THEN 1 ELSE 2",
        ];
        for src in all {
            let msg = error(&format!("x == {src}\ny == 1")).2;
            assert!(msg.ends_with(hint), "{src}: {msg}");
        }
        assert!(error("x != 3").2.ends_with(hint));
        for src in [
            "x == M!=(1, 2) 3",
            "x == M!=(a) 3",
            "x\nM!=(1, 2)",
            "x == F(M!=, 2) 3",
            "x == F(1, M!=) 3",
            "x == a # b c",
            "x == M!=\ny = 1",
            "x == M!Op = 1 2",
            "x == a != b == 1 2",
        ] {
            assert!(!error(src).2.contains("no operator"), "{src}: {}", error(src).2);
        }
        assert_eq!(body("M!=(1, 2)"), "((! M =) 1 2)");
    }

    /// `\mod` is `\` and a name to SANY, and the error says so, where it is one (#50).
    #[test]
    fn an_operator_that_there_isnt_is_named_in_the_error() {
        let hint = "(there is no operator `\\mod`: it is read as `\\ mod`)";
        for src in ["x == a \\mod b", "x == a \\mod b + 1", "x == \\mod a", "x == (a \\mod 2)", "x == a \\mod\n  b c"] {
            let msg = error(src).2;
            assert!(msg.ends_with(hint) != src.contains('\n'), "{src}: {msg}");
        }
        for src in
            ["x == a \\ mod b", "x == a \\in b c", "x == a \\inS c", "x == a \\", "x == 1 + \\* see \\foo\n )", "x == 1 + (* \\foo *) )"]
        {
            assert!(!error(src).2.contains("no operator"), "{src}: {}", error(src).2);
        }
        assert_eq!(body("S \\T"), "(\\ S T)");
    }

    /// SANY takes `r.THEOREM` only where no definition comes after it; tlala never does (#50).
    #[test]
    fn a_field_is_not_named_theorem() {
        for word in ["THEOREM", "LEMMA", "PROPOSITION", "COROLLARY", "ASSUMPTION", "AXIOM"] {
            for (src, col) in
                [(format!("x == r.{word}"), 8), (format!("x == [{word} |-> 1]"), 7), (format!("x == [r EXCEPT !.{word} = 1]"), 18)]
            {
                for after in ["", "\ny == 1", "\nVARIABLE v\ny == 1"] {
                    let (l, c, msg, _) = error(&format!("{src}{after}"));
                    assert_eq!((l, c), (2, col), "{src}: {msg}");
                    assert!(msg.contains(&format!("can't be named `{word}`")), "{src}: {msg}");
                }
            }
        }
        module("x == r.ASSUME\ny == 1");
    }

    /// Words that SANY's parser takes for bound names and all of SANY rejects, and `<<a, b>> \in S` alone in
    /// braces; `@` it takes, and tlala doesn't (#50).
    #[test]
    fn reserved_words_and_tuples_in_braces_bind_nothing() {
        for src in ["{TRUE \\in S : p}", "{@ \\in S : p}", "[STRING \\in S |-> 1]", "\\A TRUE \\in S : p"] {
            assert!(
                error(&format!("x == {src}")).2.contains(if src.starts_with('{') { "can't be bound" } else { "expected a name" }),
                "{src}"
            );
        }
        for src in ["{<<a, b>> \\in S}", "{<<a, b>> \\in S, c}", "{<<a, 1>> \\in S}", "{<<a, 1>> \\in S : p}", "f[<<a, 1>> \\in S]"] {
            assert!(error(&format!("x == {src}")).2.contains("add parentheses, `(<<1, 2>>"), "{src}");
        }
        assert_eq!(body("{(<<a, b>> \\in S)}"), "({} (\\in (<< a b) S))");
        assert_eq!(body("{<<a, b>> \\in S : p}"), "(filter (<<a b>> \\in S) p)");
    }

    /// A module is named as its file, as far as the file's module goes; a syntax error anywhere, and
    /// nothing less, comes first (#31).
    #[test]
    fn a_module_is_named_as_its_file() {
        let says = |src: &str, file: &str| {
            super::parse(src.as_bytes(), Some(file))
                .map(|m| m.text(m.module().name).to_owned())
                .map_err(|e| (e.line, e.col, e.unsupported, e.msg))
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
        assert_eq!(m.text(m.module().name), "M");
        assert_eq!(m.module().extends.iter().map(|&e| m.text(e)).collect::<Vec<_>>(), ["Naturals"]);
        assert_eq!(m.constants().map(|c| (m.name(c.name), c.arity)).collect::<Vec<_>>(), [("N", 0), ("F", 2)]);
        assert_eq!(m.variables().collect::<Vec<_>>(), ["x", "y"]);
        assert_eq!(m.defs().map(|d| m.name(d.name)).collect::<Vec<_>>(), ["G", "f"]);
    }

    fn module(src: &str) -> Tree {
        parse(&format!("---- MODULE M ----\n{src}\n====")).unwrap_or_else(|e| panic!("{src}: {e:?}"))
    }

    /// What each definition defines: its name or symbol, and its parameters with their arities.
    fn heads(src: &str) -> Vec<String> {
        let m = module(src);
        let decl = |d: &Decl| if d.arity == 0 { m.name(d.name).to_owned() } else { format!("{}/{}", m.name(d.name), d.arity) };
        m.defs().map(|d| format!("{} {}", m.name(d.name), d.params.iter().map(decl).collect::<Vec<_>>().join(" "))).collect()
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
        assert_eq!(m.constants().map(|c| (m.name(c.name), c.arity)).collect::<Vec<_>>(), [("**", 2), ("-.", 1), ("^#", 1), ("C", 1)]);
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
    /// SANY does; and that tree written back as TLA+ (`src/print.rs`) is the same tree again (#48).
    #[test]
    fn trees_are_sanys() {
        let module = |src: &str| parse(&format!("---- MODULE M ----\nX ==\n{src}\n===="));
        let mut wrong = Vec::new();
        let (mut trees, mut rejected) = (0, 0);
        for line in include_str!("../sany/trees.tsv").lines().filter(|l| !l.is_empty() && !l.starts_with('#')) {
            let (src, want) = line.split_once('\t').unwrap_or_else(|| panic!("no tree: {line}"));
            let got = match module(&src.replace('¶', "\n")) {
                Err(_) => "reject".to_owned(),
                Ok(m) => {
                    let (tree, back) = (sx(&m), crate::print::expr(&m, first(&m).body));
                    let again = module(&back).map(|m| sx(&m));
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
            .module()
            .units
            .iter()
            .map(|u| match *u {
                Unit::Instance { local, instance } => format!("{local} {} {}", m.text(m[instance].module), m[instance].with.len()),
                Unit::Module(inner) => format!("module {} {}", m.text(m[inner].name), m[inner].units.len()),
                Unit::Def(d) => format!("{} {} {}", m.name(m[d].name), m[d].local, matches!(m[m[d].body], Expr::Instance(_))),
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
                    assert_eq!(m.module().units.len(), 2, "{src}");
                }
            }
        }
        for bad in ["INSTANCE M WITH x <- -\n== 1", "INSTANCE M WITH x <- - -\nY == 1", "INSTANCE M WITH x <- /\\\nY"] {
            assert!(parse(&format!("---- MODULE M ----\n{bad}\n====")).is_err(), "{bad}");
        }
    }

    /// Before `USE`, a lemma, a proof step or `IN`, SANY reads a symbol put in by `WITH` as an expression:
    /// one that needs an operand is an error, and `\X`, which is no argument elsewhere, is one (#44).
    #[test]
    fn instance_symbol_is_an_expression_before_a_proof() {
        let units = |sym: &str| {
            let with = format!("INSTANCE M WITH x <- {sym}");
            let mut srcs =
                ["USE Y", "HIDE Y", "USE DEF Y", "LEMMA Y", "PROPOSITION Y", "COROLLARY Y"].map(|u| format!("{with}\n{u}")).to_vec();
            srcs.extend(["<1>2. Y", "<1>. Y", "<*> Y", "<1>2. USE Y"].map(|s| format!("THEOREM Y\n<1>1. {with}\n{s}\n<1> QED")));
            srcs.push(format!("THEOREM Y\n<1>1. {with}\n<1> QED"));
            srcs.push(format!("X == LET I == {with} IN 1"));
            srcs
        };
        let parses = |src: &str| parse(&format!("---- MODULE M ----\n{src}\n====")).is_ok();
        for sym in ["-", "~", "[]", "<>", "/\\", "\\/", "SUBSET", "UNION", "DOMAIN", "ENABLED", "UNCHANGED"] {
            for src in units(sym) {
                assert!(!parses(&src), "{src}");
            }
        }
        for sym in ["\\X", "\\times", "+", "-.", "'", "\\land"] {
            for src in units(sym) {
                assert!(parses(&src), "{src}");
            }
        }
        for next in ["Y == 1", "THEOREM Y", "ASSUME Y", "VARIABLE z", "LOCAL Y == 1", ", y <- 1", "----", ""] {
            let with = |sym: &str| format!("INSTANCE M WITH x <- {sym}\n{next}");
            assert!(!parses(&with("\\X")), "{next}");
            assert!(parses(&with("-")), "{next}");
        }
    }

    /// `LOCAL` may stand before a definition in a `LET`, and in a proof step after `DEFINE` or another
    /// definition (#44).
    #[test]
    fn local_definitions_in_let_and_steps() {
        let step = |body: &str| format!("THEOREM TRUE\n<1>1. {body}\n<1> QED");
        for (src, locals) in [
            ("X == LET LOCAL Y == 1 IN Y".to_owned(), "true"),
            ("X == LET Z == 2 LOCAL f[a \\in S] == 1 LOCAL a ++ b == 1 IN Z".to_owned(), "false true true"),
            (step("DEFINE LOCAL Y == 1 Z == 2"), "true false"),
            (step("Y == 1 LOCAL Z == 2"), "false true"),
        ] {
            let m = module(&src);
            let defs: Vec<DefId> = match &m.module().units[0] {
                Unit::Def(d) => match m[m[*d].body] {
                    Expr::Let(parts, _) => m.list(parts).filter_map(|p| if let LetPart::Def(d) = m[p] { Some(d) } else { None }).collect(),
                    _ => panic!("{src}: no `LET`"),
                },
                _ => match &steps(theorems(&m)[0].proof.as_ref())[0].body {
                    StepBody::Define(defs) => defs.clone(),
                    _ => panic!("{src}: no definitions"),
                },
            };
            assert_eq!(defs.iter().map(|&d| m[d].local.to_string()).collect::<Vec<_>>().join(" "), locals, "{src}");
        }
        for bad in [
            step("LOCAL Y == 1"),
            step("DEFINE LOCAL INSTANCE M"),
            step("DEFINE Y == 1 LOCAL INSTANCE M"),
            "X == LET LOCAL INSTANCE M IN 1".to_owned(),
            "X == LET LOCAL RECURSIVE F(_) IN 1".to_owned(),
        ] {
            assert!(parse(&format!("---- MODULE M ----\n{bad}\n====")).is_err(), "{bad}");
        }
    }

    /// SANY's parser takes `[A]` and `[A, B]` with no subscript, but all of SANY 1.7.4, and so TLC, then
    /// rejects them with "Unsupported expression type". They stay errors, so they aren't in the
    /// corpus, which is compared with the parser alone (#44).
    #[test]
    fn brackets_need_a_subscript() {
        for (src, col) in [("X == [a] + 1", 10), ("X == F([a])", 11), ("X == [[a]]_v", 10), ("X == {[a]}", 10)] {
            assert_eq!(error(src), (2, col, "`[A]` needs a subscript: `[A]_vars`".to_owned(), false), "{src}");
        }
        assert!(parse("---- MODULE M ----\nX == [a, b]\n====").is_err());
    }

    /// Where definitions start is found in time that grows with the text, brackets that match nothing
    /// too: looking back to the start from each `)` took 2.6 s for 64,000, so minutes for these (#44).
    #[test]
    fn unbalanced_brackets_are_read_once() {
        for many in [") ==\n", "] ==\n", "(\n", ") == (\n"] {
            let src = format!("---- MODULE M ----\nTHEOREM TRUE\n<1>1. TRUE\n<1> QED\n{}====", many.repeat(400_000));
            assert!(parse(&src).is_err(), "{many}");
        }
    }

    /// What the generated modules of `src/print.rs` had, that SANY rejects and tlala read.
    #[test]
    fn sany_rejects_what_the_generator_found() {
        for (src, line, col, says) in [
            ("X == CASE OTHER -> 1", 2, 11, "expected an expression, found `OTHER`"),
            ("X == {f[x] \\in S : x \\in T}", 2, 18, "SANY can't read"),
            ("X == {1 \\in S : x \\in T}", 2, 15, "SANY can't read"),
            ("INSTANCE M WITH a <- -\nUSE x", 3, 1, "expected an expression, found `USE`"),
            ("INSTANCE M WITH a <- /\\\nHIDE x", 3, 1, "expected an expression, found `HIDE`"),
            ("INSTANCE M WITH a <- ~\nLEMMA x", 3, 1, "expected an expression, found `LEMMA`"),
            ("X == LET I == INSTANCE M WITH a <- - IN 1", 2, 38, "expected an expression, found `IN`"),
            ("THEOREM x\n<1> INSTANCE M WITH a <- -\n<1>1. QED", 4, 1, "expected an expression, found the step `<1>1.`"),
        ] {
            let (l, c, msg, unsupported) = error(src);
            assert_eq!((l, c, unsupported), (line, col, false), "{src}: {msg}");
            assert!(msg.starts_with(says), "{src}: {msg}");
        }
        for ok in [
            "X == {(f[x] \\in S) : x \\in T}",
            "X == {f[x] \\in S, 1}",
            "X == {p => 1 \\in S : x \\in T}",
            "INSTANCE M WITH a <- +\nUSE x",
            "INSTANCE M WITH a <- -\n----\nUSE x",
            "INSTANCE M WITH a <- -\nTHEOREM x",
        ] {
            module(ok);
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

    /// SANY finds where a definition starts from its `==`, so a function's has no other `==` before its own (#332).
    /// `sany/corpus/operators/` has these for SANY.
    #[test]
    fn no_let_defines_in_the_brackets_of_a_functions_definition() {
        for (src, line, col) in [
            ("f[i \\in LET S == {1, 2} IN S] == i", 2, 9),
            ("f[i \\in (LET S == {1} IN S)] == i", 2, 10),
            ("f[<<a, b>> \\in (LET S == {1} IN S) \\X {2}] == a", 2, 17),
            ("f[a \\in {1}, b \\in (LET S == {1} IN S)] == a", 2, 21),
            ("LOCAL f[i \\in LET S == {1} IN S] == i", 2, 15),
            ("X == LET f[i \\in LET S == {1} IN S] == i IN f", 2, 18),
            ("f[i \\in {LET g[x \\in {1}] == x IN g[1]}] == i", 2, 10),
            ("f[i \\in LET RECURSIVE A(_) A(n) == n IN {A(1)}] == i", 2, 9),
            ("f[i \\in LET I == INSTANCE N IN I!S] == i", 2, 9),
            ("THEOREM TRUE\n<1> f[i \\in LET S == {1} IN S] == i\n<1> QED", 3, 13),
            ("THEOREM TRUE\n<1> DEFINE f[i \\in LET S == {1} IN S] == i\n<1> QED", 3, 20),
        ] {
            let (l, c, msg, unsupported) = error(src);
            assert_eq!((l, c, unsupported), (line, col, false), "{src}: {msg}");
            assert!(msg.starts_with("`LET` can't define anything between the `[` and `]`"), "{src}: {msg}");
        }
        for src in [
            "f[i \\in LET RECURSIVE A(_) IN {1}] == i",
            "f[i \\in {1}] == LET S == {i} IN S\ng == LET S == 1 IN S",
            "f == [<<a, b>> \\in (LET S == {1} IN S) \\X {2} |-> a]",
            "X == {i \\in LET S == {1} IN S : TRUE}",
            "THEOREM TRUE\n<1> f[1 \\in LET S == {1} IN S]\n<1> QED",
        ] {
            module(src);
        }
    }

    /// A proof step defines operator symbols as a module does (#42).
    #[test]
    fn steps_define_operator_symbols() {
        let m = module("THEOREM TRUE\n<1> a ++ b == a\n<1> -. a == a\n<1> DEFINE a \\oplus b == a  c ^+ == c\n<1> INSTANCE M\n<1> QED");
        let names: Vec<String> = steps(theorems(&m)[0].proof.as_ref())
            .iter()
            .map(|s| match &s.body {
                StepBody::Define(defs) => defs.iter().map(|&d| m.name(m[d].name)).collect::<Vec<_>>().join(" "),
                StepBody::Instance(i) => m.text(m[*i].module).to_owned(),
                _ => String::new(),
            })
            .collect();
        assert_eq!(names, ["++", "-.", "(+) ^+", "M", ""]);
    }

    fn theorems(m: &Tree) -> Vec<&Theorem> {
        m.module().units.iter().filter_map(|u| if let Unit::Theorem(t) = u { Some(&**t) } else { None }).collect()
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
        let m = module(src);
        let ts = theorems(&m);
        assert_eq!(ts.len(), 2);
        assert_eq!(ts[0].name.map(|n| m.text(n)), Some("T"));
        let Stmt::AssumeProve(ap) = ts[0].stmt else { panic!("not ASSUME ... PROVE") };
        assert!(matches!(
            m[ap].assume[..],
            [
                Assumption::New(NewDecl { level: "CONSTANT", set: Some(_), .. }),
                Assumption::New(NewDecl { level: "VARIABLE", .. }),
                Assumption::Nested(_)
            ]
        ));
        let top = steps(ts[0].proof.as_ref());
        assert_eq!(top.iter().map(|s| m.text(s.name)).collect::<Vec<_>>(), ["<1>1.", "<1>2.", "<1>", "<1>3.", "<1>"]);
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
        ("CASE c -> 1 [] OTHER -> ", ""),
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
                let r = on_2_mib(|| parse(&src).map(|m| m.module().units.len()));
                match r {
                    Ok(_) => assert!(ok, "{open}…{close} {n} deep parsed"),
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

    mod props {
        use super::*;
        use tear_pbt::prelude::*;

        /// Either a module, or an error whose line and column are in the text of `src`, its end included.
        fn answers(src: &[u8]) -> std::result::Result<Tree, ParseError> {
            let parsed = super::super::parse(src, None);
            if let Err(e) = &parsed {
                let text = Source::new(src).text;
                let line = text.split('\n').nth(e.line.wrapping_sub(1));
                assert!(line.is_some_and(|l| (1..=l.chars().count() + 1).contains(&e.col)), "not a place in the text: {e:?}");
            }
            parsed
        }

        /// Any bytes, UTF-8 or not, as they are, as what follows a definition's `==`, and in a comment.
        #[test]
        fn any_bytes_are_a_module_or_an_error_in_them() {
            property(gens::bytes_len(0..=64), |cx, bytes: Vec<u8>| {
                let _ = answers(&bytes);
                let _ = answers(&[b"---- MODULE M ----\nX == 1 \\* ", &bytes[..], b"\n===="].concat());
                let parsed = answers(&[b"---- MODULE M ----\nX == ", &bytes[..], b"\n===="].concat());
                cx.collect(if parsed.is_err_and(|e| e.msg.contains("isn't UTF-8")) { "not UTF-8" } else { "other" });
            })
            .cover("not UTF-8", 10.0)
            .runs(1_000)
            .seed(19)
            .failure_dir("none")
            .check();
        }

        /// A part of a text, by where it starts and its length, where it goes, and whether it stays there too.
        type Edit = ((usize, usize, usize), bool);

        /// A real spec with a few parts taken out, or put in elsewhere, gets further into the parser than
        /// bytes do.
        #[test]
        fn a_spec_cut_and_pasted_is_a_module_or_an_error_in_it() {
            let specs: Vec<&str> = [
                crate::SPECS,
                &[include_str!("../sany/corpus/proofs/ProofForms.tla"), include_str!("../sany/corpus/operators/OperatorForms.tla")],
            ]
            .concat();
            let cut = || gens::tuple((gens::usize_range(0..=1 << 20), gens::usize_range(0..=40), gens::usize_range(0..=1 << 20)));
            let edits = gens::vec(gens::tuple((cut(), gens::bool())), 1..=4);
            property((gens::constant_from(specs), edits), |cx, (src, edits): (&str, Vec<Edit>)| {
                let mut chars: Vec<char> = src.chars().collect();
                for ((from, len, to), keep) in edits {
                    let from = from % (chars.len() + 1);
                    let part = chars[from..(from + len).min(chars.len())].to_vec();
                    if !keep {
                        chars.drain(from..from + part.len());
                    }
                    let to = to % (chars.len() + 1);
                    chars.splice(to..to, part);
                }
                cx.collect(if answers(chars.into_iter().collect::<String>().as_bytes()).is_ok() { "module" } else { "error" });
            })
            .cover("module", 1.0)
            .cover("error", 30.0)
            .runs(300)
            .seed(19)
            .failure_dir("none")
            .check();
        }
    }
}
