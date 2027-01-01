//! `tlala translate`: the `PlusCal` algorithm in a module's comment as TLA+, between `\* BEGIN TRANSLATION` and
//! `\* END TRANSLATION`, both of `PlusCal`'s syntaxes.
//!
//! The reference is `pcal.trans` of tla2tools 1.7.4: the same variables, actions and disjunctions, so that a check of
//! either translation generates and finds the same states. `tests/pluscal.rs` holds it to that on the algorithms of
//! `tests/pluscal/`. What it can't translate is an error that names the construct.
//!
//! An expression is not parsed here: its tokens are copied, with each variable primed or subscripted as its place
//! asks, and a junction list's lines moved with their bullets. The whole result is parsed before it is written.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::Tree;
use crate::lexer::{Source, Tok, Tokens};
use crate::print::meaning;

/// Why there is no translation.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Fail {
    /// The module has no `--algorithm` and no `--fair algorithm`.
    NoAlgorithm,
    /// The algorithm is wrong, at a line and column.
    Wrong(usize, usize, String),
    /// Something that isn't translated, by name, at a line and column.
    Unsupported(usize, usize, String),
}

type Result<T> = std::result::Result<T, Fail>;

/// How deep statements may nest, in the text and with each macro's body in place of its call. What reads and writes
/// them goes as deep, on a thread whose stack holds that many levels.
const MAX_NESTING: usize = 1_000;
const STACK: usize = 64 << 20;

/// A token of an expression, with how it stood after the one before it.
#[derive(Clone, Debug)]
struct Tk {
    tok: Tok,
    text: String,
    line: usize,
    col: usize,
    /// Whether lines can be under it: a junction list's, or one without text, where a macro's argument of several lines
    /// starts.
    bullet: bool,
    /// The first on its line.
    newline: bool,
    /// Space before it on the same line.
    space: bool,
}

impl Tk {
    fn semicolon(&self) -> bool {
        self.tok == Tok::Comma && self.text == ";"
    }
}

type Expr = Vec<Tk>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Fair {
    No,
    Weak,
    Strong,
}

/// A variable's first value: `= e`, `\in S` or none.
#[derive(Clone)]
enum Value {
    Is(Expr),
    In(Expr),
    Unset,
}

#[derive(Clone)]
struct Var {
    name: Tk,
    value: Value,
}

#[derive(Clone)]
struct Label {
    name: Tk,
    /// `:+` or `:-`.
    modifier: Option<Tok>,
}

#[derive(Clone)]
struct Stmt {
    label: Option<Label>,
    at: Tk,
    /// The line and column of the call of the macro that it is of.
    called: Option<(usize, usize)>,
    kind: Kind,
}

#[derive(Clone)]
struct Lhs {
    var: Tk,
    /// `[i]` and `.f`.
    suffix: Vec<Suffix>,
    rhs: Expr,
}

#[derive(Clone)]
enum Suffix {
    Index(Expr),
    Field(Tk),
}

#[derive(Clone)]
struct Binder {
    name: Tk,
    /// `\in` rather than `=`.
    among: bool,
    of: Expr,
}

#[derive(Clone)]
enum Kind {
    Assign(Vec<Lhs>),
    If(Expr, Vec<Stmt>, Vec<Stmt>),
    While(Expr, Vec<Stmt>),
    Either(Vec<Vec<Stmt>>),
    With(Vec<Binder>, Vec<Stmt>),
    Await(Expr),
    Assert(Expr),
    Print(Expr),
    Skip,
    Goto(Tk),
    /// A macro's call.
    Call(Tk, Vec<Expr>),
    /// `call p(e)`, and what it is followed by.
    Enter(Tk, Vec<Expr>, Then),
    Return,
}

/// Where control is after a procedure that is called has returned.
#[derive(Clone)]
enum Then {
    Next,
    /// `return` follows, and is one step with the call.
    Return,
    /// `goto` follows, and is one with it too.
    Goto(Tk),
}

struct Macro {
    name: String,
    params: Vec<String>,
    body: Vec<Stmt>,
}

/// A process, or the body of an algorithm that has none.
struct Process {
    /// `None` for the one body of an algorithm without processes.
    name: Option<Tk>,
    /// `\in` rather than `=`.
    among: bool,
    id: Expr,
    fair: Fair,
    vars: Vec<Var>,
    body: Vec<Stmt>,
    /// The procedures that it calls as it is written, not by a macro: the fairness of the process is for them too.
    called: Vec<String>,
}

struct Procedure {
    name: Tk,
    params: Vec<Var>,
    vars: Vec<Var>,
    body: Vec<Stmt>,
    called: Vec<String>,
}

impl Procedure {
    fn all_vars(&self) -> impl Iterator<Item = &Var> {
        self.params.iter().chain(&self.vars)
    }

    /// Its variables and then its parameters, as the stack has them.
    fn saved(&self) -> impl Iterator<Item = &Var> {
        self.vars.iter().chain(&self.params)
    }
}

struct Algorithm {
    fair: bool,
    vars: Vec<Var>,
    define: Option<String>,
    procedures: Vec<Procedure>,
    processes: Vec<Process>,
    /// The names that were changed, as `pcal.trans` says it.
    renamed: Vec<String>,
}

impl Algorithm {
    fn multi(&self) -> bool {
        self.processes[0].name.is_some()
    }

    fn bodies(&self) -> impl Iterator<Item = &Vec<Stmt>> {
        self.procedures.iter().map(|p| &p.body).chain(self.processes.iter().map(|p| &p.body))
    }
}

/// What fairness `PlusCal options` asks for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fairness {
    Weak,
    Strong,
    /// `wfNext`: of `Next` as a whole.
    Next,
    /// `nof`: none, whatever the algorithm says.
    No,
}

/// What a `PlusCal options` statement says that changes the translation.
struct Options {
    fairness: Option<Fairness>,
    /// Labels may be added though the algorithm has some, or has processes.
    label: bool,
    label_root: String,
    /// `noDoneDisjunct`: no `Terminating`.
    no_done: bool,
}

/// Where the algorithm starts: the byte of its `--`, the byte after `algorithm`, and whether it is `--fair`.
fn find(text: &str) -> Option<(usize, usize, bool)> {
    for (at, _) in text.match_indices("--") {
        if text[..at].ends_with('-') {
            continue;
        }
        let mut rest = &text[at + 2..];
        let fair = rest.strip_prefix("fair").is_some_and(|r| r.starts_with(char::is_whitespace));
        if fair {
            rest = rest[4..].trim_start();
        }
        if let Some(after) = rest.strip_prefix("algorithm")
            && after.starts_with(char::is_whitespace)
        {
            return Some((at, text.len() - after.len(), fair));
        }
    }
    None
}

/// The text with all that is between the module's first line and the algorithm's name blanked, lines and columns as
/// they were: what the lexer reads of it is then the algorithm.
fn uncommented(text: &str, after: usize) -> Option<String> {
    let module = text.match_indices("----").find(|(at, _)| text[*at..].trim_start_matches('-').trim_start().starts_with("MODULE"))?.0;
    let header = module + text[module..].find('\n')? + 1;
    if header > after {
        return None;
    }
    let blank: String = text[header..after].chars().map(|c| if matches!(c, '\n' | '\t') { c } else { ' ' }).collect();
    Some(format!("{}{blank}{}", &text[..header], &text[after..]))
}

struct Parser {
    t: Vec<Tk>,
    /// The byte after each token in the text that was read, and the byte it starts at.
    bytes: Vec<(usize, usize)>,
    i: usize,
    c: bool,
    /// The last `}` that closed a block of statements.
    closed: usize,
    /// How many statements the one being read is in.
    depth: usize,
    text: String,
    /// The procedures that the body being read calls.
    called: Vec<String>,
    /// Why the tokens end, if not at the text's end.
    bad: Option<(usize, usize, String)>,
}

impl Parser {
    fn new(text: String) -> Self {
        // `;` is no token of TLA+: it is read as a `,`, and told apart by what is written there.
        let source = Source::new(text.replace(';', ","));
        let text = Source::new(text).text;
        let src = text.as_str();
        let starts: Vec<usize> = std::iter::once(0).chain(src.match_indices('\n').map(|(i, _)| i + 1)).collect();
        let line_of = |at: usize| starts.partition_point(|&s| s <= at);
        let mut toks = Tokens::new(&source);
        let (mut t, mut bytes) = (Vec::<Tk>::new(), Vec::new());
        let mut end_col = 0;
        loop {
            let token = *toks.get(0);
            let from = token.at() as usize;
            let to = if token.tok == Tok::Str { token.span.to as usize + 1 } else { token.span.to as usize };
            let line = line_of(from);
            let col = token.stop as usize;
            let written = &src[from..to];
            let newline = t.last().is_some_and(|p| p.line != line);
            let space = !newline && col > end_col;
            end_col = col + written.chars().count();
            t.push(Tk { tok: token.tok, text: written.to_owned(), line, col, bullet: token.bullet, newline, space });
            bytes.push((from, to));
            if token.tok == Tok::Eof {
                break;
            }
            toks.skip(1);
        }
        let bad = toks.bad().map(|b| {
            let at = b.at as usize;
            (line_of(at), at - starts[line_of(at) - 1] + 1, b.msg)
        });
        Self { t, bytes, i: 0, c: false, closed: 0, depth: 0, text, called: Vec::new(), bad }
    }

    fn peek(&self) -> &Tk {
        &self.t[self.i]
    }

    fn nth(&self, k: usize) -> &Tk {
        &self.t[(self.i + k).min(self.t.len() - 1)]
    }

    fn is(&self, word: &str) -> bool {
        self.peek().tok == Tok::Ident && self.peek().text == word
    }

    fn next(&mut self) -> Tk {
        let t = self.t[self.i].clone();
        self.i = (self.i + 1).min(self.t.len() - 1);
        t
    }

    fn eat(&mut self, tok: Tok) -> bool {
        let is = self.peek().tok == tok;
        if is {
            self.next();
        }
        is
    }

    fn eat_word(&mut self, word: &str) -> bool {
        let is = self.is(word);
        if is {
            self.next();
        }
        is
    }

    fn error<T>(&self, expected: &str) -> Result<T> {
        if self.peek().tok == Tok::Eof
            && let Some((line, col, msg)) = &self.bad
        {
            return Err(Fail::Wrong(*line, *col, msg.clone()));
        }
        let t = self.peek();
        let found = if t.tok == Tok::Eof { "the end of the file".to_owned() } else { format!("`{}`", t.text) };
        Err(wrong(t, format!("expected {expected}, found {found}")))
    }

    fn expect(&mut self, tok: Tok) -> Result<Tk> {
        if self.peek().tok == tok { Ok(self.next()) } else { self.error(&format!("`{}`", tok.text())) }
    }

    fn word(&mut self, word: &str) -> Result<()> {
        if self.eat_word(word) { Ok(()) } else { self.error(&format!("`{word}`")) }
    }

    fn name(&mut self) -> Result<Tk> {
        if self.peek().tok == Tok::Ident { Ok(self.next()) } else { self.error("a name") }
    }

    /// An expression: all up to what ends it, which `PlusCal`'s words and `;`, `:=`, `||`, a `,` that no quantifier
    /// waits for and an unmatched bracket do.
    fn expr(&mut self) -> Result<Expr> {
        let from = self.i;
        let mut depth = 0usize;
        let mut quantifiers = 0usize;
        loop {
            let t = self.peek();
            match t.tok {
                Tok::Eof | Tok::End => break,
                Tok::LParen | Tok::LBracket | Tok::LBrace | Tok::LAngle => depth += 1,
                Tok::RParen | Tok::RBracket | Tok::RBrace | Tok::RAngle => {
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                }
                _ if depth == 0 && t.semicolon() => break,
                Tok::ColonEq | Tok::BarBar if depth == 0 => break,
                Tok::Comma if depth == 0 && quantifiers == 0 => break,
                Tok::Forall | Tok::Exists | Tok::Choose if depth == 0 => quantifiers += 1,
                Tok::Colon if depth == 0 => quantifiers = quantifiers.saturating_sub(1),
                Tok::Ident
                    if depth == 0
                        && matches!(
                            t.text.as_str(),
                            "then" | "do" | "end" | "else" | "elsif" | "or" | "begin" | "variable" | "variables"
                        ) =>
                {
                    break;
                }
                _ => {}
            }
            self.next();
        }
        if self.i == from {
            return self.error("an expression");
        }
        let mut expr = self.t[from..self.i].to_vec();
        expr[0].newline = false;
        expr[0].space = false;
        Ok(expr)
    }

    fn semicolons(&mut self) -> bool {
        let mut any = false;
        while self.peek().semicolon() {
            self.next();
            any = true;
        }
        any
    }

    /// The declarations after `variables`.
    fn vars(&mut self) -> Result<Vec<Var>> {
        let mut vars = Vec::new();
        if !self.eat_word("variables") && !self.eat_word("variable") {
            return Ok(vars);
        }
        loop {
            let name = self.name()?;
            let value = if self.eat(Tok::Eq) {
                Value::Is(self.expr()?)
            } else if self.eat(Tok::In) {
                Value::In(self.expr()?)
            } else {
                Value::Unset
            };
            vars.push(Var { name, value });
            let separated = self.peek().tok == Tok::Comma;
            if separated && !self.peek().semicolon() {
                self.next();
            }
            self.semicolons();
            let section = matches!(self.peek().text.as_str(), "define" | "macro" | "procedure" | "begin" | "process" | "fair");
            if self.peek().tok != Tok::Ident || section {
                return Ok(vars);
            }
            if !separated {
                return self.error("`,` or `;`");
            }
        }
    }

    fn algorithm(&mut self, fair: bool) -> Result<Algorithm> {
        // What the lexer read before the algorithm is the module's first line.
        self.i = self.t.iter().position(|t| t.tok == Tok::Dashes).map_or(0, |at| at + 1);
        self.name()?;
        self.c = self.eat(Tok::LBrace);
        if self.is("options") {
            return Err(wrong(self.peek(), "`options` can't be in the algorithm: `PlusCal options (...)` can be before it".into()));
        }
        let vars = self.vars()?;
        let define = self.define()?;
        let mut macros: Vec<Macro> = Vec::new();
        while self.is("macro") {
            let m = self.macro_(&macros)?;
            macros.push(m);
        }
        let mut procedures = Vec::new();
        while self.is("procedure") {
            procedures.push(self.procedure()?);
        }
        let mut processes = Vec::new();
        while self.is("fair") || self.is("process") {
            processes.push(self.process()?);
        }
        if processes.is_empty() {
            let body = if self.c {
                self.expect(Tok::LBrace)?;
                let body = self.stmts()?;
                self.expect(Tok::RBrace)?;
                body
            } else {
                self.word("begin")?;
                self.stmts()?
            };
            let (id, vars, called) = (Vec::new(), Vec::new(), Vec::new());
            processes.push(Process { name: None, among: false, id, fair: Fair::No, vars, body, called });
        }
        self.semicolons();
        if self.c {
            self.expect(Tok::RBrace)?;
        } else {
            self.word("end")?;
            self.word("algorithm")?;
        }
        let bodies = procedures.iter_mut().map(|p| &mut p.body).chain(processes.iter_mut().map(|p| &mut p.body));
        for body in bodies {
            *body = expand(std::mem::take(body), &macros)?;
            shallow(body, MAX_NESTING)?;
        }
        Ok(Algorithm { fair, vars, define, procedures, processes, renamed: Vec::new() })
    }

    fn procedure(&mut self) -> Result<Procedure> {
        self.word("procedure")?;
        let name = self.name()?;
        self.expect(Tok::LParen)?;
        let mut params = Vec::new();
        while !self.eat(Tok::RParen) {
            let name = self.name()?;
            let value = if self.eat(Tok::Eq) { Value::Is(self.expr()?) } else { Value::Unset };
            params.push(Var { name, value });
            if !self.eat(Tok::Comma) && self.peek().tok != Tok::RParen {
                return self.error("`,` or `)`");
            }
        }
        let vars = self.vars()?;
        if let Some(v) = vars.iter().find(|v| matches!(v.value, Value::In(_))) {
            return Err(wrong(&v.name, "a variable of a procedure can't be declared with `\\in`".into()));
        }
        self.called.clear();
        let body = self.block("procedure")?;
        Ok(Procedure { name, params, vars, body, called: std::mem::take(&mut self.called) })
    }

    /// The statements of a macro, a procedure or a process, in what each syntax has around them.
    fn block(&mut self, of: &str) -> Result<Vec<Stmt>> {
        let body = if self.c {
            self.expect(Tok::LBrace)?;
            let body = self.stmts()?;
            self.expect(Tok::RBrace)?;
            body
        } else {
            self.word("begin")?;
            let body = self.stmts()?;
            self.end(of)?;
            body
        };
        self.semicolons();
        Ok(body)
    }

    /// The definitions of `define`, as they are written.
    fn define(&mut self) -> Result<Option<String>> {
        if !self.eat_word("define") {
            return Ok(None);
        }
        if self.c {
            self.expect(Tok::LBrace)?;
        }
        let from = self.i;
        let mut depth = 0usize;
        loop {
            match self.peek().tok {
                Tok::Eof => return self.error("the end of `define`"),
                Tok::RBrace if self.c && depth == 0 => break,
                Tok::LBrace => depth += 1,
                Tok::RBrace => depth = depth.saturating_sub(1),
                Tok::Ident if !self.c && self.is("end") && self.nth(1).text == "define" => break,
                _ => {}
            }
            self.next();
        }
        if self.i == from {
            return self.error("a definition");
        }
        // As written, at the column it was written at: its junction lists stay as they are.
        let text = format!("{}{}", " ".repeat(self.t[from].col - 1), &self.text[self.bytes[from].0..self.bytes[self.i - 1].1]);
        if self.c {
            self.expect(Tok::RBrace)?;
        } else {
            self.word("end")?;
            self.word("define")?;
        }
        self.semicolons();
        Ok(Some(text))
    }

    fn macro_(&mut self, before: &[Macro]) -> Result<Macro> {
        self.word("macro")?;
        let name = self.name()?;
        self.expect(Tok::LParen)?;
        let mut params = Vec::new();
        while !self.eat(Tok::RParen) {
            params.push(self.name()?.text);
            if !self.eat(Tok::Comma) && self.peek().tok != Tok::RParen {
                return self.error("`,` or `)`");
            }
        }
        let body = self.block("macro")?;
        no_labels(&body, "a macro")?;
        if let Some(s) = find_stmt(&body, &|k| matches!(k, Kind::While(..))) {
            return Err(wrong(&s.at, "a macro can't have a `while`".into()));
        }
        let body = expand(body, before)?;
        shallow(&body, MAX_NESTING)?;
        Ok(Macro { name: name.text, params, body })
    }

    fn process(&mut self) -> Result<Process> {
        let fair = if self.eat_word("fair") { if self.eat(Tok::Plus) { Fair::Strong } else { Fair::Weak } } else { Fair::No };
        self.word("process")?;
        let parenthesized = self.eat(Tok::LParen);
        let name = self.name()?;
        let among = self.peek().tok == Tok::In;
        if !self.eat(Tok::In) && !self.eat(Tok::Eq) {
            return self.error("`=` or `\\in`");
        }
        let id = self.expr()?;
        if parenthesized {
            self.expect(Tok::RParen)?;
        }
        let vars = self.vars()?;
        self.called.clear();
        let body = self.block("process")?;
        Ok(Process { name: Some(name), among, id, fair, vars, body, called: std::mem::take(&mut self.called) })
    }

    fn closes(&self) -> bool {
        matches!(self.peek().tok, Tok::RBrace | Tok::Eof) || (!self.c && ["end", "else", "elsif", "or"].iter().any(|w| self.is(w)))
    }

    fn stmts(&mut self) -> Result<Vec<Stmt>> {
        let mut all = Vec::new();
        while !self.closes() {
            all.append(&mut self.stmt()?);
            // In the C syntax the `}` of a block ends a statement as `;` does.
            let block = self.c && self.closed + 1 == self.i;
            if !self.semicolons() && !block && !self.closes() {
                return self.error("`;`");
            }
        }
        if all.is_empty() {
            return self.error("a statement");
        }
        Ok(all)
    }

    /// Runs `f` a statement deeper, or fails if that is past [`MAX_NESTING`].
    fn deeper<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.depth == MAX_NESTING {
            return Err(too_deep(self.peek()));
        }
        self.depth += 1;
        let done = f(self);
        self.depth -= 1;
        done
    }

    /// Whether a `;` and then `word` come next, which the C syntax reads as `word` alone; takes the `;` if so.
    fn semicolon_before(&mut self, word: &str) -> bool {
        let is = self.c && self.peek().semicolon() && self.nth(1).text == word && self.nth(2).tok != Tok::ColonEq;
        if is {
            self.next();
        }
        is
    }

    /// A statement, or in the C syntax the statements of a block.
    fn stmt(&mut self) -> Result<Vec<Stmt>> {
        self.deeper(Self::statement)
    }

    fn statement(&mut self) -> Result<Vec<Stmt>> {
        let mut label = None;
        if self.peek().tok == Tok::Ident && self.nth(1).tok == Tok::Colon {
            let name = self.next();
            self.next();
            let modifier = matches!(self.peek().tok, Tok::Plus | Tok::Minus).then(|| self.next().tok);
            label = Some(Label { name, modifier });
        }
        if self.c && self.peek().tok == Tok::LBrace {
            self.next();
            let mut block = self.stmts()?;
            self.closed = self.i;
            self.expect(Tok::RBrace)?;
            if let Some(label) = label {
                if let Some(other) = &block[0].label {
                    return Err(wrong(&other.name, "a statement with two labels".into()));
                }
                block[0].label = Some(label);
            }
            return Ok(block);
        }
        let at = self.peek().clone();
        let kind = self.kind()?;
        Ok(vec![Stmt { label, at, called: None, kind }])
    }

    fn kind(&mut self) -> Result<Kind> {
        if self.peek().tok != Tok::Ident {
            return self.error("a statement");
        }
        // A variable may have a statement's word for its name.
        if self.nth(1).tok == Tok::ColonEq {
            return self.assign();
        }
        let word = self.peek().text.clone();
        match word.as_str() {
            "if" => {
                self.next();
                self.if_()
            }
            "while" => {
                self.next();
                let (cond, body) = if self.c {
                    (self.parenthesized()?, self.stmt()?)
                } else {
                    let cond = self.expr()?;
                    self.word("do")?;
                    let body = self.stmts()?;
                    self.end("while")?;
                    (cond, body)
                };
                Ok(Kind::While(cond, body))
            }
            "either" => {
                self.next();
                let mut arms = Vec::new();
                loop {
                    arms.push(if self.c { self.stmt()? } else { self.stmts()? });
                    self.semicolon_before("or");
                    if !self.eat_word("or") {
                        break;
                    }
                }
                if !self.c {
                    self.end("either")?;
                }
                Ok(Kind::Either(arms))
            }
            "with" => {
                self.next();
                self.with()
            }
            "await" | "when" => {
                self.next();
                Ok(Kind::Await(self.expr()?))
            }
            "assert" => {
                self.next();
                Ok(Kind::Assert(self.expr()?))
            }
            "print" => {
                self.next();
                Ok(Kind::Print(self.expr()?))
            }
            "skip" => {
                self.next();
                Ok(Kind::Skip)
            }
            "goto" => {
                self.next();
                Ok(Kind::Goto(self.name()?))
            }
            "call" => {
                self.next();
                let name = self.name()?;
                let args = self.args()?;
                if !self.called.contains(&name.text) {
                    self.called.push(name.text.clone());
                }
                let semicolon = usize::from(self.peek().semicolon());
                let then = self.nth(semicolon);
                let (tok, then) = (then.tok, then.text.clone());
                if tok != Tok::Ident || !matches!(then.as_str(), "return" | "goto") || self.nth(semicolon + 1).tok == Tok::ColonEq {
                    return Ok(Kind::Enter(name, args, Then::Next));
                }
                self.i += semicolon + 1;
                let then = if then == "goto" { Then::Goto(self.name()?) } else { Then::Return };
                Ok(Kind::Enter(name, args, then))
            }
            "return" => {
                self.next();
                Ok(Kind::Return)
            }
            _ if self.nth(1).tok == Tok::LParen => {
                let name = self.next();
                Ok(Kind::Call(name, self.args()?))
            }
            _ => self.assign(),
        }
    }

    /// The arguments of a call, in their parentheses.
    fn args(&mut self) -> Result<Vec<Expr>> {
        self.expect(Tok::LParen)?;
        let mut args = Vec::new();
        while !self.eat(Tok::RParen) {
            args.push(self.expr()?);
            if !self.eat(Tok::Comma) && self.peek().tok != Tok::RParen {
                return self.error("`,` or `)`");
            }
        }
        Ok(args)
    }

    fn end(&mut self, what: &str) -> Result<()> {
        self.word("end")?;
        self.word(what)
    }

    fn parenthesized(&mut self) -> Result<Expr> {
        self.expect(Tok::LParen)?;
        let e = self.expr()?;
        self.expect(Tok::RParen)?;
        Ok(e)
    }

    /// An `if` after its word, or an `elsif`.
    fn if_(&mut self) -> Result<Kind> {
        if self.c {
            let cond = self.parenthesized()?;
            let then = self.stmt()?;
            // The `;` after `then`'s statement may stand before the `else`, as in C.
            self.semicolon_before("else");
            let other = if self.eat_word("else") { self.stmt()? } else { Vec::new() };
            return Ok(Kind::If(cond, then, other));
        }
        let cond = self.expr()?;
        self.word("then")?;
        let then = self.stmts()?;
        let at = self.peek().clone();
        let other = if self.eat_word("elsif") {
            let kind = self.deeper(Self::if_)?;
            return Ok(Kind::If(cond, then, vec![Stmt { label: None, at, called: None, kind }]));
        } else if self.eat_word("else") {
            self.stmts()?
        } else {
            Vec::new()
        };
        self.end("if")?;
        Ok(Kind::If(cond, then, other))
    }

    fn with(&mut self) -> Result<Kind> {
        let parenthesized = self.c && self.eat(Tok::LParen);
        if self.c && !parenthesized {
            return self.error("`(`");
        }
        let mut binders = Vec::new();
        loop {
            let name = self.name()?;
            let among = self.peek().tok == Tok::In;
            if !self.eat(Tok::In) && !self.eat(Tok::Eq) {
                return self.error("`=` or `\\in`");
            }
            binders.push(Binder { name, among, of: self.expr()? });
            let separated = self.peek().tok == Tok::Comma;
            if separated && !self.peek().semicolon() {
                self.next();
            }
            self.semicolons();
            if !separated || self.peek().tok != Tok::Ident || self.is("do") {
                break;
            }
        }
        let body = if parenthesized {
            self.expect(Tok::RParen)?;
            self.stmt()?
        } else {
            self.word("do")?;
            let body = self.stmts()?;
            self.end("with")?;
            body
        };
        no_labels(&body, "`with`")?;
        if let Some(s) = find_stmt(&body, &|k| matches!(k, Kind::While(..))) {
            return Err(wrong(&s.at, "a `with` can't have a `while`".into()));
        }
        Ok(Kind::With(binders, body))
    }

    fn assign(&mut self) -> Result<Kind> {
        let mut all = Vec::new();
        loop {
            let var = self.name()?;
            let mut suffix = Vec::new();
            loop {
                if self.eat(Tok::LBracket) {
                    // `x[i, j]` is `x[<<i, j>>]`, and stays as written.
                    let mut index = self.expr()?;
                    while self.peek().tok == Tok::Comma {
                        index.push(self.next());
                        index.extend(self.expr()?.into_iter().map(|t| Tk { space: true, ..t }));
                    }
                    self.expect(Tok::RBracket)?;
                    suffix.push(Suffix::Index(index));
                } else if self.eat(Tok::Dot) {
                    suffix.push(Suffix::Field(self.next()));
                } else {
                    break;
                }
            }
            self.expect(Tok::ColonEq)?;
            all.push(Lhs { var, suffix, rhs: self.expr()? });
            if !self.eat(Tok::BarBar) {
                return Ok(Kind::Assign(all));
            }
        }
    }
}

fn wrong(at: &Tk, msg: String) -> Fail {
    Fail::Wrong(at.line, at.col, msg)
}

fn twice(at: &Tk, name: &str) -> Fail {
    wrong(at, format!("a label is missing here: `{name}` is assigned twice in one step"))
}

fn outside(at: &Tk) -> Fail {
    wrong(at, "a `return` that isn't in a procedure".into())
}

/// A token that isn't in the text.
fn word(tok: Tok, text: &str) -> Tk {
    Tk { tok, text: text.to_owned(), line: 0, col: 0, bullet: false, newline: false, space: false }
}

/// The label that a body, which starts with one, starts with.
fn first_label(body: &[Stmt]) -> &str {
    body[0].label.as_ref().map_or("", |l| l.name.text.as_str())
}

/// The lists of statements inside one.
fn inner(kind: &Kind) -> Vec<&[Stmt]> {
    match kind {
        Kind::If(_, a, b) => vec![a, b],
        Kind::While(_, body) | Kind::With(_, body) => vec![body],
        Kind::Either(arms) => arms.iter().map(Vec::as_slice).collect(),
        _ => Vec::new(),
    }
}

fn too_deep(at: &Tk) -> Fail {
    wrong(at, format!("statements nest more than {MAX_NESTING} deep"))
}

/// Fails at the first statement that has more than `left` around it and itself.
fn shallow(stmts: &[Stmt], left: usize) -> Result<()> {
    for s in stmts {
        let Some(left) = left.checked_sub(1) else { return Err(too_deep(&s.at)) };
        for list in inner(&s.kind) {
            shallow(list, left)?;
        }
    }
    Ok(())
}

fn find_stmt<'a>(stmts: &'a [Stmt], is: &dyn Fn(&Kind) -> bool) -> Option<&'a Stmt> {
    stmts.iter().find_map(|s| if is(&s.kind) { Some(s) } else { inner(&s.kind).into_iter().find_map(|l| find_stmt(l, is)) })
}

fn labels<'a>(stmts: &'a [Stmt], out: &mut Vec<&'a Label>) {
    for s in stmts {
        out.extend(&s.label);
        for list in inner(&s.kind) {
            labels(list, out);
        }
    }
}

fn no_labels(stmts: &[Stmt], inside: &str) -> Result<()> {
    let mut all = Vec::new();
    labels(stmts, &mut all);
    match all.first() {
        Some(l) => Err(wrong(&l.name, format!("a label can't be inside {inside}"))),
        None => Ok(()),
    }
}

/// Whether control can leave the statement for a label: the statement after it then needs one.
fn jumps(s: &Stmt) -> bool {
    matches!(s.kind, Kind::Goto(_) | Kind::While(..) | Kind::Enter(..) | Kind::Return)
        || inner(&s.kind).into_iter().any(|list| list.iter().any(|s| s.label.is_some() || jumps(s)))
}

/// Whether the name at `i` is a record's field there, and so not a variable.
fn is_field(e: &[Tk], i: usize) -> bool {
    let before = i.checked_sub(1).map(|j| e[j].tok);
    if before == Some(Tok::Dot) {
        return true;
    }
    if !matches!(before, Some(Tok::LBracket | Tok::Comma)) || !matches!(e.get(i + 1).map(|t| t.tok), Some(Tok::MapsTo | Tok::Colon)) {
        return false;
    }
    let mut open = Vec::new();
    for t in &e[..i] {
        match t.tok {
            Tok::LParen | Tok::LBracket | Tok::LBrace | Tok::LAngle => open.push(t.tok),
            Tok::RParen | Tok::RBracket | Tok::RBrace | Tok::RAngle => drop(open.pop()),
            _ => {}
        }
    }
    open.last() == Some(&Tok::LBracket)
}

/// An expression with each name that `of` has an answer for replaced by it.
fn substitute(e: &[Tk], of: &dyn Fn(&str) -> Option<Expr>) -> Expr {
    let mut out = Vec::new();
    // Right of every column of the expression: where the lines of a list that is put in are.
    let mut right = e.iter().map(|t| t.col).max().unwrap_or(0) + 1;
    for (i, t) in e.iter().enumerate() {
        let new = if t.tok == Tok::Ident && !is_field(e, i) { of(&t.text) } else { None };
        let Some(mut new) = new else {
            out.push(t.clone());
            continue;
        };
        let lines = new.iter().any(|a| a.newline);
        let listed = lines && new.iter().any(|a| a.bullet);
        if listed {
            // Its lines keep their columns, in brackets that they are under wherever those come to stand.
            let left = new.iter().skip(1).filter(|a| a.newline).map(|a| a.col).fold(new[0].col, usize::min);
            for a in &mut new {
                a.col = a.col - left + right + 1;
            }
            new[0].newline = true;
        } else {
            for a in &mut new {
                a.space |= a.newline;
                a.newline = false;
                // On one line and in parentheses, it has no bullet that a line of what is around it could be under.
                a.bullet = false;
            }
        }
        if new.len() > 1 {
            let paren = |tok: Tok| Tk { tok, text: tok.text().to_owned(), newline: false, space: false, bullet: false, ..t.clone() };
            new.insert(0, paren(Tok::LParen));
            new.push(paren(Tok::RParen));
        }
        (new[0].newline, new[0].space, new[0].col) = (t.newline, t.space, t.col);
        if listed {
            new.insert(1, Tk { tok: Tok::Num, text: String::new(), col: right, newline: false, space: false, bullet: true, ..t.clone() });
            right = new.iter().map(|a| a.col).max().unwrap_or(right) + 1;
        }
        out.append(&mut new);
    }
    out
}

/// The statements with each macro's call replaced by its body.
fn expand(stmts: Vec<Stmt>, macros: &[Macro]) -> Result<Vec<Stmt>> {
    let mut out = Vec::new();
    for s in stmts {
        let Stmt { label, at, called, kind } = s;
        let list = |l: Vec<Stmt>| expand(l, macros);
        let kind = match kind {
            Kind::Call(name, args) => {
                let Some(m) = macros.iter().find(|m| m.name == name.text) else {
                    return Err(wrong(&name, format!("there is no macro `{}` before this", name.text)));
                };
                if m.params.len() != args.len() {
                    return Err(wrong(&name, format!("`{}` takes {} arguments, not {}", m.name, m.params.len(), args.len())));
                }
                let of: BTreeMap<&str, &Expr> = m.params.iter().map(String::as_str).zip(&args).collect();
                let mut body = m.body.iter().map(|s| instance(s, &of, (at.line, at.col))).collect::<Result<Vec<_>>>()?;
                body[0].label = label;
                out.append(&mut body);
                continue;
            }
            Kind::If(c, a, b) => Kind::If(c, list(a)?, list(b)?),
            Kind::While(c, b) => Kind::While(c, list(b)?),
            Kind::With(x, b) => Kind::With(x, list(b)?),
            Kind::Either(arms) => Kind::Either(arms.into_iter().map(list).collect::<Result<_>>()?),
            other => other,
        };
        out.push(Stmt { label, at, called, kind });
    }
    Ok(out)
}

/// A statement of a macro's body with the arguments of the call at `call` for the macro's parameters.
fn instance(s: &Stmt, of: &BTreeMap<&str, &Expr>, call: (usize, usize)) -> Result<Stmt> {
    let put = |expr: &Expr| substitute(expr, &|name| of.get(name).map(|&arg| arg.clone()));
    let list = |all: &[Stmt]| all.iter().map(|one| instance(one, of, call)).collect::<Result<Vec<_>>>();
    let kind = match &s.kind {
        Kind::Assign(all) => Kind::Assign(
            all.iter()
                .map(|l| {
                    let mut suffix = l
                        .suffix
                        .iter()
                        .map(|x| {
                            Ok(match x {
                                Suffix::Index(i) => Suffix::Index(put(i)),
                                Suffix::Field(f) => Suffix::Field(f.clone()),
                            })
                        })
                        .collect::<Result<Vec<_>>>()?;
                    let mut var = l.var.clone();
                    if let Some(&arg) = of.get(l.var.text.as_str()) {
                        let mut p = Parser {
                            t: arg.clone(),
                            bytes: Vec::new(),
                            i: 0,
                            c: false,
                            closed: 0,
                            depth: 0,
                            text: String::new(),
                            called: Vec::new(),
                            bad: None,
                        };
                        p.t.push(Tk { tok: Tok::ColonEq, text: ":=".into(), ..var.clone() });
                        p.t.push(Tk { tok: Tok::Num, text: "0".into(), ..var.clone() });
                        p.t.push(Tk { tok: Tok::Eof, text: String::new(), ..var.clone() });
                        let Ok(Kind::Assign(mut given)) = p.assign() else {
                            return Err(wrong(&l.var, format!("`{}` is assigned to, so its argument must be a variable", l.var.text)));
                        };
                        let given = given.remove(0);
                        var = given.var;
                        suffix.splice(0..0, given.suffix);
                    }
                    Ok(Lhs { var, suffix, rhs: put(&l.rhs) })
                })
                .collect::<Result<_>>()?,
        ),
        Kind::If(cond, then, other) => Kind::If(put(cond), list(then)?, list(other)?),
        Kind::While(cond, body) => Kind::While(put(cond), list(body)?),
        Kind::With(binders, body) => Kind::With(
            binders.iter().map(|b| Ok(Binder { name: b.name.clone(), among: b.among, of: put(&b.of) })).collect::<Result<_>>()?,
            list(body)?,
        ),
        Kind::Either(arms) => Kind::Either(arms.iter().map(|a| list(a)).collect::<Result<_>>()?),
        Kind::Await(cond) => Kind::Await(put(cond)),
        Kind::Assert(cond) => Kind::Assert(put(cond)),
        Kind::Print(what) => Kind::Print(put(what)),
        Kind::Skip => Kind::Skip,
        Kind::Goto(l) => Kind::Goto(l.clone()),
        Kind::Enter(_, _, Then::Return) => {
            return Err(wrong(&s.at, "a `call` with a `return` after it can't be in a macro".into()));
        }
        Kind::Enter(name, args, then) => Kind::Enter(name.clone(), args.iter().map(&put).collect(), then.clone()),
        Kind::Return => Kind::Return,
        Kind::Call(..) => return Err(wrong(&s.at, "a macro call that isn't expanded".into())),
    };
    Ok(Stmt { label: s.label.clone(), at: s.at.clone(), called: Some(call), kind })
}

/// What an action does, in order.
enum Step<'a> {
    /// A statement without statements in it.
    Do(&'a Stmt),
    With(&'a [Binder], Vec<Step<'a>>),
    If(&'a Expr, Vec<Step<'a>>, Vec<Step<'a>>),
    Either(Vec<Vec<Step<'a>>>),
    /// What an `if` without an `else` does otherwise.
    Nothing,
    /// To a label, from the statement at this place.
    Goto(&'a str, &'a Tk),
    /// A `call`, and the label that control is at after it.
    Enter(&'a Stmt, &'a str),
    Return(&'a Tk),
}

struct Action<'a> {
    label: &'a Label,
    steps: Vec<Step<'a>>,
}

/// The actions still to cut: the label, the statements from it on, and where control is after them.
struct Left<'a> {
    label: &'a Label,
    stmts: &'a [Stmt],
    next: &'a str,
}

/// What a list of statements comes to.
#[derive(Default)]
struct Part<'a> {
    steps: Vec<Step<'a>>,
    /// The actions inside its statements.
    inside: Vec<Left<'a>>,
    /// The list from its next label on.
    rest: Option<Left<'a>>,
}

/// The actions of a body, cut at the labels, as `PlusCal`'s rules say where labels must be. They are in the order that
/// `pcal.trans` has them in, and so has `Next` them. Control is at `next` after the body.
fn cut<'a>(body: &'a [Stmt], next: &'a str) -> Result<Vec<Action<'a>>> {
    let mut actions = Vec::new();
    let mut left = vec![labeled(body, next)?];
    while let Some(Left { label, stmts, next }) = left.pop() {
        let part = steps(stmts, Some(next), true)?;
        actions.push(Action { label, steps: part.steps });
        left.extend(part.rest);
        left.extend(part.inside.into_iter().rev());
    }
    Ok(actions)
}

/// The action of the statements from a labeled one, after which control is at `next`.
fn labeled<'a>(stmts: &'a [Stmt], next: &'a str) -> Result<Left<'a>> {
    match &stmts[0].label {
        Some(label) => Ok(Left { label, stmts, next }),
        None => Err(wrong(&stmts[0].at, "a label is missing here".into())),
    }
}

/// The steps of a list up to its next label, its first statement's too unless the list is an action's `own`. With `next`,
/// each way through them ends at a label.
fn steps<'a>(stmts: &'a [Stmt], next: Option<&'a str>, own: bool) -> Result<Part<'a>> {
    let mut out = Part::default();
    for (i, s) in stmts.iter().enumerate() {
        if (i > 0 || !own)
            && let Some(label) = &s.label
        {
            out.steps.push(Step::Goto(&label.name.text, &s.at));
            out.rest = Some(labeled(&stmts[i..], next.unwrap_or_default())?);
            return Ok(out);
        }
        let rest = &stmts[i + 1..];
        // Where control is after this statement, if it goes to a label from inside it.
        let after = rest.first().and_then(|r| r.label.as_ref()).map(|l| l.name.text.as_str()).or(if rest.is_empty() { next } else { None });
        let jumps = jumps(s);
        let to = if jumps { after } else { None };
        match &s.kind {
            Kind::While(cond, body) => {
                let Some(label) = s.label.as_ref().filter(|_| i == 0) else {
                    return Err(wrong(&s.at, "a label is missing here: a `while` needs one".into()));
                };
                let body = steps(body, Some(&label.name.text), false)?;
                let other = steps(rest, next, false)?;
                out.inside.extend(body.rest);
                out.inside.extend(body.inside);
                out.rest = other.rest;
                // Nothing comes after a loop for ever: what stands there up to the next label is left out.
                if matches!(&cond[..], [t] if t.tok == Tok::True) {
                    out.steps.extend(body.steps);
                } else {
                    out.inside.extend(other.inside);
                    let ends = if rest.is_empty() { next.map(|to| Step::Goto(to, &s.at)).into_iter().collect() } else { other.steps };
                    out.steps.push(Step::If(cond, body.steps, ends));
                }
                return Ok(out);
            }
            Kind::Goto(label) => out.steps.push(Step::Goto(&label.text, &s.at)),
            Kind::Enter(_, _, Then::Goto(label)) => out.steps.push(Step::Enter(s, &label.text)),
            Kind::Enter(..) => out.steps.push(Step::Enter(s, to.unwrap_or_default())),
            Kind::Return => out.steps.push(Step::Return(&s.at)),
            Kind::If(cond, a, b) => {
                let a = steps(a, to, false)?;
                let mut b = if b.is_empty() { Part::default() } else { steps(b, to, false)? };
                if b.steps.is_empty() {
                    b.steps.push(to.map_or(Step::Nothing, |to| Step::Goto(to, &s.at)));
                }
                out.steps.push(Step::If(cond, a.steps, b.steps));
                out.inside.extend(a.rest.into_iter().chain(b.rest).chain(a.inside).chain(b.inside));
            }
            Kind::Either(arms) => {
                let mut all = Vec::new();
                for arm in arms {
                    let arm = steps(arm, to, false)?;
                    all.push(arm.steps);
                    out.inside.extend(arm.inside.into_iter().chain(arm.rest));
                }
                out.steps.push(Step::Either(all));
            }
            Kind::With(binders, body) => out.steps.push(Step::With(binders, steps(body, to, false)?.steps)),
            _ => out.steps.push(Step::Do(s)),
        }
        if jumps {
            if !rest.is_empty() {
                out.rest = Some(labeled(rest, next.unwrap_or_default())?);
            }
            return Ok(out);
        }
    }
    let at = stmts.last().map(|s| &s.at);
    out.steps.extend(next.zip(at).map(|(to, at)| Step::Goto(to, at)));
    Ok(out)
}

/// Lines of TLA+ that belong together, relative to where the first starts.
type Doc = Vec<String>;

/// `head` with the doc after it, its other lines under where it starts.
fn after(head: &str, mut doc: Doc) -> Doc {
    let pad = " ".repeat(head.chars().count());
    for (i, line) in doc.iter_mut().enumerate() {
        line.insert_str(0, if i == 0 { head } else { &pad });
    }
    doc
}

fn list(bullet: &str, mut items: Vec<Doc>) -> Doc {
    if items.len() == 1 {
        return items.remove(0);
    }
    items.into_iter().flat_map(|item| after(bullet, item)).collect()
}

fn conj(items: Vec<Doc>) -> Doc {
    if items.is_empty() {
        return vec!["TRUE".into()];
    }
    list("/\\ ", items)
}

/// An expression's lines: each that starts with a bullet stays under the bullet it was under, and the others move with
/// the nearest bullet at or left of them. The leftmost line is at column 0 if there are bullets, as a line left of a
/// bullet ends its list; else the first line is.
fn layout(e: &[Tk]) -> Doc {
    let listed = e.iter().any(|t| t.bullet);
    let starts = e.iter().skip(1).filter(|t| listed && t.newline).map(|t| t.col);
    let left = starts.fold(e[0].col, usize::min);
    let mut lines = vec![" ".repeat(e[0].col - left)];
    // The column of each bullet whose list may still go on, as written and as it is now.
    let mut bullets: Vec<(usize, usize)> = Vec::new();
    for t in e {
        if t.newline {
            bullets.retain(|b| b.0 <= t.col);
            let col = match bullets.iter().max_by_key(|b| b.0) {
                Some(&(was, is)) => is + (t.col - was),
                None if listed => t.col - left,
                None => t.col.saturating_sub(left).max(1),
            };
            lines.push(" ".repeat(col));
        }
        let line = lines.last_mut().expect("there is a line from the start");
        if t.space {
            line.push(' ');
        }
        if t.bullet {
            bullets.push((t.col, line.chars().count()));
        }
        line.push_str(&t.text);
    }
    lines
}

/// An expression as an operand of whatever is around it.
fn operand(e: &[Tk]) -> Doc {
    let doc = layout(e);
    if e.len() == 1 {
        return doc;
    }
    let mut doc = after("(", doc);
    doc.last_mut().expect("an expression has a line").push(')');
    doc
}

/// `a` with `b`, which has a line, right after its last line.
fn join(mut a: Doc, b: Doc) -> Doc {
    let last = a.pop().unwrap_or_default();
    a.extend(after(&last, b));
    a
}

fn text(s: &str) -> Doc {
    vec![s.to_owned()]
}

/// What the names of an action's expressions are.
#[derive(Clone)]
struct Names<'a> {
    /// Every variable, in the order of `vars`.
    all: &'a [String],
    /// The variables that have a value for each process: the locals of a set of processes and, if there are
    /// processes, what the procedures declare.
    locals: &'a BTreeSet<&'a str>,
    /// What `locals`, `pc` and `stack` are subscripted with: `self`, in the actions of a process declared with `=` its
    /// value, and without processes nothing.
    who: Option<String>,
    /// Whether it is a process declared with `=`, where `self` has no meaning.
    single: bool,
    /// Whether there is a `pc`.
    pc: bool,
    procedures: &'a [Procedure],
    /// The procedure that the action is of.
    procedure: Option<&'a Procedure>,
}

impl Names<'_> {
    fn subscripted(&self, name: &str) -> String {
        match &self.who {
            Some(who) => format!("{name}[{who}]"),
            None => name.to_owned(),
        }
    }

    /// The expression with each variable primed if it is in `primed`, and subscripted if each process has one.
    fn rewrite(&self, e: &[Tk], primed: &BTreeSet<&str>) -> Result<Expr> {
        let is_self = |i: usize| e[i].tok == Tok::Ident && e[i].text == "self" && !is_field(e, i);
        if self.single
            && let Some(i) = (0..e.len()).find(|&i| is_self(i))
            && !(0..e.len()).any(|i| is_self(i) && e.get(i + 1).is_some_and(|t| t.tok == Tok::In))
        {
            return Err(wrong(&e[i], "`self` has no value in a process that is declared with `=`".into()));
        }
        Ok(substitute(e, &|name| {
            let name = self.all.iter().find(|v| *v == name)?;
            let mut text = name.clone();
            if primed.contains(name.as_str()) {
                text.push('\'');
            }
            if self.locals.contains(name.as_str()) {
                text = self.subscripted(&text);
            }
            Some(vec![word(Tok::Ident, &text)])
        }))
    }

    fn operand(&self, e: &[Tk], primed: &BTreeSet<&str>) -> Result<Doc> {
        Ok(operand(&self.rewrite(e, primed)?))
    }

    /// `v' = e` for a variable that the translation itself assigns.
    fn set<'s>(&'s self, name: &str, to: Doc, at: &Tk, primed: &mut BTreeSet<&'s str>) -> Result<Doc> {
        let name = self.all.iter().find(|v| *v == name).expect("a variable of the algorithm");
        if !primed.insert(name) {
            return Err(twice(at, name));
        }
        let each = self.locals.contains(name.as_str()) || matches!(name.as_str(), "pc" | "stack");
        Ok(match self.who.as_ref().filter(|_| each) {
            Some(who) => join(after(&format!("{name}' = [{name} EXCEPT ![{who}] = "), to), text("]")),
            None => after(&format!("{name}' = "), to),
        })
    }

    fn goto<'s>(&'s self, label: &str, at: &Tk, primed: &mut BTreeSet<&'s str>) -> Result<Doc> {
        self.set("pc", vec![format!("\"{label}\"")], at, primed)
    }

    /// A variable's first value, as an operand.
    fn first(&self, v: &Var, primed: &BTreeSet<&str>) -> Result<Doc> {
        match &v.value {
            Value::Is(e) | Value::In(e) => self.operand(e, primed),
            Value::Unset => Ok(text("defaultInitValue")),
        }
    }

    /// The conjuncts of a `call`, after which control is at `next`, or where the procedure it is in returns to.
    fn enter<'s>(&'s self, s: &Stmt, next: &str, primed: &mut BTreeSet<&'s str>) -> Result<Vec<Doc>> {
        let Kind::Enter(to, args, then) = &s.kind else {
            return Err(wrong(&s.at, "a statement that is no `call`".into()));
        };
        let Some(p) = self.procedures.iter().find(|p| p.name.text == to.text) else {
            return Err(wrong(to, format!("there is no procedure `{}`", to.text)));
        };
        if p.params.len() != args.len() {
            return Err(wrong(to, format!("`{}` takes {} arguments, not {}", to.text, p.params.len(), args.len())));
        }
        let stack = self.subscripted("stack");
        let before = primed.clone();
        // By name, as `pcal.trans` has what is assigned at once.
        let mut all: BTreeMap<&str, Doc> = BTreeMap::new();
        for (v, arg) in p.params.iter().zip(args) {
            all.insert(&v.name.text, self.operand(arg, &before)?);
        }
        let from = match then {
            Then::Return => Some(self.procedure.ok_or_else(|| outside(&s.at))?),
            _ => None,
        };
        // A procedure that calls itself as the last it does needs no more on the stack.
        if from.is_none_or(|from| from.name.text != p.name.text) {
            for v in from.iter().flat_map(|from| &from.vars) {
                all.insert(&v.name.text, vec![format!("Head({stack}).{}", v.name.text)]);
            }
            let pc = if from.is_some() { format!("Head({stack}).pc") } else { format!("\"{next}\"") };
            let mut lines = vec![format!("procedure |-> \"{}\"", p.name.text), format!("pc        |-> {pc}")];
            for v in p.saved() {
                let name = v.name.text.as_str();
                let is = if self.locals.contains(name) { self.subscripted(name) } else { name.to_owned() };
                lines.push(format!("{name:9} |-> {is}"));
            }
            let last = lines.len() - 1;
            for (i, line) in lines.iter_mut().enumerate() {
                line.push_str(if i < last { "," } else { " ] >>" });
            }
            let mut record = after("<< [ ", lines);
            record.push(if from.is_some() { format!("    \\o Tail({stack})") } else { format!("    \\o {stack}") });
            all.insert("stack", record);
        }
        let mut set = Vec::new();
        for (name, to) in all {
            set.push(self.set(name, to, &s.at, primed)?);
        }
        let mut out: Vec<Doc> = if set.is_empty() { Vec::new() } else { vec![conj(set)] };
        for v in &p.vars {
            let to = self.first(v, primed)?;
            out.push(self.set(&v.name.text, to, &s.at, primed)?);
        }
        out.push(self.goto(first_label(&p.body), &s.at, primed)?);
        Ok(out)
    }

    /// The conjuncts of a `return`.
    fn leave<'s>(&'s self, at: &Tk, primed: &mut BTreeSet<&'s str>) -> Result<Vec<Doc>> {
        let p = self.procedure.ok_or_else(|| outside(at))?;
        let stack = self.subscripted("stack");
        let names = std::iter::once("pc").chain(p.saved().map(|v| v.name.text.as_str()));
        let mut out = Vec::new();
        for name in names {
            out.push(self.set(name, vec![format!("Head({stack}).{name}")], at, primed)?);
        }
        out.push(self.set("stack", vec![format!("Tail({stack})")], at, primed)?);
        Ok(out)
    }

    fn unchanged(vars: &[&str]) -> Doc {
        match vars {
            [v] => vec![format!("{v}' = {v}")],
            _ => vec![format!("UNCHANGED << {} >>", vars.join(", "))],
        }
    }

    /// The conjuncts of some steps; `primed` gets what they give a value.
    fn steps<'s>(&'s self, steps: &[Step], primed: &mut BTreeSet<&'s str>) -> Result<Vec<Doc>> {
        let mut out = Vec::new();
        for step in steps {
            match step {
                Step::Nothing => out.push(text("TRUE")),
                // Without `pc`, to the start of the one loop.
                Step::Goto(..) if !self.pc => {}
                Step::Goto(label, at) => out.push(self.goto(label, at, primed)?),
                Step::Enter(s, next) => out.append(&mut self.enter(s, next, primed)?),
                Step::Return(at) => out.append(&mut self.leave(at, primed)?),
                Step::Do(s) => match &s.kind {
                    Kind::Skip => out.push(text("TRUE")),
                    Kind::Await(c) => out.push(self.operand(c, primed)?),
                    Kind::Print(e) => {
                        let e = layout(&self.rewrite(e, primed)?);
                        out.push(join(after("PrintT(", e), text(")")));
                    }
                    Kind::Assert(c) => {
                        let c = after("Assert(", layout(&self.rewrite(c, primed)?));
                        let of = s.called.map_or(String::new(), |(line, col)| format!(" of macro called at line {line}, column {col}"));
                        let message = format!(", \"Failure of assertion at line {}, column {}{of}.\")", s.at.line, s.at.col);
                        out.push(join(c, vec![message]));
                    }
                    Kind::Assign(all) => out.push(conj(self.assign(all, primed)?)),
                    _ => return Err(wrong(&s.at, "a statement that isn't cut into steps".into())),
                },
                Step::With(binders, body) => {
                    let mut heads = Vec::new();
                    for b in *binders {
                        if self.all.contains(&b.name.text) {
                            return Err(bound_twice(&b.name));
                        }
                        let of = self.operand(&b.of, primed)?;
                        heads.push(if b.among {
                            join(after(&format!("\\E {} \\in ", b.name.text), of), text(":"))
                        } else {
                            join(after(&format!("LET {} == ", b.name.text), of), text(" IN"))
                        });
                    }
                    let mut doc = conj(self.steps(body, primed)?);
                    for head in heads.into_iter().rev() {
                        let mut all = head;
                        all.extend(after("  ", doc));
                        doc = all;
                    }
                    out.push(doc);
                }
                Step::If(cond, a, b) => {
                    let cond = self.operand(cond, primed)?;
                    let mut branches = self.branches([a, b].into_iter(), primed)?;
                    let (b, a) = (branches.pop().unwrap_or_default(), branches.pop().unwrap_or_default());
                    let mut doc = after("IF ", cond);
                    doc.extend(after("   THEN ", conj(a)));
                    doc.extend(after("   ELSE ", conj(b)));
                    out.push(doc);
                }
                Step::Either(arms) => {
                    let arms = self.branches(arms.iter(), primed)?.into_iter().map(conj).collect();
                    out.push(list("\\/ ", arms));
                }
            }
        }
        Ok(out)
    }

    /// The conjuncts of each branch, each with what only the others change left as it is.
    fn branches<'s, 'x, 'y: 'x>(
        &'s self,
        arms: impl Iterator<Item = &'x Vec<Step<'y>>>,
        primed: &mut BTreeSet<&'s str>,
    ) -> Result<Vec<Vec<Doc>>> {
        let mut done = Vec::new();
        for arm in arms {
            let mut p = primed.clone();
            done.push((self.steps(arm, &mut p)?, p));
        }
        for (_, p) in &done {
            primed.extend(p);
        }
        Ok(done
            .into_iter()
            .map(|(mut docs, p)| {
                let same: Vec<&str> = self.order().filter(|v| primed.contains(v) && !p.contains(v)).collect();
                if !same.is_empty() {
                    docs.push(Self::unchanged(&same));
                }
                docs
            })
            .collect())
    }

    fn order(&self) -> impl Iterator<Item = &str> {
        self.all.iter().map(String::as_str)
    }

    /// The conjuncts of an assignment, one for each variable it assigns.
    fn assign<'s>(&'s self, all: &[Lhs], primed: &mut BTreeSet<&'s str>) -> Result<Vec<Doc>> {
        let before = primed.clone();
        let mut vars: Vec<&Tk> = Vec::new();
        for l in all {
            let Some(name) = self.all.iter().find(|v| **v == l.var.text && *v != "pc") else {
                return Err(wrong(&l.var, format!("`{}` isn't a variable that can be assigned here", l.var.text)));
            };
            if before.contains(name.as_str()) {
                return Err(twice(&l.var, name));
            }
            if !vars.iter().any(|v| v.text == *name) {
                vars.push(&l.var);
            }
            primed.insert(name);
        }
        // As `pcal.trans` has them.
        vars.sort_by(|a, b| a.text.cmp(&b.text));
        let mut out = Vec::new();
        for var in vars {
            let name = var.text.as_str();
            let of: Vec<&Lhs> = all.iter().filter(|l| l.var.text == name).collect();
            let who = self.who.as_ref().filter(|_| self.locals.contains(name) || name == "stack");
            if of.len() > 1 && of.iter().any(|l| l.suffix.is_empty()) {
                return Err(wrong(var, format!("`{name}` is assigned twice")));
            }
            if who.is_none() && of[0].suffix.is_empty() {
                out.push(after(&format!("{name}' = "), self.operand(&of[0].rhs, &before)?));
                continue;
            }
            let mut doc = text(&format!("{name}' = [{name} EXCEPT "));
            for (i, l) in of.iter().enumerate() {
                if i > 0 {
                    doc = join(doc, text(", "));
                }
                doc = join(
                    doc,
                    vec![match who {
                        Some(who) => format!("![{who}]"),
                        None => "!".to_owned(),
                    }],
                );
                for s in &l.suffix {
                    doc = match s {
                        Suffix::Index(e) => join(join(doc, after("[", layout(&self.rewrite(e, &before)?))), text("]")),
                        Suffix::Field(f) => join(doc, vec![format!(".{}", f.text)]),
                    };
                }
                doc = join(join(doc, text(" = ")), self.operand(&l.rhs, &before)?);
            }
            out.push(join(doc, text("]")));
        }
        Ok(out)
    }
}

/// Adds the labels that must be there and aren't, by the rules of `pcal.trans`.
struct Labeler<'a> {
    root: &'a str,
    /// The number of the next one.
    next: usize,
    /// The labels that are written in the algorithm.
    written: BTreeSet<String>,
    /// Where one is added, and why.
    added: Vec<Fail>,
    /// What the procedures declare, all of which a `return` counts as assigning.
    declared: BTreeSet<String>,
    /// The procedure whose body it is.
    procedure: Option<String>,
}

impl Labeler<'_> {
    fn label(&mut self, s: &mut Stmt, why: &str) {
        if s.label.is_some() {
            return;
        }
        let mut name = format!("{}{}", self.root, self.next);
        while self.written.contains(&name) {
            self.next += 1;
            name = format!("{}{}", self.root, self.next);
        }
        self.next += 1;
        self.added.push(wrong(&s.at, format!("a label is missing here{why}")));
        s.label = Some(Label { name: Tk { tok: Tok::Ident, text: name, ..s.at.clone() }, modifier: None });
    }

    /// Labels a list of statements, `first` if its first one needs a label. `before` is what the step that comes to it
    /// has assigned. Gives whether there is a label in it or control leaves it for one, so that what follows needs one,
    /// and what the step has assigned after it.
    fn list(&mut self, stmts: &mut [Stmt], first: bool, in_with: bool, before: &BTreeSet<String>) -> Result<(bool, BTreeSet<String>)> {
        let mut assigned = before.clone();
        let (mut needs, mut has) = (first, false);
        let none = BTreeSet::new();
        for s in stmts {
            if s.label.is_some() {
                has = true;
                assigned.clear();
            }
            if needs {
                if in_with {
                    return Err(wrong(&s.at, "nothing can follow a `call`, `return` or `goto` inside a `with`".into()));
                }
                self.label(s, "");
                has = true;
                assigned.clear();
            }
            needs = false;
            let vars: BTreeSet<String> = match &mut s.kind {
                Kind::If(_, a, b) => {
                    let (one, mut either) = self.list(a, false, in_with, &assigned)?;
                    let (other, more) = self.list(b, false, in_with, &assigned)?;
                    either.extend(more);
                    (needs, assigned) = (one || other, either);
                    continue;
                }
                Kind::Either(arms) => {
                    let mut either = BTreeSet::new();
                    for arm in arms {
                        let (one, more) = self.list(arm, false, in_with, &assigned)?;
                        needs |= one;
                        either.extend(more);
                    }
                    assigned = either;
                    continue;
                }
                Kind::While(..) => {
                    self.label(s, ": a `while` needs one");
                    has = true;
                    assigned.clear();
                    if let Kind::While(_, body) = &mut s.kind {
                        self.list(body, false, false, &none)?;
                    }
                    continue;
                }
                Kind::With(_, body) => {
                    // What `pcal.trans` looks at is what was assigned before the list, not before the `with`.
                    let (leaves, after) = self.list(body, false, true, if in_with { before } else { &none })?;
                    (needs, assigned) = (leaves, after);
                    if !in_with && let Some(name) = before.intersection(&assigned).next() {
                        let why = format!(": `{name}` is assigned twice in one step");
                        self.label(s, &why);
                        has = true;
                        assigned.clear();
                    }
                    continue;
                }
                Kind::Assign(all) => all.iter().map(|l| l.var.text.clone()).collect(),
                Kind::Goto(_) => {
                    needs = true;
                    BTreeSet::new()
                }
                Kind::Enter(..) | Kind::Return => {
                    needs = true;
                    let restores = match &s.kind {
                        Kind::Enter(to, _, then) => matches!(then, Then::Return) || Some(&to.text) == self.procedure.as_ref(),
                        _ => true,
                    };
                    let mut vars = if restores { self.declared.clone() } else { BTreeSet::new() };
                    vars.insert("stack".to_owned());
                    vars
                }
                _ => BTreeSet::new(),
            };
            if let Some(name) = assigned.intersection(&vars).next() {
                let why = format!(": `{name}` is assigned twice in one step");
                if in_with {
                    return Err(wrong(&s.at, format!("`{name}` is assigned twice inside a `with`")));
                }
                self.label(s, &why);
                has = true;
                assigned = vars;
            } else {
                assigned.extend(vars);
            }
        }
        Ok((has || needs, assigned))
    }
}

/// Adds the labels that are missing, or fails at the first where `pcal.trans` adds none: in an algorithm that has a label
/// or processes, but for the option `label`.
fn add_labels(a: &mut Algorithm, options: &Options) -> Result<()> {
    let mut written = Vec::new();
    a.bodies().for_each(|b| labels(b, &mut written));
    let written: BTreeSet<String> = written.into_iter().map(|l| l.name.text.clone()).collect();
    let declared = a.procedures.iter().flat_map(Procedure::all_vars).map(|v| v.name.text.clone()).collect();
    let refused = !options.label && (a.multi() || !written.is_empty());
    let mut l = Labeler { root: &options.label_root, next: 1, written, added: Vec::new(), declared, procedure: None };
    let none = BTreeSet::new();
    // The numbers are given in this order.
    if a.multi() {
        for p in &mut a.processes {
            l.list(&mut p.body, true, false, &none)?;
        }
    }
    for p in &mut a.procedures {
        l.procedure = Some(p.name.text.clone());
        l.list(&mut p.body, true, false, &none)?;
    }
    if !a.multi() {
        // `pcal.trans` still has the last procedure for the one it is in: a call of that one counts as a `return` here.
        l.list(&mut a.processes[0].body, true, false, &none)?;
    }
    match l.added.into_iter().next() {
        Some(first) if refused => Err(first),
        _ => Ok(()),
    }
}

/// What a name of the algorithm is of. `pcal.trans` changes later ones first, by this order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Sort {
    Global,
    Label,
    Procedure,
    Process,
    ProcessVar,
    ProcedureVar,
    Parameter,
}

impl Sort {
    fn text(self) -> &'static str {
        match self {
            Self::Global => "Global variable",
            Self::Label => "Label",
            Self::Procedure => "Procedure",
            Self::Process => "Process",
            Self::ProcessVar => "Process variable",
            Self::ProcedureVar => "Procedure variable",
            Self::Parameter => "Parameter",
        }
    }

    fn is_var(self) -> bool {
        matches!(self, Self::Global | Self::ProcessVar | Self::ProcedureVar | Self::Parameter)
    }
}

/// A name of the algorithm, where it is declared.
struct Symbol {
    sort: Sort,
    name: String,
    /// The procedure or process that it is in, or nothing, and which of the two.
    of: String,
    kind: &'static str,
    at: (usize, usize),
    now: String,
}

/// The names of an algorithm: each is one thing in the translation, where two of the algorithm's may be the same.
#[derive(Default)]
struct Symbols {
    all: Vec<Symbol>,
    /// Which each is, by its name and what it is in.
    by_name: BTreeMap<(String, String), Vec<usize>>,
}

impl Symbols {
    fn of(&self, name: &str, of: &str) -> impl Iterator<Item = &Symbol> + use<'_> {
        self.by_name.get(&(name.to_owned(), of.to_owned())).into_iter().flatten().map(|&i| &self.all[i])
    }

    fn add(&mut self, sort: Sort, name: &Tk, place: &Tk, of: &str, kind: &'static str) -> Result<()> {
        let text = &name.text;
        let known = match sort {
            Sort::ProcessVar | Sort::ProcedureVar | Sort::Parameter => {
                self.of(text, "").any(|s| s.sort == Sort::Global) || self.of(text, of).next().is_some()
            }
            _ => self.of(text, of).any(|s| s.sort == sort),
        };
        if known || (text == "defaultInitValue") {
            return Err(wrong(name, format!("{} `{text}`: the name is already in use", sort.text().to_lowercase())));
        }
        self.by_name.entry((text.clone(), of.to_owned())).or_default().push(self.all.len());
        let (name, now) = (text.clone(), text.clone());
        self.all.push(Symbol { sort, name, of: of.to_owned(), kind, at: (place.line, place.col), now });
        Ok(())
    }

    fn add_labels(&mut self, body: &[Stmt], of: &str, kind: &'static str) -> Result<()> {
        for s in body {
            if let Some(l) = &s.label {
                if matches!(l.name.text.as_str(), "Done" | "Error") {
                    return Err(wrong(&l.name, format!("`{}` can't be a label", l.name.text)));
                }
                self.add(Sort::Label, &l.name, &s.at, of, kind)?;
            }
            for list in inner(&s.kind) {
                self.add_labels(list, of, kind)?;
            }
        }
        Ok(())
    }

    fn new(a: &Algorithm) -> Result<Self> {
        let mut all = Self::default();
        let mut own = vec!["pc"];
        own.extend((!a.procedures.is_empty()).then_some("stack"));
        for name in own {
            all.add(Sort::Global, &word(Tok::Ident, name), &word(Tok::Ident, name), "", "")?;
        }
        for v in &a.vars {
            all.add(Sort::Global, &v.name, &v.name, "", "process")?;
        }
        for p in &a.procedures {
            let of = p.name.text.as_str();
            all.add(Sort::Procedure, &p.name, &p.name, "", "procedure")?;
            for v in &p.vars {
                all.add(Sort::ProcedureVar, &v.name, &v.name, of, "procedure")?;
            }
            for v in &p.params {
                all.add(Sort::Parameter, &v.name, &v.name, of, "procedure")?;
            }
            all.add_labels(&p.body, of, "procedure")?;
        }
        for p in &a.processes {
            let of = p.name.as_ref().map_or("", |n| n.text.as_str());
            if let Some(name) = &p.name {
                all.add(Sort::Process, name, name, "", "process")?;
            }
            for v in &p.vars {
                all.add(Sort::ProcessVar, &v.name, &v.name, of, "process")?;
            }
            all.add_labels(&p.body, of, "process")?;
        }
        Ok(all)
    }

    /// Changes names until no two are the same, each by a letter at a time of `_` and what it is in, and says which.
    fn distinguish(&mut self) -> Vec<String> {
        let mut count: BTreeMap<String, usize> = BTreeMap::new();
        for s in &self.all {
            *count.entry(s.now.clone()).or_default() += 1;
        }
        let mut order: Vec<usize> = (0..self.all.len()).filter(|&i| self.all[i].sort != Sort::Global).collect();
        order.sort_by_key(|&i| self.all[i].sort);
        let mut said = Vec::new();
        for i in order {
            let s = &mut self.all[i];
            let mut more = std::iter::once('_').chain(s.of.chars());
            while count.get(&s.now).is_some_and(|&n| n > 1) {
                *count.entry(s.now.clone()).or_default() -= 1;
                match more.next() {
                    Some(c) => s.now.push(c),
                    None => s.now.push_str(&(s.sort as usize).to_string()),
                }
                *count.entry(s.now.clone()).or_default() += 1;
            }
            if s.now != s.name {
                let of = if s.of.is_empty() { String::new() } else { format!(" of {} {}", s.kind, s.of) };
                let (line, col) = s.at;
                said.push(format!("\\* {} {}{of} at line {line} col {col} changed to {}", s.sort.text(), s.name, s.now));
            }
        }
        said
    }

    /// A variable's name now, if it isn't the one that it has in the algorithm.
    fn var(&self, name: &str, of: &str) -> Option<&str> {
        let s = self.of(name, of).next().filter(|s| s.sort.is_var())?;
        (s.now != s.name).then_some(s.now.as_str())
    }

    fn put(&self, name: &mut Tk, sort: Sort, of: &str) {
        if let Some(s) = self.of(&name.text, of).find(|s| s.sort == sort) {
            name.text.clone_from(&s.now);
        }
    }

    fn put_var(&self, name: &mut Tk, of: &str) {
        if let Some(now) = self.var(&name.text, of) {
            name.text = now.to_owned();
        }
    }

    fn put_expr(&self, e: &mut Expr, of: &str) {
        if e.iter().any(|t| t.tok == Tok::Ident && self.var(&t.text, of).is_some()) {
            *e = substitute(e, &|name| self.var(name, of).map(|now| vec![word(Tok::Ident, now)]));
        }
    }

    fn put_vars(&self, vars: &mut [Var], of: &str) {
        for v in vars {
            self.put_var(&mut v.name, of);
            if let Value::Is(e) | Value::In(e) = &mut v.value {
                self.put_expr(e, of);
            }
        }
    }

    fn put_stmts(&self, stmts: &mut [Stmt], of: &str) -> Result<()> {
        for s in stmts {
            if let Some(l) = &mut s.label {
                self.put(&mut l.name, Sort::Label, of);
            }
            match &mut s.kind {
                Kind::Assign(all) => {
                    for l in all {
                        self.put_var(&mut l.var, of);
                        self.put_expr(&mut l.rhs, of);
                        for x in &mut l.suffix {
                            if let Suffix::Index(i) = x {
                                self.put_expr(i, of);
                            }
                        }
                    }
                }
                Kind::If(c, a, b) => {
                    self.put_expr(c, of);
                    self.put_stmts(a, of)?;
                    self.put_stmts(b, of)?;
                }
                Kind::While(c, b) => {
                    self.put_expr(c, of);
                    self.put_stmts(b, of)?;
                }
                Kind::Either(arms) => arms.iter_mut().try_for_each(|a| self.put_stmts(a, of))?,
                Kind::With(binders, b) => {
                    for b in binders {
                        // `pcal.trans` would read the variable where the bound name is meant.
                        if self.var(&b.name.text, of).is_some() {
                            return Err(bound_twice(&b.name));
                        }
                        self.put_expr(&mut b.of, of);
                    }
                    self.put_stmts(b, of)?;
                }
                Kind::Await(e) | Kind::Assert(e) | Kind::Print(e) => self.put_expr(e, of),
                Kind::Goto(l) => self.put(l, Sort::Label, of),
                Kind::Call(_, args) => {
                    for e in args {
                        self.put_expr(e, of);
                    }
                }
                Kind::Enter(to, args, then) => {
                    self.put(to, Sort::Procedure, "");
                    for e in args {
                        self.put_expr(e, of);
                    }
                    if let Then::Goto(l) = then {
                        self.put(l, Sort::Label, of);
                    }
                }
                Kind::Skip | Kind::Return => {}
            }
        }
        Ok(())
    }
}

fn bound_twice(name: &Tk) -> Fail {
    wrong(name, format!("`{}` is a variable's name", name.text))
}

/// Gives each thing of the algorithm a name that no other has, as `pcal.trans` does.
fn rename(a: &mut Algorithm) -> Result<()> {
    let mut names = Symbols::new(a)?;
    a.renamed = names.distinguish();
    if a.renamed.is_empty() {
        return Ok(());
    }
    names.put_vars(&mut a.vars, "");
    let called = |all: &mut Vec<String>| {
        for name in all {
            if let Some(s) = names.of(name, "").find(|s| s.sort == Sort::Procedure) {
                name.clone_from(&s.now);
            }
        }
    };
    for p in &mut a.procedures {
        let of = p.name.text.clone();
        names.put_vars(&mut p.params, &of);
        names.put_vars(&mut p.vars, &of);
        names.put_stmts(&mut p.body, &of)?;
        names.put(&mut p.name, Sort::Procedure, "");
        called(&mut p.called);
    }
    for p in &mut a.processes {
        let of = p.name.as_ref().map_or(String::new(), |n| n.text.clone());
        names.put_vars(&mut p.vars, &of);
        names.put_stmts(&mut p.body, &of)?;
        if let Some(name) = &mut p.name {
            names.put(name, Sort::Process, "");
        }
        called(&mut p.called);
    }
    Ok(())
}

/// A name that the translation defines too would be there twice, which TLC refuses.
fn no_own_names(a: &Algorithm, ends: bool) -> Result<()> {
    let own = |name: &Tk| {
        let defined = match name.text.as_str() {
            "vars" | "Init" | "Next" | "Spec" => true,
            "Terminating" | "Termination" => ends,
            "ProcSet" | "self" => a.multi(),
            _ => false,
        };
        if defined { Err(wrong(name, format!("`{}` is a name that the translation itself has", name.text))) } else { Ok(()) }
    };
    let vars = a.vars.iter().chain(a.procedures.iter().flat_map(Procedure::all_vars)).chain(a.processes.iter().flat_map(|p| &p.vars));
    vars.map(|v| &v.name).chain(a.procedures.iter().map(|p| &p.name)).chain(a.processes.iter().flat_map(|p| &p.name)).try_for_each(own)?;
    let mut all = Vec::new();
    a.bodies().for_each(|b| labels(b, &mut all));
    all.into_iter().map(|l| &l.name).try_for_each(own)
}

/// Every `goto` must name a label of its own body, or `Done`.
fn gotos(body: &[Stmt]) -> Result<()> {
    let mut all = Vec::new();
    labels(body, &mut all);
    let all: BTreeSet<&str> = all.iter().map(|l| l.name.text.as_str()).collect();
    let lost = |to: &Tk| to.text != "Done" && !all.contains(to.text.as_str());
    match find_stmt(body, &|k| matches!(k, Kind::Goto(to) | Kind::Enter(_, _, Then::Goto(to)) if lost(to))).map(|s| &s.kind) {
        Some(Kind::Goto(to) | Kind::Enter(_, _, Then::Goto(to))) => {
            Err(wrong(to, format!("there is no label `{}` to go to here", to.text)))
        }
        _ => Ok(()),
    }
}

/// Whether a body is one `while TRUE`.
fn endless(p: &Process) -> bool {
    matches!(&p.body[..], [Stmt { kind: Kind::While(c, _), .. }] if matches!(&c[..], [t] if t.tok == Tok::True))
}

/// The process's set of values of `self`, or its one value.
fn ids(p: &Process) -> Doc {
    if p.among { operand(&p.id) } else { join(join(text("{"), layout(&p.id)), text("}")) }
}

/// The procedures that a process calls, itself or by others, in the order `pcal.trans` has them in.
fn reached<'a>(p: &'a Process, procedures: &'a [Procedure]) -> Vec<&'a Procedure> {
    let called = |names: &'a [String]| names.iter().filter_map(|n| procedures.iter().find(|p| p.name.text == *n));
    let mut all: Vec<&Procedure> = called(&p.called).collect();
    let direct = all.len();
    for i in 0..direct {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        let mut todo: Vec<&Procedure> = called(&all[i].called).collect();
        while let Some(p) = todo.pop() {
            if seen.insert(&p.name.text) {
                todo.extend(called(&p.called));
            }
        }
        for p in procedures.iter().filter(|p| seen.contains(p.name.text.as_str())) {
            if !all.iter().any(|q| q.name.text == p.name.text) {
                all.push(p);
            }
        }
    }
    all
}

/// The fairness of the actions of `body`, which `name` is all of: of each step but those at labels with `-`, and strong
/// fairness of those with `+`.
fn fair(kind: Fair, body: &[Stmt], name: &str, param: &str, at: &str) -> String {
    let mut all = Vec::new();
    labels(body, &mut all);
    let with = |m: Tok| all.iter().filter(move |l| l.modifier == Some(m)).map(|l| l.name.text.as_str());
    let left: Vec<String> = with(Tok::Minus).map(|l| format!("\"{l}\"")).collect();
    let of = match &left[..] {
        [] => format!("{name}{param}"),
        [one] => format!("(pc[{at}] # {one}) /\\ {name}{param}"),
        _ => format!("(pc[{at}] \\notin {{{}}}) /\\ {name}{param}", left.join(", ")),
    };
    let weak = kind == Fair::Weak;
    let mut parts = vec![format!("{}_vars({of})", if weak { "WF" } else { "SF" })];
    if weak {
        parts.extend(with(Tok::Plus).map(|l| format!("SF_vars({l}{param})")));
    }
    parts.join(" /\\ ")
}

/// The conjuncts of `Spec`.
fn spec(a: &Algorithm, options: &Options) -> Vec<Doc> {
    let mut spec = vec![text("Init /\\ [][Next]_vars")];
    let multi = a.multi();
    if options.fairness == Some(Fairness::No) && (multi || !a.fair) {
        return spec;
    }
    let whole = matches!(options.fairness, Some(Fairness::Weak | Fairness::Strong)) && !multi;
    if a.fair || whole || options.fairness == Some(Fairness::Next) {
        spec.push(text("WF_vars(Next)"));
    }
    for p in &a.processes {
        let Some(name) = &p.name else { continue };
        let kind = match (p.fair, options.fairness) {
            (Fair::No, Some(Fairness::Weak)) => Fair::Weak,
            (Fair::No, Some(Fairness::Strong)) => Fair::Strong,
            (Fair::No, _) => continue,
            (kind, _) => kind,
        };
        let id = layout(&p.id);
        // An id of several lines is written once.
        let named = !p.among && id.len() > 1;
        let who = if p.among || named { "self".to_owned() } else { id.join(" ") };
        let mut parts = vec![fair(kind, &p.body, &name.text, if p.among { "(self)" } else { "" }, &who)];
        let of_who = format!("({who})");
        parts.extend(reached(p, &a.procedures).into_iter().map(|q| fair(kind, &q.body, &q.name.text, &of_who, &who)));
        let parts = parts.join(" /\\ ");
        spec.push(match () {
            () if p.among => join(after("\\A self \\in ", operand(&p.id)), vec![format!(" : {parts}")]),
            () if named => {
                let mut doc = after("LET self == ", id);
                doc.push(format!("IN {parts}"));
                doc
            }
            () => vec![parts],
        });
    }
    spec
}

/// The TLA+ of an algorithm, the lines between the two of `TRANSLATION`.
#[expect(clippy::too_many_lines, reason = "the parts of a translation, in the order they are written")]
fn generate(a: &mut Algorithm, options: &Options) -> Result<String> {
    add_labels(a, options)?;
    rename(a)?;
    let a = &*a;
    let multi = a.multi();
    a.bodies().try_for_each(|b| gotos(b))?;
    let goes = |is: &dyn Fn(&Kind) -> bool| a.bodies().any(|b| find_stmt(b, is).is_some());
    let mut all = Vec::new();
    a.bodies().for_each(|b| labels(b, &mut all));
    // Where each process is one loop for ever, there is nothing for `pc` to say.
    let pc = !a.procedures.is_empty()
        || all.iter().any(|l| l.modifier.is_some())
        || goes(&|k| matches!(k, Kind::Goto(_)))
        || all.len() > a.processes.len()
        || !a.processes.iter().all(endless);
    // Not a `goto Done` that is one step with a `call`: `pcal.trans` doesn't count it, so beside a loop for ever there is no
    // `Terminating` then.
    let ends = goes(&|k| matches!(k, Kind::Goto(to) if to.text == "Done")) || !a.processes.iter().any(endless);
    no_own_names(a, ends)?;
    let mut globals: Vec<String> = a.vars.iter().map(|v| v.name.text.clone()).collect();
    if pc {
        globals.push("pc".into());
    }
    if !a.procedures.is_empty() {
        globals.push("stack".into());
    }
    let declared = || a.procedures.iter().flat_map(Procedure::all_vars);
    let name_of = |v: &Var| v.name.text.clone();
    let locals: Vec<String> = declared().chain(a.processes.iter().flat_map(|p| &p.vars)).map(name_of).collect();
    let all: Vec<String> = globals.iter().chain(&locals).cloned().collect();
    if all.is_empty() {
        return Err(wrong(&a.processes[0].body[0].at, "the algorithm has no variables".into()));
    }
    let of_sets = a.processes.iter().filter(|p| p.among).flat_map(|p| &p.vars);
    let of_each: BTreeSet<&str> = declared().filter(|_| multi).chain(of_sets).map(|v| v.name.text.as_str()).collect();
    let plain = Names { all: &all, locals: &of_each, who: None, single: false, pc, procedures: &a.procedures, procedure: None };
    // In what each process has a value of, whichever process it is.
    let each = || Names { who: multi.then(|| "self".to_owned()), ..plain.clone() };
    let declare = |vars: &[String]| format!("{} {}", if vars.len() == 1 { "VARIABLE" } else { "VARIABLES" }, vars.join(", "));
    let mut out = a.renamed.clone();
    if a.vars.iter().chain(declared()).chain(a.processes.iter().flat_map(|p| &p.vars)).any(|v| matches!(v.value, Value::Unset)) {
        out.push("CONSTANT defaultInitValue".into());
    }
    match &a.define {
        Some(define) => {
            if !globals.is_empty() {
                out.push(declare(&globals));
            }
            out.extend([String::new(), "(* define statement *)".into(), define.clone(), String::new()]);
            if !locals.is_empty() {
                out.push(declare(&locals));
            }
        }
        None => out.push(declare(&all)),
    }
    out.extend([String::new(), format!("vars == << {} >>", all.join(", ")), String::new()]);
    if multi {
        let sets: Vec<Doc> = a.processes.iter().map(ids).collect();
        let mut doc = Doc::new();
        for (i, set) in sets.into_iter().enumerate() {
            doc = if i == 0 { set } else { join(join(doc, text(" \\cup ")), set) };
        }
        out.extend(after("ProcSet == ", doc));
        out.push(String::new());
    }

    let none = BTreeSet::new();
    let mut init = Vec::new();
    let is = |v: &Var, e: Doc| after(&format!("{} {} ", v.name.text, if matches!(v.value, Value::In(_)) { "\\in" } else { "=" }), e);
    for v in &a.vars {
        init.push(is(v, plain.first(v, &none)?));
    }
    for v in declared() {
        let e = each().first(v, &none)?;
        init.push(if multi { join(after(&format!("{} = [self \\in ProcSet |-> ", v.name.text), e), text("]")) } else { is(v, e) });
    }
    for p in &a.processes {
        for v in &p.vars {
            let name = &v.name.text;
            init.push(match &v.value {
                _ if !p.among => is(v, Names { single: true, ..plain.clone() }.first(v, &none)?),
                Value::In(_) => {
                    // The set is of all the processes: another variable in it is that of some process.
                    let some = format!("CHOOSE self \\in {} : TRUE", operand(&p.id).join(" "));
                    let e = Names { who: Some(some), ..plain.clone() }.first(v, &none)?;
                    join(join(after(&format!("{name} \\in ["), operand(&p.id)), after(" -> ", e)), text("]"))
                }
                _ => {
                    let e = each().first(v, &none)?;
                    join(join(after(&format!("{name} = [self \\in "), operand(&p.id)), after(" |-> ", e)), text("]"))
                }
            });
        }
    }
    if !a.procedures.is_empty() {
        init.push(text(if multi { "stack = [self \\in ProcSet |-> << >>]" } else { "stack = << >>" }));
    }
    if pc {
        init.push(match &a.processes[..] {
            [p] if p.name.is_none() => vec![format!("pc = \"{}\"", first_label(&p.body))],
            [p] => vec![format!("pc = [self \\in ProcSet |-> \"{}\"]", first_label(&p.body))],
            all => {
                let mut arms = Doc::new();
                for (i, p) in all.iter().enumerate() {
                    let head = if i == 0 { "CASE " } else { "  [] " };
                    let is = if p.among { "self \\in " } else { "self = " };
                    let of = if p.among { operand(&p.id) } else { layout(&p.id) };
                    arms.extend(join(after(&format!("{head}{is}"), of), vec![format!(" -> \"{}\"", first_label(&p.body))]));
                }
                join(after("pc = [self \\in ProcSet |-> ", arms), text("]"))
            }
        });
    }
    // A conjunction list even of one, which may itself be a list.
    out.extend(after("Init == ", if init.len() == 1 { init.remove(0) } else { conj(init) }));
    out.push(String::new());

    // The names of the actions of a body, whose definitions go to `out`.
    let define = |out: &mut Vec<String>, body: &[Stmt], end: &str, n: &Names, param: &str, only: &str| -> Result<Vec<String>> {
        let mut defined = Vec::new();
        for action in cut(body, end)? {
            let mut primed = BTreeSet::new();
            let mut items = Vec::new();
            let label = &action.label.name.text;
            if pc {
                items.push(vec![format!("{} = \"{label}\"", n.subscripted("pc"))]);
            }
            items.extend(n.steps(&action.steps, &mut primed)?);
            let same: Vec<&str> = n.order().filter(|v| !primed.contains(v)).collect();
            if !same.is_empty() {
                items.push(Names::unchanged(&same));
            }
            let name = if pc { label } else { only };
            out.extend(after(&format!("{name}{param} == "), conj(items)));
            out.push(String::new());
            defined.push(format!("{name}{param}"));
        }
        Ok(defined)
    };
    let mut next = Vec::new();
    let of_self = if multi { "(self)" } else { "" };
    for p in &a.procedures {
        let defined = define(&mut out, &p.body, "Error", &Names { procedure: Some(p), ..each() }, of_self, "")?;
        out.extend([format!("{}{of_self} == {}", p.name.text, defined.join(" \\/ ")), String::new()]);
        if !multi {
            next.push(text(&p.name.text));
        }
    }
    let mut sets = Vec::new();
    if multi && !a.procedures.is_empty() {
        let all: Vec<String> = a.procedures.iter().map(|p| format!("{}(self)", p.name.text)).collect();
        sets.push(vec![format!("(\\E self \\in ProcSet: {})", all.join(" \\/ "))]);
    }
    for p in &a.processes {
        let param = if p.among { "(self)" } else { "" };
        let who = p.name.as_ref().map(|_| if p.among { "self".to_owned() } else { layout(&p.id).join(" ") });
        let n = Names { who, single: p.name.is_some() && !p.among, ..plain.clone() };
        let only = p.name.as_ref().map_or("Next", |n| n.text.as_str());
        let defined = define(&mut out, &p.body, "Done", &n, param, only)?;
        let Some(name) = &p.name else {
            next.extend(defined.iter().map(|d| text(d)));
            continue;
        };
        if pc {
            out.extend([format!("{}{param} == {}", name.text, defined.join(" \\/ ")), String::new()]);
        }
        if p.among {
            sets.push(join(after("(\\E self \\in ", operand(&p.id)), vec![format!(": {}(self))", name.text)]));
        } else {
            next.push(text(&name.text));
        }
    }
    next.append(&mut sets);
    let done = if multi { "\\A self \\in ProcSet: pc[self] = \"Done\"" } else { "pc = \"Done\"" };
    if ends && !options.no_done {
        out.push("(* Allow infinite stuttering to prevent deadlock on termination. *)".into());
        out.extend(after("Terminating == ", conj(vec![text(done), text("UNCHANGED vars")])));
        out.push(String::new());
        next.push(text("Terminating"));
    }
    if pc || multi {
        out.extend(after("Next == ", list("\\/ ", next)));
        out.push(String::new());
    }
    out.extend(after("Spec == ", conj(spec(a, options))));
    out.push(String::new());
    if ends {
        out.push(format!("Termination == <>({done})"));
        out.push(String::new());
    }
    Ok(out.join("\n"))
}

/// The outermost `(* *)` comments, each from its `(*` to after its `*)`.
fn comments(text: &str) -> Vec<(usize, usize)> {
    let b = text.as_bytes();
    let (mut i, mut depth, mut from) = (0, 0usize, 0);
    let mut all = Vec::new();
    while i < b.len() {
        match (b[i], b.get(i + 1)) {
            (b'(', Some(b'*')) => {
                if depth == 0 {
                    from = i;
                }
                depth += 1;
                i += 2;
            }
            (b'*', Some(b')')) if depth > 0 => {
                depth -= 1;
                i += 2;
                if depth == 0 {
                    all.push((from, i));
                }
            }
            (b'\\', Some(b'*')) if depth == 0 => i += text[i..].find('\n').unwrap_or(text.len() - i),
            (b'"', _) if depth == 0 => {
                i += 1;
                while i < b.len() && !matches!(b[i], b'"' | b'\n') {
                    i += 1 + usize::from(b[i] == b'\\');
                }
                i += 1;
            }
            _ => i += 1,
        }
    }
    all
}

/// The arguments of the `PlusCal options (...)` statement, which `pcal.trans` reads wherever in the module it stands: each
/// with the byte it is at. In prose the words have no `(` after them.
fn option_words(module: &str) -> Result<Vec<(usize, &str)>> {
    let is_name = |c: char| c.is_alphanumeric() || c == '_';
    for (at, word) in module.match_indices("PlusCal") {
        if module[..at].ends_with(|c: char| !c.is_whitespace()) {
            continue;
        }
        let after = &module[at + word.len()..];
        let Some(rest) = after.trim_start().strip_prefix("options").filter(|_| !after.starts_with(is_name)) else { continue };
        let Some(inside) = rest.trim_start().strip_prefix('(').filter(|_| !rest.starts_with(is_name)) else { continue };
        let from = module.len() - inside.len();
        let Some(len) = inside.find(')') else {
            return Err(wrong_at(module, at, "`PlusCal options` has no `)`"));
        };
        let separates = |c: char| c.is_whitespace() || c == ',';
        let words = inside[..len].split(separates).filter(|w| !w.is_empty());
        // Each is a part of the text, so that its place is how far it is from the start.
        return Ok(words.map(|w| (from + (w.as_ptr() as usize - inside.as_ptr() as usize), w)).collect());
    }
    Ok(Vec::new())
}

fn options(module: &str) -> Result<Options> {
    let mut o = Options { fairness: None, label: false, label_root: "Lbl_".to_owned(), no_done: false };
    let mut termination = false;
    let words = option_words(module)?;
    let mut words = words.iter();
    while let Some(&(at, word)) = words.next() {
        let mut value = || match words.next() {
            Some(&(_, value)) => Ok(value),
            None => Err(wrong_at(module, at, &format!("`{word}` needs a value after it"))),
        };
        let mut fair = |f: Fairness| match o.fairness.replace(f) {
            None => Ok(()),
            Some(_) => Err(wrong_at(module, at, "only one of `wf`, `sf`, `wfNext` and `nof` can be an option")),
        };
        match word.strip_prefix('-').unwrap_or(word) {
            "wf" => fair(Fairness::Weak)?,
            "sf" => fair(Fairness::Strong)?,
            "wfNext" => fair(Fairness::Next)?,
            "nof" => fair(Fairness::No)?,
            "termination" => termination = true,
            "label" => o.label = true,
            "labelRoot" => value()?.clone_into(&mut o.label_root),
            "noDoneDisjunct" => o.no_done = true,
            // About the config, which `translate` doesn't write, and how long lines are.
            "nocfg" => {}
            "lineWidth" => drop(value()?),
            _ => {
                let Fail::Wrong(line, col, _) = wrong_at(module, at, "") else { unreachable!("it makes no other") };
                return Err(Fail::Unsupported(line, col, format!("the option `{word}` isn't one that tlala has")));
            }
        }
    }
    if termination && o.fairness.is_none() {
        o.fairness = Some(Fairness::Weak);
    }
    Ok(o)
}

/// An error at a byte of the module.
fn wrong_at(module: &str, at: usize, msg: &str) -> Fail {
    let line = module[..at].rfind('\n').map_or(0, |i| i + 1);
    Fail::Wrong(module[..at].matches('\n').count() + 1, module[line..at].chars().count() + 1, msg.to_owned())
}

/// The lines of an earlier translation: from the start of its `BEGIN` line to the end of its `END` line. A `BEGIN`
/// without an `END` is an error, with its line.
fn earlier(text: &str) -> std::result::Result<Option<(usize, usize)>, usize> {
    let mut at = 0;
    let mut begin = None;
    for line in text.split_inclusive('\n') {
        let said = line.trim_start().strip_prefix("\\*").map(str::trim_start);
        match begin {
            None if said.is_some_and(|s| s.starts_with("BEGIN TRANSLATION")) => begin = Some(at),
            Some(from) if said.is_some_and(|s| s.starts_with("END TRANSLATION")) => {
                return Ok(Some((from, at + line.trim_end_matches(['\r', '\n']).len())));
            }
            _ => {}
        }
        at += line.len();
    }
    begin.map_or(Ok(None), |from| Err(text[..from].matches('\n').count() + 1))
}

const NO_END: &str = "there is no `\\* END TRANSLATION` after this";

/// The module's text with its algorithm's translation in it: in place of the earlier one, or after the comment that
/// the algorithm is in.
pub(crate) fn translate(module: &str) -> Result<String> {
    std::thread::scope(|scope| {
        let run = || translate_here(module);
        match std::thread::Builder::new().stack_size(STACK).spawn_scoped(scope, run).map(std::thread::ScopedJoinHandle::join) {
            Ok(Ok(done)) => done,
            Ok(Err(panic)) => std::panic::resume_unwind(panic),
            Err(e) => panic!("start a thread to translate on: {e}"),
        }
    })
}

/// What a module has for the translation of its algorithm.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Kept {
    /// It has no algorithm.
    NoAlgorithm,
    /// Nothing, for the algorithm on this line.
    Nothing(usize),
    Translation,
    /// What isn't the translation, from this line on.
    Other(usize),
    /// Something, for an algorithm that can't be translated.
    Unknown(Fail),
}

/// Whether the translation that a module has is that of its algorithm. They are compared as they are parsed, so that one
/// that `pcal.trans` wrote is the same. Nothing is said of one that is marked as changed by hand, as
/// `(chksum(pcal) \in STRING /\ chksum(tla) \in STRING)` in its first line marks it for TLC.
pub(crate) fn kept(tree: &Tree) -> Kept {
    let module = tree.source();
    let Some((start, ..)) = find(module) else { return Kept::NoAlgorithm };
    let comments = comments(module);
    let commented = |at: usize| comments.iter().any(|c| c.0 <= at && at < c.1);
    if !commented(start) || ending(module, &commented).is_some_and(|end| end < start) {
        return Kept::NoAlgorithm;
    }
    let line = |at: usize| module[..at].matches('\n').count() + 1;
    let from = match earlier(module) {
        Ok(None) => return Kept::Nothing(line(start)),
        // The lines are there, and nothing is between them.
        Ok(Some((from, to))) if module[from..to].trim_end().lines().skip(1).filter(|l| !l.trim().is_empty()).count() == 1 => {
            return Kept::Nothing(line(start));
        }
        Ok(Some((from, _))) => from,
        Err(from) => return Kept::Unknown(Fail::Wrong(from, 1, NO_END.to_owned())),
    };
    if module[from..].lines().next().is_some_and(|l| l.contains("sum(") && l.contains("\\in STRING")) {
        return Kept::Translation;
    }
    let new = match translate(module) {
        Ok(new) if new == module => return Kept::Translation,
        Ok(new) => new,
        Err(why) => return Kept::Unknown(why),
    };
    match crate::parser::parse(new, None) {
        Ok(new) if meaning(&new) == meaning(tree) => Kept::Translation,
        _ => Kept::Other(line(from)),
    }
}

/// Whether the translation of a module's algorithm can be written into it: not where one of its names is there, as in a spec that
/// is written by hand beside an algorithm that explains it (#291), nor where one is bound after it is declared.
pub(crate) fn has_room(tree: &Tree) -> bool {
    let Ok(new) = translate(tree.source()).and_then(|new| crate::parser::parse(new, None).map_err(|_| Fail::NoAlgorithm)) else {
        return false;
    };
    // What is only declared twice, as `defaultInitValue` may be, is still one.
    let mut seen: std::collections::HashSet<&str> = new.variables().chain(new.constants().map(|c| new.name(c.name))).collect();
    let once = new.defs().all(|d| seen.insert(new.name(d.name)));
    once && !new.binds_declared()
}

/// Where the line starts that ends the module, which may have others in it.
fn ending(module: &str, commented: &dyn Fn(usize) -> bool) -> Option<usize> {
    let (mut at, mut depth) = (0, 0usize);
    for line in module.split_inclusive('\n') {
        let said = line.trim_start();
        let start = at + line.len() - said.len();
        at += line.len();
        if said.starts_with("----") && said.trim_start_matches('-').trim_start().starts_with("MODULE") && !commented(start) {
            depth += 1;
        } else if said.starts_with("====") && !commented(start) {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(start);
            }
        }
    }
    None
}

fn translate_here(module: &str) -> Result<String> {
    let (start, after_word, fair) = find(module).ok_or(Fail::NoAlgorithm)?;
    let wrong = |at: usize, msg: &str| wrong_at(module, at, msg);
    let options = options(module)?;
    let Some(read) = uncommented(module, after_word) else {
        return Err(wrong(start, "the algorithm is before the module's first line"));
    };
    let mut parser = Parser::new(read);
    let mut algorithm = parser.algorithm(fair)?;
    let body = generate(&mut algorithm, &options)?;
    let mut block = format!("\\* BEGIN TRANSLATION\n{body}\n\\* END TRANSLATION");
    if module.contains("\r\n") {
        block = block.replace("\r\n", "\n").replace('\n', "\r\n");
    }
    let comments = comments(module);
    let commented = |at: usize| comments.iter().any(|c| c.0 < at && at < c.1);
    let Some(&(opens, closes)) = comments.iter().find(|c| c.0 <= start && start < c.1) else {
        return Err(wrong(start, "the algorithm isn't in a `(* *)` comment"));
    };
    let found = earlier(module).map_err(|line| Fail::Wrong(line, 1, NO_END.into()))?;
    let (from, to, block) = if let Some((from, to)) = found {
        // All between the two lines is replaced, and the algorithm is in no other place.
        if from < closes && opens < to {
            return Err(wrong(from, "the algorithm's comment is in the translation that begins here, which would be replaced"));
        }
        if commented(from) || commented(to) {
            return Err(wrong(from, "the lines of the translation that begins here are partly in a comment"));
        }
        (from, to, block)
    } else {
        let line = module[closes..].find('\n').map_or(module.len(), |i| closes + i);
        let rest = module[closes..line].trim();
        if !rest.is_empty() && !rest.starts_with("\\*") {
            return Err(wrong(closes, "text follows the `*)` of the algorithm's comment on its line"));
        }
        let end = closes + module[closes..line].trim_end_matches('\r').len();
        (end, end, format!("{}{block}", if module.contains("\r\n") { "\r\n" } else { "\n" }))
    };
    Ok(format!("{}{block}{}", &module[..from], &module[to..]))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn module(algorithm: &str) -> String {
        format!("---- MODULE T ----\nEXTENDS Naturals\n(* {algorithm} *)\n====\n")
    }

    fn translated(algorithm: &str) -> String {
        translate(&module(algorithm)).expect("translate")
    }

    #[test]
    fn translating_again_changes_nothing() {
        let once = translated("--algorithm a variables x = 0; begin L: x := 1; end algorithm");
        assert_eq!(translate(&once), Ok(once.clone()));
        assert_eq!(once.matches("BEGIN TRANSLATION").count(), 1);
    }

    /// `pcal.trans` writes a translation for each, which TLC refuses.
    #[test]
    fn what_tlc_would_refuse_is_refused() {
        for (algorithm, says) in [
            ("--algorithm a variables x = 0; process p = 1 begin L: x := self; end process end algorithm", "`self` has no value"),
            ("--algorithm a variables x = 0; begin Init: x := 1; end algorithm", "`Init` is a name"),
            ("--algorithm a variables x = 0; begin L: with x = 1 do skip end with; end algorithm", "`x` is a variable's name"),
            ("--algorithm a { variables x = 0; macro m(a) { a := 1 } { L: m(x + 1) } }", "must be a variable"),
        ] {
            assert!(refused(&module(algorithm)).contains(says), "{algorithm}");
        }
        // Another `self` has a value, and without processes the name is free.
        translated("--algorithm a variables x = 0; process p = 1 begin L: x := CHOOSE self \\in {1} : TRUE; end process end algorithm");
        translated("--algorithm a variables self = 0, stack = 1; begin L: self := stack; end algorithm");
    }

    /// In a process that has another `y`, renaming would have `pcal.trans` read the variable where the bound `y` is meant.
    #[test]
    fn a_bound_name_is_not_taken_for_a_renamed_variable() {
        let two = "--algorithm a { variables x = 0; process (p = 1) variables y = 1; { A: with (y \\in {1, 2}) { x := y } } \
                   process (q = 2) variables y = 1; { B: x := y } }";
        assert!(refused(&module(two)).contains("`y` is a variable's name"));
    }

    #[test]
    fn what_pcal_refuses_is_refused() {
        for (algorithm, says) in [
            ("--algorithm a variables x = 0; begin L: x := 1; x := 2; end algorithm", "assigned twice"),
            ("--algorithm a variables x = 0; begin L: goto L; x := 2; end algorithm", "label is missing"),
            ("--algorithm a variables x = 0; begin L: if x = 0 then M: skip end if; x := 2; end algorithm", "label is missing"),
            ("--algorithm a variables x = 0; begin L: skip; while x < 1 do x := 1 end while end algorithm", "`while`"),
            ("--algorithm a variables x = 0; begin x := 1; L: skip end algorithm", "label is missing"),
            ("--algorithm a variables x = 0; begin L: goto M end algorithm", "no label `M`"),
            ("--algorithm a variables x = 0; begin L: with y = 1 do M: skip end with end algorithm", "inside `with`"),
            ("--algorithm a variables x = 0; begin L: x := 1", "`;`"),
            ("--algorithm a { options -termination }", "`options` can't be in the algorithm"),
            ("--algorithm a { { L: while (TRUE) skip } }", "no variables"),
            ("--algorithm a variables x = 0, x = 1; begin L: skip end algorithm", "already in use"),
            ("--algorithm a variables pc = 0; begin L: skip end algorithm", "already in use"),
            ("--algorithm a variables x = 0; begin L: skip; L: skip end algorithm", "already in use"),
            ("--algorithm a variables x = 0; process p = 1 variables x = 0; begin L: skip end process end algorithm", "already in use"),
            ("--algorithm a variables x = 0; begin Done: skip end algorithm", "can't be a label"),
            // Labels are added only where there is none at all, and never to processes.
            ("--algorithm a variables x = 0; process p = 1 begin x := 1; end process end algorithm", "label is missing"),
            ("--algorithm a { variables x = 0; procedure p() { P: return } { call p() } }", "label is missing"),
            ("--algorithm a { variables x = 0; procedure p() { P: return } { L: call p(); x := 1 } }", "label is missing"),
            ("--algorithm a { variables x = 0; procedure p() { P: return } { L: with (y = 1) { call p(); x := 1 } } }", "inside a `with`"),
            ("--algorithm a { variables x = 0; { L: call p() } }", "no procedure `p`"),
            ("--algorithm a { variables x = 0; procedure p(b) { P: return } { L: call p() } }", "takes 1 arguments, not 0"),
            ("--algorithm a { variables x = 0; { L: return } }", "isn't in a procedure"),
            ("--algorithm a { variables x = 0; procedure p() variables y \\in {1}; { P: return } { L: call p() } }", "declared with"),
            ("--algorithm a { variables x = 0; macro m() { call p(); return } procedure p() { P: m() } { L: call p() } }", "in a macro"),
        ] {
            let said = translate(&module(algorithm));
            assert!(matches!(&said, Err(Fail::Wrong(_, _, m)) if m.contains(says)), "{algorithm}: {said:?}");
        }
    }

    /// A statement's word may stand before `[`, a label may start a branch, and a `goto` keeps `pc`.
    #[test]
    fn statements_that_look_like_something_else() {
        let printed = translated("--algorithm a variables x = 0; begin L: print [a |-> x]; end algorithm");
        assert!(printed.contains("PrintT([a |-> x])"), "{printed}");
        let branch = translated("--algorithm a variables x = 0; begin L: either M: x := 1 or skip end either; N: skip; end algorithm");
        assert!(branch.contains("\nM == /\\ pc = \"M\""), "{branch}");
        let looping = translated(
            "--algorithm a variables x = 0; begin L: while TRUE do if x = 0 then goto L end if; M: skip end while end algorithm",
        );
        assert!(looping.contains("pc' = \"L\""), "{looping}");
    }

    fn refused(module: &str) -> String {
        match translate(module) {
            Err(Fail::Wrong(_, _, msg) | Fail::Unsupported(_, _, msg)) => msg,
            said => panic!("{module}: {said:?}"),
        }
    }

    const ONE_ALGORITHM: &str = "--algorithm a variables x = 0; begin A: x := 1; end algorithm";
    const ONE: &str = "(* --algorithm a variables x = 0; begin A: x := 1; end algorithm *)";

    /// Nothing that the module has outside the translation is replaced or commented out.
    #[test]
    fn what_would_be_lost_is_refused() {
        let inside = format!("---- MODULE T ----\n\\* BEGIN TRANSLATION\nOld == 1\n{ONE}\n\\* END TRANSLATION\n====\n");
        assert!(refused(&inside).contains("would be replaced"));
        let hidden = format!("---- MODULE T ----\n{ONE}\n(*\n\\* BEGIN TRANSLATION\n*)\n\\* END TRANSLATION\n====\n");
        assert!(refused(&hidden).contains("partly in a comment"));
        for after in [" Keep == 41", " (* more", " (* more *)"] {
            let module = format!("---- MODULE T ----\n{ONE}{after}\n====\n");
            assert!(refused(&module).contains("text follows"), "{after}");
        }
    }

    #[test]
    fn a_comment_after_the_algorithms_stays_on_its_line() {
        for end in ["\n", "\r\n"] {
            let module = format!("---- MODULE T ----{end}{ONE} \\* said{end}===={end}");
            let out = translate(&module).expect("translate");
            assert!(out.contains(&format!("*) \\* said{end}\\* BEGIN TRANSLATION{end}")), "{out}");
            assert!(out.contains(&format!("\\* END TRANSLATION{end}====")), "{out}");
        }
    }

    /// Options are read wherever they stand in the file, and are only options with their `(`.
    #[test]
    fn options_are_read_and_prose_is_not() {
        let of = |algorithm: &str, options: &str| {
            [
                format!("---- MODULE T ----\n{options}\n(* {algorithm} *)\n====\n"),
                format!("---- MODULE T ----\n(* {algorithm} *)\n====\n{options}\n"),
            ]
        };
        let two = "--algorithm a { variables x = 0; process (p \\in {1, 2}) { A: x := 1 } }";
        for (options, spec) in [
            ("(* PlusCal options (sf) *)", "/\\ \\A self \\in ({1, 2}) : SF_vars(p(self))"),
            ("\\* PlusCal options (-wf)", "/\\ \\A self \\in ({1, 2}) : WF_vars(p(self))"),
            ("(* PlusCal\n options\n (termination, nocfg) *)", "/\\ \\A self \\in ({1, 2}) : WF_vars(p(self))"),
            ("(* PlusCal options (wfNext) *)", "/\\ WF_vars(Next)"),
            ("(* PlusCal options (nof termination) *)", "Spec == Init /\\ [][Next]_vars\n"),
            ("(* The PlusCal options (sf) are explained below. *)", "SF_vars"),
            ("(* PlusCal options are explained below. *)", "Spec == Init /\\ [][Next]_vars\n"),
            ("Said == \"PlusCal options (sf)\"", "Spec == Init /\\ [][Next]_vars\n"),
        ] {
            for module in of(two, options) {
                let out = translate(&module).expect("translate");
                assert!(out.contains(spec), "{out}");
            }
        }
        let [module, _] = of(two, "(* PlusCal options (noDoneDisjunct) *)");
        assert!(!translate(&module).expect("translate").contains("Terminating"));
        for (options, says) in [
            ("(* PlusCal options (wf, sf) *)", "only one of"),
            ("(* PlusCal options (labelRoot) *)", "needs a value"),
            ("(* PlusCal options (version 1.5) *)", "`version` isn't one"),
            ("(* PlusCal options (spec PlusCal2) *)", "`spec` isn't one"),
        ] {
            assert!(refused(&of(two, options)[0]).contains(says), "{options}");
        }
        assert!(refused(&of(two, "\\* PlusCal options (sf")[1]).contains("has no `)`"));
    }

    #[test]
    fn a_semicolon_may_stand_before_else_and_or_in_the_c_syntax() {
        for body in ["if (x = 0) x := 1; else x := 2", "if (x = 0) { x := 1 }; else { x := 2 }", "either x := 1; or x := 2"] {
            translated(&format!("--algorithm a {{ variables x = 0; {{ A: {body}; }} }}"));
        }
        let two = translate(&module("--algorithm a { variables x = 0; { A: if (x = 0) x := 1;; else skip; } }"));
        assert!(matches!(two, Err(Fail::Wrong(..))), "{two:?}");
    }

    #[test]
    fn a_local_of_a_set_is_subscripted_with_the_value_of_a_single_process() {
        let out = translated(
            "--algorithm a variables x = 0; process p \\in {1, 2} variables y = 0; begin A: y := 1; end process \
             process q = 3 variables z = y; begin B: y := z; C: x := y; end process end algorithm",
        );
        assert!(out.contains("y' = [y EXCEPT ![3] = z]"), "{out}");
        assert!(out.contains("x' = y[3]"), "{out}");
        assert!(out.contains("z = y\n"), "{out}");
    }

    #[test]
    fn statements_nested_too_deep_are_refused() {
        let deep = |n: usize| format!("--algorithm a {{ variables x = 0; {{ A: {}skip{} }} }}", "{".repeat(n), "}".repeat(n));
        assert!(refused(&module(&deep(100_000))).contains("nest more than"));
        let elsif = "elsif x = 0 then skip ".repeat(100_000);
        let chain = format!("--algorithm a variables x = 0; begin A: if x = 0 then skip {elsif}end if; end algorithm");
        assert!(refused(&module(&chain)).contains("nest more than"));
        let mut macros = "macro m0() { skip }".to_owned();
        for i in 1..=3 {
            let call = format!("{}m{}(){}", "if (TRUE) { ".repeat(400), i - 1, " }".repeat(400));
            macros.push_str(&format!(" macro m{i}() {{ {call} }}"));
        }
        let by_macro = format!("--algorithm a {{ variables x = 0; {macros} {{ A: m3() }} }}");
        assert!(refused(&module(&by_macro)).contains("nest more than"));
        translated(&deep(900));
    }

    /// The lines of an argument that is a list stay under each other, wherever the macro has it.
    #[test]
    fn a_macro_takes_a_list_of_several_lines() {
        let list = |indent: usize| format!("/\\ x < 3\n{0}/\\ \\/ x = 0\n{0}   \\/ x = 1", " ".repeat(indent));
        for body in ["await p;", "await p => x = 0;", "await /\\ x = 0\n /\\ p\n /\\ x < 9;", "await\n  p;"] {
            let by_macro = format!("--algorithm a {{ variables x = 0;\nmacro m(p) {{\n{body} }}\n{{ L: m({}) }} }}", list(8));
            let at = body.find('p').expect("the parameter");
            let col = at - body[..at].rfind('\n').map_or(0, |i| i + 1) + 1;
            let written = format!("--algorithm a {{ variables x = 0;\n{{ L:\n{} }} }}", body.replacen('p', &format!("({})", list(col)), 1));
            let of = |algorithm: &str| {
                let out = translated(algorithm);
                let tree = crate::parser::parse(out.as_str(), None).unwrap_or_else(|e| panic!("{}: {out}", e.msg));
                meaning(&tree)
            };
            assert_eq!(of(&by_macro), of(&written), "{body}");
        }
    }

    /// An argument's infix `/\` at the column of the macro's list, and a line left of a list's bullets.
    #[test]
    fn a_list_keeps_its_items() {
        let of = |body: &str| {
            let said = translated(&format!("--algorithm a variables x = 0, a = TRUE, b = TRUE, on = FALSE;\n{body}\nend algorithm"));
            let from = said.find("\nL ==").expect("the action") + 1;
            said[from..].lines().take_while(|l| !l.contains("pc' =")).skip(1).collect::<Vec<_>>().join("\n")
        };
        let argument = "macro put(p) begin\n    await /\\ on => p\n          /\\ x < 3;\nend macro;\nbegin\nL:\n    put(a /\\ b);";
        assert_eq!(of(argument), "     /\\ (/\\ on => (a /\\ b)\n         /\\ x < 3)");
        let left = "begin\nL:\n    await /\\ a\n          /\\ b\n      \\/ on;";
        assert_eq!(of(left), "     /\\ (    /\\ a\n             /\\ b\n         \\/ on)");
    }

    /// Labels one after the other aren't in each other: a small stack is enough for many.
    #[test]
    fn an_algorithm_may_have_many_labels() {
        let labels = (0..20_000).map(|i| format!("L{i}: x := 1; ")).collect::<Vec<_>>().concat();
        let module = module(&format!("--algorithm a variables x = 0; begin {labels}end algorithm"));
        let run = std::thread::Builder::new().stack_size(1 << 20).spawn(move || translate_here(&module).is_ok());
        assert!(run.expect("start a thread").join().expect("no overflow"));
    }

    #[test]
    fn a_translation_is_told_from_what_is_none() {
        let of = |module: &str| kept(&crate::parser::parse(module, None).unwrap_or_else(|e| panic!("{}: {module}", e.msg)));
        let new = translated("--algorithm a variables x = 0; begin L: assert x < 1; x := 1; end algorithm");
        assert_eq!(of(&new), Kept::Translation);
        // Neither how it is laid out nor where the algorithm has come to stand is a change.
        let moved = new
            .replace("(* --algorithm", "\n\n(* --algorithm")
            .replace("Terminating == /\\ pc = \"Done\"\n", "Terminating == pc = \"Done\"");
        assert_ne!(moved, new);
        assert_eq!(of(&moved), Kept::Translation, "{moved}");
        assert_eq!(of(&new.replace("x := 1", "x := 2")), Kept::Other(4));
        assert_eq!(of(&new.replace("x' = 1", "x' = 2")), Kept::Other(4));
        let by_hand = new.replace("x' = 1", "x' = 2");
        let by_hand = by_hand.replace("BEGIN TRANSLATION", "BEGIN TRANSLATION (chksum(pcal) \\in STRING /\\ chksum(tla) \\in STRING)");
        assert_eq!(of(&by_hand), Kept::Translation);
        assert!(matches!(of(&new.replace("x := 1", "goto M")), Kept::Unknown(Fail::Wrong(3, _, _))));
        assert_eq!(of(&module(ONE_ALGORITHM)), Kept::Nothing(3));
        for between in ["", "\n  \n"] {
            let empty = format!("{ONE_ALGORITHM}\n\\* BEGIN TRANSLATION{between}\n\\* END TRANSLATION");
            assert_eq!(of(&module(&empty)), Kept::Nothing(3), "{empty}");
        }
        assert_eq!(of("---- MODULE T ----\n====\n"), Kept::NoAlgorithm);
        // Another module's further down, and in a line that isn't a comment.
        assert_eq!(of(&format!("---- MODULE T ----\n====\n---- MODULE U ----\n{ONE}\n====\n")), Kept::NoAlgorithm);
        assert_eq!(of(&format!("---- MODULE T ----\n---- MODULE U ----\n====\n{ONE}\n====\n")), Kept::Nothing(4));
    }

    #[test]
    fn a_module_without_an_algorithm_is_not_translated() {
        assert_eq!(translate("---- MODULE T ----\n====\n"), Err(Fail::NoAlgorithm));
    }
}
