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

use crate::lexer::{Source, Tok, Tokens};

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
    Call(Tk, Vec<Expr>),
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
}

struct Algorithm {
    fair: bool,
    vars: Vec<Var>,
    define: Option<String>,
    processes: Vec<Process>,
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
        Self { t, bytes, i: 0, c: false, closed: 0, depth: 0, text, bad }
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
            return Err(unsupported(self.peek(), "`options`"));
        }
        let vars = self.vars()?;
        let define = self.define()?;
        let mut macros: Vec<Macro> = Vec::new();
        while self.is("macro") {
            let m = self.macro_(&macros)?;
            macros.push(m);
        }
        if self.is("procedure") {
            return Err(unsupported(self.peek(), "`procedure`"));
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
            processes.push(Process { name: None, among: false, id: Vec::new(), fair: Fair::No, vars: Vec::new(), body });
        }
        self.semicolons();
        if self.c {
            self.expect(Tok::RBrace)?;
        } else {
            self.word("end")?;
            self.word("algorithm")?;
        }
        for p in &mut processes {
            p.body = expand(std::mem::take(&mut p.body), &macros)?;
            shallow(&p.body, MAX_NESTING)?;
        }
        Ok(Algorithm { fair, vars, define, processes })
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
        let body = if self.c {
            self.expect(Tok::LBrace)?;
            let body = self.stmts()?;
            self.expect(Tok::RBrace)?;
            body
        } else {
            self.word("begin")?;
            let body = self.stmts()?;
            self.word("end")?;
            self.word("macro")?;
            body
        };
        self.semicolons();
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
        let body = if self.c {
            self.expect(Tok::LBrace)?;
            let body = self.stmts()?;
            self.expect(Tok::RBrace)?;
            body
        } else {
            self.word("begin")?;
            let body = self.stmts()?;
            self.word("end")?;
            self.word("process")?;
            body
        };
        self.semicolons();
        Ok(Process { name: Some(name), among, id, fair, vars, body })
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
        Ok(vec![Stmt { label, at, kind }])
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
            "call" | "return" => Err(unsupported(self.peek(), &format!("`{word}`"))),
            _ if self.nth(1).tok == Tok::LParen => {
                let name = self.next();
                self.next();
                let mut args = Vec::new();
                while !self.eat(Tok::RParen) {
                    args.push(self.expr()?);
                    if !self.eat(Tok::Comma) && self.peek().tok != Tok::RParen {
                        return self.error("`,` or `)`");
                    }
                }
                Ok(Kind::Call(name, args))
            }
            _ => self.assign(),
        }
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
            return Ok(Kind::If(cond, then, vec![Stmt { label: None, at, kind }]));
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

fn unsupported(at: &Tk, what: &str) -> Fail {
    Fail::Unsupported(at.line, at.col, format!("{what} isn't translated yet"))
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
    matches!(s.kind, Kind::Goto(_) | Kind::While(..))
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
fn substitute(e: &[Tk], of: &dyn Fn(&str) -> Option<Expr>) -> Result<Expr> {
    let mut out = Vec::new();
    for (i, t) in e.iter().enumerate() {
        let new = if t.tok == Tok::Ident && !is_field(e, i) { of(&t.text) } else { None };
        let Some(mut new) = new else {
            out.push(t.clone());
            continue;
        };
        if new.iter().any(|a| a.newline) {
            if new.iter().any(|a| a.bullet) {
                return Err(unsupported(t, "a macro argument that is a list over several lines"));
            }
            for a in &mut new {
                a.space |= a.newline;
                a.newline = false;
            }
        }
        // On one line and in parentheses, it has no bullet that a line of what is around it could be under.
        for a in &mut new {
            a.bullet = false;
        }
        if new.len() > 1 {
            let paren = |tok: Tok| Tk { tok, text: tok.text().to_owned(), newline: false, space: false, bullet: false, ..t.clone() };
            new.insert(0, paren(Tok::LParen));
            new.push(paren(Tok::RParen));
        }
        (new[0].newline, new[0].space, new[0].col) = (t.newline, t.space, t.col);
        out.append(&mut new);
    }
    Ok(out)
}

/// The statements with each macro's call replaced by its body.
fn expand(stmts: Vec<Stmt>, macros: &[Macro]) -> Result<Vec<Stmt>> {
    let mut out = Vec::new();
    for s in stmts {
        let Stmt { label, at, kind } = s;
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
                let mut body = m.body.iter().map(|s| instance(s, &of)).collect::<Result<Vec<_>>>()?;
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
        out.push(Stmt { label, at, kind });
    }
    Ok(out)
}

/// A statement of a macro's body with the call's arguments for the macro's parameters.
fn instance(s: &Stmt, of: &BTreeMap<&str, &Expr>) -> Result<Stmt> {
    let put = |expr: &Expr| substitute(expr, &|name| of.get(name).map(|&arg| arg.clone()));
    let list = |all: &[Stmt]| all.iter().map(|one| instance(one, of)).collect::<Result<Vec<_>>>();
    let kind = match &s.kind {
        Kind::Assign(all) => Kind::Assign(
            all.iter()
                .map(|l| {
                    let mut suffix = l
                        .suffix
                        .iter()
                        .map(|x| {
                            Ok(match x {
                                Suffix::Index(i) => Suffix::Index(put(i)?),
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
                    Ok(Lhs { var, suffix, rhs: put(&l.rhs)? })
                })
                .collect::<Result<_>>()?,
        ),
        Kind::If(cond, then, other) => Kind::If(put(cond)?, list(then)?, list(other)?),
        Kind::While(cond, body) => Kind::While(put(cond)?, list(body)?),
        Kind::With(binders, body) => Kind::With(
            binders.iter().map(|b| Ok(Binder { name: b.name.clone(), among: b.among, of: put(&b.of)? })).collect::<Result<_>>()?,
            list(body)?,
        ),
        Kind::Either(arms) => Kind::Either(arms.iter().map(|a| list(a)).collect::<Result<_>>()?),
        Kind::Await(cond) => Kind::Await(put(cond)?),
        Kind::Assert(cond) => Kind::Assert(put(cond)?),
        Kind::Print(what) => Kind::Print(put(what)?),
        Kind::Skip => Kind::Skip,
        Kind::Goto(l) => Kind::Goto(l.clone()),
        Kind::Call(..) => return Err(wrong(&s.at, "a macro call that isn't expanded".into())),
    };
    Ok(Stmt { label: s.label.clone(), at: s.at.clone(), kind })
}

/// What an action does, in order.
enum Step<'a> {
    /// A statement without statements in it.
    Do(&'a Stmt),
    With(&'a [Binder], Vec<Step<'a>>),
    If(&'a Expr, Vec<Step<'a>>, Vec<Step<'a>>),
    Either(Vec<Vec<Step<'a>>>),
    Goto(&'a str),
}

struct Action<'a> {
    label: &'a Label,
    steps: Vec<Step<'a>>,
}

/// Cuts a body into its actions at the labels, as `PlusCal`'s rules say where labels must be.
#[derive(Default)]
struct Cut<'a> {
    actions: Vec<Action<'a>>,
    /// The actions still to cut: the label, the statements from it on, and where control is after them.
    left: Vec<(&'a Label, &'a [Stmt], &'a str)>,
}

impl<'a> Cut<'a> {
    /// The actions of a body, in the order of the text.
    fn all(body: &'a [Stmt]) -> Result<Vec<Action<'a>>> {
        let mut cut = Self::default();
        cut.action(body, "Done")?;
        while let Some((label, stmts, next)) = cut.left.pop() {
            let steps = cut.steps(stmts, Some(next), true)?;
            cut.actions.push(Action { label, steps });
        }
        cut.actions.sort_by_key(|a| (a.label.name.line, a.label.name.col));
        Ok(cut.actions)
    }

    /// Leaves an action to cut for the statements from a labeled one, and control then at `next`.
    fn action(&mut self, stmts: &'a [Stmt], next: &'a str) -> Result<()> {
        let Some(label) = &stmts[0].label else {
            return Err(wrong(&stmts[0].at, "a label is missing here".into()));
        };
        self.left.push((label, stmts, next));
        Ok(())
    }

    /// The steps of a list up to its next label, its first statement's too unless the list is an action's `own`.
    /// With `next`, each way through them ends at a label.
    fn steps(&mut self, stmts: &'a [Stmt], next: Option<&'a str>, own: bool) -> Result<Vec<Step<'a>>> {
        let mut out = Vec::new();
        for (i, s) in stmts.iter().enumerate() {
            if (i > 0 || !own)
                && let Some(label) = &s.label
            {
                out.push(Step::Goto(&label.name.text));
                self.action(&stmts[i..], next.unwrap_or_default())?;
                return Ok(out);
            }
            let rest = &stmts[i + 1..];
            // Where control is after this statement, if it goes to a label from inside it.
            let after =
                rest.first().and_then(|r| r.label.as_ref()).map(|l| l.name.text.as_str()).or(if rest.is_empty() { next } else { None });
            let jumps = jumps(s);
            if jumps
                && !matches!(s.kind, Kind::While(..))
                && let Some(r) = rest.first()
                && r.label.is_none()
            {
                return Err(wrong(&r.at, "a label is missing here".into()));
            }
            let to = if jumps { after } else { None };
            match &s.kind {
                Kind::While(cond, body) => {
                    let Some(label) = s.label.as_ref().filter(|_| i == 0) else {
                        return Err(wrong(&s.at, "a label is missing here: a `while` needs one".into()));
                    };
                    let body = self.steps(body, Some(&label.name.text), false)?;
                    let forever = matches!(&cond[..], [t] if t.tok == Tok::True) && rest.first().is_none_or(|r| r.label.is_some());
                    if forever {
                        out.extend(body);
                        if !rest.is_empty() {
                            self.action(rest, next.unwrap_or_default())?;
                        }
                    } else {
                        let other = if rest.is_empty() {
                            next.map(Step::Goto).into_iter().collect()
                        } else if rest[0].label.is_some() {
                            self.action(rest, next.unwrap_or_default())?;
                            vec![Step::Goto(after.unwrap_or_default())]
                        } else {
                            self.steps(rest, next, false)?
                        };
                        out.push(Step::If(cond, body, other));
                    }
                    return Ok(out);
                }
                Kind::Goto(label) => out.push(Step::Goto(&label.text)),
                Kind::If(cond, a, b) => {
                    let a = self.steps(a, to, false)?;
                    let b = if b.is_empty() { to.map(Step::Goto).into_iter().collect() } else { self.steps(b, to, false)? };
                    out.push(Step::If(cond, a, b));
                }
                Kind::Either(arms) => {
                    let arms = arms.iter().map(|a| self.steps(a, to, false)).collect::<Result<_>>()?;
                    out.push(Step::Either(arms));
                }
                Kind::With(binders, body) => {
                    let body = self.steps(body, to, false)?;
                    out.push(Step::With(binders, body));
                }
                _ => out.push(Step::Do(s)),
            }
            if jumps {
                if !rest.is_empty() {
                    self.action(rest, next.unwrap_or_default())?;
                }
                return Ok(out);
            }
        }
        out.extend(next.map(Step::Goto));
        Ok(out)
    }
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
struct Names<'a> {
    /// Every variable, in the order of `vars`.
    all: &'a [String],
    /// The variables that have a value for each process of a set.
    locals: BTreeSet<&'a str>,
    /// The process of the action: `self`, or a single process's name.
    process: Option<&'a Process>,
    /// Whether the expression is a variable's first value.
    first: bool,
}

impl Names<'_> {
    /// What a local of a set is subscripted with: `self`, or in the actions of a process declared with `=` its value,
    /// as `pcal.trans` has it, which leaves the name alone in a first value.
    fn who(&self) -> Option<String> {
        let p = self.process.filter(|p| p.name.is_some())?;
        match () {
            () if p.among => Some("self".to_owned()),
            () if self.first => None,
            () => Some(layout(&p.id).join(" ")),
        }
    }

    /// The expression with each variable primed if it is in `primed`, and subscripted if it is a local of a set.
    fn rewrite(&self, e: &[Tk], primed: &BTreeSet<&str>) -> Result<Expr> {
        if let Some(t) = e.iter().enumerate().find(|(i, t)| t.text == "self" && !is_field(e, *i)).map(|x| x.1)
            && self.process.is_some_and(|p| p.name.is_some() && !p.among)
        {
            return Err(unsupported(t, "`self` in a process that is declared with `=`"));
        }
        substitute(e, &|name| {
            let name = self.all.iter().find(|v| *v == name)?;
            let mut text = name.clone();
            if primed.contains(name.as_str()) {
                text.push('\'');
            }
            if self.locals.contains(name.as_str())
                && let Some(who) = self.who()
            {
                text.push_str(&format!("[{who}]"));
            }
            let t = Tk { tok: Tok::Ident, text, line: 0, col: 0, bullet: false, newline: false, space: false };
            Some(vec![t])
        })
    }

    fn operand(&self, e: &[Tk], primed: &BTreeSet<&str>) -> Result<Doc> {
        Ok(operand(&self.rewrite(e, primed)?))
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
                Step::Goto(label) => {
                    primed.insert("pc");
                    out.push(match self.process {
                        Some(p) if p.name.is_some() => {
                            let who = if p.among { "self".to_owned() } else { layout(&p.id).join(" ") };
                            vec![format!("pc' = [pc EXCEPT ![{who}] = \"{label}\"]")]
                        }
                        _ => vec![format!("pc' = \"{label}\"")],
                    });
                }
                Step::Do(s) => match &s.kind {
                    Kind::Skip => out.push(text("TRUE")),
                    Kind::Await(c) => out.push(self.operand(c, primed)?),
                    Kind::Print(e) => {
                        let e = layout(&self.rewrite(e, primed)?);
                        out.push(join(after("PrintT(", e), text(")")));
                    }
                    Kind::Assert(c) => {
                        let c = after("Assert(", layout(&self.rewrite(c, primed)?));
                        let message = format!(", \"Failure of assertion at line {}, column {}.\")", s.at.line, s.at.col);
                        out.push(join(c, vec![message]));
                    }
                    Kind::Assign(all) => out.push(conj(self.assign(all, primed)?)),
                    _ => return Err(wrong(&s.at, "a statement that isn't cut into steps".into())),
                },
                Step::With(binders, body) => {
                    let mut heads = Vec::new();
                    for b in *binders {
                        if self.all.contains(&b.name.text) {
                            return Err(wrong(&b.name, format!("`{}` is a variable's name", b.name.text)));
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
                return Err(wrong(&l.var, format!("a label is missing here: `{name}` is assigned twice in one step")));
            }
            if !vars.iter().any(|v| v.text == *name) {
                vars.push(&l.var);
            }
            primed.insert(name);
        }
        let mut out = Vec::new();
        for var in vars {
            let name = var.text.as_str();
            let of: Vec<&Lhs> = all.iter().filter(|l| l.var.text == name).collect();
            let local = self.locals.contains(name);
            if of.len() > 1 && of.iter().any(|l| l.suffix.is_empty()) {
                return Err(wrong(var, format!("`{name}` is assigned twice")));
            }
            if !local && of[0].suffix.is_empty() {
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
                    vec![match self.who() {
                        Some(who) if local => format!("![{who}]"),
                        _ => "!".to_owned(),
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

/// Names that the translation gives a meaning of its own.
const OWN: &[&str] =
    &["pc", "vars", "self", "ProcSet", "Init", "Next", "Spec", "Terminating", "Termination", "stack", "defaultInitValue", "Done", "Error"];

/// Names that are declared twice would be renamed by `pcal.trans`: they are refused.
fn distinct(a: &Algorithm) -> Result<()> {
    let mut seen = BTreeSet::new();
    let mut add = |name: &Tk| {
        if OWN.contains(&name.text.as_str()) {
            Err(unsupported(name, &format!("`{}` as a name of the algorithm's own", name.text)))
        } else if seen.insert(name.text.clone()) {
            Ok(())
        } else {
            Err(unsupported(name, &format!("a second variable, process or label named `{}`", name.text)))
        }
    };
    for v in &a.vars {
        add(&v.name)?;
    }
    for p in &a.processes {
        if let Some(name) = &p.name {
            add(name)?;
        }
        for v in &p.vars {
            add(&v.name)?;
        }
        let mut all = Vec::new();
        labels(&p.body, &mut all);
        for l in all {
            add(&l.name)?;
        }
    }
    Ok(())
}

/// Every `goto` must name a label of its own process, or `Done`.
fn gotos(p: &Process) -> Result<()> {
    let mut all = Vec::new();
    labels(&p.body, &mut all);
    let lost = find_stmt(&p.body, &|k| matches!(k, Kind::Goto(to) if to.text != "Done" && !all.iter().any(|l| l.name.text == to.text)));
    match lost.map(|s| &s.kind) {
        Some(Kind::Goto(to)) => Err(wrong(to, format!("there is no label `{}` to go to here", to.text))),
        _ => Ok(()),
    }
}

/// A process that is one `while TRUE` and never says `goto Done`: it can't end.
fn endless(p: &Process) -> bool {
    matches!(&p.body[..], [Stmt { kind: Kind::While(c, _), .. }] if matches!(&c[..], [t] if t.tok == Tok::True))
        && find_stmt(&p.body, &|k| matches!(k, Kind::Goto(to) if to.text == "Done")).is_none()
}

/// The process's set of values of `self`, or its one value.
fn ids(p: &Process) -> Doc {
    if p.among { operand(&p.id) } else { join(join(text("{"), layout(&p.id)), text("}")) }
}

/// The TLA+ of an algorithm, the lines between the two of `TRANSLATION`.
#[expect(clippy::too_many_lines, reason = "the parts of a translation, in the order they are written")]
fn generate(a: &Algorithm) -> Result<String> {
    distinct(a)?;
    let multi = a.processes[0].name.is_some();
    let mut cuts = Vec::new();
    for p in &a.processes {
        gotos(p)?;
        let mut all = Vec::new();
        labels(&p.body, &mut all);
        if all.is_empty() {
            return Err(unsupported(&p.body[0].at, "an algorithm without labels, for which `pcal.trans` adds them,"));
        }
        cuts.push(Cut::all(&p.body)?);
    }
    // Where each process is one loop for ever, there is nothing for `pc` to say.
    let pc = !a.processes.iter().all(|p| {
        let mut all = Vec::new();
        labels(&p.body, &mut all);
        all.len() == 1 && endless(p) && find_stmt(&p.body, &|k| matches!(k, Kind::Goto(_))).is_none()
    });
    let mut globals: Vec<String> = a.vars.iter().map(|v| v.name.text.clone()).collect();
    if pc {
        globals.push("pc".into());
    }
    let locals: Vec<String> = a.processes.iter().flat_map(|p| &p.vars).map(|v| v.name.text.clone()).collect();
    let all: Vec<String> = globals.iter().chain(&locals).cloned().collect();
    if all.is_empty() {
        return Err(unsupported(&a.processes[0].body[0].at, "an algorithm without variables"));
    }
    let of_sets: BTreeSet<&str> = a.processes.iter().filter(|p| p.among).flat_map(|p| &p.vars).map(|v| v.name.text.as_str()).collect();
    let names = |process, first| Names { all: &all, locals: of_sets.clone(), process, first };
    let declare = |vars: &[String]| format!("{} {}", if vars.len() == 1 { "VARIABLE" } else { "VARIABLES" }, vars.join(", "));
    let mut out: Vec<String> = Vec::new();
    if a.vars.iter().chain(a.processes.iter().flat_map(|p| &p.vars)).any(|v| matches!(v.value, Value::Unset)) {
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
    let globals_of = a.vars.iter().map(|v| (v, None));
    let locals_of = a.processes.iter().flat_map(|p| p.vars.iter().map(move |v| (v, Some(p))));
    for (v, process) in globals_of.chain(locals_of) {
        let n = names(process, true);
        let name = &v.name.text;
        let among = process.filter(|p| p.among);
        let (in_, e) = match &v.value {
            Value::Is(e) => (false, n.operand(e, &none)?),
            Value::In(e) => (true, n.operand(e, &none)?),
            Value::Unset => (false, text("defaultInitValue")),
        };
        init.push(match (among, in_) {
            (None, false) => after(&format!("{name} = "), e),
            (None, true) => after(&format!("{name} \\in "), e),
            (Some(p), false) => join(join(after(&format!("{name} = [self \\in "), operand(&p.id)), after(" |-> ", e)), text("]")),
            (Some(p), true) => {
                let Value::In(of) = &v.value else { unreachable!("`in_` is for `\\in`") };
                if of.iter().any(|t| t.text == "self" || of_sets.contains(t.text.as_str())) {
                    return Err(unsupported(&v.name, "a local `\\in` a set that differs between processes"));
                }
                join(join(after(&format!("{name} \\in ["), operand(&p.id)), after(" -> ", e)), text("]"))
            }
        });
    }
    if pc {
        let first: Vec<&str> =
            cuts.iter().zip(&a.processes).map(|(_, p)| p.body[0].label.as_ref().map_or("", |l| l.name.text.as_str())).collect();
        init.push(match &a.processes[..] {
            [p] if p.name.is_none() => vec![format!("pc = \"{}\"", first[0])],
            [_] => vec![format!("pc = [self \\in ProcSet |-> \"{}\"]", first[0])],
            all => {
                let mut arms = Doc::new();
                for (i, (p, label)) in all.iter().zip(&first).enumerate() {
                    let head = if i == 0 { "CASE " } else { "  [] " };
                    let is = if p.among { "self \\in " } else { "self = " };
                    let of = if p.among { operand(&p.id) } else { layout(&p.id) };
                    arms.extend(join(after(&format!("{head}{is}"), of), vec![format!(" -> \"{label}\"")]));
                }
                join(after("pc = [self \\in ProcSet |-> ", arms), text("]"))
            }
        });
    }
    // A conjunction list even of one, which may itself be a list.
    out.extend(after("Init == ", if init.len() == 1 { init.remove(0) } else { conj(init) }));
    out.push(String::new());

    let mut next = Vec::new();
    let mut sets = Vec::new();
    for (p, actions) in a.processes.iter().zip(&cuts) {
        let n = names(Some(p), false);
        let param = if p.among { "(self)" } else { "" };
        let mut defined = Vec::new();
        for action in actions {
            let mut primed = BTreeSet::new();
            let mut items = Vec::new();
            if pc {
                let label = &action.label.name.text;
                items.push(match &p.name {
                    None => vec![format!("pc = \"{label}\"")],
                    Some(_) if p.among => vec![format!("pc[self] = \"{label}\"")],
                    Some(_) => vec![format!("{} = \"{label}\"", join(join(text("pc["), layout(&p.id)), text("]")).join(" "))],
                });
            }
            items.extend(n.steps(&action.steps, &mut primed)?);
            // Without `pc` a `goto` to the loop's own start says nothing.
            if !pc {
                items.retain(|d| !d[0].starts_with("pc' = "));
                primed.remove("pc");
            }
            let same: Vec<&str> = n.order().filter(|v| !primed.contains(v)).collect();
            if !same.is_empty() {
                items.push(Names::unchanged(&same));
            }
            let name = match &p.name {
                _ if pc => action.label.name.text.clone(),
                Some(name) => name.text.clone(),
                None => "Next".into(),
            };
            out.extend(after(&format!("{name}{param} == "), conj(items)));
            out.push(String::new());
            defined.push(format!("{name}{param}"));
        }
        match &p.name {
            Some(name) if pc => {
                out.push(format!("{}{param} == {}", name.text, defined.join(" \\/ ")));
                out.push(String::new());
            }
            _ => {}
        }
        match &p.name {
            Some(name) if p.among => {
                sets.push(join(after("(\\E self \\in ", operand(&p.id)), vec![format!(": {}(self))", name.text)]));
            }
            Some(name) => next.push(text(&name.text)),
            None => next.extend(defined.iter().map(|d| text(d))),
        }
    }
    next.append(&mut sets);
    let ends = pc && !a.processes.iter().any(endless);
    let done = if multi { "\\A self \\in ProcSet: pc[self] = \"Done\"" } else { "pc = \"Done\"" };
    if ends {
        out.push("(* Allow infinite stuttering to prevent deadlock on termination. *)".into());
        out.extend(after("Terminating == ", conj(vec![text(done), text("UNCHANGED vars")])));
        out.push(String::new());
        next.push(text("Terminating"));
    }
    if pc || multi {
        out.extend(after("Next == ", list("\\/ ", next)));
        out.push(String::new());
    }

    let mut spec = vec![text("Init /\\ [][Next]_vars")];
    if a.fair {
        spec.push(text("WF_vars(Next)"));
    }
    for (p, actions) in a.processes.iter().zip(&cuts) {
        let (Some(name), false) = (&p.name, p.fair == Fair::No) else { continue };
        let kind = if p.fair == Fair::Weak { "WF" } else { "SF" };
        let param = if p.among { "(self)" } else { "" };
        if !pc && let Some(l) = actions.iter().find(|a| a.label.modifier.is_some()) {
            return Err(unsupported(&l.label.name, "`+` or `-` on the label of a process that is one `while TRUE`"));
        }
        let left: Vec<String> =
            actions.iter().filter(|a| a.label.modifier == Some(Tok::Minus)).map(|a| format!("\"{}\"", a.label.name.text)).collect();
        let at = if p.among { "pc[self]".to_owned() } else { format!("pc[{}]", layout(&p.id).join(" ")) };
        let of = match &left[..] {
            [] => format!("{}{param}", name.text),
            [one] => format!("({at} # {one}) /\\ {}{param}", name.text),
            _ => format!("({at} \\notin {{{}}}) /\\ {}{param}", left.join(", "), name.text),
        };
        let mut parts = vec![format!("{kind}_vars({of})")];
        if p.fair == Fair::Weak {
            let strong = actions.iter().filter(|a| a.label.modifier == Some(Tok::Plus));
            parts.extend(strong.map(|a| format!("SF_vars({}{param})", a.label.name.text)));
        }
        let parts = parts.join(" /\\ ");
        spec.push(if p.among { join(after("\\A self \\in ", operand(&p.id)), vec![format!(" : {parts}")]) } else { vec![parts] });
    }
    out.extend(after("Spec == ", conj(spec)));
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

/// Where a `PlusCal options` statement is, which `pcal.trans` reads wherever in the module it stands.
fn options(text: &str) -> Option<usize> {
    text.match_indices("PlusCal")
        .map(|(at, word)| (at, &text[at + word.len()..]))
        .find_map(|(at, rest)| (rest.starts_with(char::is_whitespace) && rest.trim_start().starts_with("options")).then_some(at))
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

fn translate_here(module: &str) -> Result<String> {
    let (start, after_word, fair) = find(module).ok_or(Fail::NoAlgorithm)?;
    let place = |at: usize| {
        let line = module[..at].rfind('\n').map_or(0, |i| i + 1);
        (module[..at].matches('\n').count() + 1, module[line..at].chars().count() + 1)
    };
    let wrong = |at: usize, msg: &str| {
        let (line, col) = place(at);
        Fail::Wrong(line, col, msg.to_owned())
    };
    if let Some(at) = options(module) {
        let (line, col) = place(at);
        return Err(Fail::Unsupported(line, col, "`PlusCal options` isn't translated yet".to_owned()));
    }
    let Some(read) = uncommented(module, after_word) else {
        return Err(wrong(start, "the algorithm is before the module's first line"));
    };
    let mut parser = Parser::new(read);
    let algorithm = parser.algorithm(fair)?;
    let body = generate(&algorithm)?;
    let mut block = format!("\\* BEGIN TRANSLATION\n{body}\n\\* END TRANSLATION");
    if module.contains("\r\n") {
        block = block.replace("\r\n", "\n").replace('\n', "\r\n");
    }
    let comments = comments(module);
    let commented = |at: usize| comments.iter().any(|c| c.0 < at && at < c.1);
    let Some(&(opens, closes)) = comments.iter().find(|c| c.0 <= start && start < c.1) else {
        return Err(wrong(start, "the algorithm isn't in a `(* *)` comment"));
    };
    let found = earlier(module).map_err(|line| Fail::Wrong(line, 1, "there is no `\\* END TRANSLATION` after this".into()))?;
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

    #[test]
    fn what_is_not_translated_is_named() {
        for (algorithm, names) in [
            ("--algorithm a { variables x = 0; procedure p() { l: return } { l1: skip } }", "`procedure`"),
            ("--algorithm a variables x = 0; begin L: call p(); end algorithm", "`call`"),
            ("--algorithm a variables x = 0; begin x := 1; end algorithm", "without labels"),
            ("--algorithm a variables x = 0; process p = 1 variables x = 0; begin L: x := 1; end process end algorithm", "named `x`"),
            ("--algorithm a variables x = 0; process p = 1 begin L: x := self; end process end algorithm", "`self`"),
            ("--algorithm a { options -termination }", "`options`"),
        ] {
            let said = translate(&module(algorithm));
            assert!(matches!(&said, Err(Fail::Unsupported(_, _, m)) if m.contains(names)), "{algorithm}: {said:?}");
        }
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

    #[test]
    fn pluscal_options_anywhere_are_refused() {
        for module in [
            format!("---- MODULE T ----\n(* PlusCal options (sf) *)\n{ONE}\n====\n"),
            format!("---- MODULE T ----\n{ONE}\n\\* PlusCal options (wf)\n====\n"),
            format!("---- MODULE T ----\n{ONE}\n====\n(* PlusCal\n options (wf) *)\n"),
        ] {
            assert!(refused(&module).contains("`PlusCal options`"), "{module}");
        }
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

    /// Labels one after the other aren't in each other.
    #[test]
    fn an_algorithm_may_have_many_labels() {
        let labels = (0..100_000).map(|i| format!("L{i}: x := 1; ")).collect::<Vec<_>>().concat();
        assert!(translate(&module(&format!("--algorithm a variables x = 0; begin {labels}end algorithm"))).is_ok());
    }

    #[test]
    fn a_module_without_an_algorithm_is_not_translated() {
        assert_eq!(translate("---- MODULE T ----\n====\n"), Err(Fail::NoAlgorithm));
    }
}
