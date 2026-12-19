//! Tokens to a [`Module`]. Expressions are parsed by precedence, as in the TLA+ book's table; a
//! junction list ends where a token sits at or left of its bullets' column.

use crate::ast::{Bound, Decl, Def, Expr, Module, Pattern, Sel, Unit};
use crate::lexer::{Tok, Token, lex};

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

/// Parses the first module in `src`.
pub(crate) fn parse(src: &str) -> Result<Module> {
    let toks = lex(src).map_err(|e| ParseError { line: e.line, col: e.col, msg: e.msg, unsupported: false })?;
    Parser { toks, pos: 0, fences: Vec::new() }.module()
}

static EOF: Tok = Tok::Eof;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Assoc {
    Left,
    Right,
    None,
}

/// The infix operators: precedence (higher binds tighter) and associativity.
fn infix(tok: &Tok) -> Option<(&'static str, u8, Assoc)> {
    let Tok::Op(op) = tok else { return None };
    let (prec, assoc) = match *op {
        "=>" => (1, Assoc::Right),
        "<=>" | "~>" | "-+->" => (2, Assoc::None),
        "/\\" | "\\/" => (3, Assoc::Left),
        "=" | "#" | "<" | ">" | "<=" | ">=" | "\\in" | "\\notin" | "\\subseteq" | "\\subset" | "\\supseteq" | "\\supset" | "\\prec"
        | "\\preceq" | "\\succ" | "\\succeq" | "\\sqsubseteq" => (5, Assoc::None),
        "@@" => (6, Assoc::Left),
        ":>" => (7, Assoc::None),
        "\\cup" | "\\cap" | "\\" => (8, Assoc::Left),
        ".." => (9, Assoc::None),
        "+" | "%" | "\\X" => (10, Assoc::Left),
        "-" => (11, Assoc::Left),
        "*" | "/" | "\\div" | "\\o" | "\\cdot" => (13, Assoc::Left),
        "^" => (14, Assoc::None),
        _ => return None,
    };
    Some((op, prec, assoc))
}

/// Binds tighter than every infix operator: application, fields, primes.
const POSTFIX: u8 = 16;

struct Parser {
    toks: Vec<Token>,
    pos: usize,
    /// The columns of the junction lists being read, innermost last.
    fences: Vec<usize>,
}

impl Parser {
    fn raw(&self) -> &Token {
        &self.toks[self.pos.min(self.toks.len() - 1)]
    }

    /// The next token, or `Eof` when it sits at or left of the innermost junction list's bullets.
    fn peek(&self) -> &Tok {
        let t = self.raw();
        match self.fences.last() {
            Some(&c) if t.col <= c => &EOF,
            _ => &t.tok,
        }
    }

    fn peek_at(&self, k: usize) -> &Tok {
        &self.toks[(self.pos + k).min(self.toks.len() - 1)].tok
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

    fn unsupported<T>(&self, what: &str) -> Result<T> {
        let t = self.raw();
        Err(ParseError { line: t.line, col: t.col, msg: format!("{what} is valid TLA+ that tlala doesn't read yet"), unsupported: true })
    }

    fn expect(&mut self, tok: &Tok) -> Result<()> {
        if self.eat(tok) { Ok(()) } else { self.fail(format!("expected {tok}, found {}", self.peek())) }
    }

    fn ident(&mut self) -> Result<String> {
        match self.next() {
            Tok::Ident(s) => Ok(s),
            t => {
                self.pos -= usize::from(t != Tok::Eof);
                self.fail(format!("expected a name, found {t}"))
            }
        }
    }

    /// Runs `f`, and on failure puts the position back: for the forms that start alike.
    fn attempt<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Option<T> {
        let (pos, depth) = (self.pos, self.fences.len());
        let r = f(self).ok();
        if r.is_none() {
            self.pos = pos;
            self.fences.truncate(depth);
        }
        r
    }

    // Module and units.

    fn module(&mut self) -> Result<Module> {
        self.expect(&Tok::Dashes)?;
        self.expect(&Tok::Kw("MODULE"))?;
        let name = self.ident()?;
        self.expect(&Tok::Dashes)?;
        let mut extends = Vec::new();
        if self.eat(&Tok::Kw("EXTENDS")) {
            extends = self.comma_list(Self::ident)?;
        }
        let mut units = Vec::new();
        loop {
            match self.peek().clone() {
                Tok::End | Tok::Eof => break,
                Tok::Dashes => {
                    self.pos += 1;
                }
                _ => units.push(self.unit()?),
            }
        }
        Ok(Module { name, extends, units })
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
                self.skip_label();
                Ok(Unit::Assume(self.expr(0)?))
            }
            Tok::Kw("THEOREM" | "LEMMA" | "PROPOSITION" | "COROLLARY") => {
                self.pos += 1;
                self.skip_label();
                Ok(Unit::Theorem(self.expr(0)?))
            }
            Tok::Kw("RECURSIVE") => {
                self.pos += 1;
                Ok(Unit::Recursive(self.comma_list(Self::decl)?))
            }
            Tok::Kw("LOCAL") => {
                self.pos += 1;
                let mut d = self.def()?;
                d.local = true;
                Ok(Unit::Def(d))
            }
            Tok::Kw("INSTANCE") => self.unsupported("`INSTANCE`"),
            Tok::Ident(_) => Ok(Unit::Def(self.def()?)),
            t => self.fail(format!("expected a definition or a declaration, found {t}")),
        }
    }

    /// `Name ==` before an assumption or a theorem.
    fn skip_label(&mut self) {
        if matches!(self.peek(), Tok::Ident(_)) && self.peek_at(1) == &Tok::Op("==") {
            self.pos += 2;
        }
    }

    fn comma_list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let mut out = vec![item(self)?];
        while self.eat(&Tok::Op(",")) {
            out.push(item(self)?);
        }
        Ok(out)
    }

    /// `Name` or `Name(_, _)`.
    fn decl(&mut self) -> Result<Decl> {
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

    /// A parameter of a definition: `x` or `F(_, _)`.
    fn param(&mut self) -> Result<Decl> {
        if matches!(self.peek(), Tok::Ident(_)) && self.peek_at(1) == &Tok::Op("(") {
            return self.decl();
        }
        Ok(Decl { name: self.ident()?, arity: 0 })
    }

    fn def(&mut self) -> Result<Def> {
        let line = self.raw().line;
        let name = self.ident()?;
        let mut params = Vec::new();
        let mut fn_bounds = Vec::new();
        if self.eat(&Tok::Op("(")) {
            params = self.comma_list(Self::param)?;
            self.expect(&Tok::Op(")"))?;
        } else if self.eat(&Tok::Op("[")) {
            fn_bounds = self.bounds(false)?;
            self.expect(&Tok::Op("]"))?;
        }
        if !self.is(&Tok::Op("==")) {
            if infix(self.peek()).is_some() || matches!(self.peek(), Tok::Ident(_)) {
                return self.unsupported("defining an infix or postfix operator");
            }
            return self.fail(format!("expected `==` after `{name}`, found {}", self.peek()));
        }
        self.pos += 1;
        let body = self.expr(0)?;
        Ok(Def { name, params, fn_bounds, body, local: false, line })
    }

    // Expressions.

    fn expr(&mut self, min: u8) -> Result<Expr> {
        let mut left = self.prefix()?;
        loop {
            left = match self.peek() {
                Tok::Op("'") => {
                    self.pos += 1;
                    Expr::Prime(Box::new(left))
                }
                Tok::Op("[") => {
                    self.pos += 1;
                    let args = self.comma_list(|p| p.expr(0))?;
                    self.expect(&Tok::Op("]"))?;
                    Expr::Apply(Box::new(left), args)
                }
                Tok::Op(".") if matches!(self.peek_at(1), Tok::Ident(_)) => {
                    self.pos += 1;
                    Expr::Field(Box::new(left), self.ident()?)
                }
                tok => {
                    let Some((op, prec, assoc)) = infix(tok) else { break };
                    if prec < min {
                        break;
                    }
                    self.pos += 1;
                    let right = self.expr(if assoc == Assoc::Right { prec } else { prec + 1 })?;
                    let e = Expr::Infix(op, Box::new(left), Box::new(right));
                    if assoc == Assoc::None && infix(self.peek()).is_some_and(|(_, p, _)| p == prec) {
                        return self.fail(format!("`{op}` doesn't chain: add parentheses"));
                    }
                    e
                }
            };
        }
        Ok(left)
    }

    #[expect(clippy::too_many_lines, reason = "one arm per form: TLA+ has many")]
    fn prefix(&mut self) -> Result<Expr> {
        let tok = self.peek().clone();
        let col = self.raw().col;
        match tok {
            Tok::Ident(name) => {
                self.pos += 1;
                if self.is(&Tok::Op("!")) {
                    return self.unsupported("an instance's operator `M!Op`");
                }
                if self.eat(&Tok::Op("(")) {
                    let args = self.comma_list(|p| p.expr(0))?;
                    self.expect(&Tok::Op(")"))?;
                    return Ok(Expr::Call(name, args));
                }
                Ok(Expr::Name(name))
            }
            Tok::Num(n) => {
                self.pos += 1;
                Ok(Expr::Num(n))
            }
            Tok::Str(s) => {
                self.pos += 1;
                Ok(Expr::Str(s))
            }
            Tok::Kw(kw @ ("TRUE" | "FALSE")) => {
                self.pos += 1;
                Ok(Expr::Bool(kw == "TRUE"))
            }
            Tok::Kw(kw @ ("BOOLEAN" | "STRING")) => {
                self.pos += 1;
                Ok(Expr::Name(kw.to_owned()))
            }
            Tok::Op("@") => {
                self.pos += 1;
                Ok(Expr::At)
            }
            Tok::Op("(") => {
                self.pos += 1;
                // A parenthesis lifts the fence: what's inside may sit anywhere.
                let saved = std::mem::take(&mut self.fences);
                let e = self.expr(0);
                self.fences = saved;
                let e = e?;
                self.expect(&Tok::Op(")"))?;
                Ok(e)
            }
            Tok::Op(op @ ("/\\" | "\\/")) => self.junction(op, col),
            Tok::Op("~") => self.unary("~", 4),
            Tok::Op("-" | "-.") => self.unary("-", 12),
            Tok::Op(op @ ("[]" | "<>")) => self.unary(op, 4),
            Tok::Kw(kw @ ("SUBSET" | "UNION" | "DOMAIN")) => self.unary(kw, 9),
            Tok::Kw(kw @ ("ENABLED" | "UNCHANGED")) => self.unary(kw, 4),
            Tok::Op(q @ ("\\A" | "\\E")) => {
                self.pos += 1;
                let bounds = self.bounds(true)?;
                self.expect(&Tok::Op(":"))?;
                let body = Box::new(self.expr(0)?);
                Ok(if q == "\\A" { Expr::Forall(bounds, body) } else { Expr::Exists(bounds, body) })
            }
            Tok::Op("\\AA" | "\\EE") => self.unsupported("temporal quantification"),
            Tok::Kw("CHOOSE") => {
                self.pos += 1;
                let var = self.pattern()?;
                let set = if self.eat(&Tok::Op("\\in")) { Some(Box::new(self.expr(0)?)) } else { None };
                self.expect(&Tok::Op(":"))?;
                Ok(Expr::Choose(var, set, Box::new(self.expr(0)?)))
            }
            Tok::Kw("LAMBDA") => {
                self.pos += 1;
                let params = self.comma_list(Self::ident)?;
                self.expect(&Tok::Op(":"))?;
                Ok(Expr::Lambda(params, Box::new(self.expr(0)?)))
            }
            Tok::Kw("IF") => {
                self.pos += 1;
                let c = self.expr(0)?;
                self.expect(&Tok::Kw("THEN"))?;
                let t = self.expr(0)?;
                self.expect(&Tok::Kw("ELSE"))?;
                let e = self.expr(0)?;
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
                Ok(Expr::Let(defs, Box::new(self.expr(0)?)))
            }
            Tok::Kw(kw @ ("WF_" | "SF_")) => {
                self.pos += 1;
                let sub = if self.is(&Tok::Op("<<")) { self.prefix()? } else { Expr::Name(self.ident()?) };
                self.expect(&Tok::Op("("))?;
                let action = self.expr(0)?;
                self.expect(&Tok::Op(")"))?;
                Ok(Expr::Fair(kw == "SF_", Box::new(sub), Box::new(action)))
            }
            Tok::Op("{") => self.braces(),
            Tok::Op("[") => self.brackets(),
            Tok::Op("<<") => {
                self.pos += 1;
                let items = if self.is(&Tok::Op(">>")) { Vec::new() } else { self.comma_list(|p| p.expr(0))? };
                self.expect(&Tok::Op(">>"))?;
                if self.eat(&Tok::Op("_")) {
                    let Ok([action]) = <[Expr; 1]>::try_from(items) else {
                        return self.fail("`<<A>>_v` takes one action");
                    };
                    return Ok(Expr::AngleAction(Box::new(action), Box::new(self.expr(POSTFIX)?)));
                }
                Ok(Expr::Tuple(items))
            }
            Tok::Kw("INSTANCE") => self.unsupported("`INSTANCE`"),
            t => self.fail(format!("expected an expression, found {t}")),
        }
    }

    fn unary(&mut self, op: &'static str, prec: u8) -> Result<Expr> {
        self.pos += 1;
        Ok(Expr::Prefix(op, Box::new(self.expr(prec)?)))
    }

    /// Bullets of `op` at column `col`: each item ends at a token at or left of that column.
    fn junction(&mut self, op: &'static str, col: usize) -> Result<Expr> {
        let mut items = Vec::new();
        loop {
            self.pos += 1;
            self.fences.push(col);
            let item = self.expr(0);
            self.fences.pop();
            items.push(item?);
            let t = self.raw();
            let outside = self.fences.last().is_some_and(|&c| t.col <= c);
            if outside || t.col != col || t.tok != Tok::Op(op) {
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
                other = Some(Box::new(self.expr(0)?));
                break;
            }
            let cond = self.expr(0)?;
            self.expect(&Tok::Op("->"))?;
            arms.push((cond, self.expr(0)?));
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

    /// `x, y \in S, z \in T`, or with `unbounded` also `x, y` alone.
    fn bounds(&mut self, unbounded: bool) -> Result<Vec<Bound>> {
        let mut out = Vec::new();
        loop {
            let mut vars = vec![self.pattern()?];
            while self.eat(&Tok::Op(",")) {
                vars.push(self.pattern()?);
            }
            if self.eat(&Tok::Op("\\in")) {
                out.push(Bound { vars, set: Some(self.expr(0)?) });
                if self.eat(&Tok::Op(",")) {
                    continue;
                }
            } else if unbounded {
                out.push(Bound { vars, set: None });
            } else {
                return self.fail(format!("expected `\\in`, found {}", self.peek()));
            }
            return Ok(out);
        }
    }

    fn braces(&mut self) -> Result<Expr> {
        self.pos += 1;
        if self.eat(&Tok::Op("}")) {
            return Ok(Expr::SetEnum(Vec::new()));
        }
        let filter = self.attempt(|p| {
            let vars = vec![p.pattern()?];
            p.expect(&Tok::Op("\\in"))?;
            let set = p.expr(0)?;
            p.expect(&Tok::Op(":"))?;
            Ok(Bound { vars, set: Some(set) })
        });
        if let Some(bound) = filter {
            let pred = self.expr(0)?;
            self.expect(&Tok::Op("}"))?;
            return Ok(Expr::SetFilter(Box::new(bound), Box::new(pred)));
        }
        let first = self.expr(0)?;
        if self.eat(&Tok::Op(":")) {
            let bounds = self.bounds(false)?;
            self.expect(&Tok::Op("}"))?;
            return Ok(Expr::SetMap(Box::new(first), bounds));
        }
        let mut items = vec![first];
        while self.eat(&Tok::Op(",")) {
            items.push(self.expr(0)?);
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
                Ok((name, p.expr(0)?))
            })?;
            self.expect(&Tok::Op("]"))?;
            return Ok(if set { Expr::RecordSet(fields) } else { Expr::Record(fields) });
        }
        let function = self.attempt(|p| {
            let b = p.bounds(false)?;
            p.expect(&Tok::Op("|->"))?;
            Ok(b)
        });
        if let Some(bounds) = function {
            let body = self.expr(0)?;
            self.expect(&Tok::Op("]"))?;
            return Ok(Expr::Function(bounds, Box::new(body)));
        }
        let first = self.expr(0)?;
        if self.eat(&Tok::Op("->")) {
            let range = self.expr(0)?;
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
            return Ok(Expr::BoxAction(Box::new(first), Box::new(self.expr(POSTFIX)?)));
        }
        self.fail("`[A]` needs a subscript: `[A]_vars`")
    }

    /// `![a][b].c = e` in an `EXCEPT`.
    fn update(&mut self) -> Result<(Vec<Sel>, Expr)> {
        self.expect(&Tok::Op("!"))?;
        let mut path = Vec::new();
        loop {
            if self.eat(&Tok::Op("[")) {
                path.push(Sel::Index(self.comma_list(|p| p.expr(0))?));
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
        Ok((path, self.expr(0)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An expression as a short s-expression, to compare shapes.
    fn sx(e: &Expr) -> String {
        let all = |es: &[Expr]| es.iter().map(sx).collect::<Vec<_>>().join(" ");
        match e {
            Expr::Name(s) | Expr::Num(s) => s.clone(),
            Expr::Str(s) => format!("{s:?}"),
            Expr::Bool(b) => b.to_string(),
            Expr::At => "@".into(),
            Expr::Call(f, a) => format!("({f} {})", all(a)),
            Expr::Apply(f, a) => format!("([] {} {})", sx(f), all(a)),
            Expr::Field(r, f) => format!("(. {} {f})", sx(r)),
            Expr::Prefix(op, a) => format!("({op} {})", sx(a)),
            Expr::Infix(op, a, b) => format!("({op} {} {})", sx(a), sx(b)),
            Expr::Prime(a) => format!("(' {})", sx(a)),
            Expr::And(es) => format!("(and {})", all(es)),
            Expr::Or(es) => format!("(or {})", all(es)),
            Expr::Forall(_, b) => format!("(A {})", sx(b)),
            Expr::Exists(_, b) => format!("(E {})", sx(b)),
            Expr::If(c, t, f) => format!("(if {} {} {})", sx(c), sx(t), sx(f)),
            Expr::Tuple(es) => format!("(<< {})", all(es)),
            Expr::SetEnum(es) => format!("({{}} {})", all(es)),
            Expr::SetFilter(_, p) => format!("(filter {})", sx(p)),
            Expr::SetMap(e, _) => format!("(map {})", sx(e)),
            Expr::Except(f, u) => format!("(except {} {})", sx(f), u.len()),
            Expr::BoxAction(a, v) => format!("([]_ {} {})", sx(a), sx(v)),
            Expr::Let(d, b) => format!("(let {} {})", d.len(), sx(b)),
            other => format!("{other:?}").split(['(', ' ']).next().unwrap_or("?").to_owned(),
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
        assert_eq!(body("\\A x \\in S : x = 1 /\\ y"), "(A (/\\ (= x 1) y))");
    }

    #[test]
    fn junction_lists_end_at_their_column() {
        let src = "  /\\ a\n  /\\ \\/ b\n     \\/ c\n  /\\ d";
        assert_eq!(body(src), "(and a (or b c) d)");
        let src = "  \\/ p\n  \\/ \\E m \\in S :\n       \\/ q\n       \\/ r\n  \\/ s";
        assert_eq!(body(src), "(or p (E (or q r)) s)");
        // A conjunction written inline in a bullet is an infix, not a new list.
        assert_eq!(body("  /\\ a /\\ b => c\n  /\\ d"), "(and (=> (/\\ a b) c) d)");
    }

    #[test]
    fn brackets_braces_and_actions() {
        assert_eq!(body("[x \\in S |-> 0]"), "Function");
        assert_eq!(body("[a |-> 1, b |-> 2]"), "Record");
        assert_eq!(body("[a : S, b : T]"), "RecordSet");
        assert_eq!(body("[S -> T]"), "FunctionSet");
        assert_eq!(body("[f EXCEPT ![a] = @ + 1, !.b = 2]"), "(except f 2)");
        assert_eq!(body("{x \\in S : x > 1}"), "(filter (> x 1))");
        assert_eq!(body("{s.id : s \\in S}"), "(map (. s id))");
        assert_eq!(body("{x \\in S}"), "({} (\\in x S))");
        assert_eq!(body("Init /\\ [][Next]_vars"), "(/\\ Init ([] ([]_ Next vars)))");
        assert_eq!(body("<<>>"), "(<< )");
    }

    #[test]
    fn let_case_and_if() {
        assert_eq!(body("LET a == 1\n    b == 2\nIN a + b"), "(let 2 (+ a b))");
        assert_eq!(body("CASE x = 1 -> a [] OTHER -> b"), "Case");
        assert_eq!(body("IF a THEN b ELSE c + 1"), "(if a b (+ c 1))");
    }

    #[test]
    fn errors_name_the_place_and_unsupported_forms_say_so() {
        let e = parse("---- MODULE M ----\nX == (a + \n====").unwrap_err();
        assert_eq!((e.line, e.col, e.unsupported), (3, 1, false));
        let e = parse("---- MODULE M ----\nI == INSTANCE N\n====").unwrap_err();
        assert!(e.unsupported, "{e:?}");
        let e = parse("---- MODULE M ----\nX == a = b = c\n====").unwrap_err();
        assert!(e.msg.contains("doesn't chain"), "{e:?}");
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

    /// Every prefix of a real spec is an error or a module, never a panic.
    #[test]
    fn truncated_specs_never_panic() {
        for src in crate::SPECS {
            let chars: Vec<char> = src.chars().collect();
            for end in (0..chars.len()).step_by(61) {
                let cut: String = chars[..end].iter().collect();
                let _ = parse(&cut);
            }
        }
    }
}
