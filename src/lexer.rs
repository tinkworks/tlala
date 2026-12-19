//! TLA+ text to tokens. Comments are dropped; each token keeps its line and column (from 1, in
//! characters), which the parser needs: a junction list (`/\` or `\/` bullets) is laid out by column.
//! Text before the first `---- MODULE` line and after the `====` that ends it is not read.

use std::fmt;

/// One token.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Tok {
    Ident(String),
    Num(String),
    Str(String),
    /// An operator or punctuation, in one spelling: `\land` is `/\`, `=<` is `<=`, `/=` is `#`.
    Op(&'static str),
    /// A reserved word, `WF_` and `SF_` included.
    Kw(&'static str),
    /// Four or more `-`: the module's header and its separators.
    Dashes,
    /// Four or more `=`: the end of the module.
    End,
    Eof,
}

impl fmt::Display for Tok {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Tok::Ident(s) | Tok::Num(s) => write!(f, "`{s}`"),
            Tok::Str(s) => write!(f, "the string \"{s}\""),
            Tok::Op(s) | Tok::Kw(s) => write!(f, "`{s}`"),
            Tok::Dashes => f.write_str("a `----` line"),
            Tok::End => f.write_str("the module's end `====`"),
            Tok::Eof => f.write_str("the end of the file"),
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Token {
    pub(crate) tok: Tok,
    pub(crate) line: usize,
    pub(crate) col: usize,
}

/// Where the text can't be read as tokens.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct LexError {
    pub(crate) line: usize,
    pub(crate) col: usize,
    pub(crate) msg: String,
}

const KEYWORDS: &[&str] = &[
    "ACTION",
    "ASSUME",
    "ASSUMPTION",
    "AXIOM",
    "BOOLEAN",
    "CASE",
    "CHOOSE",
    "CONSTANT",
    "CONSTANTS",
    "COROLLARY",
    "DOMAIN",
    "ELSE",
    "ENABLED",
    "EXCEPT",
    "EXTENDS",
    "FALSE",
    "IF",
    "IN",
    "INSTANCE",
    "LAMBDA",
    "LEMMA",
    "LET",
    "LOCAL",
    "MODULE",
    "OTHER",
    "PROPOSITION",
    "RECURSIVE",
    "STRING",
    "SUBSET",
    "THEN",
    "THEOREM",
    "TRUE",
    "UNCHANGED",
    "UNION",
    "VARIABLE",
    "VARIABLES",
    "WITH",
];

/// Symbols, each with the spelling the parser matches. Longest first: the lexer takes the first
/// that matches.
const SYMBOLS: &[(&str, &str)] = &[
    ("-+->", "-+->"),
    ("<=>", "<=>"),
    ("|->", "|->"),
    ("=>", "=>"),
    ("==", "=="),
    ("=<", "<="),
    ("<=", "<="),
    (">=", ">="),
    ("/=", "#"),
    ("/\\", "/\\"),
    ("\\/", "\\/"),
    ("->", "->"),
    ("<-", "<-"),
    ("<<", "<<"),
    (">>", ">>"),
    ("<>", "<>"),
    ("[]", "[]"),
    ("..", ".."),
    ("::", "::"),
    (":>", ":>"),
    ("@@", "@@"),
    ("~>", "~>"),
    ("-.", "-."),
    ("=", "="),
    ("#", "#"),
    ("<", "<"),
    (">", ">"),
    ("+", "+"),
    ("-", "-"),
    ("*", "*"),
    ("/", "/"),
    ("%", "%"),
    ("^", "^"),
    ("~", "~"),
    ("[", "["),
    ("]", "]"),
    ("(", "("),
    (")", ")"),
    ("{", "{"),
    ("}", "}"),
    (",", ","),
    (":", ":"),
    ("!", "!"),
    ("@", "@"),
    ("'", "'"),
    (".", "."),
    ("|", "|"),
];

/// `\word` operators, with the spelling the parser matches.
const BACKSLASH: &[(&str, &str)] = &[
    ("A", "\\A"),
    ("AA", "\\AA"),
    ("E", "\\E"),
    ("EE", "\\EE"),
    ("X", "\\X"),
    ("cap", "\\cap"),
    ("cdot", "\\cdot"),
    ("circ", "\\o"),
    ("cup", "\\cup"),
    ("div", "\\div"),
    ("equiv", "<=>"),
    ("geq", ">="),
    ("in", "\\in"),
    ("intersect", "\\cap"),
    ("land", "/\\"),
    ("leq", "<="),
    ("lnot", "~"),
    ("lor", "\\/"),
    ("neg", "~"),
    ("notin", "\\notin"),
    ("o", "\\o"),
    ("prec", "\\prec"),
    ("preceq", "\\preceq"),
    ("sqsubseteq", "\\sqsubseteq"),
    ("subset", "\\subset"),
    ("subseteq", "\\subseteq"),
    ("succ", "\\succ"),
    ("succeq", "\\succeq"),
    ("supset", "\\supset"),
    ("supseteq", "\\supseteq"),
    ("times", "\\X"),
    ("union", "\\cup"),
];

/// The tokens of the first module in `src`, ending with `End` (or `Eof` if it has none) and `Eof`.
pub(crate) fn lex(src: &str) -> Result<Vec<Token>, LexError> {
    let Some(first) = header_line(src) else {
        return Err(LexError { line: 1, col: 1, msg: "no `---- MODULE Name ----` line".into() });
    };
    let mut lx = Lexer { chars: src.chars().collect(), pos: 0, line: 1, col: 1, out: Vec::new() };
    while lx.line < first {
        lx.bump();
    }
    lx.run()?;
    Ok(lx.out)
}

/// The line (from 1) of the module header: four dashes, then `MODULE`.
fn header_line(src: &str) -> Option<usize> {
    src.lines()
        .position(|l| {
            let t = l.trim_start();
            t.starts_with("----") && t.trim_start_matches('-').trim_start().starts_with("MODULE")
        })
        .map(|i| i + 1)
}

struct Lexer {
    chars: Vec<char>,
    pos: usize,
    line: usize,
    col: usize,
    out: Vec<Token>,
}

impl Lexer {
    fn at(&self, k: usize) -> Option<char> {
        self.chars.get(self.pos + k).copied()
    }

    fn starts(&self, s: &str) -> bool {
        s.chars().enumerate().all(|(k, c)| self.at(k) == Some(c))
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.at(0)?;
        self.pos += 1;
        if c == '\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(c)
    }

    fn err<T>(line: usize, col: usize, msg: impl Into<String>) -> Result<T, LexError> {
        Err(LexError { line, col, msg: msg.into() })
    }

    fn push(&mut self, tok: Tok, line: usize, col: usize) {
        self.out.push(Token { tok, line, col });
    }

    fn run(&mut self) -> Result<(), LexError> {
        while let Some(c) = self.at(0) {
            let (line, col) = (self.line, self.col);
            if c.is_whitespace() {
                self.bump();
            } else if self.starts("\\*") {
                while self.at(0).is_some_and(|c| c != '\n') {
                    self.bump();
                }
            } else if self.starts("(*") {
                self.block_comment(line, col)?;
            } else if self.starts("----") {
                while self.at(0) == Some('-') {
                    self.bump();
                }
                self.push(Tok::Dashes, line, col);
            } else if self.starts("====") {
                self.push(Tok::End, line, col);
                break;
            } else if c == '"' {
                let s = self.string(line, col)?;
                self.push(Tok::Str(s), line, col);
            } else if c == '_' && self.after_bracket() {
                self.bump();
                self.push(Tok::Op("_"), line, col);
            } else if c.is_ascii_alphanumeric() || c == '_' {
                self.word(line, col);
            } else if c == '\\' && self.at(1).is_some_and(|c| c.is_ascii_alphabetic()) {
                self.backslash(line, col)?;
            } else if let Some(&(text, op)) = SYMBOLS.iter().find(|(text, _)| self.starts(text)) {
                for _ in 0..text.chars().count() {
                    self.bump();
                }
                self.push(Tok::Op(op), line, col);
            } else if c == '\\' {
                self.bump();
                self.push(Tok::Op("\\"), line, col);
            } else {
                return Self::err(line, col, format!("unexpected character `{c}`"));
            }
        }
        let (line, col) = (self.line, self.col);
        self.push(Tok::Eof, line, col);
        Ok(())
    }

    /// `_` right after `]` or `>>`: the subscript of `[A]_v` or `<<A>>_v`.
    fn after_bracket(&self) -> bool {
        self.pos > 0
            && matches!(self.chars[self.pos - 1], ']' | '>')
            && self.out.last().is_some_and(|t| matches!(t.tok, Tok::Op("]" | ">>")))
    }

    fn block_comment(&mut self, line: usize, col: usize) -> Result<(), LexError> {
        let mut depth = 0usize;
        loop {
            if self.starts("(*") {
                self.bump();
                self.bump();
                depth += 1;
            } else if self.starts("*)") {
                self.bump();
                self.bump();
                depth -= 1;
                if depth == 0 {
                    return Ok(());
                }
            } else if self.bump().is_none() {
                return Self::err(line, col, "a `(*` comment that never ends");
            }
        }
    }

    fn string(&mut self, line: usize, col: usize) -> Result<String, LexError> {
        self.bump();
        let mut s = String::new();
        loop {
            match self.bump() {
                Some('"') => return Ok(s),
                Some('\\') => match self.bump() {
                    Some('n') => s.push('\n'),
                    Some('t') => s.push('\t'),
                    Some(c @ ('"' | '\\')) => s.push(c),
                    _ => return Self::err(line, col, "an unknown escape in a string"),
                },
                Some('\n') | None => return Self::err(line, col, "a string that never ends"),
                Some(c) => s.push(c),
            }
        }
    }

    fn word(&mut self, line: usize, col: usize) {
        let mut w = String::new();
        while let Some(c) = self.at(0).filter(|c| c.is_ascii_alphanumeric() || *c == '_') {
            w.push(c);
            self.bump();
        }
        for fair in ["WF_", "SF_"] {
            if let Some(rest) = w.strip_prefix(fair) {
                self.push(Tok::Kw(fair), line, col);
                if !rest.is_empty() {
                    self.push(Tok::Ident(rest.to_owned()), line, col + 3);
                }
                return;
            }
        }
        let tok = if w == "_" {
            Tok::Op("_")
        } else if w.chars().all(|c| c.is_ascii_digit()) {
            Tok::Num(w)
        } else if let Some(kw) = KEYWORDS.iter().find(|k| **k == w) {
            Tok::Kw(kw)
        } else {
            Tok::Ident(w)
        };
        self.push(tok, line, col);
    }

    fn backslash(&mut self, line: usize, col: usize) -> Result<(), LexError> {
        self.bump();
        let mut w = String::new();
        while let Some(c) = self.at(0).filter(char::is_ascii_alphabetic) {
            w.push(c);
            self.bump();
        }
        match BACKSLASH.iter().find(|(name, _)| *name == w) {
            Some(&(_, op)) => {
                self.push(Tok::Op(op), line, col);
                Ok(())
            }
            None => Self::err(line, col, format!("an operator tlala doesn't know: `\\{w}`")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toks(src: &str) -> Vec<Tok> {
        lex(&format!("---- MODULE M ----\n{src}\n====")).unwrap().into_iter().map(|t| t.tok).skip(4).collect()
    }

    #[test]
    fn spellings_are_one_each() {
        assert_eq!(
            toks(r"a \land b \lor ~c /= d =< e \union f"),
            [
                Tok::Ident("a".into()),
                Tok::Op("/\\"),
                Tok::Ident("b".into()),
                Tok::Op("\\/"),
                Tok::Op("~"),
                Tok::Ident("c".into()),
                Tok::Op("#"),
                Tok::Ident("d".into()),
                Tok::Op("<="),
                Tok::Ident("e".into()),
                Tok::Op("\\cup"),
                Tok::Ident("f".into()),
                Tok::End,
                Tok::Eof,
            ]
        );
    }

    #[test]
    fn comments_nest_and_subscripts_split() {
        assert_eq!(
            toks("(* a (* b *) c *) [][N]_vars WF_vars(N) 1..2 S \\ T"),
            [
                Tok::Op("[]"),
                Tok::Op("["),
                Tok::Ident("N".into()),
                Tok::Op("]"),
                Tok::Op("_"),
                Tok::Ident("vars".into()),
                Tok::Kw("WF_"),
                Tok::Ident("vars".into()),
                Tok::Op("("),
                Tok::Ident("N".into()),
                Tok::Op(")"),
                Tok::Num("1".into()),
                Tok::Op(".."),
                Tok::Num("2".into()),
                Tok::Ident("S".into()),
                Tok::Op("\\"),
                Tok::Ident("T".into()),
                Tok::End,
                Tok::Eof,
            ]
        );
    }

    #[test]
    fn text_outside_the_module_is_not_read() {
        let t = lex("notes ` here\n---- MODULE M ----\nx\n====\n` more").unwrap();
        assert_eq!(t[4].tok, Tok::Ident("x".into()));
        assert_eq!((t[4].line, t[4].col), (3, 1));
        assert_eq!(t.last().map(|t| &t.tok), Some(&Tok::Eof));
    }

    #[test]
    fn errors_say_where() {
        let e = lex("---- MODULE M ----\n  (* open").unwrap_err();
        assert_eq!((e.line, e.col), (2, 3));
        assert!(lex("no module").is_err());
        let e = lex("---- MODULE M ----\n x \\foo y").unwrap_err();
        assert_eq!((e.line, e.col), (2, 4));
    }
}
