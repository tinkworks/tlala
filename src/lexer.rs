//! TLA+ text to tokens. Comments are dropped; each token keeps its line and column (from 1, in
//! characters), which the parser needs: a junction list (`/\` or `\/` bullets) is laid out by column.
//! Text before the first `---- MODULE`, wherever it stands on its line, and after the `====` that ends
//! that module is not read.

use std::fmt;

/// One token.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Tok {
    Ident(String),
    Num(String),
    Str(String),
    /// An operator or punctuation, in one spelling: `\land` is `/\`, `=<` is `<=`, `/=` is `#`.
    Op(&'static str),
    /// A reserved word, `WF_`, `SF_`, `[]ASSUME` and `[]PROVE` included.
    Kw(&'static str),
    /// The start of a proof step or a reference to one, as written: `<1>2.`, `<1>a`, `<*>`, `<+>.`.
    Step(String),
    /// Four or more `-`, spaces or none, then `MODULE`: the start of a module, nested ones included.
    Begin,
    /// Four or more `-`: the end of a module's header, and its separators.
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
            Tok::Step(s) => write!(f, "the step `{s}`"),
            Tok::Begin => f.write_str("a `---- MODULE` line"),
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
    /// The column with tab stops every 8, as SANY counts: a junction list is laid out by these.
    pub(crate) stop: usize,
    /// Written `/\` or `\/`: only these can be a list's bullets. `\land` and `\lor` are the same
    /// operators, but SANY reads them only between operands.
    pub(crate) bullet: bool,
}

/// The level of a step token: its number, `-1` for `<*>` and `-2` for `<+>`, or `None` when the
/// number doesn't fit SANY's `int` (which SANY rejects).
pub(crate) fn step_level(image: &str) -> Option<i64> {
    match image.as_bytes().get(1) {
        Some(b'*') => Some(-1),
        Some(b'+') => Some(-2),
        _ => image[1..image.find('>')?].parse::<i32>().ok().map(i64::from),
    }
}

/// Whether a step token can name a step in an expression (`BY <1>2`): a name, with no dots after it.
pub(crate) fn step_is_ref(image: &str) -> bool {
    let name = image.split_once('>').map_or("", |(_, n)| n);
    !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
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
    "ACTIONS",
    "ASSUME",
    "ASSUMPTION",
    "AXIOM",
    "BOOLEAN",
    "BY",
    "CASE",
    "CHOOSE",
    "CONSTANT",
    "CONSTANTS",
    "COROLLARY",
    "DEF",
    "DEFINE",
    "DEFS",
    "DOMAIN",
    "ELSE",
    "ENABLED",
    "EXCEPT",
    "EXTENDS",
    "FALSE",
    "HAVE",
    "HIDE",
    "IF",
    "IN",
    "INSTANCE",
    "LAMBDA",
    "LEMMA",
    "LET",
    "LOCAL",
    "MODULE",
    "NEW",
    "OBVIOUS",
    "OMITTED",
    "ONLY",
    "OTHER",
    "PICK",
    "PROOF",
    "PROPOSITION",
    "PROVE",
    "QED",
    "RECURSIVE",
    "STATE",
    "STRING",
    "SUBSET",
    "SUFFICES",
    "TAKE",
    "TEMPORAL",
    "TEMPORALS",
    "THEN",
    "THEOREM",
    "TRUE",
    "UNCHANGED",
    "UNION",
    "USE",
    "VARIABLE",
    "VARIABLES",
    "WITH",
    "WITNESS",
];

/// Symbols, each with the spelling the parser matches: every operator symbol of SANY's table and
/// the punctuation. Longest first: the lexer takes the first that matches.
pub(crate) const SYMBOLS: &[(&str, &str)] = &[
    ("(\\X)", "(\\X)"),
    ("-+->", "-+->"),
    ("(+)", "(+)"),
    ("(-)", "(-)"),
    ("(.)", "(.)"),
    ("(/)", "(/)"),
    ("...", "..."),
    ("::=", "::="),
    ("<=>", "<=>"),
    ("|->", "|->"),
    ("!!", "!!"),
    ("##", "##"),
    ("$$", "$$"),
    ("%%", "%%"),
    ("&&", "&&"),
    ("**", "**"),
    ("++", "++"),
    ("--", "--"),
    ("-|", "-|"),
    ("//", "//"),
    (":=", ":="),
    ("<:", "<:"),
    ("=|", "=|"),
    ("??", "??"),
    ("^#", "^#"),
    ("^*", "^*"),
    ("^+", "^+"),
    ("^^", "^^"),
    ("|-", "|-"),
    ("|=", "|="),
    ("||", "||"),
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
    ("$", "$"),
    ("&", "&"),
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
pub(crate) const BACKSLASH: &[(&str, &str)] = &[
    ("A", "\\A"),
    ("AA", "\\AA"),
    ("E", "\\E"),
    ("EE", "\\EE"),
    ("X", "\\X"),
    ("approx", "\\approx"),
    ("asymp", "\\asymp"),
    ("bigcirc", "\\bigcirc"),
    ("bullet", "\\bullet"),
    ("cap", "\\cap"),
    ("cdot", "\\cdot"),
    ("circ", "\\o"),
    ("cong", "\\cong"),
    ("cup", "\\cup"),
    ("div", "\\div"),
    ("doteq", "\\doteq"),
    ("equiv", "<=>"),
    ("geq", ">="),
    ("gg", "\\gg"),
    ("in", "\\in"),
    ("intersect", "\\cap"),
    ("land", "/\\"),
    ("leq", "<="),
    ("ll", "\\ll"),
    ("lnot", "~"),
    ("lor", "\\/"),
    ("neg", "~"),
    ("notin", "\\notin"),
    ("o", "\\o"),
    ("odot", "(.)"),
    ("ominus", "(-)"),
    ("oplus", "(+)"),
    ("oslash", "(/)"),
    ("otimes", "(\\X)"),
    ("prec", "\\prec"),
    ("preceq", "\\preceq"),
    ("propto", "\\propto"),
    ("sim", "\\sim"),
    ("simeq", "\\simeq"),
    ("sqcap", "\\sqcap"),
    ("sqcup", "\\sqcup"),
    ("sqsubset", "\\sqsubset"),
    ("sqsubseteq", "\\sqsubseteq"),
    ("sqsupset", "\\sqsupset"),
    ("sqsupseteq", "\\sqsupseteq"),
    ("star", "\\star"),
    ("subset", "\\subset"),
    ("subseteq", "\\subseteq"),
    ("succ", "\\succ"),
    ("succeq", "\\succeq"),
    ("supset", "\\supset"),
    ("supseteq", "\\supseteq"),
    ("times", "\\X"),
    ("union", "\\cup"),
    ("uplus", "\\uplus"),
    ("wr", "\\wr"),
];

/// The tokens of the first module in `src`, ending with `End` (or `Eof` if it has none) and `Eof`, and
/// the first text that is no token, if any: the tokens then stop there, with an `Eof` at its place. So
/// the parser can say whether a syntax error comes before it.
pub(crate) fn lex(src: &str) -> (Vec<Token>, Option<LexError>) {
    let mut lx = Lexer { chars: src.chars().collect(), pos: 0, line: 1, col: 1, stop: 1, begin: 1, out: Vec::new(), depth: 0 };
    let bad = if lx.skip_to_module() {
        lx.run().err()
    } else {
        Some(LexError { line: 1, col: 1, msg: "no module: start it with a `---- MODULE Name ----` line and end it with `====`".into() })
    };
    let (line, col) = bad.as_ref().map_or((lx.line, lx.col), |e| (e.line, e.col));
    lx.out.push(Token { tok: Tok::Eof, line, col, stop: lx.stop, bullet: false });
    (lx.out, bad)
}

struct Lexer {
    chars: Vec<char>,
    pos: usize,
    line: usize,
    col: usize,
    /// The column with tab stops (see [`Token::stop`]).
    stop: usize,
    /// Where the token being read began, with tab stops.
    begin: usize,
    out: Vec<Token>,
    /// How many modules are open: a nested module's `====` doesn't end the text that is read.
    depth: usize,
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
            (self.col, self.stop) = (1, 1);
        } else {
            self.col += 1;
            self.stop = if c == '\t' { (self.stop - 1) / 8 * 8 + 9 } else { self.stop + 1 };
        }
        Some(c)
    }

    fn err<T>(line: usize, col: usize, msg: impl Into<String>) -> Result<T, LexError> {
        Err(LexError { line, col, msg: msg.into() })
    }

    /// Moves to the first `----` that `MODULE` follows, in a comment or a string too: SANY reads
    /// nothing else of the text before a module.
    fn skip_to_module(&mut self) -> bool {
        while self.at(0).is_some() {
            let dashes = self.run_of(0, |c| c == '-');
            if dashes >= 4 && self.module_follows(dashes).is_some() {
                return true;
            }
            for _ in 0..dashes.max(1) {
                self.bump();
            }
        }
        false
    }

    /// Adds the token that began at `line` and `col`, and at [`Lexer::begin`]'s tab stop.
    fn push(&mut self, tok: Tok, line: usize, col: usize) {
        self.out.push(Token { tok, line, col, stop: self.begin, bullet: false });
    }

    fn run(&mut self) -> Result<(), LexError> {
        while let Some(c) = self.at(0) {
            let (line, col) = (self.line, self.col);
            self.begin = self.stop;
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
                if let Some(n) = self.module_follows(0) {
                    for _ in 0..n {
                        self.bump();
                    }
                    self.depth += 1;
                    self.push(Tok::Begin, line, col);
                } else {
                    self.push(Tok::Dashes, line, col);
                }
            } else if self.starts("====") {
                while self.at(0) == Some('=') {
                    self.bump();
                }
                self.push(Tok::End, line, col);
                // A nested module's end; the outer module's ends the text that is read.
                self.depth = self.depth.saturating_sub(1);
                if self.depth == 0 {
                    break;
                }
            } else if let Some(n) = self.step_len() {
                let image: String = self.chars[self.pos..self.pos + n].iter().collect();
                for _ in 0..n {
                    self.bump();
                }
                self.push(Tok::Step(image), line, col);
            } else if let Some(kw) = ["[]ASSUME", "[]PROVE"].into_iter().find(|kw| self.starts(kw)) {
                for _ in 0..kw.len() {
                    self.bump();
                }
                self.push(Tok::Kw(kw), line, col);
            } else if c == '"' {
                let s = self.string(line, col)?;
                self.push(Tok::Str(s), line, col);
            } else if c == '_' && self.after_bracket() {
                self.bump();
                self.push(Tok::Op("_"), line, col);
            } else if let Some(n) = self.number_len() {
                let image: String = self.chars[self.pos..self.pos + n].iter().collect();
                for _ in 0..n {
                    self.bump();
                }
                self.push(Tok::Num(image), line, col);
            } else if c.is_ascii_alphanumeric() || c == '_' {
                self.word(line, col);
            } else if c == '\\' && self.at(1).is_some_and(|c| c.is_ascii_alphabetic()) {
                self.backslash(line, col)?;
            } else if let Some(&(text, op)) = SYMBOLS.iter().find(|(text, _)| self.starts(text)) {
                for _ in 0..text.chars().count() {
                    self.bump();
                }
                self.push(Tok::Op(op), line, col);
                if let Some(t) = self.out.last_mut() {
                    t.bullet = matches!(op, "/\\" | "\\/");
                }
            } else if c == '\\' {
                self.bump();
                self.push(Tok::Op("\\"), line, col);
            } else {
                return Self::err(line, col, format!("unexpected character `{c}`"));
            }
        }
        Ok(())
    }

    /// After dashes, from `k` on, spaces (no tab) and then `MODULE`, whatever comes after it: the start of
    /// a module (SANY's `BEGIN_MODULE`), so `---- MODULES` begins one named `S`. Their length.
    fn module_follows(&self, k: usize) -> Option<usize> {
        let spaces = self.run_of(k, |c| c == ' ');
        "MODULE".chars().enumerate().all(|(i, c)| self.at(k + spaces + i) == Some(c)).then_some(spaces + "MODULE".len())
    }

    /// How many characters from `k` on are `f`.
    fn run_of(&self, k: usize, f: impl Fn(char) -> bool) -> usize {
        self.chars.get(self.pos + k..).map_or(0, |rest| rest.iter().take_while(|&&c| f(c)).count())
    }

    /// The length of the proof step token here, as SANY's lexer takes the longest: `<` then digits,
    /// `+` or `*`, then `>`; then a name of letters, digits and `_` (only letters and digits after `<+>`
    /// or `<*>`, unless dots follow), then dots; or `*` or `-` then dots; or dots alone; or nothing.
    fn step_len(&self) -> Option<usize> {
        let word = |k: usize, under: bool| self.run_of(k, |c| c.is_ascii_alphanumeric() || (under && c == '_'));
        let dots = |k: usize| self.run_of(k, |c| c == '.');
        if self.at(0) != Some('<') {
            return None;
        }
        let digits = self.run_of(1, |c| c.is_ascii_digit());
        let level = if digits > 0 { digits } else { usize::from(matches!(self.at(1), Some('+' | '*'))) };
        if level == 0 || self.at(1 + level) != Some('>') {
            return None;
        }
        let k = level + 2;
        let name = word(k, true);
        Some(if name > 0 {
            match dots(k + name) {
                0 if digits > 0 => k + name,
                0 => k + word(k, false),
                d => k + name + d,
            }
        } else if matches!(self.at(k), Some('*' | '-')) {
            k + 1 + dots(k + 1)
        } else {
            k + dots(k)
        })
    }

    /// The length of a number that isn't plain digits, as SANY's lexer takes the longest: digits, `.`
    /// and digits (the digits before the dot may be none: `.5`), or `\b`, `\o` or `\h` (either case)
    /// and binary, octal or hexadecimal digits. `\o` with no digit after it is the operator.
    fn number_len(&self) -> Option<usize> {
        let digits = |k: usize| self.run_of(k, |c| c.is_ascii_digit());
        let before = digits(0);
        if self.at(before) == Some('.') && digits(before + 1) > 0 {
            return Some(before + 1 + digits(before + 1));
        }
        if self.at(0) != Some('\\') {
            return None;
        }
        let n = match self.at(1)? {
            'b' | 'B' => self.run_of(2, |c| matches!(c, '0' | '1')),
            'o' | 'O' => self.run_of(2, |c| matches!(c, '0'..='7')),
            'h' | 'H' => self.run_of(2, |c| c.is_ascii_hexdigit()),
            _ => 0,
        };
        (n > 0).then_some(2 + n)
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
        // The subscript of `WF_v` is a token of its own, whatever it is: `WF_1` is `WF_` and a number.
        if let Some(fair) = ["WF_", "SF_"].into_iter().find(|f| self.starts(f)) {
            for _ in 0..fair.len() {
                self.bump();
            }
            self.push(Tok::Kw(fair), line, col);
            return;
        }
        let mut w = String::new();
        while let Some(c) = self.at(0).filter(|c| c.is_ascii_alphanumeric() || *c == '_') {
            w.push(c);
            self.bump();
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

    /// The tokens, or the text that is none.
    fn lex(src: &str) -> Result<Vec<Token>, LexError> {
        let (toks, bad) = super::lex(src);
        bad.map_or(Ok(toks), Err)
    }

    fn toks(src: &str) -> Vec<Tok> {
        lex(&format!("---- MODULE M ----\n{src}\n====")).unwrap().into_iter().map(|t| t.tok).skip(3).collect()
    }

    /// SANY's number literals: `\b101`, `\o17`, `\hFF` in either case, and `1.5`, `.5`; but `\o` alone
    /// and `1..5` are operators.
    #[test]
    fn number_forms_are_one_token() {
        let num = |s: &str| Tok::Num(s.into());
        for n in [r"\b101", r"\B101", r"\o17", r"\O17", r"\hFF", r"\H1f", "1.5", ".5", "10.25"] {
            assert_eq!(toks(n)[..2], [num(n), Tok::End], "{n}");
        }
        assert_eq!(toks(r"\b102")[..3], [num(r"\b10"), num("2"), Tok::End]);
        assert_eq!(toks(r"a \o b")[1], Tok::Op("\\o"));
        assert_eq!(toks("1..5")[..3], [num("1"), Tok::Op(".."), num("5")]);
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
    fn step_numbers_are_one_token_each_as_sany_lexes_them() {
        let step = |s: &str| Tok::Step(s.into());
        assert_eq!(
            toks("<1>2. <1>a_b <*>a_b <+>x.. <1>-.. <1>* <1> <<1>> a < 1 > b []ASSUME []PROVE"),
            [
                step("<1>2."),
                step("<1>a_b"),
                step("<*>a"),
                Tok::Ident("_b".into()),
                step("<+>x.."),
                step("<1>-.."),
                step("<1>*"),
                step("<1>"),
                Tok::Op("<<"),
                Tok::Num("1".into()),
                Tok::Op(">>"),
                Tok::Ident("a".into()),
                Tok::Op("<"),
                Tok::Num("1".into()),
                Tok::Op(">"),
                Tok::Ident("b".into()),
                Tok::Kw("[]ASSUME"),
                Tok::Kw("[]PROVE"),
                Tok::End,
                Tok::Eof,
            ]
        );
        assert_eq!(step_level("<007>1."), Some(7));
        assert_eq!(step_level("<*>"), Some(-1));
        assert_eq!(step_level("<+>a"), Some(-2));
        assert_eq!(step_level("<99999999999>1."), None);
        assert!(step_is_ref("<1>a_b") && step_is_ref("<*>1"));
        assert!(!step_is_ref("<1>2.") && !step_is_ref("<1>") && !step_is_ref("<1>*"));
    }

    /// Every operator symbol of SANY's table lexes as one token, in one spelling.
    #[test]
    fn every_operator_symbol_lexes() {
        for &(text, op) in SYMBOLS {
            assert_eq!(
                toks(&format!("a {text} b")),
                [Tok::Ident("a".into()), Tok::Op(op), Tok::Ident("b".into()), Tok::End, Tok::Eof],
                "{text}"
            );
        }
        for &(name, op) in BACKSLASH {
            assert_eq!(toks(&format!("a \\{name} b"))[1], Tok::Op(op), "\\{name}");
        }
        assert_eq!(
            toks(r"\oplus \ominus \odot \oslash \otimes")[..5],
            [Tok::Op("(+)"), Tok::Op("(-)"), Tok::Op("(.)"), Tok::Op("(/)"), Tok::Op("(\\X)")]
        );
        assert_eq!(
            toks("x^+^*' F(-) a---b")[..9],
            [
                Tok::Ident("x".into()),
                Tok::Op("^+"),
                Tok::Op("^*"),
                Tok::Op("'"),
                Tok::Ident("F".into()),
                Tok::Op("(-)"),
                Tok::Ident("a".into()),
                Tok::Op("--"),
                Tok::Op("-"),
            ]
        );
        assert!(lex("---- MODULE M ----\nx \\mod y\n====").is_err(), "SANY's lexer doesn't know `\\mod`");
    }

    #[test]
    fn a_nested_module_doesnt_end_the_text() {
        let src = "---- MODULE M ----\n  ---- MODULE Inner ----\n  x\n  ======\ny\n----\nMODULE\n====\nz";
        let t: Vec<Tok> = lex(src).unwrap().into_iter().map(|t| t.tok).collect();
        let module = Tok::Kw("MODULE");
        assert_eq!(
            t,
            [
                Tok::Begin,
                Tok::Ident("M".into()),
                Tok::Dashes,
                Tok::Begin,
                Tok::Ident("Inner".into()),
                Tok::Dashes,
                Tok::Ident("x".into()),
                Tok::End,
                Tok::Ident("y".into()),
                Tok::Dashes,
                module,
                Tok::End,
                Tok::Eof,
            ]
        );
    }

    #[test]
    fn text_outside_the_module_is_not_read() {
        let t = lex("notes ` here\n---- MODULE M ----\nx\n====\n` more").unwrap();
        assert_eq!(t[3].tok, Tok::Ident("x".into()));
        assert_eq!((t[3].line, t[3].col), (3, 1));
        assert_eq!(t.last().map(|t| &t.tok), Some(&Tok::Eof));
    }

    /// The first `----` that `MODULE` follows starts the module, wherever it stands: after text on its
    /// line, in a comment, with a name right after it (#31). A tab after the dashes is no part of it.
    #[test]
    fn a_module_starts_at_the_first_dashes_and_module() {
        for (src, line, col, name) in [
            ("text ---- MODULE M ----\n====", 1, 6, "M"),
            ("\u{feff}---- MODULE M ----\n====", 1, 2, "M"),
            ("a ---- b -----MODULE M ----\n====", 1, 10, "M"),
            ("(* ---- MODULE Fake *)\n---- MODULE M ----\n====", 1, 4, "Fake"),
            ("---- MODULES are\n---- MODULE M ----\n====", 1, 1, "S"),
            ("----\tMODULE N\n--- MODULE N\n----\nMODULE N\n  ---- MODULE M ----\n====", 5, 3, "M"),
        ] {
            let (t, _) = super::lex(src);
            assert_eq!((&t[0].tok, t[0].line, t[0].col), (&Tok::Begin, line, col), "{src}");
            assert_eq!(t[1].tok, Tok::Ident(name.into()), "{src}");
        }
        for src in ["", "----\tMODULE M ----\n====", "---- Module M ----\n===="] {
            let e = lex(src).unwrap_err();
            assert_eq!((e.line, e.col), (1, 1), "{src}");
            assert!(e.msg.contains("---- MODULE Name ----"), "{e:?}");
        }
        assert_eq!(toks("----\tMODULE N"), [Tok::Dashes, Tok::Kw("MODULE"), Tok::Ident("N".into()), Tok::End, Tok::Eof]);
    }

    /// The tokens before text that is no token are kept, and an `Eof` stands in its place (#35).
    #[test]
    fn tokens_stop_at_bad_text() {
        let (t, bad) = super::lex("---- MODULE M ----\nx == 1 (* open\n====\n");
        let last = t.last().unwrap();
        assert_eq!((&last.tok, last.line, last.col, t.len()), (&Tok::Eof, 2, 8, 7));
        assert_eq!(bad.map(|e| (e.line, e.col)), Some((2, 8)));
    }

    /// Tabs reach to the next multiple of 8, as in SANY; the column to show counts characters.
    #[test]
    fn tab_stops_are_every_8_columns() {
        let t = lex("---- MODULE M ----\n\ta\tb\n       \tc \t \td\n====").unwrap();
        let at: Vec<(usize, usize)> = t[3..7].iter().map(|t| (t.col, t.stop)).collect();
        assert_eq!(at, [(2, 9), (4, 17), (9, 9), (14, 25)]);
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
