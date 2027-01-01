//! TLA+ text to tokens. Comments are dropped; each token keeps its column, which the parser needs:
//! a junction list (`/\` or `\/` bullets) is laid out by it.
//! Text before the first `---- MODULE`, wherever it stands on its line, and after the `====` that ends
//! that module is not read.
//!
//! A token is 16 bytes and names a place in the text: nothing is copied out of it, and a line and column
//! are counted only for an error ([`place`]). The text is read as bytes; a symbol or word is looked up
//! among those with its first byte.
//!
//! Tokens are read as the parser gets to them, and dropped after it: [`Tokens`] holds a few of them, however
//! long the text is (#37).

use std::borrow::Cow;

macro_rules! tokens {
    (symbols { $($(#[$doc:meta])* $symbol:ident $spelling:literal)* } keywords { $($keyword:ident $word:literal)* }) => {
        /// What a token is. An operator or punctuation has one name for all its spellings: `\land` is
        /// [`Tok::And`], `=<` is [`Tok::Le`], `/=` is [`Tok::Ne`].
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[repr(u8)]
        pub(crate) enum Tok {
            Ident,
            Num,
            Str,
            /// The start of a proof step or a reference to one, as written: `<1>2.`, `<1>a`, `<*>`, `<+>.`.
            Step,
            /// Four or more `-`, spaces or none, then `MODULE`: the start of a module, nested ones included.
            Begin,
            /// Four or more `-`: the end of a module's header, and its separators.
            Dashes,
            /// Four or more `=`: the end of the module.
            End,
            Eof,
            $($(#[$doc])* $symbol,)*
            $($keyword,)*
        }

        impl Tok {
            /// The one spelling of an operator, punctuation or a reserved word; for a token whose text
            /// varies, or that is a line, what it is.
            pub(crate) const fn text(self) -> &'static str {
                match self {
                    Tok::Ident => "a name",
                    Tok::Num => "a number",
                    Tok::Str => "a string",
                    Tok::Step => "a step",
                    Tok::Begin => "a `---- MODULE` line",
                    Tok::Dashes => "a `----` line",
                    Tok::End => "the module's end `====`",
                    Tok::Eof => "the end of the file",
                    $(Tok::$symbol => $spelling,)*
                    $(Tok::$keyword => $word,)*
                }
            }
        }

        /// Reserved words, by first letter.
        const KEYWORDS: &[(&str, Tok)] = &[$(($word, Tok::$keyword),)*];
    };
}

tokens! {
symbols {
    OTimes "(\\X)"
    PlusArrow "-+->"
    OPlus "(+)"
    OMinus "(-)"
    ODot "(.)"
    OSlash "(/)"
    Ellipsis "..."
    ColonColonEq "::="
    Iff "<=>"
    MapsTo "|->"
    BangBang "!!"
    HashHash "##"
    DollarDollar "$$"
    PercentPercent "%%"
    AmpAmp "&&"
    StarStar "**"
    PlusPlus "++"
    MinusMinus "--"
    DashBar "-|"
    SlashSlash "//"
    ColonEq ":="
    LtColon "<:"
    EqBar "=|"
    QuestionQuestion "??"
    HatHash "^#"
    HatStar "^*"
    HatPlus "^+"
    HatHat "^^"
    BarDash "|-"
    BarEq "|="
    BarBar "||"
    Implies "=>"
    DefEq "=="
    Le "<="
    Ge ">="
    Ne "#"
    And "/\\"
    Or "\\/"
    Arrow "->"
    LeftArrow "<-"
    LAngle "<<"
    RAngle ">>"
    Eventually "<>"
    Always "[]"
    DotDot ".."
    ColonColon "::"
    ColonGt ":>"
    AtAt "@@"
    LeadsTo "~>"
    NegDot "-."
    Dollar "$"
    Amp "&"
    Eq "="
    Lt "<"
    Gt ">"
    Plus "+"
    Minus "-"
    Star "*"
    Slash "/"
    Percent "%"
    Hat "^"
    Not "~"
    LBracket "["
    RBracket "]"
    LParen "("
    RParen ")"
    LBrace "{"
    RBrace "}"
    Comma ","
    Colon ":"
    Bang "!"
    At "@"
    Prime "'"
    Dot "."
    Bar "|"
    Underscore "_"
    Setminus "\\"
    Forall "\\A"
    ForallTemporal "\\AA"
    Exists "\\E"
    ExistsTemporal "\\EE"
    Times "\\X"
    Approx "\\approx"
    Asymp "\\asymp"
    BigCirc "\\bigcirc"
    Bullet "\\bullet"
    Cap "\\cap"
    Cdot "\\cdot"
    Circ "\\o"
    Cong "\\cong"
    Cup "\\cup"
    Div "\\div"
    DotEq "\\doteq"
    MuchGt "\\gg"
    In "\\in"
    MuchLt "\\ll"
    NotIn "\\notin"
    Prec "\\prec"
    PrecEq "\\preceq"
    PropTo "\\propto"
    Sim "\\sim"
    SimEq "\\simeq"
    SqCap "\\sqcap"
    SqCup "\\sqcup"
    SqSubset "\\sqsubset"
    SqSubsetEq "\\sqsubseteq"
    SqSupset "\\sqsupset"
    SqSupsetEq "\\sqsupseteq"
    BigStar "\\star"
    ProperSubset "\\subset"
    SubsetEq "\\subseteq"
    Succ "\\succ"
    SuccEq "\\succeq"
    ProperSupset "\\supset"
    SupsetEq "\\supseteq"
    UPlus "\\uplus"
    Wr "\\wr"
    /// `WF_` and `SF_`, whose subscript is a token of its own.
    WeakFair "WF_"
    StrongFair "SF_"
    BoxAssume "[]ASSUME"
    BoxProve "[]PROVE"
}
keywords {
    Action "ACTION"
    Actions "ACTIONS"
    Assume "ASSUME"
    Assumption "ASSUMPTION"
    Axiom "AXIOM"
    Boolean "BOOLEAN"
    By "BY"
    Case "CASE"
    Choose "CHOOSE"
    Constant "CONSTANT"
    Constants "CONSTANTS"
    Corollary "COROLLARY"
    Def "DEF"
    Define "DEFINE"
    Defs "DEFS"
    Domain "DOMAIN"
    Else "ELSE"
    Enabled "ENABLED"
    Except "EXCEPT"
    Extends "EXTENDS"
    False "FALSE"
    Have "HAVE"
    Hide "HIDE"
    If "IF"
    LetIn "IN"
    Instance "INSTANCE"
    Lambda "LAMBDA"
    Lemma "LEMMA"
    Let "LET"
    Local "LOCAL"
    Module "MODULE"
    New "NEW"
    Obvious "OBVIOUS"
    Omitted "OMITTED"
    Only "ONLY"
    Other "OTHER"
    Pick "PICK"
    Proof "PROOF"
    Proposition "PROPOSITION"
    Prove "PROVE"
    Qed "QED"
    Recursive "RECURSIVE"
    State "STATE"
    String "STRING"
    Subset "SUBSET"
    Suffices "SUFFICES"
    Take "TAKE"
    Temporal "TEMPORAL"
    Temporals "TEMPORALS"
    Then "THEN"
    Theorem "THEOREM"
    True "TRUE"
    Unchanged "UNCHANGED"
    Union "UNION"
    Use "USE"
    Variable "VARIABLE"
    Variables "VARIABLES"
    With "WITH"
    Witness "WITNESS"
}
}

impl Tok {
    /// Whether it can be a field's name, after `.` or before `|->`: a name, `@`, or a reserved word, `_`, `WF_`
    /// and `[]ASSUME` among them, as in SANY; but not one of [`Tok::names_theorem`].
    pub(crate) const fn names_field(self) -> bool {
        // The reserved words are the last of the tokens.
        matches!(self, Tok::Ident | Tok::At | Tok::Underscore | Tok::WeakFair | Tok::StrongFair | Tok::BoxAssume | Tok::BoxProve)
            || (self as u8 >= Tok::Action as u8 && !self.names_theorem())
    }

    /// A word whose statement can have a name, `THEOREM T == …`. SANY's lexer looks for that `==` after a field
    /// `r.THEOREM` too, and takes the next definition's for it: `x == r.THEOREM` and then `y == 1` is an error
    /// to SANY, though `x == r.THEOREM` alone isn't. To tlala such a field always is.
    pub(crate) const fn names_theorem(self) -> bool {
        matches!(self, Tok::Theorem | Tok::Lemma | Tok::Proposition | Tok::Corollary | Tok::Assumption | Tok::Axiom)
    }

    /// The token in an error message.
    pub(crate) fn shown(self, text: &str) -> String {
        match self {
            Tok::Ident | Tok::Num => format!("`{text}`"),
            Tok::Str => format!("the string \"{}\"", unescaped(text)),
            Tok::Step => format!("the step `{text}`"),
            Tok::Begin | Tok::Dashes | Tok::End | Tok::Eof => self.text().to_owned(),
            _ => format!("`{}`", self.text()),
        }
    }
}

/// A part of the source: byte `from` up to byte `to`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Span {
    pub(crate) from: u32,
    pub(crate) to: u32,
}

impl Span {
    pub(crate) fn of(self, src: &str) -> &str {
        &src[self.from as usize..self.to as usize]
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Token {
    /// Its text; a string's is what is inside the quotes, escapes as written (see [`unescaped`]).
    pub(crate) span: Span,
    /// The column with tab stops every 8, as SANY counts: a junction list is laid out by these.
    pub(crate) stop: u32,
    pub(crate) tok: Tok,
    /// Written `/\` or `\/`: only these can be a list's bullets. `\land` and `\lor` are the same
    /// operators, but SANY reads them only between operands.
    pub(crate) bullet: bool,
}

impl Token {
    /// Where it starts; a string starts at its quote.
    pub(crate) fn at(&self) -> u32 {
        self.span.from - u32::from(self.tok == Tok::Str)
    }

    /// A name, a number or a step as written, and any other token's one spelling.
    pub(crate) fn text<'a>(&self, src: &'a str) -> &'a str {
        if matches!(self.tok, Tok::Ident | Tok::Num | Tok::Step) { self.span.of(src) } else { self.tok.text() }
    }
}

const _: () = assert!(size_of::<Token>() == 16);

/// The longest text that is read. Places in it, and the parser's tables, whose entries are at most two for
/// each token, are then counted in 32 bits.
const MAX_TEXT: usize = 1 << 30;

/// `n` as the 32 bits a place takes.
#[expect(clippy::cast_possible_truncation, reason = "a place in the text or in a table: see MAX_TEXT")]
pub(crate) const fn small(n: usize) -> u32 {
    n as u32
}

/// The line and column of byte `at`, from 1, in characters.
pub(crate) fn place(src: &str, at: u32) -> (usize, usize) {
    let before = &src[..at as usize];
    let line = before.rfind('\n').map_or(0, |i| i + 1);
    (before.bytes().filter(|&b| b == b'\n').count() + 1, before[line..].chars().count() + 1)
}

/// A string's text, from what is inside its quotes.
pub(crate) fn unescaped(raw: &str) -> Cow<'_, str> {
    if !raw.contains('\\') {
        return Cow::Borrowed(raw);
    }
    let mut out = String::with_capacity(raw.len());
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        out.push(match (c, chars.as_str().chars().next()) {
            ('\\', Some(e)) => {
                chars.next();
                match e {
                    'n' => '\n',
                    't' => '\t',
                    e => e,
                }
            }
            _ => c,
        });
    }
    Cow::Owned(out)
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
    pub(crate) at: u32,
    pub(crate) msg: String,
}

/// Symbols: every operator symbol of SANY's table and the punctuation. By first byte, and there the
/// longest first: the lexer takes the first that matches.
pub(crate) const SYMBOLS: &[(&str, Tok)] = &[
    ("!!", Tok::BangBang),
    ("!", Tok::Bang),
    ("##", Tok::HashHash),
    ("#", Tok::Ne),
    ("$$", Tok::DollarDollar),
    ("$", Tok::Dollar),
    ("%%", Tok::PercentPercent),
    ("%", Tok::Percent),
    ("&&", Tok::AmpAmp),
    ("&", Tok::Amp),
    ("'", Tok::Prime),
    ("(\\X)", Tok::OTimes),
    ("(+)", Tok::OPlus),
    ("(-)", Tok::OMinus),
    ("(.)", Tok::ODot),
    ("(/)", Tok::OSlash),
    ("(", Tok::LParen),
    (")", Tok::RParen),
    ("**", Tok::StarStar),
    ("*", Tok::Star),
    ("++", Tok::PlusPlus),
    ("+", Tok::Plus),
    (",", Tok::Comma),
    ("-+->", Tok::PlusArrow),
    ("--", Tok::MinusMinus),
    ("-.", Tok::NegDot),
    ("->", Tok::Arrow),
    ("-|", Tok::DashBar),
    ("-", Tok::Minus),
    ("...", Tok::Ellipsis),
    ("..", Tok::DotDot),
    (".", Tok::Dot),
    ("//", Tok::SlashSlash),
    ("/=", Tok::Ne),
    ("/\\", Tok::And),
    ("/", Tok::Slash),
    ("::=", Tok::ColonColonEq),
    ("::", Tok::ColonColon),
    (":=", Tok::ColonEq),
    (":>", Tok::ColonGt),
    (":", Tok::Colon),
    ("<=>", Tok::Iff),
    ("<-", Tok::LeftArrow),
    ("<:", Tok::LtColon),
    ("<<", Tok::LAngle),
    ("<=", Tok::Le),
    ("<>", Tok::Eventually),
    ("<", Tok::Lt),
    ("=<", Tok::Le),
    ("==", Tok::DefEq),
    ("=>", Tok::Implies),
    ("=|", Tok::EqBar),
    ("=", Tok::Eq),
    (">=", Tok::Ge),
    (">>", Tok::RAngle),
    (">", Tok::Gt),
    ("??", Tok::QuestionQuestion),
    ("@@", Tok::AtAt),
    ("@", Tok::At),
    ("[]", Tok::Always),
    ("[", Tok::LBracket),
    ("\\/", Tok::Or),
    ("]", Tok::RBracket),
    ("^#", Tok::HatHash),
    ("^*", Tok::HatStar),
    ("^+", Tok::HatPlus),
    ("^^", Tok::HatHat),
    ("^", Tok::Hat),
    ("{", Tok::LBrace),
    ("|->", Tok::MapsTo),
    ("|-", Tok::BarDash),
    ("|=", Tok::BarEq),
    ("||", Tok::BarBar),
    ("|", Tok::Bar),
    ("}", Tok::RBrace),
    ("~>", Tok::LeadsTo),
    ("~", Tok::Not),
];

/// `\word` operators, by first letter, and there each after those it starts with: the lexer takes the last
/// that matches.
pub(crate) const BACKSLASH: &[(&str, Tok)] = &[
    ("A", Tok::Forall),
    ("AA", Tok::ForallTemporal),
    ("E", Tok::Exists),
    ("EE", Tok::ExistsTemporal),
    ("X", Tok::Times),
    ("approx", Tok::Approx),
    ("asymp", Tok::Asymp),
    ("bigcirc", Tok::BigCirc),
    ("bullet", Tok::Bullet),
    ("cap", Tok::Cap),
    ("cdot", Tok::Cdot),
    ("circ", Tok::Circ),
    ("cong", Tok::Cong),
    ("cup", Tok::Cup),
    ("div", Tok::Div),
    ("doteq", Tok::DotEq),
    ("equiv", Tok::Iff),
    ("geq", Tok::Ge),
    ("gg", Tok::MuchGt),
    ("in", Tok::In),
    ("intersect", Tok::Cap),
    ("land", Tok::And),
    ("leq", Tok::Le),
    ("ll", Tok::MuchLt),
    ("lnot", Tok::Not),
    ("lor", Tok::Or),
    ("neg", Tok::Not),
    ("notin", Tok::NotIn),
    ("o", Tok::Circ),
    ("odot", Tok::ODot),
    ("ominus", Tok::OMinus),
    ("oplus", Tok::OPlus),
    ("oslash", Tok::OSlash),
    ("otimes", Tok::OTimes),
    ("prec", Tok::Prec),
    ("preceq", Tok::PrecEq),
    ("propto", Tok::PropTo),
    ("sim", Tok::Sim),
    ("simeq", Tok::SimEq),
    ("sqcap", Tok::SqCap),
    ("sqcup", Tok::SqCup),
    ("sqsubset", Tok::SqSubset),
    ("sqsubseteq", Tok::SqSubsetEq),
    ("sqsupset", Tok::SqSupset),
    ("sqsupseteq", Tok::SqSupsetEq),
    ("star", Tok::BigStar),
    ("subset", Tok::ProperSubset),
    ("subseteq", Tok::SubsetEq),
    ("succ", Tok::Succ),
    ("succeq", Tok::SuccEq),
    ("supset", Tok::ProperSupset),
    ("supseteq", Tok::SupsetEq),
    ("times", Tok::Times),
    ("union", Tok::Cup),
    ("uplus", Tok::UPlus),
    ("wr", Tok::Wr),
];

/// Where the entries that start with each ASCII byte are in a table sorted by it: those of `c` are from
/// `[c]` up to `[c + 1]`. Checked when tlala is compiled, the longest first too.
const fn by_first_byte(table: &[(&str, Tok)], longest_first: bool) -> [u8; 129] {
    let mut first = [0; 129];
    let (mut c, mut i) = (0, 0);
    while c < 128 {
        first[c] = small(i).to_le_bytes()[0];
        let mut len = usize::MAX;
        while i < table.len() && table[i].0.as_bytes()[0] as usize == c {
            assert!(!longest_first || table[i].0.len() <= len);
            len = table[i].0.len();
            i += 1;
        }
        c += 1;
    }
    assert!(i == table.len() && i < 256);
    first[128] = small(i).to_le_bytes()[0];
    first
}

static SYMBOLS_BY: [u8; 129] = by_first_byte(SYMBOLS, true);
static BACKSLASH_BY: [u8; 129] = by_first_byte(BACKSLASH, false);
static KEYWORDS_BY: [u8; 129] = by_first_byte(KEYWORDS, false);

/// The entries of `table` that start with the ASCII byte `c`.
fn starting(table: &'static [(&'static str, Tok)], by: &[u8; 129], c: u8) -> &'static [(&'static str, Tok)] {
    &table[usize::from(by[usize::from(c)])..usize::from(by[usize::from(c) + 1])]
}

/// Whether two texts of a few bytes are the same: a loop is quicker here than the call to `memcmp` that
/// `==` makes (1.5 times for the whole lexer).
fn same(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a == b)
}

const DIGIT: u8 = 1;
const LETTER: u8 = 2;
const UNDER: u8 = 4;
const WORD: u8 = DIGIT | LETTER | UNDER;

/// What each byte can be part of.
static CLASS: [u8; 256] = {
    let mut class = [0; 256];
    let mut c = 0u8;
    while c < 128 {
        class[c as usize] = match c {
            b'0'..=b'9' => DIGIT,
            b'a'..=b'z' | b'A'..=b'Z' => LETTER,
            b'_' => UNDER,
            _ => 0,
        };
        c += 1;
    }
    class
};

/// A file's text: its bytes as UTF-8, without a byte order mark at the start.
pub(crate) struct Source {
    /// Each run of bytes that isn't UTF-8 is one U+FFFD here, so a column counts it as one character.
    pub(crate) text: String,
    /// Where those U+FFFD are, in order, and the first byte each stands for. The text can hold others,
    /// written as such.
    not_utf8: Vec<(u32, u8)>,
}

impl Source {
    /// Bytes that are UTF-8, as nearly every file's are, become the text as they are: a copy would double
    /// what a long text takes (#37).
    pub(crate) fn new(bytes: impl Into<Vec<u8>>) -> Self {
        let mut bytes = bytes.into();
        if bytes.starts_with(b"\xEF\xBB\xBF") {
            bytes.drain(..3);
        }
        let bytes = match String::from_utf8(bytes) {
            Ok(text) => return Self { text, not_utf8: Vec::new() },
            Err(e) => e.into_bytes(),
        };
        let mut src = Self { text: String::with_capacity(bytes.len()), not_utf8: Vec::new() };
        for chunk in bytes.utf8_chunks() {
            src.text.push_str(chunk.valid());
            if let Some(&byte) = chunk.invalid().first() {
                src.not_utf8.push((small(src.text.len()), byte));
                src.text.push(char::REPLACEMENT_CHARACTER);
            }
        }
        src
    }
}

/// How far past the next token [`Tokens::get`] can always look; further, after [`Tokens::reach`].
const AHEAD: usize = 4;

/// How many tokens are read at a time.
const BATCH: usize = 1024;

/// The tokens of the first module in a text, ending with `End` (or `Eof` if it has none) and `Eof`: those
/// from the next one on, read as they are asked for.
///
/// Text that is no token ends them, with an `Eof` at its place ([`Tokens::bad`]). So the parser can say
/// whether a syntax error comes before it.
pub(crate) struct Tokens<'a> {
    /// Its `out` holds the tokens that are read and not dropped yet.
    lexer: Lexer<'a>,
    /// Where the next token is in `out`; past its end, the next token is the last, an `Eof`.
    next: usize,
    /// How many tokens were dropped from `out`.
    dropped: usize,
    /// Whether the last token, an `Eof`, is read.
    done: bool,
    bad: Option<LexError>,
}

/// What is said of a text without a module.
pub(crate) const NO_MODULE: &str = "no module: start it with a `---- MODULE Name ----` line and end it with `====`";

impl<'a> Tokens<'a> {
    pub(crate) fn new(source: &'a Source) -> Self {
        let src = source.text.as_str();
        let out = Vec::with_capacity(BATCH + 2 * AHEAD);
        let lexer = Lexer { src, b: src.as_bytes(), not_utf8: &source.not_utf8, pos: 0, stop: 1, depth: 0, out };
        let mut toks = Self { lexer, next: 0, dropped: 0, done: false, bad: None };
        if src.len() > MAX_TEXT {
            toks.end(Some(LexError { at: 0, msg: "a text of more than 1 GiB is too long".into() }));
        } else if toks.lexer.skip_to_module() {
            toks.reach(AHEAD);
        } else {
            toks.end(Some(LexError { at: 0, msg: NO_MODULE.into() }));
        }
        toks
    }

    /// The token `k` after the next, or the last one, an `Eof`, past the end.
    pub(crate) fn get(&self, k: usize) -> &Token {
        let out = &self.lexer.out;
        debug_assert!(self.done || self.next + k < out.len(), "a look {k} tokens ahead, which aren't read");
        &out[(self.next + k).min(out.len() - 1)]
    }

    /// Moves over `n` tokens, at most [`AHEAD`].
    pub(crate) fn skip(&mut self, n: usize) {
        debug_assert!(n <= AHEAD, "a skip over {n} tokens, which may not be read");
        self.next += n;
        if self.next + AHEAD >= self.lexer.out.len() && !self.done {
            self.refill();
        }
    }

    /// How many tokens were moved over.
    pub(crate) fn count(&self) -> usize {
        self.dropped + self.next
    }

    /// Reads on until [`Tokens::get`] can give the token `k` after the next.
    pub(crate) fn reach(&mut self, k: usize) {
        while self.next + k >= self.lexer.out.len() && !self.done {
            self.read();
        }
    }

    /// The first text that is no token, if the tokens read so far end at it.
    pub(crate) fn bad(self) -> Option<LexError> {
        self.bad
    }

    /// Drops the tokens before the next and reads on. The next one stays, so the lexer sees the token
    /// before its place ([`Lexer::after_bracket`]).
    #[cold]
    fn refill(&mut self) {
        self.lexer.out.drain(..self.next);
        self.dropped += self.next;
        self.next = 0;
        self.reach(AHEAD);
    }

    /// Reads [`BATCH`] tokens more, or to the end.
    fn read(&mut self) {
        let enough = self.lexer.out.len() + BATCH;
        while self.lexer.out.len() < enough {
            match self.lexer.step() {
                Ok(true) => {}
                Ok(false) => return self.end(None),
                Err(bad) => return self.end(Some(bad)),
            }
        }
    }

    fn end(&mut self, bad: Option<LexError>) {
        let at = bad.as_ref().map_or(small(self.lexer.pos), |e| e.at);
        self.lexer.out.push(Token { span: Span { from: at, to: at }, stop: self.lexer.stop, tok: Tok::Eof, bullet: false });
        self.done = true;
        self.bad = bad;
    }
}

/// All the tokens of `source`, and the first text that is no token, if any.
#[cfg(test)]
pub(crate) fn lex(source: &Source) -> (Vec<Token>, Option<LexError>) {
    let mut toks = Tokens::new(source);
    let mut all = vec![*toks.get(0)];
    while all.last().is_some_and(|t| t.tok != Tok::Eof) {
        toks.skip(1);
        all.push(*toks.get(0));
    }
    (all, toks.bad())
}

struct Lexer<'a> {
    src: &'a str,
    b: &'a [u8],
    /// See [`Source`].
    not_utf8: &'a [(u32, u8)],
    pos: usize,
    stop: u32,
    /// How many modules are open: a nested module's `====` doesn't end the text that is read.
    depth: u32,
    out: Vec<Token>,
}

impl Lexer<'_> {
    /// The byte `k` after the next, or 0 past the end: no token and no comment has one in it.
    fn at(&self, k: usize) -> u8 {
        self.b.get(self.pos + k).copied().unwrap_or(0)
    }

    fn starts(&self, s: &str) -> bool {
        self.b.get(self.pos..self.pos + s.len()).is_some_and(|b| same(b, s.as_bytes()))
    }

    /// Moves over `n` ASCII characters that are no tab and no line break.
    fn plain(&mut self, n: usize) {
        self.pos += n;
        self.stop += small(n);
    }

    /// Moves over one byte of any text.
    fn any(&mut self) {
        match self.b[self.pos] {
            b'\n' => self.stop = 1,
            b'\t' => self.stop = (self.stop - 1) / 8 * 8 + 9,
            // The bytes of a character after its first.
            0x80..=0xBF => {}
            _ => self.stop += 1,
        }
        self.pos += 1;
    }

    /// How many of the bytes from the `k`th on are `c`.
    fn run_of(&self, k: usize, c: u8) -> usize {
        self.b[(self.pos + k).min(self.b.len())..].iter().take_while(|&&b| b == c).count()
    }

    /// How many of the bytes from the `k`th on are in one of the `classes`.
    fn class_run(&self, k: usize, classes: u8) -> usize {
        self.b[(self.pos + k).min(self.b.len())..].iter().take_while(|&&b| CLASS[usize::from(b)] & classes != 0).count()
    }

    /// After dashes, from the `k`th byte on, spaces (no tab) and then `MODULE`, whatever comes after it: the
    /// start of a module (SANY's `BEGIN_MODULE`), so `---- MODULES` begins one named `S`. Their length, or 0.
    fn module_follows(&self, k: usize) -> usize {
        let spaces = self.run_of(k, b' ');
        if self.b[self.pos + k + spaces..].starts_with(b"MODULE") { spaces + 6 } else { 0 }
    }

    /// Moves to the first `----` that `MODULE` follows, in a comment or a string too: SANY reads
    /// nothing else of the text before a module.
    fn skip_to_module(&mut self) -> bool {
        while self.pos < self.b.len() {
            let dashes = self.run_of(0, b'-');
            if dashes == 0 {
                self.any();
            } else if dashes >= 4 && self.module_follows(dashes) > 0 {
                return true;
            } else {
                self.plain(dashes);
            }
        }
        false
    }

    /// Adds the token of `n` plain characters that starts here, and moves over it.
    fn take(&mut self, n: usize, tok: Tok) {
        let from = small(self.pos);
        self.out.push(Token { span: Span { from, to: from + small(n) }, stop: self.stop, tok, bullet: false });
        self.plain(n);
    }

    fn bad<T>(at: usize, msg: impl Into<String>) -> Result<T, LexError> {
        Err(LexError { at: small(at), msg: msg.into() })
    }

    /// An error if what is here wasn't UTF-8 in the file. Comments, and the text around the module, may
    /// hold such bytes, as in SANY. A string may not, though SANY takes one: what it holds there depends on
    /// Java's default encoding, and two strings that differ can become the same one.
    fn utf8(&self) -> Result<(), LexError> {
        let Ok(i) = self.not_utf8.binary_search_by_key(&small(self.pos), |&(at, _)| at) else { return Ok(()) };
        let byte = self.not_utf8[i].1;
        Self::bad(self.pos, format!("byte 0x{byte:02X} isn't UTF-8, which only a comment may hold: save the file as UTF-8"))
    }

    /// Moves over a token, white space or a comment; says whether there may be more of the module.
    fn step(&mut self) -> Result<bool, LexError> {
        let Some(&c) = self.b.get(self.pos) else { return Ok(false) };
        match c {
            b' ' => self.plain(self.run_of(0, b' ')),
            b'\t'..=b'\r' => self.any(),
            b'_' if self.after_bracket() => self.take(1, Tok::Underscore),
            b'0'..=b'9' | b'a'..=b'z' | b'A'..=b'Z' | b'_' => self.word(c),
            b'\\' => self.backslash(),
            b'(' if self.at(1) == b'*' => self.block_comment()?,
            b'"' => self.string()?,
            b'-' if self.starts("----") => {
                let dashes = self.run_of(0, b'-');
                let module = self.module_follows(dashes);
                self.depth += u32::from(module > 0);
                self.take(dashes + module, if module > 0 { Tok::Begin } else { Tok::Dashes });
            }
            b'=' if self.starts("====") => {
                self.take(self.run_of(0, b'='), Tok::End);
                self.depth = self.depth.saturating_sub(1);
                return Ok(self.depth > 0);
            }
            0..=0x7F => self.symbol(c)?,
            _ => self.wide()?,
        }
        Ok(true)
    }

    fn symbol(&mut self, c: u8) -> Result<(), LexError> {
        if c == b'<' {
            let n = self.step_len();
            if n > 0 {
                self.take(n, Tok::Step);
                return Ok(());
            }
        }
        if c == b'[' && self.at(1) == b']' {
            for tok in [Tok::BoxAssume, Tok::BoxProve] {
                if self.starts(tok.text()) {
                    self.take(tok.text().len(), tok);
                    return Ok(());
                }
            }
        }
        let Some(&(text, tok)) = starting(SYMBOLS, &SYMBOLS_BY, c).iter().find(|(s, _)| self.starts(s)) else {
            return Self::bad(self.pos, format!("unexpected character `{}`", char::from(c)));
        };
        self.take(text.len(), tok);
        if tok == Tok::And || tok == Tok::Or {
            self.bullet();
        }
        Ok(())
    }

    /// The token read last is written as a bullet.
    fn bullet(&mut self) {
        if let Some(t) = self.out.last_mut() {
            t.bullet = true;
        }
    }

    /// What starts with a backslash: a comment, a number, a named operator, `\/` or `\` itself.
    fn backslash(&mut self) {
        let next = self.at(1);
        if next == b'*' {
            while self.b.get(self.pos).is_some_and(|&c| c != b'\n') {
                self.any();
            }
            return;
        }
        let number = self.number_len(next);
        if number > 0 {
            self.take(number, Tok::Num);
        } else if CLASS[usize::from(next)] & LETTER != 0 {
            let n = self.class_run(1, LETTER);
            let word = &self.b[self.pos + 1..][..n];
            // As SANY's lexer takes the longest: `\inS` is `\in` and `S`, and `\foo` is `\` and `foo` (#50).
            let known = starting(BACKSLASH, &BACKSLASH_BY, next).iter();
            let longest = known.rev().find(|(w, _)| word.get(..w.len()).is_some_and(|start| same(w.as_bytes(), start)));
            let (len, tok) = longest.map_or((0, Tok::Setminus), |&(w, tok)| (w.len(), tok));
            self.take(1 + len, tok);
        } else if next == b'/' {
            self.take(2, Tok::Or);
            self.bullet();
        } else {
            self.take(1, Tok::Setminus);
        }
    }

    /// A character that isn't ASCII: white space, or no part of TLA+.
    fn wide(&mut self) -> Result<(), LexError> {
        self.utf8()?;
        let c = self.src[self.pos..].chars().next().unwrap_or_default();
        if !c.is_whitespace() {
            return Self::bad(self.pos, format!("unexpected character `{c}`"));
        }
        self.pos += c.len_utf8();
        self.stop += 1;
        Ok(())
    }

    /// `_` right after `]` or `>>`: the subscript of `[A]_v` or `<<A>>_v`.
    fn after_bracket(&self) -> bool {
        self.out.last().is_some_and(|t| t.span.to as usize == self.pos && matches!(t.tok, Tok::RBracket | Tok::RAngle))
    }

    /// A name, a number, a reserved word, or `_` alone.
    fn word(&mut self, c: u8) {
        if matches!(c, b'W' | b'S') && self.at(1) == b'F' && self.at(2) == b'_' {
            // The subscript of `WF_v` is a token of its own, whatever it is: `WF_1` is `WF_` and a number.
            self.take(3, if c == b'W' { Tok::WeakFair } else { Tok::StrongFair });
            return;
        }
        let n = self.class_run(0, WORD);
        let word = &self.b[self.pos..][..n];
        let tok = if c == b'_' && n == 1 {
            Tok::Underscore
        } else if c.is_ascii_digit() && self.class_run(0, DIGIT) == n {
            Tok::Num
        } else if c.is_ascii_uppercase() {
            starting(KEYWORDS, &KEYWORDS_BY, c).iter().find(|(w, _)| same(w.as_bytes(), word)).map_or(Tok::Ident, |&(_, tok)| tok)
        } else {
            Tok::Ident
        };
        self.take(n, tok);
    }

    /// `(* ... *)`, which nests.
    fn block_comment(&mut self) -> Result<(), LexError> {
        let from = self.pos;
        let mut depth = 0_u32;
        while let Some(&c) = self.b.get(self.pos) {
            match (c, self.at(1)) {
                (b'(', b'*') => {
                    self.plain(2);
                    depth += 1;
                }
                (b'*', b')') => {
                    self.plain(2);
                    depth -= 1;
                    if depth == 0 {
                        return Ok(());
                    }
                }
                _ => self.any(),
            }
        }
        Self::bad(from, "a `(*` comment that never ends")
    }

    fn string(&mut self) -> Result<(), LexError> {
        let (from, stop) = (self.pos, self.stop);
        self.plain(1);
        while let Some(&c) = self.b.get(self.pos) {
            if c >= 0x80 {
                self.utf8()?;
            }
            self.any();
            match c {
                b'"' => {
                    let span = Span { from: small(from + 1), to: small(self.pos - 1) };
                    self.out.push(Token { span, stop, tok: Tok::Str, bullet: false });
                    return Ok(());
                }
                b'\n' => break,
                b'\\' if matches!(self.at(0), b'n' | b't' | b'"' | b'\\') => self.any(),
                b'\\' => return Self::bad(from, "an unknown escape in a string"),
                _ => {}
            }
        }
        Self::bad(from, "a string that never ends")
    }

    /// The length of the proof step token here, as SANY's lexer takes the longest, or 0: `<` then digits,
    /// `+` or `*`, then `>`; then a name of letters, digits and `_` (only letters and digits after `<+>`
    /// or `<*>`, unless dots follow), then dots; or `*` or `-` then dots; or dots alone; or nothing.
    fn step_len(&self) -> usize {
        let digits = self.class_run(1, DIGIT);
        let level = if digits > 0 { digits } else { usize::from(matches!(self.at(1), b'+' | b'*')) };
        if level == 0 || self.at(1 + level) != b'>' {
            return 0;
        }
        let k = level + 2;
        let name = self.class_run(k, WORD);
        if name > 0 {
            match self.run_of(k + name, b'.') {
                0 if digits > 0 => k + name,
                0 => k + self.class_run(k, DIGIT | LETTER),
                dots => k + name + dots,
            }
        } else if matches!(self.at(k), b'*' | b'-') {
            k + 1 + self.run_of(k + 1, b'.')
        } else {
            k + self.run_of(k, b'.')
        }
    }

    /// The length of a number in another base, whose letter is `base`, or 0. As SANY's lexer takes the
    /// longest: `\b`, `\o` or `\h` (either case) and binary, octal or hexadecimal digits. `\o` with no digit
    /// after it is the operator. A decimal like `1.5` is three tokens, which the parser puts together.
    fn number_len(&self, base: u8) -> usize {
        let digit = |b: &&u8| match base {
            b'b' | b'B' => matches!(b, b'0' | b'1'),
            b'o' | b'O' => matches!(b, b'0'..=b'7'),
            b'h' | b'H' => b.is_ascii_hexdigit(),
            _ => false,
        };
        let digits = self.b[(self.pos + 2).min(self.b.len())..].iter().take_while(digit).count();
        if digits > 0 { 2 + digits } else { 0 }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The tokens, or the text that is none.
    fn lex(src: &str) -> Result<Vec<Token>, LexError> {
        let (toks, bad) = super::lex(&Source::new(src.as_bytes()));
        bad.map_or(Ok(toks), Err)
    }

    /// Tokens with a space between: a name, a number and a step by its kind and text, any other by its
    /// spelling.
    fn shown(src: &str, toks: &[Token]) -> String {
        let one = |t: &Token| match t.tok {
            Tok::Ident => format!("id:{}", t.span.of(src)),
            Tok::Num => format!("num:{}", t.span.of(src)),
            Tok::Str => format!("str:{}", unescaped(t.span.of(src))),
            Tok::Step => format!("step:{}", t.span.of(src)),
            Tok::Begin => "BEGIN".to_owned(),
            Tok::Dashes => "----".to_owned(),
            Tok::End => "====".to_owned(),
            Tok::Eof => "EOF".to_owned(),
            t => t.text().to_owned(),
        };
        toks.iter().map(one).collect::<Vec<_>>().join(" ")
    }

    /// The tokens of a module's body, without what every module has around it.
    fn toks(body: &str) -> String {
        let src = format!("---- MODULE M ----\n{body}\n====");
        let toks = lex(&src).unwrap();
        let all = shown(&src, &toks);
        all.strip_prefix("BEGIN id:M ---- ").and_then(|s| s.strip_suffix(" ==== EOF")).unwrap_or_else(|| panic!("{all}")).to_owned()
    }

    /// Where the text is no token, and why.
    fn error(src: &str) -> (usize, usize, String) {
        let e = lex(src).unwrap_err();
        let (line, col) = place(src, e.at);
        (line, col, e.msg)
    }

    /// SANY's numbers in another base are one token: `\b101`, `\o17`, `\hFF` in either case; but `\o`
    /// alone and `1..5` are operators, and a decimal is a number, `.` and a number.
    #[test]
    fn numbers_in_another_base_are_one_token() {
        for n in [r"\b101", r"\B101", r"\o17", r"\O17", r"\hFF", r"\H1f"] {
            assert_eq!(toks(n), format!("num:{n}"));
        }
        assert_eq!(toks(r"\b102"), r"num:\b10 num:2");
        assert_eq!(toks(r"a \o b"), r"id:a \o id:b");
        assert_eq!(toks("1..5"), "num:1 .. num:5");
        assert_eq!(toks("1.5"), "num:1 . num:5");
    }

    #[test]
    fn spellings_are_one_each() {
        assert_eq!(toks(r"a \land b \lor ~c /= d =< e \union f"), r"id:a /\ id:b \/ ~ id:c # id:d <= id:e \cup id:f");
    }

    #[test]
    fn comments_nest_and_subscripts_split() {
        assert_eq!(
            toks("(* a (* b *) c *) [][N]_vars WF_vars(N) 1..2 S \\ T"),
            r"[] [ id:N ] _ id:vars WF_ id:vars ( id:N ) num:1 .. num:2 id:S \ id:T"
        );
        assert_eq!(toks("WF_1 SF__a ]_ a_ _"), "WF_ num:1 SF_ id:_a ] _ id:a_ _");
    }

    #[test]
    fn step_numbers_are_one_token_each_as_sany_lexes_them() {
        assert_eq!(
            toks("<1>2. <1>a_b <*>a_b <+>x.. <1>-.. <1>* <1> <<1>> a < 1 > b []ASSUME []PROVE"),
            "step:<1>2. step:<1>a_b step:<*>a id:_b step:<+>x.. step:<1>-.. step:<1>* step:<1> << num:1 >> id:a < num:1 > id:b \
             []ASSUME []PROVE"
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
            assert_eq!(toks(&format!("a {text} b")), format!("id:a {} id:b", op.text()), "{text}");
        }
        for &(name, op) in BACKSLASH {
            assert_eq!(toks(&format!("a \\{name} b")), format!("id:a {} id:b", op.text()), "\\{name}");
        }
        assert_eq!(toks(r"\oplus \ominus \odot \oslash \otimes"), r"(+) (-) (.) (/) (\X)");
        assert_eq!(toks("x^+^*' F(-) a---b"), "id:x ^+ ^* ' id:F (-) id:a -- - id:b");
    }

    /// SANY's lexer takes the longest operator that the letters after a `\` start with, and `\` alone if
    /// there is none (#50).
    #[test]
    fn a_backslash_word_is_the_longest_operator_it_starts_with() {
        for &(name, op) in BACKSLASH {
            assert_eq!(toks(&format!("a \\{name}Q")), format!("id:a {} id:Q", op.text()), "\\{name}");
        }
        assert_eq!(toks(r"\XSUBSET S \inn \subseteqS \sqsubb"), r"\X SUBSET id:S \in id:n \subseteq id:S \ id:sqsubb");
        assert_eq!(toks(r"\AAAx \Ex \orb \ob1 \b1b"), r"\AA id:Ax \E id:x \o id:rb \o id:b1 num:\b1 id:b");
        assert_eq!(toks(r"S \T x \mod y"), r"id:S \ id:T id:x \ id:mod id:y");
    }

    /// Each reserved word is a token of its own, and a name that only starts with one is a name.
    #[test]
    fn every_reserved_word_lexes() {
        for &(word, tok) in KEYWORDS {
            assert_eq!(tok.text(), word);
            assert_eq!(toks(word), word);
            assert_eq!(toks(&format!("{word}S1 {word}_")), format!("id:{word}S1 id:{word}_"));
        }
    }

    /// A string's text is without its escapes; the token is at the quote.
    #[test]
    fn strings_hold_escapes() {
        assert_eq!(toks(r#""a\"b\\c" """#), r#"str:a"b\c str:"#);
        assert_eq!(unescaped(r"\n\t\\n"), "\n\t\\n");
        let src = "---- MODULE M ----\n  \"é\" x\n====";
        let t = lex(src).unwrap();
        assert_eq!((place(src, t[3].at()), t[3].stop), ((2, 3), 3));
        assert_eq!((place(src, t[4].at()), t[4].stop), ((2, 7), 7));
        for (bad, msg) in [("\"a\\q\"", "an unknown escape in a string"), ("\"a\nb\"", "a string that never ends")] {
            assert_eq!(error(&format!("---- MODULE M ----\n {bad}")), (2, 2, msg.to_owned()));
        }
    }

    /// White space that isn't ASCII is a character of its line; any other such character is an error.
    #[test]
    fn text_that_is_not_ascii() {
        let src = "---- MODULE M ----\n\u{a0}\u{3000}x (* é→ *) y\n====";
        let t = lex(src).unwrap();
        assert_eq!((place(src, t[3].at()), t[3].stop), ((2, 3), 3));
        assert_eq!((place(src, t[4].at()), t[4].stop), ((2, 14), 14));
        assert_eq!(error("---- MODULE M ----\nx é y"), (2, 3, "unexpected character `é`".to_owned()));
        assert_eq!(error("---- MODULE M ----\nx ; y"), (2, 3, "unexpected character `;`".to_owned()));
        assert_eq!(error("---- MODULE M ----\nx \0"), (2, 3, "unexpected character `\0`".to_owned()));
    }

    #[test]
    fn a_nested_module_doesnt_end_the_text() {
        let src = "---- MODULE M ----\n  ---- MODULE Inner ----\n  x\n  ======\ny\n----\nMODULE\n====\nz";
        assert_eq!(shown(src, &lex(src).unwrap()), "BEGIN id:M ---- BEGIN id:Inner ---- id:x ==== id:y ---- MODULE ==== EOF");
    }

    #[test]
    fn text_outside_the_module_is_not_read() {
        let src = "notes ` here\n---- MODULE M ----\nx\n====\n` more";
        let t = lex(src).unwrap();
        assert_eq!(shown(src, &t), "BEGIN id:M ---- id:x ==== EOF");
        assert_eq!(place(src, t[3].at()), (3, 1));
    }

    /// The first `----` that `MODULE` follows starts the module, wherever it stands: after text on its
    /// line, in a comment, with a name right after it (#31). A tab after the dashes is no part of it.
    #[test]
    fn a_module_starts_at_the_first_dashes_and_module() {
        for (src, line, col, name) in [
            ("text ---- MODULE M ----\n====", 1, 6, "M"),
            ("a ---- b -----MODULE M ----\n====", 1, 10, "M"),
            ("(* ---- MODULE Fake *)\n---- MODULE M ----\n====", 1, 4, "Fake"),
            ("---- MODULES are\n---- MODULE M ----\n====", 1, 1, "S"),
            ("----\tMODULE N\n--- MODULE N\n----\nMODULE N\n  ---- MODULE M ----\n====", 5, 3, "M"),
        ] {
            let (t, _) = super::lex(&Source::new(src.as_bytes()));
            assert_eq!((t[0].tok, place(src, t[0].at())), (Tok::Begin, (line, col)), "{src}");
            assert_eq!(shown(src, &t[1..2]), format!("id:{name}"), "{src}");
        }
        for src in ["", "----\tMODULE M ----\n====", "---- Module M ----\n===="] {
            let (line, col, msg) = error(src);
            assert_eq!((line, col), (1, 1), "{src}");
            assert!(msg.contains("---- MODULE Name ----"), "{msg}");
        }
        assert_eq!(toks("----\tMODULE N"), "---- MODULE id:N");
    }

    /// The tokens before text that is no token are kept, and an `Eof` stands in its place (#35).
    #[test]
    fn tokens_stop_at_bad_text() {
        let src = "---- MODULE M ----\nx == 1 (* open\n====\n";
        let (t, bad) = super::lex(&Source::new(src.as_bytes()));
        assert_eq!(shown(src, &t), "BEGIN id:M ---- id:x == num:1 EOF");
        assert_eq!(t.last().map(|t| place(src, t.at())), Some((2, 8)));
        assert_eq!(bad.map(|e| place(src, e.at)), Some((2, 8)));
    }

    /// However long the text, only a few of its tokens are held at a time, and none is lost or read twice
    /// where the parser looks far ahead (#37).
    #[test]
    fn a_long_text_is_read_a_few_tokens_at_a_time() {
        let n = 50 * BATCH;
        let src = Source::new(format!("---- MODULE M ----\n{}\n====", "x ".repeat(n)));
        let mut toks = Tokens::new(&src);
        let mut last = toks.get(0).at();
        while toks.get(0).tok != Tok::Eof {
            toks.skip(1);
            assert!(toks.get(0).at() > last, "token {}", toks.count());
            last = toks.get(0).at();
            assert!(toks.lexer.out.capacity() <= 2 * BATCH, "room for {} tokens", toks.lexer.out.capacity());
        }
        // `Begin`, the name, `Dashes` and `End` around them.
        assert_eq!(toks.count(), n + 4);

        let mut toks = Tokens::new(&src);
        toks.reach(3 * BATCH);
        assert_eq!((toks.get(3).at(), toks.get(3 * BATCH).at()), (19, 19 + small(2 * (3 * BATCH - 3))));
        toks.reach(usize::MAX / 2);
        assert_eq!(toks.get(n + 3).tok, Tok::End);
    }

    /// A text that is UTF-8 isn't copied (#37).
    #[test]
    fn a_file_becomes_the_text_in_place() {
        let bytes = b"---- MODULE M ----\n====".to_vec();
        let at = bytes.as_ptr();
        assert_eq!(Source::new(bytes).text.as_ptr(), at);
    }

    /// Tabs reach to the next multiple of 8, as in SANY; the column to show counts characters.
    #[test]
    fn tab_stops_are_every_8_columns() {
        let src = "---- MODULE M ----\n\ta\tb\n       \tc \t \td\n====";
        let t = lex(src).unwrap();
        let at: Vec<(usize, u32)> = t[3..7].iter().map(|t| (place(src, t.at()).1, t.stop)).collect();
        assert_eq!(at, [(2, 9), (4, 17), (9, 9), (14, 25)]);
    }

    /// A byte order mark is no part of the text, and only there (#34).
    #[test]
    fn a_leading_bom_is_skipped() {
        let of = |bytes: &[u8]| Source::new(bytes).text;
        assert_eq!(of(b"\xEF\xBB\xBF---- MODULE"), "---- MODULE");
        assert_eq!(of(b"\xEF\xBB\xBF\xEF\xBB\xBFa"), "\u{FEFF}a");
        assert_eq!(of(b"a\xEF\xBB\xBF"), "a\u{FEFF}");
        assert_eq!(of(b""), "");
        // It takes no column: the module after it is at the first.
        let src = Source::new(b"\xEF\xBB\xBF---- MODULE M ----\n====");
        let (toks, bad) = super::lex(&src);
        assert_eq!((toks[0].tok, place(&src.text, toks[0].at()), bad), (Tok::Begin, (1, 1), None));
    }

    /// Bytes that aren't UTF-8 are one character to a column, and an error only outside comments (#34).
    #[test]
    fn bytes_that_are_not_utf8_are_an_error_outside_comments() {
        let lexed = |body: &[u8]| {
            let src = Source::new([b"\xE9 ---- MODULE M ----\n", body, b"\n====\n\xE9"].concat());
            let (toks, bad) = super::lex(&src);
            bad.map_or(Ok(toks), |e| Err((place(&src.text, e.at), e.msg)))
        };
        let toks = lexed(b"(* \xE9(*\xFF*)\xC3 *) x == \\* \xE9").unwrap();
        assert_eq!((toks[3].tok, toks[3].stop), (Tok::Ident, 15));
        for (body, col, byte) in [
            (&b"abc\xE9 == 1"[..], 4, "0xE9"),
            (b"x == \xA0 1", 6, "0xA0"),
            (b"(* \xE9 *) x == \"abc\xE9\"", 18, "0xE9"),
            // A U+FFFD written as such is a character like any other in a string.
            (b"x == \"\xEF\xBF\xBD\xE9\"", 8, "0xE9"),
            // The start of a character that is cut short is one run.
            (b"x == \"\xE2\x82\"", 7, "0xE2"),
        ] {
            let (at, msg) = lexed(body).unwrap_err();
            assert_eq!(at, (2, col), "{msg}");
            assert!(msg.starts_with(&format!("byte {byte} isn't UTF-8")), "{msg}");
        }
        assert!(lexed(b"x == \"\xEF\xBF\xBD\"").is_ok());
    }

    #[test]
    fn errors_say_where() {
        assert_eq!(error("---- MODULE M ----\n  (* open"), (2, 3, "a `(*` comment that never ends".to_owned()));
        assert!(lex("no module").is_err());
    }

    mod props {
        use super::super::*;
        use tear_pbt::prelude::*;

        /// Bytes, pieces of TLA+ in any order, or both, with a module's header first or not.
        fn garbage() -> Gen<Vec<u8>> {
            let known: Vec<&str> = SYMBOLS.iter().chain(KEYWORDS).map(|&(s, _)| s).collect();
            let piece = gens::frequency([
                (4, gens::constant_from(known).map(|s| s.as_bytes().to_vec())),
                (2, gens::constant_from(BACKSLASH.to_vec()).map(|(word, _)| format!("\\{word}").into_bytes())),
                (
                    4,
                    gens::constant_from(vec![
                        " ", "\n", "\t", "\r", "x", "1", "_", "\"", "\\", "(*", "*)", "\\*", "é", "\u{a0}", "<1>", "WF_",
                    ])
                    .map(|s| s.as_bytes().to_vec()),
                ),
                (1, gens::constant_from(vec!["---- MODULE M ----\n", "\n====\n", "----", "===="]).map(|s| s.as_bytes().to_vec())),
                (1, gens::bytes_len(0..=6)),
            ]);
            let header = gens::constant_from(vec!["---- MODULE M ----\n", "---- MODULE M ----\nX == ", ""]);
            gens::tuple((header, gens::vec(piece, 0..=40))).map(|(header, pieces)| [header.as_bytes(), &pieces.concat()].concat())
        }

        /// The tokens of any text are parts of it in order, that end with an `Eof`, and where it can't be
        /// read as tokens is a place in it.
        #[test]
        fn any_text_is_tokens_in_order() {
            property(garbage(), |cx, src: Vec<u8>| {
                let source = Source::new(src);
                let src = source.text.as_str();
                let (toks, bad) = lex(&source);
                let mut from = 0;
                for t in &toks {
                    prop_assert!(from <= t.at() && t.at() <= t.span.from && t.span.from <= t.span.to, "{t:?}");
                    prop_assert!(src.get(t.span.from as usize..t.span.to as usize).is_some(), "{t:?} is no part of the text");
                    from = t.span.to;
                }
                prop_assert_eq!(toks.iter().filter(|t| t.tok == Tok::Eof).count(), 1);
                let end = toks[toks.len() - 1];
                prop_assert_eq!(end.tok, Tok::Eof);
                if let Some(e) = &bad {
                    prop_assert_eq!(e.at, end.at());
                    let (line, col) = place(src, e.at);
                    prop_assert!(src.split('\n').nth(line - 1).is_some_and(|l| col <= l.chars().count() + 1), "{line}:{col}");
                }
                cx.collect(match &bad {
                    Some(e) if e.msg.contains("isn't UTF-8") => "not UTF-8",
                    Some(_) => "bad text",
                    None => "tokens",
                });
            })
            .cover("not UTF-8", 1.0)
            .cover("bad text", 10.0)
            .cover("tokens", 10.0)
            .runs(1_000)
            .seed(19)
            .failure_dir("none")
            .check();
        }
    }
}
