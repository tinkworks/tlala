//! TLC's config files: which definitions to check, and what the constants are.

use crate::advice;
use std::fmt::Write as _;

/// A constant's value as a config writes it.
#[derive(Debug, PartialEq, Clone)]
pub(crate) enum Given {
    Int(i32),
    Str(String),
    Bool(bool),
    /// A name that means nothing else: a value that differs from every other.
    Model(String),
    Set(Vec<Given>),
}

/// `N = 3`, or `Op <- Other`, which may be for one module: `Op <- [M]Other`.
#[derive(Debug, PartialEq, Clone)]
pub(crate) enum Constant {
    Value { module: Option<String>, value: Given },
    Is { module: Option<String>, name: String },
}

/// The names in it have the line they are on.
#[derive(Debug, Default)]
pub(crate) struct Config {
    pub(crate) specification: Option<(String, usize)>,
    pub(crate) init: Option<(String, usize)>,
    pub(crate) next: Option<(String, usize)>,
    pub(crate) constants: Vec<(String, Constant, usize)>,
    pub(crate) invariants: Vec<(String, usize)>,
    pub(crate) properties: Vec<(String, usize)>,
    pub(crate) constraints: Vec<(String, usize)>,
    pub(crate) action_constraints: Vec<(String, usize)>,
    pub(crate) symmetry: Option<(String, usize)>,
    pub(crate) view: Option<(String, usize)>,
    pub(crate) alias: Option<(String, usize)>,
    pub(crate) postconditions: Vec<(String, usize)>,
    pub(crate) check_deadlock: Option<bool>,
    /// How many threads the check has and whether it looks for deadlocks, which the command line says too.
    pub(crate) run: Option<(usize, bool)>,
    /// Whether the spec may run programs.
    pub(crate) may_run: bool,
    /// Whether random behaviors are looked at, and not every state.
    pub(crate) simulates: bool,
    /// Whether to note which definitions and alternatives each step goes through (`--coverage`).
    pub(crate) coverage: bool,
    /// The lines that start with a name in a list that is near to a key, and what to say of one if the spec doesn't define it.
    pub(crate) meant: Vec<(usize, String)>,
}

#[derive(Debug, PartialEq)]
pub(crate) struct ConfigError {
    pub(crate) line: usize,
    pub(crate) msg: String,
}

type Result<T> = std::result::Result<T, ConfigError>;

const KEYS: &[&str] = &[
    "ACTION_CONSTRAINT",
    "ACTION_CONSTRAINTS",
    "ALIAS",
    "CHECK_DEADLOCK",
    "CONSTANT",
    "CONSTANTS",
    "CONSTRAINT",
    "CONSTRAINTS",
    "INIT",
    "INVARIANT",
    "INVARIANTS",
    "NEXT",
    "POSTCONDITION",
    "POSTCONDITIONS",
    "PROPERTIES",
    "PROPERTY",
    "SPECIFICATION",
    "SYMMETRY",
    "TYPE",
    "TYPE_CONSTRAINT",
    "VIEW",
];

#[derive(Debug, PartialEq, Clone)]
enum Tok {
    Word(String),
    Int(i32),
    Str(String),
    Sign(char),
    Arrow,
    End,
}

fn lex(src: &str) -> Result<Vec<(Tok, usize)>> {
    let mut out = Vec::new();
    let mut line = 1;
    let mut rest = src.trim_start_matches('\u{feff}');
    while let Some(c) = rest.chars().next() {
        let err = |msg: String| Err(ConfigError { line, msg });
        let word = rest.find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '!')).unwrap_or(rest.len());
        let taken = if c == '\n' {
            line += 1;
            1
        } else if c.is_whitespace() {
            c.len_utf8()
        } else if rest.starts_with("\\*") {
            rest.find('\n').unwrap_or(rest.len())
        } else if rest.starts_with("(*") {
            let Some(n) = comment(rest) else { return err("this comment has no end: `*)`".to_owned()) };
            line += rest[..n].matches('\n').count();
            n
        } else if rest.starts_with("<-") {
            out.push((Tok::Arrow, line));
            2
        } else if c == '"' {
            let Some(n) = rest[1..].find(['"', '\n']).filter(|&n| rest[1 + n..].starts_with('"')) else {
                return err("this string has no end".to_owned());
            };
            out.push((Tok::Str(rest[1..=n].to_owned()), line));
            n + 2
        } else if "={},[]".contains(c) {
            out.push((Tok::Sign(c), line));
            1
        } else if c == '-' || (word > 0 && rest[..word].bytes().all(|b| b.is_ascii_digit())) {
            let digits = usize::from(c == '-');
            let n = digits + rest[digits..].bytes().take_while(u8::is_ascii_digit).count();
            let Ok(number) = rest[..n].parse() else {
                // A `->`, as in `[S -> T]`.
                let advice = if n == digits { instead_of(&out, line, rest) } else { String::new() };
                return err(format!("`{}` isn't an integer of 32 bits{advice}", &rest[..n.max(1)]));
            };
            out.push((Tok::Int(number), line));
            n
        } else if word > 0 {
            out.push((Tok::Word(rest[..word].to_owned()), line));
            word
        } else {
            return err(format!("unexpected `{c}`{}", instead_of(&out, line, rest)));
        };
        rest = &rest[taken..];
    }
    out.push((Tok::End, line));
    Ok(out)
}

/// What to do about a constant's value that only a spec can have.
fn in_the_spec(name: &str) -> String {
    format!(
        ": a value here is no tuple, record, function or other expression: define it in the spec, as in `My{name} == ...`, and write \
         `{name} <- My{name}`"
    )
}

/// The constant whose value the tokens `before` end in, if `rest` goes on with a tuple, a record, a function or parentheses there.
fn beyond_a_value<'a>(before: &'a [(Tok, usize)], line: usize, rest: &str) -> Option<&'a str> {
    let is = |at: usize, signs: &[char]| matches!(before[at].0, Tok::Sign(c) if signs.contains(&c));
    // The `=` of a constant, and none in a set or a record.
    let at = (1..before.len())
        .rev()
        .find(|&i| is(i, &['=']) && matches!(before[i - 1].0, Tok::Word(_)) && (i == 1 || !is(i - 2, &['{', '['])))?;
    let Tok::Word(name) = &before[at - 1].0 else { return None };
    let key = before[..at - 1].iter().rev().find_map(|(t, _)| KEYS.iter().find(|k| matches!(t, Tok::Word(w) if w == *k)))?;
    if !matches!(*key, "CONSTANT" | "CONSTANTS") || KEYS.contains(&name.as_str()) {
        return None;
    }
    let mut value = &before[at + 1..];
    // The module that the value is for.
    if let [(Tok::Sign('['), _), (Tok::Word(_), _), (Tok::Sign(']'), _), after @ ..] = value {
        value = after;
    }
    let mut open = Vec::new();
    let has_no_end = value.iter().all(|(t, _)| {
        match t {
            Tok::Sign(c @ ('{' | '[')) => open.push(*c),
            Tok::Sign('}' | ']') => drop(open.pop()),
            _ => {}
        }
        !open.is_empty()
    });
    let starts = |with: &[&str]| with.iter().any(|w| rest.starts_with(w));
    let is_beyond = if has_no_end {
        starts(&["<<", "(", "|->"]) || (open.contains(&'[') && starts(&["\\", ":", "->", "."]))
    } else {
        // What is given arguments, as in `f(3)`.
        matches!(value, [(Tok::Word(_), l)] if *l == line) && starts(&["("])
    };
    is_beyond.then_some(name)
}

/// What to do about `rest`, which starts with what no config has, after the tokens `before` it: nothing unless that is sure.
fn instead_of(before: &[(Tok, usize)], line: usize, rest: &str) -> String {
    if let Some(name) = beyond_a_value(before, line, rest) {
        return in_the_spec(name);
    }
    let key = before.iter().rev().find_map(|(t, _)| if let Tok::Word(w) = t { KEYS.iter().find(|k| *k == w) } else { None });
    let constants = matches!(key, Some(&("CONSTANT" | "CONSTANTS")));
    let last = before.last().filter(|t| t.1 == line).map(|t| &t.0);
    let ends = || rest.lines().next().is_some_and(|l| l.trim_end() == ";");
    match last {
        None if rest.starts_with('#') || rest.starts_with("//") => ": a comment starts with `\\*`".to_owned(),
        Some(_) if ends() => ": nothing ends a line of a config: leave it out".to_owned(),
        Some(Tok::Word(w)) if rest.starts_with(':') && KEYS.contains(&w.as_str()) => {
            format!(": there is only a space after `{w}`: leave it out")
        }
        Some(Tok::Word(w)) if rest.starts_with(':') && constants => format!(": a constant's value comes after a `=`, as in `{w} = 3`"),
        Some(Tok::Int(_)) if constants && ["+", "*", "^", ".."].iter().any(|op| rest.starts_with(op)) => {
            let name = before.windows(2).rev().find_map(|w| match w {
                [(Tok::Word(name), _), (Tok::Sign('='), _)] => Some(name.as_str()),
                _ => None,
            });
            in_the_spec(name.unwrap_or("N"))
        }
        Some(Tok::Word(w)) if ["<", ">", "+", "\\", "/\\"].iter().any(|op| rest.starts_with(op)) => match key {
            Some(&key) if !constants && key != "CHECK_DEADLOCK" && w != key => {
                format!(": `{key}` takes the name of a definition, and no expression: define it in the spec, and name that here")
            }
            _ => String::new(),
        },
        _ => String::new(),
    }
}

/// The key that `name` is meant for, if it is sure to be one: it starts a line, and something comes after it on that.
fn meant(name: &str, toks: &[(Tok, usize)], at: usize) -> String {
    let line = toks[at].1;
    let alone = (at == 0 || toks[at - 1].1 < line) && toks.get(at + 1).is_some_and(|t| t.1 == line && matches!(t.0, Tok::Word(_)));
    // These are keys to TLC, which checks nothing of them, and not here.
    let keys = KEYS.iter().copied().filter(|k| !k.starts_with("TYPE"));
    let near = advice::nearest(name, keys).filter(|_| alone && !KEYS.contains(&name));
    near.map_or_else(String::new, |k| format!(": did you mean `{k}`?"))
}

/// The length of the comment `src` starts with; comments nest.
fn comment(src: &str) -> Option<usize> {
    let mut depth = 0;
    let mut at = 0;
    loop {
        let next = at + src[at..].find(['(', '*'])?;
        let two = src.get(next..next + 2).unwrap_or("");
        match two {
            "(*" => depth += 1,
            "*)" => depth -= 1,
            _ => {}
        }
        at = next + if matches!(two, "(*" | "*)") { 2 } else { 1 };
        if depth == 0 {
            return Some(at);
        }
    }
}

struct Parser {
    toks: Vec<(Tok, usize)>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> &Tok {
        &self.toks[self.pos].0
    }

    fn line(&self) -> usize {
        self.toks[self.pos].1
    }

    fn next(&mut self) -> Tok {
        let tok = self.toks[self.pos].0.clone();
        self.pos = (self.pos + 1).min(self.toks.len() - 1);
        tok
    }

    fn fail<T>(&self, expected: &str) -> Result<T> {
        let found = match self.peek() {
            Tok::Word(w) => format!("`{w}`"),
            Tok::Int(n) => format!("`{n}`"),
            Tok::Str(s) => format!("\"{s}\""),
            Tok::Sign(c) => format!("`{c}`"),
            Tok::Arrow => "`<-`".to_owned(),
            Tok::End => "the end of the file".to_owned(),
        };
        Err(ConfigError { line: self.line(), msg: format!("expected {expected}, found {found}") })
    }

    /// A name, unless a key is next.
    fn name(&mut self) -> Option<(String, usize)> {
        let line = self.line();
        match self.peek() {
            Tok::Word(w) if !KEYS.contains(&w.as_str()) => {
                let w = w.clone();
                self.pos += 1;
                Some((w, line))
            }
            _ => None,
        }
    }

    fn one(&mut self, key: &str, into: &mut Option<(String, usize)>) -> Result<()> {
        let line = self.line();
        let Some(name) = self.name() else { return self.fail(&format!("a name after `{key}`")) };
        if let Some((first, _)) = into {
            return Err(ConfigError { line, msg: format!("a second `{key}`: `{first}` is one already") });
        }
        *into = Some(name);
        Ok(())
    }

    fn many(&mut self, into: &mut Vec<(String, usize)>, keys: &mut Vec<(usize, String)>) {
        while let Some(name) = self.name() {
            let key = meant(&name.0, &self.toks, self.pos - 1);
            if !key.is_empty() {
                keys.push((name.1, key));
            }
            into.push(name);
            if *self.peek() == Tok::Sign(',') {
                self.pos += 1;
            }
        }
    }

    fn value(&mut self) -> Result<Given> {
        Ok(match self.peek() {
            Tok::Int(_) | Tok::Str(_) | Tok::Word(_) => match self.next() {
                Tok::Int(n) => Given::Int(n),
                Tok::Str(s) => Given::Str(s),
                Tok::Word(w) if w == "TRUE" || w == "FALSE" => Given::Bool(w == "TRUE"),
                Tok::Word(w) => Given::Model(w),
                _ => return self.fail("a value"),
            },
            Tok::Sign('{') => {
                self.pos += 1;
                let mut all = Vec::new();
                while *self.peek() != Tok::Sign('}') {
                    all.push(self.value()?);
                    match self.peek() {
                        Tok::Sign(',') => self.pos += 1,
                        Tok::Sign('}') => {}
                        _ => return self.fail("`,` or `}` in a set"),
                    }
                }
                self.pos += 1;
                Given::Set(all)
            }
            _ => return self.fail("a value: a number, a string, TRUE, FALSE, a name or a set of these"),
        })
    }

    /// `[M]`, before what is only for the module `M`.
    fn of_module(&mut self) -> Result<Option<String>> {
        if *self.peek() != Tok::Sign('[') {
            return Ok(None);
        }
        self.pos += 1;
        let module = self.name().map(|n| n.0);
        if module.is_none() || *self.peek() != Tok::Sign(']') {
            return self.fail("a module's name in brackets");
        }
        self.pos += 1;
        Ok(module)
    }

    /// The error `e` in the value of `name`, which starts at `from`, with what to do if it is in a record or a function on that line.
    fn in_brackets(&self, from: usize, name: &str, mut e: ConfigError) -> ConfigError {
        let brackets = self.toks[from..=self.pos].iter().rposition(|t| t.0 == Tok::Sign('[')).map(|i| from + i);
        // `[M]` is the module that the value is for.
        let is_module = brackets == Some(from) && self.toks.get(from + 2).is_some_and(|t| t.0 == Tok::Sign(']'));
        if *self.peek() != Tok::End && !is_module && brackets.is_some_and(|b| self.toks[b].1 == self.line()) {
            e.msg += &in_the_spec(name);
        }
        e
    }

    fn constants(&mut self, into: &mut Vec<(String, Constant, usize)>) -> Result<()> {
        while let Some((name, line)) = self.name() {
            let given = match self.peek() {
                Tok::Sign('=') => {
                    self.pos += 1;
                    let from = self.pos;
                    let read = self.of_module().and_then(|module| Ok(Constant::Value { module, value: self.value()? }));
                    read.map_err(|e| self.in_brackets(from, &name, e))?
                }
                Tok::Arrow => {
                    self.pos += 1;
                    let module = self.of_module()?;
                    let Some((name, _)) = self.name() else { return self.fail("the name of a definition after `<-`") };
                    Constant::Is { module, name }
                }
                _ => {
                    // The name was the last token.
                    let meant = meant(&name, &self.toks, self.pos - 1);
                    return self.fail(&format!("`=` or `<-` after `{name}`")).map_err(|e| ConfigError { msg: e.msg + &meant, ..e });
                }
            };
            into.push((name, given, line));
        }
        Ok(())
    }
}

pub(crate) fn parse(src: &str) -> Result<Config> {
    let mut p = Parser { toks: lex(src)?, pos: 0 };
    let mut c = Config::default();
    let mut last = String::new();
    loop {
        let line = p.line();
        let key = match p.next() {
            Tok::End => return Ok(c),
            Tok::Word(w) => w,
            _ => {
                p.pos -= 1;
                let found = p.peek().clone();
                let lists = matches!(last.as_str(), "CONSTANT" | "CONSTANTS");
                return p.fail("a key, such as `SPECIFICATION`").map_err(|mut e| {
                    if found == Tok::Sign(',') && lists {
                        e.msg.push_str(": only a space or a new line is between two constants: leave it out");
                    } else if found == Tok::Sign('=') && matches!(last.as_str(), "INIT" | "NEXT" | "SPECIFICATION") {
                        let _ = write!(
                            e.msg,
                            ": `{last}` takes the name of a definition, and no expression: define it in the spec, and name that here"
                        );
                    }
                    e
                });
            }
        };
        if KEYS.contains(&key.as_str()) {
            last.clone_from(&key);
        }
        match key.as_str() {
            "SPECIFICATION" => p.one(&key, &mut c.specification)?,
            "INIT" => p.one(&key, &mut c.init)?,
            "NEXT" => p.one(&key, &mut c.next)?,
            "SYMMETRY" => p.one(&key, &mut c.symmetry)?,
            "VIEW" => p.one(&key, &mut c.view)?,
            "ALIAS" => p.one(&key, &mut c.alias)?,
            "INVARIANT" | "INVARIANTS" => p.many(&mut c.invariants, &mut c.meant),
            "PROPERTY" | "PROPERTIES" => p.many(&mut c.properties, &mut c.meant),
            "CONSTRAINT" | "CONSTRAINTS" => p.many(&mut c.constraints, &mut c.meant),
            "POSTCONDITION" | "POSTCONDITIONS" => p.many(&mut c.postconditions, &mut c.meant),
            "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => p.many(&mut c.action_constraints, &mut c.meant),
            "CONSTANT" | "CONSTANTS" => p.constants(&mut c.constants)?,
            "CHECK_DEADLOCK" => match p.next() {
                Tok::Word(w) if w == "TRUE" || w == "FALSE" => c.check_deadlock = Some(w == "TRUE"),
                _ => return Err(ConfigError { line, msg: "expected TRUE or FALSE after `CHECK_DEADLOCK`".to_owned() }),
            },
            _ => {
                let meant = meant(&key, &p.toks, p.pos - 1);
                return Err(ConfigError { line, msg: format!("`{key}` isn't a key of a TLC config that tlala reads{meant}") });
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_every_form() {
        let c = parse(
            "\\* a comment\nSPECIFICATION Spec (* one (* in *) another *)\nCONSTANTS\n  N = 3 M = -1\n  S = {a, {1, \"b\"}, TRUE}\n  \
             a = a\n  b = [M]c\n  Op <- Other\n  Nat <- [M]Small\nINVARIANTS A, B C\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap_or_else(|e| panic!("{e:?}"));
        assert_eq!(c.specification, Some(("Spec".to_owned(), 2)));
        assert_eq!(c.invariants.iter().map(|i| i.0.as_str()).collect::<Vec<_>>(), ["A", "B", "C"]);
        assert_eq!(c.check_deadlock, Some(false));
        let model = |s: &str| Given::Model(s.to_owned());
        let set = Given::Set(vec![model("a"), Given::Set(vec![Given::Int(1), Given::Str("b".to_owned())]), Given::Bool(true)]);
        let is = |module: Option<&str>, name: &str| Constant::Is { module: module.map(str::to_owned), name: name.to_owned() };
        let value = |module: Option<&str>, value| Constant::Value { module: module.map(str::to_owned), value };
        let want = [
            ("N", value(None, Given::Int(3))),
            ("M", value(None, Given::Int(-1))),
            ("S", value(None, set)),
            ("a", value(None, model("a"))),
            ("b", value(Some("M"), model("c"))),
            ("Op", is(None, "Other")),
            ("Nat", is(Some("M"), "Small")),
        ];
        assert_eq!(c.constants.iter().map(|(n, c, _)| (n.as_str(), c.clone())).collect::<Vec<_>>(), want);
    }

    #[test]
    fn says_what_is_wrong_and_where() {
        for (src, line, msg) in [
            ("INIT Init\nFOO x", 2, "`FOO` isn't a key"),
            ("INVARAINT A", 1, "`INVARAINT` isn't a key of a TLC config that tlala reads: did you mean `INVARIANT`?"),
            ("specification Spec", 1, "did you mean `SPECIFICATION`?"),
            ("INIT A\nINIT B", 2, "a second `INIT`: `A` is one already"),
            ("CONSTANT\nN 3", 2, "expected `=` or `<-` after `N`, found `3`"),
            ("CONSTANT N = {1", 1, "expected `,` or `}` in a set, found the end of the file"),
            ("CONSTANT N = 99999999999", 1, "isn't an integer of 32 bits"),
            ("INVARIANT A (* no end", 1, "this comment has no end"),
            ("CHECK_DEADLOCK maybe", 1, "expected TRUE or FALSE"),
        ] {
            let Err(e) = parse(src) else { panic!("{src:?} is read") };
            assert!(e.line == line && e.msg.contains(msg), "{src:?}: {e:?}");
        }
    }

    /// A tuple, a record, a function or parentheses in a value are for the spec, and the constant is named (#322).
    #[test]
    fn a_value_for_the_spec_is_said_to_be_one() {
        for (src, line) in [
            ("CONSTANT S = <<1, 2>>", 1),
            ("CONSTANT S = <<-1, 2>>", 1),
            ("CONSTANT N = 3\nS = {<<\"a\", TRUE>>}", 2),
            ("CONSTANTS\n  N = 3 S = {1,\n  {<<2>>}}", 3),
            ("CONSTANT S = [M]<<1>>", 1),
            ("CONSTANT S = (1)", 1),
            ("CONSTANT S = f(1)", 1),
            ("CONSTANT S = {1, (2)}", 1),
            ("CONSTANT S = [a |-> 1]", 1),
            ("CONSTANT S = [TYPE |-> 1]", 1),
            ("CONSTANT S = {[a |-> 1]}", 1),
            ("CONSTANT S = {a |-> 1}", 1),
            ("CONSTANT S = [x \\in {1} |-> x]", 1),
            ("CONSTANT S = [a: {1}]", 1),
            ("CONSTANT S = [{1} -> {2}]", 1),
            ("CONSTANT S = [f EXCEPT !.a = 1]", 1),
            ("CONSTANT S = [f EXCEPT ![1] = 2]", 1),
            ("CONSTANT S = {[a, b]}", 1),
            ("CONSTANT S = {1, [a]}", 1),
        ] {
            let Err(e) = parse(src) else { panic!("{src:?} is read") };
            assert!(e.line == line && e.msg.ends_with("as in `MyS == ...`, and write `S <- MyS`"), "{src:?}: {e:?}");
        }
        // Not in a value, or not sure to be one of these.
        for src in [
            "CONSTANT S = 3\nOp(x) = 3",
            "CONSTANT S = 3\nINIT (Init)",
            "CONSTANT S = 3\nINVARIANT <<A>>",
            "CONSTANT S <- <<1>>",
            "CONSTANT S = 3 <<",
            "CONSTANT S = 1.5",
            "CONSTANT S = {1, -}",
            "CONSTANT S = [M",
            "CONSTANT S = [M]",
            "CONSTANT S = [M] =",
            "CONSTANT S = [M\nN = 3",
            "INIT Init = <<1>>",
            "<<",
        ] {
            let Err(e) = parse(src) else { panic!("{src:?} is read") };
            assert!(!e.msg.contains("define it in the spec, as in"), "{src:?}: {e:?}");
        }
    }

    mod props {
        use super::super::*;
        use tear_pbt::prelude::*;

        /// Any text is a config or has an error on one of its lines, wherever a character of more than a byte is in it (#299).
        #[test]
        fn any_text_has_an_answer() {
            let pieces = [
                " ",
                "\n",
                "\r\n",
                "\\*",
                "(*",
                "*)",
                "\"",
                "<-",
                "=",
                "{",
                "}",
                ",",
                ":",
                ";",
                "#",
                "//",
                "-",
                "+",
                "..",
                "<",
                "<<",
                "(",
                "|->",
                "->",
                "/\\",
                "[",
                "]",
                "1",
                "99999999999",
                "x",
                "_",
                "é",
                "–",
                "“",
                "”",
                "≤",
                "∈",
                "\u{a0}",
                "\u{2028}",
                "\u{feff}",
                "\u{301}",
                "٣",
                "\u{1f980}",
                "INVARAINT",
            ];
            let piece = gens::constant_from(pieces.into_iter().chain(KEYS.iter().copied()).collect::<Vec<&str>>());
            property(gens::vec(piece, 0..=30), |cx, pieces: Vec<&str>| {
                let text = pieces.concat();
                let read = parse(&text);
                cx.collect(match &read {
                    Err(e) if e.msg.starts_with("unexpected `") && !e.msg.is_ascii() => "a symbol that isn't ASCII",
                    Err(_) => "another error",
                    Ok(_) => "a config",
                });
                if let Err(e) = read {
                    prop_assert!((1..=text.matches('\n').count() + 1).contains(&e.line), "{e:?}");
                }
            })
            .cover("a symbol that isn't ASCII", 10.0)
            .cover("another error", 10.0)
            .cover("a config", 1.0)
            .runs(2_000)
            .seed(299)
            .failure_dir("none")
            .check();
        }
    }
}
