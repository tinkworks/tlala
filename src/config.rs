//! TLC's config files: which definitions to check, and what the constants are.

use crate::advice;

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
            let Ok(number) = rest[..n].parse() else { return err(format!("`{}` isn't an integer of 32 bits", &rest[..n.max(1)])) };
            out.push((Tok::Int(number), line));
            n
        } else if word > 0 {
            out.push((Tok::Word(rest[..word].to_owned()), line));
            word
        } else {
            return err(format!("unexpected `{c}`: {}", instead_of(rest)));
        };
        rest = &rest[taken..];
    }
    out.push((Tok::End, line));
    Ok(out)
}

/// What to write in place of what `rest` starts with, which no config has.
fn instead_of(rest: &str) -> &'static str {
    if rest.starts_with(['#', ';']) || rest.starts_with("//") {
        "a comment starts with `\\*`"
    } else if rest.starts_with(':') {
        "only a space is between a key and its names, as in `SPECIFICATION Spec`"
    } else {
        "a config has names and values, and no expressions: define what you need in the spec and name that here, as in `N <- MyN`"
    }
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

    fn many(&mut self, into: &mut Vec<(String, usize)>) {
        while let Some(name) = self.name() {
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

    fn constants(&mut self, into: &mut Vec<(String, Constant, usize)>) -> Result<()> {
        while let Some((name, line)) = self.name() {
            let given = match self.peek() {
                Tok::Sign('=') => {
                    self.pos += 1;
                    let module = self.of_module()?;
                    Constant::Value { module, value: self.value()? }
                }
                Tok::Arrow => {
                    self.pos += 1;
                    let module = self.of_module()?;
                    let Some((name, _)) = self.name() else { return self.fail("the name of a definition after `<-`") };
                    Constant::Is { module, name }
                }
                _ => return self.fail(&format!("`=` or `<-` after `{name}`")),
            };
            into.push((name, given, line));
        }
        Ok(())
    }
}

pub(crate) fn parse(src: &str) -> Result<Config> {
    let mut p = Parser { toks: lex(src)?, pos: 0 };
    let mut c = Config::default();
    loop {
        let line = p.line();
        let key = match p.next() {
            Tok::End => return Ok(c),
            Tok::Word(w) => w,
            _ => {
                p.pos -= 1;
                return p.fail("a key, such as `SPECIFICATION`, or the name of a definition, which is all that a key takes");
            }
        };
        match key.as_str() {
            "SPECIFICATION" => p.one(&key, &mut c.specification)?,
            "INIT" => p.one(&key, &mut c.init)?,
            "NEXT" => p.one(&key, &mut c.next)?,
            "SYMMETRY" => p.one(&key, &mut c.symmetry)?,
            "VIEW" => p.one(&key, &mut c.view)?,
            "ALIAS" => p.one(&key, &mut c.alias)?,
            "INVARIANT" | "INVARIANTS" => p.many(&mut c.invariants),
            "PROPERTY" | "PROPERTIES" => p.many(&mut c.properties),
            "CONSTRAINT" | "CONSTRAINTS" => p.many(&mut c.constraints),
            "POSTCONDITION" | "POSTCONDITIONS" => p.many(&mut c.postconditions),
            "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => p.many(&mut c.action_constraints),
            "CONSTANT" | "CONSTANTS" => p.constants(&mut c.constants)?,
            "CHECK_DEADLOCK" => match p.next() {
                Tok::Word(w) if w == "TRUE" || w == "FALSE" => c.check_deadlock = Some(w == "TRUE"),
                _ => return Err(ConfigError { line, msg: "expected TRUE or FALSE after `CHECK_DEADLOCK`".to_owned() }),
            },
            _ => {
                let meant = advice::nearest(&key, KEYS.iter().copied()).map_or_else(String::new, |k| format!(": did you mean `{k}`?"));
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
            ("SPECIFICATION: Spec", 1, "unexpected `:`: only a space is between a key and its names"),
            ("# a comment", 1, "a comment starts with `\\*`"),
            ("CONSTANT\nN = 1+2", 2, "unexpected `+`: a config has names and values, and no expressions"),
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
}
