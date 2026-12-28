//! Reads JSON as the `Json` module of the `CommunityModules` does: an array is a sequence, an object a record.
//! TLC also reads what isn't JSON, like `[a, 'b']`, and cuts `1.5` to `1`: both are errors here.

use crate::value::{Out, Val, Values, fault};
use std::collections::HashMap;

/// The most arrays and objects inside each other.
const DEEPEST: usize = 1000;

/// What a text holds. A value of it is made only once all of it is read.
enum Json {
    Bool(bool),
    Int(i32),
    Str(String),
    Array(Vec<Json>),
    /// Each name once, with its last value.
    Object(Vec<(String, Json)>),
}

/// The value of the file at `path`: of its whole text, or with `lines` the sequence of those of its lines that aren't blank.
pub(crate) fn file(vals: &Values, path: &str, lines: bool) -> Out<Val> {
    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) => return fault(format!("{path}: {e}")),
    };
    let Ok(text) = String::from_utf8(bytes) else { return fault(format!("{path}: it isn't UTF-8")) };
    match read(vals, &text, lines)? {
        Ok(v) => Ok(v),
        Err((line, msg)) => fault(format!("{path}:{line}: {msg}")),
    }
}

/// The value of a text, or the line of what is wrong with it.
fn read(vals: &Values, text: &str, lines: bool) -> Out<Result<Val, (usize, String)>> {
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    if !lines {
        return Ok(match parse(text) {
            Ok(j) => Ok(value(vals, &j)?),
            Err((at, msg)) => Err((1 + text[..at].matches('\n').count(), msg)),
        });
    }
    let mut all = Vec::new();
    for (i, line) in text.split('\n').enumerate() {
        if line.bytes().all(|b| matches!(b, b' ' | b'\t' | b'\r')) {
            continue;
        }
        match parse(line) {
            Ok(j) => all.push(value(vals, &j)?),
            Err((_, msg)) => return Ok(Err((i + 1, msg))),
        }
    }
    Ok(Ok(vals.seq(&all)))
}

/// The TLA+ value: names and strings are met in the order of the text.
fn value(vals: &Values, j: &Json) -> Out<Val> {
    Ok(match j {
        Json::Bool(b) => Val::bool(*b),
        Json::Int(n) => vals.int(*n),
        Json::Str(s) => vals.str(s),
        Json::Array(all) => vals.seq(&all.iter().map(|j| value(vals, j)).collect::<Out<Vec<_>>>()?),
        Json::Object(all) => vals.fun_of(&all.iter().map(|(name, j)| Ok((vals.str(name), value(vals, j)?))).collect::<Out<Vec<_>>>()?)?,
    })
}

/// The one value that `text` holds, or the byte of what is wrong.
fn parse(text: &str) -> Result<Json, (usize, String)> {
    let mut p = Parser { text, at: 0 };
    let j = p.value(0)?;
    p.space();
    if p.at < text.len() { p.fail("the end") } else { Ok(j) }
}

struct Parser<'t> {
    text: &'t str,
    at: usize,
}

type Read<T> = Result<T, (usize, String)>;

impl Parser<'_> {
    fn rest(&self) -> &str {
        &self.text[self.at..]
    }

    fn space(&mut self) {
        self.at = self.text.len() - self.rest().trim_start_matches([' ', '\t', '\n', '\r']).len();
    }

    fn fail<T>(&self, expected: &str) -> Read<T> {
        let found = self.rest().chars().next().map_or_else(|| "the end".to_owned(), |c| format!("`{c}`"));
        Err((self.at, format!("this isn't JSON: expected {expected}, found {found}")))
    }

    /// Takes `s` if it is next, after any space.
    fn take(&mut self, s: &str) -> bool {
        self.space();
        let is = self.rest().starts_with(s);
        self.at += if is { s.len() } else { 0 };
        is
    }

    fn value(&mut self, depth: usize) -> Read<Json> {
        if depth > DEEPEST {
            return Err((self.at, format!("more than {DEEPEST} arrays and objects inside each other")));
        }
        for (word, is) in [("true", true), ("false", false)] {
            if self.take(word) {
                return Ok(Json::Bool(is));
            }
        }
        if self.rest().starts_with("null") {
            return Err((self.at, "`null` is no value of TLA+".to_owned()));
        }
        if self.take("[") {
            let mut all = Vec::new();
            if self.take("]") {
                return Ok(Json::Array(all));
            }
            loop {
                all.push(self.value(depth + 1)?);
                if self.take("]") {
                    return Ok(Json::Array(all));
                }
                if !self.take(",") {
                    return self.fail("`,` or `]`");
                }
            }
        }
        if self.take("{") {
            let mut all: Vec<(String, Json)> = Vec::new();
            let mut places: HashMap<String, usize> = HashMap::new();
            if self.take("}") {
                return Ok(Json::Object(all));
            }
            loop {
                if !self.take("\"") {
                    return self.fail("a name in quotes");
                }
                let name = self.string()?;
                if !self.take(":") {
                    return self.fail("`:`");
                }
                let is = self.value(depth + 1)?;
                if let Some(&at) = places.get(&name) {
                    all[at].1 = is;
                } else {
                    places.insert(name.clone(), all.len());
                    all.push((name, is));
                }
                if self.take("}") {
                    return Ok(Json::Object(all));
                }
                if !self.take(",") {
                    return self.fail("`,` or `}`");
                }
            }
        }
        if self.take("\"") { self.string().map(Json::Str) } else { self.number() }
    }

    fn number(&mut self) -> Read<Json> {
        let rest = self.rest();
        let digits = |s: &str| s.len() - s.trim_start_matches(|c: char| c.is_ascii_digit()).len();
        let sign = usize::from(rest.starts_with('-'));
        let whole = digits(&rest[sign..]);
        if whole == 0 || whole > 1 && rest[sign..].starts_with('0') {
            return self.fail("a value");
        }
        let mut len = sign + whole;
        if rest[len..].starts_with('.') {
            let more = digits(&rest[len + 1..]);
            len += if more > 0 { 1 + more } else { 0 };
        }
        if rest[len..].starts_with(['e', 'E']) {
            let sign = usize::from(rest[len + 1..].starts_with(['+', '-']));
            let more = digits(&rest[len + 1 + sign..]);
            len += if more > 0 { 1 + sign + more } else { 0 };
        }
        let text = &rest[..len];
        let Ok(n) = text.parse() else {
            return Err((self.at, format!("the number {text} isn't written as an integer of 32 bits")));
        };
        self.at += len;
        Ok(Json::Int(n))
    }

    /// The rest of a string, after its first quote.
    fn string(&mut self) -> Read<String> {
        let mut out = String::new();
        loop {
            let rest = self.rest();
            let plain = rest.find(['"', '\\']).unwrap_or(rest.len());
            // A line's end or a tab in it isn't JSON, but says only one thing.
            out.push_str(&rest[..plain]);
            self.at += plain;
            if self.take_now("\"") {
                return Ok(out);
            }
            if !self.take_now("\\") {
                return self.fail("a `\"` that ends the string");
            }
            let Some(c) = self.rest().chars().next() else { return self.fail("what is escaped") };
            if self.take_now("u") {
                out.push(self.unicode()?);
                continue;
            }
            out.push(match c {
                '"' | '\\' | '/' => c,
                'b' => '\u{8}',
                'f' => '\u{c}',
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                _ => return self.fail("an escape: one of `\"\\/bfnrtu`"),
            });
            self.at += 1;
        }
    }

    fn take_now(&mut self, s: &str) -> bool {
        let is = self.rest().starts_with(s);
        self.at += if is { s.len() } else { 0 };
        is
    }

    /// The character of `\uXXXX`, after the `u`: one beyond 16 bits is written as two.
    fn unicode(&mut self) -> Read<char> {
        let first = self.hex()?;
        let mut code = first;
        if (0xD800..0xDC00).contains(&first) && self.take_now("\\u") {
            let second = self.hex()?;
            if (0xDC00..0xE000).contains(&second) {
                code = 0x1_0000 + ((first - 0xD800) << 10) + (second - 0xDC00);
            }
        }
        char::from_u32(code).map_or_else(|| self.fail("both halves of a character in `\\u`"), Ok)
    }

    fn hex(&mut self) -> Read<u32> {
        let four = self.rest().get(..4).filter(|h| h.bytes().all(|b| b.is_ascii_hexdigit()));
        let Some(n) = four.and_then(|h| u32::from_str_radix(h, 16).ok()) else { return self.fail("four hexadecimal digits") };
        self.at += 4;
        Ok(n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shown(text: &str, lines: bool) -> String {
        let vals = Values::new();
        match read(&vals, text, lines) {
            Ok(Ok(v)) => vals.show(v),
            Ok(Err((line, msg))) => format!("{line}: {msg}"),
            Err(e) => panic!("{text:?}: {}", e.msg),
        }
    }

    /// TLC 1.8 has the same values for these.
    #[test]
    fn reads_what_tlc_reads() {
        for (text, is) in [
            ("[0, -1, -0, 2147483647]", "<<0, -1, 0, 2147483647>>"),
            ("[true, false]", "<<TRUE, FALSE>>"),
            (r#"["a\"b", "c\\d", "\u0041", "é", "\ud83d\ude00", "\/", "a	b"]"#, r#"<<"a\"b", "c\\d", "A", "é", "😀", "/", "a\tb">>"#),
            (r#"{"a":1,"a":2}"#, "[a |-> 2]"),
            ("[{}, [], \"\"]", "<<<<>>, <<>>, \"\">>"),
            ("7", "7"),
            ("\u{feff} [1]\r\n", "<<1>>"),
        ] {
            assert_eq!(shown(text, false), is, "{text}");
        }
        assert_eq!(shown("1\n\n  \n{\"a\":2}\r\n3", true), "<<1, [a |-> 2], 3>>");
        assert_eq!(shown("", true), "<<>>");
        assert_eq!(shown(r#"{"b":1,"a":{"c":[]}}"#, false).matches("|->").count(), 3);
    }

    #[test]
    fn says_what_is_wrong_and_where() {
        for (text, line, msg) in [
            ("", 1, "expected a value, found the end"),
            ("[1,\n 2,]", 2, "expected a value, found `]`"),
            ("[1", 1, "expected `,` or `]`, found the end"),
            ("1 2", 1, "expected the end, found `2`"),
            ("[a]", 1, "expected a value, found `a`"),
            ("[01]", 1, "expected a value, found `0`"),
            ("[-]", 1, "expected a value, found `-`"),
            ("{a: 1}", 1, "expected a name in quotes, found `a`"),
            ("{\"a\" 1}", 1, "expected `:`, found `1`"),
            ("{\"a\": 1 \"b\"", 1, "expected `,` or `}`, found `\"`"),
            ("\n\"abc", 2, "ends the string, found the end"),
            (r#""\x""#, 1, "expected an escape"),
            (r#""\u12"#, 1, "expected four hexadecimal digits"),
            (r#""\ud83d""#, 1, "both halves"),
            ("\"\\", 1, "expected what is escaped"),
            ("[1,\nnull]", 2, "`null` is no value"),
            ("[1.5]", 1, "the number 1.5 isn't written as an integer"),
            ("[1e2]", 1, "the number 1e2 isn't"),
            ("[-2147483649]", 1, "the number -2147483649 isn't"),
        ] {
            let said = shown(text, false);
            assert!(said.starts_with(&format!("{line}: ")) && said.contains(msg), "{text:?}: {said}");
        }
        assert!(shown("1\n\n[", true).starts_with("3: "), "{}", shown("1\n\n[", true));
        // Only what Java's `trim` cuts makes a line empty.
        assert!(shown("1\n\u{a0}\n2", true).starts_with("2: "), "{}", shown("1\n\u{a0}\n2", true));
        let deep = |n: usize| "[".repeat(n) + &"]".repeat(n);
        assert!(shown(&deep(1000), false).starts_with("<<<<"));
        assert!(shown(&deep(1002), false).contains("inside each other"));
    }
}
