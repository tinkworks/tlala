//! Reads JSON as the `Json` module of the `CommunityModules` does: an array is a sequence, an object a record.
//! TLC also reads what isn't JSON, like `[a, 'b']`, and cuts `1.5` to `1`: both are errors here.
//!
//! It writes a value as that module does too ([`text`]).
//!
//! And reads the states of a run ([`state`]), where an object with one name that starts with `#` is a value that JSON has none
//! for, as in the Informal Trace Format of Apalache.

use crate::value::{Data, Out, Val, Values, fault};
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

/// What a value is written as: `ToJson` has no say in it, `ToJsonArray` and `ToJsonObject` do for the outermost.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum As {
    Any,
    Array,
    Object,
}

/// The JSON of a value, without a space: a sequence and a set are arrays, a function an object with its arguments as TLA+ for
/// names, and a model value its name.
pub(crate) fn text(vals: &Values, v: Val, to: As) -> Out<String> {
    let mut out = String::new();
    let record = |dom: Val| -> Out<bool> { Ok(vals.elems(dom)?.iter().all(|&x| vals.as_str(x).is_some())) };
    match (to, vals.data(v)) {
        (As::Object, Some(Data::Seq(all))) => {
            object(vals, &mut out, all.iter().enumerate().map(|(i, &v)| (i.to_string(), v)).collect())?;
        }
        (As::Any, _) | (As::Array, Some(Data::Seq(_) | Data::Set(_) | Data::Sym(_))) | (As::Object, Some(Data::Fun(..))) => {
            put(vals, &mut out, v)?;
        }
        (As::Array, Some(Data::Fun(dom, _))) if !record(*dom)? => put(vals, &mut out, v)?,
        _ => {
            let what = if to == As::Array {
                "ToJsonArray of {}, which isn't a sequence or a set"
            } else {
                "ToJsonObject of {}, which isn't a function"
            };
            return fault(what.replace("{}", &vals.show(v)));
        }
    }
    Ok(out)
}

fn put(vals: &Values, out: &mut String, v: Val) -> Out<()> {
    match vals.data(v) {
        // What is no data is an integer.
        None | Some(Data::Big(_)) => out.push_str(&vals.show(v)),
        Some(Data::Bool(b)) => out.push_str(if *b { "true" } else { "false" }),
        Some(Data::Str(s) | Data::Model(s)) => put_string(out, s),
        Some(Data::Fun(dom, to)) => {
            let name = |x: Val| vals.as_str(x).map_or_else(|| vals.show(x), str::to_owned);
            object(vals, out, vals.elems(*dom)?.iter().map(|&x| name(x)).zip(to.iter().copied()).collect())?;
        }
        Some(Data::Seq(_) | Data::Set(_) | Data::Sym(_)) => {
            let all = if let Some(all) = vals.as_seq(v) { all } else { vals.elems(v)? };
            for (i, &v) in all.iter().enumerate() {
                out.push(if i == 0 { '[' } else { ',' });
                put(vals, out, v)?;
            }
            out.push_str(if all.is_empty() { "[]" } else { "]" });
        }
    }
    Ok(())
}

/// Two arguments may be the same text, as a model value and a string: the first has the place and the last the value.
fn object(vals: &Values, out: &mut String, fields: Vec<(String, Val)>) -> Out<()> {
    let last: HashMap<&str, Val> = fields.iter().map(|(name, v)| (name.as_str(), *v)).collect();
    let mut had = std::collections::HashSet::new();
    out.push('{');
    for (name, _) in &fields {
        if !had.insert(name) {
            continue;
        }
        if had.len() > 1 {
            out.push(',');
        }
        put_string(out, name);
        out.push(':');
        put(vals, out, last[name.as_str()])?;
    }
    out.push('}');
    Ok(())
}

fn put_string(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            '\0'..' ' | '\u{2028}' | '\u{2029}' => out.push_str(&format!("\\u{:04x}", u32::from(c))),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// A state of a run: the object in `text`, with a value for each variable that it names.
pub(crate) fn state(vals: &Values, text: &str) -> Result<Vec<(String, Val)>, String> {
    let mut p = Parser { text, at: 0, once: true };
    let read = p.value(0).and_then(|j| {
        p.space();
        if p.at < text.len() { p.fail("the end") } else { Ok(j) }
    });
    match read.map_err(|(_, msg)| msg)? {
        Json::Object(all) => all
            .into_iter()
            .map(|(name, j)| {
                let v = logged(vals, &j).map_err(|msg| format!("`{name}`: {msg}"))?;
                Ok((name, v))
            })
            .collect(),
        _ => Err("this isn't a state: expected an object with the names of variables".to_owned()),
    }
}

/// The value of a variable in a run.
fn logged(vals: &Values, j: &Json) -> Result<Val, String> {
    let each = |all: &[Json]| all.iter().map(|j| logged(vals, j)).collect::<Result<Vec<_>, _>>();
    let made = match j {
        Json::Bool(_) | Json::Int(_) | Json::Str(_) => value(vals, j),
        Json::Array(all) => Ok(vals.seq(&each(all)?)),
        Json::Object(all) => match all.iter().find(|(name, _)| name.starts_with('#')) {
            None => vals.fun_of(&all.iter().map(|(name, j)| Ok((vals.str(name), logged(vals, j)?))).collect::<Result<Vec<_>, String>>()?),
            Some(_) if all.len() > 1 => return Err("a name that starts with `#` must be the only one of its object".to_owned()),
            Some((name, j)) => match (name.as_str(), j) {
                ("#set", Json::Array(all)) => vals.set(&mut each(all)?),
                ("#tup", Json::Array(all)) => Ok(vals.seq(&each(all)?)),
                ("#model", Json::Str(name)) => Ok(vals.model(name)),
                ("#bigint", Json::Str(n)) => match n.parse() {
                    Ok(n) => Ok(vals.int(n)),
                    Err(_) => return Err(format!("the number {n} isn't written as an integer of 32 bits")),
                },
                ("#map", Json::Array(all)) => vals.fun_of(&pairs(vals, all)?),
                _ => {
                    return Err(format!(
                        "`{name}` isn't known like this: expected `#set`, `#tup` or `#map` with an array, or `#model` or `#bigint` with a string"
                    ));
                }
            },
        },
    };
    made.map_err(|e| e.msg)
}

/// The arguments and values of a function, `[[1, "a"], [2, "b"]]`.
fn pairs(vals: &Values, all: &[Json]) -> Result<Vec<(Val, Val)>, String> {
    let mut had = std::collections::HashSet::new();
    let mut out = Vec::new();
    for j in all {
        let Json::Array(pair) = j else { return Err("a `#map` has pairs in it: `[argument, value]`".to_owned()) };
        let [x, to] = pair.as_slice() else { return Err("a `#map` has pairs in it: `[argument, value]`".to_owned()) };
        let x = logged(vals, x)?;
        if !had.insert(x) {
            return Err(format!("a `#map` has two values for {}", vals.show(x)));
        }
        out.push((x, logged(vals, to)?));
    }
    Ok(out)
}

/// The one value that `text` holds, or the byte of what is wrong.
fn parse(text: &str) -> Result<Json, (usize, String)> {
    let mut p = Parser { text, at: 0, once: false };
    let j = p.value(0)?;
    p.space();
    if p.at < text.len() { p.fail("the end") } else { Ok(j) }
}

struct Parser<'t> {
    text: &'t str,
    at: usize,
    /// Whether a name that an object has twice is an error.
    once: bool,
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
                    if self.once {
                        return Err((self.at, format!("the name \"{name}\" is twice in one object")));
                    }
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
    fn reads_a_state_of_a_run() {
        let said = |text: &str| {
            let vals = Values::new();
            state(&vals, text).map(|all| all.iter().map(|(name, v)| format!("{name}={}", vals.show(*v))).collect::<Vec<_>>().join(" "))
        };
        for (text, is) in [
            (r#"{"x": 1, "y": "a"}"#, r#"x=1 y="a""#),
            (r##"{"x": {"#set": [2, 1, 2]}}"##, "x={1, 2}"),
            (r##"{"x": {"#set": []}, "y": {"#map": []}, "z": {}}"##, "x={} y=<<>> z=<<>>"),
            (r##"{"x": {"#tup": [1, {"#model": "m1"}]}}"##, "x=<<1, m1>>"),
            (r##"{"x": {"#map": [[2, "b"], [1, "a"]]}}"##, r#"x=<<"a", "b">>"#),
            (r##"{"x": {"#map": [["k", {"#bigint": "-7"}]]}}"##, "x=[k |-> -7]"),
            ("{}", ""),
        ] {
            assert_eq!(said(text).as_deref(), Ok(is), "{text}");
        }
        for (text, msg) in [
            ("[1]", "isn't a state"),
            (r#"{"x": 1"#, "expected `,` or `}`"),
            (r#"{"x": 1} 2"#, "expected the end"),
            (r#"{"x": 1, "x": 1}"#, "\"x\" is twice"),
            (r#"{"x": null}"#, "`null` is no value"),
            (r##"{"x": {"#set": 1}}"##, "`x`: `#set` isn't known like this"),
            (r##"{"x": {"#sets": []}}"##, "`#sets` isn't known"),
            (r##"{"x": {"#set": [], "y": 1}}"##, "must be the only one"),
            (r##"{"x": {"#set": [1, "a"]}}"##, "compare"),
            (r##"{"x": {"#map": [[1, 2], [1, 3]]}}"##, "two values for 1"),
            (r##"{"x": {"#map": [[1]]}}"##, "pairs in it"),
            (r##"{"x": {"#bigint": "2147483648"}}"##, "32 bits"),
        ] {
            let said = said(text);
            assert!(said.as_ref().is_err_and(|e| e.contains(msg)), "{text}: {said:?}");
        }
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

    /// What `tlala-trace` writes, `tlala trace` reads as the same value, and it refuses what has none.
    #[test]
    fn what_is_written_can_be_read() {
        use tlala_trace::{Run, ToTla, Value};
        fn draw(random: &mut u64, n: u64) -> u64 {
            *random = random.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (*random >> 33) % n
        }
        fn any(random: &mut u64, depth: u32) -> Value {
            let many = |random: &mut u64| (0..draw(random, 4)).map(|_| any(random, depth - 1)).collect::<Vec<_>>();
            let names = ["a", "b", "#set", "", "\u{1}\"\\\u{e9}"];
            match draw(random, if depth == 0 { 6 } else { 14 }) {
                0..3 => Value::Int(i128::from(draw(random, 3))),
                3 => Value::Str(names[usize::try_from(draw(random, 5)).expect("few")].to_owned()),
                4 => Value::model(["m", "n"][usize::from(draw(random, 2) == 0)]),
                5 => (draw(random, 2) == 0).to_tla(),
                6..8 => Value::Seq(many(random)),
                8..10 => Value::Set(many(random)),
                10 => Value::record(names.into_iter().zip(many(random))),
                _ => Value::Fun(many(random).into_iter().map(|x| (x, any(random, depth - 1))).collect()),
            }
        }
        // The value as tlala makes it, with no text between.
        fn made(vals: &Values, v: &Value) -> Result<Val, String> {
            let each = |all: &[Value]| all.iter().map(|v| made(vals, v)).collect::<Result<Vec<_>, _>>();
            let fun = |all: Vec<(Val, Val)>| {
                let args: std::collections::HashSet<Val> = all.iter().map(|&(x, _)| x).collect();
                if args.len() < all.len() { Err("an argument twice".to_owned()) } else { vals.fun_of(&all).map_err(|e| e.msg) }
            };
            match v {
                Value::Bool(b) => Ok(Val::bool(*b)),
                Value::Int(n) => i32::try_from(*n).map(|n| vals.int(n)).map_err(|e| e.to_string()),
                Value::Str(s) => Ok(vals.str(s)),
                Value::Model(name) => Ok(vals.model(name)),
                Value::Seq(all) => Ok(vals.seq(&each(all)?)),
                Value::Set(all) => vals.set(&mut each(all)?).map_err(|e| e.msg),
                Value::Record(all) => {
                    fun(all.iter().map(|(name, v)| Ok((vals.str(name), made(vals, v)?))).collect::<Result<_, String>>()?)
                }
                Value::Fun(all) => fun(all.iter().map(|(x, v)| Ok((made(vals, x)?, made(vals, v)?))).collect::<Result<_, String>>()?),
            }
        }
        let write = |v: &Value| {
            let mut run = Run::new(Vec::new());
            run.state(&[("x", v.clone())]).map(|()| String::from_utf8(run.into_inner()).expect("text"))
        };
        let vals = Values::new();
        // tlala has strings in the order it met them, and the crate in that of the alphabet.
        for s in ["", "#set", "\u{1}\"\\\u{e9}", "a", "b"] {
            vals.str(s);
        }
        for s in ["m", "n"] {
            vals.model(s);
        }
        let (mut random, mut refused, mut strict) = (1, 0, 0);
        for _ in 0..20_000 {
            let v = any(&mut random, 3);
            match (write(&v), made(&vals, &v)) {
                (Ok(line), Ok(is)) => assert_eq!(state(&vals, &line), Ok(vec![("x".to_owned(), is)]), "{v:?}: {line}"),
                (Err(_), Err(_)) => refused += 1,
                // Whether these can be compared depends on which is asked first.
                (Err(e), Ok(_)) if e.to_string().contains("can't compare") => strict += 1,
                (line, is) => panic!("{v:?}: {line:?}, but {:?}", is.map(|is| vals.show(is))),
            }
        }
        assert!((2_000..15_000).contains(&refused) && strict * 20 < refused, "{refused} {strict}");
        // As deep as the crate writes, by each form.
        let forms =
            [|v| Value::Seq(vec![v]), |v| Value::record([("a", v)]), |v| Value::Set(vec![v]), |v| Value::Fun(vec![(v, 1.to_tla())])];
        for of in forms {
            let deep = (0..99).fold(1.to_tla(), |v, _| of(v));
            assert!(state(&vals, &write(&deep).expect("not too deep")).is_ok());
            write(&of(deep)).expect_err("too deep");
        }
    }
}
