//! Writes down the states of a program, one JSON line each, so that `tlala trace` can check that the run keeps to a TLA+
//! specification.
//!
//! ```
//! use std::collections::BTreeSet;
//! use tlala_trace::{Run, ToTla, Value};
//!
//! struct Lease { holder: Option<String>, waiting: BTreeSet<String> }
//!
//! impl Lease {
//!     /// The specification's variables, as this program has them.
//!     fn write(&self, run: &mut Run<impl std::io::Write>) -> std::io::Result<()> {
//!         let holder = self.holder.as_ref().map_or(Value::model("none"), ToTla::to_tla);
//!         run.state(&[("holder", holder), ("waiting", self.waiting.to_tla())])
//!     }
//! }
//!
//! let mut run = Run::new(Vec::new()); // or Run::create("target/runs/lease.ndjson")?
//! let mut lease = Lease { holder: None, waiting: BTreeSet::from(["a".to_owned()]) };
//! lease.write(&mut run)?;
//! lease.holder = lease.waiting.pop_first();
//! lease.write(&mut run)?;
//! assert_eq!(
//!     String::from_utf8_lossy(run.get_ref()),
//!     "{\"holder\":{\"#model\":\"none\"},\"waiting\":{\"#set\":[\"a\"]}}\n{\"holder\":\"a\",\"waiting\":{\"#set\":[]}}\n"
//! );
//! # Ok::<(), std::io::Error>(())
//! ```
//!
//! Write the first state before the program does anything, and then one after each step of the specification. With several threads,
//! write while you hold the lock that makes the step one step, or the lines come in another order than the steps did.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Write as _;
use std::fs::File;
use std::io::{self, Write};
use std::path::Path;

/// The most values inside each other. Each is three arrays and objects at most, and `tlala trace` reads 1,000 of those; and with
/// this many a thread's stack is enough in a build without optimization too.
const DEEPEST: usize = 100;

/// A value of TLA+.
///
/// TLA+ doesn't say whether `1` and `"a"` are different, so values of two such kinds can't be in one set, or be arguments of one
/// function; nor can `<<1>>` and `<<"a">>`, or a record and a sequence. Only a model value differs from every other value. [`Run::state`] refuses such a set.
///
/// It also refuses a set with a record and a function that isn't one, unless one of them is empty, and a set with functions of one
/// size where the arguments of one start with a model value and those of another with a number, as tlala can't always compare those.
///
/// Some sets are written that `tlala trace` may not read: records or other functions of one size that share an argument, whose
/// values for it are of kinds that can't be compared, such as a number and a string. Whether those can be put in order depends on
/// which argument comes first, and so on the order of the names and model values: in the specification or the config, or, for a
/// name that neither has, where the run first writes it. If they can't, it is an error that names the line, never a wrong answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Bool(bool),
    /// tlala's integers have 32 bits, as TLC's: writing a larger one is an error.
    Int(i128),
    Str(String),
    /// `<<a, b>>`: a sequence or a tuple.
    Seq(Vec<Value>),
    /// `{a, b}`, in any order; what is in it twice counts once.
    Set(Vec<Value>),
    /// `[name |-> value]`, each name once.
    Record(Vec<(String, Value)>),
    /// A function: its arguments, each once, with their values.
    Fun(Vec<(Value, Value)>),
    /// A model value, by its name in the config.
    Model(String),
}

impl Value {
    /// `[name |-> value, ...]`.
    pub fn record<'n>(fields: impl IntoIterator<Item = (&'n str, Value)>) -> Self {
        Self::Record(fields.into_iter().map(|(name, v)| (name.to_owned(), v)).collect())
    }

    /// The model value that the config names so, as `r1` in `Ids = {r1, r2}`.
    pub fn model(name: impl Into<String>) -> Self {
        Self::Model(name.into())
    }

    /// `{a, b, ...}` of what isn't in a set of Rust's.
    pub fn set(of: impl IntoIterator<Item = Value>) -> Self {
        Self::Set(of.into_iter().collect())
    }

    /// The one form of all that are equal, or what is wrong with it. `depth` is how many values it is in.
    fn plain(&self, depth: usize) -> Result<Plain, String> {
        if depth > DEEPEST {
            return Err(format!("more than {DEEPEST} values are inside each other"));
        }
        let each = |all: &[Self]| all.iter().map(|v| v.plain(depth + 1)).collect::<Result<Vec<_>, _>>();
        Ok(match self {
            Self::Bool(b) => Plain::Bool(*b),
            Self::Int(n) => Plain::Int(i32::try_from(*n).map_err(|_| format!("the number {n} has more than 32 bits"))?),
            Self::Str(s) => Plain::Str(s.clone()),
            Self::Model(name) => Plain::Model(name.clone()),
            Self::Set(all) => {
                let mut all = each(all)?;
                sort(&mut all, |v| v)?;
                all.dedup();
                Plain::Set(all)
            }
            Self::Seq(all) => Plain::Fun((1..).map(Plain::Int).zip(each(all)?).collect()),
            Self::Record(all) => {
                fun(all.iter().map(|(name, v)| Ok((Plain::Str(name.clone()), v.plain(depth + 1)?))).collect::<Result<_, String>>()?)?
            }
            Self::Fun(all) => {
                fun(all.iter().map(|(x, v)| Ok((x.plain(depth + 1)?, v.plain(depth + 1)?))).collect::<Result<_, String>>()?)?
            }
        })
    }
}

/// A value as `tlala trace` has it: equal values are the same here. A sequence is a function of `1..n`, and a record one of strings.
#[derive(Debug, PartialEq, Eq)]
enum Plain {
    Model(String),
    Int(i32),
    Bool(bool),
    Str(String),
    /// Sorted, each element once.
    Set(Vec<Plain>),
    /// Sorted by argument, each once.
    Fun(Vec<(Plain, Plain)>),
}

/// [`Plain::kind`] of an integer and a string.
const INTEGER: u8 = 1;
const STRING: u8 = 3;

impl Plain {
    /// An order over all values, and whether the two can be compared in TLA+. As tlala's own: sets and functions by size, and then by
    /// the first part that differs. So if any two values of a sorted list can't be compared, there are two such next to each other.
    fn with(&self, other: &Self) -> (Ordering, bool) {
        fn first<'p>(x: impl Iterator<Item = &'p Plain>, y: impl Iterator<Item = &'p Plain>) -> (Ordering, bool) {
            x.zip(y).map(|(p, q)| p.with(q)).find(|o| o.0.is_ne()).unwrap_or((Ordering::Equal, true))
        }
        match (self, other) {
            (Self::Model(a), Self::Model(b)) | (Self::Str(a), Self::Str(b)) => (a.cmp(b), true),
            (Self::Int(a), Self::Int(b)) => (a.cmp(b), true),
            (Self::Bool(a), Self::Bool(b)) => (a.cmp(b), true),
            (Self::Set(a), Self::Set(b)) if a.len() == b.len() => first(a.iter(), b.iter()),
            (Self::Set(a), Self::Set(b)) => (a.len().cmp(&b.len()), true),
            (Self::Fun(a), Self::Fun(b)) => {
                let is = |all: &[(Self, Self)], kind| all.first().is_some_and(|(x, _)| x.kind() == kind);
                let (order, can) = if a.len() == b.len() {
                    first(a.iter().flat_map(|(x, v)| [x, v]), b.iter().flat_map(|(x, v)| [x, v]))
                } else {
                    (a.len().cmp(&b.len()), true)
                };
                // As TLC, tlala may not compare a record with another function of any size, nor a sequence with a function as long
                // whose arguments start with a model value. That depends on which of the two it is asked of, so neither is written.
                let records = a.is_empty() || b.is_empty() || is(a, STRING) == is(b, STRING);
                (order, can && records && (a.len() != b.len() || is(a, INTEGER) == is(b, INTEGER)))
            }
            _ => (self.kind().cmp(&other.kind()), self.kind() == 0 || other.kind() == 0),
        }
    }

    fn kind(&self) -> u8 {
        match self {
            Self::Model(_) => 0,
            Self::Int(_) => INTEGER,
            Self::Bool(_) => 2,
            Self::Str(_) => STRING,
            Self::Set(_) => 4,
            Self::Fun(_) => 5,
        }
    }

    /// Adds it to `out` as JSON.
    fn write(&self, out: &mut String) {
        match self {
            Self::Bool(b) => _ = write!(out, "{b}"),
            Self::Int(n) => _ = write!(out, "{n}"),
            Self::Str(s) => string(s, out),
            Self::Model(name) => {
                out.push_str("{\"#model\":");
                string(name, out);
                out.push('}');
            }
            Self::Set(all) => {
                out.push_str("{\"#set\":[");
                list(all, out, Self::write);
                out.push_str("]}");
            }
            Self::Fun(all) if (1..).zip(all).all(|(i, (x, _))| *x == Self::Int(i)) => {
                out.push('[');
                list(all, out, |(_, v), out| v.write(out));
                out.push(']');
            }
            // With a name that starts with `#`, an object would be read as another value.
            Self::Fun(all) if all.iter().all(|(x, _)| matches!(x, Self::Str(name) if !name.starts_with('#'))) => {
                out.push('{');
                list(all, out, |(x, v), out| {
                    x.write(out);
                    out.push(':');
                    v.write(out);
                });
                out.push('}');
            }
            Self::Fun(all) => {
                out.push_str("{\"#map\":[");
                list(all, out, |(x, v), out| {
                    out.push('[');
                    x.write(out);
                    out.push(',');
                    v.write(out);
                    out.push(']');
                });
                out.push_str("]}");
            }
        }
    }

    fn text(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }
}

/// Adds what `each` writes of each part, with commas between.
fn list<T>(all: &[T], out: &mut String, each: impl Fn(&T, &mut String)) {
    for (i, part) in all.iter().enumerate() {
        out.push_str(if i > 0 { "," } else { "" });
        each(part, out);
    }
}

/// Sorts by the value that `of` gives, or says which two can't be compared.
fn sort<T>(all: &mut [T], of: impl Fn(&T) -> &Plain) -> Result<(), String> {
    all.sort_by(|a, b| of(a).with(of(b)).0);
    match all.windows(2).find(|two| !of(&two[0]).with(of(&two[1])).1) {
        Some([a, b, ..]) => {
            let (a, b) = (of(a).text(), of(b).text());
            Err(format!("TLA+ can't compare {a} with {b}, so they can't be in one set, or be arguments of one function"))
        }
        _ => Ok(()),
    }
}

fn fun(mut all: Vec<(Plain, Plain)>) -> Result<Plain, String> {
    sort(&mut all, |(x, _)| x)?;
    if let Some([(x, _), ..]) = all.windows(2).find(|two| two[0].0 == two[1].0) {
        return Err(format!("a function or a record has two values for {}", x.text()));
    }
    Ok(Plain::Fun(all))
}

fn string(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' | '\\' => out.extend(['\\', c]),
            c if c < ' ' => _ = write!(out, "\\u{:04x}", u32::from(c)),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// What has a value of TLA+. There is none for an `Option`: which value a specification has for "none" is its own choice.
pub trait ToTla {
    fn to_tla(&self) -> Value;
}

impl ToTla for Value {
    fn to_tla(&self) -> Value {
        self.clone()
    }
}

impl<T: ToTla + ?Sized> ToTla for &T {
    fn to_tla(&self) -> Value {
        (**self).to_tla()
    }
}

impl<T: ToTla + ?Sized> ToTla for Box<T> {
    fn to_tla(&self) -> Value {
        (**self).to_tla()
    }
}

impl ToTla for bool {
    fn to_tla(&self) -> Value {
        Value::Bool(*self)
    }
}

macro_rules! integers {
    ($($t:ty)*) => {$(
        impl ToTla for $t {
            fn to_tla(&self) -> Value {
                Value::Int(i128::from(*self))
            }
        }
    )*};
}
integers!(i8 i16 i32 i64 u8 u16 u32 u64);

impl ToTla for usize {
    fn to_tla(&self) -> Value {
        // No target has more than 64 bits; what doesn't fit is an error when it is written.
        Value::Int(i128::try_from(*self).unwrap_or(i128::MAX))
    }
}

impl ToTla for isize {
    fn to_tla(&self) -> Value {
        Value::Int(i128::try_from(*self).unwrap_or(i128::MAX))
    }
}

impl ToTla for str {
    fn to_tla(&self) -> Value {
        Value::Str(self.to_owned())
    }
}

impl ToTla for String {
    fn to_tla(&self) -> Value {
        Value::Str(self.clone())
    }
}

impl<T: ToTla> ToTla for [T] {
    fn to_tla(&self) -> Value {
        Value::Seq(self.iter().map(ToTla::to_tla).collect())
    }
}

impl<T: ToTla, const N: usize> ToTla for [T; N] {
    fn to_tla(&self) -> Value {
        self.as_slice().to_tla()
    }
}

impl<T: ToTla> ToTla for Vec<T> {
    fn to_tla(&self) -> Value {
        self.as_slice().to_tla()
    }
}

impl<T: ToTla> ToTla for VecDeque<T> {
    fn to_tla(&self) -> Value {
        Value::Seq(self.iter().map(ToTla::to_tla).collect())
    }
}

impl<T: ToTla> ToTla for BTreeSet<T> {
    fn to_tla(&self) -> Value {
        Value::Set(self.iter().map(ToTla::to_tla).collect())
    }
}

impl<T: ToTla, S> ToTla for HashSet<T, S> {
    fn to_tla(&self) -> Value {
        Value::Set(self.iter().map(ToTla::to_tla).collect())
    }
}

impl<K: ToTla, V: ToTla> ToTla for BTreeMap<K, V> {
    fn to_tla(&self) -> Value {
        Value::Fun(self.iter().map(|(k, v)| (k.to_tla(), v.to_tla())).collect())
    }
}

impl<K: ToTla, V: ToTla, S> ToTla for HashMap<K, V, S> {
    fn to_tla(&self) -> Value {
        Value::Fun(self.iter().map(|(k, v)| (k.to_tla(), v.to_tla())).collect())
    }
}

impl<A: ToTla, B: ToTla> ToTla for (A, B) {
    fn to_tla(&self) -> Value {
        Value::Seq(vec![self.0.to_tla(), self.1.to_tla()])
    }
}

impl<A: ToTla, B: ToTla, C: ToTla> ToTla for (A, B, C) {
    fn to_tla(&self) -> Value {
        Value::Seq(vec![self.0.to_tla(), self.1.to_tla(), self.2.to_tla()])
    }
}

/// A run of a program, as it is written down.
#[derive(Debug)]
pub struct Run<W> {
    out: W,
    /// The variables of the first state, sorted: each state has these.
    names: Option<Vec<String>>,
    /// Whether a line may be there in part.
    torn: bool,
}

impl Run<File> {
    /// A run in a new file, or in place of what the file at `path` has. Its folder is made if there is none.
    pub fn create(path: impl AsRef<Path>) -> io::Result<Self> {
        if let Some(folder) = path.as_ref().parent() {
            std::fs::create_dir_all(folder)?;
        }
        File::create(path).map(Self::new)
    }
}

impl<W: Write> Run<W> {
    pub fn new(out: W) -> Self {
        Self { out, names: None, torn: false }
    }

    /// Writes a state: the specification's variables by name, the same ones each time. A variable that the program doesn't have
    /// is left out each time.
    ///
    /// The line is handed on whole and flushed, so what a program wrote before it crashed can be checked. A state that can't be
    /// written is an error of the kind [`io::ErrorKind::InvalidInput`], and nothing of it is written: a number of more than 32 bits, a
    /// name or an argument that is there twice, values in one set that TLA+ can't compare (see [`Value`]), more than 100 values
    /// inside each other, or other variables than in the first state.
    ///
    /// If the writer fails, a part of the line may be there. So every later state is an error too.
    pub fn state(&mut self, vars: &[(&str, Value)]) -> io::Result<()> {
        let wrong = |msg: String| io::Error::new(io::ErrorKind::InvalidInput, msg);
        let mut names: Vec<String> = vars.iter().map(|(name, _)| (*name).to_owned()).collect();
        names.sort_unstable();
        if names.is_empty() {
            return Err(wrong("a state without a variable".to_owned()));
        }
        if let Some(first) = self.names.as_ref().filter(|first| **first != names) {
            return Err(wrong(format!("a state of {}, where the first is of {}", names.join(", "), first.join(", "))));
        }
        if let Some([twice, _]) = names.windows(2).find(|two| two[0] == two[1]) {
            return Err(wrong(format!("the variable `{twice}` is there twice")));
        }
        let mut values = Vec::new();
        for (name, v) in vars {
            values.push((*name, v.plain(1).map_err(|e| wrong(format!("`{name}`: {e}")))?));
        }
        let mut line = "{".to_owned();
        list(&values, &mut line, |(name, v), out| {
            string(name, out);
            out.push(':');
            v.write(out);
        });
        line.push_str("}\n");
        if self.torn {
            return Err(io::Error::other("an earlier state couldn't be written, so the run ends there"));
        }
        self.torn = true;
        self.out.write_all(line.as_bytes())?;
        self.out.flush()?;
        self.torn = false;
        self.names = Some(names);
        Ok(())
    }

    /// What it writes to.
    pub fn get_ref(&self) -> &W {
        &self.out
    }

    pub fn into_inner(self) -> W {
        self.out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(v: impl ToTla) -> String {
        v.to_tla().plain(1).map_or_else(|e| format!("error: {e}"), |v| v.text())
    }

    #[test]
    fn values_as_json() {
        assert_eq!(text((true, -7, "a\"b\\c\n")), r#"[true,-7,"a\"b\\c\u000a"]"#);
        assert_eq!(text(HashSet::from([3, 1, 2])), r##"{"#set":[1,2,3]}"##);
        assert_eq!(text(Value::set([1.to_tla(), 1.to_tla()])), r##"{"#set":[1]}"##);
        assert_eq!(text(HashMap::from([(3u64, "b"), (1, "a")])), r##"{"#map":[[1,"a"],[3,"b"]]}"##);
        assert_eq!(text(Value::record([("a", 1.to_tla()), ("b", Value::model("m"))])), r##"{"a":1,"b":{"#model":"m"}}"##);
        assert_eq!(text(Value::record([("#set", 1.to_tla())])), r##"{"#map":[["#set",1]]}"##);
        assert_eq!(text([VecDeque::from([1usize]), VecDeque::new()]), "[[1],[]]");
        assert_eq!(text(i32::MIN), "-2147483648");
    }

    #[test]
    fn what_has_no_value_is_an_error() {
        let deep = |n: usize| (0..n).fold(Value::Seq(vec![]), |v, _| Value::Seq(vec![v]));
        assert!(!text(deep(DEEPEST - 1)).contains("error"));
        assert!(text(deep(DEEPEST)).contains("more than 100 values"));
        assert!(text(1i64 << 31).contains("the number 2147483648 has more than 32 bits"));
        assert!(text(Value::record([("a", true.to_tla()), ("a", true.to_tla())])).contains("two values for \"a\""));
        assert!(text(Value::Fun(vec![(1.to_tla(), 2.to_tla()), (1.to_tla(), 3.to_tla())])).contains("two values for 1"));
    }

    /// Equal values have one text, however they are made, so that one of them twice is found.
    #[test]
    fn equal_values_are_one() {
        let (one, two) = (|| 1.to_tla(), || 2.to_tla());
        let empty = [Value::Seq(vec![]), Value::Record(vec![]), Value::Fun(vec![])];
        let seq = [[1, 2].to_tla(), Value::Fun(vec![(two(), two()), (one(), one())])];
        let record = [Value::record([("a", one()), ("b", two())]), Value::record([("b", two()), ("a", one())])];
        let strings = [Value::record([("a", one())]), Value::Fun(vec![("a".to_tla(), one())])];
        for (same, is) in [(&empty[..], "[]"), (&seq, "[1,2]"), (&record, r#"{"a":1,"b":2}"#), (&strings, r#"{"a":1}"#)] {
            for v in same {
                assert_eq!(text(v), is);
                let args = Value::Fun(vec![(same[0].clone(), one()), (v.clone(), two())]);
                assert!(text(args).contains(&format!("two values for {is}")), "{v:?}");
            }
            assert_eq!(text(Value::set(same.to_vec())), format!("{{\"#set\":[{is}]}}"));
        }
    }

    #[test]
    fn what_cannot_be_compared_is_in_no_set() {
        let (one, a, m) = (|| 1.to_tla(), || "a".to_tla(), || Value::model("m"));
        for (x, y) in [(one(), a()), (one(), true.to_tla()), ([1].to_tla(), ["a"].to_tla()), (Value::set([one()]), Value::set([a()]))] {
            // What is between them doesn't hide it.
            assert!(text(Value::set([x.clone(), m(), y.clone()])).contains("can't compare"), "{x:?} {y:?}");
            assert!(text(Value::Fun(vec![(x.clone(), one()), (y.clone(), one())])).contains("can't compare"), "{x:?} {y:?}");
            assert!(!text(Value::Seq(vec![x, y])).contains("error"));
        }
        assert_eq!(text(Value::set([one(), m()])), r##"{"#set":[{"#model":"m"},1]}"##);
        let record = Value::record([("a", one()), ("b", one())]);
        assert!(text(Value::set([record, [1].to_tla()])).contains("can't compare"));
        // Of two sizes, or different before they come to it.
        assert_eq!(text(Value::set([[1].to_tla(), ("a", 1).to_tla()])), r##"{"#set":[[1],["a",1]]}"##);
        assert_eq!(text(Value::set([(1, "a").to_tla(), (2, 1).to_tla()])), r##"{"#set":[[1,"a"],[2,1]]}"##);
    }

    /// A writer with room for so many bytes.
    struct Small(usize, Vec<u8>);

    impl Write for Small {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let n = bytes.len().min(self.0 - self.1.len());
            self.1.extend(&bytes[..n]);
            Ok(n)
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn nothing_follows_a_line_that_is_there_in_part() {
        let mut run = Run::new(Small(12, Vec::new()));
        run.state(&[("x", 1.to_tla())]).expect("it has room");
        assert!(run.state(&[("x", 1000.to_tla())]).is_err());
        run.out.0 = 100;
        assert!(run.state(&[("x", 2.to_tla())]).is_err());
        assert_eq!(String::from_utf8_lossy(&run.into_inner().1), "{\"x\":1}\n{\"x\"");
    }

    #[test]
    fn a_state_that_cannot_be_written_leaves_no_trace() {
        let mut run = Run::new(Vec::new());
        assert!(run.state(&[]).is_err());
        run.state(&[("x", 1.to_tla()), ("y", 2.to_tla())]).expect("a state");
        for bad in [
            &[("x", 1.to_tla())][..],
            &[("x", 1.to_tla()), ("z", 2.to_tla())],
            &[("x", 1.to_tla()), ("y", u64::MAX.to_tla())],
            &[("x", 1.to_tla()), ("x", 1.to_tla())],
        ] {
            let e = run.state(bad).expect_err("not a state like the first");
            assert_eq!(e.kind(), io::ErrorKind::InvalidInput, "{e}");
        }
        run.state(&[("y", 2.to_tla()), ("x", 1.to_tla())]).expect("in another order");
        assert_eq!(String::from_utf8_lossy(&run.into_inner()), "{\"x\":1,\"y\":2}\n{\"y\":2,\"x\":1}\n");
    }
}
