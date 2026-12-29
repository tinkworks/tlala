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

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Write as _;
use std::fs::File;
use std::io::{self, Write};
use std::path::Path;

/// A value of TLA+.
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

    /// Adds it to `out` as JSON, or says what can't be written.
    fn write(&self, out: &mut String) -> Result<(), String> {
        match self {
            Self::Bool(b) => _ = write!(out, "{b}"),
            Self::Int(n) if i32::try_from(*n).is_ok() => _ = write!(out, "{n}"),
            Self::Int(n) => return Err(format!("the number {n} has more than 32 bits")),
            Self::Str(s) => string(s, out),
            Self::Seq(all) => list(all, out)?,
            Self::Set(all) => {
                // In one order whatever a `HashSet` has, so that two runs can be compared as text.
                let mut each = all.iter().map(Self::text).collect::<Result<Vec<_>, _>>()?;
                each.sort_unstable();
                each.dedup();
                _ = write!(out, "{{\"#set\":[{}]}}", each.join(","));
            }
            Self::Record(all) if all.iter().any(|(name, _)| name.starts_with('#')) => {
                // As an object it would be read as one of the forms with `#`.
                pairs(all.iter().map(|(name, v)| Ok((Self::Str(name.clone()).text()?, v))), out)?;
            }
            Self::Record(all) => object(all.iter().map(|(name, v)| (name.as_str(), v)), out)?,
            Self::Fun(all) => pairs(all.iter().map(|(x, v)| Ok((x.text()?, v))), out)?,
            Self::Model(name) => {
                out.push_str("{\"#model\":");
                string(name, out);
                out.push('}');
            }
        }
        Ok(())
    }

    fn text(&self) -> Result<String, String> {
        let mut out = String::new();
        self.write(&mut out)?;
        Ok(out)
    }
}

fn list(all: &[Value], out: &mut String) -> Result<(), String> {
    out.push('[');
    for (i, v) in all.iter().enumerate() {
        out.push_str(if i > 0 { "," } else { "" });
        v.write(out)?;
    }
    out.push(']');
    Ok(())
}

fn object<'v>(all: impl Iterator<Item = (&'v str, &'v Value)>, out: &mut String) -> Result<(), String> {
    let mut had = HashSet::new();
    out.push('{');
    for (i, (name, v)) in all.enumerate() {
        if !had.insert(name) {
            return Err(format!("`{name}` is there twice"));
        }
        out.push_str(if i > 0 { "," } else { "" });
        string(name, out);
        out.push(':');
        v.write(out)?;
    }
    out.push('}');
    Ok(())
}

/// A function, by the text of each argument.
fn pairs<'v>(all: impl Iterator<Item = Result<(String, &'v Value), String>>, out: &mut String) -> Result<(), String> {
    let mut sorted = BTreeMap::new();
    for pair in all {
        let (x, v) = pair?;
        if let Some(twice) = sorted.insert(x, v.text()?) {
            return Err(format!("a function has two values for one argument, one of them {twice}"));
        }
    }
    let each: Vec<String> = sorted.into_iter().map(|(x, v)| format!("[{x},{v}]")).collect();
    _ = write!(out, "{{\"#map\":[{}]}}", each.join(","));
    Ok(())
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
}

impl Run<File> {
    /// A run in a new file, or in place of what the file at `path` has.
    pub fn create(path: impl AsRef<Path>) -> io::Result<Self> {
        File::create(path).map(Self::new)
    }
}

impl<W: Write> Run<W> {
    pub fn new(out: W) -> Self {
        Self { out, names: None }
    }

    /// Writes a state: the specification's variables by name, the same ones each time. A variable that the program doesn't have
    /// is left out each time.
    ///
    /// The line is handed on whole and flushed, so what a program wrote before it crashed can be checked. A state that can't be
    /// written is an error of the kind [`io::ErrorKind::InvalidInput`], and nothing of it is written.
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
        let mut line = String::new();
        object(vars.iter().map(|(name, v)| (*name, v)), &mut line).map_err(wrong)?;
        line.push('\n');
        self.out.write_all(line.as_bytes())?;
        self.out.flush()?;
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
        v.to_tla().text().unwrap_or_else(|e| format!("error: {e}"))
    }

    #[test]
    fn values_as_json() {
        assert_eq!(text((true, -7, "a\"b\\c\n")), r#"[true,-7,"a\"b\\c\u000a"]"#);
        assert_eq!(text(HashSet::from([3, 1, 2])), r##"{"#set":[1,2,3]}"##);
        assert_eq!(text(Value::set([1.to_tla(), 1.to_tla()])), r##"{"#set":[1]}"##);
        assert_eq!(text(HashMap::from([(2u64, "b"), (1, "a")])), r##"{"#map":[[1,"a"],[2,"b"]]}"##);
        assert_eq!(text(Value::record([("a", 1.to_tla()), ("b", Value::model("m"))])), r##"{"a":1,"b":{"#model":"m"}}"##);
        assert_eq!(text(Value::record([("#set", 1.to_tla())])), r##"{"#map":[["#set",1]]}"##);
        assert_eq!(text([VecDeque::from([1usize]), VecDeque::new()]), "[[1],[]]");
        assert_eq!(text(i32::MIN), "-2147483648");
    }

    #[test]
    fn what_has_no_value_is_an_error() {
        assert!(text(1i64 << 31).contains("the number 2147483648 has more than 32 bits"));
        assert!(text(Value::record([("a", true.to_tla()), ("a", true.to_tla())])).contains("`a` is there twice"));
        assert!(text(Value::Fun(vec![(1.to_tla(), 2.to_tla()), (1.to_tla(), 3.to_tla())])).contains("two values for one argument"));
    }

    #[test]
    fn a_state_that_cannot_be_written_leaves_no_trace() {
        let mut run = Run::new(Vec::new());
        assert!(run.state(&[]).is_err());
        run.state(&[("x", 1.to_tla()), ("y", 2.to_tla())]).expect("a state");
        for bad in [&[("x", 1.to_tla())][..], &[("x", 1.to_tla()), ("z", 2.to_tla())], &[("x", 1.to_tla()), ("y", u64::MAX.to_tla())]] {
            let e = run.state(bad).expect_err("not a state like the first");
            assert_eq!(e.kind(), io::ErrorKind::InvalidInput, "{e}");
        }
        run.state(&[("y", 2.to_tla()), ("x", 1.to_tla())]).expect("in another order");
        assert_eq!(String::from_utf8_lossy(&run.into_inner()), "{\"x\":1,\"y\":2}\n{\"y\":2,\"x\":1}\n");
    }
}
