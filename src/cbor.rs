//! Values as CBOR (RFC 8949), byte for byte as the `CBOR` module of the `CommunityModules` has them: a set is tag 258, a model value
//! tag 39, and a function that is neither a sequence nor a record tag 33000 around its pairs. Elements of sets and arguments of
//! functions are in the order of their bytes.

use crate::value::{Data, Out, Val, Values, fault};

const MODEL: u64 = 39;
const SET: u64 = 258;
const FUNCTION: u64 = 33_000;
/// The most arrays, maps and tags inside each other in what is read.
const DEEPEST: usize = 1000;

const UNSIGNED: u8 = 0;
const NEGATIVE: u8 = 1;
const BYTES: u8 = 2;
const TEXT: u8 = 3;
const ARRAY: u8 = 4;
const MAP: u8 = 5;
const TAG: u8 = 6;

/// The bytes of a value.
pub(crate) fn encode(vals: &Values, v: Val) -> Out<Vec<u8>> {
    let mut out = Vec::new();
    put(vals, v, &mut out)?;
    Ok(out)
}

fn put(vals: &Values, v: Val, out: &mut Vec<u8>) -> Out<()> {
    if let Some(n) = vals.as_int(v) {
        // `!n` is `-1 - n`.
        let (major, n) = if n < 0 { (NEGATIVE, !n) } else { (UNSIGNED, n) };
        head(out, major, n.unsigned_abs().into());
        return Ok(());
    }
    match vals.data(v) {
        Some(Data::Bool(b)) => out.push(if *b { 0xf5 } else { 0xf4 }),
        Some(Data::Str(s)) => text(out, s),
        Some(Data::Model(s)) => {
            head(out, TAG, MODEL);
            text(out, s);
        }
        Some(Data::Seq(all)) => {
            head(out, ARRAY, all.len() as u64);
            all.iter().try_for_each(|&v| put(vals, v, out))?;
        }
        Some(Data::Fun(dom, to)) => {
            let dom = vals.elems(*dom)?;
            let record = dom.iter().all(|&x| vals.as_str(x).is_some());
            let mut pairs = dom.iter().zip(to).map(|(&x, &to)| Ok((encode(vals, x)?, to))).collect::<Out<Vec<_>>>()?;
            pairs.sort_by(|a, b| a.0.cmp(&b.0));
            if record {
                head(out, MAP, pairs.len() as u64);
            } else {
                head(out, TAG, FUNCTION);
                head(out, ARRAY, pairs.len() as u64);
            }
            for (x, to) in pairs {
                if !record {
                    head(out, ARRAY, 2);
                }
                out.extend(x);
                put(vals, to, out)?;
            }
        }
        _ => {
            let mut all = vals.elems(v)?.iter().map(|&v| encode(vals, v)).collect::<Out<Vec<_>>>()?;
            all.sort();
            head(out, TAG, SET);
            head(out, ARRAY, all.len() as u64);
            out.extend(all.concat());
        }
    }
    Ok(())
}

fn text(out: &mut Vec<u8>, s: &str) {
    head(out, TEXT, s.len() as u64);
    out.extend(s.as_bytes());
}

/// The first byte and its number, in as few bytes as it takes.
fn head(out: &mut Vec<u8>, major: u8, n: u64) {
    let bytes = n.to_be_bytes();
    let (short, len) = match n {
        0..24 => (bytes[7], 0),
        24..0x100 => (24, 1),
        0x100..0x1_0000 => (25, 2),
        0x1_0000..0x1_0000_0000 => (26, 4),
        _ => (27, 8),
    };
    out.push(major << 5 | short);
    out.extend(&bytes[8 - len..]);
}

/// The value that `bytes` are, or what is wrong with them and at which byte.
pub(crate) fn decode(vals: &Values, bytes: &[u8]) -> Out<Val> {
    let mut r = Reader { vals, bytes, at: 0, owed: 0 };
    let v = r.item(0)?;
    if r.at < bytes.len() { wrong(r.at, "there are bytes after the first CBOR data item") } else { Ok(v) }
}

struct Reader<'b> {
    vals: &'b Values,
    bytes: &'b [u8],
    at: usize,
    /// How many items the arrays and maps around still need: each takes a byte or more, so that a length that can't be true
    /// is refused before there is room made for it.
    owed: usize,
}

fn wrong<T>(at: usize, what: impl std::fmt::Display) -> Out<T> {
    fault(format!("CBOR: {what} at byte {at}"))
}

const ENDS: &str = "the input ends inside a CBOR data item";

impl Reader<'_> {
    fn take(&mut self, n: usize, start: usize) -> Out<&[u8]> {
        match self.bytes[self.at..].get(..n) {
            Some(bytes) => {
                self.at += n;
                Ok(bytes)
            }
            None => wrong(start, ENDS),
        }
    }

    /// What kind of item comes next and its number, from the byte `start`.
    fn head(&mut self, start: usize) -> Out<(u8, u64)> {
        let first = self.take(1, start)?[0];
        let (major, short) = (first >> 5, first & 0x1f);
        let len = match short {
            // Those of `true`, `null` and numbers with a fraction say what they are themselves.
            _ if major > TAG => return Ok((major, short.into())),
            0..24 => return Ok((major, short.into())),
            24..28 => 1 << (short - 24),
            31 if (BYTES..=MAP).contains(&major) => return wrong(start, "indefinite-length items are not supported"),
            _ => return wrong(start, format!("the initial byte 0x{first:02x} is not well-formed")),
        };
        Ok((major, self.take(len, start)?.iter().fold(0, |n, &b| n << 8 | u64::from(b))))
    }

    /// `n` things that take `each` bytes or more, if there are that many.
    fn count(&self, start: usize, n: u64, each: usize) -> Out<usize> {
        let left = (self.bytes.len() - self.at).saturating_sub(self.owed) / each;
        match usize::try_from(n) {
            Ok(n) if n <= left => Ok(n),
            _ => wrong(start, ENDS),
        }
    }

    fn member(&mut self, depth: usize) -> Out<Val> {
        self.owed -= 1;
        self.item(depth + 1)
    }

    fn members(&mut self, n: usize, depth: usize) -> Out<Vec<Val>> {
        self.owed += n;
        (0..n).map(|_| self.member(depth)).collect()
    }

    /// The length of the array that a tag at `start` must have after it.
    fn array(&mut self, start: usize, complaint: &str) -> Out<usize> {
        let at = self.at;
        match self.head(at)? {
            (ARRAY, n) => self.count(at, n, 1),
            _ => wrong(start, complaint),
        }
    }

    fn text(&mut self, start: usize, n: u64) -> Out<String> {
        let n = self.count(start, n, 1)?;
        match std::str::from_utf8(self.take(n, start)?) {
            Ok(s) => Ok(s.to_owned()),
            Err(_) => wrong(start, "a text string is not valid UTF-8"),
        }
    }

    fn item(&mut self, depth: usize) -> Out<Val> {
        let vals = self.vals;
        let start = self.at;
        if depth > DEEPEST {
            return wrong(start, format!("more than {DEEPEST} items inside each other"));
        }
        let (major, n) = self.head(start)?;
        Ok(match major {
            UNSIGNED | NEGATIVE => {
                let Ok(n) = i32::try_from(n) else {
                    let n = if major == NEGATIVE { -1 - i128::from(n) } else { n.into() };
                    return wrong(start, format!("the integer {n} is outside TLC's range -2147483648..2147483647"));
                };
                vals.int(if major == NEGATIVE { !n } else { n })
            }
            BYTES => return wrong(start, "a byte string has no TLA+ counterpart"),
            TEXT => vals.str(&self.text(start, n)?),
            ARRAY => {
                let n = self.count(start, n, 1)?;
                vals.seq(&self.members(n, depth)?)
            }
            MAP => {
                let n = self.count(start, n, 2)?;
                self.owed += 2 * n;
                let pairs = (0..n).map(|_| Ok((self.member(depth)?, self.member(depth)?))).collect::<Out<Vec<_>>>()?;
                self.function(start, &pairs)?
            }
            TAG => self.tagged(start, n, depth)?,
            _ => match n {
                20 => Val::bool(false),
                21 => Val::bool(true),
                22 => return wrong(start, "null has no TLA+ counterpart"),
                23 => return wrong(start, "undefined has no TLA+ counterpart"),
                25..28 => return wrong(start, "TLC cannot represent a floating-point number"),
                28.. => return wrong(start, format!("the initial byte 0x{:02x} is not well-formed", self.bytes[start])),
                _ => return wrong(start, "a CBOR simple value has no TLA+ counterpart"),
            },
        })
    }

    fn tagged(&mut self, start: usize, tag: u64, depth: usize) -> Out<Val> {
        match tag {
            MODEL => {
                let at = self.at;
                let (TEXT, n) = self.head(at)? else { return wrong(start, "tag 39 must enclose a text string") };
                let name = self.text(at, n)?;
                match self.vals.known_model(&name) {
                    Some(v) => Ok(v),
                    None => wrong(start, format!("the model value {name}, which the config doesn't have,")),
                }
            }
            SET => {
                let n = self.array(start, "tag 258 must enclose an array")?;
                let mut all = self.members(n, depth)?;
                self.once(start, &all, "element")?;
                self.vals.set(&mut all)
            }
            FUNCTION => {
                let complaint = "tag 33000 must enclose an array of [key, value] arrays";
                let n = self.array(start, complaint)?;
                self.owed += n;
                let mut pairs = Vec::new();
                for _ in 0..n {
                    self.owed -= 1;
                    if self.array(start, complaint)? != 2 {
                        return wrong(start, complaint);
                    }
                    self.owed += 2;
                    pairs.push((self.member(depth)?, self.member(depth)?));
                }
                self.function(start, &pairs)
            }
            _ => wrong(start, format!("tag {tag} has no TLA+ counterpart")),
        }
    }

    fn function(&self, start: usize, pairs: &[(Val, Val)]) -> Out<Val> {
        self.once(start, &pairs.iter().map(|p| p.0).collect::<Vec<_>>(), "key")?;
        self.vals.fun_of(pairs)
    }

    /// Fails where one of `all` is there twice.
    fn once(&self, start: usize, all: &[Val], what: &str) -> Out<()> {
        let mut had = std::collections::HashSet::new();
        match all.iter().find(|&&v| !had.insert(v)) {
            Some(&v) => wrong(start, format!("the {what} {} occurs twice", self.vals.show(v))),
            None => Ok(()),
        }
    }
}

/// The value of the bytes in a sequence of integers.
pub(crate) fn of_seq(vals: &Values, v: Val) -> Out<Val> {
    let bytes = vals.as_seq(v).and_then(|all| all.iter().map(|&b| u8::try_from(vals.as_int(b)?).ok()).collect::<Option<Vec<u8>>>());
    match bytes {
        Some(bytes) => decode(vals, &bytes),
        None => fault(format!("FromCBOR of {}, which isn't a sequence of integers in 0..255", vals.show(v))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::EMPTY_SET;

    #[test]
    fn a_value_comes_back_from_its_bytes() {
        let vals = Values::new();
        let ints = [0, 23, 24, 255, 256, 65_535, 65_536, i32::MAX, -1, -24, -25, -256, -257, i32::MIN].map(|n| vals.int(n));
        let mut set = ints.to_vec();
        let set = vals.set(&mut set).expect("integers are in order");
        let pair = vals.seq(&[vals.str("é"), vals.model("m")]);
        let record = vals.fun_of(&[(vals.str("bb"), set), (vals.str("a"), pair)]).expect("a record");
        let function = vals.fun_of(&[(vals.int(5), record), (vals.int(-5), EMPTY_SET)]).expect("a function");
        for v in [set, pair, record, function, vals.seq(&ints), EMPTY_SET, vals.seq(&[])] {
            let bytes = encode(&vals, v).expect("it has bytes");
            assert_eq!(decode(&vals, &bytes).expect("they are a value"), v, "{}", vals.show(v));
            // None of its beginnings is a value, nor is it with more after it.
            for cut in 0..bytes.len() {
                assert!(decode(&vals, &bytes[..cut]).is_err(), "{} cut at {cut}", vals.show(v));
            }
            assert!(decode(&vals, &[&bytes[..], &[0]].concat()).is_err());
        }
    }

    #[test]
    fn bytes_that_are_no_value_are_an_error_and_take_no_room() {
        let vals = Values::new();
        // Any three bytes, after the start of each long length.
        for first in [0x9b, 0xbb, 0x7b, 0xdb, 0x9a, 0xd9] {
            assert!(decode(&vals, &[first, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]).is_err());
        }
        for n in 0..=0xff_ffff_u32 {
            if n % 7 == 0 {
                let _ = decode(&vals, &n.to_be_bytes()[1..]);
            }
        }
        let deep = vec![0x81; 1_000_000];
        let e = decode(&vals, &deep).expect_err("it is too deep");
        assert!(e.msg.contains("inside each other"), "{}", e.msg);
    }
}
