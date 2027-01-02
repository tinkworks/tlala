//! Values, each kept once: a [`Val`] is a number, and two are the same value when the numbers are.
//!
//! A small integer is in the number itself; anything else is an item of the [`Values`] that made it. Sets
//! are sorted, a function with the domain `1..n` is a sequence, and what a set, a function or a sequence
//! holds is written out. A set that isn't (`Nat`, `[S -> T]`, `SUBSET S`) is a [`Sym`], and only
//! [`Values::full`] writes it out.

#![expect(clippy::many_single_char_names, reason = "short names for the sets, functions and elements of short rules")]

use crate::table::{Index, Items, hash};
use std::cell::Cell;
use std::cmp::Ordering;
use std::collections::HashSet;
use std::fmt::Write as _;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use std::sync::{Mutex, OnceLock};

/// What went wrong while a spec was evaluated, and where: the module's number and the byte in its text.
#[derive(Debug, Clone)]
pub(crate) struct Fault {
    pub(crate) msg: String,
    pub(crate) at: Option<(u32, u32)>,
    /// The config's line, where that is what is wrong and not a place in a module.
    pub(crate) line: Option<usize>,
    /// The set that failed only because it can't be written out, for what can still ask it.
    pub(crate) held: Option<Box<crate::eval::Held>>,
    /// Whether no node was told yet that it failed: `held` is then its own set, if it makes one.
    pub(crate) fresh: bool,
    pub(crate) in_tlc: InTlc,
}

/// Whether TLC fails too, where it works out before the first state a definition that fails so here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InTlc {
    Fails,
    /// It does if the function or set that failed is a part of the value: TLC writes that out. What only asks something of
    /// one may never come to what fails.
    FailsWhole,
    /// Not known: what fails may be a limit of tlala's.
    Unsure,
}

impl Fault {
    #[expect(clippy::unnecessary_box_returns, reason = "a fault is kept in a box, so that a result is small")]
    pub(crate) fn new(msg: impl Into<String>) -> Box<Self> {
        Box::new(Self { msg: msg.into(), at: None, line: None, held: None, fresh: true, in_tlc: InTlc::Unsure })
    }

    /// One that is the spec's: TLC fails there as well.
    #[expect(clippy::unnecessary_box_returns, reason = "a fault is kept in a box, so that a result is small")]
    pub(crate) fn of_spec(msg: impl Into<String>) -> Box<Self> {
        let mut e = Self::new(msg);
        e.in_tlc = InTlc::Fails;
        e
    }

    /// Of several faults the least is reported, by where it is and what it says: threads come to them in any order.
    pub(crate) fn rank(&self) -> (Option<(u32, u32)>, &str) {
        (self.at, &self.msg)
    }
}

pub(crate) type Out<T> = Result<T, Box<Fault>>;

#[cold]
pub(crate) fn fault<T>(msg: impl Into<String>) -> Out<T> {
    Err(Fault::new(msg))
}

/// What is wrong in the config, at its line `line`.
#[cold]
pub(crate) fn fault_in_config<T>(line: usize, msg: impl Into<String>) -> Out<T> {
    let mut e = Fault::new(msg);
    e.line = Some(line);
    Err(e)
}

/// [`fault`] for what fails in TLC as well: see [`Fault::of_spec`].
#[cold]
pub(crate) fn spec_fault<T>(msg: impl Into<String>) -> Out<T> {
    Err(Fault::of_spec(msg))
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Val(pub(crate) u32);

/// No value: a variable or a local that has none yet.
pub(crate) const UNSET: Val = Val(u32::MAX - 1);
pub(crate) const FALSE: Val = Val(0);
pub(crate) const TRUE: Val = Val(2);
/// `<<>>`, which is also the function with no domain.
pub(crate) const EMPTY_SEQ: Val = Val(4);
pub(crate) const EMPTY_SET: Val = Val(6);

impl Val {
    pub(crate) fn bool(b: bool) -> Self {
        if b { TRUE } else { FALSE }
    }

    /// The integer in the number itself.
    fn small(self) -> Option<i32> {
        (self.0 & 1 == 1).then_some(self.0.cast_signed() >> 1)
    }

    /// Whether it is an integer kept in the number itself.
    pub(crate) fn is_small(self) -> bool {
        self.0 & 1 == 1
    }

    fn item(self) -> u32 {
        self.0 >> 1
    }
}

#[derive(PartialEq, Eq, Debug)]
pub(crate) enum Data {
    Bool(bool),
    /// An integer that takes all 32 bits.
    Big(i32),
    Str(Box<str>),
    Model(Box<str>),
    /// Sorted by [`Values::cmp`].
    Set(Box<[Val]>),
    Seq(Box<[Val]>),
    /// Its domain, which isn't `1..n`, and a value for each element in order.
    Fun(Val, Box<[Val]>),
    Sym(Box<(Sym, OnceLock<Val>)>),
}

/// A set that isn't written out.
#[derive(PartialEq, Eq, Clone, Debug, Hash)]
pub(crate) enum Sym {
    Range(i32, i32),
    Nat,
    Int,
    Strings,
    Subsets(Val),
    /// `[S -> T]`.
    Functions(Val, Val),
    /// `[a : S, b : T]`: the set of the fields' names, and a set for each in order.
    Records(Val, Box<[Val]>),
    Product(Box<[Val]>),
    Seqs(Val),
    Cup(Val, Val),
    Cap(Val, Val),
    Minus(Val, Val),
}

/// A value to look for, before it has a number.
enum Key<'a> {
    Big(i32),
    Str(&'a str),
    Model(&'a str),
    Set(&'a [Val]),
    Seq(&'a [Val]),
    Fun(Val, &'a [Val]),
    Sym(&'a Sym),
}

impl Key<'_> {
    fn hash(&self) -> u64 {
        let many = |seed: u32, vals: &[Val]| hash(seed, vals.iter().map(|v| v.0));
        let text = |seed: u32, s: &str| hash(seed, s.bytes().map(u32::from));
        match self {
            Key::Big(n) => hash(1, [n.cast_unsigned()]),
            Key::Str(s) => text(2, s),
            Key::Model(s) => text(3, s),
            Key::Set(v) => many(4, v),
            Key::Seq(v) => many(5, v),
            Key::Fun(d, v) => many(d.0.rotate_left(8) ^ 0x6, v),
            Key::Sym(s) => match s {
                Sym::Range(a, b) => hash(7, [a.cast_unsigned(), b.cast_unsigned()]),
                Sym::Nat => hash(8, []),
                Sym::Int => hash(9, []),
                Sym::Strings => hash(10, []),
                Sym::Subsets(a) => hash(11, [a.0]),
                Sym::Functions(a, b) => hash(12, [a.0, b.0]),
                Sym::Records(d, v) => many(d.0.rotate_left(8) ^ 0xd, v),
                Sym::Product(v) => many(14, v),
                Sym::Seqs(a) => hash(15, [a.0]),
                Sym::Cup(a, b) => hash(16, [a.0, b.0]),
                Sym::Cap(a, b) => hash(17, [a.0, b.0]),
                Sym::Minus(a, b) => hash(18, [a.0, b.0]),
            },
        }
    }

    /// What finds this value.
    fn of(data: &Data) -> Option<Key<'_>> {
        Some(match data {
            // These have their numbers from the start.
            Data::Bool(_) => return None,
            Data::Big(n) => Key::Big(*n),
            Data::Str(s) => Key::Str(s),
            Data::Model(s) => Key::Model(s),
            Data::Set(v) => Key::Set(v),
            Data::Seq(v) => Key::Seq(v),
            Data::Fun(d, v) => Key::Fun(*d, v),
            Data::Sym(s) => Key::Sym(&s.0),
        })
    }

    fn is(&self, data: &Data) -> bool {
        match (self, data) {
            (Key::Big(a), Data::Big(b)) => a == b,
            (Key::Str(a), Data::Str(b)) | (Key::Model(a), Data::Model(b)) => **a == **b,
            (Key::Set(a), Data::Set(b)) | (Key::Seq(a), Data::Seq(b)) => **a == **b,
            (Key::Fun(d, a), Data::Fun(e, b)) => d == e && **a == **b,
            (Key::Sym(a), Data::Sym(b)) => **a == b.0,
            _ => false,
        }
    }

    fn data(self) -> Data {
        match self {
            Key::Big(n) => Data::Big(n),
            Key::Str(s) => Data::Str(s.into()),
            Key::Model(s) => Data::Model(s.into()),
            Key::Set(v) => Data::Set(v.into()),
            Key::Seq(v) => Data::Seq(v.into()),
            Key::Fun(d, v) => Data::Fun(d, v.into()),
            Key::Sym(s) => Data::Sym(Box::new((s.clone(), OnceLock::new()))),
        }
    }
}

/// A number below `n`, which isn't 0, and the next state of `random`.
pub(crate) fn draw(random: &mut u64, n: usize) -> usize {
    #[expect(clippy::cast_possible_truncation, reason = "the two halves of the number")]
    let halves = [(*random >> 32) as u32, *random as u32];
    *random = hash(1, halves);
    usize::try_from(*random >> 1).unwrap_or(0) % n
}

/// The largest set whose subsets are listed.
pub(crate) const SUBSETS_OF: usize = 24;
/// The largest set that an element is looked for in one after the other.
const SCANNED: usize = 2048;
/// The largest set that is written out: past it, a spec is asking for more than memory holds.
const LARGEST: usize = 1 << 26;

/// Every value made so far. Threads share it: a value stays where it is once it has a number.
pub(crate) struct Values {
    items: Items<Data>,
    index: Index,
    /// Tells these values from others in [`LATELY`].
    id: u32,
}

/// How many values a thread finds without the index, a power of two.
const NEAR: usize = 1 << 12;

thread_local! {
    /// The numbers of the values this thread made lately, by hash, each with the [`Values`] it is from:
    /// threads that make the same few values over and over would wait for each other at the index.
    static LATELY: [Cell<(u32, u32)>; NEAR] = const { [const { Cell::new((0, 0)) }; NEAR] };
    /// The shapes of values that this thread asked for lately, by number, each with the [`Values`] it is from.
    static SHAPES: [Cell<(u32, Val, Shape)>; NEAR] = const { [const { Cell::new((0, UNSET, Shape::ANY)) }; NEAR] };
}

/// The first two parts in which two functions of one size differ, each given by its arguments and its values: the first
/// argument, its value, the second argument and so on, as TLC compares them.
fn first_apart((d, x): (&[Val], &[Val]), (e, y): (&[Val], &[Val])) -> Option<(Val, Val)> {
    let one = d.iter().zip(x).flat_map(|(&arg, &v)| [arg, v]);
    one.zip(e.iter().zip(y).flat_map(|(&arg, &v)| [arg, v])).find(|(p, q)| p != q)
}

/// What a value is made of, if all its parts at one depth are of one kind: a sequence of sets of integers. Two
/// values whose shapes fit can always be compared, and so can their parts. From the lowest bits up, three for
/// each depth.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Shape(u32);

impl Shape {
    /// A model value, which can be compared with all, or what an empty set has in it.
    const ANY: Self = Self(0);
    const INT: Self = Self(1);
    const BOOL: Self = Self(2);
    const STR: Self = Self(3);
    const SET: u32 = 4;
    const SEQ: u32 = 5;
    /// Stands for the shape of a value that has none.
    const NONE: Self = Self(u32::MAX);
    /// The most parts that are looked at for one shape.
    const PARTS: usize = 256;

    /// A set or a sequence of values of this shape, unless it is too deep.
    fn of(self, what: u32) -> Option<Self> {
        (self.0 >> 26 == 0).then_some(Self(self.0 << 3 | what))
    }

    /// The shape of values that are of either, if they fit.
    fn or(self, other: Self) -> Option<Self> {
        if self == other || other == Self::ANY {
            return Some(self);
        }
        if self == Self::ANY {
            return Some(other);
        }
        let what = self.0 & 7;
        if what != other.0 & 7 || what < Self::SET {
            return None;
        }
        Self(self.0 >> 3).or(Self(other.0 >> 3))?.of(what)
    }
}

impl Values {
    pub(crate) fn new() -> Self {
        static IDS: AtomicU32 = AtomicU32::new(1);
        let values = Self { items: Items::new(), index: Index::new(), id: IDS.fetch_add(1, Relaxed) };
        for data in [Data::Bool(false), Data::Bool(true), Data::Seq([].into()), Data::Set([].into())] {
            values.add(data);
        }
        values
    }

    fn add(&self, data: Data) -> u32 {
        self.items.push(data).unwrap_or_else(|| self.out_of_numbers())
    }

    /// Ends the process with an error: nothing can be said of the spec without the value, and it may be wanted anywhere.
    #[cold]
    fn out_of_numbers(&self) -> ! {
        static ONCE: Mutex<()> = Mutex::new(());
        // Of the threads that come here one says so, and the others wait for the end.
        let _said = ONCE.lock();
        println!("Error: there are too many values: tlala has {} numbers for them", crate::check::grouped(self.items.most.into()));
        std::process::exit(crate::EVALUATION.into())
    }

    /// How many values there are that have a number.
    pub(crate) fn len(&self) -> u32 {
        self.items.len()
    }

    /// The value with this number.
    pub(crate) fn numbered(&self, n: u32) -> &Data {
        self.items.get(n)
    }

    /// Adds a value that a check had, in the order of their numbers, so that it gets the number that it had. Nothing else may be
    /// adding any.
    pub(crate) fn restore(&self, data: Data) {
        let hash = Key::of(&data).map(|key| key.hash());
        let n = self.add(data);
        if let Some(Err(gap)) = hash.map(|hash| self.index.find_or_add(hash, |_| false)) {
            gap.fill(n);
        }
    }

    fn keep(&self, key: Key) -> Val {
        let hash = key.hash();
        LATELY.with(|lately| {
            #[expect(clippy::cast_possible_truncation, reason = "any bits of a hash do")]
            let near = &lately[hash as usize % NEAR];
            let (id, n) = near.get();
            if id == self.id && key.is(self.items.get(n)) {
                return Val(n << 1);
            }
            let n = match self.index.find_or_add(hash, |n| key.is(self.items.get(n))) {
                Ok(n) => n,
                Err(gap) => gap.fill(self.add(key.data())),
            };
            near.set((self.id, n));
            Val(n << 1)
        })
    }

    /// What a value holds, unless it is a small integer.
    pub(crate) fn data(&self, v: Val) -> Option<&Data> {
        (v.0 & 1 == 0 && v != UNSET).then(|| self.items.get(v.item()))
    }

    // Making values.

    pub(crate) fn int(&self, n: i32) -> Val {
        if (n << 1) >> 1 == n { Val((n << 1).cast_unsigned() | 1) } else { self.keep(Key::Big(n)) }
    }

    pub(crate) fn str(&self, s: &str) -> Val {
        self.keep(Key::Str(s))
    }

    pub(crate) fn model(&self, s: &str) -> Val {
        self.keep(Key::Model(s))
    }

    /// The model value of this name, if there is one.
    pub(crate) fn known_model(&self, s: &str) -> Option<Val> {
        let key = Key::Model(s);
        self.index.find_or_add(key.hash(), |n| key.is(self.items.get(n))).ok().map(|n| Val(n << 1))
    }

    pub(crate) fn seq(&self, vals: &[Val]) -> Val {
        if vals.is_empty() { EMPTY_SEQ } else { self.keep(Key::Seq(vals)) }
    }

    /// The set of `vals`, which it sorts.
    pub(crate) fn set(&self, vals: &mut Vec<Val>) -> Out<Val> {
        self.sort(vals)?;
        Ok(self.sorted_set(vals))
    }

    /// The set of the elements of `long`, which is sorted, and `short`, by looking for each one's place.
    pub(crate) fn with(&self, long: &[Val], short: &[Val]) -> Out<Val> {
        let mut all = long.to_vec();
        for &v in short {
            if all.contains(&v) {
                continue;
            }
            if let Err(at) = self.place(&all, v)? {
                all.insert(at, v);
            }
        }
        Ok(self.sorted_set(&all))
    }

    /// Where `v` is in the sorted `set`, or where it would go. It asks TLC's questions in TLC's order, as whether two
    /// values can be compared may depend on which one is asked: a record fails with a longer sequence, but not the
    /// other way round.
    fn place(&self, set: &[Val], v: Val) -> Out<Result<usize, usize>> {
        let (mut low, mut high) = (0, set.len());
        while low < high {
            let middle = usize::midpoint(low, high);
            match self.cmp(v, set[middle])? {
                Ordering::Equal => return Ok(Ok(middle)),
                Ordering::Less => high = middle,
                Ordering::Greater => low = middle + 1,
            }
        }
        Ok(Err(low))
    }

    pub(crate) fn sorted_set(&self, vals: &[Val]) -> Val {
        if vals.is_empty() { EMPTY_SET } else { self.keep(Key::Set(vals)) }
    }

    fn sort(&self, vals: &mut Vec<Val>) -> Out<()> {
        if vals.iter().all(|v| v.small().is_some()) {
            vals.sort_unstable_by_key(|v| v.0.cast_signed());
        } else if vals.len() > 16 && (self.all_fit(vals) || self.functions_fit(vals)) {
            vals.sort_by(|&a, &b| self.cmp(a, b).unwrap_or(Ordering::Equal));
        } else {
            // Whether two values can be compared may depend on which is asked, and says nothing of a third. So only the
            // questions that TLC asks say whether this is an error; and the standard library's sorts may panic when
            // two values can't be compared, as no order fits what they are told.
            return self.insert_each(vals);
        }
        vals.dedup();
        Ok(())
    }

    /// Whether any two of `vals` can be compared, as far as their shapes say.
    fn all_fit(&self, vals: &[Val]) -> bool {
        SHAPES.with(|lately| {
            let with = |all: Shape, &v: &Val| all.or(self.shape(lately, v, &mut { Shape::PARTS })?);
            vals.iter().try_fold(Shape::ANY, with).is_some()
        })
    }

    /// Whether `vals` are functions, any two of which can be compared: by size, then argument by argument, each with its
    /// value. They all have one domain, or are records with at most 16 sets of names, which are strings. Two values are
    /// compared only where the functions are of one size and the arguments are the same, so all those fit.
    fn functions_fit(&self, vals: &[Val]) -> bool {
        SHAPES.with(|lately| {
            // Each is a string: with a model value first, TLC takes it for no record, and fails.
            let names = |of: &[Val]| of.iter().all(|&name| self.as_str(name).is_some());
            // Each domain, and where the shapes of its places are; and these, by size and argument.
            let mut sorts: Vec<(Val, Vec<usize>)> = Vec::new();
            let mut places: Vec<(usize, Val, Shape)> = Vec::new();
            vals.iter().all(|&v| {
                let Some(Data::Fun(dom, fields)) = self.data(v) else { return false };
                let at = sorts.iter().position(|sort| sort.0 == *dom).unwrap_or(sorts.len());
                if at == sorts.len() {
                    let Some(args) = self.as_set(*dom) else { return false };
                    if at == 16 || at > 0 && !(names(args) && self.as_set(sorts[0].0).is_some_and(names)) {
                        return false;
                    }
                    let place = |&arg: &Val| {
                        places.iter().position(|place| (place.0, place.1) == (args.len(), arg)).unwrap_or_else(|| {
                            places.push((args.len(), arg, Shape::ANY));
                            places.len() - 1
                        })
                    };
                    sorts.push((*dom, args.iter().map(place).collect()));
                }
                sorts[at].1.iter().zip(fields).all(|(&place, &field)| {
                    let all = &mut places[place].2;
                    let both = self.shape(lately, field, &mut { Shape::PARTS }).and_then(|one| all.or(one));
                    both.is_some_and(|both| {
                        *all = both;
                        true
                    })
                })
            })
        })
    }

    /// Sorts `vals` as TLC does, one after the other: which two it compares says whether a set of values of
    /// different kinds is an error.
    fn insert_each(&self, vals: &mut Vec<Val>) -> Out<()> {
        let mut n = 0;
        for i in 0..vals.len() {
            let v = vals[i];
            if let Err(at) = self.place(&vals[..n], v)? {
                vals.copy_within(at..n, at + 1);
                vals[at] = v;
                n += 1;
            }
        }
        vals.truncate(n);
        Ok(())
    }

    /// The function that takes each element of the set `dom` to the one of `vals` in its place.
    pub(crate) fn fun(&self, dom: Val, vals: &[Val]) -> Val {
        let from_one = match self.data(dom) {
            Some(Data::Set(d)) => d.is_empty() || (d[0] == self.int(1) && d[d.len() - 1].small() == i32::try_from(d.len()).ok()),
            _ => false,
        };
        if from_one { self.seq(vals) } else { self.keep(Key::Fun(dom, vals)) }
    }

    /// A function from its pairs, which may be in any order but hold each argument once.
    pub(crate) fn fun_of(&self, pairs: &[(Val, Val)]) -> Out<Val> {
        let mut dom: Vec<Val> = pairs.iter().map(|p| p.0).collect();
        let set = self.set(&mut dom)?;
        let mut vals = vec![UNSET; dom.len()];
        for &(x, to) in pairs {
            // Values of different kinds can be in one set and not be comparable to each other: then it is looked for.
            let Some(at) = self.find(&dom, x).or_else(|| dom.iter().position(|&d| d == x)) else {
                return fault(format!("{} isn't in the domain made of it", self.show(x)));
            };
            vals[at] = to;
        }
        Ok(self.fun(set, &vals))
    }

    pub(crate) fn sym(&self, s: &Sym) -> Val {
        if let Sym::Range(a, b) = *s
            && a > b
        {
            return EMPTY_SET;
        }
        self.keep(Key::Sym(s))
    }

    // Reading values.

    pub(crate) fn as_int(&self, v: Val) -> Option<i32> {
        v.small().or_else(|| if let Some(Data::Big(n)) = self.data(v) { Some(*n) } else { None })
    }

    pub(crate) fn as_str(&self, v: Val) -> Option<&str> {
        if let Some(Data::Str(s)) = self.data(v) { Some(s) } else { None }
    }

    /// The elements of a sequence.
    pub(crate) fn as_seq(&self, v: Val) -> Option<&[Val]> {
        if let Some(Data::Seq(s)) = self.data(v) { Some(s) } else { None }
    }

    /// The elements of a set that is written out.
    pub(crate) fn as_set(&self, v: Val) -> Option<&[Val]> {
        if let Some(Data::Set(s)) = self.data(v) { Some(s) } else { None }
    }

    pub(crate) fn as_sym(&self, v: Val) -> Option<&Sym> {
        if let Some(Data::Sym(s)) = self.data(v) { Some(&s.0) } else { None }
    }

    /// The elements of any set, writing it out if need be.
    pub(crate) fn elems(&self, v: Val) -> Out<&[Val]> {
        match self.as_set(self.full(v)?) {
            Some(s) => Ok(s),
            None => fault(format!("expected a set, found {}", self.show(v))),
        }
    }

    /// Whether a set is finite, by its parts as in TLC: `[{} -> Nat]` isn't.
    pub(crate) fn is_finite(&self, v: Val) -> Out<bool> {
        let Some(s) = self.as_sym(v) else { return self.elems(v).map(|_| true) };
        let all = |sets: &[Val]| -> Out<bool> {
            for &s in sets {
                if !self.is_finite(s)? {
                    return Ok(false);
                }
            }
            Ok(true)
        };
        let unknown = || fault(format!("can't tell whether {} is finite", self.show_sym(s)));
        match s {
            Sym::Range(..) => Ok(true),
            Sym::Nat | Sym::Int | Sym::Strings | Sym::Seqs(_) => Ok(false),
            Sym::Subsets(of) => self.is_finite(*of),
            Sym::Functions(a, b) | Sym::Cup(a, b) => all(&[*a, *b]),
            Sym::Records(_, sets) | Sym::Product(sets) => all(sets),
            Sym::Cap(a, b) => {
                if self.is_finite(*a)? || self.is_finite(*b)? {
                    Ok(true)
                } else {
                    unknown()
                }
            }
            Sym::Minus(a, b) => {
                if self.is_finite(*a)? {
                    Ok(true)
                } else if self.is_finite(*b)? {
                    Ok(false)
                } else {
                    unknown()
                }
            }
        }
    }

    /// The same value with nothing in it left to write out: a [`Sym`] becomes the set it stands for.
    pub(crate) fn full(&self, v: Val) -> Out<Val> {
        let Some(Data::Sym(s)) = self.data(v) else { return Ok(v) };
        if let Some(&full) = s.1.get() {
            return Ok(full);
        }
        let full = self.write_out(&s.0)?;
        Ok(*s.1.get_or_init(|| full))
    }

    /// `Append(s, x)`. In TLC that of two strings is one string.
    pub(crate) fn append(&self, s: Val, x: Val) -> Out<Val> {
        let x = self.full(x)?;
        if let (Some(s), Some(x)) = (self.as_str(s), self.as_str(x)) {
            return Ok(self.str(&format!("{s}{x}")));
        }
        match self.as_seq(s) {
            Some(s) => Ok(self.seq(&[s, &[x]].concat())),
            None => spec_fault(format!("expected a sequence, found {}", self.show(s))),
        }
    }

    fn too_large<T>(&self, s: &Sym) -> Out<T> {
        fault(format!("the set {} has too many elements to write out", self.show_sym(s)))
    }

    fn write_out(&self, s: &Sym) -> Out<Val> {
        match s {
            Sym::Range(a, b) => {
                if i64::from(*b) - i64::from(*a) >= i64::try_from(LARGEST).unwrap_or(i64::MAX) {
                    return self.too_large(s);
                }
                Ok(self.sorted_set(&(*a..=*b).map(|n| self.int(n)).collect::<Vec<_>>()))
            }
            Sym::Nat | Sym::Int | Sym::Strings => fault(format!("the elements of {} can't be listed: it is infinite", self.show_sym(s))),
            // TLC doesn't list `Seq({})` either.
            Sym::Seqs(of) => {
                let why = if self.elems(*of).is_ok_and(<[Val]>::is_empty) { "TLC can't either" } else { "it is infinite" };
                fault(format!("the elements of {} can't be listed: {why}", self.show_sym(s)))
            }
            Sym::Subsets(of) => {
                let of = self.elems(*of)?;
                if of.len() > SUBSETS_OF {
                    return self.too_large(s);
                }
                let mut all = Vec::with_capacity(1 << of.len());
                each_subset(of, &mut |some| {
                    all.push(self.sorted_set(some));
                    Ok(false)
                })?;
                Ok(self.sorted_set(&all))
            }
            Sym::Functions(dom, to) => {
                let (dom, to) = (self.full(*dom)?, self.elems(*to)?);
                let n = self.elems(dom)?.len();
                self.each_choice(s, &vec![to; n], |vals| self.fun(dom, vals))
            }
            Sym::Records(names, sets) => self.each_choice(s, &self.until_empty(sets)?, |vals| self.fun(*names, vals)),
            Sym::Product(sets) => self.each_choice(s, &self.until_empty(sets)?, |vals| self.seq(vals)),
            Sym::Cup(a, b) => {
                let mut all = [self.elems(*a)?, self.elems(*b)?].concat();
                self.set(&mut all)
            }
            Sym::Cap(a, b) => {
                // The one that can be listed is, and the other is asked about each element.
                let (list, ask) = if self.elems(*a).is_ok() { (*a, *b) } else { (*b, *a) };
                self.pick(list, |v| self.contains(ask, v))
            }
            Sym::Minus(a, b) => self.pick(*a, |v| Ok(!self.contains(*b, v)?)),
        }
    }

    /// The elements of each of `sets`, up to the first that has none: then those after it don't matter, as in TLC.
    fn until_empty(&self, sets: &[Val]) -> Out<Vec<&[Val]>> {
        let mut all = Vec::with_capacity(sets.len());
        for &s in sets {
            let elems = self.elems(s)?;
            all.push(elems);
            if elems.is_empty() {
                break;
            }
        }
        Ok(all)
    }

    /// The elements of `from` that `keep` holds of.
    fn pick(&self, from: Val, keep: impl Fn(Val) -> Out<bool>) -> Out<Val> {
        let mut out = Vec::new();
        for &v in self.elems(from)? {
            if keep(v)? {
                out.push(v);
            }
        }
        Ok(self.sorted_set(&out))
    }

    /// The set of what `make` gives for each way to take one value of each of `sets`.
    fn each_choice(&self, s: &Sym, sets: &[&[Val]], make: impl Fn(&[Val]) -> Val) -> Out<Val> {
        let total = sets.iter().try_fold(1_usize, |n, s| n.checked_mul(s.len()).filter(|&n| n <= LARGEST));
        let Some(total) = total else { return self.too_large(s) };
        let mut all = Vec::with_capacity(total);
        let mut at = vec![0; sets.len()];
        let mut vals: Vec<Val> = if total == 0 { Vec::new() } else { sets.iter().map(|s| s[0]).collect() };
        for _ in 0..total {
            all.push(make(&vals));
            for i in (0..sets.len()).rev() {
                at[i] += 1;
                if at[i] < sets[i].len() {
                    vals[i] = sets[i][at[i]];
                    break;
                }
                at[i] = 0;
                vals[i] = sets[i][0];
            }
        }
        self.set(&mut all)
    }

    // Choosing at random.

    /// `k` elements of `set`, or all if it has fewer. A large set of functions, records, tuples, subsets or numbers isn't
    /// listed for a few of its elements: only those are made.
    pub(crate) fn some_of(&self, k: usize, set: Val, random: &mut u64) -> Out<Val> {
        let size = self.size(set)?;
        if u64::try_from(k).is_ok_and(|k| k >= size) {
            return self.full(set);
        }
        let built =
            matches!(self.as_sym(set), Some(Sym::Range(..) | Sym::Subsets(_) | Sym::Functions(..) | Sym::Records(..) | Sym::Product(_)));
        // Where at least half of the elements are left at the end, one that is new is found in two tries on average.
        if built && k <= LARGEST && u64::try_from(k).is_ok_and(|k| k <= size / 2) {
            let mut seen = HashSet::with_capacity(k);
            let mut some = Vec::with_capacity(k);
            while some.len() < k {
                let v = self.any_of(set, random)?;
                if seen.insert(v) {
                    some.push(v);
                }
            }
            return self.set(&mut some);
        }
        let mut all = self.elems(set)?.to_vec();
        let k = k.min(all.len());
        for i in 0..k {
            let other = i + draw(random, all.len() - i);
            all.swap(i, other);
        }
        all.truncate(k);
        self.set(&mut all)
    }

    /// How many elements a finite set has, or `u64::MAX` if that is more. Only the parts it is made of are listed, and
    /// all of it if it isn't one that [`Values::any_of`] makes an element of.
    fn size(&self, set: Val) -> Out<u64> {
        let all = |sets: &[Val]| -> Out<u64> {
            let mut n = 1_u64;
            for &s in sets {
                n = n.saturating_mul(self.size(s)?);
                // Then those after it don't matter, as where it is listed.
                if n == 0 {
                    break;
                }
            }
            Ok(n)
        };
        let listed = |s: Val| -> Out<u32> { Ok(u32::try_from(self.elems(s)?.len()).unwrap_or(u32::MAX)) };
        Ok(match self.as_sym(set) {
            Some(Sym::Range(a, b)) => u64::try_from(i64::from(*b) - i64::from(*a) + 1).unwrap_or(0),
            Some(Sym::Subsets(of)) => 2_u64.saturating_pow(listed(*of)?),
            Some(Sym::Functions(dom, to)) => self.size(*to)?.saturating_pow(listed(*dom)?),
            Some(Sym::Records(_, sets) | Sym::Product(sets)) => all(sets)?,
            _ => u64::from(listed(set)?),
        })
    }

    /// An element of `set`, which has one, each as likely as any other.
    fn any_of(&self, set: Val, random: &mut u64) -> Out<Val> {
        let mut each = |sets: &[Val]| sets.iter().map(|&s| self.any_of(s, random)).collect::<Out<Vec<Val>>>();
        Ok(match self.as_sym(set) {
            Some(&Sym::Range(a, b)) => {
                let n = usize::try_from(i64::from(b) - i64::from(a) + 1).unwrap_or(1);
                let v = i64::from(a) + i64::try_from(draw(random, n)).unwrap_or(0);
                self.int(i32::try_from(v).unwrap_or(b))
            }
            Some(Sym::Subsets(of)) => {
                let some: Vec<Val> = self.elems(*of)?.iter().copied().filter(|_| draw(random, 2) == 1).collect();
                self.sorted_set(&some)
            }
            Some(Sym::Functions(dom, to)) => {
                let dom = self.full(*dom)?;
                self.fun(dom, &each(&vec![*to; self.elems(dom)?.len()])?)
            }
            Some(Sym::Records(names, sets)) => self.fun(*names, &each(sets)?),
            Some(Sym::Product(sets)) => self.seq(&each(sets)?),
            _ => {
                let all = self.elems(set)?;
                all[draw(random, all.len())]
            }
        })
    }

    // Comparing.

    /// Which kind of value it is, for [`Values::cmp`] and its errors.
    fn kind(&self, v: Val) -> (u8, &'static str) {
        match self.data(v) {
            None | Some(Data::Big(_)) => (1, "an integer"),
            Some(Data::Bool(_)) => (2, "a boolean"),
            Some(Data::Str(_)) => (3, "a string"),
            Some(Data::Model(_)) => (0, "a model value"),
            Some(Data::Set(_) | Data::Sym(_)) => (4, "a set"),
            Some(Data::Seq(_) | Data::Fun(..)) => (5, "a function"),
        }
    }

    /// Fails where `a` and `b` are of kinds that TLA+ doesn't say are different, as TLC does: `1` and
    /// `"a"`. A model value differs from every other value.
    fn comparable(&self, a: Val, b: Val) -> Out<bool> {
        let ((ka, a_is), (kb, b_is)) = (self.kind(a), self.kind(b));
        if ka == kb || ka == 0 || kb == 0 {
            return Ok(ka == kb);
        }
        fault(format!("can't compare {a_is} with {b_is}: {} and {}", self.show(a), self.show(b)))
    }

    pub(crate) fn eq(&self, a: Val, b: Val) -> Out<bool> {
        if a == b {
            return Ok(true);
        }
        if a.0 & b.0 & 1 == 1 {
            return Ok(false);
        }
        self.eq_slow(a, b)
    }

    fn eq_slow(&self, a: Val, b: Val) -> Out<bool> {
        // Different numbers, so different values; but as TLC, say so when two parts can't be compared.
        let first_differ = |x: &[Val], y: &[Val]| match x.iter().zip(y).find(|(p, q)| p != q) {
            Some((&p, &q)) if x.len() == y.len() => self.eq(p, q).map(drop),
            _ => Ok(()),
        };
        // Most often both are of one kind, which can always be compared.
        match (self.data(a), self.data(b)) {
            (Some(Data::Set(x)), Some(Data::Set(y))) | (Some(Data::Seq(x)), Some(Data::Seq(y))) => {
                return first_differ(x, y).map(|()| false);
            }
            (Some(Data::Fun(d, x)), Some(Data::Fun(e, y))) if d == e => return first_differ(x, y).map(|()| false),
            (Some(Data::Str(_)), Some(Data::Str(_))) | (Some(Data::Model(_)), Some(Data::Model(_))) => return Ok(false),
            _ => {}
        }
        if self.as_sym(a).is_some() || self.as_sym(b).is_some() {
            return Ok(self.comparable(a, b)? && self.same_set(a, b)?);
        }
        if !self.comparable(a, b)? {
            return Ok(false);
        }
        self.record_with(a, b)?;
        match (self.data(a), self.data(b)) {
            (Some(Data::Fun(d, x)), Some(Data::Fun(e, y))) if x.len() == y.len() => {
                if let Some((p, q)) = first_apart((self.elems(*d)?, x), (self.elems(*e)?, y)) {
                    self.eq(p, q)?;
                }
            }
            (Some(Data::Seq(x)), Some(Data::Fun(d, y))) | (Some(Data::Fun(d, y)), Some(Data::Seq(x))) if x.len() == y.len() => {
                self.sequence_with(*d)?;
                if let Some((p, q)) = first_apart((&self.one_to(x.len()), x), (self.elems(*d)?, y)) {
                    self.eq(p, q)?;
                }
            }
            _ => {}
        }
        Ok(false)
    }

    /// The arguments of a sequence of `n`.
    fn one_to(&self, n: usize) -> Vec<Val> {
        (1..=n).map(|n| self.int(i32::try_from(n).unwrap_or(i32::MAX))).collect()
    }

    /// [`Values::eq`] where one of two different sets isn't written out. Of infinite ones, TLC says only whether they
    /// are made of the same parts.
    fn same_set(&self, a: Val, b: Val) -> Out<bool> {
        match (self.as_sym(a), self.as_sym(b)) {
            (Some(Sym::Nat | Sym::Int), Some(Sym::Nat | Sym::Int)) => return Ok(false),
            (Some(Sym::Seqs(x)), Some(Sym::Seqs(y))) | (Some(Sym::Subsets(x)), Some(Sym::Subsets(y))) => return self.eq(*x, *y),
            (Some(Sym::Functions(d, x)), Some(Sym::Functions(e, y))) if self.full(a).is_err() || self.full(b).is_err() => {
                return Ok(self.eq(*d, *e)? && self.eq(*x, *y)?);
            }
            _ => {}
        }
        self.eq(self.full(a)?, self.full(b)?)
    }

    /// Whether a function with this domain is a record.
    fn is_record(&self, dom: Val) -> bool {
        self.as_set(dom).and_then(<[Val]>::first).is_some_and(|&first| self.as_str(first).is_some())
    }

    /// Fails where the domain `dom` of a function can't be compared with that of a sequence as long, as TLC does.
    fn sequence_with(&self, dom: Val) -> Out<()> {
        match self.as_set(dom).and_then(<[Val]>::first) {
            Some(&first) if self.as_int(first).is_none() => {
                fault(format!("can't compare a sequence with a function of {}, which isn't an integer", self.show(first)))
            }
            _ => Ok(()),
        }
    }

    /// Fails where `a` is a record and `b` a function that isn't one, as TLC does.
    fn record_with(&self, a: Val, b: Val) -> Out<()> {
        let strange = match (self.data(a), self.data(b)) {
            (Some(Data::Fun(d, _)), Some(Data::Fun(e, _))) => d != e && self.is_record(*d) && !self.is_record(*e),
            (Some(Data::Fun(d, _)), Some(Data::Seq(y))) => !y.is_empty() && self.is_record(*d),
            _ => false,
        };
        if strange { fault(format!("can't compare a record with another function: {} and {}", self.show(a), self.show(b))) } else { Ok(()) }
    }

    /// One order over all values that are written out: model values, then integers, strings (both in the order
    /// they were made), sets by size and then elements, and functions by size, then the first argument, its value, the second argument and so on. TLC orders sets so too.
    pub(crate) fn cmp(&self, a: Val, b: Val) -> Out<Ordering> {
        if a == b {
            return Ok(Ordering::Equal);
        }
        if let (Some(x), Some(y)) = (a.small(), b.small()) {
            return Ok(x.cmp(&y));
        }
        let each = |x: &[Val], y: &[Val]| -> Out<Ordering> {
            if x.len() != y.len() {
                return Ok(x.len().cmp(&y.len()));
            }
            x.iter().zip(y).find(|(p, q)| p != q).map_or(Ok(Ordering::Equal), |(&p, &q)| self.cmp(p, q))
        };
        // Most often both are of one kind, which can always be compared.
        match (self.data(a), self.data(b)) {
            (Some(Data::Set(x)), Some(Data::Set(y))) | (Some(Data::Seq(x)), Some(Data::Seq(y))) => return each(x, y),
            (Some(Data::Fun(d, x)), Some(Data::Fun(e, y))) if d == e => return each(x, y),
            // By which was made first, as TLC orders them by where it first meets them (`modules::values`).
            (Some(Data::Str(_)), Some(Data::Str(_))) | (Some(Data::Model(_)), Some(Data::Model(_))) => return Ok(a.0.cmp(&b.0)),
            _ => {}
        }
        if self.as_sym(a).is_some() || self.as_sym(b).is_some() {
            return self.cmp(self.full(a)?, self.full(b)?);
        }
        if !self.comparable(a, b)? {
            return Ok(self.kind(a).0.cmp(&self.kind(b).0));
        }
        self.record_with(a, b)?;
        match (self.data(a), self.data(b)) {
            (Some(Data::Bool(x)), Some(Data::Bool(y))) => Ok(x.cmp(y)),
            (Some(Data::Fun(d, x)), Some(Data::Fun(e, y))) => {
                let size = x.len().cmp(&y.len());
                if size != Ordering::Equal {
                    return Ok(size);
                }
                first_apart((self.elems(*d)?, x), (self.elems(*e)?, y)).map_or(Ok(size), |(p, q)| self.cmp(p, q))
            }
            (Some(Data::Seq(x)), Some(Data::Fun(d, y))) => self.cmp_seq(x, *d, y),
            (Some(Data::Fun(d, y)), Some(Data::Seq(x))) => Ok(self.cmp_seq(x, *d, y)?.reverse()),
            _ => Ok(self.as_int(a).cmp(&self.as_int(b))),
        }
    }

    /// How TLC puts two sets in order that it may hold as they are, as `[S -> T]`: by size, then by what is in
    /// them. Two of `Nat` and `Int`, or of `Seq(S)`, are asked about without that; any other infinite set fails.
    pub(crate) fn order(&self, a: Val, b: Val) -> Out<Ordering> {
        match (self.as_sym(a), self.as_sym(b)) {
            (Some(Sym::Nat | Sym::Int), Some(Sym::Nat | Sym::Int)) | (Some(Sym::Strings), Some(Sym::Strings)) => Ok(Ordering::Equal),
            (Some(Sym::Seqs(x)), Some(Sym::Seqs(y))) | (Some(Sym::Subsets(x)), Some(Sym::Subsets(y))) => self.order(*x, *y),
            _ => match (self.count(a), self.count(b)) {
                (Some(x), Some(y)) if x != y => Ok(x.cmp(&y)),
                _ => self.cmp(self.full(a)?, self.full(b)?),
            },
        }
    }

    /// How many elements a set has, where that is known without writing it out.
    fn count(&self, set: Val) -> Option<u64> {
        let all = |sets: &[Val]| sets.iter().try_fold(1_u64, |n, &s| n.checked_mul(self.count(s)?));
        match self.as_sym(set) {
            None => u64::try_from(self.as_set(set)?.len()).ok(),
            Some(Sym::Range(a, b)) => Some(u64::try_from(i64::from(*b) - i64::from(*a) + 1).unwrap_or(0)),
            Some(Sym::Records(_, sets) | Sym::Product(sets)) => all(sets),
            Some(Sym::Functions(dom, to)) => self.count(*to)?.checked_pow(u32::try_from(self.count(*dom)?).ok()?),
            Some(Sym::Subsets(of)) => 1_u64.checked_shl(u32::try_from(self.count(*of)?).ok()?),
            Some(_) => None,
        }
    }

    /// A sequence against a function: by size, then place by place.
    fn cmp_seq(&self, x: &[Val], dom: Val, y: &[Val]) -> Out<Ordering> {
        let size = x.len().cmp(&y.len());
        if size != Ordering::Equal {
            return Ok(size);
        }
        self.sequence_with(dom)?;
        first_apart((&self.one_to(x.len()), x), (self.elems(dom)?, y)).map_or(Ok(size), |(p, q)| self.cmp(p, q))
    }

    /// Where `v` is in the sorted `set`.
    pub(crate) fn find(&self, set: &[Val], v: Val) -> Option<usize> {
        if set.len() <= 16 {
            return set.iter().position(|&e| e == v);
        }
        // `a..b` is common, and says where each element is.
        if let (Some(first), Some(last), Some(n)) = (set[0].small(), set[set.len() - 1].small(), v.small())
            && usize::try_from(i64::from(last) - i64::from(first)) == Ok(set.len() - 1)
        {
            return usize::try_from(i64::from(n) - i64::from(first)).ok().filter(|&i| i < set.len());
        }
        // A value has one number, and many of them are looked at in the time that it takes to compare two values.
        if set.len() <= SCANNED {
            let at = set.chunks(32).position(|some| some.iter().filter(|&&e| e == v).count() > 0)? * 32;
            return set[at..].iter().position(|&e| e == v).map(|i| at + i);
        }
        self.place(set, v).ok()?.ok()
    }

    pub(crate) fn contains(&self, set: Val, v: Val) -> Out<bool> {
        match self.data(set) {
            Some(Data::Set(s)) => {
                let v = self.full(v)?;
                if self.find(s, v).is_some() {
                    return Ok(true);
                }
                // It isn't there; but as TLC, say so when it can't be compared with what is.
                if v.small().is_none() && self.fits(set, v) || self.kind(v).0 == 0 {
                    return Ok(false);
                }
                if let Some(&e) = s.iter().find(|&&e| self.kind(e).0 != 0) {
                    self.eq(e, v)?;
                    if self.kind(v).0 >= 4 {
                        self.place(s, v)?.ok();
                    }
                }
                Ok(false)
            }
            Some(Data::Sym(s)) => self.sym_contains(&s.0, v),
            _ => fault(format!("expected a set after `\\in`, found {}", self.show(set))),
        }
    }

    /// Whether `v` can be compared with all that is in `set`, as far as their shapes say. Not asked of a value with no
    /// parts, for which one comparison says it.
    fn fits(&self, set: Val, v: Val) -> bool {
        SHAPES.with(|lately| {
            let shape = |v: Val| self.shape(lately, v, &mut { Shape::PARTS });
            shape(v).is_some_and(|one| {
                one == Shape::ANY || one.0 >= Shape::SET && one.of(Shape::SET).zip(shape(set)).is_some_and(|(x, y)| x.or(y).is_some())
            })
        })
    }

    /// The shape of a value, if it has one and that takes looking at no more than `left` parts, of which those that
    /// were asked for lately count as one.
    fn shape(&self, lately: &[Cell<(u32, Val, Shape)>; NEAR], v: Val, left: &mut usize) -> Option<Shape> {
        if v.small().is_some() {
            return Some(Shape::INT);
        }
        let near = &lately[v.item() as usize % NEAR];
        let (id, of, shape) = near.get();
        if id == self.id && of == v {
            return (shape != Shape::NONE).then_some(shape);
        }
        let shape = match self.data(v)? {
            Data::Big(_) => Some(Shape::INT),
            Data::Bool(_) => Some(Shape::BOOL),
            Data::Str(_) => Some(Shape::STR),
            Data::Model(_) => Some(Shape::ANY),
            Data::Set(parts) => self.shape_of(lately, parts, Shape::SET, left),
            Data::Seq(parts) => self.shape_of(lately, parts, Shape::SEQ, left),
            Data::Fun(..) | Data::Sym(_) => None,
        };
        // Also when those before it took all the looks, though it may have one when it is asked for alone: else what has
        // too many parts is looked at again in each value that holds it.
        near.set((self.id, v, shape.unwrap_or(Shape::NONE)));
        shape
    }

    fn shape_of(&self, lately: &[Cell<(u32, Val, Shape)>; NEAR], parts: &[Val], what: u32, left: &mut usize) -> Option<Shape> {
        *left = left.checked_sub(parts.len())?;
        parts.iter().try_fold(Shape::ANY, |all, &part| all.or(self.shape(lately, part, left)?))?.of(what)
    }

    /// Fails if [`Values::contains`] may fail when it looks for `v` in a set that has `e` in it, but not `v`.
    pub(crate) fn lookable(&self, e: Val, v: Val) -> Out<()> {
        let v = self.full(v)?;
        if e == v || self.kind(v).0 == 0 || self.kind(e).0 == 0 {
            return Ok(());
        }
        self.eq(e, v)?;
        if self.kind(v).0 >= 4 {
            self.cmp(v, e)?;
        }
        Ok(())
    }

    fn sym_contains(&self, s: &Sym, v: Val) -> Out<bool> {
        let number = |what: &str| match self.as_int(v) {
            Some(n) => Ok(Some(n)),
            None if self.kind(v).0 == 0 => Ok(None),
            None => fault(format!("can't tell whether {} is in {what}", self.show(v))),
        };
        let strange = || format!("can't tell whether {} is in {}", self.show(v), self.show_sym(s));
        // A function and its domain, or nothing for a sequence. A model value is in no set of functions.
        let function = || match self.data(v) {
            Some(Data::Seq(x)) => Ok(Some((None, &**x))),
            Some(Data::Fun(d, x)) => Ok(Some((Some(*d), &**x))),
            Some(Data::Model(_)) => Ok(None),
            _ => fault(strange()),
        };
        match s {
            Sym::Range(a, b) => match self.as_int(v) {
                Some(n) => Ok((*a..=*b).contains(&n)),
                None => Ok(number(&self.show_sym(s))?.is_some()),
            },
            Sym::Nat => Ok(number("Nat")?.is_some_and(|n| n >= 0)),
            Sym::Int => Ok(number("Int")?.is_some()),
            Sym::Strings => match self.kind(v).0 {
                3 => Ok(true),
                0 => Ok(false),
                _ => fault(strange()),
            },
            Sym::Subsets(of) => match self.kind(v).0 {
                4 => self.subset(v, *of),
                _ => fault(strange()),
            },
            Sym::Functions(dom, to) => Ok(self.is_from(v, *dom)? && function()?.map_or(Ok(false), |(_, x)| self.all_in(x, |_| *to))?),
            Sym::Records(names, sets) => self.is_record_of(v, *names, |i, field| self.contains(sets[i], field)),
            Sym::Product(sets) => {
                let Some((d, x)) = function()? else { return Ok(false) };
                if let Some(d) = d {
                    return self.sequence_with(d).map(|()| false);
                }
                Ok(x.len() == sets.len() && self.all_in(x, |i| sets[i])?)
            }
            Sym::Seqs(of) => {
                let Some((d, x)) = function()? else { return Ok(false) };
                if d.is_some() {
                    return fault(strange());
                }
                self.all_in(x, |_| *of)
            }
            Sym::Cup(a, b) => Ok(self.contains(*a, v)? || self.contains(*b, v)?),
            Sym::Cap(a, b) => Ok(self.contains(*a, v)? && self.contains(*b, v)?),
            Sym::Minus(a, b) => Ok(self.contains(*a, v)? && !self.contains(*b, v)?),
        }
    }

    /// Whether `v` is a function with the domain `dom`. A model value isn't; of any other value TLC can't tell.
    pub(crate) fn is_from(&self, v: Val, dom: Val) -> Out<bool> {
        match self.data(v) {
            Some(Data::Fun(d, _)) => self.eq(self.full(dom)?, *d),
            Some(Data::Seq(x)) => match self.as_sym(dom) {
                Some(Sym::Range(1, last)) => Ok(usize::try_from(*last) == Ok(x.len())),
                _ => self.domain_of(v)?.map_or(Ok(false), |d| self.eq(self.full(dom)?, d)),
            },
            Some(Data::Model(_)) => Ok(false),
            _ => fault(format!("can't tell whether {} is in a set of functions", self.show(v))),
        }
    }

    /// Whether `v` is a record with the fields `names`, each of which is in its set, as `is_in` says. TLC asks place by place,
    /// the name and then the value, so a value may fail before a name is found to be another. A model value is no record; of
    /// any other value TLC can't tell.
    pub(crate) fn is_record_of(&self, v: Val, names: Val, mut is_in: impl FnMut(usize, Val) -> Out<bool>) -> Out<bool> {
        let (dom, fields) = match self.data(v) {
            Some(Data::Fun(dom, fields)) if self.is_record(*dom) => (self.elems(*dom)?, &**fields),
            Some(Data::Model(_)) => return Ok(false),
            // The empty function is a record too.
            _ if v == EMPTY_SEQ => return Ok(false),
            _ => return fault(format!("can't tell whether {} is in a set of records", self.show(v))),
        };
        let names = self.elems(names)?;
        if names.len() != dom.len() {
            return Ok(false);
        }
        for (i, (&field, (name, of))) in fields.iter().zip(names.iter().zip(dom)).enumerate() {
            if name != of || !is_in(i, field)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn all_in(&self, vals: &[Val], set: impl Fn(usize) -> Val) -> Out<bool> {
        for (i, &v) in vals.iter().enumerate() {
            if !self.contains(set(i), v)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn subset(&self, a: Val, b: Val) -> Out<bool> {
        if a == EMPTY_SET || a == b && self.as_sym(a).is_none() {
            return Ok(true);
        }
        // `SUBSET S \subseteq SUBSET T`, and the like, without listing.
        if let (Some(Sym::Subsets(x)), Some(Sym::Subsets(y))) = (self.as_sym(a), self.as_sym(b)) {
            return self.subset(*x, *y);
        }
        if a == b && self.count(a).is_some() {
            return Ok(true);
        }
        // Both are in one order, so each element is looked for after the one before it.
        let of = self.as_set(b).filter(|of| of.len() <= 256).unwrap_or(&[]);
        let mut next = 0;
        for &v in self.elems(a)? {
            if let Some(at) = of[next..].iter().position(|&e| e == v) {
                next += at + 1;
            } else if !self.contains(b, v)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // Functions.

    /// The domain of a function, or nothing if the value isn't one.
    pub(crate) fn domain_of(&self, f: Val) -> Out<Option<Val>> {
        Ok(match self.data(f) {
            Some(Data::Fun(d, _)) => Some(*d),
            Some(Data::Seq(x)) => Some(self.full(self.sym(&Sym::Range(1, i32::try_from(x.len()).unwrap_or(i32::MAX))))?),
            _ => None,
        })
    }

    /// Where `x` is in `f`'s domain and its values, or nothing if it isn't there.
    fn slot(&self, f: Val, x: Val) -> Out<(Option<usize>, &[Val])> {
        match self.data(f) {
            Some(Data::Seq(vals)) => {
                let n = self.as_int(x).and_then(|n| usize::try_from(n).ok()).and_then(|n| n.checked_sub(1));
                Ok((n.filter(|&n| n < vals.len()), vals))
            }
            Some(Data::Fun(d, vals)) => {
                let Some(dom) = self.as_set(*d) else { return fault("a function's domain isn't written out") };
                Ok((self.find(dom, x), vals))
            }
            _ => spec_fault(format!("{} isn't a function, so it can't be applied to {}", self.show(f), self.show(x))),
        }
    }

    pub(crate) fn apply(&self, f: Val, x: Val) -> Out<Val> {
        match self.slot(f, x)? {
            (Some(i), vals) => Ok(vals[i]),
            _ if self.as_sym(x).is_some() => self.apply(f, self.full(x)?),
            _ => {
                let dom = self.domain_of(f)?.map_or_else(String::new, |d| self.show(d));
                spec_fault(format!("{} isn't in the domain of the function applied to it, {dom}", self.show(x)))
            }
        }
    }

    /// `f` with `new` of its value at `x` there; `f` itself if `x` isn't in its domain, as TLC has it.
    pub(crate) fn except(&self, f: Val, x: Val, new: impl FnOnce(Val) -> Out<Val>) -> Out<Val> {
        let x = self.full(x)?;
        let (slot, vals) = self.slot(f, x)?;
        let Some(i) = slot else {
            self.no_such_key(f, x)?;
            return Ok(f);
        };
        let v = new(vals[i])?;
        if v == vals[i] {
            return Ok(f);
        }
        let changed = |vals: &mut [Val]| {
            vals[i] = v;
            match self.data(f) {
                Some(Data::Fun(d, _)) => self.keep(Key::Fun(*d, vals)),
                _ => self.keep(Key::Seq(vals)),
            }
        };
        // Most functions of a spec are small: no allocation for those.
        if vals.len() <= 16 {
            let mut few = [UNSET; 16];
            few[..vals.len()].copy_from_slice(vals);
            return Ok(changed(&mut few[..vals.len()]));
        }
        Ok(changed(&mut vals.to_vec()))
    }

    /// Fails where `x`, which `f`'s domain doesn't hold, is of a kind that the domain can't have, as TLC does.
    fn no_such_key(&self, f: Val, x: Val) -> Out<()> {
        match self.data(f) {
            Some(Data::Seq(_)) if self.as_int(x).is_none() => {
                fault(format!("a sequence is changed at {}, which isn't an integer", self.show(x)))
            }
            Some(Data::Fun(d, _)) if self.is_record(*d) && self.as_str(x).is_none() => {
                fault(format!("a record is changed at {}, which isn't a string", self.show(x)))
            }
            Some(Data::Fun(d, _)) => self.elems(*d)?.iter().try_for_each(|&at| match (self.as_str(x), self.as_seq(at)) {
                // TLC takes a string for the tuple of its letters, and one of another length is only another key.
                (Some(s), Some(all)) if s.encode_utf16().count() != all.len() => Ok(()),
                _ => self.eq(at, x).map(drop),
            }),
            _ => Ok(()),
        }
    }

    // Showing.

    /// The value as TLC writes it.
    pub(crate) fn show(&self, v: Val) -> String {
        let mut out = String::new();
        self.write(&mut out, v);
        out
    }

    fn write_all(&self, out: &mut String, vals: &[Val], between: &str) {
        for (i, &v) in vals.iter().enumerate() {
            if i > 0 {
                out.push_str(between);
            }
            self.write(out, v);
        }
    }

    fn write(&self, out: &mut String, v: Val) {
        let Some(data) = self.data(v) else {
            match v.small() {
                Some(n) if v != UNSET => _ = write!(out, "{n}"),
                _ => out.push_str("(no value)"),
            }
            return;
        };
        match data {
            Data::Bool(b) => out.push_str(if *b { "TRUE" } else { "FALSE" }),
            Data::Big(n) => _ = write!(out, "{n}"),
            Data::Str(s) => out.push_str(&quoted(s)),
            Data::Model(s) => out.push_str(s),
            Data::Set(s) => {
                out.push('{');
                self.write_all(out, s, ", ");
                out.push('}');
            }
            Data::Seq(s) => {
                out.push_str("<<");
                self.write_all(out, s, ", ");
                out.push_str(">>");
            }
            Data::Fun(d, vals) => {
                let dom = self.as_set(*d).unwrap_or(&[]);
                let record = dom.iter().all(|&k| self.as_str(k).is_some_and(is_word));
                out.push_str(if record { "[" } else { "(" });
                for (i, (&k, &v)) in dom.iter().zip(vals).enumerate() {
                    if i > 0 {
                        out.push_str(if record { ", " } else { " @@ " });
                    }
                    match self.as_str(k) {
                        Some(name) if record => out.push_str(name),
                        _ => self.write(out, k),
                    }
                    out.push_str(if record { " |-> " } else { " :> " });
                    self.write(out, v);
                }
                out.push_str(if record { "]" } else { ")" });
            }
            Data::Sym(s) => out.push_str(&self.show_sym(&s.0)),
        }
    }

    fn show_sym(&self, s: &Sym) -> String {
        let two = |a: &Val, op: &str, b: &Val| format!("({} {op} {})", self.show(*a), self.show(*b));
        match s {
            Sym::Range(a, b) => format!("{a}..{b}"),
            Sym::Nat => "Nat".to_owned(),
            Sym::Int => "Int".to_owned(),
            Sym::Strings => "STRING".to_owned(),
            Sym::Subsets(a) => format!("SUBSET {}", self.show(*a)),
            Sym::Functions(a, b) => format!("[{} -> {}]", self.show(*a), self.show(*b)),
            Sym::Records(d, v) => {
                let names = self.as_set(*d).unwrap_or(&[]);
                let fields: Vec<String> =
                    names.iter().zip(v).map(|(&n, &s)| format!("{} : {}", self.as_str(n).unwrap_or("?"), self.show(s))).collect();
                format!("[{}]", fields.join(", "))
            }
            Sym::Product(v) => format!("({})", v.iter().map(|&s| self.show(s)).collect::<Vec<_>>().join(" \\X ")),
            Sym::Seqs(a) => format!("Seq({})", self.show(*a)),
            Sym::Cup(a, b) => two(a, "\\cup", b),
            Sym::Cap(a, b) => two(a, "\\cap", b),
            Sym::Minus(a, b) => two(a, "\\", b),
        }
    }
}

/// A string in quotes, as TLC writes one: with a `\` before what TLA+ needs one for, and everything else as it is.
pub(crate) fn quoted(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\u{c}' => out.push_str("\\f"),
            '\r' => out.push_str("\\r"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Whether a record's field can be written without quotes.
fn is_word(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// Calls `f` with the subsets of `of`, a sorted set, until it says to stop; whether it did. They come by size, and those
/// of one size by their first elements: that is the order of sets.
pub(crate) fn each_subset(of: &[Val], f: &mut dyn FnMut(&[Val]) -> Out<bool>) -> Out<bool> {
    let mut some = Vec::with_capacity(of.len());
    for size in 0..=of.len() {
        let mut at: Vec<usize> = (0..size).collect();
        loop {
            some.clear();
            some.extend(at.iter().map(|&i| of[i]));
            if f(&some)? {
                return Ok(true);
            }
            // The last place that can go on does, and those after it follow it.
            let Some(i) = (0..size).rev().find(|&i| at[i] < of.len() - size + i) else { break };
            let from = at[i] + 1;
            at[i..].iter_mut().zip(from..).for_each(|(to, n)| *to = n);
        }
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Without a number for the next value the process ends with an error and its code, whichever thread comes there: the test
    /// runs itself once more for that.
    #[test]
    fn a_value_without_a_number_ends_the_check() {
        const AGAIN: &str = "TLALA_TEST_OUT_OF_VALUES";
        if std::env::var_os(AGAIN).is_some() {
            let mut vals = Values::new();
            vals.items.most = 5000;
            std::thread::scope(|s| {
                for _ in 0..4 {
                    s.spawn(|| (0..10_000).for_each(|n| _ = vals.seq(&[vals.int(n)])));
                }
            });
            return;
        }
        let name = "value::tests::a_value_without_a_number_ends_the_check";
        let run = std::process::Command::new(std::env::current_exe().expect("the path of the tests"))
            .args(["--exact", name, "--nocapture"])
            .env(AGAIN, "1")
            .output()
            .expect("run the test again");
        let said = String::from_utf8_lossy(&run.stdout);
        assert_eq!(run.status.code(), Some(crate::EVALUATION.into()), "{said}{}", String::from_utf8_lossy(&run.stderr));
        assert_eq!(said.matches("Error: there are too many values: tlala has 5,000 numbers for them").count(), 1, "{said}");
    }

    /// Each kind of set has as many elements as when it is listed, and any of them may be chosen, listed or not.
    #[test]
    fn any_element_may_be_chosen() {
        let vals = Values::new();
        let range = |a, b| vals.sym(&Sym::Range(a, b));
        let names = vals.sorted_set(&[vals.str("a"), vals.str("b")]);
        let (two, three) = (range(1, 2), range(-1, 1));
        let sets = [
            range(-3, 8),
            vals.sym(&Sym::Subsets(range(1, 4))),
            vals.sym(&Sym::Functions(three, three)),
            vals.sym(&Sym::Functions(two, vals.sym(&Sym::Subsets(two)))),
            vals.sym(&Sym::Records(names, [two, three].into())),
            vals.sym(&Sym::Product([three, two, two].into())),
            vals.sym(&Sym::Functions(EMPTY_SET, three)),
            vals.sym(&Sym::Functions(three, EMPTY_SET)),
            vals.sym(&Sym::Minus(range(1, 9), two)),
            vals.sorted_set(&[vals.int(3), vals.int(5), vals.int(7)]),
        ];
        let mut random = 1;
        for set in sets {
            let all = vals.elems(set).expect("a set that can be listed").to_vec();
            assert_eq!(vals.size(set).expect("its size"), all.len() as u64, "{}", vals.show(set));
            for k in 0..=all.len() + 1 {
                let mut seen = HashSet::new();
                for _ in 0..if k == 0 { 1 } else { 400 } {
                    let some = vals.some_of(k, set, &mut random).expect("some of it");
                    let some = vals.elems(some).expect("a set");
                    assert_eq!(some.len(), k.min(all.len()), "{k} of {}", vals.show(set));
                    assert!(some.is_sorted_by(|&a, &b| vals.cmp(a, b).expect("an order").is_lt()));
                    seen.extend(some.iter().copied());
                }
                assert!(k == 0 || seen == all.iter().copied().collect(), "{k} of {}", vals.show(set));
            }
        }
    }

    /// A set with more elements than a number holds is large, and none of it is listed.
    #[test]
    fn a_few_of_a_huge_set_are_made_alone() {
        let vals = Values::new();
        let hundred = vals.sym(&Sym::Range(1, 100));
        let huge = vals.sym(&Sym::Functions(hundred, vals.sym(&Sym::Subsets(hundred))));
        assert_eq!(vals.size(huge).expect("its size"), u64::MAX);
        let some = vals.some_of(5, huge, &mut 1).expect("some of it");
        assert_eq!(vals.elems(some).expect("a set").len(), 5);
        assert!(vals.subset(some, huge).expect("whether they are in it"));
        assert!(vals.elems(huge).is_err());
    }

    /// Its pairs may be in any order, and its arguments of kinds that are compared in different ways.
    #[test]
    fn a_function_of_pairs_takes_each_argument_to_its_value() -> Out<()> {
        let vals = Values::new();
        for size in [0, 1, 2, 16, 17, 40, 300] {
            let numbers = |step: i32| (0..size).map(|i| vals.int((i * 7919 % 307) * step)).collect::<Vec<_>>();
            let tuples = numbers(1).iter().map(|&n| vals.seq(&[n, TRUE])).collect();
            let texts = (0..size).map(|i| vals.str(&format!("{}", i * 7919 % 307))).collect();
            let mut named = numbers(2);
            named.extend([vals.model("m"), vals.model("k")]);
            for args in [numbers(1), numbers(3), tuples, texts, named] {
                let pairs: Vec<_> = args.iter().enumerate().map(|(i, &x)| (x, vals.int(i32::try_from(i).expect("small")))).collect();
                let f = vals.fun_of(&pairs)?;
                assert_eq!(vals.domain_of(f)?, Some(vals.set(&mut args.clone())?), "{size}");
                for (x, to) in pairs {
                    assert_eq!(vals.apply(f, x)?, to, "{size}: {}", vals.show(x));
                }
            }
        }
        Ok(())
    }

    /// Where shapes say that a value can be compared with all in a set, comparing it with each doesn't fail. They say so
    /// of most that can, and never of what is too large.
    #[test]
    fn values_whose_shapes_fit_can_be_compared() -> Out<()> {
        let vals = Values::new();
        let mut all = vec![vals.int(1), vals.int(i32::MAX), TRUE, vals.str("a"), vals.model("m"), EMPTY_SET, EMPTY_SEQ];
        all.push(vals.sym(&Sym::Range(1, 2)));
        for _ in 0..2 {
            let had = all.clone();
            for (i, &x) in had.iter().enumerate() {
                let y = had[(i * 7 + 3) % had.len()];
                all.extend([vals.seq(&[x]), vals.seq(&[x, y]), vals.sorted_set(&[x]), vals.fun(vals.sorted_set(&[vals.str("f")]), &[x])]);
            }
        }
        all.sort_unstable_by_key(|v| v.0);
        all.dedup();
        let (mut fit, mut fail) = (0, 0);
        for &x in &all {
            for &y in &all {
                let set = vals.sorted_set(&[y]);
                let fails = [(x, y), (y, x)].iter().any(|&(a, b)| vals.eq(a, b).is_err() || vals.cmp(a, b).is_err());
                if vals.fits(set, x) {
                    assert!(!fails, "{} in {}", vals.show(x), vals.show(set));
                    fit += 1;
                }
                fail += usize::from(fails);
            }
        }
        assert!(fit > all.len() * 2 && fail > all.len(), "{fit} fit and {fail} fail of {}", all.len());
        // All parts of a set count, however they are ordered.
        for (other, fits) in [(vals.int(9), true), (vals.model("k"), true), (vals.str("a"), false)] {
            let mut some = vec![vals.seq(&[vals.int(1), vals.int(2), vals.int(3)]), vals.seq(&[other])];
            let set = vals.set(&mut some)?;
            assert_eq!(vals.fits(set, vals.seq(&[vals.int(5)])), fits);
            assert_eq!(vals.contains(set, vals.seq(&[vals.int(5)])).is_ok(), fits);
        }
        let mut many = (0..300).map(|n| vals.seq(&[vals.int(n)])).collect();
        let many = vals.set(&mut many)?;
        assert!(!vals.fits(many, EMPTY_SEQ) && !vals.contains(many, EMPTY_SEQ)?);
        Ok(())
    }

    /// A set is the same whatever order its values are given in, and one of mixed kinds is an error and no panic.
    #[test]
    fn sets_are_sorted_from_any_order() -> Out<()> {
        let vals = Values::new();
        for size in [17, 31, 32, 33, 100, 257] {
            let in_order: Vec<Val> = (0..size).map(|n| vals.seq(&[vals.int(n / 7), vals.int(n)])).collect();
            // None of these has a factor in common with a size, so each value comes up.
            for step in [1, 7, 61, size - 1] {
                let mut mixed: Vec<Val> = (0..size).map(|n| in_order[usize::try_from(n * step % size).unwrap_or(0)]).collect();
                mixed.extend_from_within(..5);
                assert_eq!(vals.set(&mut mixed)?, vals.sorted_set(&in_order), "{size} {step}");
            }
            for every in 2..9 {
                let mut kinds: Vec<Val> =
                    (0..size).map(|n| if n % every == 0 { vals.seq(&[vals.int(n)]) } else { vals.int(n * 37 % 61) }).collect();
                assert!(vals.set(&mut kinds).is_err(), "{size} {every}");
            }
        }
        Ok(())
    }

    /// A set of many values is an error exactly when TLC's way to sort them fails, also where only one of two values
    /// can be asked about the other.
    #[test]
    fn many_values_are_sorted_as_if_one_by_one() {
        let vals = Values::new();
        let function = |names: &[Val], v: Val| vals.fun(vals.sorted_set(names), &vec![v; names.len()]);
        let (a, b, one, two) = (vals.str("a"), vals.str("b"), vals.int(1), vals.int(2));
        let model = vals.model("m");
        let odd = [
            function(&[model], one),
            function(&[vals.int(0)], one),
            model,
            function(&[a, b], one),
            function(&[a], one),
            function(&[two], one),
            function(&[one, vals.int(5)], one),
            vals.seq(&[one, two]),
            vals.seq(&[]),
            vals.seq(&[a]),
            vals.sorted_set(&[one]),
            one,
        ];
        let (mut fine, mut failed) = (0, 0);
        for size in [17, 20, 30, 64] {
            for place in 0..size {
                for (at, &x) in odd.iter().enumerate() {
                    for wrap in [false, true] {
                        let other = odd[(at + place) % odd.len()];
                        let value = |n: usize| match n {
                            _ if n == place => x,
                            _ if n == place + 9 && size == 64 => other,
                            _ => vals.seq(&[vals.int(i32::try_from(n * 37 % 61).unwrap_or(0))]),
                        };
                        let all: Vec<Val> = (0..size).map(|n| if wrap { vals.sorted_set(&[value(n)]) } else { value(n) }).collect();
                        let (mut sorted, mut inserted) = (all.clone(), all);
                        let (one_way, other_way) = (vals.sort(&mut sorted), vals.insert_each(&mut inserted));
                        assert_eq!(one_way.is_ok(), other_way.is_ok(), "{size} {place} {at} {wrap}");
                        if one_way.is_ok() {
                            assert_eq!(sorted, inserted, "{size} {place} {at} {wrap}");
                            fine += 1;
                        } else {
                            failed += 1;
                        }
                    }
                }
            }
        }
        assert!(fine > 300 && failed > 300, "{fine} {failed}");
    }

    /// Functions whose values fit can all be compared, and those that aren't sure to be are sorted as TLC does it.
    #[test]
    fn functions_that_fit_can_be_compared() {
        let vals = Values::new();
        let [a, b, c] = ["a", "b", "c"].map(|name| vals.str(name));
        let (one, model) = (vals.int(1), vals.model("m"));
        let field = |n: usize| {
            let small = vals.int(i32::try_from(n * 37 % 11).unwrap_or(0));
            [small, model, vals.seq(&[small]), vals.seq(&[a]), a, vals.sorted_set(&[small]), vals.sorted_set(&[model])][n % 7]
        };
        let doms: [&[Val]; 10] = [
            &[a],
            &[b],
            &[a, b],
            &[a, c],
            &[model, a],
            &[model, vals.model("n")],
            &[model],
            &[one, vals.int(3)],
            &[vals.int(0)],
            &[model, a, b],
        ];
        let (mut fit, mut failed) = (0, 0);
        for seed in 0..20_000_usize {
            // Few kinds of fields and of names in each, or hardly any would fit.
            let pick = |n: usize, of: usize| (seed / 7 + n * (seed % 13 + 1)) * 31 % 101 % of;
            let (kinds, names, first) = (seed % 3 + 1, seed / 3 % 6 + 1, seed / 18 % 10);
            let all: Vec<Val> = (0..17 + seed % 20)
                .map(|n| {
                    let dom = doms[(first + pick(n, names)) % 10];
                    let values = |at: usize| field(seed % 7 + 7 * (n + at) + pick(n + at, kinds));
                    vals.fun(vals.set(&mut dom.to_vec()).unwrap_or(EMPTY_SET), &(0..dom.len()).map(values).collect::<Vec<_>>())
                })
                .collect();
            if vals.functions_fit(&all) {
                fit += 1;
                for (&x, &y) in all.iter().zip(all.iter().rev()).chain(all.iter().zip(&all[1..])) {
                    assert!(vals.cmp(x, y).is_ok() && vals.cmp(y, x).is_ok(), "{} {}", vals.show(x), vals.show(y));
                }
            }
            let (mut sorted, mut inserted) = (all.clone(), all);
            let (one_way, other_way) = (vals.sort(&mut sorted), vals.insert_each(&mut inserted));
            assert_eq!(one_way.is_ok(), other_way.is_ok(), "{seed}");
            if one_way.is_ok() {
                assert_eq!(sorted, inserted, "{seed}");
            } else {
                failed += 1;
            }
        }
        assert!(fit > 1000 && failed > 1000, "{fit} {failed}");
    }

    /// Name, value, name, value, as TLC has it: a set of both kinds may be in another order if all the names came first,
    /// and the last two would differ where TLC fails.
    #[test]
    fn records_are_compared_name_by_name_each_with_its_value() -> Out<()> {
        let vals = Values::new();
        let [a, b, c, x] = ["a", "b", "c", "x"].map(|name| vals.str(name));
        let record = |names: [Val; 2], of: [Val; 2]| vals.fun(vals.sorted_set(&names), &of);
        let (one, two) = (vals.int(1), vals.int(2));
        assert_eq!(vals.cmp(record([a, b], [two, one]), record([a, c], [one, one]))?, Ordering::Greater);
        assert!(vals.eq(record([a, b], [one, one]), record([a, c], [x, one])).is_err());
        Ok(())
    }

    /// The shapes that a thread remembers are each of one value: with more values than it has room for, and with other
    /// [`Values`], whose numbers are the same.
    #[test]
    fn shapes_are_of_the_value_they_are_asked_for() {
        // Few values are still remembered when the next `Values` asks; many take each other's places.
        for (many, swapped) in [(100, false), (100, true), (5000, false), (5000, true)] {
            let vals = Values::new();
            let of_one = |v: Val| vals.sorted_set(&[vals.seq(&[v])]);
            let (numbers, texts) = (of_one(vals.int(-1)), of_one(vals.str("-")));
            let (first, second) = if swapped { (texts, numbers) } else { (numbers, texts) };
            let names: Vec<Val> = (0..many).map(|n| vals.str(&n.to_string())).collect();
            let made = |numbers: bool| -> Vec<Val> {
                (0..many).zip(&names).map(|(n, &name)| vals.seq(&[if numbers { vals.int(n) } else { name }])).collect()
            };
            let (like_first, like_second) = (made(!swapped), made(swapped));
            for _ in 0..2 {
                for (n, (x, y)) in like_first.iter().zip(&like_second).enumerate() {
                    assert!(vals.fits(first, *x) && vals.fits(second, *y), "{many} {n}");
                    assert!(!vals.fits(second, *x) && !vals.fits(first, *y), "{many} {n}");
                }
            }
        }
    }

    /// Values that differ in kind only far down don't fit.
    #[test]
    fn shapes_end_at_a_depth() {
        let vals = Values::new();
        let (mut number, mut text) = (vals.int(1), vals.str("a"));
        for depth in 1..24 {
            (number, text) = (vals.seq(&[number]), vals.seq(&[text]));
            let set = vals.sorted_set(&[number]);
            assert!(!vals.fits(set, text) && vals.contains(set, text).is_err(), "{depth}");
            assert!(!vals.fits(set, vals.seq(&[number])), "{depth}");
            assert_eq!(vals.fits(set, number), depth < 9, "{depth}");
        }
    }

    #[test]
    fn subsets_are_listed_in_the_order_of_sets() -> Out<()> {
        let vals = Values::new();
        let of = [vals.seq(&[vals.int(2)]), vals.seq(&[]), vals.seq(&[vals.int(1), vals.int(1)]), vals.seq(&[vals.int(1)])];
        for size in 0..=of.len() {
            let set = vals.set(&mut of[..size].to_vec())?;
            let all = vals.elems(vals.sym(&Sym::Subsets(set)))?;
            assert_eq!(all.len(), 1 << size);
            for two in all.windows(2) {
                assert_eq!(vals.cmp(two[0], two[1])?, Ordering::Less);
            }
        }
        Ok(())
    }
}
