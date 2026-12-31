//! The states found so far. A state is a row of values, one per variable. They are put together a few at a
//! time: rows of up to four are numbered, and where there are more than four rows, so are rows of those
//! numbers, up to four numbers in all. These are the state's key. States that share most of their values
//! share most of their rows, so one takes a few dozen bytes however many variables there are, and two states
//! are the same exactly when their keys are: no state is taken for another, as may happen with a hash.
//!
//! The table that finds a state by its key is open, and threads read and fill it without a lock. It grows
//! between batches of states, when no thread is in it.

use crate::lexer::small;
use crate::table::{Index, Rows, hash};
use crate::value::Val;
use std::collections::HashMap;
use std::ops::Range;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::sync::{Mutex, PoisonError, RwLock, RwLockReadGuard};

const WIDTH: usize = 4;
/// The state that an initial state came from.
pub(crate) const NONE: u32 = u32::MAX;

/// What a state is known by.
pub(crate) type Key = [u32; WIDTH];

pub(crate) struct States {
    vars: usize,
    threads: usize,
    /// The variables in each row, and the place of each variable: its row times four, and where in that.
    order: Vec<Vec<u32>>,
    places: Vec<u32>,
    /// The rows that each part of the key is made of.
    parts: [Range<usize>; WIDTH],
    rows: Rows<WIDTH>,
    rows_at: Index,
    /// A state's key, and the state it was reached from.
    all: Rows<5>,
    /// The states' views, if the spec has one: states with one view are one.
    views: Option<Rows<1>>,
    keys: RwLock<Keys>,
    /// The states that are in the table, and those that threads have asked for room for.
    taken: AtomicU64,
    /// Held while a state and its view are put in place, so that both have one number.
    one_by_one: Mutex<()>,
    /// The numbers that no state got.
    holes: AtomicU32,
}

/// Numbers that one thread gives its new states: states found one after the other are alike, and a thread
/// that reads them later reads alike states one after the other.
#[derive(Default)]
pub(crate) struct Block {
    next: u32,
    end: u32,
    /// The blocks that were taken, each from its first number to after its last.
    pub(crate) taken: Vec<(u32, u32)>,
}

/// How many numbers a thread takes at a time: at first, and at most.
const FIRST: u32 = 1 << 3;
const BLOCK: u32 = 1 << 8;

/// How many states a bucket has room for: as many as make it one line of the processor's cache.
const PLACES: usize = 12;
/// How many places a word of tags is for, and the bits of each tag.
const LANES: usize = PLACES / 2;
const TAG: u32 = 10;
/// How many places of a bucket are taken when the table is as full as it gets, on average.
const TAKEN: u64 = 10;
/// How many states are put back at once when the table grows, and for how many each thread is started.
const TOGETHER: u32 = 1 << 7;
const MANY: u32 = 1 << 15;

/// An open table of buckets. A state is in the bucket that its hash says or, where that is full, in the first after it that
/// isn't. Places are taken from the first on and are never freed, so what isn't before a free place isn't there.
pub(crate) struct Keys {
    all: Vec<Bucket>,
}

/// A few bits of the hash of each state, by which most others are passed over, and the numbers of the states, plus one.
/// A tag of 0 is a free place. A number of 0 beside a tag is of a state that a thread has just found and is still putting in place.
#[derive(Default)]
#[repr(align(64))]
struct Bucket {
    tags: [AtomicU64; 2],
    numbers: [AtomicU32; PLACES],
}

/// A one in each place of a word of tags.
const ONES: u64 = {
    let (mut ones, mut lane) = (0, 0);
    while lane < LANES {
        ones |= 1 << (lane * TAG as usize);
        lane += 1;
    }
    ones
};

/// The places in a word of tags that have this one, from the first on.
fn lanes(word: u64, tag: u64) -> impl Iterator<Item = usize> {
    const LOW: u64 = ONES * ((1 << (TAG - 1)) - 1);
    let other = word ^ (tag * ONES);
    // The high bit of each place where `other` is 0: no carry goes from one place to the next.
    let mut same = !(((other & LOW) + LOW) | other) & (ONES << (TAG - 1));
    std::iter::from_fn(move || {
        let at = (same != 0).then(|| (same.trailing_zeros() / TAG) as usize);
        same &= same.wrapping_sub(1);
        at
    })
}

/// The tag of a state with this hash, which is never 0.
fn tag(hash: u64) -> u64 {
    (hash & ((1 << TAG) - 1)).max(1)
}

/// The rows of one state, kept to find those of the states after it faster.
#[derive(Default, Clone)]
pub(crate) struct Path {
    /// The numbers of the rows of values.
    pub(crate) rows: Vec<u32>,
    /// For each part of the key with more than four rows, the numbers of the rows of those, then the numbers of the rows
    /// of these, until there are no more than four.
    above: [Vec<Vec<u32>>; WIDTH],
    pub(crate) key: Key,
}

/// The rows a thread asked for lately, by hash, with their numbers.
pub(crate) struct Lately {
    rows: Vec<([u32; WIDTH], u32)>,
}

const NEAR: usize = 1 << 16;

impl Lately {
    pub(crate) fn new() -> Self {
        // No row has this number.
        Self { rows: vec![([0; WIDTH], NONE); NEAR] }
    }
}

impl Keys {
    fn new(size: usize) -> Self {
        Self { all: (0..size).map(|_| Bucket::default()).collect() }
    }

    /// The bucket that a state with this hash goes to first.
    fn bucket(&self, hash: u64) -> usize {
        (hash >> 32) as usize & (self.all.len() - 1)
    }

    /// Whether so many states leave enough places free.
    fn has_room(&self, need: u64) -> bool {
        need <= self.all.len() as u64 * TAKEN
    }

    /// Reads something of the bucket that a state with this hash goes to first.
    fn first(&self, hash: u64) -> u64 {
        self.all[self.bucket(hash)].tags[0].load(Ordering::Relaxed)
    }

    /// Puts a state that isn't there in its place.
    fn put(&self, n: u32, hash: u64) {
        let mut at = self.bucket(hash);
        loop {
            let bucket = &self.all[at];
            for (word, numbers) in bucket.tags.iter().zip(bucket.numbers.as_chunks::<LANES>().0) {
                let mut is = word.load(Ordering::Relaxed);
                while let Some(free) = lanes(is, 0).next() {
                    match word.compare_exchange(is, is | tag(hash) << (free * TAG as usize), Ordering::Relaxed, Ordering::Relaxed) {
                        Ok(_) => return numbers[free].store(n + 1, Ordering::Release),
                        Err(other) => is = other,
                    }
                }
            }
            at = (at + 1) & (self.all.len() - 1);
        }
    }
}

fn hash_of(key: &Key, view: Option<Val>) -> u64 {
    view.map_or_else(|| hash(3, *key), |v| hash(3, [v.0]))
}

impl States {
    /// An empty store. The variables are put in rows in this order: first those that change most, and those
    /// that change together next to each other. The table grows on so many threads.
    pub(crate) fn new(order: &[u32], view: bool, threads: usize) -> Self {
        let vars = order.len();
        let mut rows: Vec<Vec<u32>> = Vec::new();
        if vars <= WIDTH * WIDTH {
            // Each row is a part of the key. Those that change most are in the smaller ones.
            let mut left = order;
            for part in 0..WIDTH {
                let (row, more) = left.split_at(left.len() / (WIDTH - part));
                rows.push(row.to_vec());
                left = more;
            }
            rows.retain(|r| !r.is_empty());
        } else {
            rows.extend(order.chunks(WIDTH).map(<[u32]>::to_vec));
        }
        let mut from = 0;
        let parts = std::array::from_fn(|part| {
            let to = from + (rows.len() - from) / (WIDTH - part);
            std::mem::replace(&mut from, to)..to
        });
        let mut places = vec![0; vars];
        for (r, row) in rows.iter().enumerate() {
            for (i, &var) in row.iter().enumerate() {
                places[var as usize] = small(r * WIDTH + i);
            }
        }
        Self {
            vars,
            threads,
            order: rows,
            places,
            parts,
            rows: Rows::new(),
            rows_at: Index::new(),
            all: Rows::of(NONE),
            views: view.then(Rows::new),
            keys: RwLock::new(Keys::new(1 << 8)),
            taken: AtomicU64::new(0),
            one_by_one: Mutex::new(()),
            holes: AtomicU32::new(0),
        }
    }

    /// The place of each variable: its row, times four, and where it is in that.
    pub(crate) fn places(&self) -> &[u32] {
        &self.places
    }

    pub(crate) fn len(&self) -> u32 {
        self.all.len()
    }

    /// How many states there are.
    pub(crate) fn count(&self) -> u32 {
        self.all.len() - self.holes.load(Ordering::Relaxed)
    }

    /// Whether no state got the number `n`, or none yet.
    pub(crate) fn hole(&self, n: u32) -> bool {
        self.all.is_new(n)
    }

    /// Gives up the numbers of a block that weren't used.
    pub(crate) fn close(&self, block: &mut Block) {
        if block.next < block.end {
            if let Some(last) = block.taken.last_mut() {
                last.1 = block.next;
            }
            // Without this, a search with many small levels would leave most of its numbers unused.
            if !self.all.give_back(block.next, block.end) {
                self.holes.fetch_add(block.end - block.next, Ordering::Relaxed);
                for n in block.next..block.end {
                    self.all.put(n, [NONE; WIDTH + 1]);
                }
            }
        }
        block.next = block.end;
    }

    /// The key of a state.
    pub(crate) fn key(&self, lately: &mut Lately, vals: &[Val]) -> Key {
        let rows: Vec<u32> = (0..self.order.len()).map(|r| self.row_of(lately, r, vals)).collect();
        std::array::from_fn(|i| self.part(lately, &rows[self.parts[i].clone()], &[], &[]))
    }

    /// The key of the state that `near` is of with other rows in some places, each with its place.
    pub(crate) fn key_near(&self, lately: &mut Lately, near: &Path, new: &[(u32, u32)]) -> Key {
        let mut key = near.key;
        if self.order.len() <= WIDTH {
            for &(at, row) in new {
                // As many rows as parts, or the first parts have none.
                key[at as usize + WIDTH - self.order.len()] = row;
            }
            return key;
        }
        for (i, part) in self.parts.iter().enumerate() {
            if !new.iter().any(|&(at, _)| part.contains(&(at as usize))) {
                continue;
            }
            let put = |rows: &mut [u32]| {
                for &(at, row) in new {
                    if part.contains(&(at as usize)) {
                        rows[at as usize - part.start] = row;
                    }
                }
            };
            if part.len() <= WIDTH {
                let mut four = [0; WIDTH];
                four[..part.len()].copy_from_slice(&near.rows[part.clone()]);
                put(&mut four);
                key[i] = if part.len() == 1 { four[0] } else { self.row(lately, four) };
            } else {
                let near_rows = &near.rows[part.clone()];
                let (mut few, mut many) = ([0; WIDTH * WIDTH], Vec::new());
                let rows = if let Some(few) = few.get_mut(..part.len()) {
                    few
                } else {
                    many.resize(part.len(), 0);
                    &mut many[..]
                };
                rows.copy_from_slice(near_rows);
                put(rows);
                key[i] = self.part(lately, rows, near_rows, &near.above[i]);
            }
        }
        key
    }

    /// The number that stands for these rows of values: `near` are those of a state whose rows of rows are `above`.
    fn part(&self, lately: &mut Lately, rows: &[u32], near: &[u32], above: &[Vec<u32>]) -> u32 {
        let four = |rows: &[u32]| std::array::from_fn(|i| rows.get(i).copied().unwrap_or(0));
        match rows.len() {
            0 => 0,
            1 => rows[0],
            2..=WIDTH => self.row(lately, four(rows)),
            _ => {
                let known = above.first().map_or(&[][..], Vec::as_slice);
                let mut had = near.chunks(WIDTH).zip(known);
                let up = rows.chunks(WIDTH).map(|rows| match had.next() {
                    Some((same, &row)) if same == rows => row,
                    _ => self.row(lately, four(rows)),
                });
                // Most often these are the last: nothing is put aside for a step then.
                if rows.len() <= WIDTH * WIDTH {
                    let mut last = [0; WIDTH];
                    last.iter_mut().zip(up).for_each(|(to, row)| *to = row);
                    return self.row(lately, last);
                }
                let up: Vec<u32> = up.collect();
                self.part(lately, &up, known, above.get(1..).unwrap_or(&[]))
            }
        }
    }

    /// The number of the row at `at` in the state `vals`. A value alone in its row stands for itself.
    pub(crate) fn row_of(&self, lately: &mut Lately, at: usize, vals: &[Val]) -> u32 {
        let order = &self.order[at];
        self.in_place(lately, at, std::array::from_fn(|i| order.get(i).map_or(0, |&v| vals[v as usize].0)))
    }

    /// The number of the row with these values at `at`.
    pub(crate) fn in_place(&self, lately: &mut Lately, at: usize, row: [u32; WIDTH]) -> u32 {
        if self.order[at].len() == 1 { row[0] } else { self.row(lately, row) }
    }

    /// Puts the values of the row with the number `row`, which is at `at`, in the state `vals`.
    pub(crate) fn put_row(&self, at: u32, row: u32, vals: &mut [Val]) {
        for (&var, val) in self.order[at as usize].iter().zip(self.in_row(at, row)) {
            vals[var as usize] = Val(val);
        }
    }

    /// What is in the row with the number `row` at `at`.
    pub(crate) fn in_row(&self, at: u32, row: u32) -> [u32; WIDTH] {
        if self.order[at as usize].len() == 1 { [row, 0, 0, 0] } else { self.rows.get(row) }
    }

    #[expect(clippy::cast_possible_truncation, reason = "any bits of a hash do")]
    fn row(&self, lately: &mut Lately, row: [u32; WIDTH]) -> u32 {
        let hash = hash(1, row);
        let known = &mut lately.rows[hash as usize % NEAR];
        if known.0 == row && known.1 != NONE {
            return known.1;
        }
        let n = match self.rows_at.find_or_add(hash, |n| self.rows.get(n) == row) {
            Ok(n) => n,
            Err(gap) => gap.fill(self.rows.push(row)),
        };
        *known = (row, n);
        n
    }

    /// The table, with room for `more` of them until [`States::done`].
    pub(crate) fn room(&self, more: usize) -> RwLockReadGuard<'_, Keys> {
        let need = self.taken.fetch_add(more as u64, Ordering::Relaxed) + more as u64;
        loop {
            let keys = self.keys.read().unwrap_or_else(PoisonError::into_inner);
            if keys.has_room(need) {
                return keys;
            }
            drop(keys);
            self.grow(need);
        }
    }

    /// Says how many of the keys that there was to be room for were there already.
    pub(crate) fn done(&self, known: usize) {
        self.taken.fetch_sub(known as u64, Ordering::Relaxed);
    }

    #[cold]
    fn grow(&self, need: u64) {
        let mut keys = self.keys.write().unwrap_or_else(PoisonError::into_inner);
        if keys.has_room(need) {
            return;
        }
        let mut size = keys.all.len();
        while size as u64 * TAKEN < need {
            size *= 2;
        }
        // The old one goes first: the two would take half as much memory again.
        keys.all = Vec::new();
        *keys = Keys::new(size);
        // No thread adds states meanwhile: each number has its state or is a hole.
        let (len, keys) = (self.all.len(), &*keys);
        let threads = small(self.threads).min(len / MANY).max(1);
        if threads == 1 {
            return self.put_back(keys, 0..len);
        }
        std::thread::scope(|s| {
            for from in (0..len).step_by(len.div_ceil(threads) as usize) {
                s.spawn(move || self.put_back(keys, from..len.min(from + len.div_ceil(threads))));
            }
        });
    }

    /// Puts these states in a table that they aren't in.
    fn put_back(&self, keys: &Keys, states: Range<u32>) {
        let mut some = Vec::new();
        for from in states.clone().step_by(TOGETHER as usize) {
            some.clear();
            some.extend((from..states.end.min(from + TOGETHER)).filter(|&n| !self.hole(n)).map(|n| {
                let view = self.views.as_ref().map(|views| Val(views.get(n)[0]));
                (n, hash_of(&self.key_of(n), view))
            }));
            // As in [`States::touch`].
            std::hint::black_box(some.iter().fold(0, |seen, &(_, hash)| seen ^ keys.first(hash)));
            for &(n, hash) in &some {
                keys.put(n, hash);
            }
        }
    }

    /// The key of the state `n`.
    fn key_of(&self, n: u32) -> Key {
        let all = self.all.get(n);
        std::array::from_fn(|i| all[i])
    }

    /// Reads what [`States::add_hashed`] will for these keys, all at once: the processor fetches many from memory
    /// at a time, where one after the other would wait for each. Their hashes are put in `hashes`.
    pub(crate) fn touch(&self, keys: &Keys, all: &[Key], hashes: &mut Vec<u64>) -> u64 {
        let mut seen = 0;
        hashes.clear();
        hashes.extend(all.iter().map(|key| hash_of(key, None)));
        for &hash in &*hashes {
            seen ^= keys.first(hash);
        }
        for &hash in &*hashes {
            let bucket = &keys.all[keys.bucket(hash)];
            for (word, numbers) in bucket.tags.iter().zip(bucket.numbers.as_chunks::<LANES>().0) {
                if let Some(lane) = lanes(word.load(Ordering::Relaxed), tag(hash)).next() {
                    let number = numbers[lane].load(Ordering::Acquire);
                    if number != 0 {
                        seen ^= u64::from(self.all.get(number - 1)[0]);
                    }
                    break;
                }
            }
        }
        seen
    }

    /// Adds the state with this key, which was reached from the state `from`: its number, and whether it is
    /// new. With a `view`, two states are the same when that is.
    pub(crate) fn add(&self, keys: &Keys, key: Key, from: u32, view: Option<Val>, block: Option<&mut Block>) -> (u32, bool) {
        self.add_hashed(keys, (key, hash_of(&key, view)), from, view, block)
    }

    /// The same for a key with its hash, which [`States::touch`] gives for one without a `view`.
    pub(crate) fn add_hashed(
        &self,
        keys: &Keys,
        (key, hash): (Key, u64),
        from: u32,
        view: Option<Val>,
        block: Option<&mut Block>,
    ) -> (u32, bool) {
        let tag = tag(hash);
        let mut at = keys.bucket(hash);
        loop {
            let bucket = &keys.all[at];
            for (word, numbers) in bucket.tags.iter().zip(bucket.numbers.as_chunks::<LANES>().0) {
                let mut is = word.load(Ordering::Acquire);
                loop {
                    for lane in lanes(is, tag) {
                        let mut number = numbers[lane].load(Ordering::Acquire);
                        while number == 0 {
                            std::hint::spin_loop();
                            number = numbers[lane].load(Ordering::Acquire);
                        }
                        let n = number - 1;
                        let same = match (&self.views, view) {
                            (Some(views), Some(view)) => views.get(n) == [view.0],
                            _ => self.key_of(n) == key,
                        };
                        if same {
                            return (n, false);
                        }
                    }
                    let Some(free) = lanes(is, 0).next() else { break };
                    let with = is | tag << (free * TAG as usize);
                    match word.compare_exchange(is, with, Ordering::AcqRel, Ordering::Acquire) {
                        Ok(_) => {
                            let n = self.number(key, from, view, block);
                            numbers[free].store(n + 1, Ordering::Release);
                            return (n, true);
                        }
                        // Another thread took the place, maybe for the same state.
                        Err(other) => is = other,
                    }
                }
            }
            at = (at + 1) & (keys.all.len() - 1);
        }
    }

    /// Puts a new state in place: its number.
    fn number(&self, [a, b, c, d]: Key, from: u32, view: Option<Val>, block: Option<&mut Block>) -> u32 {
        // Views first: a state that is in `all` has one.
        if let (Some(views), Some(view)) = (&self.views, view) {
            // The two are numbered together.
            let _one = self.one_by_one.lock().unwrap_or_else(PoisonError::into_inner);
            views.push([view.0]);
            return self.all.push([a, b, c, d, from]);
        }
        let Some(block) = block else { return self.all.push([a, b, c, d, from]) };
        if block.next == block.end {
            // Small ones first: a level of few states leaves few numbers unused.
            let size = (FIRST << block.taken.len().min(8)).min(BLOCK);
            block.next = self.all.take(size);
            block.end = block.next + size;
            block.taken.push((block.next, block.end));
        }
        block.next += 1;
        self.all.put(block.next - 1, [a, b, c, d, from]);
        block.next - 1
    }

    /// The numbers of the states by their views, if the spec has one.
    pub(crate) fn by_view(&self) -> Option<HashMap<Val, u32>> {
        let views = self.views.as_ref()?;
        Some((0..self.len()).map(|n| (Val(views.get(n)[0]), n)).collect())
    }

    /// Puts the state `n` in `vals`, and its rows in `path`.
    pub(crate) fn get(&self, n: u32, vals: &mut Vec<Val>, path: &mut Path) {
        path.key = self.key_of(n);
        path.rows.clear();
        for (i, part) in self.parts.iter().enumerate() {
            let above = &mut path.above[i];
            let end = path.rows.len() + part.len();
            match part.len() {
                0 => {}
                1 => path.rows.push(path.key[i]),
                2..=WIDTH => path.rows.extend(self.rows.get(path.key[i])),
                len => {
                    let counts: Vec<usize> =
                        std::iter::successors(Some(len.div_ceil(WIDTH)), |n| (*n > WIDTH).then(|| n.div_ceil(WIDTH))).collect();
                    above.resize_with(counts.len(), Vec::new);
                    let mut over = vec![path.key[i]];
                    for (rows, count) in above.iter_mut().zip(counts).rev() {
                        rows.clear();
                        for &row in &over {
                            rows.extend(self.rows.get(row));
                        }
                        rows.truncate(count);
                        over.clone_from(rows);
                    }
                    for &row in &over {
                        path.rows.extend(self.rows.get(row));
                    }
                }
            }
            path.rows.truncate(end);
        }
        vals.resize(self.vars, Val(0));
        for (at, &row) in (0..).zip(&path.rows) {
            self.put_row(at, row, vals);
        }
    }

    /// The same for a `vals` and a `path` that no one else writes to: what the state shares with the one
    /// they held before stays as it is. States that were found one after the other share most.
    pub(crate) fn get_near(&self, n: u32, vals: &mut Vec<Val>, path: &mut Path) {
        if vals.len() != self.vars || path.rows.len() != self.order.len() {
            return self.get(n, vals, path);
        }
        let key = self.key_of(n);
        for (i, part) in self.parts.iter().enumerate() {
            if key[i] == path.key[i] {
                continue;
            }
            match part.len() {
                0 => {}
                1 => self.near_row(part.start, key[i], vals, path),
                2..=WIDTH => {
                    let rows = self.rows.get(key[i]);
                    for (j, at) in part.clone().enumerate() {
                        self.near_row(at, rows[j], vals, path);
                    }
                }
                _ => {
                    let top = path.above[i].len();
                    for (j, row) in self.rows.get(key[i]).into_iter().enumerate() {
                        self.near_above(i, top, j, row, vals, path);
                    }
                }
            }
        }
        path.key = key;
    }

    /// Puts what is under the number `row`, the one at `at` in part `i` so many levels above the rows of values.
    fn near_above(&self, i: usize, level: usize, at: usize, row: u32, vals: &mut [Val], path: &mut Path) {
        let part = &self.parts[i];
        let Some(below) = level.checked_sub(1) else {
            return if at < part.len() {
                self.near_row(part.start + at, row, vals, path);
            };
        };
        match path.above[i][below].get_mut(at) {
            Some(had) if *had != row => *had = row,
            _ => return,
        }
        for (j, row) in self.rows.get(row).into_iter().enumerate() {
            self.near_above(i, below, at * WIDTH + j, row, vals, path);
        }
    }

    fn near_row(&self, at: usize, row: u32, vals: &mut [Val], path: &mut Path) {
        if path.rows[at] != row {
            path.rows[at] = row;
            self.put_row(small(at), row, vals);
        }
    }

    /// The states from an initial one to `n`.
    pub(crate) fn trace(&self, n: u32) -> Vec<u32> {
        let mut all = vec![n];
        let mut at = n;
        loop {
            at = self.all.get(at)[WIDTH];
            if at == NONE {
                break;
            }
            all.push(at);
        }
        all.reverse();
        all
    }

    pub(crate) fn state(&self, n: u32) -> Vec<Val> {
        let mut vals = Vec::new();
        self.get(n, &mut vals, &mut Path::default());
        vals
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::small;

    fn add(s: &States, key: Key, from: u32, view: Option<Val>) -> (u32, bool) {
        let keys = s.room(1);
        let (n, new) = s.add(&keys, key, from, view, None);
        s.done(usize::from(!new));
        (n, new)
    }

    /// Every depth of rows, full and not, and variables in another order: a state is read back as it was put
    /// in, whatever state it was near, and one that differs in any single variable is another.
    #[test]
    fn a_state_has_one_number_and_is_read_back() {
        for vars in (1..=20).chain([31, 32, 33, 63, 64, 65, 80, 81, 127, 128, 129, 255, 256, 257, 300, 1023, 1025]) {
            let s = States::new(&(0..small(vars)).rev().collect::<Vec<_>>(), false, 1);
            let lately = &mut Lately::new();
            let base: Vec<Val> = (0..vars).map(|i| Val(small(i) * 7 + 1)).collect();
            let mut all = vec![base.clone()];
            // Of many variables, some in each part of the key.
            for i in (0..vars).filter(|i| i % vars.div_ceil(130) == 0 || i + 1 == vars) {
                let mut v = base.clone();
                v[i] = Val(5);
                all.push(v);
            }
            let (mut read, mut near) = (Vec::new(), Path::default());
            for (i, v) in all.iter().enumerate() {
                let from = if i == 0 { NONE } else { small(i) - 1 };
                let key = s.key(lately, v);
                if i > 0 {
                    let new = |r: usize| (small(r), s.row_of(&mut Lately::new(), r, v));
                    let new: Vec<_> = (0..s.order.len()).map(new).filter(|&(r, row)| near.rows[r as usize] != row).collect();
                    assert_eq!(s.key_near(lately, &near, &new), key, "{vars} variables");
                }
                assert_eq!(add(&s, key, from, None), (small(i), true), "{vars} variables");
                // What is shared with the state before it stays.
                if i % 2 == 0 {
                    s.get(small(i), &mut read, &mut near);
                } else {
                    s.get_near(small(i), &mut read, &mut near);
                }
                assert_eq!(read, *v, "{vars} variables");
                let mut anew = Path::default();
                s.get(small(i), &mut Vec::new(), &mut anew);
                assert_eq!((&near.rows, &near.above, near.key), (&anew.rows, &anew.above, anew.key), "{vars} variables");
            }
            for (i, v) in all.iter().enumerate() {
                assert_eq!(add(&s, s.key(lately, v), NONE, None), (small(i), false));
            }
            let last = small(all.len()) - 1;
            assert_eq!(s.trace(last), (0..=last).collect::<Vec<_>>());
        }
    }

    #[test]
    fn states_with_one_view_are_one() {
        let s = States::new(&[0, 1], true, 1);
        let lately = &mut Lately::new();
        assert_eq!(add(&s, s.key(lately, &[Val(1), Val(3)]), NONE, Some(Val(0))), (0, true));
        assert_eq!(add(&s, s.key(lately, &[Val(1), Val(5)]), 0, Some(Val(0))), (0, false));
        assert_eq!(add(&s, s.key(lately, &[Val(3), Val(3)]), 0, Some(Val(3))), (1, true));
        assert_eq!(s.state(0), [Val(1), Val(3)]);
    }

    #[test]
    fn numbers_that_no_state_got_are_not_counted() {
        let s = States::new(&[0], false, 1);
        let (mut a, mut b, mut lately) = (Block::default(), Block::default(), Lately::new());
        let mut add = |v: u32, block: &mut Block| {
            let key = s.key(&mut lately, &[Val(v)]);
            s.add(&s.room(1), key, NONE, None, Some(block)).0
        };
        let first = [add(1, &mut a), add(2, &mut b), add(3, &mut a)];
        // The numbers of `a` go before those of `b`, so what it leaves can't be given back.
        s.close(&mut a);
        s.close(&mut b);
        assert_eq!(first, [0, FIRST, 1]);
        assert_eq!((s.len(), s.count()), (FIRST + 1, 3));
        assert_eq!((0..s.len()).filter(|&n| !s.hole(n)).collect::<Vec<_>>(), [0, 1, FIRST]);
        assert_eq!((a.taken, b.taken), (vec![(0, 2)], vec![(FIRST, FIRST + 1)]));
    }

    /// A tag is found in each place that has it, and in no other, whatever is beside it.
    #[test]
    fn a_tag_is_found_where_it_is() {
        let most = (1 << TAG) - 1;
        let tags = [0, 1, 2, 3, 1 << (TAG - 1), most - 1, most];
        for seed in 0..2_000 {
            let word: [u64; LANES] = std::array::from_fn(|i| tags[(hash(seed, [small(i)]) >> 32) as usize % tags.len()]);
            let packed = word.iter().rev().fold(0, |all, tag| all << TAG | tag);
            for tag in tags {
                let there: Vec<usize> = (0..LANES).filter(|&i| word[i] == tag).collect();
                assert_eq!(lanes(packed, tag).collect::<Vec<_>>(), there, "{tag} in {word:?}");
            }
        }
    }

    /// A table that is made larger has each state again, on one thread and on several, while some numbers have no state yet
    /// and others never get one; with views, by their views.
    #[test]
    fn a_table_that_grows_keeps_every_state() {
        for (threads, count) in [(1, 5_000), (4, 3 * MANY)] {
            for view in [false, true] {
                let s = States::new(&[0], view, threads);
                let of = |n: u32| ([n * 2 + 1, 0, 0, 0], view.then_some(Val(n * 2 + 3)));
                let mut blocks = [Block::default(), Block::default(), Block::default()];
                let numbers: Vec<u32> = (0..count)
                    .map(|n| {
                        if n == count / 2 {
                            s.close(&mut blocks[0]);
                        }
                        let (key, view) = of(n);
                        let (at, new) = s.add(&s.room(1), key, NONE, view, Some(&mut blocks[n as usize % 3]));
                        assert!(new, "{n} was not there");
                        at
                    })
                    .collect();
                for (n, &at) in (0..count).zip(&numbers) {
                    let (key, view) = of(n);
                    assert_eq!(s.add(&s.room(1), key, NONE, view, None), (at, false), "{threads} threads");
                    s.done(1);
                }
                let keys = s.keys.read().expect("no thread failed");
                let there = keys.all.iter().flat_map(|b| &b.numbers).filter(|n| n.load(Ordering::Relaxed) != 0).count();
                assert_eq!(there, count as usize);
            }
        }
    }

    /// States that all want to be in the last bucket go on from the first, and are found there.
    #[test]
    fn a_full_bucket_is_passed_on_from() {
        let s = States::new(&[0], false, 1);
        let keys = s.room(1);
        let hash = |n: u32| (keys.all.len() as u64 - 1) << 32 | u64::from(n % 3);
        for new in [true, false] {
            for n in 0..small(PLACES) * 3 {
                assert_eq!(s.add_hashed(&keys, ([n, 0, 0, 0], hash(n)), NONE, None, None), (n, new));
            }
        }
        let first = |at: usize| keys.all[at].numbers.each_ref().map(|n| n.load(Ordering::Relaxed));
        assert_eq!((first(keys.all.len() - 1)[0], first(0)[0]), (1, small(PLACES) + 1));
    }

    /// Threads that add the same states at once, while the table grows under them, agree on the numbers,
    /// and each state is there once.
    #[test]
    fn threads_agree_on_every_state() {
        const STATES: u32 = 30_000;
        let s = States::new(&[0, 1, 2, 3, 4], false, 4);
        let work = || {
            let mut lately = Lately::new();
            let mut numbers = Vec::new();
            for from in (0..STATES).step_by(50) {
                let all: Vec<Key> =
                    (from..from + 50).map(|n| s.key(&mut lately, &[1, n % 7, n % 11, 9, n].map(|v| Val(v * 2 + 1)))).collect();
                let keys = s.room(all.len());
                let added: Vec<_> = all.iter().map(|&k| s.add(&keys, k, NONE, None, None)).collect();
                s.done(added.iter().filter(|a| !a.1).count());
                numbers.extend(added.iter().map(|a| a.0));
            }
            numbers
        };
        let all: Vec<Vec<u32>> = std::thread::scope(|scope| {
            let threads: Vec<_> = (0..4).map(|_| scope.spawn(work)).collect();
            threads.into_iter().map(|t| t.join().expect("a thread that adds")).collect()
        });
        assert_eq!(s.len(), STATES);
        assert!(all.iter().all(|a| *a == all[0]));
        assert!((0..STATES).all(|n| s.state(all[0][n as usize])[4] == Val(n * 2 + 1)));
    }
}
