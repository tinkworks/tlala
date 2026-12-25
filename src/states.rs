//! The states found so far. A state is a row of values, one per variable. They are put together a few at a
//! time: rows of up to four are numbered, and where there are more than four rows, so are rows of those
//! numbers, up to four numbers in all. These are the state's key. States that share most of their values
//! share most of their rows, so one takes a few dozen bytes however many variables there are, and two states
//! are the same exactly when their keys are: no state is taken for another, as may happen with a hash.
//!
//! The table that finds a state by its key is open, and threads read and fill it without a lock. It grows
//! between batches of states, when no thread is in it.

use crate::lexer::small;
use crate::program::VARS;
use crate::table::{Index, Rows, hash};
use crate::value::Val;
use std::ops::Range;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, PoisonError, RwLock, RwLockReadGuard};

const WIDTH: usize = 4;
/// The state that an initial state came from.
pub(crate) const NONE: u32 = u32::MAX;
/// The most rows of values there can be.
pub(crate) const ROWS: usize = VARS / WIDTH;

/// What a state is known by.
pub(crate) type Key = [u32; WIDTH];

pub(crate) struct States {
    vars: usize,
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
}

/// An open table: the hash of a key in the high half, and the number of its state in the low one, plus one.
/// 0 is a free place.
pub(crate) struct Keys {
    all: Vec<AtomicU64>,
}

/// Stands for the number of a state that a thread has just found and is still putting in place.
const SOON: u64 = 0xFFFF_FFFF;

/// The rows of one state, kept to find those of the states after it faster.
#[derive(Default, Clone)]
pub(crate) struct Path {
    /// The numbers of the rows of values.
    pub(crate) rows: Vec<u32>,
    /// For each part of the key with more than four rows, the numbers of the rows of those.
    above: [Vec<u32>; WIDTH],
    pub(crate) key: Key,
}

/// The rows a thread asked for lately, by hash, with their numbers.
pub(crate) struct Lately {
    rows: Vec<([u32; WIDTH], u32)>,
}

const NEAR: usize = 1 << 13;

impl Lately {
    pub(crate) fn new() -> Self {
        // No row has this number.
        Self { rows: vec![([0; WIDTH], NONE); NEAR] }
    }
}

impl Keys {
    fn new(size: usize) -> Self {
        Self { all: (0..size).map(|_| AtomicU64::new(0)).collect() }
    }

    fn place(&self, tag: u64) -> usize {
        (tag >> 32) as usize & (self.all.len() - 1)
    }
}

fn tag(key: &Key, view: Option<Val>) -> u64 {
    let hash = view.map_or_else(|| hash(3, *key), |v| hash(3, [v.0]));
    hash & !SOON
}

impl States {
    /// An empty store. The variables are put in rows in this order: first those that change most, and those
    /// that change together next to each other.
    pub(crate) fn new(order: &[u32], view: bool) -> Self {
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
            order: rows,
            places,
            parts,
            rows: Rows::new(),
            rows_at: Index::new(),
            all: Rows::new(),
            views: view.then(Rows::new),
            keys: RwLock::new(Keys::new(1 << 12)),
            taken: AtomicU64::new(0),
            one_by_one: Mutex::new(()),
        }
    }

    /// The place of each variable: its row, times four, and where it is in that.
    pub(crate) fn places(&self) -> &[u32] {
        &self.places
    }

    pub(crate) fn len(&self) -> u32 {
        self.all.len()
    }

    /// The key of a state.
    pub(crate) fn key(&self, lately: &mut Lately, vals: &[Val]) -> Key {
        let rows: Vec<u32> = (0..self.order.len()).map(|r| self.row_of(lately, r, vals)).collect();
        std::array::from_fn(|i| self.part(lately, &rows[self.parts[i].clone()], u32::MAX, &[]))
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
        let mut rows = [0; ROWS];
        rows[..near.rows.len()].copy_from_slice(&near.rows);
        let mut changed = 0_u32;
        for &(at, row) in new {
            rows[at as usize] = row;
            changed |= 1 << at;
        }
        for (i, part) in self.parts.iter().enumerate() {
            let changed = changed >> part.start & ((1 << part.len()) - 1);
            if changed != 0 {
                key[i] = self.part(lately, &rows[part.clone()], changed, &near.above[i]);
            }
        }
        key
    }

    /// The number that stands for these rows of values, of which some have `changed`.
    fn part(&self, lately: &mut Lately, rows: &[u32], changed: u32, near: &[u32]) -> u32 {
        let four = |rows: &[u32]| std::array::from_fn(|i| rows.get(i).copied().unwrap_or(0));
        match rows.len() {
            0 => 0,
            1 => rows[0],
            2..=WIDTH => self.row(lately, four(rows)),
            _ => {
                let mut above = [0; WIDTH];
                for (i, rows) in rows.chunks(WIDTH).enumerate() {
                    above[i] = match near.get(i) {
                        Some(&row) if (changed >> (i * WIDTH)).trailing_zeros() >= 4 => row,
                        _ => self.row(lately, four(rows)),
                    };
                }
                self.row(lately, above)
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
            if need * 2 <= keys.all.len() as u64 {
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
        let mut old = self.keys.write().unwrap_or_else(PoisonError::into_inner);
        let mut size = old.all.len();
        if need * 2 <= size as u64 {
            return;
        }
        while (size as u64) < need * 4 {
            size *= 2;
        }
        let new = Keys::new(size);
        for slot in &old.all {
            let is = slot.load(Ordering::Relaxed);
            if is != 0 {
                let mut at = new.place(is);
                while new.all[at].load(Ordering::Relaxed) != 0 {
                    at = (at + 1) & (size - 1);
                }
                new.all[at].store(is, Ordering::Relaxed);
            }
        }
        *old = new;
    }

    /// Reads what [`States::add`] will for these keys, all at once: the processor fetches many from memory
    /// at a time, where one after the other would wait for each.
    pub(crate) fn touch(&self, keys: &Keys, all: &[Key]) -> u32 {
        let mut seen = 0;
        for key in all {
            #[expect(clippy::cast_possible_truncation, reason = "it is only read")]
            let is = keys.all[keys.place(tag(key, None))].load(Ordering::Relaxed) as u32;
            seen ^= is;
        }
        for key in all {
            let tag = tag(key, None);
            let is = keys.all[keys.place(tag)].load(Ordering::Acquire);
            if is & !SOON == tag && is & SOON != SOON && is != 0 {
                seen ^= self.all.get(small((is & SOON) as usize - 1))[0];
            }
        }
        seen
    }

    /// Adds the state with this key, which was reached from the state `from`: its number, and whether it is
    /// new. With a `view`, two states are the same when that is.
    #[expect(clippy::many_single_char_names, reason = "the four parts of a key")]
    pub(crate) fn add(&self, keys: &Keys, key: Key, from: u32, view: Option<Val>) -> (u32, bool) {
        let tag = tag(&key, view);
        let mut at = keys.place(tag);
        loop {
            let slot = &keys.all[at];
            let mut is = slot.load(Ordering::Acquire);
            if is == 0 {
                match slot.compare_exchange(0, tag | SOON, Ordering::AcqRel, Ordering::Acquire) {
                    Ok(_) => {
                        // Views first: a state that is in `all` has one.
                        let [a, b, c, d] = key;
                        let n = match (&self.views, view) {
                            (Some(views), Some(view)) => {
                                // The two are numbered together.
                                let _one = self.one_by_one.lock().unwrap_or_else(PoisonError::into_inner);
                                views.push([view.0]);
                                self.all.push([a, b, c, d, from])
                            }
                            _ => self.all.push([a, b, c, d, from]),
                        };
                        slot.store(tag | (u64::from(n) + 1), Ordering::Release);
                        return (n, true);
                    }
                    Err(other) => is = other,
                }
            }
            if is & !SOON == tag {
                while is & SOON == SOON {
                    std::hint::spin_loop();
                    is = slot.load(Ordering::Acquire);
                }
                let n = small((is & SOON) as usize - 1);
                let same = match (&self.views, view) {
                    (Some(views), Some(view)) => views.get(n) == [view.0],
                    _ => self.all.get(n)[..WIDTH] == key,
                };
                if same {
                    return (n, false);
                }
            }
            at = (at + 1) & (keys.all.len() - 1);
        }
    }

    /// Puts the state `n` in `vals`, and its rows in `path`.
    #[expect(clippy::many_single_char_names, reason = "the four parts of a key")]
    pub(crate) fn get(&self, n: u32, vals: &mut Vec<Val>, path: &mut Path) {
        let [a, b, c, d, _] = self.all.get(n);
        path.key = [a, b, c, d];
        path.rows.clear();
        for (i, part) in self.parts.iter().enumerate() {
            let above = &mut path.above[i];
            above.clear();
            let end = path.rows.len() + part.len();
            match part.len() {
                0 => {}
                1 => path.rows.push(path.key[i]),
                2..=WIDTH => path.rows.extend(self.rows.get(path.key[i])),
                len => {
                    above.extend(self.rows.get(path.key[i]));
                    above.truncate(len.div_ceil(WIDTH));
                    for &row in &*above {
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
        let (n, new) = s.add(&keys, key, from, view);
        s.done(usize::from(!new));
        (n, new)
    }

    /// Every depth of rows, full and not, and variables in another order: a state is read back as it was put
    /// in, whatever state it was near, and one that differs in any single variable is another.
    #[test]
    fn a_state_has_one_number_and_is_read_back() {
        for vars in (1..=20).chain([31, 32, 33, 63, 64, 65, 80, 81, 127, VARS]) {
            let s = States::new(&(0..small(vars)).rev().collect::<Vec<_>>(), false);
            let lately = &mut Lately::new();
            let base: Vec<Val> = (0..vars).map(|i| Val(small(i) * 7 + 1)).collect();
            let mut all = vec![base.clone()];
            for i in 0..vars {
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
                s.get(small(i), &mut read, &mut near);
                assert_eq!(read, *v, "{vars} variables");
            }
            for (i, v) in all.iter().enumerate() {
                assert_eq!(add(&s, s.key(lately, v), NONE, None), (small(i), false));
            }
            assert_eq!(s.trace(small(vars)), (0..=small(vars)).collect::<Vec<_>>());
        }
    }

    #[test]
    fn states_with_one_view_are_one() {
        let s = States::new(&[0, 1], true);
        let lately = &mut Lately::new();
        assert_eq!(add(&s, s.key(lately, &[Val(1), Val(3)]), NONE, Some(Val(0))), (0, true));
        assert_eq!(add(&s, s.key(lately, &[Val(1), Val(5)]), 0, Some(Val(0))), (0, false));
        assert_eq!(add(&s, s.key(lately, &[Val(3), Val(3)]), 0, Some(Val(3))), (1, true));
        assert_eq!(s.state(0), [Val(1), Val(3)]);
    }

    /// Threads that add the same states at once, while the table grows under them, agree on the numbers,
    /// and each state is there once.
    #[test]
    fn threads_agree_on_every_state() {
        const STATES: u32 = 30_000;
        let s = States::new(&[0, 1, 2, 3, 4], false);
        let work = || {
            let mut lately = Lately::new();
            let mut numbers = Vec::new();
            for from in (0..STATES).step_by(50) {
                let all: Vec<Key> =
                    (from..from + 50).map(|n| s.key(&mut lately, &[1, n % 7, n % 11, 9, n].map(|v| Val(v * 2 + 1)))).collect();
                let keys = s.room(all.len());
                let added: Vec<_> = all.iter().map(|&k| s.add(&keys, k, NONE, None)).collect();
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
