//! The states found so far. A state is a row of values, one per variable. They are put together a few at a
//! time: rows of up to four are numbered, and where there are more than four rows, so are rows of those
//! numbers, up to four numbers in all. These are the state's key. States that share most of their values
//! share most of their rows, so one takes a few dozen bytes however many variables there are, and two states
//! are the same exactly when their keys are: no state is taken for another, as may happen with a hash.
//!
//! The table that finds a state by its key is open, and threads read and fill it without a lock. It grows
//! between batches of states, when no thread is in it.
//!
//! With a folder for them ([`States::keep_in`]) the states may take more than the memory there is: once the table and the rows
//! take what they may, the keys go to a sorted file ([`disk::Keys`]) and the table starts empty again. A state that isn't in the
//! table is looked for in that file, by its key, so it is still taken for no other. The numbers of the rows by hash, and the
//! values, stay in memory.

use crate::disk::{self, Failure};
use crate::lexer::small;
use crate::table::{Index, Rows, hash};
use crate::value::Val;
use std::collections::HashMap;
use std::ops::Range;
use std::path::{Path as File, PathBuf};
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::sync::{Mutex, PoisonError, RwLock, RwLockReadGuard};

const WIDTH: usize = 4;
/// The state that an initial state came from.
pub(crate) const NONE: u32 = u32::MAX;
/// How many numbers a search gives to states, and to rows, before it stops: half of those there are, as threads look only between
/// two batches whether any are left.
pub(crate) const NUMBERS: u32 = 1 << 31;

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
    /// The numbers that no state got.
    holes: AtomicU32,
    /// How many numbers may be given out: [`NUMBERS`], or fewer in a test.
    pub(crate) most: u32,
    disk: Option<Disk>,
}

/// Where states go that aren't kept in memory.
struct Disk {
    folder: PathBuf,
    /// How many bytes the states may take in memory, if that has an end.
    most: Option<u64>,
    /// The states that aren't in the table.
    keys: Option<disk::Keys>,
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
/// The places of a table that nothing is in yet.
const LEAST: usize = 1 << 12;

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

    /// Whether so many keys leave enough places free: half of them.
    fn has_room(&self, need: u64) -> bool {
        need * 2 <= self.all.len() as u64
    }

    /// Puts in a key that isn't there, with the number of its state.
    fn put(&mut self, is: u64) {
        let mut at = self.place(is);
        while *self.all[at].get_mut() != 0 {
            at = (at + 1) & (self.all.len() - 1);
        }
        *self.all[at].get_mut() = is;
    }

    /// Makes the table twice as large where it is: another one beside it would take half as much memory again.
    fn double(&mut self) {
        let before = self.all.len();
        // From a free place on, no key was pushed on by one that is before it here.
        let Some(free) = self.all.iter_mut().position(|slot| *slot.get_mut() == 0) else { return };
        self.all.resize_with(before * 2, || AtomicU64::new(0));
        // Each key goes to the first free place from its own. Those before it did too, so that is no later than where it was,
        // or than the same place in the new half, and no place that keys were pushed over is freed after them.
        for at in (free..before).chain(0..free) {
            let is = std::mem::take(self.all[at].get_mut());
            if is != 0 {
                let mut to = self.place(is);
                while *self.all[to].get_mut() != 0 {
                    to = (to + 1) & (before * 2 - 1);
                }
                *self.all[to].get_mut() = is;
            }
        }
    }
}

fn tag(key: &Key) -> u64 {
    hash(3, *key) & !SOON
}

/// What a state with this view is found by.
fn by_view(view: Val) -> Key {
    [view.0, 0, 0, 0]
}

fn high(tag: u64) -> u32 {
    small((tag >> 32) as usize)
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
            keys: RwLock::new(Keys::new(LEAST)),
            taken: AtomicU64::new(0),
            one_by_one: Mutex::new(()),
            holes: AtomicU32::new(0),
            most: NUMBERS,
            disk: None,
        }
    }

    /// Has files in `folder` for the states, so that they take about `most` bytes in memory, if that is given.
    pub(crate) fn keep_in(&mut self, folder: &File, most: Option<u64>) -> Result<(), Failure> {
        self.open(folder, most, None)
    }

    fn open(&mut self, folder: &File, most: Option<u64>, len: Option<(u32, u32)>) -> Result<(), Failure> {
        self.rows.keep_in(folder.join("rows"), len.map(|l| l.0))?;
        self.all.keep_in(folder.join("states"), len.map(|l| l.1))?;
        if let Some(views) = &mut self.views {
            views.keep_in(folder.join("views"), len.map(|l| l.1))?;
        }
        self.disk = Some(Disk { folder: folder.to_owned(), most, keys: None });
        Ok(())
    }

    /// How many rows there are, how many numbers of states were given out, and how many of these no state got: what
    /// [`States::recover`] needs besides the files.
    pub(crate) fn sizes(&self) -> [u32; 3] {
        [self.rows.len(), self.all.len(), self.holes.load(Ordering::Relaxed)]
    }

    /// Has the states that [`States::save`] left in `folder`.
    pub(crate) fn recover(&mut self, folder: &File, most: Option<u64>, [rows, states, holes]: [u32; 3]) -> Result<(), Failure> {
        self.open(folder, most, Some((rows, states)))?;
        *self.holes.get_mut() = holes;
        for chunk in self.rows.by_chunk() {
            self.rows.load(chunk.clone())?;
            for n in chunk {
                if let Err(gap) = self.rows_at.find_or_add(hash(1, self.rows.get(n)), |_| false) {
                    gap.fill(n);
                }
            }
            self.free_rows();
        }
        for chunk in self.all.by_chunk() {
            self.all.load(chunk.clone())?;
            if let Some(views) = &self.views {
                views.load(chunk.clone())?;
            }
            for n in chunk {
                if !self.hole(n) {
                    let tag = tag(&self.known_by(n));
                    drop(self.room(1));
                    self.keys.get_mut().unwrap_or_else(PoisonError::into_inner).put(tag | (u64::from(n) + 1));
                }
            }
            if self.is_full() {
                self.spill()?;
            }
        }
        Ok(())
    }

    /// Writes all there is to the files. No thread may be adding any.
    pub(crate) fn save(&mut self) -> Result<(), Failure> {
        self.rows.write()?;
        self.rows.sync()?;
        self.all.write()?;
        self.all.sync()?;
        if let Some(views) = &mut self.views {
            views.write()?;
            views.sync()?;
        }
        Ok(())
    }

    /// Whether the states take the memory that they may, so that it is time to [`States::spill`].
    pub(crate) fn is_full(&self) -> bool {
        let Some(Disk { most: Some(most), keys, .. }) = &self.disk else { return false };
        let new = self.taken.load(Ordering::Relaxed);
        // Each time all keys on disk are written anew. With few new ones that would take most of the time.
        if new == 0 || new < keys.as_ref().map_or(0, |k| k.len) / 64 {
            return false;
        }
        let table = self.keys.read().unwrap_or_else(PoisonError::into_inner).all.len() as u64 * 8;
        // It is about to take twice as much.
        let table = if new * 16 > table * 7 / 8 { table * 2 } else { table };
        // A number of a row takes 13 to 26 bytes in the index.
        let rows = self.rows.bytes() + u64::from(self.rows.len()) * 20;
        table + rows + self.all.bytes() + self.views.as_ref().map_or(0, Rows::bytes) > *most
    }

    /// Whether so many states or rows are numbered that the search must stop.
    pub(crate) fn is_out(&self) -> bool {
        self.all.len().max(self.rows.len()) >= self.most
    }

    /// What the state `n` is found by.
    fn known_by(&self, n: u32) -> Key {
        if let Some(views) = &self.views {
            return by_view(Val(views.get(n)[0]));
        }
        let [key @ .., _] = self.all.get(n);
        key
    }

    /// Frees rows until they take half of what the states may.
    fn free_rows(&mut self) {
        if let Some(Disk { most: Some(most), .. }) = self.disk {
            self.rows.free(most / 2);
        }
    }

    /// Writes the states to the files and frees the memory that they take. No thread may be adding any, or have a [`Block`] open.
    pub(crate) fn spill(&mut self) -> Result<(), Failure> {
        self.rows.write()?;
        self.free_rows();
        self.all.write()?;
        if let Some(views) = &mut self.views {
            views.write()?;
        }
        let keys = self.keys.get_mut().unwrap_or_else(PoisonError::into_inner);
        let table = std::mem::replace(keys, Keys::new(LEAST)).all;
        let mut table: Vec<u64> = table.into_iter().map(AtomicU64::into_inner).filter(|&is| is != 0).collect();
        table.sort_unstable();
        let old = self.disk.as_mut().and_then(|d| d.keys.take());
        let entries = table.iter().map(|&is| {
            let n = small((is & SOON) as usize - 1);
            (high(is), self.known_by(n), n)
        });
        let Some(folder) = self.disk.as_ref().map(|d| &d.folder) else { return Ok(()) };
        let merged = disk::Keys::merged(folder, old, entries)?;
        if let Some(disk) = &mut self.disk {
            disk.keys = Some(merged);
        }
        *self.taken.get_mut() = 0;
        // Those in the table from now on are new, and in memory.
        self.all.free(0);
        if let Some(views) = &mut self.views {
            views.free(0);
        }
        Ok(())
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

    /// Whether no state got the number `n`.
    pub(crate) fn hole(&self, n: u32) -> bool {
        self.all.get(n) == [NONE; WIDTH + 1]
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
        let mut old = self.keys.write().unwrap_or_else(PoisonError::into_inner);
        while !old.has_room(need) {
            old.double();
        }
    }

    /// Reads what [`States::add_tagged`] will for these keys, all at once: the processor fetches many from memory
    /// at a time, where one after the other would wait for each. Their tags are put in `tags`.
    pub(crate) fn touch(&self, keys: &Keys, all: &[Key], tags: &mut Vec<u64>) -> u32 {
        let mut seen = 0;
        tags.clear();
        tags.extend(all.iter().map(tag));
        for &tag in &*tags {
            #[expect(clippy::cast_possible_truncation, reason = "it is only read")]
            let is = keys.all[keys.place(tag)].load(Ordering::Relaxed) as u32;
            seen ^= is;
        }
        for &tag in &*tags {
            let is = keys.all[keys.place(tag)].load(Ordering::Acquire);
            if is & !SOON == tag && is & SOON != SOON && is != 0 {
                seen ^= self.all.get(small((is & SOON) as usize - 1))[0];
            }
        }
        seen
    }

    /// Adds the state with this key, which was reached from the state `from`: its number, and whether it is
    /// new. With a `view`, two states are the same when that is.
    pub(crate) fn add(&self, keys: &Keys, key: Key, from: u32, view: Option<Val>, block: Option<&mut Block>) -> (u32, bool) {
        self.add_tagged(keys, (key, tag(&view.map_or(key, by_view))), from, view, block)
    }

    /// The same for a key with its tag, which [`States::touch`] gives for one without a `view`.
    #[expect(clippy::many_single_char_names, reason = "the four parts of a key")]
    pub(crate) fn add_tagged(
        &self,
        keys: &Keys,
        (key, tag): (Key, u64),
        from: u32,
        view: Option<Val>,
        mut block: Option<&mut Block>,
    ) -> (u32, bool) {
        let mut at = keys.place(tag);
        let mut on_disk = self.disk.as_ref().and_then(|d| d.keys.as_ref());
        loop {
            let slot = &keys.all[at];
            let mut is = slot.load(Ordering::Acquire);
            if is == 0 {
                // It isn't in the table. No thread changes the file now, so it is asked once.
                if let Some(n) = on_disk.take().and_then(|keys| keys.find(high(tag), &view.map_or(key, by_view))) {
                    return (n, false);
                }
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
                            _ => match block.as_deref_mut() {
                                Some(block) => {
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
                                None => self.all.push([a, b, c, d, from]),
                            },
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

    /// The numbers of the states by their views, if the spec has one.
    pub(crate) fn by_view(&self) -> Option<HashMap<Val, u32>> {
        let views = self.views.as_ref()?;
        Some((0..self.len()).map(|n| (Val(views.get(n)[0]), n)).collect())
    }

    /// Puts the state `n` in `vals`, and its rows in `path`.
    #[expect(clippy::many_single_char_names, reason = "the four parts of a key")]
    pub(crate) fn get(&self, n: u32, vals: &mut Vec<Val>, path: &mut Path) {
        let [a, b, c, d, _] = self.all.get(n);
        path.key = [a, b, c, d];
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
        let all = self.all.get(n);
        let key = [all[0], all[1], all[2], all[3]];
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
            let s = States::new(&(0..small(vars)).rev().collect::<Vec<_>>(), false);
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
        let s = States::new(&[0, 1], true);
        let lately = &mut Lately::new();
        assert_eq!(add(&s, s.key(lately, &[Val(1), Val(3)]), NONE, Some(Val(0))), (0, true));
        assert_eq!(add(&s, s.key(lately, &[Val(1), Val(5)]), 0, Some(Val(0))), (0, false));
        assert_eq!(add(&s, s.key(lately, &[Val(3), Val(3)]), 0, Some(Val(3))), (1, true));
        assert_eq!(s.state(0), [Val(1), Val(3)]);
    }

    #[test]
    fn numbers_that_no_state_got_are_not_counted() {
        let s = States::new(&[0], false);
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

    /// A table that is made larger where it is has each key once, and each is found from its own place on, also those that
    /// were pushed on around the end of it.
    #[test]
    fn a_table_that_grows_in_place_keeps_every_key() {
        for size in [4, 8, 64, 512] {
            for seed in 0..200 {
                let mut keys = Keys::new(size);
                // Half of the places are taken, for some seeds by keys that all want to be near the end.
                let near = if seed % 2 == 0 { 0 } else { size as u64 - 2 };
                let key = |n: u32| hash(seed, [n]) & !SOON | (near << 32) | u64::from(n + 1);
                let mut all: Vec<u64> = (0..small(size / 2)).map(key).collect();
                for _ in 0..3 {
                    for &key in &all {
                        let mut at = keys.place(key);
                        loop {
                            let slot = keys.all[at].get_mut();
                            if *slot == 0 || *slot == key {
                                *slot = key;
                                break;
                            }
                            at = (at + 1) & (keys.all.len() - 1);
                        }
                    }
                    let mut there: Vec<u64> = keys.all.iter().map(|s| s.load(Ordering::Relaxed)).filter(|&s| s != 0).collect();
                    there.sort_unstable();
                    all.sort_unstable();
                    // One that wasn't found would be there twice.
                    assert_eq!(there, all, "{size} places, seed {seed}");
                    keys.double();
                }
            }
        }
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
