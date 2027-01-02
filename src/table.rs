//! Tables that threads fill together: items that get a number and stay where they are, and an index that
//! finds the number of an item by its hash.

use crate::disk::{Failure, RowFile};
use crate::lexer::small;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::sync::{Mutex, MutexGuard, OnceLock};

/// A hash of some numbers. Its high half and its low half are both good.
pub(crate) fn hash(seed: u32, parts: impl IntoIterator<Item = u32>) -> u64 {
    let mut h = u64::from(seed).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x2545_F491_4F6C_DD1D;
    for p in parts {
        h = (h.rotate_left(23) ^ u64::from(p)).wrapping_mul(0xF135_7AEA_2E62_A9C5);
    }
    h ^= h >> 32;
    h = h.wrapping_mul(0x9FB2_1C65_1E98_DF25);
    h ^ h >> 29
}

const CHUNK: usize = 1 << 14;
/// Rows in a chunk: a multiple of those that a [`RowFile`] reads at a time.
pub(crate) const ROWS: usize = 1 << 16;
/// Enough for every `u32`.
const ROW_CHUNKS: usize = 1 << 16;
/// How many numbers there are for [`Items`]: all that a [`crate::value::Val`] can hold, but for the last chunk.
const ITEMS: u32 = (1 << 31) - (1 << 14);
const CHUNKS: usize = ITEMS as usize / CHUNK;

/// Items by number. One that is there never moves, so reading takes no lock.
pub(crate) struct Items<T> {
    chunks: Vec<OnceLock<Box<[OnceLock<T>]>>>,
    len: AtomicU32,
    /// How many numbers may be given out: [`ITEMS`], or fewer in a test.
    pub(crate) most: u32,
}

impl<T> Items<T> {
    pub(crate) fn new() -> Self {
        Self { chunks: (0..CHUNKS).map(|_| OnceLock::new()).collect(), len: AtomicU32::new(0), most: ITEMS }
    }

    /// The number that the item gets, unless all are given out.
    pub(crate) fn push(&self, item: T) -> Option<u32> {
        let n = self.len.fetch_add(1, Ordering::Relaxed);
        if n >= self.most {
            return None;
        }
        let chunk = self.chunks[n as usize / CHUNK].get_or_init(|| (0..CHUNK).map(|_| OnceLock::new()).collect());
        _ = chunk[n as usize % CHUNK].set(item);
        Some(n)
    }

    pub(crate) fn len(&self) -> u32 {
        self.len.load(Ordering::Acquire)
    }

    pub(crate) fn get(&self, n: u32) -> &T {
        let item = self.chunks[n as usize / CHUNK].get().and_then(|c| c[n as usize % CHUNK].get());
        item.expect("a number is given out once its item is in place")
    }
}

enum Chunk<const W: usize> {
    /// Rows that may still be put in place.
    Open(Box<[[AtomicU32; W]]>),
    /// In a box, as there is a place for each chunk from the start.
    Packed(Box<Packed<W>>),
}

impl<const W: usize> Chunk<W> {
    fn bytes(&self) -> usize {
        match self {
            Self::Open(rows) => rows.len() * W * 4,
            Self::Packed(packed) => packed.bytes.len(),
        }
    }
}

/// Rows that stay as they are, each number in no more bytes than the numbers of its column need: how far it is from the least of
/// them, or all ones for a [`u32::MAX`], which stands for none.
struct Packed<const W: usize> {
    columns: [Column; W],
    /// How many bytes a row takes.
    width: usize,
    bytes: Box<[u8]>,
}

/// Where a column is in a row, and a one for each bit it has.
#[derive(Clone, Copy)]
struct Column {
    least: u32,
    byte: usize,
    ones: u32,
}

/// How many bytes are read at once for a row: no column ends after them.
const READ: usize = 24;

impl<const W: usize> Packed<W> {
    /// The rows packed, unless that takes as much.
    fn new(rows: &[[AtomicU32; W]]) -> Option<Self> {
        let (mut least, mut most) = ([u32::MAX; W], [0; W]);
        for row in rows {
            for (i, n) in row.iter().enumerate() {
                let n = n.load(Ordering::Relaxed);
                if n != u32::MAX {
                    (least[i], most[i]) = (least[i].min(n), most[i].max(n));
                }
            }
        }
        let mut width = 0;
        let columns = std::array::from_fn(|i| {
            // One more than there are, for the one that stands for none.
            let most = most[i].saturating_sub(least[i]).saturating_add(1);
            let bytes = most.bit_width().div_ceil(8);
            let byte = width;
            width += bytes as usize;
            Column { least: least[i], byte, ones: u32::MAX >> (u32::BITS - bytes * 8) }
        });
        if width >= W * 4 || width + 4 > READ {
            return None;
        }
        let mut bytes = vec![0; rows.len() * width + READ].into_boxed_slice();
        for (row, at) in rows.iter().zip((0..).step_by(width)) {
            let to: &mut [u8; READ] = bytes[at..].first_chunk_mut()?;
            // The zeros above a number are written over by the next one.
            for (n, c) in row.iter().zip(&columns) {
                let n = n.load(Ordering::Relaxed);
                let code = if n == u32::MAX { c.ones } else { n - c.least };
                to[c.byte..c.byte + 4].copy_from_slice(&code.to_le_bytes());
            }
        }
        Some(Self { columns, width, bytes })
    }

    #[inline]
    fn get(&self, n: usize) -> [u32; W] {
        let row: &[u8; READ] = self.bytes[n * self.width..].first_chunk().expect("as many bytes after the last row");
        self.columns.map(|c| {
            let word: &[u8; 4] = row[c.byte..].first_chunk().expect("no column ends after what is read");
            let code = u32::from_le_bytes(*word) & c.ones;
            if code == c.ones { u32::MAX } else { c.least + code }
        })
    }
}

/// Rows of `W` numbers. Those that are in a file too needn't stay in memory.
pub(crate) struct Rows<const W: usize> {
    chunks: Vec<OnceLock<Chunk<W>>>,
    len: AtomicU32,
    /// How many bytes the chunks in memory take.
    held: AtomicUsize,
    /// The chunks before this one were packed, if that made them smaller.
    packed: usize,
    file: Option<RowFile<W>>,
    /// How many rows are in the file: the first ones.
    written: u32,
    /// What each number of a row is until the row is put in place.
    empty: u32,
}

impl<const W: usize> Rows<W> {
    pub(crate) fn new() -> Self {
        Self::of(0)
    }

    /// The same where each number of a row that isn't there yet is `empty`.
    pub(crate) fn of(empty: u32) -> Self {
        Self {
            chunks: (0..ROW_CHUNKS).map(|_| OnceLock::new()).collect(),
            len: AtomicU32::new(0),
            held: AtomicUsize::new(0),
            packed: 0,
            file: None,
            written: 0,
            empty,
        }
    }

    pub(crate) fn len(&self) -> u32 {
        self.len.load(Ordering::Acquire)
    }

    pub(crate) fn push(&self, row: [u32; W]) -> u32 {
        let n = self.len.fetch_add(1, Ordering::Relaxed);
        self.put(n, row);
        n
    }

    /// Room for `count` rows that one thread will [`Rows::put`]: the number of the first.
    pub(crate) fn take(&self, count: u32) -> u32 {
        self.len.fetch_add(count, Ordering::Relaxed)
    }

    /// Gives back the numbers from `from` to `end`, if they are the last that were given out.
    pub(crate) fn give_back(&self, from: u32, end: u32) -> bool {
        self.len.compare_exchange(end, from, Ordering::Relaxed, Ordering::Relaxed).is_ok()
    }

    pub(crate) fn put(&self, n: u32, row: [u32; W]) {
        let new = || {
            let chunk = Chunk::Open((0..ROWS).map(|_| std::array::from_fn(|_| AtomicU32::new(self.empty))).collect());
            self.held.fetch_add(chunk.bytes(), Ordering::Relaxed);
            chunk
        };
        let Chunk::Open(chunk) = self.chunks[n as usize / ROWS].get_or_init(new) else { unreachable!("a row that stays as it is") };
        for (to, from) in chunk[n as usize % ROWS].iter().zip(row) {
            to.store(from, Ordering::Relaxed);
        }
    }

    /// Whether no row was put in place for the number `n`, or one that is all `empty`.
    pub(crate) fn is_new(&self, n: u32) -> bool {
        self.get_if_there(n).is_none()
    }

    /// The row with the number `n`, unless it [`Rows::is_new`].
    pub(crate) fn get_if_there(&self, n: u32) -> Option<[u32; W]> {
        // A chunk that isn't in memory may be in the file.
        if n >= self.written && self.chunks[n as usize / ROWS].get().is_none() {
            return None;
        }
        Some(self.get(n)).filter(|row| *row != [self.empty; W])
    }

    pub(crate) fn get(&self, n: u32) -> [u32; W] {
        let Some(chunk) = self.chunks[n as usize / ROWS].get() else {
            return self.file.as_ref().expect("a number is given out once its row is in place").get(n);
        };
        match chunk {
            Chunk::Open(rows) => rows[n as usize % ROWS].each_ref().map(|n| n.load(Ordering::Relaxed)),
            Chunk::Packed(rows) => rows.get(n as usize % ROWS),
        }
    }

    /// Reads something of a row, so that the processor has it in its cache.
    pub(crate) fn touch(&self, n: u32) -> u32 {
        match self.chunks[n as usize / ROWS].get() {
            Some(Chunk::Open(rows)) => rows[n as usize % ROWS][0].load(Ordering::Relaxed),
            Some(Chunk::Packed(rows)) => rows.bytes[n as usize % ROWS * rows.width].into(),
            None => self.get(n)[0],
        }
    }

    /// Packs the chunks of which every number was given out, on so many threads. No thread may be adding rows, or have numbers that
    /// it will still put rows in place for.
    pub(crate) fn pack(&mut self, threads: usize) {
        let full = self.len() as usize / ROWS;
        let new = self.chunks.get_mut(self.packed..full).unwrap_or_default();
        if new.is_empty() {
            return;
        }
        self.packed = full;
        let pack = |chunks: &mut [OnceLock<Chunk<W>>]| {
            for chunk in chunks.iter_mut().filter_map(OnceLock::get_mut) {
                let Chunk::Open(rows) = chunk else { continue };
                if let Some(packed) = Packed::new(rows) {
                    self.held.fetch_sub(chunk.bytes(), Ordering::Relaxed);
                    *chunk = Chunk::Packed(Box::new(packed));
                    self.held.fetch_add(chunk.bytes(), Ordering::Relaxed);
                }
            }
        };
        let each = new.len().div_ceil(threads);
        if each == new.len() {
            return pack(new);
        }
        std::thread::scope(|s| {
            for chunks in new.chunks_mut(each) {
                s.spawn(|| pack(chunks));
            }
        });
    }

    /// The bytes of the rows that are in memory.
    pub(crate) fn bytes(&self) -> u64 {
        self.held.load(Ordering::Relaxed) as u64
    }

    /// Has the file at `path` for its rows: a new one, or one with `len` rows, which are all there are then. None of them is
    /// in memory before [`Rows::load`], and all must be loaded before one is added.
    pub(crate) fn keep_in(&mut self, path: PathBuf, len: Option<u32>) -> Result<(), Failure> {
        self.file = Some(RowFile::open(path, len)?);
        if let Some(len) = len {
            self.written = len;
            *self.len.get_mut() = len;
        }
        Ok(())
    }

    /// The numbers of the rows, by the chunk that they are in.
    pub(crate) fn by_chunk(&self) -> impl Iterator<Item = std::ops::Range<u32>> + use<W> {
        let len = self.len();
        (0..len).step_by(ROWS).map(move |from| from..len.min(from.saturating_add(small(ROWS))))
    }

    /// Reads one of [`Rows::by_chunk`] into memory.
    pub(crate) fn load(&self, chunk: std::ops::Range<u32>) -> Result<(), Failure> {
        if let Some(file) = &self.file {
            for (n, row) in chunk.clone().zip(file.rows(chunk.start, chunk.len())?) {
                self.put(n, row);
            }
        }
        Ok(())
    }

    /// Writes the rows that aren't in the file yet. No thread may be adding any.
    pub(crate) fn write(&mut self) -> Result<(), Failure> {
        let (from, to) = (self.written, self.len());
        if let Some(mut file) = self.file.take() {
            let done = file.append((from..to).map(|n| if self.is_new(n) { [self.empty; W] } else { self.get(n) }));
            self.file = Some(file);
            done?;
            self.written = to;
        }
        Ok(())
    }

    pub(crate) fn sync(&self) -> Result<(), Failure> {
        self.file.as_ref().map_or(Ok(()), RowFile::sync)
    }

    /// Frees chunks whose rows are all in the file, the oldest first, until at most so many bytes are in memory.
    pub(crate) fn free(&mut self, most: u64) {
        for at in 0..self.written as usize / ROWS {
            if self.bytes() <= most {
                break;
            }
            if let Some(chunk) = self.chunks[at].take() {
                *self.held.get_mut() -= chunk.bytes();
            }
        }
    }
}

const SHARDS: usize = 1 << 10;

/// Finds an item's number by its hash. It is split by hash into parts with a lock each, so threads rarely
/// wait for each other.
pub(crate) struct Index {
    shards: Box<[Mutex<Shard>]>,
}

/// An open table of the hash's low half and the item's number plus one; 0 is a free place.
#[derive(Default)]
struct Shard {
    slots: Vec<u64>,
    len: usize,
}

/// The place for an item that wasn't there. Its part of the index stays locked until it is filled.
pub(crate) struct Gap<'a> {
    shard: MutexGuard<'a, Shard>,
    at: usize,
    tag: u64,
}

impl Gap<'_> {
    pub(crate) fn fill(mut self, number: u32) -> u32 {
        let at = self.at;
        self.shard.slots[at] = self.tag | u64::from(number + 1);
        self.shard.len += 1;
        number
    }
}

impl Index {
    pub(crate) fn new() -> Self {
        Self { shards: (0..SHARDS).map(|_| Mutex::default()).collect() }
    }

    /// The number of the item with this hash that `is` says is the one, or the place for a new one.
    pub(crate) fn find_or_add(&self, hash: u64, is: impl Fn(u32) -> bool) -> Result<u32, Gap<'_>> {
        let tag = hash << 32;
        let mut shard = self.shards[(hash >> 54) as usize].lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        if shard.len * 8 >= shard.slots.len() * 5 {
            shard.grow();
        }
        let mask = shard.slots.len() - 1;
        let mut at = place(tag) & mask;
        loop {
            let slot = shard.slots[at];
            if slot == 0 {
                return Err(Gap { shard, at, tag });
            }
            #[expect(clippy::cast_possible_truncation, reason = "the low half is the number")]
            let number = slot as u32;
            if slot & !0xFFFF_FFFF == tag && is(number - 1) {
                return Ok(number - 1);
            }
            at = (at + 1) & mask;
        }
    }
}

fn place(tag: u64) -> usize {
    (tag >> 32) as usize
}

impl Shard {
    fn grow(&mut self) {
        let old = std::mem::take(&mut self.slots);
        self.slots = vec![0; (old.len() * 2).max(8)];
        let mask = self.slots.len() - 1;
        for slot in old.into_iter().filter(|&s| s != 0) {
            let mut at = place(slot) & mask;
            while self.slots[at] != 0 {
                at = (at + 1) & mask;
            }
            self.slots[at] = slot;
        }
    }
}

/// Numbers by a pair of numbers, for one thread.
pub(crate) struct Pairs {
    all: Vec<(u64, u32)>,
    len: usize,
}

/// A place that has nothing: no pair has [`u32::MAX`] twice.
const FREE: u64 = u64::MAX;

impl Pairs {
    pub(crate) fn new() -> Self {
        Self { all: vec![(FREE, 0); 1 << 10], len: 0 }
    }

    /// How many pairs there are.
    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    fn place(&self, key: u64) -> usize {
        let h = (key ^ key >> 29).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        (h >> 32) as usize & (self.all.len() - 1)
    }

    pub(crate) fn get(&self, (a, b): (u32, u32)) -> Option<u32> {
        let key = u64::from(a) << 32 | u64::from(b);
        let mut at = self.place(key);
        loop {
            match self.all[at] {
                (k, to) if k == key => return Some(to),
                (FREE, _) => return None,
                _ => {}
            }
            at = (at + 1) & (self.all.len() - 1);
        }
    }

    /// Notes the number of a pair that has none.
    pub(crate) fn put(&mut self, (a, b): (u32, u32), to: u32) {
        if self.len * 2 >= self.all.len() {
            let size = self.all.len() * 2;
            let old = std::mem::replace(&mut self.all, vec![(FREE, 0); size]);
            for (key, val) in old.into_iter().filter(|e| e.0 != FREE) {
                self.fill(key, val);
            }
        }
        self.len += 1;
        self.fill(u64::from(a) << 32 | u64::from(b), to);
    }

    fn fill(&mut self, key: u64, val: u32) {
        let mut at = self.place(key);
        while self.all[at].0 != FREE {
            at = (at + 1) & (self.all.len() - 1);
        }
        self.all[at] = (key, val);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Rows are read back after they are packed: those that aren't there, those with a number for none, columns of every width and
    /// chunks that are left as they are, and rows can be added after them.
    #[test]
    fn packed_rows_are_what_they_were() {
        const NONE: u32 = u32::MAX;
        for threads in [1, 3] {
            let mut rows = Rows::<5>::of(NONE);
            let size = small(ROWS);
            let of = |n: u32| match (n / size, n % 1000) {
                (_, 7) => [NONE; 5],
                (_, 8) => [5, 6, 7, 8, NONE],
                // Each column is as wide as its largest number: a byte less for one that leaves room for none.
                (0, _) => [n % 255, n % 256, 70_000 + n % 65_535, 9, n % 65_536],
                (1, _) => [n.wrapping_mul(0x9E37_79B9) % (1 << 24), 0, NONE - 1 - n % 3, 1, n],
                // As wide as they can be.
                (2, k) => {
                    if k % 2 == 0 {
                        [0; 5]
                    } else {
                        [NONE - 1; 5]
                    }
                }
                _ => [n; 5],
            };
            let all = 4 * size + 100;
            for n in 0..all {
                assert_eq!(rows.take(1), n);
                if n % 1000 != 7 {
                    rows.put(n, of(n));
                }
            }
            let same = |rows: &Rows<5>, what: &str| {
                for n in 0..all {
                    assert_eq!((rows.get(n), rows.is_new(n)), (of(n), n % 1000 == 7), "{n} {what}");
                    rows.touch(n);
                }
            };
            same(&rows, "at first");
            let chunk = rows.bytes() / 5;
            rows.pack(threads);
            same(&rows, "packed");
            let widths = rows.chunks.iter().map_while(|c| c.get()).map(|c| if let Chunk::Packed(p) = c { p.width } else { 0 });
            assert_eq!(widths.collect::<Vec<_>>(), [1 + 2 + 3 + 1 + 3, 3 + 1 + 4 + 1 + 3, 0, 15, 0]);
            assert!(rows.bytes() < chunk * 4 && rows.bytes() > chunk * 3, "{} of {chunk}", rows.bytes());
            rows.pack(threads);
            assert_eq!(rows.push([1; 5]), all);
            same(&rows, "packed again");
        }
    }

    /// Threads that add the same items at once agree on each one's number, and each item is in once.
    #[test]
    fn threads_agree_on_every_number() {
        let (items, index) = (Items::new(), Index::new());
        let add = |n: u32| match index.find_or_add(hash(0, [n]), |i| *items.get(i) == n) {
            Ok(i) => i,
            Err(gap) => gap.fill(items.push(n).expect("a number for it")),
        };
        let all: Vec<Vec<u32>> = std::thread::scope(|s| {
            let threads: Vec<_> = (0..4).map(|_| s.spawn(|| (0..40_000).map(add).collect())).collect();
            threads.into_iter().map(|t| t.join().expect("a thread that adds")).collect()
        });
        assert!(all.iter().all(|a| *a == all[0]));
        let mut numbers = all[0].clone();
        numbers.sort_unstable();
        assert_eq!(numbers, (0..40_000).collect::<Vec<_>>());
        assert!((0..40_000).all(|n| *items.get(all[0][n as usize]) == n));
    }

    /// Once all numbers are given out an item gets none, and those before it stay.
    #[test]
    fn an_item_past_the_last_number_gets_none() {
        let mut items = Items::new();
        items.most = 3;
        assert_eq!([7, 8, 9, 10, 11].map(|n| items.push(n)), [Some(0), Some(1), Some(2), None, None]);
        assert_eq!([0, 1, 2].map(|n| *items.get(n)), [7, 8, 9]);
    }

    /// Items of one hash are told apart by what they are.
    #[test]
    fn items_with_one_hash_are_told_apart() {
        let index = Index::new();
        for n in 0..100 {
            let Err(gap) = index.find_or_add(42, |i| i == n) else { panic!("{n} is there already") };
            gap.fill(n);
        }
        assert!((0..100).all(|n| matches!(index.find_or_add(42, |i| i == n), Ok(i) if i == n)));
    }
}
