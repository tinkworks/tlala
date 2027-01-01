//! The files of a check that keeps its states on disk (`--metadir`): rows of numbers that only ever get longer, and the
//! sorted keys of the states that aren't in the table in memory. What a file is read for has no answer without it, so a
//! file that can't be read ends the process; one that can't be written ends the search, which says so.

use crate::lexer::small;
use std::cell::RefCell;
use std::fs::{File, OpenOptions, TryLockError};
use std::io::{BufReader, BufWriter, Error, ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};

/// The file that couldn't be written or read, and why.
pub(crate) type Failure = (PathBuf, Error);

/// Names the file that an error is of.
pub(crate) fn at<T>(path: &Path, done: std::io::Result<T>) -> Result<T, Failure> {
    done.map_err(|e| (path.to_owned(), e))
}

pub(crate) const CHECKPOINT: &str = "checkpoint";
const LOCK: &str = "lock";
/// All that a check may leave in its folder besides [`LOCK`].
const NAMES: [&str; 9] = ["states", "rows", "views", "keys-0", "keys-1", "values", "steps", "checkpoint.new", CHECKPOINT];

/// The folder of one check. No other can use it while this one does.
pub(crate) struct Folder {
    pub(crate) path: PathBuf,
    _lock: File,
}

/// Why a folder can't be used.
pub(crate) enum Refused {
    Failed(Failure),
    InUse,
    /// It has this file, which no check made: each makes [`LOCK`] first, and leaves it.
    Strays(PathBuf),
    /// It holds a checkpoint, which would be lost.
    Holds,
    /// There is no checkpoint in it to go on from.
    Without,
}

impl Folder {
    /// The folder at `path`: a new check's, which is made if it isn't there, or that of a checkpoint to go on from.
    pub(crate) fn open(path: &Path, recovers: bool) -> Result<Self, Refused> {
        let checkpoint = path.join(CHECKPOINT);
        let has = || at(&checkpoint, checkpoint.try_exists()).map_err(Refused::Failed);
        if recovers {
            // Nothing is made where there is nothing to go on from.
            if !has()? {
                return Err(Refused::Without);
            }
        } else {
            at(path, std::fs::create_dir_all(path)).map_err(Refused::Failed)?;
        }
        let name = path.join(LOCK);
        // A link that leads nowhere is a file too.
        let is_there = |file: &Path| file.symlink_metadata().is_ok();
        if !recovers
            && let Some(file) = NAMES.iter().map(|n| path.join(n)).find(|f| is_there(f))
            && !is_there(&name)
        {
            return Err(Refused::Strays(file));
        }
        let lock = OpenOptions::new().create(true).truncate(false).write(true).open(&name);
        let lock = at(&name, lock).map_err(Refused::Failed)?;
        match lock.try_lock() {
            Ok(()) => {}
            Err(TryLockError::WouldBlock) => return Err(Refused::InUse),
            Err(TryLockError::Error(e)) => return Err(Refused::Failed((name, e))),
        }
        // Asked once more now that no other check can write one, or end and remove it.
        match (recovers, has()?) {
            (false, true) => Err(Refused::Holds),
            (true, false) => Err(Refused::Without),
            _ => Ok(Self { path: path.to_owned(), _lock: lock }),
        }
    }

    pub(crate) fn has_checkpoint(&self) -> bool {
        self.path.join(CHECKPOINT).exists()
    }

    /// Removes what the check wrote. The lock stays: another check may have it open already.
    pub(crate) fn clear(&self) -> Result<(), Failure> {
        // The checkpoint first: without the others it is of no use.
        for name in NAMES.iter().rev() {
            let path = self.path.join(name);
            match std::fs::remove_file(&path) {
                Err(e) if e.kind() != ErrorKind::NotFound => return Err((path, e)),
                _ => {}
            }
        }
        Ok(())
    }
}

/// Opens a file to read and write: a new check's, which is empty, or one with `len` bytes to go on from. What is after those was
/// written once the checkpoint was.
pub(crate) fn open(path: &Path, len: Option<u64>) -> Result<File, Failure> {
    let file = at(path, OpenOptions::new().read(true).write(true).create(len.is_none()).truncate(len.is_none()).open(path))?;
    if let Some(len) = len {
        if at(path, file.metadata())?.len() < len {
            return Err((path.to_owned(), Error::new(ErrorKind::UnexpectedEof, "it is shorter than its checkpoint says")));
        }
        at(path, file.set_len(len))?;
    }
    Ok(file)
}

/// Waits until what was written to a file or folder is on disk, by `how`. Only a loss of power tells whether it is, so the unit
/// tests don't wait: they stop a search at thousands of checkpoints, and macOS takes milliseconds for each file. The built
/// program does, in `tests/disk.rs` too.
pub(crate) fn sync(file: &File, how: fn(&File) -> std::io::Result<()>) -> std::io::Result<()> {
    if cfg!(test) { Ok(()) } else { how(file) }
}

#[cfg(unix)]
fn read_at(file: &File, to: &mut [u8], from: u64) -> std::io::Result<()> {
    std::os::unix::fs::FileExt::read_exact_at(file, to, from)
}

#[cfg(windows)]
fn read_at(file: &File, mut to: &mut [u8], mut from: u64) -> std::io::Result<()> {
    while !to.is_empty() {
        let n = std::os::windows::fs::FileExt::seek_read(file, to, from)?;
        if n == 0 {
            return Err(ErrorKind::UnexpectedEof.into());
        }
        (to, from) = (&mut to[n..], from + n as u64);
    }
    Ok(())
}

/// Ends the process: a state that was found can't be read again, so that nothing can be said of the spec.
#[cold]
fn lost(path: &Path, e: &Error) -> ! {
    eprintln!("{}: {e}", path.display());
    std::process::exit(crate::UNREADABLE.into())
}

pub(crate) fn number(bytes: &[u8]) -> u32 {
    bytes.iter().rev().fold(0, |n, &b| n << 8 | u32::from(b))
}

/// How many rows are read at a time.
const BLOCK: u32 = 128;
/// How many blocks a thread keeps.
const KEPT: usize = 64;

/// A block of a file: the file's [`RowFile::id`], the block's number, and what is in it.
type Block = (u32, u32, Vec<u8>);

thread_local! {
    /// The blocks that this thread read lately. What is read by blocks never changes.
    static BLOCKS: RefCell<Vec<Block>> = const { RefCell::new(Vec::new()) };
}

/// A file of rows of `W` numbers.
pub(crate) struct RowFile<const W: usize> {
    file: File,
    path: PathBuf,
    /// Tells its blocks from those of others in [`BLOCKS`].
    id: u32,
}

impl<const W: usize> RowFile<W> {
    const ROW: usize = W * 4;

    /// The file at `path`, with `len` rows to go on from or none.
    pub(crate) fn open(path: PathBuf, len: Option<u32>) -> Result<Self, Failure> {
        static IDS: AtomicU32 = AtomicU32::new(1);
        let file = open(&path, len.map(|n| u64::from(n) * Self::ROW as u64))?;
        Ok(Self { file, path, id: IDS.fetch_add(1, Ordering::Relaxed) })
    }

    /// Adds rows at the end.
    pub(crate) fn append(&mut self, rows: impl Iterator<Item = [u32; W]>) -> Result<(), Failure> {
        let write = || {
            std::io::Seek::seek(&mut &self.file, std::io::SeekFrom::End(0))?;
            let mut to = BufWriter::with_capacity(1 << 20, &self.file);
            for n in rows.flatten() {
                to.write_all(&n.to_le_bytes())?;
            }
            to.flush()
        };
        at(&self.path, write())
    }

    pub(crate) fn sync(&self) -> Result<(), Failure> {
        at(&self.path, sync(&self.file, File::sync_data))
    }

    /// The rows from `from` on, `count` of them.
    #[expect(clippy::chunks_exact_to_as_chunks, reason = "the size follows from `W`, which a constant can't")]
    pub(crate) fn rows(&self, from: u32, count: usize) -> Result<Vec<[u32; W]>, Failure> {
        let mut bytes = vec![0; count * Self::ROW];
        at(&self.path, read_at(&self.file, &mut bytes, u64::from(from) * Self::ROW as u64))?;
        Ok(bytes.chunks_exact(Self::ROW).map(Self::row).collect())
    }

    fn row(bytes: &[u8]) -> [u32; W] {
        std::array::from_fn(|i| number(&bytes[i * 4..(i + 1) * 4]))
    }

    /// The row `n`, which has a whole block of rows around it.
    #[cold]
    pub(crate) fn get(&self, n: u32) -> [u32; W] {
        let block = n / BLOCK;
        let at = (n % BLOCK) as usize * Self::ROW;
        BLOCKS.with_borrow_mut(|kept| {
            kept.resize_with(KEPT, Block::default);
            let near = &mut kept[(block ^ self.id.wrapping_mul(21)) as usize % KEPT];
            if (near.0, near.1) != (self.id, block) {
                near.0 = 0;
                near.2.resize(BLOCK as usize * Self::ROW, 0);
                let from = u64::from(block) * u64::from(BLOCK) * Self::ROW as u64;
                if let Err(e) = read_at(&self.file, &mut near.2, from) {
                    lost(&self.path, &e);
                }
                (near.0, near.1) = (self.id, block);
            }
            Self::row(&near.2[at..at + Self::ROW])
        })
    }
}

/// What a state is known by, as in [`crate::states`].
type Key = [u32; 4];
/// A key in a file: the high half of its hash, which they are sorted by, the key, and the state's number.
pub(crate) type Entry = (u32, Key, u32);
const ENTRY: usize = 24;
/// How many are read at a time.
const PAGE: usize = 128;

/// The keys of states in a file, sorted. It never changes: with more keys another is made.
pub(crate) struct Keys {
    file: File,
    path: PathBuf,
    pub(crate) len: u64,
    /// The hash of the first key of each page, so that one page is read to find a key, or to know that it isn't there.
    firsts: Vec<u32>,
}

impl Keys {
    /// A file with the keys of `old` and those of `new`, which are sorted too, in `folder`. The old one is removed.
    pub(crate) fn merged(folder: &Path, old: Option<Self>, new: impl Iterator<Item = Entry>) -> Result<Self, Failure> {
        let first = folder.join("keys-0");
        let path = if old.as_ref().is_some_and(|o| o.path == first) { folder.join("keys-1") } else { first };
        let mut made = Self { file: open(&path, None)?, path, len: 0, firsts: Vec::new() };
        let mut had = old.as_ref().map(Self::entries).transpose()?;
        let mut had = std::iter::from_fn(|| had.as_mut()?.next()).peekable();
        let mut new = new.peekable();
        let mut to = BufWriter::with_capacity(1 << 20, &made.file);
        loop {
            let old_first = match (had.peek(), new.peek()) {
                (None, None) => break,
                (Some(Ok(a)), Some(b)) => a.0 <= b.0,
                (one, _) => one.is_some(),
            };
            let next = if old_first { had.next().transpose()? } else { new.next() };
            let Some((tag, key, state)) = next else { break };
            if made.len.is_multiple_of(PAGE as u64) {
                made.firsts.push(tag);
            }
            made.len += 1;
            for n in [tag].into_iter().chain(key).chain([state]) {
                at(&made.path, to.write_all(&n.to_le_bytes()))?;
            }
        }
        at(&made.path, to.flush())?;
        drop(to);
        if let Some(old) = &old {
            at(&old.path, std::fs::remove_file(&old.path))?;
        }
        Ok(made)
    }

    fn entry(bytes: &[u8]) -> Entry {
        let n = |i: usize| number(&bytes[i * 4..(i + 1) * 4]);
        (n(0), [n(1), n(2), n(3), n(4)], n(5))
    }

    /// All of them in order.
    fn entries(&self) -> Result<impl Iterator<Item = Result<Entry, Failure>>, Failure> {
        at(&self.path, std::io::Seek::rewind(&mut &self.file))?;
        let mut from = BufReader::with_capacity(1 << 20, &self.file);
        Ok((0..self.len).map(move |_| {
            let mut one = [0; ENTRY];
            at(&self.path, from.read_exact(&mut one))?;
            Ok(Self::entry(&one))
        }))
    }

    /// The number of the state with this key, whose hash has the high half `tag`.
    pub(crate) fn find(&self, tag: u32, key: &Key) -> Option<u32> {
        // Keys with one hash may start at the end of the page before the first one that starts with it.
        let mut page = self.firsts.partition_point(|&first| first < tag).saturating_sub(1);
        let mut bytes = [0; PAGE * ENTRY];
        while self.firsts.get(page).is_some_and(|&first| first <= tag) {
            let from = page as u64 * PAGE as u64;
            let count = usize::try_from(self.len - from).unwrap_or(PAGE).min(PAGE);
            let bytes = &mut bytes[..count * ENTRY];
            if let Err(e) = read_at(&self.file, bytes, from * ENTRY as u64) {
                lost(&self.path, &e);
            }
            let hash = |i: usize| number(&bytes[i * ENTRY..i * ENTRY + 4]);
            let (mut low, mut high) = (0, count);
            while low < high {
                let middle = usize::midpoint(low, high);
                if hash(middle) < tag { low = middle + 1 } else { high = middle }
            }
            for one in bytes[low * ENTRY..].as_chunks::<ENTRY>().0.iter().map(|one| Self::entry(one)) {
                if one.0 != tag {
                    return None;
                }
                if one.1 == *key {
                    return Some(one.2);
                }
            }
            page += 1;
        }
        None
    }
}

/// Bytes of a file that is written once, whole.
#[derive(Default)]
pub(crate) struct Bytes(pub(crate) Vec<u8>);

impl Bytes {
    pub(crate) fn num(&mut self, n: u32) {
        self.0.extend(n.to_le_bytes());
    }

    pub(crate) fn long(&mut self, n: u64) {
        self.0.extend(n.to_le_bytes());
    }

    pub(crate) fn text(&mut self, s: &str) {
        self.num(small(s.len()));
        self.0.extend(s.as_bytes());
    }

    pub(crate) fn nums(&mut self, all: impl ExactSizeIterator<Item = u32>) {
        self.num(small(all.len()));
        all.for_each(|n| self.num(n));
    }

    pub(crate) fn pairs(&mut self, all: &[(u32, u32)]) {
        self.num(small(all.len()));
        for &(a, b) in all {
            self.num(a);
            self.num(b);
        }
    }
}

/// Reads what [`Bytes`] has.
pub(crate) struct From<R>(pub(crate) R);

impl<R: Read> From<R> {
    pub(crate) fn num(&mut self) -> std::io::Result<u32> {
        let mut n = [0; 4];
        self.0.read_exact(&mut n)?;
        Ok(u32::from_le_bytes(n))
    }

    pub(crate) fn long(&mut self) -> std::io::Result<u64> {
        let mut n = [0; 8];
        self.0.read_exact(&mut n)?;
        Ok(u64::from_le_bytes(n))
    }

    pub(crate) fn text(&mut self) -> std::io::Result<String> {
        let len = self.num()?;
        // A wrong length ends with the file, and takes no memory before that.
        let mut bytes = Vec::new();
        (&mut self.0).take(len.into()).read_to_end(&mut bytes)?;
        if bytes.len() != len as usize {
            return Err(ErrorKind::UnexpectedEof.into());
        }
        String::from_utf8(bytes).map_err(|e| Error::new(ErrorKind::InvalidData, e))
    }

    /// As many of what `one` reads as the number before them says.
    pub(crate) fn many<T>(&mut self, one: impl Fn(&mut Self) -> std::io::Result<T>) -> std::io::Result<Vec<T>> {
        let len = self.num()?;
        (0..len).map(|_| one(self)).collect()
    }

    pub(crate) fn nums(&mut self) -> std::io::Result<Vec<u32>> {
        self.many(Self::num)
    }

    pub(crate) fn pairs(&mut self) -> std::io::Result<Vec<(u32, u32)>> {
        self.many(|from| Ok((from.num()?, from.num()?)))
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// A folder of one test, without what an earlier run left there.
    pub(crate) fn folder(test: &str) -> PathBuf {
        let out = std::env::current_exe().expect("the path of the tests");
        let dir = out.ancestors().nth(3).expect("cargo's folder").join("tmp").join(format!("disk-{test}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("make the test directory");
        dir
    }

    /// Keys with one hash are told apart, also where they go over from one page to the next.
    #[test]
    fn keys_in_a_file_are_found_whole() {
        let dir = folder("keys");
        // Every third hash, with 300 keys of the hash 600 among them.
        let entry = |i: u32| if i < 200 { (i * 3, [i, 0, 0, 1], i) } else { (600 + i.saturating_sub(500) * 3, [i, 7, 7, 7], i) };
        let all: Vec<Entry> = (0..1000).map(entry).collect();
        assert!(all.is_sorted_by_key(|e| e.0));
        let mut keys = None;
        for part in 0..3 {
            keys = Some(Keys::merged(&dir, keys, all.iter().filter(|e| e.2 % 3 == part).copied()).expect("write the keys"));
        }
        let keys = keys.expect("a file");
        assert_eq!(keys.len, 1000);
        for (tag, key, n) in all {
            assert_eq!(keys.find(tag, &key), Some(n));
            assert_eq!(keys.find(tag, &[n, 9, 9, 9]), None);
            assert_eq!(keys.find(tag + 1, &key), None);
        }
        assert_eq!(keys.find(u32::MAX, &[0; 4]), None);
        std::fs::remove_dir_all(dir).expect("remove the test directory");
    }

    #[test]
    fn a_folder_is_one_checks_and_keeps_its_checkpoint() {
        let dir = folder("folder");
        assert!(matches!(Folder::open(&dir, true), Err(Refused::Without)));
        let one = Folder::open(&dir, false).ok().expect("a folder");
        assert!(matches!(Folder::open(&dir, false), Err(Refused::InUse)));
        std::fs::write(dir.join(CHECKPOINT), "").expect("write a file");
        std::fs::write(dir.join("other"), "").expect("write a file");
        drop(one);
        assert!(matches!(Folder::open(&dir, false), Err(Refused::Holds)));
        let one = Folder::open(&dir, true).ok().expect("a folder");
        one.clear().expect("remove its files");
        assert!(!one.has_checkpoint() && dir.join("other").exists());
        std::fs::remove_dir_all(dir).expect("remove the test directory");
    }

    /// What is there before any check was is somebody's, and stays.
    #[test]
    fn a_folder_with_files_of_others_is_refused() {
        let dir = folder("strays");
        std::fs::write(dir.join("values"), "mine").expect("write a file");
        assert!(matches!(Folder::open(&dir, false), Err(Refused::Strays(file)) if file == dir.join("values")));
        assert_eq!(std::fs::read_to_string(dir.join("values")).expect("read it"), "mine");
        assert!(!dir.join(LOCK).exists());
        std::fs::remove_dir_all(dir).expect("remove the test directory");
    }

    #[test]
    fn a_text_that_is_cut_off_is_an_error() {
        let mut to = Bytes::default();
        to.text("a text");
        to.0.pop();
        assert_eq!(From(&to.0[..]).text().expect_err("no text").kind(), ErrorKind::UnexpectedEof);
    }
}
