//! `--checkpoint` and `--recover`: a search that stopped goes on from what it last wrote to its folder. The states are in their
//! files ([`States::save`]), which only get longer, as are the values and the steps; `checkpoint` says how much of each counts and
//! where the search was. It is replaced once all that it speaks of is on disk, so there is always a whole one.
//!
//! States are made of the numbers of values. So the values are read back in the order of their numbers, and those that the
//! spec was compiled with must have the numbers that they had: if not, it isn't the same spec, or not the same tlala.

use crate::disk::{self, Bytes, CHECKPOINT, Failure, From, at};
use crate::live::Steps;
use crate::program::{ActId, Lib, Op, Program};
use crate::states::States;
use crate::value::{Data, Sym, Val, Values};
use std::fs::File;
use std::io::{BufReader, BufWriter, Error, ErrorKind, Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::sync::OnceLock;

/// What a checkpoint begins with. A new number refuses the older ones: in 1, an initial state of four
/// variables of -1 could have the number that says a state came from nowhere (#315), and 2 doesn't say which actions were taken.
const FORMAT: &str = "tlala checkpoint 3";

/// Where a search is between two levels, or in one.
#[derive(Default, Clone, PartialEq, Debug)]
pub(crate) struct Place {
    pub(crate) depth: u32,
    /// After the last state of the level.
    pub(crate) end: u32,
    /// The states of the level that aren't gone on from yet, as ranges for each thread to take.
    pub(crate) left: Vec<Vec<(u32, u32)>>,
    /// Those of the next level that were found, as the thread that found them has them.
    pub(crate) found: Vec<Vec<(u32, u32)>>,
}

/// What a checkpoint says besides what is in the other files.
#[derive(Default, Clone, PartialEq, Debug)]
pub(crate) struct Saved {
    /// The variables in the order that the states have them in.
    pub(crate) order: Vec<u32>,
    pub(crate) sizes: [u32; 3],
    /// How many initial states there are, and how many were generated.
    pub(crate) initial: (u32, u64),
    pub(crate) generated: u64,
    pub(crate) place: Place,
    /// The first state of each level.
    pub(crate) levels: Vec<u32>,
    pub(crate) merged: Vec<(u32, Vec<Val>)>,
    /// The actions that a step was of ([`crate::eval::Worker::taken`]).
    pub(crate) taken: Vec<ActId>,
}

/// The files of values and steps, which a checkpoint adds to.
pub(crate) struct Log {
    values: File,
    steps: File,
    /// How many values, and how many lists of steps, are written.
    written: (u32, usize),
}

/// Why a search can't go on from a checkpoint.
pub(crate) enum Unfit {
    Failed(Failure),
    /// It is of another check: what differs.
    Other(&'static str),
}

impl std::convert::From<Failure> for Unfit {
    fn from(e: Failure) -> Self {
        Self::Failed(e)
    }
}

/// Why a search of this spec can't be stopped and gone on from, if so.
pub(crate) fn refused(p: &Program, reads_environment: bool) -> Option<&'static str> {
    let uses = |is: fn(Lib) -> bool| p.nodes.iter().any(|n| matches!(n.op, Op::Lib(lib) if is(lib)));
    if crate::recall::is_in_order(p) {
        Some("it sets a register, writes files, runs programs or asks how much of the check is done, which a checkpoint doesn't have")
    } else if uses(|lib| matches!(lib, Lib::RandomElement | Lib::RandomPick | Lib::JavaTime)) {
        Some("it uses what is random, or the time, which would be another after the checkpoint")
    } else if uses(|lib| matches!(lib, Lib::Read(..))) {
        Some("it reads a file, which may be another after the checkpoint")
    } else if reads_environment {
        Some("it can read `IOEnv`, whose values may be secrets and would be in the checkpoint")
    } else {
        None
    }
}

impl Log {
    pub(crate) fn new(folder: &Path) -> Result<Self, Failure> {
        let open = |name| disk::open(&folder.join(name), None);
        Ok(Self { values: open("values")?, steps: open("steps")?, written: (0, 0) })
    }

    /// Makes a checkpoint in `folder` in place of the one that is there. `inputs` is what was checked.
    pub(crate) fn save(
        &mut self,
        folder: &Path,
        inputs: &str,
        saved: &Saved,
        (values, states, steps): (&Values, &mut States, &[Steps]),
    ) -> Result<(), Failure> {
        states.save()?;
        let len = values.len();
        let new = (self.written.0..len).map(|n| data(values.numbered(n)));
        let values_end = at(&folder.join("values"), append(&self.values, new))?;
        let new = steps[self.written.1..].iter().map(|s| {
            let mut to = Bytes::default();
            to.pairs(&s.from);
            to.nums(s.to.iter().copied());
            to
        });
        let steps_end = at(&folder.join("steps"), append(&self.steps, new))?;
        self.written = (len, steps.len());

        let mut to = Bytes::default();
        to.text(FORMAT);
        to.text(inputs);
        to.num(len);
        to.long(values_end);
        to.long(steps.len() as u64);
        to.long(steps_end);
        to.nums(saved.order.iter().copied());
        for n in saved.sizes {
            to.num(n);
        }
        to.num(saved.initial.0);
        to.long(saved.initial.1);
        to.long(saved.generated);
        to.num(saved.place.depth);
        to.num(saved.place.end);
        for lists in [&saved.place.left, &saved.place.found] {
            to.num(crate::lexer::small(lists.len()));
            for list in lists {
                to.pairs(list);
            }
        }
        to.nums(saved.levels.iter().copied());
        to.num(crate::lexer::small(saved.merged.len()));
        for (n, state) in &saved.merged {
            to.num(*n);
            to.nums(state.iter().map(|v| v.0));
        }
        to.nums(saved.taken.iter().copied());
        let new = folder.join("checkpoint.new");
        let write = || {
            let mut file = File::create(&new)?;
            file.write_all(&to.0)?;
            disk::sync(&file, File::sync_all)
        };
        at(&new, write())?;
        let name = folder.join(CHECKPOINT);
        at(&name, std::fs::rename(&new, &name))?;
        // The new name is on disk once the folder is.
        #[cfg(unix)]
        at(folder, File::open(folder).and_then(|f| disk::sync(&f, File::sync_all)))?;
        Ok(())
    }

    /// Reads the checkpoint in `folder`, and gives the values the numbers that they had. No other may have been made since the
    /// spec was compiled.
    pub(crate) fn recover(folder: &Path, inputs: &str, values: &Values) -> Result<(Self, Saved, Vec<Steps>), Unfit> {
        let name = folder.join(CHECKPOINT);
        let mut from = From(BufReader::new(at(&name, File::open(&name))?));
        let wrong = |e: Error| match e.kind() {
            ErrorKind::UnexpectedEof => Error::new(e.kind(), "it isn't a whole checkpoint"),
            _ => e,
        };
        if at(&name, from.text().map_err(wrong))? != FORMAT {
            return Err(Unfit::Other("it is of another version of tlala"));
        }
        if at(&name, from.text().map_err(wrong))? != inputs {
            return Err(Unfit::Other("the spec, a module that it reads, the config, an option or the version of tlala has changed since"));
        }
        let mut read = || -> std::io::Result<_> {
            let values = (from.num()?, from.long()?);
            let steps = (from.long()?, from.long()?);
            let order = from.nums()?;
            let sizes = [from.num()?, from.num()?, from.num()?];
            let initial = (from.num()?, from.long()?);
            let generated = from.long()?;
            let (depth, end) = (from.num()?, from.num()?);
            let left = from.many(From::pairs)?;
            let found = from.many(From::pairs)?;
            let levels = from.nums()?;
            let merged = from.many(|from| Ok((from.num()?, vals(from)?)))?;
            let taken = from.nums()?;
            let place = Place { depth, end, left, found };
            Ok((values, steps, Saved { order, sizes, initial, generated, place, levels, merged, taken }))
        };
        let ((count, values_end), (lists, steps_end), saved) = at(&name, read().map_err(wrong))?;

        let name = folder.join("values");
        let file = disk::open(&name, Some(values_end))?;
        let compiled = values.len();
        let mut from = From(BufReader::new(&file));
        for n in 0..count {
            let one = at(&name, value(&mut from))?;
            if n >= compiled {
                values.restore(one);
            } else if data(&one).0 != data(values.numbered(n)).0 {
                // Whether a set was written out by now says nothing.
                return Err(Unfit::Other("its values aren't those that the spec starts with now"));
            }
        }
        if count < compiled {
            return Err(Unfit::Other("its values aren't those that the spec starts with now"));
        }
        let name = folder.join("steps");
        let steps_file = disk::open(&name, Some(steps_end))?;
        let mut from = From(BufReader::new(&steps_file));
        let steps: std::io::Result<Vec<Steps>> = (0..lists).map(|_| Ok(Steps::untagged(from.pairs()?, from.nums()?))).collect();
        let steps = at(&name, steps)?;
        Ok((Self { values: file, steps: steps_file, written: (count, steps.len()) }, saved, steps))
    }
}

/// Adds `new` to a file and sees to it that it is on disk; where the file ends then.
fn append(mut file: &File, new: impl Iterator<Item = Bytes>) -> std::io::Result<u64> {
    file.seek(SeekFrom::End(0))?;
    let mut to = BufWriter::new(file);
    for one in new {
        to.write_all(&one.0)?;
    }
    to.flush()?;
    drop(to);
    disk::sync(file, File::sync_data)?;
    file.stream_position()
}

/// A value, by its parts, which have lower numbers.
fn data(data: &Data) -> Bytes {
    let mut to = Bytes::default();
    let mut put = |what: u32, more: &[u32], vals: Option<&[Val]>| {
        to.num(what);
        for &n in more {
            to.num(n);
        }
        if let Some(vals) = vals {
            to.nums(vals.iter().map(|v| v.0));
        }
    };
    match data {
        Data::Bool(b) => put(0, &[u32::from(*b)], None),
        Data::Big(n) => put(1, &[n.cast_unsigned()], None),
        Data::Str(s) => {
            put(2, &[], None);
            to.text(s);
        }
        Data::Model(s) => {
            put(3, &[], None);
            to.text(s);
        }
        Data::Set(v) => put(4, &[], Some(v)),
        Data::Seq(v) => put(5, &[], Some(v)),
        Data::Fun(d, v) => put(6, &[d.0], Some(v)),
        Data::Sym(s) => match &s.0 {
            Sym::Range(a, b) => put(7, &[a.cast_unsigned(), b.cast_unsigned()], None),
            Sym::Nat => put(8, &[], None),
            Sym::Int => put(9, &[], None),
            Sym::Strings => put(10, &[], None),
            Sym::Subsets(a) => put(11, &[a.0], None),
            Sym::Functions(a, b) => put(12, &[a.0, b.0], None),
            Sym::Records(names, v) => put(13, &[names.0], Some(v)),
            Sym::Product(v) => put(14, &[], Some(v)),
            Sym::Seqs(a) => put(15, &[a.0], None),
            Sym::Cup(a, b) => put(16, &[a.0, b.0], None),
            Sym::Cap(a, b) => put(17, &[a.0, b.0], None),
            Sym::Minus(a, b) => put(18, &[a.0, b.0], None),
        },
    }
    to
}

fn vals<R: Read>(from: &mut From<R>) -> std::io::Result<Vec<Val>> {
    from.many(|from| Ok(Val(from.num()?)))
}

/// Reads what [`data`] wrote.
fn value<R: Read>(from: &mut From<R>) -> std::io::Result<Data> {
    let what = from.num()?;
    let mut one = || from.num().map(Val);
    let sym = match what {
        0 => return Ok(Data::Bool(one()?.0 != 0)),
        1 => return Ok(Data::Big(one()?.0.cast_signed())),
        2 => return Ok(Data::Str(from.text()?.into())),
        3 => return Ok(Data::Model(from.text()?.into())),
        4 => return Ok(Data::Set(vals(from)?.into())),
        5 => return Ok(Data::Seq(vals(from)?.into())),
        6 => return Ok(Data::Fun(one()?, vals(from)?.into())),
        7 => Sym::Range(one()?.0.cast_signed(), one()?.0.cast_signed()),
        8 => Sym::Nat,
        9 => Sym::Int,
        10 => Sym::Strings,
        11 => Sym::Subsets(one()?),
        12 => Sym::Functions(one()?, one()?),
        13 => Sym::Records(one()?, vals(from)?.into()),
        14 => Sym::Product(vals(from)?.into()),
        15 => Sym::Seqs(one()?),
        16 => Sym::Cup(one()?, one()?),
        17 => Sym::Cap(one()?, one()?),
        18 => Sym::Minus(one()?, one()?),
        _ => return Err(Error::new(ErrorKind::InvalidData, format!("there is no value of the kind {what}"))),
    };
    Ok(Data::Sym(Box::new((sym, OnceLock::new()))))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::{EMPTY_SEQ, EMPTY_SET};

    /// A value of each kind is the same once it is read back, with the number that it had, and is found by it.
    #[test]
    fn values_have_their_numbers_again() {
        let had = Values::new();
        let (a, b) = (had.str("a \u{e9}\n"), had.model("m"));
        let two = had.sorted_set(&[had.int(1), had.int(i32::MIN)]);
        let some_of_each = |v: &Values| {
            let names = v.sorted_set(&[a, b]);
            vec![
                v.seq(&[a, two]),
                v.fun(names, &[EMPTY_SEQ, EMPTY_SET]),
                v.sym(&Sym::Range(-3, i32::MAX)),
                v.sym(&Sym::Nat),
                v.sym(&Sym::Int),
                v.sym(&Sym::Strings),
                v.sym(&Sym::Subsets(two)),
                v.sym(&Sym::Functions(two, names)),
                v.sym(&Sym::Records(names, [two, names].into())),
                v.sym(&Sym::Product([two, two].into())),
                v.sym(&Sym::Seqs(two)),
                v.sym(&Sym::Cup(two, names)),
                v.sym(&Sym::Cap(two, names)),
                v.sym(&Sym::Minus(two, names)),
            ]
        };
        let made = some_of_each(&had);
        let bytes: Vec<u8> = (0..had.len()).flat_map(|n| data(had.numbered(n)).0).collect();
        let mut from = From(&bytes[..]);
        let has = Values::new();
        for n in 0..had.len() {
            let one = value(&mut from).expect("a value");
            assert_eq!(one, *had.numbered(n));
            if n >= 4 {
                has.restore(one);
            }
        }
        assert_eq!(from.0, b"");
        assert_eq!((has.str("a \u{e9}\n"), has.model("m"), some_of_each(&has)), (a, b, made));
        assert_eq!(has.len(), had.len());
    }
}
