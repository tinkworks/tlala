//! What the values of a variable are made of, in all states together: whether a value can be compared with each of them, asked once
//! and not of every pair. TLC stops where it compares `1` with `"a"`, so what leaves a comparison out has to know that it can't fail.

use crate::recall::How;
use crate::states::States;
use crate::value::{Data, Sym, Val, Values};
use std::collections::{BTreeMap, HashSet};

/// What some values are made of. Two that [`Kind::or`] puts together can be compared, whichever of their values are taken.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Kind {
    /// What an empty set has in it, and a model value, which differs from every other value.
    Any,
    Int,
    Bool,
    Str,
    Set(Box<Kind>),
    /// For each place: two are compared only if they are as long.
    Seq(Vec<Kind>),
    /// What the arguments are, and the values by argument. An empty one is a sequence.
    Fun(Box<Kind>, BTreeMap<u32, Kind>),
}

/// The most parts that are looked at in one value.
const PARTS: usize = 1 << 12;

impl Kind {
    /// What `v` is made of, if that is known. `parts` is how many more may be looked at.
    fn of(vals: &Values, v: Val, parts: &mut usize) -> Option<Self> {
        *parts = parts.checked_sub(1)?;
        let mut each = |all: &[Val]| all.iter().map(|&v| Self::of(vals, v, parts)).collect::<Option<Vec<_>>>();
        Some(match vals.data(v) {
            None | Some(Data::Big(_)) => Self::Int,
            Some(Data::Bool(_)) => Self::Bool,
            Some(Data::Str(_)) => Self::Str,
            Some(Data::Model(_)) => Self::Any,
            Some(Data::Set(all)) => Self::Set(Box::new(each(all)?.into_iter().try_fold(Self::Any, Self::or)?)),
            Some(Data::Seq(all)) => Self::Seq(each(all)?),
            Some(Data::Fun(names, all)) => {
                let names = vals.as_set(*names)?;
                let args = each(names)?.into_iter().map(Some).reduce(|a, b| a?.or_arg(b?))??;
                Self::Fun(Box::new(args), names.iter().map(|v| v.0).zip(each(all)?).collect())
            }
            Some(Data::Sym(sym)) => match sym.0 {
                Sym::Range(..) => Self::Set(Box::new(Self::Int)),
                _ => return None,
            },
        })
    }

    /// What values of either are made of, if each can be compared with each.
    fn or(self, other: Self) -> Option<Self> {
        Some(match (self, other) {
            (Self::Any, kind) | (kind, Self::Any) => kind,
            (Self::Set(a), Self::Set(b)) => Self::Set(Box::new(a.or(*b)?)),
            (Self::Seq(a), Self::Seq(b)) => {
                let (mut long, short) = if a.len() < b.len() { (b, a) } else { (a, b) };
                for (to, kind) in long.iter_mut().zip(short) {
                    *to = std::mem::replace(to, Self::Any).or(kind)?;
                }
                Self::Seq(long)
            }
            (Self::Seq(none), fun @ Self::Fun(..)) | (fun @ Self::Fun(..), Self::Seq(none)) if none.is_empty() => fun,
            (Self::Fun(args, mut all), Self::Fun(others, more)) => {
                let args = args.or_arg(*others)?;
                for (x, kind) in more {
                    let to = all.entry(x).or_insert(Self::Any);
                    *to = std::mem::replace(to, Self::Any).or(kind)?;
                }
                Self::Fun(Box::new(args), all)
            }
            (a, b) if a == b => a,
            _ => return None,
        })
    }

    /// The same for what functions are given: TLC fails where it compares a record with another function, though that is of model
    /// values.
    fn or_arg(self, other: Self) -> Option<Self> {
        if (self == Self::Any) == (other == Self::Any) { self.or(other) } else { None }
    }

    /// Whether `v` can be compared with each value that is made of this.
    fn fits(&self, vals: &Values, v: Val) -> bool {
        Self::of(vals, v, &mut PARTS.clone()).and_then(|kind| kind.or(self.clone())).is_some()
    }
}

/// What a value is, whatever is in it: a change can be made only to one.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Form {
    Set,
    Seq,
    Fun,
    Other,
}

impl Form {
    fn of(vals: &Values, v: Val) -> Self {
        match vals.data(v) {
            Some(Data::Set(_) | Data::Sym(_)) => Self::Set,
            Some(Data::Seq(_)) => Self::Seq,
            Some(Data::Fun(..)) => Self::Fun,
            _ => Self::Other,
        }
    }
}

/// What all values of a variable are.
struct All {
    kind: Kind,
    /// Only if it is of each.
    form: Option<Form>,
}

impl All {
    fn new(vals: &Values, v: Val) -> Option<Self> {
        Some(Self { kind: Kind::of(vals, v, &mut PARTS.clone())?, form: Some(Form::of(vals, v)) })
    }

    fn or(self, other: Self) -> Option<Self> {
        Some(Self { kind: self.kind.or(other.kind)?, form: self.form.filter(|&form| other.form == Some(form)) })
    }
}

/// What the values of each variable are made of, or none if two can't be compared or that isn't known.
pub(crate) struct Kinds(Vec<Option<All>>);

impl Kinds {
    /// Of all states.
    pub(crate) fn new(vals: &Values, states: &States) -> Self {
        // One without a value is none of these yet.
        let mut all: Vec<Option<Option<All>>> = states.places().iter().map(|_| Some(None)).collect();
        // Few values are new: each is looked at once for each variable.
        let mut seen: HashSet<(u32, Val)> = HashSet::new();
        states.each_value(|var, v| {
            let known = &mut all[var as usize];
            if known.is_some() && seen.insert((var, v)) {
                let new = All::new(vals, v);
                *known = match known.take().flatten() {
                    None => new,
                    Some(known) => new.and_then(|new| known.or(new)),
                }
                .map(Some);
            }
        });
        Self(all.into_iter().map(Option::flatten).collect())
    }

    /// Whether all values of each variable can be compared with each other.
    pub(crate) fn are_known(&self) -> bool {
        self.0.iter().all(Option::is_some)
    }

    /// Whether a change can be made to any value of the variable, and what that makes of it can be compared with each of its values.
    /// A change is noted before it is made: where the action can't be taken, it never is.
    pub(crate) fn fits(&self, vals: &Values, var: u32, how: How) -> bool {
        let Some(All { kind, form }) = &self.0[var as usize] else { return false };
        match (how, kind, form) {
            (How::Becomes(v), kind, _) => kind.fits(vals, v),
            (How::At(x, v), Kind::Fun(_, all), Some(Form::Fun)) => all.get(&x.0).is_some_and(|kind| kind.fits(vals, v)),
            // Which place it is, and where the last one is, differs from value to value.
            (How::At(x, _), Kind::Seq(_), _) if vals.as_int(x).is_none() => false,
            (How::At(_, v) | How::Push(v), Kind::Seq(all), Some(Form::Seq)) => all.iter().all(|kind| kind.fits(vals, v)),
            (How::Add(v) | How::Drop(v), Kind::Set(kind), Some(Form::Set)) => kind.fits(vals, v),
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Numbers that are the same each time.
    struct Draw(u64);

    impl Draw {
        fn below(&mut self, n: u32) -> u32 {
            self.0 = self.0.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
            u32::try_from((self.0 >> 33) % u64::from(n)).expect("less than `n`")
        }

        /// A value of any kind, or none if its parts can't be in one set.
        fn value(&mut self, vals: &Values, deep: u32) -> Option<Val> {
            let some = |draw: &mut Self| (0..draw.below(3)).map(|_| draw.value(vals, deep - 1)).collect::<Option<Vec<_>>>();
            Some(match if deep == 0 { self.below(4) } else { self.below(8) } {
                0 => vals.int(i32::try_from(self.below(3)).expect("small")),
                1 => vals.str(["a", "b"][self.below(2) as usize]),
                2 => Val::bool(self.below(2) == 0),
                3 => vals.model(["m", "n"][self.below(2) as usize]),
                4 | 5 => vals.set(&mut some(self)?).ok()?,
                6 => vals.seq(&some(self)?),
                _ => {
                    let all: Vec<(Val, Val)> = some(self)?.into_iter().zip(some(self)?).collect();
                    vals.fun_of(&all).ok()?
                }
            })
        }
    }

    /// No comparison fails of two values whose kinds go together, nor of what is made of three.
    #[test]
    fn what_goes_together_can_be_compared() {
        let (vals, draw) = (Values::new(), &mut Draw(1));
        let kind = |v: Val| Kind::of(&vals, v, &mut PARTS.clone());
        let (mut together, mut apart, mut fail) = (0, 0, 0);
        for _ in 0..200_000 {
            let Some(all) = (0..3).map(|_| draw.value(&vals, 3)).collect::<Option<Vec<_>>>() else { continue };
            let fails = all.iter().any(|&a| all.iter().any(|&b| vals.eq(a, b).is_err()));
            fail += u32::from(fails);
            if all.iter().try_fold(Kind::Any, |known, &v| known.or(kind(v)?)).is_some() {
                let show = || all.iter().map(|&v| vals.show(v)).collect::<Vec<_>>();
                assert!(!fails, "{:?}", show());
                together += 1;
            } else {
                apart += 1;
            }
        }
        assert!(together > 5000 && apart > 5000 && fail > 5000, "{together} {apart} {fail}");
    }

    /// What a change makes of any value is compared with each value: it fits only if none of these fails.
    #[test]
    fn a_change_that_fits_can_be_compared() {
        let (vals, draw) = (Values::new(), &mut Draw(2));
        let (mut fits, mut not) = ([0; 5], 0);
        for _ in 0..1_500_000 {
            let Some(all) = (0..3).map(|_| draw.value(&vals, 2)).collect::<Option<Vec<_>>>() else { continue };
            let one = |v: Val| All::new(&vals, v);
            let Some(known) = one(all[0]).and_then(|a| a.or(one(all[1])?)?.or(one(all[2])?)) else { continue };
            let (Some(x), Some(v)) = (draw.value(&vals, 1), draw.value(&vals, 1)) else { continue };
            let which = draw.below(5) as usize;
            let how = [How::Becomes(v), How::At(x, v), How::Add(v), How::Drop(v), How::Push(v)][which];
            if !Kinds(vec![Some(known)]).fits(&vals, 0, how) {
                not += 1;
                continue;
            }
            for &old in &all {
                let Ok(made) = crate::recall::apply(&vals, old, how) else { panic!("{how:?} of {}", vals.show(old)) };
                fits[which] += 1;
                for &other in &all {
                    assert!(vals.eq(made, other).is_ok(), "{how:?}: {} and {}", vals.show(made), vals.show(other));
                }
            }
        }
        assert!(fits.iter().all(|&n| n > 200) && not > 5000, "{fits:?} {not}");
    }
}
