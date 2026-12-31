//! Sets of variables, by number. Those of a part of a program have each variable. What changes from one state to the next
//! is asked for each step, so it is a number of 128 bits, whose last one stands for all variables from there on: a
//! change of one may count for another, which is then compared, and never the other way round.

/// The variables that have a bit of their own in [`bit`].
const APART: u32 = u128::BITS - 1;

/// The bit of the variable `v` in a set of what changes.
pub(crate) fn bit(v: u32) -> u128 {
    1 << v.min(APART)
}

/// The bits of the variables that differ from one state to another.
pub(crate) fn changed<T: PartialEq>(from: &[T], to: &[T]) -> u128 {
    (0..).zip(from.iter().zip(to)).filter(|(_, (a, b))| a != b).fold(0, |all, (v, _)| all | bit(v))
}

/// A set of variables.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub(crate) struct Vars {
    first: u128,
    /// Those from the 128th on, up to the last that has any.
    more: Vec<u128>,
}

impl Vars {
    pub(crate) fn one(v: u32) -> Self {
        let mut all = Self::default();
        all.add(v);
        all
    }

    /// The first `n`.
    pub(crate) fn first(n: u32) -> Self {
        let word = |at: u32| match n.saturating_sub(at * u128::BITS) {
            0 => 0,
            left => u128::MAX >> (u128::BITS - left.min(u128::BITS)),
        };
        Self { first: word(0), more: (1..n.div_ceil(u128::BITS)).map(word).collect() }
    }

    pub(crate) fn add(&mut self, v: u32) {
        let at = (v / u128::BITS) as usize;
        let word = if at == 0 {
            &mut self.first
        } else {
            if self.more.len() < at {
                self.more.resize(at, 0);
            }
            &mut self.more[at - 1]
        };
        *word |= 1 << (v % u128::BITS);
    }

    pub(crate) fn add_all(&mut self, other: &Self) {
        self.first |= other.first;
        if self.more.len() < other.more.len() {
            self.more.resize(other.more.len(), 0);
        }
        self.more.iter_mut().zip(&other.more).for_each(|(a, b)| *a |= b);
    }

    pub(crate) fn has(&self, v: u32) -> bool {
        let at = (v / u128::BITS) as usize;
        let word = if at == 0 { self.first } else { self.more.get(at - 1).copied().unwrap_or(0) };
        word >> (v % u128::BITS) & 1 == 1
    }

    /// Those that are in both.
    pub(crate) fn both(&self, other: &Self) -> Self {
        let mut more: Vec<u128> = self.more.iter().zip(&other.more).map(|(a, b)| a & b).collect();
        // Equal sets are written in one way.
        more.truncate(more.iter().rposition(|&word| word != 0).map_or(0, |last| last + 1));
        Self { first: self.first & other.first, more }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.first == 0 && self.more.is_empty()
    }

    pub(crate) fn len(&self) -> usize {
        self.more.iter().fold(self.first.count_ones(), |sum, word| sum + word.count_ones()) as usize
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = u32> {
        (0..).zip(std::iter::once(&self.first).chain(&self.more)).flat_map(|(at, &word)| {
            let mut left = word;
            std::iter::from_fn(move || {
                let v = left.trailing_zeros();
                left &= left.wrapping_sub(1);
                (v < u128::BITS).then_some(at * u128::BITS + v)
            })
        })
    }

    /// Their [`bit`]s.
    pub(crate) fn bits(&self) -> u128 {
        self.first | if self.more.is_empty() { 0 } else { bit(APART) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_set_has_what_was_added() {
        let all = [0, 1, 126, 127, 128, 129, 255, 256, 700];
        let mut set = Vars::default();
        assert!(set.is_empty() && set.bits() == 0);
        for (i, &v) in all.iter().enumerate() {
            assert!(!set.has(v), "{v}");
            set.add(v);
            assert_eq!(set.iter().collect::<Vec<_>>(), all[..=i]);
            assert!(set.has(v) && set.bits() & bit(v) != 0 && Vars::one(v).bits() == bit(v), "{v}");
        }
        assert!(!set.has(2) && !set.has(10_000));
        assert_eq!(set.len(), all.len());
        for n in [0, 1, 127, 128, 129, 256, 300] {
            let mut each = Vars::default();
            (0..n).for_each(|v| each.add(v));
            assert_eq!(Vars::first(n), each, "{n}");
            assert_eq!(each.iter().collect::<Vec<_>>(), (0..n).collect::<Vec<_>>());
            assert_eq!(each.len(), n as usize);
        }
    }

    #[test]
    fn equal_sets_are_equal_however_they_were_made() {
        let of = |all: &[u32]| {
            let mut set = Vars::default();
            for &v in all {
                set.add(v);
            }
            set
        };
        assert_eq!(of(&[3, 200, 500]).both(&of(&[3, 200, 400])), of(&[200, 3]));
        assert_eq!(of(&[3, 500]).both(&of(&[3, 400])), of(&[3]));
        assert!(of(&[500]).both(&of(&[400])).is_empty());
        let mut sum = of(&[3]);
        sum.add_all(&of(&[500, 4]));
        assert_eq!(sum, of(&[3, 4, 500]));
        sum.add_all(&of(&[5]));
        assert_eq!(sum, of(&[3, 4, 5, 500]));
    }

    /// Those that share a bit may seem to change with each other, but none changes unseen.
    #[test]
    fn a_change_is_never_missed() {
        let from = vec![0; 300];
        assert_eq!(changed(&from, &from), 0);
        for v in 0..300 {
            let mut to = from.clone();
            to[v as usize] = 1;
            assert_eq!(changed(&from, &to), bit(v));
        }
        assert!(bit(126) != bit(127) && bit(127) == bit(299));
    }
}
