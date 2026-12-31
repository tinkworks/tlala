//! Finds the state that stands for all that are the same but for the names of model values, for a `SYMMETRY`.
//!
//! Of the states that the ways to rename lead to, it is the least: by the first variable, then by the second, and so
//! on. So a variable is renamed only in the ways that gave the least of those before it, and most often one is left
//! after the first few. Which these are follows from the ways that were left and the variable's value, and is
//! remembered. The order is of the numbers of the parts of a value, so of all the ways only the least is kept as a value.

use crate::lexer::small;
use crate::table::hash;
use crate::value::{Data, Out, UNSET, Val, Values};
use std::collections::HashMap;
use std::sync::Arc;

/// How many renamed values, and how many least ones, a thread remembers.
const KNOWN: usize = 1 << 16;
/// How many numbers of ways it remembers before it starts again.
const MOST: usize = 1 << 20;
/// No way, and no set of ways, has this number.
const NONE: u32 = u32::MAX;

/// What one thread remembers of renaming.
pub(crate) struct Renaming {
    /// Values with another name for each model value: the way, from and to.
    renamed: Vec<(u32, Val, Val)>,
    /// Sets of ways, by number: the first has them all. The ways are the program's, after the one that changes nothing.
    sets: Vec<Arc<[u32]>>,
    numbers: HashMap<Arc<[u32]>, u32>,
    /// How many ways `sets` has in all.
    size: usize,
    /// For a set of ways and a value: the least that they make of it, and the ways that do.
    least: Vec<(u32, Val, Val, u32)>,
    /// The parts of the least value so far, and of the one that is compared with it.
    best: Vec<u64>,
    parts: Vec<u64>,
}

impl Renaming {
    pub(crate) fn new(ways: usize) -> Self {
        let mut new = Self {
            renamed: vec![(NONE, UNSET, UNSET); KNOWN],
            sets: Vec::new(),
            numbers: HashMap::new(),
            size: 0,
            least: vec![(NONE, UNSET, UNSET, NONE); KNOWN],
            best: Vec::new(),
            parts: Vec::new(),
        };
        new.number((0..=small(ways)).collect());
        new
    }

    fn number(&mut self, ways: Arc<[u32]>) -> u32 {
        if let Some(&n) = self.numbers.get(&ways) {
            return n;
        }
        let n = small(self.sets.len());
        self.size += ways.len();
        self.sets.push(ways.clone());
        self.numbers.insert(ways, n);
        n
    }

    /// The state that stands for `state`, where `ways` are the names that each way changes. With an `order` of the variables
    /// it is TLC's: the least by those in that order, and by TLC's order of values.
    pub(crate) fn stands_for(&mut self, vals: &Values, ways: &[Vec<(Val, Val)>], order: &[u32], state: &[Val]) -> Out<Vec<Val>> {
        if self.size > MOST {
            *self = Self::new(ways.len());
        }
        let mut set = 0;
        let mut out = vec![UNSET; state.len()];
        for i in 0..state.len() {
            let place = order.get(i).map_or(i, |&v| v as usize);
            let v = vals.full(state[place])?;
            let left = self.sets[set as usize].clone();
            if let [way] = *left {
                out[place] = self.renamed(vals, ways, way, v)?;
                continue;
            }
            #[expect(clippy::cast_possible_truncation, reason = "any bits of a hash do")]
            let slot = hash(set, [v.0]) as usize % KNOWN;
            let known = self.least[slot];
            if known.0 == set && known.1 == v {
                out[place] = known.2;
                set = known.3;
                continue;
            }
            let mut give: Vec<u32> = Vec::new();
            let mut least = v;
            for &way in &*left {
                let than = if order.is_empty() {
                    self.parts(vals, ways, way, v)?;
                    self.parts.cmp(&self.best)
                } else {
                    let other = self.renamed(vals, ways, way, v)?;
                    let than = vals.cmp(other, least)?;
                    if give.is_empty() || than.is_lt() {
                        least = other;
                    }
                    than
                };
                let than = if give.is_empty() { std::cmp::Ordering::Less } else { than };
                if than.is_lt() {
                    std::mem::swap(&mut self.best, &mut self.parts);
                    give.clear();
                }
                if than.is_le() {
                    give.push(way);
                }
            }
            let to = self.renamed(vals, ways, give[0], v)?;
            let then = self.number(give.into());
            self.least[slot] = (set, v, to, then);
            out[place] = to;
            set = then;
        }
        Ok(out)
    }

    /// Puts in `parts` what tells the value `v`, renamed, from the other ways to rename it: the numbers of its parts.
    fn parts(&mut self, vals: &Values, ways: &[Vec<(Val, Val)>], way: u32, v: Val) -> Out<()> {
        let mut parts = std::mem::take(&mut self.parts);
        parts.clear();
        match vals.data(v) {
            Some(Data::Set(all)) => {
                for &x in all {
                    parts.push(u64::from(self.renamed(vals, ways, way, x)?.0));
                }
                parts.sort_unstable();
            }
            Some(Data::Seq(all)) => {
                for &x in all {
                    parts.push(u64::from(self.renamed(vals, ways, way, x)?.0));
                }
            }
            Some(Data::Fun(dom, all)) => {
                for (&x, &y) in vals.elems(*dom)?.iter().zip(all) {
                    let (x, y) = (self.renamed(vals, ways, way, x)?, self.renamed(vals, ways, way, y)?);
                    parts.push(u64::from(x.0) << 32 | u64::from(y.0));
                }
                parts.sort_unstable();
            }
            _ => parts.push(u64::from(self.renamed(vals, ways, way, v)?.0)),
        }
        self.parts = parts;
        Ok(())
    }

    /// The value `v` with the names that `way` gives its model values.
    fn renamed(&mut self, vals: &Values, ways: &[Vec<(Val, Val)>], way: u32, v: Val) -> Out<Val> {
        let v = vals.full(v)?;
        let Some(data) = vals.data(v) else { return Ok(v) };
        if let Data::Model(_) = data {
            let names = way.checked_sub(1).map_or(&[][..], |at| &ways[at as usize][..]);
            return Ok(names.iter().find(|p| p.0 == v).map_or(v, |p| p.1));
        }
        let (Data::Set(all) | Data::Seq(all) | Data::Fun(_, all)) = data else { return Ok(v) };
        #[expect(clippy::cast_possible_truncation, reason = "any bits of a hash do")]
        let slot = hash(way, [v.0]) as usize % KNOWN;
        let known = self.renamed[slot];
        if known.0 == way && known.1 == v {
            return Ok(known.2);
        }
        let mut to: Vec<Val> = all.iter().map(|&x| self.renamed(vals, ways, way, x)).collect::<Out<_>>()?;
        let new = match data {
            Data::Seq(_) => vals.seq(&to),
            Data::Fun(dom, _) => {
                let args = vals.elems(*dom)?.iter().map(|&x| self.renamed(vals, ways, way, x)).collect::<Out<Vec<_>>>()?;
                vals.fun_of(&args.into_iter().zip(to).collect::<Vec<_>>())?
            }
            _ => vals.set(&mut to)?,
        };
        self.renamed[slot] = (way, v, new);
        Ok(new)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    /// Every state of two variables over two sets of names stands for itself renamed in each way: one state for each
    /// group of them, which is one of the group.
    #[test]
    fn states_that_differ_in_names_have_one_that_stands_for_them() -> Out<()> {
        let vals = Values::new();
        let (abc, pq) = (["a", "b", "c"].map(|n| vals.model(n)), ["p", "q"].map(|n| vals.model(n)));
        let mut ways = Vec::new();
        for to in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
            for other in [[0, 1], [1, 0]] {
                let first = abc.into_iter().zip(to.map(|i| abc[i]));
                ways.push(first.chain(pq.into_iter().zip(other.map(|i| pq[i]))).filter(|(from, to)| from != to).collect::<Vec<_>>());
            }
        }
        // The one that changes nothing isn't in a program's list.
        ways.remove(0);
        let pairs: Vec<Val> = abc.iter().flat_map(|&x| pq.map(|y| vals.seq(&[x, y]))).collect();
        let sets: Vec<Val> = (0_u32..64)
            .map(|mask| vals.set(&mut pairs.iter().enumerate().filter(|(i, _)| mask >> i & 1 == 1).map(|(_, &v)| v).collect()))
            .collect::<Out<_>>()?;
        let mut others = vec![vals.int(7), abc[0], pq[0], vals.seq(&[abc[1], pq[1], abc[1]])];
        for (x, y) in [(pq[0], pq[1]), (pq[1], pq[0]), (abc[0], abc[0])] {
            others.push(vals.fun_of(&[(abc[0], x), (abc[1], y), (abc[2], x)])?);
        }
        for i in [5, 9, 40] {
            others.push(vals.fun_of(&[(pq[0], sets[9]), (pq[1], sets[i])])?);
        }
        let states: Vec<[Val; 2]> = sets.iter().flat_map(|&s| others.iter().flat_map(move |&o| [[s, o], [o, s]])).collect();
        // By the numbers of the values, and as TLC does with the variables in each order.
        for order in [&[][..], &[0, 1], &[1, 0]] {
            one_for_each(&vals, &ways, order, &states)?;
        }
        Ok(())
    }

    fn one_for_each(vals: &Values, ways: &[Vec<(Val, Val)>], order: &[u32], states: &[[Val; 2]]) -> Out<()> {
        let (mut renaming, mut plain) = (Renaming::new(ways.len()), Renaming::new(ways.len()));
        let mut groups: HashMap<Vec<Val>, HashSet<Vec<Val>>> = HashMap::new();
        for state in states.iter().map(|s| s.to_vec()) {
            let least = renaming.stands_for(vals, ways, order, &state)?;
            let mut all = HashSet::from([state.clone()]);
            for way in 1..=small(ways.len()) {
                let other = state.iter().map(|&v| plain.renamed(vals, ways, way, v)).collect::<Out<Vec<_>>>()?;
                assert_eq!(renaming.stands_for(vals, ways, order, &other)?, least);
                all.insert(other);
            }
            assert!(all.contains(&least));
            if let [first, _] = *order {
                let first = first as usize;
                assert!(all.iter().all(|s| vals.cmp(least[first], s[first]).is_ok_and(std::cmp::Ordering::is_le)));
            }
            assert_eq!(*groups.entry(least).or_insert_with(|| all.clone()), all, "one for two groups");
        }
        assert!(groups.len() > 100);
        Ok(())
    }
}
