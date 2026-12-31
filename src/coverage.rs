//! `--coverage`: how often each action of `Next` was taken, and how many of its steps came to a new state. The actions are
//! those that TLC takes `Next` apart into ([`Program::choices`]). One that TLC counts as a whole, as an `\E` over a set that
//! differs from state to state, has the definitions inside it counted one by one too: none that is never taken goes unseen.

use crate::eval::Choice;
use crate::program::{Act, ActId, Program};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};

/// A place in the text: the number of the module and the byte.
type Place = (u32, u32);

pub(crate) struct Row {
    pub(crate) name: String,
    /// Where the definition starts, or the part of it that this is.
    pub(crate) at: Option<Place>,
    /// Whether that is a part of the definition.
    pub(crate) is_part: bool,
    /// The row of the action that this one is inside of.
    pub(crate) within: Option<usize>,
    taken: AtomicU64,
    found: AtomicU64,
}

impl Row {
    pub(crate) fn taken(&self) -> u64 {
        self.taken.load(Ordering::Relaxed)
    }

    /// How many of its steps came to a new state.
    pub(crate) fn found(&self) -> u64 {
        self.found.load(Ordering::Relaxed)
    }
}

pub(crate) struct Coverage {
    /// Each before those inside it.
    pub(crate) rows: Vec<Row>,
    /// The initial states: how often one was made, and how many there are.
    pub(crate) initial: (u64, u64),
    /// The row of each choice.
    of: Vec<usize>,
    /// The rows inside that of a choice that count a step, by the name that the step has.
    inside: HashMap<ActId, Vec<usize>>,
}

impl Coverage {
    pub(crate) fn new(p: &Program, choices: &[Choice]) -> Self {
        let mut c = Self { rows: Vec::new(), initial: (0, 0), of: Vec::new(), inside: HashMap::new() };
        for choice in choices {
            let start = p.starts.get(&choice.act).copied();
            let from = start.map(|s| (s.tree, s.from));
            let row = match (p.acts.get(choice.named as usize), p.defined.get(&choice.named)) {
                (Some(Act::Named(name, ..)), Some(&(def, body))) => {
                    let is_part = start.is_some_and(|s| s != body);
                    c.row(name, if is_part { from } else { Some(def) }, is_part, None)
                }
                _ => c.row("Next", from, false, None),
            };
            c.of.push(row);
            c.look_inside(p, choice.act, row, &mut Vec::new());
        }
        c
    }

    /// The row for an action, which may be used in several places.
    fn row(&mut self, name: &str, at: Option<Place>, is_part: bool, within: Option<usize>) -> usize {
        let known = self.rows.iter().position(|r| r.name == name && r.at == at && r.within == within);
        known.unwrap_or_else(|| {
            self.rows.push(Row { name: name.to_owned(), at, is_part, within, taken: AtomicU64::new(0), found: AtomicU64::new(0) });
            self.rows.len() - 1
        })
    }

    /// Adds the definitions inside `a`; `path` has the rows of those around it.
    fn look_inside(&mut self, p: &Program, a: ActId, within: usize, path: &mut Vec<usize>) {
        match &p.acts[a as usize] {
            Act::Any(all) | Act::All(all) => all.iter().for_each(|&a| self.look_inside(p, a, within, path)),
            Act::Exists(_, _, body) | Act::Let(_, body) => self.look_inside(p, *body, within, path),
            Act::Named(name, _, body) => {
                let row = self.row(name, p.defined.get(&a).map(|d| d.0), false, Some(path.last().copied().unwrap_or(within)));
                path.push(row);
                self.inside.insert(a, path.clone());
                self.look_inside(p, *body, within, path);
                path.pop();
            }
            _ => {}
        }
    }

    /// The rows that a step counts for, given with its choice and the name that it has.
    fn rows_of(&self, (choice, named): (usize, ActId)) -> impl Iterator<Item = &Row> {
        let inside = self.inside.get(&named).into_iter().flatten();
        [self.of[choice]].into_iter().chain(inside.copied()).map(|row| &self.rows[row])
    }

    /// Counts a step.
    pub(crate) fn take(&self, step: (usize, ActId)) {
        for row in self.rows_of(step) {
            row.taken.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// Counts the new state that a step came to.
    pub(crate) fn find(&self, step: (usize, ActId)) {
        for row in self.rows_of(step) {
            row.found.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// The rows in the order to show them, each after the one that it is inside of and with how deep it is.
    pub(crate) fn in_order(&self) -> Vec<(usize, &Row)> {
        let mut out = Vec::new();
        self.below(None, 0, &mut out);
        out
    }

    fn below<'c>(&'c self, within: Option<usize>, depth: usize, out: &mut Vec<(usize, &'c Row)>) {
        for (i, row) in self.rows.iter().enumerate().filter(|(_, r)| r.within == within) {
            out.push((depth, row));
            self.below(Some(i), depth + 1, out);
        }
    }

    /// What was never taken, but for what is inside something that wasn't either.
    pub(crate) fn never(&self) -> impl Iterator<Item = &Row> {
        self.in_order().into_iter().map(|r| r.1).filter(|r| r.taken() == 0 && r.within.is_none_or(|w| self.rows[w].taken() > 0))
    }
}
