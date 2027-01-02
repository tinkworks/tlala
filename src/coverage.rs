//! `--coverage`: how often each action of `Next` was taken, and how many of its steps came to a new state. The actions are
//! those that TLC takes `Next` apart into ([`Program::choices`]). TLC has one action for `A /\ (B \/ C)`, an `IF`, or an `\E` over a
//! set that differs from state to state: there the definitions and alternatives inside are counted one by one too.
//!
//! Every check notes which actions it took, without counting ([`never_taken`]).

use crate::eval::Choice;
use crate::program::{Act, ActId, Program};
use std::collections::{HashMap, HashSet};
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
    /// The row of each [`Act::Named`] and [`Act::Inside`] in those.
    inside: HashMap<ActId, usize>,
    /// The functions that were looked into.
    funcs: HashSet<u32>,
}

impl Coverage {
    pub(crate) fn new(p: &Program, choices: &[Choice]) -> Self {
        let mut c = Self { rows: Vec::new(), initial: (0, 0), of: Vec::new(), inside: HashMap::new(), funcs: HashSet::new() };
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
            c.look_inside(p, choice.act, row);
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

    /// The row that `within` is in, or itself, for which `is` holds.
    fn around(&self, within: usize, is: impl Fn(&Row) -> bool) -> Option<usize> {
        std::iter::successors(Some(within), |&r| self.rows[r].within).find(|&r| is(&self.rows[r]))
    }

    /// Adds the definitions and alternatives in `a`, which is in what the row `within` is for.
    fn look_inside(&mut self, p: &Program, a: ActId, within: usize) {
        match &p.acts[a as usize] {
            Act::Any(all) | Act::All(all) => all.iter().for_each(|&a| self.look_inside(p, a, within)),
            Act::If(_, a, b) | Act::Compose(a, b) => [*a, *b].into_iter().for_each(|a| self.look_inside(p, a, within)),
            Act::Case(arms, other) => arms.iter().map(|a| a.1).chain(*other).for_each(|a| self.look_inside(p, a, within)),
            Act::Exists(_, _, a) | Act::Forall(_, _, a) | Act::Let(_, a) | Act::Late(_, a) => self.look_inside(p, *a, within),
            // What uses itself is looked into once.
            Act::Call(f, ..) => {
                let func = &p.step_funcs[*f as usize];
                if self.funcs.insert(*f) {
                    // Each time that a definition uses itself counts for the same rows.
                    let of = self.around(within, |r| r.name == func.name && !r.is_part).unwrap_or(within);
                    self.look_inside(p, func.body, of);
                }
            }
            Act::Named(name, _, body) => {
                let row = self.row(name, p.defined.get(&a).map(|d| d.0), false, Some(within));
                self.inside.insert(a, row);
                self.look_inside(p, *body, row);
            }
            Act::Inside(name, at, body) => {
                let of = name.clone().unwrap_or_else(|| self.rows[within].name.clone());
                let known = self.around(within, |r| r.name == of && r.at == Some(*at) && r.is_part == name.is_none());
                let row = known.unwrap_or_else(|| self.row(&of, Some(*at), name.is_none(), Some(within)));
                self.inside.insert(a, row);
                self.look_inside(p, *body, row);
            }
            // An operator that is an argument isn't known here.
            Act::Passed(..) | Act::Guard(_) | Act::Set(..) | Act::In(..) | Act::Same(_) => {}
        }
    }

    /// The rows that a step counts for, each once, given with its choice and what it goes through.
    fn rows_of(&self, (choice, through): (usize, &[ActId])) -> impl Iterator<Item = &Row> {
        let mut rows: Vec<usize> = through.iter().filter_map(|a| self.inside.get(a).copied()).collect();
        rows.push(self.of[choice]);
        rows.sort_unstable();
        rows.dedup();
        rows.into_iter().map(|row| &self.rows[row])
    }

    /// Counts a step.
    pub(crate) fn take(&self, step: (usize, &[ActId])) {
        for row in self.rows_of(step) {
            row.taken.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// Counts the new state that a step came to.
    pub(crate) fn find(&self, step: (usize, &[ActId])) {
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

/// The definitions that `Next` chooses between and that no step went through, where `taken` has the innermost [`Act::Named`] of each
/// step, sorted. Of those inside one that was never taken only that one is there.
pub(crate) fn never_taken(p: &Program, taken: &[ActId]) -> Vec<String> {
    let Some(next) = p.next else { return Vec::new() };
    let mut done = HashSet::new();
    is_taken(p, next.id, taken, &mut done);
    let mut never = Vec::new();
    add_never(p, next.id, &done, &mut never);
    never.into_iter().map(|n| n.1.to_owned()).collect()
}

/// The parts of an action that are actions.
fn parts(act: &Act) -> Vec<ActId> {
    match act {
        Act::Any(all) | Act::All(all) => all.clone(),
        Act::If(_, a, b) | Act::Compose(a, b) => vec![*a, *b],
        Act::Case(arms, other) => arms.iter().map(|a| a.1).chain(*other).collect(),
        Act::Exists(_, _, a) | Act::Forall(_, _, a) | Act::Let(_, a) | Act::Late(_, a) | Act::Named(_, _, a) | Act::Inside(_, _, a) => {
            vec![*a]
        }
        // In one that uses itself no definition is an `Act::Named`.
        Act::Call(..) | Act::Passed(..) | Act::Guard(_) | Act::Set(..) | Act::In(..) | Act::Same(_) => Vec::new(),
    }
}

/// Whether a step went through `a`; adds the definitions that one went through to `done`, by their places.
fn is_taken(p: &Program, a: ActId, taken: &[ActId], done: &mut HashSet<Place>) -> bool {
    let act = &p.acts[a as usize];
    let mut is = taken.binary_search(&a).is_ok();
    for a in parts(act) {
        is |= is_taken(p, a, taken, done);
    }
    if is && let Some(&(def, _)) = p.defined.get(&a) {
        done.insert(def);
    }
    is
}

/// Adds the definitions in `a` that aren't `done`, each once.
fn add_never<'p>(p: &'p Program, a: ActId, done: &HashSet<Place>, never: &mut Vec<(Place, &'p str)>) {
    let act = &p.acts[a as usize];
    if let (Act::Named(name, ..), Some(&(def, _))) = (act, p.defined.get(&a))
        && !done.contains(&def)
    {
        if !never.iter().any(|n| n.0 == def) {
            never.push((def, name));
        }
        return;
    }
    for a in parts(act) {
        add_never(p, a, done, never);
    }
}
