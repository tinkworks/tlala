//! `tlala trace`: whether the states that a program wrote down are a behavior of a spec. The first must be one that `Init`
//! allows, and each next one the same or a step of `Next` from the one before.
//!
//! A run may leave out variables. Then a line stands for every state that the spec can be in there, and all of them are gone on
//! from: the run keeps to the spec as long as there is one.

use crate::check::{Shown, on_a_large_stack};
use crate::eval::Worker;
use crate::json;
use crate::lexer::small;
use crate::program::{Act, Lib, Named, Op, Program, Root};
use crate::value::{Fault, Out, UNSET, Val};
use std::collections::{BTreeMap, HashSet};
use std::io::BufRead;

/// What is wrong with a run; lines are counted from 1.
pub(crate) enum Wrong {
    /// The run can't be read.
    Unreadable(std::io::Error),
    /// A line that isn't a state of the spec's variables.
    Line(usize, String),
    /// There is no state in it.
    Empty,
    /// The spec doesn't allow a state.
    Strays(Box<Stray>),
    /// Each state that the line can stand for breaks an invariant.
    Invariant(usize, String, Shown),
    /// Each step that the line can stand for breaks an action property.
    Step(usize, String, Shown),
    /// Something has no value.
    Fault(usize, Box<Fault>),
}

/// The first state that the spec doesn't allow.
pub(crate) struct Stray {
    pub(crate) line: usize,
    /// The line of the state before, and that state; none if `line` is the first.
    pub(crate) before: Option<(usize, Shown)>,
    /// How many states the line before can stand for.
    pub(crate) ways: usize,
    /// What the line has for the variables that are other than before.
    pub(crate) changed: Shown,
    /// Of what the spec allows there, the one that differs in the fewest variables: its action, and what it has for those.
    pub(crate) closest: Option<(String, Shown)>,
}

/// What is said of a run that keeps to its spec.
#[derive(Default)]
pub(crate) struct Kept {
    pub(crate) states: usize,
    /// Steps that change nothing in the run.
    pub(crate) still: usize,
    /// How often each action was the first found to allow a step.
    pub(crate) actions: BTreeMap<String, usize>,
    /// The variables that the run says nothing of.
    pub(crate) left_out: Vec<String>,
}

/// How many steps are looked at to say which is closest to what the run did.
const LOOKS: usize = 10_000;

/// What keeps tlala from checking runs of a spec, if anything does.
pub(crate) fn refused(p: &Program) -> Option<&'static str> {
    if p.no_behavior {
        return Some("the config names no behavior: a run is checked against its `SPECIFICATION`, or its `INIT` and `NEXT`");
    }
    if p.sets_registers() {
        return Some("a run of a spec that uses `TLCSet` can't be checked: what it says depends on all states that TLC looks at");
    }
    let random = |op| matches!(op, Op::Lib(Lib::RandomElement | Lib::RandomPick));
    p.nodes
        .iter()
        .any(|n| random(n.op))
        .then_some("a run of a spec that picks values at random can't be checked: it may pick others than the run did")
}

pub(crate) fn trace(p: &Program, run: &mut (dyn BufRead + Send)) -> Result<Kept, Wrong> {
    on_a_large_stack(|| Run::new(p).all(run))
}

type State = Vec<Val>;

struct Run<'p> {
    p: &'p Program,
    w: Worker,
    /// The states that the last line can stand for.
    at: Vec<State>,
    /// The last line's values, with [`UNSET`] for what it leaves out.
    last: State,
    /// Its place in the file.
    line: usize,
    kept: Kept,
}

impl<'p> Run<'p> {
    fn new(p: &'p Program) -> Self {
        Self { p, w: Worker::new(p), at: Vec::new(), last: Vec::new(), line: 0, kept: Kept::default() }
    }

    fn all(mut self, run: &mut (dyn BufRead + Send)) -> Result<Kept, Wrong> {
        let mut bytes = Vec::new();
        for line in 1.. {
            bytes.clear();
            if run.read_until(b'\n', &mut bytes).map_err(Wrong::Unreadable)? == 0 {
                break;
            }
            let Ok(text) = std::str::from_utf8(&bytes) else { return Err(Wrong::Line(line, "it isn't UTF-8".to_owned())) };
            let text = if line == 1 { text.strip_prefix('\u{feff}').unwrap_or(text) } else { text };
            if text.bytes().all(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n')) {
                continue;
            }
            let state = self.read(text).map_err(|msg| Wrong::Line(line, msg))?;
            self.take(line, state)?;
        }
        if self.kept.states == 0 { Err(Wrong::Empty) } else { Ok(self.kept) }
    }

    /// The values of a line, which must have the same variables as the first.
    fn read(&mut self, text: &str) -> Result<State, String> {
        let mut state = vec![UNSET; self.p.vars.len()];
        for (name, v) in json::state(&self.p.values, text)? {
            let Some(var) = self.p.vars.iter().position(|n| *n == name) else {
                return Err(format!("the spec has no variable `{name}`: it has {}", self.p.vars.join(", ")));
            };
            state[var] = v;
        }
        if self.kept.states == 0 {
            if state.iter().all(|&v| v == UNSET) {
                return Err("it has none of the spec's variables".to_owned());
            }
            let left_out = self.p.vars.iter().zip(&state).filter(|(_, v)| **v == UNSET);
            self.kept.left_out = left_out.map(|(name, _)| name.clone()).collect();
        }
        for ((name, &v), &last) in self.p.vars.iter().zip(&state).zip(&self.last) {
            if (v == UNSET) != (last == UNSET) {
                let (has, had) = if v == UNSET { ("has no", "has one") } else { ("has a", "has none") };
                return Err(format!("it {has} value for `{name}`, and the first state {had}: each must have the same variables"));
            }
        }
        Ok(state)
    }

    /// Goes on to the state that `line` has.
    fn take(&mut self, line: usize, wanted: State) -> Result<(), Wrong> {
        let fault = |e| Wrong::Fault(line, e);
        let first = self.kept.states == 0;
        self.w.level = Some(small(self.kept.states));
        // Each state that this line can stand for, with the one it is a step from.
        let mut to: Vec<(usize, State)> = Vec::new();
        let mut had = HashSet::new();
        let still = !first && self.last == wanted;
        if still {
            for (from, state) in self.at.iter().enumerate() {
                had.insert(state.clone());
                to.push((from, state.clone()));
            }
        }
        // A step that changes nothing the run has may change what it leaves out.
        if !still || !self.kept.left_out.is_empty() {
            let one = self.kept.left_out.is_empty();
            let mut action = None;
            self.w.wanted.clone_from(&wanted);
            let found = self.each(&mut |p, w, from| {
                let state = if first { &w.state } else { &w.next };
                if had.insert(state.clone()) {
                    to.push((from, state.clone()));
                }
                if action.is_none() && !first {
                    action = Some(named(p, w));
                }
                Ok(one)
            });
            self.w.wanted.clear();
            found.map_err(fault)?;
            if let Some(name) = action.filter(|_| !still) {
                *self.kept.actions.entry(name).or_default() += 1;
            }
        }
        if to.is_empty() {
            return Err(self.stray(line, &wanted));
        }
        if let Some(wrong) = self.broken(line, &to).map_err(fault)? {
            return Err(wrong);
        }
        self.kept.states += 1;
        self.kept.still += usize::from(still);
        self.at = to.into_iter().map(|(_, state)| state).collect();
        self.last = wanted;
        self.line = line;
        Ok(())
    }

    /// Gives `found` each initial state, or each step from the states that the last line can stand for, with the number of the
    /// one it is from, until it says to stop. With [`Worker::wanted`] only those that lead there.
    fn each(&mut self, found: &mut dyn FnMut(&Program, &mut Worker, usize) -> Out<bool>) -> Out<()> {
        let (p, w) = (self.p, &mut self.w);
        if self.kept.states == 0 {
            return p.initial(w, p.init, &mut |w| found(p, w, 0));
        }
        let Some(next) = p.next else { return Ok(()) };
        let mut stop = false;
        for (from, state) in self.at.iter().enumerate() {
            w.state.clone_from(state);
            p.steps(w, next, &mut |w| {
                stop = found(p, w, from)?;
                Ok(stop)
            })?;
            if stop {
                break;
            }
        }
        Ok(())
    }

    /// The first invariant or action property that no state the line can stand for keeps.
    fn broken(&mut self, line: usize, to: &[(usize, State)]) -> Out<Option<Wrong>> {
        let p = self.p;
        let first = self.kept.states == 0;
        for (name, root) in p.invariants.iter().chain(if first { &p.first[..] } else { &[] }) {
            if !self.any(to, *root, false)? {
                return Ok(Some(Wrong::Invariant(line, name.clone(), shown(p, &to[0].1))));
            }
        }
        for (name, root) in if first { &[] as &[Named] } else { &p.steps } {
            if !self.any(to, *root, true)? {
                return Ok(Some(Wrong::Step(line, name.clone(), shown(p, &to[0].1))));
            }
        }
        Ok(None)
    }

    /// Whether `root` holds in one of the states, or `of_step` for one of the steps to them.
    fn any(&mut self, to: &[(usize, State)], root: Root, of_step: bool) -> Out<bool> {
        for (from, state) in to {
            self.w.state.clone_from(if of_step { &self.at[*from] } else { state });
            self.w.next.clone_from(state);
            if self.p.holds(&mut self.w, root)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// What to say of a state that the spec doesn't allow.
    fn stray(&mut self, line: usize, wanted: &[Val]) -> Wrong {
        let first = self.kept.states == 0;
        let mut closest: Option<(usize, String, State)> = None;
        let mut looks = 0;
        let looked = self.each(&mut |p, w, _| {
            looks += 1;
            let state = if first { &w.state } else { &w.next };
            let off = wanted.iter().zip(state).filter(|(want, is)| **want != UNSET && want != is).count();
            if closest.as_ref().is_none_or(|c| off < c.0) {
                let state = state.clone();
                let name = if first { "an initial state".to_owned() } else { called(p, w) };
                closest = Some((off, name, state));
            }
            Ok(looks >= LOOKS)
        });
        // What fails here comes after what was asked for: the answer stands without it.
        drop(looked);
        let p = self.p;
        let only = |state: &[Val], but: &dyn Fn(usize) -> bool| -> Shown {
            let all = p.vars.iter().zip(state).enumerate();
            all.filter(|(i, _)| but(*i)).map(|(_, (name, &v))| (name.clone(), p.values.show(v))).collect()
        };
        Wrong::Strays(Box::new(Stray {
            line,
            before: (!first).then(|| (self.line, only(&self.last, &|i| self.last[i] != UNSET))),
            ways: self.at.len(),
            changed: only(wanted, &|i| wanted[i] != UNSET && (first || wanted[i] != self.last[i])),
            closest: closest.map(|(_, name, state)| (name, only(&state, &|i| wanted[i] != UNSET && wanted[i] != state[i]))),
        }))
    }
}

fn shown(p: &Program, state: &[Val]) -> Shown {
    p.vars.iter().zip(state).map(|(name, &v)| (name.clone(), p.values.show(v))).collect()
}

/// The name of the action that made the worker's step.
fn named(p: &Program, w: &Worker) -> String {
    match p.acts.get(w.named as usize) {
        Some(Act::Named(name, ..)) => name.clone(),
        _ => "Next".to_owned(),
    }
}

/// The same with its arguments.
fn called(p: &Program, w: &mut Worker) -> String {
    let Some(Act::Named(name, args, _)) = p.acts.get(w.named as usize) else { return "Next".to_owned() };
    let args: Vec<String> = p.arguments(w, args).into_iter().map(|(name, v)| format!("{name} = {}", p.values.show(v))).collect();
    if args.is_empty() { name.clone() } else { format!("{name}({})", args.join(", ")) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::recall::tests::load;
    use std::path::Path;

    /// The states that are found with `wanted`, from `state` or, without one, by `Init`.
    fn found(p: &Program, w: &mut Worker, state: Option<&State>, wanted: &[Val]) -> Out<HashSet<State>> {
        let mut all = HashSet::new();
        w.wanted = wanted.to_vec();
        let done = if let (Some(state), Some(next)) = (state, p.next) {
            w.state.clone_from(state);
            p.steps(w, next, &mut |w| {
                all.insert(w.next.clone());
                Ok(false)
            })
        } else {
            p.initial(w, p.init, &mut |w| {
                all.insert(w.state.clone());
                Ok(false)
            })
        };
        w.wanted.clear();
        done.map(|()| all)
    }

    /// Looks for each of some states, whole and by one variable, and holds what is found to all that there are.
    fn compare(p: &Program, most: usize, at: &str, asked: &mut [usize; 3]) {
        let w = &mut Worker::new(p);
        let Ok(first) = found(p, w, None, &[]) else { return };
        let (mut states, mut had) = (Vec::new(), HashSet::new());
        let mut n = 0;
        let mut from: Option<State> = None;
        let mut all = first;
        loop {
            let mut wanted: Vec<State> = all.iter().take(20).cloned().collect();
            // Most of these are no step from there.
            wanted.extend(states.iter().rev().take(10).cloned());
            for to in &wanted {
                let whole = found(p, w, from.as_ref(), to).unwrap_or_else(|e| panic!("{at}: {}", e.msg));
                let is: HashSet<State> = all.get(to).cloned().into_iter().collect();
                assert_eq!(whole, is, "{at}: state {n}, the whole of the next one");
                asked[usize::from(is.is_empty())] += 1;
                for var in 0..to.len() {
                    let mut one = vec![UNSET; to.len()];
                    one[var] = to[var];
                    let some = found(p, w, from.as_ref(), &one).unwrap_or_else(|e| panic!("{at}: {}", e.msg));
                    let is: HashSet<State> = all.iter().filter(|s| s[var] == to[var]).cloned().collect();
                    assert_eq!(some, is, "{at}: state {n}, only `{}`", p.vars[var]);
                    asked[2] += usize::from(is.len() > 1);
                }
            }
            states.extend(all.into_iter().filter(|s| had.insert(s.clone())));
            all = loop {
                let Some(state) = states.get(n).filter(|_| n < most) else { return };
                n += 1;
                // Where not all can be worked out there is nothing to hold it to.
                if let Ok(all) = found(p, w, Some(state), &[]) {
                    from = Some(state.clone());
                    break all;
                }
            };
        }
    }

    #[test]
    fn looking_for_a_step_finds_it_if_there_is_one() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
        let mut asked = [0; 3];
        for (spec, cfg) in [("JobLease", "JobLease"), ("ModelSwap", "ModelSwap"), ("Provenance", "Provenance")] {
            let p = load(&dir.join(format!("specs/{spec}.tla")), &dir.join(format!("specs/{cfg}.cfg")));
            compare(&p, 200, cfg, &mut asked);
        }
        let mut specs = 0;
        for folder in ["checks", "checks/newer"] {
            let dir = dir.join(folder);
            let table = std::fs::read_to_string(dir.join("expected.tsv")).expect("the answers");
            for line in table.lines().skip(1) {
                let row: Vec<&str> = line.split('\t').collect();
                let (config, name) = (row[0], row[0].split('.').next().expect("a name"));
                if !["0", "11", "12", "13"].contains(&row[1]) {
                    continue;
                }
                let p = load(&dir.join(format!("{name}.tla")), &dir.join(config));
                if refused(&p).is_none() {
                    specs += 1;
                    compare(&p, 20, config, &mut asked);
                }
            }
        }
        assert!(specs > 80 && asked.iter().all(|&n| n > 1000), "{specs} {asked:?}");
    }
}
