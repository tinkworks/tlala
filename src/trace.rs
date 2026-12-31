//! `tlala trace`: whether the states that a program wrote down are a behavior of a spec. The first must be one that `Init`
//! allows, and each next one the same or a step of `Next` from the one before.
//!
//! A run may leave out variables. Then a line stands for every state that the spec can be in there, and all of them are gone on
//! from: the run keeps to the spec as long as there is one behavior that fits it and keeps every invariant and property. Those
//! that break one are gone on from too, only to say what is wrong once no other is left.

use crate::check::{Shown, on_a_large_stack};
use crate::eval::Worker;
use crate::json;
use crate::program::{Act, Lib, Named, Op, Program};
use crate::value::{Fault, Out, UNSET, Val};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::BufRead;
use std::rc::Rc;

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
    /// Every behavior that fits the run up to the line breaks an invariant or a property.
    Broken { line: usize, broken: Broken, others: bool },
    /// Something has no value.
    Fault(usize, Box<Fault>),
}

#[derive(Clone, Copy)]
pub(crate) enum Asked {
    Invariant,
    /// What a property says of the first state.
    First,
    /// What a property says of each step.
    Step,
}

/// How a behavior breaks what the config asks for.
#[derive(Clone)]
pub(crate) struct Broken {
    pub(crate) line: usize,
    pub(crate) name: String,
    pub(crate) what: Asked,
    pub(crate) state: Shown,
}

/// What the spec allows where a run strays from it.
pub(crate) enum Closest {
    /// Of what it allows, what differs in the fewest variables: its action, and what it has for those.
    Is(String, Shown),
    Nothing,
    /// Not all of it can be gone through.
    Unknown(Box<Fault>),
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
    pub(crate) closest: Closest,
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
    if !p.hidden.is_empty() {
        return Some(
            "a run of a spec with `\\EE` can't be checked yet: a step that changes only what is hidden can come between two lines",
        );
    }
    let uses = |is: fn(Lib) -> bool| p.nodes.iter().any(|n| matches!(n.op, Op::Lib(l) if is(l)));
    if uses(|l| matches!(l, Lib::TlcGet | Lib::TlcSet)) {
        return Some("a run of a spec that uses `TLCGet` or `TLCSet` can't be checked: what they say is about a search");
    }
    if uses(Lib::is_outside) {
        return Some("a run of a spec that writes files or runs programs can't be checked: more steps are looked at than the run took");
    }
    uses(|l| matches!(l, Lib::RandomElement | Lib::RandomPick | Lib::JavaTime))
        .then_some("a run of a spec that uses the time or picks values at random can't be checked: they may be others than in the run")
}

pub(crate) fn trace(p: &Program, run: &mut (dyn BufRead + Send)) -> Result<Kept, Wrong> {
    on_a_large_stack(|| Run::new(p).all(run))
}

type State = Vec<Val>;

/// A state that a line can stand for, and what every behavior to it breaks: nothing, if there is one that keeps everything.
struct Way {
    state: State,
    broke: Option<Rc<Broken>>,
}

struct Run<'p> {
    p: &'p Program,
    w: Worker,
    /// The states that the last line can stand for: first those with a behavior that keeps everything.
    at: Vec<Way>,
    /// The last line's values, with [`UNSET`] for what it leaves out.
    last: State,
    /// Its place in the file.
    line: usize,
    /// The first error on a behavior that breaks something anyway, with its line: it counts only once no other behavior is left.
    passed: Option<(usize, Box<Fault>)>,
    kept: Kept,
}

impl<'p> Run<'p> {
    fn new(p: &'p Program) -> Self {
        Self { p, w: Worker::new(p), at: Vec::new(), last: Vec::new(), line: 0, passed: None, kept: Kept::default() }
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
        let still = !first && self.last == wanted;
        // The states that this line can stand for, and each step to one: the numbers of the state before and this one.
        let mut to: Vec<State> = Vec::new();
        let mut steps: Vec<(usize, usize)> = Vec::new();
        let mut numbers: HashMap<State, usize> = HashMap::new();
        let mut had: HashSet<(usize, usize)> = HashSet::new();
        let mut note = |from: usize, state: &State| {
            let n = numbers.get(state).copied().unwrap_or_else(|| {
                to.push(state.clone());
                numbers.insert(state.clone(), to.len() - 1);
                to.len() - 1
            });
            if had.insert((from, n)) {
                steps.push((from, n));
            }
        };
        if still {
            self.at.iter().enumerate().for_each(|(from, way)| note(from, &way.state));
        }
        // A step that changes nothing the run has may change what it leaves out.
        if !still || !self.kept.left_out.is_empty() {
            let one = self.kept.left_out.is_empty();
            let mut action = None;
            self.w.wanted.clone_from(&wanted);
            let found = self.each(line, &mut |p, w, from| {
                note(from, if first { &w.state } else { &w.next });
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
            // What failed may have led here.
            if let Some((line, e)) = self.passed.take() {
                return Err(Wrong::Fault(line, e));
            }
            return Err(self.stray(line, &wanted));
        }
        let mut ways = self.ways(line, to, &steps).map_err(fault)?;
        // Those that keep everything come first: what is said of a step is of one of them if it can be.
        ways.sort_by_key(|way| way.broke.is_some());
        // Of what is broken, what is broken last: that behavior goes the furthest.
        let broke = ways.iter().filter_map(|way| way.broke.as_ref()).rev().max_by_key(|b| b.line);
        if let Some(broken) = broke.filter(|_| ways[0].broke.is_some()) {
            return Err(Wrong::Broken { line, broken: (**broken).clone(), others: ways.len() > 1 || broken.line < line });
        }
        self.kept.states += 1;
        self.kept.still += usize::from(still);
        self.at = ways;
        self.last = wanted;
        self.line = line;
        Ok(())
    }

    /// What every behavior to each of the states breaks, if there is none that keeps everything.
    fn ways(&mut self, line: usize, to: Vec<State>, steps: &[(usize, usize)]) -> Out<Vec<Way>> {
        let p = self.p;
        let first = self.kept.states == 0;
        // What a state breaks itself, once that was asked.
        let mut own: Vec<Option<Option<Rc<Broken>>>> = vec![None; to.len()];
        let mut ways: Vec<Way> = Vec::new();
        let mut broke: Vec<Option<Option<Rc<Broken>>>> = vec![None; to.len()];
        for &(from, n) in steps {
            // There is a behavior that keeps everything.
            if matches!(broke[n], Some(None)) {
                continue;
            }
            let state = &to[n];
            let mut breaks = if first { None } else { self.at[from].broke.clone() };
            if breaks.is_none() {
                if own[n].is_none() {
                    let mut breaks = self.broken(&p.invariants, None, state)?.map(|name| broken(p, line, name, Asked::Invariant, state));
                    if breaks.is_none() && first {
                        breaks = self.broken(&p.first, None, state)?.map(|name| broken(p, line, name, Asked::First, state));
                    }
                    own[n] = Some(breaks);
                }
                breaks = own[n].clone().flatten();
            }
            if breaks.is_none() && !first {
                breaks = self.broken(&p.steps, Some(from), state)?.map(|name| broken(p, line, name, Asked::Step, state));
            }
            // Of the behaviors to it that break something, the one that goes the furthest before it does.
            let last = |b: &Option<Rc<Broken>>| b.as_ref().map_or(usize::MAX, |b| b.line);
            if broke[n].as_ref().is_none_or(|known| last(known) < last(&breaks)) {
                broke[n] = Some(breaks);
            }
        }
        for (state, broke) in to.into_iter().zip(broke) {
            ways.push(Way { state, broke: broke.flatten() });
        }
        Ok(ways)
    }

    /// Gives `found` each initial state, or each step from the states that the last line can stand for, with the number of the
    /// one it is from, until it says to stop. With [`Worker::wanted`] only those that lead there.
    fn each(&mut self, line: usize, found: &mut dyn FnMut(&Program, &mut Worker, usize) -> Out<bool>) -> Out<()> {
        let (p, w) = (self.p, &mut self.w);
        if self.kept.states == 0 {
            return p.initial(w, p.init, &mut |w| found(p, w, 0));
        }
        let Some(next) = p.next else { return Ok(()) };
        let mut stop = false;
        for (from, way) in self.at.iter().enumerate() {
            w.state.clone_from(&way.state);
            let done = p.steps(w, next, &mut |w| {
                stop = found(p, w, from)?;
                Ok(stop)
            });
            match done {
                Err(e) if way.broke.is_some() => _ = self.passed.get_or_insert((line, e)),
                done => done?,
            }
            if stop {
                break;
            }
        }
        Ok(())
    }

    /// The first of `all` that doesn't hold in `state`, or of the step to it from the state numbered `from`.
    fn broken<'n>(&mut self, all: &'n [Named], from: Option<usize>, state: &State) -> Out<Option<&'n str>> {
        self.w.state.clone_from(from.map_or(state, |from| &self.at[from].state));
        self.w.next.clone_from(state);
        for (name, root) in all {
            if !self.p.holds(&mut self.w, *root)? {
                return Ok(Some(name));
            }
        }
        Ok(None)
    }

    /// What to say of a state that the spec doesn't allow.
    fn stray(&mut self, line: usize, wanted: &[Val]) -> Wrong {
        let first = self.kept.states == 0;
        let mut closest: Option<(usize, String, State)> = None;
        let mut looks = 0;
        let looked = self.each(line, &mut |p, w, _| {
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
            // An error here is no error of the run: that the spec doesn't allow the state is known.
            closest: match (closest, looked) {
                (Some((_, name, state)), _) => Closest::Is(name, only(&state, &|i| wanted[i] != UNSET && wanted[i] != state[i])),
                // From a behavior that breaks something, an error was passed over: that there is no step can't be said.
                (None, Ok(())) => self.passed.take().map_or(Closest::Nothing, |(_, e)| Closest::Unknown(e)),
                (None, Err(e)) => Closest::Unknown(e),
            },
        }))
    }
}

fn broken(p: &Program, line: usize, name: &str, what: Asked, state: &[Val]) -> Rc<Broken> {
    let state = p.vars.iter().zip(state).map(|(name, &v)| (name.clone(), p.values.show(v))).collect();
    Rc::new(Broken { line, name: name.to_owned(), what, state })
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
