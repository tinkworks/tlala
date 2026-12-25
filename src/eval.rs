//! Evaluates a [`Program`]: an expression to its value, and an action to the states it leads to.

#![expect(clippy::many_single_char_names, reason = "short names for the sets, functions and elements of short rules")]

use crate::lexer::small;
use crate::program::{Act, ActId, Arith, INPUTS, Input, Lib, NodeId, Op, Program, Root, VARS};
use crate::recall::{self, CHANGED, Change, How, Memory, Notes, Part, SAME};
use crate::value::{Data, EMPTY_SEQ, EMPTY_SET, FALSE, Fault, Out, Sym, TRUE, UNSET, Val, Values, fault};
use std::cmp::Ordering;
use std::collections::HashMap;
use std::ops::RangeInclusive;

/// An argument whose value couldn't be worked out: an error only if it is read, as in TLC.
const FAILED: Val = Val(u32::MAX - 3);

/// What one thread keeps while it evaluates.
pub(crate) struct Worker {
    pub(crate) state: Vec<Val>,
    pub(crate) next: Vec<Val>,
    slots: Vec<Val>,
    /// Where the frame of the function being evaluated starts in `slots`.
    base: usize,
    /// Values on their way into a set or a sequence.
    stack: Vec<Val>,
    memo: Vec<Remembered>,
    /// What [`Program::part_of`] found.
    part: Val,
    /// For each memo, how often it was asked and how often it knew.
    asked: Vec<(u32, u32)>,
    depth: u32,
    failed: Option<Box<Fault>>,
    /// The innermost named action being tried.
    pub(crate) named: ActId,
    /// The values of `TLCSet`.
    pub(crate) registers: Vec<(Val, Val)>,
    random: u64,
    /// Values with their model values renamed, by the way to rename them.
    renamed: HashMap<(usize, Val), Val>,
    /// The states that [`Program::stands_for`] was asked about lately, with its answers.
    stands: HashMap<Vec<Val>, Vec<Val>>,
    /// What is noted for [`Memory`] while something is worked out.
    pub(crate) notes: Notes,
    pub(crate) memory: Option<Box<Memory>>,
    pub(crate) lately: Option<Box<crate::states::Lately>>,
}

#[derive(Clone, Copy)]
struct Remembered {
    memo: u32,
    inputs: [Val; INPUTS],
    value: Val,
}

/// How many answers a thread remembers.
const REMEMBERED: usize = 1 << 15;
/// The most calls inside each other; each takes some of the thread's stack.
const DEEPEST: u32 = 60_000;

/// What is left to do of an action once a part of it is done.
struct Rest<'a> {
    act: Todo<'a>,
    then: Option<&'a Rest<'a>>,
}

#[derive(Clone, Copy)]
enum Todo<'a> {
    /// The rest of an [`Act::All`], from this one on.
    All(ActId, usize),
    /// These, one after the other.
    These(&'a [ActId]),
}

/// Is given each state that an action leads to, in [`Worker::next`]; says whether to stop.
type Found<'a> = dyn FnMut(&mut Worker) -> Out<bool> + 'a;

impl Worker {
    pub(crate) fn new(p: &Program) -> Self {
        Self {
            state: vec![UNSET; p.vars.len()],
            next: vec![UNSET; p.vars.len()],
            slots: Vec::new(),
            base: 0,
            stack: Vec::new(),
            memo: Vec::new(),
            part: UNSET,
            asked: vec![(0, 0); p.memos.len()],
            depth: 0,
            failed: None,
            named: ActId::MAX,
            registers: Vec::new(),
            random: 0x9E37_79B9_7F4A_7C15,
            renamed: HashMap::new(),
            stands: HashMap::new(),
            notes: Notes::default(),
            memory: None,
            lately: None,
        }
    }

    fn slot(&self, s: u32) -> Val {
        self.slots[self.base + s as usize]
    }

    fn put(&mut self, s: u32, v: Val) {
        let at = self.base + s as usize;
        self.slots[at] = v;
    }

    /// Where the stack and the noted changes end, to go [`back`](Self::back) to when an error is caught.
    fn mark(&self) -> (usize, usize) {
        (self.stack.len(), self.notes.changes.len())
    }

    /// Takes off what was being worked out when it failed, so that it is no part of what goes on.
    fn back(&mut self, (stack, changes): (usize, usize)) {
        self.stack.truncate(stack);
        self.notes.changes.truncate(changes);
    }

    fn enter(&mut self, frame: u32) {
        self.base = 0;
        self.stack.clear();
        self.depth = 0;
        self.slots.clear();
        self.slots.resize(frame as usize, UNSET);
    }
}

impl Program {
    /// The value of a root expression in the worker's state, and of its primes in the next one.
    pub(crate) fn value(&self, w: &mut Worker, root: Root) -> Out<Val> {
        w.enter(root.frame);
        let v = self.eval(w, root.id)?;
        self.values.full(v).or(Ok(v))
    }

    fn variable(&self, v: u32) -> &str {
        self.vars.get(v as usize).map_or("a variable of an instance", String::as_str)
    }

    pub(crate) fn holds(&self, w: &mut Worker, root: Root) -> Out<bool> {
        w.enter(root.frame);
        self.test(w, root.id)
    }

    /// Gives `found` each state that the `Init` in `root` allows, in the worker's state.
    pub(crate) fn initial(&self, w: &mut Worker, root: Root, found: &mut Found) -> Out<()> {
        w.enter(root.frame);
        w.state.fill(UNSET);
        self.act::<true>(w, root.id, None, &mut |w| {
            self.whole(&w.state, "Init")?;
            found(w)
        })
        .map(drop)
    }

    /// Gives `found` each step from the worker's state, in its next one.
    pub(crate) fn steps(&self, w: &mut Worker, root: Root, found: &mut Found) -> Out<()> {
        w.enter(root.frame);
        w.next.fill(UNSET);
        w.named = ActId::MAX;
        self.act::<false>(w, root.id, None, &mut |w| {
            self.whole(&w.next, "a step of Next")?;
            found(w)
        })
        .map(drop)
    }

    /// Fails for a state with a variable that `what` gives no value.
    fn whole(&self, vals: &[Val], what: &str) -> Out<()> {
        match vals.iter().position(|&v| v == UNSET) {
            Some(v) => fault(format!("{what} says nothing about the variable `{}`", self.vars[v])),
            None => Ok(()),
        }
    }

    /// The state that stands for all that are the same as `state` but for the names of model values: of
    /// their rows of numbers, the smallest.
    pub(crate) fn stands_for(&self, w: &mut Worker, state: &[Val]) -> Out<Vec<Val>> {
        // The same state is often reached in several ways.
        if let Some(known) = w.stands.get(state) {
            return Ok(known.clone());
        }
        let mut least = state.to_vec();
        if w.renamed.len() > REMEMBERED * 8 {
            w.renamed.clear();
        }
        let mut other = Vec::with_capacity(state.len());
        for (i, with) in self.symmetry.iter().enumerate() {
            other.clear();
            let mut smaller = false;
            for (at, &v) in state.iter().enumerate() {
                let known = if let Some(&known) = w.renamed.get(&(i, v)) {
                    known
                } else {
                    let new = self.values.renamed(v, &mut |m| with.iter().find(|p| p.0 == m).map_or(m, |p| p.1))?;
                    w.renamed.insert((i, v), new);
                    new
                };
                if !smaller && known.0 > least[at].0 {
                    break;
                }
                smaller = smaller || known.0 < least[at].0;
                other.push(known);
            }
            if smaller && other.len() == state.len() {
                std::mem::swap(&mut least, &mut other);
            }
        }
        if w.stands.len() > REMEMBERED {
            w.stands.clear();
        }
        w.stands.insert(state.to_vec(), least.clone());
        Ok(least)
    }

    /// The arguments that a named action has now, for a counterexample.
    pub(crate) fn arguments(&self, w: &mut Worker, args: &[(String, NodeId)]) -> Vec<(String, Val)> {
        let mark = w.mark();
        let mut value = |n| self.eval(w, n).inspect_err(|_| w.back(mark)).ok();
        args.iter().filter_map(|(name, n)| Some((name.clone(), value(*n)?))).collect()
    }

    #[cold]
    #[expect(clippy::unnecessary_box_returns, reason = "a fault is kept in a box, so that a result is small")]
    fn place(&self, n: NodeId, mut e: Box<Fault>) -> Box<Fault> {
        e.at.get_or_insert(self.places[n as usize]);
        e
    }

    fn eval(&self, w: &mut Worker, n: NodeId) -> Out<Val> {
        match self.nodes[n as usize].op {
            Op::Const(v) => Ok(v),
            Op::Slot(s) => {
                let v = w.slot(s);
                if v == FAILED {
                    Err(w.failed.clone().unwrap_or_else(|| Box::new(Fault { msg: "an argument failed".to_owned(), at: None })))
                } else {
                    Ok(v)
                }
            }
            Op::Var(v) if w.state[v as usize] != UNSET => {
                let is = w.state[v as usize];
                if w.notes.on {
                    w.notes.read(v, false, Part::Whole, is);
                }
                Ok(is)
            }
            Op::Prime(v) if w.next[v as usize] != UNSET => {
                if w.notes.on {
                    self.next_value(w, v)
                } else {
                    Ok(w.next[v as usize])
                }
            }
            op => self.work(w, n, op).map_err(|e| self.place(n, e)),
        }
    }

    fn test(&self, w: &mut Worker, n: NodeId) -> Out<bool> {
        match self.eval(w, n)? {
            TRUE => Ok(true),
            FALSE => Ok(false),
            v => Err(self.place(n, Box::new(Fault { msg: format!("expected TRUE or FALSE, found {}", self.values.show(v)), at: None }))),
        }
    }

    #[expect(clippy::too_many_lines, reason = "an arm for each kind of node")]
    fn work(&self, w: &mut Worker, n: NodeId, op: Op) -> Out<Val> {
        let kids = self.kids(n);
        let vals = &self.values;
        Ok(match op {
            Op::Const(v) => v,
            Op::Slot(s) => w.slot(s),
            Op::Lazy(s) => {
                let known = w.slot(s);
                if known != UNSET {
                    return Ok(known);
                }
                let v = self.eval(w, kids[0])?;
                w.put(s, v);
                v
            }
            Op::Var(v) => return fault(format!("the variable `{}` has no value yet", self.variable(v))),
            Op::Prime(v) => return fault(format!("`{}'` has no value yet", self.variable(v))),
            Op::Once(i) => {
                if let Some(&v) = self.once[i as usize].get() {
                    return Ok(v);
                }
                let v = self.eval(w, kids[0])?;
                *self.once[i as usize].get_or_init(|| v)
            }
            Op::Memo(m) => return self.remembered(w, m, kids[0]),
            Op::Let(s) => {
                w.put(s, UNSET);
                return self.eval(w, kids[0]);
            }
            Op::Call(f) => return self.call(w, f, kids, false),
            Op::CallSelf(f) => return self.call(w, f, kids, true),
            Op::InDomain => {
                let (x, dom) = (self.eval(w, kids[1])?, self.eval(w, kids[2])?);
                if !vals.contains(dom, x)? {
                    return fault(format!("{} isn't in the domain of the function applied to it, {}", vals.show(x), vals.show(dom)));
                }
                return self.eval(w, kids[0]);
            }
            Op::And => {
                for &k in kids {
                    if !self.test(w, k)? {
                        return Ok(FALSE);
                    }
                }
                TRUE
            }
            Op::Or => {
                for &k in kids {
                    if self.test(w, k)? {
                        return Ok(TRUE);
                    }
                }
                FALSE
            }
            Op::Not => Val::bool(!self.test(w, kids[0])?),
            Op::Implies => Val::bool(!self.test(w, kids[0])? || self.test(w, kids[1])?),
            Op::Iff => Val::bool(self.test(w, kids[0])? == self.test(w, kids[1])?),
            Op::Eq if w.notes.on && self.unchanged(w, kids)? => w.part,
            Op::Eq => {
                let (a, b) = (self.eval(w, kids[0])?, self.eval(w, kids[1])?);
                Val::bool(vals.eq(a, b)?)
            }
            Op::If => {
                let which = if self.test(w, kids[0])? { 1 } else { 2 };
                return self.eval(w, kids[which]);
            }
            Op::Case(other) => {
                for arm in kids.as_chunks::<2>().0 {
                    if self.test(w, arm[0])? {
                        return self.eval(w, arm[1]);
                    }
                }
                if !other {
                    return fault("no condition of this CASE holds, and it has no OTHER");
                }
                return self.eval(w, kids[kids.len() - 1]);
            }
            Op::Forall(s) => Val::bool(!self.nest(w, &kids[1..], s, &mut |p, w| Ok(!p.test(w, kids[0])?))?),
            Op::Exists(s) => Val::bool(self.nest(w, &kids[1..], s, &mut |p, w| p.test(w, kids[0]))?),
            Op::Choose(s) => {
                let mut chosen = UNSET;
                self.each(w, kids[1], &mut |p, w, v| {
                    w.put(s, v);
                    chosen = v;
                    p.test(w, kids[0])
                })?
                .then_some(chosen)
                .ok_or_else(|| Box::new(Fault { msg: "no value in the set of this CHOOSE satisfies it".to_owned(), at: None }))?
            }
            Op::Filter(s) => {
                let from = w.stack.len();
                self.each(w, kids[1], &mut |p, w, v| {
                    w.put(s, v);
                    if p.test(w, kids[0])? {
                        w.stack.push(v);
                    }
                    Ok(false)
                })?;
                // In the set's order, so sorted.
                let v = vals.sorted_set(&w.stack[from..]);
                w.stack.truncate(from);
                v
            }
            Op::Map(s) => {
                let from = w.stack.len();
                self.nest(w, &kids[1..], s, &mut |p, w| {
                    let v = p.eval(w, kids[0])?;
                    w.stack.push(vals.full(v)?);
                    Ok(false)
                })?;
                self.set_of(w, from)?
            }
            Op::Function(s) => return self.function(w, kids, s),
            Op::SelectSeq(s) => {
                let seq = self.eval(w, kids[1])?;
                let from = w.stack.len();
                for &v in self.seq(seq)? {
                    w.put(s, v);
                    if self.test(w, kids[0])? {
                        w.stack.push(v);
                    }
                }
                let v = vals.seq(&w.stack[from..]);
                w.stack.truncate(from);
                v
            }
            Op::SortSeq(s) => {
                // An insertion sort: the order is the spec's, and may not be one.
                let seq = self.eval(w, kids[1])?;
                let mut all: Vec<Val> = Vec::new();
                for &v in self.seq(seq)? {
                    let mut at = all.len();
                    while at > 0 {
                        w.put(s, v);
                        w.put(s + 1, all[at - 1]);
                        if !self.test(w, kids[0])? {
                            break;
                        }
                        at -= 1;
                    }
                    all.insert(at, v);
                }
                vals.seq(&all)
            }
            Op::Apply | Op::Field(_) | Op::Domain | Op::Lib(Lib::Len) if w.notes.on && self.part_of(w, op, kids)? => w.part,
            Op::Apply => {
                let f = self.eval(w, kids[0])?;
                let x = self.eval(w, kids[1])?;
                return vals.apply(f, x);
            }
            Op::Field(name) => {
                let r = self.eval(w, kids[0])?;
                if let Some(Data::Fun(d, x)) = vals.data(r)
                    && let Some(names) = vals.as_set(*d)
                    && let Some(i) = names.iter().position(|&n| n == name)
                {
                    return Ok(x[i]);
                }
                return fault(format!("{} has no field `{}`", vals.show(r), vals.as_str(name).unwrap_or("?")));
            }
            Op::Except(at) => {
                let f = self.eval(w, kids[0])?;
                let from = w.stack.len();
                for &k in &kids[2..] {
                    let v = self.eval(w, k)?;
                    w.stack.push(v);
                }
                let v = self.except(w, f, from, w.stack.len(), at, kids[1])?;
                w.stack.truncate(from);
                v
            }
            Op::Domain => {
                let f = self.eval(w, kids[0])?;
                match vals.domain_of(f)? {
                    Some(d) => d,
                    None => return fault(format!("DOMAIN of {}, which isn't a function", vals.show(f))),
                }
            }
            Op::SetOf => {
                let from = self.push_all(w, kids)?;
                self.set_of(w, from)?
            }
            Op::SeqOf => {
                let from = self.push_all(w, kids)?;
                let v = vals.seq(&w.stack[from..]);
                w.stack.truncate(from);
                v
            }
            Op::RecordOf(names) => {
                let from = self.push_all(w, kids)?;
                let v = vals.fun(names, &w.stack[from..]);
                w.stack.truncate(from);
                v
            }
            Op::In => {
                let v = self.eval(w, kids[0])?;
                Val::bool(self.is_in(w, v, kids[1])?)
            }
            Op::SubsetEq => {
                let a = self.eval(w, kids[0])?;
                if let Some(b) = self.operand(w, kids[1])? {
                    return Ok(Val::bool(vals.subset(a, b)?));
                }
                for &e in vals.elems(a)? {
                    if !self.is_in(w, e, kids[1])? {
                        return Ok(FALSE);
                    }
                }
                TRUE
            }
            Op::Cup => {
                let (a, b) = (self.eval(w, kids[0])?, self.eval(w, kids[1])?);
                self.join(op, a, b)?
            }
            Op::Cap | Op::Minus => match (self.operand(w, kids[0])?, self.operand(w, kids[1])?) {
                (Some(a), Some(b)) => self.join(op, a, b)?,
                // One has no value, as `{n \in Nat : n > 0}`: it is asked about each element of the other.
                (Some(a), None) => self.pick(w, a, kids[1], op == Op::Cap)?,
                (None, Some(b)) if op == Op::Cap => self.pick(w, b, kids[0], true)?,
                (None, _) => self.eval(w, kids[0])?,
            },
            Op::Parts(n, longer) => {
                let v = self.eval(w, kids[0])?;
                match vals.as_seq(v) {
                    Some(all) if all.len() == n as usize || longer && all.len() > n as usize => self.eval(w, kids[1])?,
                    _ => return fault(format!("{} isn't a tuple of {n}, as the pattern it is bound to", vals.show(v))),
                }
            }
            Op::Union => {
                let all = self.eval(w, kids[0])?;
                let from = w.stack.len();
                for &s in vals.elems(all)? {
                    w.stack.extend(vals.elems(s)?);
                }
                self.set_of(w, from)?
            }
            Op::Range => {
                let (a, b) = (self.int(w, kids[0])?, self.int(w, kids[1])?);
                vals.sym(&Sym::Range(a, b))
            }
            Op::Subsets => vals.sym(&Sym::Subsets(self.eval(w, kids[0])?)),
            Op::Seqs => vals.sym(&Sym::Seqs(self.eval(w, kids[0])?)),
            Op::Functions => vals.sym(&Sym::Functions(self.eval(w, kids[0])?, self.eval(w, kids[1])?)),
            Op::Records(names) => {
                let sets = kids.iter().map(|&k| self.eval(w, k)).collect::<Out<_>>()?;
                vals.sym(&Sym::Records(names, sets))
            }
            Op::Product => vals.sym(&Sym::Product(kids.iter().map(|&k| self.eval(w, k)).collect::<Out<_>>()?)),
            Op::Arith(a) => {
                let (x, y) = (self.int(w, kids[0])?, self.int(w, kids[1])?);
                return self.arith(a, x, y);
            }
            Op::Neg => {
                let x = self.int(w, kids[0])?;
                match x.checked_neg() {
                    Some(n) => vals.int(n),
                    None => return fault(format!("-({x}) takes more than 32 bits")),
                }
            }
            Op::Lib(l) => return self.lib(w, l, kids),
            Op::Enabled(a) => {
                let next = std::mem::replace(&mut w.next, vec![UNSET; if self.mapped > 0 { VARS } else { self.vars.len() }]);
                let named = w.named;
                let noted = std::mem::replace(&mut w.notes.next, false);
                // What the step around it has changed so far is no change to the next values in here.
                let changes = std::mem::take(&mut w.notes.changes);
                let mut any = false;
                let done = self.act::<false>(w, a, None, &mut |_| {
                    any = true;
                    Ok(true)
                });
                w.next = next;
                w.named = named;
                w.notes.next = noted;
                w.notes.changes = changes;
                done?;
                Val::bool(any)
            }
            Op::Fail(t) => return fault(self.texts[t as usize].clone()),
        })
    }

    // Notes for [`Memory`]: which parts of the state are read, and what is done to a variable.

    /// The next value of a variable, which may be noted as a change of the one it has.
    fn next_value(&self, w: &mut Worker, v: u32) -> Out<Val> {
        let next = w.next[v as usize];
        if next != SAME && next != CHANGED {
            if w.notes.on && w.notes.next {
                w.notes.read(v, true, Part::Whole, next);
            }
            return Ok(next);
        }
        let mut is = w.state[v as usize];
        w.notes.read(v, false, Part::Whole, is);
        if next == CHANGED {
            for c in w.notes.changes.iter().filter(|c| c.var == v) {
                is = recall::apply(&self.values, is, c.how)?;
            }
        }
        Ok(is)
    }

    /// Whether this compares a variable with its next value, and it is known if they are the same without
    /// noting what they are: then that is in [`Worker::part`].
    fn unchanged(&self, w: &mut Worker, kids: &[NodeId]) -> Out<bool> {
        let (Op::Prime(v), Op::Var(u)) = (self.nodes[kids[0] as usize].op, self.nodes[kids[1] as usize].op) else { return Ok(false) };
        // First, as a variable of an instance has a next value, but none in the state.
        if u != v {
            return Ok(false);
        }
        let (is, next) = (w.state[v as usize], w.next[v as usize]);
        if is == UNSET || next == UNSET {
            return Ok(false);
        }
        if next == SAME {
            w.part = TRUE;
            return Ok(true);
        }
        if !w.notes.next {
            return Ok(false);
        }
        w.part = Val::bool(self.values.eq(is, next)?);
        w.notes.read(v, true, Part::Unchanged, w.part);
        Ok(true)
    }

    /// Puts what `op` asks for in [`Worker::part`], if it is a part of a variable, and notes just that.
    fn part_of(&self, w: &mut Worker, op: Op, kids: &[NodeId]) -> Out<bool> {
        let of = |n: NodeId| match self.nodes[n as usize].op {
            Op::Var(v) => Some((v, false)),
            Op::Prime(v) if w.notes.next => Some((v, true)),
            _ => None,
        };
        let inner = kids[0];
        let (var, next, part) = if let Some((var, next)) = of(inner) {
            let part = match op {
                Op::Apply => {
                    let x = self.eval(w, kids[1])?;
                    Part::At(self.values.full(x)?)
                }
                Op::Field(name) => Part::At(name),
                Op::Domain => Part::Domain,
                _ => Part::Len,
            };
            (var, next, part)
        } else {
            let first = self.nodes[inner as usize].op;
            let (Op::Apply | Op::Field(_), Op::Apply | Op::Field(_)) = (op, first) else { return Ok(false) };
            let more = self.kids(inner);
            let Some((var, next)) = of(more[0]) else { return Ok(false) };
            let x = if let Op::Field(name) = first { name } else { self.eval(w, more[1])? };
            let y = if let Op::Field(name) = op { name } else { self.eval(w, kids[1])? };
            (var, next, Part::In(self.values.full(x)?, self.values.full(y)?))
        };
        let whole = if next { w.next[var as usize] } else { w.state[var as usize] };
        let is = recall::read(&self.values, whole, part);
        // The usual way says what is wrong.
        if is == recall::ABSENT {
            return Ok(false);
        }
        w.notes.read(var, next, part, is);
        w.part = is;
        Ok(true)
    }

    /// Gives a variable its next value: noted as what changes, where the expression says that.
    fn note_set(&self, w: &mut Worker, var: u32, mut n: NodeId, rest: Option<&Rest>, found: &mut Found) -> Out<bool> {
        let had = w.notes.changes.len();
        let to = loop {
            let kids = self.kids(n);
            match self.nodes[n as usize].op {
                Op::Memo(_) => n = kids[0],
                Op::Let(s) => {
                    w.put(s, UNSET);
                    n = kids[0];
                }
                Op::If => n = kids[if self.test(w, kids[0])? { 1 } else { 2 }],
                Op::Var(v) if v == var => break SAME,
                _ => {
                    if self.changes(w, var, n)? {
                        break CHANGED;
                    }
                    w.notes.changes.truncate(had);
                    let v = self.eval(w, n)?;
                    break self.values.full(v)?;
                }
            }
        };
        w.next[var as usize] = to;
        let stop = self.then::<false>(w, rest, found);
        w.next[var as usize] = UNSET;
        w.notes.changes.truncate(had);
        stop
    }

    /// Notes what `n` changes of the variable; whether that is what it does.
    fn changes(&self, w: &mut Worker, var: u32, n: NodeId) -> Out<bool> {
        /// The most elements that are added or taken one by one.
        const FEW: usize = 8;
        let kids = self.kids(n);
        let vals = &self.values;
        match self.nodes[n as usize].op {
            Op::Var(v) => return Ok(v == var),
            Op::Memo(_) => return self.changes(w, var, kids[0]),
            Op::Except(slot) => {
                if !self.changes(w, var, kids[0])? {
                    return Ok(false);
                }
                let x = self.eval(w, kids[2])?;
                let x = vals.full(x)?;
                let new = if kids.len() > 3 || self.uses(kids[1], slot) {
                    let known = w.notes.changes.iter().rev().filter(|c| c.var == var).find_map(|c| match c.how {
                        How::At(y, _) if y != x => None,
                        How::At(_, v) => Some(Some(v)),
                        _ => Some(None),
                    });
                    let old = match known {
                        Some(Some(v)) => v,
                        Some(None) => return Ok(false),
                        None => {
                            let old = vals.apply(w.state[var as usize], x)?;
                            w.notes.read(var, false, Part::At(x), old);
                            old
                        }
                    };
                    let from = w.stack.len();
                    for &k in &kids[3..] {
                        let v = self.eval(w, k)?;
                        w.stack.push(v);
                    }
                    let v = self.except(w, old, from, w.stack.len(), slot, kids[1])?;
                    w.stack.truncate(from);
                    v
                } else {
                    let v = self.eval(w, kids[1])?;
                    vals.full(v)?
                };
                w.notes.changes.push(Change { var, how: How::At(x, new) });
            }
            op @ (Op::Cup | Op::Minus) => {
                let had = w.notes.changes.len();
                let (base, other) = if self.changes(w, var, kids[0])? {
                    (true, kids[1])
                } else {
                    // What that side noted before it was given up.
                    w.notes.changes.truncate(had);
                    (op == Op::Cup && self.changes(w, var, kids[1])?, kids[0])
                };
                if !base {
                    return Ok(false);
                }
                let other = self.eval(w, other)?;
                let Ok(all) = vals.elems(other) else { return Ok(false) };
                if all.len() > FEW {
                    return Ok(false);
                }
                w.notes.changes.extend(all.iter().map(|&x| Change { var, how: if op == Op::Cup { How::Add(x) } else { How::Drop(x) } }));
            }
            Op::Lib(Lib::Append) => {
                if !self.changes(w, var, kids[0])? {
                    return Ok(false);
                }
                let x = self.eval(w, kids[1])?;
                w.notes.changes.push(Change { var, how: How::Push(vals.full(x)?) });
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    /// Whether `n` reads the slot.
    fn uses(&self, n: NodeId, slot: u32) -> bool {
        matches!(self.nodes[n as usize].op, Op::Slot(s) if s == slot)
            || matches!(self.nodes[n as usize].op, Op::CallSelf(_))
            || self.kids(n).iter().any(|&k| self.uses(k, slot))
    }

    /// Gets a worker ready to work out a piece with these values in its slots.
    fn ready(w: &mut Worker, frame: u32, slots: &[(u32, Val)], noted: bool) {
        w.enter(frame);
        for &(s, v) in slots {
            w.put(s, v);
        }
        w.notes.on = noted;
        w.notes.reads.clear();
        w.notes.changes.clear();
    }

    /// Gives `found` each way to do all of `acts`, in the worker's next state.
    pub(crate) fn piece_steps(&self, w: &mut Worker, frame: u32, slots: &[(u32, Val)], acts: &[ActId], found: &mut Found) -> Out<()> {
        Self::ready(w, frame, slots, false);
        w.next.clear();
        w.next.resize(self.vars.len(), UNSET);
        self.then::<false>(w, Some(&Rest { act: Todo::These(acts), then: None }), &mut |w| {
            self.whole(&w.next, "a step of Next")?;
            found(w)
        })
        .map(drop)
    }

    /// The same, with what is read and changed in the worker's notes: [`SAME`] and [`CHANGED`] stand in the
    /// next state for what isn't given a value of its own.
    pub(crate) fn note_steps(&self, w: &mut Worker, frame: u32, slots: &[(u32, Val)], acts: &[ActId], found: &mut Found) -> Out<()> {
        Self::ready(w, frame, slots, true);
        w.notes.next = false;
        w.next.clear();
        w.next.resize(self.vars.len(), UNSET);
        let done = self.then::<false>(w, Some(&Rest { act: Todo::These(acts), then: None }), &mut |w| {
            self.whole(&w.next, "a step of Next")?;
            found(w)
        });
        w.notes.on = false;
        done.map(drop)
    }

    /// Whether the condition `n` holds in the worker's state and next state.
    pub(crate) fn note_test(&self, w: &mut Worker, frame: u32, slots: &[(u32, Val)], n: NodeId, noted: bool) -> Out<bool> {
        Self::ready(w, frame, slots, noted);
        w.notes.next = true;
        let is = self.test(w, n);
        w.notes.on = false;
        is
    }

    /// The elements of a set that doesn't depend on the state.
    pub(crate) fn constant_set(&self, w: &mut Worker, frame: u32, slots: &[(u32, Val)], set: NodeId) -> Option<Vec<Val>> {
        Self::ready(w, frame, slots, false);
        let set = self.eval(w, set).ok()?;
        self.values.elems(set).ok().map(<[Val]>::to_vec)
    }

    fn push_all(&self, w: &mut Worker, kids: &[NodeId]) -> Out<usize> {
        let from = w.stack.len();
        for &k in kids {
            let v = self.eval(w, k)?;
            let v = self.values.full(v)?;
            w.stack.push(v);
        }
        Ok(from)
    }

    /// The set of what is on the stack from `from` on, which it takes off.
    fn set_of(&self, w: &mut Worker, from: usize) -> Out<Val> {
        let mut all = w.stack.split_off(from);
        self.values.set(&mut all)
    }

    fn int(&self, w: &mut Worker, n: NodeId) -> Out<i32> {
        let v = self.eval(w, n)?;
        match self.values.as_int(v) {
            Some(n) => Ok(n),
            None => Err(self.place(n, Box::new(Fault { msg: format!("expected an integer, found {}", self.values.show(v)), at: None }))),
        }
    }

    fn seq(&self, v: Val) -> Out<&[Val]> {
        match self.values.as_seq(v) {
            Some(s) => Ok(s),
            None => fault(format!("expected a sequence, found {}", self.values.show(v))),
        }
    }

    fn arith(&self, op: Arith, x: i32, y: i32) -> Out<Val> {
        let n = match op {
            Arith::Lt => return Ok(Val::bool(x < y)),
            Arith::Gt => return Ok(Val::bool(x > y)),
            Arith::Le => return Ok(Val::bool(x <= y)),
            Arith::Ge => return Ok(Val::bool(x >= y)),
            Arith::Add => x.checked_add(y),
            Arith::Sub => x.checked_sub(y),
            Arith::Mul => x.checked_mul(y),
            Arith::Pow => u32::try_from(y).ok().and_then(|y| x.checked_pow(y)),
            Arith::Div if y == 0 => return fault(format!("{x} \\div 0")),
            // Rounds down, whatever the signs.
            Arith::Div => x.checked_div(y).map(|q| if x % y != 0 && (x < 0) != (y < 0) { q - 1 } else { q }),
            Arith::Mod if y <= 0 => return fault(format!("{x} % {y}: the number after `%` must be positive")),
            Arith::Mod => Some(x.rem_euclid(y)),
        };
        match n {
            Some(n) => Ok(self.values.int(n)),
            None if y < 0 && op == Arith::Pow => fault(format!("{x} ^ {y} isn't an integer")),
            None => fault(format!("{x} {} {y} takes more than 32 bits", op.sign())),
        }
    }

    fn join(&self, op: Op, a: Val, b: Val) -> Out<Val> {
        let vals = &self.values;
        // An infinite set is kept as a name: `Nat \ {0}`.
        let endless = |v: Val| matches!(vals.as_sym(v), Some(s) if !matches!(s, Sym::Range(..))) && vals.elems(v).is_err();
        if endless(a) || endless(b) && op != Op::Minus {
            // As in TLC, the set that is written out is asked first.
            let (a, b) = if op != Op::Minus && listed(vals, b) && !listed(vals, a) { (b, a) } else { (a, b) };
            return Ok(vals.sym(&match op {
                Op::Cup => Sym::Cup(a, b),
                Op::Cap => Sym::Cap(a, b),
                _ => Sym::Minus(a, b),
            }));
        }
        let x = vals.elems(a)?;
        if op == Op::Cup {
            let y = vals.elems(b)?;
            if x.is_empty() || y.is_empty() {
                return vals.full(if x.is_empty() { b } else { a });
            }
            let (long, short) = if x.len() < y.len() { (y, x) } else { (x, y) };
            return if short.len() <= 4 { vals.with(long, short) } else { vals.set(&mut [x, y].concat()) };
        }
        let mut out = Vec::with_capacity(x.len());
        for &v in x {
            if vals.contains(b, v)? == (op == Op::Cap) {
                out.push(v);
            }
        }
        Ok(vals.sorted_set(&out))
    }

    /// Whether `v` is in the set `set` gives, without making the set where its parts say enough.
    fn is_in(&self, w: &mut Worker, v: Val, set: NodeId) -> Out<bool> {
        let mark = w.mark();
        match self.is_in_set(w, v, set) {
            Err(e) => {
                w.back(mark);
                if self.is_union(set) {
                    return Err(e);
                }
                // A part that fails for itself, and not because it is only too large to write out, is an error.
                self.operand(w, set)?;
                match self.is_in_parts(w, v, set)? {
                    Some(is) => Ok(is),
                    None => Err(e),
                }
            }
            ok => ok,
        }
    }

    /// [`Program::is_in`] where the set has no value of its own, as `[S -> {n \in Nat : n > 0}]`, but its
    /// parts say what is in it.
    #[cold]
    fn is_in_parts(&self, w: &mut Worker, v: Val, set: NodeId) -> Out<Option<bool>> {
        let kids = self.kids(set);
        let vals = &self.values;
        let op = self.nodes[set as usize].op;
        Ok(match op {
            Op::Once(_) | Op::Memo(_) => Some(self.is_in(w, v, kids[0])?),
            Op::Call(f) if kids.is_empty() => {
                let func = &self.funcs[f as usize];
                let from = w.slots.len();
                w.slots.resize(from + func.frame as usize, UNSET);
                let base = std::mem::replace(&mut w.base, from);
                let is = self.is_in(w, v, func.body);
                w.base = base;
                w.slots.truncate(from);
                Some(is?)
            }
            Op::Subsets => {
                for &e in vals.elems(v)? {
                    if !self.is_in(w, e, kids[0])? {
                        return Ok(Some(false));
                    }
                }
                Some(true)
            }
            Op::Union if matches!(self.nodes[kids[0] as usize].op, Op::SetOf) => {
                for &k in self.kids(kids[0]) {
                    if self.is_in(w, v, k)? {
                        return Ok(Some(true));
                    }
                }
                Some(false)
            }
            Op::Functions => {
                let dom = self.eval(w, kids[0])?;
                // Whether it is a function with that domain, or can't be compared with one.
                if !vals.is_from(v, dom)? {
                    return Ok(Some(false));
                }
                for (_, y) in self.pairs(v)? {
                    if !self.is_in(w, y, kids[1])? {
                        return Ok(Some(false));
                    }
                }
                Some(true)
            }
            Op::Seqs | Op::Product => {
                // What isn't a tuple is told from one as for any set of them.
                let all = Sym::Seqs(EMPTY_SET);
                let Some(parts) = vals.as_seq(v) else {
                    return vals.contains(vals.sym(&if op == Op::Seqs { all } else { Sym::Product([].into()) }), v).map(Some);
                };
                if op == Op::Product && parts.len() != kids.len() {
                    return Ok(Some(false));
                }
                for (i, &x) in parts.iter().enumerate() {
                    if !self.is_in(w, x, kids[if op == Op::Seqs { 0 } else { i }])? {
                        return Ok(Some(false));
                    }
                }
                Some(true)
            }
            Op::Records(names) => {
                if !vals.has_fields(v, names)? {
                    return Ok(Some(false));
                }
                for ((_, y), &k) in self.pairs(v)?.into_iter().zip(kids) {
                    if !self.is_in(w, y, k)? {
                        return Ok(Some(false));
                    }
                }
                Some(true)
            }
            _ => None,
        })
    }

    fn is_in_value(&self, w: &mut Worker, v: Val, set: NodeId) -> Out<bool> {
        if w.notes.on
            && let Op::Var(var) = self.nodes[set as usize].op
        {
            let v = self.values.full(v)?;
            let is = self.values.contains(w.state[var as usize], v)?;
            w.notes.read(var, false, Part::Has(v), Val::bool(is));
            return Ok(is);
        }
        let set = self.eval(w, set)?;
        self.values.contains(set, v)
    }

    /// Whether `n` is a `UNION {S, T}`, whose parts are there to ask.
    fn is_union(&self, n: NodeId) -> bool {
        let of = |n: NodeId| self.nodes[n as usize].op;
        matches!(of(n), Op::Union) && matches!(of(self.kids(n)[0]), Op::SetOf)
    }

    fn is_in_set(&self, w: &mut Worker, v: Val, set: NodeId) -> Out<bool> {
        let kids = self.kids(set);
        match self.nodes[set as usize].op {
            Op::Range => {
                let (a, b) = (self.int(w, kids[0])?, self.int(w, kids[1])?);
                match self.values.as_int(v) {
                    Some(n) => Ok((a..=b).contains(&n)),
                    None => self.values.contains(self.values.sym(&Sym::Range(a, b)), v),
                }
            }
            op @ (Op::Cup | Op::Cap | Op::Minus) => self.is_in_both(w, v, op, kids),
            Op::Filter(s) => {
                // Over a set that is written out, TLC works the whole filter out.
                if self.operand(w, kids[1])?.is_some_and(|of| listed(&self.values, of)) {
                    return self.is_in_value(w, v, set);
                }
                if !self.is_in(w, v, kids[1])? {
                    return Ok(false);
                }
                let v = self.values.full(v)?;
                w.put(s, v);
                self.test(w, kids[0])
            }
            // `v \in UNION {S, T}`: asks each, as writing them all out may take far longer.
            Op::Union => {
                if matches!(self.nodes[kids[0] as usize].op, Op::SetOf) {
                    let parts = self.kids(kids[0]);
                    if parts.len() > 1 {
                        return self.is_in_union(w, v, set, parts);
                    }
                }
                match self.is_in_parts(w, v, set)? {
                    Some(is) => Ok(is),
                    None => self.is_in_value(w, v, set),
                }
            }
            Op::Once(_) | Op::Memo(_) if self.is_union(kids[0]) => self.is_in(w, v, kids[0]),
            _ => self.is_in_value(w, v, set),
        }
    }

    /// [`Program::is_in`] of a `UNION {S, T}`. TLC merges parts that are written out, which compares what is in them.
    /// Others it puts in order, which needs parts that can be compared, and asks each in turn.
    fn is_in_union(&self, w: &mut Worker, v: Val, set: NodeId, parts: &[NodeId]) -> Out<bool> {
        let vals = &self.values;
        let mut sets = Vec::with_capacity(parts.len());
        for &k in parts {
            sets.push(self.operand(w, k)?);
        }
        if sets.iter().all(|s| s.is_some_and(|s| vals.as_sym(s).is_none())) {
            return self.is_in_value(w, v, set);
        }
        let mut order: Vec<Val> = Vec::with_capacity(parts.len());
        for (&k, s) in parts.iter().zip(sets) {
            // One that has no value can't be put in order: this says why.
            let s = s.map_or_else(|| self.eval(w, k), Ok)?;
            let mut at = order.len();
            while at > 0 && vals.order(s, order[at - 1])? == Ordering::Less {
                at -= 1;
            }
            order.insert(at, s);
        }
        for s in order {
            if vals.contains(s, v)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// [`Program::is_in`] of a `\cup`, `\cap` or `\`: both sides are worked out, whatever one of them says.
    fn is_in_both(&self, w: &mut Worker, v: Val, op: Op, kids: &[NodeId]) -> Out<bool> {
        let var = |k: NodeId| match self.nodes[k as usize].op {
            Op::Var(u) => Some(u as usize),
            _ => None,
        };
        let mut side = |k: NodeId| match var(k) {
            // Not noted as read: what is asked of it below is.
            Some(u) if w.state[u] != UNSET => Ok(Some(w.state[u])),
            _ => self.operand(w, k),
        };
        let sides = [side(kids[0])?, side(kids[1])?];
        let is_listed = sides.map(|s| s.is_some_and(|s| listed(&self.values, s)));
        let ask = |w: &mut Worker, i: usize| match sides[i] {
            // A variable is asked in the way that notes what is read of it.
            Some(set) if var(kids[i]).is_none() => self.values.contains(set, v),
            _ => self.is_in(w, v, kids[i]),
        };
        // Past here a variable's elements are looked at, and not only whether `v` is one: it is read whole.
        let whole = |w: &mut Worker| kids.iter().filter(|&&k| var(k).is_some()).try_for_each(|&k| self.eval(w, k).map(|_| ()));
        let made = match (op, is_listed) {
            (Op::Minus | Op::Cap, [true, _]) => Some((0, 1)),
            (Op::Cap, [_, true]) => Some((1, 0)),
            _ => None,
        };
        // TLC makes the set, which asks the other side about each element of the one that is written out, and not
        // only about `v`.
        if let Some((from, other)) = made
            && let Some(list) = sides[from]
        {
            whole(w)?;
            if let (true, Some(set)) = (is_listed[other], sides[other]) {
                let both = if from == 0 { self.join(op, list, set) } else { self.join(op, set, list) }?;
                return self.values.contains(both, v);
            }
            let mut kept = Vec::new();
            for &e in self.values.elems(list)? {
                let is = match sides[other] {
                    Some(set) => self.values.contains(set, e)?,
                    None => self.is_in(w, e, kids[other])?,
                };
                if is == (op == Op::Cap) {
                    kept.push(e);
                }
            }
            return self.values.contains(self.values.sorted_set(&kept), v);
        }
        if is_listed == [true, true] {
            // For a union it isn't made here, as that writes out a range: asking each side, after comparing an
            // element of each, comes to the same. Two values that `v` compares with compare with each other, if
            // it has no parts.
            if self.values.as_int(v).is_none() && self.values.as_str(v).is_none() {
                whole(w)?;
            }
            if let (Some(x), Some(y)) = (sides[0].and_then(|s| self.first(s)), sides[1].and_then(|s| self.first(s))) {
                self.values.eq(x, y)?;
            }
            let (a, b) = (ask(w, 0)?, ask(w, 1)?);
            return Ok(a || b);
        }
        // As in TLC, the side that is written out is asked first.
        let (x, y) = if op != Op::Minus && is_listed[1] { (1, 0) } else { (0, 1) };
        Ok(match op {
            Op::Cup => ask(w, x)? || ask(w, y)?,
            Op::Cap => ask(w, x)? && ask(w, y)?,
            _ => ask(w, x)? && !ask(w, y)?,
        })
    }

    /// An element of a set that is [`listed`], if it has one.
    fn first(&self, set: Val) -> Option<Val> {
        match self.values.as_sym(set) {
            Some(&Sym::Range(a, _)) => Some(self.values.int(a)),
            _ => self.values.as_set(set)?.first().copied(),
        }
    }

    /// The elements of `from` that are in the set `of` gives, or those that aren't.
    #[cold]
    fn pick(&self, w: &mut Worker, from: Val, of: NodeId, there: bool) -> Out<Val> {
        let mut kept = Vec::new();
        for &e in self.values.elems(from)? {
            if self.is_in(w, e, of)? == there {
                kept.push(e);
            }
        }
        Ok(self.values.sorted_set(&kept))
    }

    /// The value of a set that is a part of another, or nothing if it has none only because it can't be written
    /// out, as `{n \in Nat : n > 0}`: TLC holds that as it is. Any other failure is the spec's.
    fn operand(&self, w: &mut Worker, set: NodeId) -> Out<Option<Val>> {
        let mark = w.mark();
        let e = match self.eval(w, set) {
            Ok(v) => return Ok(Some(v)),
            Err(e) => e,
        };
        w.back(mark);
        let kids = self.kids(set);
        match self.nodes[set as usize].op {
            Op::Once(_) | Op::Memo(_) => return self.operand(w, kids[0]),
            Op::Call(f) if kids.is_empty() => {
                let func = &self.funcs[f as usize];
                let from = w.slots.len();
                w.slots.resize(from + func.frame as usize, UNSET);
                let base = std::mem::replace(&mut w.base, from);
                let is = self.operand(w, func.body);
                w.base = base;
                w.slots.truncate(from);
                return is;
            }
            // A filter of a set that is written out fails for what its condition does.
            Op::Filter(_) if !self.operand(w, kids[1])?.is_some_and(|of| listed(&self.values, of)) => {}
            Op::Cup | Op::Cap | Op::Minus | Op::Functions | Op::Records(_) | Op::Product | Op::Subsets | Op::Seqs => {
                for &k in kids {
                    // What isn't a set is the failure.
                    if self.operand(w, k)?.is_some_and(|v| self.values.as_set(v).is_none() && self.values.as_sym(v).is_none()) {
                        return Err(e);
                    }
                }
            }
            Op::Union if matches!(self.nodes[kids[0] as usize].op, Op::SetOf) => {
                let mut written = true;
                for &k in self.kids(kids[0]) {
                    written &= self.operand(w, k)?.is_some_and(|s| self.values.as_sym(s).is_none());
                }
                // Then nothing was too large: what is in them can't be compared.
                if written {
                    return Err(e);
                }
            }
            _ => return Err(e),
        }
        Ok(None)
    }

    /// Calls `f` with each value of the set `set` gives, in order, until it says to stop; whether it did.
    fn each(&self, w: &mut Worker, set: NodeId, f: &mut dyn FnMut(&Self, &mut Worker, Val) -> Out<bool>) -> Out<bool> {
        let kids = self.kids(set);
        let range = match self.nodes[set as usize].op {
            Op::Range => Some((self.int(w, kids[0])?, self.int(w, kids[1])?)),
            Op::Filter(s) => {
                // Over a set that is written out, TLC works the whole filter out before anything is asked of
                // it: an element that is never looked at can fail too.
                if let Some(of) = self.operand(w, kids[1])?.filter(|&of| listed(&self.values, of)) {
                    let mut kept = Vec::new();
                    self.each_of(w, of, &mut |p, w, v| {
                        w.put(s, v);
                        if p.test(w, kids[0])? {
                            kept.push(v);
                        }
                        Ok(false)
                    })?;
                    for v in kept {
                        w.put(s, v);
                        if f(self, w, v)? {
                            return Ok(true);
                        }
                    }
                    return Ok(false);
                }
                return self.each(w, kids[1], &mut |p, w, v| {
                    w.put(s, v);
                    Ok(p.test(w, kids[0])? && f(p, w, v)?)
                });
            }
            _ => None,
        };
        let set = if range.is_none() { self.eval(w, set)? } else { UNSET };
        match range {
            Some((a, b)) => self.each_in(w, a..=b, f),
            None => self.each_of(w, set, f),
        }
    }

    /// [`Program::each`] of a set that there is a value of.
    fn each_of(&self, w: &mut Worker, set: Val, f: &mut dyn FnMut(&Self, &mut Worker, Val) -> Out<bool>) -> Out<bool> {
        if let Some(&Sym::Range(a, b)) = self.values.as_sym(set) {
            return self.each_in(w, a..=b, f);
        }
        for &v in self.values.elems(set)? {
            if f(self, w, v)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn each_in(&self, w: &mut Worker, range: RangeInclusive<i32>, f: &mut dyn FnMut(&Self, &mut Worker, Val) -> Out<bool>) -> Out<bool> {
        for n in range {
            if f(self, w, self.values.int(n))? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Calls `f` with a value of each set in the slots from `slot` on, for every choice of them.
    fn nest(&self, w: &mut Worker, sets: &[NodeId], slot: u32, f: &mut dyn FnMut(&Self, &mut Worker) -> Out<bool>) -> Out<bool> {
        let [set, rest @ ..] = sets else { return f(self, w) };
        self.each(w, *set, &mut |p, w, v| {
            w.put(slot, v);
            if rest.is_empty() { f(p, w) } else { p.nest(w, rest, slot + 1, f) }
        })
    }

    fn function(&self, w: &mut Worker, kids: &[NodeId], slot: u32) -> Out<Val> {
        let vals = &self.values;
        let sets = &kids[1..];
        let dom = if let [one] = sets {
            self.eval(w, *one)?
        } else {
            vals.sym(&Sym::Product(sets.iter().map(|&s| self.eval(w, s)).collect::<Out<_>>()?))
        };
        let dom = vals.full(dom)?;
        let from = w.stack.len();
        for &x in vals.elems(dom)? {
            if sets.len() == 1 {
                w.put(slot, x);
            } else {
                for (i, &part) in self.seq(x)?.iter().enumerate() {
                    w.put(slot + small(i), part);
                }
            }
            let v = self.eval(w, kids[0])?;
            let v = vals.full(v)?;
            w.stack.push(v);
        }
        let v = vals.fun(dom, &w.stack[from..]);
        w.stack.truncate(from);
        Ok(v)
    }

    /// `f` with the value of the node `new` at the path on the stack from `at` to `end`.
    fn except(&self, w: &mut Worker, f: Val, at: usize, end: usize, slot: u32, new: NodeId) -> Out<Val> {
        if at == end {
            w.put(slot, f);
            let v = self.eval(w, new)?;
            return self.values.full(v);
        }
        self.values.except(f, w.stack[at], |old| self.except(w, old, at + 1, end, slot, new))
    }

    fn call(&self, w: &mut Worker, f: u32, args: &[NodeId], own: bool) -> Out<Val> {
        let func = &self.funcs[f as usize];
        if w.depth >= DEEPEST {
            return fault(format!("`{}` calls itself more than {DEEPEST} times deep", func.name));
        }
        let from = w.slots.len();
        for &a in args {
            let mark = w.mark();
            let v = match self.eval(w, a).and_then(|v| self.values.full(v).or(Ok(v))) {
                Ok(v) => v,
                Err(e) => {
                    w.back(mark);
                    w.failed = Some(e);
                    FAILED
                }
            };
            w.slots.push(v);
        }
        if own {
            for i in 0..func.captured {
                let v = w.slot(func.params + i);
                w.slots.push(v);
            }
        }
        w.slots.resize(from + func.frame as usize, UNSET);
        let base = std::mem::replace(&mut w.base, from);
        w.depth += 1;
        let v = self.eval(w, func.body);
        w.depth -= 1;
        w.base = base;
        w.slots.truncate(from);
        v
    }

    /// The value of `n`, looked up by the memo's inputs, or worked out and remembered.
    fn remembered(&self, w: &mut Worker, m: u32, n: NodeId) -> Out<Val> {
        let (asked, knew) = w.asked[m as usize];
        // Not worth it here: too few answers were known. And notes are of the parts that are read inside.
        if asked == u32::MAX || w.notes.on && self.memos[m as usize].iter().any(|i| !matches!(i, Input::Slot(_))) {
            return self.eval(w, n);
        }
        let mut inputs = [UNSET; INPUTS];
        for (to, from) in inputs.iter_mut().zip(&self.memos[m as usize]) {
            *to = match *from {
                Input::Slot(s) => w.slot(s),
                Input::Var(v) => w.state[v as usize],
                Input::Prime(v) => w.next[v as usize],
            };
        }
        if w.memo.is_empty() {
            w.memo = vec![Remembered { memo: u32::MAX, inputs: [UNSET; INPUTS], value: UNSET }; REMEMBERED];
        }
        let hash = crate::table::hash(m, inputs.iter().map(|v| v.0));
        #[expect(clippy::cast_possible_truncation, reason = "any bits of a hash do")]
        let at = hash as usize & (REMEMBERED - 1);
        let known = &w.memo[at];
        if known.memo == m && known.inputs == inputs {
            let v = known.value;
            w.asked[m as usize] = (asked + 1, knew + 1);
            return Ok(v);
        }
        w.asked[m as usize] = if asked >= 4096 && knew < asked / 8 {
            (u32::MAX, 0)
        } else if asked >= 1 << 20 {
            (asked / 2, knew / 2)
        } else {
            (asked + 1, knew)
        };
        let v = self.eval(w, n)?;
        // An argument that failed says so again only from its own error.
        if !inputs.contains(&FAILED) {
            w.memo[at] = Remembered { memo: m, inputs, value: v };
        }
        Ok(v)
    }

    #[expect(clippy::too_many_lines, reason = "an arm for each operator")]
    fn lib(&self, w: &mut Worker, l: Lib, kids: &[NodeId]) -> Out<Val> {
        let vals = &self.values;
        // `Print` and `Assert` say what is wrong only when it is.
        if l == Lib::Assert {
            if self.test(w, kids[0])? {
                return Ok(TRUE);
            }
            let said = self.eval(w, kids[1])?;
            return fault(format!("Assert failed: {}", vals.show(said)));
        }
        if l == Lib::Cardinality
            && let Op::Filter(_) = self.nodes[kids[0] as usize].op
        {
            let mut n = 0;
            self.each(w, kids[0], &mut |_, _, _| {
                n += 1;
                Ok(false)
            })?;
            return Ok(vals.int(n));
        }
        let mut args = [UNSET; 3];
        for (to, &k) in args.iter_mut().zip(kids) {
            *to = self.eval(w, k)?;
        }
        let [a, b, c] = args;
        let size = |n: usize| vals.int(i32::try_from(n).unwrap_or(i32::MAX));
        Ok(match l {
            Lib::Len => match vals.as_str(a) {
                Some(s) => size(s.chars().count()),
                None => size(self.seq(a)?.len()),
            },
            Lib::Head => match self.seq(a)?.first() {
                Some(&v) => v,
                None => return fault("Head of an empty sequence"),
            },
            Lib::Tail => match self.seq(a)?.split_first() {
                Some((_, rest)) => vals.seq(rest),
                None => return fault("Tail of an empty sequence"),
            },
            Lib::Append => vals.seq(&[self.seq(a)?, &[vals.full(b)?]].concat()),
            Lib::Concat => match (vals.as_str(a), vals.as_str(b)) {
                (Some(x), Some(y)) => vals.str(&format!("{x}{y}")),
                _ => vals.seq(&[self.seq(a)?, self.seq(b)?].concat()),
            },
            Lib::SubSeq => {
                let (Some(m), Some(n)) = (vals.as_int(b), vals.as_int(c)) else {
                    return fault(format!("SubSeq from {} to {}, which aren't both integers", vals.show(b), vals.show(c)));
                };
                if let Some(s) = vals.as_str(a) {
                    let from = usize::try_from(m.max(1) - 1).unwrap_or(0);
                    let count = usize::try_from(i64::from(n) - i64::from(m.max(1)) + 1).unwrap_or(0);
                    return Ok(vals.str(&s.chars().skip(from).take(count).collect::<String>()));
                }
                let s = self.seq(a)?;
                if m > n {
                    return Ok(EMPTY_SEQ);
                }
                let part = usize::try_from(m).ok().and_then(|m| m.checked_sub(1)).zip(usize::try_from(n).ok());
                match part.and_then(|(m, n)| s.get(m..n)) {
                    Some(part) => vals.seq(part),
                    None => return fault(format!("SubSeq from {m} to {n} of a sequence of {}", s.len())),
                }
            }
            Lib::Cardinality => match vals.as_sym(a) {
                Some(&Sym::Range(from, to)) => match to.checked_sub(from).and_then(|n| n.checked_add(1)) {
                    Some(n) => vals.int(n),
                    None => return fault("the set is too large to count"),
                },
                _ => size(vals.elems(a)?.len()),
            },
            Lib::IsFiniteSet => Val::bool(vals.is_finite(a)?),
            Lib::ToString => vals.str(&vals.show(a)),
            Lib::Print => {
                println!("{}  {}", vals.show(a), vals.show(b));
                b
            }
            Lib::PrintT => {
                println!("{}", vals.show(a));
                TRUE
            }
            Lib::Assert => TRUE,
            Lib::Pair => {
                let a = vals.full(a)?;
                vals.fun(vals.sorted_set(&[a]), &[vals.full(b)?])
            }
            Lib::Merge => {
                let mut pairs = self.pairs(a)?;
                for p in self.pairs(b)? {
                    if !pairs.iter().any(|q| q.0 == p.0) {
                        pairs.push(p);
                    }
                }
                vals.fun_of(pairs)?
            }
            Lib::Permutations => {
                let dom = vals.full(a)?;
                let mut all = Vec::new();
                permute(&mut vals.elems(dom)?.to_vec(), 0, &mut |p| all.push(vals.fun(dom, p)));
                vals.set(&mut all)?
            }
            Lib::TlcEval => vals.full(a)?,
            Lib::TlcGet => {
                if let Some(name) = vals.as_str(a) {
                    return fault(format!("TLCGet(\"{name}\") can't be checked yet"));
                }
                match w.registers.iter().find(|r| r.0 == a) {
                    Some(r) => r.1,
                    None => return fault(format!("TLCGet({}) before a TLCSet", vals.show(a))),
                }
            }
            Lib::TlcSet => {
                let b = vals.full(b)?;
                match w.registers.iter_mut().find(|r| r.0 == a) {
                    Some(r) => r.1 = b,
                    None => w.registers.push((a, b)),
                }
                TRUE
            }
            Lib::RandomElement => {
                let all = vals.elems(a)?;
                if all.is_empty() {
                    return fault("RandomElement of an empty set");
                }
                w.random = crate::table::hash(1, [small((w.random >> 32) as usize), small((w.random & 0xFFFF_FFFF) as usize)]);
                all[usize::try_from(w.random >> 1).unwrap_or(0) % all.len()]
            }
            Lib::JavaTime => {
                let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_secs());
                vals.int(i32::try_from(now & 0x7FFF_FFFF).unwrap_or(0))
            }
        })
    }

    /// A function's arguments, each with its value.
    fn pairs(&self, f: Val) -> Out<Vec<(Val, Val)>> {
        let Some(dom) = self.values.domain_of(f)? else {
            return fault(format!("expected a function, found {}", self.values.show(f)));
        };
        self.values.elems(dom)?.iter().map(|&x| Ok((x, self.values.apply(f, x)?))).collect()
    }

    // Actions. `INIT` says that it is an `Init`, which gives the variables of the state their values.

    fn then<const INIT: bool>(&self, w: &mut Worker, rest: Option<&Rest>, found: &mut Found) -> Out<bool> {
        let Some(rest) = rest else { return found(w) };
        match rest.act {
            Todo::All(a, from) => self.all::<INIT>(w, a, from, rest.then, found),
            Todo::These([]) => self.then::<INIT>(w, rest.then, found),
            Todo::These([first, more @ ..]) => self.act::<INIT>(w, *first, Some(&Rest { act: Todo::These(more), then: rest.then }), found),
        }
    }

    fn all<const INIT: bool>(&self, w: &mut Worker, a: ActId, from: usize, then: Option<&Rest>, found: &mut Found) -> Out<bool> {
        let Act::All(all) = &self.acts[a as usize] else { return Ok(false) };
        // What doesn't branch is done here; the rest waits for each branch of what does.
        for (i, &part) in all.iter().enumerate().skip(from) {
            let last = i + 1 == all.len();
            match &self.acts[part as usize] {
                Act::Guard(n) => {
                    if !self.test(w, *n)? {
                        return Ok(false);
                    }
                }
                _ if last => return self.act::<INIT>(w, part, then, found),
                _ => return self.act::<INIT>(w, part, Some(&Rest { act: Todo::All(a, i + 1), then }), found),
            }
        }
        self.then::<INIT>(w, then, found)
    }

    /// Does `a` in every way it can be done, each followed by the rest; whether to stop.
    fn act<const INIT: bool>(&self, w: &mut Worker, a: ActId, rest: Option<&Rest>, found: &mut Found) -> Out<bool> {
        match &self.acts[a as usize] {
            Act::All(_) => self.all::<INIT>(w, a, 0, rest, found),
            Act::Any(any) => {
                let named = w.named;
                for &a in any {
                    w.named = named;
                    if self.act::<INIT>(w, a, rest, found)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Act::If(c, a, b) => {
                let which = if self.test(w, *c)? { *a } else { *b };
                self.act::<INIT>(w, which, rest, found)
            }
            Act::Case(arms, other) => {
                for &(c, a) in arms {
                    if self.test(w, c)? {
                        return self.act::<INIT>(w, a, rest, found);
                    }
                }
                match other {
                    Some(o) => self.act::<INIT>(w, *o, rest, found),
                    None => fault("no condition of a CASE in an action holds, and it has no OTHER"),
                }
            }
            Act::Exists(slot, sets, body) => self.nest(w, sets, *slot, &mut |p, w| p.act::<INIT>(w, *body, rest, found)),
            Act::Forall(slot, sets, body) => {
                let mut choices = Vec::new();
                self.nest(w, sets, *slot, &mut |_, w| {
                    choices.push((0..sets.len()).map(|i| w.slot(slot + small(i))).collect::<Vec<_>>());
                    Ok(false)
                })?;
                self.every::<INIT>(w, &choices, *slot, *body, rest, found)
            }
            Act::Let(slot, a) => {
                w.put(*slot, UNSET);
                self.act::<INIT>(w, *a, rest, found)
            }
            Act::Guard(n) => Ok(self.test(w, *n)? && self.then::<INIT>(w, rest, found)?),
            Act::Set(var, n) if !INIT && w.notes.on && w.next[*var as usize] == UNSET => self.note_set(w, *var, *n, rest, found),
            Act::Set(var, n) => {
                let v = self.eval(w, *n)?;
                let v = self.values.full(v)?;
                self.give::<INIT>(w, *var, v, rest, found)
            }
            Act::In(var, n) => {
                let given = if INIT { w.state[*var as usize] } else { w.next[*var as usize] };
                if given != UNSET {
                    let given = if INIT { given } else { self.next_value(w, *var)? };
                    return Ok(self.is_in(w, given, *n)? && self.then::<INIT>(w, rest, found)?);
                }
                self.each(w, *n, &mut |p, w, v| p.give::<INIT>(w, *var, v, rest, found))
            }
            Act::Same(var) if !INIT && w.notes.on && w.next[*var as usize] == UNSET => {
                w.next[*var as usize] = SAME;
                let stop = self.then::<INIT>(w, rest, found);
                w.next[*var as usize] = UNSET;
                stop
            }
            Act::Same(var) => {
                let v = w.state[*var as usize];
                if w.notes.on {
                    w.notes.read(*var, false, Part::Whole, v);
                }
                self.give::<INIT>(w, *var, v, rest, found)
            }
            Act::Named(_, _, body) => {
                w.named = a;
                self.act::<INIT>(w, *body, rest, found)
            }
        }
    }

    fn give<const INIT: bool>(&self, w: &mut Worker, var: u32, v: Val, rest: Option<&Rest>, found: &mut Found) -> Out<bool> {
        let to = if INIT { &mut w.state } else { &mut w.next };
        let given = to[var as usize];
        if given != UNSET {
            let given = if INIT { given } else { self.next_value(w, var)? };
            return Ok(self.values.eq(given, v)? && self.then::<INIT>(w, rest, found)?);
        }
        to[var as usize] = v;
        let stop = self.then::<INIT>(w, rest, found);
        (if INIT { &mut w.state } else { &mut w.next })[var as usize] = UNSET;
        stop
    }

    /// The body for each of the choices, one after the other, then the rest.
    fn every<const INIT: bool>(
        &self,
        w: &mut Worker,
        choices: &[Vec<Val>],
        slot: u32,
        body: ActId,
        rest: Option<&Rest>,
        found: &mut Found,
    ) -> Out<bool> {
        let [first, more @ ..] = choices else { return self.then::<INIT>(w, rest, found) };
        for (i, &v) in first.iter().enumerate() {
            w.put(slot + small(i), v);
        }
        // The rest runs inside: its slots are its own, and the choice is put back for each way of the body.
        let target = if INIT { w.state.clone() } else { w.next.clone() };
        let mut ways = Vec::new();
        self.act::<INIT>(w, body, None, &mut |w| {
            ways.push((if INIT { w.state.clone() } else { w.next.clone() }, w.notes.changes.clone()));
            Ok(false)
        })?;
        let had = w.notes.changes.clone();
        for (way, changes) in ways {
            *(if INIT { &mut w.state } else { &mut w.next }) = way;
            w.notes.changes = changes;
            if self.every::<INIT>(w, more, slot, body, rest, found)? {
                return Ok(true);
            }
        }
        *(if INIT { &mut w.state } else { &mut w.next }) = target;
        w.notes.changes = had;
        Ok(false)
    }
}

/// Whether TLC holds the set as a list of its elements: one that is written out, or a range.
fn listed(vals: &Values, set: Val) -> bool {
    matches!(vals.as_sym(set), None | Some(Sym::Range(..)))
}

/// Every order of `all[from..]`.
fn permute(all: &mut [Val], from: usize, f: &mut impl FnMut(&[Val])) {
    if from + 1 >= all.len() {
        return f(all);
    }
    for i in from..all.len() {
        all.swap(from, i);
        permute(all, from + 1, f);
        all.swap(from, i);
    }
}
