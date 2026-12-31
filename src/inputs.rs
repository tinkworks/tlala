//! Finds what each part of a program depends on, and marks the parts worth remembering: one that depends
//! on nothing is worked out once ([`Op::Once`]), and a loop that depends on a few variables and slots is
//! looked up by their values ([`Op::Memo`]). A state is mostly like the one before it, so most of what a
//! spec asks about it was asked before. A definition is written out wherever it is used, so many parts are the same but
//! for the numbers of their slots ([`Shapes`]): these share what they remember.

use crate::lexer::small;
use crate::program::{Act, ActId, INPUTS, Input, Memo, Node, NodeId, Op, Program};
use crate::vars::Vars;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::OnceLock;

/// What a part depends on, and roughly how many nodes working it out takes.
#[derive(Clone, Default, PartialEq, Debug)]
struct Needs {
    /// The slots it reads that aren't set inside it, sorted.
    slots: Vec<u32>,
    vars: Vars,
    primes: Vars,
    /// It doesn't have the same value each time: `RandomElement(S)`, or prints.
    impure: bool,
    cost: u32,
}

impl Needs {
    fn add(&mut self, other: &Needs) {
        self.slots.extend(&other.slots);
        self.slots.sort_unstable();
        self.slots.dedup();
        self.vars.add_all(&other.vars);
        self.primes.add_all(&other.primes);
        self.impure |= other.impure;
        self.cost = self.cost.saturating_add(other.cost);
    }

    fn without(&mut self, first: u32, n: u32) {
        self.slots.retain(|s| !(first..first + n).contains(s));
    }

    fn is_constant(&self) -> bool {
        self.slots.is_empty() && self.vars.is_empty() && self.primes.is_empty() && !self.impure
    }

    fn inputs(&self) -> Option<Vec<Input>> {
        let all: Vec<Input> = (self.slots.iter().map(|&s| Input::Slot(s)))
            .chain(self.vars.iter().map(Input::Var))
            .chain(self.primes.iter().map(Input::Prime))
            .collect();
        (!self.impure && all.len() <= INPUTS).then_some(all)
    }
}

/// What a loop's body counts for: how often it runs isn't known.
const TURNS: u32 = 8;
/// The least that remembering is worth: a look-up takes as long as a few nodes.
const WORTH: u32 = 40;

struct Finder<'p> {
    p: &'p Program,
    nodes: Vec<Option<Needs>>,
    funcs: Vec<Needs>,
    steps: Vec<Needs>,
}

impl Finder<'_> {
    fn node(&mut self, n: NodeId) -> Needs {
        if let Some(known) = &self.nodes[n as usize] {
            return known.clone();
        }
        let op = self.p.nodes[n as usize].op;
        let kids = self.p.kids(n);
        let mut all = Needs::default();
        let first = match op {
            Op::Forall(s) | Op::Exists(s) | Op::Choose(s) | Op::Filter(s) | Op::Map(s) | Op::Function(s) => {
                Some((s, small(kids.len()) - 1))
            }
            Op::SelectSeq(s) => Some((s, 1)),
            Op::SortSeq(s) => Some((s, 2)),
            _ => None,
        };
        if let Some((slot, n)) = first {
            all = self.node(kids[0]);
            all.without(slot, n);
            all.cost = all.cost.saturating_mul(TURNS);
            for &set in &kids[1..] {
                all.add(&self.node(set));
            }
        } else {
            for &k in kids {
                all.add(&self.node(k));
            }
        }
        all.cost = all.cost.saturating_add(1);
        match op {
            Op::Slot(s) => all.add(&Needs { slots: vec![s], ..Needs::default() }),
            Op::Var(v) => all.vars.add(v),
            Op::Prime(v) => all.primes.add(v),
            Op::Let(s) | Op::Except(s) => all.without(s, 1),
            Op::Call(f) => all.add(&self.funcs[f as usize].clone()),
            Op::CallSelf(f) => {
                all.add(&self.funcs[f as usize].clone());
                let func = &self.p.funcs[f as usize];
                all.add(&Needs { slots: (func.params..func.params + func.captured).collect(), cost: WORTH, ..Needs::default() });
            }
            Op::Lib(l) if !l.is_steady() => all.impure = true,
            // What an operator does that is given at run time isn't known here.
            Op::Fail(_) | Op::Passed => all.impure = true,
            Op::Subsets | Op::Functions | Op::Records(_) | Op::Product | Op::Union | Op::Range => all.cost = all.cost.saturating_add(8),
            Op::Enabled(a) => {
                let mut act = self.act(a);
                act.primes = Vars::default();
                all.add(&act);
            }
            Op::Composed(a) => all.add(&self.act(a)),
            _ => {}
        }
        self.nodes[n as usize] = Some(all.clone());
        all
    }

    fn act(&mut self, a: ActId) -> Needs {
        let mut all = Needs::default();
        match &self.p.acts[a as usize] {
            Act::All(acts) | Act::Any(acts) => {
                for &a in acts {
                    all.add(&self.act(a));
                }
            }
            Act::If(c, a, b) => {
                all = self.node(*c);
                all.add(&self.act(*a));
                all.add(&self.act(*b));
            }
            Act::Case(arms, other) => {
                for &(c, a) in arms {
                    all.add(&self.node(c));
                    all.add(&self.act(a));
                }
                if let Some(o) = other {
                    all.add(&self.act(*o));
                }
            }
            Act::Exists(slot, sets, body) | Act::Forall(slot, sets, body) => {
                all = self.act(*body);
                all.without(*slot, small(sets.len()));
                all.cost = all.cost.saturating_mul(TURNS);
                for &s in sets {
                    all.add(&self.node(s));
                }
            }
            Act::Let(slot, a) => {
                all = self.act(*a);
                all.without(*slot, 1);
            }
            Act::Guard(n) | Act::Set(_, n) | Act::In(_, n) => all = self.node(*n),
            Act::Late(n, a) => {
                all = self.act(*a);
                all.add(&self.node(*n));
            }
            Act::Same(v) => all.vars.add(*v),
            // The second reads another state than the one around it.
            Act::Compose(a, b) => {
                all = self.act(*a);
                all.add(&self.act(*b));
                all.impure = true;
            }
            Act::Passed(_, args) => {
                for &n in args {
                    all.add(&self.node(n));
                }
                all.impure = true;
            }
            Act::Inside(_, _, a) => all = self.act(*a),
            Act::Named(_, args, a) => {
                all = self.act(*a);
                for (_, n) in args {
                    all.add(&self.node(*n));
                }
            }
            Act::Call(f, args, own) => {
                all = self.steps[*f as usize].clone();
                for &n in args {
                    all.add(&self.node(n));
                }
                if *own {
                    let func = &self.p.step_funcs[*f as usize];
                    all.add(&Needs { slots: (func.params..func.params + func.captured).collect(), ..Needs::default() });
                }
            }
        }
        all
    }
}

/// Puts an [`Op::Once`] or an [`Op::Memo`] around the parts of `p` that are worth it.
pub(crate) fn remember(p: &mut Program) {
    // What a function needs may be what it needs itself: go round until nothing is new.
    let mut funcs = vec![Needs::default(); p.funcs.len()];
    let mut steps = vec![Needs::default(); p.step_funcs.len()];
    let needs = loop {
        let mut f = Finder { p, nodes: vec![None; p.nodes.len()], funcs: funcs.clone(), steps: steps.clone() };
        let found: Vec<Needs> = (0..p.funcs.len())
            .map(|i| {
                let mut n = f.node(p.funcs[i].body);
                n.slots.clear();
                n
            })
            .collect();
        let found_steps: Vec<Needs> = (0..p.step_funcs.len())
            .map(|i| {
                let mut n = f.act(p.step_funcs[i].body);
                n.slots.clear();
                n
            })
            .collect();
        let same = |a: &Needs, b: &Needs| a.vars == b.vars && a.primes == b.primes && a.impure == b.impure;
        if found.iter().zip(&funcs).chain(found_steps.iter().zip(&steps)).all(|(a, b)| same(a, b)) {
            for n in 0..p.nodes.len() {
                f.node(small(n));
            }
            break f.nodes;
        }
        (funcs, steps) = (found, found_steps);
    };
    let needs: Vec<Needs> = needs.into_iter().map(Option::unwrap_or_default).collect();
    let mut needs = needs;
    narrow(p, &mut needs);
    let mut shapes = Shapes { of: vec![None; p.nodes.len()], known: HashMap::new() };
    for n in 0..p.nodes.len() {
        shapes.node(p, &needs, small(n));
    }
    let mut w = Wrapper { needs, shapes: shapes.of, first: HashMap::new(), done: HashMap::new() };
    for n in 0..p.nodes.len() {
        let node = p.nodes[n];
        if w.needs[n].is_constant() {
            continue;
        }
        for k in node.first..node.first + node.len {
            let kid = p.kids[k as usize];
            p.kids[k as usize] = w.wrap(p, kid);
        }
    }
    for i in 0..p.funcs.len() {
        let body = p.funcs[i].body;
        p.funcs[i].body = w.wrap(p, body);
    }
    let mut acts = std::mem::take(&mut p.acts);
    for a in &mut acts {
        match a {
            Act::If(n, ..) | Act::Guard(n) | Act::Late(n, _) | Act::Set(_, n) | Act::In(_, n) => *n = w.wrap(p, *n),
            Act::Case(arms, _) => arms.iter_mut().for_each(|(n, _)| *n = w.wrap(p, *n)),
            Act::Exists(_, sets, _) | Act::Forall(_, sets, _) => sets.iter_mut().for_each(|n| *n = w.wrap(p, *n)),
            Act::Named(_, args, _) => args.iter_mut().for_each(|(_, n)| *n = w.wrap(p, *n)),
            Act::Call(_, args, _) | Act::Passed(_, args) => args.iter_mut().for_each(|n| *n = w.wrap(p, *n)),
            Act::All(_) | Act::Any(_) | Act::Let(..) | Act::Inside(..) | Act::Same(_) | Act::Compose(..) => {}
        }
    }
    p.acts = acts;
    take_apart(p);
    let mut roots = std::mem::take(&mut p.invariants);
    for (_, root) in &mut roots {
        root.id = w.wrap(p, root.id);
    }
    p.invariants = roots;
}

/// Adds the actions of [`Program::tests`].
fn take_apart(p: &mut Program) {
    let count = p.acts.len();
    let add = |p: &mut Program, act| {
        p.acts.push(act);
        small(p.acts.len() - 1)
    };
    let (never, always) = (add(p, Act::Any(Vec::new())), add(p, Act::All(Vec::new())));
    for a in 0..count {
        let tests = match &p.acts[a] {
            &Act::If(c, ..) => [add(p, Act::Guard(c)), add(p, Act::If(c, never, always))],
            Act::Exists(_, sets, _) if let [set] = sets[..] => {
                let Some((.., test)) = p.picked(set) else { continue };
                [add(p, Act::Guard(test)); 2]
            }
            _ => continue,
        };
        p.tests.insert(small(a), tests);
    }
}

/// Puts an [`Op::Between`] around each `SUBSET S` of a loop or a filter whose body begins with `x \subseteq T`,
/// `T \subseteq x` or `\A y \in x : P`, which is `x \subseteq {y \in S : P}`. A filter uses it only in `Init`: see
/// `Worker::narrows`.
fn narrow(p: &mut Program, needs: &mut Vec<Needs>) {
    for n in 0..p.nodes.len() {
        let node = p.nodes[n];
        let (Op::Forall(first) | Op::Exists(first) | Op::Choose(first) | Op::Filter(first)) = node.op else { continue };
        // A filter behind a definition is worked out more than once: a random one would be another set each time.
        if matches!(node.op, Op::Filter(_)) && needs[n].impure {
            continue;
        }
        let mut parts = Vec::new();
        let body = p.kids(small(n))[0];
        if let Op::Forall(_) = node.op {
            if p.nodes[body as usize].op == Op::Implies {
                conditions(p, p.kids(body)[0], &mut parts);
            }
        } else {
            conditions(p, body, &mut parts);
        }
        let last = (node.first + node.len - 1) as usize;
        if let Some(to) = between(p, needs, p.kids[last], first + node.len - 2, &parts, matches!(node.op, Op::Filter(_))) {
            p.kids[last] = to;
        }
    }
    for a in 0..p.acts.len() {
        let Act::Exists(first, sets, body) = &p.acts[a] else { continue };
        let mut parts = Vec::new();
        guards(p, *body, &mut parts);
        let (set, slot) = (sets[sets.len() - 1], first + small(sets.len()) - 1);
        if let Some(to) = between(p, needs, set, slot, &parts, false)
            && let Act::Exists(_, sets, _) = &mut p.acts[a]
            && let Some(last) = sets.last_mut()
        {
            *last = to;
        }
    }
}

/// The conditions that `n` asks one after another.
fn conditions(p: &Program, n: NodeId, all: &mut Vec<NodeId>) {
    if p.nodes[n as usize].op == Op::And { p.kids(n).iter().for_each(|&k| conditions(p, k, all)) } else { all.push(n) }
}

/// The conditions that `a` asks before it does anything; whether that is all of it.
fn guards(p: &Program, a: ActId, all: &mut Vec<NodeId>) -> bool {
    match &p.acts[a as usize] {
        Act::All(acts) => acts.iter().all(|&a| guards(p, a, all)),
        Act::Named(_, _, a) | Act::Inside(_, _, a) => guards(p, *a, all),
        Act::Guard(n) => {
            conditions(p, *n, all);
            true
        }
        _ => false,
    }
}

/// The node for `set`, whose elements are put in `slot` and then asked `parts`, if the first of them say what a subset
/// is between. A loop that is constant is worked out once anyway, which `constant` says to do it for too.
fn between(p: &mut Program, needs: &mut Vec<Needs>, set: NodeId, slot: u32, parts: &[NodeId], constant: bool) -> Option<NodeId> {
    if p.nodes[set as usize].op != Op::Subsets {
        return None;
    }
    let (mut above, mut below) = (Vec::new(), Vec::new());
    for &n in parts {
        if let (Op::Forall(each), &[test, of]) = (p.nodes[n as usize].op, p.kids(n))
            && p.nodes[of as usize].op == Op::Slot(slot)
        {
            let all = p.kids(set)[0];
            let mut of = needs[test as usize].clone();
            // `S` is worked out for the bound too: a random one would be another set there.
            if of.impure || needs[all as usize].impure || of.slots.contains(&slot) {
                break;
            }
            of.without(each, 1);
            of.cost = of.cost.saturating_mul(TURNS);
            of.add(&needs[all as usize]);
            needs.push(of);
            above.push(add(p, Op::Filter(each), &[test, all], n));
            continue;
        }
        if p.nodes[n as usize].op != Op::SubsetEq {
            break;
        }
        let (a, b) = (p.kids(n)[0], p.kids(n)[1]);
        let is_it = |n: NodeId| p.nodes[n as usize].op == Op::Slot(slot);
        let (bound, to) = if is_it(a) { (b, &mut above) } else { (a, &mut below) };
        let of = &needs[bound as usize];
        if is_it(a) == is_it(b) || of.impure || of.slots.contains(&slot) {
            break;
        }
        to.push(bound);
    }
    let kids: Vec<NodeId> = [set].into_iter().chain(above.iter().copied()).chain(below).collect();
    let mut all = Needs::default();
    for &k in &kids {
        all.add(&needs[k as usize]);
    }
    if kids.len() == 1 || (all.is_constant() && !constant) {
        return None;
    }
    needs.push(all);
    Some(add(p, Op::Between(small(above.len())), &kids, set))
}

/// A new node, which is where `at` is in the spec.
fn add(p: &mut Program, op: Op, kids: &[NodeId], at: NodeId) -> NodeId {
    p.nodes.push(Node { op, first: small(p.kids.len()), len: small(kids.len()) });
    p.kids.extend(kids);
    p.places.push(p.places[at as usize]);
    small(p.nodes.len() - 1)
}

/// The shape of a part, and the slots it reads that aren't set inside it, in the order they are met.
type Shape = (u32, Rc<[u32]>);

/// Numbers the parts by what they are but for the numbers of their slots: two of one number have the same value where
/// the slots of the one have the values of the other's, in order.
struct Shapes {
    of: Vec<Option<Shape>>,
    /// By the operator without its slot, and for each part its shape and which of the slots around it are its own.
    known: HashMap<(Op, Vec<u32>), u32>,
}

impl Shapes {
    fn node(&mut self, p: &Program, needs: &[Needs], n: NodeId) -> Shape {
        if let Some(known) = &self.of[n as usize] {
            return known.clone();
        }
        let kids = p.kids(n);
        // The operator, the slots it sets, and how many of its parts see these.
        let (op, first, count, see) = match p.nodes[n as usize].op {
            Op::Forall(s) => (Op::Forall(0), s, kids.len() - 1, 1),
            Op::Exists(s) => (Op::Exists(0), s, kids.len() - 1, 1),
            Op::Choose(s) => (Op::Choose(0), s, kids.len() - 1, 1),
            Op::Filter(s) => (Op::Filter(0), s, kids.len() - 1, 1),
            Op::Map(s) => (Op::Map(0), s, kids.len() - 1, 1),
            Op::Function(s) => (Op::Function(0), s, kids.len() - 1, 1),
            Op::SelectSeq(s) => (Op::SelectSeq(0), s, 1, 1),
            Op::SortSeq(s) => (Op::SortSeq(0), s, 2, 1),
            Op::Let(s) => (Op::Let(0), s, 1, 1),
            Op::Except(s) => (Op::Except(0), s, 1, kids.len()),
            op => (op, 0, 0, 0),
        };
        let shape = match op {
            // Their value is their part's.
            Op::Lazy(_) | Op::Once(_) => self.node(p, needs, kids[0]),
            Op::Slot(s) => (self.number(Op::Slot(0), Vec::new()), [s].into()),
            // What these read is not in their parts: each is only like itself.
            Op::Enabled(_) | Op::Composed(_) | Op::CallSelf(_) | Op::Fail(_) => {
                (self.number(op, vec![n]), needs[n as usize].slots.as_slice().into())
            }
            _ => {
                let (mut key, mut free) = (Vec::new(), Vec::new());
                for (i, &k) in kids.iter().enumerate() {
                    let (shape, slots) = self.node(p, needs, k);
                    key.extend([shape, small(slots.len())]);
                    for &s in &*slots {
                        if i < see && (first..first + small(count)).contains(&s) {
                            key.push(s - first);
                            continue;
                        }
                        let at = free.iter().position(|&f| f == s).unwrap_or_else(|| {
                            free.push(s);
                            free.len() - 1
                        });
                        key.push(small(count + at));
                    }
                }
                (self.number(op, key), free.into())
            }
        };
        self.of[n as usize] = Some(shape.clone());
        shape
    }

    fn number(&mut self, op: Op, key: Vec<u32>) -> u32 {
        let next = small(self.known.len());
        *self.known.entry((op, key)).or_insert(next)
    }
}

struct Wrapper {
    needs: Vec<Needs>,
    shapes: Vec<Option<Shape>>,
    /// The first memo of each shape.
    first: HashMap<u32, u32>,
    done: HashMap<NodeId, NodeId>,
}

impl Wrapper {
    /// `n`, or a node that remembers it.
    fn wrap(&mut self, p: &mut Program, n: NodeId) -> NodeId {
        if let Some(&done) = self.done.get(&n) {
            return done;
        }
        let needs = &self.needs[n as usize];
        let op = p.nodes[n as usize].op;
        let is_loop = matches!(
            op,
            Op::Forall(_) | Op::Exists(_) | Op::Choose(_) | Op::Filter(_) | Op::Map(_) | Op::Function(_) | Op::SelectSeq(_) | Op::Union
        ) || matches!(op, Op::Call(f) if p.funcs[f as usize].params + p.funcs[f as usize].captured > 0)
            || matches!(op, Op::And | Op::Or | Op::Let(_) | Op::Implies | Op::If | Op::Case(_) | Op::Enabled(_));
        let with = if needs.is_constant() {
            if let Op::Const(_) = op {
                None
            } else {
                p.once.push(OnceLock::new());
                Some(Op::Once(small(p.once.len() - 1)))
            }
        } else if is_loop && needs.cost >= WORTH {
            needs.inputs().map(|mut inputs| {
                let m = small(p.memos.len());
                let mut like = m;
                if let Some((shape, slots)) = &self.shapes[n as usize]
                    && slots.len() == needs.slots.len()
                    && slots.iter().all(|s| needs.slots.contains(s))
                {
                    inputs.iter_mut().zip(&**slots).for_each(|(to, &s)| *to = Input::Slot(s));
                    like = *self.first.entry(*shape).or_insert(m);
                }
                p.memos.push(Memo { like, inputs });
                Op::Memo(m)
            })
        } else {
            None
        };
        let out = with.map_or(n, |op| {
            let first = small(p.kids.len());
            p.kids.push(n);
            p.nodes.push(Node { op, first, len: 1 });
            p.places.push(p.places[n as usize]);
            small(p.nodes.len() - 1)
        });
        self.done.insert(n, out);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{compile, config, modules};

    /// The memos of the two loops over `p` and `q` that an invariant of the spec has.
    fn memos(invariant: &str) -> [Memo; 2] {
        let spec = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/checks/Alike.tla");
        let config = config::parse(&format!("INIT Init\nNEXT Next\nINVARIANT {invariant}\n")).expect("a config that parses");
        let (sources, by_name) = modules::load(&spec, Some("Alike"), &[]).ok().expect("a spec that loads");
        let p: Program = compile::compile(&sources, &by_name, &config).expect("a spec that compiles");
        let of_a_loop = |m: usize| {
            let is = |n: &Node| n.op == Op::Memo(small(m));
            p.nodes.iter().find(|n| is(n)).is_some_and(|n| matches!(p.nodes[p.kids[n.first as usize] as usize].op, Op::Exists(_)))
        };
        let loops: Vec<usize> = (0..p.memos.len()).filter(|&m| of_a_loop(m)).collect();
        let found: Vec<Memo> = p.memos.into_iter().enumerate().filter(|(m, _)| loops.contains(m)).map(|(_, m)| m).collect();
        found.try_into().unwrap_or_else(|all: Vec<Memo>| panic!("{invariant}: {} loops", all.len()))
    }

    #[test]
    fn a_definition_that_is_used_twice_shares_what_it_remembers() {
        let [a, b] = memos("Twice");
        assert_eq!((a.like, a.inputs), (b.like, b.inputs));
    }

    #[test]
    fn arguments_the_other_way_round_are_looked_up_the_other_way_round() {
        let [a, mut b] = memos("Swapped");
        assert_eq!(a.like, b.like);
        assert_ne!(a.inputs, b.inputs);
        b.inputs.reverse();
        assert_eq!(a.inputs, b.inputs);
    }

    #[test]
    fn parts_that_differ_share_nothing() {
        for invariant in ["Same", "Number", "Operator", "Bound", "Free"] {
            let [a, b] = memos(invariant);
            assert_ne!(a.like, b.like, "{invariant}");
        }
    }
}
