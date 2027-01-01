//! What working out a definition is sure to evaluate, as TLC 1.7.4 does it: [`Compiler::surely_takes`].
//!
//! TLC evaluates the operands of an operator of the language or of a standard module, but what an operator of the spec is
//! given, and what a `LET` defines, only where that is used. `tests/checks/ScopeSure.tla` holds the forms to TLC's answers.
//! What isn't known to be evaluated is left out: it then counts as what TLC may get by without.

use super::{Compiler, Global, Out, Read, mentions, symbol};
use crate::ast::{Bound, BoundId, DefId, Expr, ExprId, List, Tree};
use crate::lexer::Tok;
use crate::modules::Builtin;
use std::collections::{HashMap, HashSet};

/// An expression, by its context and tree.
type Place = (usize, usize, ExprId);

/// What is done with the value of an expression.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Use {
    /// No more than to work it out, which for a function leaves what it has for each argument.
    Value,
    /// It is in the value of the definition, which TLC writes out: what its functions have too.
    Whole,
    /// It is applied to something.
    Applied,
}

/// An expression that is sure to be evaluated: the number of the [`Names`] around it, and of the arguments that it is
/// called with.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Sure {
    at: Place,
    names: usize,
    used: Use,
    args: Option<usize>,
}

/// Parameters with what they are given, the definitions of a `LET`, or what a quantifier, a set or a function binds, and the
/// number of those around.
struct Names<'t> {
    all: Vec<(&'t str, Named)>,
    around: Option<usize>,
}

#[derive(Clone, Copy)]
enum Named {
    /// What it is given, and the names around that.
    Given(Place, usize),
    /// What a `LET` defines, with its context and tree.
    Def(usize, usize, DefId),
    /// It is bound: no constant, and nothing more to look at.
    Bound,
}

/// The most [`Names`] in one walk. Each call has its own, and a few operators that use each other twice make any number of
/// calls. After that what has names of its own isn't looked at: they would be taken for others.
const CALLED: usize = 256;

/// What is still to look at, and the names and arguments there.
struct Walk<'t> {
    todo: Vec<Sure>,
    /// The first has none.
    names: Vec<Names<'t>>,
    args: Vec<Vec<(Place, usize)>>,
    /// The names bound for a body, by that and the number of those around: the same each time that the walk comes to it.
    bound: HashMap<(Place, usize), usize>,
}

impl<'t> Walk<'t> {
    /// What `name` is among the names, and the number of those that have it.
    fn named(&self, name: &str, names: usize) -> Option<(Named, usize)> {
        let mut at = Some(names);
        while let Some(n) = at {
            if let Some(&(_, found)) = self.names[n].all.iter().find(|(of, _)| *of == name) {
                return Some((found, n));
            }
            at = self.names[n].around;
        }
        None
    }

    fn add_names(&mut self, all: Vec<(&'t str, Named)>, around: usize) -> Option<usize> {
        if self.names.len() >= CALLED {
            return None;
        }
        self.names.push(Names { all, around: Some(around) });
        Some(self.names.len() - 1)
    }

    /// The body of an operator with these parameters, which `from` calls.
    fn call(&mut self, params: Vec<&'t str>, body: Place, around: usize, from: Sure) {
        let Some(args) = from.args.map(|n| &self.args[n]).filter(|args| args.len() == params.len()) else { return };
        let all = params.into_iter().zip(args).map(|(name, &(at, names))| (name, Named::Given(at, names))).collect();
        let Some(names) = self.add_names(all, around) else { return };
        self.todo.push(Sure { at: body, names, used: from.used, args: None });
    }

    /// The body `from`, where the names of the bounds stand for what is bound.
    fn bind(&mut self, t: &'t Tree, bounds: impl Iterator<Item = BoundId>, from: Sure) {
        let known = self.bound.get(&(from.at, from.names)).copied();
        let names = known.or_else(|| {
            let vars = bounds.flat_map(|b| t.list(t[b].vars)).flat_map(|v| match t[v] {
                Expr::Tuple(all) => t.list(all).collect(),
                _ => vec![v],
            });
            self.add_names(vars.map(|v| (t.word(v), Named::Bound)).collect(), from.names)
        });
        let Some(names) = names else { return };
        self.bound.insert((from.at, from.names), names);
        self.todo.push(Sure { names, args: None, ..from });
    }

    /// What a definition says, where `from` names it.
    fn def(&mut self, t: &'t Tree, (ctx, tree, d): (usize, usize, DefId), around: usize, from: Sure) {
        let def = &t[d];
        let body = (ctx, tree, def.body);
        if !def.fn_bounds.is_empty() {
            // One that uses itself isn't written out.
            let used = if from.used == Use::Whole && mentions(t, def.body, t.name(def.name)) { Use::Value } else { from.used };
            self.function(t, def.fn_bounds, Sure { at: body, names: around, used, ..from });
        } else if def.params.is_empty() {
            self.todo.push(Sure { at: body, names: around, used: from.used, args: None });
        } else {
            self.call(def.params.iter().map(|p| t.name(p.name)).collect(), body, around, from);
        }
    }

    /// A function over the bounds, whose body `body` is: it is worked out for what the function is applied to, or for all
    /// that it is over if that is written out.
    fn function(&mut self, t: &'t Tree, bounds: List<BoundId>, body: Sure) {
        self.sets(t, t.list(bounds), body);
        match body.used {
            Use::Applied => self.bind(t, t.list(bounds), Sure { used: Use::Value, ..body }),
            Use::Whole if t.list(bounds).all(|b| has_some(t, t[b])) => self.bind(t, t.list(bounds), body),
            Use::Whole | Use::Value => {}
        }
    }

    /// The sets of the bounds, beside `from`.
    fn sets(&mut self, t: &Tree, bounds: impl Iterator<Item = BoundId>, from: Sure) {
        for set in bounds.filter_map(|b| t[b].set) {
            self.value(set, from);
        }
    }

    /// What binds names for `body`, which is evaluated at least once if there is something for each.
    fn each(&mut self, t: &'t Tree, bounds: impl Iterator<Item = BoundId> + Clone, body: ExprId, from: Sure) {
        self.sets(t, bounds.clone(), from);
        if bounds.clone().all(|b| has_some(t, t[b])) {
            let (ctx, tree, _) = from.at;
            self.bind(t, bounds, Sure { at: (ctx, tree, body), used: Use::Value, ..from });
        }
    }

    /// The value of `e`, which is written where `from` is.
    fn value(&mut self, e: ExprId, from: Sure) {
        self.part(e, from, Use::Value);
    }

    fn part(&mut self, e: ExprId, from: Sure, used: Use) {
        let (ctx, tree, _) = from.at;
        self.todo.push(Sure { at: (ctx, tree, e), names: from.names, used, args: None });
    }
}

/// Whether the set of the bound is written out and has an element.
fn has_some(t: &Tree, bound: Bound) -> bool {
    bound.set.is_some_and(|set| matches!(t[set], Expr::SetEnum(all) if !all.is_empty()))
}

/// Whether `e` is a tuple or a record as it is written, that has something at `step` of an `EXCEPT`. Where there is nothing,
/// TLC doesn't evaluate what is to be put there.
fn has_at(t: &Tree, e: ExprId, step: ExprId) -> bool {
    match (t[e], t[step]) {
        (Expr::Tuple(all), Expr::Tuple(at)) => {
            let at = t.only(at).filter(|&n| matches!(t[n], Expr::Num(_)));
            at.and_then(|n| t.word(n).parse().ok()).is_some_and(|n: usize| (1..=t.list(all).len()).contains(&n))
        }
        (Expr::Record(fields), Expr::Name(_)) => t.pairs(fields).any(|(name, _)| t.word(name) == t.word(step)),
        _ => false,
    }
}

/// How many of its operands TLC evaluates whatever the others are, for an operator of the language with this symbol.
fn of_language(op: Tok) -> Option<usize> {
    match op {
        Tok::And | Tok::Or | Tok::Implies => Some(1),
        Tok::Iff
        | Tok::Eq
        | Tok::Ne
        | Tok::In
        | Tok::NotIn
        | Tok::SubsetEq
        | Tok::Cup
        | Tok::Cap
        | Tok::Setminus
        | Tok::Not
        | Tok::Subset
        | Tok::Union
        | Tok::Domain => Some(2),
        _ => None,
    }
}

impl<'t> Compiler<'t> {
    /// Whether working out `g`, which has no parameters, is sure to take one of the constants in `none`.
    pub(super) fn surely_takes(&mut self, g: &Global, top: usize, none: &HashSet<(usize, u32)>) -> Out<bool> {
        let t = self.tree(g.tree);
        let names = vec![Names { all: Vec::new(), around: None }];
        let mut walk = Walk { todo: Vec::new(), names, args: Vec::new(), bound: HashMap::new() };
        let first = Sure { at: (g.ctx, g.tree, t[g.def].body), names: 0, used: Use::Whole, args: None };
        walk.def(t, (g.ctx, g.tree, g.def), 0, first);
        let mut seen = HashSet::new();
        while let Some(it) = walk.todo.pop() {
            if seen.insert(it) && self.adds(it, top, none, &mut walk)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Adds what is evaluated with `it`. Whether that is a constant of `none`.
    fn adds(&mut self, it: Sure, top: usize, none: &HashSet<(usize, u32)>, walk: &mut Walk<'t>) -> Out<bool> {
        let (ctx, tree, e) = it.at;
        let t = self.tree(tree);
        // What is in the value is written out if that is, and isn't asked for more.
        let inside = if it.used == Use::Whole { Use::Whole } else { Use::Value };
        match t[e] {
            Expr::Name(_) => return Ok(self.takes(t.word(e), it, top, none, walk)),
            Expr::Op(op) if of_language(op).is_none() => return Ok(self.takes(op.text(), it, top, none, walk)),
            Expr::Op(op) => {
                let args = it.args.map_or_default(|n| walk.args[n].clone());
                let all = args.into_iter().take(of_language(op).unwrap_or(0));
                walk.todo.extend(all.map(|(at, names)| Sure { at, names, used: Use::Value, args: None }));
            }
            Expr::Member(..) => {
                if let Read::Def(d, ..) = self.what_is_read(it.at, top, &mut Vec::new())? {
                    walk.def(self.tree(d.tree), (d.ctx, d.tree, d.def), 0, it);
                }
            }
            Expr::Call(head, args) => {
                walk.args.push(t.list(args).map(|a| ((ctx, tree, a), it.names)).collect());
                walk.todo.push(Sure { at: (ctx, tree, head), args: Some(walk.args.len() - 1), ..it });
            }
            Expr::Lambda(names, body) => {
                walk.call(t.list(names).map(|n| t.word(n)).collect(), (ctx, tree, body), it.names, it);
            }
            Expr::Let(parts, body) => {
                let all = t.let_defs(parts).map(|d| (t.name(t[d].name), Named::Def(ctx, tree, d))).collect();
                if let Some(names) = walk.add_names(all, it.names) {
                    walk.todo.push(Sure { at: (ctx, tree, body), names, ..it });
                }
            }
            Expr::Label(_, a) => walk.part(a, it, it.used),
            Expr::Tuple(all) | Expr::SetEnum(all) => t.list(all).for_each(|a| walk.part(a, it, inside)),
            Expr::Record(fields) => t.pairs(fields).for_each(|(_, a)| walk.part(a, it, inside)),
            Expr::RecordSet(fields) => t.pairs(fields).for_each(|(_, a)| walk.value(a, it)),
            Expr::Times(all) => t.list(all).for_each(|a| walk.value(a, it)),
            // The first says whether the others are needed.
            Expr::And(all) | Expr::Or(all) | Expr::If(all) | Expr::Case(all, _) => {
                t.list(all).take(1).for_each(|a| walk.value(a, it));
            }
            Expr::Apply(f, args) => {
                walk.part(f, it, Use::Applied);
                t.list(args).for_each(|a| walk.value(a, it));
            }
            Expr::Field(a, _) => walk.value(a, it),
            Expr::FunctionSet(a, b) => [a, b].into_iter().for_each(|a| walk.value(a, it)),
            Expr::Function(bounds, body) => walk.function(t, bounds, Sure { at: (ctx, tree, body), ..it }),
            Expr::Forall(bounds, body) | Expr::Exists(bounds, body) | Expr::SetMap(body, bounds) => {
                let all: Vec<_> = t.list(bounds).collect();
                walk.each(t, all.into_iter(), body, it);
            }
            Expr::Choose(bound, body) | Expr::SetFilter(bound, body) => walk.each(t, std::iter::once(bound), body, it),
            Expr::Except(of, updates) => {
                walk.value(of, it);
                for u in t.list(updates) {
                    let steps = t.list(t[u].path);
                    steps.filter(|&s| !matches!(t[s], Expr::Name(_))).for_each(|s| walk.value(s, it));
                    if t.only(t[u].path).is_some_and(|s| has_at(t, of, s)) {
                        walk.value(t[u].value, it);
                    }
                }
            }
            Expr::Infix(..) | Expr::Prefix(..) | Expr::Postfix(..) => {
                let (mut operands, op) = (Vec::new(), symbol(&t[e]));
                t.parts(e, &mut |a| operands.push(a));
                if let Expr::Infix(op, ..) | Expr::Prefix(op, _) = t[e]
                    && let Some(n) = of_language(op)
                {
                    operands.into_iter().take(n).for_each(|a| walk.value(a, it));
                } else if let Some(op) = op {
                    walk.args.push(operands.into_iter().map(|a| ((ctx, tree, a), it.names)).collect());
                    return Ok(self.takes(op, Sure { args: Some(walk.args.len() - 1), ..it }, top, none, walk));
                }
            }
            Expr::Num(_)
            | Expr::Decimal(..)
            | Expr::Str(_)
            | Expr::Bool(_)
            | Expr::At
            | Expr::Step(_)
            | Expr::Prime(_)
            | Expr::Instance(_)
            | Expr::Temporal(..)
            | Expr::BoxAction(..)
            | Expr::AngleAction(..)
            | Expr::Fair(..) => {}
        }
        Ok(false)
    }

    /// Adds what is evaluated with `name`, which is `it` or what that calls. Whether it is a constant of `none`.
    fn takes(&mut self, name: &'t str, it: Sure, top: usize, none: &HashSet<(usize, u32)>, walk: &mut Walk<'t>) -> bool {
        match walk.named(name, it.names) {
            Some((Named::Given(at, names), _)) => {
                walk.todo.push(Sure { at, names, ..it });
                return false;
            }
            Some((Named::Def(ctx, tree, d), names)) => {
                walk.def(self.tree(tree), (ctx, tree, d), names, it);
                return false;
            }
            Some((Named::Bound, _)) => return false,
            None => {}
        }
        let (ctx, ..) = it.at;
        // What is there is what a `WITH` puts for the name.
        let mut put = Vec::new();
        match self.what_is_named(ctx, name, top, &mut put) {
            Read::Declared { site, put_there: false, stopped: false } => return none.contains(&site),
            Read::Def(d, ..) => walk.def(self.tree(d.tree), (d.ctx, d.tree, d.def), 0, it),
            _ if put.is_empty() => {
                let takes = match self.builtin_named(ctx, name) {
                    // The test that it is given is for what is in the sequence.
                    Some(Builtin::SelectSeq | Builtin::SortSeq) => 1,
                    Some(b) => b.takes(),
                    None => 0,
                };
                let args = it.args.map_or_default(|n| walk.args[n].clone());
                let all = args.into_iter().take(takes);
                walk.todo.extend(all.map(|(at, names)| Sure { at, names, used: Use::Value, args: None }));
            }
            _ => {}
        }
        walk.todo.extend(put.into_iter().map(|at| Sure { at, names: 0, ..it }));
        false
    }
}
