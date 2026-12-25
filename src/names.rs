//! Whether each name means one thing: SANY's rule that nothing is given a name that is already in use where it
//! stands. Two definitions of one name are an error, not a choice between them.

use crate::ast::{BoundId, Def, DefId, Expr, ExprId, Id, InstanceId, LetPart, List, ModuleId, Name, Stmt, Tree, Unit};
use crate::modules::{Source, standard};
use std::collections::{HashMap, HashSet};

/// What a name stands for, as far as it matters to a second one.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Constant,
    Variable,
    Theorem,
    /// Declared `RECURSIVE`, and not defined yet.
    Recursive,
    /// A definition, a parameter, what a quantifier binds, or a name from a module that is instantiated.
    Other,
}

/// The first name that isn't right: its module's number, the byte it is at, and what to say.
pub(crate) struct Wrong {
    pub(crate) source: usize,
    pub(crate) at: u32,
    pub(crate) msg: String,
}

type Names<'t> = HashMap<&'t str, Kind>;

/// What is left to do, the last first: expressions can nest too deep to go through by recursion.
enum Do<'t> {
    Look(ExprId),
    Name(&'t str, u32, Kind),
    /// The name goes out of use.
    Drop(&'t str),
    /// A `RECURSIVE` name must be defined by now.
    Defined(&'t str, u32),
}

/// Operators that are part of the language, which no module can define.
const LANGUAGE: &[&str] =
    &["=", "/=", "\\in", "\\notin", "\\cup", "\\cap", "\\subseteq", "\\", "=>", "<=>", "/\\", "\\/", "~", "~>", "-+>"];

/// Checks the names of every module.
pub(crate) fn check(sources: &[Source], by_name: &HashMap<String, usize>) -> Result<(), Wrong> {
    let mut c = Checker { sources, by_name, given: HashMap::new(), busy: HashSet::new() };
    (0..sources.len()).try_for_each(|i| c.module(i, sources[i].tree.main_module(), &Names::new()))
}

struct Checker<'t> {
    sources: &'t [Source],
    by_name: &'t HashMap<String, usize>,
    /// What each module gives those that extend it.
    given: HashMap<(usize, u32), Vec<(&'t str, Kind)>>,
    busy: HashSet<(usize, u32)>,
}

impl<'t> Checker<'t> {
    fn module(&mut self, source: usize, module: ModuleId, around: &Names<'t>) -> Result<(), Wrong> {
        let sources: &'t [Source] = self.sources;
        let t = &sources[source].tree;
        let m = &t[module];
        let mut w = Walk { t, source, names: around.clone(), todo: Vec::new() };
        for &e in &m.extends {
            w.import(self.names_of(t.text(e), source));
        }
        let mut recursive = Vec::new();
        for unit in &m.units {
            match unit {
                Unit::Constants(all) => all.iter().try_for_each(|d| w.name(t.name(d.name), place(d.name, 0), Kind::Constant))?,
                Unit::Variables(all) => all.iter().try_for_each(|&v| w.name(t.text(v), v.from, Kind::Variable))?,
                Unit::Recursive(all) => {
                    for d in all {
                        w.name(t.name(d.name), place(d.name, 0), Kind::Recursive)?;
                        recursive.push(d);
                    }
                }
                Unit::Assume(name, e) => {
                    w.run(vec![Do::Look(*e)])?;
                    if let Some(n) = name {
                        w.name(t.text(*n), n.from, Kind::Other)?;
                    }
                }
                Unit::Theorem(theorem) => {
                    if let Stmt::Expr(e) = theorem.stmt {
                        w.run(vec![Do::Look(e)])?;
                    }
                    if let Some(n) = theorem.name {
                        w.name(t.text(n), n.from, Kind::Theorem)?;
                    }
                }
                Unit::Def(d) => {
                    let mut steps = Vec::new();
                    w.def(*d, &mut steps)?;
                    w.run(steps)?;
                }
                Unit::Instance { instance, .. } => {
                    let mut steps = Vec::new();
                    w.with(*instance, &mut steps);
                    w.run(steps)?;
                    let mut names = self.names_of(t.text(t[*instance].module), source);
                    names.retain(|n| !matches!(n.1, Kind::Constant | Kind::Variable));
                    w.import(names);
                }
                Unit::Module(inner) => self.module(source, *inner, &w.names)?,
                Unit::Use(_) => {}
            }
        }
        recursive.into_iter().try_for_each(|d| w.defined(t.name(d.name), place(d.name, 0)))
    }

    /// The names that the module `name` has for one in `source` that extends it.
    fn names_of(&mut self, name: &str, source: usize) -> Vec<(&'t str, Kind)> {
        if let Some(lists) = standard(name) {
            return lists.iter().copied().flatten().map(|&(n, _)| (n, Kind::Other)).collect();
        }
        let sources: &'t [Source] = self.sources;
        let own = &sources[source].tree;
        let nested = own.module_ids().find(|&m| m != own.main_module() && own.text(own[m].name) == name);
        let file = || self.by_name.get(name).map(|&i| (i, sources[i].tree.main_module()));
        let Some((source, module)) = nested.map(|m| (source, m)).or_else(file) else { return Vec::new() };
        let key = (source, module.number().get());
        if let Some(known) = self.given.get(&key) {
            return known.clone();
        }
        if !self.busy.insert(key) {
            return Vec::new();
        }
        let t = &sources[source].tree;
        let mut all = Vec::new();
        for &e in &t[module].extends {
            all.extend(self.names_of(t.text(e), source));
        }
        for unit in &t[module].units {
            match unit {
                Unit::Constants(decls) => all.extend(decls.iter().map(|d| (t.name(d.name), Kind::Constant))),
                Unit::Variables(names) => all.extend(names.iter().map(|&v| (t.text(v), Kind::Variable))),
                Unit::Assume(Some(n), _) => all.push((t.text(*n), Kind::Other)),
                Unit::Theorem(theorem) => all.extend(theorem.name.map(|n| (t.text(n), Kind::Theorem))),
                Unit::Def(d) if !t[*d].local => all.push((t.name(t[*d].name), Kind::Other)),
                Unit::Instance { local: false, instance } => {
                    let names = self.names_of(t.text(t[*instance].module), source);
                    all.extend(names.into_iter().filter(|n| !matches!(n.1, Kind::Constant | Kind::Variable)));
                }
                _ => {}
            }
        }
        self.busy.remove(&key);
        self.given.insert(key, all.clone());
        all
    }
}

struct Walk<'t> {
    t: &'t Tree,
    source: usize,
    names: Names<'t>,
    todo: Vec<Do<'t>>,
}

impl<'t> Walk<'t> {
    /// Names from another module. One that is there already is only a warning in SANY, and the first one counts.
    fn import(&mut self, names: Vec<(&'t str, Kind)>) {
        for (name, kind) in names {
            self.names.entry(name).or_insert(kind);
        }
    }

    fn wrong(&self, at: u32, msg: String) -> Wrong {
        Wrong { source: self.source, at, msg }
    }

    fn name(&mut self, name: &'t str, at: u32, kind: Kind) -> Result<(), Wrong> {
        if LANGUAGE.contains(&name) {
            return Err(self.wrong(at, format!("`{name}` is part of TLA+ and can't be given another meaning")));
        }
        match self.names.insert(name, kind) {
            None => Ok(()),
            Some(Kind::Recursive) if kind == Kind::Other => Ok(()),
            // Said twice, these are still one.
            Some(old) if old == kind && matches!(kind, Kind::Constant | Kind::Variable | Kind::Theorem) => Ok(()),
            Some(_) => Err(self.wrong(at, format!("`{name}` is already defined or declared"))),
        }
    }

    fn defined(&self, name: &str, at: u32) -> Result<(), Wrong> {
        if self.names.get(name) == Some(&Kind::Recursive) {
            return Err(self.wrong(at, format!("`{name}` is declared RECURSIVE and not defined")));
        }
        Ok(())
    }

    /// Does these in order, and what comes of each before the next.
    fn run(&mut self, steps: Vec<Do<'t>>) -> Result<(), Wrong> {
        self.todo.extend(steps.into_iter().rev());
        while let Some(next) = self.todo.pop() {
            match next {
                Do::Name(name, at, kind) => self.name(name, at, kind)?,
                Do::Drop(name) => _ = self.names.remove(name),
                Do::Defined(name, at) => self.defined(name, at)?,
                Do::Look(e) => {
                    let mut steps = Vec::new();
                    self.look(e, &mut steps)?;
                    self.todo.extend(steps.into_iter().rev());
                }
            }
        }
        Ok(())
    }

    fn look(&self, e: ExprId, steps: &mut Vec<Do<'t>>) -> Result<(), Wrong> {
        let t = self.t;
        match t[e] {
            Expr::Forall(b, body) | Expr::Exists(b, body) | Expr::Function(b, body) | Expr::SetMap(body, b) => {
                self.bound(t.list(b), Vec::new(), body, steps);
            }
            Expr::Choose(b, body) | Expr::SetFilter(b, body) => self.bound([b].into_iter(), Vec::new(), body, steps),
            Expr::Lambda(names, body) => within(&t.list(names).map(|n| (t.word(n), t.at(n))).collect::<Vec<_>>(), body, steps),
            Expr::Let(parts, body) => {
                let mut names = Vec::new();
                let mut recursive = Vec::new();
                for p in t.list(parts) {
                    match &t[p] {
                        LetPart::Recursive(all) => {
                            for d in all {
                                let (name, at) = (t.name(d.name), place(d.name, t.at(e)));
                                steps.push(Do::Name(name, at, Kind::Recursive));
                                recursive.push(Do::Defined(name, at));
                                names.push(name);
                            }
                        }
                        LetPart::Def(d) => {
                            self.def(*d, steps)?;
                            names.push(t.name(t[*d].name));
                        }
                    }
                }
                steps.append(&mut recursive);
                steps.push(Do::Look(body));
                steps.extend(names.into_iter().map(Do::Drop));
            }
            Expr::Instance(i) => self.with(i, steps),
            _ => t.parts(e, &mut |p| steps.push(Do::Look(p))),
        }
        Ok(())
    }

    fn with(&self, i: InstanceId, steps: &mut Vec<Do<'t>>) {
        steps.extend(self.t[i].with.iter().map(|&(_, e)| Do::Look(e)));
    }

    /// The sets of `bounds`, which don't see what these bind, then `body` with that and `names`.
    fn bound(&self, bounds: impl Iterator<Item = BoundId>, mut names: Vec<(&'t str, u32)>, body: ExprId, steps: &mut Vec<Do<'t>>) {
        let t = self.t;
        for b in bounds {
            steps.extend(t[b].set.map(Do::Look));
            names.extend(bound_by(t, b));
        }
        within(&names, body, steps);
    }

    /// What a definition says, and then its name: from there on it is in use.
    fn def(&self, d: DefId, steps: &mut Vec<Do<'t>>) -> Result<(), Wrong> {
        let t = self.t;
        let def: &'t Def = &t[d];
        let name = t.name(def.name);
        let bounds: List<BoundId> = def.fn_bounds;
        let params: Vec<_> = def.params.iter().map(|p| (t.name(p.name), place(p.name, def.at))).collect();
        let own = t.list(bounds).flat_map(|b| bound_by(t, b));
        if let Some((_, at)) = params.iter().copied().chain(own).find(|p| p.0 == name) {
            return Err(self.wrong(at, format!("`{name}` is what is being defined here")));
        }
        self.bound(t.list(bounds), params, def.body, steps);
        steps.push(Do::Name(name, place(def.name, def.at), Kind::Other));
        Ok(())
    }
}

/// The names a bound has, each of a tuple's too.
fn bound_by(t: &Tree, b: BoundId) -> Vec<(&str, u32)> {
    let mut names = Vec::new();
    for v in t.list(t[b].vars) {
        match t[v] {
            Expr::Tuple(all) => names.extend(t.list(all).map(|v| (t.word(v), t.at(v)))),
            _ => names.push((t.word(v), t.at(v))),
        }
    }
    names
}

/// `body` with these names in use.
fn within<'t>(names: &[(&'t str, u32)], body: ExprId, steps: &mut Vec<Do<'t>>) {
    steps.extend(names.iter().map(|&(name, at)| Do::Name(name, at, Kind::Other)));
    steps.push(Do::Look(body));
    steps.extend(names.iter().map(|&(name, _)| Do::Drop(name)));
}

/// Where a name is; an operator's symbol is at `or`.
fn place(name: Name, or: u32) -> u32 {
    if let Name::Word(span) = name { span.from } else { or }
}
