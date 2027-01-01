//! Whether each name means one thing: SANY's rule that nothing is given a name that is already in use where it
//! stands. Two definitions of one name are an error, not a choice between them.
//!
//! And SANY's rules for labels, which name parts of a definition: one is in a definition or in a named assumption or
//! theorem, its arguments are the names that are bound between it and the definition or label around it, no two
//! beside each other have one name, and there is none in the new value of an `EXCEPT`.
//!
//! Proofs are looked at too: a numbered step has a name, and what a step defines, declares or picks is in use until its
//! proof ends.

use crate::ast::{
    AssumeId, Assumption, BoundId, Decl, Def, DefId, Expr, ExprId, Fact, Id, InstanceId, LetPart, List, ModuleId, Name, Proof, Step,
    StepBody, Stmt, Tree, Unit, Use,
};
use crate::lexer::{Span, Tok};
use crate::modules::{Source, find};
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

/// What a name stands for, as far as it matters to a second one.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// With how many arguments it takes.
    Constant(u32),
    Variable,
    /// What an `ASSUME NEW` declares, here or in one that is in it: `CONSTANT`, `STATE` and so on, with how many arguments
    /// it takes.
    New(&'static str, u32),
    /// The name of an assumption or a theorem, or of a step that says something.
    Fact,
    /// The name of a step that only defines, uses or hides.
    Step,
    /// What `I == INSTANCE M` defines. Those that extend the module have it, and those that instantiate it don't.
    Instance,
    /// The same of a module around the nested one that is looked at, which may have an instance of this name too.
    Around,
    /// Declared `RECURSIVE` with this many arguments, and not defined yet.
    Recursive(u32),
    /// Defined with this many, where a `RECURSIVE` declaration of it would be.
    Def(u32),
    /// A parameter, what a quantifier binds, a name from a module that is instantiated, or a definition elsewhere.
    Other,
}

/// The first name that isn't right: its module's number, the byte it is at, and what to say.
pub(crate) struct Wrong {
    pub(crate) source: usize,
    pub(crate) at: u32,
    pub(crate) msg: String,
}

type Names<'t> = HashMap<Cow<'t, str>, Kind>;

/// In use inside an `ASSUME` without a `[]`, and what is under it. No name is written so.
const ASSUMED: &str = "$ASSUME";

/// What is left to do, the last first: expressions can nest too deep to go through by recursion.
enum Do<'t> {
    Look(ExprId),
    Name(&'t str, u32, Kind),
    /// The name goes out of use.
    Drop(&'t str),
    /// Starts what `Back` takes back: all names that came into use since.
    Mark,
    Back,
    /// The start of an `ASSUME` with these words, near this place.
    Assume(u32, (Tok, Tok)),
    /// A `RECURSIVE` name must be defined by now.
    Defined(&'t str, u32),
    /// What a label's name is new in starts: a definition.
    Open,
    Close,
    /// The start of a label before a nested `ASSUME`.
    Label(Span),
    /// The end of a label, by its name, which is then one of what is around it.
    Labeled(&'t str, u32),
    /// A name that a label inside must have as an argument.
    Bind(&'t str),
    Unbind,
    /// Starts (true) or ends a part where no label may stand, and why.
    Bar(bool, &'static str),
}

/// What labels are in: a definition or a label.
#[derive(Default)]
struct Scope<'t> {
    labels: HashSet<&'t str>,
    /// What is bound since it started.
    bound: Vec<&'t str>,
}

/// Operators that are part of the language, which no module can define.
const LANGUAGE: &[Tok] = &[
    Tok::Always,
    Tok::And,
    Tok::Cap,
    Tok::Cdot,
    Tok::Cup,
    Tok::Domain,
    Tok::Enabled,
    Tok::Eq,
    Tok::Eventually,
    Tok::Iff,
    Tok::Implies,
    Tok::In,
    Tok::LeadsTo,
    Tok::Ne,
    Tok::Not,
    Tok::NotIn,
    Tok::Or,
    Tok::PlusArrow,
    Tok::Prime,
    Tok::Setminus,
    Tok::Subset,
    Tok::SubsetEq,
    Tok::Times,
    Tok::Unchanged,
    Tok::Union,
];

/// Checks the names of every module.
pub(crate) fn check(sources: &[Source], by_name: &HashMap<String, usize>) -> Result<(), Wrong> {
    let mut c = Checker { sources, by_name, given: HashMap::new(), busy: HashSet::new() };
    (0..sources.len()).try_for_each(|i| {
        let main = sources[i].tree.main_module();
        c.busy.insert((i, main.number().get()));
        c.module(i, main, &Names::new())?;
        c.busy.remove(&(i, main.number().get()));
        Ok(())
    })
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
        let mut w = Walk {
            t,
            source,
            names: around.iter().map(|(n, &kind)| (n.clone(), if kind == Kind::Instance { Kind::Around } else { kind })).collect(),
            todo: Vec::new(),
            scopes: Vec::new(),
            barred: Vec::new(),
            marks: Vec::new(),
            log: Vec::new(),
        };
        for &e in &m.extends {
            w.import(self.names_of(t.text(e), source, e.from)?);
        }
        let mut recursive: Vec<&Decl> = Vec::new();
        for unit in &m.units {
            // Only definitions and instances go between a `RECURSIVE` and what it declares.
            if !matches!(unit, Unit::Recursive(_) | Unit::Def(_) | Unit::Instance { .. }) {
                recursive.iter().try_for_each(|d| w.defined(t.name(d.name), place(d.name, 0)))?;
            }
            match unit {
                Unit::Constants(all) => all.iter().try_for_each(|d| w.name(t.name(d.name), place(d.name, 0), Kind::Constant(d.arity)))?,
                Unit::Variables(all) => all.iter().try_for_each(|&v| w.name(t.text(v), v.from, Kind::Variable))?,
                Unit::Recursive(all) => {
                    for d in all {
                        w.name(t.name(d.name), place(d.name, 0), Kind::Recursive(d.arity))?;
                        recursive.push(d);
                    }
                }
                Unit::Assume(name, e) => {
                    let mut steps = vec![Do::Look(*e)];
                    scoped(name.is_some(), &mut steps);
                    w.run(steps)?;
                    if let Some(n) = name {
                        w.name(t.text(*n), n.from, Kind::Fact)?;
                    }
                }
                Unit::Theorem(theorem) => {
                    let declared = w.statement(theorem.stmt, theorem.name.is_some())?;
                    if let Some(n) = theorem.name {
                        w.name(t.text(n), n.from, Kind::Fact)?;
                    }
                    self.proof_under(&mut w, declared, theorem.proof.as_ref(), -1)?;
                }
                Unit::Def(d) => {
                    let mut steps = Vec::new();
                    w.def(*d, true, &mut steps)?;
                    w.run(steps)?;
                }
                Unit::Instance { instance, .. } => {
                    let mut steps = Vec::new();
                    w.with(*instance, &mut steps);
                    w.run(steps)?;
                    let module = t[*instance].module;
                    let mut names = self.names_of(t.text(module), source, module.from)?;
                    names.retain(|n| !matches!(n.1, Kind::Constant(_) | Kind::Variable | Kind::Instance));
                    w.import(names);
                }
                Unit::Module(inner) => self.module(source, *inner, &w.names)?,
                Unit::Use(facts) => w.used(facts, false)?,
            }
        }
        recursive.into_iter().try_for_each(|d| w.defined(t.name(d.name), place(d.name, 0)))
    }

    /// A proof, if there is one, where `declared` is in use too.
    fn proof_under(
        &mut self,
        w: &mut Walk<'t>,
        declared: Vec<(Cow<'t, str>, Kind)>,
        proof: Option<&'t Proof>,
        outer: i64,
    ) -> Result<(), Wrong> {
        let Some(proof) = proof else { return Ok(()) };
        w.marks.push(w.log.len());
        w.put_all(declared);
        match proof {
            Proof::Obvious | Proof::Omitted => {}
            Proof::By(facts) => w.used(facts, false)?,
            Proof::Steps(steps) => {
                let level = w.t.proof_level(steps, outer);
                steps.iter().try_for_each(|s| self.step(w, s, level))?;
            }
        }
        w.back();
        Ok(())
    }

    fn step(&mut self, w: &mut Walk<'t>, step: &'t Step, level: i64) -> Result<(), Wrong> {
        let t = w.t;
        let name = t.step_name(step.name, level);
        let named = name.is_some();
        if named && matches!(t.text(step.name).as_bytes()[1], b'*' | b'+') {
            return Err(w.wrong(step.name.from, format!("`{}` has a name, so its level must be a number", t.text(step.name))));
        }
        let mut steps = Vec::new();
        // What is in use in the step's own proof, and what is from there on.
        let (mut inside, mut after) = (Vec::new(), Vec::new());
        let mut kind = Kind::Fact;
        match &step.body {
            StepBody::Define(defs) => {
                kind = Kind::Step;
                for &d in defs {
                    w.def(d, false, &mut steps)?;
                    w.run(std::mem::take(&mut steps))?;
                }
            }
            StepBody::Use(facts) => {
                kind = Kind::Step;
                w.used(facts, named)?;
            }
            StepBody::Instance(i) => {
                kind = Kind::Step;
                w.with(*i, &mut steps);
                let module = t[*i].module;
                let mut brought = self.names_of(t.text(module), w.source, module.from)?;
                brought.retain(|n| !matches!(n.1, Kind::Constant(_) | Kind::Variable | Kind::Instance));
                scoped(named, &mut steps);
                w.run(std::mem::take(&mut steps))?;
                w.import(brought);
            }
            StepBody::Have(e) | StepBody::Case(e) => steps.push(Do::Look(*e)),
            StepBody::Witness(all) => steps.extend(t.list(*all).map(Do::Look)),
            StepBody::Take(bounds) => {
                steps.extend(t.list(*bounds).filter_map(|b| t[b].set).map(Do::Look));
                steps.extend(t.list(*bounds).flat_map(|b| bound_by(t, b)).map(|(name, at)| Do::Name(name, at, Kind::Other)));
            }
            StepBody::Pick(bounds, e) => {
                w.bound(t.list(*bounds), &[], *e, &mut steps);
                after = t.list(*bounds).flat_map(|b| bound_by(t, b)).map(|(name, _)| (Cow::Borrowed(name), Kind::Other)).collect();
            }
            StepBody::Assert { suffices, stmt } => {
                let declared = w.statement(*stmt, named)?;
                *(if *suffices { &mut after } else { &mut inside }) = declared;
            }
            StepBody::Qed => {}
        }
        scoped(named, &mut steps);
        w.run(steps)?;
        if let Some(name) = name {
            w.name(name, step.name.from, kind)?;
        }
        self.proof_under(w, inside, step.proof.as_ref(), level)?;
        w.put_all(after);
        Ok(())
    }

    /// The names that the module `name` has for one in `source` that uses it at `at`. SANY loads no module that
    /// needs itself, and one that did would have its own definitions twice.
    fn names_of(&mut self, name: &str, source: usize, at: u32) -> Result<Vec<(&'t str, Kind)>, Wrong> {
        if let Some(lists) = self.sources[source].standard(name, at) {
            // tlala has no `Any`, which is for proofs.
            let any = (name == "TLC").then_some("Any");
            return Ok(lists.iter().copied().flatten().map(|&(n, _)| n).chain(any).map(|n| (n, Kind::Other)).collect());
        }
        let sources: &'t [Source] = self.sources;
        let user = source;
        let Some((source, module)) = find(sources, self.by_name, source, name, at) else { return Ok(Vec::new()) };
        let key = (source, module.number().get());
        if let Some(known) = self.given.get(&key) {
            return Ok(known.clone());
        }
        if !self.busy.insert(key) {
            let msg = format!("`{name}` and this module extend or instantiate each other in a circle");
            return Err(Wrong { source: user, at, msg });
        }
        let t = &sources[source].tree;
        let mut all = Vec::new();
        for &e in &t[module].extends {
            all.extend(self.names_of(t.text(e), source, e.from)?);
        }
        for unit in &t[module].units {
            match unit {
                Unit::Constants(decls) => all.extend(decls.iter().map(|d| (t.name(d.name), Kind::Constant(d.arity)))),
                Unit::Variables(names) => all.extend(names.iter().map(|&v| (t.text(v), Kind::Variable))),
                Unit::Assume(Some(n), _) => all.push((t.text(*n), Kind::Fact)),
                Unit::Theorem(theorem) => all.extend(theorem.name.map(|n| (t.text(n), Kind::Fact))),
                Unit::Def(d) if !t[*d].local => {
                    let instance = matches!(t[t[*d].body], Expr::Instance(_));
                    all.push((t.name(t[*d].name), if instance { Kind::Instance } else { Kind::Other }));
                }
                Unit::Instance { local: false, instance } => {
                    let module = t[*instance].module;
                    let names = self.names_of(t.text(module), source, module.from)?;
                    all.extend(names.into_iter().filter(|n| !matches!(n.1, Kind::Constant(_) | Kind::Variable | Kind::Instance)));
                }
                _ => {}
            }
        }
        self.busy.remove(&key);
        self.given.insert(key, all.clone());
        Ok(all)
    }
}

struct Walk<'t> {
    t: &'t Tree,
    source: usize,
    names: Names<'t>,
    todo: Vec<Do<'t>>,
    /// The definitions and labels that are open, the innermost last.
    scopes: Vec<Scope<'t>>,
    /// Why no label may stand here.
    barred: Vec<&'static str>,
    /// What each name was before it came into use since the first mark, and how many there were at each.
    log: Vec<(Cow<'t, str>, Option<Kind>)>,
    marks: Vec<usize>,
}

impl<'t> Walk<'t> {
    /// Names from another module. One that is there already is only a warning in SANY, and the first one counts. An
    /// instance that a nested module extends is its own, whatever is around it.
    fn import(&mut self, names: Vec<(&'t str, Kind)>) {
        for (name, kind) in names {
            let old = self.names.get(name);
            if old.is_none() || (old == Some(&Kind::Around) && kind == Kind::Instance) {
                self.put(Cow::Borrowed(name), kind);
            }
        }
    }

    /// Puts a name in use, and gives what it was.
    fn put(&mut self, name: Cow<'t, str>, kind: Kind) -> Option<Kind> {
        let before = self.names.insert(name.clone(), kind);
        if !self.marks.is_empty() {
            self.log.push((name, before));
        }
        before
    }

    fn put_all(&mut self, names: Vec<(Cow<'t, str>, Kind)>) {
        for (name, kind) in names {
            self.put(name, kind);
        }
    }

    /// Makes the names what they were at the last mark.
    fn back(&mut self) {
        let from = self.marks.pop().unwrap_or(0);
        while self.log.len() > from {
            match self.log.pop() {
                Some((name, Some(kind))) => _ = self.names.insert(name, kind),
                Some((name, None)) => _ = self.names.remove(&name),
                None => {}
            }
        }
    }

    /// What a theorem or a step says. Gives the names that it declares, which are out of use again.
    fn statement(&mut self, stmt: Stmt, named: bool) -> Result<Vec<(Cow<'t, str>, Kind)>, Wrong> {
        let mut steps = Vec::new();
        match stmt {
            Stmt::Expr(e) => steps.push(Do::Look(e)),
            Stmt::AssumeProve(a) => self.assume(a, false, &mut steps),
        }
        scoped(named, &mut steps);
        let from = self.log.len();
        self.marks.push(from);
        self.run(steps)?;
        let declared = self.log[from..].iter().filter_map(|(name, _)| self.names.get(name).map(|&kind| (name.clone(), kind))).collect();
        self.back();
        Ok(declared)
    }

    /// What follows `BY`, `USE` or `HIDE`.
    fn used(&mut self, facts: &Use, named: bool) -> Result<(), Wrong> {
        let mut steps =
            facts.facts.iter().filter_map(|f| if let Fact::Expr(e) | Fact::Grouped(e) = f { Some(Do::Look(*e)) } else { None }).collect();
        scoped(named, &mut steps);
        self.run(steps)
    }

    fn wrong(&self, at: u32, msg: String) -> Wrong {
        Wrong { source: self.source, at, msg }
    }

    fn name(&mut self, name: impl Into<Cow<'t, str>>, at: u32, kind: Kind) -> Result<(), Wrong> {
        let name = name.into();
        if LANGUAGE.iter().any(|op| op.text() == name) {
            return Err(self.wrong(at, format!("`{name}` is part of TLA+ and can't be given another meaning")));
        }
        match self.put(name.clone(), kind) {
            None => Ok(()),
            Some(Kind::Recursive(n)) if kind == Kind::Def(n) => Ok(()),
            // Only a warning in SANY: of two operators with one name in them, the one around counts.
            Some(Kind::Around) if kind == Kind::Instance => Ok(()),
            Some(Kind::Recursive(n)) => {
                let what = match kind {
                    Kind::Def(u32::MAX) => "and its last parameter is an operator, which SANY refuses",
                    Kind::Def(_) => "with another number of arguments",
                    _ => "and is something else here",
                };
                Err(self.wrong(at, format!("`{name}` is declared RECURSIVE with {n} arguments, {what}")))
            }
            // Said twice, these are still one.
            Some(old) if old == kind => match kind {
                Kind::Constant(_) | Kind::Variable | Kind::New(..) | Kind::Fact | Kind::Step => Ok(()),
                _ => Err(self.wrong(at, format!("`{name}` is already defined or declared"))),
            },
            Some(_) => Err(self.wrong(at, format!("`{name}` is already defined or declared"))),
        }
    }

    fn defined(&self, name: &str, at: u32) -> Result<(), Wrong> {
        if let Some(Kind::Recursive(_)) = self.names.get(name) {
            return Err(self.wrong(at, format!("`{name}` is declared RECURSIVE and not defined before this")));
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
                Do::Mark => self.marks.push(self.log.len()),
                Do::Back => self.back(),
                Do::Assume(at, words) => self.assumed(at, words)?,
                Do::Defined(name, at) => self.defined(name, at)?,
                Do::Open => self.scopes.push(Scope::default()),
                Do::Close => _ = self.scopes.pop(),
                Do::Label(l) => {
                    self.labels(self.t.text(l), l.from, &[])?;
                    self.scopes.push(Scope::default());
                }
                Do::Labeled(name, at) => {
                    self.scopes.pop();
                    if self.scopes.last_mut().is_some_and(|s| !s.labels.insert(name)) {
                        return Err(self.wrong(at, format!("the label `{name}` is given twice")));
                    }
                }
                Do::Bind(name) => self.scopes.last_mut().into_iter().for_each(|s| s.bound.push(name)),
                Do::Unbind => self.scopes.last_mut().into_iter().for_each(|s| _ = s.bound.pop()),
                Do::Bar(true, why) => self.barred.push(why),
                Do::Bar(false, _) => _ = self.barred.pop(),
                Do::Look(e) => {
                    let mut steps = Vec::new();
                    self.look(e, &mut steps)?;
                    self.todo.extend(steps.into_iter().rev());
                }
            }
        }
        Ok(())
    }

    /// The start of an `ASSUME`: whether its `PROVE` has a `[]` as it does, and one with a `[]` is under none without.
    fn assumed(&mut self, at: u32, words: (Tok, Tok)) -> Result<(), Wrong> {
        let boxed = words.0 == Tok::BoxAssume;
        if boxed != (words.1 == Tok::BoxProve) {
            return Err(self.wrong(at, "an `ASSUME` and its `PROVE` both have a `[]` before them, or neither".to_owned()));
        }
        match (boxed, self.names.contains_key(ASSUMED)) {
            (true, true) => Err(self.wrong(at, "a `[]ASSUME` can't be where what an `ASSUME` without `[]` says is assumed".to_owned())),
            (false, false) => {
                self.put(Cow::Borrowed(ASSUMED), Kind::Other);
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// Whether the label may stand here, with these arguments.
    fn label(&self, label: ExprId) -> Result<&'t str, Wrong> {
        let t = self.t;
        let (head, args) = match t[label] {
            Expr::Call(head, args) => (head, t.list(args).map(|a| t.word(a)).collect()),
            _ => (label, Vec::new()),
        };
        self.labels(t.word(head), t.at(head), &args)
    }

    fn labels(&self, name: &'t str, at: u32, args: &[&str]) -> Result<&'t str, Wrong> {
        let Some(scope) = self.scopes.last() else {
            return Err(self.wrong(at, format!("the label `{name}` isn't in a definition or a named assumption or theorem")));
        };
        if let Some(why) = self.barred.last() {
            return Err(self.wrong(at, format!("the label `{name}` is {why}, where there can be none")));
        }
        // Names bound where one is bound already are refused, so there are no two alike among them.
        let mut given: HashSet<&str> = HashSet::new();
        if let Some(twice) = args.iter().find(|a| !given.insert(a)) {
            return Err(self.wrong(at, format!("the label `{name}` has the argument `{twice}` twice")));
        }
        if let Some(missing) = scope.bound.iter().find(|b| !given.remove(*b)) {
            return Err(self.wrong(at, format!("the label `{name}` must have `{missing}`, which is bound around it, as an argument")));
        }
        if let Some(extra) = args.iter().find(|a| given.contains(*a)) {
            return Err(self.wrong(at, format!("the label `{name}` has the argument `{extra}`, which nothing binds around it")));
        }
        Ok(name)
    }

    fn look(&self, e: ExprId, steps: &mut Vec<Do<'t>>) -> Result<(), Wrong> {
        let t = self.t;
        match t[e] {
            Expr::Forall(b, body)
            | Expr::Exists(b, body)
            | Expr::Temporal(_, b, body)
            | Expr::Function(b, body)
            | Expr::SetMap(body, b) => {
                self.bound(t.list(b), &[], body, steps);
            }
            Expr::Choose(b, body) | Expr::SetFilter(b, body) => self.bound([b].into_iter(), &[], body, steps),
            Expr::Lambda(names, body) => within(&[], &t.list(names).map(|n| (t.word(n), t.at(n))).collect::<Vec<_>>(), body, steps),
            Expr::Label(label, body) => {
                let name = self.label(label)?;
                steps.extend([Do::Open, Do::Look(body), Do::Labeled(name, t.at(e))]);
            }
            Expr::Except(f, updates) => {
                steps.push(Do::Look(f));
                for u in t.list(updates) {
                    steps.extend(t.list(t[u].path).map(Do::Look));
                    steps.extend([Do::Bar(true, "in the new value of an `EXCEPT`"), Do::Look(t[u].value), Do::Bar(false, "")]);
                }
            }
            Expr::Let(parts, body) => {
                let mut names = Vec::new();
                let mut recursive = Vec::new();
                for p in t.list(parts) {
                    match &t[p] {
                        LetPart::Recursive(all) => {
                            for d in all {
                                let (name, at) = (t.name(d.name), place(d.name, t.at(e)));
                                steps.push(Do::Name(name, at, Kind::Recursive(d.arity)));
                                recursive.push(Do::Defined(name, at));
                                names.push(name);
                            }
                        }
                        LetPart::Def(d) => {
                            let name = t.name(t[*d].name);
                            // One of a `LET` around this can't be defined here.
                            self.def(*d, names.contains(&name), steps)?;
                            names.push(name);
                        }
                    }
                }
                steps.append(&mut recursive);
                steps.push(Do::Look(body));
                steps.extend(names.into_iter().map(Do::Drop));
            }
            Expr::Instance(i) => self.with(i, steps),
            // What is called isn't among the parts of a call, and `I(a)!Op(b)` has `a` there.
            Expr::Call(head, _) if matches!(t[head], Expr::Member(..)) => {
                steps.push(Do::Look(head));
                t.parts(e, &mut |p| steps.push(Do::Look(p)));
            }
            // The arguments of the instances in `I(a)!Op` are with their names.
            Expr::Member(head, _) => steps.push(Do::Look(head)),
            _ => t.parts(e, &mut |p| steps.push(Do::Look(p))),
        }
        Ok(())
    }

    fn with(&self, i: InstanceId, steps: &mut Vec<Do<'t>>) {
        steps.extend(self.t[i].with.iter().map(|&(_, e)| Do::Look(e)));
    }

    /// The sets of `bounds`, which don't see what these bind, then `body` with that and `params`.
    fn bound(&self, bounds: impl Iterator<Item = BoundId>, params: &[(&'t str, u32)], body: ExprId, steps: &mut Vec<Do<'t>>) {
        let t = self.t;
        let mut names = Vec::new();
        for b in bounds {
            steps.extend(t[b].set.map(Do::Look));
            names.extend(bound_by(t, b));
        }
        within(params, &names, body, steps);
    }

    /// `ASSUME ... PROVE ...`, with the names that it declares in use. SANY takes no label in one that is in
    /// another once it, or one around it but the first, has declared a name.
    fn assume(&self, a: AssumeId, nested: bool, steps: &mut Vec<Do<'t>>) {
        let t = self.t;
        let mut barred = 0;
        if nested {
            steps.push(Do::Mark);
        }
        steps.push(Do::Assume(t.at(t[a].prove), t[a].words));
        for part in &t[a].assume {
            match part {
                Assumption::Expr(e) => steps.push(Do::Look(*e)),
                Assumption::Nested(inner) => {
                    let labels = &t[*inner].labels;
                    steps.extend(labels.iter().map(|&l| Do::Label(l)));
                    self.assume(*inner, true, steps);
                    steps.extend(labels.iter().rev().map(|&l| Do::Labeled(t.text(l), l.from)));
                }
                Assumption::New(new) => {
                    steps.extend(new.set.map(Do::Look));
                    let name = t.name(new.decl.name);
                    steps.push(Do::Name(name, place(new.decl.name, 0), Kind::New(new.level, new.decl.arity)));
                    if nested {
                        steps.push(Do::Bar(true, "under a `NEW` of a nested `ASSUME`"));
                        barred += 1;
                    }
                }
            }
        }
        steps.push(Do::Look(t[a].prove));
        steps.extend((0..barred).map(|_| Do::Bar(false, "")));
        if nested {
            steps.push(Do::Back);
        }
    }

    /// What a definition says, and then its name: from there on it is in use. `here` is whether a `RECURSIVE`
    /// declaration of it would be for this one.
    fn def(&self, d: DefId, here: bool, steps: &mut Vec<Do<'t>>) -> Result<(), Wrong> {
        let t = self.t;
        let def: &'t Def = &t[d];
        let name = t.name(def.name);
        let bounds: List<BoundId> = def.fn_bounds;
        let params: Vec<_> = def.params.iter().map(|p| (t.name(p.name), place(p.name, def.at))).collect();
        let own = t.list(bounds).flat_map(|b| bound_by(t, b));
        if let Some((_, at)) = params.iter().copied().chain(own).find(|p| p.0 == name) {
            return Err(self.wrong(at, format!("`{name}` is what is being defined here")));
        }
        // What is in an instance's `WITH` is in what is around it.
        let instance = matches!(t[def.body], Expr::Instance(_));
        let from = steps.len();
        self.bound(t.list(bounds), &params, def.body, steps);
        if !instance {
            // The sets of a function are in what is around it.
            steps.insert(from + t.list(bounds).filter(|&b| t[b].set.is_some()).count(), Do::Open);
            steps.push(Do::Close);
        }
        // `RECURSIVE F(_)` says nothing of which of its parameters are operators, but SANY doesn't take one as the last.
        let arity = if def.params.last().is_some_and(|p| p.arity > 0) { u32::MAX } else { crate::lexer::small(def.params.len()) };
        let kind = match (instance, here) {
            (true, true) => Kind::Instance,
            (false, true) => Kind::Def(arity),
            (_, false) => Kind::Other,
        };
        steps.push(Do::Name(name, place(def.name, def.at), kind));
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

/// `body` with these names in use: a definition's `params`, and what is `bound` there.
fn within<'t>(params: &[(&'t str, u32)], bound: &[(&'t str, u32)], body: ExprId, steps: &mut Vec<Do<'t>>) {
    let all = || params.iter().chain(bound);
    steps.extend(all().map(|&(name, at)| Do::Name(name, at, Kind::Other)));
    steps.extend(bound.iter().map(|&(name, _)| Do::Bind(name)));
    steps.push(Do::Look(body));
    steps.extend(bound.iter().map(|_| Do::Unbind));
    steps.extend(all().map(|&(name, _)| Do::Drop(name)));
}

/// In a scope for labels, if it has one.
fn scoped(yes: bool, steps: &mut Vec<Do<'_>>) {
    if yes {
        steps.insert(0, Do::Open);
        steps.push(Do::Close);
    }
}

/// Where a name is; an operator's symbol is at `or`.
fn place(name: Name, or: u32) -> u32 {
    if let Name::Word(span) = name { span.from } else { or }
}
