//! What is said in proofs: a name must be known where a step uses it, and be of a kind and a level that fits there. Whether
//! a step follows from what it names isn't asked.

use super::parts::{Body, Form, Of, Picked, Want};
use super::{ANY, CONSTANT, Checker, Has, Info, Op, Out, Sym, Symbol, TEMPORAL, VALUES, called, part};
use crate::ast::{BoundId, Expr, ExprId, Fact, Id, InstanceId, List, Proof, Step, StepBody, Stmt, Use};
use crate::lexer::Span;
use crate::modules::standard_names;
use std::collections::HashSet;
use std::rc::Rc;

/// The names that came into scope, with what each was before.
type Given = Vec<(Rc<str>, Option<Sym>)>;
/// Names that are out of scope, for now.
type Declared = Vec<(Rc<str>, Sym)>;

impl Checker<'_> {
    /// The modules that `BY MODULE M` may name: all that something extends or has an instance of.
    pub(super) fn loaded(&self) -> HashSet<String> {
        let mut all = HashSet::new();
        let mut more: Vec<&str> = Vec::new();
        for s in self.sources {
            let t = &s.tree;
            all.extend(t.modules().iter().map(|m| t.text(m.name).to_owned()));
            for name in t.modules().iter().flat_map(|m| m.extends.iter().copied()).chain(t.instances().iter().map(|i| i.module)) {
                all.insert(t.text(name).to_owned());
                if s.standard(t.text(name), name.from).is_some() {
                    more.extend(standard_names(t.text(name)).1);
                }
            }
        }
        all.extend(more.into_iter().map(str::to_owned));
        all
    }
}

impl<'t> Checker<'t> {
    pub(super) fn theorem(&mut self, name: Option<Span>, stmt: Stmt, proof: Option<&'t Proof>, given: &mut Has) -> Out<()> {
        let t = self.t();
        let (info, declared) = self.statement(stmt)?;
        given.constant &= info.level == CONSTANT;
        given.asks.asks(&info);
        let temporal = info.level == TEMPORAL;
        if let Some(n) = name {
            let of = self.said(stmt, false);
            self.fact(t.text(n), info, of, given);
        }
        let more = self.proof_under(declared, proof, -1, temporal)?;
        self.proved(stmt, name.is_some(), false);
        given.constant &= more.level == CONSTANT;
        given.asks.asks(&more);
        Ok(())
    }

    /// What a theorem or a step says, and the names that it declares, which are out of scope again.
    fn statement(&mut self, stmt: Stmt) -> Out<(Info, Declared)> {
        match stmt {
            Stmt::Expr(e) => Ok((self.expr(e)?, Vec::new())),
            Stmt::AssumeProve(a) => {
                let mut names = Vec::new();
                let info = self.assume(a, &mut names);
                let declared = names.iter().filter_map(|(n, _)| self.names.get(n).map(|&s| (n.clone(), s))).collect();
                self.take_back(names);
                Ok((info?, declared))
            }
        }
    }

    /// What the name of a theorem or a step stands for, from where it is known: in its own proof too.
    fn said(&mut self, stmt: Stmt, suffices: bool) -> Of {
        match stmt {
            Stmt::Expr(e) => Of::Expr(self.tree, e),
            Stmt::AssumeProve(a) => {
                self.reachable.insert((self.tree, a.number().get()), !suffices);
                Of::Assume(self.tree, a, suffices)
            }
        }
    }

    /// After its proof, what a `NEW` declares is known only if it is of a `SUFFICES`.
    fn proved(&mut self, stmt: Stmt, named: bool, suffices: bool) {
        if let Stmt::AssumeProve(a) = stmt
            && named
        {
            self.reachable.insert((self.tree, a.number().get()), suffices);
        }
    }

    /// A proof, if there is one, where `declared` is known too. `temporal` is whether a temporal formula is proved.
    fn proof_under(&mut self, declared: Declared, proof: Option<&'t Proof>, outer: i64, temporal: bool) -> Out<Info> {
        let Some(proof) = proof else { return Ok(Info::default()) };
        let mut names: Given = declared.into_iter().map(|(n, s)| self.give(&n, s)).collect();
        let open = self.open;
        let info = self.proof(proof, outer, temporal, &mut names);
        self.open = open;
        self.take_back(names);
        info
    }

    fn proof(&mut self, proof: &'t Proof, outer: i64, temporal: bool, names: &mut Given) -> Out<Info> {
        let steps = match proof {
            Proof::Obvious | Proof::Omitted => return Ok(Info::default()),
            Proof::By(facts) => return self.used(facts),
            Proof::Steps(steps) => steps,
        };
        let own = self.t().proof_level(steps, outer);
        let level = std::mem::replace(&mut self.proof_level, own);
        let mut whole = Info::default();
        // What the step before says, if it is `a = b` or so: `@` is `b` in the next.
        let mut right = None;
        for step in steps {
            let info = self.step(step, temporal, &mut right, names);
            let info = match info {
                Ok(info) => info,
                Err(e) => {
                    self.proof_level = level;
                    return Err(e);
                }
            };
            whole.leveled(&info);
            whole.asks(&info);
        }
        self.proof_level = level;
        Ok(whole)
    }

    fn step(&mut self, step: &'t Step, temporal: bool, right: &mut Option<ExprId>, names: &mut Given) -> Out<Info> {
        let t = self.t();
        let at = step.name.from;
        let level = self.proof_level;
        let name = t.step_name(step.name, level);
        let before = right.take();
        // What the step says, by itself, and what is known in its proof and after it.
        let (mut inside, mut after) = (Vec::new(), Vec::new());
        let of;
        let mut goal = false;
        let tree = self.tree;
        let form = |word, args, bounds, vars, info: &Info| Of::Form(Rc::new(Form { word, tree, args, bounds, vars, info: info.clone() }));
        let mut whole = match &step.body {
            StepBody::Define(defs) => {
                let info = self.define(defs, names)?;
                self.numbered(name, true, names);
                return Ok(info);
            }
            StepBody::Use(facts) => {
                let info = self.used(facts)?;
                self.numbered(name, false, names);
                return Ok(info);
            }
            StepBody::Instance(i) => {
                self.brought(*i, names)?;
                self.numbered(name, false, names);
                return Ok(Info::default());
            }
            StepBody::Have(e) | StepBody::Case(e) => {
                let word = if let StepBody::Have(_) = step.body { "HAVE" } else { "CASE" };
                let info = self.all(at, &part(word, CONSTANT, ANY, true), [*e])?;
                self.constant_for(temporal, at, word, &info)?;
                goal = temporal && word == "CASE";
                of = form(word, vec![*e], List::EMPTY, Vec::new(), &info);
                info
            }
            StepBody::Witness(all) => {
                let all: Vec<ExprId> = t.list(*all).collect();
                let info = self.all(at, &part("WITNESS", CONSTANT, VALUES, true), all.iter().copied())?;
                self.constant_for(temporal, at, "WITNESS", &info)?;
                of = form("WITNESS", all, List::EMPTY, Vec::new(), &info);
                info
            }
            StepBody::Take(bounds) => {
                let (ranges, bound, given) = self.ranges(*bounds)?;
                names.extend(given);
                let info = self.apply_part(at, &part("TAKE", CONSTANT, ANY, true), Vec::new(), &ranges, &bound)?;
                self.constant_for(temporal, at, "TAKE", &info)?;
                of = form("TAKE", Vec::new(), *bounds, bound, &info);
                info
            }
            StepBody::Pick(bounds, e) => {
                let (info, vars) = self.pick(at, *bounds, *e, &mut after)?;
                of = form("PICK", vec![*e], *bounds, vars, &info);
                info
            }
            StepBody::Assert { suffices, stmt } => {
                let (info, declared) = match *stmt {
                    Stmt::Expr(e) if !suffices => (self.assertion(e, before, right)?, Vec::new()),
                    stmt => self.statement(stmt)?,
                };
                of = match *stmt {
                    Stmt::Expr(e) if *suffices => form("SUFFICES", vec![e], List::EMPTY, Vec::new(), &info),
                    stmt => self.said(stmt, *suffices),
                };
                *(if *suffices { &mut after } else { &mut inside }) = declared;
                info
            }
            StepBody::Qed => {
                goal = temporal;
                of = form("QED", Vec::new(), List::EMPTY, Vec::new(), &Info::default());
                Info::default()
            }
        };
        goal |= whole.level == TEMPORAL;
        let has_name = name.is_some();
        if let Some(name) = name
            && !self.names.contains_key(name.as_str())
        {
            let mut op = Op::new(Vec::new(), whole.clone());
            op.of = Body::new(of);
            let s = self.symbol(Symbol::Op(Rc::new(op)));
            self.facts.insert(s);
            names.push(self.give(&name, s));
        }
        let proof = self.proof_under(inside, step.proof.as_ref(), level, goal)?;
        if let StepBody::Assert { suffices, stmt } = step.body {
            self.proved(stmt, has_name, suffices);
        }
        names.extend(after.into_iter().map(|(n, s)| self.give(&n, s)).collect::<Vec<_>>());
        whole.leveled(&proof);
        whole.asks(&proof);
        Ok(whole)
    }

    /// What proves a temporal formula fixes nothing that may change.
    fn constant_for(&self, temporal: bool, at: u32, word: &str, info: &Info) -> Out<()> {
        if temporal && info.level != CONSTANT {
            return self.wrong(at, format!("a `{word}` for a temporal formula is about constants, and this is {}", called(info.level)));
        }
        Ok(())
    }

    /// `PICK x \in S : P`: what it is, and what it binds, which is known after the step's own proof.
    fn pick(&mut self, at: u32, bounds: List<BoundId>, e: ExprId, after: &mut Declared) -> Out<(Info, Vec<Sym>)> {
        let (ranges, bound, given) = self.ranges(bounds)?;
        after.extend(given.iter().zip(&bound).map(|((n, _), &s)| (n.clone(), s)));
        let body = self.expr(e);
        self.take_back(given);
        let info = self.apply_part(at, &part("PICK", CONSTANT, ANY, true), vec![body?], &ranges, &bound)?;
        if info.level == TEMPORAL && ranges.iter().any(|r| r.level != CONSTANT) {
            return self.wrong(at, "a `PICK` with a temporal formula takes only constant sets".to_owned());
        }
        Ok((info, bound))
    }

    /// The name of a step that says nothing.
    fn numbered(&mut self, name: Option<String>, defines: bool, names: &mut Given) {
        if let Some(name) = name
            && !self.names.contains_key(name.as_str())
        {
            let s = self.symbol(Symbol::Step { defines });
            names.push(self.give(&name, s));
        }
    }

    /// An expression as a step. In `@ = c` after `a = b`, `@` is `b`.
    fn assertion(&mut self, e: ExprId, before: Option<ExprId>, right: &mut Option<ExprId>) -> Out<Info> {
        let t = self.t();
        let Expr::Infix(_, a, b) = t[e] else { return self.expr(e) };
        *right = Some(b);
        match (t[a], before) {
            (Expr::At, Some(before)) => {
                // The one before that may start with an `@` too, but what is on its right has none.
                let left = self.expr(before)?;
                let info = self.infix(e, Some(left))?;
                self.note(e, &info);
                Ok(info)
            }
            _ => self.expr(e),
        }
    }

    fn define(&mut self, defs: &[crate::ast::DefId], names: &mut Given) -> Out<Info> {
        let t = self.t();
        let mut whole = Info::default();
        for &d in defs {
            let made = self.def(d)?;
            if let Expr::Instance(i) = t[t[d].body] {
                self.agrees(&made, t[i].module.from)?;
            }
            for (name, s) in made {
                if let Symbol::Op(op) = &self.symbols[s as usize] {
                    whole.leveled(&op.info);
                    whole.asks(&op.info);
                }
                if self.first(t.name(t[d].name), &name).is_none() {
                    names.push(self.give(&name, s));
                }
            }
        }
        Ok(whole)
    }

    /// `INSTANCE M` as a step: what `M` has is known from here on.
    fn brought(&mut self, i: InstanceId, names: &mut Given) -> Out<()> {
        let made = self.instance(i, &[], None)?;
        self.agrees(&made, self.t()[i].module.from)?;
        self.unnamed.extend(made.iter().map(|n| n.1));
        for (name, s) in made {
            if self.names.get(&name).is_none_or(|&old| self.leaves(old, s)) {
                names.push(self.give(&name, s));
            }
        }
        Ok(())
    }

    /// What follows `BY`, `USE` or `HIDE`.
    pub(super) fn used(&mut self, facts: &Use) -> Out<Info> {
        let t = self.t();
        let mut whole = Info::default();
        for &f in &facts.facts {
            let (e, grouped) = match f {
                Fact::Module(m) => {
                    self.is_loaded(m)?;
                    continue;
                }
                Fact::Op(op) => return self.wrong(facts.at, format!("`{}` is an operator, not a fact", op.text())),
                Fact::Expr(e) => (e, false),
                Fact::Grouped(e) => (e, true),
            };
            let mut fact = false;
            let known = grouped || matches!(t.word(e), "BOOLEAN" | "STRING" | "TRUE" | "FALSE");
            let info = match t[e] {
                Expr::Name(_) | Expr::Step(_) | Expr::Member(..) if !known => match self.select(e, Want::Fact)? {
                    Picked::Fact(info) => {
                        fact = true;
                        info
                    }
                    Picked::Value(info) => info,
                    Picked::Unknown => {
                        fact = true;
                        Info::default()
                    }
                    Picked::Operator(_) | Picked::Definition => Info::default(),
                },
                _ => self.expr(e)?,
            };
            // These SANY doesn't look at.
            let passes = matches!(t[e], Expr::Num(_) | Expr::Decimal(..) | Expr::Str(_) | Expr::Let(..) | Expr::Label(..));
            if facts.hide && !fact && !passes {
                return self.wrong(t.at(e), "only the name of an assumption, a theorem or a step can be hidden".to_owned());
            }
            whole.leveled(&info);
            whole.asks(&info);
        }
        for &f in &facts.defs {
            match f {
                Fact::Module(m) => self.is_loaded(m)?,
                Fact::Op(op) => {
                    let known = self.names.get(op.text()).map(|&s| &self.symbols[s as usize]);
                    let defined = match known {
                        Some(s) => matches!(s, Symbol::Op(_) | Symbol::Open),
                        None => self.open && super::language(op).is_none(),
                    };
                    if !defined {
                        return self.wrong(facts.at, format!("`{}` isn't defined, and only a definition belongs after `DEF`", op.text()));
                    }
                }
                Fact::Expr(e) => match t[e] {
                    Expr::Name(_) | Expr::Step(_) | Expr::Member(..) => _ = self.select(e, Want::Definition)?,
                    _ => return self.wrong(t.at(e), "only the name of a definition belongs after `DEF`".to_owned()),
                },
                Fact::Grouped(e) => return self.wrong(t.at(e), "a name in parentheses is no definition for `DEF`".to_owned()),
            }
        }
        if facts.facts.is_empty() && facts.defs.is_empty() {
            return self.wrong(facts.at, "a fact or a definition belongs here".to_owned());
        }
        Ok(whole)
    }

    fn is_loaded(&mut self, m: Span) -> Out<()> {
        let name = self.t().text(m);
        if self.loaded.contains(name) {
            return Ok(());
        }
        self.wrong(m.from, format!("nothing extends the module `{name}` or has an instance of it"))
    }
}
