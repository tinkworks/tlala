//! The order that TLC has a spec's variables in, which says which of the states that a `SYMMETRY` makes one is the least,
//! and so what a `VIEW` sees of them.
//!
//! SANY keeps the names of a module in one of Java's hash tables, and TLC takes the variables as they come out of that. So
//! their order follows from the names themselves, from how large the table has grown with every other name in it, and, for
//! two in one place of the table, from which was there first and how often the table has grown since.

use crate::ast::{Expr, Id, ModuleId, Unit};
use crate::modules::{Source, find};
use crate::value::{Out, fault};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// How many names SANY has before it reads a module: those of the language, and some of its own for its forms.
const LANGUAGE: usize = 72;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Variable,
    Constant,
    /// A definition, or the name of an assumption or a theorem.
    Def,
    /// The name that an `INSTANCE` is given.
    Instance,
    Module,
}

#[derive(Clone)]
struct Symbol {
    name: String,
    kind: Kind,
    local: bool,
}

/// The names of the variables of the first module of `sources`, in TLC's order.
pub(crate) fn of_variables(sources: &[Source], by_name: &HashMap<String, usize>) -> Out<Vec<String>> {
    let mut tables = Tables { sources, by_name, known: HashMap::new(), around: HashMap::new() };
    let all = tables.module(0, sources[0].tree.main_module())?;
    let mut table = Table::new();
    (0..LANGUAGE).for_each(|_| table.put(None));
    for s in all.iter() {
        table.put((s.kind == Kind::Variable).then_some(&s.name));
    }
    Ok(table.places.into_iter().flat_map(|place| place.into_iter().rev().cloned()).collect())
}

/// Java's `Hashtable`, as far as it says where the variables are: of the other names it only counts how many there are.
struct Table<'n> {
    /// What is in each place, the last that was put there first.
    places: Vec<Vec<&'n String>>,
    count: usize,
}

impl<'n> Table<'n> {
    fn new() -> Self {
        Self { places: vec![Vec::new(); 11], count: 0 }
    }

    fn put(&mut self, name: Option<&'n String>) {
        if self.count >= self.places.len() * 3 / 4 {
            let more = vec![Vec::new(); self.places.len() * 2 + 1];
            // Each place from the last on, so that two that stay together change places.
            for name in std::mem::replace(&mut self.places, more).into_iter().rev().flatten() {
                self.at(name);
            }
        }
        self.count += 1;
        if let Some(name) = name {
            self.at(name);
        }
    }

    fn at(&mut self, name: &'n String) {
        let hash = name.encode_utf16().fold(0_u32, |h, c| h.wrapping_mul(31).wrapping_add(c.into()));
        let place = (hash & 0x7fff_ffff) as usize % self.places.len();
        self.places[place].insert(0, name);
    }
}

struct Tables<'t> {
    sources: &'t [Source],
    by_name: &'t HashMap<String, usize>,
    /// Each module's names, by its tree and number.
    known: HashMap<(usize, u32), Rc<Vec<Symbol>>>,
    /// The names around each nested module where it starts, by its tree and number.
    around: HashMap<(usize, u32), Rc<HashSet<String>>>,
}

/// The names of a module so far, each once: a module and a definition may share one.
#[derive(Default)]
struct Names {
    all: Vec<Symbol>,
    seen: HashSet<(String, bool)>,
}

impl Names {
    fn add(&mut self, name: impl Into<String>, kind: Kind, local: bool) {
        let name = name.into();
        if self.seen.insert((name.clone(), kind == Kind::Module)) {
            self.all.push(Symbol { name, kind, local });
        }
    }
}

impl Tables<'_> {
    /// The names that a module has, in the order in which SANY puts them in its table.
    fn module(&mut self, source: usize, module: ModuleId) -> Out<Rc<Vec<Symbol>>> {
        let key = (source, module.number().get());
        if let Some(known) = self.known.get(&key) {
            return Ok(known.clone());
        }
        // For a module that uses itself, which has no end.
        self.known.insert(key, Rc::default());
        let sources = self.sources;
        let t = &sources[source].tree;
        // SANY puts nothing that an instance gives in the table of a nested module if a module around it has the name.
        // What the nested module extends is put there all the same.
        let around = self.around.get(&key).cloned().unwrap_or_default();
        let mut names = Names::default();
        for &e in &t[module].extends {
            for s in self.named(t.text(e), source, e.from)?.iter().filter(|s| !s.local) {
                names.add(s.name.clone(), s.kind, false);
            }
        }
        for unit in &t[module].units {
            match unit {
                Unit::Constants(all) => all.iter().for_each(|d| names.add(t.name(d.name), Kind::Constant, false)),
                Unit::Variables(all) => all.iter().for_each(|&v| names.add(t.text(v), Kind::Variable, false)),
                Unit::Recursive(all) => all.iter().for_each(|d| names.add(t.name(d.name), Kind::Def, false)),
                Unit::Assume(name, _) => name.iter().for_each(|&n| names.add(t.text(n), Kind::Def, false)),
                Unit::Theorem(theorem) => theorem.name.iter().for_each(|&n| names.add(t.text(n), Kind::Def, false)),
                Unit::Def(d) => {
                    let (name, local) = (t.name(t[*d].name), t[*d].local);
                    if let Expr::Instance(i) = t[t[*d].body] {
                        for s in self.named(t.text(t[i].module), source, t[i].module.from)?.iter().filter(|s| s.defined()) {
                            let name = format!("{name}!{}", s.name);
                            if !around.contains(&name) {
                                names.add(name, s.kind, local);
                            }
                        }
                        if !around.contains(name) {
                            names.add(name, Kind::Instance, local);
                        }
                    } else {
                        names.add(name, Kind::Def, local);
                    }
                }
                Unit::Instance { local, instance } => {
                    // The name of an instance in it isn't taken along, but what that has is.
                    let all = self.named(t.text(t[*instance].module), source, t[*instance].module.from)?;
                    for s in all.iter().filter(|s| s.defined() && s.kind != Kind::Instance && !around.contains(&s.name)) {
                        names.add(s.name.clone(), s.kind, *local);
                    }
                }
                Unit::Module(inner) => {
                    let here = names.seen.iter().filter(|(_, module)| !module).map(|(name, _)| name);
                    let here = here.chain(around.iter()).cloned().collect();
                    self.around.insert((source, inner.number().get()), Rc::new(here));
                    names.add(t.text(t[*inner].name), Kind::Module, false);
                }
                Unit::Use(_) => {}
            }
        }
        let all = Rc::new(names.all);
        self.known.insert(key, all.clone());
        Ok(all)
    }

    /// Those of the module that `name` is at `place` in the tree `source`.
    fn named(&mut self, name: &str, source: usize, place: u32) -> Out<Rc<Vec<Symbol>>> {
        let def = |name: &str| Symbol { name: name.to_owned(), kind: Kind::Def, local: false };
        if let Some(lists) = self.sources[source].standard(name, place) {
            if lists.is_empty() {
                return fault(format!(
                    "a `VIEW` with a `SYMMETRY` can't be checked in a spec that uses `{name}`: what it hides depends on how many names that has"
                ));
            }
            // tlala has no `Any`, which is for proofs.
            let any = (name == "TLC").then_some("Any");
            return Ok(Rc::new(lists.iter().copied().flatten().map(|&(n, _)| n).chain(any).map(def).collect()));
        }
        let Some((source, module)) = find(self.sources, self.by_name, source, name, place) else {
            return fault(format!("there is no module `{name}`"));
        };
        self.module(source, module)
    }
}

impl Symbol {
    /// Whether an instance of its module has it.
    fn defined(&self) -> bool {
        !self.local && matches!(self.kind, Kind::Def | Kind::Instance)
    }
}
