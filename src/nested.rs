//! Where a module that is written inside another can be used in its file. Everything else finds one there by its name alone, as
//! a file has no two of one name (one that comes from an extended file is found before, as that is loaded): [`check`] refuses each use of one where SANY doesn't see it, so what they find is what SANY finds.
//!
//! SANY looks twice, and both must find it: when it decides which files to read, and when it goes through the modules. A file
//! with the name of a nested module is no way out: it reads that, and then refuses the nested one as defined twice.

use crate::ast::{Expr, Module, ModuleId, Tree, Unit};
use crate::lexer::Span;
use crate::modules::Source;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

pub(crate) struct Hidden {
    pub(crate) source: usize,
    pub(crate) at: u32,
    pub(crate) msg: String,
}

type Set = HashSet<ModuleId>;

/// What can be seen in a module before its first unit.
#[derive(Clone, Default)]
struct Seen {
    /// When SANY decides which files to read.
    reading: Set,
    /// When it goes through the modules: also what an extended one has from those that it extends.
    going: Set,
}

struct Scopes<'t> {
    t: &'t Tree,
    source: usize,
    sources: &'t [Source],
    nested: HashMap<&'t str, ModuleId>,
    /// The modules directly in each of those gone through so far, and all that one gives to those that extend it.
    inner: HashMap<ModuleId, Vec<ModuleId>>,
    given: HashMap<ModuleId, Rc<Set>>,
}

pub(crate) fn check(sources: &[Source]) -> Result<(), Hidden> {
    for (source, s) in sources.iter().enumerate() {
        let t = &s.tree;
        let main = t.main_module();
        let nested: HashMap<&str, ModuleId> = t.module_ids().filter(|&m| m != main).map(|m| (t.text(t[m].name), m)).collect();
        if nested.is_empty() {
            continue;
        }
        let mut all = Scopes { t, source, sources, nested, inner: HashMap::new(), given: HashMap::new() };
        all.module(main, Seen::default())?;
    }
    Ok(())
}

impl Scopes<'_> {
    /// The module of this file that is used at `at`, unless that is one of another file with its name.
    fn own(&self, at: Span) -> Option<&ModuleId> {
        let other = self.sources[self.source].inherited(at.from).is_some_and(|(source, _)| source != self.source);
        self.nested.get(self.t.text(at)).filter(|_| !other)
    }

    fn module(&mut self, id: ModuleId, mut seen: Seen) -> Result<(), Hidden> {
        let t = self.t;
        let m = &t[id];
        self.read_extended(m, &mut seen.reading, &mut HashMap::new());
        let mut given = Set::new();
        for &e in &m.extends {
            let Some(&extended) = self.own(e) else { continue };
            if !(seen.reading.contains(&extended) && seen.going.contains(&extended)) {
                return Err(self.hidden(e, extended, false));
            }
            // One that is around this one isn't seen, so what is seen has been gone through.
            if let Some(more) = self.given.get(&extended) {
                seen.going.extend(more.iter());
                given.extend(more.iter());
            }
        }

        // The instances, wherever they are in the units, but for those of the modules inside this one.
        let within = |at: u32| m.name.from < at && at < m.end;
        let mut uses: Vec<Span> = t.instances().iter().map(|i| i.module).filter(|s| within(s.from)).collect();
        uses.retain(|&s| self.own(s).is_some());
        uses.sort_unstable_by_key(|s| s.from);
        let mut uses = uses.into_iter().peekable();

        let start = seen.clone();
        let mut own = Vec::new();
        for unit in &m.units {
            let Unit::Module(inner) = unit else { continue };
            let (from, to) = (t[*inner].name.from, t[*inner].end);
            while let Some(s) = uses.next_if(|s| s.from < from) {
                self.instance(m, s, &start, &own)?;
            }
            while uses.next_if(|s| s.from < to).is_some() {}
            self.module(*inner, seen.clone())?;
            own.push(*inner);
            seen.reading.insert(*inner);
            seen.going.insert(*inner);
        }
        uses.try_for_each(|s| self.instance(m, s, &start, &own))?;
        given.extend(&own);
        self.given.insert(id, Rc::new(given));
        self.inner.insert(id, own);
        Ok(())
    }

    /// Whether the module that an instance in `m` names can be seen there, `own` being those in `m` before it.
    fn instance(&self, m: &Module, at: Span, start: &Seen, own: &[ModuleId]) -> Result<(), Hidden> {
        let Some(&used) = self.own(at) else { return Ok(()) };
        let here = own.contains(&used);
        let read = start.reading.contains(&used) || self.is_own(m, used);
        if read && (here || start.going.contains(&used)) { Ok(()) } else { Err(self.hidden(at, used, here)) }
    }

    /// SANY finds a module in the one that uses it by the first unit that is an instance of it, which must come after it.
    /// An instance in a `LET` or a proof is none, but is found by way of such a unit.
    fn is_own(&self, m: &Module, used: ModuleId) -> bool {
        let t = self.t;
        let mut inside = false;
        for unit in &m.units {
            let instance = match unit {
                Unit::Module(inner) => {
                    inside |= *inner == used;
                    continue;
                }
                Unit::Instance { instance, .. } => *instance,
                Unit::Def(d) => match t[t[*d].body] {
                    Expr::Instance(i) => i,
                    _ => continue,
                },
                _ => continue,
            };
            if self.own(t[instance].module) == Some(&used) {
                return inside;
            }
        }
        false
    }

    /// Adds what the modules that `m` extends have in them, as SANY does when it reads: in their order, and going on to what
    /// one extends only if that has a module in it. `done` has those that added nothing, by how much was seen then.
    fn read_extended(&self, m: &Module, seen: &mut Set, done: &mut HashMap<ModuleId, usize>) {
        for &e in &m.extends {
            let extended = self.own(e).filter(|x| seen.contains(x));
            let Some((&extended, inner)) = extended.and_then(|x| self.inner.get_key_value(x)) else { continue };
            for &i in inner {
                seen.insert(i);
                let before = seen.len();
                if done.get(&extended) == Some(&before) {
                    continue;
                }
                self.read_extended(&self.t[extended], seen, done);
                if seen.len() == before {
                    done.insert(extended, before);
                }
            }
        }
    }

    fn hidden(&self, at: Span, used: ModuleId, here: bool) -> Hidden {
        let t = self.t;
        let name = t.text(at);
        let line = t.place(t[used].name.from).0;
        let msg = if here {
            format!(
                "the module `{name}` of line {line} is inside this one, and SANY finds it in a `LET` or a proof only if a unit of this module is an `INSTANCE` of it too"
            )
        } else {
            format!(
                "the module `{name}` of line {line} can't be seen here: it is neither before this, in a module around it, nor in one that is extended before this"
            )
        };
        Hidden { source: self.source, at: at.from, msg }
    }
}
