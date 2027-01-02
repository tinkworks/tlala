//! What a part of a definition, a theorem or a step is: `Op!1`, `Op!(x)!<<`, `Op!Label`, `Op!:`. As SANY does it, down from
//! the definition, one `!` after another, with the arguments that each name on the way takes.

use super::{ANY, Arg, CONSTANT, Checker, Given, Info, Is, Names, Op, Out, Sym, Symbol, arguments, part};
use crate::ast::{AssumeId, Assumption, BoundId, Expr, ExprId, Id, LetPart, List, Tree};
use crate::lexer::Tok;
use std::collections::HashMap;
use std::rc::Rc;

/// An expression: its tree, and its number there.
type Key = (usize, u32);

/// What is after the name of an operator's definition, or of a fact.
#[derive(Clone)]
pub(super) enum Of {
    /// Nothing is known of it.
    Unknown,
    /// Declared `RECURSIVE`, and not defined yet.
    Undefined,
    Expr(usize, ExprId),
    Form(Rc<Form>),
    /// `ASSUME ... PROVE ...`, and whether it is of a `SUFFICES`.
    Assume(usize, AssumeId, bool),
}

/// What has parts and is no expression: a function's definition, or what a step says that isn't one.
pub(super) struct Form {
    /// The word a step starts with; nothing for a function.
    pub(super) word: &'static str,
    pub(super) tree: usize,
    pub(super) args: Vec<ExprId>,
    pub(super) bounds: List<BoundId>,
    /// What `bounds` binds.
    pub(super) vars: Vec<Sym>,
    pub(super) info: Info,
}

/// What an instance puts in place of what its module declares, and whether nothing in the module reads a variable.
pub(super) struct Layer {
    pub(super) subs: Vec<(Sym, Arg)>,
    pub(super) constant: bool,
}

/// What a definition says, inside the instances that it comes through, the outermost first.
#[derive(Clone)]
pub(super) struct Body {
    pub(super) of: Of,
    pub(super) layers: Vec<Rc<Layer>>,
}

impl Body {
    pub(super) fn new(of: Of) -> Self {
        Self { of, layers: Vec::new() }
    }

    pub(super) fn unknown() -> Self {
        Self::new(Of::Unknown)
    }

    /// Why it is no expression, if it isn't one.
    pub(super) fn no_value(&self) -> Option<String> {
        match &self.of {
            _ if !self.layers.is_empty() => None,
            Of::Assume(..) => Some("is an `ASSUME ... PROVE ...`, not an expression".to_owned()),
            Of::Form(f) if !f.word.is_empty() => Some(format!("is a `{}` step, not an expression", f.word)),
            _ => None,
        }
    }
}

/// Something that a part can be.
#[derive(Clone, Default)]
pub(super) enum Node {
    Expr(usize, ExprId),
    /// An argument that is an operator with so many arguments.
    Operator(usize, ExprId, u32),
    Form(Rc<Form>),
    Assume(usize, AssumeId),
    /// The declaration that this is of the assumptions.
    New(usize, AssumeId, usize),
    /// The arguments of `f[a, b]`.
    Tuple(usize, ExprId),
    /// The name of a field.
    Field,
    /// A part of an instance's definition, whose own parts SANY doesn't find.
    Inside,
    #[default]
    Unknown,
}

/// What was found of the expressions that a part may be, while what they are in was looked at.
#[derive(Default)]
pub(super) struct Known {
    infos: HashMap<Key, Info>,
    /// What a quantifier or a `LAMBDA` binds, and what a label has for arguments.
    vars: HashMap<Key, Vec<Sym>>,
    /// The arguments of an operator, where it is called.
    called: HashMap<Key, Vec<Node>>,
    operators: HashMap<Key, Arg>,
    lets: HashMap<Key, Rc<Names>>,
    /// Those of an `ASSUME`, by their position, and of all of it.
    assumed: HashMap<(usize, u32, Option<usize>), Info>,
}

impl Known {
    /// If a tree takes a part of something.
    pub(super) fn needed(trees: &[&Tree]) -> Option<Self> {
        let picks = |tok| matches!(tok, Tok::LParen | Tok::LAngle | Tok::RAngle | Tok::Colon | Tok::At);
        let part = |t: &Tree, e: &Expr| match e {
            Expr::Member(_, p) => matches!(t[*p], Expr::Num(_)) || matches!(t[*p], Expr::Op(tok) if picks(tok)),
            Expr::Label(..) => true,
            _ => false,
        };
        trees.iter().any(|t| t.has_labeled_assume() || t.has(|e| part(t, e))).then(Self::default)
    }
}

/// What `!` picks.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Pick {
    Name,
    /// `!(a, b)`.
    Args,
    /// `!<<`, `!>>`, `!:` and `!@`.
    First,
    Second,
    Whole,
    Inside,
    Nth(usize),
}

impl Pick {
    /// The position among `n` that it is.
    fn of(self, n: usize) -> Option<usize> {
        match self {
            Self::Nth(k) => k.checked_sub(1).filter(|&k| k < n),
            Self::First => (n > 0).then_some(0),
            Self::Second => (n == 2).then_some(1),
            _ => None,
        }
    }
}

struct Item {
    pick: Pick,
    name: String,
    at: u32,
    args: Option<List<ExprId>>,
}

/// Where a name is looked for: a definition, or a label's part.
enum Holder {
    Of(Of),
    Label(Label),
}

impl Default for Holder {
    fn default() -> Self {
        Self::Of(Of::Unknown)
    }
}

#[derive(Clone, Copy)]
enum Label {
    Expr(usize, ExprId),
    /// One of those before an `ASSUME`.
    Assume(usize, AssumeId, usize),
}

/// What a part is wanted for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Want {
    Value,
    /// An operator of so many arguments.
    Operator(usize),
    Fact,
    /// After `DEF`.
    Definition,
}

impl Want {
    fn is_expression(self) -> bool {
        matches!(self, Self::Value | Self::Fact)
    }
}

pub(super) enum Picked {
    Unknown,
    Value(Info),
    Operator(Arg),
    /// An assumption, a theorem or a step by its name, or a part of an `ASSUME ... PROVE ...`.
    Fact(Info),
    Definition,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Mode {
    #[default]
    Names,
    Labels,
    Parts,
}

/// How far a path has come.
#[derive(Default)]
struct Way {
    /// What the next item is taken for, and what the one before it was.
    mode: Mode,
    before: Mode,
    node: Node,
    holder: Holder,
    /// The symbol found last, and its name.
    symbol: Option<(Sym, String)>,
    /// The start of a name that is looked for: `I` of `I!Op`.
    name: Option<String>,
    /// The names of the `LET` that a name is looked for in.
    local: Option<Rc<Names>>,
    /// Whether what isn't found may be from a module that isn't known.
    open: bool,
    /// The arguments of the symbol, and how many of its parameters have one.
    raw: Vec<ExprId>,
    filled: usize,
    /// What the part depends on, what is given for that, and the instances that it is in.
    params: Vec<(Sym, u32)>,
    args: Vec<(Node, Arg)>,
    layers: Vec<Rc<Layer>>,
    /// Whether the next part of a `SUFFICES ASSUME` is one of the `ASSUME`: the first is all of it.
    entered: bool,
}

impl Checker<'_> {
    fn key(&self, e: ExprId) -> Key {
        (self.tree, e.number().get())
    }

    pub(super) fn note(&mut self, e: ExprId, info: &Info) {
        let key = self.key(e);
        if let Some(k) = &mut self.known {
            k.infos.insert(key, info.clone());
        }
    }

    pub(super) fn note_vars(&mut self, e: ExprId, vars: &[Sym]) {
        let key = self.key(e);
        if let Some(k) = &mut self.known {
            k.vars.insert(key, vars.to_vec());
        }
    }

    pub(super) fn note_operator(&mut self, e: ExprId, arg: &Arg) {
        let key = self.key(e);
        if let Some(k) = &mut self.known {
            k.operators.insert(key, arg.clone());
        }
    }

    /// `e` calls `sym` with these arguments, of which each takes so many itself.
    pub(super) fn note_call(&mut self, e: ExprId, sym: Sym, args: &[ExprId], arities: &[u32]) {
        if self.known.is_none() {
            return;
        }
        // SANY has no parts of what an `ASSUME` declares, nor of a theorem with its arguments.
        let none = self.new.contains(&sym) || self.facts.contains(&sym);
        let nodes = if none { Vec::new() } else { self.nodes(args, arities) };
        self.note_called(e, nodes);
    }

    fn note_called(&mut self, e: ExprId, nodes: Vec<Node>) {
        let key = self.key(e);
        if let Some(k) = &mut self.known {
            k.called.insert(key, nodes);
        }
    }

    fn nodes(&self, args: &[ExprId], arities: &[u32]) -> Vec<Node> {
        let node = |(&a, &n): (&ExprId, &u32)| if n > 0 { Node::Operator(self.tree, a, n) } else { Node::Expr(self.tree, a) };
        args.iter().zip(arities).map(node).collect()
    }

    /// The names that a `LET` gives, which are in scope.
    pub(super) fn note_let(&mut self, e: ExprId, given: &[(Rc<str>, Option<Sym>)]) {
        if self.known.is_none() {
            return;
        }
        let names = given.iter().filter_map(|(n, _)| self.names.get(n).map(|&s| (n.clone(), s))).collect();
        let key = self.key(e);
        if let Some(k) = &mut self.known {
            k.lets.insert(key, Rc::new(names));
        }
    }

    pub(super) fn note_assumed(&mut self, a: AssumeId, position: Option<usize>, info: &Info) {
        let key = (self.tree, a.number().get(), position);
        if let Some(k) = &mut self.known {
            k.assumed.insert(key, info.clone());
        }
    }

    /// `I(a)!Op!1` as `I` with an argument, `Op` and `1`.
    fn path(&self, e: ExprId) -> Vec<Item> {
        let t = self.t();
        let item = |e: ExprId| {
            let pick = match t[e] {
                Expr::Op(Tok::LParen) => Pick::Args,
                Expr::Op(Tok::LAngle) => Pick::First,
                Expr::Op(Tok::RAngle) => Pick::Second,
                Expr::Op(Tok::Colon) => Pick::Whole,
                Expr::Op(Tok::At) => Pick::Inside,
                Expr::Num(_) => Pick::Nth(t.word(e).parse().unwrap_or(0)),
                _ => Pick::Name,
            };
            Item { pick, name: self.word(e).into_owned(), at: t.at(e), args: None }
        };
        let (mut path, mut at, mut args) = (Vec::new(), e, None);
        loop {
            match t[at] {
                Expr::Call(head, list) => (at, args) = (head, Some(list)),
                Expr::Member(head, p) => {
                    path.push(Item { args: args.take(), ..item(p) });
                    at = head;
                }
                _ => {
                    path.push(Item { args, ..item(at) });
                    break;
                }
            }
        }
        path.reverse();
        path
    }

    /// What to say of `item`, which isn't there, if it is the `=` of a `!=`: `x != -1` takes the part `=` of `x` (#300).
    fn unequal(&self, item: &Item) -> &'static str {
        let is_one = item.name == "=" && self.t().source()[..item.at as usize].ends_with('!');
        if is_one { " (there is no operator `!=`: write `#` or `/=`)" } else { "" }
    }

    /// Whether `e` takes a part of what a name stands for, and isn't only a name, as `I!Op` is.
    pub(super) fn picks(&self, e: ExprId) -> bool {
        let t = self.t();
        let mut at = e;
        while let Expr::Call(head, _) = t[at] {
            at = head;
        }
        if !matches!(t[at], Expr::Member(..)) {
            return false;
        }
        let path = self.path(e);
        let mut name = String::new();
        for (i, item) in path.iter().enumerate() {
            if item.pick != Pick::Name {
                return true;
            }
            name = if i == 0 { item.name.clone() } else { format!("{name}!{}", item.name) };
            match self.names.get(name.as_str()).map(|&s| &self.symbols[s as usize]) {
                Some(Symbol::Open) => return false,
                None | Some(Symbol::Instance { .. }) => {}
                Some(_) => return i + 1 < path.len(),
            }
        }
        false
    }

    /// What `e` stands for, which is a name or a part of what one stands for.
    pub(super) fn select(&mut self, e: ExprId, want: Want) -> Out<Picked> {
        let path = self.path(e);
        let mut way = Way { open: self.open, ..Way::default() };
        let mut i = 0;
        while let Some(item) = path.get(i) {
            if item.args.is_some() && !(matches!(item.pick, Pick::Name | Pick::Args) && want.is_expression()) {
                return self.wrong(item.at, format!("`{}` takes no arguments here", item.name));
            }
            let next = match way.mode {
                Mode::Names => self.name_in(&path, i, want, &mut way)?,
                Mode::Labels => self.label_at(&path, i, want, &mut way)?,
                Mode::Parts => self.part_at(&path, i, &mut way)?,
            };
            let Some(next) = next else { return Ok(Picked::Unknown) };
            i = next;
        }
        let at = path[path.len() - 1].at;
        if way.before == Mode::Names {
            return self.selected(e, at, want, way);
        }
        match way.node {
            Node::Assume(tree, a) | Node::New(tree, a, _) => {
                if want != Want::Fact {
                    return self.wrong(at, "a part of an `ASSUME ... PROVE ...` is used where an expression belongs".to_owned());
                }
                let position = if let Node::New(_, _, n) = way.node { Some(n) } else { None };
                let info = self.known.as_ref().and_then(|k| k.assumed.get(&(tree, a.number().get(), position)).cloned());
                let info = info.unwrap_or_default();
                return Ok(if way.before == Mode::Labels { Picked::Value(info) } else { Picked::Fact(info) });
            }
            Node::Operator(tree, e, arity) => {
                let Want::Operator(n) = want else {
                    return self.wrong(at, "this part is an operator, which doesn't belong here".to_owned());
                };
                let takes = way.params.len() + arity as usize;
                if takes != n {
                    return self.arity(at, n, takes);
                }
                let known = self.known.as_ref().and_then(|k| k.operators.get(&(tree, e.number().get())).cloned());
                let arg = known.filter(|_| way.params.is_empty() && way.layers.is_empty());
                return Ok(Picked::Operator(arg.unwrap_or(Arg { info: Info::default(), op: Some(Given::Open) })));
            }
            _ => {}
        }
        if want == Want::Definition {
            return self.wrong(at, "only the name of a definition belongs after `DEF`".to_owned());
        }
        let info = self.info_of(&way.node, at)?;
        self.wrapped(e, at, want, info, way)
    }

    /// A name from the item `i` on, as many of them as `I!J!Op` has. Gives the item after it, or nothing if it isn't known.
    fn name_in(&mut self, path: &[Item], mut i: usize, want: Want, way: &mut Way) -> Out<Option<usize>> {
        let last = path.len() - 1;
        let mut own = Vec::new();
        let mut found = None;
        while let Some(item) = path.get(i) {
            let full = match (&way.name, item.pick) {
                (None, Pick::Name) => Some(item.name.clone()),
                (Some(n), Pick::Name) => Some(format!("{n}!{}", item.name)),
                (None, _) => return self.wrong(item.at, format!("a name belongs here, and not `{}`", item.name)),
                (Some(_), _) => None,
            };
            if let Some(n) = &full {
                found = way.local.as_deref().unwrap_or(&self.names).get(n.as_str()).copied();
            }
            way.name = full;
            if found.is_some() {
                break;
            }
            own.extend(item.args.into_iter().flat_map(|a| self.t().list(a)));
            i += 1;
        }
        let item = &path[i.min(last)];
        let (Some(s), Some(full)) = (found, way.name.clone()) else {
            if way.open && !super::is_step(&path[0].name) {
                return Ok(None);
            }
            let all: Vec<&str> = path.iter().map(|p| p.name.as_str()).collect();
            return self.wrong(item.at, format!("`{}` isn't defined or declared before this", all.join("!")));
        };
        let mut op = None;
        let mut instance = false;
        let arity = match &self.symbols[s as usize] {
            Symbol::Open => return Ok(None),
            Symbol::Declared { is, .. } if last > 0 => {
                let what = match is {
                    Is::Constant => "is a constant and no definition",
                    Is::Variable => "is a variable and no definition",
                    Is::Param | Is::New => "isn't a definition",
                };
                return self.wrong(item.at, format!("`{full}` {what}, so it has no parts{}", self.unequal(&path[i + 1])));
            }
            Symbol::Step { .. } if last > 0 => {
                return self.wrong(item.at, format!("`{full}` isn't defined, so it has no parts"));
            }
            Symbol::Declared { arity, .. } => *arity as usize,
            Symbol::Step { .. } => 0,
            Symbol::Instance { arity, open } => {
                way.open |= *open;
                instance = true;
                *arity as usize
            }
            Symbol::Op(o) => {
                op = Some(o.clone());
                o.params.len()
            }
        };
        if want.is_expression() {
            own.extend(item.args.into_iter().flat_map(|a| self.t().list(a)));
            let given = way.filled + own.len();
            if given != arity {
                return self.wrong(item.at, format!("`{full}` takes {}, and here are {given}", arguments(arity)));
            }
            way.raw.append(&mut own);
        }
        way.filled = arity;
        way.before = Mode::Names;
        if instance && i == last && !matches!(want, Want::Fact | Want::Definition) {
            return self.wrong(item.at, format!("`{full}` is an instance, not a value"));
        }
        if let Some(op) = op {
            if last > 0 && matches!(op.of.of, Of::Undefined) {
                return self.wrong(item.at, format!("a part of `{full}` is used before it is defined"));
            }
            if let Some(next) = path.get(i + 1) {
                let arities: Vec<u32> = op.params.iter().map(|p| p.1).collect();
                let raw = std::mem::take(&mut way.raw);
                way.args.extend(self.given(&raw, &arities, &full)?);
                way.filled = 0;
                way.params.extend(&op.params);
                way.layers.extend(op.of.layers.iter().cloned());
                way.node = match &op.of.of {
                    Of::Unknown | Of::Undefined => return Ok(None),
                    Of::Expr(tree, e) => Node::Expr(*tree, *e),
                    Of::Form(f) => Node::Form(f.clone()),
                    Of::Assume(tree, a, _) => Node::Assume(*tree, *a),
                };
                way.entered = !matches!(op.of.of, Of::Assume(_, _, true));
                way.holder = Holder::Of(op.of.of.clone());
                way.name = None;
                way.mode = if next.pick == Pick::Name { Mode::Labels } else { Mode::Parts };
            }
        }
        way.symbol = Some((s, full));
        Ok(Some(i + 1))
    }

    /// A label.
    fn label_at(&mut self, path: &[Item], i: usize, want: Want, way: &mut Way) -> Out<Option<usize>> {
        let item = &path[i];
        let Some((label, hidden)) = self.labeled(&way.holder, &item.name) else {
            let hint = self.unequal(item);
            return self.wrong(item.at, format!("nothing in `{}` has the name `{}`{hint}", path[i - 1].name, item.name));
        };
        if hidden {
            return self.undeclared(item.at);
        }
        let (takes, vars) = match label {
            Label::Expr(tree, e) => {
                let t = self.trees[tree];
                let Expr::Label(l, body) = t[e] else { return Ok(None) };
                way.node = Node::Expr(tree, body);
                let takes = if let Expr::Call(_, all) = t[l] { t.list(all).count() } else { 0 };
                (takes, self.vars(tree, e))
            }
            Label::Assume(tree, a, _) => {
                way.node = Node::Assume(tree, a);
                (0, Vec::new())
            }
        };
        way.holder = Holder::Label(label);
        way.entered = true;
        if want.is_expression() {
            let given: Vec<ExprId> = item.args.into_iter().flat_map(|a| self.t().list(a)).collect();
            if given.len() != takes {
                return self.wrong(item.at, format!("the label `{}` takes {}, and here are {}", item.name, arguments(takes), given.len()));
            }
            way.args.extend(self.given(&given, &vec![0; takes], &item.name)?);
        }
        way.params.extend(vars.into_iter().map(|s| (s, 0)));
        if path.get(i + 1).is_some_and(|next| next.pick != Pick::Name) {
            way.mode = Mode::Parts;
        }
        way.before = Mode::Labels;
        Ok(Some(i + 1))
    }

    /// What is under the labels that `node` starts with.
    fn unlabeled(&self, mut node: Node) -> Node {
        while let Node::Expr(tree, e) = node
            && let Expr::Label(_, body) = self.trees[tree][e]
        {
            node = Node::Expr(tree, body);
        }
        node
    }

    /// Anything else that `!` picks.
    fn part_at(&mut self, path: &[Item], mut i: usize, way: &mut Way) -> Out<Option<usize>> {
        const WHOLE: &str = "`!:` is only after a name, at the end or before a name";
        let item = &path[i];
        if item.pick == Pick::Whole {
            let fits = path.get(i + 1).map_or(way.before == Mode::Names, |next| next.pick == Pick::Name);
            if way.before == Mode::Parts || !fits {
                return self.wrong(item.at, WHOLE.to_owned());
            }
        } else {
            let node = self.unlabeled(std::mem::take(&mut way.node));
            way.node = match node {
                // The first part of a `SUFFICES` is what it says.
                Node::Assume(..) if !way.entered => {
                    if item.pick.of(1).is_none() {
                        return self.nothing(item);
                    }
                    way.entered = true;
                    node
                }
                Node::Expr(tree, e) if let Expr::Case(arms, other) = self.trees[tree][e] => {
                    let t = self.trees[tree];
                    let Some(second) = path.get(i + 1) else {
                        return self.wrong(item.at, "a part of a `CASE` is `!i!1` or `!i!2`".to_owned());
                    };
                    let all = t.pairs(arms).map(|(a, b)| (Some(a), b)).chain(other.map(|b| (None, b)));
                    let all: Vec<_> = all.collect();
                    let Some(arm) = item.pick.of(all.len()) else { return self.nothing(item) };
                    i += 1;
                    let part = second.pick.of(2).and_then(|k| if k == 0 { all[arm].0 } else { Some(all[arm].1) });
                    let Some(part) = part else { return self.nothing(second) };
                    Node::Expr(tree, part)
                }
                node => self.part_of(&node, item, i + 1 == path.len(), way)?,
            };
            if let Node::Unknown = way.node {
                return Ok(None);
            }
        }
        way.before = Mode::Parts;
        match path.get(i + 1) {
            Some(after) if after.pick == Pick::Name => {
                way.node = self.unlabeled(std::mem::take(&mut way.node));
                let names = match way.node {
                    Node::Expr(tree, e) if matches!(self.trees[tree][e], Expr::Let(..)) => {
                        self.known.as_ref().and_then(|k| k.lets.get(&(tree, e.number().get())).cloned())
                    }
                    _ => return self.wrong(after.at, format!("`{}` isn't of a `LET`", after.name)),
                };
                if names.is_none() {
                    return Ok(None);
                }
                way.local = names;
                way.mode = Mode::Names;
            }
            Some(after) if after.pick == Pick::Whole => return self.wrong(after.at, WHOLE.to_owned()),
            _ => {}
        }
        Ok(Some(i + 1))
    }

    /// The end of a path that is a name.
    fn selected(&mut self, e: ExprId, at: u32, want: Want, mut way: Way) -> Out<Picked> {
        let Some((s, name)) = way.symbol.take() else { return Ok(Picked::Unknown) };
        let symbol = self.symbols[s as usize].clone();
        if want == Want::Definition {
            return match symbol {
                Symbol::Op(_) if !super::is_step(&name) || !self.facts.contains(&s) => Ok(Picked::Definition),
                Symbol::Instance { .. } | Symbol::Step { defines: true } => Ok(Picked::Definition),
                _ => self.wrong(at, format!("`{name}` isn't defined, and only a definition belongs after `DEF`")),
            };
        }
        let inside = !way.params.is_empty() || !way.layers.is_empty();
        let takes: Vec<u32> = match &symbol {
            Symbol::Instance { .. } if want == Want::Fact && !inside => return Ok(Picked::Fact(Info::default())),
            Symbol::Instance { .. } => return self.wrong(at, format!("`{name}` is an instance, not a value")),
            Symbol::Step { .. } => return self.wrong(at, format!("the step `{name}` says nothing that can be used")),
            Symbol::Open => return Ok(Picked::Unknown),
            Symbol::Declared { arity, .. } => vec![0; *arity as usize],
            Symbol::Op(op) => {
                if want != Want::Fact
                    && !inside
                    && let Some(why) = op.of.no_value()
                {
                    return self.wrong(at, format!("`{name}` {why}"));
                }
                op.params.iter().map(|p| p.1).collect()
            }
        };
        if let Want::Operator(n) = want
            && way.params.len() + takes.len() != n
        {
            return self.arity(at, n, way.params.len() + takes.len());
        }
        let given = self.given(&way.raw, &takes, &name)?;
        if !inside {
            if let Want::Operator(_) = want {
                let Symbol::Op(op) = symbol else { return Ok(Picked::Unknown) };
                return Ok(Picked::Operator(Arg::operator(op)));
            }
            let own: Vec<Arg> = given.iter().map(|g| g.1.clone()).collect();
            let info = self.apply(at, &name, s, &own)?;
            let fact = self.facts.contains(&s);
            self.note_called(e, if fact { Vec::new() } else { given.into_iter().map(|g| g.0).collect() });
            return Ok(if fact { Picked::Fact(info) } else { Picked::Value(info) });
        }
        // With parameters of its own, as SANY has it, and then in what is around it.
        way.args.extend(given);
        let mut own = Vec::new();
        for &arity in &takes {
            let p = self.param(arity);
            way.params.push(p);
            let info = Info { from: [p.0].into(), all: [p.0].into(), ..Info::default() };
            own.push(Arg { info, op: (arity > 0).then_some(Given::Param(p.0)) });
        }
        let info = self.apply(at, &name, s, &own)?;
        way.node = Node::Inside;
        self.wrapped(e, at, want, info, way)
    }

    /// `info` in its instances, as an operator with the parameters on the way that is given the arguments there.
    fn wrapped(&mut self, e: ExprId, at: u32, want: Want, mut info: Info, way: Way) -> Out<Picked> {
        for layer in way.layers.iter().rev() {
            info = info.with(&layer.subs, layer.constant, &self.symbols);
        }
        if let Want::Operator(n) = want {
            if way.params.len() != n {
                return self.arity(at, n, way.params.len());
            }
            return Ok(Picked::Operator(Arg::operator(Rc::new(Op::new(way.params, info)))));
        }
        if way.params.len() != way.args.len() {
            return self.wrong(at, format!("this part takes {}, and here are {}", arguments(way.params.len()), way.args.len()));
        }
        if way.params.is_empty() {
            self.note_called(e, vec![if way.layers.is_empty() { way.node } else { Node::Inside }]);
            return Ok(Picked::Value(self.apply_part(at, &part("!", CONSTANT, ANY, true), vec![info], &[], &[])?));
        }
        let (nodes, own): (Vec<Node>, Vec<Arg>) = way.args.into_iter().unzip();
        let info = self.apply_op(at, "this part", &Op::new(way.params, info), &own)?;
        self.note_called(e, nodes);
        Ok(Picked::Value(info))
    }

    fn arity<T>(&self, at: u32, wanted: usize, is: usize) -> Out<T> {
        self.wrong(at, format!("an operator of {} belongs here, and this takes {}", arguments(wanted), arguments(is)))
    }

    fn nothing<T>(&self, item: &Item) -> Out<T> {
        self.wrong(item.at, format!("there is no part `!{}` here", item.name))
    }

    fn undeclared<T>(&self, at: u32) -> Out<T> {
        self.wrong(at, "this part may have a name that a `NEW` before it declares, which isn't known here".to_owned())
    }

    fn given(&mut self, args: &[ExprId], arities: &[u32], of: &str) -> Out<Vec<(Node, Arg)>> {
        let nodes = self.nodes(args, arities);
        args.iter().zip(arities).zip(nodes).map(|((&a, &n), node)| Ok((node, self.argument(a, n, of)?))).collect()
    }

    fn info_of(&mut self, node: &Node, at: u32) -> Out<Info> {
        let of = |c: &Self, tree: usize, e: ExprId| {
            c.known.as_ref().and_then(|k| k.infos.get(&(tree, e.number().get())).cloned()).unwrap_or_default()
        };
        match node {
            Node::Expr(tree, e) => Ok(of(self, *tree, *e)),
            Node::Form(f) => Ok(f.info.clone()),
            Node::Tuple(tree, e) => {
                let t = self.trees[*tree];
                let Expr::Apply(_, list) = t[*e] else { return Ok(Info::default()) };
                let all = t.list(list).map(|a| of(self, *tree, a)).collect();
                self.apply_part(at, &part("<<", CONSTANT, super::VALUES, true), all, &[], &[])
            }
            _ => Ok(Info::default()),
        }
    }

    /// The part of `node` that `item` picks. What is picked inside a quantifier needs a value for each name that it binds.
    fn part_of(&mut self, node: &Node, item: &Item, ends: bool, way: &mut Way) -> Out<Node> {
        let pick = item.pick;
        match node {
            Node::Unknown => Ok(Node::Unknown),
            Node::Field | Node::Inside | Node::New(..) => self.nothing(item),
            Node::Tuple(tree, e) => {
                let Expr::Apply(_, list) = self.trees[*tree][*e] else { return Ok(Node::Unknown) };
                self.nth(*tree, self.trees[*tree].list(list), item)
            }
            Node::Form(f) if f.vars.is_empty() && f.bounds.is_empty() => self.nth(f.tree, f.args.iter().copied(), item),
            Node::Form(f) => {
                let (f, vars) = (f.clone(), f.vars.clone());
                self.bounded_part(f.tree, f.bounds, f.args.first().copied(), &vars, item, way)
            }
            Node::Operator(tree, e, _) => {
                let t = self.trees[*tree];
                let Expr::Lambda(_, body) = t[*e] else {
                    // A part that is an operator is a `LAMBDA` to SANY.
                    if matches!(t[*e], Expr::Member(..)) {
                        return Ok(Node::Unknown);
                    }
                    return self.wrong(item.at, "an operator that is an argument has no parts".to_owned());
                };
                let vars = self.vars(*tree, *e);
                self.bounded_part(*tree, List::EMPTY, Some(body), &vars, item, way)
            }
            Node::Assume(tree, a) => {
                let assume = &self.trees[*tree][*a];
                let Some(k) = pick.of(assume.assume.len() + 1) else { return self.nothing(item) };
                if self.is_hidden(*tree, *a, k) {
                    return self.undeclared(item.at);
                }
                Ok(match assume.assume.get(k) {
                    None => Node::Expr(*tree, assume.prove),
                    Some(Assumption::Expr(e)) => Node::Expr(*tree, *e),
                    // A label before one is what SANY's parser has there.
                    Some(Assumption::Nested(inner)) => Node::Assume(*tree, *inner),
                    Some(Assumption::New(_)) if ends => Node::New(*tree, *a, k),
                    Some(Assumption::New(_)) => return self.wrong(item.at, "a `NEW` has no parts".to_owned()),
                })
            }
            Node::Expr(tree, e) => self.part_of_expr(*tree, *e, item, way),
        }
    }

    fn part_of_expr(&mut self, tree: usize, e: ExprId, item: &Item, way: &mut Way) -> Out<Node> {
        let t = self.trees[tree];
        let pick = item.pick;
        match t[e] {
            Expr::Name(_) if matches!(t.word(e), "BOOLEAN" | "STRING") => self.nothing(item),
            Expr::Name(_) | Expr::Member(..) | Expr::Call(..) | Expr::Step(_) => {
                let known = self.known.as_ref().and_then(|k| k.called.get(&(tree, e.number().get())));
                let Some(nodes) = known else { return Ok(Node::Unknown) };
                pick.of(nodes.len()).map_or_else(|| self.nothing(item), |k| Ok(nodes[k].clone()))
            }
            Expr::Num(_)
            | Expr::Decimal(..)
            | Expr::Str(_)
            | Expr::Bool(_)
            | Expr::At
            | Expr::Op(_)
            | Expr::Instance(_)
            | Expr::Lambda(..)
            | Expr::Case(..) => self.nothing(item),
            Expr::Prefix(_, a) | Expr::Prime(a) | Expr::Postfix(_, a) | Expr::Let(_, a) | Expr::Label(_, a) => {
                self.nth(tree, [a].into_iter(), item)
            }
            Expr::Infix(_, a, b) | Expr::FunctionSet(a, b) | Expr::BoxAction(a, b) | Expr::AngleAction(a, b) | Expr::Fair(_, a, b) => {
                self.nth(tree, [a, b].into_iter(), item)
            }
            Expr::And(all) | Expr::Or(all) | Expr::Times(all) | Expr::SetEnum(all) | Expr::Tuple(all) | Expr::If(all) => {
                self.nth(tree, t.list(all), item)
            }
            Expr::Apply(f, list) => match pick.of(2) {
                Some(0) => Ok(Node::Expr(tree, f)),
                Some(_) => Ok(t.only(list).map_or(Node::Tuple(tree, e), |a| Node::Expr(tree, a))),
                None => self.nothing(item),
            },
            Expr::Field(a, _) => match pick.of(2) {
                Some(0) => Ok(Node::Expr(tree, a)),
                Some(_) => Ok(Node::Field),
                None => self.nothing(item),
            },
            Expr::Record(all) | Expr::RecordSet(all) => self.nth(tree, t.pairs(all).map(|p| p.1), item),
            Expr::Except(f, _) if pick.of(1) == Some(0) => Ok(Node::Expr(tree, f)),
            Expr::Except(..) => self.wrong(item.at, "SANY has no parts of an `EXCEPT` but the first".to_owned()),
            Expr::Forall(b, body)
            | Expr::Exists(b, body)
            | Expr::Temporal(_, b, body)
            | Expr::Function(b, body)
            | Expr::SetMap(body, b) => {
                let vars = self.vars(tree, e);
                self.bounded_part(tree, b, Some(body), &vars, item, way)
            }
            Expr::Choose(b, body) | Expr::SetFilter(b, body) => {
                if let (Some(0), Some(set)) = (pick.of(1), t[b].set) {
                    return Ok(Node::Expr(tree, set));
                }
                let vars = self.vars(tree, e);
                self.bounded_part(tree, List::EMPTY, Some(body), &vars, item, way)
            }
        }
    }

    fn nth(&self, tree: usize, mut all: impl ExactSizeIterator<Item = ExprId>, item: &Item) -> Out<Node> {
        match item.pick.of(all.len()).and_then(|k| all.nth(k)) {
            Some(e) => Ok(Node::Expr(tree, e)),
            None => self.nothing(item),
        }
    }

    /// `!(a, b)` and `!@` are what is said of the names that are bound, and `!1` the first set.
    fn bounded_part(
        &mut self,
        tree: usize,
        bounds: List<BoundId>,
        body: Option<ExprId>,
        vars: &[Sym],
        item: &Item,
        way: &mut Way,
    ) -> Out<Node> {
        let t = self.trees[tree];
        if !matches!(item.pick, Pick::Args | Pick::Inside) {
            return self.nth(tree, t.list(bounds).filter_map(|b| t[b].set).collect::<Vec<_>>().into_iter(), item);
        }
        let Some(body) = body else { return self.nothing(item) };
        way.params.extend(vars.iter().map(|&s| (s, 0)));
        if item.pick == Pick::Args {
            let given: Vec<ExprId> = item.args.into_iter().flat_map(|a| self.t().list(a)).collect();
            if given.len() != vars.len() {
                return self
                    .wrong(item.at, format!("{} belong here, one for each name that is bound, and here are {}", vars.len(), given.len()));
            }
            way.args.extend(self.given(&given, &vec![0; vars.len()], "!")?);
        }
        Ok(Node::Expr(tree, body))
    }

    /// What `e` binds, or what a label has for arguments.
    fn vars(&self, tree: usize, e: ExprId) -> Vec<Sym> {
        self.known.as_ref().and_then(|k| k.vars.get(&(tree, e.number().get())).cloned()).unwrap_or_default()
    }

    /// Whether this assumption, or what is proved after them all, is after a `NEW` whose name isn't known here.
    fn is_hidden(&self, tree: usize, a: AssumeId, position: usize) -> bool {
        let after = self.trees[tree][a].assume.iter().take(position).any(|p| matches!(p, Assumption::New(_)));
        after && self.reachable.get(&(tree, a.number().get())).is_none_or(|&seen| !seen)
    }

    /// The label `name` that nothing but `holder` is around, and whether it is after a `NEW` whose name isn't known here.
    fn labeled(&self, holder: &Holder, name: &str) -> Option<(Label, bool)> {
        match holder {
            Holder::Of(Of::Expr(tree, e)) => self.label_in(*tree, vec![*e], name).map(|l| (l, false)),
            Holder::Of(Of::Form(f)) => {
                let t = self.trees[f.tree];
                let sets = t.list(f.bounds).filter(|_| !f.word.is_empty()).filter_map(|b| t[b].set);
                self.label_in(f.tree, f.args.iter().copied().chain(sets).collect(), name).map(|l| (l, false))
            }
            Holder::Of(Of::Assume(tree, a, _)) => {
                self.label_of(*tree, *a, name).map(|(label, position)| (label, self.is_hidden(*tree, *a, position)))
            }
            Holder::Of(Of::Unknown | Of::Undefined) => None,
            Holder::Label(Label::Expr(tree, e)) => {
                let Expr::Label(_, body) = self.trees[*tree][*e] else { return None };
                self.label_in(*tree, vec![body], name).map(|l| (l, false))
            }
            Holder::Label(Label::Assume(tree, a, n)) => {
                let t = self.trees[*tree];
                match t[*a].labels.get(n + 1) {
                    Some(&l) => (t.text(l) == name).then_some((Label::Assume(*tree, *a, n + 1), false)),
                    None => self.label_of(*tree, *a, name).map(|(l, _)| (l, false)),
                }
            }
        }
    }

    /// The label `name` in an `ASSUME`, and which of its parts has it.
    fn label_of(&self, tree: usize, a: AssumeId, name: &str) -> Option<(Label, usize)> {
        let t = self.trees[tree];
        let assume = &t[a];
        let parts = assume.assume.iter().map(|p| match p {
            Assumption::Expr(e) => self.label_in(tree, vec![*e], name),
            Assumption::New(new) => self.label_in(tree, new.set.into_iter().collect(), name),
            Assumption::Nested(inner) => match t[*inner].labels.first() {
                Some(&l) => (t.text(l) == name).then_some(Label::Assume(tree, *inner, 0)),
                None => self.label_of(tree, *inner, name).map(|l| l.0),
            },
        });
        let prove = std::iter::once_with(|| self.label_in(tree, vec![assume.prove], name));
        parts.chain(prove).enumerate().find_map(|(i, l)| l.map(|l| (l, i)))
    }

    fn label_in(&self, tree: usize, mut todo: Vec<ExprId>, name: &str) -> Option<Label> {
        let t = self.trees[tree];
        while let Some(e) = todo.pop() {
            match t[e] {
                Expr::Label(l, _) => {
                    // One in another is a part of that.
                    let word = if let Expr::Call(head, _) = t[l] { t.word(head) } else { t.word(l) };
                    if word == name {
                        return Some(Label::Expr(tree, e));
                    }
                    continue;
                }
                Expr::Call(head, _) if matches!(t[head], Expr::Member(..)) => todo.push(head),
                Expr::Member(head, _) => todo.push(head),
                Expr::Let(parts, _) => {
                    for p in t.list(parts) {
                        let LetPart::Def(d) = t[p] else { continue };
                        todo.extend(t.list(t[d].fn_bounds).filter_map(|b| t[b].set));
                        if let Expr::Instance(i) = t[t[d].body] {
                            todo.extend(t[i].with.iter().map(|w| w.1));
                        }
                    }
                }
                _ => {}
            }
            t.parts(e, &mut |p| todo.push(p));
        }
        None
    }
}
