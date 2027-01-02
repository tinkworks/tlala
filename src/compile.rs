//! From modules and a config to a [`Program`]: every name is resolved, constants have their values, and an
//! operator is either copied to where it is used or a function of its own.
//!
//! An operator's arguments are worked out when they are first needed, as in TLC: an argument of an operator
//! that is copied is a [`Op::Lazy`], and a function's that fails is an error only where it is read.

#![expect(clippy::many_single_char_names, reason = "short names for the sets, functions and elements of short rules")]

use crate::ast::{
    Bound, Decl, Def, DefId, Expr, ExprId, Id, InstanceId, LetPart, LetPartId, List, ModuleId, Name, Stmt, Theorem, Tree, Unit,
};
use crate::config::{Config, Constant, Given};
use crate::eval::Worker;
use crate::lexer::{Span, Tok, small};
use crate::modules::{Builtin, Source, coded, find, in_code, in_order, names_changers, standard};
use crate::program::{Act, ActId, FairUse, Func, Lib, MAPPED, Named, Node, NodeId, Op, PassedOp, Program, Root, Start, StepFunc, Temporal};
use crate::recall;
use crate::value::{FALSE, Fault, Out, Sym, TRUE, Val, Values, fault, fault_in_config};
use crate::vars::Vars;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::{Mutex, OnceLock};

mod sure;

/// What a name stands for.
#[derive(Clone)]
enum Bind<'t> {
    /// A bound variable or a parameter: a node of the frame with this number.
    Node(u32, NodeId),
    /// A parameter of a function made of a recursive definition of the present state: that has the argument's value
    /// there, and nothing of its next one.
    Held(u32, NodeId),
    /// A parameter of a function that is given an operator at run time, or an argument that is a step.
    Passed(Rc<Passed>),
    /// An argument or a definition of a `LET`: its node, and what it is of, to read it in the next state.
    Lazy(u32, NodeId, Rc<Closure<'t>>),
    /// An operator to copy to where it is used.
    Op(Rc<Closure<'t>>),
    /// A `LET`'s operator or function that uses itself, and the function made of it.
    Recursive(Rc<Recursive<'t>>),
    /// The same in its own body.
    Itself(Rc<Made<'t>>),
    /// The same in the body of a step.
    Again(Rc<Again<'t>>),
    Var(u32),
    Const(Val),
    Builtin(Builtin),
    /// A variable of an instance that stands for an expression or for what another of them does, the number
    /// of its next value in an `ENABLED`, and the instance's context. In an `ENABLED` written there, `x'` is
    /// any value, not the expression's in the next state; in one written around the instance it is that.
    Mapped(u32, usize, Rc<Bind<'t>>),
    /// An operator of the language, given as an argument: `F(\cup)`.
    Symbol(Tok),
    Def(Rc<Global>),
    /// `I == INSTANCE M WITH ...`, and what unnamed instances have of the same name.
    Instance(Rc<[Part<'t>]>),
    /// What a config has in place of a definition: a name of the spec's module.
    Other(&'t str),
    /// What an instance has for a constant, where that is found only where it is used: the name that says it, and the
    /// context and the tree to find that in ([`Compiler::later`]).
    Later(&'t str, usize, usize),
    /// What a `LET` defines, before that is read.
    Unread,
}

/// The definitions of a `LET`, and of those around it, for [`Compiler::what_is_read_in`].
struct Lets {
    tree: usize,
    defs: Vec<DefId>,
    around: Option<Rc<Lets>>,
}

/// An expression to look at, by its context and tree, and the `LET`s around it.
type Reading = ((usize, usize, ExprId), Option<Rc<Lets>>);

/// The most contexts that [`Compiler::refuse_what_waits`] makes before it gives up on the spec.
const WALKED: usize = 4096;

/// Whether TLC can work a definition out before the first state, for [`Compiler::worked_out_early`].
enum Early {
    Works,
    Fails,
    Unsure,
}

/// Where TLC is when it works something out before the first state: at the definitions of the file's module, or at those of
/// the modules nested there.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Reader {
    file: usize,
    nested: bool,
    /// For what the spec's own module has by an `INSTANCE`, how many of its units may come before. What a file has
    /// that the spec extends isn't told apart so: [`Compiler::comes_first`] takes that as the spec reads it.
    unit: Option<usize>,
}

/// Whether TLC has worked a definition out by the time that something reads it, for [`Compiler::refuse_what_waits`].
enum Had {
    Yes,
    No,
    Maybe,
}

/// Where what a name is comes from, for [`Compiler::given`].
enum Said {
    /// What a `WITH` says, and the tree and the context that it is in.
    With(ExprId, usize, usize),
    /// The same name, in this context.
    Name(usize),
}

/// What an expression reads, for [`Compiler::what_is_read`].
enum Read {
    Nothing,
    /// A part of what can't be followed.
    Unknown,
    /// An `INSTANCE` in a `LET`.
    Instance,
    /// A constant or a variable, by where it is declared, and whether an instance that was gone into puts it there.
    /// `stopped`: of a module that is extended below where the walk stops, and what is put there isn't followed.
    Declared {
        site: (usize, u32),
        put_there: bool,
        stopped: bool,
    },
    /// A definition, whether it is an instance's copy, as in `I!Op`, and whether that instance has arguments, as in
    /// `I(1)!Op`. Last, for `I!Op`, the module with the first `INSTANCE` that leads to a copy, as [`Compiler::member`] has
    /// it, and [`Compiler::home`].
    Def(Rc<Global>, bool, bool, Option<(Option<ModuleAt>, Home)>),
}

/// Where SANY has `I!Op`, for [`Compiler::home`].
#[derive(Default)]
struct Home {
    /// The module that it is of.
    module: Option<ModuleAt>,
    /// Whether only that module has it: the `INSTANCE` there that leads to it is `LOCAL`.
    local: bool,
    /// Where that `INSTANCE` is among the module's units.
    unit: Option<usize>,
    /// Whether an unnamed `INSTANCE` on the way copied it.
    copied: bool,
    /// The unnamed `INSTANCE`s on the way that gave it itself, though their module has constants or variables, by that
    /// module and the context around: what those put in place doesn't reach it.
    passed: Vec<(ModuleAt, usize)>,
}

/// A definition of a module, in the context that says what the module's names are.
#[derive(Clone)]
struct Global {
    ctx: usize,
    tree: usize,
    def: DefId,
    /// The module whose `INSTANCE` made this copy of it, or nothing for the definition as it is written.
    owner: Option<ModuleAt>,
    /// For one that TLC works out before the first state, the context that it is read in if that fails: where it is used.
    /// Nothing if that is the same to it.
    otherwise: Option<usize>,
}

const AROUND: &str = "a value from around a `\\cdot` that reads variables can't be used in it yet";
const GIVEN: &str =
    "an argument that reads variables can't be given yet to an operator with a `\\cdot` or an `ENABLED` that is an argument itself";

/// Whether what is compiled is in an `ENABLED`, and the instances (by context) whose variables have values of their own
/// there, whatever they stand for: next values, in an `ENABLED` or the first action of a `\cdot`, and those of the state
/// in the middle, in its second action.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
struct Own {
    enabled: bool,
    next: Option<usize>,
    now: Option<usize>,
}

impl Own {
    /// Whether a variable of an instance may be given a value here.
    fn gives(self) -> bool {
        self.enabled || self.next.is_some()
    }
}

/// A part whose state isn't the one around it, or that is a function which is used in such a part.
struct Apart {
    id: u32,
    /// How many nodes there were before it.
    before: usize,
    /// Whether it has another state, and not only other next values.
    second: bool,
    frame: u32,
    /// The kept values from around it that are worked out again in it, and the slots that keep those.
    again: HashMap<NodeId, NodeId>,
    lets: Vec<u32>,
}

/// What a parameter stands for that has an operator, or a step, for its value: another one each time that the function is
/// called. Most operators are written out where they are used; this is for one that gives itself another than it was given.
struct Passed {
    frame: u32,
    node: NodeId,
    /// How many arguments it takes.
    arity: u32,
    /// The most that any that it stands for has.
    level: u8,
    primed: bool,
    enabled: Own,
}

/// What a function is made for whose operators are given at run time: the level of each parameter that is one, and
/// nothing for one that is a value.
type Levels = Vec<Option<u8>>;

/// What the function and the step made of a module's operator to pass depend on.
#[expect(clippy::struct_excessive_bools, reason = "each is something else that is compiled otherwise")]
#[derive(Clone, PartialEq, Eq, Hash)]
struct PassedAs {
    of: Key,
    otherwise: Option<usize>,
    arity: u32,
    level: u8,
    primed: bool,
    enabled: Own,
    init: bool,
    late: bool,
    composes: bool,
}

/// A `LET`'s operator or function that uses itself, or one of an instance that is in a `LET` or has arguments.
/// It becomes a function where it is used: another one for the next state, and for an `ENABLED` if it has primes.
struct Recursive<'t> {
    def: DefId,
    /// What is around it.
    scope: Scope<'t>,
    level: u8,
    /// Whether its name in its body is itself, and not what the config has in place of it.
    own: bool,
    /// Its parameters that are operators, by their places: `scope` has what they are.
    operators: Vec<(usize, &'t str)>,
    made: RefCell<Vec<Rc<Made<'t>>>>,
}

/// The function made of a [`Recursive`], or of a module's function that uses itself.
struct Made<'t> {
    func: u32,
    /// Its frame.
    frame: u32,
    /// What it captures; none while it is being made: then only its own frame can call it.
    captured: Option<Vec<NodeId>>,
    /// The frame that what it captures and its domain are nodes of.
    around: u32,
    /// The innermost part of a `\cdot` that those were worked out in: after it, they may be of its state.
    part: Option<u32>,
    /// For a function, the node of its domain.
    domain: Option<NodeId>,
    /// Whether it is of the next state.
    primed: bool,
    /// What its primes, and the variables of instances, are of.
    enabled: Own,
    level: u8,
    /// The places and names of its parameters that are operators: it is made for one of each.
    operators: Vec<(usize, String)>,
    /// If it is given its operators at run time instead.
    levels: Option<Levels>,
    /// What it was made of, without the operators; none for a module's function.
    of: Option<Rc<Recursive<'t>>>,
}

/// The name of a step that uses itself, in its body.
struct Again<'t> {
    /// Which of [`Program::step_funcs`].
    func: u32,
    frame: u32,
    enabled: Own,
    level: u8,
    /// The places and names of its parameters that are operators.
    operators: Vec<(usize, String)>,
    /// If it is given its operators, and arguments that are steps, at run time instead.
    levels: Option<Levels>,
    /// What it is where it isn't a step, or is one in another frame.
    of: Rc<Recursive<'t>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Body {
    Expr(ExprId),
    /// `f[x \in S] == ...`.
    Function(DefId),
    Instance(InstanceId),
}

struct Closure<'t> {
    params: Vec<(&'t str, u32)>,
    body: Body,
    scope: Scope<'t>,
}

/// One of the instances that share a name. SANY has the names `I!Op` of each, not `I`, and the first of two counts.
#[derive(Clone)]
struct Part<'t> {
    of: Rc<Closure<'t>>,
    /// Those of its names that none before it has, or nothing where it has them all.
    names: Option<Rc<HashSet<&'t str>>>,
    /// Whether it is from the module of an unnamed instance: any other definition may have its name.
    unnamed: bool,
    /// Whether only this module has it.
    local: bool,
    /// The module of the unnamed instance that it last came through, if any: what that one has is a copy.
    owner: Option<ModuleAt>,
    /// Whether it is of the module around.
    around: bool,
}

impl<'t> Bind<'t> {
    fn instance(of: Closure<'t>, local: bool) -> Self {
        Bind::Instance(Rc::new([Part { of: Rc::new(of), names: None, unnamed: false, local, owner: None, around: false }]))
    }
}

/// Where an expression is: the names around it, its module, and whether it is primed.
#[derive(Clone)]
struct Scope<'t> {
    names: Option<Rc<Local<'t>>>,
    ctx: usize,
    tree: usize,
    primed: bool,
}

struct Local<'t> {
    name: &'t str,
    bind: Bind<'t>,
    next: Option<Rc<Local<'t>>>,
}

impl<'t> Scope<'t> {
    fn with(&self, name: &'t str, bind: Bind<'t>) -> Self {
        Self { names: Some(Rc::new(Local { name, bind, next: self.names.clone() })), ..self.clone() }
    }

    fn primed(&self, primed: bool) -> Self {
        Self { primed, ..self.clone() }
    }

    /// What tells the names here from others: two scopes of one place that [`Compiler::level`] makes anew have
    /// the same.
    fn around(&self) -> Around<'t> {
        let (mut names, mut rest) = (Vec::new(), &self.names);
        while let Some(l) = rest {
            let plain = match &l.bind {
                Bind::Const(_) => true,
                // A `LET`'s: the place says which instance it is, and the names after it what is around that.
                Bind::Instance(parts) => match (parts.last().and_then(|p| p.of.scope.names.as_ref()), &l.next) {
                    (Some(a), Some(b)) => Rc::ptr_eq(a, b),
                    (None, None) => true,
                    _ => false,
                },
                _ => false,
            };
            if !plain {
                break;
            }
            names.push(l.name);
            rest = &l.next;
        }
        (names, rest.as_ref().map_or(std::ptr::null(), Rc::as_ptr))
    }
}

/// Where a part of a temporal formula is, for what is said of a quantifier there.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// The whole formula, a conjunct of it, or what a `=>` there leads to.
    Whole,
    /// What a `=>` there leads from.
    Before,
    Under(&'static str),
    Negated,
    /// In a choice between formulas.
    Among(&'static str),
}

/// What the formula under a quantifier of temporal logic is like.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    /// Shaped like a specification, which says what each variable is at first and after a step.
    Specification,
    /// It has the other quantifier in it.
    Alternates,
    Other,
}

/// The function being compiled.
struct Frame {
    id: u32,
    slots: u32,
    params: u32,
    /// Nodes of the frame around it, whose values it is called with.
    captured: Vec<NodeId>,
}

/// The slots after its parameters that a function keeps for what it captures.
const CAPTURED: u32 = 24;

const LEVEL_VARS: u8 = 1;
const PRIMES: u8 = 2;
const TEMPORAL: u8 = 4;
/// A prime under an `ENABLED`: of a parameter, it is still of the argument.
const ENABLED_PRIMES: u8 = 8;
/// It reads or sets a register (`TLCGet`, `TLCSet`): not the same each time, though it reads no variable. TLC can do neither
/// before the first state, so it is no constant.
const REGISTERS: u8 = 16;

/// Whether working out a part of `t` does what `does` says.
fn some_part(t: &Temporal, does: &impl Fn(Root) -> bool) -> bool {
    match t {
        Temporal::Holds(root, _) => does(*root),
        Temporal::Not(a) | Temporal::Always(a) | Temporal::Eventually(a) => some_part(a, does),
        Temporal::And(all) | Temporal::Or(all) => all.iter().any(|a| some_part(a, does)),
    }
}
/// It may say something else, or do something, each time that it is asked: a register, a random value, what prints.
/// What reads nothing else is still a constant, which TLC works out once.
const UNSTEADY: u8 = 32;
/// It has a `\cdot` in it, whose second action reads another state: an argument that reads variables is no one value there.
const COMPOSED: u8 = 64;
/// It has an `ENABLED` in it, which gives the variables next values of its own: an argument with primes is no one value there.
const ASKS: u8 = 128;
/// What a constant may have.
const STEADY: u8 = !(UNSTEADY | ASKS);

/// The most levels an operator is copied into another before it becomes a function.
const COPIES: usize = 5;
/// The most parts of an operator that is copied.
const SMALL: usize = 24;
/// The most levels of nesting that are compiled.
const DEEPEST: usize = 20_000;

type Key = (usize, usize, u32);

/// A module, by its tree and number.
type ModuleAt = (usize, u32);

/// What [`Compiler::reads`] has found so far.
#[derive(Default)]
struct Reads<'t> {
    seen: HashSet<(usize, usize, u32)>,
    all: HashMap<&'t str, bool>,
    /// The unit of the spec's module that it is asked for, if there is one.
    before: Option<usize>,
    /// The definitions that TLC has worked out before that, if they have a value.
    settled: Vec<Rc<Global>>,
}

/// Fails for `other` as [`Compiler::stands_here`] says.
fn reads_another<T>(other: &str) -> Out<T> {
    fault(format!(
        "`{other}`, which the config has in place of a definition, is used in an instance that has something else for what it reads: that can't be checked yet"
    ))
}

/// A module that a context sees, and the context that it has of it.
#[derive(Clone, Copy)]
struct Seen {
    module: ModuleAt,
    ctx: usize,
    /// It is only seen because it is around: one that is extended takes its place.
    around: bool,
}

/// The names around an instance that say nothing but that they are there, and where the others start.
type Around<'t> = (Vec<&'t str>, *const Local<'t>);

/// The levels of the definitions that one being worked out uses, until they are certain: definitions that
/// call each other are gone through again until none has more in it.
#[derive(Default)]
struct Leveling {
    /// What is found so far, never too much.
    found: HashMap<(Key, Option<bool>), u8>,
    /// The definitions reached in this round, and whether each is done.
    reached: HashMap<(Key, Option<bool>), bool>,
    /// Whether one was used before it was done.
    cyclic: bool,
    /// Whether this round found more than the one before.
    more: bool,
}

/// What a spec is compiled for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Pass {
    /// Only to see what is compiled in: what is worked out then prints, writes and runs nothing.
    Trial,
    /// To check a spec that changes no files.
    Steady,
    /// To check one that does, so that they are read each time.
    Changing,
}

struct Compiler<'t> {
    sources: &'t [Source],
    by_name: &'t HashMap<String, usize>,
    config: &'t Config,
    pass: Pass,
    p: Program,
    ctxs: Vec<HashMap<&'t str, Entry<'t>>>,
    /// Contexts made already: a module's own, and an instance's.
    modules: HashMap<(usize, u32), usize>,
    instances: HashMap<(usize, usize, u32), usize>,
    /// The same with no `WITH` put in place ([`Compiler::shared`]), and the contexts that are so.
    bare_instances: HashMap<(usize, usize, u32), usize>,
    bare: HashSet<usize>,
    /// Those made only to know a level, which are the same in each round of it: their definitions' levels
    /// are kept by the context. The scope is kept too, so that its names' addresses stay theirs.
    level_instances: HashMap<(Key, bool, Around<'t>), (usize, Scope<'t>)>,
    funcs: HashMap<(Key, bool, Own), u32>,
    /// The same for operators that are steps, or with `true` states of an `Init`.
    step_funcs: HashMap<(Key, bool, Own), u32>,
    /// What [`Compiler::is_moved`] found.
    moved_for: HashMap<(Key, usize), bool>,
    /// The numbers of the [`Op::Early`]s, by the definition and the context that it is read in if it fails.
    tried: HashMap<(Key, usize), u32>,
    /// The constant definitions: each is worked out once.
    constants: HashMap<Key, (Op, u32)>,
    /// The context of each standard module.
    standard: HashMap<&'t str, usize>,
    /// The names that are there where a nested module starts, by its tree and number.
    before: HashMap<(usize, u32), HashSet<&'t str>>,
    /// How many of the instances that share a name are there where a nested module starts: others come after them.
    before_parts: HashMap<(usize, u32), HashMap<&'t str, usize>>,
    /// Of each context, the modules that it is of, is written in and extends, each once.
    sees: HashMap<usize, Vec<Seen>>,
    /// The definitions that each module sees, by its tree and number.
    known: HashMap<(usize, u32), Rc<HashMap<&'t str, Known<'t>>>>,
    /// What the config has in place of a definition: a line that names no module.
    replaced: HashMap<Which<'t>, Bind<'t>>,
    /// What it has in place of what a definition says, in each copy of it too: a line that names a module,
    /// `Op <- [M]Other`.
    rewritten: HashMap<Which<'t>, Bind<'t>>,
    /// The definitions that a line which names a module is about and that others stand for: see [`Compiler::note_undone`].
    undone: HashSet<Which<'t>>,
    /// Of the context of a module that an instanced one extends, that of the instance.
    parts: HashMap<usize, usize>,
    /// The spec's module and those that it extends, by tree and number.
    root: HashSet<(usize, u32)>,
    /// The contexts of tlala's own modules ([`Source::own`]).
    ours: HashSet<usize>,
    /// The modules that an `INSTANCE` names, by tree and number.
    instanced: HashSet<(usize, u32)>,
    /// [`Instanced::moved`] of an instance and those around it, by its context.
    moved: HashMap<usize, HashSet<&'t str>>,
    /// The definitions that the config puts in place of others, by the instance where that was found to be right.
    right: HashSet<(usize, &'t str)>,
    /// The constant definitions that were passed over for that, as TLC has worked them out ([`Compiler::is_settled`]), with
    /// what reads each and where.
    settled: Vec<(Rc<Global>, &'t str, (u32, u32))>,
    /// The instances that aren't in a LET, by tree and number.
    outside: HashSet<(usize, u32)>,
    /// Contexts with names of a `LET` or arguments in them, which can't be used from another frame.
    inner: HashSet<usize>,
    /// What the primes, and the variables of instances, are of in what is compiled.
    enabled: Own,
    /// The variables, as bits, that the part of `Init` or `Next` before what is compiled gives a value.
    given: Option<Vars>,
    /// Those that it may give one: none stands for all, in the body of a step that uses itself.
    may: Option<Vars>,
    /// The actions of a `\cdot` that what is compiled is in, and the functions that use one.
    composing: Vec<Apart>,
    /// The contexts of instances.
    in_instance: HashSet<usize>,
    /// The statement of each instance's context, and where that is.
    origins: HashMap<usize, (InstanceId, Scope<'t>)>,
    /// The contexts made again with other constants and variables ([`Compiler::under`]), by the one that each is made
    /// of and the nested module where it ends.
    overridden: HashMap<(usize, Option<ModuleAt>), Vec<Overridden<'t>>>,
    /// What a context that [`Compiler::under`] made has for constants and variables that its module doesn't see
    /// ([`Compiler::unseen`]), by where they are declared.
    carried: HashMap<usize, HashMap<(usize, u32), Bind<'t>>>,
    /// Of each of those, the context that the first of them was made of.
    made_of: HashMap<usize, usize>,
    /// Of each of those, the context that it was made of.
    made_from: HashMap<usize, usize>,
    /// [`Compiler::around_itself`] of the definitions asked so far.
    around_itself: HashMap<Key, Option<usize>>,
    /// [`Compiler::is_by_itself`] of the definitions asked so far.
    by_itself: HashMap<Key, bool>,
    /// Of each copy that was asked for, [`Compiler::keeps_its_with`].
    keeps_its_with: HashMap<Key, bool>,
    /// The sources of the files in the order that TLC goes through their modules, the spec's last.
    file_order: Vec<usize>,
    /// The `LET`s around what [`Compiler::what_is_read_in`] is at.
    walk_lets: Option<Rc<Lets>>,
    /// The `LET`s around what an `INSTANCE` in one puts for a constant or a variable, by its tree.
    walk_puts: HashMap<(usize, u32), Rc<Lets>>,
    /// The contexts that it has made for instances, by what is around them and the `INSTANCE`.
    walk_instances: HashMap<(usize, usize, u32), usize>,
    /// The bodies of the definitions that the config asks for, and where each is read.
    asked_of: Vec<(ExprId, Scope<'t>)>,
    /// The declared names of each context, and of how many names they were found.
    declared: HashMap<usize, (usize, Vec<&'t str>)>,
    /// The module of each context in `parts`.
    part_modules: HashMap<usize, ModuleAt>,
    /// The contexts in `parts`, by that of their instance and their module.
    part_ctxs: HashMap<(usize, ModuleAt), usize>,
    /// Those that have something else than a variable in place of one of their own, or one variable for two.
    mapping: HashSet<usize>,
    /// Of each node, whether it may say something else, or do something, each time that it is worked out in one state.
    unsteady: Vec<bool>,
    /// How many definitions of a `LET` around an action had no value kept: as a condition the same may say something else.
    again: usize,
    /// The kept values that are unsteady and were used so far.
    valued: Vec<NodeId>,
    /// Whether names are looked up only for their level: then arguments stand for nothing.
    leveling: bool,
    /// Where the temporal formula that is compiled is, and whether it is of the specification.
    place: Place,
    in_specification: bool,
    /// The `w` of the specification's `[][N]_w`.
    subscripts: Vec<(ExprId, Scope<'t>)>,
    /// The numbers of definitions in [`Program::uses`].
    numbers: HashMap<Key, u32>,
    /// The body of `Next`, to know it where a fairness condition is of it.
    next: Option<(ExprId, usize, usize)>,
    /// Those that use themselves, of a context in `inner`.
    recursive: HashMap<Key, Rc<Recursive<'t>>>,
    /// The ones of these that a function is being made of.
    making: Vec<Key>,
    /// The functions and steps made of operators that are given operators, or steps, at run time.
    given_funcs: HashMap<(Key, bool, Own, Levels), u32>,
    given_steps: HashMap<(Key, bool, Own, Levels), u32>,
    /// Those whose body is being compiled so.
    given_in: Vec<Key>,
    /// The modules' operators that were passed, by number in [`Program::passed`]: one may pass itself on in its own body.
    passed_as: HashMap<PassedAs, u32>,
    /// Those of a context in `inner` whose body is being compiled to pass them.
    passing: Vec<PassedAs>,
    /// Whether what is compiled is an argument of an `Init`, to be worked out where it is used.
    late: bool,
    /// The slots of the arguments of the instances in the name being resolved, where the expression that uses it keeps them.
    instance_lets: Option<Vec<u32>>,
    levels: HashMap<(Key, Option<bool>), u8>,
    /// Whether levels are asked for as TLC has them before the first state, and then whether in a copy that an instance
    /// made: see [`Compiler::is_constant_level`].
    precomputing: Option<bool>,
    /// The levels being worked out.
    leveled: Leveling,
    copying: Vec<Key>,
    frames: Vec<Frame>,
    frame_ids: u32,
    at: (u32, u32),
    depth: usize,
    assumes: Vec<(ExprId, usize, usize)>,
    /// The constants that the config puts another name in place of, and the modules they are in.
    put_in: Vec<(&'t str, usize, usize)>,
}

impl Recursive<'_> {
    fn key(&self) -> Key {
        (self.scope.ctx, self.scope.tree, self.def.number().get())
    }
}

/// The level of what is in `scope`: where that is primed, a variable is its next value.
fn in_scope(level: u8, scope: &Scope) -> u8 {
    if scope.primed && level & LEVEL_VARS != 0 { level | PRIMES } else { level }
}

fn key(g: &Global) -> Key {
    (g.ctx, g.tree, g.def.number().get())
}

const ALTERNATES: &str = "`\\AA` and `\\EE` one inside the other can't be checked";

fn not_implication(q: &str) -> String {
    format!("{q} can only be checked over `A => C`, where `A` is shaped like a specification: this can't be checked")
}

const DECIMAL: &str = "decimal numbers can't be checked, and a spec can't have one, used or not";

/// Compiles the first module of `sources` as `config` says.
pub(crate) fn compile(sources: &[Source], by_name: &HashMap<String, usize>, config: &Config) -> Out<Program> {
    // TLC refuses these before it works anything out, where nothing uses them too.
    if let Some((n, e)) = sources.iter().enumerate().find_map(|(n, s)| Some((n, s.tree.decimal()?))) {
        let mut wrong = Fault::new(DECIMAL);
        wrong.at = Some((small(n), sources[n].tree.at(e)));
        return Err(wrong);
    }
    // What a file says may change only if something that changes files is used, and that is known once all is compiled.
    // An error in the trial that comes before any such use is one without it too.
    let changing = names_changers(sources, config) && compiled(sources, by_name, config, Pass::Trial).1.changes_files();
    let (done, mut p) = compiled(sources, by_name, config, if changing { Pass::Changing } else { Pass::Steady });
    done?;
    p.number_mapped();
    crate::inputs::remember(&mut p);
    p.note_kept();
    Ok(p)
}

/// The program as far as it was compiled, and the error that ended that, if one did.
#[expect(clippy::too_many_lines, reason = "a line for each field")]
fn compiled(sources: &[Source], by_name: &HashMap<String, usize>, config: &Config, pass: Pass) -> (Out<()>, Program) {
    let none = Root { id: 0, frame: 0 };
    let p = Program {
        values: crate::modules::values(sources, by_name, config),
        nodes: Vec::new(),
        places: Vec::new(),
        kids: Vec::new(),
        funcs: Vec::new(),
        step_funcs: Vec::new(),
        passed: Vec::new(),
        tests: HashMap::new(),
        acts: Vec::new(),
        apart: HashSet::new(),
        starts: HashMap::new(),
        coverage: config.coverage,
        defined: HashMap::new(),
        memos: Vec::new(),
        kept_as: Vec::new(),
        once: Vec::new(),
        early_fails: Vec::new(),
        by_itself: HashSet::new(),
        once_each: Vec::new(),
        ran: Mutex::default(),
        texts: Vec::new(),
        hidden: Vec::new(),
        vars: Vec::new(),
        mapped: 0,
        unused: Vec::new(),
        no_behavior: false,
        constants: Vec::new(),
        early: Vec::new(),
        may_run: config.may_run,
        assumes: Vec::new(),
        init: none,
        next: None,
        init_is: Default::default(),
        next_is: Default::default(),
        invariants: Vec::new(),
        first: Vec::new(),
        steps: Vec::new(),
        constraints: Vec::new(),
        action_constraints: Vec::new(),
        postconditions: Vec::new(),
        symmetry: Vec::new(),
        order: Vec::new(),
        view: None,
        alias: None,
        fairness: Vec::new(),
        fair: HashMap::new(),
        fair_uses: HashMap::new(),
        uses: HashMap::new(),
        temporal: Vec::new(),
    };
    let mut c = Compiler {
        sources,
        by_name,
        config,
        pass,
        p,
        ctxs: Vec::new(),
        modules: HashMap::new(),
        instances: HashMap::new(),
        bare_instances: HashMap::new(),
        bare: HashSet::new(),
        level_instances: HashMap::new(),
        funcs: HashMap::new(),
        step_funcs: HashMap::new(),
        moved_for: HashMap::new(),
        tried: HashMap::new(),
        constants: HashMap::new(),
        standard: HashMap::new(),
        before: HashMap::new(),
        before_parts: HashMap::new(),
        sees: HashMap::new(),
        known: HashMap::new(),
        replaced: HashMap::new(),
        rewritten: HashMap::new(),
        undone: HashSet::new(),
        parts: HashMap::new(),
        root: HashSet::new(),
        ours: HashSet::new(),
        instanced: HashSet::new(),
        moved: HashMap::new(),
        right: HashSet::new(),
        settled: Vec::new(),
        outside: HashSet::new(),
        inner: HashSet::new(),
        enabled: Own::default(),
        given: None,
        may: Some(Vars::default()),
        place: Place::Whole,
        in_specification: false,
        subscripts: Vec::new(),
        numbers: HashMap::new(),
        composing: Vec::new(),
        in_instance: HashSet::new(),
        origins: HashMap::new(),
        overridden: HashMap::new(),
        carried: HashMap::new(),
        made_of: HashMap::new(),
        made_from: HashMap::new(),
        around_itself: HashMap::new(),
        by_itself: HashMap::new(),
        keeps_its_with: HashMap::new(),
        declared: HashMap::new(),
        file_order: in_order(sources, by_name).into_iter().filter_map(|name| by_name.get(name).copied()).collect(),
        walk_lets: None,
        walk_puts: HashMap::new(),
        walk_instances: HashMap::new(),
        asked_of: Vec::new(),
        part_modules: HashMap::new(),
        part_ctxs: HashMap::new(),
        mapping: HashSet::new(),
        unsteady: Vec::new(),
        again: 0,
        valued: Vec::new(),
        leveling: false,
        next: None,
        recursive: HashMap::new(),
        making: Vec::new(),
        given_funcs: HashMap::new(),
        given_steps: HashMap::new(),
        given_in: Vec::new(),
        passed_as: HashMap::new(),
        passing: Vec::new(),
        late: false,
        instance_lets: None,
        levels: HashMap::new(),
        precomputing: None,
        leveled: Leveling::default(),
        copying: Vec::new(),
        frames: Vec::new(),
        frame_ids: 0,
        at: (0, 0),
        depth: 0,
        assumes: Vec::new(),
        put_in: Vec::new(),
    };
    let placed = |at: (u32, u32), mut e: Box<Fault>| {
        if e.line.is_none() {
            e.at.get_or_insert(at);
        }
        e
    };
    let mut done = c.all().map_err(|e| placed(c.at, e));
    // An error may come of a value that TLC doesn't have there: that is refused first.
    if done.is_err()
        && let Err(e) = c.settled_have_values()
    {
        done = Err(placed(c.at, e));
    }
    (done, c.p)
}

impl<'t> Compiler<'t> {
    /// Works out what has to be known to compile the rest.
    fn worker(&self) -> Worker {
        let mut w = Worker::new(&self.p);
        (w.quiet, w.again) = (self.pass == Pass::Trial, self.pass == Pass::Trial);
        w
    }

    fn tree(&self, tree: usize) -> &'t Tree {
        &self.sources[tree].tree
    }

    #[expect(clippy::too_many_lines, reason = "one part of the config after the other")]
    fn all(&mut self) -> Out<()> {
        let config = self.config;
        let main = self.tree(0);
        self.extended(0, main.main_module());
        for tree in 0..self.sources.len() {
            let t = self.tree(tree);
            let all: Vec<_> = t.instances().iter().filter_map(|i| self.module(i.module, tree)).collect();
            self.instanced.extend(all.into_iter().map(|(of, m)| (of, m.number().get())));
        }
        self.replace()?;
        let root = self.module_ctx(0, main.main_module())?;
        self.lines_count(root)?;
        self.lines_hold(root)?;
        let scope = Scope { names: None, ctx: root, tree: 0, primed: false };
        self.constants_first()?;
        for (e, ctx, tree) in std::mem::take(&mut self.assumes) {
            let scope = Scope { names: None, ctx, tree, primed: false };
            let root = self.root(|c| c.expr(e, &scope))?;
            self.p.assumes.push(root);
        }

        let mut init = Vec::new();
        let mut next = Vec::new();
        if let Some((name, line)) = &config.specification {
            if let Some((_, line)) = config.init.as_ref().or(config.next.as_ref()) {
                return fault_in_config(*line, "the config has both `SPECIFICATION` and `INIT` or `NEXT`");
            }
            let (body, at) = self.asked(name, *line, &scope)?;
            self.in_specification = true;
            self.for_line(*line, |c| c.split_spec(body, &at, false, &mut init, &mut next))?;
            if next.is_empty() {
                return fault_in_config(*line, format!("`{name}` has no `[][Next]_v`: it says nothing about a step"));
            }
            self.all_in_subscript()?;
            self.in_specification = false;
        } else if config.init.is_none() && config.next.is_none() && config.invariants.is_empty() && config.properties.is_empty() {
            // Only the assumptions are checked.
            self.p.no_behavior = true;
        } else {
            let (Some((i, il)), Some((n, nl))) = (&config.init, &config.next) else {
                // No line is wrong: the first that asks for a behavior is where one is missed.
                let asks = config.init.iter().chain(&config.next).chain(&config.invariants).chain(&config.properties);
                let line = asks.map(|a| a.1).min().unwrap_or(1);
                return fault_in_config(line, "the config has no `SPECIFICATION`, and not both `INIT` and `NEXT`");
            };
            init.push(self.asked(i, *il, &scope)?);
            next.push(self.asked(n, *nl, &scope)?);
        }
        // The line that the first state and the steps are from.
        let from = config.specification.as_ref().or(config.init.as_ref()).map_or(1, |s| s.1);
        if init.is_empty() && !self.p.no_behavior {
            return fault_in_config(from, "the specification says nothing about the first state");
        }
        if next.len() > 1 {
            return fault_in_config(from, "the specification has two `[][Next]_v`: tlala reads one");
        }
        for (e, s) in &init {
            if self.config.init.is_some() && self.level(*e, s)? & STEADY == 0 {
                return fault_in_config(from, "the first state follows from an `INIT` that has no variable in it: TLC refuses that");
            }
            self.for_line(from, |c| c.holds_or_varies("the specification, whose first state", *e, s))?;
        }
        self.given = Some(Vars::default());
        self.p.init = self.root(|c| c.one_by_one(&init, true))?;
        if let Some((e, s)) = init.first() {
            let start = self.start(*e, s.tree);
            let t = self.tree(s.tree);
            let def = match (&config.init, t[*e]) {
                (Some((name, line)), _) => Some(self.asked_for(name, *line, &scope)?),
                // Several conjuncts of the specification are the predicate together.
                (None, Expr::Name(_) | Expr::Member(..) | Expr::Call(..)) if init.len() == 1 => {
                    let head = if let Expr::Call(head, _) = t[*e] { head } else { *e };
                    if let Bind::Def(g) = self.resolve(head, s)? { Some(g) } else { None }
                }
                _ => None,
            };
            self.p.init_is = match def {
                Some(g) => {
                    let (t, def) = (self.tree(g.tree), &self.tree(g.tree)[g.def]);
                    (t.name(def.name).to_owned(), (crate::lexer::small(g.tree), def.at))
                }
                None => ("the initial predicate".to_owned(), (start.tree, start.from)),
            };
        }
        if let Some((e, s)) = next.first() {
            let start = self.start(*e, s.tree);
            self.p.next_is = ("a step of Next".to_owned(), (start.tree, start.from));
            self.next = Some(self.behind(*e, s)?);
            let named = match &config.next {
                Some((name, line)) => Some(self.asked_for(name, *line, &scope)?),
                None => None,
            };
            self.p.next = Some(self.root(|c| {
                let act = c.act_in(*e, s, false, true, Some(Vec::new()))?;
                Ok(named.map_or(act, |g| c.named_act(&g, Vec::new(), act, true)))
            })?);
        }

        self.given = None;
        let each = |c: &mut Self, names: &'t [(String, usize)]| -> Out<Vec<Named>> {
            let one = |(name, line): &'t (String, usize)| {
                let (e, at) = c.asked(name, *line, &scope)?;
                c.for_line(*line, |c| c.holds_or_varies(&format!("`{name}`"), e, &at))?;
                Ok((name.clone(), c.checked(name, *line, &scope)?))
            };
            names.iter().map(one).collect()
        };
        self.p.invariants = each(self, &config.invariants)?;
        self.p.constraints = each(self, &config.constraints)?;
        self.p.action_constraints = each(self, &config.action_constraints)?;
        for (name, line) in &config.properties {
            let (body, at) = self.asked(name, *line, &scope)?;
            self.for_line(*line, |c| c.split_property(name, body, &at))?;
        }
        let one = |c: &mut Self, name: &'t Option<(String, usize)>| -> Out<Option<Named>> {
            let Some((name, line)) = name else { return Ok(None) };
            Ok(Some((name.clone(), c.checked(name, *line, &scope)?)))
        };
        // One state for all that are the same but for names says too little of a behavior's loops.
        if let Some((name, line)) = &config.symmetry
            && self.p.temporal.is_empty()
            && self.p.hidden.is_empty()
        {
            let set = self.checked(name, *line, &scope)?;
            self.p.symmetry = self.for_line(*line, |c| c.symmetry(name, set))?;
        }
        if let Some((name, line)) = &config.view {
            self.for_line(*line, |c| c.view_shows_all(name))?;
            let (view, at) = self.asked(name, *line, &scope)?;
            let literal = matches!(self.tree(at.tree)[view], Expr::Num(_) | Expr::Str(_));
            if !literal && self.level(view, &at)? & STEADY == 0 {
                return fault_in_config(*line, format!("the `VIEW` `{name}` has no variable in it: TLC refuses that"));
            }
        }
        self.p.view = one(self, &config.view)?;
        self.p.alias = one(self, &config.alias)?;
        self.order_variables()?;
        self.postconditions(&scope)?;
        self.settled_have_values()?;
        self.refuse_what_waits()
    }

    /// Notes TLC's order of the variables where that matters: it takes the view of the least of the states that are the same but
    /// for the names, and which that is depends on it.
    fn order_variables(&mut self) -> Out<()> {
        if self.p.view.is_some() && !self.p.symmetry.is_empty() {
            self.p.order = if let [_] = self.p.vars[..] {
                vec![0]
            } else {
                let names = crate::order::of_variables(self.sources, self.by_name)?;
                names.iter().filter_map(|n| self.p.vars.iter().position(|v| v == n)).map(crate::lexer::small).collect()
            };
            if self.p.order.len() != self.p.vars.len() {
                return fault(
                    "tlala doesn't know TLC's order of all variables, which a `VIEW` with a `SYMMETRY` needs: this is a bug in tlala",
                );
            }
        }
        Ok(())
    }

    fn postconditions(&mut self, scope: &Scope<'t>) -> Out<()> {
        for (name, line) in &self.config.postconditions {
            // TLC says nothing of it then, and that it found no error.
            if self.p.no_behavior {
                return fault_in_config(*line, format!("this has the `POSTCONDITION` `{name}`, and no behavior to check it after"));
            }
            let root = self.checked(name, *line, scope)?;
            self.p.postconditions.push((name.clone(), root));
        }
        let live = self.p.fairness.iter().chain(self.p.temporal.iter().map(|t| &t.1));
        // Without a temporal property nothing asks the fairness.
        if self.p.temporal.is_empty() {
            return Ok(());
        }
        let any = |does: &dyn Fn(Root) -> bool| live.clone().any(|t| some_part(t, &does));
        if self.p.goes_outside() {
            if self.p.view.is_some() {
                return fault(
                    "a temporal property and a `VIEW` in a spec that writes files or runs programs can't be checked: its steps are worked out twice",
                );
            }
            if any(&|root| recall::goes_outside(&self.p, root)) {
                return fault(
                    "a temporal property or fairness that writes files, runs programs, or reads what those may change, can't be checked: when TLC asks one, and how often, isn't said",
                );
            }
        }
        if self.p.sets_registers() && any(&|root| recall::sets_registers(&self.p, root)) {
            return fault(
                "`TLCSet` in a temporal property or the fairness can't be checked: how often TLC does it depends on the steps that it compares",
            );
        }
        Ok(())
    }

    /// Fails where `e` has no variable in it and isn't true, as TLC does: a constraint that no state is within leaves
    /// nothing to check.
    fn holds_or_varies(&mut self, what: &str, e: ExprId, scope: &Scope<'t>) -> Out<()> {
        if self.level(e, scope)? & STEADY == 0 {
            let root = self.root(|c| c.expr(e, scope))?;
            let mut w = self.worker();
            // One that has no value fails when a state asks for it, if there is one.
            if let Ok(v) = self.p.value(&mut w, root)
                && v != TRUE
            {
                return fault(format!("{what} is {} whatever the state", self.p.values.show(v)));
            }
        }
        Ok(())
    }

    /// Every way to rename model values that the functions in a `SYMMETRY` set make together.
    fn symmetry(&mut self, name: &str, set: Root) -> Out<Vec<Vec<(Val, Val)>>> {
        let set = self.p.value(&mut self.worker(), set)?;
        let vals = &self.p.values;
        let mut of: Vec<Vec<(Val, Val)>> = Vec::new();
        for &f in vals.elems(set)? {
            let Some(dom) = vals.domain_of(f)? else {
                return fault(format!("`{name}` holds {}, which isn't a function", vals.show(f)));
            };
            of.push(vals.elems(dom)?.iter().map(|&x| Ok((x, vals.apply(f, x)?))).collect::<Out<_>>()?);
        }
        let to = |f: &[(Val, Val)], x: Val| f.iter().find(|p| p.0 == x).map_or(x, |p| p.1);
        let mut all: Vec<Val> = of.iter().flatten().map(|p| p.0).collect();
        all.sort_unstable_by_key(|v| v.0);
        all.dedup();
        let tidy = |f: &dyn Fn(Val) -> Val| all.iter().map(|&x| (x, f(x))).filter(|(x, y)| x != y).collect::<Vec<_>>();
        let of: Vec<_> = of.iter().map(|f| tidy(&|x| to(f, x))).collect();
        let mut group: Vec<Vec<(Val, Val)>> = vec![Vec::new()];
        let mut at = 0;
        while at < group.len() {
            for f in &of {
                let both = tidy(&|x| to(f, to(&group[at], x)));
                if !group.contains(&both) {
                    group.push(both);
                }
            }
            at += 1;
            if group.len() > 5040 {
                return fault(format!("`{name}` makes more than 5040 permutations: that is slower than none"));
            }
        }
        // The first is the one that changes nothing.
        group.remove(0);
        Ok(group)
    }

    /// The expression behind the names that `e` may be of definitions without parameters.
    fn behind(&mut self, e: ExprId, scope: &Scope<'t>) -> Out<(ExprId, usize, usize)> {
        let t = self.tree(scope.tree);
        if let Expr::Name(_) | Expr::Member(..) = t[e]
            && let Bind::Def(g) = self.resolve(e, scope)?
        {
            let def = &self.tree(g.tree)[g.def];
            if def.params.is_empty() && def.fn_bounds.is_empty() {
                return self.behind(def.body, &Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false });
            }
        }
        Ok((e, scope.ctx, scope.tree))
    }

    /// The body of a definition without parameters that the config names, and where it is.
    fn asked(&mut self, name: &'t str, line: usize, scope: &Scope<'t>) -> Out<(ExprId, Scope<'t>)> {
        let g = self.asked_for(name, line, scope)?;
        let body = self.tree(g.tree)[g.def].body;
        let at = Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false };
        self.asked_of.push((body, at.clone()));
        Ok((body, at))
    }

    /// The same definition itself.
    fn asked_for(&mut self, name: &'t str, line: usize, scope: &Scope<'t>) -> Out<Rc<Global>> {
        // As in TLC, a line that names a module says nothing of what the config asks for.
        let own = |name: &str| self.ctxs[scope.ctx].get(name).map(|n| (&n.own, n.bind.clone()));
        let bind = match own(name) {
            Some((_, Bind::Other(other))) if self.config.constants.iter().any(|(n, c, _)| n == name && precedence(c) == (true, true)) => {
                own(other).map(|o| o.0.clone())
            }
            Some((own, Bind::Other(_))) => Some(own.clone()),
            Some((_, bind)) => Some(bind),
            None => None,
        };
        match bind {
            Some(Bind::Def(g)) => {
                let def = &self.tree(g.tree)[g.def];
                if def.params.is_empty() && def.fn_bounds.is_empty() {
                    return Ok(g);
                }
                fault_in_config(line, format!("this names `{name}`, which takes arguments"))
            }
            _ => fault_in_config(line, format!("this names `{name}`, which the spec doesn't define")),
        }
    }

    fn checked(&mut self, name: &'t str, line: usize, scope: &Scope<'t>) -> Out<Root> {
        let (body, at) = self.asked(name, line, scope)?;
        if self.level(body, &at)? & TEMPORAL != 0 {
            return fault_in_config(line, format!("this names `{name}`, a temporal formula: that can only be a `PROPERTY`"));
        }
        self.for_line(line, |c| c.root(|c| c.expr(body, &at)))
    }

    /// Does `f` for the config's line `line`. An error that has no place in a module, and that `f` came to none for, is there.
    fn for_line<T>(&mut self, line: usize, f: impl FnOnce(&mut Self) -> Out<T>) -> Out<T> {
        let before = self.at;
        f(self).map_err(|mut e| {
            if e.at.is_none() && self.at == before {
                e.line.get_or_insert(line);
            }
            e
        })
    }

    // Modules.

    /// The names that module `module` of `tree` has, with the constants the config gives it.
    fn module_ctx(&mut self, tree: usize, module: ModuleId) -> Out<usize> {
        let at = (tree, module.number().get());
        if let Some(&ctx) = self.modules.get(&at) {
            return Ok(ctx);
        }
        let ctx = self.ctxs.len();
        self.ctxs.push(HashMap::new());
        self.modules.insert(at, ctx);
        self.fill(ctx, tree, module, None)?;
        Ok(ctx)
    }

    /// Finds the module that `tree` names at `name`: a nested one, or a file's.
    fn module(&self, name: Span, tree: usize) -> Option<(usize, ModuleId)> {
        find(self.sources, self.by_name, tree, self.tree(tree).text(name), name.from)
    }

    /// The definitions that module `module` of `tree` sees, and which of them are the same, as SANY has it: a
    /// module extended or instanced twice has them once, and where two have one name, the first is it.
    fn known(&mut self, tree: usize, module: ModuleId) -> Rc<HashMap<&'t str, Known<'t>>> {
        let at = (tree, module.number().get());
        if let Some(known) = self.known.get(&at) {
            return known.clone();
        }
        // For a module that uses itself, which is refused elsewhere.
        self.known.insert(at, Rc::default());
        let t = self.tree(tree);
        let m = &t[module];
        let free = !self.declares(tree, module, &mut HashSet::new());
        let mut all: HashMap<&'t str, Known<'t>> = HashMap::new();
        for &extended in &m.extends {
            for (&name, k) in self.known_in(extended, tree).0.iter().filter(|(_, k)| !k.local) {
                all.entry(name).or_insert_with(|| k.clone());
            }
        }
        for unit in &m.units {
            match unit {
                Unit::Def(d) if !matches!(t[t[*d].body], Expr::Instance(_)) => {
                    let id = Which::Def(tree, d.number().get());
                    all.entry(t.name(t[*d].name)).or_insert_with(|| Known { id, says: vec![id], local: t[*d].local, free });
                }
                Unit::Instance { instance, local } => {
                    let (of, of_free) = self.known_in(t[*instance].module, tree);
                    for (&name, k) in of.iter().filter(|(_, k)| !k.local) {
                        let id = Which::Copy(at.0, at.1, name);
                        all.entry(name).or_insert_with(|| match (of_free || k.free, *local) {
                            (true, false) => k.clone(),
                            (true, true) => Known { id, local: true, ..k.clone() },
                            // With what the instance says of the constants and variables around it.
                            (false, local) => Known { id, says: std::iter::once(id).chain(k.says.iter().copied()).collect(), local, free },
                        });
                    }
                }
                _ => {}
            }
        }
        let all = Rc::new(all);
        self.known.insert(at, all.clone());
        all
    }

    /// [`Compiler::known`] of a standard module.
    fn known_standard(name: &str) -> Option<Rc<HashMap<&'t str, Known<'t>>>> {
        let all = standard(name)?.iter().copied().flatten().map(|&(op, _)| {
            let id = Which::Standard(op);
            (op, Known { id, says: vec![id], local: false, free: true })
        });
        Some(Rc::new(all.collect()))
    }

    /// [`Compiler::known`] of the module that `tree` names at `name`, and whether it has no constant or variable.
    fn known_in(&mut self, name: Span, tree: usize) -> (Rc<HashMap<&'t str, Known<'t>>>, bool) {
        let text = self.tree(tree).text(name);
        if self.sources[tree].standard(text, name.from).is_some()
            && let Some(known) = Self::known_standard(text)
        {
            return (known, true);
        }
        let Some((tree, module)) = self.module(name, tree) else { return (Rc::default(), true) };
        (self.known(tree, module), !self.declares(tree, module, &mut HashSet::new()))
    }

    /// Whether the module or one it extends has a constant or a variable.
    fn declares(&self, tree: usize, module: ModuleId, seen: &mut HashSet<(usize, u32)>) -> bool {
        if !seen.insert((tree, module.number().get())) {
            return false;
        }
        let t = self.tree(tree);
        let m = &t[module];
        m.units.iter().any(|u| matches!(u, Unit::Constants(_) | Unit::Variables(_)))
            || m.extends.iter().any(|&e| self.module(e, tree).is_some_and(|(tree, m)| self.declares(tree, m, seen)))
    }

    /// The constants and variables of the module that an `INSTANCE` in a `LET` gives nothing, and that `ctx` doesn't have:
    /// each is then what has its name around it there, in the `LET` say.
    fn unsaid(&self, i: InstanceId, tree: usize, ctx: usize) -> Vec<&'t str> {
        let t = self.tree(tree);
        let (mut all, mut seen) = (Vec::new(), HashSet::new());
        let mut todo: Vec<_> = self.module(t[i].module, tree).into_iter().collect();
        while let Some((tree, module)) = todo.pop() {
            if !seen.insert((tree, module.number().get())) {
                continue;
            }
            let t = self.tree(tree);
            for unit in &t[module].units {
                match unit {
                    Unit::Constants(decls) => all.extend(decls.iter().map(|d| t.name(d.name))),
                    Unit::Variables(names) => all.extend(names.iter().map(|&v| t.text(v))),
                    _ => {}
                }
            }
            todo.extend(t[module].extends.iter().filter_map(|&e| self.module(e, tree)));
        }
        all.retain(|n| !t[i].with.iter().any(|&(w, _)| t.name(w) == *n) && !self.ctxs[ctx].contains_key(n));
        all
    }

    /// What the config has in place of the constants, which TLC works out before the first state.
    fn constants_first(&mut self) -> Out<()> {
        for (name, ctx, tree) in std::mem::take(&mut self.put_in) {
            let scope = Scope { names: None, ctx, tree, primed: false };
            let line = self.config.constants.iter().rfind(|(n, c, _)| n == name && precedence(c).0).map_or(1, |l| l.2);
            let root = self.for_line(line, |c| {
                let Some(bind) = c.find(name, &scope)? else {
                    let why = || format!("the config has something in place of the constant `{name}` that the spec doesn't define");
                    return fault(c.fails(name, &scope).unwrap_or_else(why));
                };
                c.root(|c| c.used(&bind, &[], &scope))
            })?;
            self.p.constants.push(root);
        }
        Ok(())
    }

    /// Fails where a line of the config replaces what isn't there.
    fn lines_count(&mut self, root: usize) -> Out<()> {
        for (name, c, line) in &self.config.constants {
            let (Constant::Is { module, .. } | Constant::Value { module, .. }) = c;
            let known = match module {
                None => {
                    self.ctxs[root].get(name.as_str()).is_some_and(|n| n.of == Of::Declared && !matches!(n.bind, Bind::Var(_)))
                        || self.lines_of(None, name).is_some()
                }
                Some(m) => self.lines_of(Some(m), name).is_some(),
            };
            match (c, module) {
                _ if known => {}
                (Constant::Is { .. }, None) => {
                    return fault_in_config(*line, format!("this replaces `{name}`, which the spec's module doesn't have"));
                }
                (Constant::Is { .. }, Some(m)) => {
                    return fault_in_config(*line, format!("this replaces `{name}` of the module `{m}`, which the spec doesn't have"));
                }
                _ => self.p.unused.push((name.clone(), *line)),
            }
        }
        Ok(())
    }

    /// Whether a later line of the config is about the same name of the same module as this one, both with `<-`: TLC
    /// doesn't look at this one then.
    fn is_repeated(&self, at: usize) -> bool {
        let all = &self.config.constants;
        let Constant::Is { module: of, .. } = &all[at].1 else { return false };
        all[at + 1..].iter().any(|(n, c, _)| *n == all[at].0 && matches!(c, Constant::Is { module, .. } if module == of))
    }

    /// Fails where a line `A <- B` of the config is one that TLC refuses, whether or not `A` is used.
    fn lines_hold(&mut self, root: usize) -> Out<()> {
        let config = self.config;
        let is = |of: Option<&str>, name: &str| {
            let same =
                |(n, c, _): &&(String, Constant, usize)| n == name && matches!(c, Constant::Is { module, .. } if module.as_deref() == of);
            config.constants.iter().any(|l| same(&l))
        };
        for (at, (name, c, line)) in config.constants.iter().enumerate() {
            let Constant::Is { module, name: other } = c else { continue };
            if self.is_repeated(at) {
                continue;
            }
            let module = module.as_deref();
            let wrong = |why: &str| fault_in_config(*line, format!("this has `{other}` in place of `{name}`, {why}"));
            if is(module, other) {
                return wrong(&format!("and another line has something in place of `{other}`"));
            }
            let Some(by) = self.ctxs[root].get(other.as_str()).filter(|n| !n.of.is_around()).cloned() else {
                return fault_in_config(*line, undefined_in_place(other, name));
            };
            let takes = match self.written(other) {
                Some(Bind::Def(g)) => Some(self.tree(g.tree)[g.def].params.len()),
                Some(Bind::Const(_) | Bind::Builtin(_)) => None,
                Some(b) if by.of == Of::Declared && !matches!(b, Bind::Var(_)) => None,
                _ => return wrong("which isn't a definition"),
            };
            let of = self.lines_of(module, name).map(|(_, says)| says);
            let declared = self.ctxs[root].get(name.as_str()).filter(|n| n.of == Of::Declared && module.is_none()).and_then(|n| n.site);
            let wants = match (declared, of) {
                (Some(site), _) => self.declared_at(site).map(|d| d.arity as usize),
                (None, Some(Which::Def(tree, n))) => self.def_by(tree, n).map(|d| d.params.len()),
                (None, Some(Which::Standard("Nat" | "Int" | "Real" | "Infinity" | "STRING" | "BOOLEAN" | "Any"))) => Some(0),
                _ => None,
            };
            if let (Some(takes), Some(wants)) = (takes, wants)
                && takes != wants
            {
                return wrong("which takes another number of arguments");
            }
        }
        Ok(())
    }

    fn declared_at(&self, (tree, at): (usize, u32)) -> Option<&'t Decl> {
        let units = self.tree(tree).modules().iter().flat_map(|m| &m.units);
        let mut all = units.filter_map(|u| if let Unit::Constants(all) = u { Some(all) } else { None }).flatten();
        all.find(|d| place_of(d) == at)
    }

    fn def_by(&self, tree: usize, number: u32) -> Option<&'t Def> {
        let t = self.tree(tree);
        let mut units = t.modules().iter().flat_map(|m| &m.units);
        units.find_map(|u| if let Unit::Def(d) = u { (d.number().get() == number).then(|| &t[*d]) } else { None })
    }

    /// Notes the module and those it extends in [`Compiler::root`].
    fn extended(&mut self, tree: usize, module: ModuleId) {
        if self.root.insert((tree, module.number().get())) {
            let t = self.tree(tree);
            let all: Vec<_> = t[module].extends.iter().filter_map(|&e| self.module(e, tree)).collect();
            for (tree, m) in all {
                self.extended(tree, m);
            }
        }
    }

    /// The constants and variables that `e` may read, by name, and whether each is a variable; `!` for what isn't
    /// followed, a part of an instance. What is in `walk.settled` is not gone into.
    fn reads(&mut self, e: ExprId, tree: usize, ctx: usize, walk: &mut Reads<'t>) {
        let t = self.tree(tree);
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            if !walk.seen.insert((ctx, tree, e.number().get())) {
                continue;
            }
            t.parts(e, &mut |p| todo.push(p));
            let name = match t[e] {
                Expr::Name(_) => t.word(e),
                Expr::Call(head, _) => {
                    todo.push(head);
                    continue;
                }
                Expr::Member(..) | Expr::Instance(_) => {
                    walk.all.insert("!", true);
                    continue;
                }
                Expr::Let(parts, _) => {
                    todo.extend(t.let_defs(parts).flat_map(|d| t.inside(d)));
                    continue;
                }
                ref e => match symbol(e) {
                    Some(op) => op,
                    None => continue,
                },
            };
            let from = match self.given(name, ctx) {
                Said::With(e, tree, ctx) => {
                    self.reads(e, tree, ctx, walk);
                    continue;
                }
                Said::Name(from) => from,
            };
            let bind = self.within(from, name).cloned();
            match bind.as_ref().and_then(|b| self.standing(b)).as_ref() {
                Some(Bind::Def(g)) => {
                    if matches!(bind, Some(Bind::Def(_)))
                        && self.ctxs[from].get(name).is_some_and(|n| n.site.is_none() && !n.undone)
                        && walk.before.is_some_and(|unit| self.is_settled(g, unit))
                    {
                        walk.settled.push(g.clone());
                        continue;
                    }
                    // A constant that the config has a definition for: an instance may have something else for it.
                    let declared = self.ctxs[from].get(name).is_some_and(|n| n.site.is_some());
                    if declared && bind.as_ref().is_some_and(|b| self.is_same(name, b)) {
                        walk.all.entry(name).or_insert(false);
                    }
                    let t = self.tree(g.tree);
                    for e in t.inside(g.def) {
                        self.reads(e, g.tree, g.ctx, walk);
                    }
                }
                Some(Bind::Var(_) | Bind::Mapped(..)) => _ = walk.all.insert(name, true),
                Some(Bind::Instance(_) | Bind::Other(_)) => _ = walk.all.insert("!", true),
                None | Some(Bind::Builtin(_)) => {}
                Some(_) => _ = walk.all.entry(name).or_insert(false),
            }
        }
    }

    /// The unit of the spec's module that has the `INSTANCE` which `ctx` is of, or the outermost one around it. None where one
    /// of them is written in another file: TLC may work out what uses it with that file, before it comes to the spec's module.
    fn unit_around(&self, mut ctx: usize) -> Option<usize> {
        let mut outermost = None;
        while let Some((i, scope)) = self.origins.get(&self.made_of(self.instance_of(ctx))) {
            if scope.tree != 0 {
                return None;
            }
            outermost = Some(*i);
            ctx = scope.ctx;
        }
        let (of, unit) = self.unit_with(outermost?, 0)?;
        (of == (0, self.tree(0).main_module().number().get())).then_some(unit)
    }

    /// Whether TLC has worked `g` out, with what the spec has, before it comes to the unit `unit` of the spec's module: a
    /// constant definition without arguments of a module that the spec extends, or of the spec's own before that unit. It
    /// fails at one without a value: [`Compiler::settled_have_values`].
    fn is_settled(&mut self, g: &Global, unit: usize) -> bool {
        let t = self.tree(g.tree);
        let main = t.main_module();
        let at = (g.tree, main.number().get());
        let here = g.owner.is_none() && !self.origins.contains_key(&self.made_of(self.instance_of(g.ctx)));
        if !here || !t[g.def].params.is_empty() || !self.root.contains(&at) || self.is_instanced(at) {
            return false;
        }
        let Some(own) = t[main].units.iter().position(|u| matches!(u, Unit::Def(d) if *d == g.def)) else { return false };
        // What may say something else each time isn't worked out here.
        (g.tree != 0 || own < unit) && self.early_level(g).is_ok_and(|level| level == 0)
    }

    /// Whether a line `A <- B` of the config has a `B` that reads a part of an instance. TLC works `B` out where it comes to
    /// `A`, which may be before what the instance was taken to come after.
    fn a_line_reads_an_instance(&mut self) -> bool {
        let config = self.config;
        config.constants.iter().any(|(_, c, _)| {
            let Constant::Is { name, .. } = c else { return false };
            match self.stands_for(name).cloned() {
                Some(Bind::Def(g)) => {
                    let mut walk = Reads::default();
                    for e in self.tree(g.tree).inside(g.def) {
                        self.reads(e, g.tree, g.ctx, &mut walk);
                    }
                    // What an unnamed one gives is a definition like any other, but of the instance's context.
                    let of_instance = |&(ctx, ..): &(usize, usize, u32)| self.origins.contains_key(&self.made_of(self.instance_of(ctx)));
                    walk.all.contains_key("!") || walk.seen.iter().any(of_instance)
                }
                Some(Bind::Instance(_)) => true,
                _ => false,
            }
        })
    }

    /// Fails where a definition of [`Compiler::settled`] has no value: TLC then has it as it is where it is used. So it does
    /// where TLC may come to the instance first, through the config. It is asked only when all is compiled, as evaluating it
    /// takes whole functions.
    fn settled_have_values(&mut self) -> Out<()> {
        if let Some(&(_, other, at)) = self.settled.first()
            && self.a_line_reads_an_instance()
        {
            self.at = at;
            return reads_another(other);
        }
        let mut had = HashSet::new();
        for (g, other, at) in std::mem::take(&mut self.settled) {
            if !had.insert(key(&g)) {
                continue;
            }
            let scope = Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false };
            let value = self.root(|c| c.def_used(&g, &[], &scope)).and_then(|root| self.p.value(&mut self.worker(), root));
            if value.is_err() {
                self.at = at;
                return reads_another(other);
            }
        }
        Ok(())
    }

    /// Where what `name` is in `ctx` comes from: for a constant or a variable of an instance, what its `WITH` says, or else
    /// the same name around it, and so on outwards. The value alone doesn't tell: it may be worked out already.
    fn given(&self, name: &str, mut ctx: usize) -> Said {
        while let Some(site) = self.ctxs[ctx].get(name).and_then(|n| n.site) {
            let of = self.made_of(self.instance_of(ctx));
            let Some((i, scope)) = self.origins.get(&of) else { break };
            let t = self.tree(scope.tree);
            if self.bare.contains(&of) {
                // No `WITH` is put in place there, and another constant of the same name is another one.
                if self.ctxs[scope.ctx].get(name).is_none_or(|n| n.site != Some(site)) {
                    break;
                }
            } else if let Some(&(_, e)) = t[*i].with.iter().find(|&&(n, _)| t.name(n) == name) {
                return Said::With(e, scope.tree, scope.ctx);
            }
            ctx = scope.ctx;
        }
        Said::Name(ctx)
    }

    /// Whether what an instance has for a constant or a variable is what the spec's module has.
    fn is_same(&self, name: &str, bind: &Bind<'t>) -> bool {
        let Some(root) = self.ctxs[0].get(name).and_then(|n| self.standing(&n.bind)) else { return false };
        self.standing(bind).is_some_and(|bind| stand_for_same(&bind, &root))
    }

    /// Notes that the instance has something else in place of a constant or a variable of the spec's module.
    fn moves(&self, w: &Instanced<'t>, at: (usize, ModuleId), name: &'t str, bind: &Bind<'t>) {
        if self.root.contains(&(at.0, at.1.number().get())) && !self.is_same(name, bind) {
            w.moved.borrow_mut().insert(name);
        }
    }

    /// Notes what an instance, and those around it, put in place of the spec's constants and variables.
    fn note_moved(&mut self, ctx: usize, w: &Instanced<'t>) {
        let mut moved = w.moved.take();
        if let Some(around) = self.moved.get(&self.instance_of(w.scope.ctx)) {
            moved.extend(around);
        }
        if !moved.is_empty() {
            self.moved.insert(ctx, moved);
        }
    }

    /// Fails for a name of a definition that the config puts in place of another, used in an instance that has
    /// something else for what it reads: TLC reads that then, and not the spec's own.
    fn stands_here(&mut self, bind: &Bind<'t>, ctx: usize) -> Out<()> {
        let Bind::Other(other) = *bind else { return Ok(()) };
        let at = self.instance_of(ctx);
        if !self.moved.contains_key(&at) || self.right.contains(&(at, other)) {
            return Ok(());
        }
        if let Some(Bind::Def(g)) = self.stands_for(other).cloned() {
            // First all that it reads: what TLC has worked out matters only where the instance changes that.
            for before in [None, self.unit_around(at)] {
                let mut walk = Reads { before, ..Reads::default() };
                for e in self.tree(g.tree).inside(g.def) {
                    self.reads(e, g.tree, g.ctx, &mut walk);
                }
                let moved = &self.moved[&at];
                if !walk.all.contains_key("!") && !walk.all.keys().any(|n| moved.contains(n)) {
                    self.settled.extend(walk.settled.into_iter().map(|g| (g, other, self.at)));
                    self.right.insert((at, other));
                    return Ok(());
                }
            }
            return reads_another(other);
        }
        self.right.insert((at, other));
        Ok(())
    }

    /// The definition that a line of the config for `name` is about, and what it says: of the spec's module, or of
    /// `module`.
    fn lines_of(&mut self, module: Option<&str>, name: &str) -> Option<(Which<'t>, Which<'t>)> {
        let known = match module {
            None => self.known(0, self.tree(0).main_module()),
            Some(m) if standard(m).is_some() && !crate::modules::uses(self.sources, m) => return None,
            Some(m) => match (Self::known_standard(m), self.by_name.get(m)) {
                (Some(known), _) => known,
                // One that is nested is no module to a config.
                (None, Some(&tree)) => self.known(tree, self.tree(tree).main_module()),
                (None, None) => return None,
            },
        };
        known.get(name).map(|k| (k.id, k.says[0]))
    }

    /// Finds what the config puts in place of each definition it names. As in TLC, a line that names no module is
    /// about the definition that the spec's module sees, wherever that is used; one that does is about what the
    /// definition says, in each copy of it too.
    fn replace(&mut self) -> Out<()> {
        let config = self.config;
        let order = in_order(self.sources, self.by_name);
        // In the config's order, for the same answer on each run.
        let mut lines: Vec<((Which<'t>, bool), Lines<'t>)> = Vec::new();
        for (name, c, _) in &config.constants {
            let (Constant::Is { module, .. } | Constant::Value { module, .. }) = c;
            let Some((id, says)) = self.lines_of(module.as_deref(), name) else { continue };
            // TLC puts its own code for a standard module over such a value.
            let ours = match says {
                Which::Standard(_) => true,
                Which::Def(tree, _) | Which::Copy(tree, ..) => self.sources[tree].own,
            };
            if ours && matches!((c, module), (Constant::Value { .. }, Some(_))) {
                continue;
            }
            let of = (if module.is_none() { id } else { says }, module.is_none());
            match lines.iter_mut().find(|l| l.0 == of) {
                Some(l) => l.1.push((name, c)),
                None => lines.push((of, vec![(name, c)])),
            }
        }
        for ((id, whole), mut all) in lines {
            // Of lines for several modules that see one definition, that for the last in TLC's order counts.
            all.sort_by_key(|(_, c)| {
                let (Constant::Is { module, .. } | Constant::Value { module, .. }) = c;
                order.iter().position(|&m| Some(m) == module.as_deref())
            });
            if let Some(bind) = self.chosen(&all)? {
                if whole { &mut self.replaced } else { &mut self.rewritten }.insert(id, bind);
            }
        }
        self.note_undone();
        Ok(())
    }

    /// Notes the definitions `B` of the lines `A <- B` for which a line that names a module has something else. TLC works `A`
    /// out as `B` is written, before the first state, and where that is a constant has it for `B` too from then on. What
    /// was worked out before has what the line for `B` says.
    fn note_undone(&mut self) {
        let known = self.known(0, self.tree(0).main_module());
        let lines = &self.config.constants;
        let plain = |name: &str| lines.iter().any(|(n, c, _)| n == name && precedence(c).0);
        let others = lines.iter().enumerate().filter(|&(at, _)| !self.is_repeated(at));
        let others = others.filter_map(|(_, (_, c, _))| if let Constant::Is { name, .. } = c { Some(name.as_str()) } else { None });
        // Where a line for all modules is about `B` too, `A` is what that says, which is written as it stands there.
        let of = others.filter(|&name| !plain(name)).filter_map(|name| known.get(name));
        let undone: Vec<_> = of.filter(|k| k.says.iter().any(|s| self.rewritten.contains_key(s))).map(|k| k.id).collect();
        self.undone.extend(undone);
    }

    /// What the line that counts puts in place of the name, if it changes anything.
    fn chosen(&mut self, lines: &[(&'t str, &'t Constant)]) -> Out<Option<Bind<'t>>> {
        Ok(match lines.iter().max_by_key(|(_, c)| precedence(c)) {
            Some((_, Constant::Value { value, .. })) => Some(Bind::Const(given_value(&self.p.values, value)?)),
            Some((name, Constant::Is { name: other, .. })) if other != name => Some(Bind::Other(other)),
            _ => None,
        })
    }

    /// What the config gives the constant `name`: a line that names a module says nothing of one, as in TLC.
    fn given_constant(&mut self, name: &'t str) -> Out<Bind<'t>> {
        let lines = self.config.constants.iter().filter(|(n, c, _)| n == name && precedence(c).0);
        let lines: Lines<'t> = lines.map(|(n, c, _)| (n.as_str(), c)).collect();
        match self.chosen(&lines)? {
            Some(bind) => Ok(bind),
            None => fault(format!("the config gives the constant `{name}` no value")),
        }
    }

    /// Names something in `ctx`, unless it has the name: the first counts. What is around a nested module is not in it.
    /// Instances share a name, and one that an unnamed instance has leaves it to any other definition.
    fn put(&mut self, ctx: usize, name: &'t str, mut entry: Entry<'t>, extended: bool) {
        let unnamed = |parts: &[Part<'t>]| parts.iter().all(|p| p.unnamed);
        if let Some(old) = self.ctxs[ctx].get(name) {
            match (&old.own, &entry.own) {
                // What a nested module extends counts before what is around it, and that before its own instances. Each
                // gives the names that those before it lack.
                (Bind::Instance(a), Bind::Instance(b)) if !(extended && a.iter().any(|p| p.around)) => {
                    entry = Entry::instances(self.merged(a, b));
                }
                (Bind::Instance(a), Bind::Instance(b)) => {
                    let (around, own): (Vec<_>, Vec<_>) = a.iter().cloned().partition(|p| p.around);
                    let own = self.merged(&own.into(), b);
                    entry = Entry::instances(self.merged(&own, &around));
                }
                (Bind::Instance(a), _) if unnamed(a) => entry.under = Some(a.clone()),
                (_, Bind::Instance(b)) if unnamed(b) => {
                    let under = old.under.as_ref().map_or_else(|| b.clone(), |a| self.merged(a, b));
                    entry = Entry { under: Some(under), ..old.clone() };
                }
                _ if !old.of.is_around() => return,
                _ => {}
            }
        }
        self.ctxs[ctx].insert(name, entry);
    }

    /// The instances `a` and then those of `b`, each with the names that none before it has.
    fn merged(&self, a: &Rc<[Part<'t>]>, b: &[Part<'t>]) -> Rc<[Part<'t>]> {
        let whole = |p: &Part<'t>| a.iter().any(|q| q.names.is_none() && Rc::ptr_eq(&p.of, &q.of));
        if b.iter().all(whole) {
            return a.clone();
        }
        let names = |p: &Part<'t>| p.names.clone().unwrap_or_else(|| Rc::new(self.names_in(&p.of)));
        let mut all: Vec<_> = a.iter().map(|p| Part { names: Some(names(p)), ..p.clone() }).collect();
        for p in b {
            let taken = |n: &&str| all.iter().any(|q| q.names.as_ref().is_some_and(|has| has.contains(n)));
            let left: HashSet<_> = names(p).iter().copied().filter(|n| !taken(n)).collect();
            if !left.is_empty() {
                all.push(Part { names: Some(Rc::new(left)), ..p.clone() });
            }
        }
        all.into()
    }

    /// The names that an instance has from its module.
    fn names_in(&self, of: &Closure<'t>) -> HashSet<&'t str> {
        let Body::Instance(i) = of.body else { return HashSet::new() };
        let t = self.tree(of.scope.tree);
        let mut all = HashMap::new();
        self.module_names(t[i].module, of.scope.tree, &mut all);
        all.into_iter().filter(|&(_, given)| given).map(|(n, _)| n).collect()
    }

    /// Adds the names that the module has that `tree` names at `name`, and whether others have them of it.
    fn module_names(&self, name: Span, tree: usize, all: &mut HashMap<&'t str, bool>) {
        if let Some(lists) = self.sources[tree].standard(self.tree(tree).text(name), name.from) {
            lists.iter().copied().flatten().for_each(|&(op, _)| _ = all.entry(op).or_insert(true));
            return;
        }
        let Some((tree, module)) = self.module(name, tree) else { return };
        let t = self.tree(tree);
        let mut own = HashMap::new();
        for &e in &t[module].extends {
            self.module_names(e, tree, &mut own);
        }
        for unit in &t[module].units {
            match unit {
                // `LOCAL I == INSTANCE M` leaves the name to other instances.
                Unit::Def(d) if t[*d].local && matches!(t[t[*d].body], Expr::Instance(_)) => {}
                Unit::Def(d) => _ = own.entry(t.name(t[*d].name)).or_insert(!t[*d].local),
                Unit::Assume(Some(n), _) => _ = own.entry(t.text(*n)).or_insert(true),
                Unit::Theorem(th) => _ = th.name.map(|n| own.entry(t.text(n)).or_insert(true)),
                Unit::Instance { instance, local } => {
                    let mut of = HashMap::new();
                    self.module_names(t[*instance].module, tree, &mut of);
                    of.into_iter().filter(|n| n.1).for_each(|(n, _)| _ = own.entry(n).or_insert(!local));
                }
                _ => {}
            }
        }
        own.into_iter().filter(|n| n.1).for_each(|(n, _)| _ = all.entry(n).or_insert(true));
    }

    /// The instance that a `LET` names, beside those that the module has under this name from unnamed ones.
    fn let_instance(&mut self, name: &str, of: Closure<'t>) -> Out<Bind<'t>> {
        let around = self.find(name, &of.scope)?;
        let own = Bind::instance(of, true);
        Ok(match (around, &own) {
            (Some(Bind::Instance(a)), Bind::Instance(b)) if a.iter().all(|p| p.unnamed) => Bind::Instance(self.merged(&a, b)),
            _ => own,
        })
    }

    /// The definition `id`, which stands for `bind` where the config says nothing of it.
    fn define(&self, id: Which<'t>, bind: Bind<'t>, of: Of) -> Entry<'t> {
        let rewritten = self.rewritten.get(&id).cloned();
        let odd = rewritten.is_some() || matches!(id, Which::Standard(_)) || matches!(bind, Bind::Builtin(Builtin::Env));
        let plain = rewritten.unwrap_or_else(|| bind.clone());
        Entry {
            bind: self.replaced.get(&id).cloned().unwrap_or_else(|| plain.clone()),
            plain,
            own: bind,
            of,
            odd,
            over: self.replaced.contains_key(&id),
            undone: self.undone.contains(&id),
            site: None,
            under: None,
        }
    }

    /// Gives `ctx`, of the module, the names that an unnamed instance in it has.
    fn import(
        &mut self,
        ctx: usize,
        (tree, module): (usize, ModuleId),
        from: usize,
        instance: (InstanceId, &Scope<'t>),
        local: bool,
    ) -> Out<()> {
        let known = self.known(tree, module);
        let of = if local { Of::Local } else { Of::Defined };
        let all = self.ctxs[from].iter().filter_map(|(&n, b)| Some((n, b.given()?)));
        let all: Vec<_> = all.filter(|(_, n)| n.of == Of::Defined).collect();
        let owner = Some((tree, module.number().get()));
        let copied = |bind: &Bind<'t>| match bind {
            Bind::Def(g) => Bind::Def(Rc::new(Global { owner, ..(**g).clone() })),
            other => other.clone(),
        };
        for (name, named) in all {
            if let Bind::Instance(parts) = &named.own {
                let parts = parts.iter().map(|p| Part { unnamed: true, local, owner, ..p.clone() }).collect();
                self.put(ctx, name, Entry::instances(parts), false);
                continue;
            }
            if self.ctxs[ctx].get(name).is_some_and(|old| old.of == Of::Kept) {
                continue;
            }
            let mut named = named;
            if let Some(shared) = self.shared(instance, from, name, &named.own)? {
                (named.bind, named.plain, named.own) = (shared.clone(), shared.clone(), shared);
            } else {
                (named.bind, named.plain, named.own) = (copied(&named.bind), copied(&named.plain), copied(&named.own));
            }
            let named = match known.get(name).map(|k| k.id) {
                Some(id @ Which::Copy(..)) => {
                    let copy = self.define(id, named.plain, of);
                    Entry { own: named.own, odd: copy.odd || named.odd, ..copy }
                }
                _ => Entry { of, ..named },
            };
            self.put(ctx, name, named, false);
        }
        Ok(())
    }

    /// What an unnamed instance, with the context `from`, gives under `name`, where that is a definition of a nested module
    /// that declares nothing and the instanced module declares something: TLC substitutes nothing in one, and has the very
    /// definition that the instanced module has. So it is read with no `WITH` of this instance put in place.
    fn shared(&mut self, (i, scope): (InstanceId, &Scope<'t>), from: usize, name: &str, bind: &Bind<'t>) -> Out<Option<Bind<'t>>> {
        let Bind::Def(g) = bind else { return Ok(None) };
        let Some((tree, at)) = self.module_of(from) else { return Ok(None) };
        let (defined, of) = (g.tree, g.def);
        let free = self.written_in_module(defined, of).is_some_and(|m| self.is_free_nested((defined, m)));
        let has_with = !self.tree(scope.tree)[i].with.is_empty();
        if !free || !has_with || self.is_free_nested((tree, at)) {
            return Ok(None);
        }
        let bare = self.instance_of_kind(i, scope, true)?;
        let Some(Bind::Def(g)) = self.ctxs[bare].get(name).map(|e| e.own.clone()) else { return Ok(None) };
        if (g.tree, g.def.number()) != (defined, of.number()) {
            return Ok(None);
        }
        Ok(Some(Bind::Def(Rc::new(Global { owner: None, ..(*g).clone() }))))
    }

    /// Whether the module declares no constant or variable, and is not a file's.
    fn is_free_nested(&self, (tree, at): ModuleAt) -> bool {
        let t = self.tree(tree);
        let module = t.module_ids().find(|m| m.number().get() == at);
        at != t.main_module().number().get() && module.is_some_and(|m| !self.declares(tree, m, &mut HashSet::new()))
    }

    /// What the definition `def` stands for, which tlala may have code or a definition of its own for.
    fn defined(&mut self, ctx: usize, tree: usize, def: DefId) -> Out<Bind<'t>> {
        let of = match coded(self.sources, tree, &self.tree(tree)[def]) {
            Some((code, def)) => {
                Global { ctx: self.module_ctx(code, self.tree(code).main_module())?, tree: code, def, owner: None, otherwise: None }
            }
            None => Global { ctx, tree, def, owner: None, otherwise: None },
        };
        let t = self.tree(of.tree);
        Ok(in_code(&self.sources[of.tree], t.name(t[of.def].name), self.pass == Pass::Changing)
            .map_or_else(|| Bind::Def(Rc::new(of)), Bind::Builtin))
    }

    /// The context of the module that `tree` names at `module`, if it is a standard one.
    fn standard_ctx(&mut self, module: Span, tree: usize) -> Option<usize> {
        let name = self.tree(tree).text(module);
        let lists = self.sources[tree].standard(name, module.from)?;
        if let Some(&ctx) = self.standard.get(name) {
            return Some(ctx);
        }
        let all = lists.iter().copied().flatten();
        let all = all.map(|&(op, b)| (op, self.define(Which::Standard(op), Bind::Builtin(b), Of::Defined))).collect();
        self.ctxs.push(all);
        self.standard.insert(name, self.ctxs.len() - 1);
        Some(self.ctxs.len() - 1)
    }

    /// Names everything that the module defines, declares and extends. In an instance, what it declares is
    /// what `with` says, or what has the same name around the instance.
    fn fill(&mut self, ctx: usize, tree: usize, module: ModuleId, with: Option<&Instanced<'t>>) -> Out<()> {
        let t = self.tree(tree);
        let m = &t[module];
        self.ours.extend(self.sources[tree].own.then_some(ctx));
        self.sees.entry(ctx).or_default().push(Seen { module: (tree, module.number().get()), ctx, around: false });
        if module != t.main_module() {
            self.see_around(ctx, tree, module, with)?;
        }
        for &extended in &m.extends {
            self.at = (crate::lexer::small(tree), extended.from);
            self.extend(ctx, tree, extended, with)?;
        }
        for unit in &m.units {
            match unit {
                Unit::Module(inner) if with.is_some_and(|w| self.holds(tree, *inner, w.until)) => break,
                Unit::Constants(decls) => {
                    for d in decls {
                        let name = t.name(d.name);
                        self.at = (crate::lexer::small(tree), place_of(d));
                        let bind = if let Some(w) = with {
                            let bind = match self.stays(w, (tree, place_of(d)), name)? {
                                Some(bind) => bind,
                                None => self.instanced(w, name, (tree, place_of(d)), d.arity)?,
                            };
                            self.moves(w, (tree, module), name, &bind);
                            bind
                        } else {
                            self.given_constant(name)?
                        };
                        if with.is_none() && d.arity == 0 && matches!(bind, Bind::Other(_)) {
                            self.put_in.push((name, ctx, tree));
                        }
                        self.put(ctx, name, Entry::declared(bind, tree, place_of(d)), false);
                    }
                }
                Unit::Variables(names) => {
                    for &v in names {
                        self.variable(ctx, (tree, module), v, with)?;
                    }
                }
                Unit::Def(d) => {
                    let def = &t[*d];
                    let name = t.name(def.name);
                    let bind = if let Expr::Instance(i) = t[def.body] {
                        let scope = Scope { names: None, ctx, tree, primed: false };
                        self.outside.insert((tree, i.number().get()));
                        Bind::instance(Closure { params: params(t, def), body: Body::Instance(i), scope }, def.local)
                    } else {
                        self.defined(ctx, tree, *d)?
                    };
                    let of = if def.local { Of::Local } else { Of::Defined };
                    let named = self.define(Which::Def(tree, d.number().get()), bind, of);
                    self.put(ctx, name, named, false);
                }
                Unit::Instance { instance, local } => {
                    let i = &t[*instance];
                    self.at = (crate::lexer::small(tree), i.module.from);
                    let scope = Scope { names: None, ctx, tree, primed: false };
                    self.outside.insert((tree, instance.number().get()));
                    let inner = self.instance_ctx(*instance, &scope)?;
                    self.import(ctx, (tree, module), inner, (*instance, &scope), *local)?;
                }
                Unit::Assume(name, e) => {
                    if with.is_none() {
                        self.assumes.push((*e, ctx, tree));
                    }
                    if let Some(name) = name {
                        self.fact(ctx, tree, t.text(*name), *e);
                    }
                }
                Unit::Theorem(th) => {
                    if let Theorem { name: Some(name), stmt: Stmt::Expr(e), .. } = **th {
                        self.fact(ctx, tree, t.text(name), e);
                    }
                }
                Unit::Module(inner) => self.note_before(ctx, tree, *inner),
                _ => {}
            }
        }
        Ok(())
    }

    /// Names the variable that is declared at `v` in `ctx`, of that module, as [`Compiler::fill`] does.
    fn variable(&mut self, ctx: usize, (tree, module): (usize, ModuleId), v: Span, with: Option<&Instanced<'t>>) -> Out<()> {
        let name = self.tree(tree).text(v);
        self.at = (crate::lexer::small(tree), v.from);
        let bind = if let Some(w) = with
            && let Some(bind) = self.stays(w, (tree, v.from), name)?
        {
            self.moves(w, (tree, module), name, &bind);
            bind
        } else if let Some(w) = with {
            let bind = self.instanced(w, name, (tree, v.from), 0)?;
            self.moves(w, (tree, module), name, &bind);
            // Two that stand for one variable still have a next value each.
            let taken = |v| w.taken.borrow().iter().any(|&(n, u)| n != name && u == v);
            if let Bind::Var(v) = bind
                && !taken(v)
            {
                w.taken.borrow_mut().push((name, v));
                bind
            } else {
                self.mapped(ctx, bind)
            }
        } else if self.ctxs[ctx].get(name).is_some_and(|n| matches!(n.bind, Bind::Var(_))) {
            // Declared twice, here or in a module this one extends, it is still one.
            return Ok(());
        } else {
            self.p.vars.push(name.to_owned());
            Bind::Var(crate::lexer::small(self.p.vars.len() - 1))
        };
        self.put(ctx, name, Entry::declared(bind, tree, v.from), false);
        Ok(())
    }

    /// Whether the module `outer` of `tree` is the one at `at`, or that is written in it.
    fn holds(&self, tree: usize, outer: ModuleId, at: Option<(usize, u32)>) -> bool {
        let t = self.tree(tree);
        let mut todo = vec![outer];
        while let Some(m) = todo.pop() {
            if at == Some((tree, m.number().get())) {
                return true;
            }
            todo.extend(t[m].units.iter().filter_map(|u| if let Unit::Module(inner) = u { Some(*inner) } else { None }));
        }
        false
    }

    /// Gives `ctx`, of a nested module, what is around it: that of the module it is written in, which need not be the
    /// one that has the instance, as that may be beside it and extend other definitions of the same names.
    fn see_around(&mut self, ctx: usize, tree: usize, module: ModuleId, with: Option<&Instanced<'t>>) -> Out<()> {
        let t = self.tree(tree);
        let written = |&m: &ModuleId| t[m].units.iter().any(|u| matches!(u, Unit::Module(inner) if *inner == module));
        let around = t.module_ids().find(written).unwrap_or_else(|| t.main_module());
        // In an instance it is the context that the one with the instance has for that module.
        let at = (tree, around.number().get());
        let seen = with.and_then(|w| self.sees.get(&w.scope.ctx)?.iter().find(|s| s.module == at));
        // The instanced module may extend that one and this one: then it is the context that the instance has of it.
        let part = with.and_then(|w| w.made.borrow().get(&at).copied());
        let outer = match (part, seen) {
            (Some(part), _) => part,
            (None, Some(seen)) => seen.ctx,
            (None, None) => self.module_ctx(tree, around)?,
        };
        self.see_also(ctx, outer, true);
        // A constant or a variable is what the one with the instance has, which it may have something else for than the
        // module that this one is written in.
        let mut holder = match with {
            Some(w) if part.is_none() => self.sites(w.scope.ctx),
            _ => HashMap::new(),
        };
        if let Some(instead) = with.and_then(|w| w.instead.as_deref()) {
            holder.extend(instead.iter().map(|(&site, bind)| (site, bind.clone())));
        }
        let before = self.before.get(&(tree, module.number().get()));
        let parts = self.before_parts.get(&(tree, module.number().get()));
        let around = self.ctxs[outer].iter().filter_map(|(&n, b)| {
            let of = if before.is_some_and(|all| all.contains(n)) { Of::Kept } else { Of::Around };
            let mut entry = b.around();
            if let Some(bind) = b.site.and_then(|site| holder.get(&site)) {
                (entry.bind, entry.plain, entry.own) = (bind.clone(), bind.clone(), bind.clone());
            }
            // An instance around counts before one here, so one that comes only after this module must not be there.
            if let (Bind::Instance(all), Some(parts)) = (&entry.own, parts) {
                let there = parts.get(n).copied().unwrap_or(0).min(all.len());
                if there == 0 {
                    return None;
                }
                if there < all.len() {
                    entry = Entry::instances(all[..there].into());
                }
            }
            Some((n, Entry { of, ..entry }))
        });
        let around: Vec<_> = around.collect();
        self.ctxs[ctx].extend(around);
        Ok(())
    }

    /// What an instance has for a constant that `name` says in `scope`, if that is one that the config replaces, or an
    /// operator that an instance around has for a constant. It is found where it is used: a module that the spec's extends is
    /// read before its own definitions, so it may not be there yet, nor all the constants that it reads. To find it here could
    /// also make this instance again, in a copy of the module around it, and so on without end.
    fn later(&self, name: &'t str, scope: &Scope<'t>) -> Option<Bind<'t>> {
        let entry = self.ctxs[scope.ctx].get(name)?;
        let takes_arguments = || entry.site.and_then(|s| self.declared_at(s)).is_some_and(|d| d.arity > 0);
        let waits = match self.within(scope.ctx, name)? {
            Bind::Other(_) | Bind::Later(..) => true,
            Bind::Def(_) | Bind::Op(_) => takes_arguments(),
            _ => false,
        };
        waits.then_some(Bind::Later(name, scope.ctx, scope.tree))
    }

    /// What `ctx` has for each constant and variable, by where that is declared.
    fn sites(&mut self, ctx: usize) -> HashMap<(usize, u32), Bind<'t>> {
        let all = &self.ctxs[ctx];
        let (of, names) = self.declared.entry(ctx).or_default();
        // A context only gains names, and one that is declared stays so.
        if *of != all.len() {
            *of = all.len();
            *names = all.iter().filter(|(_, e)| e.site.is_some()).map(|(&n, _)| n).collect();
        }
        let carried = self.carried.get(&ctx).into_iter().flatten().map(|(&site, bind)| (site, bind.clone()));
        carried.chain(names.iter().filter_map(|n| all.get(n)).filter_map(|e| Some((e.site?, e.bind.clone())))).collect()
    }

    /// The constants and variables that the module of `ctx` doesn't see, and that an operator which the config puts there
    /// for a constant may read: as `ctx` has them, or nothing if no such operator is in it.
    fn unseen(&mut self, ctx: usize) -> HashMap<(usize, u32), Bind<'t>> {
        let (mut all, mut todo, mut next) = (HashMap::new(), vec![ctx], 0);
        while let Some(&at) = todo.get(next) {
            next += 1;
            let put = self.ctxs[at].values().filter_map(|e| {
                let site = e.site.filter(|&s| self.declared_at(s).is_some_and(|d| d.arity > 0))?;
                match e.bind {
                    Bind::Later(_, around, _) => Some((site, self.instance_of(around))),
                    Bind::Other(_) => Some((site, 0)),
                    _ => None,
                }
            });
            // In the order of the files, for the same answer on each run.
            let mut put: Vec<_> = put.collect();
            put.sort_unstable();
            for (_, around) in put {
                if !todo.contains(&around) {
                    todo.push(around);
                    for (site, bind) in self.sites(around) {
                        all.entry(site).or_insert(bind);
                    }
                }
            }
        }
        if !all.is_empty() {
            for site in self.sites(ctx).keys() {
                all.remove(site);
            }
        }
        all
    }

    /// The context that `ctx` was made of by [`Compiler::under`], or `ctx`.
    fn made_of(&self, ctx: usize) -> usize {
        self.made_of.get(&ctx).copied().unwrap_or(ctx)
    }

    /// The context that `ctx` is like but for what an instance with arguments, or in a `LET`, has something else for, where
    /// that one can be used from any frame.
    fn outside_of(&mut self, mut ctx: usize) -> Out<Option<usize>> {
        while self.inner.contains(&ctx) {
            let Some(of) = self.made_from(ctx)? else { return Ok(None) };
            ctx = of;
        }
        Ok(Some(ctx))
    }

    /// The context that [`Compiler::under`] made `ctx` of, or what is in that one where `ctx` is in this one: the same
    /// instance, or a module that it extends.
    fn made_from(&mut self, ctx: usize) -> Out<Option<usize>> {
        if let Some(&of) = self.made_from.get(&ctx) {
            return Ok(Some(of));
        }
        if let Some((&instance, &at)) = self.parts.get(&ctx).zip(self.part_modules.get(&ctx)) {
            let Some(of) = self.made_from(instance)? else { return Ok(None) };
            let of = self.instance_of(of);
            return Ok(if self.in_instance.contains(&of) { self.part_ctxs.get(&(of, at)) } else { self.modules.get(&at) }.copied());
        }
        let Some((i, scope)) = self.origins.get(&ctx).filter(|(_, scope)| scope.names.is_none()).cloned() else { return Ok(None) };
        let Some(around) = self.made_from(scope.ctx)? else { return Ok(None) };
        let bare = self.bare.contains(&ctx);
        self.instance_of_kind(i, &Scope { ctx: around, ..scope }, bare).map(Some)
    }

    /// The module that the context is of.
    fn module_of(&self, ctx: usize) -> Option<ModuleAt> {
        self.sees.get(&ctx).and_then(|all| all.first()).map(|s| s.module)
    }

    // How TLC reads a definition, which is what [`Compiler::under`] and [`Compiler::def_here`] do:
    //
    // 1. A name is bound to a declaration or a definition where its module is written.
    // 2. A constant or a variable is looked up where it is used: what is there is what the instances that lead there put
    //    in its place, the innermost first, or else what the config gives. A definition read from elsewhere takes the
    //    constants and variables of where it is read.
    // 3. The `WITH` of an instance is read as it is where the instance is used, and its copy of a definition (`I!Op`, or
    //    the name that an unnamed instance gives) puts it in place for the body.
    // 4. But one without arguments and of constant level that is of no module that an `INSTANCE` names (or of one without
    //    constants and variables) is worked out once, before the first state, with only what its own copy puts in place.
    //    A copy is of the module with the `INSTANCE`.
    //    TLC fails at that where it takes a constant that the config gives no value (one of a module that the spec doesn't
    //    extend), and then has the definition as in 2: [`Compiler::worked_out_early`], and where that can't tell, the spec
    //    is refused. So it does where that has no value, as `12 \div c` for 0: only evaluating it tells, so
    //    [`Compiler::early_or_here`] compiles both.
    // 5. TLC comes to the files' modules one after another, those that are extended first, and in each to its definitions
    //    before the modules nested in it. What reads a definition before TLC has come to it has it as in 2.
    //
    // Where a definition with arguments, or of a state, reads by its name one of a nested module that TLC has worked out
    // and that an instance has something else for, [`Compiler::refuse_what_waits`] refuses the spec.

    /// The context `ctx` as it is read where `to` has its constants and variables. For a definition that is written, its
    /// constants and variables are those of `to`. A copy that an instance in `owner` made puts its own `WITH` in place
    /// after that: so its instances are made again, from the one in `owner`.
    fn under(&mut self, ctx: usize, to: usize, owner: Option<ModuleAt>) -> Out<usize> {
        if ctx == to || self.ours.contains(&ctx) || self.standard.values().any(|&c| c == ctx) {
            return Ok(ctx);
        }
        if let Some(owner_module) = owner
            && !self.is_within(ctx, owner_module)
        {
            let of = self.made_of(ctx);
            if let Some((i, scope)) = self.origins.get(&of).cloned() {
                let outer = self.under(scope.ctx, to, owner)?;
                let bare = self.bare.contains(&of);
                return if outer == scope.ctx { Ok(ctx) } else { self.instance_of_kind(i, &Scope { ctx: outer, ..scope }, bare) };
            }
            if let Some((&of, &at)) = self.parts.get(&of).zip(self.part_modules.get(&of)) {
                let new = self.under(of, to, owner)?;
                if new == of {
                    return Ok(ctx);
                }
                let Some(&part) = self.part_ctxs.get(&(new, at)) else {
                    return fault("a nested module reads a definition around it through an unnamed instance: that can't be checked yet");
                };
                return Ok(part);
            }
        }
        let has = self.sites(ctx);
        let there = self.sites(to);
        let differs = |(site, bind): &(&(usize, u32), &Bind<'t>)| has.get(*site).is_some_and(|had| !stand_for_same(had, bind));
        let mut binds: HashMap<_, _> = there.iter().filter(differs).map(|(&site, bind)| (site, bind.clone())).collect();
        // What an operator of the config reads is looked up where it is used too, whether or not this module sees it.
        let unseen = self.unseen(ctx);
        let moved = |(site, bind): &(&(usize, u32), &Bind<'t>)| unseen.get(*site).is_some_and(|had| !stand_for_same(had, bind));
        let carried: HashMap<_, _> = there.iter().filter(moved).map(|(&site, bind)| (site, bind.clone())).collect();
        binds.extend(carried.iter().map(|(&site, bind)| (site, bind.clone())));
        if binds.is_empty() {
            return Ok(ctx);
        }
        let Some((tree, at)) = self.module_of(ctx) else { return Ok(ctx) };
        let t = self.tree(tree);
        let Some(module) = t.module_ids().find(|m| m.number().get() == at) else { return Ok(ctx) };
        // The nested module that it is read in, if that is written in this one: what comes after can't be used there.
        let until = self.module_of(to).filter(|&(other, m)| other == tree && m != at && self.holds(tree, module, Some((other, m))));
        let made = self.overridden.get(&(ctx, until));
        let same = |o: &&Overridden<'t>| {
            o.binds.len() == binds.len() && o.binds.iter().all(|(s, b)| binds.get(s).is_some_and(|other| stand_for_same(b, other)))
        };
        if let Some(made) = made.and_then(|all| all.iter().find(same)) {
            return Ok(made.ctx);
        }
        let new = self.ctxs.len();
        self.ctxs.push(HashMap::new());
        let binds = Rc::new(binds);
        self.overridden.entry((ctx, until)).or_default().push(Overridden { binds: binds.clone(), ctx: new });
        self.in_instance.insert(new);
        let before = self.carried.get(&ctx).into_iter().flatten().map(|(&site, bind)| (site, bind.clone()));
        let carried: HashMap<_, _> = before.chain(carried).map(|(site, bind)| (site, binds.get(&site).cloned().unwrap_or(bind))).collect();
        if !carried.is_empty() {
            self.carried.insert(new, carried);
        }
        // What is read there may have for a constant what is of a frame at `to`: then so is what reads it here.
        if self.inner.contains(&ctx) || self.inner.contains(&to) {
            self.inner.insert(new);
        }
        self.made_of.insert(new, self.made_of(ctx));
        self.made_from.insert(new, ctx);
        let with = Instanced {
            with: Vec::new(),
            instead: Some(binds),
            bare: false,
            until,
            scope: Scope { names: None, ctx, tree, primed: false },
            made: RefCell::default(),
            taken: RefCell::default(),
            moved: RefCell::default(),
        };
        self.fill(new, tree, module, Some(&with))?;
        self.note_moved(new, &with);
        Ok(new)
    }

    /// Whether TLC works out the definitions of the nested module `of` with those of the file's module: no `INSTANCE` with
    /// constants names that, and it has them, as it or one that it extends is in `of`'s file, or by an unnamed `INSTANCE`.
    fn works_out(&self, file: usize, of: ModuleAt) -> bool {
        let main = (file, self.tree(file).main_module().number().get());
        !self.is_instanced(main) && (file == of.0 || self.extended_files(file).contains(&of.0) || self.has_unnamed(main, of))
    }

    /// Whether `g` is a definition of a nested module that declares nothing, which its owner has by an unnamed `INSTANCE`
    /// and TLC works out. Read by its name it is then that one, and no copy of the owner's.
    fn is_not_copied(&self, g: &Global) -> bool {
        let Some(owner) = g.owner else { return false };
        let Some(at) = self.written_in_module(g.tree, g.def) else { return false };
        let of = (g.tree, at);
        let root = (0, self.tree(0).main_module().number().get());
        self.is_free_nested(of)
            && owner != of
            && owner != root
            && self.has_unnamed(owner, of)
            && (0..self.sources.len()).any(|file| self.works_out(file, of))
    }

    /// Whether the module `by` has the definitions of `of` by an unnamed `INSTANCE`: its own, one of a module that it
    /// extends, or one of a module that such an instance names.
    fn has_unnamed(&self, by: ModuleAt, of: ModuleAt) -> bool {
        let (mut todo, mut seen) = (vec![by], HashSet::new());
        while let Some((tree, at)) = todo.pop() {
            let t = self.tree(tree);
            for module in t.module_ids().filter(|m| m.number().get() == at) {
                for &e in &t[module].extends {
                    if let Some((tree, m)) = self.module(e, tree)
                        && seen.insert((tree, m.number().get()))
                    {
                        todo.push((tree, m.number().get()));
                    }
                }
                for u in &t[module].units {
                    let Unit::Instance { instance, local: false } = *u else { continue };
                    let Some((tree, m)) = self.module(t[instance].module, tree) else { continue };
                    let module = (tree, m.number().get());
                    if module == of {
                        return true;
                    }
                    if seen.insert(module) {
                        todo.push(module);
                    }
                }
            }
        }
        false
    }

    /// The definition `g`, as it is read where `to` has its constants and variables: as `I!Op` if `member`, or by its name.
    fn def_here(&mut self, g: &Global, to: usize, member: bool) -> Out<Rc<Global>> {
        let read = self.read_here(g, to, member)?;
        if read.otherwise.is_some() || !self.inner.contains(&read.ctx) {
            return Ok(read);
        }
        Ok(self.around_itself(&read).map_or(read.clone(), |ctx| Rc::new(Global { ctx, ..(*read).clone() })))
    }

    /// For a definition that uses itself, itself or through others, of a context that can't be used from another frame: the
    /// context outside the instance, if nothing that it reads is something else there. One function is then made of it, as of
    /// any that no instance leads to. What can't be followed counts as something else.
    fn around_itself(&mut self, g: &Global) -> Option<usize> {
        if let Some(&known) = self.around_itself.get(&key(g)) {
            return known;
        }
        // The walk may fill an instance, whose `WITH` may ask for `g` again: that is then not known to be the same.
        self.around_itself.insert(key(g), None);
        let found = match self.outside_of(g.ctx) {
            Ok(Some(from)) if self.is_by_itself(g, from) && self.reads_the_same(g, from).unwrap_or(false) => Some(from),
            _ => None,
        };
        self.around_itself.insert(key(g), found);
        found
    }

    /// Whether `g` uses itself in `from`, and all that it reads there can be followed. That is the same for every instance, so
    /// it is asked once for all of them: most definitions don't, and need no walk for each.
    fn is_by_itself(&mut self, g: &Global, from: usize) -> bool {
        let there = Global { ctx: from, ..g.clone() };
        if let Some(&known) = self.by_itself.get(&key(&there)) {
            return known;
        }
        // As in `around_itself`: its own walk may ask for it again, each time in a new context that isn't noted there.
        self.by_itself.insert(key(&there), false);
        let found = self.reads_the_same(&there, from).unwrap_or(false);
        self.by_itself.insert(key(&there), found);
        found
    }

    /// Whether `g` uses itself and reads in `from` what it reads in its own context, which was made of that.
    fn reads_the_same(&mut self, g: &Global, from: usize) -> Out<bool> {
        // Each with the context that the walk stays in, and the one to compare that with: none for what the config has in place
        // of a constant, which is taken to be the same only if it reads none itself.
        let inside = self.tree(g.tree).inside(g.def);
        let mut todo: Vec<(Reading, usize, Option<usize>)> =
            inside.into_iter().map(|e| (((from, g.tree, e), None), from, Some(g.ctx))).collect();
        let (mut seen, mut sites, mut more) = (HashSet::new(), HashMap::new(), Vec::new());
        let (made, mut uses_itself) = (self.ctxs.len(), false);
        while let Some((at, top, other)) = todo.pop() {
            let (ctx, tree, e) = at.0;
            if !seen.insert((ctx, tree, e.number().get(), top, other)) {
                continue;
            }
            if self.ctxs.len() - made > WALKED {
                return Ok(false);
            }
            let (read, in_let) = self.what_is_read_in(at, top, &mut more)?;
            todo.extend(more.drain(..).map(|at| (at, top, other)));
            match read {
                Read::Nothing => {}
                Read::Unknown | Read::Instance | Read::Declared { stopped: true, .. } => return Ok(false),
                // Of a nested module, an instance in a `LET` may put something in place for what is around that module too.
                Read::Def(d, ..) if in_let && !self.is_of_file(&d) => return Ok(false),
                // One that TLC works out before the first state is gone into too: where that fails, it is read as it is here.
                Read::Def(d, ..) => {
                    uses_itself |= (d.tree, d.def) == (g.tree, g.def);
                    let inside = self.tree(d.tree).inside(d.def);
                    todo.extend(inside.into_iter().map(|e| (((d.ctx, d.tree, e), None), top, other)));
                }
                Read::Declared { site, .. } => {
                    let Some(other) = other else { return Ok(false) };
                    for ctx in [top, other] {
                        sites.entry(ctx).or_insert_with(|| self.sites(ctx));
                    }
                    let (Some(a), Some(b)) = (sites[&top].get(&site), sites[&other].get(&site)) else { return Ok(false) };
                    let (Some(a), Some(b)) = (self.standing(a), self.standing(b)) else { return Ok(false) };
                    match (&a, &b) {
                        (Bind::Const(_) | Bind::Var(_) | Bind::Builtin(_) | Bind::Symbol(_), _) if stand_for_same(&a, &b) => {}
                        (Bind::Def(d), _) if stand_for_same(&a, &b) => {
                            let inside = self.tree(d.tree).inside(d.def);
                            todo.extend(inside.into_iter().map(|e| (((d.ctx, d.tree, e), None), d.ctx, None)));
                        }
                        // What one `WITH` says, read around the instance and around its copy.
                        (Bind::Op(a), Bind::Op(b))
                            if a.body == b.body && a.scope.tree == b.scope.tree && a.scope.names.is_none() && b.scope.names.is_none() =>
                        {
                            let Body::Expr(e) = a.body else { return Ok(false) };
                            todo.push((((a.scope.ctx, a.scope.tree, e), None), a.scope.ctx, Some(b.scope.ctx)));
                        }
                        _ => return Ok(false),
                    }
                }
            }
        }
        Ok(uses_itself)
    }

    /// Whether `I!Op`, which is `g`, has what the `WITH` says though `Op` is of a module that [`Compiler::is_not_copied`]
    /// takes: the instance's copy is a definition of its own, and so are the operators with arguments that it goes through.
    /// Only a definition without arguments that it reads by its name may have a value by then. Not so where it isn't sure
    /// whether TLC has come to one of those (#301). What can't be followed is refused if the two readings may differ.
    fn keeps_its_with(&mut self, g: &Global) -> Out<bool> {
        if let Some(&known) = self.keeps_its_with.get(&key(g)) {
            return Ok(known);
        }
        // As in `around_itself`: the walk may fill an instance whose `WITH` asks for `g` again.
        self.keeps_its_with.insert(key(g), false);
        let found = match self.reads_as_a_copy(g)? {
            Some(found) => found,
            None => {
                let root = self.modules[&(0, self.tree(0).main_module().number().get())];
                let base = self.under(g.ctx, root, None)?;
                if self.reads_moved(g, base)? {
                    self.keeps_its_with.remove(&key(g));
                    let t = self.tree(g.tree);
                    return fault(format!(
                        "`{}` of an instance reads what can't be followed, and the instance may have something else there than TLC works out before the first state, so it can't be checked",
                        t.name(t[g.def].name)
                    ));
                }
                false
            }
        };
        self.keeps_its_with.insert(key(g), found);
        Ok(found)
    }

    /// The walk of [`Compiler::keeps_its_with`], or nothing where what is read can't be followed.
    fn reads_as_a_copy(&mut self, g: &Global) -> Out<Option<bool>> {
        let root = self.modules[&(0, self.tree(0).main_module().number().get())];
        let inside = |c: &Self, d: &Global| -> Vec<Reading> { c.tree(d.tree).inside(d.def).map(|e| ((d.ctx, d.tree, e), None)).collect() };
        let (mut todo, mut seen, made) = (inside(self, g), HashSet::new(), self.ctxs.len());
        while let Some(at) = todo.pop() {
            let (ctx, tree, e) = at.0;
            if !seen.insert((ctx, tree, e.number().get())) {
                continue;
            }
            if self.ctxs.len() - made > WALKED {
                return Ok(None);
            }
            match self.what_is_read_in(at, g.ctx, &mut todo)? {
                (Read::Unknown | Read::Instance, _) => return Ok(None),
                // Of a nested module, an instance in a `LET` may put something in place for what is around that module too.
                (Read::Def(d, ..), true) if !self.is_of_file(&d) => return Ok(None),
                (Read::Nothing | Read::Declared { .. }, _) => {}
                // What uses itself is the copy there too.
                (Read::Def(d, ..), _) if (d.tree, d.def) == (g.tree, g.def) => {}
                (Read::Def(d, ..), _) => {
                    let of = self.written_in_module(d.tree, d.def).map(|at| (d.tree, at)).filter(|&of| self.is_free_nested(of));
                    if let Some(of) = of.filter(|_| self.tree(d.tree)[d.def].params.is_empty()) {
                        if !self.comes_first(of, ctx, true) {
                            continue;
                        }
                        let base = self.under(d.ctx, root, None)?;
                        if self.reads_moved(&d, base)? {
                            return Ok(Some(false));
                        }
                    }
                    todo.extend(inside(self, &d));
                }
            }
        }
        Ok(Some(true))
    }

    /// The context that the instances from `owner` to `ctx` make in the module `owner` itself, if that is of a file that the
    /// spec extends and `ctx` is of an instance that has it too.
    fn in_the_file(&mut self, ctx: usize, owner: ModuleAt) -> Out<Option<usize>> {
        if !self.root.contains(&owner) {
            return Ok(None);
        }
        if self.module_of(ctx) == Some(owner) {
            return Ok(self.modules.get(&owner).copied());
        }
        let of = self.made_of(ctx);
        if let Some((&instance, &at)) = self.parts.get(&of).zip(self.part_modules.get(&of)) {
            let Some(instance) = self.in_the_file(instance, owner)? else { return Ok(None) };
            return Ok(self.part_ctxs.get(&(instance, at)).copied());
        }
        let Some((i, scope)) = self.origins.get(&of).filter(|(_, scope)| scope.names.is_none()).cloned() else { return Ok(None) };
        let Some(around) = self.in_the_file(scope.ctx, owner)? else { return Ok(None) };
        let bare = self.bare.contains(&of);
        self.instance_of_kind(i, &Scope { ctx: around, ..scope }, bare).map(Some)
    }

    /// [`Compiler::def_here`], in the context that the instances give it. `member`: it is read as `I!Op`.
    fn read_here(&mut self, g: &Global, to: usize, member: bool) -> Out<Rc<Global>> {
        let read = Rc::new(Global { ctx: self.under(g.ctx, to, g.owner)?, ..g.clone() });
        // What is read by its name in a copy may be no copy.
        let shared = self.is_not_copied(g) && !(member && self.keeps_its_with(&read)?);
        let g = &Global { owner: if shared { None } else { g.owner }, ..g.clone() };
        let t = self.tree(g.tree);
        let def = &t[g.def];
        let Some(owner) = g.owner.or_else(|| self.module_of(g.ctx)) else { return Ok(read) };
        let copied_with_arguments = g.owner.is_some_and(|owner| self.has_arguments(g.ctx, owner));
        if !def.params.is_empty() || copied_with_arguments || self.is_instanced(owner) {
            return Ok(read);
        }
        // Where the definition is: a copy is in the module with the `INSTANCE`, another where it is written.
        let held = g.owner.unwrap_or_else(|| (g.tree, self.written_in_module(g.tree, g.def).unwrap_or(owner.1)));
        if self.comes_first(held, to, true) {
            return Ok(read);
        }
        let root = self.modules[&(0, self.tree(0).main_module().number().get())];
        let base = self.under(g.ctx, root, g.owner)?;
        if base == read.ctx {
            // Nothing is something else there, but what it reads was read when TLC was at the module that has it.
            let Some(ctx) = self.in_the_file(g.ctx, owner)?.filter(|&ctx| ctx != read.ctx) else { return Ok(read) };
            let own = Rc::new(Global { ctx, ..g.clone() });
            let is_early = self.is_constant_level(&own)? && matches!(self.worked_out_early(&own)?, Early::Works);
            return Ok(if is_early { own } else { read });
        }
        let once = Rc::new(Global { ctx: base, ..g.clone() });
        if !self.is_constant_level(&once)? {
            return Ok(read);
        }
        match self.worked_out_early(&once)? {
            Early::Fails => return Ok(read),
            Early::Unsure if self.reads_moved(&read, base)? => {
                return fault(format!(
                    "`{}` names a constant that the config gives no value, and an instance has something else for a constant that it reads: TLC works it out before the first state only if that gets by without the former, which isn't known here, so it can't be checked",
                    t.name(def.name)
                ));
            }
            Early::Unsure | Early::Works => {}
        }
        // Of a module that the spec extends and an instanced one too, read by its name there: TLC has the value it has
        // in the spec's module, which isn't what the instance says.
        if g.owner.is_none()
            && self.origins.contains_key(&self.made_of(self.instance_of(g.ctx)))
            && self.instance_of(g.ctx) != g.ctx
            && self.root.contains(&(g.tree, t.main_module().number().get()))
            && self.reads_moved(g, base)?
        {
            return fault(format!(
                "`{}` reads a constant that this instance has something else for, and TLC gives it the value it has in the spec's module: that isn't what the spec says, so it can't be checked",
                t.name(def.name)
            ));
        }
        // A function that uses itself has a value even so: TLC works out what it is applied to only then, as it is there.
        let by_itself = !def.fn_bounds.is_empty() && mentions(t, def.body, t.name(def.name));
        if by_itself || !self.is_moved(&read, base)? {
            return Ok(once);
        }
        Ok(Rc::new(Global { otherwise: Some(read.ctx), ..(*once).clone() }))
    }

    /// [`Compiler::reads_moved`], which goes through all that `g` reads, asked once of each.
    fn is_moved(&mut self, g: &Global, base: usize) -> Out<bool> {
        if let Some(&known) = self.moved_for.get(&(key(g), base)) {
            return Ok(known);
        }
        let moved = self.reads_moved(g, base)?;
        self.moved_for.insert((key(g), base), moved);
        Ok(moved)
    }

    /// Whether TLC can work out `g`, of constant level, before the first state: it can't where that takes a constant
    /// that the config gives no value, and then looks its constants up where it is used. Only what is sure to be
    /// evaluated counts for that: [`Compiler::surely_takes`].
    fn worked_out_early(&mut self, g: &Global) -> Out<Early> {
        let root = self.modules[&(0, self.tree(0).main_module().number().get())];
        let given = self.sites(root);
        // A copy that an instance in `owner` makes has what is put there on the way from it, so only what `owner` has no
        // value for can lack one. The node that is shared has nothing put.
        let mut top = g.ctx;
        if let Some(owner) = g.owner {
            while !self.is_within(top, owner) {
                let Some((_, around)) = self.origins.get(&self.made_of(self.instance_of(top))) else { break };
                top = around.ctx;
            }
        }
        let none: HashSet<_> = self.sites(top).into_keys().filter(|site| !given.contains_key(site)).collect();
        if none.is_empty() {
            return Ok(Early::Works);
        }
        // First whether it is sure to take one.
        if self.surely_takes(g, top, &none)? {
            return Ok(Early::Fails);
        }
        // Then whether it names one at all, or may.
        let from = self.tree(g.tree).inside(g.def);
        let mut todo: Vec<_> = from.into_iter().map(|e| (g.ctx, g.tree, e)).collect();
        let mut seen = HashSet::new();
        while let Some((ctx, tree, e)) = todo.pop() {
            if !seen.insert((ctx, tree, e.number().get())) {
                continue;
            }
            match self.what_is_read((ctx, tree, e), top, &mut todo)? {
                Read::Unknown | Read::Instance => return Ok(Early::Unsure),
                // One without a value, or one of an instance in here whose `WITH` isn't followed from a module that it extends.
                Read::Declared { site, .. } if !given.contains_key(&site) => return Ok(Early::Unsure),
                Read::Declared { .. } | Read::Nothing => {}
                Read::Def(d, ..) => {
                    let inside = self.tree(d.tree).inside(d.def);
                    todo.extend(inside.into_iter().map(|e| (d.ctx, d.tree, e)));
                }
            }
        }
        Ok(Early::Works)
    }

    /// The module of the tree that has the definition among its units.
    fn written_in_module(&self, tree: usize, def: DefId) -> Option<u32> {
        let t = self.tree(tree);
        t.module_ids().find(|&m| t[m].units.iter().any(|u| matches!(u, Unit::Def(d) if *d == def))).map(|m| m.number().get())
    }

    /// The module that the `INSTANCE` of `of` is written in, if it is a unit of one.
    fn written_instance(&self, of: &Closure<'t>) -> Option<ModuleAt> {
        let Body::Instance(i) = of.body else { return None };
        self.module_with(i, of.scope.tree)
    }

    /// The module that the `INSTANCE` is written in, if it is a unit of one.
    fn module_with(&self, i: InstanceId, tree: usize) -> Option<ModuleAt> {
        self.unit_with(i, tree).map(|(at, _)| at)
    }

    /// [`Compiler::module_with`], and where the `INSTANCE` is among the units of that module.
    fn unit_with(&self, i: InstanceId, tree: usize) -> Option<(ModuleAt, usize)> {
        let t = self.tree(tree);
        let is_it = |u: &Unit| match *u {
            Unit::Instance { instance, .. } => instance == i,
            Unit::Def(d) => matches!(t[t[d].body], Expr::Instance(named) if named == i),
            _ => false,
        };
        t.module_ids().find_map(|m| t[m].units.iter().position(is_it).map(|unit| ((tree, m.number().get()), unit)))
    }

    /// Whether the `INSTANCE` is a unit that is `LOCAL`, with a name or without.
    fn is_local(&self, i: InstanceId, tree: usize) -> bool {
        let t = self.tree(tree);
        t.module_ids().flat_map(|m| &t[m].units).any(|u| match *u {
            Unit::Instance { instance, local } => local && instance == i,
            Unit::Def(d) => t[d].local && matches!(t[t[d].body], Expr::Instance(named) if named == i),
            _ => false,
        })
    }

    /// Whether the module of `ctx` is `owner`, or extends it.
    fn is_within(&self, ctx: usize, owner: ModuleAt) -> bool {
        let Some(of) = self.module_of(ctx) else { return false };
        of == owner
            || (owner.1 == self.tree(owner.0).main_module().number().get()
                && of.1 == self.tree(of.0).main_module().number().get()
                && self.extended_files(of.0).contains(&owner.0))
    }

    /// Whether an `INSTANCE` that the copy in `owner` went through to be of `ctx` has arguments.
    fn has_arguments(&self, mut ctx: usize, owner: ModuleAt) -> bool {
        while !self.is_within(ctx, owner)
            && let Some((_, around)) = self.origins.get(&self.made_of(self.instance_of(ctx)))
        {
            if around.names.is_some() {
                return true;
            }
            ctx = around.ctx;
        }
        false
    }

    /// Whether what is read where `to` is gets worked out before TLC comes to `of`. It goes through the files' modules,
    /// those that others extend first, and of each through its definitions before the modules nested in it. So what is
    /// in a nested module waits, unless a file before the reader's extends the file that has it.
    fn comes_first(&self, (tree, at): ModuleAt, mut to: usize, by_instance: bool) -> bool {
        if at == self.tree(tree).main_module().number().get() {
            return false;
        }
        // A copy is of the module with the `INSTANCE`.
        while let Some((_, around)) = self.origins.get(&self.made_of(self.instance_of(to))) {
            to = around.ctx;
        }
        let Some((reader, module)) = self.module_of(to) else { return false };
        if module != self.tree(reader).main_module().number().get() {
            return false;
        }
        if by_instance && self.is_given(reader, (tree, at)) {
            return false;
        }
        let before: Vec<_> = if reader == 0 { (1..self.sources.len()).collect() } else { self.extended_files(reader) };
        !before.into_iter().any(|file| file != reader && self.works_out(file, (tree, at)))
    }

    /// Whether the modules nested in `tree` are among those that TLC comes to from the file: nested in it, or in what it or
    /// a module nested in it extends.
    fn comes_through(&self, file: usize, tree: usize) -> bool {
        let (mut todo, mut seen) = (vec![file], HashSet::new());
        while let Some(file) = todo.pop() {
            if file == tree {
                return true;
            }
            if seen.insert(file) {
                let t = self.tree(file);
                let extends = t.module_ids().flat_map(|m| &t[m].extends).filter_map(|&e| self.module(e, file));
                todo.extend(extends.filter(|&(of, m)| m == self.tree(of).main_module()).map(|(of, _)| of));
            }
        }
        false
    }

    /// Whether a file that `reader` extends has an unnamed `INSTANCE` of the nested module `of`, with no `WITH`. Its
    /// definitions are then among the reader's, and TLC works them out with those, before the reader's own: also where an
    /// `INSTANCE` names the file that they are written in.
    fn is_given(&self, reader: usize, of: ModuleAt) -> bool {
        let main = |file: usize| (file, self.tree(file).main_module().number().get());
        self.extended_files(reader).into_iter().any(|file| self.has_unnamed(main(file), of))
    }

    /// The files that the module of the file extends, and those that they do.
    fn extended_files(&self, file: usize) -> Vec<usize> {
        let (mut all, mut todo) = (Vec::new(), vec![(file, self.tree(file).main_module())]);
        let mut seen = HashSet::new();
        while let Some((tree, module)) = todo.pop() {
            for &e in &self.tree(tree)[module].extends {
                if let Some((tree, module)) = self.module(e, tree)
                    && seen.insert((tree, module.number().get()))
                {
                    all.push(tree);
                    todo.push((tree, module));
                }
            }
        }
        all
    }

    /// The constants and variables that `ctx` has something else for than `base` does, by where they are declared.
    fn moved(&mut self, ctx: usize, base: usize) -> HashSet<(usize, u32)> {
        let (has, there) = (self.sites(ctx), self.sites(base));
        // A constant that the config replaces is the same by either name: the line, or what it says.
        let stands = |a: &Bind<'t>| self.standing(a).unwrap_or_else(|| a.clone());
        let differs = |a: &Bind<'t>, b: &Bind<'t>| {
            let (a, b) = (stands(a), stands(b));
            !stand_for_same(&a, &b) && !self.is_same_literal(&a, &b)
        };
        has.iter().filter(|(site, a)| there.get(site).is_some_and(|b| differs(a, b))).map(|(&s, _)| s).collect()
    }

    /// Whether what `g` reads takes a constant that its context has something else for than `base` does: through what it
    /// names, in instances too, and only what is named there.
    fn reads_moved(&mut self, g: &Global, base: usize) -> Out<bool> {
        let moved = self.moved(g.ctx, base);
        if moved.is_empty() {
            return Ok(false);
        }
        let from = self.tree(g.tree).inside(g.def);
        let mut todo: Vec<Reading> = from.into_iter().map(|e| ((g.ctx, g.tree, e), None)).collect();
        let mut seen = HashSet::new();
        while let Some(at) = todo.pop() {
            let (ctx, tree, e) = at.0;
            if !seen.insert((ctx, tree, e.number().get())) {
                continue;
            }
            let (read, in_let) = self.what_is_read_in(at, g.ctx, &mut todo)?;
            match read {
                Read::Unknown | Read::Instance => return Ok(true),
                // Of a nested module, an instance in a `LET` may put something in place for what is around that module too.
                Read::Def(d, ..) if in_let && !self.is_of_file(&d) => return Ok(true),
                Read::Declared { site, put_there, .. } if !put_there && moved.contains(&site) => return Ok(true),
                Read::Declared { .. } | Read::Nothing => {}
                Read::Def(d, ..) => {
                    let inside = self.tree(d.tree).inside(d.def);
                    todo.extend(inside.into_iter().map(|e| ((d.ctx, d.tree, e), None)));
                }
            }
        }
        Ok(false)
    }

    /// Whether both are what one `WITH` puts for a constant, and that names nothing: it is the same in any context.
    fn is_same_literal(&self, a: &Bind<'t>, b: &Bind<'t>) -> bool {
        let (Bind::Op(a), Bind::Op(b)) = (a, b) else { return false };
        let Body::Expr(e) = a.body else { return false };
        if b.body != a.body || b.scope.tree != a.scope.tree || !a.params.is_empty() || !b.params.is_empty() {
            return false;
        }
        let t = self.tree(a.scope.tree);
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            match t[e] {
                Expr::Num(_) | Expr::Str(_) => {}
                Expr::Tuple(list) | Expr::SetEnum(list) => todo.extend(t.list(list)),
                _ => return false,
            }
        }
        true
    }

    /// Whether `d` is written in a file's own module, not in one nested in it.
    fn is_of_file(&self, d: &Global) -> bool {
        self.written_in_module(d.tree, d.def) == Some(self.tree(d.tree).main_module().number().get())
    }

    /// [`Compiler::what_is_read`], where what a `LET` has is followed too, where it is named. Also says whether what is
    /// read is of an `INSTANCE` in a `LET`.
    fn what_is_read_in(&mut self, ((ctx, tree, e), lets): Reading, top: usize, todo: &mut Vec<Reading>) -> Out<(Read, bool)> {
        let t = self.tree(tree);
        let lets = lets.or_else(|| self.walk_puts.get(&(tree, e.number().get())).cloned());
        if let Expr::Let(parts, body) = t[e] {
            let lets = Rc::new(Lets { tree, defs: t.let_defs(parts).collect(), around: lets });
            todo.push(((ctx, tree, body), Some(lets)));
            return Ok((Read::Nothing, false));
        }
        // A walk in another one, where that fills an instance, leaves it the `LET`s that it is in.
        let before = std::mem::replace(&mut self.walk_lets, lets.clone());
        let name = match t[e] {
            Expr::Name(_) => Some(t.word(e)),
            ref other => symbol(other),
        };
        if let Some((d, of)) = name.and_then(|n| self.in_lets(n)) {
            let inside = self.tree(of.tree).inside(d);
            todo.extend(inside.into_iter().map(|e| ((ctx, of.tree, e), Some(of.clone()))));
        }
        let mut more = Vec::new();
        let read = self.what_is_read((ctx, tree, e), top, &mut more);
        let local = match t[e] {
            Expr::Member(head, _) => self.instance_in_lets(tree, head),
            _ => None,
        };
        self.walk_lets.clone_from(&before);
        let read = read?;
        todo.extend(more.into_iter().map(|at| (at, lets.clone())));
        let Some((i, of)) = local else { return Ok((read, false)) };
        // What it puts for a constant or a variable may name what the `LET` has. It is looked at where that is read, but
        // for one of a module that the instanced one extends, which isn't followed to here.
        let it = &self.tree(of.tree)[i];
        let extends = self.module(it.module, of.tree).is_some_and(|(tree, m)| {
            let t = self.tree(tree);
            t[m].extends.iter().any(|&e| self.module(e, tree).is_some())
        });
        for &(_, e) in &it.with {
            self.walk_puts.insert((of.tree, e.number().get()), of.clone());
            if extends {
                todo.push(((ctx, of.tree, e), Some(of.clone())));
            }
        }
        // Without a `WITH`, a constant is what has its name there: that may be of the `LET`.
        let unsaid = self.unsaid(i, of.tree, ctx);
        self.walk_lets = Some(of);
        for (d, lets) in unsaid.into_iter().filter_map(|n| self.in_lets(n)) {
            todo.extend(self.tree(lets.tree).inside(d).map(|e| ((ctx, lets.tree, e), Some(lets.clone()))));
        }
        self.walk_lets = before;
        Ok((read, true))
    }

    /// What the expression reads itself, in `ctx`. What it is made of goes to `todo`, and so does what an instance that
    /// it goes into puts for a constant or a variable, which is not looked for above `top`.
    fn what_is_read(&mut self, (ctx, tree, e): (usize, usize, ExprId), top: usize, todo: &mut Vec<(usize, usize, ExprId)>) -> Out<Read> {
        let t = self.tree(tree);
        let name = match t[e] {
            Expr::Name(_) => t.word(e),
            Expr::Member(head, part) => {
                if let Expr::Call(_, args) = t[head] {
                    todo.extend(t.list(args).map(|a| (ctx, tree, a)));
                }
                // Of what isn't an instance that can be followed, a part of a definition say, anything may be read.
                let Some(of) = self.instance_named(head, tree, ctx)? else { return Ok(Read::Unknown) };
                // An instance of a module without constants and variables makes no copies.
                let copy = self.makes_copies(head, tree, ctx)?;
                let name = t.word(part);
                let first = of.iter().find(|p| p.names.as_ref().is_none_or(|n| n.contains(name)));
                let home = first.map_or_else(Home::default, |p| self.home(p));
                return Ok(match self.instance_part(of, name)? {
                    Some((Bind::Def(d), owner)) => Read::Def(d, copy, with_arguments(t, head), Some((owner, home))),
                    Some((Bind::Instance(_), _)) => Read::Nothing,
                    _ => Read::Unknown,
                });
            }
            ref other => {
                t.parts(e, &mut |p| todo.push((ctx, tree, p)));
                match other {
                    Expr::Instance(_) => return Ok(Read::Instance),
                    // What is called isn't among the parts.
                    Expr::Call(head, _) => {
                        todo.push((ctx, tree, *head));
                        return Ok(Read::Nothing);
                    }
                    Expr::Let(parts, _) => {
                        todo.extend(t.let_defs(*parts).flat_map(|d| t.inside(d)).map(|e| (ctx, tree, e)));
                        return Ok(Read::Nothing);
                    }
                    other => match symbol(other) {
                        Some(op) => op,
                        None => return Ok(Read::Nothing),
                    },
                }
            }
        };
        Ok(self.what_is_named(ctx, name, top, todo))
    }

    /// [`Compiler::what_is_read`] of a name in `ctx`.
    fn what_is_named(&mut self, mut ctx: usize, name: &str, top: usize, todo: &mut Vec<(usize, usize, ExprId)>) -> Read {
        // A constant or a variable of an instance that is gone into is what that puts there, read around it.
        while let Some(entry) = self.ctxs[ctx].get(name)
            && entry.site.is_some()
            && !self.is_around(ctx, top)
            && let Some((i, around)) = self.origins.get(&self.made_of(ctx))
        {
            let t = self.tree(around.tree);
            let bare = self.bare.contains(&self.made_of(ctx));
            if let Some(&(_, e)) = t[*i].with.iter().find(|(n, _)| !bare && t.name(*n) == name) {
                todo.push((around.ctx, around.tree, e));
                return Read::Nothing;
            }
            ctx = around.ctx;
        }
        let Some(entry) = self.ctxs[ctx].get(name) else { return Read::Nothing };
        if let Some(site) = entry.site {
            let inside = !self.is_around(ctx, top);
            let put_there = inside && self.origins.contains_key(&self.made_of(ctx));
            let stopped = inside && self.parts.contains_key(&self.made_of(ctx));
            return Read::Declared { site, put_there, stopped };
        }
        let mut bind = self.within(ctx, name);
        if let Some(Bind::Other(other)) = bind {
            bind = self.stands_for(other);
        }
        match bind {
            Some(Bind::Def(d)) => Read::Def(d.clone(), false, false, None),
            Some(Bind::Op(of)) => {
                if let Body::Expr(e) = of.body {
                    todo.push((of.scope.ctx, of.scope.tree, e));
                }
                Read::Nothing
            }
            _ => Read::Nothing,
        }
    }

    /// The operator of a standard module that `name` is in `ctx`, if it is one.
    fn builtin_named(&self, ctx: usize, name: &str) -> Option<Builtin> {
        let mut bind = self.within(ctx, name)?;
        if let Bind::Other(other) = bind {
            bind = self.stands_for(other)?;
        }
        if let Bind::Builtin(b) = bind { Some(*b) } else { None }
    }

    /// Whether `ctx` is `top`, or that of an instance that `top` is in: a nested module reads by its name what is defined
    /// around it, and what an instance puts for a constant there was put before `top`.
    fn is_around(&self, ctx: usize, mut top: usize) -> bool {
        while ctx != top {
            let Some((_, around)) = self.origins.get(&self.made_of(self.instance_of(top))) else { return false };
            top = around.ctx;
        }
        true
    }

    /// The definition that the walk has under `name` in the `LET`s around it, and the `LET`s that one is in.
    fn in_lets(&self, name: &str) -> Option<(DefId, Rc<Lets>)> {
        let mut lets = self.walk_lets.as_ref();
        while let Some(l) = lets {
            let t = self.tree(l.tree);
            if let Some(&d) = l.defs.iter().find(|&&d| t.name(t[d].name) == name) {
                return Some((d, l.clone()));
            }
            lets = l.around.as_ref();
        }
        None
    }

    /// The `INSTANCE` in a `LET` that `head` starts with, as `L` does `L(1)!J`.
    fn instance_in_lets(&self, tree: usize, mut head: ExprId) -> Option<(InstanceId, Rc<Lets>)> {
        let t = self.tree(tree);
        while let Expr::Call(inner, _) | Expr::Member(inner, _) = t[head] {
            head = inner;
        }
        let (d, lets) = self.in_lets(t.word(head))?;
        let t = self.tree(lets.tree);
        match t[t[d].body] {
            Expr::Instance(i) => Some((i, lets)),
            _ => None,
        }
    }

    /// Whether there may be anything for [`Compiler::refuse_what_waits`].
    fn may_wait(&self) -> bool {
        // Only a module that is nested and declares nothing has such a definition, if TLC comes to it, and only an instance
        // puts something else for a constant.
        !self.instanced.is_empty()
            && (0..self.sources.len()).any(|tree| {
                let t = self.tree(tree);
                let main = t.main_module().number().get();
                let mut free = t.module_ids().filter(|&m| m.number().get() != main && !self.declares(tree, m, &mut HashSet::new()));
                free.any(|m| !matches!(self.had(None, (tree, m.number().get())), Had::No))
            })
    }

    /// Refuses what [`Compiler::def_here`] can't follow: a definition of a module that is nested and has no constant or
    /// variable of its own is worked out before the first state, but what reads it by its name before that. A definition
    /// that is worked out then does. One with arguments or of a state doesn't, and reads what TLC worked out, with the
    /// spec's constants: where an instance has something else, that isn't what this has.
    fn refuse_what_waits(&mut self) -> Out<()> {
        if !self.may_wait() {
            return Ok(());
        }
        let mut todo = Vec::new();
        for (e, scope) in std::mem::take(&mut self.asked_of) {
            if self.level(e, &scope)? & STEADY != 0 {
                todo.push((scope.ctx, scope.tree, e));
            }
        }
        self.what_waits(todo)?.map_or(Ok(()), fault)
    }

    /// Why what is read after the first state, in `todo`, can't be checked as [`Compiler::refuse_what_waits`] says, if it can't.
    fn what_waits(&mut self, todo: Vec<(usize, usize, ExprId)>) -> Out<Option<String>> {
        if !self.may_wait() {
            return Ok(None);
        }
        let root = self.modules[&(0, self.tree(0).main_module().number().get())];
        // Only what is read is followed: what a `LET` has where it is named. That ends: there is one
        // context for each instance and each way of reading a definition, no more than `WALKED` of them, and each
        // expression is looked at once in each.
        // With each goes where TLC is when it reads that, if that is before the first state.
        let mut todo: Vec<(Reading, Option<Reader>)> = todo.into_iter().map(|at| ((at, None), None)).collect();
        let mut seen = HashSet::new();
        let mut read_in = HashMap::new();
        let made = self.ctxs.len();
        let mut more = Vec::new();
        while let Some((at, reader)) = todo.pop() {
            let (ctx, tree, e) = at.0;
            if !seen.insert((ctx, tree, e.number().get(), reader)) {
                continue;
            }
            if self.ctxs.len() - made > WALKED {
                return Ok(Some("there are too many instances of instances here to check what reads a nested module's definitions".into()));
            }
            let (read, in_let) = self.what_is_read_in(at, usize::MAX, &mut more)?;
            todo.extend(more.drain(..).map(|at| (at, reader)));
            // `I!P` is the instance's copy to TLC, unlike `P` read by its name.
            let by_name = !matches!(self.tree(tree)[e], Expr::Member(..));
            let Read::Def(d, copy, given, member) = read else { continue };
            let in_tree = d.tree;
            let parts: Vec<_> = self.tree(d.tree).inside(d.def).collect();
            let inside = |ctx: usize, reader| parts.iter().map(move |&e| (((ctx, in_tree, e), None), reader));
            // Nothing of an instance in a `LET` is worked out before.
            if in_let {
                todo.extend(inside(d.ctx, reader));
                continue;
            }
            let (owner, Home { module: home, local, unit, passed, .. }) = member.unwrap_or((d.owner, Home::default()));
            let around = self.around_what_passed(&d, root, &passed)?;
            if !around.is_empty() {
                let here = self.def_here(&Global { owner, ..(*d).clone() }, ctx, true)?;
                let Some(all) = self.reads_as_around(here, &around)? else { return Ok(Some(self.has_the_specs(&d))) };
                for g in all {
                    todo.extend(self.tree(g.tree).inside(g.def).map(|e| (((g.ctx, g.tree, e), None), reader)));
                }
                continue;
            }
            // A copy is a definition of its own, which has what the instance says.
            let read = if copy {
                d.ctx
            } else if let Some(&read) = read_in.get(&(d.ctx, ctx, owner)) {
                read
            } else {
                let read = self.under(d.ctx, ctx, owner)?;
                read_in.insert((d.ctx, ctx, owner), read);
                read
            };
            let Some(at) = home.or_else(|| self.home_by_name(&d)) else { continue };
            let of = Global { owner: if by_name { d.owner } else { home }, ..(*d).clone() };
            let is_early = !given && !self.is_instanced(at) && self.may_be_first(&of, (by_name || !copy).then_some(root))?;
            if !is_early {
                todo.extend(inside(read, reader));
                continue;
            }
            // Of a file's own module, one read by its name is the spec's too, and another is worked out with that.
            let of_file = at.1 == self.tree(at.0).main_module().number().get();
            let there = if by_name { None } else { self.worked_out_with(&d, at, local, unit)? };
            if of_file && !by_name && there.is_none() {
                todo.extend(inside(read, reader));
                continue;
            }
            // Whether TLC has worked it out by then, and whether this takes it for one that is still to come.
            let had = if of_file { Had::Yes } else { self.had(reader, at) };
            let held = if by_name { d.owner.filter(|_| !self.is_not_copied(&d)).unwrap_or(at) } else { owner.unwrap_or(at) };
            let waits = self.is_instanced(held) || self.comes_first(held, ctx, !self.is_through_unnamed(d.ctx));
            let made_by = (!by_name || d.owner == Some(at)).then_some(at);
            let base = self.under(d.ctx, root, made_by)?;
            // What one that is worked out by then reads was read when TLC came to it, not where this names it (#321).
            if by_name && (of_file || matches!((&had, waits), (Had::Yes, false))) {
                let own = self.worked_out_by_name(&d, held)?;
                todo.extend(self.first_of(reader, own).into_iter().flat_map(|reader| inside(base, reader)));
                continue;
            }
            let read = match (had, waits) {
                // This has it with the spec's constants around it too: see [`Compiler::def_here`].
                (Had::Yes, false) if there.is_some() => self.under(d.ctx, root, owner)?,
                // One that TLC has not come to there is worked out with what reads it.
                (Had::No, true) => {
                    todo.extend(inside(read, reader));
                    continue;
                }
                _ => read,
            };
            let read = Global { ctx: read, ..(*d).clone() };
            if read.ctx != base && self.reads_moved(&read, base)? {
                return Ok(Some(self.has_the_specs(&d)));
            }
            // What an instance in a nested module has of another is worked out with what TLC has by then.
            let own = if by_name { self.worked_out_by_name(&d, held)? } else { there };
            todo.extend(self.first_of(reader, own).into_iter().flat_map(|reader| inside(read.ctx, reader)));
        }
        Ok(None)
    }

    /// Why `d` can't be checked where TLC has the spec's constants in it, and an instance says something else.
    fn has_the_specs(&self, d: &Global) -> String {
        let t = self.tree(d.tree);
        format!(
            "`{}`, of a nested module, is read by what has arguments or reads a variable, where an instance has something else for a constant it reads: TLC has the value it has in the spec's module, which isn't what the instance says, so it can't be checked",
            t.name(t[d.def].name)
        )
    }

    /// The contexts that TLC reads `d` in, as in `I!Op`, where it reads a constant that an unnamed `INSTANCE` puts something
    /// else for and that doesn't reach it ([`Home::passed`]): what is around the `INSTANCE`, or else what the spec has.
    fn around_what_passed(&mut self, d: &Global, root: usize, passed: &[(ModuleAt, usize)]) -> Out<Vec<usize>> {
        let mut all = Vec::new();
        for &(of, around) in passed {
            let base = self.under(d.ctx, root, Some(of))?;
            let base = self.under(base, around, Some(of))?;
            if base != d.ctx && self.reads_moved(d, base)? {
                all.push(base);
            }
        }
        Ok(all)
    }

    /// Whether `g` has what it has in each of `around`, though its own context has something else for a constant: it then
    /// names none of those itself, only definitions that are worked out with what the spec has ([`Compiler::def_here`]).
    /// Gives the definitions to go on from, which read nothing else than in `around`, or nothing if that isn't sure.
    fn reads_as_around(&mut self, g: Rc<Global>, around: &[usize]) -> Out<Option<Vec<Rc<Global>>>> {
        let (mut todo, mut seen, mut same) = (vec![g], HashSet::new(), Vec::new());
        while let Some(g) = todo.pop() {
            if !seen.insert(key(&g)) {
                continue;
            }
            // If it can't be worked out before the first state, it is read where it is used.
            if g.otherwise.is_some() && !matches!(self.worked_out_early(&g)?, Early::Works) {
                return Ok(None);
            }
            let (mut moved, mut is_moved) = (HashSet::new(), false);
            for &base in around {
                moved.extend(self.moved(g.ctx, base));
                is_moved |= self.reads_moved(&g, base)?;
            }
            if !is_moved {
                same.push(g);
                continue;
            }
            let mut parts: Vec<Reading> = self.tree(g.tree).inside(g.def).map(|e| ((g.ctx, g.tree, e), None)).collect();
            // What a `LET` has is followed where it is named, and may name itself.
            let mut looked_at = HashSet::new();
            while let Some(at) = parts.pop() {
                let (ctx, tree, e) = at.0;
                if !looked_at.insert((ctx, tree, e.number().get())) {
                    continue;
                }
                match self.what_is_read_in(at, g.ctx, &mut parts)? {
                    (Read::Nothing, false) => {}
                    (Read::Declared { site, put_there: false, stopped: false }, false) if !moved.contains(&site) => {}
                    (Read::Def(d, _, _, None), false) => todo.push(self.def_here(&d, g.ctx, false)?),
                    _ => return Ok(None),
                }
            }
        }
        Ok(Some(same))
    }

    /// When TLC works out `I!Op`, which is `d`, before the first state, if that is sure: SANY has it of `home`,
    /// by the unit `unit`, and only that module has it if it is `local`.
    fn worked_out_with(&mut self, d: &Global, home: ModuleAt, local: bool, unit: Option<usize>) -> Out<Option<Reader>> {
        // Where an unnamed instance has something else for a constant, TLC has the spec's in what that gives of a nested
        // module (#264).
        let is_copy = self.home_by_name(d).is_some_and(|at| Some(at) == d.owner);
        if d.owner.is_some() && !is_copy && self.is_through_unnamed(d.ctx) {
            return Ok(None);
        }
        let copy = Global { owner: Some(home), ..d.clone() };
        if !self.is_constant_level(&copy)? || !matches!(self.worked_out_early(&copy)?, Early::Works) {
            return Ok(None);
        }
        let main = |file: usize| self.tree(file).main_module().number().get();
        let nested = home.1 != main(home.0);
        let file = if nested {
            self.file_order.iter().copied().find(|&f| self.goes_through(f) && self.comes_through(f, home.0))
        } else {
            Some(home.0)
        };
        // An unnamed `INSTANCE` gives the file's module what a nested one without constants and variables defines: TLC works
        // that out with the file's own definitions, before it comes to those of the modules nested there (#283). It doesn't
        // give what is `LOCAL` there.
        let is_given = |file| !local && self.is_free_nested(home) && self.has_unnamed((file, main(file)), home);
        Ok(file.map(|file| {
            let is_given = nested && is_given(file);
            let unit = match file {
                // The units up to the one that gives it: what else that one gives may come first.
                0 if is_given => {
                    let units = self.tree(0)[self.tree(0).main_module()].units.iter().enumerate();
                    let after = units.filter(|(_, u)| matches!(u, Unit::Instance { local: false, .. })).map(|(n, _)| n + 1);
                    std::iter::once(0).chain(after).find(|&n| self.leads_to(0, home, Some(n)))
                }
                0 if !nested => unit,
                _ => None,
            };
            Reader { file, nested: nested && !is_given, unit }
        }))
    }

    /// [`Compiler::worked_out_with`] of `d` where it is read by its name, as a definition of the module `held`: the one it is
    /// written in, or one that has a copy of it by an unnamed `INSTANCE`.
    fn worked_out_by_name(&mut self, d: &Global, held: ModuleAt) -> Out<Option<Reader>> {
        let t = self.tree(d.tree);
        let unit = if let Some(at) = self.written_in_module(d.tree, d.def).filter(|&at| (d.tree, at) != held) {
            let t = self.tree(held.0);
            let gives = |u: &Unit| {
                let Unit::Instance { instance, .. } = *u else { return false };
                let Some((tree, m)) = self.module(t[instance].module, held.0) else { return false };
                let (by, of) = ((tree, m.number().get()), (d.tree, at));
                by == of || self.has_unnamed(by, of)
            };
            let module = t.module_ids().find(|m| m.number().get() == held.1);
            module.and_then(|m| t[m].units.iter().position(gives)).map(|unit| unit + 1)
        } else {
            let is_it = |u: &Unit| matches!(u, Unit::Def(def) if *def == d.def);
            t.module_ids().find_map(|m| t[m].units.iter().position(is_it))
        };
        self.worked_out_with(d, held, t[d.def].local, unit)
    }

    /// Where TLC comes to a definition first, if it comes to what reads it at `reader` and to the definition itself at `own`:
    /// it works out there what it has no value for yet. Both, if it isn't sure which is first.
    fn first_of(&self, reader: Option<Reader>, own: Option<Reader>) -> Vec<Option<Reader>> {
        let (Some(by), Some(at)) = (reader, own) else { return vec![own] };
        let place = |r: Reader| (self.file_order.iter().position(|&f| f == r.file), r.nested);
        let units = || by.unit.zip(at.unit).map_or(Ordering::Equal, |(by, at)| by.cmp(&at));
        match place(by).cmp(&place(at)).then_with(units) {
            Ordering::Less => vec![reader],
            Ordering::Greater => vec![own],
            Ordering::Equal if by == at => vec![own],
            Ordering::Equal => vec![reader, own],
        }
    }

    /// Whether TLC goes through the definitions of the file's module: not if it is instanced, and has constants or variables.
    fn goes_through(&self, file: usize) -> bool {
        !self.is_instanced((file, self.tree(file).main_module().number().get()))
    }

    /// Whether TLC has worked out what the nested module `of` defines when it is at what reads it: after all, if that isn't
    /// before the first state.
    fn had(&self, reader: Option<Reader>, of: ModuleAt) -> Had {
        let before = self.file_order.iter().copied().take_while(|&f| reader.is_none_or(|r| r.file != f));
        let before: Vec<_> = before.filter(|&f| self.goes_through(f)).collect();
        if before.iter().any(|&f| self.comes_through(f, of.0)) || reader.is_some_and(|r| self.is_given(r.file, of)) {
            return Had::Yes;
        }
        // Of two nested modules, either may come first, and so may what an unnamed `INSTANCE` gives and what reads it. But TLC
        // takes the definitions of the spec's own module in the order that they are written in, before those of its nested ones.
        let may = reader.is_some_and(|r| r.nested && self.comes_through(r.file, of.0) || self.leads_to(r.file, of, r.unit));
        if may || before.iter().any(|&f| self.leads_to(f, of, None)) { Had::Maybe } else { Had::No }
    }

    /// Whether an unnamed `INSTANCE` in the file, or in what it goes on to, leads to the module `of`: SANY then may have what
    /// that one defines among what the file does. A `LOCAL` one doesn't: it makes copies. With `until`, only by what the
    /// file's own module extends and its units before that one.
    fn leads_to(&self, file: usize, of: ModuleAt, until: Option<usize>) -> bool {
        let main = (file, self.tree(file).main_module());
        let is_asked = |m: ModuleId| (file, m.number().get()) != of && (until.is_none() || m == main.1);
        let mut todo: Vec<_> = self.tree(file).module_ids().filter(|&m| is_asked(m)).map(|m| (file, m)).collect();
        let mut seen = HashSet::new();
        while let Some((tree, module)) = todo.pop() {
            if !seen.insert((tree, module.number().get())) {
                continue;
            }
            let t = self.tree(tree);
            let units = until.filter(|_| (tree, module) == main).unwrap_or(t[module].units.len());
            let given = t[module].units.iter().take(units).filter_map(|u| match *u {
                Unit::Instance { instance, local: false } => Some(t[instance].module),
                _ => None,
            });
            for (tree, module) in given.chain(t[module].extends.iter().copied()).filter_map(|name| self.module(name, tree)) {
                if (tree, module.number().get()) == of {
                    return true;
                }
                todo.push((tree, module));
            }
        }
        false
    }

    /// Whether `d` is one that TLC may work out before the first state. Where it is read by its name, TLC does that with
    /// what the spec's module, `root`, has: where an instance puts a variable for a constant, that is still a constant then.
    fn may_be_first(&mut self, d: &Global, root: Option<usize>) -> Out<bool> {
        let def = &self.tree(d.tree)[d.def];
        let owner = d.owner.or_else(|| self.module_of(d.ctx));
        if !def.params.is_empty()
            || d.owner.is_some_and(|owner| self.has_arguments(d.ctx, owner))
            || owner.is_some_and(|owner| self.is_instanced(owner))
        {
            return Ok(false);
        }
        let ctx = match root {
            Some(root) => self.under(d.ctx, root, d.owner)?,
            None => d.ctx,
        };
        let there = Global { ctx, ..d.clone() };
        Ok(self.is_constant_level(&there)? && !matches!(self.worked_out_early(&there)?, Early::Fails))
    }

    /// Whether an unnamed `INSTANCE` of a module with constants or variables is on the way to `ctx`.
    fn is_through_unnamed(&self, mut ctx: usize) -> bool {
        while let Some((i, around)) = self.origins.get(&self.made_of(self.instance_of(ctx))) {
            if self.is_unnamed(*i, around.tree) && self.copies(*i, around.tree) {
                return true;
            }
            ctx = around.ctx;
        }
        false
    }

    /// Whether an instance on the way of `head`, as in `head!Op`, is of a module with constants or variables.
    fn makes_copies(&mut self, head: ExprId, tree: usize, ctx: usize) -> Out<bool> {
        let t = self.tree(tree);
        if let Expr::Call(head, _) | Expr::Member(head, _) = t[head]
            && self.makes_copies(head, tree, ctx)?
        {
            return Ok(true);
        }
        let Some(parts) = self.instance_named(head, tree, ctx)? else { return Ok(false) };
        Ok(parts.iter().any(|part| {
            let Body::Instance(i) = part.of.body else { return false };
            self.copies(i, part.of.scope.tree) || self.home(part).copied
        }))
    }

    /// Whether the `INSTANCE` is of a module with constants or variables.
    fn copies(&self, i: InstanceId, tree: usize) -> bool {
        self.module(self.tree(tree)[i].module, tree).is_some_and(|(tree, m)| self.declares(tree, m, &mut HashSet::new()))
    }

    /// The module that SANY has `I!Op` of, for an instance `I`, and what the unnamed `INSTANCE`s on the way did with that:
    /// a named one always has definitions of its own, and an unnamed one copies those of a module with constants or
    /// variables, and gives others themselves.
    fn home(&self, part: &Part<'t>) -> Home {
        let mut home = Home::default();
        if let Body::Instance(i) = part.of.body {
            self.set_home(&mut home, i, part.of.scope.tree);
        }
        let Some(owner) = part.owner else { return home };
        let mut ctx = part.of.scope.ctx;
        while !self.is_within(ctx, owner)
            && let Some((i, around)) = self.origins.get(&self.made_of(self.instance_of(ctx)))
        {
            let unnamed = self.is_unnamed(*i, around.tree);
            if !unnamed || home.module.is_some_and(|at| self.declares_at(at)) {
                self.set_home(&mut home, *i, around.tree);
                home.copied |= self.copies(*i, around.tree);
            } else if self.copies(*i, around.tree)
                && let Some((tree, module)) = self.module(self.tree(around.tree)[*i].module, around.tree)
            {
                home.passed.push(((tree, module.number().get()), around.ctx));
            }
            ctx = around.ctx;
        }
        home
    }

    /// Makes the home that of what the `INSTANCE` makes.
    fn set_home(&self, home: &mut Home, i: InstanceId, tree: usize) {
        (home.module, home.unit) = self.unit_with(i, tree).unzip();
        home.local = self.is_local(i, tree);
    }

    /// Whether the module has constants or variables.
    fn declares_at(&self, (tree, at): ModuleAt) -> bool {
        let module = self.tree(tree).module_ids().find(|m| m.number().get() == at);
        module.is_some_and(|m| self.declares(tree, m, &mut HashSet::new()))
    }

    /// The module that SANY has `d` of, where it is read by its name: an unnamed instance gives the definitions of a module
    /// without constants and variables themselves, and copies of others.
    fn home_by_name(&self, d: &Global) -> Option<ModuleAt> {
        let at = (d.tree, self.written_in_module(d.tree, d.def)?);
        Some(d.owner.filter(|_| self.declares_at(at)).unwrap_or(at))
    }

    /// Whether the `INSTANCE` is a unit without a name.
    fn is_unnamed(&self, i: InstanceId, tree: usize) -> bool {
        let t = self.tree(tree);
        t.module_ids().flat_map(|m| &t[m].units).any(|u| matches!(u, Unit::Instance { instance, .. } if *instance == i))
    }

    /// What the instance that `head` names in `ctx`, as in `head!Op`, is made of, whatever its arguments.
    fn instance_named(&mut self, head: ExprId, tree: usize, ctx: usize) -> Out<Option<Vec<Part<'t>>>> {
        let t = self.tree(tree);
        let bind = match t[head] {
            Expr::Call(head, _) => return self.instance_named(head, tree, ctx),
            Expr::Member(head, part) => match self.instance_named(head, tree, ctx)? {
                Some(of) => self.instance_part(of, t.word(part))?.map(|(bind, _)| bind),
                None => None,
            },
            _ => match self.instance_in_lets(tree, head) {
                Some((i, of)) => {
                    let t = self.tree(of.tree);
                    let mut named = self.in_lets(t.word(head)).map_or_else(Vec::new, |(d, _)| params(t, &t[d]));
                    named.extend(self.unsaid(i, of.tree, ctx).into_iter().map(|n| (n, 0)));
                    let scope = Scope { names: None, ctx, tree: of.tree, primed: false };
                    let of = Closure { params: named, body: Body::Instance(i), scope };
                    let part = Part { of: Rc::new(of), names: None, unnamed: false, local: false, owner: None, around: false };
                    Some(Bind::Instance(Rc::new([part])))
                }
                None => self.within(ctx, t.word(head)).cloned(),
            },
        };
        Ok(match bind {
            Some(Bind::Instance(parts)) => Some(parts.to_vec()),
            _ => None,
        })
    }

    /// The context of an instance, whatever its arguments.
    fn gone_into(&mut self, c: &Closure<'t>) -> Out<Option<usize>> {
        let Body::Instance(i) = c.body else { return Ok(None) };
        // One for each, whatever it is given: with arguments, `instance_ctx` would make a new one every time.
        let at = (c.scope.ctx, c.scope.tree, i.number().get());
        if let Some(&ctx) = self.walk_instances.get(&at) {
            return Ok(Some(ctx));
        }
        let inside = c.params.iter().fold(c.scope.clone(), |s, &(n, _)| s.with(n, Bind::Const(FALSE)));
        let ctx = self.instance_ctx(i, &inside)?;
        self.walk_instances.insert(at, ctx);
        Ok(Some(ctx))
    }

    /// What the instance has under `name`, and the module with the first `INSTANCE` that leads there, which the
    /// instances among it carry on.
    fn instance_part(&mut self, parts: Vec<Part<'t>>, name: &str) -> Out<Option<(Bind<'t>, Option<ModuleAt>)>> {
        let Some(part) = parts.iter().find(|p| p.names.as_ref().is_none_or(|n| n.contains(name))) else { return Ok(None) };
        let c = part.of.clone();
        let owner = part.owner.or_else(|| self.written_instance(&c).or_else(|| self.module_of(c.scope.ctx)));
        let Some(ctx) = self.gone_into(&c)? else { return Ok(None) };
        let bind = self.ctxs[ctx].get(name).and_then(Entry::given).map(|n| n.plain);
        Ok(bind.map(|bind| match bind {
            Bind::Instance(parts) => (Bind::Instance(parts.iter().map(|p| Part { owner, ..p.clone() }).collect()), owner),
            other => (other, owner),
        }))
    }

    /// Whether `g` is of constant level, as TLC has it before the first state: there a variable for which the copy that
    /// leads to it puts a constant is one.
    fn is_constant_level(&mut self, g: &Global) -> Out<bool> {
        Ok(self.early_level(g)? & STEADY == 0)
    }

    /// The level of `g` as TLC has it before the first state.
    fn early_level(&mut self, g: &Global) -> Out<u8> {
        let round = std::mem::take(&mut self.leveled);
        let before = self.precomputing.replace(self.precomputing == Some(true) || g.owner.is_some());
        let level = self.global_level(g);
        self.precomputing = before;
        self.leveled = round;
        level
    }

    /// Whether an `INSTANCE` names the module, and it has constants or variables.
    fn is_instanced(&self, (tree, at): ModuleAt) -> bool {
        let t = self.tree(tree);
        // The spec's own module is no instance's, whatever `INSTANCE` names one within it.
        if (tree == 0 && at == t.main_module().number().get()) || !self.instanced.contains(&(tree, at)) {
            return false;
        }
        t.module_ids().find(|m| m.number().get() == at).is_some_and(|m| self.declares(tree, m, &mut HashSet::new()))
    }

    /// `bind`, which the context of `scope` has for a name of a definition or an instance, as it is read there.
    fn here(&mut self, bind: Bind<'t>, scope: &Scope<'t>) -> Out<Bind<'t>> {
        // Without an instance every context has the same constants and variables.
        if self.instanced.is_empty() {
            return Ok(bind);
        }
        Ok(match bind {
            Bind::Def(g) => Bind::Def(self.def_here(&g, scope.ctx, false)?),
            Bind::Op(of) => {
                let ctx = self.under(of.scope.ctx, scope.ctx, None)?;
                if ctx == of.scope.ctx {
                    Bind::Op(of)
                } else {
                    let scope = Scope { ctx, ..of.scope.clone() };
                    Bind::Op(Rc::new(Closure { params: of.params.clone(), body: of.body, scope }))
                }
            }
            Bind::Instance(parts) => {
                let mut all = Vec::new();
                for p in parts.iter() {
                    let ctx = self.under(p.of.scope.ctx, scope.ctx, p.owner)?;
                    let scope = Scope { ctx, ..p.of.scope.clone() };
                    let of = Closure { params: p.of.params.clone(), body: p.of.body, scope };
                    all.push(Part { of: Rc::new(of), ..p.clone() });
                }
                Bind::Instance(all.into())
            }
            other => other,
        })
    }

    /// For a context that is made again, what it has for the constant or variable `name`, which is declared at `site`.
    fn stays(&mut self, w: &Instanced<'t>, site: (usize, u32), name: &'t str) -> Out<Option<Bind<'t>>> {
        let Some(instead) = &w.instead else { return Ok(None) };
        if let Some(bind) = instead.get(&site) {
            return Ok(Some(bind.clone()));
        }
        // What the config puts there may not be defined yet, and to find it here could make the same context again in this one.
        if let Some(bind @ (Bind::Other(_) | Bind::Later(..))) = self.within(w.scope.ctx, name) {
            return Ok(Some(bind.clone()));
        }
        match self.put_for(name, &w.scope) {
            Some(bind) => Ok(Some(bind)),
            None => fault(format!("the instance doesn't say what `{name}` is")),
        }
    }

    /// Adds to the modules that `ctx` sees those that `other` does, which is around it or which it extends. What it has
    /// of one already counts, but for one from around that it extends too: in an instance that is another context.
    fn see_also(&mut self, ctx: usize, other: usize, around: bool) {
        let more = self.sees.get(&other).cloned().unwrap_or_default();
        let all = self.sees.entry(ctx).or_default();
        for seen in more {
            let seen = Seen { around: around || seen.around, ..seen };
            match all.iter_mut().find(|s| s.module == seen.module) {
                Some(had) if had.around && !seen.around => *had = seen,
                Some(_) => {}
                None => all.push(seen),
            }
        }
    }

    /// Notes what `ctx` has where the module `inner` starts: not what is around it and only named after it, nor an
    /// instance that an unnamed one has from its module, as a definition takes the place of that.
    fn note_before(&mut self, ctx: usize, tree: usize, inner: ModuleId) {
        let stays = |e: &Entry<'t>| e.of != Of::Around && !matches!(e.own, Bind::Instance(_));
        let there = self.ctxs[ctx].iter().filter(|(_, e)| stays(e)).map(|(&n, _)| n).collect();
        self.before.insert((tree, inner.number().get()), there);
        let parts = |e: &Entry<'t>| if let Bind::Instance(all) = &e.own { Some(all.len()) } else { None };
        let parts = self.ctxs[ctx].iter().filter_map(|(&n, e)| Some((n, parts(e)?))).collect();
        self.before_parts.insert((tree, inner.number().get()), parts);
    }

    /// Names what an assumption or a theorem says.
    fn fact(&mut self, ctx: usize, tree: usize, name: &'t str, e: ExprId) {
        let scope = Scope { names: None, ctx, tree, primed: false };
        let bind = Bind::Op(Rc::new(Closure { params: Vec::new(), body: Body::Expr(e), scope }));
        self.put(ctx, name, Entry::new(bind, Of::Defined), false);
    }

    /// Gives `ctx` the names of a module that its own extends. In an instance that module has a context of its own too,
    /// one however often it is extended.
    fn extend(&mut self, ctx: usize, tree: usize, module: Span, with: Option<&Instanced<'t>>) -> Out<()> {
        let from = if let Some(from) = self.standard_ctx(module, tree) {
            from
        } else {
            let name = self.tree(tree).text(module);
            let Some((other, module)) = self.module(module, tree) else { return fault(format!("no module `{name}`")) };
            if let Some(w) = with { self.part_ctx(ctx, other, module, w)? } else { self.module_ctx(other, module)? }
        };
        self.see_also(ctx, from, false);
        let all: Vec<_> = self.ctxs[from].iter().filter_map(|(&n, b)| Some((n, b.given()?))).collect();
        for (name, named) in all {
            let twice = |n: &Entry<'t>| n.of == Of::Declared && named.of == Of::Declared && n.site != named.site;
            if self.ctxs[ctx].get(name).is_some_and(twice) {
                return fault(format!(
                    "two of the modules that this one extends declare `{name}`: to TLC they are two, and only one of them has a value"
                ));
            }
            self.put(ctx, name, named, true);
        }
        Ok(())
    }

    fn part_ctx(&mut self, of: usize, tree: usize, module: ModuleId, with: &Instanced<'t>) -> Out<usize> {
        let at = (tree, module.number().get());
        if let Some(&ctx) = with.made.borrow().get(&at) {
            return Ok(ctx);
        }
        let ctx = self.ctxs.len();
        self.ctxs.push(HashMap::new());
        with.made.borrow_mut().insert(at, ctx);
        let instance = self.instance_of(of);
        self.parts.insert(ctx, instance);
        self.part_modules.insert(ctx, at);
        self.part_ctxs.insert((instance, at), ctx);
        if self.inner.contains(&of) {
            self.inner.insert(ctx);
        }
        self.in_instance.insert(ctx);
        self.fill(ctx, tree, module, Some(with))?;
        Ok(ctx)
    }

    /// A variable of the instance with this context that stands for `bind`, and has values of its own.
    fn mapped(&mut self, ctx: usize, bind: Bind<'t>) -> Bind<'t> {
        self.p.mapped += 1;
        let of = self.instance_of(ctx);
        self.mapping.insert(of);
        Bind::Mapped(MAPPED + self.p.mapped - 1, of, Rc::new(bind))
    }

    /// The context of the instance that `ctx` is a part of, or `ctx`.
    fn instance_of(&self, ctx: usize) -> usize {
        self.parts.get(&ctx).copied().unwrap_or(ctx)
    }

    /// The context of `INSTANCE M WITH ...` where `scope` is.
    fn instance_ctx(&mut self, i: InstanceId, scope: &Scope<'t>) -> Out<usize> {
        self.instance_of_kind(i, scope, false)
    }

    /// [`Compiler::instance_ctx`], or with `bare` the same with no `WITH` put in place.
    fn instance_of_kind(&mut self, i: InstanceId, scope: &Scope<'t>, bare: bool) -> Out<usize> {
        let at = (scope.ctx, scope.tree, i.number().get());
        let made = if bare { &self.bare_instances } else { &self.instances };
        if scope.names.is_none()
            && let Some(&ctx) = made.get(&at)
        {
            return Ok(ctx);
        }
        let around = (self.leveling && scope.names.is_some()).then(|| (at, scope.primed, scope.around()));
        if let Some((ctx, _)) = around.as_ref().and_then(|a| self.level_instances.get(a)) {
            return Ok(*ctx);
        }
        let t = self.tree(scope.tree);
        let instance = &t[i];
        let name = t.text(instance.module);
        if let Some(ctx) = self.standard_ctx(instance.module, scope.tree) {
            return Ok(ctx);
        }
        let ctx = self.ctxs.len();
        self.ctxs.push(HashMap::new());
        if bare {
            self.bare.insert(ctx);
        }
        if scope.names.is_none() {
            let made = if bare { &mut self.bare_instances } else { &mut self.instances };
            made.insert(at, ctx);
        }
        if let Some(around) = around {
            self.level_instances.insert(around, (ctx, scope.clone()));
        }
        if scope.names.is_some() || self.inner.contains(&scope.ctx) {
            self.inner.insert(ctx);
        }
        self.origins.insert(ctx, (i, scope.clone()));
        let with = Instanced {
            with: instance.with.iter().map(|&(n, e)| (t.name(n), e)).collect(),
            instead: None,
            bare,
            until: None,
            scope: scope.clone(),
            made: RefCell::default(),
            taken: RefCell::default(),
            moved: RefCell::default(),
        };
        let Some((tree, module)) = self.module(instance.module, scope.tree) else { return fault(format!("no module `{name}`")) };
        self.in_instance.insert(ctx);
        self.fill(ctx, tree, module, Some(&with))?;
        self.note_moved(ctx, &with);
        Ok(ctx)
    }

    /// What an instanced module's constant or variable stands for, which is declared at `site` and takes `arity` arguments.
    fn instanced(&mut self, w: &Instanced<'t>, name: &'t str, site: (usize, u32), arity: u32) -> Out<Bind<'t>> {
        if w.bare
            && let Some(bind) = self.around_it(name, site, w.scope.ctx)
        {
            return Ok(bind);
        }
        if let Some(&(_, e)) = w.with.iter().find(|(n, _)| *n == name) {
            // A value is read where it is used, but what takes arguments must be an operator.
            let t = self.tree(w.scope.tree);
            if arity > 0
                && let Expr::Name(_) = t[e]
                && let Some(later) = self.later(t.word(e), &w.scope)
            {
                return Ok(later);
            }
            return self.argument(e, &w.scope);
        }
        if arity > 0
            && let Some(later) = self.later(name, &w.scope)
        {
            return Ok(later);
        }
        match self.find(name, &w.scope)? {
            Some(_) if self.is_undone(name, &w.scope)? => undone(name),
            Some(b) => Ok(b),
            None => match self.later(name, &w.scope) {
                Some(later) => Ok(later),
                None => fault(format!("the instance doesn't say what `{name}` is")),
            },
        }
    }

    /// What `ctx` has for the constant or variable `name` that is declared at `site`, or the nearest place around the
    /// instance that it is of that has it, or the spec's module. Another of the same name is another one, as in TLC. Where
    /// none has it, TLC reads a variable by its name: it is the spec's. It fails for a constant.
    fn around_it(&self, name: &str, site: (usize, u32), mut ctx: usize) -> Option<Bind<'t>> {
        let declared = |ctx: usize| self.ctxs[ctx].get(name).filter(|e| e.site == Some(site)).map(|e| e.bind.clone());
        loop {
            if let Some(bind) = declared(ctx) {
                return Some(bind);
            }
            let Some((_, around)) = self.origins.get(&self.made_of(self.instance_of(ctx))) else { break };
            ctx = around.ctx;
        }
        let root = self.modules[&(0, self.tree(0).main_module().number().get())];
        declared(root).or_else(|| self.ctxs[root].get(name).map(|e| e.bind.clone()).filter(|b| matches!(b, Bind::Var(_))))
    }

    // Names.

    /// [`Compiler::named`], as it is read in `scope`.
    fn find(&mut self, name: &str, scope: &Scope<'t>) -> Out<Option<Bind<'t>>> {
        let Some(bind) = self.put_for(name, scope) else { return Ok(None) };
        let mut local = scope.names.as_ref();
        while let Some(l) = local {
            if l.name == name {
                return Ok(Some(bind));
            }
            local = l.next.as_ref();
        }
        let bind = if let Bind::Later(of, ctx, tree) = bind {
            let around = Scope { names: None, ctx, tree, primed: false };
            match self.find(of, &around)? {
                Some(_) if self.is_undone(of, &around)? => return undone(of),
                Some(bind) => bind,
                None => return Ok(None),
            }
        } else {
            bind
        };
        // What is declared is what the context has for it already. But an operator that is put for a constant reads
        // its constants and variables where it is used.
        let Some(site) = self.ctxs[scope.ctx].get(name).and_then(|n| n.site) else { return self.here(bind, scope).map(Some) };
        if self.declared_at(site).is_none_or(|d| d.arity == 0) {
            return Ok(Some(bind));
        }
        // A module that an instanced one extends may not see all that the instance has something else for.
        self.here(bind, &Scope { ctx: self.instance_of(scope.ctx), ..scope.clone() }).map(Some)
    }

    /// What `name` is to the text where `scope` is.
    fn named(&self, name: &str, scope: &Scope<'t>) -> Option<Bind<'t>> {
        self.standing(&self.put_for(name, scope)?)
    }

    /// [`Compiler::named`], which may be a [`Bind::Later`].
    fn put_for(&self, name: &str, scope: &Scope<'t>) -> Option<Bind<'t>> {
        let mut local = scope.names.as_ref();
        while let Some(l) = local {
            if l.name == name {
                return Some(l.bind.clone());
            }
            local = l.next.as_ref();
        }
        match self.within(scope.ctx, name)? {
            later @ Bind::Later(..) => Some(later.clone()),
            bind => self.standing(bind),
        }
    }

    /// What `name` is to the text of the module with this context. TLC has code of its own for its standard modules,
    /// so what the config has in place of a name changes nothing inside one of tlala's.
    fn within(&self, ctx: usize, name: &str) -> Option<&Bind<'t>> {
        self.ctxs[ctx].get(name).map(|n| if self.ours.contains(&ctx) { &n.own } else { &n.bind })
    }

    /// What `bind` is, where it may be the name of another in the spec's module, or nothing where that isn't one.
    fn standing<'a>(&'a self, mut bind: &'a Bind<'t>) -> Option<Bind<'t>> {
        while let Bind::Later(name, ctx, _) = *bind {
            bind = self.within(ctx, name)?;
        }
        let Bind::Other(other) = bind else { return Some(bind.clone()) };
        self.stands_for(other).cloned()
    }

    /// What `other` is in a line `A <- other`, or nothing where TLC fails to work that out ([`Compiler::fails`]).
    fn stands_for(&self, other: &str) -> Option<&Bind<'t>> {
        let bind = self.written(other)?;
        match self.literal(bind) {
            Some(Bind::Other(_)) => None,
            Some(value) => Some(value),
            None => Some(bind),
        }
    }

    /// What a line that names a module has in place of a definition that is only a number or a string. TLC puts it where
    /// the number itself is, so that it is read even where the definition is taken as it is written.
    fn literal(&self, bind: &Bind<'t>) -> Option<&Bind<'t>> {
        let Bind::Def(g) = bind else { return None };
        let t = self.tree(g.tree);
        let only = matches!(t[t[g.def].body], Expr::Num(_) | Expr::Str(_));
        self.rewritten.get(&Which::Def(g.tree, g.def.number().get())).filter(|_| only)
    }

    /// Why nothing can stand for `name`, where that is for the line about what the config has in place of it.
    fn fails(&self, mut name: &'t str, scope: &Scope<'t>) -> Option<String> {
        let mut bind = self.within(scope.ctx, name)?;
        while let Bind::Later(of, ctx, _) = *bind {
            (name, bind) = (of, self.within(ctx, of)?);
        }
        let Bind::Other(other) = bind else { return None };
        self.written(other).filter(|b| self.literal(b).is_some())?;
        Some(format!(
            "the config has `{other}` in place of `{name}`, and for one module another definition in place of `{other}`, which is only a number or a string: TLC fails for that"
        ))
    }

    /// What `other` is in a line `A <- other`: what a line that names no module has in place of it, or else what it is
    /// without the config. As in TLC, a line that names a module says nothing of it here.
    fn written(&self, other: &str) -> Option<&Bind<'t>> {
        let named = |name: &str| self.ctxs[0].get(name).map(|n| if n.over { &n.bind } else { &n.own });
        match named(other) {
            Some(Bind::Other(next)) => named(next).filter(|b| !matches!(b, Bind::Other(_))),
            bind => bind,
        }
    }

    /// What a name, an operator's symbol or `I!Op` stands for.
    fn resolve(&mut self, e: ExprId, scope: &Scope<'t>) -> Out<Bind<'t>> {
        let t = self.tree(scope.tree);
        if let Expr::Member(head, part) = t[e] {
            return self.member(head, part, scope);
        }
        let name = t.word(e);
        if self.moved.contains_key(&self.instance_of(scope.ctx))
            && self.ctxs[scope.ctx].get(name).is_some_and(|n| n.site.is_none())
            && let Some(bind) = self.within(scope.ctx, name).cloned()
        {
            self.stands_here(&bind, scope.ctx)?;
        }
        match self.find(name, scope)? {
            _ if self.is_undone(name, scope)? => undone(name),
            Some(Bind::Unread) => fault(format!("`{name}` is used in its LET before it is defined there: that can't be checked yet")),
            Some(b) => Ok(b),
            None if let Some(why) = self.fails(name, scope) => fault(why),
            None if is_language(t[e]) => Ok(Bind::Symbol(if let Expr::Op(op) = t[e] { op } else { Tok::Bang })),
            None => fault(format!("`{name}` isn't defined{}", hint(name))),
        }
    }

    /// Whether `name` is a constant definition of [`Compiler::undone`].
    fn is_undone(&mut self, name: &str, scope: &Scope<'t>) -> Out<bool> {
        let mut local = scope.names.as_ref();
        while let Some(l) = local {
            if l.name == name {
                return Ok(false);
            }
            local = l.next.as_ref();
        }
        let Some(n) = self.ctxs[scope.ctx].get(name).filter(|n| n.undone && !n.over) else { return Ok(false) };
        match (self.literal(&n.own), &n.bind) {
            (Some(Bind::Const(a)), Bind::Const(b)) if a == b => return Ok(false),
            (Some(Bind::Other(_)), _) => return Ok(false),
            _ => {}
        }
        let Bind::Def(g) = n.own.clone() else { return Ok(false) };
        let def = &self.tree(g.tree)[g.def];
        let inside = Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false };
        Ok(def.params.is_empty() && self.level(def.body, &inside)? & STEADY == 0)
    }

    /// The node that `then` makes with what `e` stands for, around which the arguments of `e`'s instances keep their values.
    fn keeping(&mut self, e: ExprId, scope: &Scope<'t>, then: impl FnOnce(&mut Self, Bind<'t>) -> Out<NodeId>) -> Out<NodeId> {
        let (bind, lets) = self.resolve_kept(e, scope)?;
        let node = then(self, bind)?;
        Ok(self.let_node(&lets, node))
    }

    /// What `e` stands for, and the slots that keep the arguments of its instances: for a [`Compiler::let_node`] around its use.
    fn resolve_kept(&mut self, e: ExprId, scope: &Scope<'t>) -> Out<(Bind<'t>, Vec<u32>)> {
        let before = self.instance_lets.replace(Vec::new());
        let bind = self.resolve(e, scope);
        let lets = std::mem::replace(&mut self.instance_lets, before).unwrap_or_default();
        Ok((bind?, lets))
    }

    /// The scope of `c`'s body with the arguments written where the parameters are.
    fn written_in(&mut self, c: &Closure<'t>, args: &[ExprId], scope: &Scope<'t>, primed: bool) -> Out<Scope<'t>> {
        if args.len() != c.params.len() {
            return fault(format!("{} arguments for an operator that takes {}", args.len(), c.params.len()));
        }
        let mut inside = Scope { primed, ..c.scope.clone() };
        for (&(name, arity), &e) in c.params.iter().zip(args) {
            let bind = if arity > 0 { self.operator(e, scope)? } else { self.argument(e, scope)? };
            inside = inside.with(name, bind);
        }
        Ok(inside)
    }

    /// What `head!part` stands for.
    fn member(&mut self, head: ExprId, part: ExprId, scope: &Scope<'t>) -> Out<Bind<'t>> {
        let t = self.tree(scope.tree);
        let (head, args) = match t[head] {
            Expr::Call(h, args) => (h, t.list(args).collect()),
            _ => (head, Vec::new()),
        };
        let name = t.word(part);
        let (c, owner) = match self.resolve(head, scope)? {
            Bind::Instance(parts) => match parts.iter().find(|p| p.names.as_ref().is_none_or(|n| n.contains(name))) {
                // The copy is of the module with the first `INSTANCE` that leads there.
                Some(p) => {
                    let written = || self.written_instance(&p.of).or_else(|| self.module_of(p.of.scope.ctx));
                    (p.of.clone(), p.owner.or_else(written))
                }
                None => return fault(format!("the module of `{}` has no `{name}`", t.word(head))),
            },
            bind => {
                let named = if let Expr::Member(_, name) = t[head] { t.word(name) } else { t.word(head) };
                if let Bind::Def(g) = &bind
                    && self.tree(g.tree).name(self.tree(g.tree)[g.def].name) != named
                {
                    return fault(format!(
                        "a part of `{named}`, which the config replaces, can't be checked: TLC has that of the definition as it is written"
                    ));
                }
                return self.picked(&bind, &args, part, scope);
            }
        };
        let Body::Instance(i) = c.body else { return fault("not an instance") };
        let mut keep = self.instance_lets.take();
        // What a specification is made of is taken apart before there is an expression to keep a value in. TLC refuses a
        // specification of an instance with arguments, so only `\EE h : I(h)!Spec` is read so.
        let taken_apart = self.frames.is_empty() && !self.p.hidden.is_empty();
        let inside = if args.is_empty() && c.params.is_empty() {
            c.scope.clone()
        } else if self.leveling {
            c.params.iter().fold(c.scope.clone(), |s, &(n, _)| s.with(n, Bind::Const(FALSE)))
        } else if taken_apart {
            self.written_in(&c, &args, scope, c.scope.primed || scope.primed)?
        } else {
            let (inside, lets) = self.arguments(&c, &args, scope, false, None)?;
            if lets.is_empty() {
                inside
            } else if let Some(keep) = &mut keep {
                keep.extend(lets);
                inside
            } else {
                // No expression is around all that uses the value: each use works it out.
                self.written_in(&c, &args, scope, inside.primed)?
            }
        };
        let ctx = self.instance_ctx(i, &inside)?;
        self.instance_lets = keep;
        // As in TLC, `Op` as it is written, whatever the config has in place of it in the spec's module.
        let named = self.ctxs[ctx].get(name).and_then(Entry::given).filter(|n| n.of == Of::Defined);
        let takes = |b: &Bind<'t>| matches!(b, Bind::Def(g) if !self.tree(g.tree)[g.def].params.is_empty());
        if named.as_ref().is_some_and(|n| n.odd && !takes(&n.own)) && !self.outside.contains(&(c.scope.tree, i.number().get())) {
            return fault(format!(
                "`{name}` of an instance in a LET, where it is of a standard module or replaced by the config, can't be checked: TLC has what the module's text says"
            ));
        }
        let mut plain = named.map(|n| n.plain);
        // TLC works out before the first state only what a module has: nothing of an `INSTANCE` in a `LET`.
        let in_let = self.is_of_let(head, scope);
        match &plain {
            Some(Bind::Def(g)) if in_let => {
                let ctx = self.under(g.ctx, scope.ctx, owner)?;
                plain = Some(Bind::Def(Rc::new(Global { ctx, owner, ..(**g).clone() })));
            }
            Some(Bind::Def(g)) => {
                let copy = Global { owner, ..(**g).clone() };
                plain = Some(Bind::Def(self.def_here(&copy, scope.ctx, true)?));
            }
            Some(Bind::Instance(parts)) => {
                plain = Some(Bind::Instance(parts.iter().map(|p| Part { owner, ..p.clone() }).collect()));
            }
            _ => {}
        }
        if let Some(b) = &plain {
            self.stands_here(b, ctx)?;
        }
        match &plain {
            Some(b) => match (self.standing(b), b) {
                (None, Bind::Other(other)) => fault(format!("`{other}`, which the config gives, isn't defined")),
                (bind, _) => Ok(bind.unwrap_or_else(|| b.clone())),
            },
            None => fault(format!("the module of `{}` has no `{name}`", t.word(head))),
        }
    }

    /// Whether `head`, as in `head!Op`, is of an `INSTANCE` in a `LET`.
    fn is_of_let(&self, head: ExprId, scope: &Scope<'t>) -> bool {
        let t = self.tree(scope.tree);
        let name = match t[head] {
            Expr::Call(h, _) | Expr::Member(h, _) => return self.is_of_let(h, scope),
            _ => t.word(head),
        };
        let mut local = scope.names.as_ref();
        while let Some(l) = local {
            if l.name == name {
                return true;
            }
            local = l.next.as_ref();
        }
        false
    }

    /// The part of a definition that `Op!1`, `Op!<<`, `Op!>>` or `Op!:` names.
    fn picked(&mut self, bind: &Bind<'t>, args: &[ExprId], part: ExprId, scope: &Scope<'t>) -> Out<Bind<'t>> {
        let t = self.tree(scope.tree);
        let unread = || fault("this part of a definition, after `!`, can't be checked yet");
        let of = match bind {
            Bind::Def(g) => {
                let def = &self.tree(g.tree)[g.def];
                if !def.fn_bounds.is_empty() {
                    return unread();
                }
                let scope = Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false };
                Rc::new(Closure { params: params(self.tree(g.tree), def), body: Body::Expr(def.body), scope })
            }
            Bind::Op(c) => c.clone(),
            _ => return unread(),
        };
        let Body::Expr(whole) = of.body else { return unread() };
        let inside = if self.leveling {
            of.params.iter().fold(of.scope.clone(), |s, &(n, _)| s.with(n, Bind::Const(FALSE)))
        } else {
            let (inside, lets) = self.arguments(&of, args, scope, false, None)?;
            if !lets.is_empty() {
                return unread();
            }
            inside
        };
        let nth = match t[part] {
            Expr::Op(Tok::Colon) => return Ok(Bind::Op(Rc::new(Closure { params: Vec::new(), body: of.body, scope: inside }))),
            Expr::Op(Tok::LAngle) => 1,
            Expr::Op(Tok::RAngle) => 2,
            Expr::Num(n) => number(t.text(n)).and_then(|n| usize::try_from(n).ok()).unwrap_or(0),
            _ => return unread(),
        };
        let tree = self.tree(of.scope.tree);
        let parts: Vec<ExprId> = match tree[whole] {
            Expr::And(list) | Expr::Or(list) | Expr::Call(_, list) | Expr::Tuple(list) | Expr::SetEnum(list) | Expr::If(list) => {
                tree.list(list).collect()
            }
            Expr::Infix(_, a, b) => vec![a, b],
            Expr::Prefix(_, a) | Expr::Prime(a) => vec![a],
            _ => return unread(),
        };
        match nth.checked_sub(1).and_then(|n| parts.get(n)) {
            Some(&e) => Ok(Bind::Op(Rc::new(Closure { params: Vec::new(), body: Body::Expr(e), scope: inside }))),
            None => fault(format!("a definition with {} parts has no part {nth}", parts.len())),
        }
    }

    /// What of variables, primes and temporal operators is in `e`, through every name it uses.
    fn level(&mut self, e: ExprId, scope: &Scope<'t>) -> Out<u8> {
        self.deeper(|c| {
            let t = c.tree(scope.tree);
            let own = match t[e] {
                Expr::Prime(_) | Expr::Prefix(Tok::Unchanged, _) => PRIMES | LEVEL_VARS,
                Expr::BoxAction(..) | Expr::AngleAction(..) => PRIMES,
                Expr::Infix(Tok::Cdot, ..) => COMPOSED | PRIMES | LEVEL_VARS,
                Expr::Prefix(Tok::Always | Tok::Eventually, _)
                | Expr::Infix(Tok::LeadsTo | Tok::PlusArrow, ..)
                | Expr::Fair(..)
                | Expr::Temporal(..) => TEMPORAL,
                // Its primes are its own, but for those of a parameter.
                Expr::Prefix(Tok::Enabled, inside) => {
                    let level = c.level(inside, scope)?;
                    let kept = if level & (PRIMES | ENABLED_PRIMES) == 0 { 0 } else { ENABLED_PRIMES };
                    return Ok(level & !PRIMES | kept | ASKS);
                }
                Expr::Name(_) | Expr::Member(..) => c.name_level(e, scope)?,
                Expr::Call(head, _) => c.name_level(head, scope)?,
                Expr::Let(defs, body) => {
                    let (mut all, mut inside) = (0, scope.clone());
                    for d in t.let_defs(defs) {
                        let def = &t[d];
                        let bind = if let Expr::Instance(i) = t[def.body] {
                            c.let_instance(
                                t.name(def.name),
                                Closure { params: params(t, def), body: Body::Instance(i), scope: inside.clone() },
                            )?
                        } else {
                            let recursive = inside.with(t.name(def.name), Bind::Const(FALSE));
                            all |= c.def_level(def, &inside, &recursive)?;
                            Bind::Const(FALSE)
                        };
                        inside = inside.with(t.name(def.name), bind);
                    }
                    return Ok(all | c.level(body, &inside)?);
                }
                ref e => match symbol(e).map(|op| c.find(op, scope)).transpose()?.flatten() {
                    Some(b) => c.bind_level(&b)?,
                    None => 0,
                },
            };
            let mut all = own;
            let mut parts = Vec::new();
            t.parts(e, &mut |p| parts.push(p));
            let mut inside = scope.clone();
            t.binds(e, &mut |name| inside = inside.with(name, Bind::Const(FALSE)));
            for p in parts {
                all |= c.level(p, &inside)?;
            }
            Ok(all)
        })
    }

    /// The level of `def`: of its body, with the names of `within`, and of the sets that bound it if it is a
    /// function, which are in `scope`.
    fn def_level(&mut self, def: &Def, scope: &Scope<'t>, within: &Scope<'t>) -> Out<u8> {
        let level = self.level(def.body, &self.opaque(within, def))?;
        Ok(level | self.bounds_level(def, scope)?)
    }

    fn bounds_level(&mut self, def: &Def, scope: &Scope<'t>) -> Out<u8> {
        let t = self.tree(scope.tree);
        let mut level = 0;
        for set in t.list(def.fn_bounds).filter_map(|b| t[b].set) {
            level |= self.level(set, scope)?;
        }
        Ok(level)
    }

    /// `scope` with `def`'s parameters, which say nothing of what they are.
    fn opaque(&self, scope: &Scope<'t>, def: &Def) -> Scope<'t> {
        params(self.tree(scope.tree), def).into_iter().fold(scope.clone(), |s, (n, _)| s.with(n, Bind::Const(FALSE)))
    }

    fn name_level(&mut self, e: ExprId, scope: &Scope<'t>) -> Out<u8> {
        // A name bound inside `e`, such as a quantifier's, isn't found here, and has no level of its own.
        let t = self.tree(scope.tree);
        if matches!(t[e], Expr::Name(_)) && self.named(t.word(e), scope).is_none() {
            return Ok(0);
        }
        let before = std::mem::replace(&mut self.leveling, true);
        let bind = self.resolve(e, scope);
        self.leveling = before;
        let mut level = self.bind_level(&bind?)?;
        // `I(x)!Op` and `Op(x)!1` use `x`.
        let mut at = e;
        while let Expr::Member(head, _) | Expr::Call(head, _) = t[at] {
            if let Expr::Call(_, args) = t[at] {
                for a in t.list(args) {
                    level |= self.level(a, scope)?;
                }
            }
            at = head;
        }
        Ok(level)
    }

    fn bind_level(&mut self, bind: &Bind<'t>) -> Out<u8> {
        Ok(match bind {
            Bind::Var(_) | Bind::Held(..) => LEVEL_VARS,
            Bind::Passed(p) => p.level,
            // In an `ENABLED` it has a next value of its own, whatever it stands for.
            Bind::Mapped(_, _, b) if self.precomputing == Some(true) => self.bind_level(b)?,
            Bind::Mapped(_, _, b) => LEVEL_VARS | self.bind_level(b)?,
            Bind::Lazy(_, _, c) | Bind::Op(c) => {
                let scope = c.params.iter().fold(c.scope.clone(), |s, &(n, _)| s.with(n, Bind::Const(FALSE)));
                let level = match c.body {
                    Body::Expr(e) => self.level(e, &scope)?,
                    Body::Function(d) => self.def_level(&self.tree(c.scope.tree)[d], &scope, &scope)?,
                    Body::Instance(_) => return Ok(0),
                };
                in_scope(level, &c.scope)
            }
            Bind::Recursive(r) => r.level,
            Bind::Itself(m) => m.level,
            Bind::Again(a) => a.level,
            Bind::Later(name, ctx, tree) => match self.find(name, &Scope { names: None, ctx: *ctx, tree: *tree, primed: false })? {
                Some(bind) => return self.bind_level(&bind),
                None => 0,
            },
            Bind::Def(g) => {
                let level = self.global_level(g)?;
                // Before the first state it is the one that TLC works out then.
                match g.otherwise {
                    Some(ctx) if self.precomputing.is_none() => {
                        return Ok(level | self.global_level(&Global { ctx, otherwise: None, ..(**g).clone() })?);
                    }
                    _ => return Ok(level),
                }
            }
            // TLC runs no program before the first state either.
            Bind::Builtin(Builtin::Lib(l)) if l.is_register() || matches!(l, Lib::Run(_)) => REGISTERS | UNSTEADY,
            Bind::Builtin(Builtin::Lib(l)) if !l.is_steady() => UNSTEADY,
            _ => 0,
        })
    }

    fn global_level(&mut self, g: &Global) -> Out<u8> {
        if let Some(&level) = self.levels.get(&(key(g), self.precomputing)) {
            return Ok(level);
        }
        if !self.leveled.reached.is_empty() {
            return self.level_once(g);
        }
        // The first one asked for: what it uses is certain when it is.
        let level = loop {
            let level = self.level_once(g);
            let round = &mut self.leveled;
            round.reached.clear();
            let again = std::mem::take(&mut round.cyclic) & std::mem::take(&mut round.more);
            if level.is_err() || !again {
                break level;
            }
        };
        let found = std::mem::take(&mut self.leveled.found);
        if level.is_ok() {
            self.levels.extend(found);
        }
        level
    }

    /// The level of `g` as far as this round knows: each definition is gone through once in a round.
    fn level_once(&mut self, g: &Global) -> Out<u8> {
        let before = self.precomputing;
        self.precomputing = before.map(|copy| copy || g.owner.is_some());
        let at = (key(g), self.precomputing);
        let known = self.leveled.found.get(&at).copied().unwrap_or(0);
        if let Some(&done) = self.leveled.reached.get(&at) {
            self.leveled.cyclic |= !done;
            self.precomputing = before;
            return Ok(known);
        }
        self.leveled.reached.insert(at, false);
        let scope = Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false };
        let level = self.def_level(&self.tree(g.tree)[g.def], &scope, &scope);
        self.precomputing = before;
        let level = known | level?;
        self.leveled.reached.insert(at, true);
        self.leveled.found.insert(at, level);
        self.leveled.more |= level != known;
        Ok(level)
    }

    // Nodes.

    fn deeper<T>(&mut self, f: impl FnOnce(&mut Self) -> Out<T>) -> Out<T> {
        if self.depth > DEEPEST {
            return fault("nested too deep to check");
        }
        self.depth += 1;
        let out = f(self);
        self.depth -= 1;
        out
    }

    fn node(&mut self, op: Op, kids: &[NodeId]) -> NodeId {
        let first = crate::lexer::small(self.p.kids.len());
        self.p.kids.extend(kids);
        self.p.nodes.push(Node { op, first, len: crate::lexer::small(kids.len()) });
        let itself = match op {
            Op::Lib(l) => !l.is_steady(),
            // One that is being made has no body yet.
            Op::Call(f) => self.unsteady.get(self.p.funcs[f as usize].body as usize).is_some_and(|&u| u),
            _ => false,
        };
        self.unsteady.push(itself || kids.iter().any(|&k| self.unsteady[k as usize]));
        self.p.places.push(self.at);
        crate::lexer::small(self.p.nodes.len() - 1)
    }

    fn constant(&mut self, v: Val) -> NodeId {
        self.node(Op::Const(v), &[])
    }

    fn failing(&mut self, msg: impl Into<String>) -> NodeId {
        self.p.texts.push(msg.into());
        self.node(Op::Fail(crate::lexer::small(self.p.texts.len() - 1)), &[])
    }

    fn slots(&mut self, n: usize) -> u32 {
        let Some(frame) = self.frames.last_mut() else { return 0 };
        frame.slots += crate::lexer::small(n);
        frame.slots - crate::lexer::small(n)
    }

    fn frame(&self) -> u32 {
        self.frames.last().map_or(0, |f| f.id)
    }

    fn enter(&mut self, params: u32, captured: u32) {
        self.frame_ids += 1;
        self.frames.push(Frame { id: self.frame_ids, slots: params + captured, params, captured: Vec::new() });
    }

    /// Compiles something in a frame of its own.
    fn root(&mut self, f: impl FnOnce(&mut Self) -> Out<u32>) -> Out<Root> {
        self.enter(0, 0);
        let id = f(self);
        let frame = self.frames.pop().map_or(0, |f| f.slots);
        Ok(Root { id: id?, frame })
    }

    /// The node `node` of the frame `frame` as the function being compiled reads it: one of a frame
    /// around it is captured.
    fn reach(&mut self, frame: u32, node: NodeId) -> Out<NodeId> {
        if self.around(node).is_some() {
            return fault(AROUND);
        }
        self.reach_from(self.frames.len() - 1, frame, node)
    }

    fn reach_from(&mut self, level: usize, frame: u32, node: NodeId) -> Out<NodeId> {
        if self.frames[level].id == frame {
            return Ok(node);
        }
        if level == 0 {
            return fault("a name is used outside of where it is bound");
        }
        let outer = self.reach_from(level - 1, frame, node)?;
        let f = &mut self.frames[level];
        let at = f.captured.iter().position(|&n| n == outer).unwrap_or_else(|| {
            f.captured.push(outer);
            f.captured.len() - 1
        });
        let at = crate::lexer::small(at);
        if at >= CAPTURED {
            return fault(format!("a recursive definition in a LET uses more than {CAPTURED} names from around it"));
        }
        let slot = f.params + at;
        Ok(self.node(Op::Slot(slot), &[]))
    }

    fn exprs(&mut self, all: impl IntoIterator<Item = ExprId>, scope: &Scope<'t>) -> Out<Vec<NodeId>> {
        all.into_iter().map(|e| self.expr(e, scope)).collect()
    }

    fn expr(&mut self, e: ExprId, scope: &Scope<'t>) -> Out<NodeId> {
        let at = (crate::lexer::small(scope.tree), self.tree(scope.tree).at(e));
        let before = std::mem::replace(&mut self.at, at);
        let node = self.deeper(|c| c.expr_here(e, scope)).map_err(|mut err| {
            err.at.get_or_insert(at);
            err
        })?;
        self.at = before;
        Ok(node)
    }

    #[expect(clippy::too_many_lines, reason = "an arm for each kind of expression")]
    fn expr_here(&mut self, e: ExprId, scope: &Scope<'t>) -> Out<NodeId> {
        let t = self.tree(scope.tree);
        Ok(match t[e] {
            Expr::Name(span) => match t.text(span) {
                "BOOLEAN" => self.constant_set(&[FALSE, TRUE]),
                "STRING" => {
                    let v = self.p.values.sym(&Sym::Strings);
                    self.constant(v)
                }
                _ => {
                    let bind = self.resolve(e, scope)?;
                    self.used(&bind, &[], scope)?
                }
            },
            Expr::Member(..) => self.keeping(e, scope, |c, bind| c.used(&bind, &[], scope))?,
            Expr::Num(span) => {
                let Some(n) = number(t.text(span)) else { return fault(format!("{} takes more than 32 bits", t.text(span))) };
                let v = self.p.values.int(n);
                self.constant(v)
            }
            Expr::Decimal(..) => return fault(DECIMAL),
            Expr::Str(inside) => {
                let v = self.p.values.str(&t.string(inside));
                self.constant(v)
            }
            Expr::Bool(b) => self.constant(Val::bool(b)),
            Expr::At => match self.find("@", scope)? {
                Some(Bind::Node(frame, node)) => self.reach(frame, node)?,
                _ => return fault("`@` outside of an EXCEPT"),
            },
            Expr::Step(_) => return fault("a step of a proof can't be checked"),
            Expr::Op(op) => return fault(format!("the operator `{}` can only be an argument here", op.text())),
            Expr::Call(head, args) => {
                let args: Vec<ExprId> = t.list(args).collect();
                self.keeping(head, scope, |c, bind| c.used(&bind, &args, scope))?
            }
            Expr::Apply(f, args) => {
                let args: Vec<ExprId> = t.list(args).collect();
                let x = self.index(&args, scope)?;
                if let Some(call) = self.recursive_apply(f, x, scope)? {
                    return Ok(call);
                }
                let f = self.expr(f, scope)?;
                self.node(Op::Apply, &[f, x])
            }
            Expr::Field(r, name) => {
                if let Some(v) = self.of_run(r, t.word(name), scope)? {
                    return Ok(self.constant(v));
                }
                let r = self.expr(r, scope)?;
                let name = self.p.values.str(t.word(name));
                self.node(Op::Field(name), &[r])
            }
            Expr::Prefix(op, a) => self.prefix(op, a, scope)?,
            Expr::Infix(op, a, b) => self.infix(op, a, b, scope)?,
            Expr::Times(sets) => {
                let sets = self.exprs(t.list(sets), scope)?;
                self.node(Op::Product, &sets)
            }
            Expr::Prime(a) => {
                if scope.primed {
                    return fault("a prime inside a primed expression");
                }
                self.expr(a, &scope.primed(true))?
            }
            Expr::Postfix(op, a) => {
                let bind = self.symbol(op, scope)?;
                self.used(&bind, &[a], scope)?
            }
            Expr::Label(_, a) => self.expr(a, scope)?,
            Expr::Instance(_) => return fault("an INSTANCE isn't a value"),
            Expr::And(all) => {
                let all = self.exprs(t.list(all), scope)?;
                self.node(Op::And, &all)
            }
            Expr::Or(all) => {
                let all = self.exprs(t.list(all), scope)?;
                self.node(Op::Or, &all)
            }
            Expr::Forall(bounds, body) => self.over(Op::Forall, bounds, body, scope)?,
            Expr::Exists(bounds, body) => self.over(Op::Exists, bounds, body, scope)?,
            Expr::SetMap(body, bounds) => self.over(Op::Map, bounds, body, scope)?,
            Expr::Function(bounds, body) => self.over(Op::Function, bounds, body, scope)?,
            Expr::Choose(bound, body) => self.over_one(Op::Choose, t[bound], body, scope)?,
            Expr::SetFilter(bound, body) => self.over_one(Op::Filter, t[bound], body, scope)?,
            Expr::SetEnum(all) => {
                let all = self.exprs(t.list(all), scope)?;
                self.node(Op::SetOf, &all)
            }
            Expr::Tuple(all) => {
                let all = self.exprs(t.list(all), scope)?;
                self.node(Op::SeqOf, &all)
            }
            Expr::Record(fields) => {
                let (names, all) = self.fields(fields, scope)?;
                self.node(Op::RecordOf(names), &all)
            }
            Expr::RecordSet(fields) => {
                let (names, all) = self.fields(fields, scope)?;
                self.node(Op::Records(names), &all)
            }
            Expr::FunctionSet(a, b) => self.of(Op::Functions, [a, b], scope)?,
            Expr::Except(f, updates) => self.except(f, updates, scope)?,
            Expr::If(parts) => {
                let parts = self.exprs(t.list(parts), scope)?;
                self.node(Op::If, &parts)
            }
            Expr::Case(arms, other) => {
                let parts = self.exprs(t.list(arms).chain(other), scope)?;
                self.node(Op::Case(other.is_some()), &parts)
            }
            Expr::Let(defs, body) => {
                let (inside, lets) = self.let_scope(defs, scope, false, false)?;
                let body = self.expr(body, &inside)?;
                self.let_node(&lets, body)
            }
            Expr::Lambda(..) => return fault("a LAMBDA can only be an argument"),
            Expr::BoxAction(a, v) => {
                // TLC asks `A` first, and then whether `v` is the same, which can fail. Most often one look says that it is.
                let (a, same, v) = (self.expr(a, scope)?, self.compared(v, scope, Op::Same)?, self.unchanged(v, scope)?);
                self.node(Op::Or, &[same, a, v])
            }
            Expr::AngleAction(a, v) => {
                let v = self.unchanged(v, scope)?;
                let changed = self.node(Op::Not, &[v]);
                let a = self.expr(a, scope)?;
                self.node(Op::And, &[changed, a])
            }
            Expr::Fair(..) => return fault("a fairness condition can't be part of a state or a step"),
            Expr::Temporal(op, ..) => {
                return fault(format!("`{}` can only be checked as a conjunct of the config's `SPECIFICATION`", op.text()));
            }
        })
    }

    fn of<const N: usize>(&mut self, op: Op, parts: [ExprId; N], scope: &Scope<'t>) -> Out<NodeId> {
        let parts = self.exprs(parts, scope)?;
        Ok(self.node(op, &parts))
    }

    fn constant_set(&mut self, vals: &[Val]) -> NodeId {
        let v = self.p.values.sorted_set(vals);
        self.constant(v)
    }

    /// `v' = v`.
    fn unchanged(&mut self, v: ExprId, scope: &Scope<'t>) -> Out<NodeId> {
        self.compared(v, scope, Op::Eq)
    }

    fn compared(&mut self, v: ExprId, scope: &Scope<'t>, by: Op) -> Out<NodeId> {
        if scope.primed {
            return fault("a prime inside a primed expression");
        }
        let (now, next) = (self.expr(v, scope)?, self.expr(v, &scope.primed(true))?);
        Ok(self.equal(by, next, now))
    }

    /// `a = b`, or whether they are one value, part by part for two tuples: what differs first is mostly enough.
    fn equal(&mut self, by: Op, a: NodeId, b: NodeId) -> NodeId {
        let (kids, others) = (self.p.kids(a).to_vec(), self.p.kids(b).to_vec());
        if let (Op::SeqOf, Op::SeqOf) = (self.p.nodes[a as usize].op, self.p.nodes[b as usize].op)
            && kids.len() == others.len()
            && !kids.is_empty()
        {
            let parts: Vec<NodeId> = kids.into_iter().zip(others).map(|(a, b)| self.equal(by, a, b)).collect();
            return self.node(Op::And, &parts);
        }
        self.node(by, &[a, b])
    }

    /// What is in brackets after a function: one value, or a tuple of several.
    fn index(&mut self, args: &[ExprId], scope: &Scope<'t>) -> Out<NodeId> {
        let args = self.exprs(args.iter().copied(), scope)?;
        Ok(if let [one] = args[..] { one } else { self.node(Op::SeqOf, &args) })
    }

    /// The names of a record's fields as a set, and the parts in its order.
    fn fields(&mut self, fields: List<ExprId>, scope: &Scope<'t>) -> Out<(Val, Vec<NodeId>)> {
        let t = self.tree(scope.tree);
        let mut all: Vec<(&str, ExprId)> = t.pairs(fields).map(|(n, e)| (t.word(n), e)).collect();
        all.sort_by_key(|f| f.0);
        if let Some(twice) = all.windows(2).find(|w| w[0].0 == w[1].0) {
            return fault(format!("the field `{}` is there twice", twice[0].0));
        }
        // In the order the record holds them, which isn't by name.
        all.sort_by_key(|f| self.p.values.str(f.0).0);
        let mut names: Vec<Val> = all.iter().map(|f| self.p.values.str(f.0)).collect();
        let names = self.p.values.set(&mut names)?;
        Ok((names, self.exprs(all.iter().map(|f| f.1), scope)?))
    }

    fn except(&mut self, f: ExprId, updates: List<crate::ast::UpdateId>, scope: &Scope<'t>) -> Out<NodeId> {
        let t = self.tree(scope.tree);
        let mut node = self.expr(f, scope)?;
        for u in t.list(updates) {
            let at = self.slots(1);
            let old = self.node(Op::Slot(at), &[]);
            let value = self.expr(t[u].value, &scope.with("@", Bind::Node(self.frame(), old)))?;
            let mut parts = vec![node, value];
            for step in t.list(t[u].path) {
                parts.push(if let Expr::Tuple(index) = t[step] {
                    self.index(&t.list(index).collect::<Vec<_>>(), scope)?
                } else {
                    let name = self.p.values.str(t.word(step));
                    self.constant(name)
                });
            }
            node = self.node(Op::Except(at), &parts);
        }
        Ok(node)
    }

    fn prefix(&mut self, op: Tok, a: ExprId, scope: &Scope<'t>) -> Out<NodeId> {
        let to = match op {
            Tok::Not => Op::Not,
            Tok::Subset => Op::Subsets,
            Tok::Union => Op::Union,
            Tok::Domain => Op::Domain,
            Tok::Unchanged => return self.unchanged(a, scope),
            Tok::Enabled if scope.primed => return fault("`ENABLED` in the next state, as in `(ENABLED A)'`, can't be checked yet"),
            Tok::Enabled => {
                let before = self.in_enabled(scope);
                let first = self.unsteady.len();
                let act = self.act(a, scope, false, false);
                self.enabled = before;
                let unsteady = self.unsteady[first..].contains(&true);
                let node = self.node(Op::Enabled(act?), &[]);
                self.unsteady[node as usize] = unsteady;
                return Ok(node);
            }
            Tok::Minus => {
                let bind = self.symbol(Tok::NegDot, scope)?;
                return self.used(&bind, &[a], scope);
            }
            Tok::Always | Tok::Eventually => return fault(format!("`{}` can't be part of a state or a step", op.text())),
            _ => {
                let bind = self.symbol(op, scope)?;
                return self.used(&bind, &[a], scope);
            }
        };
        self.of(to, [a], scope)
    }

    /// The operands of a chain of one operator, `a /\ b /\ c`, in order.
    fn chain(&self, op: Tok, e: ExprId, tree: usize) -> Vec<ExprId> {
        let t = self.tree(tree);
        let mut out = Vec::new();
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            match t[e] {
                Expr::Infix(o, a, b) if o == op => todo.extend([b, a]),
                Expr::And(all) if op == Tok::And => todo.extend(t.list(all).rev()),
                Expr::Or(all) if op == Tok::Or => todo.extend(t.list(all).rev()),
                _ => out.push(e),
            }
        }
        out
    }

    fn infix(&mut self, op: Tok, a: ExprId, b: ExprId, scope: &Scope<'t>) -> Out<NodeId> {
        let to = match op {
            Tok::And | Tok::Or => {
                let mut all = self.chain(op, a, scope.tree);
                all.extend(self.chain(op, b, scope.tree));
                let all = self.exprs(all, scope)?;
                return Ok(self.node(if op == Tok::And { Op::And } else { Op::Or }, &all));
            }
            Tok::Implies => Op::Implies,
            Tok::Iff => Op::Iff,
            Tok::Eq => Op::Eq,
            Tok::In => Op::In,
            Tok::SubsetEq => Op::SubsetEq,
            Tok::Cup => Op::Cup,
            Tok::Cap => Op::Cap,
            Tok::Setminus => Op::Minus,
            Tok::Ne | Tok::NotIn => {
                let is = self.of(if op == Tok::Ne { Op::Eq } else { Op::In }, [a, b], scope)?;
                return Ok(self.node(Op::Not, &[is]));
            }
            Tok::LeadsTo | Tok::PlusArrow => return fault(format!("`{}` can't be part of a state or a step", op.text())),
            Tok::Cdot => {
                let first = self.unsteady.len();
                let act = self.composed(a, b, scope)?;
                let unsteady = self.unsteady[first..].contains(&true);
                let node = self.node(Op::Composed(act), &[]);
                self.unsteady[node as usize] = unsteady;
                return Ok(node);
            }
            _ => {
                let bind = self.symbol(op, scope)?;
                return self.used(&bind, &[a, b], scope);
            }
        };
        self.of(to, [a, b], scope)
    }

    fn symbol(&mut self, op: Tok, scope: &Scope<'t>) -> Out<Bind<'t>> {
        match self.find(op.text(), scope)? {
            Some(Bind::Unread) => {
                fault(format!("`{}` is used in its LET before it is defined there: that can't be checked yet", op.text()))
            }
            Some(b) => Ok(b),
            None => fault(format!("`{}` isn't defined{}", op.text(), hint(op.text()))),
        }
    }

    // Loops.

    /// Slots for what the bounds bind, their sets, and the scope inside; nothing if one has no set.
    fn bounds(&mut self, bounds: &[Bound], scope: &Scope<'t>) -> Out<Option<(u32, Vec<NodeId>, Scope<'t>)>> {
        let t = self.tree(scope.tree);
        let mut sets = Vec::new();
        // The names in each slot: one, or those of a tuple.
        let mut names: Vec<Vec<&'t str>> = Vec::new();
        for b in bounds {
            let Some(set) = b.set else { return Ok(None) };
            let set = self.expr(set, scope)?;
            if let Some(tuple) = t.only(b.vars)
                && let Expr::Tuple(parts) = t[tuple]
            {
                sets.push(set);
                names.push(t.list(parts).map(|n| t.word(n)).collect());
                continue;
            }
            for v in t.list(b.vars) {
                sets.push(set);
                names.push(vec![t.word(v)]);
            }
        }
        let tuples: Vec<bool> = bounds.iter().flat_map(|b| t.list(b.vars).map(|v| matches!(t[v], Expr::Tuple(_)))).collect();
        let first = self.slots(sets.len());
        let mut inside = scope.clone();
        for (i, names) in names.iter().enumerate() {
            let slot = self.node(Op::Slot(first + crate::lexer::small(i)), &[]);
            inside = self.bind_names(names, tuples[i], slot, inside);
        }
        Ok(Some((first, sets, inside)))
    }

    /// The slots that hold a tuple whose parts `bounds` bind, `<<x, y>> \in S`, and how many parts.
    fn tuples(&mut self, bounds: &[Bound], first: u32, scope: &Scope<'t>) -> Vec<(NodeId, u32)> {
        let t = self.tree(scope.tree);
        let mut found = Vec::new();
        for (i, v) in bounds.iter().flat_map(|b| t.list(b.vars)).enumerate() {
            if let Expr::Tuple(parts) = t[v] {
                let slot = self.node(Op::Slot(first + crate::lexer::small(i)), &[]);
                found.push((slot, crate::lexer::small(t.list(parts).len())));
            }
        }
        found
    }

    /// `body` behind a guard for each tuple that `bounds` take apart.
    fn guarded(&mut self, bounds: &[Bound], first: u32, scope: &Scope<'t>, body: ActId) -> ActId {
        let mut all = Vec::new();
        for (slot, n) in self.tuples(bounds, first, scope) {
            let yes = self.constant(TRUE);
            let fits = self.node(Op::Parts(n, false), &[slot, yes]);
            all.push(self.add_act(Act::Guard(fits)));
        }
        if all.is_empty() {
            return body;
        }
        all.push(body);
        self.all_of(all)
    }

    /// Binds a name to `node`, or the names of a tuple to its parts.
    fn bind_names(&mut self, names: &[&'t str], tuple: bool, node: NodeId, mut scope: Scope<'t>) -> Scope<'t> {
        for (i, &name) in names.iter().enumerate() {
            let mut value = node;
            if tuple {
                let at = self.p.values.int(i32::try_from(i + 1).unwrap_or(i32::MAX));
                let at = self.constant(at);
                value = self.node(Op::Apply, &[node, at]);
            }
            scope = scope.with(name, Bind::Node(self.frame(), value));
        }
        scope
    }

    fn over(&mut self, op: fn(u32) -> Op, bounds: List<crate::ast::BoundId>, body: ExprId, scope: &Scope<'t>) -> Out<NodeId> {
        let t = self.tree(scope.tree);
        let bounds: Vec<Bound> = t.list(bounds).map(|b| t[b]).collect();
        self.over_bounds(op, &bounds, body, scope)
    }

    fn over_one(&mut self, op: fn(u32) -> Op, bound: Bound, body: ExprId, scope: &Scope<'t>) -> Out<NodeId> {
        self.over_bounds(op, &[bound], body, scope)
    }

    fn over_bounds(&mut self, op: fn(u32) -> Op, bounds: &[Bound], body: ExprId, scope: &Scope<'t>) -> Out<NodeId> {
        let Some((first, sets, inside)) = self.bounds(bounds, scope)? else {
            return Ok(self.failing("a bound without a set can't be checked: `\\A x : P` and `CHOOSE x : P` have too many values"));
        };
        let mut body = self.expr(body, &inside)?;
        // As in TLC, a filter and a function take a longer tuple than the pattern.
        let longer = matches!(op(first), Op::Filter(_) | Op::Function(_));
        for (slot, n) in self.tuples(bounds, first, scope) {
            body = self.node(Op::Parts(n, longer), &[slot, body]);
        }
        Ok(self.node(op(first), &[&[body], &sets[..]].concat()))
    }

    // Operators.

    /// Uses what a name stands for, with arguments.
    fn used(&mut self, bind: &Bind<'t>, args: &[ExprId], scope: &Scope<'t>) -> Out<NodeId> {
        let alone = |what: &str| if args.is_empty() { Ok(()) } else { fault(format!("{what} takes no arguments")) };
        Ok(match bind {
            Bind::Held(..) if scope.primed => return fault("a recursive definition primes its parameter: that can't be checked"),
            Bind::Node(frame, node) | Bind::Held(frame, node) => {
                alone("a value")?;
                self.reach(*frame, *node)?
            }
            Bind::Passed(p) => {
                let args = self.passed_args(p, args, scope)?;
                self.use_passed(p, args, scope)?
            }
            Bind::Lazy(_, node, c) if self.late && self.reads_variables(*node) => {
                alone("a value")?;
                return self.body(c.body, &c.scope.primed(scope.primed || c.scope.primed));
            }
            Bind::Lazy(frame, node, c) => {
                alone("a value")?;
                // TLC keeps no value where an `ENABLED` or a prime uses it, which shows where a register is read.
                let again = self.unsteady[*node as usize] && (self.enabled.enabled || scope.primed);
                if again || scope.primed && !c.scope.primed {
                    let inside = c.scope.primed(scope.primed || c.scope.primed);
                    return self.body(c.body, &inside);
                }
                if let Some(i) = self.around(*node) {
                    return self.worked_out_again(i, *node, c);
                }
                self.has_value(*node);
                self.reach(*frame, *node)?
            }
            Bind::Op(c) => {
                let (inside, lets) = self.arguments(c, args, scope, false, None)?;
                if self.copying.len() > 200 {
                    return fault("an operator that takes an operator uses itself: that can't be checked yet");
                }
                self.copying.push((usize::MAX, 0, 0));
                let body = self.body(c.body, &inside);
                self.copying.pop();
                self.let_node(&lets, body?)
            }
            Bind::Recursive(r) if self.tree(r.scope.tree)[r.def].params.iter().any(|p| p.arity > 0) => {
                self.recursive_with(r, args, scope)?
            }
            Bind::Recursive(_) | Bind::Itself(_) => {
                if let Bind::Itself(m) = bind
                    && let Some(of) = &m.of
                    && (m.levels.is_some() || !self.passes_on(&m.operators, args, scope) || self.any_varies(m.level, args, scope)?)
                {
                    return self.given_used(of, m.levels.is_some().then_some(m), args, scope);
                }
                if let Bind::Recursive(r) = bind
                    && self.any_varies(r.level, args, scope)?
                {
                    return self.given_used(r, None, args, scope);
                }
                let m = self.made(bind, scope)?;
                self.recursive_use(&m, &values(&m.operators, args), scope)?
            }
            Bind::Again(a) => return self.used(&Bind::Recursive(a.of.clone()), args, scope),
            Bind::Var(v) => {
                alone("a variable")?;
                self.node(if scope.primed { Op::Prime(*v) } else { Op::Var(*v) }, &[])
            }
            Bind::Const(v) => {
                alone("a constant")?;
                self.constant(*v)
            }
            Bind::Builtin(b) => self.builtin(*b, args, scope)?,
            Bind::Symbol(op) => match args {
                [a, b] => self.infix(*op, *a, *b, scope)?,
                [a] => self.prefix(*op, *a, scope)?,
                _ => return fault(format!("`{}` needs arguments", op.text())),
            },
            Bind::Def(g) => match g.otherwise {
                Some(ctx) => self.early_or_here(g, ctx, args, scope)?,
                None => self.def_used(g, args, scope)?,
            },
            Bind::Mapped(next, of, b) => {
                let own = if scope.primed { self.enabled.next } else { self.enabled.now };
                if own == Some(*of) {
                    alone("a variable")?;
                    return Ok(self.node(if scope.primed { Op::Prime(*next) } else { Op::Var(*next) }, &[]));
                }
                return self.used(b, args, scope);
            }
            Bind::Instance(_) => return fault("an instance isn't a value: `I!Op`"),
            Bind::Other(name) => return fault(format!("`{name}`, which the config gives, isn't defined")),
            Bind::Later(name, ctx, tree) => {
                let around = Scope { names: None, ctx: *ctx, tree: *tree, primed: false };
                match self.find(name, &around)? {
                    Some(bind) => return self.used(&bind, args, scope),
                    None => return fault(format!("`{name}`, which the config gives, isn't defined")),
                }
            }
            Bind::Unread => return fault("a name is used in its LET before it is defined there: that can't be checked yet"),
        })
    }

    fn body(&mut self, body: Body, scope: &Scope<'t>) -> Out<NodeId> {
        match body {
            Body::Expr(e) => self.expr(e, scope),
            Body::Function(d) => {
                let def = &self.tree(scope.tree)[d];
                self.over(Op::Function, def.fn_bounds, def.body, scope)
            }
            Body::Instance(_) => fault("an INSTANCE isn't a value"),
        }
    }

    fn let_node(&mut self, lets: &[u32], body: NodeId) -> NodeId {
        lets.iter().rev().fold(body, |body, &slot| self.node(Op::Let(slot), &[body]))
    }

    /// What an argument stands for, where its parameter takes no arguments of its own.
    fn argument(&mut self, e: ExprId, scope: &Scope<'t>) -> Out<Bind<'t>> {
        let of = Rc::new(Closure { params: Vec::new(), body: Body::Expr(e), scope: scope.clone() });
        let t = self.tree(scope.tree);
        if matches!(t[e], Expr::Lambda(..) | Expr::Op(_)) {
            return self.operator(e, scope);
        }
        // A name that can't be read is read where it is used, if anywhere: that refuses it then.
        if let Expr::Name(_) = t[e]
            && let Ok(Some(b)) = self.find(t.word(e), scope)
            && let Bind::Var(_) | Bind::Const(_) | Bind::Def(_) | Bind::Op(_) | Bind::Builtin(_) = b
            && !scope.primed
        {
            return if self.is_undone(t.word(e), scope)? { undone(t.word(e)) } else { Ok(b) };
        }
        Ok(Bind::Op(of))
    }

    /// What an argument stands for, where its parameter is an operator.
    fn operator(&mut self, e: ExprId, scope: &Scope<'t>) -> Out<Bind<'t>> {
        let t = self.tree(scope.tree);
        Ok(match t[e] {
            Expr::Lambda(names, body) => {
                let params = t.list(names).map(|n| (t.word(n), 0)).collect();
                Bind::Op(Rc::new(Closure { params, body: Body::Expr(body), scope: scope.clone() }))
            }
            Expr::Name(_) | Expr::Op(_) | Expr::Member(..) => self.resolve(e, scope)?,
            // SANY lets it through where a `RECURSIVE` operator isn't defined yet.
            _ => return fault("a value stands for an operator here: that can't be checked"),
        })
    }

    /// The scope of an operator's body with these arguments, and the slots that keep their values. `init` is
    /// whether the body is a part of an `Init` (see [`Compiler::kept`]).
    fn arguments(
        &mut self,
        c: &Closure<'t>,
        args: &[ExprId],
        scope: &Scope<'t>,
        init: bool,
        apart: Option<&[NodeId]>,
    ) -> Out<(Scope<'t>, Vec<u32>)> {
        if args.len() != c.params.len() {
            return fault(format!("{} arguments for an operator that takes {}", args.len(), c.params.len()));
        }
        let mut inside = Scope { primed: scope.primed || c.scope.primed, ..c.scope.clone() };
        let mut lets = Vec::new();
        for (&(name, arity), &e) in c.params.iter().zip(args) {
            let bind = if arity > 0 {
                self.operator(e, scope)?
            } else if self.level(e, scope)? & (PRIMES | TEMPORAL) != 0 {
                Bind::Op(Rc::new(Closure { params: Vec::new(), body: Body::Expr(e), scope: scope.clone() }))
            } else {
                let of = Rc::new(Closure { params: Vec::new(), body: Body::Expr(e), scope: scope.clone() });
                // To pass a value on isn't to use it.
                let valued = self.valued.len();
                let node = self.expr(e, scope)?;
                self.valued.truncate(valued);
                match apart {
                    Some(around) if self.unsteady[node as usize] => Bind::Node(self.frame(), self.for_all_steps(node, around)),
                    _ => self.kept(node, of, init, &mut lets),
                }
            };
            inside = inside.with(name, bind);
        }
        Ok((inside, lets))
    }

    /// `apart` if each of `all` is a constant, which TLC then works out where it takes `Next` apart. Before the first state
    /// there are no registers, so one that reads or sets one fails there and is worked out in each step.
    fn constants_apart(&mut self, apart: Option<Vec<NodeId>>, all: &[ExprId], scope: &Scope<'t>) -> Out<Option<Vec<NodeId>>> {
        if apart.is_some() {
            for &e in all {
                if self.level(e, scope)? & STEADY != 0 {
                    return Ok(None);
                }
            }
        }
        Ok(apart)
    }

    /// `node`, which is a constant, with one value for all steps, or one for each choice of the `\E`s `around` it.
    fn for_all_steps(&mut self, node: NodeId, around: &[NodeId]) -> NodeId {
        if !self.unsteady[node as usize] {
            return node;
        }
        self.p.once_each.push(Mutex::default());
        let one = self.node(Op::OnceEach(crate::lexer::small(self.p.once_each.len() - 1)), &[&[node], around].concat());
        self.unsteady[one as usize] = false;
        one
    }

    /// Binds a name to `node`, whose value is kept in a slot unless it is there already. An `Init` gives its
    /// variables one value after another, so there what reads them is worked out at each use.
    fn kept(&mut self, node: NodeId, of: Rc<Closure<'t>>, init: bool, lets: &mut Vec<u32>) -> Bind<'t> {
        let node = match self.p.nodes[node as usize].op {
            _ if init && self.reads_variables(node) => node,
            Op::Const(_) | Op::Slot(_) | Op::Lazy(_) | Op::Var(_) | Op::Prime(_) => node,
            _ => {
                let slot = self.slots(1);
                lets.push(slot);
                self.node(Op::Lazy(slot), &[node])
            }
        };
        Bind::Lazy(self.frame(), node, of)
    }

    /// Notes that the value of `node` is used, and with it those that it is made of.
    fn has_value(&mut self, node: NodeId) {
        let (mut todo, mut seen) = (vec![node], HashSet::new());
        while let Some(n) = todo.pop() {
            if !self.unsteady[n as usize] || self.valued.contains(&n) || !seen.insert(n) {
                continue;
            }
            if matches!(self.p.nodes[n as usize].op, Op::Lazy(_)) {
                self.valued.push(n);
            }
            todo.extend(self.p.kids(n));
        }
    }

    /// Whether the value of `node` may depend on the variables. It looks at what was compiled, for
    /// [`Compiler::level`] doesn't say what a value bound to a node reads.
    fn reads_variables(&self, node: NodeId) -> bool {
        let (mut todo, mut seen) = (vec![node], HashSet::new());
        while let Some(n) = todo.pop() {
            if !seen.insert(n) {
                continue;
            }
            match self.p.nodes[n as usize].op {
                Op::Var(_) | Op::Enabled(_) | Op::Composed(_) | Op::Pass(_) | Op::Passed => return true,
                Op::Call(f) | Op::CallSelf(f) => todo.push(self.p.funcs[f as usize].body),
                _ => {}
            }
            todo.extend(self.p.kids(n));
        }
        false
    }

    /// The constant definition that `call` works out once, as `once` says. If it changes a file, or reads one that may change, that
    /// is before the first state.
    fn early(&mut self, once: Op, call: NodeId) -> NodeId {
        let node = self.node(once, &[call]);
        let (mut funcs, mut used) = (HashSet::new(), HashMap::new());
        if self.reaches(call, &mut used, |op| matches!(op, Op::Lib(l) if l.is_outside()), &mut |f| funcs.insert(f)) {
            self.p.early.push(Root { id: node, frame: 0 });
        }
        node
    }

    /// Whether the value of `node` may depend on the next state: an argument counts where the function uses it.
    fn reads_next(&self, node: NodeId) -> bool {
        let (mut funcs, mut used) = (HashSet::new(), HashMap::new());
        self.reaches(node, &mut used, |op| matches!(op, Op::Prime(_)), &mut |f| funcs.insert(f))
    }

    /// Whether `node` uses a node that is `what`; `into` says whether to look inside a function that it calls.
    fn reaches(
        &self,
        node: NodeId,
        used: &mut HashMap<(u32, u32), bool>,
        what: impl Fn(Op) -> bool,
        into: &mut impl FnMut(u32) -> bool,
    ) -> bool {
        let (mut todo, mut seen) = (vec![node], HashSet::new());
        while let Some(n) = todo.pop() {
            if !seen.insert(n) {
                continue;
            }
            let op = self.p.nodes[n as usize].op;
            if what(op) {
                return true;
            }
            let (Op::Call(f) | Op::CallSelf(f)) = op else {
                if let Op::Pass(i) = op {
                    let func = self.p.passed[i as usize].func;
                    if into(func) {
                        todo.push(self.p.funcs[func as usize].body);
                    }
                }
                todo.extend(self.p.kids(n));
                continue;
            };
            if into(f) {
                todo.push(self.p.funcs[f as usize].body);
            }
            for (i, &arg) in (0..).zip(self.p.kids(n)) {
                if self.uses(f, i, used) {
                    todo.push(arg);
                }
            }
        }
        false
    }

    /// Whether the function `f` uses its argument `i`. Until that is known, it does.
    fn uses(&self, f: u32, i: u32, used: &mut HashMap<(u32, u32), bool>) -> bool {
        if let Some(&known) = used.get(&(f, i)) {
            return known;
        }
        used.insert((f, i), true);
        let found = self.uses_slot(self.p.funcs[f as usize].body, i, used);
        used.insert((f, i), found);
        found
    }

    fn uses_slot(&self, body: NodeId, slot: u32, used: &mut HashMap<(u32, u32), bool>) -> bool {
        self.reaches(body, used, |op| op == Op::Slot(slot), &mut |_| false)
    }

    /// The scope inside a `LET`, and the slots that keep the values of its definitions. `init` is whether its
    /// body is a part of an `Init` (see [`Compiler::kept`]), and `act` whether it is that or an action: around one TLC
    /// keeps no value, so a register, or what is random, is asked for again at each use.
    fn let_scope(&mut self, defs: List<LetPartId>, scope: &Scope<'t>, act: bool, init: bool) -> Out<(Scope<'t>, Vec<u32>)> {
        let t = self.tree(scope.tree);
        let mut inside = self.declared(defs, scope);
        let mut lets = Vec::new();
        for d in t.let_defs(defs) {
            let def = &t[d];
            let name = t.name(def.name);
            let after = inside.clone();
            if !def.fn_bounds.is_empty() {
                inside = inside.with(name, Bind::Unread);
            }
            let (body, bind) = self.let_def(d, &inside)?;
            let Bind::Op(of) = bind else {
                inside = after.with(name, bind);
                continue;
            };
            let bind = if !def.params.is_empty() || self.def_level(def, &inside, &inside)? & (PRIMES | TEMPORAL) != 0 {
                Bind::Op(of)
            } else {
                let valued = self.valued.len();
                let node = self.body(body, &inside)?;
                self.valued.truncate(valued);
                if act && self.unsteady[node as usize] {
                    self.again += 1;
                    Bind::Lazy(self.frame(), node, of)
                } else {
                    self.kept(node, of, init, &mut lets)
                }
            };
            inside = after.with(name, bind);
        }
        Ok((inside, lets))
    }

    /// What a definition of a `LET` is where its value isn't kept.
    fn let_def(&mut self, d: DefId, scope: &Scope<'t>) -> Out<(Body, Bind<'t>)> {
        let t = self.tree(scope.tree);
        let def = &t[d];
        let body = match t[def.body] {
            Expr::Instance(i) => Body::Instance(i),
            _ if def.fn_bounds.is_empty() => Body::Expr(def.body),
            _ => Body::Function(d),
        };
        let of = Closure { params: params(t, def), body, scope: scope.clone() };
        Ok((
            body,
            match body {
                Body::Instance(_) => self.let_instance(t.name(def.name), of)?,
                _ if mentions(t, def.body, t.name(def.name)) => Bind::Recursive(Rc::new(self.recursive(d, scope, true)?)),
                _ => Bind::Op(Rc::new(of)),
            },
        ))
    }

    /// `scope` with what a `LET` declares `RECURSIVE`: until it is defined its name is of nothing else.
    fn declared(&self, parts: List<LetPartId>, scope: &Scope<'t>) -> Scope<'t> {
        let t = self.tree(scope.tree);
        let mut inside = scope.clone();
        for p in t.list(parts) {
            if let LetPart::Recursive(all) = &t[p] {
                inside = all.iter().fold(inside, |s, d| s.with(t.name(d.name), Bind::Unread));
            }
        }
        inside
    }

    fn recursive(&mut self, d: DefId, scope: &Scope<'t>, own: bool) -> Out<Recursive<'t>> {
        let def = &self.tree(scope.tree)[d];
        let name = self.tree(scope.tree).name(def.name);
        let inside = self.opaque(scope, def);
        let inside = if own { inside.with(name, Bind::Const(FALSE)) } else { inside };
        let level = self.level(def.body, &inside)? | self.bounds_level(def, scope)?;
        Ok(Recursive { def: d, scope: scope.clone(), level, own, operators: Vec::new(), made: RefCell::default() })
    }

    /// The function made of what uses itself, for where `scope` is.
    fn made(&mut self, bind: &Bind<'t>, scope: &Scope<'t>) -> Out<Rc<Made<'t>>> {
        let r = match bind {
            Bind::Recursive(r) => r,
            Bind::Itself(m) if m.primed == scope.primed && m.enabled == self.own_in(m.primed, m.level) => {
                return Ok(m.clone());
            }
            _ => return fault("a prime or an `ENABLED` of a recursive definition of a LET in itself can't be checked yet"),
        };
        let primed = scope.primed || r.scope.primed;
        let enabled = self.own_in(primed, r.level);
        let fits = |m: &&Rc<Made<'t>>| {
            let mut kept = m.captured.iter().flatten().chain(&m.domain);
            m.primed == primed
                && m.enabled == enabled
                && self.frames.iter().any(|f| f.id == m.around)
                && m.part.is_none_or(|part| self.composing.iter().any(|a| a.id == part))
                && kept.all(|&n| self.around(n).is_none())
        };
        if let Some(m) = r.made.borrow().iter().find(fits) {
            return Ok(m.clone());
        }
        let made = Rc::new(self.make(r, r, None, primed, enabled)?);
        r.made.borrow_mut().push(made.clone());
        Ok(made)
    }

    /// A function of `r`, which is `of` with the operators that it is given, or with those of `levels` given at run time.
    fn make(&mut self, r: &Recursive<'t>, of: &Rc<Recursive<'t>>, levels: Option<Levels>, primed: bool, enabled: Own) -> Out<Made<'t>> {
        let scope = &r.scope.primed(primed);
        let t = self.tree(scope.tree);
        let def = &t[r.def];
        let name = t.name(def.name);
        if r.level & TEMPORAL != 0 {
            return fault(format!("the recursive `{name}` is a temporal formula: that can't be checked"));
        }
        let level = in_scope(r.level | levels.iter().flatten().flatten().fold(0, |all, l| all | l), scope);
        let func = self.new_func(name, if def.fn_bounds.is_empty() { def.params.len() - r.operators.len() } else { 1 });
        let domain = if def.fn_bounds.is_empty() { None } else { Some(self.domain(def, scope)?) };
        let (around, part) = (self.frame(), self.composing.last().map(|a| a.id));
        self.enter(self.p.funcs[func as usize].params, CAPTURED);
        let operators: Vec<_> = r.operators.iter().map(|&(i, p)| (i, p.to_owned())).collect();
        let (frame, of) = (self.frame(), Some(of.clone()));
        let made = Made { func, frame, captured: None, around, part, domain, primed, enabled, level, operators, levels, of };
        // Inside, the function's domain is worked out again where it is asked for.
        let itself = Bind::Itself(Rc::new(Made {
            domain: None,
            captured: None,
            operators: made.operators.clone(),
            levels: made.levels.clone(),
            of: made.of.clone(),
            ..made
        }));
        let mut inside = if r.own { scope.with(name, itself) } else { scope.clone() };
        let composes = level & COMPOSED != 0;
        let body = self.apart(composes, |c| {
            let inside = if let Some(levels) = &made.levels {
                c.given_params(def, inside.primed(primed), levels, level)
            } else if def.fn_bounds.is_empty() {
                for (i, &(p, _)) in params(t, def).iter().filter(|p| p.1 == 0).enumerate() {
                    let slot = c.node(Op::Slot(crate::lexer::small(i)), &[]);
                    inside = inside.with(p, held(c.frame(), slot, !primed && !composes));
                }
                inside
            } else {
                c.function_args(def, inside)
            };
            c.expr(def.body, &inside)
        });
        let body = body.map(|(body, lets)| self.let_node(&lets, body));
        let frame = self.frames.pop();
        let body = body?;
        let Some(frame) = frame else { return fault("no frame") };
        let f = &mut self.p.funcs[func as usize];
        f.body = body;
        f.frame = frame.slots;
        // The values it captures go after its arguments.
        f.captured = crate::lexer::small(frame.captured.len());
        Ok(Made { captured: Some(frame.captured), ..made })
    }

    /// A recursive operator with the operators that it is given here, and its other arguments.
    fn given_operators(&mut self, r: &Recursive<'t>, args: &[ExprId], scope: &Scope<'t>) -> Out<(Recursive<'t>, Vec<ExprId>)> {
        let t = self.tree(r.scope.tree);
        let def = &t[r.def];
        let (name, params) = (t.name(def.name), params(t, def));
        if args.len() != params.len() {
            return fault(format!("{} arguments for `{name}`, which takes {}", args.len(), params.len()));
        }
        let mut given =
            Recursive { def: r.def, scope: r.scope.clone(), level: r.level, own: r.own, operators: Vec::new(), made: RefCell::default() };
        let mut values = Vec::new();
        for (i, (&(p, arity), &e)) in params.iter().zip(args).enumerate() {
            if arity == 0 {
                values.push(e);
                continue;
            }
            // In a `'` these are of the next state, as all of it then is.
            let level = self.operator(e, &scope.primed(false))?;
            given.level |= self.bind_level(&level)?;
            let bind = self.operator(e, scope)?;
            given.operators.push((i, p));
            given.scope = given.scope.with(p, bind);
        }
        Ok((given, values))
    }

    /// Uses a recursive operator that takes operators: a function is made for those it is given here.
    fn recursive_with(&mut self, r: &Rc<Recursive<'t>>, args: &[ExprId], scope: &Scope<'t>) -> Out<NodeId> {
        if self.goes_on(r) || self.any_asked(r.level, args, scope)? {
            return self.given_used(r, None, args, scope);
        }
        let (given, values) = self.given_operators(r, args, scope)?;
        let primed = scope.primed || r.scope.primed;
        let enabled = self.own_in(primed, given.level);
        self.making.push(r.key());
        let made = self.make(&given, r, None, primed, enabled);
        self.making.pop();
        self.recursive_use(&made?, &values, scope)
    }

    /// Whether to give `r` its operators at run time. One that it is given may use it too, and so may what else it uses:
    /// to make a function for each could go on for ever.
    fn goes_on(&self, r: &Recursive<'t>) -> bool {
        let key = r.key();
        self.given_in.contains(&key) || self.making.iter().filter(|&&k| k == key).count() > WITHIN_ITSELF
    }

    /// Whether what is made for the `operators` that it was given gives itself the same ones here.
    fn passes_on(&self, operators: &[(usize, String)], args: &[ExprId], scope: &Scope<'t>) -> bool {
        let t = self.tree(scope.tree);
        operators.iter().all(|(i, p)| args.get(*i).is_none_or(|&e| matches!(t[e], Expr::Name(_)) && t.word(e) == p))
    }

    // Operators that are given at run time.

    /// The scope in a function whose parameters are in its first slots, some of them operators.
    /// `level` is of what the function is made of.
    fn given_params(&mut self, def: &Def, mut inside: Scope<'t>, levels: &Levels, level: u8) -> Scope<'t> {
        let (frame, primed, enabled) = (self.frame(), inside.primed, self.enabled);
        let composes = levels.iter().flatten().fold(level, |all, l| all | l) & COMPOSED != 0;
        for (i, (&(p, arity), level)) in params(self.tree(inside.tree), def).iter().zip(levels).enumerate() {
            let node = self.node(Op::Slot(crate::lexer::small(i)), &[]);
            let bind = match *level {
                Some(level) => Bind::Passed(Rc::new(Passed { frame, node, arity, level, primed, enabled })),
                None => held(frame, node, !primed && !composes),
            };
            inside = inside.with(p, bind);
        }
        inside
    }

    /// The arguments of `def` as it is given them at run time, and the levels of those that are operators. For a step, or
    /// with `true` an `Init`, those that may give a variable a value, or read one that has none yet, are passed as well.
    /// So are those that read variables where `level`, what `def` has, or an argument has a `\cdot`, and those with primes
    /// where `def` or an operator that it is given [asks](Self::any_asked) with an `ENABLED`.
    /// So is each that the function around was made to be passed, `made`: what it gives itself then only adds to these, and ends.
    fn given_args(
        &mut self,
        (def, tree, level): (&Def, usize, u8),
        args: &[ExprId],
        scope: &Scope<'t>,
        step: Option<bool>,
        made: Option<&Levels>,
    ) -> Out<(Vec<NodeId>, Levels)> {
        let t = self.tree(tree);
        if args.len() != def.params.len() {
            return fault(format!("{} arguments for `{}`, which takes {}", args.len(), t.name(def.name), def.params.len()));
        }
        let composes = self.composes(level, args, scope)?;
        let asks = self.asks(level, args, scope)?;
        let (mut nodes, mut levels) = (Vec::new(), Vec::new());
        for (i, (p, &e)) in def.params.iter().zip(args).enumerate() {
            let is_passed = made.is_some_and(|m| m[i].is_some());
            let apart = if composes { LEVEL_VARS } else { 0 } | if asks { PRIMES } else { 0 };
            let varies = self.level(e, scope)? & apart != 0;
            if p.arity == 0 && !is_passed && !varies && !self.is_late(e, scope, step)? {
                nodes.push(self.expr(e, scope)?);
                levels.push(None);
                continue;
            }
            let (node, level) = self.pass(e, p.arity, scope, step, composes)?;
            nodes.push(node);
            levels.push(Some(level));
        }
        Ok((nodes, levels))
    }

    /// Whether an argument of a step, or with `true` of an `Init`, may give a variable a value or read one that it gets only
    /// where the argument is used.
    fn is_late(&mut self, e: ExprId, scope: &Scope<'t>, step: Option<bool>) -> Out<bool> {
        let Some(init) = step else { return Ok(false) };
        if !self.is_step(e, scope, init)? {
            return Ok(false);
        }
        if !init {
            return Ok(true);
        }
        let node = self.expr(e, scope)?;
        Ok(self.reads_variables(node))
    }

    /// What `e` stands for as a value to pass to a function, which takes so many arguments, and its level.
    /// `composes` is whether it may be used in a `\cdot` there.
    fn pass(&mut self, e: ExprId, arity: u32, scope: &Scope<'t>, step: Option<bool>, composes: bool) -> Out<(NodeId, u8)> {
        let t = self.tree(scope.tree);
        let named = if let Expr::Name(_) = t[e] { self.named(t.word(e), scope) } else { None };
        let bind = match named {
            Some(b @ Bind::Passed(_)) => b,
            _ if arity > 0 => self.operator(e, scope)?,
            _ => Bind::Op(Rc::new(Closure { params: Vec::new(), body: Body::Expr(e), scope: scope.clone() })),
        };
        if let Bind::Passed(p) = &bind {
            if p.arity != arity {
                return fault(format!("an operator that takes {} where one that takes {arity} is needed", p.arity));
            }
            self.fits(p, scope)?;
            return Ok((self.reach(p.frame, p.node)?, p.level));
        }
        let level = in_scope(self.bind_level(&bind)?, scope);
        let init = step == Some(true);
        let gives = level & if init { LEVEL_VARS } else { PRIMES } != 0;
        let late = self.late;
        let known = if let Bind::Def(g) = &bind {
            let (primed, enabled) = (scope.primed, self.enabled);
            let known = PassedAs { of: key(g), otherwise: g.otherwise, arity, level, primed, enabled, init, late: late || init, composes };
            if let Some(&at) = self.passed_as.get(&known) {
                return Ok((self.node(Op::Pass(at), &[]), level));
            }
            if self.passing.contains(&known) {
                let t = self.tree(g.tree);
                return fault(format!(
                    "`{}`, of an instance in a LET or with arguments, is passed on in its own body: that can't be checked yet",
                    t.name(t[g.def].name)
                ));
            }
            Some(known)
        } else {
            None
        };
        // It has its number before its body is compiled, which may pass it too.
        let name = "an operator that is an argument";
        let func = self.new_func(name, arity as usize);
        let step = gives.then(|| {
            self.p.step_funcs.push(StepFunc { name: name.to_owned(), params: arity, captured: 0, frame: arity, body: 0 });
            crate::lexer::small(self.p.step_funcs.len() - 1)
        });
        let op = PassedOp { func, step };
        self.p.passed.push(op);
        let at = crate::lexer::small(self.p.passed.len() - 1);
        let passing = self.passing.len();
        if let Some(k) = known {
            // One of an instance in a `LET` or with arguments may use names from around it: it is made for each place.
            if self.inner.contains(&k.of.0) {
                self.passing.push(k);
            } else {
                self.passed_as.insert(k, at);
            }
        }
        self.late |= init;
        let made = self.passed_body(op, (&bind, level), arity, scope, (init, composes));
        self.late = late;
        self.passing.truncate(passing);
        let captured = made.inspect_err(|e| {
            // Nothing uses it, but what looks at all that are passed finds it.
            let body = self.failing(e.msg.clone());
            self.p.funcs[func as usize].body = body;
            if let Some(step) = step {
                self.p.step_funcs[step as usize].body = self.add_act(Act::Guard(body));
            }
        })?;
        Ok((self.node(Op::Pass(at), &captured), level))
    }

    /// Compiles the function and the step made of an operator to pass, and says what they capture.
    fn passed_body(
        &mut self,
        op: PassedOp,
        (bind, level): (&Bind<'t>, u8),
        arity: u32,
        scope: &Scope<'t>,
        (init, composes): (bool, bool),
    ) -> Out<Vec<NodeId>> {
        let around = self.frame();
        // Its arguments are one value in all of it.
        let is_held = level & COMPOSED == 0;
        let value = |c: &mut Self| {
            c.enter(arity, CAPTURED);
            let body = c.apart(composes, |c| {
                let vals: Vec<NodeId> = (0..arity).map(|i| c.node(Op::Slot(i), &[])).collect();
                c.called(bind, &vals, scope, is_held)
            });
            let (body, lets) = body?;
            Ok((c.let_node(&lets, body), c.frames.pop()))
        };
        // As a value it may never be asked for.
        let (body, frame) = if op.step.is_some() { self.attempt(value) } else { value(self) }.or_else(|e| {
            if op.step.is_none() {
                return Err(e);
            }
            let node = self.failing(e.msg);
            Ok((node, None))
        })?;
        let mut captured = Vec::new();
        let f = &mut self.p.funcs[op.func as usize];
        f.body = body;
        if let Some(frame) = frame {
            f.frame = frame.slots;
            f.captured = crate::lexer::small(frame.captured.len());
            captured = frame.captured;
        }
        if let Some(func) = op.step {
            self.enter(arity, CAPTURED);
            let nothing = self.given.is_some().then(Vars::default);
            let (given, may) = (std::mem::replace(&mut self.given, nothing), self.may.take());
            let body = self.apart(composes, |c| c.called_act(bind, arity, scope, init, is_held));
            let body = body.map(|(body, lets)| self.let_act(&lets, body));
            (self.given, self.may) = (given, may);
            let frame = self.frames.pop();
            let body = body?;
            let Some(frame) = frame else { return fault("no frame") };
            let f = &mut self.p.step_funcs[func as usize];
            (f.body, f.frame, f.captured) = (body, frame.slots, crate::lexer::small(frame.captured.len()));
            captured.extend(frame.captured);
        }
        captured.into_iter().map(|n| self.reach(around, n)).collect()
    }

    /// Uses an operator as a step, with the first slots for arguments.
    fn called_act(&mut self, bind: &Bind<'t>, arity: u32, scope: &Scope<'t>, init: bool, is_held: bool) -> Out<ActId> {
        let vals: Vec<NodeId> = (0..arity).map(|i| self.node(Op::Slot(i), &[])).collect();
        let opened = match bind {
            Bind::Op(_) | Bind::Def(_) => self.opened_with(bind, &vals, scope, is_held)?,
            _ => None,
        };
        if let Some((Body::Expr(e), inside)) = opened {
            return self.act(e, &inside, init, false);
        }
        let test = self.called(bind, &vals, scope, is_held)?;
        Ok(self.add_act(Act::Guard(test)))
    }

    /// Refuses a passed operator where it isn't the one that it was passed as.
    fn fits(&self, p: &Passed, scope: &Scope<'t>) -> Out<()> {
        if scope.primed && !p.primed {
            return fault("a recursive definition primes its parameter: that can't be checked");
        }
        // Only the variables of instances have other next values in one `ENABLED` than in another.
        if p.enabled != self.enabled && p.level & PRIMES != 0 && self.p.mapped > 0 {
            return fault("an argument with primes in an `ENABLED` or a `\\cdot`, in a spec with instances, can't be checked yet");
        }
        if p.enabled.now != self.enabled.now && p.level & LEVEL_VARS != 0 && self.p.mapped > 0 {
            return fault(
                "an argument that reads variables in a `\\cdot` of an instance, in a step that uses itself, can't be checked yet",
            );
        }
        Ok(())
    }

    /// Uses an operator that is given at run time.
    fn use_passed(&mut self, p: &Passed, args: Vec<NodeId>, scope: &Scope<'t>) -> Out<NodeId> {
        if args.len() != p.arity as usize {
            return fault(format!("{} arguments for an operator that takes {}", args.len(), p.arity));
        }
        self.fits(p, scope)?;
        let of = self.reach(p.frame, p.node)?;
        let node = self.node(Op::Passed, &[&[of], &args[..]].concat());
        self.unsteady[node as usize] |= p.level & UNSTEADY != 0;
        Ok(node)
    }

    /// Uses `r`, giving it its operators at run time; `itself` if that is in the body of what was made so.
    fn given_used(&mut self, r: &Rc<Recursive<'t>>, itself: Option<&Rc<Made<'t>>>, args: &[ExprId], scope: &Scope<'t>) -> Out<NodeId> {
        if let Some(g) = self.as_global(r) {
            return self.given_def(&g, args, scope);
        }
        let def = &self.tree(r.scope.tree)[r.def];
        let (nodes, mut levels) =
            self.given_args((def, r.scope.tree, r.level), args, scope, None, itself.and_then(|m| m.levels.as_ref()))?;
        if let Some(m) = itself {
            let m = self.made(&Bind::Itself(m.clone()), scope)?;
            if join(&mut levels, m.levels.as_ref()) {
                return self.recursive_call(&m, nodes);
            }
        }
        let primed = scope.primed || r.scope.primed;
        let all = levels.iter().flatten().fold(r.level, |all, l| all | l);
        let enabled = self.own_in(primed, all);
        let made = self.make(r, r, Some(levels), primed, enabled)?;
        self.recursive_call(&made, nodes)
    }

    /// `r` as a definition of a module, if there is nothing around it.
    fn as_global(&self, r: &Recursive<'t>) -> Option<Global> {
        let alone = r.scope.names.is_none() && !self.inner.contains(&r.scope.ctx);
        alone.then_some(Global { ctx: r.scope.ctx, tree: r.scope.tree, def: r.def, owner: None, otherwise: None })
    }

    /// Uses a definition of a module that takes operators, giving it these at run time.
    fn given_def(&mut self, g: &Global, args: &[ExprId], scope: &Scope<'t>) -> Out<NodeId> {
        let t = self.tree(g.tree);
        let def = &t[g.def];
        let level = self.global_level(g)?;
        let (nodes, levels) = self.given_args((def, g.tree, level), args, scope, None, None)?;
        let known = (key(g), scope.primed, self.enabled, levels);
        if let Some(&func) = self.given_funcs.get(&known) {
            return Ok(self.node(Op::Call(func), &nodes));
        }
        let func = self.new_func(t.name(def.name), nodes.len());
        let levels = known.3.clone();
        self.given_funcs.insert(known, func);
        self.enter(crate::lexer::small(nodes.len()), 0);
        let inside = Scope { names: None, ctx: g.ctx, tree: g.tree, primed: scope.primed };
        let inside = self.given_params(def, inside, &levels, level);
        let copying = std::mem::take(&mut self.copying);
        self.given_in.push(key(g));
        let body = self.expr(def.body, &inside);
        self.given_in.pop();
        self.copying = copying;
        let frame = self.frames.pop().map_or(0, |f| f.slots);
        let f = &mut self.p.funcs[func as usize];
        (f.body, f.frame) = (body?, frame);
        Ok(self.node(Op::Call(func), &nodes))
    }

    /// Uses a definition of a module as a step, giving it operators, and arguments that are steps, at run time.
    fn given_step(&mut self, g: &Global, args: &[ExprId], scope: &Scope<'t>, init: bool) -> Out<ActId> {
        let t = self.tree(g.tree);
        let def = &t[g.def];
        let level = self.global_level(g)?;
        let (nodes, levels) = self.given_args((def, g.tree, level), args, scope, Some(init), None)?;
        let known = (key(g), init, self.enabled, levels);
        if let Some(&func) = self.given_steps.get(&known) {
            return Ok(self.add_act(Act::Call(func, nodes, false)));
        }
        let count = crate::lexer::small(nodes.len());
        self.p.step_funcs.push(StepFunc { name: t.name(def.name).to_owned(), params: count, captured: 0, frame: count, body: 0 });
        let func = crate::lexer::small(self.p.step_funcs.len() - 1);
        let levels = known.3.clone();
        self.given_steps.insert(known, func);
        self.enter(count, 0);
        let inside = self.given_params(def, Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false }, &levels, level);
        let copying = std::mem::replace(&mut self.copying, vec![key(g)]);
        let nothing = self.given.is_some().then(Vars::default);
        let (given, may) = (std::mem::replace(&mut self.given, nothing), self.may.take());
        self.given_in.push(key(g));
        let body = self.act(def.body, &inside, init, false);
        self.given_in.pop();
        (self.copying, self.given, self.may) = (copying, given, may);
        let frame = self.frames.pop().map_or(0, |f| f.slots);
        let f = &mut self.p.step_funcs[func as usize];
        (f.body, f.frame) = (body?, frame);
        Ok(self.add_act(Act::Call(func, nodes, false)))
    }

    /// Whether what has this `level`, or one of its arguments, has a `\cdot`.
    fn composes(&mut self, mut level: u8, args: &[ExprId], scope: &Scope<'t>) -> Out<bool> {
        for &e in args {
            level |= self.level(e, scope)?;
        }
        Ok(level & COMPOSED != 0)
    }

    /// Whether what has this `level`, or an operator that it is given, has an `ENABLED`.
    fn asks(&mut self, mut level: u8, args: &[ExprId], scope: &Scope<'t>) -> Out<bool> {
        for &e in args {
            if self.is_operator(e, scope) {
                level |= self.level(e, scope)?;
            }
        }
        Ok(level & ASKS != 0 && !scope.primed)
    }

    /// Whether any of these arguments has primes, which may be of other values in an `ENABLED` of what has this `level`.
    fn any_asked(&mut self, level: u8, args: &[ExprId], scope: &Scope<'t>) -> Out<bool> {
        if self.asks(level, args, scope)? {
            for &e in args {
                if !self.is_operator(e, scope) && self.level(e, scope)? & PRIMES != 0 {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Whether any of these arguments may be another value in a `\cdot` or an `ENABLED` of what has this `level`.
    fn any_varies(&mut self, level: u8, args: &[ExprId], scope: &Scope<'t>) -> Out<bool> {
        if self.any_asked(level, args, scope)? {
            return Ok(true);
        }
        if self.composes(level, args, scope)? {
            for &e in args {
                if !self.is_operator(e, scope) && self.level(e, scope)? & LEVEL_VARS != 0 {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// The arguments of an operator that is given at run time: values, so none may be another one in a `\cdot` or an `ENABLED`.
    fn passed_args(&mut self, p: &Passed, args: &[ExprId], scope: &Scope<'t>) -> Out<Vec<NodeId>> {
        if p.level & COMPOSED != 0 && self.any_varies(p.level, args, scope)? || self.any_asked(p.level, args, scope)? {
            return fault(GIVEN);
        }
        self.exprs(args.iter().copied(), scope)
    }

    /// Whether any of these arguments [is late](Self::is_late), or [varies](Self::any_varies).
    fn any_late(&mut self, level: u8, args: &[ExprId], scope: &Scope<'t>, init: bool) -> Out<bool> {
        if self.any_varies(level, args, scope)? {
            return Ok(true);
        }
        for &e in args {
            // An operator has no value to be late.
            if !self.is_operator(e, scope) && self.is_late(e, scope, Some(init))? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether the name of the definition `g` stands for it in its module, and not for what the config has in place of it.
    /// In TLC a line of the config changes what an operator that uses itself uses, but not what a function does.
    fn is_its_name(&self, g: &Global) -> bool {
        let t = self.tree(g.tree);
        matches!(self.within(g.ctx, t.name(t[g.def].name)), Some(Bind::Def(of)) if key(of) == key(g))
    }

    /// The function made of the definition `g`, which uses itself, of an instance in a `LET` or with arguments.
    fn made_inside(&mut self, g: &Global, scope: &Scope<'t>) -> Out<Rc<Made<'t>>> {
        let r = self.recursive_inside(g)?;
        self.making.push(key(g));
        let made = self.made(&Bind::Recursive(r), scope);
        self.making.pop();
        made
    }

    /// Uses such a definition; `asked` is whether an `ENABLED` in it may ask about an argument with primes.
    fn used_inside(&mut self, g: &Global, args: &[ExprId], scope: &Scope<'t>, asked: bool) -> Out<NodeId> {
        if !asked {
            let made = self.made_inside(g, scope)?;
            return self.recursive_use(&made, args, scope);
        }
        let r = self.recursive_inside(g)?;
        self.making.push(key(g));
        let used = self.given_used(&r, None, args, scope);
        self.making.pop();
        used
    }

    /// Such a definition as one that uses itself, unless a function is being made of it.
    fn recursive_inside(&mut self, g: &Global) -> Out<Rc<Recursive<'t>>> {
        let r = if let Some(r) = self.recursive.get(&key(g)) {
            r.clone()
        } else {
            let own = !self.tree(g.tree)[g.def].fn_bounds.is_empty() || self.is_its_name(g);
            let r = Rc::new(self.recursive(g.def, &Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false }, own)?);
            self.recursive.insert(key(g), r.clone());
            r
        };
        if self.making.contains(&key(g)) {
            let t = self.tree(g.tree);
            return fault(format!("the recursive `{}` of an instance in a LET can't be checked yet", t.name(t[g.def].name)));
        }
        Ok(r)
    }

    fn new_func(&mut self, name: &str, params: usize) -> u32 {
        let params = crate::lexer::small(params);
        self.p.funcs.push(Func { name: name.to_owned(), params, captured: 0, frame: params, body: 0 });
        crate::lexer::small(self.p.funcs.len() - 1)
    }

    /// The set of what the function definition `def` takes.
    fn domain(&mut self, def: &Def, scope: &Scope<'t>) -> Out<NodeId> {
        let t = self.tree(scope.tree);
        let mut sets = Vec::new();
        for b in t.list(def.fn_bounds) {
            let Some(set) = t[b].set else { return fault("a function's bound has no set") };
            let set = self.expr(set, scope)?;
            let names = if t.only(t[b].vars).is_some_and(|v| matches!(t[v], Expr::Tuple(_))) { 1 } else { t.list(t[b].vars).len() };
            sets.extend(std::iter::repeat_n(set, names));
        }
        Ok(if let [one] = sets[..] { one } else { self.node(Op::Product, &sets) })
    }

    /// Binds what the function definition `def` binds to parts of the function's one argument, in slot 0.
    fn function_args(&mut self, def: &Def, mut scope: Scope<'t>) -> Scope<'t> {
        let t = self.tree(scope.tree);
        let arg = self.node(Op::Slot(0), &[]);
        let mut parts: Vec<(Vec<&'t str>, bool)> = Vec::new();
        for b in t.list(def.fn_bounds) {
            for v in t.list(t[b].vars) {
                parts.push(match t[v] {
                    Expr::Tuple(names) => (t.list(names).map(|n| t.word(n)).collect(), true),
                    _ => (vec![t.word(v)], false),
                });
            }
        }
        let several = parts.len() > 1;
        for (i, (names, tuple)) in parts.iter().enumerate() {
            let mut node = arg;
            if several {
                let at = self.p.values.int(i32::try_from(i + 1).unwrap_or(i32::MAX));
                let at = self.constant(at);
                node = self.node(Op::Apply, &[arg, at]);
            }
            scope = self.bind_names(names, *tuple, node, scope);
        }
        scope
    }

    /// Calls a recursive operator, or gives a recursive function as a value.
    fn recursive_use(&mut self, m: &Made, args: &[ExprId], scope: &Scope<'t>) -> Out<NodeId> {
        let f = &self.p.funcs[m.func as usize];
        if let (Some(domain), []) = (m.domain, args) {
            let slot = self.slots(1);
            let x = self.node(Op::Slot(slot), &[]);
            let call = self.recursive_call(m, vec![x])?;
            let domain = self.reach(m.around, domain)?;
            let function = self.node(Op::Function(slot), &[call, domain]);
            self.p.by_itself.insert(function);
            return Ok(function);
        }
        if args.len() != f.params as usize {
            return fault(format!("{} arguments for `{}`, which takes {}", args.len(), f.name, f.params));
        }
        let args = self.exprs(args.iter().copied(), scope)?;
        self.recursive_call(m, args)
    }

    fn recursive_call(&mut self, m: &Made, mut args: Vec<NodeId>) -> Out<NodeId> {
        let Some(captured) = &m.captured else {
            if self.frame() != m.frame {
                return fault("a recursive definition is used inside another one in its LET: that can't be checked yet");
            }
            return Ok(self.node(Op::CallSelf(m.func), &args));
        };
        for &node in captured {
            args.push(self.reach(m.around, node)?);
        }
        Ok(self.node(Op::Call(m.func), &args))
    }

    /// `f[x]` where `f` is a function definition that uses itself: a call, so that `f`'s domain may be
    /// infinite and its other values aren't needed.
    fn recursive_apply(&mut self, f: ExprId, x: NodeId, scope: &Scope<'t>) -> Out<Option<NodeId>> {
        let t = self.tree(scope.tree);
        if !matches!(t[f], Expr::Name(_) | Expr::Member(..)) {
            return Ok(None);
        }
        let (bind, lets) = self.resolve_kept(f, scope)?;
        let made = match bind {
            Bind::Recursive(r) if self.tree(r.scope.tree)[r.def].fn_bounds.is_empty() => return Ok(None),
            bind @ (Bind::Recursive(_) | Bind::Itself(_)) => self.made(&bind, scope)?,
            Bind::Def(g) => {
                let Some(made) = self.recursive_function(&g, scope)? else { return Ok(None) };
                made
            }
            _ => return Ok(None),
        };
        if self.p.funcs[made.func as usize].params != 1 {
            return Ok(None);
        }
        let mut call = self.recursive_call(&made, vec![x])?;
        if let Some(domain) = made.domain {
            let domain = self.reach(made.around, domain)?;
            call = self.node(Op::InDomain, &[call, x, domain]);
        }
        Ok(Some(self.let_node(&lets, call)))
    }

    /// Where the body of the definition `g` is read. A function that uses itself is the same one there, whatever its name alone
    /// would be in an instance: TLC may have worked out another by then.
    fn body_scope(&self, g: &Global, primed: bool) -> Scope<'t> {
        let inside = Scope { names: None, ctx: g.ctx, tree: g.tree, primed };
        let t = self.tree(g.tree);
        let def = &t[g.def];
        let name = t.name(def.name);
        if self.instanced.is_empty() || def.fn_bounds.is_empty() || !mentions(t, def.body, name) || !self.is_its_name(g) {
            return inside;
        }
        inside.with(name, Bind::Def(Rc::new(Global { otherwise: None, ..g.clone() })))
    }

    /// The function made of a module's `f[x \in S] == ...` that uses itself.
    fn recursive_function(&mut self, g: &Global, scope: &Scope<'t>) -> Out<Option<Rc<Made<'t>>>> {
        let t = self.tree(g.tree);
        let def = &t[g.def];
        if def.fn_bounds.is_empty() || !mentions(t, def.body, t.name(def.name)) {
            return Ok(None);
        }
        if self.inner.contains(&g.ctx) || !self.is_its_name(g) {
            return self.made_inside(g, scope).map(Some);
        }
        let inside = self.body_scope(g, scope.primed);
        let func = if let Some(&f) = self.funcs.get(&(key(g), scope.primed, self.enabled)) {
            f
        } else {
            let func = self.new_func(t.name(def.name), 1);
            self.funcs.insert((key(g), scope.primed, self.enabled), func);
            self.enter(1, 0);
            let args = self.function_args(def, inside.clone());
            let body = self.expr(def.body, &args);
            let frame = self.frames.pop().map_or(0, |f| f.slots);
            let f = &mut self.p.funcs[func as usize];
            (f.body, f.frame) = (body?, frame);
            func
        };
        let domain = Some(self.domain(def, &inside)?);
        let around = self.frame();
        let (primed, enabled) = (scope.primed, self.enabled);
        Ok(Some(Rc::new(Made {
            func,
            frame: around,
            captured: Some(Vec::new()),
            around,
            part: None,
            domain,
            primed,
            enabled,
            level: 0,
            operators: Vec::new(),
            levels: None,
            of: None,
        })))
    }

    /// Uses a definition that TLC works out before the first state, and if that fails, where it is used: in `ctx`.
    fn early_or_here(&mut self, g: &Global, ctx: usize, args: &[ExprId], scope: &Scope<'t>) -> Out<NodeId> {
        let once = Rc::new(Global { otherwise: None, ..g.clone() });
        let first = self.def_used(&once, args, scope)?;
        // What is random would be another draw at each use, and what isn't worked out once may not fail each time.
        if self.inner.contains(&g.ctx) || self.global_level(&once)? != 0 {
            return Ok(first);
        }
        let here = Rc::new(Global { ctx, otherwise: None, ..g.clone() });
        let second = self.attempt(|c| {
            // TLC has worked out by then what this reads of the modules that it comes to later.
            let inside = c.tree(g.tree).inside(g.def).map(|e| (ctx, g.tree, e)).collect();
            if let Some(why) = c.what_waits(inside)? { fault(why) } else { c.def_used(&here, args, scope) }
        });
        let second = second.unwrap_or_else(|e| self.failing(e.msg));
        let next = crate::lexer::small(self.p.early_fails.len());
        let at = *self.tried.entry((key(g), ctx)).or_insert(next);
        if at == next {
            self.p.early_fails.push(OnceLock::new());
        }
        Ok(self.node(Op::Early(at), &[first, second]))
    }

    /// Uses a definition of a module.
    fn def_used(&mut self, g: &Rc<Global>, args: &[ExprId], scope: &Scope<'t>) -> Out<NodeId> {
        let t = self.tree(g.tree);
        let def = &t[g.def];
        let name = t.name(def.name);
        if args.len() != def.params.len() {
            return fault(format!("{} arguments for `{name}`, which takes {}", args.len(), def.params.len()));
        }
        let inner = self.inner.contains(&g.ctx);
        if args.is_empty() && !inner && !matches!(self.tree(g.tree)[def.body], Expr::Num(_) | Expr::Str(_) | Expr::Bool(_)) {
            if let Some(&(once, func)) = self.constants.get(&key(g)) {
                let call = self.node(Op::Call(func), &[]);
                return Ok(self.node(once, &[call]));
            }
            let level = self.bind_level(&Bind::Def(g.clone()))?;
            if level & STEADY == 0 {
                let func = self.new_func(name, 0);
                // Whether something is in an [`Op::Once`] is asked of the set inside: a random one would be another each time.
                let once = if level & UNSTEADY != 0 {
                    self.p.once_each.push(Mutex::default());
                    Op::OnceEach(crate::lexer::small(self.p.once_each.len() - 1))
                } else {
                    self.p.once.push(OnceLock::new());
                    Op::Once(crate::lexer::small(self.p.once.len() - 1))
                };
                self.constants.insert(key(g), (once, func));
                let copying = std::mem::take(&mut self.copying);
                self.enter(0, 0);
                let inside = self.body_scope(g, false);
                let body = self.body(if def.fn_bounds.is_empty() { Body::Expr(def.body) } else { Body::Function(g.def) }, &inside);
                self.copying = copying;
                let frame = self.frames.pop().map_or(0, |f| f.slots);
                let f = &mut self.p.funcs[func as usize];
                (f.body, f.frame) = (body?, frame);
                let call = self.node(Op::Call(func), &[]);
                return Ok(self.early(once, call));
            }
        }
        if let Some(made) = self.recursive_function(g, scope)? {
            return self.recursive_use(&made, &[], scope);
        }
        let inside = self.body_scope(g, false);
        let takes_operators = def.params.iter().any(|p| p.arity > 0);
        let using_itself = self.copying.contains(&key(g));
        // A function has its arguments' values, not their next ones: where one may be primed, only a copy will do.
        let (primes, asked) = self.primes_argument(g, args, scope)?;
        let small = self.copying.len() < COPIES && t.at_most(def.body, SMALL);
        // Nor is an argument's value kept in an `ENABLED` or a prime.
        let again = (self.enabled.enabled || scope.primed) && self.any_unsteady(args, scope)?;
        let copy = takes_operators || (!using_itself && !mentions(t, def.body, name) && (inner || primes || again || small));
        if copy {
            if takes_operators && !inner && self.given_in.contains(&key(g)) {
                return self.given_def(g, args, scope);
            }
            if takes_operators && mentions(t, def.body, name) {
                let r = Rc::new(self.recursive(g.def, &inside, self.is_its_name(g))?);
                return self.recursive_with(&r, args, scope);
            }
            // An argument may use it too, but what goes on for ever has to stop.
            if takes_operators && self.copying.iter().filter(|&&k| k == key(g)).count() > WITHIN_ITSELF {
                if !inner {
                    return self.given_def(g, args, scope);
                }
                return fault(format!("`{name}` takes an operator, and what it uses uses it: that can't be checked yet"));
            }
            let body = if def.fn_bounds.is_empty() { Body::Expr(def.body) } else { Body::Function(g.def) };
            let c = Closure { params: params(t, def), body, scope: inside };
            let (inside, lets) = self.arguments(&c, args, scope, false, None)?;
            self.copying.push(key(g));
            let node = self.body(body, &inside);
            self.copying.pop();
            return Ok(self.let_node(&lets, node?));
        }
        let composes = primes && self.global_level(g)? & COMPOSED != 0;
        if inner && !composes && mentions(t, def.body, name) {
            return self.used_inside(g, args, scope, asked);
        }
        if inner {
            let said = format!("the recursive `{name}` of an instance in a LET can't be checked yet");
            return fault(if composes { AROUND.to_owned() } else { said });
        }
        // Where one of its primes may be of a parameter, that one is refused.
        if composes || asked || primes && !self.primes_only_variables(g) {
            return self.given_def(g, args, scope);
        }
        let func = if let Some(&f) = self.funcs.get(&(key(g), scope.primed, self.enabled)) {
            f
        } else {
            let func = self.new_func(name, def.params.len());
            self.funcs.insert((key(g), scope.primed, self.enabled), func);
            self.enter(crate::lexer::small(def.params.len()), 0);
            let mut inside = inside.primed(scope.primed);
            for (i, &(p, _)) in params(t, def).iter().enumerate() {
                let slot = self.node(Op::Slot(crate::lexer::small(i)), &[]);
                inside = inside.with(p, Bind::Node(self.frame(), slot));
            }
            let copying = std::mem::take(&mut self.copying);
            let body = self.body(if def.fn_bounds.is_empty() { Body::Expr(def.body) } else { Body::Function(g.def) }, &inside);
            self.copying = copying;
            let frame = self.frames.pop().map_or(0, |f| f.slots);
            let f = &mut self.p.funcs[func as usize];
            (f.body, f.frame) = (body?, frame);
            func
        };
        let args = self.exprs(args.iter().copied(), scope)?;
        Ok(self.node(Op::Call(func), &args))
    }

    fn any_unsteady(&mut self, args: &[ExprId], scope: &Scope<'t>) -> Out<bool> {
        for &a in args {
            if self.level(a, scope)? & UNSTEADY != 0 {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether the definition `g` may have another value for one of its arguments than here, as it primes the parameter or has an
    /// `ENABLED`; and whether that is as [an `ENABLED` may ask](Self::any_asked) about it.
    fn primes_argument(&mut self, g: &Global, args: &[ExprId], scope: &Scope<'t>) -> Out<(bool, bool)> {
        if scope.primed || args.is_empty() {
            return Ok((false, false));
        }
        let level = self.global_level(g)?;
        if self.any_asked(level, args, scope)? {
            return Ok((true, true));
        }
        if level & (PRIMES | ENABLED_PRIMES) != 0 {
            let def = &self.tree(g.tree)[g.def];
            for (p, &a) in def.params.iter().zip(args) {
                if p.arity == 0 && self.level(a, scope)? & LEVEL_VARS != 0 {
                    return Ok((true, false));
                }
            }
        }
        Ok((false, false))
    }

    /// Whether every prime that `g` reaches is of the spec's variables, so that none can be of a parameter.
    fn primes_only_variables(&self, g: &Global) -> bool {
        let (mut todo, mut seen) = (vec![(g.ctx, g.tree, g.def)], HashSet::new());
        while let Some((ctx, tree, d)) = todo.pop() {
            if !seen.insert((ctx, tree, d.number().get())) {
                continue;
            }
            let t = self.tree(tree);
            let mut parts: Vec<_> = t.inside(d).collect();
            while let Some(e) = parts.pop() {
                let primed = match t[e] {
                    Expr::Prime(a) | Expr::Prefix(Tok::Unchanged, a) => Some(a),
                    Expr::BoxAction(_, v) | Expr::AngleAction(_, v) => Some(v),
                    _ => None,
                };
                if primed.is_some_and(|a| !self.all_variables(a, ctx, tree)) {
                    return false;
                }
                let name = match t[e] {
                    Expr::Name(_) => Some(t.word(e)),
                    Expr::Call(head, _) if matches!(t[head], Expr::Name(_)) => Some(t.word(head)),
                    // What it names isn't looked into.
                    Expr::Call(..) | Expr::Member(..) => return false,
                    ref e => symbol(e),
                };
                match name.and_then(|n| self.within(ctx, n)) {
                    Some(Bind::Def(g)) => todo.push((g.ctx, g.tree, g.def)),
                    Some(Bind::Var(_) | Bind::Const(_) | Bind::Builtin(_)) | None => {}
                    Some(_) => return false,
                }
                t.parts(e, &mut |p| parts.push(p));
                if let Expr::Let(defs, _) = t[e] {
                    parts.extend(t.let_defs(defs).flat_map(|d| t.inside(d)));
                }
            }
        }
        true
    }

    /// Whether `e` is a variable, or a tuple of them, perhaps by the name of a definition.
    fn all_variables(&self, e: ExprId, ctx: usize, tree: usize) -> bool {
        let t = self.tree(tree);
        let (mut todo, mut seen) = (vec![e], HashSet::new());
        while let Some(e) = todo.pop() {
            match t[e] {
                Expr::Tuple(all) => todo.extend(t.list(all)),
                Expr::Name(_) => match self.within(ctx, t.word(e)) {
                    Some(Bind::Var(_)) => {}
                    Some(Bind::Def(g)) if g.tree == tree && g.ctx == ctx && t[g.def].params.is_empty() => {
                        if seen.insert(g.def.number().get()) {
                            todo.push(t[g.def].body);
                        }
                    }
                    _ => return false,
                },
                _ => return false,
            }
        }
        true
    }

    fn builtin(&mut self, b: Builtin, args: &[ExprId], scope: &Scope<'t>) -> Out<NodeId> {
        let takes = b.takes();
        if args.len() != takes {
            return fault(format!("{} arguments for a standard operator that takes {takes}", args.len()));
        }
        let op = match b {
            Builtin::Env => {
                let env = std::env::vars_os().map(|(k, v)| [k, v].map(|s| self.p.values.str(&s.to_string_lossy())));
                let env = self.p.values.fun_of(&env.map(|[k, v]| (k, v)).collect::<Vec<_>>())?;
                return Ok(self.constant(env));
            }
            Builtin::Nat | Builtin::Int => {
                let v = self.p.values.sym(if b == Builtin::Nat { &Sym::Nat } else { &Sym::Int });
                return Ok(self.constant(v));
            }
            Builtin::SelectSeq | Builtin::SortSeq => {
                let seq = self.expr(args[0], scope)?;
                let test = self.operator(args[1], scope)?;
                let n = if b == Builtin::SelectSeq { 1 } else { 2 };
                let slot = self.slots(n);
                let vals: Vec<NodeId> = (0..n).map(|i| self.node(Op::Slot(slot + crate::lexer::small(i)), &[])).collect();
                let test = self.called(&test, &vals, scope, false)?;
                return Ok(self.node(if n == 1 { Op::SelectSeq(slot) } else { Op::SortSeq(slot) }, &[test, seq]));
            }
            Builtin::Arith(a) => Op::Arith(a),
            Builtin::Neg => Op::Neg,
            Builtin::Range => Op::Range,
            Builtin::Seqs => Op::Seqs,
            Builtin::Lib(l) => Op::Lib(l),
        };
        let args = self.exprs(args.iter().copied(), scope)?;
        Ok(self.node(op, &args))
    }

    /// Uses an operator with nodes for arguments: `held` if these are only of the present state, as in a function.
    fn called(&mut self, bind: &Bind<'t>, vals: &[NodeId], scope: &Scope<'t>, held: bool) -> Out<NodeId> {
        if let Some((body, inside)) = self.opened_with(bind, vals, scope, held)? {
            return self.body(body, &inside);
        }
        let op = match bind {
            Bind::Passed(p) => return self.use_passed(p, vals.to_vec(), scope),
            Bind::Builtin(b) if vals.len() == b.takes() => match b {
                Builtin::Arith(a) => Op::Arith(*a),
                Builtin::Neg => Op::Neg,
                Builtin::Range => Op::Range,
                Builtin::Seqs => Op::Seqs,
                Builtin::Lib(l) => Op::Lib(*l),
                _ => return fault("this operator can't be an argument here yet"),
            },
            Bind::Symbol(op) => match (op, vals) {
                (Tok::And, [_, _]) => Op::And,
                (Tok::Or, [_, _]) => Op::Or,
                (Tok::Implies, [_, _]) => Op::Implies,
                (Tok::Iff, [_, _]) => Op::Iff,
                (Tok::Eq, [_, _]) => Op::Eq,
                (Tok::In, [_, _]) => Op::In,
                (Tok::SubsetEq, [_, _]) => Op::SubsetEq,
                (Tok::Cup, [_, _]) => Op::Cup,
                (Tok::Cap, [_, _]) => Op::Cap,
                (Tok::Setminus, [_, _]) => Op::Minus,
                (Tok::Ne | Tok::NotIn, [_, _]) => {
                    let is = self.node(if *op == Tok::Ne { Op::Eq } else { Op::In }, vals);
                    return Ok(self.node(Op::Not, &[is]));
                }
                (Tok::Not, [_]) => Op::Not,
                (Tok::Subset, [_]) => Op::Subsets,
                (Tok::Union, [_]) => Op::Union,
                (Tok::Domain, [_]) => Op::Domain,
                (Tok::Minus, [_]) => Op::Neg,
                _ => return fault(format!("`{}` can't be an argument here yet", op.text())),
            },
            _ => return fault("this operator can't be an argument here yet"),
        };
        Ok(self.node(op, vals))
    }

    /// The body of an operator that is written in TLA+, and the scope in it with these nodes for its arguments.
    fn opened_with(&mut self, bind: &Bind<'t>, vals: &[NodeId], scope: &Scope<'t>, held: bool) -> Out<Option<(Body, Scope<'t>)>> {
        let frame = self.frame();
        let (params, body, mut inside) = match bind {
            Bind::Op(c) => (c.params.clone(), c.body, c.scope.primed(scope.primed || c.scope.primed)),
            Bind::Def(g) if g.otherwise.is_none() => {
                let def = &self.tree(g.tree)[g.def];
                (
                    params(self.tree(g.tree), def),
                    Body::Expr(def.body),
                    Scope { names: None, ctx: g.ctx, tree: g.tree, primed: scope.primed },
                )
            }
            _ => return Ok(None),
        };
        if params.len() != vals.len() {
            return fault(format!("an operator that takes {} where one that takes {} is needed", params.len(), vals.len()));
        }
        let held = held && !inside.primed;
        for (&(name, _), &v) in params.iter().zip(vals) {
            inside = inside.with(name, if held { Bind::Held(frame, v) } else { Bind::Node(frame, v) });
        }
        Ok(Some((body, inside)))
    }

    // Actions.

    fn add_act(&mut self, a: Act) -> ActId {
        self.p.acts.push(a);
        crate::lexer::small(self.p.acts.len() - 1)
    }

    fn start(&self, e: ExprId, tree: usize) -> Start {
        let t = self.tree(tree);
        Start { tree: crate::lexer::small(tree), from: t.start(e), at: t.at(e) }
    }

    /// `body` as an action that has the name of the definition `g`; whether TLC goes into it where it takes `Next` apart.
    fn named_act(&mut self, g: &Global, shown: Vec<(String, NodeId)>, body: ActId, is_apart: bool) -> ActId {
        let t = self.tree(g.tree);
        let def = &t[g.def];
        let places = ((crate::lexer::small(g.tree), def.at), self.start(def.body, g.tree));
        let act = self.add_act(Act::Named(t.name(def.name).to_owned(), shown, body));
        self.p.defined.insert(act, places);
        let number = self.number_of(g);
        self.p.uses.insert(act, number);
        if is_apart {
            self.p.apart.insert(act);
        }
        act
    }

    /// The number of the definition `g` in [`Program::uses`].
    fn number_of(&mut self, g: &Global) -> u32 {
        let next = crate::lexer::small(self.numbers.len());
        *self.numbers.entry(key(g)).or_insert(next)
    }

    /// What the action `e` of a fairness condition is a use of, for [`Program::fair_uses`]. Only for what was compiled already.
    fn fair_use(&mut self, e: ExprId, scope: &Scope<'t>) -> Out<Option<FairUse>> {
        let t = self.tree(scope.tree);
        let mut guards = match t[e] {
            Expr::And(_) | Expr::Infix(Tok::And, ..) => self.chain(Tok::And, e, scope.tree),
            _ => vec![e],
        };
        let Some(last) = guards.pop() else { return Ok(None) };
        let (head, args) = match t[last] {
            Expr::Name(_) | Expr::Member(..) => (last, Vec::new()),
            Expr::Call(head, args) => (head, t.list(args).collect()),
            _ => return Ok(None),
        };
        let Bind::Def(g) = self.resolve(head, scope)? else { return Ok(None) };
        let def = &self.tree(g.tree)[g.def];
        let is_plain = def.fn_bounds.is_empty() && def.params.len() == args.len() && def.params.iter().all(|p| p.arity == 0);
        // One that is read where it is used may be another there.
        if !is_plain || g.otherwise.is_some() {
            return Ok(None);
        }
        for &guard in &guards {
            if self.level(guard, scope)? & (PRIMES | TEMPORAL) != 0 {
                return Ok(None);
            }
        }
        let of = self.number_of(&g);
        let args = args.into_iter().map(|e| self.root(|c| c.expr(e, scope))).collect::<Out<_>>()?;
        let guard = if guards.is_empty() {
            None
        } else {
            Some(self.root(|c| {
                let all = c.exprs(guards.iter().copied(), scope)?;
                Ok(c.node(Op::And, &all))
            })?)
        };
        Ok(Some(FairUse { of, args, guard }))
    }

    /// `body` as one that is counted for the definition `g`, if steps are. What only tests is no action.
    fn inside(&mut self, g: &Global, body: ActId, init: bool) -> ActId {
        if init || !self.p.coverage || self.only_guards(body) {
            return body;
        }
        let def = &self.tree(g.tree)[g.def];
        let name = self.tree(g.tree).name(def.name).to_owned();
        self.add_act(Act::Inside(Some(name), (crate::lexer::small(g.tree), def.at), body))
    }

    /// The same for `e`, one of several ways to go on, unless it is a definition, which is counted already.
    fn alternative(&mut self, e: ExprId, scope: &Scope<'t>, act: ActId, init: bool) -> ActId {
        let mut of = act;
        while let Act::Let(_, a) = self.p.acts[of as usize] {
            of = a;
        }
        let is_counted = matches!(self.p.acts[of as usize], Act::Inside(..) | Act::Named(..));
        if init || !self.p.coverage || is_counted || self.only_guards(act) {
            return act;
        }
        let start = self.start(e, scope.tree);
        self.add_act(Act::Inside(None, (start.tree, start.from), act))
    }

    fn all_of(&mut self, all: Vec<ActId>) -> ActId {
        if let [one] = all[..] { one } else { self.add_act(Act::All(all)) }
    }

    fn guard(&mut self, e: ExprId, scope: &Scope<'t>) -> Out<ActId> {
        let node = self.expr(e, scope)?;
        Ok(self.add_act(Act::Guard(node)))
    }

    /// The variables that `a` gives a value whatever way it goes.
    fn gives(&self, a: ActId) -> Vars {
        let each = |all: &[ActId]| all.iter().map(|&a| self.gives(a)).reduce(|a, b| a.both(&b)).unwrap_or_default();
        match &self.p.acts[a as usize] {
            // Those of instances are only for `ENABLED`.
            Act::Set(v, _) | Act::In(v, _) | Act::Same(v) => {
                if *v < MAPPED {
                    Vars::one(*v)
                } else {
                    Vars::default()
                }
            }
            Act::All(all) => all.iter().fold(Vars::default(), |mut sum, &a| {
                sum.add_all(&self.gives(a));
                sum
            }),
            Act::Any(any) => each(any),
            Act::If(_, a, b) => self.gives(*a).both(&self.gives(*b)),
            Act::Case(arms, other) => each(&arms.iter().map(|a| a.1).chain(*other).collect::<Vec<_>>()),
            Act::Exists(_, _, a) | Act::Let(_, a) | Act::Named(_, _, a) | Act::Inside(_, _, a) | Act::Late(_, a) | Act::Compose(_, a) => {
                self.gives(*a)
            }
            // What a call gives isn't known before its body is there.
            Act::Forall(..) | Act::Guard(_) | Act::Call(..) | Act::Passed(..) => Vars::default(),
        }
    }

    /// Adds to `sum` those that it gives one in some way that it goes; nothing is all of them.
    fn may_give(&self, a: ActId, sum: Option<Vars>) -> Option<Vars> {
        let any = |all: &[ActId], sum| all.iter().fold(sum, |sum, &a| self.may_give(a, sum));
        match &self.p.acts[a as usize] {
            Act::Set(v, _) | Act::In(v, _) | Act::Same(v) => sum.map(|mut sum| {
                if *v < MAPPED {
                    sum.add(*v);
                }
                sum
            }),
            Act::All(all) | Act::Any(all) => any(all, sum),
            Act::If(_, a, b) => any(&[*a, *b], sum),
            Act::Case(arms, other) => any(&arms.iter().map(|a| a.1).chain(*other).collect::<Vec<_>>(), sum),
            Act::Exists(_, _, a)
            | Act::Forall(_, _, a)
            | Act::Let(_, a)
            | Act::Named(_, _, a)
            | Act::Inside(_, _, a)
            | Act::Late(_, a)
            | Act::Compose(_, a) => self.may_give(*a, sum),
            Act::Guard(_) => sum,
            Act::Call(..) | Act::Passed(..) => None,
        }
    }

    /// Whether `a` is done in one way at most, and the same whether or not a variable has its value.
    fn one_way(&self, a: ActId) -> bool {
        match &self.p.acts[a as usize] {
            Act::Guard(_) | Act::Set(..) | Act::In(..) | Act::Same(_) => true,
            Act::All(all) => all.iter().all(|&a| self.one_way(a)),
            Act::If(_, a, b) => self.one_way(*a) && self.one_way(*b),
            Act::Case(arms, other) => arms.iter().map(|a| a.1).chain(*other).all(|a| self.one_way(a)),
            Act::Let(_, a) | Act::Named(_, _, a) | Act::Inside(_, _, a) => self.one_way(*a),
            Act::Any(_) | Act::Exists(..) | Act::Forall(..) | Act::Late(..) | Act::Call(..) | Act::Passed(..) | Act::Compose(..) => false,
        }
    }

    /// The action of `e`, for where each variable may have its value before it: see [`Act::Late`].
    /// `again` is whether a condition would keep values that the action doesn't.
    fn late(&mut self, e: ExprId, scope: &Scope<'t>, act: ActId, again: bool) -> ActId {
        let all = Vars::first(crate::lexer::small(self.p.vars.len()));
        let few = self.may.as_ref().is_some_and(|may| may.both(&all) != all);
        if self.enabled.gives() || self.given.is_none() || few || !again && self.one_way(act) {
            return act;
        }
        let valued = self.valued.len();
        // It may never be asked for.
        let node = self.attempt(|c| c.expr(e, scope)).unwrap_or_else(|err| self.failing(err.msg));
        self.valued.truncate(valued);
        self.add_act(Act::Late(node, act))
    }

    /// Does what may fail: what was begun is forgotten then, as it is only half there.
    fn attempt<T>(&mut self, f: impl FnOnce(&mut Self) -> Out<T>) -> Out<T> {
        let (funcs, steps) = (self.p.funcs.len(), self.p.step_funcs.len());
        let (frames, making, given_in) = (self.frames.len(), self.making.len(), self.given_in.len());
        let (passed, passing) = (self.p.passed.len(), self.passing.len());
        let (at, depth, copying) = (self.at, self.depth, self.copying.clone());
        let around = (self.enabled, self.given.clone(), self.may.clone());
        let late = self.late;
        let done = f(self);
        if done.is_err() {
            self.funcs.retain(|_, f| (*f as usize) < funcs);
            self.given_funcs.retain(|_, f| (*f as usize) < funcs);
            self.step_funcs.retain(|_, f| (*f as usize) < steps);
            self.given_steps.retain(|_, f| (*f as usize) < steps);
            self.constants.retain(|_, f| (f.1 as usize) < funcs);
            self.frames.truncate(frames);
            self.making.truncate(making);
            self.given_in.truncate(given_in);
            self.passed_as.retain(|_, p| (*p as usize) < passed);
            self.passing.truncate(passing);
            (self.at, self.depth, self.copying, self.late) = (at, depth, copying, late);
            (self.enabled, self.given, self.may) = around;
        }
        done
    }

    /// All of these, one after the other.
    fn one_by_one(&mut self, all: &[(ExprId, Scope<'t>)], init: bool) -> Out<ActId> {
        let before = (self.given.clone(), self.may.clone());
        let mut acts = Vec::with_capacity(all.len());
        for (i, (e, scope)) in all.iter().enumerate() {
            let count = self.again;
            let mut act = self.act(*e, scope, init, false)?;
            if i > 0 {
                act = self.late(*e, scope, act, self.again > count);
            }
            let gives = self.gives(act);
            if let Some(given) = &mut self.given {
                given.add_all(&gives);
            }
            let may = self.may.take();
            self.may = self.may_give(act, may);
            acts.push(act);
        }
        (self.given, self.may) = before;
        Ok(self.all_of(acts))
    }

    fn only_guards(&self, a: ActId) -> bool {
        match &self.p.acts[a as usize] {
            Act::Guard(_) => true,
            Act::All(all) => all.iter().all(|&a| self.only_guards(a)),
            Act::Let(_, a) | Act::Named(_, _, a) | Act::Inside(_, _, a) => self.only_guards(*a),
            _ => false,
        }
    }

    /// What a name without parameters stands for, through as many as ten names, and where that is written.
    fn written_out(&mut self, mut e: ExprId, scope: &Scope<'t>) -> Out<(ExprId, Scope<'t>)> {
        let mut scope = scope.clone();
        for _ in 0..10 {
            let t = self.tree(scope.tree);
            if !matches!(t[e], Expr::Name(_)) {
                break;
            }
            let (body, at) = match self.find(t.word(e), &scope)? {
                Some(Bind::Lazy(_, _, c) | Bind::Op(c)) if c.params.is_empty() => match c.body {
                    Body::Expr(body) => (body, c.scope.clone()),
                    Body::Function(_) | Body::Instance(_) => break,
                },
                Some(Bind::Def(g)) => {
                    let def = &self.tree(g.tree)[g.def];
                    if !def.params.is_empty() || !def.fn_bounds.is_empty() || g.otherwise.is_some() {
                        break;
                    }
                    (def.body, Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false })
                }
                _ => break,
            };
            (e, scope) = (body, at);
        }
        Ok((e, scope))
    }

    /// The field `name` of `r`, if that is `TLCGet("config")`, itself or by a name: what TLC says there of the run. Those
    /// that say how TLC picks its hash or where its files are have no answer here.
    fn of_run(&mut self, r: ExprId, name: &str, scope: &Scope<'t>) -> Out<Option<Val>> {
        let (r, scope) = &self.written_out(r, scope)?;
        let t = self.tree(scope.tree);
        let Expr::Call(head, args) = t[*r] else { return Ok(None) };
        let config = t.list(args).next().is_some_and(|a| matches!(t[a], Expr::Str(s) if t.string(s) == "config"));
        if !config || !matches!(self.resolve(head, scope)?, Bind::Builtin(Builtin::Lib(Lib::TlcGet))) {
            return Ok(None);
        }
        Ok(match (name, self.config.run) {
            ("mode", _) => Some(self.p.values.str(if self.config.simulates { "simulate" } else { "bfs" })),
            ("deadlock", Some((_, deadlock))) => Some(Val::bool(deadlock)),
            ("worker", Some((workers, _))) => Some(self.p.values.int(i32::try_from(workers).unwrap_or(i32::MAX))),
            _ => return fault(format!("TLCGet(\"config\").{name} can't be checked: it is about TLC itself, or no field that it has")),
        })
    }

    /// Has what is compiled next be in an `ENABLED` that is written in `scope`; what it was in before.
    fn in_enabled(&mut self, scope: &Scope<'t>) -> Own {
        let own = Own { enabled: true, next: self.maps(scope), ..self.enabled };
        std::mem::replace(&mut self.enabled, own)
    }

    /// The instance that `scope` is in, if its variables need values of their own.
    fn maps(&self, scope: &Scope<'t>) -> Option<usize> {
        Some(self.instance_of(scope.ctx)).filter(|of| self.mapping.contains(of))
    }

    /// What a function of this level is made for here: without primes it is the same in each `ENABLED`.
    fn own_in(&self, primed: bool, level: u8) -> Own {
        if primed || level & PRIMES != 0 { self.enabled } else { Own { now: self.enabled.now, ..Own::default() } }
    }

    /// `A \cdot B`.
    fn composed(&mut self, a: ExprId, b: ExprId, scope: &Scope<'t>) -> Out<ActId> {
        let nothing = self.given.is_some().then(Vars::default);
        let around = (std::mem::replace(&mut self.given, nothing), self.may.replace(Vars::default()), self.enabled);
        // The state in the middle gives an instance's variables values, and not what they stand for.
        let of = self.maps(scope);
        let one = |c: &mut Self, e, second| -> Out<ActId> {
            c.enabled = if second { Own { now: of, ..around.2 } } else { Own { next: of, ..around.2 } };
            let (act, lets) = c.apart_in(second, |c| c.act(e, scope, false, false))?;
            Ok(c.let_act(&lets, act))
        };
        let both = one(self, a, false).and_then(|a| Ok((a, one(self, b, true)?)));
        (self.given, self.may, self.enabled) = around;
        let (a, b) = both?;
        Ok(self.add_act(Act::Compose(a, b)))
    }

    /// Compiles a function's body in its frame. If it `composes`, it may be called again in another state than the values
    /// from around it are of, so it takes none of those with it. The slots are for a `LET` around it.
    fn apart<T>(&mut self, composes: bool, f: impl FnOnce(&mut Self) -> Out<T>) -> Out<(T, Vec<u32>)> {
        if composes { self.apart_in(true, f) } else { Ok((f(self)?, Vec::new())) }
    }

    fn apart_in<T>(&mut self, second: bool, f: impl FnOnce(&mut Self) -> Out<T>) -> Out<(T, Vec<u32>)> {
        let (before, frame) = (self.p.nodes.len(), self.frame());
        // No frame has the same number.
        self.frame_ids += 1;
        self.composing.push(Apart { id: self.frame_ids, before, second, frame, again: HashMap::new(), lets: Vec::new() });
        let done = f(self);
        let lets = self.composing.pop().map_or_else(Vec::new, |a| a.lets);
        Ok((done?, lets))
    }

    /// The innermost part with another state, or other next values, than `node` is of.
    fn around(&self, node: NodeId) -> Option<usize> {
        self.composing.iter().rposition(|a| {
            (node as usize) < a.before && if a.second { !recall::is_constant(&self.p, node) } else { recall::is_of_step(&self.p, node) }
        })
    }

    /// The value that `node`, which is kept around the part `i`, has in it: what a name stands for is worked out where it
    /// is used.
    fn worked_out_again(&mut self, i: usize, node: NodeId, of: &Closure<'t>) -> Out<NodeId> {
        // From a function in there it is worked out at each use, as is what isn't the same each time.
        let keeps = self.composing[i].frame == self.frame() && !self.unsteady[node as usize];
        if keeps && let Some(&known) = self.composing[i].again.get(&node) {
            return Ok(known);
        }
        let mut now = self.body(of.body, &of.scope)?;
        if keeps {
            if !matches!(self.p.nodes[now as usize].op, Op::Const(_) | Op::Slot(_) | Op::Lazy(_) | Op::Var(_) | Op::Prime(_)) {
                let slot = self.slots(1);
                self.composing[i].lets.push(slot);
                now = self.node(Op::Lazy(slot), &[now]);
            }
            self.composing[i].again.insert(node, now);
        }
        Ok(now)
    }

    /// The steps `e` describes, or with `init` its states. On the `spine`, from `Next` through what it
    /// chooses between, the names of definitions are kept for counterexamples.
    fn act(&mut self, e: ExprId, scope: &Scope<'t>, init: bool, spine: bool) -> Out<ActId> {
        self.act_in(e, scope, init, spine, None)
    }

    /// The same, where TLC may take `Next` apart before the first state. If it does, `apart` has the slots of the `\E`s
    /// around. There TLC works out the sets of an `\E`, and arguments, that are constants: what is random in one is picked
    /// once for all steps.
    fn act_in(&mut self, e: ExprId, scope: &Scope<'t>, init: bool, spine: bool, apart: Option<Vec<NodeId>>) -> Out<ActId> {
        let at = (crate::lexer::small(scope.tree), self.tree(scope.tree).at(e));
        let before = std::mem::replace(&mut self.at, at);
        // As in TLC, once each variable has a value the rest is one condition: `x' = 1 /\ (A \/ B)` is one step.
        let done = !self.enabled.gives() && self.given.as_ref().is_some_and(|g| g.len() == self.p.vars.len());
        let make = |c: &mut Self| if done { c.guard(e, scope) } else { c.act_here(e, scope, init, spine, apart) };
        let act = self.deeper(make).map_err(|mut err| {
            err.at.get_or_insert(at);
            err
        })?;
        self.at = before;
        if spine {
            let start = self.start(e, scope.tree);
            // A definition's use, a `LET` or a label may be no action of its own: then the one inside it has its own start.
            self.p.starts.entry(act).or_insert(start);
        }
        Ok(act)
    }

    #[expect(clippy::too_many_lines, reason = "an arm for each kind of expression")]
    fn act_here(&mut self, e: ExprId, scope: &Scope<'t>, init: bool, spine: bool, apart: Option<Vec<NodeId>>) -> Out<ActId> {
        let t = self.tree(scope.tree);
        match t[e] {
            Expr::And(_) | Expr::Infix(Tok::And, ..) => {
                let all: Vec<_> = self.chain(Tok::And, e, scope.tree).into_iter().map(|e| (e, scope.clone())).collect();
                self.one_by_one(&all, init)
            }
            Expr::Or(_) | Expr::Infix(Tok::Or, ..) => {
                let any = self.chain(Tok::Or, e, scope.tree);
                let mut one = |e| {
                    let act = self.act_in(e, scope, init, spine, apart.clone())?;
                    // What is taken apart is counted already.
                    Ok(if apart.is_some() { act } else { self.alternative(e, scope, act, init) })
                };
                let any = any.into_iter().map(&mut one).collect::<Out<Vec<_>>>()?;
                let act = self.add_act(Act::Any(any));
                if apart.is_some() {
                    self.p.apart.insert(act);
                }
                Ok(act)
            }
            Expr::Exists(bounds, body) => {
                let bounds: Vec<Bound> = t.list(bounds).map(|b| t[b]).collect();
                let Some((first, mut sets, inside)) = self.bounds(&bounds, scope)? else { return self.guard(e, scope) };
                let of: Vec<ExprId> = bounds.iter().filter_map(|b| b.set).collect();
                let mut apart = self.constants_apart(apart, &of, scope)?;
                if let Some(around) = &mut apart {
                    // `\E x, y \in S` has the set once.
                    let mut done: Vec<(NodeId, NodeId)> = Vec::new();
                    for set in &mut sets {
                        let one = done.iter().find(|d| d.0 == *set).map(|d| d.1);
                        let one = one.unwrap_or_else(|| self.for_all_steps(*set, around));
                        done.push((*set, one));
                        *set = one;
                    }
                    for i in 0..sets.len() {
                        around.push(self.node(Op::Slot(first + crate::lexer::small(i)), &[]));
                    }
                }
                let is_apart = apart.is_some();
                let start = self.start(body, scope.tree);
                let body = self.act_in(body, &inside, init, spine, apart)?;
                let body = self.guarded(&bounds, first, scope, body);
                let act = self.add_act(Act::Exists(first, sets, body));
                if is_apart {
                    // With a tuple to take apart, the body is behind a guard.
                    self.p.starts.entry(body).or_insert(start);
                    self.p.apart.insert(act);
                }
                Ok(act)
            }
            Expr::Forall(bounds, body) => {
                let bounds: Vec<Bound> = t.list(bounds).map(|b| t[b]).collect();
                if self.level(body, scope)? & (UNSTEADY | if init { LEVEL_VARS } else { PRIMES }) == 0 {
                    return self.guard(e, scope);
                }
                let Some((first, sets, inside)) = self.bounds(&bounds, scope)? else { return self.guard(e, scope) };
                // As in TLC, it is gone through as an action where that shows: nothing that a `LET` in it defines is kept.
                // Each is done after the one before, which may give all variables their values.
                let (given, may) = (self.given.clone(), self.may.take());
                let before = self.again;
                let act = self.act(body, &inside, init, false)?;
                let again = self.again > before;
                let body = self.late(body, &inside, act, again);
                (self.given, self.may) = (given, may);
                if !again && self.only_guards(body) {
                    return self.guard(e, scope);
                }
                let body = self.guarded(&bounds, first, scope, body);
                Ok(self.add_act(Act::Forall(first, sets, body)))
            }
            Expr::If(parts) => {
                let parts: Vec<ExprId> = t.list(parts).collect();
                let c = self.expr(parts[0], scope)?;
                let (a, b) = (self.act(parts[1], scope, init, false)?, self.act(parts[2], scope, init, false)?);
                let (a, b) = (self.alternative(parts[1], scope, a, init), self.alternative(parts[2], scope, b, init));
                Ok(self.add_act(Act::If(c, a, b)))
            }
            Expr::Case(arms, other) => {
                let mut all = Vec::new();
                for (c, a) in t.pairs(arms) {
                    let (c, act) = (self.expr(c, scope)?, self.act(a, scope, init, false)?);
                    all.push((c, self.alternative(a, scope, act, init)));
                }
                let other = other.map(|o| self.act(o, scope, init, false).map(|act| self.alternative(o, scope, act, init))).transpose()?;
                Ok(self.add_act(Act::Case(all, other)))
            }
            Expr::Let(defs, body) => {
                let (inside, lets) = self.let_scope(defs, scope, true, init)?;
                let body = self.act_in(body, &inside, init, spine, apart)?;
                Ok(self.let_act(&lets, body))
            }
            Expr::Label(_, a) => self.act_in(a, scope, init, spine, apart),
            // As TLC: where `a` is false there is one way, which says nothing, and else the ways of `b`.
            Expr::Infix(Tok::Implies, a, b) => {
                let c = self.expr(a, scope)?;
                let before = self.again;
                let then = self.act(b, scope, init, false)?;
                if self.again == before && self.only_guards(then) {
                    return self.guard(e, scope);
                }
                let holds = self.all_of(Vec::new());
                Ok(self.add_act(Act::If(c, then, holds)))
            }
            Expr::Infix(op @ (Tok::Eq | Tok::In), a, b) => {
                // The variable, if this gives one its value.
                let var = if self.names_variable(a, scope, init)? {
                    let node = self.expr(a, scope)?;
                    match self.p.nodes[node as usize].op {
                        Op::Var(v) if init => Some(v),
                        Op::Prime(v) if !init => Some(v),
                        _ => None,
                    }
                } else {
                    None
                };
                let Some(var) = var else { return self.guard(e, scope) };
                let value = self.expr(b, scope)?;
                Ok(self.add_act(if op == Tok::Eq { Act::Set(var, value) } else { Act::In(var, value) }))
            }
            Expr::Prefix(Tok::Unchanged, v) if !init => {
                let mut all = Vec::new();
                self.same(v, scope, &mut all)?;
                Ok(self.all_of(all))
            }
            Expr::Infix(Tok::Cdot, a, b) if !init => self.composed(a, b, scope),
            Expr::BoxAction(a, v) => {
                let a = self.act(a, scope, init, spine)?;
                let mut all = Vec::new();
                self.same(v, scope, &mut all)?;
                let same = self.all_of(all);
                Ok(self.add_act(Act::Any(vec![a, same])))
            }
            Expr::AngleAction(a, v) => {
                let a = self.act(a, scope, init, spine)?;
                let same = self.unchanged(v, scope)?;
                let changed = self.node(Op::Not, &[same]);
                let changed = self.add_act(Act::Guard(changed));
                Ok(self.all_of(vec![a, changed]))
            }
            Expr::Name(_) | Expr::Member(..) => {
                if matches!(t[e], Expr::Name(_)) && matches!(t.word(e), "BOOLEAN" | "STRING") {
                    return self.guard(e, scope);
                }
                let of = self.resolve(e, scope)?;
                self.act_used(e, of, &[], scope, (init, spine, apart))
            }
            Expr::Call(head, args) => {
                let args: Vec<ExprId> = t.list(args).collect();
                let of = self.resolve(head, scope)?;
                self.act_used(e, of, &args, scope, (init, spine, apart))
            }
            // An operator of the spec's own, as `a ++ b`.
            Expr::Infix(op, a, b) if self.is_own(op, scope) => {
                let of = self.symbol(op, scope)?;
                self.act_used(e, of, &[a, b], scope, (init, spine, apart))
            }
            Expr::Prefix(op, a) | Expr::Postfix(op, a) if self.is_own(op, scope) => {
                let of = self.symbol(op, scope)?;
                self.act_used(e, of, &[a], scope, (init, spine, apart))
            }
            _ => self.guard(e, scope),
        }
    }

    /// Whether `e` is written as a variable that an action or an `Init` gives a value: `x'`, or a name
    /// that stands for it.
    fn names_variable(&mut self, e: ExprId, scope: &Scope<'t>, init: bool) -> Out<bool> {
        let t = self.tree(scope.tree);
        let inside = match t[e] {
            Expr::Prime(a) if !init => a,
            Expr::Name(_) => e,
            _ => return Ok(false),
        };
        if !matches!(t[inside], Expr::Name(_) | Expr::Member(..)) {
            return Ok(false);
        }
        let mut bind = self.resolve(inside, scope)?;
        while let Bind::Mapped(_, of, b) = bind {
            if self.enabled.next == Some(of) {
                return Ok(true);
            }
            bind = (*b).clone();
        }
        Ok(match bind {
            Bind::Var(_) | Bind::Lazy(..) => true,
            Bind::Op(c) => c.params.is_empty(),
            _ => false,
        })
    }

    /// `UNCHANGED v`: of each variable where `v` is a tuple of them.
    fn same(&mut self, v: ExprId, scope: &Scope<'t>, out: &mut Vec<ActId>) -> Out<()> {
        let t = self.tree(scope.tree);
        match t[v] {
            Expr::Tuple(all) => {
                for e in t.list(all) {
                    self.same(e, scope, out)?;
                }
                return Ok(());
            }
            Expr::Name(_) | Expr::Member(..) => match self.resolved(v, scope, out)? {
                None => return Ok(()),
                Some(Bind::Var(var)) => {
                    out.push(self.add_act(Act::Same(var)));
                    return Ok(());
                }
                Some(Bind::Def(g))
                    if g.otherwise.is_none()
                        && self.tree(g.tree)[g.def].params.is_empty()
                        && self.tree(g.tree)[g.def].fn_bounds.is_empty() =>
                {
                    let inside = Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false };
                    return self.same(self.tree(g.tree)[g.def].body, &inside, out);
                }
                Some(Bind::Lazy(_, _, c) | Bind::Op(c)) if c.params.is_empty() => {
                    if let Body::Expr(e) = c.body {
                        return self.same(e, &c.scope, out);
                    }
                }
                _ => {}
            },
            _ => {}
        }
        let same = self.unchanged(v, scope)?;
        out.push(self.add_act(Act::Guard(same)));
        Ok(())
    }

    /// What `v`, of an `UNCHANGED`, stands for behind an instance's variable. In an `ENABLED` such a
    /// variable has a next value of its own: nothing is left to do then.
    fn resolved(&mut self, v: ExprId, scope: &Scope<'t>, out: &mut Vec<ActId>) -> Out<Option<Bind<'t>>> {
        let mut bind = self.resolve(v, scope)?;
        while let Bind::Mapped(next, of, b) = bind {
            if self.enabled.next == Some(of) {
                let now = self.expr(v, scope)?;
                out.push(self.add_act(Act::Set(next, now)));
                return Ok(None);
            }
            // What it stands for gets the value that it has in the middle.
            if self.enabled.now == Some(of) {
                let mut to = (*b).clone();
                let to = loop {
                    match to {
                        Bind::Mapped(next, of, _) if self.enabled.next == Some(of) => break Some(next),
                        Bind::Mapped(_, _, b) => to = (*b).clone(),
                        Bind::Var(v) => break Some(v),
                        _ => break None,
                    }
                };
                let act = if let Some(to) = to { Act::Set(to, self.expr(v, scope)?) } else { Act::Guard(self.unchanged(v, scope)?) };
                out.push(self.add_act(act));
                return Ok(None);
            }
            bind = (*b).clone();
        }
        Ok(Some(bind))
    }

    fn let_act(&mut self, lets: &[u32], body: ActId) -> ActId {
        lets.iter().rev().fold(body, |body, &slot| self.add_act(Act::Let(slot, body)))
    }

    /// Whether the symbol `op` stands for an operator that the spec defines.
    fn is_own(&self, op: Tok, scope: &Scope<'t>) -> bool {
        matches!(self.named(op.text(), scope), Some(Bind::Def(_) | Bind::Op(_) | Bind::Recursive(_) | Bind::Again(_)))
    }

    /// The use `e` of what `of` is, with these arguments.
    #[expect(clippy::too_many_lines, reason = "an arm for each kind of name")]
    fn act_used(
        &mut self,
        e: ExprId,
        of: Bind<'t>,
        args: &[ExprId],
        scope: &Scope<'t>,
        (init, spine, apart): (bool, bool, Option<Vec<NodeId>>),
    ) -> Out<ActId> {
        match of {
            Bind::Def(g) => {
                let of = self.tree(g.tree);
                let def = &of[g.def];
                let name = of.name(def.name);
                if !def.fn_bounds.is_empty() || g.otherwise.is_some() {
                    return self.guard(e, scope);
                }
                // TLC works out a definition that is a constant before the first state, so what is random in one is the same in
                // all steps.
                if def.params.is_empty() && self.global_level(&g)? & !ASKS == UNSTEADY {
                    return self.guard(e, scope);
                }
                if self.copying.contains(&key(&g)) {
                    return self.act_again(e, &g, args, scope, init);
                }
                let own_frame = def.params.iter().any(|p| p.arity > 0) || self.inner.contains(&g.ctx);
                if own_frame && mentions(of, def.body, name) && self.is_step(e, scope, init)? {
                    let around = Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false };
                    let r = Rc::new(self.recursive(g.def, &around, self.is_its_name(&g))?);
                    let body = self.act_recursive(&r, args, scope, init)?;
                    return Ok(if spine { self.named_act(&g, Vec::new(), body, false) } else { self.inside(&g, body, init) });
                }
                let c = Closure {
                    params: params(of, def),
                    body: Body::Expr(def.body),
                    scope: Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false },
                };
                let mut apart = self.constants_apart(apart, args, scope)?;
                let (inside, lets) = self.arguments(&c, args, scope, init, apart.as_deref())?;
                let is_apart = apart.is_some();
                // TLC takes nothing apart in an instance that puts something in place of its module's names.
                if g.ctx != scope.ctx && self.in_instance.contains(&g.ctx) {
                    apart = None;
                }
                self.copying.push(key(&g));
                let body = self.act_in(def.body, &inside, init, spine, apart);
                let mut shown = Vec::new();
                if spine {
                    for &(p, arity) in &c.params {
                        if arity == 0
                            && let Some(Bind::Lazy(_, node, _) | Bind::Node(_, node)) = self.named(p, &inside)
                        {
                            shown.push((p.to_owned(), node));
                        }
                    }
                }
                self.copying.pop();
                let mut body = body?;
                if spine {
                    body = self.named_act(&g, shown, body, is_apart);
                    let start = self.start(e, scope.tree);
                    self.p.starts.insert(body, start);
                } else {
                    body = self.inside(&g, body, init);
                }
                Ok(self.let_act(&lets, body))
            }
            Bind::Op(c) => {
                let Body::Expr(inner) = c.body else { return self.guard(e, scope) };
                let apart = self.constants_apart(apart, args, scope)?;
                let (inside, lets) = self.arguments(&c, args, scope, init, apart.as_deref())?;
                let body = self.act_in(inner, &inside, init, spine, apart)?;
                Ok(self.let_act(&lets, body))
            }
            Bind::Passed(p) if self.is_step(e, scope, init)? => {
                let args = self.passed_args(&p, args, scope)?;
                if args.len() != p.arity as usize {
                    return fault(format!("{} arguments for an operator that takes {}", args.len(), p.arity));
                }
                self.fits(&p, scope)?;
                let of = self.reach(p.frame, p.node)?;
                Ok(self.add_act(Act::Passed(of, args)))
            }
            Bind::Again(a) if self.is_step(e, scope, init)? => {
                if a.levels.is_some() || !self.passes_on(&a.operators, args, scope) || self.any_late(a.level, args, scope, init)? {
                    return self.act_given(&a.of, a.levels.is_some().then_some(&a), args, scope, init);
                }
                if a.frame != self.frame() || a.enabled != self.enabled {
                    return fault("a recursive definition is used inside another one in its LET: that can't be checked yet");
                }
                let f = &self.p.step_funcs[a.func as usize];
                let (name, count) = (f.name.clone(), f.params as usize);
                let values = values(&a.operators, args);
                if values.len() != count {
                    return fault(format!("{} arguments for `{name}`, which takes {count}", values.len()));
                }
                let values = self.exprs(values, scope)?;
                Ok(self.add_act(Act::Call(a.func, values, true)))
            }
            Bind::Recursive(r) if self.tree(r.scope.tree)[r.def].fn_bounds.is_empty() && self.is_step(e, scope, init)? => {
                self.act_recursive(&r, args, scope, init)
            }
            // In a `\cdot` in a function that is made of it: there it is a step after all.
            Bind::Itself(m) if !self.composing.is_empty() && self.is_step(e, scope, init)? => match &m.of {
                Some(r) => self.act_itself(r, args, scope, init),
                None => self.guard(e, scope),
            },
            // An argument of an `Init` that may give a variable its value.
            Bind::Lazy(_, node, c) if init && self.reads_variables(node) => {
                let Body::Expr(inner) = c.body else { return self.guard(e, scope) };
                self.act(inner, &c.scope, init, false)
            }
            // TLC goes through an argument as a part of the action, and keeps no value of it, unless it has one already.
            Bind::Lazy(_, node, c) if self.unsteady[node as usize] && !self.valued.contains(&node) => {
                let Body::Expr(inner) = c.body else { return self.guard(e, scope) };
                self.again += 1;
                self.act(inner, &c.scope, init, false)
            }
            _ => self.guard(e, scope),
        }
    }

    /// A step of what uses itself, in a function that is made of it.
    fn act_itself(&mut self, r: &Rc<Recursive<'t>>, args: &[ExprId], scope: &Scope<'t>, init: bool) -> Out<ActId> {
        if self.making.iter().filter(|&&k| k == r.key()).count() > WITHIN_ITSELF {
            return fault("a recursive definition of a LET is both a step and a condition in itself: that can't be checked yet");
        }
        self.act_recursive(r, args, scope, init)
    }

    /// Whether `e`, an argument, is an operator that takes arguments.
    fn is_operator(&self, e: ExprId, scope: &Scope<'t>) -> bool {
        let t = self.tree(scope.tree);
        match t[e] {
            Expr::Lambda(..) | Expr::Op(_) => true,
            Expr::Name(_) => match self.named(t.word(e), scope) {
                Some(Bind::Op(c)) => !c.params.is_empty(),
                Some(Bind::Def(g)) => !self.tree(g.tree)[g.def].params.is_empty(),
                Some(Bind::Recursive(r)) => !self.tree(r.scope.tree)[r.def].params.is_empty(),
                Some(Bind::Passed(p)) => p.arity > 0,
                Some(Bind::Builtin(b)) => b.takes() > 0,
                Some(Bind::Itself(_) | Bind::Again(_) | Bind::Symbol(_)) => true,
                _ => false,
            },
            _ => false,
        }
    }

    /// Whether `e` may give a variable a value.
    fn is_step(&mut self, e: ExprId, scope: &Scope<'t>, init: bool) -> Out<bool> {
        Ok(self.level(e, scope)? & if init { LEVEL_VARS } else { PRIMES } != 0)
    }

    /// The use `e` of the operator `g` inside itself. Its body is done in a frame of its own.
    fn act_again(&mut self, e: ExprId, g: &Global, args: &[ExprId], scope: &Scope<'t>, init: bool) -> Out<ActId> {
        let t = self.tree(g.tree);
        let def = &t[g.def];
        let (name, params) = (t.name(def.name), params(t, def));
        if !self.is_step(e, scope, init)? {
            return self.guard(e, scope);
        }
        if self.inner.contains(&g.ctx) {
            return fault(format!(
                "the recursive `{name}` is of an instance in a LET or with arguments: it can't be checked as a step or an initial state yet"
            ));
        }
        if args.len() != params.len() {
            return fault(format!("{} arguments for `{name}`, which takes {}", args.len(), params.len()));
        }
        let level = self.global_level(g)?;
        if params.iter().any(|p| p.1 > 0) || self.any_late(level, args, scope, init)? {
            return self.given_step(g, args, scope, init);
        }
        let key = (key(g), init, self.enabled);
        let is_held = level & COMPOSED == 0;
        let func = if let Some(&f) = self.step_funcs.get(&key) {
            f
        } else {
            let count = crate::lexer::small(params.len());
            self.p.step_funcs.push(StepFunc { name: name.to_owned(), params: count, captured: 0, frame: count, body: 0 });
            let func = crate::lexer::small(self.p.step_funcs.len() - 1);
            self.step_funcs.insert(key, func);
            self.enter(count, 0);
            let mut inside = Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false };
            for (i, &(p, _)) in params.iter().enumerate() {
                let slot = self.node(Op::Slot(crate::lexer::small(i)), &[]);
                inside = inside.with(p, held(self.frame(), slot, is_held));
            }
            let copying = std::mem::replace(&mut self.copying, vec![crate::compile::key(g)]);
            // It is used with other variables given each time.
            let nothing = self.given.is_some().then(Vars::default);
            let (given, may) = (std::mem::replace(&mut self.given, nothing), self.may.take());
            let body = self.act(def.body, &inside, init, false);
            (self.copying, self.given, self.may) = (copying, given, may);
            let frame = self.frames.pop().map_or(0, |f| f.slots);
            let f = &mut self.p.step_funcs[func as usize];
            (f.body, f.frame) = (body?, frame);
            func
        };
        let args = self.exprs(args.iter().copied(), scope)?;
        Ok(self.add_act(Act::Call(func, args, false)))
    }

    /// The use of what uses itself in a `LET`, takes operators or is of an instance with arguments: its body is
    /// done in a frame of its own, for the operators it is given here.
    fn act_recursive(&mut self, r: &Rc<Recursive<'t>>, args: &[ExprId], scope: &Scope<'t>, init: bool) -> Out<ActId> {
        let t = self.tree(r.scope.tree);
        let def = &t[r.def];
        let name = t.name(def.name);
        if self.goes_on(r) || self.any_late(r.level, args, scope, init)? {
            return self.act_given(r, None, args, scope, init);
        }
        let (given, values) = self.given_operators(r, args, scope)?;
        let count = crate::lexer::small(values.len());
        self.p.step_funcs.push(StepFunc { name: name.to_owned(), params: count, captured: 0, frame: count, body: 0 });
        let func = crate::lexer::small(self.p.step_funcs.len() - 1);
        let around = self.frame();
        self.enter(count, CAPTURED);
        let operators = given.operators.iter().map(|&(i, p)| (i, p.to_owned())).collect();
        let (frame, enabled, level) = (self.frame(), self.enabled, given.level);
        let again = Again { func, frame, enabled, level, operators, levels: None, of: r.clone() };
        let mut inside = if r.own { given.scope.with(name, Bind::Again(Rc::new(again))) } else { given.scope };
        let composes = level & COMPOSED != 0;
        let nothing = self.given.is_some().then(Vars::default);
        let (before, may) = (std::mem::replace(&mut self.given, nothing), self.may.take());
        self.making.push((r.scope.ctx, r.scope.tree, r.def.number().get()));
        let body = self.apart(composes, |c| {
            for (i, &(p, _)) in params(t, def).iter().filter(|p| p.1 == 0).enumerate() {
                let slot = c.node(Op::Slot(crate::lexer::small(i)), &[]);
                inside = inside.with(p, held(c.frame(), slot, !composes));
            }
            c.act(def.body, &inside, init, false)
        });
        let body = body.map(|(body, lets)| self.let_act(&lets, body));
        self.making.pop();
        (self.given, self.may) = (before, may);
        let frame = self.frames.pop();
        let body = body?;
        let Some(frame) = frame else { return fault("no frame") };
        let f = &mut self.p.step_funcs[func as usize];
        (f.body, f.frame, f.captured) = (body, frame.slots, crate::lexer::small(frame.captured.len()));
        let mut args = self.exprs(values, scope)?;
        for node in frame.captured {
            args.push(self.reach(around, node)?);
        }
        Ok(self.add_act(Act::Call(func, args, false)))
    }

    /// The same, with its operators and the arguments that are steps given at run time; `itself` if that is in its body.
    fn act_given(
        &mut self,
        r: &Rc<Recursive<'t>>,
        itself: Option<&Again<'t>>,
        args: &[ExprId],
        scope: &Scope<'t>,
        init: bool,
    ) -> Out<ActId> {
        if let Some(g) = self.as_global(r) {
            return self.given_step(&g, args, scope, init);
        }
        let t = self.tree(r.scope.tree);
        let def = &t[r.def];
        let (mut nodes, mut levels) =
            self.given_args((def, r.scope.tree, r.level), args, scope, Some(init), itself.and_then(|a| a.levels.as_ref()))?;
        if let Some(a) = itself {
            if a.frame != self.frame() || a.enabled != self.enabled {
                return fault("a recursive definition is used inside another one in its LET: that can't be checked yet");
            }
            if join(&mut levels, a.levels.as_ref()) {
                return Ok(self.add_act(Act::Call(a.func, nodes, true)));
            }
        }
        let name = t.name(def.name);
        let count = crate::lexer::small(nodes.len());
        self.p.step_funcs.push(StepFunc { name: name.to_owned(), params: count, captured: 0, frame: count, body: 0 });
        let func = crate::lexer::small(self.p.step_funcs.len() - 1);
        let around = self.frame();
        self.enter(count, CAPTURED);
        let level = levels.iter().flatten().fold(r.level, |all, l| all | l);
        let (frame, enabled, of) = (self.frame(), self.enabled, r.clone());
        let again = Again { func, frame, enabled, level, operators: Vec::new(), levels: Some(levels.clone()), of };
        let inside = if r.own { r.scope.with(name, Bind::Again(Rc::new(again))) } else { r.scope.clone() };
        let nothing = self.given.is_some().then(Vars::default);
        let (given, may) = (std::mem::replace(&mut self.given, nothing), self.may.take());
        let body = self.apart(level & COMPOSED != 0, |c| {
            let inside = c.given_params(def, inside, &levels, level);
            c.act(def.body, &inside, init, false)
        });
        let body = body.map(|(body, lets)| self.let_act(&lets, body));
        (self.given, self.may) = (given, may);
        let frame = self.frames.pop();
        let body = body?;
        let Some(frame) = frame else { return fault("no frame") };
        let f = &mut self.p.step_funcs[func as usize];
        (f.body, f.frame, f.captured) = (body, frame.slots, crate::lexer::small(frame.captured.len()));
        for node in frame.captured {
            nodes.push(self.reach(around, node)?);
        }
        Ok(self.add_act(Act::Call(func, nodes, false)))
    }

    // Temporal formulas.

    /// Goes through the names and the `/\` of a formula, to each part that is neither.
    fn conjuncts(&mut self, e: ExprId, scope: &Scope<'t>, each: &mut impl FnMut(&mut Self, ExprId, &Scope<'t>) -> Out<()>) -> Out<()> {
        let t = self.tree(scope.tree);
        if self.level(e, scope)? & TEMPORAL == 0 {
            return each(self, e, scope);
        }
        match t[e] {
            Expr::And(_) | Expr::Infix(Tok::And, ..) => {
                for part in self.chain(Tok::And, e, scope.tree) {
                    self.conjuncts(part, scope, each)?;
                }
                Ok(())
            }
            Expr::Name(_) | Expr::Member(..) | Expr::Call(..) => {
                let (head, args) = match t[e] {
                    Expr::Call(h, args) => (h, t.list(args).collect()),
                    _ => (e, Vec::new()),
                };
                match self.opened(head, &args, scope)? {
                    Some((body, inside)) => self.conjuncts(body, &inside, each),
                    None => each(self, e, scope),
                }
            }
            _ => each(self, e, scope),
        }
    }

    /// The body of the definition that `head` names, with these arguments.
    fn opened(&mut self, head: ExprId, args: &[ExprId], scope: &Scope<'t>) -> Out<Option<(ExprId, Scope<'t>)>> {
        let c = match self.resolve(head, scope)? {
            Bind::Def(g) => {
                let t = self.tree(g.tree);
                let scope = Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false };
                Rc::new(Closure { params: params(t, &t[g.def]), body: Body::Expr(t[g.def].body), scope })
            }
            Bind::Op(c) => c,
            _ => return Ok(None),
        };
        let Body::Expr(body) = c.body else { return Ok(None) };
        if args.len() != c.params.len() {
            return fault(format!("{} arguments for an operator that takes {}", args.len(), c.params.len()));
        }
        let mut inside = c.scope.clone();
        for (&(name, arity), &e) in c.params.iter().zip(args) {
            let bind = if arity > 0 { self.operator(e, scope)? } else { self.argument(e, scope)? };
            inside = inside.with(name, bind);
        }
        Ok(Some((body, inside)))
    }

    fn split_spec(
        &mut self,
        e: ExprId,
        scope: &Scope<'t>,
        under_exists: bool,
        init: &mut Vec<(ExprId, Scope<'t>)>,
        next: &mut Vec<(ExprId, Scope<'t>)>,
    ) -> Out<()> {
        self.conjuncts(e, scope, &mut |c, e, s| {
            let t = c.tree(s.tree);
            if c.level(e, s)? & TEMPORAL == 0 {
                init.push((e, s.clone()));
                return Ok(());
            }
            if let Expr::Prefix(Tok::Always, inside) = t[e]
                && let Expr::BoxAction(a, v) = t[inside]
            {
                next.push((a, s.clone()));
                c.subscripts.push((v, s.clone()));
                return Ok(());
            }
            // To have each behavior of the body, with its hidden variables not looked at, is to have each of `\EE h : body`.
            if let Expr::Temporal(op, bounds, body) = t[e] {
                c.at = (crate::lexer::small(s.tree), t.at(e));
                if op != Tok::ExistsTemporal {
                    return fault(if under_exists { ALTERNATES } else { "`\\AA` in a specification can't be checked" });
                }
                if c.config.simulates {
                    return fault("`\\EE` can't be checked in a simulation yet");
                }
                let inside = c.hide(bounds, s);
                return c.split_spec(body, &inside, true, init, next);
            }
            let f = c.temporal(e, s)?;
            c.p.fairness.push(f);
            Ok(())
        })
    }

    /// A `VIEW` can't name a hidden variable, so it leaves each one out.
    fn view_shows_all(&self, name: &str) -> Out<()> {
        let Some(&hidden) = self.p.hidden.first() else { return Ok(()) };
        let hidden = &self.p.vars[hidden as usize];
        fault(format!(
            "the `VIEW` `{name}` can't be checked with `\\EE {hidden}`: it could make one state of two that differ in `{hidden}`, and miss what follows from one of them"
        ))
    }

    /// A variable for each name of `\EE` or `\AA`, and the scope where they are.
    fn hide(&mut self, bounds: List<crate::ast::BoundId>, scope: &Scope<'t>) -> Scope<'t> {
        let t = self.tree(scope.tree);
        let mut inside = scope.clone();
        for b in t.list(bounds) {
            for v in t.list(t[b].vars) {
                let var = crate::lexer::small(self.p.vars.len());
                // A counterexample shows the variables by name: two must not have one.
                let (written, mut name, mut n) = (t.word(v), t.word(v).to_owned(), 1);
                while self.p.vars.contains(&name) {
                    n += 1;
                    name = format!("{written}_{n}");
                }
                self.p.vars.push(name);
                self.p.hidden.push(var);
                inside = inside.with(t.word(v), Bind::Var(var));
            }
        }
        inside
    }

    /// With `\\EE`, fails if a step of the specification may leave its `w` as it is and change a variable: the search
    /// would have only the values that `Next` gives, and miss what follows from the others. Without `\\EE`, TLC passes
    /// such a spec, and so does tlala.
    fn all_in_subscript(&mut self) -> Out<()> {
        if self.p.hidden.is_empty() {
            return Ok(());
        }
        for var in 0..crate::lexer::small(self.p.vars.len()) {
            let mut shown = false;
            for (w, scope) in self.subscripts.clone() {
                shown |= self.shows(w, &scope, var)?;
            }
            if !shown {
                let name = &self.p.vars[var as usize];
                return fault(format!(
                    "nothing says what `{name}` is after a step: the `_w` of `[][Next]_w` doesn't have it, so a step that leaves `w` as it is can give `{name}` any value, and with `\\EE` `w` must have each variable"
                ));
            }
        }
        Ok(())
    }

    /// Whether `e` is the variable `var`, or a tuple that has it: it changes whenever the variable does.
    fn shows(&mut self, e: ExprId, scope: &Scope<'t>, var: u32) -> Out<bool> {
        self.deeper(|c| {
            let t = c.tree(scope.tree);
            Ok(match t[e] {
                Expr::Tuple(all) => {
                    let mut shown = false;
                    for part in t.list(all) {
                        shown |= c.shows(part, scope, var)?;
                    }
                    shown
                }
                Expr::Name(_) | Expr::Member(..) => {
                    let bind = c.resolve(e, scope)?;
                    c.bind_shows(&bind, var)?
                }
                Expr::Call(head, args) => {
                    let args: Vec<ExprId> = t.list(args).collect();
                    match c.opened(head, &args, scope)? {
                        Some((body, inside)) => c.shows(body, &inside, var)?,
                        None => false,
                    }
                }
                _ => false,
            })
        })
    }

    fn bind_shows(&mut self, bind: &Bind<'t>, var: u32) -> Out<bool> {
        Ok(match bind {
            Bind::Var(v) => *v == var,
            Bind::Mapped(_, _, of) => self.bind_shows(of, var)?,
            Bind::Op(c) if c.params.is_empty() => match c.body {
                Body::Expr(e) => self.shows(e, &c.scope, var)?,
                _ => false,
            },
            Bind::Def(g) => {
                let def = &self.tree(g.tree)[g.def];
                let scope = Scope { names: None, ctx: g.ctx, tree: g.tree, primed: false };
                def.params.is_empty() && def.fn_bounds.is_empty() && self.shows(def.body, &scope, var)?
            }
            _ => false,
        })
    }

    /// Why a quantifier of temporal logic that isn't a conjunct of the specification isn't checked.
    fn quantified(&mut self, op: Tok, bounds: List<crate::ast::BoundId>, body: ExprId, scope: &Scope<'t>) -> Out<Temporal> {
        let t = self.tree(scope.tree);
        let names: Vec<&str> = t.list(bounds).flat_map(|b| t.list(t[b].vars)).map(|v| t.word(v)).collect();
        let names = names.join(", ");
        let q = format!("`{} {names}`", op.text());
        let exists = op == Tok::ExistsTemporal;
        match self.place {
            Place::Under(under) => return fault(format!("{q} under `{under}` can't be checked")),
            Place::Negated => return fault(format!("`~` of {q} can't be checked")),
            Place::Among(choice) => return fault(format!("{q} in a `{choice}` with other formulas can't be checked")),
            Place::Before if !exists => return fault(format!("{q} to the left of `=>` can't be checked: it is a `~` of a `\\EE`")),
            _ if self.in_specification => {
                return fault(format!("{q} in a specification can only be checked as a conjunct of it"));
            }
            _ => {}
        }
        let mut inside = self.hide(bounds, scope);
        if exists {
            return fault(match self.shape(body, &inside, op)? {
                Shape::Alternates => ALTERNATES.to_owned(),
                Shape::Other => format!(
                    "what is under {q} isn't shaped like a specification (a first state, `[][N]_w`, `[]P`, `WF` and `SF`), which is what says what {q} can be: it can't be checked"
                ),
                Shape::Specification if self.place == Place::Before => {
                    format!("`(\\EE {names} : A) => C` can't be checked yet: `\\EE` only in the `SPECIFICATION`")
                }
                Shape::Specification => format!(
                    "{q} in a property, which is refinement with hidden state, can't be checked yet: `\\EE` only in the `SPECIFICATION`"
                ),
            });
        }
        let mut body = body;
        loop {
            let t = self.tree(inside.tree);
            let (head, args) = match t[body] {
                Expr::Temporal(other, more, under) => {
                    if other != op {
                        return fault(ALTERNATES);
                    }
                    (inside, body) = (self.hide(more, &inside), under);
                    continue;
                }
                Expr::Infix(Tok::Implies, a, _) => {
                    return fault(match self.shape(a, &inside, Tok::ExistsTemporal)? {
                        Shape::Alternates => ALTERNATES.to_owned(),
                        Shape::Specification => format!("`\\AA {names} : A => C` can't be checked yet"),
                        Shape::Other => not_implication(&q),
                    });
                }
                Expr::Name(_) | Expr::Member(..) => (body, Vec::new()),
                Expr::Call(head, args) => (head, t.list(args).collect()),
                _ => return fault(not_implication(&q)),
            };
            match self.opened(head, &args, &inside)? {
                Some((under, names)) => (body, inside) = (under, names),
                None => return fault(not_implication(&q)),
            }
        }
    }

    /// What `e`, which a `quantifier` is over, is like.
    fn shape(&mut self, e: ExprId, scope: &Scope<'t>, quantifier: Tok) -> Out<Shape> {
        let mut shape = Shape::Specification;
        self.conjuncts(e, scope, &mut |c, e, s| {
            let t = c.tree(s.tree);
            let level = c.level(e, s)?;
            let part = match t[e] {
                _ if level & TEMPORAL == 0 => {
                    if level & PRIMES == 0 {
                        Shape::Specification
                    } else {
                        Shape::Other
                    }
                }
                Expr::Prefix(Tok::Always, inside) => {
                    if matches!(t[inside], Expr::BoxAction(..)) || c.level(inside, s)? & (TEMPORAL | PRIMES) == 0 {
                        Shape::Specification
                    } else {
                        Shape::Other
                    }
                }
                Expr::Fair(..) => Shape::Specification,
                Expr::Forall(_, body) => {
                    let mut inside = s.clone();
                    t.binds(e, &mut |name| inside = inside.with(name, Bind::Const(FALSE)));
                    c.shape(body, &inside, quantifier)?
                }
                Expr::Temporal(other, bounds, body) if other == quantifier => {
                    let inside = c.hide(bounds, s);
                    c.shape(body, &inside, quantifier)?
                }
                Expr::Temporal(..) => Shape::Alternates,
                _ => Shape::Other,
            };
            if part != Shape::Specification && shape != Shape::Alternates {
                shape = part;
            }
            Ok(())
        })?;
        Ok(shape)
    }

    fn split_property(&mut self, name: &str, e: ExprId, scope: &Scope<'t>) -> Out<()> {
        self.conjuncts(e, scope, &mut |c, e, s| {
            c.holds_or_varies(&format!("a part of the property `{name}`"), e, s)?;
            // To TLC a LET, or a prime that isn't used, makes a `[]` a temporal property whatever is in it.
            let in_let = matches!(c.tree(s.tree)[e], Expr::Let(..));
            let of = match c.temporal(e, s)? {
                Temporal::Holds(root, false) => {
                    c.p.first.push((name.to_owned(), root));
                    return Ok(());
                }
                Temporal::Always(inside) => match *inside {
                    Temporal::Holds(_, false) if in_let || c.level(e, s)? & PRIMES != 0 => Temporal::Always(inside),
                    Temporal::Holds(root, step) => {
                        let list = if step { &mut c.p.steps } else { &mut c.p.invariants };
                        list.push((name.to_owned(), root));
                        return Ok(());
                    }
                    other => Temporal::Always(Box::new(other)),
                },
                other => other,
            };
            c.p.temporal.push((name.to_owned(), of));
            Ok(())
        })
    }

    /// [`Compiler::temporal`] of a part that is in `place` of the formula around it. A `=>` says the least: what else
    /// is said of where a formula is stays in what is in it.
    fn temporal_in(&mut self, place: Place, e: ExprId, scope: &Scope<'t>) -> Out<Temporal> {
        let around = self.place;
        if matches!(around, Place::Whole | Place::Before) && place != Place::Whole {
            self.place = place;
        }
        let out = self.temporal(e, scope);
        self.place = around;
        out
    }

    fn temporal(&mut self, e: ExprId, scope: &Scope<'t>) -> Out<Temporal> {
        self.at = (crate::lexer::small(scope.tree), self.tree(scope.tree).at(e));
        self.deeper(|c| c.temporal_here(e, scope))
    }

    #[expect(clippy::too_many_lines, reason = "an arm for each kind of expression")]
    fn temporal_here(&mut self, e: ExprId, scope: &Scope<'t>) -> Out<Temporal> {
        let t = self.tree(scope.tree);
        let level = self.level(e, scope)?;
        if level & TEMPORAL == 0 {
            let root = self.root(|c| c.expr(e, scope))?;
            // An argument that isn't used, or a definition of a LET, may have a prime and this still be about one state.
            return Ok(Temporal::Holds(root, level & PRIMES != 0 && self.reads_next(root.id)));
        }
        let not = |f: Temporal| Temporal::Not(Box::new(f));
        let always = |f: Temporal| Temporal::Always(Box::new(f));
        let eventually = |f: Temporal| Temporal::Eventually(Box::new(f));
        Ok(match t[e] {
            Expr::And(_) | Expr::Infix(Tok::And, ..) => {
                Temporal::And(self.chain(Tok::And, e, scope.tree).into_iter().map(|e| self.temporal(e, scope)).collect::<Out<_>>()?)
            }
            Expr::Or(_) | Expr::Infix(Tok::Or, ..) => Temporal::Or(
                self.chain(Tok::Or, e, scope.tree)
                    .into_iter()
                    .map(|e| self.temporal_in(Place::Among("\\/"), e, scope))
                    .collect::<Out<_>>()?,
            ),
            Expr::Prefix(Tok::Not, a) => not(self.temporal_in(Place::Negated, a, scope)?),
            Expr::Prefix(Tok::Always, a) => always(self.temporal_in(Place::Under("[]"), a, scope)?),
            Expr::Prefix(Tok::Eventually, a) => eventually(self.temporal_in(Place::Under("<>"), a, scope)?),
            Expr::Infix(Tok::Implies, a, b) => {
                Temporal::Or(vec![not(self.temporal_in(Place::Before, a, scope)?), self.temporal(b, scope)?])
            }
            Expr::Infix(Tok::Iff, a, b) => {
                let place = Place::Among("<=>");
                let (a, b) = (self.temporal_in(place, a, scope)?, self.temporal_in(place, b, scope)?);
                Temporal::Or(vec![Temporal::And(vec![a.clone(), b.clone()]), Temporal::And(vec![not(a), not(b)])])
            }
            Expr::Infix(Tok::LeadsTo, a, b) => {
                let place = Place::Under("~>");
                let (a, b) = (self.temporal_in(place, a, scope)?, self.temporal_in(place, b, scope)?);
                always(Temporal::Or(vec![not(a), eventually(b)]))
            }
            Expr::If(parts) => {
                let parts: Vec<ExprId> = t.list(parts).collect();
                let place = Place::Among("IF");
                let c = self.temporal_in(place, parts[0], scope)?;
                let (a, b) = (self.temporal_in(place, parts[1], scope)?, self.temporal_in(place, parts[2], scope)?);
                Temporal::Or(vec![Temporal::And(vec![c.clone(), a]), Temporal::And(vec![not(c), b])])
            }
            Expr::Let(defs, body) => {
                let mut inside = self.declared(defs, scope);
                for d in t.let_defs(defs) {
                    let (_, bind) = self.let_def(d, &inside)?;
                    inside = inside.with(t.name(t[d].name), bind);
                }
                self.temporal(body, &inside)?
            }
            Expr::Fair(strong, v, a) => {
                let behind = self.behind(a, scope)?;
                let whole = self.next == Some(behind);
                let before = self.in_enabled(scope);
                let enabled = self.root(|c| {
                    let a = c.act(a, scope, false, false)?;
                    let same = c.unchanged(v, scope)?;
                    let changed = c.node(Op::Not, &[same]);
                    let changed = c.add_act(Act::Guard(changed));
                    let act = c.all_of(vec![a, changed]);
                    Ok(c.node(Op::Enabled(act), &[]))
                });
                self.enabled = before;
                let enabled = enabled?;
                let taken = self.root(|c| {
                    let same = c.unchanged(v, scope)?;
                    let changed = c.node(Op::Not, &[same]);
                    if whole {
                        // Every step is one of `Next` or changes nothing.
                        return Ok(changed);
                    }
                    let a = c.expr(a, scope)?;
                    Ok(c.node(Op::And, &[changed, a]))
                })?;
                self.p.fair.insert(taken.id, enabled.id);
                // An argument that can't be worked out, and isn't used, is no error.
                if let Ok(Some(used)) = self.fair_use(a, scope) {
                    self.p.fair_uses.insert(taken.id, used);
                }
                let off = not(Temporal::Holds(enabled, false));
                let off = if strong { eventually(always(off)) } else { always(eventually(off)) };
                Temporal::Or(vec![always(eventually(Temporal::Holds(taken, true))), off])
            }
            Expr::Forall(bounds, body) | Expr::Exists(bounds, body) => {
                let mut scopes = vec![scope.clone()];
                for b in t.list(bounds) {
                    let Some(set) = t[b].set else { return fault("a bound without a set can't be checked") };
                    let root = self.root(|c| c.expr(set, scope))?;
                    let mut w = self.worker();
                    let vals = self.p.elements(&mut w, root)?;
                    for v in t.list(t[b].vars) {
                        if matches!(t[v], Expr::Tuple(_)) {
                            return fault("a tuple bound in a temporal formula can't be checked yet");
                        }
                        let with = |s: &Scope<'t>| vals.iter().map(|&x| s.with(t.word(v), Bind::Const(x))).collect::<Vec<_>>();
                        scopes = scopes.iter().flat_map(with).collect();
                    }
                }
                let place = if matches!(t[e], Expr::Forall(..)) { Place::Whole } else { Place::Among("\\E") };
                let all = scopes.iter().map(|s| self.temporal_in(place, body, s)).collect::<Out<_>>()?;
                if matches!(t[e], Expr::Forall(..)) { Temporal::And(all) } else { Temporal::Or(all) }
            }
            Expr::Name(_) | Expr::Member(..) | Expr::Call(..) => {
                let (head, args) = match t[e] {
                    Expr::Call(h, args) => (h, t.list(args).collect()),
                    _ => (e, Vec::new()),
                };
                match self.opened(head, &args, scope)? {
                    Some((body, inside)) => self.temporal(body, &inside)?,
                    None => return fault("this temporal formula can't be checked yet"),
                }
            }
            Expr::Label(_, a) => self.temporal(a, scope)?,
            Expr::Temporal(op, bounds, body) => return self.quantified(op, bounds, body, scope),
            _ => return fault("this temporal formula can't be checked yet"),
        })
    }
}

/// Adds to the levels of what is passed those that a function was made for; whether that is all it was made for.
fn join(levels: &mut Levels, made: Option<&Levels>) -> bool {
    let Some(made) = made else { return false };
    for (level, had) in levels.iter_mut().zip(made) {
        *level = match (*level, *had) {
            (Some(a), Some(b)) => Some(a | b),
            (a, _) => a,
        };
    }
    levels == made
}

/// What a function's parameter stands for: with `is_held`, what may be another value in the next state.
fn held<'t>(frame: u32, slot: NodeId, is_held: bool) -> Bind<'t> {
    if is_held { Bind::Held(frame, slot) } else { Bind::Node(frame, slot) }
}

/// The arguments that aren't at the places of `operators`.
fn values(operators: &[(usize, String)], args: &[ExprId]) -> Vec<ExprId> {
    args.iter().enumerate().filter(|(i, _)| operators.iter().all(|o| o.0 != *i)).map(|(_, &e)| e).collect()
}

/// How often an operator that takes operators may be copied, or a function made of it, inside itself.
const WITHIN_ITSELF: usize = 5;

/// Lines of a config's `CONSTANTS`, each with its name.
type Lines<'t> = Vec<(&'t str, &'t Constant)>;

struct Instanced<'t> {
    with: Vec<(&'t str, ExprId)>,
    /// For a context that is made again ([`Compiler::under`]): there is no `INSTANCE`, and a constant or a variable is
    /// this, by where it is declared, or else what the context had at `scope`.
    instead: Option<Rc<HashMap<(usize, u32), Bind<'t>>>>,
    /// Whether a constant or a variable is what the places around the instance have, and what the `WITH` says only where
    /// none has one.
    bare: bool,
    /// Where such a one ends, by tree and number: at this nested module. What is after it the module can't use, and an
    /// `INSTANCE` of it there would make the same again.
    until: Option<(usize, u32)>,
    scope: Scope<'t>,
    /// The contexts of the modules that the instanced one extends.
    made: RefCell<HashMap<(usize, u32), usize>>,
    /// The variables that its variables stand for.
    taken: RefCell<Vec<(&'t str, u32)>>,
    /// The spec's own constants and variables that it puts something else in place of.
    moved: RefCell<HashSet<&'t str>>,
}

/// A context that is made again, and what it has instead.
struct Overridden<'t> {
    binds: Rc<HashMap<(usize, u32), Bind<'t>>>,
    ctx: usize,
}

/// What a module has under a name.
#[derive(Clone)]
struct Entry<'t> {
    bind: Bind<'t>,
    /// What `I!Op` is: not what a line of the config that names no module has in place of it.
    plain: Bind<'t>,
    /// What it is without the config.
    own: Bind<'t>,
    of: Of,
    /// Whether it is of a standard module, or a line of the config that names a module is about it.
    odd: bool,
    /// Whether a line that names no module is about it, or could be, as it is a constant.
    over: bool,
    /// Whether it is one of [`Compiler::undone`].
    undone: bool,
    /// Where a constant or a variable is declared: the tree and the place.
    site: Option<(usize, u32)>,
    /// What unnamed instances have under this name, where it is another definition's here. If that is `LOCAL`, others
    /// have these.
    under: Option<Rc<[Part<'t>]>>,
}

impl<'t> Entry<'t> {
    fn new(bind: Bind<'t>, of: Of) -> Self {
        Entry { plain: bind.clone(), own: bind.clone(), bind, of, odd: false, over: false, undone: false, site: None, under: None }
    }

    fn instances(parts: Rc<[Part<'t>]>) -> Self {
        let of = if parts.iter().all(|p| p.local) { Of::Local } else { Of::Defined };
        Entry::new(Bind::Instance(parts), of)
    }

    /// What those that use the module have of it.
    fn given(&self) -> Option<Self> {
        let parts = match (&self.own, self.of) {
            (Bind::Instance(parts), _) => parts,
            (_, Of::Defined | Of::Declared) => return Some(Entry { under: None, ..self.clone() }),
            _ => self.under.as_ref()?,
        };
        let parts: Rc<[_]> = parts.iter().filter(|p| !p.local).cloned().collect();
        (!parts.is_empty()).then(|| Entry::instances(parts))
    }

    /// What a nested module sees of it.
    fn around(&self) -> Self {
        let mut all = Entry { of: Of::Around, under: None, ..self.clone() };
        if let Bind::Instance(parts) = &self.own {
            let parts = Bind::Instance(parts.iter().map(|p| Part { local: true, around: true, ..p.clone() }).collect());
            (all.bind, all.plain, all.own) = (parts.clone(), parts.clone(), parts);
        }
        all
    }

    fn declared(bind: Bind<'t>, tree: usize, at: u32) -> Self {
        Entry { over: true, site: Some((tree, at)), ..Entry::new(bind, Of::Declared) }
    }
}

/// Who else has a name of a module.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Of {
    /// Those that extend or instance it.
    Defined,
    /// Those that extend it: a constant or a variable.
    Declared,
    /// None: `LOCAL`.
    Local,
    /// It is of the module around this one.
    Around,
    /// The same, and that module had it where this one starts: an unnamed instance here doesn't take its place.
    Kept,
}

/// What is said of a line `name <- other` where the spec has no `other`.
pub(crate) fn undefined_in_place(other: &str, name: &str) -> String {
    format!("this has `{other}`, which the spec doesn't define, in place of `{name}`")
}

impl Of {
    fn is_around(self) -> bool {
        matches!(self, Of::Around | Of::Kept)
    }
}

/// Which definition it is, whatever the module that uses it. TLC tells them apart so, not by their names.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Which<'t> {
    /// By its tree and number.
    Def(usize, u32),
    Standard(&'t str),
    /// One that an unnamed instance makes, in the module of that tree and number.
    Copy(usize, u32, &'t str),
}

#[derive(Clone)]
struct Known<'t> {
    id: Which<'t>,
    /// What it says is said by this one, and by each that it is a copy of.
    says: Vec<Which<'t>>,
    local: bool,
    /// Whether the module that defines it has no constant or variable.
    free: bool,
}

/// Whether two instances have the same for a constant or a variable: a variable of one only has values of its own
/// besides.
fn stand_for_same<'t>(a: &Bind<'t>, b: &Bind<'t>) -> bool {
    match (a, b) {
        (Bind::Mapped(.., a), b) => stand_for_same(a, b),
        (a, Bind::Mapped(.., b)) => stand_for_same(a, b),
        (Bind::Var(a), Bind::Var(b)) => a == b,
        (Bind::Const(a), Bind::Const(b)) => a == b,
        (Bind::Node(f, a), Bind::Node(g, b)) | (Bind::Held(f, a), Bind::Held(g, b)) | (Bind::Lazy(f, a, _), Bind::Lazy(g, b, _)) => {
            (f, a) == (g, b)
        }
        (Bind::Def(a), Bind::Def(b)) => (key(a), a.otherwise) == (key(b), b.otherwise),
        (Bind::Builtin(a), Bind::Builtin(b)) => a == b,
        // Whatever a context has must stand for the same as itself: or `under` makes contexts without end.
        (Bind::Other(a), Bind::Other(b)) => a == b,
        (Bind::Later(a, c, _), Bind::Later(b, d, _)) => (a, c) == (b, d),
        (Bind::Symbol(a), Bind::Symbol(b)) => a == b,
        (Bind::Passed(a), Bind::Passed(b)) => Rc::ptr_eq(a, b),
        (Bind::Recursive(a), Bind::Recursive(b)) => Rc::ptr_eq(a, b),
        (Bind::Itself(a), Bind::Itself(b)) => Rc::ptr_eq(a, b),
        (Bind::Again(a), Bind::Again(b)) => Rc::ptr_eq(a, b),
        (Bind::Instance(a), Bind::Instance(b)) => Rc::ptr_eq(a, b),
        (Bind::Unread, Bind::Unread) => true,
        (Bind::Op(a), Bind::Op(b)) => {
            let names = |c: &Closure| c.scope.names.as_ref().map(Rc::as_ptr).map(<*const _>::cast::<u8>);
            (a.body == b.body && a.scope.ctx == b.scope.ctx && a.scope.tree == b.scope.tree) && names(a) == names(b)
        }
        _ => false,
    }
}

/// Whether an instance on the way of `head`, as in `head!Op`, is given arguments.
fn with_arguments(t: &Tree, head: ExprId) -> bool {
    match t[head] {
        Expr::Call(..) => true,
        Expr::Member(head, _) => with_arguments(t, head),
        _ => false,
    }
}

fn place_of(d: &Decl) -> u32 {
    if let Name::Word(span) = d.name { span.from } else { 0 }
}

fn params<'t>(t: &'t Tree, def: &Def) -> Vec<(&'t str, u32)> {
    def.params.iter().map(|p| (t.name(p.name), p.arity)).collect()
}

/// The name of the operator that `e` uses by its symbol: a spec may define it. The `-` of `-a` is `-.`.
pub(crate) fn symbol(e: &Expr) -> Option<&'static str> {
    match e {
        Expr::Prefix(Tok::Minus, _) => Some(Tok::NegDot.text()),
        Expr::Infix(op, ..) | Expr::Prefix(op, _) | Expr::Postfix(op, _) | Expr::Op(op) => Some(op.text()),
        _ => None,
    }
}

/// Whether `name` is anywhere in `e`.
fn mentions(t: &Tree, e: ExprId, name: &str) -> bool {
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        if matches!(t[e], Expr::Name(_)) && t.word(e) == name || symbol(&t[e]) == Some(name) {
            return true;
        }
        if let Expr::Call(head, _) = t[e]
            && matches!(t[head], Expr::Name(_))
            && t.word(head) == name
        {
            return true;
        }
        t.parts(e, &mut |p| todo.push(p));
        if let Expr::Let(defs, _) = t[e] {
            todo.extend(t.let_defs(defs).flat_map(|d| t.inside(d)));
        }
    }
    false
}

fn is_language(e: Expr) -> bool {
    let Expr::Op(op) = e else { return false };
    matches!(
        op,
        Tok::And
            | Tok::Or
            | Tok::Implies
            | Tok::Iff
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
            | Tok::Domain
    )
}

/// Fails for a name of [`Compiler::undone`].
fn undone<T>(name: &str) -> Out<T> {
    fault(format!(
        "`{name}`, which a line of the config for one module replaces, is what another line has in place of a name: TLC takes it as it is written in some places and replaced in others, so it can't be checked"
    ))
}

/// Which module to extend for a name that isn't defined.
fn hint(name: &str) -> String {
    let has = |m: &&str| standard(m).is_some_and(|lists| lists.iter().copied().flatten().any(|(n, _)| *n == name));
    ["Naturals", "Integers", "Sequences", "FiniteSets", "TLC"]
        .iter()
        .find(|m| has(m))
        .map_or_else(String::new, |m| format!(": it is in the module {m}"))
}

/// A number as written: decimal, `\b101`, `\o17` or `\hFF`.
fn number(text: &str) -> Option<i32> {
    let (digits, radix) = match text.get(..2).map(str::to_ascii_lowercase).as_deref() {
        Some("\\b") => (&text[2..], 2),
        Some("\\o") => (&text[2..], 8),
        Some("\\h") => (&text[2..], 16),
        _ => (text, 10),
    };
    i32::from_str_radix(digits, radix).ok()
}

/// Which of the config's lines for a name counts, as in TLC: one for every module over one for a module,
/// `<-` over `=`, and of two alike the later.
fn precedence(c: &Constant) -> (bool, bool) {
    match c {
        Constant::Value { module, .. } => (module.is_none(), false),
        Constant::Is { module, .. } => (module.is_none(), true),
    }
}

fn given_value(values: &Values, g: &Given) -> Result<Val, Box<Fault>> {
    Ok(match g {
        Given::Int(n) => values.int(*n),
        Given::Str(s) => values.str(s),
        Given::Bool(b) => Val::bool(*b),
        Given::Model(s) => values.model(s),
        Given::Set(all) => {
            let mut all = all.iter().map(|g| given_value(values, g)).collect::<Out<Vec<_>>>()?;
            values.set(&mut all)?
        }
    })
}
