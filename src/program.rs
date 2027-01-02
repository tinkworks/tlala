//! What a spec is compiled to (`src/compile.rs`) and evaluated from (`src/eval.rs`): expressions and actions
//! as flat tables of nodes that name their parts by number, with every name resolved.

use crate::value::{Val, Values};
use std::collections::{HashMap, HashSet};
use std::sync::{Mutex, OnceLock};

/// The number of a node in [`Program::nodes`].
pub(crate) type NodeId = u32;
/// The number of an action in [`Program::acts`].
pub(crate) type ActId = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Arith {
    Add,
    Sub,
    Mul,
    Pow,
    Div,
    Mod,
    Lt,
    Gt,
    Le,
    Ge,
}

impl Arith {
    pub(crate) fn sign(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Pow => "^",
            Self::Div => "\\div",
            Self::Mod => "%",
            Self::Lt => "<",
            Self::Gt => ">",
            Self::Le => "<=",
            Self::Ge => ">=",
        }
    }
}

/// An operator of a standard module that isn't arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Lib {
    Len,
    Head,
    Tail,
    Append,
    Concat,
    SubSeq,
    Cardinality,
    IsFiniteSet,
    ToString,
    Print,
    PrintT,
    Assert,
    /// `a :> b`.
    Pair,
    /// `f @@ g`.
    Merge,
    Permutations,
    TlcEval,
    TlcGet,
    TlcSet,
    RandomElement,
    /// `RandomPick(k, S)` of tlala's Randomization.
    RandomPick,
    JavaTime,
    /// `atoi(str)` of the community's `IOUtils`.
    Atoi,
    /// What the community's modules work out in Java.
    Java(Java),
    /// What they read of a file. It is taken to stay as it is, or with `true`, in a spec that writes files or runs programs, read
    /// each time.
    Read(Read, bool),
    Write(Write),
    Run(Run),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Java {
    /// `ToJson(value)`, `ToJsonArray(value)` and `ToJsonObject(value)`.
    ToJson(crate::json::As),
    ToCbor,
    FromCbor,
    /// `SVGElemToString(elem)`.
    Svg,
    /// `NodeOfRingNetwork(cx, cy, r, n, m)`.
    Ring,
    /// `ChiSquare(expected, actual, alpha)`.
    ChiSquare,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Read {
    /// `JsonDeserialize(path)`.
    Json,
    /// `ndJsonDeserialize(path)`.
    JsonLines,
    /// `CBORDeserialize(path)`.
    Cbor,
    /// `CSVRead(columns, delimiter, path)`.
    Csv,
    /// `CSVRecords(path)`.
    CsvRecords,
    /// `Deserialize(path, options)`.
    Text,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Write {
    /// `JsonSerialize(path, value)`.
    Json,
    /// `ndJsonSerialize(path, values)`.
    JsonLines,
    /// `CBORSerialize(path, value)`.
    Cbor,
    /// `CSVWrite(template, values, path)`.
    Csv,
    /// `CSVWriteRecord(record, delimiter, headers, path)`.
    CsvRecord,
    /// `Serialize(text, path, options)`.
    Text,
}

/// Those that run a program.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Run {
    /// `IOExec(command)`.
    Plain,
    /// `IOEnvExec(env, command)`.
    Env,
    /// `IOExecTemplate(template, parameters)`.
    Template,
    /// `IOEnvExecTemplate(env, template, parameters)`.
    EnvTemplate,
}

impl Lib {
    /// Whether it says the same each time for the same arguments, and does nothing else.
    pub(crate) fn is_steady(self) -> bool {
        !matches!(self, Self::Print | Self::PrintT | Self::RandomElement | Self::RandomPick | Self::JavaTime)
            && !self.is_register()
            && !self.is_outside()
    }

    /// Whether it reads or sets a register.
    pub(crate) fn is_register(self) -> bool {
        matches!(self, Self::TlcGet | Self::TlcSet)
    }

    /// Whether it changes files or runs a program, or reads what that may change.
    pub(crate) fn is_outside(self) -> bool {
        matches!(self, Self::Read(_, true) | Self::Write(_) | Self::Run(_))
    }

    /// How many arguments it takes.
    #[expect(clippy::match_same_arms, reason = "a line for the usual ones and one for the community's")]
    pub(crate) fn takes(self) -> usize {
        match self {
            Self::JavaTime => 0,
            Self::Append | Self::Concat | Self::Print | Self::Assert | Self::Pair | Self::Merge | Self::TlcSet | Self::RandomPick => 2,
            Self::Read(Read::Text, _) | Self::Write(Write::Json | Write::JsonLines | Write::Cbor) | Self::Run(Run::Env | Run::Template) => {
                2
            }
            Self::SubSeq | Self::Java(Java::ChiSquare) | Self::Read(Read::Csv, _) => 3,
            Self::Write(Write::Csv | Write::Text) | Self::Run(Run::EnvTemplate) => 3,
            Self::Write(Write::CsvRecord) => 4,
            Self::Java(Java::Ring) => 5,
            _ => 1,
        }
    }
}

/// What a node does with its parts. A slot is a place for a value in the frame of the function being
/// evaluated; `u32` in the loops is the first of a slot for each set.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Op {
    Const(Val),
    Slot(u32),
    /// The value of its part, kept in a slot from the first time it is asked for.
    Lazy(u32),
    Var(u32),
    Prime(u32),
    /// Its part has the same value everywhere: worked out once, for all threads.
    Once(u32),
    /// A definition that TLC works out before the first state, and if it can't, where it is used: its value as it is then, and
    /// as it is read here. Which of the two it is, is known once it was asked for ([`Program::early_fails`]).
    Early(u32),
    /// Its first part, which is random or prints, worked out once for each value of the others, for all threads. Nothing
    /// looks through it at how that part is made, as at an [`Op::Once`]: that would be another draw.
    OnceEach(u32),
    /// Its part's value follows from a few inputs ([`Program::memos`]): remembered by them.
    Memo(u32),
    /// Empties a slot, then its part.
    Let(u32),
    /// A function by number, with its arguments.
    Call(u32),
    /// The same from inside that function, whose captured values go along.
    CallSelf(u32),
    /// An operator to pass to a function at run time ([`Program::passed`]), with the values that it captures.
    Pass(u32),
    /// Uses the operator that its first part is, with the others for arguments.
    Passed,
    /// Its first part if the second, an argument, is in the third, a recursive function's domain.
    InDomain,
    And,
    Or,
    Not,
    Implies,
    Iff,
    Eq,
    /// Whether both are one value, without a failure if they can't be compared.
    Same,
    If,
    /// Pairs of a condition and a value; with `true`, a last part for `OTHER`.
    Case(bool),
    // Loops: the body, then the sets.
    Forall(u32),
    Exists(u32),
    Choose(u32),
    Filter(u32),
    Map(u32),
    Function(u32),
    SelectSeq(u32),
    SortSeq(u32),
    Apply,
    Field(Val),
    /// `[f EXCEPT ![a][b] = e]`: `f`, `e`, `a`, `b`; `@` is in the slot.
    Except(u32),
    Domain,
    SetOf,
    SeqOf,
    /// A record with these fields, a sorted set of names.
    RecordOf(Val),
    In,
    SubsetEq,
    Cup,
    Cap,
    Minus,
    Union,
    Range,
    Subsets,
    /// A `SUBSET S` that a loop goes through: its first part. The loop leaves out what isn't in each of the next parts,
    /// so many of them, or doesn't have each of the others in it, before it does anything else.
    Between(u32),
    Functions,
    Records(Val),
    Product,
    Seqs,
    Arith(Arith),
    Neg,
    Lib(Lib),
    /// Its second part, if the first is a sequence of so many elements, or with `true` of at least so many: what
    /// `<<x, y>> \in S` binds.
    Parts(u32, bool),
    /// Whether an action has a step from the state.
    Enabled(ActId),
    /// Whether the step is one of an action, an [`Act::Compose`].
    Composed(ActId),
    /// An error to report if this is ever evaluated ([`Program::texts`]).
    Fail(u32),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Node {
    pub(crate) op: Op,
    pub(crate) first: u32,
    pub(crate) len: u32,
}

/// An operator that is evaluated in a frame of its own.
pub(crate) struct Func {
    pub(crate) name: String,
    pub(crate) params: u32,
    pub(crate) captured: u32,
    pub(crate) frame: u32,
    pub(crate) body: NodeId,
}

/// What the answers of an [`Op::Memo`] are remembered by.
pub(crate) struct Memo {
    /// The first memo whose part is the same but for the numbers of its slots: they share their answers.
    pub(crate) like: u32,
    /// In the same order for each that shares its answers.
    pub(crate) inputs: Vec<Input>,
}

/// Where to look for an input of an [`Op::Memo`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Input {
    Slot(u32),
    Var(u32),
    Prime(u32),
}

/// The most inputs that are remembered.
pub(crate) const INPUTS: usize = 7;

/// A step of an action, or a state of an `Init`. Each way to do it is tried in turn.
#[derive(Clone, Debug)]
pub(crate) enum Act {
    /// All of them, in order: what one gives a variable, the next can read.
    All(Vec<ActId>),
    Any(Vec<ActId>),
    If(NodeId, ActId, ActId),
    Case(Vec<(NodeId, ActId)>, Option<ActId>),
    /// The first slot, the sets and the body.
    Exists(u32, Vec<NodeId>, ActId),
    Forall(u32, Vec<NodeId>, ActId),
    Let(u32, ActId),
    Guard(NodeId),
    /// The same part as a condition and as an action: the condition if each variable has its value already, as in TLC,
    /// where the spec doesn't say whether it has.
    Late(NodeId, ActId),
    /// `x' = e`: gives the variable the value, or compares if it has one.
    Set(u32, NodeId),
    /// `x' \in S`.
    In(u32, NodeId),
    /// `UNCHANGED x`.
    Same(u32),
    /// A named part of `Next`, for the steps of a counterexample; its arguments with their names.
    Named(String, Vec<(String, NodeId)>, ActId),
    /// A definition inside an action that is counted on its own, or without a name an alternative there, with the place where it
    /// starts. Only for `--coverage`: it does what its part does.
    Inside(Option<String>, (u32, u32), ActId),
    /// The body of an operator that uses itself, in a frame of its own: which of [`Program::step_funcs`], and its
    /// arguments. `true` in that body itself: what it captured is passed on.
    Call(u32, Vec<NodeId>, bool),
    /// A use of the operator that the node is, as a step: see [`Op::Passed`].
    Passed(NodeId, Vec<NodeId>),
    /// `A \cdot B`: a step of `A`, then one of `B` from the state that it leads to, as one step.
    Compose(ActId, ActId),
}

/// An operator, or an argument that is a step, that a function is given at run time.
#[derive(Clone, Copy)]
pub(crate) struct PassedOp {
    /// Its value, by the number of a function.
    pub(crate) func: u32,
    /// What it does as a step, or in an `Init`: one of [`Program::step_funcs`]. Without one it only tests.
    pub(crate) step: Option<u32>,
}

/// An operator that uses itself and is a step, or a state of an `Init`.
pub(crate) struct StepFunc {
    pub(crate) name: String,
    pub(crate) params: u32,
    pub(crate) captured: u32,
    pub(crate) frame: u32,
    pub(crate) body: ActId,
}

/// Where an expression is in the text.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Start {
    /// The number of its module.
    pub(crate) tree: u32,
    /// The byte it starts at.
    pub(crate) from: u32,
    /// The byte it is at ([`crate::ast::Tree::at`]), which tells `A \/ B` from its `A`.
    pub(crate) at: u32,
}

/// An expression or an action to evaluate, and how many slots its frame has.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Root {
    pub(crate) id: u32,
    pub(crate) frame: u32,
}

/// What the `A` of a fairness condition is: a definition, by its number in [`Program::uses`], with its arguments. With a guard it
/// is `guard /\ A`, where the guard reads no next value.
pub(crate) struct FairUse {
    pub(crate) of: u32,
    pub(crate) args: Vec<Root>,
    pub(crate) guard: Option<Root>,
}

/// A definition the config asks to check, with its name.
pub(crate) type Named = (String, Root);

/// A formula of temporal logic, over states and steps.
#[derive(Clone, Debug)]
pub(crate) enum Temporal {
    /// Holds in the first state, or of the first step if it has primes.
    Holds(Root, bool),
    Not(Box<Temporal>),
    And(Vec<Temporal>),
    Or(Vec<Temporal>),
    Always(Box<Temporal>),
    Eventually(Box<Temporal>),
}

/// The numbers of variables of instances while a spec is compiled: how many it has itself is known only at the end, and
/// they come after those.
pub(crate) const MAPPED: u32 = 1 << 31;

pub(crate) struct Program {
    pub(crate) values: Values,
    pub(crate) nodes: Vec<Node>,
    /// Where each node is in the text: its module's number and the byte.
    pub(crate) places: Vec<(u32, u32)>,
    pub(crate) kids: Vec<NodeId>,
    pub(crate) funcs: Vec<Func>,
    pub(crate) step_funcs: Vec<StepFunc>,
    pub(crate) passed: Vec<PassedOp>,
    pub(crate) acts: Vec<Act>,
    /// For [`crate::recall`], which takes actions apart. Of an [`Act::If`]: what says that its condition holds, and what
    /// says that it doesn't. Of an [`Act::Exists`] over a filter of a variable: the filter's test, twice.
    pub(crate) tests: HashMap<ActId, [ActId; 2]>,
    /// The [`Act::Any`]s, [`Act::Exists`]s and [`Act::Named`]s of `Next` that TLC takes apart before the first state, each way
    /// an action of its own.
    pub(crate) apart: HashSet<ActId>,
    /// Where the parts of `Next` are that are between it and its steps.
    pub(crate) starts: HashMap<ActId, Start>,
    /// Whether each [`Act::Named`] and [`Act::Inside`] that a step goes through is noted.
    pub(crate) coverage: bool,
    /// For each [`Act::Named`], where its definition starts, by the module's number and the byte, and where what that says is.
    pub(crate) defined: HashMap<ActId, ((u32, u32), Start)>,
    pub(crate) memos: Vec<Memo>,
    /// How TLC keeps the set that each node gives ([`Program::note_kept`]). Empty until all nodes are there.
    pub(crate) kept_as: Vec<u8>,
    pub(crate) once: Vec<OnceLock<Val>>,
    /// Whether the first part of each [`Op::Early`] fails.
    pub(crate) early_fails: Vec<OnceLock<bool>>,
    /// The functions, written out, of definitions that use themselves.
    pub(crate) by_itself: HashSet<NodeId>,
    pub(crate) once_each: Vec<Mutex<HashMap<Box<[Val]>, Val>>>,
    /// What each program said the last time that it was run, by what it was given: a step that is worked out once more, to say
    /// more of it, has that and runs nothing.
    pub(crate) ran: Mutex<HashMap<(Run, Vec<Val>), Val>>,
    pub(crate) texts: Vec<String>,
    pub(crate) vars: Vec<String>,
    /// Those of them that the specification's `\EE` hides. To the search they are variables like the others.
    pub(crate) hidden: Vec<u32>,
    /// How many variables of instances stand for something else than a variable. In an `ENABLED` their
    /// next values are on their own, numbered after the spec's variables, and so are those that they have in the state
    /// between the actions of a `\cdot`.
    pub(crate) mapped: u32,
    /// The names that the config gives a value and the spec doesn't have, each with its line.
    pub(crate) unused: Vec<(String, usize)>,
    /// The config names no behavior: only the assumptions are checked.
    pub(crate) no_behavior: bool,
    /// What the config has in place of constants: it must have a value before there is a state.
    pub(crate) constants: Vec<Root>,
    /// The definitions that are constants and have to do with files: TLC works those out before the first state.
    pub(crate) early: Vec<Root>,
    /// Whether the spec may run programs, which the command line says.
    pub(crate) may_run: bool,
    pub(crate) assumes: Vec<Root>,
    pub(crate) init: Root,
    pub(crate) next: Option<Root>,
    /// What an error calls `Init`, and a step that is of no [`Act::Named`], each with its place.
    pub(crate) init_is: (String, (u32, u32)),
    pub(crate) next_is: (String, (u32, u32)),
    pub(crate) invariants: Vec<Named>,
    /// Properties of the first state.
    pub(crate) first: Vec<Named>,
    /// Properties of each step: `[][A]_v`.
    pub(crate) steps: Vec<Named>,
    pub(crate) constraints: Vec<Named>,
    pub(crate) action_constraints: Vec<Named>,
    /// What must hold once every state is found and nothing is wrong: it reads what `TLCGet` says of the whole check.
    pub(crate) postconditions: Vec<Named>,
    /// Each model value and what it becomes, for each way to rename them that keeps the spec the same.
    pub(crate) symmetry: Vec<Vec<(Val, Val)>>,
    /// The variables in TLC's order, where it matters which state stands for the others: with a symmetry and a `VIEW`.
    pub(crate) order: Vec<u32>,
    pub(crate) view: Option<Named>,
    pub(crate) alias: Option<Named>,
    /// What the spec assumes of its infinite runs (`WF_v(A)`), and the properties of those.
    pub(crate) fairness: Vec<Temporal>,
    /// For the node that asks `<<A>>_v` of a step in each fairness condition, the one that asks `ENABLED <<A>>_v`.
    pub(crate) fair: HashMap<NodeId, NodeId>,
    /// For those of the same nodes whose `A` is a use of a definition, perhaps after a condition on the state: that use.
    pub(crate) fair_uses: HashMap<NodeId, FairUse>,
    /// For each [`Act::Named`] the number of its definition, which is another one in another instance: two uses of one number with the
    /// same arguments are the same action.
    pub(crate) uses: HashMap<ActId, u32>,
    pub(crate) temporal: Vec<(String, Temporal)>,
}

impl Program {
    /// Whether anything in it sets a register.
    pub(crate) fn sets_registers(&self) -> bool {
        self.nodes.iter().any(|n| n.op == Op::Lib(Lib::TlcSet))
    }

    /// Whether anything in it changes files, or may do so as a program does.
    pub(crate) fn changes_files(&self) -> bool {
        self.nodes.iter().any(|n| matches!(n.op, Op::Lib(Lib::Write(_) | Lib::Run(_))))
    }

    /// Whether anything in it changes a file or runs a program, or reads what that may change.
    pub(crate) fn goes_outside(&self) -> bool {
        self.nodes.iter().any(|n| matches!(n.op, Op::Lib(l) if l.is_outside()))
    }

    /// Numbers the variables of instances after the spec's own, whose number is now known.
    pub(crate) fn number_mapped(&mut self) {
        let own = crate::lexer::small(self.vars.len());
        let number = |v: &mut u32| {
            if *v >= MAPPED {
                *v = *v - MAPPED + own;
            }
        };
        for n in &mut self.nodes {
            if let Op::Prime(v) | Op::Var(v) = &mut n.op {
                number(v);
            }
        }
        for a in &mut self.acts {
            if let Act::Set(v, _) | Act::In(v, _) | Act::Same(v) = a {
                number(v);
            }
        }
    }

    /// The filter that the set `n` is, if it is one of a variable: the variable, the slot and the test.
    pub(crate) fn picked(&self, mut n: NodeId) -> Option<(u32, u32, NodeId)> {
        while let Op::Memo(_) | Op::Let(_) = self.nodes[n as usize].op {
            n = self.kids(n)[0];
        }
        match (self.nodes[n as usize].op, self.kids(n)) {
            (Op::Filter(slot), &[test, of]) => match self.nodes[of as usize].op {
                Op::Var(v) => Some((v, slot, test)),
                _ => None,
            },
            _ => None,
        }
    }

    pub(crate) fn kids(&self, n: NodeId) -> &[NodeId] {
        let n = &self.nodes[n as usize];
        &self.kids[n.first as usize..(n.first + n.len) as usize]
    }
}
