# tlala

Checks TLA+ specifications, and checks that a Rust program's runs keep to them.

**Status: it parses, checks, and checks runs.** `tlala check <spec.tla>` checks a spec as its TLC config says.
`tlala trace <spec.tla> <run.ndjson>...` checks that runs of a program, written down state by state, keep to a spec.
`tlala check-all <list>` checks every config of a list, those that must fail too.
`tlala parse <spec.tla>...` reads each module and says what it holds, or prints the first error as
`file:line:col: message`. `tlala prove <file.lean>...` has Lean check proofs, and checks what they rest on.

## Install

Download the [newest release](https://github.com/tinkworks/tlala/releases/latest), for macOS on Apple silicon
(`aarch64-apple-darwin`) or Linux (`x86_64-unknown-linux-musl`, `aarch64-unknown-linux-musl`). It is one file, and needs no Java:

```bash
target=aarch64-apple-darwin
tag=$(curl -fsSLo /dev/null -w '%{url_effective}' https://github.com/tinkworks/tlala/releases/latest | sed 's|.*/||')
curl -fsSLO "https://github.com/tinkworks/tlala/releases/download/$tag/tlala-$target-$tag.tar.gz"
tar xzf "tlala-$target-$tag.tar.gz"
./tlala --version                        # then move it to a folder on your PATH
```

Or build what this page describes, which can be newer than the release: `cargo install --locked --git https://github.com/tinkworks/tlala tlala`.

## A first check

A crossing has a light for cars and one for walkers, and they must never both be green. `Light.tla`:

```tla
---- MODULE Light ----
VARIABLES cars, walkers
Init == cars = "green" /\ walkers = "red"
CarsStop == cars = "green" /\ cars' = "red" /\ UNCHANGED walkers
CarsGo == cars = "red" /\ walkers = "red" /\ cars' = "green" /\ UNCHANGED walkers
WalkersGo == walkers = "red" /\ walkers' = "green" /\ UNCHANGED cars
WalkersStop == walkers = "green" /\ walkers' = "red" /\ UNCHANGED cars
Next == CarsStop \/ CarsGo \/ WalkersGo \/ WalkersStop
Safe == ~(cars = "green" /\ walkers = "green")
====
```

`Light.cfg`, beside it, says what to check:

```
INIT Init
NEXT Next
INVARIANT Safe
```

`tlala check Light.tla` finds the mistake and shows how to get there, with exit code 12:

```
Error: Invariant Safe is violated.
State 1: <Initial predicate>
/\ cars = "green"
/\ walkers = "red"

State 2: <WalkersGo>
/\ cars = "green"
/\ walkers = "green"
```

`WalkersGo` never looks at the cars. Begin it with `cars = "red" /\ walkers = "red"`, and the check passes, with exit code 0:

```
Model checking completed. No error has been found.
Checked 1 invariant.
5 states generated, 3 distinct states found.
```

## PlusCal

```bash
tlala translate Spec.tla     # then: tlala check Spec.tla
```

It writes the TLA+ of the module's algorithm into the file, between `\* BEGIN TRANSLATION` and `\* END TRANSLATION`,
where `pcal.trans` puts it. It reads all of PlusCal, in both the P and the C syntax: processes and sets of them, procedures,
macros, `define`, `fair` and `fair+` with `:+` and `:-` on labels, `--fair`, and every statement. The translation is that of
`pcal.trans` 1.7.4 but for its layout, so a check finds and generates the same states (`tests/pluscal/`). As there:

- An algorithm without processes and without any label gets them: `Lbl_1` and on. Elsewhere a missing label is an error.
- Two variables, labels or procedures with one name get two (`x` and `x_`), and a comment in the translation says which.
- `PlusCal options (...)`, anywhere in the file, says what fairness there is (`wf`, `sf`, `wfNext`, `nof`, `termination`), that
  labels may be added (`label`, `labelRoot`), or that there is no `Terminating` (`noDoneDisjunct`). `lineWidth` and `nocfg` change
  nothing.

It writes no config: one that `pcal.trans` would add `defaultInitValue` to has to name it.

It isn't `pcal.trans`'s where that would be wrong. These are errors that say so, where `pcal.trans` writes a translation that TLC
refuses or that says something else: `self` in a process declared with `=`; a name that the translation defines itself (`Init`,
`Next` and so on); a `with` that binds the name of a variable; a macro that assigns to an argument like `x + 1`; and an option it
doesn't know, which `version` and `spec` are too. A macro's argument may be a junction list over several lines, whose lines
`pcal.trans` puts out of place, and a procedure without parameters may end with a call of itself.

It exits 0 when the translation is in the file, 1 for a mistake in the algorithm, 3 for a file that can't be read or
written, 4 for an option it doesn't have and 17 for a module without an algorithm. The file is left as it was on
each but 0.

## Check

```bash
tlala check tests/specs/JobLease.tla                                     # with JobLease.cfg beside it
tlala check tests/specs/JobLease.tla --config tests/specs/JobLease.liveness.cfg --workers 4
```

A command line of TLC's is refused, and the error names each option as it is here: `-config FILE` is `--config FILE` and `-deadlock` is
`--no-deadlock`. Without `--workers` there is one thread for each core, as with TLC's `-workers auto`, but only one with `--simulate`.

On a terminal, a check that takes longer than 5 seconds says every now and then how far it is: the states generated, the distinct
ones and those left to go on from. That goes to the standard error, only if it is a terminal, and not with `--no-progress` or `--simulate`.

It looks at every state the spec can reach, on all cores, and prints `No error has been found` with the
number of distinct states, or a shortest way to a state that is wrong. After a pass it says how much it checked, as
`Checked 2 invariants, 1 temporal property.`, or `Checked no invariant and no property.`, and if there are actions that no step
was of, which: `Never taken: Crash. See --coverage.` That is often a mistake, but changes no exit code; TLC has no such line. It checks `ASSUME`s, invariants,
deadlock (off with `CHECK_DEADLOCK FALSE` or `--no-deadlock`), action properties (`[][A]_v`), and temporal
properties (`[]`, `<>`, `~>`, `WF`, `SF`), refinement through an `INSTANCE` included, and then what `POSTCONDITION` names,
where `TLCGet("stats")` has the numbers of the check. It reads all of TLC's config: constants, model values, `Op <- Other`, `INIT`/`NEXT` or `SPECIFICATION`,
`CONSTRAINT`, `ACTION_CONSTRAINT`, `SYMMETRY`, `VIEW` and `ALIAS`. The modules it has are Naturals,
Integers, Reals, Sequences, FiniteSets, Bags, Randomization and TLC (TLAPS and its theorems count as empty); any other must be
beside the spec, or in a folder that `--library` names, those of
[CommunityModules](https://github.com/tlaplus/CommunityModules) too, or else further down in the spec's own file, as TLC 1.8
reads it. `Reals` is TLC's, which has no real numbers: `Real` is a string, and `/` and `Infinity` have no value, unless the config says
what `Real` or `Infinity` is. What the CommunityModules have in Java is there: `Json`, `CBOR` and `CSV`, `ChiSquare`, `DotDiGraph`, `SVG`'s but for `NodesOfDirectedMultiGraph`,
and `IOUtils` but for `IOSerialize` and `IODeserialize`. A spec writes files as in TLC, from the folder that the check runs in. It runs programs
(`IOExec`, `IOEnvExec`, `IOExecTemplate`, `IOEnvExecTemplate`) only with `--allow-exec`: without it that is an error where a check comes to it.
Where a spec can read `IOEnv` or run a program, an error shows `(hidden)` for a value of the environment of four or more characters,
which may be a secret, and names its variable; TLC prints it. A part that the spec cut out of one is shown, and
a counterexample and `PrintT` show what the spec made of it.

Two states are the same only if they are equal: nothing is told apart by a fingerprint alone, so none is
missed by chance.

| Exit code | |
|---|---|
| 0 | no error |
| 1 | a syntax error in the spec or the config, a name that is used twice or isn't known, a wrong number of arguments, or a level error (`x''`, `[](x' = 0)`) |
| 2 | a wrong command line |
| 3 | a file that can't be read, or written |
| 4 | a module tlala doesn't have, or two modules with one name in a file |
| 5 | something that has no value (`1 \div 0`, `1 = "a"`), or that tlala can't check, which it names |
| 10, 11, 12, 13 | an assumption or a postcondition, deadlock, an invariant, an action or temporal property: TLC's codes |
| 18 | the checkpoint to [go on from](#more-states-than-memory-holds-and-going-on-later) is of another check |

TLC has other codes (75, 77, 151, 255) where tlala has 1 to 5, and 10 for an assumption or a postcondition that has no value. A `POSTCONDITION`
with no behavior to check is an error, where TLC says nothing of it and exits 0. A config that names no behavior is an error (exit code 5) for a spec with a variable, as in TLC, and
for one with neither a variable nor an `ASSUME`, where nothing is checked and TLC exits 0. What tlala refuses, by name: a `VIEW` without
a variable in it, but for a plain number or string, as TLC does; with a temporal property, one that makes one state of two, as the property could then pass though the spec breaks it, where TLC passes it (an invariant or `[][A]_v` is still checked as TLC does, on the states that are searched); one with
`SYMMETRY` in a spec with several variables that uses `TLAPS` or a module of theorems, whose names tlala doesn't know; temporal properties that are TRUE, or fairness that is FALSE, whatever the states are; a few uses of `\cdot`
in [what uses itself](#two-steps-as-one); a decimal number (`1.5`), as TLC does, anywhere in the spec or a module that it reads, used or not, but for proofs, `ASSUME ... PROVE`, `USE` and `HIDE` (TLC takes one in an `INSTANCE ... WITH` too, if the module gives the spec no definition that it is for); what [`TLCGet` and `TLCSet`](#tlcget-and-tlcset) can't say; in a spec that writes files or runs programs, a temporal property or fairness that does so or reads a file, and a temporal property with a `VIEW`; `\AA`, and
`\EE` anywhere but [in the specification](#hidden-variables-ee), where the check comes to one; a recursive definition of a `LET` that is used in another one inside it, or in an operator that it gives itself; an argument with primes that a recursive operator gives to an operator with an `ENABLED` that it was given too, or one like `x'` that an `ENABLED` in it compares (`ENABLED (v = 5)`), which TLC checks; one of an
instance with arguments, or in a `LET`, as a step inside itself, where it passes itself on in its own body, or where it uses itself only through another
definition (one that is written around a nested module is checked if nothing that it reads is something else in the instance); and a
`SPECIFICATION` with no `[][Next]_v`. With a temporal property it leaves `SYMMETRY` unused and says so, as symmetry can hide a violation of one.
`check` checks the [translation](#pluscal) of a PlusCal algorithm, and warns if there is none, or if it isn't the algorithm's, as one of
the two has changed. One that `pcal.trans` wrote is fine too: what it says is compared, not the text or its checksums. TLC warns of a change by
the checksums, and says nothing of a translation that isn't there. As with TLC, nothing is said of one whose first line has
`(chksum(pcal) \in STRING /\ chksum(tla) \in STRING)`: it is changed by hand. `TLCGet("config").worker` is what `--workers`
says: one for each core unless `--workers` says, where TLC has one.

Where its answer isn't TLC 1.7.4's, on purpose:

- What is wrong with the state at which `TLCSet("exit", TRUE)` is done, or with a step from it, is reported, as newer TLCs do. TLC 1.7.4 finds it
  and says that there is no error.
- With the level in the `VIEW`, temporal properties are checked, as by newer TLCs. TLC 1.7.4 has another view of a state when it looks at its steps than
  when it found it, so it has no behavior to check, and every property holds.
- A set that can't be listed equals itself (`(Nat \cup {1}) = (Nat \cup {1})`), where TLC fails. `[{} -> {}]` and
  `[{} -> {1}]` are the same set, as in TLA+; TLC says they aren't.
- A file of JSON is looked for from the folder that the check runs in, as in TLC. It must be JSON in UTF-8, at most 1000 levels deep, with integers of 32 bits
  and no half of a surrogate pair: TLC 1.8 takes `[a, 'b']` too, and reads `1.5` as 1 and `2147483648` as
  a negative number.
- What the `CommunityModules` have in Java:
  - The names in an object of `ToJson`, `JsonSerialize` and the like are in the order that `ToString` has them in. TLC's are too where it has compared
    the value before, as one of a variable, and else as the spec wrote them. A function is written the same however it was made: `ToJsonObject([i \in 1..2 |-> i])`
    has the names `0` and `1`, as for `<<1, 2>>`, where TLC writes an array, and `ToJsonArray([i \in {"a"} |-> 1])` is an error, as for `[a |-> 1]`.
  - `DotDiGraph` names a node by its place in the order of all nodes. TLC names it by a hash that it picks at random for each run.
  - `NodesOfDirectedMultiGraph` is an error, as its places are what a library of Java's for drawing graphs finds. So are `IOSerialize` and `IODeserialize`,
    whose files hold TLC's own classes, with the numbers that its strings had in that run.
  - `CSVRead` takes a separator that stands for one text (`,`, `::`, `\\|`). To TLC it is any regular expression of Java's. A line with fewer fields than
    there are columns, and two columns with one name, are errors, where TLC makes a record that fails later.
  - `Serialize` and `Deserialize` know UTF-8, US-ASCII and ISO-8859-1. Arguments that are wrong are an error, where TLC gives a record with the words
    of a Java exception. What they say of the file itself is TLC's.
  - A program that is run has nothing to read. In TLC one that reads waits for ever.
  - What a step writes is written once, where TLC writes it again for the steps of a counterexample. A program isn't run again for those either: what it
    said the last time that it was given the same is used. If that, or a file that a step reads, says something else by then, the step may be shown
    without its action's name, as `<Next>`, and with a `SYMMETRY` its state may be another that is the same but for the names.
    So it is, whatever the program says, if with a `SYMMETRY` a program is given a model value: it was run only with the names of the state
    that stands for the others, and the counterexample may have other names. The steps that this happens to are listed after the states.
  - A definition that is a constant and that nothing uses writes nothing, where TLC works it out before the first state.
- `CausalOrder` of a log puts events that are concurrent by the sums of their clocks and then as the log has them, where TLC goes by a
  hash table. Like its definition it doesn't read `node` and `domain`, so it has an order where TLC fails: for a clock without its own node,
  or with a gap. Two equal clocks are in no order, so they are an error, where TLC keeps both or leaves out events. So is a clock whose sum
  is over 2147483647.
- `PointOnLine` is exact, and an error where a difference, a sum or `-segment` is over 32 bits. TLC goes by Java's numbers: the difference wraps
  around, a sum that is too large is the largest or smallest number, and over 4 million a sum may be rounded to a whole number before it is
  cut. TLC takes only records for points, tlala functions too.
- A step that a condition allows in two ways is generated once, where TLC counts two, if the condition is in a `LET` (`a == x < 5 \/ x < 4`),
  an argument (`Both(TRUE \/ TRUE, x' = 1 - x)`), the body of a `\A` or an operator that uses itself. The states and the depth are the
  same, but `TLCGet("stats").generated` may be lower. A definition that is a constant is one way in both, but TLC 1.7.4 counts one too
  for a definition that has a `TLCGet` which it doesn't come to (`TRUE \/ TLCGet("level") > 0`). Here that is two, as in newer TLCs.
- A `LAMBDA` that a recursive operator gives itself (`R(LAMBDA a : a + n, n - 1)`) has the `n` of where it is written. TLC has the one of where it
  is used, and runs out of stack where the `LAMBDA` uses the operator that it takes the place of (`R(LAMBDA a : T(a), n - 1)`).
- `TLCGet("level")` in an invariant, a constraint or a `VIEW` is TLC 1.7.4's, one less than TLC 1.8's.
- A property with a part that has no variable in it means what it says: `<>TRUE` holds. TLC takes it for violated,
  and refuses some that always hold.
- The empty function is `<<>>`, so changing it at what isn't a number (`[f EXCEPT !["a"] = 1]`) is an error, as TLC has it for
  `<<>>`. TLC leaves an empty function that isn't written as a sequence as it is.
- A function is a record if its arguments are strings, however it is written, so comparing `[i \in {"a"} |-> 1]` with a
  sequence is an error where TLC may say `FALSE`. So are a few more of values of different kinds, as `{} \cup 1`.
- A set whose values can't all be compared, as messages with a number and with a string in one field (`[t : {1}] \cup [t : {"x"}]`), is taken
  where TLC takes it: a loop goes through a union part by part, `\in` and `\subseteq` ask each part, and only what needs the elements in order is an
  error. More does so here than in TLC: such a set as an element of a set, tuple, record or function, or as the domain of a function.
- A filter over such a set or over records (`{m \in Message : P(m)}`) is asked its test only for the values it is asked about, as in TLC, but
  not where an `IF` or a `CASE` chooses it, or where it is over a parameter of a definition: `x \in F(Message)` can be `FALSE` or `TRUE` there where TLC
  can't compare `x` with a message.
- Where a `\A` or `\E` has one element that decides it and another that is an error, what is said depends on which comes first. The order is TLC's in
  most cases, but not in a union whose elements can all be compared, nor in an action, where TLC takes them in an order of its own.
- `<<1, 2>> = "p"` is `FALSE` in TLC, and `"p" = <<1, 2>>` an error. Both are errors here, also inside records and in the order of a set.
- `IsABag` of what isn't a function to integers (`IsABag(3)`) is an error, where TLC says `FALSE`, and so is a
  `BagUnion` of one thing that isn't a bag. `BagOfAll` takes an operator that doesn't use its argument, which TLC refuses.
- `RandomSubset(k, S)` of a large set of subsets or tuples (`SUBSET (1..100)`, `(1..10000) \X (1..10000)`) has a value, where
  TLC says that `S` has too many elements. Neither takes a few elements of a large union, intersection or difference without listing it.
- An error in a part that can't change the answer isn't looked for, where TLC stops: in the `A` of `[][A]_v` on a step that
  leaves `v` as it is. A `Next` with no action
  that can happen (`\E i \in {} : A`) is one that is never taken; TLC refuses it.
- A module that is nested in one that is itself nested in an extended file's is found with an `EXTENDS` of the one around it. TLC finds it
  only if there is a file of its name too, and then doesn't use that file.
- `EXTENDS C, N`, where `C` is a nested module and `N` comes with what that extends, is taken. Whether TLC takes it depends on what it has read by
  then: not where a module before `C` extends the same file, unless there is a file `N.tla`, which it then doesn't use.

Refused by name, as TLC's answer there isn't what the spec says:

- `INSTANCE M WITH N <- 9` where the spec also extends the module that declares `N`: TLC gives `C == N` of that module
  the value it has in the spec. Only using such a `C` is refused.
- A module nested in one with constants, without any of its own: `P` there reads one of those, itself or by a definition
  around it, and `R(a)` or a definition that reads a variable reads `P`, in an instance with something else for the
  constant (or the same value written another way). TLC has the spec's value for `P` there, as it has worked `P` out
  before the first state. An unnamed `INSTANCE M WITH`, where `M` declares something, isn't such an instance: it has
  those definitions as `M` has them, with nothing of the `WITH`, as in TLC.
  The same goes for a `Z` without arguments in a nested module that reads such a `P` through an instance, as `J!P`, where TLC
  may have worked `P` out before it comes to `Z`.
- A definition that the config puts in place of another, used in an instance that has something else for what it reads. But what it
  reads only through a constant definition without arguments, of the spec before the instance or of a module that it extends, is the
  spec's value there, as TLC has worked that out by then. That is for an `INSTANCE` in the spec's own file, and a config in which no
  `A <- B` has a `B` that reads an instance: TLC may work the instance out first otherwise.
- `LET L == INSTANCE M IN L!Op` where `Op` is of a standard module or the config replaces it with an `[M]` line: TLC has
  what the module's text says.
- `A <- B` or `A <- [M]B` with a line `[N]` for `B`: `A` is `B` as it is written, as in TLC. But where `B` is a constant without
  arguments, TLC has that for `B` too once `A` is worked out, and what the line for `B` says before. Only using such a `B`
  is refused, and giving it to an instance: `WITH N <- B`, or as the constant of that name. `I!B` is what the line for `B` says.
  Where `B` is only a number or a string, both are what `B = [N]5` says; with `B <- [N]C` TLC fails, and using `A` is an error.
- A constant or variable that two extended modules both declare: only one of them has a value in TLC.

Of lines `[M]` and `[N]` about one definition that both modules have, `<-` counts before `=`, and then the line for the module that TLC
goes through last: one that extends or instances the other, or else the later in the order in which they are named.

Also refused, though TLC takes it: `I!K!Op` where there are two of `I`, from two unnamed instances or one in a nested module
and one around it, each with an instance `K` in it, and only the second `K` has `Op`.

Also refused, though TLC takes it: a definition without arguments that may or may not take a constant which the config gives no value, as in
`IF FALSE THEN k ELSE c`, in an instance that has something else for a constant that it reads. TLC has the spec's value where it works the
definition out before the first state, which it can only if it gets by without the former.

A definition without arguments that has no value with the spec's constant, as `12 \div c` where `c` is 0, is worked out where it is used, as in
TLC: in a nested module with `c <- 4` it is 3. But it stays an error, though TLC has a value for it, where TLC may not fail at the same: if what
fails is in a function or a set that the definition only asks something of, as `[i \in S |-> 12 \div c][2]`, in the domain or the body of a
function that uses itself, in a set that is infinite or can't be listed, or in a definition that is random or prints; and where it
reads a definition of a nested module without constants of its own, which TLC has worked out by then or has failed at too.

Also refused, though SANY only warns of it: `I == INSTANCE M` twice in a module, in one that it extends and again in it, or again in a `LET` or a
proof. TLC takes the first. Where a module around a nested one has the first, it is checked as in TLC: the one around counts, and the nested
one gives the names that it lacks.

What is wrong in a proof is refused as SANY refuses it, though nothing there is checked further: a name that isn't known, a step named as
a fact that says nothing, a level that doesn't fit. So is a part that there isn't, of a definition, a theorem or a step (`Op!3`, `Op!Label`), or one
of a level that doesn't fit where it is taken.

**Not found yet**, though SANY refuses it even where nothing uses it: in a spec that extends `TLAPS` or a module of theorems, a name that isn't
known, as it may be from there; and in a proof, a step `@ = c` after one in parentheses, `(a = b)`.

A config's `INIT` with a prime in it isn't refused before the check, as in TLC: it fails only when the check comes to the prime.

`cargo t` holds it to TLC 1.7.4's recorded answers: the value of 687 expressions, 316 of them errors, 752 small
configs in `tests/checks`, which of 293 small modules it refuses for a name that is used twice, a label or a nested module that can't be seen, which of 1,065 for one that isn't known, a number of
arguments or a level, and the target specs in `tests/specs`. `compare/small.py` writes them.
`compare/random_specs.py` looks for more: it makes random expressions and state machines, asks both tools, and
makes each one they disagree about as small as it can. `compare/random_levels.py` does so for what is refused before a
check, with random modules and with real specs and proofs that have one token changed. For all of tinkworks'
specs see [below](#compared-with-the-other-checkers).

### Every config of a repository

```bash
tlala check-all docs/models.tsv
```

checks each config of a list, one after the other, those that must fail too. A line of the list is a spec, a config and the
result, with a tab between them, and then whatever else you want to note:

```
# spec	config	result
JobLease.tla	JobLease.cfg	pass
JobLease.tla	JobLease.unfenced.cfg	invariant NoStaleWrite	what the fence is for
```

- The result is `pass`, `deadlock`, or `assumption`, `postcondition`, `invariant` or `property` with the name of what is
  violated (an assumption's number). Without a name any of that kind will do. An error that isn't an answer, as in a spec that doesn't parse, can't be expected.
- The spec and the config are found from the list's folder; a file that a spec reads, and `--library`, from the folder that the command runs in.
  Empty lines and those that start with `#` are left out.
- It prints a line for each config, and all that the check said where the result is another. The line of a pass ends with how much
  was checked, as `Checked no invariant and no property.`, and says before that if `TLCSet("exit", TRUE)` stopped the search.
- A `.cfg` beside one of the list's that the list doesn't have is named, as it may have been forgotten. That is no error.
- `--workers`, `--no-deadlock`, `--library` and `--allow-exec` are for all of them, as for `check`.

It exits 0 only if every config came to its result, 19 if one came to another, and else with the code of `check` for the
one that couldn't be checked (1 to 5, the highest). It is 1 for a line of the list that isn't as above, and then nothing is checked, 3 for a list that can't be read
and 16 for one without a config.

### Hidden variables: `\EE`

```tla
I(h) == INSTANCE Inner
Spec == \EE h : I(h)!Spec
```

A `\EE` that is a conjunct of the `SPECIFICATION` (or is reached through definitions and `/\` from there) is checked: its variables
are searched like the others, and invariants and properties can't see them. The states that are counted and the counterexamples have them,
so the counts are those of TLC on `S` without the `\EE`. TLC 1.7.4 has no answer for `\EE`; `cargo t` holds tlala to
[Spot](https://spot.lre.epita.fr/)'s in `tests/checks/hidden/`, which `compare/hidden.py` writes and compares on random specs.

A deadlock is still a state from which `Next` has no step, whatever another value of the hidden variable could do. `SYMMETRY` is left
unused, which is said.

Refused, with exit code 5 and the name:

- A variable, hidden or not, that the `_w` of `[][Next]_w` doesn't have, as that variable or in a tuple: a step that leaves `w` as it is could give it any
  value. TLC passes such a spec without the `\EE`, and so does tlala. A hidden variable that `Init` or `Next` gives no value.
- `\EE` with a `VIEW`, with `--simulate`, or in `tlala trace`.
- `\AA` in a specification, `\AA` and `\EE` one inside the other, and a quantifier under `[]`, `<>`, `~>`, `~` or in a `\/`, `<=>`, `\E` or `IF` of formulas.
- A quantifier in a `PROPERTY`: `\AA h : A => C`, `(\EE h : A) => C` and refinement with hidden state (`\EE h : G`) are not checked yet (#144).

### Simulation

```bash
tlala check tests/specs/JobLease.tla --simulate 2000               # and --depth 100 --seed 1 --workers 4
```

For a spec with too many states to look at all, `--simulate N` looks at `N` random behaviors, each of at most `--depth` states (100). It
checks the states that each step can lead to, the action properties, and the temporal properties on the ways to go round for ever in what the
behavior went through. **A pass says only that nothing is wrong in these behaviors.** It takes one thread unless `--workers` says otherwise, and each
worker looks at `N`. The last lines have the `--seed` that does the same again.
With several workers the first one's error is reported, so that it is the same each time: what a later worker found is only shown once those before it
are done. If `TLCSet("exit", TRUE)` stops one of them, what the others had found by then is reported, which may differ.

It draws as TLC 1.7.4 does: with the same seed, depth and workers it goes through the behaviors of `-simulate num=N -depth D -seed S`. `cargo t` holds
it to 64 of those that `compare/small.py` records in `tests/checks/simulate.tsv`, those of the target specs included. 2,000 behaviors with seed 1, on one thread:

| | states generated | tlala | TLC 1.7.4 |
|---|---:|---:|---:|
| `JobLease.cfg` | 199,837 | 0.22 s | 0.9 s |
| `Provenance.cfg` | 10,908 | 0.04 s | 0.8 s |
| `JobLease.liveness.cfg` | 200,001 | 1.6 s | 1.8 s |

Measured 2026-12-31 on a cloud machine with 4 cores of an Intel Xeon at 2.3 GHz, the median of three runs of
`tlala check JobLease.tla --config JobLease.cfg --simulate 2000 --seed 1` and `tlc2.TLC -workers 1 -simulate num=2000 -depth 100 -seed 1`.

Other than in TLC 1.7.4, on purpose:

- It needs a number of behaviors, where TLC goes on until it is stopped. A spec without an initial state is an error.
- A property of the first state is checked. TLC says nothing of one.
- `<>[]P` and the like are asked of the state itself. TLC asks some of them of the state before, so it finds violations that aren't there and misses some
  that are. Newer TLCs don't. Of the ways to break a property in a behavior, the shown one may be another.
- `VIEW` isn't used: TLC takes states with one view for the same in a temporal property, and leaves them out of the behavior it shows.
- A step that changes nothing is shown, where TLC leaves it out.
- `TLCSet("exit", TRUE)` stops it once the steps from the state are checked, as in newer TLCs. TLC 1.7.4 fails.
- In a spec that writes files or runs programs, the workers go one after the other, so that the files are the same each time. Programs need `--allow-exec` here too.
- What `RandomElement` picks isn't what TLC picks. A step that is [generated once where TLC counts two](#check), and
  `\E <<a, b>> \in S` with several actions in it, make for other behaviors with the same seed.

`TLCGet` of how much of a search is done (`"distinct"`, `"queue"`, `"diameter"`, `"generated"`, `"stats"`) has no value here, as in TLC, and any `TLCGet`
in a temporal property or the fairness is refused. A `POSTCONDITION` isn't checked, which is said. `TLCGet("config").mode` is `"simulate"`, as in newer TLCs.
TLC's `-simulate file=...` and `-aril` aren't there.

### Two steps as one

`A \cdot B` is a step of `A` to a state in the middle, and one of `B` from there. It is checked wherever a step can be: in `Next` with
anything before and after it, as a condition, in `ENABLED`, the fairness, a property or an action constraint, in what uses itself and in
instances. In `B`, a name from around it (a `LET`, an argument) stands for what it says of the state in the middle. If `A` says nothing about a
variable, `B` can't read it.

TLC 1.7.4 can't check it. Newer TLCs do with `-Dtlc2.tool.impl.Tool.cdot=true`, and tlala has their answers, but where they aren't what
the spec says (rev. 209da27):

- What comes after it in a conjunction (`(A \cdot B) /\ x < 2`) is of the state that the step is from. TLC asks it of the one in the middle.
- `x' = 1 /\ (A \cdot B)` has the steps of `A \cdot B` with that `x'`. TLC wants it of the state in the middle as well.
- Where an instance has an expression in place of a variable, or one variable for two, the state in the middle has values for the instance's
  variables. TLC fails for the expression.
- A state that `A \cdot B` leads nowhere from, though `A` does, is a deadlock. TLC takes the steps of `A` for the state's own, and finds none.

Refused, by name:

- In an instance that has an expression in place of a variable, or one variable for two: a step that uses itself around a `\cdot`, if an
  argument reads variables or if it is defined in a `LET`.
- An operator with a `\cdot` that is passed to one that uses itself, and is given something there that reads variables.
- A definition with a `\cdot` that uses itself, of an instance with arguments or in a `LET`, where an argument reads variables and it is used as a
  condition.

### Coverage, state graph, going on

| | |
|---|---|
| `--coverage` | how often each action was taken, how many new states it found, and which actions never were: an action that is never taken is often a mistake |
| `--dump FILE` | each state that is found, in a file |
| `--dot FILE` | the graph of the states and the steps between them, for [Graphviz](https://graphviz.org/) (`dot -Tsvg FILE`) |
| `--continue` | goes on after an invariant or an action property that doesn't hold, and shows each state or step that breaks one |
| `--difftrace` | shows only what has changed of each state of a counterexample but the first |

Of `tests/checks/Reports.cfg`, with some lines left out:

```
How often each action was taken, and how many new states it found:
         taken          new  action
             2            2  Initial states
            48            8  Up, Reports.tla:9:1
             0            0  Dead, Reports.tla:14:1
            15           13  a part of Both, Reports.tla:15:12
             8            2  a part of Next, Reports.tla:26:12
             8            2    Set, Reports.tla:18:1
             0            0    Lost, Reports.tla:19:1
Never taken: Dead, Lost.
```

The actions are those that TLC takes `Next` apart into. All but `--difftrace` search on one thread, in the order of TLC with one worker, so that the answer is
the same each time. `--coverage` and `--difftrace` go with `--simulate` too, the others don't. A file is replaced, but never one that the check reads; if it
can't be written, the exit code is 3. If something is wrong the files have what was found up to there, and the coverage says so.

`cargo t` holds it to TLC 1.7.4's `-coverage`, `-dump dot,actionlabels`, `-continue` and `-difftrace` on 292 configs (`tests/checks/reports/`).
Other than there, on purpose:

- `--coverage` counts the steps of actions. TLC also says how often it worked out each expression, which is how TLC goes about it: tlala remembers what it
  has worked out and doesn't do it again. Where TLC has one action for
  several, as for `x < 4 /\ (A \/ B)`, an `IF`, a `CASE` or `\E m \in msgs : Receive(m) \/ Lose(m)`, the lines below it count each definition and each alternative without
  a name, and a step counts for all that it goes through. What only tests isn't counted, nor is what is inside an operator that is given as an argument. A definition
  in a `LET` is a part of the one around it.
- Each step is counted once, so the numbers add up to the states that were generated and found. TLC counts some again: those that it looks for again to show a
  counterexample, and all with a temporal property. It counts initial states that are the same but for the names (`SYMMETRY`) as new. An action of an instance
  has the place of its definition, where TLC has that of the `INSTANCE`.
- The exit code of `--continue` is that of the first error, or of what ended the check: a deadlock, an error, or a property of the first state, which it doesn't go on after, as
  TLC doesn't. TLC exits 0 after errors that it went on from, and says that there is none.
- With `--difftrace` the last state is shown as the others are. TLC shows it whole if there are three or more.
- `--dot` numbers the states as `--dump` does, where TLC has fingerprints, and a step has the name that it has in a counterexample. Two actions that lead from
  one state to the same are two lines, where a `strict` graph, as TLC's, shows one of them. The options `colorize` and `snapshot` aren't there.

### More states than memory holds, and going on later

```bash
tlala check Spec.tla --metadir states --memory 4000                      # the states take about 4 GB of memory, the rest is on disk
tlala check Spec.tla --metadir states --checkpoint 30                    # writes a checkpoint every 30 minutes
tlala check Spec.tla --recover states --checkpoint 30                    # goes on from the last one
```

| | |
|---|---|
| `--metadir DIR` | a folder for the files of this check alone, which is made if it isn't there. Once there is an answer the files are removed, but for an empty `lock` |
| `--memory MB` | about how much memory the states may take. Past it they go to files in the `--metadir`. 0 keeps as few in memory as it can |
| `--checkpoint MINUTES` | writes what the search has found every so many minutes, or with 0 after each level of the search |
| `--recover DIR` | goes on from the checkpoint in what was the `--metadir` of a check that didn't come to its end, also with another `--workers` or `--memory` |

Without these options nothing is written, and the states stay in memory. The answer is the same with them. States on disk are compared whole too, so
none is taken for another, where TLC compares fingerprints there as well. A checkpoint replaces the last one only once it is on disk whole, so a check can be killed at any time.

- `--memory` is for the states, the initial ones too, which are worked out twice for it, unless `Init` uses what is random, the time or `TLCGet`: then they are all in memory until they are checked. The values that they are made of stay in memory, each once, and so does the index of the
  rows of values that states share: 13 to 26 bytes for each row, which `--memory` counts but can't free. With a temporal property the steps between the states stay too: 4 bytes for
  each and 8 for each state, and more while the property is checked.
- The first checkpoint comes once all initial states are found.
- There are 2,147,483,648 (2^31) numbers for states, and as many for the rows that they are made of, with these options or without. Once either are given out the check ends with
  an error that says so, and exit code 5. Threads take numbers for states 8 to 256 at a time and may leave some unused, so it can end a little before there are that many.
- There are 2,147,467,264 (2^31 - 2^14) numbers for values other than small integers. Once they are given out the check ends at once with an error that says so, and exit code 5. The last checkpoint is still there.
- Go on with the same spec, modules, config, `--no-deadlock` and version of tlala: with any other the exit code is 18. A folder that has a checkpoint
  isn't written over, two checks can't use one folder at once, and a folder that has a file with the name of one of a check's, as `values`, but no `lock` isn't used (exit code 2).
- If the disk is full the exit code is 3, and the last checkpoint is still there.
- Without `--checkpoint`, `--recover` makes no new checkpoint, and the one that it went on from stays until there is an answer.
- Refused with `--checkpoint`, by name, with exit code 5: a spec that sets a register, writes files, runs programs or asks how much of the check is done; one that uses
  what is random or the time; one that reads a file; and one that can read `IOEnv`, as its values may be secrets, which would end up in the folder. `--coverage`, `--continue`, `--dump` and `--dot`
  don't go with it. All of these go with `--memory`.

`tests/checks/Grid.tla` with `N = 39` has 102,400,000 states:

| | Time | Most memory |
|---|---:|---:|
| no limit | 23.2 s | 3,085 MB |
| `--memory 1024` | 56.8 s | 1,113 MB |
| `--memory 256` | 95.7 s | 462 MB |

With `N = 24`, which is 9,765,625 states, it takes 2.1 s, and TLC 1.7.4 with 4 workers 75.5 s. One run each on 2026-12-31 on a 4-core Linux VM with 15 GB of memory:

```bash
sed 's/N = 4/N = 39/' tests/checks/Grid.cfg > Grid.39.cfg
/usr/bin/time -v tlala check tests/checks/Grid.tla --config Grid.39.cfg --metadir states --memory 256
sed 's/N = 4/N = 24/' tests/checks/Grid.cfg > Grid.24.cfg
tlala check tests/checks/Grid.tla --config Grid.24.cfg
java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC -workers 4 -config Grid.24.cfg tests/checks/Grid.tla
```

### TLCGet and TLCSet

| | |
|---|---|
| `TLCGet(1)`, `TLCSet(1, v)`; `"s:name"` for `1` | a register: a natural number or, as in newer TLCs, a name that starts with `s:` |
| `TLCGet("level")` | how deep the state is that a step is from; in the second action of a `\cdot`, one more |
| `TLCGet("distinct")`, `"queue"`, `"diameter"`, `"generated"`, `"duration"`, `"stats"` | how much of the check is done, at that moment; `"generated"` and `"stats"` as in newer TLCs |
| `TLCGet("config").mode`, `.worker`, `.deadlock` | this run, also through a name: `LET c == TLCGet("config") IN c.mode` |
| `TLCSet("exit", TRUE)` | stops the check once all steps from the state it is at are found. The answer says so, and how many states were left; the exit code is 0 if nothing was wrong up to there, as TLC's |
| `TLCSet("pause", TRUE)` | waits for a key |

What says how much is done, and a register, depends on what was worked out before. A spec that reads the former before a `POSTCONDITION`, or sets
a register, is checked on one thread, in the order of TLC with one worker. The level and the duration need no such order.

A temporal property and the fairness can use `TLCGet` in what is asked of a loop (`[]<>P`, `<>[]P`, `WF_v(A)`). It has what
it has once the steps of the state are found, as in TLC. Refused, by name:

- `TLCGet` in any other part of a property, such as `<>(TLCGet("level") > 2)` or `P ~> Q`: TLC asks that of a state once for each step that leads there, at the
  level of the state before, so it has more than one answer.
- A register, or how much is done (the duration too), in a property or the fairness together with a `VIEW`: the steps are worked out once more then. So is
  how much is done in `Next`, a constraint or the `VIEW`, with both a `VIEW` and a temporal property.
- `TLCSet` in a property or the fairness, also in the `A` of `WF_v(A)`: how often TLC does it depends on which steps it compares.
- `TLCGet("config")` without a field and its other fields, `"spec"`, `"action"`, `"revision"`, `"all"` and `"-D..."`: they are about TLC itself.

## Trace

```bash
tlala trace docs/verification/Provenance.tla run.ndjson                      # with Provenance.cfg beside it
tlala trace docs/verification/Provenance.tla target/runs/*.ndjson --config docs/verification/Provenance.trace.cfg
```

A run is a file with a state on each line: a JSON object that gives the spec's variables their values. tlala checks that the
first is a state that `Init` allows, that each next one is a step of `Next` from the one before or changes nothing, and that
the config's invariants and action properties hold on the way. It says how often each action was taken, or names the first line
that the spec doesn't allow, with what changed there and the step of the spec that comes closest:

```
run.ndjson:2: Error: the spec allows no such step.
The state before it, on line 1:
/\ n = 1
/\ had = <<>>
What the run changes:
/\ n = 3
/\ had = <<1>>
Closest to it is Up(by = 1), but for:
/\ n = 2
```

| JSON | TLA+ |
|---|---|
| `true`, `7`, `"a"` | `TRUE`, `7`, `"a"`; integers have 32 bits, and there is no `null` |
| `[1, 2]`, `{"#tup": [1, 2]}` | `<<1, 2>>` |
| `{"a": 1}` | `[a \|-> 1]` |
| `{"#set": [1, 2]}` | `{1, 2}` |
| `{"#map": [[1, "a"], [5, "b"]]}` | the function `1 :> "a" @@ 5 :> "b"` |
| `{"#model": "r1"}` | the model value `r1` of the config |
| `{"#bigint": "7"}` | `7`, still of 32 bits |

A Rust program writes such a file with the crate `tlala-trace` ([`crates/tlala-trace`](crates/tlala-trace/src/lib.rs)), which has no
dependencies. It isn't on crates.io yet:

```toml
tlala-trace = { git = "https://github.com/tinkworks/tlala" }
```

```rust
let mut run = tlala_trace::Run::create("target/runs/lease.ndjson")?;
run.state(&[("holder", self.holder.to_tla()), ("waiting", self.waiting.to_tla())])?; // first, and after each step
```

All but `#model` are written as in Apalache's [Informal Trace Format](https://apalache-mc.org/docs/adr/015adr-trace.html).

- **A variable may be left out**, one that the program doesn't have, say, but then in every line, and the answer names it. Such a line stands
  for every state that the spec can be in there. The run keeps to the spec if there is one behavior that fits all of its lines and keeps
  every invariant and property. Leave out little: the more states a line can stand for, the longer it takes and the less it says.
- **The constants are the config's**, so they must cover what the run has: a `MaxLog = 2` that bounds the model refuses a longer log if `Next`
  reads it. A run may need a config of its own. Its `CONSTRAINT`s, `ACTION_CONSTRAINT`s, `SYMMETRY`, `VIEW`, `ALIAS` and
  `POSTCONDITION`s are about a search and aren't used. Temporal properties and fairness aren't checked, as a run ends; each property with such a part is named.
- `x' \in S` may have a set that can't be listed (`Nat`), as the run says which element it is; `check` and TLC refuse that.
- One line is one step. A program that writes a line only after several steps of the spec strays from it.
- A spec that uses `TLCGet`, `TLCSet` or the time, picks values at random, writes files or runs programs is refused by name.

Exit codes: 0 every run keeps to the spec; 15 a run has a state that the spec doesn't allow; 16 a run without a state; 10, 12 and 13 an
assumption, an invariant or a property, as for `check`; 1 a line that isn't a state of the spec's variables (each line has the same ones, each once), or an
error in the spec or the config; 2 to 5 as for `check`. With several runs it is the highest of theirs.

## Prove

```bash
tlala prove docs/verification/Provenance.lean
tlala prove proofs/Main.lean --allow-axiom Mine.assumed    # an axiom you mean to assume
```

It runs Lean 4 at the version the project's `lean-toolchain` names: no JVM here either. If that version isn't installed, elan
gets it. In a Lake project it has Lake build what the file imports first, which writes to `.lake/`. With Mathlib, run
`lake exe cache get` before, or Lake builds that too. While Lake gets packages or builds, the error output says so, with a
module it built every ten seconds or more, and names that command if what it builds comes with Mathlib.

Outside a Lake project nothing builds what a file imports, not a module beside it either. For a `Main.lean` that imports the
`Dep.lean` beside it, put a `lakefile.toml` there:

```toml
name = "proofs"
[[lean_lib]]
name = "Dep"
```

For a dotted name the place is the directory that the name starts from: for `import Proofs.Dep` in `Proofs/Main.lean`, the one that
has `Proofs/`, with `name = "Proofs"` for the library.

Or compile `Dep.lean` yourself, again after each change, and name the directory in `LEAN_PATH`: a `Dep.olean` that is older than its
source is taken as it is, and the answer is about that one.

```bash
(cd proofs && lean -o Dep.olean Dep.lean)
LEAN_PATH=proofs tlala prove proofs/Main.lean
```

Lean's own exit code is 0 for a file whose proofs are unfinished or assumed. `tlala prove` exits 0 only if

- Lean finds no error;
- nothing in the file rests on `sorry`, not through what it imports either;
- nothing rests on an axiom but `propext`, `Classical.choice`, `Quot.sound` and those you allow. `native_decide` adds
  an axiom, so it is refused;
- `leanchecker`, which comes with Lean, accepts the compiled file and the modules of the project that it imports, itself or
  through others: Lean's kernel, once more, without the tactics;
- there is a theorem in it, and nothing that Lean leaves out of the compiled file: an `example`, which has no name to ask
  what it rests on, or anything after `#exit`. Lean itself says where it comes to one, so one that a macro writes counts,
  and the word in a string or a comment doesn't;
- no file of these starts with `prelude` and has a `propext` or a `Nat` of its own, or anything else but a theorem with a name that Lean's
  `Init` has. One that only leaves out `Init`, as a file of Aeneas does, is fine.

| Exit code | |
|---|---|
| 0 | every proof holds |
| 1 | Lean finds an error |
| 2 | a wrong command line, a file whose name doesn't end in `.lean`, or an `--allow-axiom` that no proof rests on |
| 3 | a file that can't be read |
| 6 | Lean isn't installed, or didn't do what it was asked |
| 14 | Lean takes the file, but one of the points above fails: each is named |

With several files it is the highest of theirs. Tested with Lean 4.36.0, 4.37.0 and 4.37.1.

A run costs what Lean takes to read the file once, a few short starts of Lean, and `leanchecker` on the file and on every
module of the project that it imports, however little it uses of them: that part grows with those modules, and nothing of it is
kept for the next run. What the file doesn't import isn't looked at.

What it doesn't check:

- whether a theorem means what you think it does;
- the proofs of packages that Lake got with git, by `lake-manifest.json`: their axioms and `sorry`s count, but `leanchecker`
  doesn't go over them again, and the answer says how many modules that are. A package at a path of its own
  (`path = "../dep"`) is checked as the project's is;
- a file that sets out to deceive. A file of proofs can run code while Lean reads it, as a build script can: check only files
  you trust. One can also define commands of its own that prove something and keep nothing of it, or that take the place of
  Lean's own `example`.

In a Lake project, Lean reads the file with the options that Lake gives your editor for it: `leanOptions` and also
`moreServerOptions`, but not `moreLeanArgs`. So with `warningAsError` in `moreServerOptions`, a warning is an error here (exit
code 1) though it isn't for `lake build`.

## Parse

It reads TLAPS proofs as
SANY's parser does, step numbering included, but doesn't check them; and every operator symbol in
SANY's table, defined, declared (`CONSTANT _**_`) or passed as an argument (`Fold(+, 0, S)`), labels,
nested modules and `INSTANCE`. Operators have SANY's precedence ranges and associativity
(`sany/operators.txt`), and two whose ranges overlap need parentheses, as in SANY: `a /\ b \/ c`,
`a => b => c`, `UNCHANGED x = y`, `[]x'` and `a * -b` are errors that name both operators. A
bulleted list's items are expressions of their own, so `/\` bullets may hold `\/`; all of an item is right
of its bullet, what is in brackets too, with tab stops every 8 columns. `LAMBDA` is only a whole argument
of an operator or what an instance's `WITH` puts in. `[A]` with no subscript is an error: SANY's parser
takes it, and SANY then rejects it all the same. So is `{<<a, b>> \in S}` with no `:`. A `\` and letters are
the longest operator they start with, or `\` and a name: `S \inT` is `S \in T`, and `S \T` is `S \ T`. A
field may be named `@` or a reserved word (`r.IN`), as in SANY, but not `THEOREM`, `LEMMA`, `PROPOSITION`, `COROLLARY`,
`ASSUMPTION` or `AXIOM`, which SANY takes only where no definition comes after; a bound name may not, though SANY lets
`@` be one. `S \X T \X U` is one
set of triples and `(S \X T) \X U` a set of pairs. A label takes all that follows it, so where that
would change what the operator before it applies to (`a * L:: b + c`) it needs parentheses after it,
and a subscript (`[A]_v`, `WF_v(A)`) is a name or in brackets, `[A]_(-v)`: both as in SANY. The plan
is in [AGENTS.md](AGENTS.md#next).

```bash
tlala parse tests/specs/*.tla
```

Exit codes: 0 every file parsed; 1 a syntax error, a precedence conflict, nesting too deep, or a module
that isn't named as its `.tla` file, or a byte that isn't UTF-8 outside a comment; 2 a wrong command
line; 3 a file that can't be read.

A byte order mark at the start of a file is skipped. Bytes that aren't UTF-8, such as Latin-1 in an old
spec, are read in comments and in the text around the module, each as one column; anywhere else the
first is exit 1 at its line and column. SANY rejects them there too, but for one place: it takes them in
a string. tlala doesn't, because what the string then holds depends on Java's default encoding, and in
UTF-8 two different strings can become the same one.

None of the specs in the eight repositories that [compare/](compare/README.md) fetches uses these: all 24
`.tla` files exit 0 ([the table](compare/results/parse.tsv)). Counted 2026-12-25 on a 4-core
Intel Xeon @ 2.30 GHz Linux VM with
`cargo build && compare/parse.sh target/debug/tlala`.

Nesting more than 4,000 levels deep is exit 1, at the token that starts the level past them. A
module, an `ASSUME`, a proof and each expression inside another (a parenthesis' inside, an operand,
an argument, a quantifier's body) is a level, so a definition holds 3,998 nested parentheses. The
parser runs on a thread of its own with a stack for that depth, whatever stack it is called from. A
chain like `1 + 1 + …` is a tree as deep as it is long; it parses and drops without recursion. SANY
has no fixed limit, only its JVM's stack: `sany/Parse.java` on tla2tools 1.7.4 gave
`StackOverflowError` at 1,300 parentheses in a file of their own with the default stack, and at
1,000 after the rest of the corpus below, and parsed 5,000 with `-Xss8m`: measured 2026-12-22 on a
4-core Intel Xeon x86-64 Linux VM with OpenJDK 17 and
`ls *.tla | java -XX:+UseSerialGC -XX:TieredStopAtLevel=1 -cp tla2tools.jar sany/Parse.java`
(`-Xss8m` added for the last), and in `scripts/sany-compare.sh` for the corpus.

A module of 57,202 lines (2 MB) takes 9 ms and 16 MB of memory at most, process start included. Before
the tree was flat, at `9042d50`, it took 45 ms and 50 MB. Measured 2026-12-24 on an Apple M3 Max, on
release builds, the median of 15 runs of each in turn:

```bash
{ echo '---- MODULE Big ----'
  for _ in $(seq 400); do sed '1,/^EXTENDS/d;/^====/,$d' tests/specs/JobLease.tla; done
  echo ====; } > target/Big.tla
/usr/bin/time -l target/release/tlala parse target/Big.tla # GNU time: -v
```

Tokens are read as the parser gets to them, so a long module takes the memory of its text and its tree. With
`seq 14200` for `seq 400` (72 MB) it takes 0.4 s and 220 MB at most; before that, at `e11a53c`, 0.5 s and
463 MB. Measured 2026-12-25 on a 4-core Intel Xeon x86-64 Linux VM, on release builds, the median of 5 runs of
each in turn, by the peak that `wait4` gives, which is what `/usr/bin/time` prints.

## Compared with SANY in CI

`scripts/sany-compare.sh` runs `tlala parse` and SANY 1.7.4's parser (`sany/Parse.java`, one JVM for
all files: the parser, and SANY's rule that a module is named as its file, as tlala reads only the file it
is given) on 11,716 files: `tests/specs`,
`sany/corpus` (reseetz's `docs/verification/JobLease.tla` at `7546efa`, which differs from mek's;
in `sany/corpus/proofs` 45 proof probes: two that SANY accepts and 43 mistakes it rejects, such as
a step numbered at the wrong level or a `QED` step missing; in `sany/corpus/operators` 74 probes of
operator symbols, numbers, labels, `!`, `LAMBDA`, module headers and names, nested modules and instances: eight that
SANY accepts and 66 mistakes it rejects, such as a label before a definition or `LOCAL LOCAL`; in `sany/corpus/nesting` 300 nested
parentheses, which both parse; in `sany/corpus/precedence` two files of bulleted lists that both parse, a
conflict inside one bullet, a bracket left of its bullet and three bullets left of the list they are in, inside brackets; in `sany/corpus/encoding` a byte order mark and
Latin-1 comments, which both read, and three files that both reject for such a character outside a comment), the 11,149 modules `scripts/precedence-cases.sh` writes (every pair
of infix operators, each prefix operator before and after each infix one, each postfix operator
after each infix and prefix one, each prefix operator before each, each synonym after its twin,
and every triple of a dozen operators from across the table: SANY rejects 3,420 of them) and the `specifications/` of
[tlaplus/Examples](https://github.com/tlaplus/Examples) (MIT), fetched at the commit and checked
against the SHA-256 in `sany/pins.tsv` on every run, as is the jar. Exit 0 counts as valid, 1 as invalid.
All 11,716 agree, so `sany/known-gaps.tsv`, which lists each file that doesn't with its issue, is
empty. CI fails on a disagreement the list doesn't hold, and on a listed file that agrees now:
delete its line, so the list only shrinks. A line that repeats a file or names no issue fails too, and
so does a file of `sany/corpus` whose name starts with `Bad` when SANY accepts it, or doesn't when SANY
rejects it. A tlala built from `8e03b66`, before #30, disagreed on
2,044 of the generated modules, each one SANY rejects (same machine and day as below, the script
run on a release build of that commit).

Whether both say yes isn't enough: `sany/trees.tsv` has 905 expressions (products, lists in brackets, `LAMBDA`, a label under each
kind of operator, subscripts, bounds, fields) with the tree SANY's parser makes of each, or `reject` for the 422 it
rejects. `sany/Tree.java` writes it, `cargo t` holds tlala's trees to it and the script checks that it is
still what SANY says.

The script takes 25 s with nothing downloaded yet and 23 s with the jar and the corpus already there,
running `tlala parse` on all 4 cores: measured 2026-12-22 on a 4-core Intel Xeon x86-64 Linux VM with
OpenJDK 17, `time scripts/sany-compare.sh target/ci/tlala`, before the script checked `sany/trees.tsv`,
which is one more JVM run.

## What it is for

- **A model checker for the TLA+ that real specifications use**, in one Rust binary with no JVM:
  the safety configs of the specifications in tinkworks' repositories (mek's `JobLease.tla` and
  `Provenance.tla`, reseetz's `ReceiptProtocol.tla`, tot's `ModelSwap.tla`), with the same answer
  and the same number of distinct states as TLC. Built: `tlala check`.
- **Trace validation**: a program logs its states, and tlala checks
  each logged step against the specification's next-state relation. A model says what a design
  promises; this says whether the code that ships keeps it on the runs it had. Built: `tlala trace`, and the crate `tlala-trace` that writes the log.
  [mek](https://github.com/tinkworks/mek) checks its provenance log this way in CI.

- **Model tests from a spec**: [tear](https://github.com/anomalyco/tear) generates runs of the spec's
  actions, drives the Rust implementation through them, and checks it against the spec after every
  step.
- **One map from code to proofs**: which invariant is model-checked, tested on real runs, or proved
  on the code by Lean, on which version of the code.

It does not translate Rust into TLA+, and it is not a proof assistant: for proofs about Rust code,
[Aeneas](https://github.com/AeneasVerif/aeneas) translates it and Lean proves, and `tlala prove` runs Lean.

## Compared with the other checkers

On the 120 configs of the specs in eight tinkworks repositories, tlala gives TLC 1.7.4's verdict and exit code on all,
with the same number of distinct states on the 57 that pass and the same counterexample length on the 62 safety
violations. On 76 broken versions of the specs it gives TLC's verdict and exit code on all 76. Where a temporal property
is violated its counterexample may be shorter than TLC's: it takes the fair loop nearest to an initial state, or stays in a state for
ever where that is fair and shorter. That is not always the shortest there is, so it can be longer than TLC's too: on no config in `tests/` that is searched in full is it. Where several
things are wrong at the same depth, it names a deadlock first, then the invariants and the action properties in the config's
order, then an error in evaluating, the same on every run and with any number of threads; TLC names the one it comes to
first, which may be another (`compare/same-depth.tsv`). With a `VIEW` it works on one
thread, and of the states with one view it keeps the one that TLC with one worker comes to first. It works on one thread too
if the spec uses `TLCSet`, writes files or runs programs, or asks how much of the check is done, whatever `--workers` says: it then works everything out in the order of TLC with one worker, and stops where that does. If `Next` reads a register, the trace may
name another action for a step that two of them make; with a `SYMMETRY`, a register that keeps a state or a model value may have another of those that
are the same but for the names.
Three uses of a register are read once where TLC reads it each time, which shows only if `TLCSet` changes it in between: a
`LET` or an argument like `x + TLCGet(1)` in a condition of `Init`, an argument of a recursive operator in an `ENABLED` or a
prime, and an argument that is itself a part of an action after another way of an `IF`, `\/` or `\E` used its value.
What is random in `Next` is picked as often as in TLC: once for all steps in a constant argument or set that `Next` reaches through `\/`, `\E`, `LET` and
definitions alone (`Next == Step(RandomElement(S))`), and in each step elsewhere. One differs: an operator with a constant
argument that fails still has its other arguments picked once, where TLC then picks them in each step. TLC works such arguments out before the first state, and tlala when a step first
needs them, which shows only if one prints.

| | tlala | tlx 0.3.2 (`-tlc`) |
|---|---:|---:|
| All 120 configs, sum | 55 s | 251 s |
| Median config | 0.03 s | 0.09 s |
| `ReceiptProtocol.cfg` | 1.9 s | 48 s |
| `DeviceLock_check.cfg` | 2.1 s | 80 s |
| `Provenance.deep.cfg` | 4.1 s | 1.5 s |
| `WhatIfAtomicCrash2.cfg` | 8.1 s | 3.2 s |
| `MkdirLock_round2.cfg` | 12.4 s | 2.7 s |
| Most memory (`MkdirLock_round2.cfg`) | 4.0 GB | 1.3 GB (`WhatIfAtomicCrash2.cfg`) |

Measured 2026-12-24 on an Apple M3 Max (16 cores) that other work was running on, so small gaps mean nothing; the median of three runs, or one run where it took 30 s or more:

```bash
compare/run.sh run --tools tlala,tlx --workers 8
compare/run.sh mutants --tools tlala
```

The largest state spaces again, with TLC 1.7.4, all on 2026-12-31 on one 4-core Intel Xeon @ 2.10 GHz Linux VM (time, and most memory):

| | tlala | tlx 0.3.2 (`-tlc`) | TLC 1.7.4 |
|---|---:|---:|---:|
| `Provenance.deep.cfg` | 2.0 s, 177 MB | 3.8 s, 512 MB | 138 s, 2.3 GB |
| `WhatIfAtomicCrash2.cfg` | 6.2 s, 786 MB | 6.2 s, 1.5 GB | 174 s, 1.6 GB |
| `MkdirLock_round2.cfg` | 8.5 s, 976 MB | 10.0 s, 1.2 GB | 324 s, 3.2 GB |
| `MkdirLock_round2_fix.cfg` | 3.5 s, 464 MB | 4.2 s, 429 MB | 130 s, 2.2 GB |

On the last three an invariant is violated: tlala does the level that has the violation to its end, and so finds 4 to 7% more
states than tlx. How the two compare depends on the machine: earlier that day, on another VM at 2.30 GHz and before the last change,
tlala took 8 to 14% longer than tlx on these three. The median of three runs, one for TLC, for each of the four names:

```bash
compare/run.sh run --tools tlc,tlala,tlx --workers 4 --cfg MkdirLock_round2_fix
```

An earlier run has TLC and tla-mc too.

[compare/](compare/README.md) runs TLC 1.7.4, tla-mc 0.4.3 and tlx 0.3.2 on the 120 configs of the
specs in eight tinkworks repositories, and on 76 broken versions of them. tlx gave TLC's verdict and exit code on all 120 configs, the same number of distinct states on the 57 passing
ones and the same counterexample length on the 62 safety violations (6 only against one-worker TLC; the one
liveness violation has 14 states in TLC and 17 in tlx), and found a violation in all 62 violating broken specs (75
of 76 answered like TLC; one named another invariant). tla-mc could not read 3 configs and gives other exit codes
for deadlock and liveness.
tlx took 905 s over all 120 configs against TLC's 3,452 s (tla-mc: 1,160 s over the 117 it read, against TLC's 3,136 s on those), on one 4-core machine (2026-12-20, `compare/run.sh all`); the full
tables and the recommendation are in [compare/README.md](compare/README.md). It needs Java, so CI
doesn't run it.

## License

Licensed under the [Functional Source License, Version 1.1, ALv2 Future License](LICENSE-FSL.md)
(FSL-1.1-ALv2).
