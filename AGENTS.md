# tlala

Checks TLA+ specifications, and checks that a Rust program's runs keep to them.

## Rules

- Work on a branch and open a pull request. Never push to `main`.
- A check answers in under a second. Work grows with the change or the named target, never with the
  size of the repository.
- Never report success for work that didn't happen: no match, no input or an unreadable file is an
  error with its own exit code.
- A new dependency needs a reason: `default-features = false`, only the features used, one version
  of every crate (`deny.toml`).
- No `unsafe`.
- Unit tests live in the module. `tests/cli.rs` runs the built binary. Tests write only under
  `CARGO_TARGET_TMPDIR`.
- A number in the README names the machine, the date and the command that reproduces it.

- Same answer as TLC 1.7.4, or a named, tested reason why not. What 1.7.4 can't check has a newer TLC's answer, and
  `tests/checks/newer/tlc.txt` names that one. A spec tlala can't read yet is an
  error naming the construct, never a silent pass.
- No TLC checks `\EE` or `\AA`: their reference is [Spot](https://spot.lre.epita.fr/). Spot is GPL: it is never a dependency and never
  vendored, and `compare/hidden.py` runs its command line tools as programs. `tests/checks/hidden/spot.txt` names the version.

## Map

- `src/main.rs`: the command line, its exit codes, and the test that every target spec parses.
- `src/advice.rs`: what to do about an error, for who is new to TLA+ or comes from TLC. It changes no answer and no exit code.
- `src/lexer.rs`: a file's bytes to text (`Source`: what isn't UTF-8 is an error outside comments), and
  text to tokens of 16 bytes, each with its place in the text and its column with tab
  stops; one `Tok` per operator, whatever its spelling. A line and column are counted only for an error.
  `Tokens` reads them as the parser gets to them and holds a few at a time: to look further ahead than a
  few, `reach` first.
- `src/parser.rs`: tokens to `src/ast.rs`, by SANY's precedence ranges (`sany/operators.txt`, which a
  test holds it to), and overlapping ranges are an error; junction lists end at their bullets' column,
  in brackets too.
  It runs on its own thread, and nesting past `MAX_DEPTH` is an error. The tree is flat tables that name
  each other by number, with no pointers and no copied text: read an item with `tree[id]`. Nothing walks
  it by recursion: a chain like `1 + 1 + …` is as deep as it is long.
  The tree has no node for parentheses: its shape says what they group (`src/ast.rs`).
- `src/pluscal.rs`: `tlala translate`, PlusCal to TLA+ as `pcal.trans` 1.7.4 has it. `tests/pluscal.rs` holds it to TLC's
  answers on `pcal.trans`'s translations of `tests/pluscal/`, which `compare/pluscal.py` writes. A new construct gets an
  algorithm there. `kept` is what `check` asks whether a translation is the algorithm's: it compares what the two say (`print::meaning`), so
  tlala's must be `pcal.trans`'s but for layout. After a change, run `compare/random_pluscal.py` with new seeds.
- `src/prove.rs`: `tlala prove`. Runs Lean with a program that also notes each `example` it comes to (`COMPILE`), then asks it
  what each theorem rests on (`AUDIT`). CI has no Lean: `tests/prove.rs` uses
  stand-ins there, and Lean itself with `cargo test --test prove -- --ignored`. Run that after a change here.
- `src/config.rs`, `src/modules.rs`: a TLC config, and a spec with the modules it extends.
  `modules::find` is the module that a name stands for where it is written: one nested in a module that is extended comes before a file's.
  A nested one comes before a standard one too: ask `Source::standard` of a name in a spec, not `standard`.
  `src/modules/`: the standard modules that are written in TLA+ (`Reals` is TLC's own text: it has no Java for it), and definitions to use for those of the CommunityModules
  that can't be worked out as written (`coded`); `standard_names` has their names in TLC's order.
- `src/nested.rs`: refuses a use of a nested module where SANY doesn't see it. What looks one up in its file after that goes by its name alone.
- `src/names.rs`: refuses a name that is already in use where it is defined, declared or bound, as SANY does. Only for
  `check`: `parse` reads the same files as SANY's parser alone.
- `src/levels.rs`: refuses a name that isn't known where it is used, a wrong number of arguments, and a level that doesn't
  fit, by SANY's own rules, in definitions that nothing uses too. `levels/proofs.rs` does so in proofs, and `levels/parts.rs` finds
  what `Op!1` or `Op!Label` is, from what the walk notes of each expression if some spec takes a part. A change there needs `compare/random_levels.py`, both ways, with
  new seeds: a spec that TLC takes must never be refused, but for what README names.
- `src/compile.rs`: trees to `src/program.rs`, a flat program: names are resolved, constants put in,
  operators written out where they are used, and each action is split from what it tests.
  `src/inputs.rs` finds what each part reads, so that `src/eval.rs` works a part out once for the same inputs,
  and parts that are the same but for the numbers of their slots together.
  Operators are written out for those they are given; one that gives itself another is a function that is given it at run time (`Op::Pass`).
  How a definition reads constants and variables through instances and nested modules is TLC's rule, written at
  `Compiler::under`. A change there needs that rule, not a case for one shape, and `compare/random_scopes.py` with new seeds.
  `src/compile/sure.rs` finds what TLC is sure to evaluate in a definition: a form that it doesn't know is refused, never guessed.
- `src/vars.rs`: sets of variables, however many.
- `src/json.rs`: files of JSON as values and values as JSON, for the CommunityModules' `Json`; `src/cbor.rs`: the same for `CBOR`.
- `src/files.rs`: what the CommunityModules do with files and programs. What writes, runs, or reads what may have changed (`Lib::is_outside`)
  is worked out in TLC's order on one thread, as `TLCSet` is. `src/drawn.rs`: `SVG` and `ChiSquare`.
- `src/value.rs`, `src/table.rs`: values. Equal values have one number, so comparing them is comparing
  numbers, and sets are sorted in TLC's order. Large sets (`SUBSET S`, `Nat`) stay unwritten until listed.
- `src/check.rs`, `src/states.rs`: the search, breadth first on all threads, and the states found. A spec that sets a register, changes files or asks
  how much is done (`recall::is_in_order`) is searched on one, in TLC's order. A state is kept
  whole, in rows it shares with others, never as a fingerprint.
- `src/disk.rs`: the files of `--metadir`: rows by number, which only get longer, and the sorted keys of the states that aren't in the table. `src/checkpoint.rs`:
  `--checkpoint` and `--recover`. Values are read back with the numbers that they had, so compiling a spec must make the same ones in the same order each time.
  The threads stop between two batches for either (`Search::pause`): nothing else writes these files. What a search keeps from one level to the next must be in `Saved`: a test in
  `src/check.rs` stops each small spec at every checkpoint. `tests/disk.rs` kills a check.
- `src/progress.rs`: how far a check is, on a terminal. The search notes it for a batch of states at a time, and only if it is shown.
- `src/all.rs`: `tlala check-all`, a list of configs with their results. It runs `tlala check` for each and reads its answer back from what it
  prints: a change to `said_of` in `src/main.rs` needs one there, and its unit test fails without.
- `src/simulate.rs`: `check --simulate`, random behaviors. It draws the numbers that TLC draws, for the same choices: `Program::choices` is
  how TLC takes `Next` apart, and `nest_steps` the order of a step's choices. After a change to either, or to how `Next` is compiled, `tests/checks/simulate.tsv`
  must still hold; a new row there is a config and its first five columns.
- `src/coverage.rs`, `src/dump.rs`: how often each action is taken, and the files of the states and steps. What asks for either, or for `--continue`,
  is searched in TLC's order (`Options::is_in_order`). `tests/reports.rs` holds them to `tests/checks/reports/`, which `compare/small.py` writes too.
  Every check notes which actions were taken, where a step is worked out (`Worker::took`), for the line `Never taken`: a new way to
  find the steps of `Next` must note them too.
- `src/recall.rs`: remembers what actions do and which conditions hold, by what they read. Its test holds it to plain
  evaluation on every state of the target specs, at limits low enough that it forgets: keep both true.
  Where the `A` of a fairness condition is a part of `Next` (`recall::tags`), the search notes which steps are of it, and `live.rs` asks
  nothing of them. It is such a part only if both use one definition, by its number in `Program::uses`, with equal arguments: never by
  what they look like. `tests/checks/Takes.tla` must still hold after a change there.
  Of a step that changes `v`, `[A]_v` is asked only as `A` (`recall::boxed`), and as a whole where that doesn't hold: `tests/checks/Boxes.tla`.
- `src/kinds.rs`: whether the values that a variable has in all states can be compared. Where they can, `live.rs` finds the steps of a
  fairness condition's action from a state (`Memory::take_own`), and doesn't ask it of each step: that must never leave out an error of
  evaluation. After a change to either, `tests/checks/Offers.tla` must still hold.
- `src/symmetry.rs`: the state that stands for all that are the same but for the names of model values.
- `src/order.rs`: TLC's order of the variables, which says what a `VIEW` sees with a `SYMMETRY`: SANY's table of names, played through.
  After a change there or to views in `live.rs`, run `compare/random_views.py` with new seeds.
- `src/trace.rs`: `tlala trace`, whether a run keeps to a spec. It looks for a step to a known state (`Worker::wanted`) with what `check`
  finds steps with; its unit test holds that to all the steps there are, on the target and the small specs. `src/json.rs` reads the states.
- `crates/tlala-trace`: the crate that a program writes its states with, in the same workspace but not released yet. It has no dependencies, and what it writes is what `src/json.rs` reads.
- `src/live.rs`: temporal properties, on the graph of the states found. Its counterexample is the fair loop nearest to an
  initial state, or staying in a state for ever if that is shorter.
  The loops of states that the fairness alone allows are found once, and a property is asked in these first (`Search::may_break`): that may
  say that there is something where there isn't, never the other way round.
- `tests/cli.rs`: runs the built binary. `tests/check.rs`: `tlala check` against TLC's answers, which
  `compare/small.py` writes to `tests/checks/` and `tests/specs/expected.tsv`. A new operator or a fixed
  difference gets a line in `tests/checks/values.tsv`, `names.tsv` or `levels.tsv`, or a config there; what only a newer TLC
  can check, a config in `tests/checks/newer/`. What the CommunityModules have in Java gets a line in `values.tsv` there, and what a check
  writes, a config in `writes/`: `compare/small.py --newer` records both.
- `compare/random_scopes.py`: random nests of modules and instances on TLC and tlala, with another build too. By hand, after a
  change to how a name is resolved in `compile.rs`.
- `compare/random_specs.py`: random expressions (`values`), each kind of value with each other (`pairs`) and state machines
  (`specs`) on TLC and tlala. By hand, with new seeds, after a change to `eval.rs`, `value.rs` or how `Next` is compiled.
- `compare/hidden.py`: random specs with `\EE` in the specification on tlala and Spot, and writes `tests/checks/hidden/`. By hand, with new
  seeds, after a change to how `\EE` is compiled.
- `compare/`: every tinkworks spec and 76 broken ones on TLC, tla-mc, tlx and tlala. By hand: it needs Java.
- `src/print.rs`: a tree as TLA+ text that parses to the same tree, and that SANY reads. A new form of the
  tree needs an arm there, in its tests' `Shape`, and in the generator of modules (`props`), whose `KINDS`
  it must reach.
- `props` modules in `src/advice.rs`, `src/config.rs`, `src/lexer.rs`, `src/parser.rs` and `src/print.rs`: property tests with
  [tear](https://github.com/anomalyco/tear), at a fixed seed in `cargo t`. A longer search:
  `PBT_SEED=7 PBT_MAX_RUNS=100000 cargo test --bin tlala props`. A bug they find gets a named regression test.
- `tests/specs/`: copies of the target specs, with where each came from.
- `scripts/sany-compare.sh`, `sany/`: `tlala parse` against SANY's parser, and its rule for a module's name, on a
  pinned corpus in CI;
  `sany/known-gaps.tsv` lists the files they disagree on, and only shrinks. `sany/corpus/proofs/`
  and `sany/corpus/operators/`: proofs, and operator symbols, numbers, labels, nested modules and instances,
  that SANY accepts and mistakes it rejects, one per file; `sany/corpus/nesting/`: nesting both parse;
  `sany/corpus/encoding/`: byte order marks and bytes that aren't UTF-8;
  `sany/corpus/precedence/`: bulleted lists. A probe is named `Bad…` exactly when SANY rejects it, and the
  script checks that. `scripts/precedence-cases.sh` adds a module per mix of
  two or three operators to the corpus. `sany/trees.tsv`: expressions with SANY's tree of each, from
  `sany/Tree.java`; a parser test holds tlala's trees to them.
- `compare/parse.sh`: `tlala parse` on every spec of the repositories in `compare/pins.tsv`, recorded in
  `compare/results/parse.tsv`.

## Next

In this order. Each step ends with a number measured against TLC on the same spec and config.

1. **Parse.** Done (#1). A lexer and parser for the TLA+ the target specs use: modules, `EXTENDS`,
   `CONSTANTS`, `VARIABLES`, operator definitions with arguments, `LET`, `IF`, `CASE`, `\A`/`\E`,
   `CHOOSE`, sets, set comprehension and filter, functions, records, tuples, `EXCEPT`, `DOMAIN`,
   primes, `UNCHANGED`, `[][Next]_vars`. `tlala parse <spec.tla>` exits 0 or prints the first error
   at its line and column. Targets: mek's `JobLease.tla` and `Provenance.tla`, reseetz's
   `ReceiptProtocol.tla`, tot's `ModelSwap.tla`.
2. **Check.** Done: TLC's config, its standard modules, breadth-first search in parallel, symmetry, temporal
   properties, and `cargo t` holding the target specs to TLC's answers. What is left:
   `\AA`/`\EE` in properties (#144; `\EE` in the specification is checked).
3. **Trace validation**: `tlala trace <spec.tla> <run.ndjson>` checks that each pair of states is a
   `Next` step, and names the first that isn't: done, with the crate `tlala-trace` that writes
   the states and its first user, mek's provenance log, held to `Provenance.tla` in mek's CI. The crate isn't on crates.io.
4. **tear models from a spec**: a `tlala-tear` crate that turns a spec into a
   [tear](https://github.com/anomalyco/tear) model test. tear generates sequences of the spec's
   enabled actions, runs each on the Rust implementation, and after every step checks that a
   refinement mapping (implementation state to spec state) gives the state the spec reaches. A failure
   shrinks to the shortest such sequence.
5. **Link code, proofs and specs**: an attribute on a Rust type names the spec variables its fields
   map to, used by both 3 and 4. A manifest names which Lean theorem (Aeneas or hand-written) covers
   which spec invariant, with the SHA-256 of the code it was proved on, so `tlala check` reports
   every invariant as model-checked, tested on runs, proved on code, or none.

## Validate

```bash
cargo fmt --all --check && cargo lint && cargo t
```

CI also runs `cargo deny`, repo-rules (`repo-rules.toml`), lock-rules, `cargo shear`, actionlint, zizmor,
shellcheck and typos. `ci` is the one check to require. `ci/tools.txt` and `ci/tools.sha256` pin repo-rules and
lock-rules, released binaries that `scripts/pinned-binary.sh` downloads and checks; they are copied from the
template, so a bump is made there and copied out, never here.

## Releases

A release is dispatched by hand on `main`, and merging never releases anything: [RELEASING.md](RELEASING.md).
That file, `release.yml` and `green.yml` are the template's: change them there, never here.

## Main is red

The run summary lists the merges it covers. Run the failed test alone at a commit in that range
until you find the one that broke it, then fix forward:

```bash
gh workflow run ci.yml -f job=rust -f ref=<full sha> -f test='test(=name)'
```
