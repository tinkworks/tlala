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

- Same answer as TLC 1.7.4, or a named, tested reason why not. A spec tlala can't read yet is an
  error naming the construct, never a silent pass.

## Map

- `src/main.rs`: the command line, its exit codes, and the test that every target spec parses.
- `src/lexer.rs`: a file's bytes to text (`Source`: what isn't UTF-8 is an error outside comments), and
  text to tokens of 16 bytes, each with its place in the text and its column with tab
  stops; one `Tok` per operator, whatever its spelling. A line and column are counted only for an error.
  `Tokens` reads them as the parser gets to them and holds a few at a time: to look further ahead than a
  few, `reach` first.
- `src/parser.rs`: tokens to `src/ast.rs`, by SANY's precedence ranges (`sany/operators.txt`, which a
  test holds it to), and overlapping ranges are an error; junction lists end at their bullets' column,
  in brackets too. What tlala doesn't read yet is noted and parsed over, so a later syntax error wins.
  It runs on its own thread, and nesting past `MAX_DEPTH` is an error. The tree is flat tables that name
  each other by number, with no pointers and no copied text: read an item with `tree[id]`. Nothing walks
  it by recursion: a chain like `1 + 1 + …` is as deep as it is long.
  The tree has no node for parentheses: its shape says what they group (`src/ast.rs`).
- `src/print.rs`: a tree as TLA+ text that parses to the same tree, and that SANY reads. A new form of the
  tree needs an arm there, in its tests' `Shape`, and in the generator of modules (`props`), whose `KINDS`
  it must reach.
- `props` modules in `src/lexer.rs`, `src/parser.rs` and `src/print.rs`: property tests with
  [tear](https://github.com/anomalyco/tear), at a fixed seed in `cargo t`. A longer search:
  `PBT_SEED=7 PBT_MAX_RUNS=100000 cargo test --bin tlala props`. A bug they find gets a named regression test.
- `tests/cli.rs`: runs the built binary.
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
2. **Read a TLC config**: `CONSTANT(S)` with model values and sets of them, `INIT`/`NEXT` or
   `SPECIFICATION`, `INVARIANT(S)`, `CONSTRAINT`. Unknown keys are errors.
3. **Evaluate**: values (booleans, integers, strings, model values, sets, functions, records,
   sequences) and the standard modules those specs use: Naturals, Integers, Sequences, FiniteSets,
   TLC.
4. **Check safety**: breadth-first search over the next-state relation from every initial state,
   deduplicated by fingerprint; each invariant checked in every state; a violation prints the
   shortest trace. Report distinct states found and compare with TLC's count.
5. **Parity in CI**: every target spec and safety config, the result and the state count matched
   against TLC's, recorded with the machine and date.
6. **Trace validation**: a `tlala-trace` crate a Rust program uses to write its state after each
   step as JSON lines; `tlala trace <spec.tla> <run.ndjson>` checks that each pair of states is a
   `Next` step (with the spec's variables mapped from the log), and names the first that isn't.
7. **tear models from a spec**: a `tlala-tear` crate that turns a spec into a
   [tear](https://github.com/anomalyco/tear) model test. tear generates sequences of the spec's
   enabled actions, runs each on the Rust implementation, and after every step checks that a
   refinement mapping (implementation state to spec state) gives the state the spec reaches. A failure
   shrinks to the shortest such sequence.
8. **Link code, proofs and specs**: an attribute on a Rust type names the spec variables its fields
   map to, used by both 6 and 7. A manifest names which Lean theorem (Aeneas or hand-written) covers
   which spec invariant, with the SHA-256 of the code it was proved on, so `tlala check` reports
   every invariant as model-checked, tested on runs, proved on code, or none.
9. **Later**: parallel search, symmetry, liveness (`<>`, `~>`, fairness).

## Validate

```bash
cargo fmt --check && cargo lint && cargo t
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
