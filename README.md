# tlala

Checks TLA+ specifications, and checks that a Rust program's runs keep to them.

**Status: it parses.** `tlala parse <spec.tla>...` reads each module and says what it holds, or
prints the first error as `file:line:col: message`. It checks nothing yet. It reads TLAPS proofs as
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
line; 3 a file that can't be read; 4 valid TLA+ that
tlala doesn't read yet: the rest of the module is parsed first, and an error in it is exit 1. What it
doesn't read yet, each named in its message:

- `!` after a name or operator: an instance's operator `M!Op`, and a part of a definition such as
  `F(1)!2`, `Op!:` or `@!a`;
- a part of a proof step: `<1>2!1`;
- temporal quantification: `\AA` and `\EE`.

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
against the SHA-256 in `sany/pins.tsv` on every run, as is the jar. Exit 0 or 4 counts as valid, 1 as invalid.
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
  and the same number of distinct states as TLC.
- **Trace validation**: a Rust program logs its state changes through a small crate, and tlala checks
  each logged step against the specification's next-state relation. A model says what a design
  promises; this says whether the code that ships keeps it on the runs it had.

- **Model tests from a spec**: [tear](https://github.com/anomalyco/tear) generates runs of the spec's
  actions, drives the Rust implementation through them, and checks it against the spec after every
  step.
- **One map from code to proofs**: which invariant is model-checked, tested on real runs, or proved
  on the code by Lean, on which version of the code.

It does not translate Rust into TLA+, and it is not a proof assistant: for proofs about Rust code,
[Aeneas](https://github.com/AeneasVerif/aeneas) and Lean do that, and tlala records them.

## Rust checkers instead of TLC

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
