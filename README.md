# tlala

Checks TLA+ specifications, and checks that a Rust program's runs keep to them.

**Status: it parses.** `tlala parse <spec.tla>...` reads each module and says what it holds, or
prints the first error as `file:line:col: message`. It checks nothing yet. It reads TLAPS proofs as
SANY's parser does, step numbering included, but doesn't check them; and every operator symbol in
SANY's table, defined, declared (`CONSTANT _**_`) or passed as an argument (`Fold(+, 0, S)`), labels,
nested modules and `INSTANCE`. The plan is in
[AGENTS.md](AGENTS.md#next).

```bash
tlala parse tests/specs/*.tla
```

Exit codes: 0 every file parsed; 1 a syntax error; 2 a wrong command line; 3 a file that can't be
read; 4 valid TLA+ that tlala doesn't read yet (`M!Op` and `<1>2!1`, `\AA`/`\EE`).

Parsing all four specs in `tests/specs` (1,250 lines) takes 15 ms with a debug build: measured
2026-12-19 on an Apple M3 Max with `time ./target/debug/tlala parse tests/specs/*.tla`.

## Compared with SANY in CI

`scripts/sany-compare.sh` runs `tlala parse` and SANY 1.7.4's parser (`sany/Parse.java`, one JVM for
all files, the parser alone as tlala reads only the file it is given) on 518 files: `tests/specs`,
`sany/corpus` (reseetz's `docs/verification/JobLease.tla` at `7546efa`, which differs from mek's;
in `sany/corpus/proofs` 45 proof probes: two that SANY accepts and 43 mistakes it rejects, such as
a step numbered at the wrong level or a `QED` step missing; in `sany/corpus/operators` 38 probes of
operator symbols, labels, nested modules and instances: three that SANY accepts and 35 mistakes it
rejects, such as a label before a definition or `LOCAL LOCAL`) and the `specifications/` of
[tlaplus/Examples](https://github.com/tlaplus/Examples) (MIT), fetched at the commit and checked
against the SHA-256 in `sany/pins.tsv`, as is the jar. Exit 0 or 4 counts as valid, 1 as invalid.
All 518 agree, so `sany/known-gaps.tsv`, which lists each file that doesn't with its issue, is empty.
CI fails on a disagreement the list doesn't hold, and on a listed file that agrees now: delete its
line, so the list only shrinks.

The script takes 6.5 s with nothing downloaded yet and 4.2 s with the jar and the corpus already there:
measured 2026-12-21 on an Apple M3 Max with `time scripts/sany-compare.sh target/ci/tlala` (4.2 s again
with the 509 files, `time scripts/sany-compare.sh target/release/tlala`, the same day).

## What it is for

- **A model checker for the TLA+ that real specifications use**, in one Rust binary with no JVM:
  the safety configs of the specifications in tinkworks' repositories (mek's `JobLease.tla` and
  `Provenance.tla`, reseetz's `ReceiptProtocol.tla`, tot's `ModelSwap.tla`), with the same answer
  and the same number of distinct states as TLC.
- **Trace validation**: a Rust program logs its state changes through a small crate, and tlala checks
  each logged step against the specification's next-state relation. A model says what a design
  promises; this says whether the code that ships keeps it on the runs it had.

- **Model tests from a spec**: [tear](https://crates.io/crates/tear-pbt) generates runs of the spec's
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
