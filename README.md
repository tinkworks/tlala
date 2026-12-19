# tlala

Checks TLA+ specifications, and checks that a Rust program's runs keep to them.

**Status: it parses.** `tlala parse <spec.tla>...` reads each module and says what it holds, or
prints the first error as `file:line:col: message`. It checks nothing yet. The plan is in
[AGENTS.md](AGENTS.md#next).

```bash
tlala parse tests/specs/*.tla
```

Exit codes: 0 every file parsed; 1 a syntax error; 2 a wrong command line; 3 a file that can't be
read; 4 valid TLA+ that tlala doesn't read yet (`INSTANCE`, `M!Op`, user-defined infix operators,
`\AA`/`\EE`, proofs).

Parsing all four specs in `tests/specs` (1,250 lines) takes 15 ms with a debug build: measured
2026-12-19 on an Apple M3 Max with `time ./target/debug/tlala parse tests/specs/*.tla`.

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

## License

Licensed under the [Functional Source License, Version 1.1, ALv2 Future License](LICENSE-FSL.md)
(FSL-1.1-ALv2).
