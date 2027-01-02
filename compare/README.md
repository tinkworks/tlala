# TLC against two Rust checkers, on tinkworks' specs

Question (issue #14): can a Rust TLA+ checker replace TLC (Java) in every tinkworks repository?

**Answer: yes for 7 of the 8 repositories, with tlx 0.3.2; not yet for spectra, and not for tla-mc.**
Details and reasons are below; the tables are in [results/RESULTS.md](results/RESULTS.md).

**Since then:** the owner decided on 2026-12-24 that tlala ships a checker of its own, so "Recommendation" and "How
tlala's plan changes" below are the state of 2026-12-20, before it existed. tlx stays here to compare with. How tlala does on the same
configs and broken specs is in [the README](../README.md#compared-with-the-other-checkers).

| | TLC 1.7.4 | tla-mc 0.4.3 | tlx 0.3.2 (`-tlc`) |
|---|---|---|---|
| Same verdict and exit code as TLC, of 120 configs; the same distinct states on the 57 passes, the same counterexample length on the 62 safety violations (6 of them only against one-worker TLC; the one liveness violation, `BrokerLeaseNoResumeBudget.cfg`: 14 states in TLC, 17 in tlx) | — | 116 (+1 with another exit code, 3 errors) | **120** |
| Same, of 76 broken specs (mutants) | — | 46 (+18 other exit code, 11 errors, 1 other invariant named) | **75** (1 other invariant named) |
| A violation TLC found that the checker passed | — | 0 | 0 |
| Time, sum over the configs the tool read (tla-mc 117 of 120; TLC's sum over those 117: 3,136 s) | 3,452 s | 1,160 s | 905 s |
| Time, the 14 configs where TLC took 30 s or more (tla-mc read 12: TLC 2,766 s on those 12; 2 refused) | 3,071 s | 1,084 s | 721 s |
| Slower than TLC on | — | none | 9 configs (ReceiptProtocol, 8 DeviceLock), up to 2× |
| Reads every config of the 8 repositories | yes (86 waaagh configs only with the `ALIAS` line removed) | no: 3 of 120 | yes |

Measured 2026-12-20 on an Intel Xeon @ 2.20 GHz, 4 cores, 3.8 GiB RAM, Linux 6.1, OpenJDK 21, with
`compare/run.sh all` (about 6 hours). Times are the median of three runs where the first took under
30 s, else one run; they include JVM start-up for TLC, which is most of the gap on the 106 small
configs. Memory peaks: TLC 1.0 GB (default heap), tla-mc 1.9 GB, tlx 1.5 GB.

## Repeat it

```bash
compare/run.sh all          # setup, run, mutants, shortest, cases, report; needs java, cargo, cc, git, curl, python3
compare/run.sh setup        # only the pinned downloads (checksums verified)
compare/run.sh run --repo mek    # a part: --repo NAME, --cfg SUBSTRING, --tools a,b
```

Everything lands in `target/compare` except the results in `compare/results/`. The script is by hand:
CI has no Java. Pins: [pins.tsv](pins.tsv) (commits, jar and crate SHA-256). The jar is mek's pin,
`ci/tools.sha256` there: `936a2620…`. The crates were installed with `cargo install --locked
--version =X` from crates.io, no install script was run, and the `.crate` SHA-256 is checked too.
`compare.py` is the harness, `tables.py` writes RESULTS.md, `mutants.tsv` lists the broken specs,
`cases/` the smallest cases below. `parse.sh` is apart from these: see [What tlala parses](#what-tlala-parses).

## Before a release

```bash
python3 -I compare/release.py tla2tools.jar <tlala> <the last release's tlala> --seed 7 --count 1000 --newer <a newer tla2tools.jar>
```

[release.py](release.py) compares a build with TLC 1.7.4 and with the last release, on random specs of every `random_*.py` here. It fails and names the seed of
each spec where the build's answer isn't TLC's though it gives one, and where the build refuses what the last release had right. Where a newer TLC has the
build's answer it isn't a failure, and `\cdot` is compared only with that one. It says how many specs of each area were compared, how many of them TLC had an answer for, and how many
differ in a way that isn't a failure: a refusal that the last release had too, or a value where TLC fails.
With `--keep <folder>` each spec that differs is left there, with what all of them said, and `--least 3` makes three of each area as small as it can. Use a new seed each time.

## What tlala parses

```bash
cargo build && compare/parse.sh target/debug/tlala    # needs git, not Java
```

runs `tlala parse` on every `.tla` file of the eight repositories at the commits in `pins.tsv` and writes
[results/parse.tsv](results/parse.tsv): the file, its exit code, and what tlala said where that isn't 0. It
fails if a file has a syntax error (exit 1) or can't be read. All 24 files exit 0
(2026-12-25, a 4-core Intel Xeon @ 2.30 GHz Linux VM). In spectra's
`PublishCrates.tla` the PlusCal algorithm is a comment, so tlala reads the module around it, not the
algorithm or its translation.

## What was collected

120 configs and 24 modules in 8 repositories, at the commits in `pins.tsv`. Found by `git ls-files
'*.tla' '*.cfg'`: nothing is generated except spectra's PlusCal translation (below). One `.cfg`,
simee's `bazel/downloader.cfg`, is a Bazel file, not a TLC config.

| repo | modules / configs | TLC and flags it uses | which configs CI runs |
|---|---|---|---|
| mek | 2 / 5 | 1.7.4, `-XX:+UseParallelGC -workers auto`, no `-deadlock` (`scripts/verify.sh`) | CI job `policy`: configs with no dot in the name (`verify.sh --require tla`); the dotted ones with `tla-all` |
| erk, reseetz, rust-build, tot | 2/4, 2/4, 1/3, 1/1 | the same 1.7.4 and script | the same rule, `ci.yml` |
| waaagh | 13 / 97 | 1.8.0, `-deadlock -workers auto -nowarning -noGenerateSpecTE`; 1.8.0 because every config has an `ALIAS` line; `docs/verification` uses mek's 1.7.4 script | `models/expected.tsv` tiers `ci` (workflow `models.yml`) and `slow`; `docs/spec-review` by hand |
| simee | 1 / 5 (+1 not TLC) | 1.8.0, `-deadlock -noGenerateSpecTE -workers auto`, `scripts/check-broker-lease.sh` | no workflow: by hand, with expected exit codes 0, 12, 12, 13, 0 |
| spectra | 2 / 1 | 1.8.0, `-workers auto -cleanup`, after `pcal.trans -nocfg` | `tlc.yml` on every PR touching the models |

Two things the issue did not say. **mek runs TLC in CI too** (its `policy` job), and simee runs it in no
workflow. **"TLC 1.8.0" is not one file**: the `v1.8.0` release is a moving tag. spectra pins its jar to
`774754af…`, simee to `23fd7a13…`, and the file downloaded today is `b6cd3c35…` (it prints `2026.12.16`);
waaagh says only "1.8.0 or later". The results below use 1.7.4 everywhere (the version mek pins), and
run waaagh's configs with the `ALIAS` line removed because 1.7.4 can't read it (it only changes how a
counterexample prints). `Alias` in 1.7.4 is read as an invariant name and stops TLC with an
exception (`cases/AliasLine`).

On the premise of the issue: TLC runs in the CI of the six repositories it names, as said. waaagh's
Models job (758 s median) is the slowest: its 97 configs took 2,993 s in TLC here (about four fifths of it on
`DeviceLock_*` and `MkdirLock_round2*`).

## The tools

| | TLC | tla-mc | tlx |
|---|---|---|---|
| Version, license | 1.7.4 (Java), MIT | 0.4.3, MIT | 0.3.2, MIT |
| Installed with | the jar (SHA-256 above) | `cargo install --locked --version =0.4.3` | `cargo install --locked --version =0.3.2` (needs `cc`) |
| Run as | repo flags | `tla-mc -metadir M -config C S.tla` (interpreter; `-compile` not tried) | `tlx check S.tla -config C -tlc -workers auto`; `tlx default` is without `-tlc` |
| Releases | years of history | 11 tags 2026-10-07 to 12-14 | 8 tags 2026-11-23 to 12-18 |
| Tests it lists | years | 51 unit tests; a pull-request gate of 117 Examples models and 343 of the author's entries against TLC's counts; a validation of 446 entries and 191 Examples models | 3,009 unit tests; 1,024 small specs against cached TLC results; the Examples corpus and external repositories against TLC; fuzzing against TLC in 7 modes |
| Open issues, 2026-12-20 | many | 2, both cluster-only exit codes and memory | 1: a mimalloc crash above 160 GB |
| Wrong answers reported | — | none: one crash on mutually recursive operators (fixed 0.4.1) | 2 fixed within a day (`ENABLED` in a primed expression; a false liveness violation in simulation), and 4 found by the TLA+ foundation's fuzzer, fixed |
| Authors | many | one main author plus 3 | one main author under three git identities |
| Documented differences from TLC | — | not listed | 38 in `docs/compat.md` (lasso choice, racy counts, features it lacks) |

Both are young (first commits 2026-09 and 2026-10) and both say what they refuse: tla-mc "never checks
less than the cfg asks" and refuses 57 of 191 Examples models with a message; tlx reports "acceptance
and rejection agree with SANY on the corpus" and lists limits in `docs/compat.md` §5. In this run,
neither ever passed a spec that TLC fails, and neither passed silently what it couldn't read: tla-mc's
three failures are exit 2 with a message.

## Where each differs from TLC, with the smallest case

Cases in `cases/` (results: `results/cases.tsv`); repo configs and mutants in RESULTS.md.

**tla-mc**
- Cannot check `r \subseteq [idx : Nat \ {0}, entry : E]` (a record set over an infinite set, as an
  invariant): exit 2, "cannot enumerate the infinite set Nat". TLC and tlx pass. Case
  `SubsetInfinite`. This is mek's `Provenance.cfg` and `Provenance.deep.cfg`, and 4 mutants.
- Does not read `(<>[][~A]_v) => B` as a property: exit 2, "unsupported temporal formula". This is
  simee's `BrokerLeaseLiveness.cfg`.
- A `/\ TRUE` conjunct in a temporal `SPECIFICATION` (`Spec == Init /\ [][Next]_x /\ TRUE`, which is what
  removing one fairness term from a conjunction leaves) fails with "Init leaves x unassigned". Case
  `TrueConjunct`; 5 mutants.
- Exit codes are not TLC's: 12 for a deadlock (TLC 11) and for an action-property or liveness violation
  (TLC 13). The README says it matches TLC's exit codes. simee's script expects 13 for
  `BrokerLeaseNoResumeBudget.cfg`. Cases `NoDeadlockFlag`, `MissedFairness`; 18 mutants.
- No `-deadlock` option (exit 2, "unknown argument"): the cfg line `CHECK_DEADLOCK FALSE` does it, and
  `compare.py` writes it for waaagh and simee.
- Liveness counterexample length differs (2 against 3 on `LassoLength`); this is not comparable.

**tlx**
- Default mode reduces by automatic symmetry: `JobLease.cfg` has 1,934 distinct states, TLC's 9,894.
  Verdicts agree on all 120 configs and 75 of 76 mutants, counts don't; `-tlc` gives TLC's counts on
  all 57 passing configs. Pin `-tlc` if counts are part of the contract.
- Where two invariants fail at the same depth it may name another one than TLC (`reseetz` mutant
  `signature-unchecked`: TLC `SignatureBeforeBody`, tlx `AcceptedIsSigned`, both at depth 11; one
  mutant of simee gives the same with tla-mc). Both are real violations. Case: none small enough.
- Slower than TLC on 9 configs here (ReceiptProtocol 149 s against 100 s; `DeviceLock_release` 242 s
  against 151 s), faster on `MkdirLock_round2` (24 s against 917 s). The first run of a spec also builds
  native code into `~/.cache/tlx`: a CI cache or `-interp` question, not measured.

**Both:** PlusCal is not translated (tlx documents it; tla-mc: "no definition Spec" on spectra's
`MCPublishCrates`). **TLC 1.7.4 itself:** with several workers it returned a counterexample one state
longer than shortest on 6 configs and 5 mutants; `-workers 1`, tla-mc and tlx all gave the shortest
(`results/baseline.tsv`, `tlc-w1`). The tables compare lengths with TLC's one-worker result.

## tlala's own checker, where it differs from TLC on purpose

`compare.py` runs `tlala check` too (`--tools tlala`, the binary `$TLALA` names). Two differences are
its rules, not accidents:

- **Which invariant is named.** Where several things are wrong in the same level of the search, TLC
  names the one it comes to first, and with several workers that changes from run to run. tlala does
  the level to its end and names, in this order: a deadlock, the invariants and then the action
  properties as the config lists them, an error in evaluating: one where no
  step could be made, then the first in the spec's text. A state whose constraint can't be evaluated is
  that error and nothing else, as in TLC, which asks the constraints first. So it says the same on every run with
  any number of workers, and the counts of states are the same too, unless a `VIEW` leaves out what
  `Next`, an action constraint or anything that is checked reads. On 3 of the 76 broken specs that
  is another invariant than the one in TLC's record, with a counterexample of the same length; they
  are listed in [same-depth.tsv](same-depth.tsv), and `compare.py report` fails if tlala names any
  other. The report says "another invariant at the same depth" for these, for any tool.
- **Which counterexample to a temporal property.** Of the loops that break it, tlala takes the one
  fewest steps from an initial state, and goes around it by the nearest step that each fairness condition
  still asks for. A strong one (`SF`) asks for its action only if the loop comes to a state where that can be taken:
  a loop that doesn't is shown if it is shorter. Where staying in a state for ever is fair and takes fewer
  lines, that is shown instead. This is not always the shortest counterexample there is, so it can be longer
  than TLC's.
  Of loops and steps that are as near, it takes the first in the order of the states' values as
  text, never of the numbers that threads gave them. On the one such config and the 15 such broken specs it showed 2 to 17 states where TLC
  shows 8 to 34, never more than TLC. TLC, given only the states of tlala's counterexample (a
  `CONSTRAINT`), found the property violated in each of the 16. Both are from before
  [#209](https://github.com/tinkworks/tlala/pull/209), which made some counterexamples shorter, so some of these may have fewer states now.

Measured 2026-12-25 on an Apple M3 Max, 16 cores, macOS, with `TLALA=target/release/tlala python3 -I
compare/compare.py run --tools tlala --jobs 3 --workers 3` and `... mutants --tools tlala --jobs 4
--workers 2`, against the TLC results in `results/`. tlala's times, and its place in the tables
above, are not measured here yet.

## Broken specs

76 mutants in `mutants.tsv`, at least two per spec, in four kinds: a guard turned into TRUE (or the
check skipped), a protection removed (the flock taken without checking, the fence matching
anything, a dead holder keeping its lock), a fairness term removed, an invariant weakened. 66
change TLC's answer; the others are meant to stay equal (a redundant guard, an invariant made
TRUE). On 62 TLC finds a violation; 4 of those start from a config that already fails the same way
(`waaagh` `ApprovalRefreshLock` and `MainSyncLock`, two mutants each), so 58 show that a planted bug is
noticed. **Neither Rust checker missed one of the 62**, and none of the 14 that pass in TLC fails in either. tlx answered like TLC on 75; tla-mc on 46, with 18 exit codes, 11
errors (the three constructs above), 1 other invariant. That is a check of the same kind of mistake
the specs guard against, on 24 of the repositories' specs; it is not a proof for other TLA+.

## Recommendation

1. **Pin tlx 0.3.2 (`tlx check -tlc -workers auto`) in place of TLC** in mek, erk, reseetz,
   rust-build, tot, waaagh and simee: same verdict and exit code on all 120 configs, the same distinct
   states on the 57 passes and the same counterexample length on the 62 safety violations (the one
   liveness violation, `BrokerLeaseNoResumeBudget.cfg`, has 14 states in TLC and 17 in tlx: lassos have
   no canonical length), and none of the 62 violating mutants lost. Install the released binary from its
   GitHub release with a checked SHA-256 (the installer script was not run here; `cargo install
   --locked` needs `cc`). Expect smaller wins than the README's "8×": 4× on the configs TLC takes
   30 s or more, and a loss on some of them, on 4 cores. Remove the `ALIAS`-driven 1.8.0 jar from
   waaagh and simee: tlx reads `ALIAS`.
2. **Keep TLC for spectra**, for one step only: translating PlusCal (`pcal.trans` is Java). Everything
   after that, tlx can check (this run did, on the translation). Moving spectra means committing the
   translation and a check that it is current, which needs that same Java; decide that in spectra.
3. **Keep TLC as a periodic cross-check**, by hand or nightly in one repository, not on every PR, while
   tlx is 4 weeks old: its issue list is short and its test suite deep, but nothing yet shows it over
   months. A disagreement is what to file upstream.
4. **Don't pin tla-mc.** It is faster than tlx in the median (25× TLC against 13×) but not in total (1,160 s
   against tlx's 893 s on the 117 configs it read), and its
   verdicts matched TLC on every config it read. But three of the repositories' constructs
   stop it, and its exit codes differ for deadlock and liveness, which simee's script tests for.
   It is a useful second opinion where it reads the spec.

What would change this: a tlx result that differs from TLC on a spec in a repository; tlx slower than
TLC on a PR check (the 9 configs above: a cache for `~/.cache/tlx`, or `-interp`, are the first things to
try); or one release of either checker changing a count. Pin both the version and the jar, and rerun
`compare/run.sh run` on each bump.

## How tlala's plan changes

- **Steps 2 to 5 (config, evaluation, search, parity).** Writing a second checker for the same specs
  no longer earns its cost: tlx matches TLC on every spec we have. Replace them with: `tlala check`
  runs the pinned tlx (downloaded and checksum-verified, as `scripts/pinned-binary.sh` does for other
  tools) on a spec and config, and reports as TLC would. Step 5 becomes this comparison, run on each
  bump, with TLC as the reference instead of a goal. Use tlx's crates (`tlx-front`, `tlx-eval`, MIT)
  only if tlala needs an evaluator, and only after reading their API: they are 0.x and bump together.
  Not tested here.
- **Step 6, trace validation.** The most valuable change. A run's JSON lines can be turned into a
  `Trace.tla` module and a config (the TLA+ trace-validation method) and checked with the pinned
  checker, so tlala needs no evaluator of its own: it needs a log-to-TLA+ writer and the variable
  mapping. tlala's parser is what finds the spec's variables and tells which are mapped. Not tried
  here.
- **Step 7, tear models.** tear needs the enabled actions of a state. `tlx check -dump dot,actionlabels`
  writes the state graph with an action label on each edge (tried on mek's `JobLease`); for small
  specs that is enough to generate sequences, and for large ones a library call into tlx's crates
  would be needed. Test the graph route first.
- **Step 8, code-to-proof map.** Unchanged, except that "model-checked" now means "checked by the pinned
  tlx at this version".
- **Step 1 (parse), done:** stays: it names variables, operators and unsupported constructs without
  running a checker, which the three steps above use.
- **Step 9 (later: parallel search, symmetry, liveness):** tlx and tla-mc have these; drop it.

## What was not done or could not be verified

- `-compile` of tla-mc and the `tlx` installer script and `cargo binstall` were not run; the tools were
  built from crates.io source. tla-mc "compiled" is said to be much faster on large specs.
- Timings are one machine with 4 cores; both checkers' speed claims (6×, 8×) are for other hardware. Medians
  of three exist for the 106 configs under 30 s; the others are one run, and the `n` column of
  `results/baseline.tsv` says which.
- TLC 1.8.0 was run on 5 configs only, by hand; there is no result file for those runs (`results/*.tsv`
  hold TLC 1.7.4 only), so the counts below are not reproducible from the repository except by rerunning
  `compare.py run --tools tlc-1.8.0 --cfg ...`: `HoldLock.cfg` (786,830 distinct states, as 1.7.4) and 4 of the
  configs where 1.7.4 with several workers gave a longer counterexample (1.8.0 gave the shortest with 4
  workers and with 1: an improvement or luck, not known). Not on all 120.
- Liveness: 21 configs check a `PROPERTY`, and 15 mutants end in a temporal violation. Only the existence of the
  counterexample is compared, not its length.
- The mutants are chosen by hand or by a mechanical rule (a guard turned into TRUE where TLC accepts
  the result), not at random, and cover only the constructs these specs use.
- Open issues of both repositories were read on 2026-12-20; the GitHub API was rate-limited at times
  and the issue counts of tla-mc come from the issue list, not from a search of all labels.
- The issue also names everystate, tla-checker and tlaplusplus. They were not run: everystate and
  tla-checker were not read beyond the issue's table, and tlaplusplus is GPL-3.0, which rules out linking it.
