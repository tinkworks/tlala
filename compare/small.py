#!/usr/bin/env python3
"""TLC 1.7.4's answers for the small specs that `cargo t` holds tlala to.

    python3 -I compare/small.py <tla2tools.jar>            write them
    python3 -I compare/small.py <tla2tools.jar> --check    say whether they are still what TLC says
    python3 -I compare/small.py <a newer jar> --newer      write those of tests/checks/newer/

tests/checks/newer/ has what TLC 1.7.4 can't check. Its answers are of the TLC that its tlc.txt names: upstream replaces
the file of its 1.8.0 release with each change. More jars go with it after a `:`, like that of the CommunityModules and those
of its `lib` folder, which `Json`, `Statistics` and `SVG` need.
tests/checks/newer/values.tsv: expressions with modules that read, write or run something or that only Java works out, each
in an empty folder, with the value as `ToString` has it in a string. tests/checks/newer/writes/expected.tsv: for each config
there the exit code, and every file that the check leaves in its folder, with its text or bytes as Python writes them.

tests/checks/values.tsv: an expression, a tab, and its value as TLC's `ToString` writes it, which is
TLA+ too, or `error`. `m1` and `m2` are model values.
tests/checks/names.tsv: small modules, and whether TLC takes one (`ok`) or refuses a name in it (`refused`).
tests/checks/levels.tsv: the same, for names that aren't known, numbers of arguments, and levels.
tests/checks/expected.tsv and tests/specs/expected.tsv: each config there (`Spec.cfg`, or `Spec.what.cfg`
of the same module), TLC's exit code, its verdict, the distinct states of a pass and the states of a counterexample. One worker, so that
a counterexample is a shortest one. To add a case, add a line with the expression alone, or a config.
tests/checks/simulate.tsv: a config, how many random behaviors `-simulate` looks at for each worker, `-depth`, `-seed`, the workers, and
what TLC says: its exit code, its verdict, the states of the behavior it shows, and the states it generated in a pass. TLC leaves out of a behavior a step
that changes nothing, and goes on counting after an error. To add a case, add a line with the first five.
tests/checks/reports/: what TLC says with the options that say more than the answer, for the configs that have a line there. To add
a case, add a line with the config alone.
  coverage.tsv (`-coverage`): for each action the line and column of its definition, or of the part of it that it is, how often it was taken
  and how many new states it found. Line 0 has the initial states. What TLC says of an instance's actions isn't there: it has the place of
  the `INSTANCE` for them.
  graphs.tsv (`-dump dot,actionlabels`): each step with its action and the states before and after it, and each initial state.
  continue.tsv (`-continue`): the exit code, and what is violated with the length of the behavior that shows it, one after the other.
  difftrace.tsv (`-difftrace`): the variables that are shown of each state of the counterexample.
"""

import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from difflib import unified_diff
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKS = HERE.parent / "tests" / "checks"
SPECS = HERE.parent / "tests" / "specs"
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
from compare import parse  # noqa: E402
from random_levels import sany  # noqa: E402
from random_specs import Run  # noqa: E402

LEVELS = """---- MODULE T ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT C, K(_)
VARIABLE x, y
{}
Init == x = 0 /\\ y = 0
Next == UNCHANGED <<x, y>>
====
"""
NEWER = """---- MODULE T ----
EXTENDS Integers, Sequences, FiniteSets, TLC, Json, CSV, IOUtils, SVG, Statistics, CBOR
CONSTANT m1
ASSUME PrintT("=" \\o ToString({}))
====
"""
NAMES_CONFIG = "INIT Init\nNEXT Next\n"


def tlc(jar, spec, cfg, cwd, more=(), workers=1):
    with tempfile.TemporaryDirectory() as meta:
        # TLC unpacks its modules into the temporary folder: runs at the same time must not share one.
        cmd = ["java", "-XX:+UseSerialGC", "-XX:TieredStopAtLevel=1", f"-Djava.io.tmpdir={meta}"]
        # A newer TLC checks `\cdot` only with this.
        cmd += ["-Dtlc2.tool.impl.Tool.cdot=true", "-cp", jar]
        # TLC picks a hash at random for each run, and with it the loop it shows for a temporal property.
        cmd += ["tlc2.TLC", "-workers", str(workers), "-fp", "0"]
        r = subprocess.run(cmd + [*more, "-metadir", meta, "-config", str(cfg), str(spec)], cwd=cwd, capture_output=True, text=True)
    return r.stdout + r.stderr, r.returncode


def values(run, exprs):
    # A JVM of its own: TLC writes the fields of a record in the order in which it first met their names.
    run.fresh()
    said = []
    for i in range(0, len(exprs), 50):
        said += run.tlc_values(exprs[i : i + 50])
    wrong = [e for e, (v, _) in zip(exprs, said) if v in ("syntax", "slow")]
    if wrong:
        sys.exit(f"TLC can't read {wrong[0]}")
    return [re.sub(r"\\(.)", r"\1", v) for v, _ in said]


def names(jar, row):
    """Whether TLC takes a module of names.tsv."""
    extends, units = row
    units = units.replace(" ;; ", "\n")
    with tempfile.TemporaryDirectory() as d:
        for f in CHECKS.glob("Names*.tla"):
            shutil.copy(f, d)
        text = f"EXTENDS {extends}\nVARIABLE x\n{units}\nInit == x = 0\nNext == x' = x\n"
        Path(d, "T.tla").write_text(f"---- MODULE T ----\n{text}====\n")
        Path(d, "T.cfg").write_text(NAMES_CONFIG)
        text, code = tlc(jar, "T.tla", "T.cfg", d)
    if code not in (0, 150):
        sys.exit(text)
    return "refused" if code else "ok"


def levels(jar, rows):
    """Whether SANY, which reads specs for TLC, takes each of the modules of levels.tsv."""
    paths = []
    with tempfile.TemporaryDirectory() as d:
        for i, units in enumerate(rows):
            folder = Path(d, str(i))
            folder.mkdir()
            for f in CHECKS.glob("Levels*.tla"):
                shutil.copy(f, folder)
            text = LEVELS.format(units.replace(" ;; ", "\n"))
            Path(folder, "T.tla").write_text(text)
            paths.append(str(folder / "T.tla"))
        said = sany(jar, paths)
    odd = [r for r, (stage, _) in zip(rows, said) if stage not in ("ok", "Semantic")]
    if odd:
        sys.exit(f"SANY can't read {odd[0]}")
    return ["ok" if stage == "ok" else "refused" for stage, _ in said]


def answer(jar, cfg, more=()):
    text, code = tlc(jar, cfg.name.split(".")[0] + ".tla", cfg.name, cfg.parent, more)
    r = parse(text, code)
    if r["verdict"].startswith("error"):
        # TLC names an action property of an instance by its place in the text.
        r["verdict"] = "action property" if "Error: Action property " in text else "error"
    if re.search(r"Property .* is violated by the initial state", text):
        r["verdict"] = "property at once"
    if re.search(r"Postcondition .* is false", text) and code == 10:
        r["verdict"] = "postcondition"
    # TLC doesn't number a state that is initial.
    if "is violated by the initial state" in text:
        r["trace"] = 1
    return [cfg.name, code, r["verdict"], r.get("distinct", "") if r["verdict"] == "pass" else "", r["trace"]]


def simulated(jar, row):
    """What TLC says of the random behaviors that a line of simulate.tsv asks for."""
    config, behaviors, depth, seed, workers = row
    cfg = (CHECKS / config).resolve()
    more = ["-simulate", f"num={behaviors}", "-depth", depth, "-seed", seed]
    # TLC now and then ends before it has said how many states there were.
    for _ in range(10):
        text, code = tlc(jar, cfg.name.split(".")[0] + ".tla", cfg.name, cfg.parent, more, workers)
        generated = re.search(r"Progress: (\d+) states checked", text)
        if code or generated:
            break
    else:
        sys.exit(f"TLC doesn't say how many states it generated for {config}")
    r = parse(text, code)
    if code == 0:
        return [*row, code, "pass", 0, generated[1]]
    if r["verdict"].startswith("error"):
        sys.exit(f"{config} is no simulation: {text}")
    # TLC doesn't number a state that is initial.
    return [*row, code, r["verdict"], 1 if "violated by the initial state" in text else r["trace"], ""]


def state(text):
    """The variables of a state as TLC writes it, in the order of their names, on one line."""
    parts = re.split(r"\n(?=/\\ )", text.strip())
    parts = [re.sub(r"\s+", " ", p.removeprefix("/\\ ")) for p in parts]
    return " /\\ ".join(sorted(re.sub(r"<< >>", "<<>>", p) for p in parts))


def reported(jar, cfg, more):
    text, code = tlc(jar, cfg.name.split(".")[0] + ".tla", cfg.name, cfg.parent, more)
    if "Starting..." not in text or "threw an unexpected exception" in text:
        sys.exit(f"TLC doesn't check {cfg.name}: {text}")
    return text, code


def coverage(jar, cfg):
    text, _ = reported(jar, cfg, ["-coverage", "1"])
    found = {}
    spot = r"^<\S+ line (\d+), col (\d+) to line .* of module \w+(?: \((\d+) (\d+) \d+ \d+\))?>: (\d+):(\d+)$"
    for i, m in enumerate(re.finditer(spot, text, re.M)):
        # The first is `Init`.
        place = (0, 0) if i == 0 else (int(m[3] or m[1]), int(m[4] or m[2]))
        found[place] = (int(m[6]), int(m[5]))
    return [[cfg.name, *place, *counts] for place, counts in sorted(found.items())]


def graph(jar, cfg):
    with tempfile.TemporaryDirectory() as d:
        reported(jar, cfg, ["-dump", "dot,actionlabels", f"{d}/states"])
        dot = Path(d, "states.dot").read_text()
    label = r'"((?:[^"\\]|\\.)*)"'
    states, rows = {}, set()
    for m in re.finditer(rf"^(-?\d+) \[label={label}(,style = filled)?\];?$", dot, re.M):
        shown = re.sub(r"\\(.)", lambda e: "\n" if e[1] == "n" else e[1], m[2])
        states[m[1]] = state(shown)
        if m[3]:
            rows.add(("", "", states[m[1]]))
    for m in re.finditer(rf"^(-?\d+) -> (-?\d+) \[label={label}", dot, re.M):
        rows.add((states[m[1]], m[3], states[m[2]]))
    return [[cfg.name, *row] for row in sorted(rows)]


def goes_on(jar, cfg):
    text, code = reported(jar, cfg, ["-continue"])
    found = []
    for part in re.split(r"^Error: (?=Invariant|Action property|Property|Deadlock|Temporal)", text, flags=re.M)[1:]:
        name = re.match(r"(?:Invariant|Action property|Property) (\S+) is", part)
        name = name[1] if name else part.split()[0]
        found.append(f"{name} {max(1, len(re.findall(r'^State [0-9]+:', part, re.M)))}")
    return [[cfg.name, code, ", ".join(found)]]


def changes(jar, cfg):
    text, _ = reported(jar, cfg, ["-difftrace"])
    shown = re.findall(r"^State \d+: <.*>\n((?:.+\n)*)", text, re.M)
    names = [" ".join(sorted(re.findall(r"^(?:/\\ )?(\w+) = ", s, re.M))) for s in shown]
    return [[cfg.name, "; ".join(names)]]


REPORTS = {
    "coverage.tsv": (coverage, "config\tline\tcolumn\ttaken\tnew"),
    "graphs.tsv": (graph, "config\tfrom\taction\tto"),
    "continue.tsv": (goes_on, "config\texit\tviolated"),
    "difftrace.tsv": (changes, "config\tshown"),
}


def reports(jar, pool):
    """The files of tests/checks/reports/."""
    files = {}
    for name, (ask, head) in REPORTS.items():
        path = CHECKS / "reports" / name
        configs = dict.fromkeys(ln.split("\t")[0] for ln in path.read_text().splitlines()[1:])
        folder = {c: next(f for f in (CHECKS, SPECS) if (f / c).exists()) for c in configs}
        said = pool.map(lambda c, ask=ask: ask(jar, folder[c] / c), configs)
        files[path] = "".join(f"{ln}\n" for ln in [head, *("\t".join(map(str, r)) for rows in said for r in rows)])
    return files


def table(rows):
    rows = [["config", "exit", "verdict", "distinct", "trace"], *rows]
    return "".join("\t".join(map(str, r)) + "\n" for r in rows)


def again(row, recorded, ask):
    """`row`, or `recorded` if TLC says that when it is asked again, alone.

    On a busy machine a counterexample of a temporal property now and then has another length: TLC looks for one while it
    still searches too, it seems at a moment that depends on the clock. Nothing else may differ."""
    row = list(map(str, row))
    for _ in range(3):
        if row == recorded or row[2] != "temporal property" or row[:4] != recorded[:4]:
            break
        row = list(map(str, ask()))
    return row


def newer_value(jar, expr):
    with tempfile.TemporaryDirectory() as d:
        for f in (CHECKS / "newer").glob("*.tla"):
            shutil.copy(f, d)
        Path(d, "T.tla").write_text(NEWER.format(expr), encoding="utf-8")
        Path(d, "T.cfg").write_text("CONSTANT m1 = m1\n")
        text, code = tlc(jar, "T.tla", "T.cfg", d, ["-noGenerateSpecTE"])
    said = re.search(r'^"=(.*)"$', text, re.M)
    if "Parsing or semantic analysis failed" in text or (code == 0) != bool(said):
        sys.exit(f"TLC can't read {expr}: {text}")
    return said[1] if said else "error"


def writes(jar, cfg):
    """TLC's exit code, and the files that it leaves."""
    with tempfile.TemporaryDirectory() as d:
        for f in [*(CHECKS / "newer").glob("*.tla"), cfg.with_name("Writes.tla"), cfg]:
            shutil.copy(f, d)
        given = set(Path(d).iterdir())
        text, code = tlc(jar, "Writes.tla", cfg.name, d, ["-noGenerateSpecTE"])
        files = [f for f in sorted(Path(d).rglob("*")) if f.is_file() and f not in given]
        rows = [[cfg.name, code, f.relative_to(d).as_posix(), repr(f.read_bytes())[2:-1]] for f in files]
    if not rows:
        sys.exit(f"{cfg.name} leaves no file: {text}")
    return rows


def newer(jar):
    folder = CHECKS / "newer"
    lines = (folder / "values.tsv").read_text(encoding="utf-8").splitlines()
    exprs = [ln.split("\t")[0] for ln in lines if not ln.startswith("# ")]
    about = [ln for ln in lines if ln.startswith("# ")]
    with ThreadPoolExecutor(4) as pool:
        found = list(pool.map(lambda e: newer_value(jar, e), exprs))
        left = list(pool.map(lambda c: writes(jar, c), sorted((folder / "writes").glob("*.cfg"))))
    text = "\n".join(about + [f"{e}\t{v}" for e, v in zip(exprs, found)]) + "\n"
    (folder / "values.tsv").write_text(text, encoding="utf-8")
    rows = [["config", "exit", "file", "contents"], *(r for rows in left for r in rows)]
    (folder / "writes" / "expected.tsv").write_text("".join("\t".join(map(str, r)) + "\n" for r in rows))
    more = ["-noGenerateSpecTE"]
    with ThreadPoolExecutor(4) as pool:
        rows = list(pool.map(lambda c: answer(jar, c, more), sorted(folder.glob("*.cfg"))))
    (folder / "expected.tsv").write_text(table(rows))
    said, _ = tlc(jar, "none.tla", "none.cfg", folder)
    (folder / "tlc.txt").write_text(re.search(r"TLC2 Version .*", said)[0] + "\n")


def main():
    jar = ":".join(str(Path(j).resolve()) for j in sys.argv[1].split(":"))
    if "--newer" in sys.argv:
        return newer(jar)
    old = (CHECKS / "values.tsv").read_text()
    exprs = [ln.split("\t")[0] for ln in old.splitlines() if ln and not ln.startswith("# ")]
    comments = [ln for ln in old.splitlines() if ln.startswith("# ")]
    lines = (CHECKS / "names.tsv").read_text().splitlines()
    modules = [tuple(ln.split("\t")[:2]) for ln in lines if not ln.startswith("# ")]
    about = [ln for ln in lines if ln.startswith("# ")]
    lines = (CHECKS / "levels.tsv").read_text().splitlines()
    units = [ln.split("\t")[0] for ln in lines if not ln.startswith("# ")]
    about_levels = [ln for ln in lines if ln.startswith("# ")]
    configs = sorted(CHECKS.glob("*.cfg")) + sorted(SPECS.glob("*.cfg"))
    simulations = (CHECKS / "simulate.tsv").read_text().splitlines()
    run = Run(jar, None)
    with ThreadPoolExecutor(6) as pool:
        refused = pool.submit(levels, jar, units)
        answers = pool.map(lambda c: answer(jar, c), configs)
        shares = [exprs[i::3] for i in range(3)]
        found = list(pool.map(lambda e: dict(zip(e, values(run, e))), shares))
        behaviors = list(pool.map(lambda ln: simulated(jar, ln.split("\t")[:5]), simulations[1:]))
        answers = list(zip(configs, answers))
        taken = list(pool.map(lambda m: names(jar, m), modules))
        files = reports(jar, pool)
    by = {k: v for f in found for k, v in f.items()}
    new = "\n".join(comments + [f"{e}\t{by[e]}" for e in exprs]) + "\n"
    files[CHECKS / "values.tsv"] = new
    files[CHECKS / "names.tsv"] = "\n".join(about + ["\t".join([*m, t]) for m, t in zip(modules, taken)]) + "\n"
    rows = [f"{u}\t{a}" for u, a in zip(units, refused.result())]
    files[CHECKS / "levels.tsv"] = "\n".join(about_levels + rows) + "\n"
    files[CHECKS / "simulate.tsv"] = "".join("\t".join(map(str, r)) + "\n" for r in [simulations[0].split("\t"), *behaviors])
    if "--check" in sys.argv:
        old = {f: dict((ln.split("\t")[0], ln.split("\t")) for ln in (f / "expected.tsv").read_text().splitlines()) for f in (CHECKS, SPECS)}
        answers = [(c, again(a, old[c.parent].get(c.name, []), lambda c=c: answer(jar, c))) for c, a in answers]
    for folder in (CHECKS, SPECS):
        files[folder / "expected.tsv"] = table(a for c, a in answers if c.parent == folder)
    if "--check" in sys.argv:
        wrong = [str(f) for f, now in files.items() if f.read_text() != now]
        for f, now in files.items():
            print("".join(ln for ln in unified_diff(f.read_text().splitlines(True), now.splitlines(True), "recorded", f.name, n=0)), end="")
        print("small: TLC's answers are" + (" not the recorded ones: " + ", ".join(wrong) if wrong else " the recorded ones"))
        sys.exit(1 if wrong else 0)
    for f, now in files.items():
        f.write_text(now)


if __name__ == "__main__":
    main()
