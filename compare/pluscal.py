#!/usr/bin/env python3
"""TLC 1.7.4's answers for the algorithms of tests/pluscal/, translated by its own `pcal.trans`.

    python3 -I compare/pluscal.py <tla2tools.jar>            write them to tests/pluscal/expected.tsv
    python3 -I compare/pluscal.py <tla2tools.jar> --check    say whether they are still what TLC says

Each config there (`Spec.cfg`, or `Spec.what.cfg` of the same module): TLC's exit code, its verdict, the states
generated and the distinct states of a pass, and the states of a counterexample. `cargo t` holds `tlala translate`
and `tlala check` to them, but for the length of a temporal property's counterexample.
"""

import shutil
import subprocess
import sys
import tempfile
from difflib import unified_diff
from pathlib import Path

HERE = Path(__file__).resolve().parent
FOLDER = HERE.parent / "tests" / "pluscal"
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
from compare import parse  # noqa: E402
from small import tlc  # noqa: E402


def answer(jar, cfg):
    with tempfile.TemporaryDirectory() as d:
        for f in FOLDER.glob("*.tla"):
            shutil.copy(f, d)
        shutil.copy(cfg, d)
        spec = cfg.name.split(".")[0] + ".tla"
        # A config of MCName checks the algorithm of Name, which that module extends.
        algorithm = spec.removeprefix("MC")
        said = subprocess.run(["java", "-cp", jar, "pcal.trans", "-nocfg", algorithm], cwd=d, capture_output=True, text=True)
        if "Translation completed." not in said.stdout:
            sys.exit(f"{algorithm}: {said.stdout}{said.stderr}")
        text, code = tlc(jar, spec, cfg.name, d)
    r = parse(text, code)
    verdict = r["verdict"]
    if verdict.startswith("error"):
        verdict = "assert" if "Failure of assertion" in text else "error"
    counts = [r.get("generated", ""), r.get("distinct", "")] if verdict == "pass" else ["", ""]
    return [cfg.name, code, verdict, *counts, r["trace"]]


def main():
    jar = str(Path(sys.argv[1]).resolve())
    rows = [["config", "exit", "verdict", "generated", "distinct", "trace"]]
    rows += [answer(jar, c) for c in sorted(FOLDER.glob("*.cfg"))]
    now = "".join("\t".join(map(str, r)) + "\n" for r in rows)
    expected = FOLDER / "expected.tsv"
    if "--check" not in sys.argv:
        expected.write_text(now)
        return
    old = expected.read_text()
    print("".join(unified_diff(old.splitlines(True), now.splitlines(True), "recorded", expected.name, n=0)), end="")
    print("pluscal: TLC's answers are" + (" the recorded ones" if old == now else " not the recorded ones"))
    sys.exit(old != now)


if __name__ == "__main__":
    main()
