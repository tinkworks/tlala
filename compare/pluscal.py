#!/usr/bin/env python3
"""TLC 1.7.4's answers for the algorithms of tests/pluscal/, translated by its own `pcal.trans`.

    python3 -I compare/pluscal.py <tla2tools.jar>            write them to tests/pluscal/expected.tsv
    python3 -I compare/pluscal.py <tla2tools.jar> --check    say whether they are still what TLC says

Each config there (`Spec.cfg`, or `Spec.what.cfg` of the same module): TLC's exit code, its verdict, the states
generated and the distinct states of a pass, and the states of a counterexample. `cargo t` holds `tlala translate`
and `tlala check` to them, but for the length of a temporal property's counterexample. The modules as `pcal.trans` leaves
them go to tests/pluscal/translated/: `tlala check` must take each for the translation that it is.
"""

import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from difflib import unified_diff
from pathlib import Path

HERE = Path(__file__).resolve().parent
FOLDER = HERE.parent / "tests" / "pluscal"
TRANSLATED = FOLDER / "translated"
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
from compare import parse  # noqa: E402
from small import tlc  # noqa: E402


def translate(jar, spec):
    """The module as `pcal.trans` leaves it."""
    with tempfile.TemporaryDirectory() as d:
        shutil.copy(spec, d)
        said = subprocess.run(["java", "-cp", jar, "pcal.trans", "-nocfg", spec.name], cwd=d, capture_output=True, text=True)
        if "Translation completed." not in said.stdout:
            sys.exit(f"{spec.name}: {said.stdout}{said.stderr}")
        return Path(d, spec.name).read_text()


def answer(jar, cfg, translated):
    with tempfile.TemporaryDirectory() as d:
        for f in FOLDER.glob("*.tla"):
            shutil.copy(f, d)
        for name, text in translated.items():
            Path(d, name).write_text(text)
        shutil.copy(cfg, d)
        text, code = tlc(jar, cfg.name.split(".")[0] + ".tla", cfg.name, d)
    r = parse(text, code)
    verdict = r["verdict"]
    if verdict.startswith("error"):
        verdict = "assert" if "Failure of assertion" in text else "error"
    counts = [r.get("generated", ""), r.get("distinct", "")] if verdict == "pass" else ["", ""]
    return [cfg.name, code, verdict, *counts, r["trace"]]


def main():
    jar = str(Path(sys.argv[1]).resolve())
    # A config of MCName checks the algorithm of Name, which that module extends.
    specs = [f for f in sorted(FOLDER.glob("*.tla")) if "algorithm" in f.read_text()]
    with ThreadPoolExecutor(4) as pool:
        texts = pool.map(lambda f: translate(jar, f), specs)
        translated = {f.name: text for f, text in zip(specs, texts, strict=True)}
        answers = list(pool.map(lambda c: answer(jar, c, translated), sorted(FOLDER.glob("*.cfg"))))
    rows = [["config", "exit", "verdict", "generated", "distinct", "trace"], *answers]
    files = {TRANSLATED / name: text for name, text in translated.items()}
    files[FOLDER / "expected.tsv"] = "".join("\t".join(map(str, r)) + "\n" for r in rows)
    if "--check" not in sys.argv:
        TRANSLATED.mkdir(exist_ok=True)
        for file, now in files.items():
            file.write_text(now)
        return
    same = True
    for file, now in files.items():
        old = file.read_text() if file.exists() else ""
        same = same and old == now
        print("".join(unified_diff(old.splitlines(True), now.splitlines(True), "recorded", file.name, n=0)), end="")
    print("pluscal: TLC's answers are" + (" the recorded ones" if same else " not the recorded ones"))
    sys.exit(not same)


if __name__ == "__main__":
    main()
