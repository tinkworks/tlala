#!/usr/bin/env python3
"""Random specs with a `VIEW` on TLC 1.7.4 and tlala, by verdict, distinct states and the length of a counterexample.

    python3 -I compare/random_views.py <tla2tools.jar> <tlala> symmetry --seed 1 --count 150
    python3 -I compare/random_views.py <tla2tools.jar> <tlala> hidden --seed 1 --count 150
    python3 -I compare/random_views.py <tla2tools.jar> <tlala> followed --seed 1 --count 50

symmetry: with a `SYMMETRY`, and as many names as move the variables in TLC's order.
hidden: one that hides what `[]<>`, `<>[]`, `WF` and `SF` read.
followed: one that hides what `<>` and `~>` read.
tlala refuses a `VIEW` that makes one state of two, and elsewhere may not say anything else than TLC, nor than tlala without
the `VIEW`: TLC too passes properties that the spec breaks.

By hand: it needs Java. TLC fails to write some behaviors after it says that a property is violated: that counts as violated.
"""

import argparse
import random
import re
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
from small import tlc  # noqa: E402

VERDICTS = {0: "pass", 11: "deadlock", 12: "invariant", 13: "property"}


def symmetry(out, n, rng):
    for i in range(n):
        r = rng
        k = r.choice([2, 3])
        P = ["a", "b", "c"][:k]
        pool = r.sample(["x", "y", "z", "f", "s", "q9", "st", "pc", "owner", "n1", "big", "A91", "zz", "m0"], r.choice([1, 2, 3, 3]))
        kinds = {v: r.choice(["el", "el?", "set", "fun", "seq", "rec", "pairs", "int"]) for v in pool}
        if all(t == "int" for t in kinds.values()):
            kinds[pool[0]] = "set"

        def init(t):
            return {
                "el": r.choice(["\\in P"]),
                "el?": r.choice(["= None", "\\in P"]),
                "set": r.choice(["= {}", "\\in {{p} : p \\in P}"]),
                "fun": r.choice(["= [p \\in P |-> 0]", "\\in [P -> {0,1}]"]),
                "seq": "= <<>>",
                "rec": "\\in [o : P, k : {0}]",
                "pairs": "= {}",
                "int": "= 0",
            }[t]

        def upd(v, t, p):
            return r.choice(
                {
                    "el": [f"{p}", f"IF {v} = {p} THEN CHOOSE o \\in P : TRUE ELSE {p}"],
                    "el?": [p, "None"],
                    "set": [f"{v} \\cup {{{p}}}", f"{v} \\ {{{p}}}", "{}"],
                    "fun": [f"[{v} EXCEPT ![{p}] = 1 - @]", f"[{v} EXCEPT ![{p}] = 1]"],
                    "seq": [f"IF Len({v}) < 2 THEN Append({v}, {p}) ELSE <<>>", f"IF {v} = <<>> THEN <<{p}>> ELSE Tail({v})"],
                    "rec": [f"[{v} EXCEPT !.o = {p}]", f"[{v} EXCEPT !.k = 1 - @]"],
                    "pairs": [f"{v} \\cup {{<<{p}, {r.randint(0, 1)}>>}}", f"{v} \\ {{<<{p}, 0>>}}"],
                    "int": [f"({v} + 1) % 3", f"1 - ({v} % 2)"],
                }[t]
            )

        acts = []
        for a in range(r.choice([2, 3, 4])):
            c = []
            g = r.choice(pool)
            guard = {
                "el": f"{g} # p",
                "el?": f"{g} = None",
                "set": f"p \\notin {g}",
                "fun": f"{g}[p] = 0",
                "seq": f"Len({g}) < 2",
                "rec": f"{g}.o = p",
                "pairs": f"<<p, 1>> \\notin {g}",
                "int": f"{g} < 2",
            }[kinds[g]]
            if r.random() < 0.6:
                c.append(guard)
            ch = [v for v in pool if r.random() < 0.6] or [pool[0]]
            c += [f"{v}' = ({upd(v, kinds[v], r.choice(['p', 'p', 'q']))})" for v in ch] + (
                [f"UNCHANGED <<{', '.join(v for v in pool if v not in ch)}>>"] if len(ch) < len(pool) else []
            )
            acts.append(f"A{a}(p, q) == " + " /\\ ".join(c))

        def vw(v):
            t = kinds[v]
            return r.choice(
                {
                    "el": [v, v],
                    "el?": [v, f"{v} = None"],
                    "set": [v, f"Cardinality({v})"],
                    "fun": [v, f"{{p \\in P : {v}[p] = 1}}"],
                    "seq": [v, f"Len({v})"],
                    "rec": [v, f"{v}.o", f"{v}.k"],
                    "pairs": [v, f"{{t[1] : t \\in {v}}}"],
                    "int": [v, v],
                }[t]
            )

        vv = [vw(v) for v in pool if r.random() < 0.65] or [vw(pool[0])]
        pad = "".join(f"D{j} == {j}\n" for j in range(r.randint(0, 60)))
        g = r.choice(pool)
        inv = {
            "el": "TRUE",
            "el?": f"{g} # None",
            "set": f"Cardinality({g}) < 2",
            "fun": f"\\E p \\in P : {g}[p] = 0",
            "seq": f"Len({g}) < 2",
            "rec": f"{g}.k = 0",
            "pairs": f"Cardinality({g}) < 3",
            "int": f"{g} < 2",
        }[kinds[g]]
        # Python before 3.12 takes no backslash in the braces of an f-string.
        first = " /\\ ".join(v + " " + init(kinds[v]) for v in pool)
        step = " \\/ ".join(f"A{a}(p, q)" for a in range(len(acts)))
        actions = "\n".join(acts)
        (out / f"T{i}.tla").write_text(f"""---- MODULE T{i} ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS P, None
{pad}VARIABLES {", ".join(pool)}
Init == {first}
{actions}
Next == \\E p, q \\in P : {step}
View == <<{", ".join(vv)}>>
Perms == Permutations(P)
Inv == {inv}
====
""")
        (out / f"T{i}.cfg").write_text(
            f"CONSTANTS P = {{{', '.join(r.sample(P, k))}}}\nNone = None\nINIT Init\nNEXT Next\nVIEW View\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n"
            + ("INVARIANT Inv\n" if r.random() < 0.4 else "")
        )


def hidden(out, n, rng, along):
    for i in range(n):
        r = rng
        st = lambda: "(" + r.choice(["x = 0", "x = 1", "y = 0", "y = 1", "y = 2", "x # y", "x < y", "x + y = 2", "z", "~z", "z \\/ x = 1"]) + ")"
        ac = lambda: "(" + r.choice(["x' = 0", "y' = 1", "y' = 2", "x' # x", "y' > y", "z' # z", "x' = x", "y' = y /\\ x' # x", "z /\\ ~z'", "A0", "A1"]) + ")"
        v = lambda: r.choice(["vars", "vars", "x", "y", "z", "<<x, y>>"])

        def upd(u):
            if u == "z":
                return r.choice(["z' = ~z", "z' \\in BOOLEAN", "z' = (x = 1)", "z' = z"])
            o = {"x": "y", "y": "x"}[u]
            return r.choice(
                [f"{u}' = ({u} + 1) % 3", f"{u}' \\in 0..2", f"{u}' \\in {{2, 0}}", f"{u}' = {o} % 2", f"{u}' = {u}", f"{u}' = (IF z THEN 0 ELSE 1)"]
            )

        acts = [f"A{a} == " + " /\\ ".join(([st()] if r.random() < 0.6 else []) + [upd(u) for u in "xyz"]) for a in range(2)]
        if r.random() < 0.5:
            acts[0] = acts[0] + f" /\\ {st()}"
        fair = " /\\ ".join(
            r.choice([f"WF_{v()}(Next)", f"WF_{v()}(A0)", f"SF_{v()}(A1)", f"WF_{v()}(A1)", f"[]<><<{ac()}>>_{v()}"]) for _ in range(r.choice([0, 1, 1, 2]))
        )

        def prop():
            if along:
                return r.choice([f"<>({st()})", f"({st()}) ~> ({st()})", f"[](({st()}) => <>({st()}))", f"<>({st()}) \\/ []<>({st()})"])
            return r.choice(
                [
                    f"[]<>({st()})",
                    f"<>[]({st()})",
                    f"[]<><<{ac()}>>_{v()}",
                    f"<>[][{ac()}]_{v()}",
                    f"[]<>({st()}) \\/ <>[]({st()})",
                    f"([]<>({st()})) => ([]<>({st()}))",
                    f"WF_{v()}(A0)",
                    f"SF_{v()}(A1)",
                ]
            )

        view = r.choice(["x", "y", "<<x, y>>", "<<x, z>>", "<<y, z>>", "x + y", "x = y", "0", "<<x = 1, y>>"])
        ini = r.choice(["x = 0 /\\ y = 0 /\\ z = FALSE", "x \\in 0..1 /\\ y = 0 /\\ z \\in BOOLEAN", "x = 0 /\\ y \\in 0..2 /\\ z = TRUE"])
        ps = [prop() for _ in range(r.choice([1, 1, 2]))]
        fair = " /\\ " + fair if fair else ""
        (out / f"T{i}.tla").write_text(
            f"""---- MODULE T{i} ----
EXTENDS Naturals
VARIABLES x, y, z
vars == <<x, y, z>>
Init == {ini}
{chr(10).join(acts)}
Next == A0 \\/ A1
View == {view}
Spec == Init /\\ [][Next]_vars{fair}
"""
            + "".join(f"P{j} == {p}\n" for j, p in enumerate(ps))
            + "====\n"
        )
        (out / f"T{i}.cfg").write_text("SPECIFICATION Spec\nVIEW View\nCHECK_DEADLOCK FALSE\n" + "".join(f"PROPERTY P{j}\n" for j in range(len(ps))))


def said(text, code):
    verdict = VERDICTS.get(code, "error")
    if "Temporal properties were violated" in text:
        verdict = "property"
    found = re.search(r"([\d,]+) distinct states found", text) if verdict == "pass" else None
    whole = verdict != "error" and "Failed to recover" not in text
    states = len(re.findall(r"^State \d+", text, re.M))
    # TLC doesn't number a state that is initial.
    states += "is violated by the initial state" in text
    return verdict, found[1].replace(",", "") if found else "", states if whole else 0


def main():
    a = argparse.ArgumentParser()
    a.add_argument("jar")
    a.add_argument("tlala")
    a.add_argument("mode", choices=["symmetry", "hidden", "followed"])
    a.add_argument("--seed", type=int, default=1)
    a.add_argument("--count", type=int, default=100)
    a = a.parse_args()
    jar, tlala = str(Path(a.jar).resolve()), str(Path(a.tlala).resolve())
    wrong, count = 0, Counter()
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(4) as pool:
        out, rng = Path(d), random.Random(a.seed)
        if a.mode == "symmetry":
            symmetry(out, a.count, rng)
        else:
            hidden(out, a.count, rng, a.mode == "followed")

        def one(cfg):
            theirs = said(*tlc(jar, f"{cfg.stem}.tla", cfg.name, d))
            r = subprocess.run([tlala, "check", f"{cfg.stem}.tla"], cwd=d, capture_output=True, text=True)
            plain = None
            if a.mode != "symmetry":
                whole = cfg.with_suffix(".whole")
                whole.write_text(cfg.read_text().replace("VIEW View\n", ""))
                w = subprocess.run([tlala, "check", f"{cfg.stem}.tla", "--config", whole.name], cwd=d, capture_output=True, text=True)
                plain = said(w.stdout + w.stderr, w.returncode)
            return cfg, theirs, said(r.stdout + r.stderr, r.returncode), r.stdout + r.stderr, plain

        for cfg, theirs, ours, text, plain in pool.map(one, sorted(out.glob("*.cfg"))):
            refused = a.mode != "symmetry" and "can't be checked" in text
            same = theirs[:2] == ours[:2] and (theirs[2] == ours[2] or theirs[0] == "property")
            same = same and plain in (None, ours)
            count[theirs[0], "refused" if refused else ours[0]] += 1
            if not same and not refused:
                wrong += 1
                print(f"{theirs} {ours}, without the VIEW {plain}\n{cfg.with_suffix('.tla').read_text()}{cfg.read_text()}")
    print(dict(count), f"{wrong} differ")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
