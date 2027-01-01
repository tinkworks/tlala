#!/usr/bin/env python3
"""Random modules that both extend and instance one with a nested module, on TLC 1.7.4 and tlala, by the values that they read.

    python3 -I compare/random_extends.py <tla2tools.jar> <tlala> [<another tlala>] --seed 1 --count 200 --keep <dir>

`--jobs` specs are checked at a time, 2 unless it says otherwise, each by one single-threaded process at a time: so that
many cores are what a run uses.

Definitions of a module without constants, nested in one with a constant or a variable, are read by name, through copies that
named, unnamed, `LET` and parameterized instances make, by modules that also extend that module. Others read what no instance
on the way gives a value: where TLC evaluates that it fails, and so must tlala, and where it doesn't, neither may.

tlala is wrong in some of these (#301), so with another build, say that of `main`, what matters is where that one has TLC's
value and this one doesn't: then it ends with exit code 1, as it does for any wrong value without another build.

By hand: it needs Java.
"""

import argparse
import os
import random
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
from random_scopes import items, module  # noqa: E402
from small import tlc  # noqa: E402


def cfg(consts):
    return "INIT Init\nNEXT Next\n" + "".join(f"CONSTANT {k} = {v}\n" for k, v in consts.items()) + "INVARIANT Kept\n"


def spec(r, extends, units, init, show):
    """The module `T`, which prints `show`: with its variable `x` too, or without one."""
    state = [a.split(" = ")[0] for a in init]
    both = " /\\ ".join(init)
    shown = ", ".join(show + (["x"] if r.random() < 0.5 else []))
    return module("T", [
        f"EXTENDS {', '.join(extends)}",
        *units,
        f"Init == {both}",
        f"Next == UNCHANGED <<{', '.join(state)}>>",
        f'Kept == PrintT(<<"V", {shown}, "E">>)',
    ])


def instanced(r):
    """A chain of modules, each of which extends or instances the one before, or does both."""
    files = {}
    base_own = r.random() < 0.7
    if not base_own:
        files["A0"] = module("A0", ["CONSTANT c"])
    inner = ["P == c", "Q == <<c, P>>", "R(a) == <<a, c, P>>", "S(a) == P", "T0(a) == P", "W0 == c", "K0 == W0"]
    deep_names = []
    if r.random() < 0.3:
        deep = module("O", ["W == c", "V(a) == <<a, W>>"]).rstrip()
        inner = [deep, r.choice(["INSTANCE O", "INSTANCE O", "J == INSTANCE O"])] + inner
        if inner[1].startswith("J"):
            inner.append("K == J!W")
            deep_names = ["K"]
        else:
            inner.append("K == <<W, V(2)>>")
            deep_names = ["K", "W", "V(0)"]
    how = r.choice(["INSTANCE N", "INSTANCE N", "INSTANCE N", "I == INSTANCE N"])
    body = ["CONSTANT c" if base_own else "EXTENDS A0", module("N", inner).rstrip(), how]
    named = how.startswith("I ")
    got = [f"I!{n}" for n in ["P", "Q", "R(0)", "T0(0)", "K0"]] if named else ["P", "Q", "R(0)", "S(0)", "T0(0)", "K0", *deep_names]
    if named:
        body += ["D == I!P", "E == <<c, I!Q>>"]
        got += ["D", "E"]
    elif r.random() < 0.6:
        body += ["D == P", "E == <<c, Q>>", "G(a) == <<a, R(a)>>"]
        got += ["D", "E", "G(3)"]
    files["A"] = module("A", body)
    prev, params, names = "A", ["c"], got
    consts = {"c": 1}

    def maybe_nested(instance):
        """The `INSTANCE` as it is, or in a nested module that declares nothing and that the module instances."""
        if r.random() < 0.6:
            return [instance]
        return [module("V", [instance]).rstrip(), "INSTANCE V"]

    for k, mod in enumerate(["B", "C"][: r.choice([0, 1, 1, 2, 2])]):
        d = f"d{k}"
        if r.random() < 0.6:
            bindings = ", ".join(f"{p} <- {r.choice(params + [d, str(5 + k), '27'])}" for p in params)
            mine = [f"M{k}!{n}" for n in names]
            units = [f"EXTENDS {prev}", f"CONSTANT {d}", f"M{k} == INSTANCE {prev} WITH {bindings}",
                     f"U{k} == <<{', '.join(r.sample(mine, min(3, len(mine))))}>>"]
            through = [n for n in mine if n.endswith("!K0")][:1]  # a copy that reads only through another definition
            names = r.sample(names, min(2, len(names))) + r.sample(mine, min(2, len(mine))) + through + [f"U{k}"]
            params = [*params, d]
        else:
            kind = r.choice(["extends", "unnamed", "unnamed", "unnamed", "named"])
            if kind == "extends":
                units = [f"EXTENDS {prev}"]
            else:
                sees = r.random() < 0.25 and not base_own
                units = (["EXTENDS A0"] if sees else []) + [f"CONSTANT {d}"]
                visible = [d] + (["c"] if sees else [])
                bindings = ", ".join(f"{p} <- {r.choice(visible + [str(5 + k)])}" for p in params)
                if kind == "unnamed":
                    units += maybe_nested(f"INSTANCE {prev} WITH {bindings}")
                else:
                    units.append(f"M{k} == INSTANCE {prev} WITH {bindings}")
                    names = [f"M{k}!{n}" for n in names]
                params = [d] + (["c"] if sees else [])
            if r.random() < 0.35:
                units.append(f"U{k} == <<{', '.join(r.sample(names, min(2, len(names))))}>>")
                names = [*names, f"U{k}"]
        files[mod] = module(mod, units)
        prev = mod

    extends = ["TLC", "Naturals", "A" if base_own else r.choice(["A", "A0"])]
    over = prev != "A" and r.random() < 0.5
    if over:
        extends.append(prev)
    t = ["VARIABLE x"]
    declared = [] if over else [p for p in params if p != "c"]
    if declared:
        t.append("CONSTANT " + ", ".join(declared))
    consts.update({p: 4 for p in params if p != "c"})
    reads = []

    def bindings(value):
        return ", ".join(f"{p} <- {value if p != 'c' else r.choice([value, 'c'])}" for p in params)

    for at in range(r.choice([1, 1, 2, 3])):
        way = r.choice(["named", "named", "let", "own", "param", "named" if reads else "unnamed"])
        some = r.sample(names, min(3, len(names)))
        if over and r.random() < 0.6:
            reads += some + [n for n in names if n.endswith("!K0") and r.random() < 0.5]
            continue
        if way == "own":
            if extends[2] == "A":
                reads += [n for n in got if r.random() < 0.4] or [got[0]]
            continue
        value = r.choice(["29", "c", "c + 20", "x", "29"])
        if way == "unnamed" and prev == "A":
            way = "named"
        if way == "named":
            t.append(f"Z{at} == INSTANCE {prev} WITH {bindings(value)}")
            found = [f"Z{at}!{n}" for n in some]
        elif way == "param":
            t.append(f"Y{at}(p) == INSTANCE {prev} WITH {bindings('p')}")
            found = [f"Y{at}({30 + at})!{n}" for n in some]
        elif way == "let":
            t.append(f"L{at} == LET L == INSTANCE {prev} WITH {bindings(value)} IN <<{', '.join('L!' + n for n in some)}>>")
            found = [f"L{at}"]
        else:
            continue
        shape = r.choice(["plain", "def", "arg"])
        if shape == "def":
            t.append(f"T{at} == <<{', '.join(found)}>>")
            found = [f"T{at}"]
        elif shape == "arg":
            t.append(f"F{at}(a) == <<a, {', '.join(found)}>>")
            found = [f"F{at}(0)"]
        reads += found
    files["T"] = spec(r, extends, t, ["x = 2"], reads or ["c"])
    return files, cfg(consts)


def copied(r):
    """A copy of a definition that names no constant itself, and reads one through another that the spec has by `EXTENDS`."""
    defs = ["W == c", "K == W", "J == <<K, 1>>", "Q == <<c, W>>", "R(a) == W", "E == c"]
    inner = defs[:2] + r.sample(defs[2:], r.randint(0, 4))
    way = r.choice(["unnamed", "unnamed", "nested", "extends", "let", "none"])
    # The spec extends the module that the `LET` instances too, and that has `B` by way of a nested module (#301).
    outer = way == "let" and r.random() < 0.5
    how = "I == INSTANCE N" if outer else r.choice(["INSTANCE N", "INSTANCE N", "I == INSTANCE N"])
    through = "I!" if how.startswith("I ") else ""
    have = [through + ("R(0)" if d.startswith("R(") else d.split(" ")[0]) for d in inner]
    files = {"A": module("A", ["CONSTANT c", module("N", inner).rstrip(), how])}
    consts = {"c": 1}
    value = "d0" if outer else r.choice(["27", "27", "d0"])
    b = ["EXTENDS A"] + (["CONSTANT d0"] if value == "d0" else []) + [f"M0 == INSTANCE A WITH c <- {value}"]
    if r.random() < 0.3:
        b.append(f"U0 == <<{', '.join('M0!' + n for n in r.sample(have, 2))}>>")
    files["B"] = module("B", b)
    extends, units = ["TLC", "Naturals"], []
    if r.random() < 0.8 and not outer:
        extends.append("A")
    given = ", ".join(["c <- d1"] + (["d0 <- d1"] if value == "d0" else []))
    if way == "none":
        extends.append("B")
        consts.update({"d0": 4} if value == "d0" else {})
    elif way == "extends":
        files["C"] = module("C", ["EXTENDS B", "CONSTANT d1", "M1 == INSTANCE B WITH " + given])
        extends.append("C")
        consts.update({"d1": 5, **({"d0": 4} if value == "d0" else {})})
    else:
        instance = f"INSTANCE B WITH {given}"
        c = [module("V", [instance]).rstrip(), "INSTANCE V"] if way == "nested" or outer else [instance]
        files["C"] = module("C", ["CONSTANT d1", *c])
        consts["d1"] = 5
        if way == "let":
            picked = r.sample(have, 2)
            if outer:
                files["C"] = module("C", ["CONSTANT d1", *c, f"U1 == <<{', '.join('M0!' + n for n in picked)}>>"])
                extends.append("C")
                units.append("LZ == LET L == INSTANCE C WITH d1 <- 29 IN L!U1")
            else:
                units.append("LZ == LET L == INSTANCE C WITH d1 <- 29 IN <<" + ", ".join("L!M0!" + n for n in picked) + ">>")
        else:
            extends.append("C")
    show = ["LZ"] if way == "let" else [f"M0!{n}" for n in r.sample(have, r.choice([1, 1, 2]))]
    if way == "extends" and r.random() < 0.5:
        show.append(f"M1!M0!{r.choice(have)}")
    files["T"] = spec(r, extends, ["VARIABLE x", *units], ["x = 2"], show)
    return files, cfg(consts)


def unread(n):
    """What names `n` and may not evaluate that."""
    return [f"IF FALSE THEN {n} ELSE 1", f"CASE FALSE -> {n} [] OTHER -> 2", f"FALSE /\\ {n} = 1", f"\\A y \\in {{}} : {n} = y",
            f"{{{n} : y \\in {{}}}}", f"[y \\in {{}} |-> {n}]", f"LET z == {n} IN 1", f"IF TRUE THEN 3 ELSE {n}"]


def unbound(r):
    """A nested definition that a second module reads, where nothing may bind what it reads."""
    var = r.random() < 0.25
    n, decl = ("v", "VARIABLE v") if var else ("c", "CONSTANT c")
    kw = "VARIABLE" if var else "CONSTANT"
    inner = [f"P == {n}", f"Q == <<{n}, P>>", "R(a) == P", f"F(a) == IF a THEN {n} ELSE 0", "H(a) == 5",
             f"U1 == {r.choice(unread(n))}", f"U2 == {r.choice(unread(n))}", "U3 == F(FALSE)", f"U4 == H({n})"]
    if r.random() < 0.5:
        inner = inner[:1] + r.sample(inner[1:3], r.choice([1, 2])) + ([inner[3]] if r.random() < 0.2 else [])
    have = [d.split("(")[0].split(" ")[0] for d in inner]
    mods = {"A": [decl, module("N", inner).rstrip(), "INSTANCE N"]}
    reads = [x for x in ["P", "Q", "R(0)", "U1", "U2", "U3", "U4"] if x.split("(")[0] in have]
    some = lambda k: r.sample(reads, min(k, len(reads)))
    consts, files, second = {}, {}, []
    nest = r.random() < 0.25  # the whole chain is nested in a file that the spec extends
    shape = r.choice(["plain", "plain", "ext"])
    own = r.choice([None, None, "VARIABLE", "CONSTANT"])
    t, init, extends, line = ["VARIABLE x"], ["x = 2"], ["TLC", "Naturals"], None
    if shape == "plain":
        mods["B"] = [f"{kw} d", f"INSTANCE A WITH {n} <- d"]
        value = "29" if nest else r.choice(["29", "x"])
        way = r.choice(["named", "named", "let", "extends", "nested"])
        if nest and way == "extends":
            way = "named"
        picked = some(r.choice([1, 1, 2, 3]))
        show = [f"Z!{p}" for p in picked]
        if way == "named":
            line = f"Z == INSTANCE B WITH d <- {value}"
        elif way == "nested":
            mods["W"] = [f"{kw} d2", module("V", ["INSTANCE B WITH d <- d2"]).rstrip(), "INSTANCE V"]
            line = f"Z == INSTANCE W WITH d2 <- {value}"
        elif way == "let":
            line = f"L1 == LET L == INSTANCE B WITH d <- {value} IN <<{', '.join('L!' + p for p in picked)}>>"
            show = ["L1"]
        else:
            show = picked
            extends.append("B")
            if var:
                init.append("d = 54")
            else:
                consts["d"] = 4
        if line and not var and not nest:
            t.insert(0, "CONSTANT e")
            consts["e"] = 4
    else:
        bodies = [("R(0)", ["R"]), ("R(0)", ["R"]), ("P", []), ("<<R(0), P>>", ["R"]), ("Q", ["Q"]), ("U1", ["U1"]), ("<<U3, P>>", ["U3"])]
        body = r.choice([b for b, need in bodies if all(x in have for x in need)])
        second = [r.choice(["U5 == <<M0!P>>", "U5 == <<M0!P, M0!P>>"])] if r.random() < 0.4 else []
        mods["B"] = ["EXTENDS A", f"{kw} d0", f"M0 == INSTANCE A WITH {n} <- d0", f"U0 == {body}", *second]
        inst = f"INSTANCE B WITH {n} <- d1, d0 <- {r.choice(['d1', 'd1', '6'])}"
        nested = r.random() < 0.66
        mods["C"] = [f"{kw} d1"] + ([module("V", [inst]).rstrip(), "INSTANCE V"] if nested else [inst])
        show = r.sample(["U0", "P"] + (["U5"] if second else []), r.choice([1, 1, 2]))
        extends += (["A"] if r.random() < 0.8 else []) + ["C"]
        if var:
            init += ["d1 = 55"] + ([f"{n} = 51"] if "A" in extends else [])
        else:
            consts["d1"] = 5
            if "A" in extends:
                consts[n] = 1
        own = None
    if nest:
        inside = [module(k, v).rstrip() for k, v in mods.items()]
        if line:
            inside.append(line.replace("Z ==", "ZZ =="))
            show = [s.replace("Z!", "ZZ!") for s in show]
        elif shape == "ext":
            inside.append("K == INSTANCE C WITH d1 <- 9")
            show = [f"K!{p}" for p in r.sample(["U0", "P"] + (["U5"] if second else []), 2)]
            consts.pop("d1", None)
            consts.pop(n, None)
            init = ["x = 2"]
        else:
            inside.append("K == INSTANCE B WITH d <- 29")
            show = [f"K!{p}" for p in some(2)]
        files["E"] = module("E", inside)
        extends = ["TLC", "Naturals", "E"]
        line = None
    else:
        files = {k: module(k, v) for k, v in mods.items()}
    if line:
        t.append(line)
    if own and "A" not in extends and "B" not in extends:
        t.append(f"{own} {n}")
        if own == "VARIABLE":
            init.append(f"{n} = 57")
        else:
            consts[n] = 7
    files["T"] = spec(r, extends, t, init, show)
    return files, cfg(consts)


def main():
    a = argparse.ArgumentParser()
    a.add_argument("jar")
    a.add_argument("tlala")
    a.add_argument("other", nargs="?")
    a.add_argument("--seed", type=int, default=1)
    a.add_argument("--count", type=int, default=200)
    a.add_argument("--jobs", type=int, default=2, help="specs to check at a time, each on one core")
    a.add_argument("--keep", help="a directory for the specs that differ")
    a = a.parse_args()
    jar, tlala = str(Path(a.jar).resolve()), str(Path(a.tlala).resolve())
    other = a.other and str(Path(a.other).resolve())
    # TLC has one worker already; its JVM is to take one processor too.
    os.environ["JAVA_TOOL_OPTIONS"] = "-XX:ActiveProcessorCount=1"

    def run(binary, d):
        try:
            p = subprocess.run([binary, "check", "T.tla", "--workers", "1"], cwd=d, capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired:
            return None, None, "timed out"
        return items(p.stdout + p.stderr), p.returncode, p.stdout + p.stderr

    def write(d, files, config):
        for name, text in files.items():
            (Path(d) / f"{name}.tla").write_text(text)
        (Path(d) / "T.cfg").write_text(config)

    def one(seed):
        r = random.Random(seed)
        family = r.choice([instanced, instanced, unbound, copied])
        files, config = family(r)
        with tempfile.TemporaryDirectory() as d:
            write(d, files, config)
            said, _ = tlc(jar, "T.tla", "T.cfg", d)
            theirs = items(said)
            fails = theirs is None or "Error:" in said
            if "Parsing or semantic analysis failed" in said or "Semantic error" in said:
                return seed, family, files, config, None, None, None, None
            return seed, family, files, config, (theirs, fails), run(tlala, d), other and run(other, d), said

    count = Counter()
    failed = False
    keep = a.keep and Path(a.keep)
    with ThreadPoolExecutor(a.jobs) as pool:
        for seed, family, files, config, theirs, ours, before, _ in pool.map(one, range(a.seed * 1_000_000, a.seed * 1_000_000 + a.count)):
            if theirs is None:
                count["not a spec to TLC"] += 1
                continue
            value, fails = theirs

            def kind(result):
                got, code, _ = result
                if code != 0:
                    return "refused"
                return "right" if not fails and got == value else "WRONG"

            here = kind(ours)
            was = before and kind(before)
            name = f"{family.__name__}{', TLC fails' if fails else ''}: "
            count[name + (f"{was} on the other, {here} here" if before else here)] += 1
            bad = (was == "right" and here != "right") or (here == "WRONG" and was != "WRONG")
            failed = failed or bad
            if keep and (bad or here == "WRONG"):
                d = keep / f"{was}-{here}-{seed}"
                d.mkdir(parents=True, exist_ok=True)
                write(d, files, config)
                (d / "said.txt").write_text(f"TLC   {value} {'fails' if fails else ''}\nhere  {ours[0]}\nother {before and before[0]}\n{ours[2]}")
    for k, v in sorted(count.items()):
        print(f"{v:6} {k}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
