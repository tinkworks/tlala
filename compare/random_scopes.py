#!/usr/bin/env python3
"""Random nests of modules and instances on TLC 1.7.4 and tlala, by the values that they read.

    python3 -I compare/random_scopes.py <tla2tools.jar> <tlala> [<another tlala>] --seed 1 --count 400

Each spec reads a few constants and variables, some of which the config replaces (`<-`), through what an `INSTANCE` (named, unnamed, `LOCAL`, with an argument, of a
module that instances or extends others), modules nested one or two deep and definitions that use each other give, some of it without a value for the spec's constants, and prints what it finds. tlala may
refuse one, but may not find something else than TLC. With another build, say that of `main`, it also says where that
one has a value right that this one doesn't.

By hand: it needs Java.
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


def module(name, units):
    return f"---- MODULE {name} ----\n" + "".join(u + "\n" for u in units) + "====\n"


class Spec:
    def __init__(self, r):
        self.r = r
        self.files = {"Ch": module("Ch", ["CONSTANT H(_)"]), "C": module("C", ["EXTENDS Ch", "CONSTANT c"])}
        self.reads = []

    def library(self):
        """Modules to instance: each has `n`, and definitions that read it, some through others."""
        r = self.r
        kind = r.choice(["VARIABLE", "CONSTANT"])
        self.kind = kind
        body = [
            "EXTENDS Naturals",
            f"{kind} n",
            "Top == n",
            "Arg(a) == <<a, n>>",
            "Via(a) == <<a, Top>>",
            "Fun[i \\in {1}] == n",
            "InLet == LET y == Top IN y",
            "Ap(F(_)) == <<F(0), n>>",
            module("Deep", ["P == n", "R == P", "A(a) == <<a, P>>"]).rstrip(),
            "Dp == INSTANCE Deep",
            # An instance with an argument, which a `LET` may go through, and an instance in a `LET` that nothing reads.
            module("Rn", ["R(a) == <<a, n>>"]).rstrip(),
            "Ip(p) == INSTANCE Rn",
            "Unused == LET L == INSTANCE Rn IN L!R(1)",
        ]
        self.files["Lib"] = module("Lib", body)
        self.files["More"] = module("More", ["EXTENDS Lib", "Further == <<Top, n>>"])
        self.files["Un"] = module("Un", [f"{kind} m", "INSTANCE Lib WITH n <- m", "Zm == m", "Un1 == Top", "Un2(a) == Via(a)"])
        self.files["Named"] = module("Named", [f"{kind} k", "N == INSTANCE Lib WITH n <- k", "Deep == N!Top", "Deeper(a) == N!Via(a)"])
        self.files["Twice"] = module("Twice", [f"{kind} t", "INSTANCE Un WITH m <- t", "Tw == <<Zm, Un1, t>>"])
        self.files["Args"] = module("Args", [f"{kind} k", "Q(p) == INSTANCE Lib WITH n <- <<p, k>>", "Q1 == Q(6)!Top", "Q2(a) == Q(a)!Top"])
        self.files["Both"] = module("Both", ["EXTENDS Named", "INSTANCE Lib WITH n <- k", "B1 == <<Deep, Top>>"])
        # With a constant that the config gives no value, as the spec doesn't extend it: TLC fails to work out before the
        # first state what takes it, and so has the other constants where that is used.
        vless = ["EXTENDS C", "CONSTANT u", "Vr(a) == <<a, c>>", "Vd == <<u, Vr(4)>>", "Vs == {u, c}", "Vi == IF u = u THEN c ELSE 0"]
        vless += ["Vf == IF FALSE THEN u ELSE c", "Vc == c", module("Vn", ["P == <<c, u>>", "Q == P", "R == c"]).rstrip(), "Vj == INSTANCE Vn"]
        vless += ["Vl == LET y == u IN <<y, c>>", "Vq == <<Vd, Vj!Q>>"]
        # Most are sure to take `u`, each in its own way, and some get by without it.
        some = ["[a |-> u, b |-> c]", "IF u = 1 THEN 1 ELSE c", "{c} \\cup {u}", "Append(<<u>>, c)", "<<u, c>>[2]", "[i \\in {1} |-> <<u, c>>]"]
        some += ["[<<1, c>> EXCEPT ![1] = u]", "<<c, c \\in {u, c}>>", "<<c, u = 1 /\\ FALSE>>", "<<c, FALSE /\\ u = 1>>", "Vsnd(u, c)", "Vsnd(c, u) + c"]
        some += ["<<c, \\E i \\in {1} : u = i>>", "<<c, {u : i \\in {}}>>", "LET f(a) == <<a, c>> IN f(u)", "<<c, [a |-> u, b |-> 1].b>>"]
        vless[0] += ", Naturals, Sequences"
        vless += ["Vsnd(a, b) == b", *(f"Ve{i} == {e}" for i, e in enumerate(r.sample(some, 4)))]
        self.files["Vless"] = module("Vless", vless)
        self.files["Vover"] = module("Vover", ["EXTENDS Vless", "Vg == <<Vd, Vc>>", *(f"Vw{i} == Ve{i}" for i in range(4))])
        # With a constant of its own, which the spec may extend beside instancing it, and modules nested in it.
        # `O` there reads a definition around it, and `B(a)` reads that.
        within = ["P == w", "R == P", "A(a) == <<a, P>>", "O == Around", "B(a) == <<a, O>>"]
        plain = ["CONSTANT w", "Around == w", module("Within", within).rstrip(), "Wi == INSTANCE Within", "Wd == Wi!R", "Seven == 7"]
        self.files["Plain"] = module("Plain", plain)
        # Extends it: the spec may extend it through this, which TLC works out first.
        self.files["Above"] = module("Above", ["EXTENDS Plain"])
        # What reads a constant, beside what doesn't and an instance that is given it and may not use it.
        self.files["Taken"] = module("Taken", ["CONSTANT u", "Seven == 7", "Used == u"])
        idle = ["EXTENDS C, Plain", "Own == <<w, c>>", "B1 == INSTANCE Taken WITH u <- Own", "Ig == <<B1!Seven, Wi!P>>", "Iu == B1!Used"]
        self.files["Idle"] = module("Idle", idle)
        # Extended by nested modules only: no `INSTANCE` names it.
        self.files["Only"] = module("Only", ["EXTENDS C, Naturals", "OD == c", "OE(a) == <<a, c>>", "OF == OE(0)"])
        # Of the spec's constant, as a module that the spec and a nested one may both extend.
        self.files["Shared"] = module("Shared", ["EXTENDS C", "S0 == INSTANCE Lib WITH n <- c", "Mine == c", "Mine2(a) == <<a, c>>"])

        # Gives an operator that the config replaces to instances, before the spec's module has what is in its place.
        self.files["Oper"] = module("Oper", ["CONSTANT O(_)", "Og == O(1)", "Oh(a) == <<O(a), Og>>", "Ol == LET y == O(2) IN y"])
        self.files["Same"] = module("Same", ["CONSTANT H(_)", "Hg == H(1)", "Hh(a) == <<a, H(a)>>"])
        put = ["INSTANCE Oper WITH O <- H", "INSTANCE Same", "Oi == INSTANCE Oper WITH O <- H", "Pu(a) == <<Og, Hg, a>>"]
        # `Put` doesn't see the `c` that an instance of `Puts` has something else for.
        self.files["Put"] = module("Put", ["EXTENDS Ch", *put])
        self.files["Puts"] = module("Puts", ["EXTENDS " + r.choice(["C, Put", "Put, C"])])

    def value(self, variable):
        r = self.r
        some = ["c", "c + 1", "<<c, 7>>", "7", "H(c)"]
        if variable:
            some += ["x", "x + c", "x", "<<x, c>>"]
        return r.choice(some)

    def instance(self, at, local_ok=True):
        """An instance in a module, and the expressions that read through it."""
        r = self.r
        of = r.choice(["Lib", "Lib", "More", "Un", "Named", "Twice", "Args", "Both", "Plain", "Idle", "Vover", "Puts"])
        name = {"Lib": "n", "More": "n", "Un": "m", "Named": "k", "Twice": "t", "Args": "k", "Both": "k"}.get(of, "w")
        value = self.value(self.kind == "VARIABLE" or r.random() < 0.3)
        shape = r.choice(["named", "named", "unnamed", "unnamed", "local", "param"])
        if of == "Vover":
            value = f"{r.choice(['5', 'c', 'c + 1'])}, u <- {r.choice(['2', 'c'])}"
            name, shape = "c", "named" if shape == "param" else shape
        elif of == "Puts":
            value, name = r.choice(["5", "c", "c + 1"]), "c"
            value += r.choice(["", "", ", H <- H", ", H <- LAMBDA z : <<z, c>>"])
            shape = "named" if shape == "param" else shape
        elif of in ("Plain", "Idle"):
            value = r.choice(["5", "c", "c + 1"])
        elif "<<" in value or "H(" in value:
            shape = shape if of == "Lib" else "named"
        inside = {
            "Lib": ["Top", "Arg(8)", "Via(8)", "Fun[1]", "InLet", "Ap(LAMBDA z : c + z)", "Ip(1)!R(2)", "Dp!P", "Dp!R", "Dp!A(1)"],
            "Plain": ["Wi!P", "Wi!R", "Wi!A(1)", "Wi!O", "Wi!B(1)", "Wd", "Seven"],
            "Idle": ["Own", "Ig", "Iu", "Wi!R", "Wi!O", "Wi!B(1)", "Wd"],
            "More": ["Top", "Further", "Via(8)"],
            "Un": ["Zm", "Un1", "Un2(8)", "Top", "Via(8)"],
            "Named": ["Deep", "Deeper(8)", "N!Top", "N!Fun[1]"],
            "Twice": ["Tw", "Zm", "Top", "Via(8)"],
            "Args": ["Q1", "Q2(3)", "Q(2)!Top", "Q(c)!InLet"],
            "Both": ["B1", "Deep", "Top", "N!Via(2)"],
            "Puts": ["Og", "Oh(3)", "Ol", "Hg", "Hh(3)", "Oi!Og", "Oi!Oh(3)", "Pu(3)"],
            "Vover": ["Vd", "Vs", "Vi", "Vf", "Vc", "Vg", "Vl", "Vq", "Vj!P", "Vj!Q", "Vj!R", "Vr(1)", "Ve0", "Ve1", "Vw0", "Vw1", "Vw2", "Vw3"],
        }[of]
        if shape == "named":
            return f"I{at} == INSTANCE {of} WITH {name} <- {value}", [f"I{at}!{e}" for e in inside]
        if shape == "param":
            return f"P{at}(p) == INSTANCE {of} WITH {name} <- <<p, {value}>>", [f"P{at}(2)!{e}" for e in inside]
        local = "LOCAL " if shape == "local" and local_ok else ""
        return f"{local}INSTANCE {of} WITH {name} <- {value}", inside

    def in_let(self):
        """What is read through an instance in a `LET`, of a module that may have instances with arguments."""
        r = self.r
        of = self.value(self.kind == "VARIABLE")
        read = r.choice(["Top", "Via(2)", "Fun[1]", "Ip(2)!R(3)", "Dp!R", "Dp!A(1)"])
        shape = r.choice(["lib", "lib", "args", "param", "twice"])
        if shape == "args":
            return f"LET L == INSTANCE Args WITH k <- {of} IN L!{r.choice(['Q1', 'Q2(3)', 'Q(2)!Top', 'Q(c)!Ip(1)!R(2)'])}"
        if shape == "param":
            return f"LET L(p) == INSTANCE Lib WITH n <- <<p, {of}>> IN L(4)!{read}"
        if shape == "twice":
            return f"LET L == INSTANCE Lib WITH n <- {of} M == INSTANCE Lib WITH n <- L!{read} IN M!{r.choice(['Top', 'Ip(1)!R(2)'])}"
        return f"LET L == INSTANCE Lib WITH n <- {of} IN L!{read}"

    def around(self, at, known, outer):
        """Definitions that read what is known, with and without arguments."""
        r, units, names = self.r, [], []
        for i in range(r.choice([1, 2, 3])):
            what = r.choice(known)
            if r.random() < 0.15:
                what = self.in_let()
            name = f"D{at}{i}"
            shape = r.choice(["plain", "plain", "arg", "fun", "pair"])
            if shape == "arg":
                units.append(f"{name}(a) == <<a, {what}>>")
                names.append(f"{name}(3)")
            elif shape == "fun":
                units.append(f"{name}[i \\in {{1}}] == {what}")
                names.append(f"{name}[1]")
            elif shape == "pair":
                units.append(f"{name} == <<{what}, {r.choice(known)}>>")
                names.append(name)
            else:
                units.append(f"{name} == {what}")
                names.append(name)
        return units, names

    def build(self):
        r = self.r
        self.library()
        top = ["EXTENDS C, Naturals, TLC" + (", Shared" if r.random() < 0.3 else ""), "VARIABLE x", r.choice(["HDef(a) == <<a>>", "HDef(a) == <<a, c>>"]), "CDef == 1"]
        shared = "Shared" in top[0]
        known = ["c", "c", "H(2)"]
        extended = r.choice([None, None, None, "Plain", "Above", "Idle"])
        if extended:
            top[0] += ", " + extended
            known += {"Plain": ["w", "Wi!R", "Wi!B(2)", "Wd", "Seven"], "Above": ["w", "Wi!P", "Wi!R", "Wd"], "Idle": ["w", "Own", "Ig", "Iu", "Wd"]}[extended]
        if r.random() < 0.3:
            top[0] += ", Put"
            known += r.sample(["Og", "Oh(3)", "Ol", "Hg", "Hh(3)", "Oi!Og", "Oi!Oh(3)", "Pu(3)"], 4)
        if shared:
            known += ["Mine", "Mine2(1)", "S0!Top", "S0!Via(1)", "S0!Fun[1]"]
        taken = False
        for at in ["a", "b"][: r.choice([1, 1, 2])]:
            unit, reads = self.instance(at)
            # Two unnamed instances of these modules give one name two definitions, which SANY refuses.
            if "INSTANCE" in unit and "==" not in unit:
                if taken:
                    continue
                taken = True
            top.append(unit)
            known += r.sample(reads, min(3, len(reads)))
        units, names = self.around("t", known, None)
        top += units
        around = known + names
        # Two that use each other, and read something at the end or nothing that an instance has something else for.
        if r.random() < 0.4:
            ends = [r.choice(["7", "x", "<<a, 7>>", *known]) for _ in range(2)]
            top.append("RECURSIVE Ra(_, _), Rb(_, _)")
            top.append(f"Ra(n, a) == IF n = 0 THEN {ends[0]} ELSE Rb(n - 1, a)")
            top.append(f"Rb(n, a) == IF n = 0 THEN {ends[1]} ELSE Ra(n - 1, a)")
            around += ["Ra(2, c)", "Rb(3, 4)", "Ra(1, 5)"]
        # Definitions that have no value with the spec's constant, 1, but may have one with what an instance has for it: TLC
        # works those out again where they are used. Only the modules nested in the spec's read them.
        if r.random() < 0.3:
            of, fails = r.choice(known), "12 \\div (c - 1)"
            top += [f"Z0 == {fails}", "Z1 == <<Z0, c>>", "Z2(a) == <<a, Z0>>"]
            top.append("Z3 == " + r.choice([f"<<{fails}, {of}>>", f"[i \\in {{1, 2}} |-> {fails} + i]", f"{{i \\in {{1, 2}} : {fails} > i}}"]))
            lazy = f"[i \\in {{1, 2}} |-> IF i = 1 THEN {fails} ELSE c]"
            top.append("Z4 == " + r.choice([f"LET y == {of} IN <<y, {fails}>>", f"<<{lazy}[2], c>>", f"<<{{i \\in Nat : {fails} > i}}, c>>[2]"]))
            top += [f"Z5[i \\in 0..1] == IF i = 0 THEN {fails} ELSE Z5[i - 1]", "Z6 == <<Z5, c>>"]
            around += r.sample(["Z0", "Z1", "Z2(4)", "Z3", "Z4", "Z6[2]"], 2)

        # The modules nested in the spec's, the second maybe in the first.
        mids = []
        for m in range(r.choice([1, 1, 2])):
            mid = ["EXTENDS C, Naturals" + (", Shared" if r.random() < 0.3 else "")]
            mine = list(around)
            if r.random() < 0.2:
                mid[0] += ", Only"
                mine += ["OD", "OE(5)", "OF"]
            if "Shared" in mid[0] and not shared:
                mine += ["Mine", "Mine2(1)", "S0!Top", "S0!Via(1)", "S0!Fun[1]"]
            if r.random() < 0.4:
                unit, reads = self.instance(f"m{m}")
                if ("==" in unit) or not taken:
                    mid.append(unit)
                    mine += r.sample(reads, min(3, len(reads)))
            units, names = self.around(f"m{m}", mine, around)
            mid += units
            got = names + r.sample(mine, min(3, len(mine)))
            if r.random() < 0.45:
                inner = ["EXTENDS C, Naturals"]
                units, deeper = self.around(f"n{m}", mine + names, mine)
                inner += units
                if r.random() < 0.4:
                    low = ["EXTENDS C, Naturals"]
                    more, lowest = self.around(f"o{m}", mine + names + deeper, mine)
                    low += more
                    low.append("Got == <<" + ", ".join(lowest) + ">>")
                    inner.append(module(f"Low{m}", low).rstrip())
                    inner.append(f"L{m} == INSTANCE Low{m}" + r.choice([" WITH c <- 30", " WITH c <- c + 50", ""]))
                    deeper.append(f"L{m}!Got")
                inner.append("Got == <<" + ", ".join(deeper + r.sample(mine, min(2, len(mine)))) + ">>")
                mid.append(module(f"In{m}", inner).rstrip())
                mid.append(f"K{m} == INSTANCE In{m}" + r.choice([f" WITH c <- {r.choice([9, 'c + 10'])}", ""]))
                got.append(f"K{m}!Got")
            mid.append("Got == <<" + ", ".join(got) + ">>")
            top.append(module(f"Mid{m}", mid).rstrip())
            how = r.choice(["c <- 4", "c <- 4", "c <- c + 20", ""])
            if r.random() < 0.3:
                top.append(f"J{m}(p) == INSTANCE Mid{m} WITH c <- {r.choice(['p', 'p', 'p + c'])}")
                mids.append(f"J{m}(4)!Got")
            else:
                top.append(f"J{m} == INSTANCE Mid{m}" + (f" WITH {how}" if how else ""))
                mids.append(f"J{m}!Got")
        top += ["Init == x = 2", "Next == UNCHANGED x", "Kept == PrintT(<<\"V\", " + ", ".join(mids) + ", \"E\">>)"]
        self.files["T"] = module("T", top)
        # A constant that the config replaces, as the Toolbox writes a model, is looked up as any other.
        c = r.choice(["c = 1", "c <- CDef"])
        # `Plain` and what extends it declare `w`.
        used = extended or any(f"INSTANCE {of} " in self.files["T"] for of in ("Plain", "Idle"))
        w = "CONSTANT w = 3\n" if used else ""
        self.files["cfg"] = f"INIT Init\nNEXT Next\nCONSTANT {c}\nCONSTANT H <- HDef\n{w}INVARIANT Kept\n"


def items(text):
    """The values of the printed tuple, each as its own text."""
    # A long tuple is printed on several lines.
    found = re.search(r'^<<\s*"V",(.*?),\s*"E"\s*>>$', text, re.M | re.S)
    if not found:
        return None
    out, depth, last, body = [], 0, 0, " ".join(found[1].split())
    for i, ch in enumerate(body):
        depth += ch in "<[({"
        depth -= ch in ">])}" and not (ch == ">" and body[i - 1] == "-")
        if ch == "," and depth == 0:
            out.append(body[last:i])
            last = i + 1
    out.append(body[last:])
    return [o.replace(" ", "") for o in out]


def flat(value):
    """The single values in a printed one, to count them one by one."""
    return re.findall(r"-?\d+|TRUE|FALSE", value)


def main():
    a = argparse.ArgumentParser()
    a.add_argument("jar")
    a.add_argument("tlala")
    a.add_argument("other", nargs="?")
    a.add_argument("--seed", type=int, default=1)
    a.add_argument("--count", type=int, default=200)
    a.add_argument("--keep", help="a directory for the specs that differ")
    a = a.parse_args()
    jar, tlala = str(Path(a.jar).resolve()), str(Path(a.tlala).resolve())
    other = a.other and str(Path(a.other).resolve())

    def run(binary, d):
        try:
            p = subprocess.run([binary, "check", "T.tla"], cwd=d, capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired:
            return None, "timed out"
        return items(p.stdout + p.stderr), p.stdout + p.stderr

    def one(seed):
        spec = Spec(random.Random(seed))
        spec.build()
        with tempfile.TemporaryDirectory() as d:
            for name, text in spec.files.items():
                (Path(d) / ("T.cfg" if name == "cfg" else f"{name}.tla")).write_text(text)
            said, _ = tlc(jar, "T.tla", "T.cfg", d)
            theirs = items(said)
            if theirs is None:
                return seed, spec, None, None, None
            return seed, spec, theirs, run(tlala, d), other and run(other, d)

    count = Counter()
    keep = a.keep and Path(a.keep)
    with ThreadPoolExecutor(4) as pool:
        for seed, spec, theirs, ours, before in pool.map(one, range(a.seed * 1_000_000, a.seed * 1_000_000 + a.count)):
            if theirs is None:
                count["TLC has no value"] += 1
                continue
            value, text = ours
            count["specs that TLC takes"] += 1
            kind = "right" if value == theirs else "WRONG" if value else "refused"
            count[kind] += 1
            if before:
                old = before[0]
                was = "right" if old == theirs else "wrong" if old else "refused"
                count[f"{was} on the other, {kind.lower()} here"] += 1
            bad = kind == "WRONG" or (before and before[0] == theirs and kind != "right")
            if kind == "refused":
                found = re.search(r"error: (.*)", text) or re.search(r"(can't.*|isn't.*)", text)
                count["refused: " + re.sub(r"`[^`]*`|[\w/.]+\.tla:\d+:\d+:?", "_", found[1] if found else text.strip()[-200:])] += 1
            if bad and keep:
                d = keep / f"{kind.lower()}-{seed}"
                d.mkdir(parents=True, exist_ok=True)
                for name, body in spec.files.items():
                    (d / ("T.cfg" if name == "cfg" else f"{name}.tla")).write_text(body)
                (d / "said.txt").write_text(f"TLC   {theirs}\nhere  {value}\nother {before and before[0]}\n{text}")
    for k, v in sorted(count.items()):
        print(f"{v:6} {k}")
    sys.exit(1 if count["WRONG"] else 0)


if __name__ == "__main__":
    main()
