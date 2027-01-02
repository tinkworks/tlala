#!/usr/bin/env python3
"""Random PlusCal algorithms on `pcal.trans` 1.7.4 and `tlala translate`.

    python3 -I compare/random_pluscal.py <tla2tools.jar> <tlala> --seed 1 --count 400

Both must translate an algorithm or both refuse it, and the two translations must say the same: `tlala check` warns of one
that isn't what it would write itself. By hand, with new seeds, after a change to `src/pluscal.rs`. Each algorithm that they
differ on is printed. Exit code 1 if there is one.

The algorithms have both syntaxes, procedures, macros, labels that are missing, names that are there twice, options and
fairness. They needn't make sense: only the translation is looked at.
"""

import argparse
import os
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


class Algorithm:
    def __init__(self, r):
        self.r = r
        self.c = r.random() < 0.5
        self.multi = r.random() < 0.6
        # How often a statement that needs no label has one, and one that needs one hasn't.
        self.unlabeled = r.random() < 0.3
        self.missing = 0.0 if self.unlabeled or r.random() < 0.8 else 0.05
        self.names = 0
        self.procedures = {}
        self.macros = {}
        self.text = self.algorithm()

    def pick(self, *all):
        return self.r.choice(all)

    def label(self, needed=False):
        """A label, where one is needed or now and then."""
        if self.unlabeled or (self.r.random() < self.missing if needed else self.r.random() < 0.7):
            return ""
        self.names += 1
        # The same label in two bodies is renamed.
        name = self.pick(f"L{self.names}", f"L{self.names}", f"{self.body}{self.count}")
        self.count += 1
        if name in self.labels:
            name = f"M{self.names}"
        self.labels.append(name)
        return name + ":" + self.pick("", "", "", "", "+", "-") + " "

    def expr(self, depth=2):
        r = self.r.random()
        if depth == 0 or r < 0.35:
            return self.pick("0", "1", *self.vars)
        a, b = self.expr(depth - 1), self.expr(depth - 1)
        if r < 0.6:
            return f"{a} + {b}"
        if r < 0.7:
            return f"[x |-> {a}, y |-> {b}].x"
        if r < 0.8:
            return f"IF {self.cond(1)} THEN {a} ELSE {b}"
        if r < 0.9:
            return f"({a})"
        return f"Len(<<{a}, {b}>>)"

    def cond(self, depth=2):
        r = self.r.random()
        if depth == 0 or r < 0.5:
            return f"{self.expr(1)} {self.pick('=', '<', '#')} {self.expr(1)}"
        a, b = (f"({self.cond(depth - 1)})" for _ in range(2))
        return self.pick(f"{a} /\\ {b}", f"{a} \\/ {b}", f"\\E q \\in 0..2 : q = {self.expr(0)}", f"~{a}")

    def block(self, stmts, indent):
        pad = "  " * indent
        body = "".join(f"{pad}  {s};\n" for s in stmts)
        return "{\n" + body + pad + "}" if self.c else "\n" + body + pad

    def stmts(self, depth, indent, first=False, inside=False, jumpy=True):
        """Statements, with a label on the first if `first`; none at all if `inside` a `with` or a macro."""
        out, needed, assigned = [], first, set()
        for _ in range(self.r.randint(1, 3)):
            self.leaves = False
            before = set(assigned)
            text, assigns, is_while = self.stmt(depth, indent + 1, inside, jumpy)
            if inside and assigns & before:
                continue
            label = "" if inside else self.label(needed or is_while or bool(assigns & before))
            out.append(label + text)
            if label:
                assigned = set()
            assigned |= assigns
            needed = self.leaves
            if self.leaves and inside:
                break
        self.leaves = needed or any(":" in s.split(" ")[0] for s in out) or self.leaves
        return out or ["skip"]

    def stmt(self, depth, indent, inside, jumpy):
        pad = "  " * indent
        r = self.r.random()
        if depth > 0 and r < 0.4:
            return self.compound(depth - 1, indent, pad, inside, jumpy)
        if r < 0.5 and jumpy:
            return self.jump()
        if r < 0.55 and self.macros and not self.in_macro:
            name = self.pick(*self.macros)
            return f"{name}({self.pick(*self.vars)}, {self.pick(self.expr(1), *self.vars)})", set(self.vars), False
        if r < 0.62:
            return "skip", set(), False
        if r < 0.7:
            return f"{self.pick('await', 'when')} {self.cond()}", set(), False
        if r < 0.74:
            return f"print {self.expr()}", set(), False
        if r < 0.78:
            return f"assert {self.cond()}", set(), False
        if r < 0.84 and len(self.vars) > 1:
            a, b = self.r.sample(self.vars, 2)
            return f"{a} := {self.expr()} || {b} := {self.expr()}", {a, b}, False
        a = self.pick(*self.vars)
        if r < 0.9:
            return f"{a}[{self.expr(0)}] := {self.expr()}", {a}, False
        return f"{a} := {self.expr()}", {a}, False

    def jump(self):
        self.leaves = True
        r = self.r.random()
        if r < 0.3 and not self.unlabeled:
            return f"goto {self.pick('Done', *self.labels)}", set(), False
        if r < 0.75 and self.known:
            name = self.pick(*self.known)
            args = ", ".join(self.expr(1) for _ in range(self.known[name]))
            after = self.pick("", "", "; return" if self.in_procedure else "", "; goto Done")
            return f"call {name}({args}){after}", {"stack", *self.declared}, False
        if self.in_procedure:
            return "return", {"stack", *self.declared}, False
        self.leaves = False
        return "skip", set(), False

    def compound(self, depth, indent, pad, inside, jumpy):
        r = self.r.random()
        lists = []
        leaves = False

        def part(within=inside):
            nonlocal leaves
            got = self.stmts(depth, indent, inside=within, jumpy=jumpy)
            leaves = leaves or self.leaves
            lists.append(got)
            return self.block(got, indent)

        assigns = set(self.vars) if self.r.random() < 0.5 else set()
        if r < 0.4:
            cond = self.cond()
            if self.c:
                text = f"if ({cond}) {part()}" + (f" else {part()}" if self.r.random() < 0.6 else "")
            else:
                text = f"if {cond} then{part()}"
                text += f"elsif {self.cond()} then{part()}" if self.r.random() < 0.3 else ""
                text += (f"else{part()}" if self.r.random() < 0.6 else "") + "end if"
        elif r < 0.6:
            arms = [part() for _ in range(self.r.randint(2, 3))]
            text = "either " + " or ".join(arms) if self.c else "either" + "or".join(arms) + "end either"
        elif r < 0.8 or inside:
            self.names += 1
            name = f"w{self.names}"
            of = self.pick(f"{name} \\in 0..{self.expr(0)}", f"{name} = {self.expr(1)}")
            self.vars.append(name)
            # A bound name isn't assigned.
            self.vars.pop()
            text = f"with ({of}) {part(True)}" if self.c else f"with {of} do{part(True)}end with"
        else:
            cond = self.pick("TRUE", self.cond())
            text = f"while ({cond}) {part()}" if self.c else f"while {cond} do{part()}end while"
            self.leaves = False
            return text, set(), True
        self.leaves = leaves
        return text, assigns, False

    def declare(self, names, sets):
        out = []
        for n in names:
            out.append(n + self.pick(" = 0", " = 1", f" = {self.expr(1)}" if self.vars else " = 2", "", " \\in 0..1" if sets else " = 3"))
            self.vars.append(n)
        return out

    def enter(self, body, procedure=False):
        self.body, self.count, self.labels, self.in_procedure = body, 0, [], procedure

    def algorithm(self):
        r = self.r
        self.in_macro = False
        self.known = {}
        self.declared = []
        self.vars = []
        self.enter("A")
        out = [self.pick("--algorithm a", "--algorithm a", "--fair algorithm a") + (" {" if self.c else "")]
        out.append("variables " + ", ".join(self.declare(r.sample(["x", "y", "counter", "a_longer_name"], r.randint(1, 3)), True)) + ";")
        globals_ = list(self.vars)
        if r.random() < 0.3:
            self.in_macro = True
            self.vars = globals_ + ["to", "by"]
            body = self.stmts(1, 0, inside=True, jumpy=False)
            out.append("macro m(to, by) " + (self.block(body, 0) if self.c else "begin" + self.block(body, 0) + "end macro;"))
            self.macros["m"] = 2
            self.in_macro = False
        shared = ["u", "v", "waiting"]
        names = ["p", "q"][: r.randint(0, 2)]
        plan = {n: (r.sample(shared, r.randint(0, 2))) for n in names}
        takes = {n: r.randint(0, len(plan[n])) for n in names}
        self.known = takes
        self.declared = sorted({v for vs in plan.values() for v in vs})
        for n in names:
            self.vars = list(globals_)
            params = self.declare(plan[n][: takes[n]], False)
            local = self.declare(plan[n][takes[n] :], False)
            self.enter(self.pick("A", n.upper()), True)
            head = f"procedure {n}({', '.join(params)})" + (f" variables {', '.join(local)};" if local else "")
            body = self.stmts(2, 0, first=True)
            if r.random() < 0.8:
                body.append(self.label(True) + "return")
            out.append(head + (" " + self.block(body, 0) if self.c else " begin" + self.block(body, 0) + "end procedure;"))
        if self.multi:
            for i in range(r.randint(1, 3)):
                n = f"r{i}"
                self.vars = list(globals_)
                local = self.declare(r.sample(shared, r.randint(0, 2)), True)
                self.enter(self.pick("A", "B"))
                of = self.pick(
                    f"\\in {{{2 * i}, {2 * i + 1}}}",
                    f"\\in {2 * i}..{2 * i + 1}",
                    f"\\in {{{2 * i},\n           {2 * i + 1}}}",
                    f"= {2 * i}",
                    f'= "r{i}"',
                    f"= {i}\n       + {i}",
                )
                fair = self.pick("", "", "fair ", "fair+ ")
                head = f"{fair}process ({n} {of})" if self.c else f"{fair}process {n} {of}"
                head += f" variables {', '.join(local)};" if local else ""
                body = self.stmts(2, 0, first=True)
                out.append(head + (" " + self.block(body, 0) if self.c else " begin" + self.block(body, 0) + "end process;"))
        else:
            self.vars = list(globals_)
            self.enter("A")
            body = self.stmts(3, 0, first=True)
            out.append(self.block(body, 0) if self.c else "begin" + self.block(body, 0))
        out.append("}" if self.c else "end algorithm")
        options = ""
        if self.multi and self.unlabeled:
            options = "(* PlusCal options (label) *)\n"
        elif r.random() < 0.3:
            some = r.sample(["wf", "termination", "label", "-noDoneDisjunct", "labelRoot At", "lineWidth 60"], r.randint(1, 3))
            some = [self.pick("wf", "sf", "wfNext", "nof") if o == "wf" else o for o in some]
            some = [o if o != "lineWidth 60" else "-lineWidth 60" for o in some]
            options = f"(* PlusCal options ({', '.join(some)}) *)\n"
        return f"{options}(* {chr(10).join(out)} *)"


def compare(args):
    """What `pcal.trans` and tlala make of the algorithm of a seed. Instead of a jar it takes what runs `pcal.trans` on a file."""
    jar, tlala, seed = args
    text = f"---- MODULE T ----\nEXTENDS Naturals, Sequences, TLC\n{Algorithm(random.Random(seed)).text}\n====\n"
    env = {k: v for k, v in os.environ.items() if k not in ("JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS")}
    with tempfile.TemporaryDirectory() as d:
        spec = Path(d, "T.tla")

        def run(*cmd):
            done = subprocess.run(cmd, cwd=d, capture_output=True, text=True, env=env, timeout=60)
            return done.returncode, done.stdout + done.stderr

        spec.write_text(text)
        code, ours = run(tlala, "translate", "T.tla")
        spec.write_text(text)
        if callable(jar):
            theirs = jar(spec)
        else:
            java = ["java", "-XX:TieredStopAtLevel=1", "-XX:+UseSerialGC", "-Xss8m", "-cp", jar]
            _, theirs = run(*java, "pcal.trans", "-nocfg", "T.tla")
        translated = "Translation completed." in theirs
        # A macro that assigns to `x + 1`: `pcal.trans` writes `[x EXCEPT !+ 1 = 0]`, which isn't TLA+.
        translated = translated and "so its argument must be a variable" not in ours
        if translated != (code == 0):
            return seed, "one", f"{text}\npcal.trans: {theirs}\ntlala: {ours}"
        if not translated:
            return seed, "refused", ""
        # No state is looked at: only what is said of the translation counts.
        Path(d, "T.cfg").write_text("INIT Never\nNEXT Next\n")
        _, said = run(tlala, "check", "T.tla")
        if "warning: " in said:
            return seed, "other", f"{said}\n{spec.read_text()}"
        return seed, "same", ""


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("jar", type=lambda f: str(Path(f).resolve()))
    p.add_argument("tlala", type=lambda f: str(Path(f).resolve()))
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--count", type=int, default=400)
    a = p.parse_args()
    seen = {"same": 0, "refused": 0, "one": 0, "other": 0}
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        for seed, what, said in pool.map(compare, ((a.jar, a.tlala, s) for s in range(a.seed, a.seed + a.count))):
            seen[what] += 1
            if said:
                print(f"seed {seed}: {what}\n{said}\n")
    print(f"{seen['same']} translated alike, {seen['refused']} refused by both, {seen['one']} by one only, {seen['other']} unlike")
    sys.exit(seen["one"] + seen["other"] > 0)


if __name__ == "__main__":
    main()
