#!/usr/bin/env python3
"""Whether tlala and SANY refuse the same modules: for names, numbers of arguments, and levels.

    python3 -I compare/random_levels.py made <tlala> <tla2tools.jar> [--count N] [--seed N]
    python3 -I compare/random_levels.py broken <tlala> <tla2tools.jar> <folder> [--count N] [--seed N]

`made`: random modules, with others that they instantiate. `broken`: a spec from the folder, with one token of it
changed; the names that its proofs have from modules which aren't in the jar are then those of a module of their own.
Prints how many each refuses, then the modules on which they differ, the shortest first; exits 1 if there
are any. Modules that SANY's parser refuses, and those with a module that tlala doesn't find, are only counted.
"""

import argparse
import collections
import difflib
import random
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
JVMS = 4
STANDARD = "Integers, Sequences, FiniteSets, TLC"


def sany_share(jar, paths):
    """What SANY says of each: `ok` or where it found an error, and the text."""
    with tempfile.TemporaryDirectory() as tmp:
        # SANY unpacks its modules into the temporary folder: runs at the same time must not share one.
        cmd = ["java", "-XX:+UseSerialGC", "-XX:TieredStopAtLevel=1", "-Xss64m", f"-Djava.io.tmpdir={tmp}"]
        r = subprocess.run([*cmd, str(HERE / "Sany.java"), jar], input="\n".join(paths) + "\n", capture_output=True, text=True)
    said = [tuple(ln.split("\t", 1)) for ln in r.stdout.splitlines()]
    if len(said) != len(paths):
        sys.exit(f"SANY answers {len(said)} of {len(paths)}: {r.stderr[-500:]}")
    return said


def sany(jar, paths):
    with ThreadPoolExecutor(JVMS) as pool:
        shares = list(pool.map(lambda i: sany_share(jar, paths[i::JVMS]), range(min(JVMS, len(paths)))))
    return [shares[i % JVMS][i // JVMS] for i in range(len(paths))]


class Maker:
    """Random modules. A name in scope is `(name, level, [how many arguments each of its parameters takes])`."""

    def __init__(self, seed, noise=0.01):
        self.r = random.Random(seed)
        self.noise = noise
        self.count = 0
        # What an instance can be of, and which of the names that they declare the module has a definition of.
        self.below, self.taken = [], set()
        # The parts that a name has for sure, as `!1!(` with the text before each argument, and the level of each.
        self.parts = {}
        # Whether a label may stand here: most that may not are left out.
        self.labels = False

    def name(self, prefix):
        self.count += 1
        return f"{prefix}{self.count}"

    def pick(self, *of):
        return self.r.choice(of)

    def simple(self, level, scope):
        names = [n[0] for n in scope if n[1] <= level and not n[2]]
        return self.r.choice(names) if names and self.r.random() < 0.85 else self.pick("1", "TRUE", "{}", '"a"', "0")

    def expr(self, level, depth, scope):
        """An expression of at most this level, but for a few and for what operators do to their arguments."""
        if self.r.random() < self.noise:
            level = self.r.randrange(4)
        if depth <= 0 or self.r.random() < 0.12:
            return self.simple(level, scope)

        def e(at=level):
            return self.expr(at, depth - 1, scope)

        v = min(level, 2)
        if self.r.random() < (0.03 if self.labels else 0.0005):
            return self.labeled(level, depth, scope)
        if self.r.random() < 0.02:
            return f"({self.part(level, scope)})"
        forms = [
            *[lambda: self.used(level, depth, scope)] * 3,
            *[lambda: self.let(level, depth, scope)] * 2,
            lambda: self.binding(level, depth, scope),
            lambda: self.binding(level, depth, scope),
            lambda: f"({e(v)} {self.pick('=', '#', chr(92) + 'in', chr(92) + 'cup', '+', '<', '*', '..', '-')} {e(v)})",
            lambda: f"({e()} {self.pick('/' + chr(92), chr(92) + '/', '=>', '<=>')} {e()})",
            lambda: f"(~{e()})",
            lambda: f"<<{e(v)}, {e(v)}>>",
            lambda: f"{{{e(v)}}}",
            lambda: f"(IF {e()} THEN {e()} ELSE {e()})",
            lambda: f"(CASE {e()} -> {e()} [] OTHER -> {e()})",
            lambda: f"[a |-> {e(v)}]",
            lambda: f"{e(v)}[{e(v)}]",
            lambda: f"[{e(v)} EXCEPT ![{e(v)}] = {self.pick('@', e(v))}]",
            lambda: f"[{e(v)} -> {e(v)}]",
            lambda: f"({e(v)} \\X {e(v)})",
            lambda: f"{self.pick('SUBSET', 'UNION', 'DOMAIN')} ({e(v)})",
            lambda: f"{self.pick('Len', 'Head', 'Cardinality', 'ToString', 'PrintT', 'TLCEval', 'Seq')}({e(v)})",
            lambda: f"Assert({e(v)}, {e(v)})",
            lambda: f"SelectSeq({e(v)}, {self.arg(1, level, depth - 1, scope)})",
        ]
        if level >= 1:
            forms += [lambda: f"(ENABLED ({e(2)}))"]
        if level >= 2:
            forms += [*[lambda: f"({e(1)})'"] * 2, lambda: f"(UNCHANGED ({e(1)}))", lambda: f"[{e(2)}]_({e(1)})"]
        if level >= 3:
            forms += [
                lambda: f"({self.pick('[]', '<>')}({e(self.pick(0, 1, 1, 3))}))",
                lambda: f"({e(1)} ~> {e(1)})",
                lambda: f"([][{e(2)}]_({e(1)}))",
                lambda: f"(<><<{e(2)}>>_({e(1)}))",
                lambda: f"({self.pick('WF', 'SF')}_({e(1)})({e(2)}))",
                lambda: self.hiding(level, depth, scope),
            ]
        return self.r.choice(forms)()

    def labeled(self, level, depth, scope):
        """A label, mostly with the last of the names that are bound here as its arguments, which may be right."""
        bound = [n[0] for n in scope if n[0][0] in "bl" and n[0][1:].isdigit()]
        args = bound[self.r.randrange(len(bound) + 1) :]
        if self.r.random() < 0.1:
            args = [*args, self.simple(level, scope)] if self.r.random() < 0.5 else args[1:]
        name = self.pick("k1", "k2", "k3", self.name("k"), self.name("k"), self.name("k"))
        of = f"({', '.join(args)})" if args else ""
        return f"({name}{of} :: ({self.expr(level, depth - 1, scope)}))"

    def shape(self, level, depth, scope):
        """An expression of which the parts are known: each a path, how many arguments its last `!` takes, and its level."""
        kind, b, v = self.r.random(), self.name("b"), min(level, 2)
        if depth <= 0 or kind < 0.1:
            return self.expr(level, 1, scope), []

        def e(at=level, more=()):
            at = self.r.randrange(at + 1)
            text, parts = self.shape(at, depth - 1, [*scope, *more])
            return f"({text})", [("", at), *parts]

        def under(*parts):
            return [(pick + path, at) for pick, inner in parts for path, at in inner]

        if kind < 0.3:
            (one, p1), (two, p2) = e(v), e(v)
            op = self.pick("/\\", "=", "\\in", "\\/", "=>")
            return f"{one} {op} {two}", under((self.pick("!1", "!<<"), p1), (self.pick("!2", "!>>"), p2))
        if kind < 0.5:
            (of, p1), (body, p2) = e(min(v, 1)), e(level, [(b, 0, [])])
            text = f"{self.pick(chr(92) + 'A', chr(92) + 'E')} {b} \\in {of} : {body}"
            return text, under(("!1", p1), ("!(_)", p2))
        if kind < 0.6:
            (one, p1), (two, p2), (three, p3) = e(v), e(v), e(v)
            if self.r.random() < 0.5:
                return f"IF {one} THEN {two} ELSE {three}", under(("!1", p1), ("!2", p2), ("!3", p3))
            return f"CASE {one} -> {two} [] OTHER -> {three}", under(("!1!1", p1), ("!1!2", p2), ("!2!2", p3))
        if kind < 0.8:
            name, q = self.name("d"), self.name("p")
            (one, p1), (two, p2) = e(v, [(q, 0, [])]), e(level, [])
            return f"LET {name}({q}) == {one} IN {two}", under(("!1", p2), (f"!:!{name}(_)", p1))
        if kind < 0.9:
            (one, p1), (two, p2) = e(v), e(v)
            return self.pick(f"<<{one}, {two}>>", f"{{{one}, {two}}}", f"[a |-> {one}, b |-> {two}]", f"/\\ {one} /\\ {two}"), under(("!1", p1), ("!2", p2))
        k = self.name("k")
        (of, _), (body, parts) = e(0), e(level, [(b, 0, [])])
        return f"\\E {b} \\in {of} : {k}({b}) :: {body}", under((f"!{k}(_)", parts))

    def filled(self, path, scope):
        return re.sub("_", lambda _: self.simple(self.pick(0, 0, 0, 1), scope), path)

    def part(self, level, scope):
        """A part of what a name stands for: one that there is, or that there may be."""
        known = [(n[0], path) for n in scope for path, at in self.parts.get(n[0], []) if at <= level]
        if known and self.r.random() < 0.93:
            name, path = self.r.choice(known)
            return self.filled(name + path, scope)
        if self.r.random() < 0.85:
            return self.simple(level, scope)
        names = [n for n in scope if n[1] <= 3 and n[0][0] in "dfrtI<"]
        if not names:
            return self.simple(level, scope)
        name, _, params = self.r.choice(names)
        args = f"({', '.join(self.arg(a, 1, 1, scope) for a in params)})" if params and self.r.random() < 0.9 else ""
        picks = ["1", "1", "1", "2", "2", "3", "<<", ">>", ":", "@", "(", "((", "k1", "k2", self.simple(0, scope)]
        path = "".join(f"!{self.r.choice(picks)}" for _ in range(self.pick(1, 1, 1, 2, 2, 3)))
        path = path.replace("!((", f"!({self.simple(1, scope)}, {self.simple(1, scope)})")
        path = re.sub(r"!\((?=!|$)", lambda _: f"!({self.simple(1, scope)})", path)
        # A symbol or a number can't be a name's part here.
        return name + args + re.sub(r'!("a"|\{\}|0)', "!1", path)

    def fact(self, scope):
        return self.pick(self.simple(3, scope), self.part(3, scope), self.part(3, scope), self.expr(self.pick(0, 1, 2, 3), 1, scope))

    def facts(self, scope):
        """What follows `BY`, `USE` or `HIDE`."""
        given = ", ".join(self.fact(scope) for _ in range(self.pick(0, 1, 1, 2)))
        defined = [n[0] for n in scope if n[0][0] in "dfrI"]
        if defined and (not given or self.r.random() < 0.3):
            given += f" DEF {self.r.choice(defined)}"
        return given or "TRUE"

    def assumed(self, scope):
        """An `ASSUME`, the names that it declares, and what is known of them in it."""
        parts, names = [], []
        for _ in range(self.pick(1, 1, 2, 3)):
            kind = self.r.random()
            if kind < 0.35:
                name, (what, level) = self.name("b"), self.pick(("", 0), ("CONSTANT", 0), ("STATE", 1), ("ACTION", 2), ("VARIABLE", 1), ("TEMPORAL", 3))
                parts.append(f"NEW {what} {name}")
                names.append((name, level, []))
            elif kind < 0.45:
                name = self.name("b")
                parts.append(f"NEW {name} \\in {self.expr(self.pick(0, 1), 1, scope + names)}")
                names.append((name, 0, []))
            elif kind < 0.55:
                parts.append(self.pick("", "", "k1 :: ") + self.assumed(scope + names)[0])
            else:
                parts.append(self.expr(self.pick(0, 1, 2, 3), 1, scope + names))
        box = "[]" if self.r.random() < 0.05 else ""
        return f"{box}ASSUME {', '.join(parts)} {box}PROVE {self.expr(self.pick(0, 1, 2), 1, scope + names)}", names

    def proof(self, scope, depth, level=1):
        """The lines of a proof."""
        if depth <= 0 or self.r.random() < 0.3:
            return [self.pick("OBVIOUS", "OMITTED", f"BY {self.facts(scope)}", f"BY {self.facts(scope)}")]
        lines, scope = [], [*scope]
        for at in range(1, self.pick(1, 2, 3, 4) + 1):
            step = f"<{level}>{self.pick(at, at, at, '')}"
            kind, inside, after, proved = self.r.random(), [], [], True
            bound, below = self.name("b"), self.pick(0, 1, 1, 2, 3)
            in_set = f"{bound} \\in {self.expr(self.pick(0, 0, 1), 1, scope)}"
            if kind < 0.25:
                body = self.expr(below, 2, scope)
            elif kind < 0.4:
                body, inside = self.assumed(scope)
            elif kind < 0.5:
                body, after = self.assumed(scope)
                body = f"SUFFICES {body}"
            elif kind < 0.55:
                body = f"SUFFICES {self.expr(below, 2, scope)}"
            elif kind < 0.62:
                body = f"CASE {self.expr(below, 2, scope)}"
            elif kind < 0.7:
                body, after = f"PICK {in_set} : {self.expr(below, 2, [*scope, (bound, 0, [])])}", [(bound, 0, [])]
            elif kind < 0.76:
                body, after, proved = f"TAKE {in_set}", [(bound, 0, [])], False
            elif kind < 0.82:
                body, proved = f"{self.pick('HAVE', 'WITNESS')} {self.expr(self.pick(0, 1, 2), 1, scope)}", False
            elif kind < 0.9:
                text, name = self.definition(min(below, 2), 2, scope)
                body, after, proved = f"DEFINE {text}", [name], False
            else:
                body, proved = f"{self.pick('USE', 'USE', 'HIDE')} {self.facts(scope)}", False
            lines.append(f"{step} {body}")
            known = [] if step.endswith(">") else [(step, 4 if body.startswith(("DEFINE", "USE", "HIDE")) else 3, [])]
            if body.startswith(("CASE", "HAVE", "WITNESS")):
                self.parts[step] = [("!1", 2)]
            elif body.startswith("PICK"):
                self.parts[step] = [("!1", 1), ("!(_)", 2)]
            else:
                self.parts.pop(step, None)
            if proved and self.r.random() < 0.5:
                lines += self.proof(scope + known + inside, depth - 1, level + 1)
            scope += after + known
        lines.append(f"<{level}> QED")
        return lines + (self.proof(scope, depth - 1, level + 1) if self.r.random() < 0.5 else [])

    def used(self, level, depth, scope):
        names = [n for n in scope if n[2] and n[1] <= level]
        if not names:
            return self.expr(level, depth - 1, scope)
        name, _, params = self.r.choice(names)
        return f"{name}({', '.join(self.arg(a, level, depth - 1, scope) for a in params)})"

    def binding(self, level, depth, scope):
        b, v = self.name("b"), min(level, 2)
        inner = [*scope, (b, 0, [])]
        in_set = f"{b} \\in {self.expr(v, depth - 1, scope)}"
        if self.r.random() < 0.5:
            return f"({self.pick(chr(92) + 'A', chr(92) + 'E')} {in_set} : {self.expr(level, depth - 1, inner)})"
        body = self.expr(v, depth - 1, inner)
        choose = self.pick(f"(CHOOSE {in_set} : {body})", f"(CHOOSE {b} : {body})")
        return self.pick(f"{{{in_set} : {body}}}", f"{{{body} : {in_set}}}", f"[{in_set} |-> {body}]", choose)

    def hiding(self, level, depth, scope):
        names = [self.name("b") for _ in range(self.pick(1, 1, 2))]
        body = self.expr(level, depth - 1, [*scope, *[(b, 0, []) for b in names]])
        return f"({self.pick(chr(92) + 'EE', chr(92) + 'AA')} {', '.join(names)} : {body})"

    def let(self, level, depth, scope):
        v, kind = min(level, 2), self.r.random()
        p = self.name("p")
        if kind < 0.1:
            # An operator's symbol.
            op, q = self.pick("\\oplus", "\\odot", "++"), self.name("q")
            body = self.expr(v, depth - 1, [*scope, (op, 0, [0, 0]), (p, 0, []), (q, 0, [])])
            return f"(LET RECURSIVE _{op}_ {p} {op} {q} == {body} IN {self.expr(level, depth - 1, [*scope, (op, v, [0, 0])])})"
        if kind < 0.3:
            # With other definitions before, between and after.
            f = self.name("r")
            inner, parts = [*scope], []
            for at in range(4):
                if at == 1:
                    parts.append(f"RECURSIVE {f}(_)")
                    inner = [*inner, (f, 0, [0])]
                elif at == 3 or self.r.random() < 0.35:
                    text, name = self.definition(v, depth - 1, inner)
                    if at < 3:
                        parts.append(text)
                        inner = [*inner, name]
                if at == 2:
                    parts.append(f"{f}({p}) == {self.expr(v, depth - 1, [*inner, (p, 0, [])])}")
                    inner = [*[n for n in inner if n[0] != f], (f, v, [0])]
                if at == 3 and self.r.random() < 0.35:
                    parts.append(text)
                    inner = [*inner, name]
            return f"(LET {' '.join(parts)} IN {self.expr(level, depth - 1, inner)})"
        if kind < 0.38 and self.below:
            lines, names = self.instance(self.pick(*self.below), scope, False)
            return f"(LET {' '.join(lines)} IN {self.expr(level, depth - 1, [*scope, *names])})"
        if kind < 0.5:
            f = self.name("f")
            body = self.expr(v, depth - 1, [*scope, (f, 0, []), (p, 0, [])])
            bound = self.simple(v, scope)
            return f"(LET {f}[{p} \\in {bound}] == {body} IN {self.expr(level, depth - 1, [*scope, (f, v, [])])})"
        text, name = self.definition(level, depth - 1, scope)
        return f"(LET {text} IN {self.expr(level, depth - 1, [*scope, name])})"

    def arg(self, arity, level, depth, scope):
        if arity == 0:
            return self.expr(min(level, self.pick(0, 1, 1, 2)), depth, scope)
        names = [n[0] for n in scope if n[2] == [0] * arity]
        if names and self.r.random() < 0.6:
            return self.r.choice(names)
        params = [self.name("l") for _ in range(arity)]
        return f"LAMBDA {', '.join(params)} : {self.expr(min(level, 2), depth, scope + [(p, 0, []) for p in params])}"

    def params(self, arities, counts):
        return [(self.name("p"), 0, [0] * self.pick(*arities)) for _ in range(self.pick(*counts))]

    @staticmethod
    def head(name, params):
        shown = [p[0] + (f"({', '.join('_' * len(p[2]))})" if p[2] else "") for p in params]
        return name + (f"({', '.join(shown)})" if params else "")

    def definition(self, level, depth, scope):
        name, params = self.name("d"), self.params((0, 0, 0, 1, 1, 2), (0, 0, 1, 1, 2, 3))
        labels, self.labels = self.labels, True
        if self.r.random() < 0.3:
            params = [(p[0], 0, []) for p in params]
            body, parts = self.shape(level, 2, scope + params)
            args = f"({', '.join('_' * len(params))})" if params else ""
            self.parts[name] = [(args + path, at) for path, at in parts]
        else:
            body = self.expr(level, depth, scope + params)
        self.labels = labels
        return f"{self.head(name, params)} == {body}", (name, level, [len(p[2]) for p in params])

    def instance(self, module, scope, implicit):
        """Its lines, and the names they give. `implicit`: a definition may stand in for what the `WITH` leaves out."""
        name, declared, public = module
        params = self.params((0, 0, 1), (0, 0, 1, 2))
        inner = scope + params
        given, lines = [], []
        for what, level, arity in declared:
            if implicit and what not in self.taken and self.r.random() < 0.12:
                # Now and then with another number of arguments.
                own = arity if self.r.random() < 0.7 else [0] * self.pick(0, 1, 2)
                takes = [(self.name("p"), 0, []) for _ in own]
                lines.append(f"{self.head(what, takes)} == {self.expr(min(level, 1), 2, scope + takes)}")
                self.taken.add(what)
            if what in self.taken and self.r.random() < 0.9:
                continue
            up = level if self.r.random() < 0.9 else 2
            given.append(f"{what} <- {self.arg(len(arity), up, 2, inner) if arity else self.expr(up, 2, inner)}")
        own = self.name("I")
        lines += [f"{self.head(own, params)} == INSTANCE {name}" + (f" WITH {', '.join(given)}" if given else "")]
        shown = f"({', '.join('_' * len(params))})" if params and not any(p[2] for p in params) else ""
        for n, _, _ in public:
            if n in self.parts and bool(shown) == bool(params):
                self.parts[f"{own}!{n}"] = [(path, at) for path, at in self.parts[n]] if not shown else []
                self.parts[own] = [*self.parts.get(own, []), *[(f"{shown}!{n}{path}", at) for path, at in self.parts[n]]]
        if not params:
            return lines, [(f"{own}!{n}", level, takes) for n, level, takes in public]
        # As an argument `I!Op` takes the arguments of both. It is nothing else: no expression has this level.
        names = [(f"{own}!{n}", 4, [len(p[2]) for p in params] + takes) for n, _, takes in public]
        for n, level, takes in public:
            if self.r.random() < 0.4:
                d = self.name("d")
                of = ", ".join(self.arg(len(p[2]), 2, 1, scope) for p in params)
                args = ", ".join(self.arg(a, 2, 1, scope) for a in takes)
                lines.append(f"{d} == {own}({of})!{n}" + (f"({args})" if args else ""))
                names.append((d, level, []))
        return lines, names

    def taken_last(self, params):
        """SANY refuses an operator as the last parameter of a recursive one, so there are few."""
        return params if self.r.random() < 0.05 else [*params[:-1], (params[-1][0], 0, [])]

    def taking(self, level, scope):
        """Recursive operators that take operators: `RECURSIVE` says nothing of that, so before its definition each takes values."""
        made = [(self.name("r"), self.taken_last([(self.name("p"), 0, [0] * self.pick(0, 1, 1, 2)) for _ in range(self.pick(1, 2, 2, 3))])) for _ in range(self.pick(1, 1, 2))]
        lines = ["RECURSIVE " + ", ".join(f"{f}({', '.join('_' * len(params))})" for f, params in made)]
        known = {f: (f, 0, [0] * len(params)) for f, params in made}
        for f, params in made:
            shape = [len(p[2]) for p in params]
            known[f] = (f, 0, shape)
            own = ", ".join(p[0] for p in params)
            body = self.expr(level, 2, [*scope, *known.values(), *params])
            lines.append(f"{self.head(f, params)} == IF {self.expr(0, 1, scope + params)} THEN {f}({own}) ELSE {body}")
        return lines, [(f, level, known[f][2]) for f, _ in made]

    def unit(self, scope):
        """A unit's lines, and the names it gives."""
        kind, level = self.r.random(), self.pick(0, 1, 1, 2, 2, 3)
        v = min(level, 2)
        if kind < 0.07:
            return self.taking(v, scope)
        if kind < 0.12:
            f, g, p, q = self.name("r"), self.name("r"), self.name("p"), self.name("p")
            both = [(f, 0, [0]), (g, 0, [0])]
            lines = [f"RECURSIVE {f}(_), {g}(_)"]
            if self.r.random() < 0.4:
                d = self.name("d")
                lines.append(f"{d} == {self.expr(v, 2, scope + both)}")
                both.append((d, v, []))
            for name, param in ((f, p), (g, q)):
                lines.append(f"{name}({param}) == {self.expr(v, 2, [*scope, *both, (param, 0, [])])}")
            return lines, [(f, v, [0]), (g, v, [0])]
        if kind < 0.2:
            f, p = self.name("f"), self.name("p")
            body = self.expr(v, 2, [*scope, (f, 0, []), (p, 0, [])])
            return [f"{f}[{p} \\in {self.simple(v, scope)}] == {body}"], [(f, v, [])]
        if kind < 0.26:
            return [f"ASSUME {self.expr(0, 2, scope)}"], []
        if kind < 0.32:
            name, inside = self.name("t"), []
            body = self.expr(level, 2, scope)
            if self.r.random() < 0.3:
                body, self.parts[name] = self.shape(min(level, 2), 2, scope)
            elif self.r.random() < 0.5:
                body, inside = self.assumed(scope)
                self.parts[name] = [("!1", 2), ("!2", 2)]
            lines = [f"THEOREM {name} == {body}"]
            if self.r.random() < 0.6:
                lines += self.proof([*scope, (name, 3, []), *inside], 2)
            return lines, [(name, 3, [])]
        text, name = self.definition(level, 3, scope)
        return [text], [name]

    def module(self, name, below):
        constants = [(self.name("c"), 0, [0] * self.pick(0, 0, 1, 2)) for _ in range(self.r.randrange(3))]
        variables = [(self.name("v"), 1, []) for _ in range(2 if name == "T" else self.r.randrange(3))]
        lines = [f"---- MODULE {name} ----", f"EXTENDS {STANDARD}"]
        lines += [f"CONSTANT {self.head(c[0], [('', 0, []) for _ in c[2]]).replace('(', '(_').replace(', ', ', _')}" for c in constants]
        lines += [f"VARIABLE {v[0]}" for v in variables]
        scope, public = constants + variables, []
        self.below, self.taken = below, set()
        for module in below:
            for _ in range(self.r.randrange(1, 3)):
                more, names = self.instance(module, scope, True)
                lines += more
                scope = scope + names
        for _ in range(self.r.randrange(2, 7)):
            more, names = self.unit(scope)
            lines += more
            scope = scope + names
            public += names
        lines += ["Init == TRUE", "Next == TRUE"] if name == "T" else []
        return "\n".join([*lines, "====\n"]), (name, constants + variables, public)

    def spec(self):
        texts, below = {}, []
        for name in ("Low", "Mid")[: self.pick(0, 0, 1, 1, 2)]:
            texts[f"{name}.tla"], made = self.module(name, below if self.r.random() < 0.5 else [])
            below.append(made)
        texts["T.tla"], _ = self.module("T", below)
        return texts


TOKEN = re.compile(
    r"\(\*.*?\*\)|\\\*[^\n]*|\"[^\"\n]*\"|<\d+>\w+|[A-Za-z_]\w*|\\[a-zA-Z]+|/\\|\\/|\[\]|<>|~>|=>|<<|>>|==|[-+*/<>=#~'!@.,:()\[\]{}|]|\d+",
    re.S,
)
RESERVED = set(
    "MODULE EXTENDS CONSTANT CONSTANTS VARIABLE VARIABLES INSTANCE WITH LOCAL IF THEN ELSE LET IN CASE OTHER ASSUME THEOREM"
    " BY DEF DEFS DEFINE PROOF OBVIOUS OMITTED QED USE HIDE ONLY HAVE TAKE WITNESS PICK SUFFICES PROVE NEW LEMMA COROLLARY PROPOSITION"
    " STATE ACTION TEMPORAL AXIOM ASSUMPTION CHOOSE EXCEPT DOMAIN SUBSET UNION ENABLED UNCHANGED RECURSIVE LAMBDA TRUE FALSE BOOLEAN STRING".split()
)


def broken(r, text):
    """The text with one token changed, a definition moved, or an argument left out."""
    start = re.search(r"MODULE[^\n]*\n", text).end()
    tokens = [m for m in TOKEN.finditer(text, start) if not m[0].startswith(("(*", "\\*", '"'))]
    names = [m for m in tokens if re.match(r"[A-Za-z_]", m[0]) and m[0] not in RESERVED]
    if not names:
        return text
    at, other = r.choice(names), r.choice(names)[0]
    before, after = text[: at.start()], text[at.end() :]
    way = r.randrange(11)
    if way < 3:
        return before + other + after
    if way == 3:
        return f"{before}{at[0]}'{after}"
    if way == 4:
        return f"{before}({at[0]} + {other}'){after}"
    if way == 5:
        return f"{before}({r.choice(['[]', '<>', 'ENABLED ', 'UNCHANGED ', 'DOMAIN '])}{at[0]}){after}"
    if way == 6:
        between = [m for m in tokens if m[0] in ("=", "/\\", "\\/", "\\in", "=>", "+", "<", "\\cup")]
        if between:
            m = r.choice(between)
            return text[: m.start()] + r.choice(["~>", "=>", "/\\", "\\cdot", "=", "\\cup", ":>"]) + text[m.end() :]
    if way == 7:
        lines = text.split("\n")
        whole = [i for i, ln in enumerate(lines[:-1]) if re.match(r"[A-Za-z]\w*(\(.*\))? *==.*\S", ln) and not lines[i + 1].startswith(" ")]
        if whole:
            line = lines.pop(r.choice(whole))
            lines.insert(min(r.choice(whole), len(lines) - 1), line)
            return "\n".join(lines)
    if way == 8:
        return f"{before}{at[0]}!{r.choice(['1', '1', '2', '3', '<<', '>>', ':', '@', '1!1', '2!1', f'({other})'])}{after}"
    steps = [m for m in tokens if m[0][0] == "<" and m[0][1:2].isdigit()]
    if way == 9 and steps:
        m = r.choice(steps)
        return text[: m.start()] + r.choice([r.choice(steps)[0], m[0] + "!1", m[0] + "!2"]) + text[m.end() :]
    args = list(re.finditer(r", *\w+(?=[,)])", text[start:]))
    if not args:
        return text
    m = r.choice(args)
    return text[: start + m.start()] + text[start + m.end() :]


# Modules that only proofs use, and what a spec may have from them: SANY's jar has none.
PROOFS = r"TLAPS|\w*(?:Theorems|Induction)\w*"
STUBS = ["SMT", "Z3", "CVC3", "CVC4", "Yices", "veriT", "Spass", "Zenon", "Isa", "Auto", "Force", "Blast", "PTL", "LS4", "SlowZenon"]
STUBS = [f"{n} == TRUE" for n in STUBS] + [f"{n}T(x) == TRUE" for n in ("SMT", "Z3", "CVC4", "Zenon", "Isa")]
STUBS += ["IsaM(x) == TRUE", "IsaMT(x, y) == TRUE", "ExpandENABLED == TRUE", "ExpandCdot == TRUE", "AutoUSE == TRUE"]


def folder_of(f):
    """Its folder's modules, with the names that proofs have from elsewhere in a module `ProofStubs`."""
    texts = {}
    for other in f.parent.glob("*.tla"):
        text = other.read_text(errors="replace")

        def replaced(m):
            names = [n.strip() for n in m[1].split(",")]
            kept = [n for n in names if not re.fullmatch(PROOFS, n) or (f.parent / f"{n}.tla").exists() and n != "TLAPS"]
            return "EXTENDS " + ", ".join(kept if kept == names else [*kept, "ProofStubs"])

        texts[other.name] = re.sub(r"^ *EXTENDS\s+(\w+(?:\s*,\s*\w+)*)", replaced, text, flags=re.M)
    texts["ProofStubs.tla"] = "\n".join(["---- MODULE ProofStubs ----", *STUBS, "====\n"])
    return texts


def specs_of(folder, jar, tmp):
    """Its specs that SANY takes, each with the texts of its folder."""
    specs = []
    for f in sorted(Path(folder).resolve().rglob("*.tla")):
        text = f.read_text(errors="replace")
        if len(text) < 60_000 and re.search(r"MODULE[^\n]*\n", text):
            specs.append((f, folder_of(f)))
    # What is still unknown in one is the name of a theorem in a module that isn't here.
    for _ in range(4):
        paths = []
        for i, (f, texts) in enumerate(specs):
            own = Path(tmp, f"whole{i}")
            own.mkdir(exist_ok=True)
            for name, text in texts.items():
                (own / name).write_text(text)
            paths.append(str(own / f.name))
        said = sany(jar, paths)
        for (_, texts), (_, says) in zip(specs, said):
            unknown = sorted(set(re.findall(r"Unknown operator: `(\w+)'", says)))
            more = "".join(f"THEOREM {n} == TRUE\n" for n in unknown)
            texts["ProofStubs.tla"] = texts["ProofStubs.tla"].replace("====\n", more + "====\n")
    return [spec for spec, (stage, _) in zip(specs, said) if stage == "ok"]


def tlala(binary, path, config):
    try:
        r = subprocess.run([binary, "check", path, "--config", config, "--workers", "1"], capture_output=True, text=True, timeout=5)
    except subprocess.TimeoutExpired:
        return 0, ""
    return r.returncode, (r.stderr or r.stdout).strip()


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("what", choices=["made", "broken"])
    p.add_argument("tlala")
    p.add_argument("jar")
    p.add_argument("folder", nargs="?")
    p.add_argument("--count", type=int, default=1000)
    p.add_argument("--seed", type=int, default=1)
    a = p.parse_args()
    if (a.what == "broken") != bool(a.folder):
        p.error("`broken` takes a folder of specs, and `made` none")
    binary, jar = str(Path(a.tlala).resolve()), str(Path(a.jar).resolve())
    r = random.Random(a.seed)
    with tempfile.TemporaryDirectory() as tmp:
        whole = specs_of(a.folder, jar, tmp) if a.folder else []
        proofs = [spec for spec in whole if re.search(r"\bBY\b|\bOBVIOUS\b", spec[1][spec[0].name])]
        config = Path(tmp, "T.cfg")
        config.write_text("INIT Init\nNEXT Next\n")
        paths, was = [], {}
        for i in range(a.count):
            folder = Path(tmp, str(i))
            folder.mkdir()
            if whole:
                f, texts = r.choice(proofs if proofs and r.random() < 0.5 else whole)
                for name, text in texts.items():
                    (folder / name).write_text(text)
                (folder / f.name).write_text(broken(r, texts[f.name]))
                paths.append(str(folder / f.name))
                was[paths[-1]] = texts[f.name].splitlines()
            else:
                for name, text in Maker(r.random()).spec().items():
                    (folder / name).write_text(text)
                paths.append(str(folder / "T.tla"))
        with ThreadPoolExecutor(8) as pool:
            theirs = pool.submit(sany, jar, paths)
            ours = list(pool.map(lambda f: tlala(binary, f, str(config)), paths))
        seen, wrong = collections.Counter(), []
        for path, (stage, says), (code, said) in zip(paths, theirs.result(), ours):
            if stage not in ("ok", "Semantic"):
                seen["not parsed by SANY"] += 1
            elif code in (3, 4):
                seen["not read by tlala"] += 1
            elif (stage == "ok") == (code != 1) and 0 <= code < 100:
                seen["refused" if code == 1 else "taken"] += 1
            else:
                if whole:
                    now = Path(path).read_text(errors="replace").splitlines()
                    texts = [path, *(ln for ln in difflib.unified_diff(was[path], now, n=0, lineterm="") if ln[:3] not in ("---", "+++"))]
                else:
                    texts = [f.read_text(errors="replace") for f in sorted(Path(path).parent.glob("*.tla"))]
                wrong.append((sum(map(len, texts)), "\n".join([f"SANY: {stage} {says[:300]}", f"tlala: {code} {said[:200]}", *texts])))
    print(", ".join(f"{n} {what}" for what, n in sorted(seen.items())) + f", {len(wrong)} differ")
    for _, text in sorted(wrong)[:5]:
        print(f"\n{text.replace(tmp, '')}")
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
