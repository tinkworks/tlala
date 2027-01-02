#!/usr/bin/env python3
"""Random specs on TLC 1.7.4 and tlala, and the smallest form of each one they disagree about.

    python3 -I compare/random_specs.py <tla2tools.jar> <tlala> values --seed 1 --count 2000
    python3 -I compare/random_specs.py <tla2tools.jar> <tlala> specs --seed 1 --count 300

values: expressions without variables, by what `ToString` says of each, or that it is an error.
specs: state machines, by verdict, distinct states and the length of a counterexample to an invariant.

A seed gives the same specs each time. By hand: it needs Java. What it finds gets a line in tests/checks.
"""

import argparse
import os
import random
import re
import subprocess
import tempfile
import threading
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

I, B, S, M = "int", "bool", "str", "model"
ACT, TEMP, SPEC = "act", "temp", "spec"
HERE = Path(__file__).resolve().parent
HEAD = "EXTENDS Integers, Sequences, FiniteSets, TLC\n"


class Node:
    """An expression: its type, its text with `$0`, `$1` for its parts, and those."""

    __slots__ = ("kids", "text", "ty")

    def __init__(self, ty, text, *kids):
        self.ty, self.text, self.kids = ty, text, kids

    def __str__(self):
        return re.sub(r"\$(\d+)", lambda m: str(self.kids[int(m[1])]), self.text)

    def size(self):
        return 1 + sum(k.size() for k in self.kids)


def is_a(ty, kind):
    return isinstance(ty, tuple) and ty[0] == kind


def fields(ty, sign):
    """A record of type `ty`, or with ` : ` a set of them, with `$0` for its first field."""
    return "[" + ", ".join(f"{n}{sign}${i}" for i, (n, _) in enumerate(ty[1])) + "]"


class Gen:
    """Makes expressions of a given type; now and then, with `wrong`, one of another."""

    def __init__(self, rng, wrong=0.02, states=False):
        self.r, self.wrong, self.states, self.names = rng, wrong, states, 0
        self.ops = []  # defined operators: name, parameter types, result type

    def fresh(self):
        self.names += 1
        return f"v{self.names}"

    def type(self, depth=2):
        flat = [I, I, I, B, S, M]
        if depth == 0:
            return self.r.choice(flat)
        inner = lambda: self.type(depth - 1)  # noqa: E731
        return self.r.choice([
            lambda: self.r.choice(flat),
            lambda: ("set", inner()),
            lambda: ("seq", inner()),
            lambda: ("fun", self.r.choice([I, S, M]), inner()),
            lambda: ("rec", (("a", inner()), ("b", inner()))),
            lambda: ("tup", (inner(), inner())),
        ])()

    def literal(self, ty):
        r = self.r
        if ty == I:
            return Node(I, r.choice(["0", "1", "2", "3", "(-1)"]))
        if ty == B:
            return Node(B, r.choice(["TRUE", "FALSE"]))
        if ty == S:
            return Node(S, r.choice(['"a"', '"b"']))
        if ty == M:
            return Node(M, r.choice(["m1", "m2"]))
        if ty[0] == "set":
            return Node(ty, "{}") if r.random() < 0.3 else Node(ty, "{$0}", self.literal(ty[1]))
        if ty[0] == "seq":
            return Node(ty, "<<>>") if r.random() < 0.3 else Node(ty, "<<$0>>", self.literal(ty[1]))
        if ty[0] == "fun":
            return Node(ty, f"[{self.fresh()} \\in $0 |-> $1]", self.domain(ty[1]), self.literal(ty[2]))
        if ty[0] == "rec":
            return Node(ty, fields(ty, " |-> "), *(self.literal(t) for _, t in ty[1]))
        return Node(ty, "<<$0, $1>>", *(self.literal(t) for t in ty[1]))

    def domain(self, key):
        return Node(("set", key), {I: "(1..2)", S: '{"a", "b"}', M: "{m1, m2}", B: "BOOLEAN"}[key])

    def expr(self, ty, depth, scope):
        r = self.r
        if r.random() < self.wrong:
            ty2 = self.type(1)
            node = self.expr(ty2, min(depth, 1), scope)
            return Node(ty, "$0", node)
        known = [n for n, t in scope if t == ty]
        if depth <= 0:
            return Node(ty, r.choice(known)) if known and r.random() < 0.75 else self.literal(ty)
        if known and r.random() < 0.25:
            return Node(ty, r.choice(known))
        d = depth - 1
        e = lambda t: self.expr(t, d, scope)  # noqa: E731
        ways = [*self.any(ty, d, scope, e), *self.of(ty, d, scope, e)]
        return r.choice(ways)()

    def bind(self, ty, d, scope, body, text, **kw):
        """`text` with a new name in the place of `#`, bound to what is in `$0`, and `body` as `$1`."""
        name = self.fresh()
        source = kw.get("source") or self.expr(("set", ty), d, scope)
        return Node(kw["out"], text.replace("#", name), source, self.expr(body, d, [*scope, (name, ty)]))

    def any(self, ty, d, scope, e):
        r = self.r
        ways = [
            lambda: Node(ty, "(IF $0 THEN $1 ELSE $2)", e(B), e(ty), e(ty)),
            lambda: Node(ty, "(CASE $0 -> $1 [] OTHER -> $2)", e(B), e(ty), e(ty)),
            lambda: Node(ty, "(CASE $0 -> $1 [] $2 -> $3)", e(B), e(ty), e(B), e(ty)),
            lambda: Node(ty, "Head($0)", e(("seq", ty))),
            lambda: Node(ty, "$0[$1]", e(("seq", ty)), e(I)),
            lambda: Node(ty, "$0.a", e(("rec", (("a", ty), ("b", self.type(0)))))),
            lambda: Node(ty, "$0[2]", e(("tup", (self.type(0), ty)))),
        ]
        if self.states and r.random() < 0.95:
            # A state machine that soon fails says little, so most of its parts have a value.
            ways = ways[:2]
        key = r.choice([I, S, M])
        if not self.states or r.random() < 0.1:
            ways.append(lambda: Node(ty, "$0[$1]", e(("fun", key, ty)), e(key)))
        if self.states:
            known = [n for n, t in scope if t == ("fun", M, ty)]
            ways += [lambda n=n: Node(ty, f"{n}[$0]", e(M)) for n in known] * 2

        def let():
            t, n = self.type(1), self.fresh()
            return Node(ty, f"(LET {n} == $0 IN $1)", e(t), self.expr(ty, d, [*scope, (n, t)]))

        def let_op():
            t, u, n, p = self.type(1), self.type(1), self.fresh(), self.fresh()
            body = self.expr(u, d, [*scope, (p, t)])
            use = self.expr(ty, d, [*scope, (f"{n}({self.literal(t)})", u)])
            return Node(ty, f"(LET {n}({p}) == $0 IN $1)", body, use)

        def choose():
            return self.bind(ty, d, scope, B, "(CHOOSE # \\in $0 : $1)", out=ty)

        ways += [let, let_op] if self.states and r.random() < 0.9 else [let, let_op, choose]
        for name, params, out in self.ops:
            if out == ty:
                args = ", ".join(f"${i}" for i in range(len(params)))
                ways.append(lambda n=name, p=params, a=args: Node(ty, f"{n}({a})" if p else n, *(e(t) for t in p)))
        return ways

    def of(self, ty, d, scope, e):
        r = self.r
        if ty == I:
            two = lambda op: lambda: Node(I, f"($0 {op} $1)", e(I), e(I))  # noqa: E731
            safe = self.states and r.random() < 0.95
            return [two(o) for o in (("+", "-", "+", "*") if safe else ("+", "-", "*", "%", "\\div"))] + [
                lambda: Node(I, "(-$0)", e(I)),
                lambda: Node(I, "($0 ^ 2)", e(I)),
                lambda: Node(I, "Cardinality($0)", e(("set", self.type(1)))),
                lambda: Node(I, "Len($0)", e(("seq", self.type(1)))),
            ]
        if ty == B:
            return self.conditions(d, scope, e) * 2
        if ty in (S, M):
            return [lambda: self.literal(ty)]
        return getattr(self, ty[0])(ty, d, scope, e)

    def conditions(self, d, scope, e):
        r = self.r
        t = self.type(1)
        ways = [lambda o=o: Node(B, f"($0 {o} $1)", e(B), e(B)) for o in ("/\\", "\\/", "=>", "<=>")]
        ways += [lambda o=o: Node(B, f"($0 {o} $1)", e(I), e(I)) for o in ("<", "<=", ">", ">=")]
        ways += [lambda o=o: Node(B, f"($0 {o} $1)", e(t), e(t)) for o in ("=", "#")]
        ways += [
            lambda: Node(B, "(~$0)", e(B)),
            lambda: Node(B, "($0 \\subseteq $1)", e(("set", t)), self.large(("set", t), d, scope)),
            lambda: Node(B, "IsFiniteSet($0)", self.large(("set", t), d, scope)),
        ]
        ways += [lambda o=o: Node(B, f"($0 {o} $1)", e(t), self.large(("set", t), d, scope)) for o in ("\\in", "\\in", "\\notin")]
        ways += [lambda q=q: self.bind(t, d, scope, B, f"(\\{q} # \\in $0 : $1)", out=B) for q in ("A", "E")]

        def tuple_bound():
            x, y, u = self.fresh(), self.fresh(), self.type(0)
            src = e(("set", ("tup", (t, u))))
            q = r.choice("AE")
            return Node(B, f"(\\{q} <<{x}, {y}>> \\in $0 : $1)", src, self.expr(B, d, [*scope, (x, t), (y, u)]))

        return [*ways, tuple_bound]

    def large(self, ty, d, scope):
        """A set to ask of what is in it, which may be too large to list."""
        t, r = ty[1], self.r
        if r.random() < 0.4:
            return self.expr(ty, d, scope)
        d = max(d - 1, 0)
        big = lambda u: self.large(("set", u), d, scope)  # noqa: E731
        ways = [
            lambda: Node(ty, "($0 \\cup $1)", big(t), big(t)),
            lambda: Node(ty, "($0 \\cap $1)", big(t), big(t)),
            lambda: Node(ty, "($0 \\ $1)", big(t), big(t)),
            lambda: Node(ty, "(UNION {$0, $1})", big(t), big(t)),
            lambda: Node(ty, "(UNION {$0})", big(t)),
            lambda: self.bind(t, d, scope, B, "{# \\in $0 : $1}", out=ty, source=big(t)),
        ]
        if d == 0:
            ways = [lambda: self.expr(ty, 0, scope)]
        own = {I: ["Nat", "Int"], S: ["STRING"], B: ["BOOLEAN"]}.get(t, [])
        ways += [lambda n=n: Node(ty, n) for n in own] * 2
        if is_a(t, "set"):
            ways += [lambda: Node(ty, "(SUBSET $0)", big(t[1]))] * 3
        if is_a(t, "seq"):
            ways += [lambda: Node(ty, "Seq($0)", big(t[1]))] * 3
        if is_a(t, "fun"):
            ways += [lambda: Node(ty, "[$0 -> $1]", self.domain(t[1]), big(t[2]))] * 3
        if is_a(t, "rec"):
            ways += [lambda: Node(ty, fields(t, " : "), *(big(u) for _, u in t[1]))] * 3
        if is_a(t, "tup"):
            ways += [lambda: Node(ty, "($0 \\X $1)", big(t[1][0]), big(t[1][1]))] * 3
        return r.choice(ways)()

    def set(self, ty, d, scope, e):
        t, r = ty[1], self.r
        u = self.type(1)
        ways = [lambda o=o: Node(ty, f"($0 {o} $1)", e(ty), e(ty)) for o in ("\\cup", "\\cap", "\\")]
        ways += [
            lambda: Node(ty, "{$0, $1}", e(t), e(t)),
            lambda: Node(ty, "{$0}", e(t)),
            lambda: Node(ty, "{$0, $1, $2}", e(t), e(t), e(t)),
            lambda: self.bind(t, d, scope, B, "{# \\in $0 : $1}", out=ty),
            lambda: self.bind(u, d, scope, t, "{$1 : # \\in $0}", out=ty),
            lambda: Node(ty, "(UNION $0)", e(("set", ty))),
            lambda: Node(ty, "(UNION {$0, $1})", e(ty), e(ty)),
            lambda: Node(ty, "($0 \\cap $1)", e(ty), self.large(ty, d, scope)),
            lambda: Node(ty, "($0 \\ $1)", e(ty), self.large(ty, d, scope)),
        ]
        if t == I:
            ways += [lambda: Node(ty, "($0..$1)", e(I), e(I))] * 3
            ways.append(lambda: Node(ty, "(DOMAIN $0)", e(("seq", u))))
        if t in (I, S, M):
            ways.append(lambda: Node(ty, "(DOMAIN $0)", e(("fun", t, u))))
        small = lambda x: Node(("set", x), "{$0}", self.literal(x)) if r.random() < 0.5 else self.domain(x) if x in (I, S, M, B) else self.literal(("set", x))  # noqa: E731, E501
        if is_a(t, "set"):
            ways += [lambda: Node(ty, "(SUBSET $0)", small(t[1]))] * 2
        if is_a(t, "fun"):
            ways += [lambda: Node(ty, "[$0 -> $1]", self.domain(t[1]), small(t[2]))] * 2
        if is_a(t, "rec"):
            ways += [lambda: Node(ty, fields(t, " : "), *(small(u) for _, u in t[1]))] * 2
        if is_a(t, "tup"):
            ways += [lambda: Node(ty, "($0 \\X $1)", small(t[1][0]), small(t[1][1]))] * 2
        return ways

    def seq(self, ty, d, scope, e):
        t = ty[1]
        ways = [
            lambda: Node(ty, "<<$0, $1>>", e(t), e(t)),
            lambda: Node(ty, "<<$0>>", e(t)),
            lambda: Node(ty, "Append($0, $1)", e(ty), e(t)),
            lambda: Node(ty, "($0 \\o $1)", e(ty), e(ty)),
            lambda: Node(ty, "Tail($0)", e(ty)),
            lambda: Node(ty, "SubSeq($0, $1, $2)", e(ty), e(I), e(I)),
            lambda: Node(ty, "[$0 EXCEPT ![$1] = $2]", e(ty), e(I), e(t)),
            lambda: self.bind(I, d, scope, t, "[# \\in $0 |-> $1]", out=ty, source=self.domain(I)),
        ]

        def select():
            n = self.fresh()
            return Node(ty, f"SelectSeq($0, LAMBDA {n} : $1)", e(ty), self.expr(B, d, [*scope, (n, t)]))

        if self.states and self.r.random() < 0.9:
            ways = [ways[0], ways[1], ways[2], ways[3], ways[7]]
        return [*ways, select]

    def fun(self, ty, d, scope, e):
        k, t = ty[1], ty[2]
        return [
            lambda: self.bind(k, d, scope, t, "[# \\in $0 |-> $1]", out=ty, source=self.domain(k)),
            lambda: self.bind(k, d, scope, t, "[# \\in $0 |-> $1]", out=ty),
            lambda: Node(ty, "[$0 EXCEPT ![$1] = $2]", e(ty), e(k), e(t)),
            lambda: Node(ty, "($0 :> $1)", e(k), e(t)),
            lambda: Node(ty, "($0 @@ $1)", e(ty), e(ty)),
            lambda: self.bind(ty, d, scope, B, "(CHOOSE # \\in [$0 -> {$1}] : TRUE)", out=ty, source=self.domain(k))
            if t == B else self.literal(ty),
        ]

    def rec(self, ty, d, scope, e):
        (_, t), (_, u) = ty[1]
        return [
            lambda: Node(ty, "[a |-> $0, b |-> $1]", e(t), e(u)),
            lambda: Node(ty, "[$0 EXCEPT !.a = $1]", e(ty), e(t)),
            lambda: Node(ty, "[$0 EXCEPT !.b = $1, !.a = $2]", e(ty), e(u), e(t)),
        ]

    def tup(self, ty, d, scope, e):
        t, u = ty[1]
        return [
            lambda: Node(ty, "<<$0, $1>>", e(t), e(u)),
            lambda: Node(ty, "[$0 EXCEPT ![1] = $1]", e(ty), e(t)),
        ]


# --- running

CONSTANTS = "CONSTANTS m1, m2\n"
MODELS = "CONSTANTS\n    m1 = m1\n    m2 = m2\n"


def module(exprs, head=HEAD):
    lines = "".join(f'ASSUME PrintT(<<"@", {i}, ToString({e}), "@">>)\n' for i, e in enumerate(exprs))
    return f"---- MODULE T ----\n{head}{CONSTANTS}{lines}====\n"


class Tlc:
    """A JVM that stays up and answers for one folder after the other (Values.java)."""

    def __init__(self, jar, classes):
        self.tmp = tempfile.TemporaryDirectory()
        cmd = ["java", "-Xmx800m", "-Xss64m", "-XX:+UseSerialGC", f"-Djava.io.tmpdir={self.tmp.name}"]
        cmd += ["-cp", f"{jar}{os.pathsep}{classes}", "Values"]
        self.p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    def ask(self, folder):
        self.p.stdin.write(folder + "\n")
        self.p.stdin.flush()
        slow = threading.Timer(60, self.p.kill)
        slow.start()
        out = []
        for line in self.p.stdout:
            if line == "!!DONE\n":
                break
            out.append(line)
        else:
            out.append("!!SLOW")
        slow.cancel()
        return "".join(out)

    def alive(self):
        return self.p.poll() is None


class Run:
    def __init__(self, jar, tlala):
        self.jar, self.tlala = str(Path(jar).resolve()), tlala and str(Path(tlala).resolve())
        self.classes = tempfile.TemporaryDirectory()
        subprocess.run(["javac", "-cp", self.jar, "-d", self.classes.name, str(HERE / "Values.java")], check=True)
        self.mine = threading.local()

    def fresh(self):
        """Ends this thread's JVM, so that the next question starts one."""
        if getattr(self.mine, "tlc", None):
            self.mine.tlc.p.kill()
            self.mine.tlc = None

    def tlc_values(self, exprs):
        """TLC's value or `error` of each, and why."""
        if not getattr(self.mine, "tlc", None) or not self.mine.tlc.alive():
            self.mine.tlc = Tlc(self.jar, self.classes.name)
        with tempfile.TemporaryDirectory() as d:
            Path(d, "T.tla").write_text(module(exprs))
            Path(d, "T.cfg").write_text(MODELS)
            text = self.mine.tlc.ask(d)
        if "!!SLOW" in text:
            return [("slow", "")] * len(exprs)
        if "!!BROKEN" in text:
            if len(exprs) == 1:
                return [("syntax", text[text.index("!!BROKEN"):][:300])]
            return [self.tlc_values([e])[0] for e in exprs]
        failed = {int(n): why for n, why in re.findall(r"^!!FAIL (\d+) (.*)$", text, re.M)}
        got = said(text)
        return [(got[i], "") if i in got else ("error", failed.get(i, "")) for i in range(len(exprs))]

    def tlala_values(self, exprs):
        """The same of tlala, which stops at the first that fails."""
        out = []
        while len(out) < len(exprs):
            todo = exprs[len(out) :]
            with tempfile.TemporaryDirectory() as d:
                Path(d, "T.tla").write_text(module(todo))
                Path(d, "T.cfg").write_text(MODELS)
                cmd = [self.tlala, "check", "T.tla", "--config", "T.cfg", "--workers", "1"]
                try:
                    p = subprocess.run(cmd, cwd=d, capture_output=True, text=True, timeout=20)
                    text, code = p.stdout + p.stderr, p.returncode
                except subprocess.TimeoutExpired as e:
                    text, code = (e.stdout or b"").decode(), "slow"
            got = said(text)
            n = 0
            while n in got:
                out.append((got[n], ""))
                n += 1
            if code == 1 and len(todo) > 1:
                # Nothing of the module is worked out then, whichever of them is at fault.
                return [*out, *(self.tlala_values([e])[0] for e in todo[n:])]
            if n < len(todo):
                why = " | ".join(ln for ln in text.splitlines() if ln.startswith(("Error", "T.tla", "thread")))[:300]
                out.append(({"slow": "slow", 1: "syntax", 5: "error"}.get(code, f"exit {code}"), why))
        return out


def said(text):
    """The values printed, by their number."""
    text = re.sub(r"\s+", " ", text)
    return {int(n): v for n, v in re.findall(r'<<\s*"@", (\d+), "(.*?)", "@"\s*>>', text)}


# --- making it smaller


def smaller(node):
    """Forms of `node` with less in them: a part of its own type in its place, or a plain value."""
    for k in node.kids:
        if k.ty == node.ty:
            yield k
    plain = {I: ["0", "1", "2"], B: ["TRUE", "FALSE"], S: ['"a"'], M: ["m1"], ACT: ["TRUE", "UNCHANGED vars"]}.get(node.ty, [])
    if is_a(node.ty, "set"):
        plain = ["{}"]
    if is_a(node.ty, "seq"):
        plain = ["<<>>"]
    if node.size() > 1 or (node.text not in plain):
        for p in plain:
            if p != node.text:
                yield Node(node.ty, p)
    if node.ty == SPEC:
        # Without a line of the config, or one of what is fair.
        text, cfg = node.text.split("@@@\n")
        lines = cfg.split("\n")
        for i in range(2, len(lines)):
            yield Node(SPEC, text + "@@@\n" + "\n".join(lines[:i] + lines[i + 1 :]), *node.kids)
        for part in re.findall(r" /\\ [WS]F_.*?(?= /\\ [WS]F|\n)", text):
            yield Node(SPEC, node.text.replace(part, "", 1), *node.kids)
    if node.size() > 2 and not isinstance(node.ty, str):
        gen = Gen(random.Random(1))
        yield gen.literal(node.ty)
    for i, k in enumerate(node.kids):
        for s in smaller(k):
            yield Node(node.ty, node.text, *node.kids[:i], s, *node.kids[i + 1 :])


def weight(node):
    return node.size() * 100 + len(str(node))


def shrink(node, still, rounds=60, width=24):
    """The smallest form found that is `still` wrong; `still` takes a list and answers for each."""
    for _ in range(rounds):
        best = weight(node)
        tries = sorted((s for s in smaller(node) if weight(s) < best), key=weight)[: width * 6]
        for i in range(0, len(tries), width):
            part = tries[i : i + width]
            hit = next((s for s, ok in zip(part, still(part)) if ok), None)
            if hit:
                node = hit
                break
        else:
            return node
    return node


# --- values


def disagree(run, nodes, theirs=None):
    texts = [str(n) for n in nodes]
    out = [[m, t, w, u] for (m, w), (t, u) in zip(run.tlala_values(texts), theirs or run.tlc_values(texts))]
    # The same value may be written in two ways (`0..1`, `{0, 1}`), so tlala is asked whether TLC's is its own.
    ask = [i for i, (m, t, _, _) in enumerate(out) if kind(m, t) == "other"]
    if ask:
        same = run.tlala_values([f"({texts[i]}) = ({out[i][1]})".replace('\\"', '"').replace("\\\\", "\\") for i in ask])
        for i, (is_same, _) in zip(ask, same):
            if is_same == "TRUE":
                out[i][0] = out[i][1]
    return out


def kind(m, t):
    """How bad it is that tlala says `m` where TLC says `t`."""
    if m == t or "slow" in (m, t):
        return None
    if t in ("error", "syntax"):
        return None if m in ("error", "syntax") else "accepts"
    return "refuses" if m in ("error", "syntax") else "other"


def values(run, args):
    batch = 100

    def work(at):
        gen = Gen(random.Random(f"{args.seed}/{at}"), wrong=args.wrong)
        nodes = [gen.expr(gen.type(2), gen.r.choice([2, 3, 3, 4]), []) for _ in range(batch)]
        nodes = [n for n in nodes if len(str(n)) < 700]
        found = []
        for n, (m, t, w, u) in zip(nodes, disagree(run, nodes)):
            if kind(m, t) and kind(m, t) in args.only:
                found.append((kind(m, t), n))
        return len(nodes), found

    def least(item):
        what, n = item
        small = shrink(n, lambda part: [kind(m, t) == what for m, t, _, _ in disagree(run, part)])
        return what, small, disagree(run, [small])[0]

    with ThreadPoolExecutor(args.jobs) as pool:
        done = list(pool.map(work, range(max(1, args.count // batch))))
        found = [f for _, fs in done for f in fs]
        print(f"{sum(n for n, _ in done)} expressions, {len(found)} disagree", flush=True)
        seen = set()
        for what, small, (m, t, w, u) in pool.map(least, found[: args.shrink]):
            key = re.sub(r"v\d+", "v", str(small))
            if key not in seen:
                seen.add(key)
                print(f"\n{what}: {small}\n  tlala: {m[:200]} {w[:200]}\n  TLC:   {t[:200]} {u[:300]}", flush=True)


# One value of each kind, and sets to ask of what is in them.
KINDS = ["0", "1", "TRUE", '"a"', '""', "m1", "{}", "{1}", '{"a"}', "{1, 2}", "{{}}", "1..2", "SUBSET {1}", "<<>>", "<<1>>", '<<"b">>']
KINDS += ["<<1, 2>>", "<<m1, m2>>", "[a |-> 1]", "[b |-> 1]", "[a |-> 1, b |-> 2]", '[a |-> "x", b |-> 2]', "[i \\in {} |-> 1]"]
KINDS += ["[i \\in {2} |-> 1]", "[i \\in {0, 1} |-> 1]", "[i \\in {m1} |-> 1]", "[i \\in {m1, m2} |-> 1]", "[i \\in {{}} |-> 1]"]
KINDS += ["[i \\in {TRUE} |-> 1]", '[i \\in {"a", "b"} |-> i]', "[i \\in {<<1>>, <<2>>} |-> 1]"]
SETS = ["Nat", "Int", "STRING", "BOOLEAN", "{}", "{m1}", "{m1, 1}", "Seq({})", "Seq({1})", "Seq(Nat)", "SUBSET {}", "SUBSET {1}", "SUBSET Nat"]
SETS += ["[{} -> {}]", "[{} -> {1}]", "[{} -> Nat]", "[{1} -> {}]", "[{1} -> {1}]", "[{1} -> Nat]", '[{"a"} -> {1}]', "[{m1} -> {1}]"]
SETS += ["[{1, 2} -> {1, 2}]", '[{"a", "b"} -> Nat]', "[a : {}, b : {}]", "[a : {1}]", "[a : {1}, b : {2}]", "[a : Nat, b : {}]", "[a : Nat, b : Nat]"]
SETS += ["{} \\X {}", "{1} \\X {2}", "{1} \\X {}", "Nat \\X Nat", "{1} \\X {2} \\X {3}", "Nat \\cup {1}", "Nat \\cap {1}", "{1} \\ Nat", "Nat \\ {1}"]
SETS += ["{n \\in Nat : n > 1}", "UNION {{1}, {2}}", "UNION {Nat}", "0..1", "2..1"]


def every_pair():
    """Every two kinds of value against each other, and each against every kind of set."""
    texts = [f"({a}) = ({b})" for a in KINDS for b in KINDS]
    texts += [f"Cardinality({{{a}, {b}}})" for a in KINDS for b in KINDS]
    texts += [f"({a}) \\in {{{b}, {b}}}" for a in KINDS for b in KINDS]
    texts += [f"({a}) \\in ({b})" for a in KINDS for b in SETS]
    texts += [f"({a}) \\subseteq ({b})" for a in KINDS + SETS for b in SETS]
    texts += [f"({a}) = ({b})" for a in SETS for b in SETS]
    texts += [f"[({a}) EXCEPT ![{b}] = 7]" for a in KINDS for b in KINDS]
    texts += [f"({a})[{b}]" for a in KINDS for b in KINDS]
    texts += [f"{f}({a})" for a in KINDS + SETS for f in ("DOMAIN ", "Len", "Head", "Tail", "Cardinality", "IsFiniteSet", "UNION ")]
    texts += [f"({a}) {o} ({b})" for a in KINDS for b in KINDS for o in ("\\cup", "\\cap", "\\", "\\o", "@@", "+", "/\\")]
    texts += [f"{{x \\in {{{a}}} : TRUE}} = {{y : y \\in {{{b}}}}}" for a in KINDS for b in KINDS]
    return [Node(B, t) for t in texts]


def pairs(run, args):
    nodes = every_pair()
    with ThreadPoolExecutor(args.jobs) as pool:
        parts = [nodes[i : i + 100] for i in range(0, len(nodes), 100)]
        found = [(kind(m, t), n, m, t, w, u) for part, out in zip(parts, pool.map(lambda p: disagree(run, p), parts)) for n, (m, t, w, u) in zip(part, out)]
    found = [f for f in found if f[0] in args.only]
    print(f"{len(nodes)} expressions, {len(found)} disagree")
    for what, n, m, t, w, u in found:
        print(f"{what}\t{n}\ttlala: {m} {w[:120]}\tTLC: {t} {u[-140:]}")


# --- state machines

SMALL = {
    I: "$ \\in -3..4",
    ("set", I): "$ \\subseteq -3..4",
    ("seq", I): "(Len($) < 3 /\\ \\A i \\in DOMAIN $ : $[i] \\in -3..4)",
    ("fun", M, I): "\\A i \\in DOMAIN $ : $[i] \\in -3..4",
    ("rec", (("a", I), ("b", B))): "$.a \\in -3..4",
}
KEPT = [I, I, I, B, S, M, ("set", I), ("set", M), ("seq", I), ("fun", M, I), ("fun", M, B), ("rec", (("a", I), ("b", B)))]


class Machine(Gen):
    """Makes state machines: variables of small types, an `Init`, a `Next` of a few actions, and what to check."""

    def spec(self):
        r = self.r
        self.vars = [(n, r.choice(KEPT)) for n in "xyz"[: r.choice([1, 2, 2, 3])]]
        names = [n for n, _ in self.vars]
        all_vars = f"<<{', '.join(names)}>>"
        lines, kids, cfg = [], [], ["SPECIFICATION Spec", "CONSTRAINT Small"]

        def part(name, node, *more):
            lines.append(f"{name} == ${len(kids)}")
            kids.append(node)
            cfg.extend(more)

        for i in range(r.choice([0, 0, 1, 2])):
            ty, params = self.type(1), [self.type(0) for _ in range(r.choice([0, 1, 1]))]
            own = [(self.fresh(), t) for t in params]
            head = f"D{i}({', '.join(n for n, _ in own)})" if own else f"D{i}"
            part(head, self.expr(ty, 2, [*self.vars, *own]))
            self.ops.append((f"D{i}", params, ty))
        part("Init", self.action(self.vars, 1, [], init=True))
        for i in range(r.choice([0, 1, 1, 2])):
            self.able(i, part)
        acts = []
        for i in range(r.choice([1, 2, 2, 3])):
            if r.random() < 0.4:
                t, n = r.choice([I, M, B]), self.fresh()
                part(f"A{i}({n})", self.action(self.vars, 2, [*self.vars, (n, t)]))
                m = self.fresh()
                acts.append(f"\\E {m} \\in {self.domain(t)} : A{i}({m})")
            else:
                part(f"A{i}", self.action(self.vars, 2, self.vars))
                acts.append(f"A{i}")
        lines.append("Next == " + " \\/ ".join(f"({a})" for a in acts))
        fair = ["TRUE"]
        for i in range(r.choice([0, 1, 1, 2])):
            what = r.choice(["Next", acts[-1], acts[0]])
            fair.append(f"{r.choice(['WF', 'WF', 'SF'])}_{r.choice(['vars', 'vars', names[0]])}({what})")
        lines.append("Small == " + " /\\ ".join([SMALL[t].replace("$", n) for n, t in self.vars if t in SMALL] or ["TRUE"]))
        for i in range(r.choice([0, 1, 1, 2])):
            node = self.expr(B, 3, self.vars)
            if r.random() < 0.6:
                node = Node(B, "($0 \\/ $1)", node, self.expr(B, 2, self.vars))
            part(f"Inv{i}", node, f"INVARIANT Inv{i}")
        if r.random() < 0.15:
            primed = [(n + "'", t) for n, t in self.vars]
            part("Step", self.expr(B, 2, [*self.vars, *primed]), "ACTION_CONSTRAINT Step")
        for i in range(r.choice([0, 0, 1, 1, 2])):
            part(f"Prop{i}", self.temporal(2), f"PROPERTY Prop{i}")
        if r.random() < 0.7:
            cfg.append("CHECK_DEADLOCK FALSE")
        head = [f"VARIABLES {', '.join(names)}", f"vars == {all_vars}"]
        tail = ["Spec == Init /\\ [][Next]_vars /\\ " + " /\\ ".join(fair)]
        return Node(SPEC, "\n".join([*head, *lines, *tail, "@@@", *cfg]), *kids)

    def able(self, i, part):
        """Whether a step is possible, or the set of numbers for which it is, and invariants about that set."""
        r = self.r
        if r.random() < 0.5:
            part(f"Can{i}", Node(B, "(ENABLED $0)", self.possible(None)))
            self.ops.append((f"Can{i}", [], B))
            return
        n, m, least = self.fresh(), self.fresh(), r.choice([1, 2, 2, 3])
        part(f"Can{i}", Node(("set", I), f"{{{n} \\in -1..3 : ENABLED $0}}", self.possible(n)))
        self.ops.append((f"Can{i}", [], ("set", I)))
        holds = self.expr(B, 1, [*self.vars, (m, I)])
        part(f"Each{i}", Node(B, f"(\\A {m} \\in Can{i} : $0 \\/ {m} < {least})", holds), f"INVARIANT Each{i}")
        for v in [v for v, t in self.vars if t == ("set", I)]:
            more = r.choice(["0", "1", "1, 2", "0, 2", "-1, 0, 1"])
            part(f"Sub{i}{v}", Node(B, f"({v} \\subseteq (Can{i} \\cup {{{more}}}))"), f"INVARIANT Sub{i}{v}")

    def possible(self, n):
        """An action for `ENABLED`, most often with a variable that is given a value, `n` for one, and must stay the
        same too: only comparing the two reads it."""
        r = self.r
        scope = [*self.vars, (n, I)] if n else self.vars
        v, t = r.choice(self.vars)
        rest = [w for w in self.vars if w[0] != v]
        if n and t == I and r.random() < 0.6:
            act = Node(ACT, f"({v}' = {n} /\\ $0)", self.action(rest, 1, scope)) if rest else Node(ACT, f"({v}' = {n})")
        else:
            act = self.action(self.vars, 1, scope)
        same = r.choice([f"UNCHANGED {v}", f"UNCHANGED {v}", f"{v}' = {v}", None])
        return Node(ACT, r.choice([f"($0 /\\ {same})", f"({same} /\\ $0)"]), act) if same else act

    def action(self, todo, depth, scope, init=False):
        """An action that gives each variable of `todo` a next value once, whatever way it goes."""
        r = self.r
        sub = lambda some, s=scope: self.action(some, depth - 1, s, init)  # noqa: E731
        if not todo:
            return Node(ACT, "$0", self.expr(B, 1, scope))
        ways = [lambda: self.gives(todo, scope, init)] * (3 if len(todo) == 1 else 1)
        if len(todo) > 1:

            def split():
                some = r.sample(todo, r.randrange(1, len(todo)))
                rest = [v for v in todo if v not in some]
                first = sub(some)
                known = [(n if init else n + "'", t) for n, t in some]
                return Node(ACT, "($0 /\\ $1)", first, self.action(rest, depth, [*scope, *known], init))

            ways += [split] * 4
        if depth > 0:
            ways += [
                lambda: Node(ACT, "($0 /\\ $1)", self.expr(B, 2, scope), sub(todo)),
                # Of what comes after the last variable has its value, TLC asks only whether it holds.
                lambda: Node(ACT, "($0 /\\ ($1 \\/ $2))", sub(todo), self.expr(B, 1, scope), self.expr(B, 1, scope)),
                lambda: Node(ACT, "($0 \\/ $1)", sub(todo), sub(todo)),
                lambda: Node(ACT, "(IF $0 THEN $1 ELSE $2)", self.expr(B, 1, scope), sub(todo), sub(todo)),
                lambda: Node(ACT, "(CASE $0 -> $1 [] OTHER -> $2)", self.expr(B, 1, scope), sub(todo), sub(todo)),
            ]

            def exists():
                t, n = r.choice([I, M, S]), self.fresh()
                source = self.domain(t) if r.random() < 0.6 else self.expr(("set", t), 1, scope)
                return Node(ACT, f"(\\E {n} \\in $0 : $1)", source, sub(todo, [*scope, (n, t)]))

            def let():
                t, n = self.type(1), self.fresh()
                return Node(ACT, f"(LET {n} == $0 IN $1)", self.expr(t, 1, scope), sub(todo, [*scope, (n, t)]))

            ways += [exists, exists, let]
        return r.choice(ways)()

    def gives(self, todo, scope, init):
        r = self.r
        if not init and r.random() < 0.3:
            names = [n for n, _ in todo]
            return Node(ACT, f"UNCHANGED {names[0] if len(names) == 1 else '<<' + ', '.join(names) + '>>'}")
        node = None
        for n, t in todo:
            left = n if init else n + "'"
            if r.random() < 0.25 and t in (I, B, S, M):
                one = Node(ACT, f"({left} \\in $0)", self.domain(t) if r.random() < 0.5 else self.expr(("set", t), 1, scope))
            else:
                one = Node(ACT, f"({left} = $0)", self.expr(t, r.choice([1, 1, 2]), scope))
            node = Node(ACT, "($0 /\\ $1)", node, one) if node else one
        return node

    def temporal(self, depth, inside=False):
        """A property. TLC goes wrong where one of its parts has no variable in it: it takes `<>TRUE` for false.
        And it has no `[][A]_v` inside another formula."""
        r = self.r
        state = lambda: Node(TEMP, f"($0 = TRUE /\\ {self.vars[0][0]} = {self.vars[0][0]})", self.expr(B, 2, self.vars))  # noqa: E731
        sub = lambda: self.temporal(depth - 1, inside=True)  # noqa: E731
        primed = [*self.vars, *((n + "'", t) for n, t in self.vars)]
        if depth <= 0:
            return state()
        return r.choice([
            lambda: Node(TEMP, "<>$0", state()),
            lambda: Node(TEMP, "[]<>$0", state()),
            lambda: Node(TEMP, "<>[]$0", state()),
            lambda: Node(TEMP, "($0 ~> $1)", state(), state()),
            lambda: Node(TEMP, "[]$0", state()),
            lambda: Node(TEMP, "[]<><<$0>>_vars" if inside else "[][$0]_vars", self.expr(B, 2, primed)),
            lambda: Node(TEMP, "[]($0 => <>$1)", state(), state()),
            lambda: Node(TEMP, "($0 /\\ $1)", sub(), sub()),
            lambda: Node(TEMP, "($0 \\/ $1)", sub(), sub()),
            lambda: Node(TEMP, "($0 => $1)", sub(), sub()),
            lambda: Node(TEMP, "(~$0)", sub()),
            state,
        ])()


VERDICTS = {0: "fine", 10: "assumption", 11: "deadlock", 12: "invariant", 13: "property", 1: "syntax", 150: "syntax"}
VERDICTS |= {5: "error", 75: "error", 76: "error", 77: "error", 151: "error", 255: "error"}


def answer(text, code):
    """The verdict; the states where all were looked at; and what is violated with how many states lead there."""
    verdict = VERDICTS.get(code, f"exit {code}")
    if re.search(r"Property .* is violated by the initial state", text):
        return "property at once", code
    # TLC ends as if all were well when a property can't be evaluated.
    if verdict == "fine" and re.search(r"^Error: ", text, re.M):
        return ("error",)
    if step := re.search(r"Action property (\w+) is violated", text):
        return "step", step[1], len(re.findall(r"^State \d+:", text, re.M))
    if verdict in ("invariant", "deadlock"):
        # Of an assumption or a property that fails before the first step both tools have words of their own.
        name = re.search(r"Invariant (\w+) is violated", text)
        if re.search(r"Invariant line .* is violated", text):
            # TLC has only the place of one that is a part of a property.
            return "invariant of a property", len(re.findall(r"^State \d+:", text, re.M)) or 1
        if name and name[1].startswith("Prop"):
            return "invariant of a property", len(re.findall(r"^State \d+:", text, re.M)) or 1
        return verdict, name[1] if name else "", len(re.findall(r"^State \d+:", text, re.M)) or 1
    # An invariant or property that fails in a first state may be told as an error of its own.
    count = re.findall(r"^([\d,]+) states generated.*?, ([\d,]+) distinct", text, re.M)
    return verdict, *((n.replace(",", "") for n in count[-1]) if count and verdict in ("fine", "property") else ())


def why(text):
    return " | ".join(ln.strip() for ln in text.splitlines() if re.match(r"Error|T\.tla|thread|Attempted|TLC (encountered|threw)|The (inv|sec|exc)|In eval|Temporal", ln))


def check(run, node, tool):
    text, cfg = str(node).split("@@@\n")
    with tempfile.TemporaryDirectory() as d:
        Path(d, "T.tla").write_text(f"---- MODULE T ----\n{HEAD}{CONSTANTS}{text}\n====\n")
        Path(d, "T.cfg").write_text(MODELS + cfg + "\n")
        if tool == "tlala":
            cmd = [run.tlala, "check", "T.tla", "--config", "T.cfg", "--workers", "1"]
        else:
            cmd = ["java", "-Xmx500m", "-Xss16m", "-XX:+UseSerialGC", "-XX:TieredStopAtLevel=1", f"-Djava.io.tmpdir={d}"]
            cmd += ["-cp", run.jar, "tlc2.TLC", "-workers", "1", "-metadir", d, "T"]
        try:
            p = subprocess.run(cmd, cwd=d, capture_output=True, text=True, timeout=5 if tool == "tlala" else 25)
        except subprocess.TimeoutExpired:
            return ("slow",), ""
    text = p.stdout + p.stderr
    return answer(text, p.returncode), why(text)


def differs(m, t):
    """How bad it is that tlala answers `m` where TLC answers `t`."""
    if m == t or "slow" in (m[0], t[0]):
        return None
    bad = ("error", "syntax")
    if m[0] in bad or t[0] in bad:
        if m[0] in bad and t[0] in bad:
            return None
        # Both found something wrong; TLC stops at the first, and which comes first is a matter of order.
        if "fine" not in (m[0], t[0]):
            return "order"
        return "refuses" if m[0] in bad else "accepts"
    if m[0] != t[0]:
        return "verdict" if "fine" in (m[0], t[0]) else "order"
    return "states" if m[0] in ("fine", "property") else "trace"


def specs(run, args):
    def one(node):
        (m, w), (t, u) = (check(run, node, tool) for tool in ("tlala", "tlc"))
        return differs(m, t), m, t, w, u

    tries = ThreadPoolExecutor(args.jobs)

    def work(at):
        node = Machine(random.Random(f"{args.seed}/{at}"), wrong=args.wrong, states=True).spec()
        return node, one(node)

    def least(item):
        node, (what, *_) = item
        small = shrink(node, lambda part: [o[0] == what for o in tries.map(one, part)], width=args.jobs)
        return small, one(small)

    with ThreadPoolExecutor(4) as pool:
        done = list(tries.map(work, range(args.count)))
        tally = Counter(f"{t[0]}" for _, (_, _, t, _, _) in done)
        found = [d for d in done if d[1][0] in args.only]
        print(f"{len(done)} specs, by TLC {dict(tally)}; {len(found)} disagree: {dict(Counter(f[1][0] for f in found))}", flush=True)
        for node, (what, m, t, w, u) in pool.map(least, found[: args.shrink]) if not args.whole else found[: args.shrink]:
            print(f"\n== {what}\n{node}\n  tlala: {m} {w[:300]}\n  TLC:   {t} {u[:400]}", flush=True)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("jar")
    p.add_argument("tlala")
    p.add_argument("what", choices=["values", "pairs", "specs"])
    p.add_argument("--whole", action="store_true", help="show specs as they were made, not made smaller")
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--count", type=int, default=1000)
    p.add_argument("--only", nargs="+", default=["accepts", "refuses", "other", "verdict", "states", "trace", "order"], help="which disagreements to show")
    p.add_argument("--jobs", type=int, default=6)
    p.add_argument("--wrong", type=float, default=0.02)
    p.add_argument("--shrink", type=int, default=40)
    args = p.parse_args()
    {"values": values, "pairs": pairs, "specs": specs}[args.what](Run(args.jar, args.tlala), args)


if __name__ == "__main__":
    main()
