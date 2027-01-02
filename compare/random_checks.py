#!/usr/bin/env python3
"""Random specs for what random_specs.py leaves out: release.py runs them, on TLC 1.7.4 and two builds of tlala.

Each maker takes a `random.Random` and gives a spec, as random_specs.py has it: a module's units, `@@@` and the config.

exprs: expressions without variables: recursive operators and functions, `LAMBDA`, `EXCEPT` with several paths and `@`, bags,
  32-bit limits, strings, `CHOOSE` and the order of sets, `SortSeq`, `Permutations`.
printed: the same kinds of expression over variables, and what `PrintT` says of them in each state.
temporal: fairness over several actions, and formulas with `~>`, `[]`, `<>`, `WF`, `ENABLED` and quantifiers in each other.
steps: actions through recursive operators, operators that take a primed variable, `LET` and `\\A`; `[][A]_v`, `CONSTRAINT`
  and `ACTION_CONSTRAINT`.
config: what the config puts in the place of a definition, a constant or a standard module's operator.
modules: the same for one module that the spec extends, `A <- [M]B` and `A = [M]1`.
registers: `TLCSet`, and `TLCGet` of registers, the level, and how many states are found and left.
cdot: `\\cdot`, which only a newer TLC checks.
algorithm: PlusCal that runs, translated by each tool.
"""

import random
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.dont_write_bytecode = True
from random_specs import ACT, SPEC, TEMP, B, Gen, I, M, Machine, Node, S, fields, is_a  # noqa: E402

BAG = "bag"
FIELDS = ["a", "b", "c", "zz", "id"]


class More(Gen):
    """Gen with more ways to make each kind of value."""

    def type(self, depth=2):
        r = self.r
        if depth and r.random() < 0.08:
            return (BAG, r.choice([I, S, M]))
        if depth and r.random() < 0.1:
            names = r.sample(FIELDS, r.choice([1, 2, 3]))
            return ("rec", tuple((n, self.type(depth - 1)) for n in names))
        return super().type(depth)

    def literal(self, ty):
        r = self.r
        if ty == I and r.random() < 0.06:
            return Node(I, r.choice(["2147483647", "(-2147483647)", "(-2147483647 - 1)", "46341", "65536", "1073741824"]))
        if ty == S and r.random() < 0.4:
            return Node(S, r.choice(['""', '"ab"', '"B"', '"a b"', '"10"', '"9"', '"m1"', '"a\\"b"', '"a\\\\b"']))
        if ty[0] == BAG:
            return Node(ty, r.choice(["EmptyBag", "SetToBag({$0})", "($0 :> 2)", "(($0 :> 1) @@ ($1 :> 3))"]), self.literal(ty[1]), self.literal(ty[1]))
        return super().literal(ty)

    def rec(self, ty, d, scope, e):
        has = ty[1]
        mixed = self.r.sample(range(len(has)), len(has))
        n, t = self.r.choice(has)

        def at():
            f = self.fresh()
            return Node(ty, f"[$0 EXCEPT !.{n} = (LET {f} == @ IN $1)]", e(ty), self.expr(t, d, [*scope, (f, t)]))

        return [
            lambda: Node(ty, "[" + ", ".join(f"{has[i][0]} |-> ${j}" for j, i in enumerate(mixed)) + "]", *(e(has[i][1]) for i in mixed)),
            lambda: Node(ty, f"[$0 EXCEPT !.{n} = $1]", e(ty), e(t)),
            lambda: Node(ty, f'[$0 EXCEPT !["{n}"] = $1]', e(ty), e(t)),
            at,
        ]

    def any(self, ty, d, scope, e):
        r = self.r
        a, b, x, y = (self.fresh() for _ in range(4))
        t, u = self.type(1), self.type(0)

        def recursive():
            # Down from a number, with the value below at hand.
            k = r.choice(["0", "1", "2", "3", "$2 % 4"])
            body = f"(LET RECURSIVE {a}(_) {a}({x}) == IF {x} <= 0 THEN $0 ELSE LET {y} == {a}({x} - 1) IN $1 IN {a}({k}))"
            return Node(ty, body, e(ty), self.expr(ty, d, [*scope, (x, I), (y, ty)]), *([e(I)] if "$2" in k else []))

        def over_set():
            # Through a set, in the order of CHOOSE.
            body = f"(LET RECURSIVE {a}(_) {a}({x}) == IF {x} = {{}} THEN $0 ELSE LET {y} == CHOOSE {b} \\in {x} : TRUE IN $1 IN {a}($2))"
            return Node(ty, body, e(ty), self.expr(ty, d, [*scope, (y, t), (f"{a}({x} \\ {{{y}}})", ty)]), e(("set", t)))

        def function():
            body = f"(LET {a}[{x} \\in 0..3] == IF {x} = 0 THEN $0 ELSE $1 IN {a}[$2])"
            return Node(ty, body, e(ty), self.expr(ty, d, [*scope, (x, I), (f"{a}[{x} - 1]", ty)]), r.choice([e(I), Node(I, "3"), Node(I, "2")]))

        def function2():
            form, at = r.choice([(f"{x} \\in $0, {y} \\in $1", "$3, $4"), (f"<<{x}, {y}>> \\in $0 \\X $1", "<<$3, $4>>")])
            body = f"(LET {a}[{form}] == $2 IN {a}[{at}])"
            # SANY can't read a `LET` in the sets of a function that is defined with a tuple.
            at = (self.literal(t), self.literal(u))
            return Node(ty, body, *(Node(("set", k.ty), "{$0}", k) for k in at), self.expr(ty, d, [*scope, (x, t), (y, u)]), *at)

        def passed():
            body = f"(LET {a}({b}(_), {x}) == $0 IN {a}(LAMBDA {y} : $1, $2))"
            within = [*scope, (f"{b}({x})", ty), (x, t)]
            return Node(ty, body, self.expr(ty, d, within), self.expr(ty, d, [*scope, (y, t)]), e(t))

        def passed2():
            body = f"(LET {a}({b}(_, _), {x}, {y}) == {b}($0, {b}({x}, {y})) IN {a}(LAMBDA {x}1, {y}1 : $1, $2, $3))"
            inside = [*scope, (f"{x}1", ty), (f"{y}1", ty)]
            return Node(ty, body, self.expr(ty, d, [*scope, (x, ty)]), self.expr(ty, d, inside), e(ty), e(ty))

        def infix():
            o = r.choice(["++", "**", "%%", "&&", "||", "??"])
            inside = [*scope, (x, ty), (y, t)]
            return Node(ty, f"(LET {x} {o} {y} == $0 IN $1 {o} $2)", self.expr(ty, d, inside), e(ty), e(t))

        def chosen():
            # Most often with something for when there is none.
            body = "(CHOOSE # \\in $0 : $1)" if r.random() < 0.2 else f"(LET {a} == $0 IN IF \\E # \\in {a} : $1 THEN CHOOSE # \\in {a} : $1 ELSE {self.literal(ty)})"
            return self.bind(ty, d, scope, B, body, out=ty, source=self.listed(ty, d, scope))

        def chosen_pair():
            one = f"<<{x}, {y}>> \\in {a}"
            body = f"(LET {a} == $0 \\X $1 IN IF \\E {one} : $2 THEN (CHOOSE {one} : $2)[1] ELSE {self.literal(ty)})"
            return Node(ty, body, self.listed(ty, d, scope), e(("set", u)), self.expr(B, d, [*scope, (x, ty), (y, u)]))

        def cases():
            body = "(CASE $0 -> $1 [] $2 -> $3 [] OTHER -> $4)"
            return Node(ty, body, e(B), e(ty), e(B), e(ty), e(ty))

        key = r.choice([I, S, M])
        # `chosen` has most often a value.
        ways = [w for w in super().any(ty, d, scope, e) if w.__name__ != "choose"]
        more = [recursive, over_set, function, function2, passed, passed2, infix, chosen, chosen, chosen_pair, cases]
        more.append(lambda: Node(ty, "TLCEval($0)", e(ty)))
        if not self.states:
            more.append(lambda: Node(ty, "$0[$1]", e(("fun", key, ty)), e(key)))
            more.append(lambda: Node(ty, f"$0.{r.choice('ab')}", e(("rec", (("b", ty), ("a", ty))))))
        return [*ways, *more]

    def listed(self, ty, d, scope):
        """A set to choose from or to go through: most often one that isn't written out, as TLC takes those in another order."""
        r = self.r
        few = lambda t: Node(("set", t), "{$0, $1}", self.literal(t), self.literal(t))  # noqa: E731
        plain = lambda: self.expr(("set", ty), d, scope)  # noqa: E731
        ways = [plain, lambda: few(ty), lambda: Node(("set", ty), "($0 \\cup $1)", few(ty), plain())]
        if is_a(ty, "set"):
            ways += [lambda: Node(("set", ty), "(SUBSET $0)", few(ty[1]))] * 3
        if is_a(ty, "fun"):
            ways += [lambda: Node(("set", ty), "[$0 -> $1]", self.domain(ty[1]), few(ty[2]))] * 3
        if is_a(ty, "rec"):
            ways += [lambda: Node(("set", ty), fields(ty, " : "), *(few(t) for _, t in ty[1]))] * 3
        if is_a(ty, "tup"):
            ways += [lambda: Node(("set", ty), "($0 \\X $1)", few(ty[1][0]), few(ty[1][1]))] * 3
        if ty == I:
            ways.append(lambda: Node(("set", ty), r.choice(["(1..3)", "(-2..1)", "(2147483645..2147483647)"])))
        return r.choice(ways)()

    def of(self, ty, d, scope, e):
        r = self.r
        if ty == S and not self.states:
            return [
                lambda: self.literal(ty),
                lambda: Node(S, "($0 \\o $1)", e(S), e(S)),
                lambda: Node(S, "ToString($0)", e(self.type(1))),
                lambda: Node(S, "SubSeq($0, $1, $2)", e(S), e(I), e(I)),
            ]
        ways = super().of(ty, d, scope, e)
        if ty == I:
            bag = (BAG, r.choice([I, S, M]))
            ways = [*ways, lambda: Node(I, "BagCardinality($0)", e(bag)), lambda: Node(I, "CopiesIn($0, $1)", e(bag[1]), e(bag))]
            if not self.states:
                big = lambda: Node(I, r.choice(["2147483647", "(-2147483647)", "(-2147483647 - 1)", "65536", "46341"]))  # noqa: E731
                ways += [lambda o=o: Node(I, f"($0 {o} $1)", *r.sample([big(), e(I)], 2)) for o in ("+", "-", "*", "%", "\\div", "^")]
                ways += [lambda: Node(I, "Len($0)", e(S)), lambda: Node(I, "($0 ^ $1)", e(I), e(I)), lambda: Node(I, "(-$0)", big())]
        return ways

    def conditions(self, d, scope, e):
        r = self.r
        t, u = self.type(1), self.type(0)
        x, y = self.fresh(), self.fresh()
        bag = (BAG, r.choice([I, S, M]))
        inside = [*scope, (x, t), (y, t)]
        ways = [
            lambda: Node(B, f"(\\{r.choice('AE')} {x}, {y} \\in $0 : $1)", e(("set", t)), self.expr(B, d, inside)),
            lambda: Node(B, f"(\\{r.choice('AE')} {x} \\in $0, {y} \\in $1 : $2)", e(("set", t)), e(("set", u)), self.expr(B, d, [*scope, (x, t), (y, u)])),
            lambda: self.bind(t, d, scope, B, f"(\\{r.choice('AE')} # \\in $0 : $1)", out=B, source=self.listed(t, d, scope)),
            lambda: Node(B, "($0 \\sqsubseteq $1)", e(bag), e(bag)),
            lambda: Node(B, "BagIn($0, $1)", e(bag[1]), e(bag)),
            lambda: Node(B, "($0 = ($1 = $2))", e(B), e(t), e(t)),
        ]
        return [*super().conditions(d, scope, e), *ways]

    def set(self, ty, d, scope, e):
        t = ty[1]
        ways = super().set(ty, d, scope, e)
        x, y = self.fresh(), self.fresh()
        u, v = self.type(1), self.type(0)
        listed = lambda: self.listed(t, d, scope)  # noqa: E731
        ways += [
            lambda: Node(ty, f"{{$2 : {x} \\in $0, {y} \\in $1}}", e(("set", u)), e(("set", v)), self.expr(t, d, [*scope, (x, u), (y, v)])),
            lambda: Node(ty, f"{{$1 : {x}, {y} \\in $0}}", e(("set", v)), self.expr(t, d, [*scope, (x, v), (y, v)])),
            lambda: self.bind(t, d, scope, B, "{# \\in $0 : $1}", out=ty, source=listed()),
            listed,
        ]
        if t in (I, S, M):
            ways.append(lambda: Node(ty, "BagToSet($0)", e((BAG, t))))
        if is_a(t, BAG):
            ways.append(lambda: Node(ty, "SubBag($0)", self.literal(t)))
        if t == ("fun", M, M):
            ways.append(lambda: Node(ty, "Permutations({m1, m2})"))
        return ways

    def seq(self, ty, d, scope, e):
        t = ty[1]
        x, y = self.fresh(), self.fresh()
        ways = super().seq(ty, d, scope, e)
        number = self.rank(t)
        ways += [
            lambda: Node(ty, f"SortSeq($0, LAMBDA {x}, {y} : {number(x)} < {number(y)})", e(ty)),
            lambda: Node(ty, f"SortSeq($0, LAMBDA {x}, {y} : $1)", e(ty), self.expr(B, 1, [*scope, (x, t), (y, t)])),
            lambda: Node(ty, f"[$0 EXCEPT ![$1] = (LET {x} == @ IN $2)]", e(ty), e(I), self.expr(t, d, [*scope, (x, t)])),
            lambda: Node(ty, "[$0 EXCEPT ![$1] = $2, ![$3] = $4]", e(ty), e(I), e(t), e(I), e(t)),
        ]
        return ways

    def rank(self, t):
        if t == I:
            return lambda x: x
        if is_a(t, "seq"):
            return lambda x: f"Len({x})"
        if is_a(t, "set"):
            return lambda x: f"Cardinality({x})"
        return lambda x: f"(IF {x} = {self.literal(t)} THEN 0 ELSE 1)"

    def fun(self, ty, d, scope, e):
        k, t = ty[1], ty[2]
        x, y = self.fresh(), self.fresh()
        ways = super().fun(ty, d, scope, e)
        at = [*scope, (x, t)]
        ways += [
            lambda: Node(ty, f"[$0 EXCEPT ![$1] = (LET {x} == @ IN $2)]", e(ty), e(k), self.expr(t, d, at)),
            lambda: Node(ty, f"[$0 EXCEPT ![$1] = $2, ![$3] = (LET {x} == @ IN $4)]", e(ty), e(k), e(t), e(k), self.expr(t, d, at)),
            lambda: Node(ty, f"[{x} \\in $0 |-> IF {x} \\in DOMAIN $1 THEN $1[{x}] ELSE $2]", self.domain(k), e(ty), e(t)),
        ]
        if is_a(t, "rec"):
            n, u = self.r.choice(t[1])
            ways += [lambda: Node(ty, f"[$0 EXCEPT ![$1].{n} = (LET {x} == @ IN $2)]", e(ty), e(k), self.expr(u, d, [*scope, (x, u)]))] * 2
            ways += [lambda: Node(ty, f"[$0 EXCEPT ![$1].{n} = $2, ![$3] = [@ EXCEPT !.{n} = $4]]", e(ty), e(k), e(u), e(k), e(u))] * 2
        if is_a(t, "fun"):
            ways += [lambda: Node(ty, "[$0 EXCEPT ![$1][$2] = $3]", e(ty), e(k), e(t[1]), e(t[2]))] * 2
            ways += [lambda: Node(ty, "[$0 EXCEPT ![$1][$2] = @, ![$1] = $3]", e(ty), e(k), e(t[1]), e(t))]
        if is_a(t, "seq"):
            ways += [lambda: Node(ty, "[$0 EXCEPT ![$1] = Append(@, $2)]", e(ty), e(k), e(t[1]))] * 2
            ways += [lambda: Node(ty, "[$0 EXCEPT ![$1][1] = $2, ![$1][2] = @]", e(ty), e(k), e(t[1]))]
        if t == I:
            ways += [lambda: Node(ty, "[$0 EXCEPT ![$1] = @ + 1, ![$2] = @ * $3]", e(ty), e(k), e(k), e(I))] * 2
        return ways

    def bag(self, ty, d, scope, e):
        t = ty[1]
        x = self.fresh()
        return [
            lambda: Node(ty, "SetToBag($0)", e(("set", t))),
            lambda: Node(ty, "($0 (+) $1)", e(ty), e(ty)),
            lambda: Node(ty, "($0 (-) $1)", e(ty), e(ty)),
            lambda: Node(ty, "BagUnion({$0, $1})", e(ty), e(ty)),
            lambda: Node(ty, f"BagOfAll(LAMBDA {x} : $0, $1)", self.expr(t, 1, [*scope, (x, t), (x, t)]), e(ty)),
            lambda: Node(ty, "($0 @@ $1)", e(ty), e(ty)),
            lambda: self.literal(ty),
        ]


UNITS = "VARIABLES {names}\nvars == <<{names}>>"


class Printed(More, Machine):
    """Expressions over the state, each printed in every state."""

    def spec(self):
        r = self.r
        kinds = [("n", I), ("s", ("set", I)), ("q", ("seq", r.choice([I, S, M]))), ("f", ("fun", M, I)), ("b", B)]
        kinds += [("c", ("rec", (("b", I), ("a", self.type(0)))))]
        self.vars = [("n", I), *r.sample(kinds[1:], r.choice([1, 2]))]
        names = ", ".join(n for n, _ in self.vars)
        kids, lines = [], [UNITS.format(names=names)]
        for n, t in self.vars[1:]:
            kids.append(self.expr(t, 2, [("k", I)]))
            lines.append(f"V{n}(k) == ${len(kids) - 1}")
        first = " /\\ ".join(f"{n} = V{n}(0)" for n, _ in self.vars[1:])
        then = " /\\ ".join(f"{n}' = V{n}(n')" for n, _ in self.vars[1:])
        lines += [f"Init == n = 0 /\\ {first}", f"Next == n < {r.choice([2, 3])} /\\ n' = n + 1 /\\ {then}"]
        for i in range(r.choice([0, 1, 2])):
            ty, params = self.type(1), [self.type(0) for _ in range(r.choice([0, 1, 1]))]
            own = [(self.fresh(), t) for t in params]
            lines.append(f"D{i}({', '.join(n for n, _ in own)}) == ${len(kids)}" if own else f"D{i} == ${len(kids)}")
            kids.append(self.expr(ty, 2, [*self.vars, *own]))
            self.ops.append((f"D{i}", params, ty))
        if r.random() < 0.3:
            # Two that use each other.
            ty, inside = self.type(1), [*self.vars, ("i", I)]
            lines.append("RECURSIVE Up(_, _), Down(_, _)")
            for a, b in (("Up", "Down"), ("Down", "Up")):
                lines.append(f"{a}(i, a) == IF i <= 0 THEN a ELSE {b}(i - 1, ${len(kids)})")
                kids.append(self.expr(ty, 2, [*inside, ("a", ty)]))
            self.ops.append((f"Up(3, {self.literal(ty)})", [], ty))
        cfg = ["INIT Init", "NEXT Next", "CHECK_DEADLOCK FALSE"]
        for i in range(r.choice([1, 2, 3])):
            kids.append(self.expr(self.type(2), r.choice([2, 3]), self.vars))
            lines.append(f"Inv{i} == PrintT(<<\"@\", {i}, n, ToString(${len(kids) - 1})>>)")
            cfg.append(f"INVARIANT Inv{i}")
        return Node(SPEC, "\n".join([*lines, "@@@", *cfg]), *kids)


class Temporal(Gen):
    """Small graphs with much fairness, and deep formulas."""

    def spec(self):
        r = self.r
        self.vars = [(n, r.choice([I, I, B])) for n in "xyz"[: r.choice([1, 2, 2, 3])]]
        self.names_ = [n for n, _ in self.vars]
        names = ", ".join(self.names_)
        lines, kids, cfg = [UNITS.format(names=names)], [], ["SPECIFICATION Spec"]
        mod = {n: r.choice([2, 3, 3, 4]) for n in self.names_}

        def part(head, node):
            lines.append(f"{head} == ${len(kids)}")
            kids.append(node)

        part("Init", self.joined([self.start(n, t) for n, t in self.vars]))
        self.acts = []
        for i in range(r.choice([2, 2, 3, 4])):
            param = r.random() < 0.35
            act = [self.state(1, param)] if r.random() < 0.7 else []
            act += [self.step(n, t, mod, param) for n, t in self.vars]
            part(f"A{i}(i)" if param else f"A{i}", self.joined(act))
            self.acts.append((f"A{i}", param))
        whole = lambda a, p: f"(\\E j \\in 0..1 : {a}(j))" if p else a  # noqa: E731
        lines.append("Next == " + " \\/ ".join(whole(*a) for a in self.acts))
        fair = [self.fair() for _ in range(r.choice([0, 1, 1, 2, 2, 3]))]
        if fair:
            part("Fair", self.joined(fair, TEMP))
        lines.append("Spec == Init /\\ [][Next]_vars" + (" /\\ Fair" if fair else ""))
        for i in range(r.choice([0, 0, 1])):
            part(f"D{i}(i)", self.formula(1, True))
            self.ops.append(f"D{i}")
        for i in range(r.choice([1, 1, 1, 2])):
            part(f"Prop{i}", self.formula(r.choice([1, 2, 2, 3])))
            cfg.append(f"PROPERTY Prop{i}")
        if r.random() < 0.12:
            part("Small", self.state(1))
            cfg.append("CONSTRAINT Small")
        if r.random() < 0.8:
            cfg.append("CHECK_DEADLOCK FALSE")
        return Node(SPEC, "\n".join([*lines, "@@@", *cfg]), *kids)

    def joined(self, nodes, ty=ACT):
        return Node(ty, " /\\ ".join(f"(${i})" for i in range(len(nodes))), *nodes)

    def start(self, n, t):
        return Node(ACT, self.r.choice([f"{n} = 0", f"{n} = 0", f"{n} \\in 0..1"]) if t == I else self.r.choice([f"{n} = FALSE", f"{n} \\in BOOLEAN"]))

    def step(self, n, t, mod, param):
        r = self.r
        if t == B:
            return Node(ACT, r.choice([f"{n}' = ~{n}", f"{n}' \\in BOOLEAN", f"{n}' = {n}", f"{n}' = TRUE", f"UNCHANGED {n}"]))
        m = mod[n]
        ways = [f"{n}' = ({n} + 1) % {m}", f"{n}' = ({n} + 1) % {m}", f"{n}' \\in 0..{m - 1}", f"{n}' = {n}", f"UNCHANGED {n}", f"{n}' = 0"]
        ways += [f"({n} < {m - 1} /\\ {n}' = {n} + 1)", f"({n}' = 0 \\/ {n}' = {n})", f"{n}' = IF {n} = 0 THEN 1 ELSE 0"]
        return Node(ACT, r.choice([*ways, f"{n}' = i", f"{n}' = i"] if param else ways))

    def state(self, d, bound=False):
        """A condition on a state, with a variable in it: a part without one is where TLC goes wrong."""
        r = self.r
        n, t = r.choice(self.vars)
        if d > 0 and r.random() < 0.35:
            return Node(B, r.choice(["($0 /\\ $1)", "($0 \\/ $1)", "($0 => $1)", "($0 <=> $1)"]), self.state(d - 1, bound), self.state(d - 1, bound))
        if d > 0 and self.acts_(bound) and r.random() < 0.15:
            return Node(B, f"(ENABLED {self.act(bound, True)})")
        if d > 0 and r.random() < 0.1:
            return Node(B, f"(ENABLED <<{self.act(bound, True)}>>_{self.sub()})") if self.acts_(bound) else self.state(0, bound)
        if t == B:
            return Node(B, r.choice([n, f"(~{n})"]))
        ways = [f"({n} = 0)", f"({n} = 1)", f"({n} # 1)", f"({n} > 1)", f"({n} \\in {{0, 2}})"]
        ways += [f"({n} = {o})" for o, u in self.vars if u == I and o != n]
        return Node(B, r.choice([*ways, f"({n} = i)", f"({n} > i)"] if bound else ways))

    def acts_(self, bound=False):
        return getattr(self, "acts", [])

    def act(self, bound=False, enabled=False):
        r = self.r
        a, p = r.choice(self.acts)
        if p:
            a = f"{a}({r.choice(['i', 'i', '0', '1'])})" if bound else r.choice([f"{a}(0)", f"{a}(1)", f"(\\E j \\in 0..1 : {a}(j))"])
        if r.random() < 0.15:
            b, q = r.choice(self.acts)
            a = f"({a} \\/ {b + '(0)' if q else b})"
        elif r.random() < 0.15:
            a = f"({a} /\\ {self.state(0, bound)})"
        elif r.random() < 0.08:
            a = "Next"
        elif r.random() < 0.08 and not enabled:
            n, _ = r.choice(self.vars)
            a = f"({n}' # {n})"
        return a

    def sub(self):
        return self.r.choice(["vars", "vars", "vars", *self.names_, f"<<{', '.join(self.r.sample(self.names_, len(self.names_)))}>>"])

    def fair(self, bound=False):
        r = self.r
        wf = lambda b=bound: Node(TEMP, f"{r.choice(['WF', 'WF', 'SF'])}_{self.sub()}({self.act(b)})")  # noqa: E731
        ways = [wf] * 7
        ways += [
            lambda: Node(TEMP, "(\\A i \\in 0..1 : $0)", wf(True)),
            lambda: Node(TEMP, "($0 \\/ $1)", wf(), wf()),
            lambda: Node(TEMP, "([]<>$0)", self.state(1)),
            lambda: Node(TEMP, "([]<>$0 => []<>$1)", self.state(1), self.state(1)),
            lambda: Node(TEMP, "([]<>$0 => $1)", self.state(1), wf()),
        ]
        return r.choice(ways)()

    def formula(self, d, bound=False, inside=False, under=False):
        """`under` a `[]`, `<>` or `~>` TLC takes no action."""
        r = self.r
        st = lambda: self.state(1, bound)  # noqa: E731
        sub = lambda under=under: self.formula(d - 1, bound, True, under)  # noqa: E731
        ways = [
            lambda: Node(TEMP, "(<>$0)", st()),
            lambda: Node(TEMP, "([]$0)", st()),
            lambda: Node(TEMP, "([]<>$0)", st()),
            lambda: Node(TEMP, "(<>[]$0)", st()),
            lambda: Node(TEMP, "($0 ~> $1)", st(), st()),
        ]
        if not under:
            ways += [
                lambda: Node(TEMP, "$0", self.fair(bound)),
                lambda: Node(TEMP, f"([]<><<{self.act(bound)}>>_{self.sub()})"),
                lambda: Node(TEMP, f"(<>[][{self.act(bound)}]_{self.sub()})"),
            ]
        if d <= 0:
            return r.choice([*ways, st])()
        if not inside:
            ways.append(lambda: Node(TEMP, f"[][{self.act(bound)}]_{self.sub()}"))
        deep = [
            lambda: Node(TEMP, "($0 /\\ $1)", sub(), sub()),
            lambda: Node(TEMP, "($0 \\/ $1)", sub(), sub()),
            lambda: Node(TEMP, "($0 => $1)", sub(), sub()),
            lambda: Node(TEMP, "($0 <=> $1)", sub(), sub()),
            lambda: Node(TEMP, "(~$0)", sub()),
            lambda: Node(TEMP, "($0 ~> $1)", sub(True), sub(True)),
            lambda: Node(TEMP, "([]($0 => $1))", st(), sub(True)),
            lambda: Node(TEMP, "([]$0)", sub(True)),
            lambda: Node(TEMP, "(<>$0)", sub(True)),
            lambda: Node(TEMP, "(<>($0 /\\ $1))", st(), sub(True)),
        ]
        if not bound:
            deep += [lambda: Node(TEMP, f"(\\{r.choice('AAE')} i \\in 0..1 : $0)", self.formula(d - 1, True, True, under))] * 2
        if self.ops and not under:
            deep.append(lambda: Node(TEMP, f"{r.choice(self.ops)}({'i' if bound else r.choice('01')})"))
        return r.choice([*ways[:: 2 if d > 1 else 1], *deep])()


class Steps(Machine):
    """Actions that give the next values in less plain ways."""

    OWN = "Is(v, w) == v = w\nDo(Op(_), v) == Op(v)\nBoth(v, w) == v /\\ w\n"

    def spec(self):
        r = self.r
        node = super().spec()
        text, cfg = node.text.split("@@@\n")
        kids = list(node.kids)
        names = [n for n, _ in self.vars]
        if r.random() < 0.6:
            primed = [(n + "'", t) for n, t in self.vars]
            kids.append(self.expr(B, 3, [*self.vars, *primed]))
            sub = r.choice(["vars", "vars", *names])
            text += f"Box == [][${len(kids) - 1}]_{sub}\n"
            cfg += "\nPROPERTY Box"
        if r.random() < 0.2:
            kids.append(self.expr(B, 2, self.vars))
            text += f"Kept == ${len(kids) - 1}\n"
            cfg += "\nCONSTRAINT Kept"
        head, rest = text.split("\n", 2)[:2], text.split("\n", 2)[2]
        cfg = self.fewer(cfg)
        return Node(SPEC, "\n".join(head) + "\n" + self.OWN + rest + "@@@\n" + cfg, *kids)

    def fewer(self, cfg):
        """Without most of what ends a check before it has found much."""
        return "\n".join(ln for ln in cfg.split("\n") if not ln.startswith(("INVARIANT Inv", "ACTION_")) or self.r.random() < 0.3)

    def gives(self, todo, scope, init):
        r = self.r
        if init or r.random() < 0.5:
            return super().gives(todo, scope, init)
        n, t = todo[0]
        rest = todo[1:]
        x, y = self.fresh(), self.fresh()
        e = lambda s=scope: self.expr(t, 1, s)  # noqa: E731
        ways = [
            lambda: Node(ACT, f"Is({n}', $0)", e()),
            lambda: Node(ACT, f"Do(LAMBDA {x} : {n}' = {x}, $0)", e()),
            lambda: Node(ACT, f"(LET {x}({y}) == {n}' = {y} IN {x}($0))", e()),
            lambda: Node(ACT, f"(LET {x} == $0 IN {n}' \\in {{{x}, $1}})", e(), e([*scope, (x, t)])),
            lambda: Node(ACT, f"(\\A {x} \\in {{1}} : {n}' = $0)", e([*scope, (x, I)])),
            lambda: Node(ACT, f"(\\E {x}, {y} \\in {{0, 1}} : $0 /\\ {n}' = $1)", self.expr(B, 1, [*scope, (x, I), (y, I)]), e([*scope, (x, I), (y, I)])),
            lambda: Node(ACT, f"(LET RECURSIVE {x}(_) {x}({y}) == {n}' = $0 \\/ ({y} > 0 /\\ {x}({y} - 1)) IN {x}({r.randrange(3)}))", e([*scope, (y, I)])),
            lambda: Node(ACT, f"(LET RECURSIVE {x}(_) {x}({y}) == IF {y} = 0 THEN {n}' = $0 ELSE {x}({y} - 1) IN {x}({r.randrange(3)}))", e([*scope, (y, I)])),
            lambda: Node(ACT, f"Both(~~$1, {n}' = $0)", e(), self.expr(B, 1, scope)),
            lambda: Node(ACT, f"({n}' = $0 /\\ ($1 => $2))", e(), self.expr(B, 1, [*scope, (n + "'", t)]), self.expr(B, 1, scope)),
            lambda: Node(ACT, f"({n}' = $0 /\\ ~$1)", e(), self.expr(B, 1, [*scope, (n + "'", t)])),
        ]
        if t not in (I, B, S, M) and t[0] == "fun":
            ways += [lambda: Node(ACT, f"({n}' = [{n} EXCEPT ![m1] = $0, ![m2] = @])", self.expr(t[2], 1, [*scope, ("@", t[2])]))] * 3
        node = r.choice(ways)()
        return Node(ACT, "($0 /\\ $1)", node, self.gives(rest, [*scope, (n + "'", t)], init)) if rest else node


class Config(Steps):
    """What a config puts in the place of something else."""

    def spec(self):
        r = self.r
        self.ops = [("K", [], I), ("L", [], ("set", I)), ("F", [I], I), ("G", [I, I], I), ("N", [], I), ("P", [], ("set", M)), ("U", [], B)]
        node = Machine.spec(self)
        text, cfg = node.text.split("@@@\n")
        kids = list(node.kids)
        lines, cfg = [], self.fewer(cfg)

        def part(head, ty, scope, d=2):
            # Nothing that is put in a place reads what it takes the place of.
            ops, self.ops = self.ops, []
            kids.append(self.expr(ty, d, scope))
            self.ops = ops
            lines.append(f"{head} == ${len(kids) - 1}")

        constants = ["CONSTANTS K, L, F(_), P"]
        part("N", I, [])
        part("N2", I, [])
        part("G(a, b)", I, [("a", I), ("b", I)])
        part("G2(a, b)", I, [("a", I), ("b", I)])
        part("F2(a)", I, [("a", I)])
        part("L2", ("set", I), [])
        part("U", B, [])
        part("K2", I, [])
        lines += ["GN == G(N, K)", "U2 == ~U"]
        k, n = r.choice([("= 1", ""), ("= 2", "<- N2"), ("= 0", "= 3"), ("= 1", "<- K"), ("<- K2", "<- N2"), ("<- N", ""), ("<- K2", "")])
        cfg += f"\nCONSTANT K {k}" + (f"\nCONSTANT N {n}" if n else "")
        cfg += f"\nCONSTANT L {r.choice(['= {}', '= {1, 2}', '= {0, 3}', '<- L2'])}"
        cfg += "\nCONSTANT F <- F2"
        cfg += f"\nCONSTANT P = {r.choice(['{m1, m2}', '{m2, m1}', '{m1}', '{}'])}"
        cfg += r.choice(["", "\nCONSTANT G <- G2"])
        cfg += r.choice(["", "", "\nCONSTANT Nat <- SmallNat", "\nCONSTANT Int <- SmallInt", "\nCONSTANT Cardinality <- Size", "\nCONSTANT Append <- Put"])
        lines += ["SmallNat == 0..2", "SmallInt == -1..1", "Size(s) == IF s = {} THEN 0 ELSE 7", "Put(s, e) == <<e>> \\o s"]
        kids.append(self.expr(self.type(1), 3, self.vars))
        shown = f"Shown == PrintT(<<\"@\", vars, K, L, N, GN, U, F(1), P, {{i \\in Nat : i < 0}} = {{}}, ToString(${len(kids) - 1})>>)"
        if "Nat <- SmallNat" not in cfg:
            shown = shown.replace(", {i \\in Nat : i < 0} = {}", "")
        cfg += "\nINVARIANT Shown"
        variables, every, text = text.split("\n", 2)
        text = f"{self.OWN}{text}{shown}\n@@@\n"
        return self.put(constants, [variables, every], lines, text, cfg, kids)

    def put(self, constants, first, lines, text, cfg, kids):
        return Node(SPEC, "\n".join([*constants, *first, *lines]) + "\n" + text + cfg, *kids)


class Modules(Config):
    """What a config puts in the place of something else in one module only, `A <- [M]B` and `A = [M]1`, for a module that the spec extends."""

    def put(self, constants, first, lines, text, cfg, kids):
        r = self.r
        # What nothing in M reads, and is put in a place, may be of either module.
        there = [ln for ln in lines if re.match(r"(N|G|U|GN|U2)\b", ln) or r.random() < 0.5]
        here = [ln for ln in lines if ln not in there]
        ways = ["N <- [M]N2", "N = [M]7", "G <- [M]G2", "Nat <- [M]SmallNat", "Int <- [M]SmallInt", "Cardinality <- [M]Size", "GN = [M]5", "U <- [M]U2"]
        for way in r.sample(ways, r.randint(1, 3)):
            cfg += f"\nCONSTANT {way}"
        return Node(SPEC, "\n".join([*constants, *there]) + "\n@@@\n" + "\n".join([*first, *here]) + "\n" + text + cfg, *kids)


class Registers(Gen):
    """TLC's registers, and what it says of how much is done, which both depend on the order of the search."""

    def spec(self):
        r = self.r
        node = Temporal(r).spec()
        text, cfg = node.text.split("@@@\n")
        text = re.sub(r"^(Prop|D)\d.*\n", "", text, flags=re.M)
        cfg = "\n".join(ln for ln in cfg.split("\n") if not ln.startswith(("PROPERTY", "INIT")))
        count = r.choice(["TLCSet(1, TLCGet(1) + 1)", 'TLCSet(1, TLCGet("distinct"))', "TLCSet(1, <<TLCGet(2), x>>)", "TLCSet(1, x')"])
        text = re.sub(r"^Next == (.*)$", lambda m: f"Next == ({m[1]}) /\\ {count}", text, flags=re.M)
        text = re.sub(r"^Init == (.*)$", lambda m: f"Init == {m[1]} /\\ TLCSet(1, 0) /\\ TLCSet(2, 0)", text, flags=re.M)
        said = r.sample(["TLCGet(1)", "TLCGet(2)", 'TLCGet("level")', 'TLCGet("distinct")', 'TLCGet("queue")', 'TLCGet("diameter")'], 4)
        bound = r.choice([3, 6, 100])
        text += f'Seen == PrintT(<<"@", vars, {", ".join(said)}>>) /\\ TLCSet(2, TLCGet(2) + 1)\n'
        text += f'Few == TLCGet("{r.choice(["level", "distinct", "diameter"])}") < {bound}\n'
        cfg += "\nINVARIANT Seen" + r.choice(["", "\nINVARIANT Few", "\nCONSTRAINT Few"])
        return Node(SPEC, f"{text}@@@\n{cfg}", *node.kids)


class Cdot(Temporal):
    """`A \\cdot B` as a step, in properties and in `ENABLED`."""

    def spec(self):
        r = self.r
        node = super().spec()
        text, cfg = node.text.split("@@@\n")
        twice = [f"({self.act()} \\cdot {self.act()})" for _ in range(r.choice([1, 1, 2]))]
        text = re.sub(r"^Next == .*$", lambda m: m[0] + " \\/ " + " \\/ ".join(twice), text, count=1, flags=re.M)
        if r.random() < 0.4:
            text += f"Box == [][Next \\/ {twice[0]} \\/ {self.act()}]_vars\n"
            cfg += "\nPROPERTY Box"
        return Node(SPEC, text + "@@@\n" + cfg, *node.kids)


class Algorithm:
    """PlusCal whose labels are where they must be and whose values fit, so that it runs."""

    def __init__(self, r):
        self.r, self.n = r, 0
        self.c = r.random() < 0.3

    def label(self):
        self.n += 1
        return f"L{self.n}: "

    def value(self, scope):
        r = self.r
        a = r.choice(scope)
        return r.choice(["0", "1", f"({a} + 1) % 3", f"1 - ({a} % 2)", a, f"IF {a} = 0 THEN 1 ELSE 0", f"({a} + {r.choice(scope)}) % 3"])

    def test(self, scope):
        r = self.r
        return r.choice([f"{r.choice(scope)} {r.choice(['=', '#', '<', '>'])} {r.choice(['0', '1', r.choice(scope)])}", f"{r.choice(scope)} \\in {{0, 2}}"])

    def simple(self, used, writes, scope):
        r = self.r
        left = [v for v in writes if v not in used]
        way = r.random()
        if way < 0.6 and left:
            v = r.choice(left)
            used.add(v)
            return f"{v} := {self.value(scope)};"
        if way < 0.68 and "f" not in used:
            used.add("f")
            return f"f[{r.choice([0, 1])}] := {self.value(scope)};"
        if way < 0.76:
            return f"await {self.test(scope)};"
        if way < 0.82 and len(left) > 1:
            a, b = r.sample(left, 2)
            used |= {a, b}
            return f"{a} := {self.value(scope)} || {b} := {self.value(scope)};"
        if way < 0.88:
            return f"assert {self.test(scope)} \\/ {self.test(scope)} \\/ TRUE;"
        return "skip;"

    def body(self, d, writes, scope, procs, leave, labels=True):
        """Statements with labels. `leave` is how a process may go elsewhere."""
        r, out = self.r, []
        for _ in range(r.choice([1, 2, 2, 3])):
            way = r.random()
            used = set()
            if way < 0.12 and d:
                inner = self.body(d - 1, writes, scope, procs, leave)
                out.append(f"{self.label()}while {self.test(scope)} do\n{inner}end while;")
            elif way < 0.28 and d:
                branch = [self.simple(set(), writes, scope) for _ in range(2)]
                deep = self.body(d - 1, writes, scope, procs, leave) if r.random() < 0.4 else ""
                out.append(f"{self.label()}if {self.test(scope)} then {branch[0]}\n{deep}else {branch[1]} end if;")
            elif way < 0.42 and d:
                out.append(f"{self.label()}either {self.simple(set(), writes, scope)} or {self.simple(set(), writes, scope)}\n"
                           f"{self.body(d - 1, writes, scope, procs, leave) if r.random() < 0.3 else ''}end either;")
            elif way < 0.52:
                v = f"w{self.n}"
                bound = r.choice([f"{v} \\in 0..1", f"{v} = {self.value(scope)}", f"{v} \\in {{i \\in 0..2 : i # {r.choice(scope)}}}"])
                out.append(f"{self.label()}with {bound} do {self.simple(used, writes, [*scope, v])} {self.simple(used, writes, [*scope, v])} end with;")
            elif way < 0.62 and procs:
                out.append(f"{self.label()}call {r.choice(procs)}({self.value(scope)});")
            elif way < 0.68 and leave:
                out.append(f"{self.label()}if {self.test(scope)} then goto {leave}; end if;")
            else:
                out.append(self.label() + " ".join(self.simple(used, writes, scope) for _ in range(r.choice([1, 2, 3]))))
        return "\n".join(out) + "\n"

    def make(self):
        r = self.r
        many = r.random() < 0.7
        text = [f"--{r.choice(['', '', 'fair '])}algorithm A", "variables x = 0, y \\in 0..1, f = [i \\in 0..1 |-> 0];"]
        text.append("define\n  Same == x = y\n  Low == f[0] < 2\nend define;")
        procs = []
        if r.random() < 0.5:
            inner = self.body(0, ["x", "y", "a"], ["x", "y", "a", "f[1]"], ["P"] if r.random() < 0.15 else [], None)
            text.append(f"procedure P(a = 0){r.choice(['', ' variables b = 1;'])} begin\n{inner}{self.label()}return;\nend procedure;")
            procs = ["P"]
        scope = ["x", "y", "f[0]", "f[1]"]
        if many:
            for i, of in enumerate(r.sample(["p \\in 0..1", "q = 2", 'q = "q"'], r.choice([1, 2]))[:2]):
                fair = r.choice(["", "", "fair ", "fair+ "])
                own = f"u{i}"
                body = self.body(1, ["x", "y", own], [*scope, own, *(["f[self]"] if "\\in" in of else [])], procs, f"E{i}")
                text.append(f"{fair}process {of.replace('q', f'q{i}', 1) if of[0] == 'q' else of}\nvariables {own} = {r.choice(['0', '1'])};\nbegin\n{body}E{i}: skip;\nend process;")
        else:
            text.append("begin\n" + self.body(2, ["x", "y"], scope, procs, "E0") + "E0: skip;")
        text.append("end algorithm;")
        props = ["Termination", "<>[](x = 0)", "[]<>(x = 0)", "(x = 1) ~> (x = 0)", "[][x' # x => y' = y]_x", "<>(y = 1)"]
        units = f"(* {chr(10).join(text)} *)\n\\* BEGIN TRANSLATION\n\\* END TRANSLATION\nInv == ({self.test(scope)}) \\/ ({self.test(scope)}) \\/ ({self.test(scope)})\nLive == {r.choice(props)}\n"
        cfg = ["SPECIFICATION Spec"]
        if r.random() < 0.3:
            cfg.append("INVARIANT Inv")
        if r.random() < 0.6:
            cfg.append("PROPERTY Live")
        if r.random() < 0.5:
            cfg.append("CHECK_DEADLOCK FALSE")
        return units + "@@@\n" + "\n".join(cfg) + "\n"


def exprs(rng, count, wrong):
    gen = More(rng, wrong=wrong)
    nodes = (gen.expr(gen.type(2), rng.choice([1, 2, 2, 3]), []) for _ in range(count))
    return [n for n in nodes if len(str(n)) < 700]


MAKERS = {
    "machine": lambda r: Machine(r, wrong=0.005, states=True).spec(),
    "printed": lambda r: Printed(r, wrong=0.003, states=r.random() < 0.7).spec(),
    "temporal": lambda r: Temporal(r).spec(),
    "steps": lambda r: Steps(r, wrong=0.005, states=True).spec(),
    "config": lambda r: Config(r, wrong=0.005, states=True).spec(),
    "modules": lambda r: Modules(r, wrong=0.005, states=True).spec(),
    "registers": lambda r: Registers(r).spec(),
    "cdot": lambda r: Cdot(r).spec(),
    "algorithm": lambda r: Node(SPEC, Algorithm(r).make()),
}


if __name__ == "__main__":
    print(MAKERS[sys.argv[1]](random.Random(sys.argv[2])))
