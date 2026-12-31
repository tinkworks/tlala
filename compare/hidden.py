#!/usr/bin/env python3
"""`SPECIFICATION \\EE h : S` on tlala against Spot, as no TLC has an answer for `\\EE`.

    python3 -I compare/hidden.py <tlala> [--spot <folder>] [--cases 500] [--seed 1]   compare random specs
    python3 -I compare/hidden.py --record [--spot <folder>]                           write tests/checks/hidden/

Spot (https://spot.lre.epita.fr/, GPL) is no part of tlala: its command line tools `autfilt` and `ltl2tgba` are run as
programs, from `--spot` or the PATH. A case is a random `S` over the visible `x` and the hidden `h` (and sometimes `k`),
with `WF` and `SF`, and a property of `x`. It is written twice from one structure, as TLA+ and as an automaton: Spot takes
the hidden variables out of the automaton, closes what is left under stuttering, and says whether a behavior of that breaks
the property. Where tlala finds an invariant broken, its counterexample must be a behavior of `S`. In some cases the `w`
of `[][Next]_w` leaves variables out, visible or hidden: tlala must refuse those and name one.
"""

import argparse
import random
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

RECORDED = Path(__file__).resolve().parent.parent / "tests" / "checks" / "hidden"


class Case:
    """A node is a tuple (x, h) or (x, h, k). `fair` holds pairs of "WF" or "SF" and a set of edges."""

    def __init__(self, init, edges, fair, prop):
        self.init, self.edges, self.fair, self.prop = sorted(init), sorted(edges), fair, prop
        self.width = len(self.init[0])
        self.hidden = ["h", "k"][: self.width - 1]
        # The places in a node of the variables that `w` has.
        self.shown = list(range(self.width))

    def module(self, name):
        vs = ["x", *self.hidden]
        all_of = f"<<{', '.join(vs)}>>"
        node = lambda n: "<<" + ", ".join(map(str, n)) + ">>"

        def step(edges):
            if not edges:
                return "FALSE"
            listed = ", ".join(node(s + t) for s, t in edges)
            primed = vs + [v + "'" for v in vs]
            return f"\\E e \\in {{{listed}}} : " + " /\\ ".join(f"{v} = e[{i + 1}]" for i, v in enumerate(primed))

        lines = [f"---- MODULE {name} ----", "EXTENDS Naturals", "VARIABLE x", "Spec == " + "".join(f"\\EE {h} : " for h in self.hidden)]
        is_first = " /\\ ".join(f"{v} = i[{i + 1}]" for i, v in enumerate(vs))
        lines.append(f"    /\\ \\E i \\in {{{', '.join(map(node, self.init))}}} : {is_first}")
        lines.append(f"    /\\ [][{step(self.edges)}]_<<{', '.join(vs[i] for i in self.shown)}>>")
        lines += [f"    /\\ {kind}_{all_of}({step(sorted(edges))})" for kind, edges in self.fair]
        lines += [f"Prop == {self.tla_property()}", "===="]
        return "\n".join(lines) + "\n"

    def config(self):
        kind = "INVARIANT" if self.prop[0] == "never" else "PROPERTY"
        return f"SPECIFICATION Spec\n{kind} Prop\nCHECK_DEADLOCK FALSE\n"

    def tla_property(self):
        kind, *of = self.prop
        if kind == "never":
            return f"x # {of[0]}"
        if kind == "steps":
            return f"[][(<<x, x'>>) \\in {{{', '.join(f'<<{a}, {b}>>' for a, b in of[0])}}}]_x"
        if kind == "leads":
            return f"(x = {of[0]}) ~> (x = {of[1]})"
        return {"eventually": "<>", "often": "[]<>", "stays": "<>[]"}[kind] + f"(x = {of[0]})"

    def ltl(self):
        """The property for `ltl2tgba`: without `X`, so that stuttering says nothing to it."""
        kind, *of = self.prop
        at = lambda x: f"({'x0' if x & 1 else '!x0'} & {'x1' if x & 2 else '!x1'})"
        if kind == "never":
            return f"G !{at(of[0])}"
        if kind == "leads":
            return f"G({at(of[0])} -> F {at(of[1])})"
        if kind == "steps":
            parts = []
            for a in range(4):
                to = [at(b) for c, b in of[0] if c == a and b != a]
                parts.append(f"G({at(a)} -> ({at(a)} W ({' | '.join(to) or '0'})))")
            return " & ".join(parts)
        return {"eventually": "F", "often": "G F", "stays": "F G"}[kind] + at(of[0])

    def automaton(self):
        """The behaviors of `S`: each letter is a state, and each node may stay as it is."""
        nodes = sorted(set(self.init) | {n for e in self.edges for n in e})
        number = {n: i + 1 for i, n in enumerate(nodes)}
        edges = sorted(set(self.edges) | {(n, n) for n in nodes})
        aps = ["x0", "x1"] + [f"{h}{bit}" for h in self.hidden for bit in (0, 1)]
        letter = lambda n: " & ".join(("" if v >> b & 1 else "!") + str(2 * i + b) for i, v in enumerate(n) for b in (0, 1))
        acceptance, marks = [], []
        for kind, action in self.fair:
            action = {(s, t) for s, t in action if s != t}
            enabled = {s for s, _ in action}
            n = len(marks)
            if kind == "WF":
                acceptance.append(f"Inf({n})")
                marks.append(lambda s, t, a=action, en=enabled: s not in en or (s, t) in a)
            else:
                acceptance.append(f"(Fin({n}) | Inf({n + 1}))")
                marks.append(lambda s, t, en=enabled: s in en)
                marks.append(lambda s, t, a=action: (s, t) in a)
        out = ["HOA: v1", f"States: {len(nodes) + 1}", "Start: 0", f"AP: {len(aps)} " + " ".join(f'"{a}"' for a in aps)]
        out += [f"Acceptance: {len(marks)} " + (" & ".join(acceptance) or "t"), "--BODY--", "State: 0"]
        out += [f"[{letter(n)}] {number[n]}" for n in self.init]
        for n in nodes:
            out.append(f"State: {number[n]}")
            for s, t in edges:
                if s == n:
                    held = [str(i) for i, holds in enumerate(marks) if holds(s, t)]
                    out.append(f"[{letter(t)}] {number[t]}" + (" {" + " ".join(held) + "}" if held else ""))
        return "\n".join([*out, "--END--"]) + "\n"

    def depths(self):
        """How many states the shortest behavior to each reachable node has."""
        depth = {n: 1 for n in self.init}
        queue = list(self.init)
        for n in queue:
            for s, t in self.edges:
                if s == n and t not in depth:
                    depth[t] = depth[n] + 1
                    queue.append(t)
        return depth


def spot(tool, args, folder):
    """Exit code 0 or 1 is an answer."""
    run = subprocess.run([tool, *args], cwd=folder, capture_output=True, text=True)
    if run.returncode > 1:
        sys.exit(f"{tool} {args}: {run.stderr}")
    return run


def holds(case, tools, folder):
    Path(folder, "s.hoa").write_text(case.automaton())
    hidden = ",".join(f"{h}{bit}" for h in case.hidden for bit in (0, 1))
    spot(tools["autfilt"], [f"--remove-ap={hidden}", "s.hoa", "-o", "p.hoa"], folder)
    spot(tools["autfilt"], ["--destut", "p.hoa", "-o", "q.hoa"], folder)
    spot(tools["autfilt"], ["--instut", "q.hoa", "-o", "c.hoa"], folder)
    spot(tools["ltl2tgba"], ["-f", f"!({case.ltl()})", "-o", "n.hoa"], folder)
    # What is kept of c.hoa is what has a behavior in common with n.hoa: one that breaks the property.
    return spot(tools["autfilt"], ["c.hoa", "--intersect=n.hoa", "-q"], folder).returncode == 1


def is_behavior(case, said):
    """Whether the states that tlala shows are a behavior of `S`."""
    states, values = [], {}
    for line in [*said.splitlines(), ""]:
        found = re.fullmatch(r"(?:/\\ )?(\w) = (\d+)", line)
        if found:
            values[found[1]] = int(found[2])
        elif values:
            states.append(tuple(values[v] for v in ["x", *case.hidden]))
            values = {}
    steps = zip(states, states[1:])
    return bool(states) and states[0] in case.init and all(s == t or (s, t) in case.edges for s, t in steps)


def random_case(draw):
    values = draw.randint(2, 4)
    hidden = [draw.randint(2, 3) for _ in range(2 if draw.random() < 0.2 else 1)]
    nodes = [(x, h) for x in range(values) for h in range(hidden[0])]
    if len(hidden) == 2:
        nodes = [(*n, k) for n in nodes for k in range(hidden[1])]
    init = draw.sample(nodes, draw.randint(1, min(3, len(nodes))))
    edges = set()
    for _ in range(draw.randint(1, 2 * len(nodes))):
        s = draw.choice(nodes)
        # Often a step of the hidden variables alone.
        t = draw.choice([n for n in nodes if draw.random() > 0.4 or n[0] == s[0]] or nodes)
        if s != t:
            edges.add((s, t))
    edges = sorted(edges)
    fair = []
    for _ in range(draw.choice([0, 1, 1, 2])):
        action = draw.sample(edges, draw.randint(0, len(edges))) if edges else []
        fair.append((draw.choice(["WF", "SF"]), action))
    value = lambda: draw.randrange(values)
    kind = draw.choice(["never", "steps", "eventually", "often", "stays", "leads"])
    if kind == "steps":
        prop = (kind, sorted({(value(), value()) for _ in range(draw.randint(1, 2 * values))}))
    elif kind == "leads":
        prop = (kind, value(), value())
    else:
        prop = (kind, value())
    return Case(init, edges, fair, prop)


def hand_cases():
    """Where a hidden variable matters: each name is a module."""
    moves = [((0, 0), (1, 0))]
    flips = [((0, 0), (0, 1)), ((0, 1), (0, 0))]
    cycle = [((0, 0), (1, 0)), ((1, 0), (0, 0))]
    guess = [((0, 0), (1, 1)), ((0, 0), (1, 2)), ((1, 1), (2, 1)), ((1, 2), (3, 2))]
    return {
        # A step of h alone comes before the one that x takes.
        "Before": Case([(0, 0)], [((0, 0), (0, 1)), ((0, 1), (1, 1))], [], ("never", 1)),
        # Which way x goes is in h before x shows it.
        "Guess": Case([(0, 0)], guess, [], ("steps", [(0, 1), (1, 2), (1, 3)])),
        # h counts the changes of x, so there are two.
        "Twice": Case([(0, 0)], [((0, 0), (1, 1)), ((1, 1), (0, 2))], [], ("often", 1)),
        "Fair": Case([(0, 0)], moves, [("WF", moves)], ("eventually", 1)),
        "Unfair": Case([(0, 0)], moves, [], ("eventually", 1)),
        # h goes on for ever while x stays.
        "Flips": Case([(0, 0)], flips, [("WF", flips)], ("eventually", 1)),
        # Whether x ever stops is chosen in the first state.
        "Stops": Case([(0, 0), (0, 1)], cycle, [("WF", cycle)], ("often", 1)),
    }


def verdict(case, holds_):
    """A row of expected.tsv: the exit code, the verdict, the states of a pass and those of a counterexample."""
    depth = case.depths()
    if holds_:
        return ["0", "pass", str(len(depth)), "0"]
    if case.prop[0] == "never":
        return ["12", "Invariant Prop", "0", str(min(d for n, d in depth.items() if n[0] == case.prop[1]))]
    if case.prop[0] == "steps":
        allowed = set(case.prop[1])
        broken = [depth[s] + 1 for s, t in case.edges if s in depth and s[0] != t[0] and (s[0], t[0]) not in allowed]
        return ["13", "action property", "0", str(min(broken))]
    # A loop may be shown with any of the nodes once, and one of them again.
    return ["13", "temporal property", "0", str(len(depth) + 1)]


def record(tools):
    RECORDED.mkdir(exist_ok=True)
    rows = ["config\texit\tverdict\tdistinct\ttrace"]
    draw = random.Random(2)
    cases = hand_cases()
    # One random case of each kind of property, both ways where there are both.
    seen = set()
    with tempfile.TemporaryDirectory() as folder:
        for _ in range(2000):
            case = random_case(draw)
            key = (case.prop[0], holds(case, tools, folder))
            if key not in seen:
                seen.add(key)
                cases[f"{case.prop[0].title()}{'Holds' if key[1] else 'Breaks'}"] = case
        for name, case in cases.items():
            (RECORDED / f"{name}.tla").write_text(case.module(name))
            (RECORDED / f"{name}.cfg").write_text(case.config())
            rows.append("\t".join([f"{name}.cfg", *verdict(case, holds(case, tools, folder))]))
    (RECORDED / "expected.tsv").write_text("\n".join(rows) + "\n")
    version = spot(tools["autfilt"], ["--version"], ".").stdout.splitlines()[0]
    # Without the path of the program, which is of the machine that records.
    (RECORDED / "spot.txt").write_text(version[version.index("(spot)") :] + "\n")
    print(f"{len(rows) - 1} cases written to {RECORDED}")


def compare(tlala, tools, cases, seed):
    draw = random.Random(seed)
    found = Counter()
    # Apart, so that the cases are those that `--record` draws too.
    left_out = random.Random(f"w {seed}")
    refused = 0
    with tempfile.TemporaryDirectory() as folder:
        for i in range(cases):
            case = random_case(draw)
            if left_out.random() < 0.15:
                case.shown = sorted(left_out.sample(case.shown, left_out.randrange(1, case.width)))
            Path(folder, "T.tla").write_text(case.module("T"))
            Path(folder, "T.cfg").write_text(case.config())
            run = subprocess.run([tlala, "check", "T.tla", "--workers", "1"], cwd=folder, capture_output=True, text=True, timeout=60)
            if len(case.shown) < case.width:
                missing = [v for i, v in enumerate(["x", *case.hidden]) if i not in case.shown]
                if run.returncode != 5 or not any(f"nothing says what `{v}` is after a step" in run.stderr for v in missing):
                    print(f"seed {seed}, case {i}: `w` leaves out {missing}, and tlala exits {run.returncode}:")
                    print(case.module("T"), case.config(), run.stdout, run.stderr, sep="\n")
                    return 1
                refused += 1
                continue
            want = verdict(case, holds(case, tools, folder))
            states = re.search(r"([\d,]+) distinct states found", run.stdout)
            right = str(run.returncode) == want[0]
            if right and want[1] == "pass":
                right = states is not None and states[1].replace(",", "") == want[2]
            if right and want[1] == "Invariant Prop":
                right = is_behavior(case, run.stdout)
            if not right:
                print(f"seed {seed}, case {i}: Spot says {want}, tlala exits {run.returncode}:")
                print(case.module("T"), case.config(), run.stdout, run.stderr, sep="\n")
                return 1
            found[case.prop[0], want[1] == "pass", len(case.hidden), bool(case.fair)] += 1
    passed = sum(n for key, n in found.items() if key[1])
    print(f"{refused} cases with a `w` that leaves a variable out, each refused")
    print(f"{cases - refused} cases as Spot says: {passed} hold, {cases - refused - passed} don't; "
          f"{sum(n for k, n in found.items() if k[2] == 2)} with two hidden variables, {sum(n for k, n in found.items() if k[3])} with fairness")
    for kind in ["never", "steps", "eventually", "often", "stays", "leads"]:
        both = [sum(n for k, n in found.items() if k[:2] == (kind, way)) for way in (True, False)]
        print(f"  {kind}: {both[0]} hold, {both[1]} don't")
    return 0


def main():
    ask = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ask.add_argument("tlala", nargs="?")
    ask.add_argument("--record", action="store_true")
    ask.add_argument("--spot", help="the folder of autfilt and ltl2tgba")
    ask.add_argument("--cases", type=int, default=500)
    ask.add_argument("--seed", type=int, default=1)
    asked = ask.parse_args()
    tools = {name: shutil.which(name, path=asked.spot) for name in ["autfilt", "ltl2tgba"]}
    if not all(tools.values()):
        sys.exit("autfilt and ltl2tgba of Spot aren't there: put them on the PATH or name their folder with --spot")
    if asked.record:
        record(tools)
        return 0
    if not asked.tlala or asked.cases < 1:
        ask.error("name the tlala to compare, or --record; --cases is at least 1")
    return compare(str(Path(asked.tlala).resolve()), tools, asked.cases, asked.seed)


if __name__ == "__main__":
    sys.exit(main())
