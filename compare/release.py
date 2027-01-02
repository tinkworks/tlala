#!/usr/bin/env python3
"""Whether a build may be released: random specs of every generator here on TLC 1.7.4, the build and the last release.

    python3 -I compare/release.py <tla2tools.jar> <tlala> <the last release's tlala> --seed 1 --count 1000
    python3 -I compare/release.py <tla2tools.jar> <tlala> <the last release's tlala> --only temporal steps --keep <folder>

It fails, and names each spec, where the build's answer isn't TLC's and it doesn't say that it has none, and where it refuses one that the
last release had right. A refusal that the last release had too, and a value where TLC fails and the last release had one, are only counted. It says
how many specs TLC had an answer for, and an area with none is an error too. `--keep` has the folder in which each spec that differs is left, with
what all three say.

An answer is the verdict, the name of what is violated, the states found, each with its values, the states generated, the depth, the length of a
counterexample and what the spec prints. The build is also held to itself: with one thread, four threads and `--memory 0` it must say the same.
The areas are those of random_checks.py and the other random_*.py, which say what is in them.

By hand: it needs Java. 1000 specs of each area take about 20 minutes with the 4 processes of `--jobs 4`.
"""

import argparse
import functools
import random
import re
import subprocess
import sys
import tempfile
import threading
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
import random_checks  # noqa: E402
import random_levels  # noqa: E402
import random_pluscal  # noqa: E402
import random_scopes  # noqa: E402
import random_specs  # noqa: E402
import random_views  # noqa: E402

HEAD = "EXTENDS Integers, Sequences, FiniteSets, Bags, TLC\nCONSTANTS m1, m2\n"
MODELS = "CONSTANTS\n    m1 = m1\n    m2 = m2\n"
# A JVM keeps something of each check, so it is ended after so many.
CHECKS_OF_A_JVM = 50


class Tlc:
    """JVMs that stay up and answer one check after the other (Checks.java), as many as there are threads that ask at once."""

    def __init__(self, jar):
        self.jar, self.free, self.all = jar, [], []
        self.classes = tempfile.TemporaryDirectory()
        subprocess.run(["javac", "-cp", jar, "-d", self.classes.name, str(HERE / "Checks.java"), str(HERE / "Values.java")], check=True)

    def start(self):
        tmp = tempfile.TemporaryDirectory()
        cmd = ["java", "-Xmx900m", "-Xss16m", "-XX:+UseSerialGC", "-XX:TieredStopAtLevel=1", f"-Djava.io.tmpdir={tmp.name}"]
        cmd += ["-Dtlc2.tool.impl.Tool.cdot=true", "-cp", self.classes.name, "Checks", *self.jar.split(":")]
        p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, errors="replace")
        p.tmp, p.asked = tmp, 0
        self.all.append(p)
        return p

    def stop(self, p):
        p.kill()
        p.communicate()
        p.tmp.cleanup()
        self.all.remove(p)

    def ask(self, args, limit=20):
        """What TLC prints, and its exit code: None where it takes too long or fails for memory."""
        try:
            p = self.free.pop()
        except IndexError:
            p = self.start()
        p.asked += 1
        p.stdin.write("\t".join(args) + "\n")
        p.stdin.flush()
        slow = threading.Timer(limit, p.kill)
        slow.start()
        out, code = [], None
        for line in p.stdout:
            if line.startswith("!!DONE "):
                code = int(line.split()[1])
                break
            out.append(line)
        slow.cancel()
        text = "".join(out)
        if code is None or p.asked >= CHECKS_OF_A_JVM:
            self.stop(p)
        else:
            self.free.append(p)
        return text, None if "ran out of memory" in text or "!!BROKEN" in text else code

    def end(self):
        for p in list(self.all):
            self.stop(p)


# Refusals that README.md names, and that an older release didn't have: it had the answer by chance.
NAMED = r"the `VIEW` makes one state of two"


def run(cmd, cwd, limit=10):
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, errors="replace", timeout=limit)
        return p.stdout + p.stderr, p.returncode
    except subprocess.TimeoutExpired:
        return "", None


TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|<<|>>|\|->|:>|@@|\.\.|-?\w+|\S')


def plain(text):
    """A printed value in one way of writing it. TLC keeps how a set or a record was made where nothing has compared it:
    `1..3` and `{1, 2, 3}`, `[b |-> 1, a |-> 2]` and `[a |-> 2, b |-> 1]`, and a record or a function of strings."""
    said = TOKEN.findall(text)
    at = 0

    def value():
        nonlocal at
        t = said[at]
        at += 1
        if t in ("<<", "{"):
            return t + ",".join(items(",", ">>" if t == "<<" else "}")) + (">>" if t == "<<" else "}")
        if t == "[" and said[at + 1] == "|->" and said[at] != "]":
            return function(",", "|->", "]")
        if t == "(" and ":>" in said[at:]:
            return function("@@", ":>", ")")
        if t[0] == '"' and len(t) > 2 and t[1:2] in "<[{(":
            # What `ToString` has said of a value.
            return '"' + plain(re.sub(r"\\(.)", r"\1", t[1:-1])) + '"'
        if said[at : at + 1] == [".."]:
            at += 2
            return "{" + ",".join(map(str, range(int(t), min(int(said[at - 1]), int(t) + 99) + 1))) + "}"
        return t

    def items(between, end):
        nonlocal at
        out = []
        while said[at] != end:
            out.append(value())
            at += said[at] == between
        at += 1
        return out

    def function(between, to, end):
        nonlocal at
        out = []
        while said[at] != end:
            key = value()
            if said[at] != to:
                raise ValueError(text)
            at += 1
            out.append((key if to == ":>" else f'"{key}"', value()))
            at += said[at] == between
        at += 1
        return "(" + "@@".join(f"{k}:>{v}" for k, v in sorted(out)) + ")"

    try:
        out = value()
        return out if at == len(said) else "".join(said)
    except (IndexError, ValueError):
        # Something that isn't a value, as a function that TLC hasn't worked out.
        return "".join(said)


def state(text):
    """A state with its variables by name: each tool has an order of its own."""
    return " ".join(sorted(" = ".join(map(plain, v.split(" = ", 1))) for v in re.split(r"^/\\ |\n/\\ ", text.strip()) if v))


def states_of(path):
    """The states that a `-dump` has, in an order of their own, if they are not too many: a spec without an end leaves gigabytes."""
    if not path.exists() or path.stat().st_size > 2_000_000:
        return None
    # TLC writes an initial state once for each way that leads to it.
    return sorted({state(s) for s in re.split(r"^State \d+:.*$", path.read_text(errors="replace"), flags=re.M) if s.strip()})


def printed(text):
    """What the spec prints, each once: how often TLC works something out is its own affair."""
    # TLC breaks long values over several lines, and ends a tuple that it breaks with ` >>`.
    found = re.findall(r'^<<\s*"@",.*?>>$(?!\n\s)', text, re.M | re.S)
    alike = {plain(f): " ".join(f.split()) for f in found}
    return sorted(alike), [alike[k] for k in sorted(alike, key=lambda k: (k.split(",")[:3], k))]


def same_prints(binary, a, b):
    """Whether two lists of prints have the same values: TLC writes `{{}, {1}}` for the `SUBSET {1}` that tlala prints."""

    def value(text):
        """The print with what `ToString` said of a value as the value."""
        text = re.sub(r'"([<\[{(](?:[^"\\]|\\.)*|-?\d+\.\.-?\d+|SUBSET (?:[^"\\]|\\.)*)"', lambda m: re.sub(r"\\(.)", r"\1", m[1]), text)
        return re.sub(r"(-?\d+\.\.-?\d+)", r"(\1)", text).replace("-2147483648", "(-2147483647 - 1)")

    if len(a) != len(b):
        return False
    lines = "".join(f"ASSUME ({value(x)}) = ({value(y)})\n" for x, y in zip(a, b))
    with tempfile.TemporaryDirectory() as d:
        write(d, {"T.tla": f"---- MODULE T ----\n{HEAD}{lines}====\n", "T.cfg": MODELS})
        return run([binary, "check", "T.tla"], d)[1] == 0


def answer(text, code, dump=None, any_name=False):
    """The parts of an answer that can be compared, by name. With `any_name`, as a `SYMMETRY` has it, which of the states that are
    the same but for the names is found isn't one of them."""
    if code is None:
        return {"verdict": "slow"}
    verdict, *more = random_specs.answer(text, code)
    if verdict == "fine" and "Temporal properties were violated" in text:
        verdict = "property"
    if verdict == "invariant" and not more[0]:
        verdict = "invariant of a property"
    out = {"verdict": verdict}
    if re.search(r"ConfigFileException|TLC cannot handle the temporal formula|must be of forms <>\[\]A", text):
        return {"verdict": "can't", "why": why(text)}
    if verdict == "error" or verdict == "syntax" or verdict.startswith("exit"):
        return {**out, "why": why(text)}
    if verdict in ("invariant", "deadlock", "step", "invariant of a property"):
        # TLC may fail to write the step that it has found, and then shows only the state before it.
        if verdict != "step" or more[-1] > 1:
            out["length"] = more[-1]
        if "andom behaviors" in text or "imulation" in text:
            # TLC leaves a step out that changes nothing.
            shown = [state(s) for s in re.findall(r"^State \d+: .*\n((?:.+\n)+)", text, re.M)]
            out["length"] = sum(a != b for a, b in zip([None, *shown], shown)) or 1
        if verdict in ("invariant", "step"):
            out["name"] = more[0]
    if verdict in ("fine", "property") and len(more) == 2:
        out["generated"], out["distinct"] = more
        # Of no state at all TLC says that the depth is 1.
        if out["distinct"] != "0" and (depth := re.search(r"depth of the complete state graph search is (\d+)", text)):
            out["depth"] = depth[1]
        if dump is not None and not any_name:
            out["states"] = dump
    if verdict == "fine":
        out["prints"], out["raw"] = printed(text)
    return out


def why(text):
    lines = [ln.strip() for ln in text.splitlines() if re.match(r"\s*(Error|error|T\.tla|T\.cfg|thread|Attempted|TLC (encountered|threw)|The (inv|sec|exc)|In eval|Temporal|\S+ refuse)", ln)]
    return " | ".join(lines)[:400] or text[-300:]


NONE = ("error", "syntax")


def differs(ours, theirs):
    """How `ours` isn't TLC's answer `theirs`: None if it is, else a word for it and the parts."""
    m, t = ours["verdict"], theirs["verdict"]
    if "slow" in (m, t) or "can't" in (m, t):
        return None
    if m.startswith("exit"):
        return "crashes", [m]
    if m in NONE or t in NONE:
        if m in NONE and t in NONE:
            return None
        if m in NONE:
            # Both found something wrong, and which of several comes first is a matter of order.
            return ("refuses", ["verdict"]) if t == "fine" or t == "property" else None
        return ("accepts", ["verdict"]) if m in ("fine", "property") else None
    if m != t:
        # Of what is wrong with the steps of the states at one depth, each has an order of its own (README.md, "where it differs from TLC on purpose").
        # A deadlock is shown up to such a state, and anything else with the step from it.
        before = [a.get("length", 0) - (a["verdict"] != "deadlock") for a in (ours, theirs)]
        if "fine" not in (m, t) and "property" not in (m, t) and before[0] == before[1]:
            return None
        of_one = {"property", "property at once", "invariant of a property", "step"}
        if {m, t} <= of_one:
            # The same property, which one of them has as an invariant.
            return None
        if {m, t} <= {*of_one, "invariant", "deadlock"} and "property" in (m, t):
            return "order", ["verdict"]
        return "wrong", ["verdict"]
    parts = [k for k in theirs if k not in ("verdict", "why", "name", "raw") and k in ours and ours[k] != theirs[k]]
    if parts == ["generated"]:
        return "counts", parts
    return ("wrong", parts) if parts else None


def spec_files(node):
    """The spec and its config, and before them a module that the spec extends, if it has one."""
    *module, text, cfg = str(node).split("@@@\n")
    files = {"T.tla": f"---- MODULE T ----\n{'EXTENDS M' if module else HEAD}\n{text}\n====\n", "T.cfg": MODELS + cfg + "\n"}
    return files | {"M.tla": f"---- MODULE M ----\n{HEAD}{m}\n====\n" for m in module}


def write(d, files):
    for name, text in files.items():
        Path(d, name).write_text(text)


@functools.cache
def options(binary):
    """What `check` can be asked for: an old release has less."""
    return run([binary, "check", "--help"], None)[0]


def ours(binary, d, more=()):
    if any(o.startswith("--") and o not in options(binary) for o in more):
        return {"verdict": "can't"}
    dump = Path(d, "ours.dump")
    dump.unlink(missing_ok=True)
    if "--dump" in options(binary) and not more:
        more = [*more, "--dump", dump.name]
    text, code = run([binary, "check", "T.tla", "--config", "T.cfg", "--workers", "1", *more], d)
    return answer(text, code, states_of(dump), symmetric(d))


def symmetric(d):
    return "SYMMETRY" in Path(d, "T.cfg").read_text()


def theirs(tlc, d, more=()):
    dump = Path(d, "theirs.dump")
    dump.unlink(missing_ok=True)
    more = more or ["-dump", str(dump)]
    text, code = tlc.ask(["-workers", "1", "-fp", "0", *more, "-config", f"{d}/T.cfg", f"{d}/T"])
    return answer(text, code, states_of(dump), symmetric(d))


def same_otherwise(binary, d, one):
    """Whether the build says the same with more threads, and with its states on disk."""
    for how in (["--workers", "4"], ["--workers", "2", "--memory", "0", "--metadir", "kept"]):
        if how[-2] not in options(binary):
            continue
        text, code = run([binary, "check", "T.tla", "--config", "T.cfg", *how], d)
        other = answer(text, code)
        if wrong := differs({**one, "prints": other.get("prints")}, other):
            return " ".join(how), wrong, other
    return None


class Case:
    """A spec, TLC's answer, those of the build and of the last release, and what is wrong with the first."""

    def __init__(self, name, files, t, said, own=None, newer=None, least=None):
        self.name, self.files, self.t, self.said, self.own, self.newer, self.least = name, files, t, said, own, newer, least
        self.how = differs(said[0], t)
        was = differs(said[1], t) if len(said) > 1 else None
        self.was = was[0] if was else "right" if said[-1]["verdict"] != "can't" else "can't"


def one_check(ctx, name, files, translated=False, more=(), jar=None):
    """A spec on TLC and the builds. Where TLC 1.7.4 and the build differ, a newer TLC is asked too if there is one."""
    with tempfile.TemporaryDirectory() as d:
        d = str(Path(d).resolve())
        write(d, files)
        if translated:
            first, _ = (ctx.newer or ctx.tlc).ask(["-translate", f"{d}/T.tla"]) if jar else ctx.tlc.ask(["-translate", f"{d}/T.tla"])
            if "Translation completed." not in first:
                return None
        t = theirs(jar or ctx.tlc, d, more[0] if more else ())
        if translated:
            write(d, files)
            run([ctx.tlala, "translate", "T.tla"], d)
        said = [ours(b, d, more[1] if more else ()) for b in (ctx.tlala, ctx.last)]
        own = same_otherwise(ctx.tlala, d, said[0]) if not more else None
        for a in said:
            if a.get("prints") != t.get("prints") and a["verdict"] == t["verdict"] == "fine" and same_prints(ctx.tlala, a["raw"], t["raw"]):
                a["prints"] = t["prints"]
        case = Case(name, files, t, said, own)
        if case.how and case.how[0] in ("wrong", "order", "accepts") and ctx.newer and not jar:
            case.newer = theirs(ctx.newer, d, more[0] if more else ())
        return case


def checks(area, ctx):
    """An area of whole specs."""
    maker = random_checks.MAKERS[area]
    how = {"translated": area == "algorithm", "jar": ctx.newer if area == "cdot" else None}

    def work(i):
        name = f"{ctx.seed}/{area}/{i}"
        node = maker(random.Random(name))
        case = one_check(ctx, name, spec_files(node), **how)

        def least():
            def still(part):
                found = [one_check(ctx, name, spec_files(n), **how) for n in part]
                return [c is not None and c.how is not None and c.how[0] == case.how[0] and bad(c) == bad(case) for c in found]

            return one_check(ctx, name, spec_files(random_specs.shrink(node, still, rounds=25, width=8)), **how)

        if case:
            case.least = least
        return case

    with ThreadPoolExecutor(ctx.jobs) as pool:
        yield from pool.map(work, range(ctx.count))


def views(area, ctx):
    """Specs with a `VIEW`, of random_views.py."""
    _, mode = area.split("-")

    def work(i):
        name = f"{ctx.seed}/{area}/{i}"
        r = random.Random(name)
        with tempfile.TemporaryDirectory() as d:
            if mode == "symmetry":
                random_views.symmetry(Path(d), 1, r)
            else:
                random_views.hidden(Path(d), 1, r, mode == "followed")
            files = {"T.tla": Path(d, "T0.tla").read_text().replace("MODULE T0", "MODULE T"), "T.cfg": Path(d, "T0.cfg").read_text()}
        return one_check(ctx, name, files)

    with ThreadPoolExecutor(ctx.jobs) as pool:
        yield from pool.map(work, range(ctx.count))


def simulate(area, ctx):
    """Random behaviors, which both draw alike, of specs without temporal properties: those each tool asks at another state."""

    def work(i):
        name = f"{ctx.seed}/{area}/{i}"
        r = random.Random(name)
        files = spec_files(random_checks.MAKERS[r.choice(["machine", "steps", "temporal", "config"])](r))
        files["T.cfg"] = re.sub(r"PROPERTY Prop\d\n", "", files["T.cfg"])
        n, depth, seed = r.choice([5, 20]), r.choice([5, 20, 60]), r.randrange(1000)
        ours = ["--simulate", str(n), "--depth", str(depth), "--seed", str(seed)]
        return one_check(ctx, name, files, more=(["-simulate", f"num={n}", "-depth", str(depth), "-seed", str(seed)], ours))

    with ThreadPoolExecutor(ctx.jobs) as pool:
        yield from pool.map(work, range(ctx.count))


def said(value, why):
    """A value of random_specs.Run as an answer."""
    if value in ("error", "syntax", "slow"):
        return {"verdict": value, "why": why}
    return {"verdict": "fine", "prints": plain('"' + value + '"')}


class Expressions(random_specs.Run):
    """random_specs.py's questions, each module of them to TLC anew: the order of strings and of fields is the one in which it met them."""

    def __init__(self, tlc, tlala):
        self.tlc, self.tlala = tlc, tlala

    def module(self, exprs, known=()):
        """The expressions but those that are `known`. These are there too, so that their names are met in the same order."""
        lines = random_specs.module(exprs, HEAD.split("CONSTANTS")[0]).split("\n")
        for i in known:
            # With an argument, as TLC works out a definition without one before anything else.
            lines[self.line(0) - 1 + i] = f'Had{i}(had) == <<"@", {exprs[i]}>>'
        return "\n".join(lines)

    def line(self, i):
        """The line that has the expression `i`."""
        return random_specs.module(["0"], HEAD.split("CONSTANTS")[0]).split("ASSUME")[0].count("\n") + 1 + i

    def halves(self, ask, exprs):
        """A mistake in one leaves the module without any value."""
        return ask(exprs[: len(exprs) // 2]) + ask(exprs[len(exprs) // 2 :])

    def tlc_values(self, exprs):
        out = []
        while len(out) < len(exprs):
            first = len(out)
            with tempfile.TemporaryDirectory() as d:
                write(d, {"T.tla": self.module(exprs, range(first)), "T.cfg": random_specs.MODELS})
                text, code = self.tlc.ask(["-values", d], 10)
            if "!!BROKEN" in text:
                return [("syntax", text[text.index("!!BROKEN") :][:300])] if len(exprs) == 1 else self.halves(self.tlc_values, exprs)
            failed = {int(n) + first: why for n, why in re.findall(r"^!!FAIL (\d+) (.*)$", text, re.M)}
            got = random_specs.said(text)
            while len(out) < len(exprs) and (len(out) in got or len(out) in failed or code == 0):
                i = len(out)
                out.append((got[i], "") if i in got else ("error", failed.get(i, "")))
            if code is None and len(out) < len(exprs):
                out.append(("slow", ""))
        return out

    def tlala_values(self, exprs):
        out = {}
        while len(out) < len(exprs):
            with tempfile.TemporaryDirectory() as d:
                write(d, {"T.tla": self.module(exprs, out), "T.cfg": random_specs.MODELS})
                text, code = run([self.tlala, "check", "T.tla", "--workers", "1"], d)
            if code == 1 and len(exprs) > 1:
                return self.halves(self.tlala_values, exprs)
            out |= {i: (value, "") for i, value in random_specs.said(text).items()}
            left = [i for i in range(len(exprs)) if i not in out]
            if left:
                # What can't be checked is refused before any of them is worked out, and the error says where.
                where = [int(n) - self.line(0) for n in re.findall(r"^(?:Error: )?T\.tla:(\d+):", text, re.M)]
                i = next((i for i in where if i in left), left[0])
                out[i] = ({None: "slow", 1: "syntax", 5: "error"}.get(code, f"exit {code}"), why(text))
        return [out[i] for i in range(len(exprs))]


def values(area, ctx):
    """Expressions without variables, a hundred at a time. Each pair of tools may write the same value in two ways, so tlala is asked too."""
    runs = [Expressions(ctx.tlc, binary) for binary in (ctx.tlala, ctx.last)]

    def work(at):
        r = random.Random(f"{ctx.seed}/{area}/{at}")
        if area == "pairs":
            nodes = random_specs.every_pair()[at * 100 : at * 100 + 100]
        elif area == "exprs":
            nodes = random_checks.exprs(r, 100, 0.01)
        else:
            gen = random_specs.Gen(r)
            nodes = [n for n in (gen.expr(gen.type(2), r.choice([2, 3, 3, 4]), []) for _ in range(100)) if len(str(n)) < 700]
        texts = [str(n) for n in nodes]
        theirs = runs[0].tlc_values(texts)
        both = [random_specs.disagree(run, nodes, theirs) for run in runs]
        for i, (n, (t, u)) in enumerate(zip(nodes, theirs)):
            ours = [said(both[k][i][0], both[k][i][2]) for k in (0, 1)]
            yield Case(f"{ctx.seed}/{area}/{at}/{i}", {"expression.txt": str(n) + "\n"}, said(t, u), ours)

    parts = len(random_specs.every_pair()) // 100 + 1 if area == "pairs" else max(1, ctx.count // 10)
    with ThreadPoolExecutor(ctx.jobs) as pool:
        for cases in pool.map(lambda at: list(work(at)), range(parts)):
            yield from cases


def levels(area, ctx):
    """What SANY refuses for a name, a number of arguments or a level, in the modules of random_levels.py."""
    random_levels.JVMS = ctx.jobs
    with tempfile.TemporaryDirectory() as tmp:
        config = Path(tmp, "T.cfg")
        config.write_text("INIT Init\nNEXT Next\n")
        whole = random_levels.specs_of(HERE.parent / "tests" / "specs", ctx.jar, tmp) if area == "broken" else []
        made = []
        for i in range(ctx.count):
            name = f"{ctx.seed}/{area}/{i}"
            r, d = random.Random(name), Path(tmp, str(i))
            d.mkdir()
            if whole:
                f, texts = r.choice(whole)
                files, main = {**texts, f.name: random_levels.broken(r, texts[f.name])}, f.name
            else:
                files, main = random_levels.Maker(name).spec(), "T.tla"
            write(d, files)
            made.append((name, files, str(d / main)))
        theirs = random_levels.sany(ctx.jar, [path for *_, path in made])

        def ours(binary, path):
            code, text = random_levels.tlala(binary, path, str(config))
            return {"verdict": {1: "syntax", 3: "can't", 4: "can't"}.get(code, "fine" if 0 <= code < 100 else f"exit {code}"), "why": text[-300:]}

        def work(row):
            (name, files, path), (stage, text) = row
            t = {"verdict": {"ok": "fine", "Semantic": "syntax"}.get(stage, "can't"), "why": text[-300:]}
            builds = [ours(b, path) for b in (ctx.tlala, ctx.last)]
            return Case(name, files, t if builds[0]["verdict"] != "can't" else {"verdict": "can't"}, builds)

        with ThreadPoolExecutor(ctx.jobs) as pool:
            yield from pool.map(work, zip(made, theirs))


def pluscal(area, ctx):
    """The translations of `pcal.trans` and `tlala translate`, of the algorithms of random_pluscal.py."""

    def work(i):
        seed = ctx.seed * 1_000_000 + i
        found = []
        for binary in (ctx.tlala, ctx.last):
            # A release before 0.1.8 has no `translate`.
            if run([binary, "translate", "--help"], None)[1]:
                found.append((seed, "can't", ""))
            else:
                found.append(random_pluscal.compare((lambda f: ctx.tlc.ask(["-translate", str(f)])[0], binary, seed)))
        builds = [{"verdict": "can't"} if what == "can't" else {"verdict": "fine", "prints": "alike" if what in ("same", "refused") else text} for _, what, text in found]
        return Case(f"{ctx.seed}/{area}/{seed}", {"said.tla": found[0][2]}, {"verdict": "fine", "prints": "alike"}, builds)

    with ThreadPoolExecutor(ctx.jobs) as pool:
        yield from pool.map(work, range(ctx.count))


def scopes(area, ctx):
    """Nests of modules and instances, of random_scopes.py, by the values that they read."""

    def work(i):
        seed = ctx.seed * 1_000_000 + i
        spec = random_scopes.Spec(random.Random(seed))
        spec.build()
        files = {"T.cfg" if name == "cfg" else f"{name}.tla": text for name, text in spec.files.items()}
        with tempfile.TemporaryDirectory() as d:
            d = str(Path(d).resolve())
            write(d, files)
            text, code = ctx.tlc.ask(["-workers", "1", "-config", f"{d}/T.cfg", f"{d}/T"])
            found = [(random_scopes.items(text), text, code)]
            for binary in (ctx.tlala, ctx.last):
                text, code = run([binary, "check", "T.tla"], d)
                found.append((random_scopes.items(text), text, code))
        said = [{"verdict": "fine", "prints": v} if v else {"verdict": "slow" if code is None else "error", "why": why(text)} for v, text, code in found]
        return Case(f"{ctx.seed}/{area}/{seed}", files, said[0], said[1:])

    with ThreadPoolExecutor(ctx.jobs) as pool:
        yield from pool.map(work, range(ctx.count))


def recover(area, ctx):
    """A search that is killed again and again and goes on from its checkpoint, against one that isn't."""
    count = Counter()

    def work(i):
        name = f"{ctx.seed}/{area}/{i}"
        r = random.Random(name)
        sizes = [r.choice([20, 40, 60]) for _ in range(3)]
        steps = " \\/ ".join(f"({v}' = ({v} + {r.randrange(1, 4)}) % {m} /\\ UNCHANGED <<{', '.join(w for w in 'xyz' if w != v)}>>)" for v, m in zip("xyz", sizes))
        lines = ["VARIABLES x, y, z", "vars == <<x, y, z>>", f"Init == x \\in 0..{r.randrange(4)} /\\ y = 0 /\\ z = 0", f"Next == {steps}"]
        lines += [f"Inv == x + y + z # {r.choice([90, 1000, 1000])}", "Box == [][x' # y]_vars", "Live == []<>(x = 0)", "Spec == Init /\\ [][Next]_vars /\\ WF_vars(Next)"]
        cfg = ["SPECIFICATION Spec", "INVARIANT Inv", *(["PROPERTY Live"] if r.random() < 0.3 else [])]
        files = spec_files("\n".join(lines) + "\n@@@\n" + "\n".join(cfg))
        with tempfile.TemporaryDirectory() as d:
            write(d, files)
            text, code = run([ctx.tlala, "check", "T.tla", "--workers", "1"], d, 60)
            whole = answer(text, code)
            how, kills = ["--checkpoint", "0", "--metadir", "kept"], 0
            for _ in range(12):
                limit = r.uniform(0.05, 0.6) if kills < 3 else 60
                cmd = [ctx.tlala, "check", "T.tla", *how, "--workers", r.choice("124"), *r.choice([[], ["--memory", "0"]])]
                text, code = run(cmd, d, limit)
                if code is not None:
                    break
                kills += 1
                # Without a checkpoint yet there is nothing to go on from.
                how = ["--recover", "kept", "--checkpoint", "0"] if any(Path(d, "kept").glob("*heckpoint*")) else ["--checkpoint", "0", "--metadir", f"kept{kills}"]
            count["kills"] += kills
            return Case(name, files, whole, [answer(text, code)])

    with ThreadPoolExecutor(ctx.jobs) as pool:
        yield from pool.map(work, range(max(1, ctx.count // 20)))
    print(f"recover: {count['kills']} searches killed")


AREAS = {"values": values, "exprs": values, "pairs": values}
AREAS |= {name: checks for name in random_checks.MAKERS}
AREAS |= {"views-symmetry": views, "views-hidden": views, "views-followed": views, "simulate": simulate}
AREAS |= {"levels": levels, "broken": levels, "pluscal": pluscal, "scopes": scopes, "recover": recover}


def bad(c):
    """Why a build with this case may not be released, if it is so."""
    if c.own:
        return f"isn't the same with {c.own[0]}"
    if not c.how:
        return None
    if c.newer and differs(c.said[0], c.newer) is None and c.newer["verdict"] not in ("slow", "can't"):
        return None
    if c.how[0] == "refuses" and re.search(NAMED, c.said[0]["why"]):
        return None
    if c.how[0] in ("refuses", "crashes"):
        return "refused, and the last release had it right" if c.was == "right" else "crashes" if c.how[0] == "crashes" else None
    two_as_one = "\\cdot" in c.files.get("T.tla", "")
    if c.how[0] == "counts" and two_as_one and int(c.said[0]["generated"]) < int(c.t["generated"]):
        # TLC counts a step of `A \\cdot B` once for each state in the middle.
        return None
    if two_as_one and (c.t["verdict"], c.said[0]["verdict"]) == ("invariant of a property", "deadlock"):
        # Both are so. Newer TLCs see at once that `~<>P` doesn't hold in a state, and TLC 1.7.4 once the search is done.
        return None
    if c.how[0] == "accepts":
        # Where TLC fails README.md names many things that have a value here.
        return None if c.was == "accepts" else "has an answer where TLC fails, and the last release had none"
    return "isn't TLC's answer"


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("jar", type=lambda f: ":".join(str(Path(j).resolve()) for j in f.split(":")))
    p.add_argument("tlala", type=lambda f: str(Path(f).resolve()))
    p.add_argument("last", type=lambda f: str(Path(f).resolve()))
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--count", type=int, default=1000, help="how many specs of each area")
    p.add_argument("--only", nargs="+", choices=list(AREAS), default=list(AREAS))
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--keep", type=Path)
    p.add_argument("--least", type=int, default=0, help="make so many of the specs of each area that differ as small as it can")
    p.add_argument("--newer", type=lambda f: str(Path(f).resolve()), help="a newer TLC, to ask where the build isn't TLC 1.7.4's answer, and about `\\cdot`")
    args = p.parse_args()
    args.made = Counter()
    args.tlc, args.newer = Tlc(args.jar), args.newer and Tlc(args.newer)
    failed = []
    try:
        for area in args.only:
            if area == "cdot" and not args.newer:
                print("cdot: left out, as it needs --newer")
                continue
            if not report(area, args):
                failed.append(area)
    finally:
        args.tlc.end()
        if args.newer:
            args.newer.end()
    print(f"release: not with this build, for {', '.join(failed)}" if failed else "release: nothing found")
    sys.exit(1 if failed else 0)


def report(area, ctx):
    """Compares an area's specs, says what it found, and whether the build may be released for it."""
    count, verdicts, found, answered = Counter(), Counter(), [], 0
    for c in AREAS[area](area, ctx):
        if c is None:
            count["not translated by TLC's"] += 1
            continue
        verdicts[c.t["verdict"]] += 1
        if c.t["verdict"] in ("slow", "can't") or c.said[0]["verdict"] == "slow":
            count["too slow" if c.t["verdict"] != "can't" else "can't be checked by TLC"] += 1
            continue
        count["compared"] += 1
        answered += c.t["verdict"] not in NONE
        why_not = bad(c)
        if c.how:
            count[f"{c.how[0]} (last: {c.was})" + ("" if why_not or c.how[0] in ("refuses", "accepts") else ", as a newer TLC")] += 1
        elif c.was != "right":
            count[f"right (last: {c.was})"] += 1
        if why_not:
            found.append((c, why_not))
        if ctx.keep and (c.how or c.own):
            keep(area, ctx, c, why_not)
    print(f"{area}: {count['compared']} specs compared, {answered} of them with an answer by TLC, {len(found)} bad. {dict(count)}; by TLC {dict(verdicts)}", flush=True)
    for c, why_not in found:
        parts = ", ".join((c.own[1] if c.own else c.how)[1])
        print(f"  {c.name}: {why_not} ({parts}); last: {c.was}", flush=True)
    if not answered:
        print(f"  {area}: nothing was compared with an answer of TLC's")
    return not found and answered > 0


def keep(area, ctx, c, why_not):
    what = "itself" if c.own else c.how[0]
    d = ctx.keep / f"{'bad' if why_not else 'known'}-{what}-{c.was}-{c.name.replace('/', '-')}"
    d.mkdir(parents=True, exist_ok=True)
    if why_not and c.how and c.least and ctx.made[area] < ctx.least:
        ctx.made[area] += 1
        c = c.least() or c
    write(d, c.files)
    lines = [("TLC", c.t), ("build", c.said[0]), ("last", c.said[-1])]
    lines += [("newer", c.newer)] if c.newer else []
    lines += [(c.own[0].replace(" ", "_"), c.own[2])] if c.own else []
    Path(d, "said.txt").write_text("".join(f"{who} {said}\n" for who, said in lines))


if __name__ == "__main__":
    main()
