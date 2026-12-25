#!/usr/bin/env python3
"""Run every TLA+ spec and config of tinkworks' repositories on TLC 1.7.4, tla-mc, tlx and tlala, and compare.

Called by compare/run.sh, which first fetches the repositories, the jars and the two Rust checkers.
Standard library only. Subcommands:

  collect                 list the specs and configs found (writes nothing)
  run [filters]           check every config with every tool, into $COMPARE_DIR/baseline.jsonl
  mutants [filters]       apply compare/mutants.tsv and check each broken spec with every tool
  parse                   run `tlala parse` ($TLALA, default target/release/tlala) on every module, into
                          compare/results/parse.tsv; fails if a module is a syntax error to it
  report                  write compare/results/*.tsv and compare/results/RESULTS.md

Filters: --repo NAME (repeatable), --cfg SUBSTRING, --tools a,b, --timeout SECONDS, --fresh.
--workers N gives every tool N threads (default: every core). --jobs N checks N configs at a time, for
answers only: the times then depend on what runs beside them, so take times with one job.
`tlala` is this repository's own, built with `cargo build --release`, or the binary that $TLALA names.
A finished (tool, config) pair is kept in the jsonl, so an interrupted run resumes.
"""

import argparse
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
WORK = Path(os.environ.get("COMPARE_DIR") or ROOT / "target" / "compare")
TOOLS = WORK / "tools"
REPOS = WORK / "repos"
RESULTS = HERE / "results"

# Every tool, as a column of the table. `tlc` is the reference: TLC 1.7.4, the version the repositories pin.
ALL_TOOLS = ["tlc", "tla-mc", "tlx", "tlx-default", "tlala", "tlc-1.8.0"]
DEFAULT_TOOLS = ["tlc", "tla-mc", "tlx", "tlx-default", "tlala"]
TLALA = os.path.abspath(os.environ.get("TLALA") or ROOT / "target" / "release" / "tlala")
WORKERS = "auto"
REPEAT_UNDER_SECONDS = 30  # a run this fast is repeated: the median of three

# How each repository runs TLC (read from its scripts, 2026-12-20): which flags change the answer.
# deadlock_off: `-deadlock`, which turns the deadlock check off. jar: the TLC the repository pins.
PROFILE = {
    "mek": dict(deadlock_off=False, jar="1.7.4"),
    "erk": dict(deadlock_off=False, jar="1.7.4"),
    "reseetz": dict(deadlock_off=False, jar="1.7.4"),
    "rust-build": dict(deadlock_off=False, jar="1.7.4"),
    "tot": dict(deadlock_off=False, jar="1.7.4"),
    "waaagh": dict(deadlock_off=None, jar="1.8.0"),  # None: -deadlock on models/, not on docs/verification
    "simee": dict(deadlock_off=True, jar="1.8.0"),
    "spectra": dict(deadlock_off=False, jar="1.8.0"),
}


def die(msg):
    print(f"compare: {msg}", file=sys.stderr)
    sys.exit(2)


def read_tsv(path):
    rows = []
    for line in Path(path).read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            rows.append(line.split("\t"))
    return rows


def pins():
    out = {"repo": {}, "jar": {}, "crate": {}}
    for row in read_tsv(HERE / "pins.tsv"):
        out[row[0]][row[1]] = row[2:]
    return out


# ---------------------------------------------------------------- collecting

def git_files(repo):
    r = subprocess.run(["git", "-C", str(REPOS / repo), "ls-files", "*.tla", "*.cfg"],
                       capture_output=True, text=True, check=True)
    return sorted(r.stdout.split())


def spec_for(cfg, tlas):
    """The module a config belongs to: the longest module name in its directory that starts its name."""
    d = os.path.dirname(cfg)
    stem = os.path.basename(cfg)[:-4]
    mods = [t for t in tlas if os.path.dirname(t) == d]
    best = [t for t in mods if stem.startswith(os.path.basename(t)[:-4])]
    if best:
        return max(best, key=len)
    return mods[0] if len(mods) == 1 else None


def waaagh_expected():
    p = REPOS / "waaagh" / "models" / "expected.tsv"
    out = {}
    if p.exists():
        for row in read_tsv(p):
            out[row[0]] = dict(expect=row[1], tier=row[2], invariant=row[3], secs=row[4])
    return out


def simee_expected():
    """check-broker-lease.sh: `run <cfg> <exit code> <what>`."""
    p = REPOS / "simee" / "scripts" / "check-broker-lease.sh"
    out = {}
    if p.exists():
        for m in re.finditer(r'^(?:\(\(quick\)\) \|\| )?run (\S+\.cfg) (\d+) "([^"]*)"', p.read_text(), re.M):
            out[m.group(1)] = dict(rc=int(m.group(2)), what=m.group(3))
    return out


def collect():
    entries, skipped = [], []
    wexp, sexp = waaagh_expected(), simee_expected()
    for repo in PROFILE:
        if not (REPOS / repo / ".git").exists():
            die(f"{repo} is not fetched: run compare/run.sh setup")
        files = git_files(repo)
        tlas = [f for f in files if f.endswith(".tla")]
        for cfg in [f for f in files if f.endswith(".cfg")]:
            text = (REPOS / repo / cfg).read_text()
            if not re.search(r"^\s*(SPECIFICATION|INIT)\b", text, re.M):
                skipped.append((repo, cfg, "not a TLC configuration (no SPECIFICATION or INIT)"))
                continue
            spec = spec_for(cfg, tlas)
            if spec is None:
                skipped.append((repo, cfg, "no module found beside it"))
                continue
            e = dict(repo=repo, cfg=cfg, spec=spec, jar=PROFILE[repo]["jar"], alias="ALIAS" in text.split())
            base = os.path.basename(cfg)[:-4]
            do = PROFILE[repo]["deadlock_off"]
            if repo == "waaagh":
                do = cfg.startswith("models/")
            e["deadlock_off"] = bool(do)
            e["pluscal"] = bool(re.search(r"--(fair )?algorithm", (REPOS / repo / spec).read_text()))
            # Where each repository runs this config, and what it expects.
            if repo == "waaagh" and cfg in wexp:
                x = wexp[cfg]
                e["ci"] = "models.yml " + x["tier"]
                e["expect"] = x["expect"] + (" " + x["invariant"] if x["invariant"] != "-" else "")
            elif repo == "waaagh":
                e["ci"] = "by hand"
            elif repo == "simee":
                e["ci"] = "scripts/check-broker-lease.sh" if os.path.basename(cfg) in sexp else "by hand"
                if os.path.basename(cfg) in sexp:
                    e["expect_rc"] = sexp[os.path.basename(cfg)]["rc"]
            elif repo == "spectra":
                e["ci"] = "tlc.yml"
            else:
                e["ci"] = "PR" if "." not in base else "tla-all (nightly/manual)"
            entries.append(e)
    return entries, skipped


# ---------------------------------------------------------------- running a tool

def tool_cmd(tool, e, spec, cfg, mdir):
    jar = {"tlc": TOOLS / "tlc-1.7.4.jar", "tlc-w1": TOOLS / "tlc-1.7.4.jar",
           "tlc-1.8.0": TOOLS / "tlc-1.8.0.jar"}.get(tool)
    if jar:
        # TLC unpacks its modules into the temporary folder: runs at the same time must not share one.
        cmd = ["java", "-XX:+UseParallelGC", f"-Djava.io.tmpdir={os.path.dirname(mdir)}", "-cp", str(jar), "tlc2.TLC"]
        if e["deadlock_off"]:
            cmd.append("-deadlock")
        if tool == "tlc-1.8.0":
            cmd += ["-noGenerateSpecTE"]
        return cmd + ["-workers", "1" if tool == "tlc-w1" else WORKERS, "-metadir", mdir, "-config", cfg, spec]
    if tool == "tla-mc":
        # tla-mc has no -deadlock flag: the cfg's CHECK_DEADLOCK FALSE says the same (written by prepare()).
        cmd = [str(TOOLS / "bin" / "tla-mc"), "-metadir", mdir, "-config", cfg]
        return cmd + ([] if WORKERS == "auto" else ["-workers", WORKERS]) + [spec]
    if tool == "tlala":
        cmd = [TLALA, "check", spec, "--config", cfg]
        cmd += [] if WORKERS == "auto" else ["--workers", WORKERS]
        return cmd + (["--no-deadlock"] if e["deadlock_off"] else [])
    if tool in ("tlx", "tlx-default"):
        cmd = [str(TOOLS / "bin" / "tlx"), "check", spec, "-config", cfg, "-workers", WORKERS]
        if tool == "tlx":
            cmd.append("-tlc")
        if e["deadlock_off"]:
            cmd.append("-deadlock")
        return cmd
    die(f"unknown tool {tool}")


def prepare(tool, e, variant, mutant=None):
    """A scratch copy of the module's directory, with the config (and the mutant) written into it."""
    src = Path(e["src"]) if e.get("src") else REPOS / e["repo"] / os.path.dirname(e["spec"])
    scratch = WORK / "scratch" / f"{tool}-{abs(hash((e['repo'], e['cfg'], variant, mutant and mutant['id']))) % 10**8}"
    if scratch.exists():
        shutil.rmtree(scratch)
    scratch.mkdir(parents=True)
    for f in src.iterdir():
        if f.suffix in (".tla", ".cfg") and f.is_file():
            shutil.copy(f, scratch / f.name)
    spec = os.path.basename(e["spec"])
    cfgname = os.path.basename(e["cfg"])
    jar = TOOLS / ("tlc-1.8.0.jar" if e["jar"] == "1.8.0" else "tlc-1.7.4.jar")
    if mutant:
        p = scratch / os.path.basename(mutant["spec"])
        text = p.read_text()
        old = mutant["old"].replace("\\n", "\n")
        if text.count(old) != 1:
            die(f"mutant {mutant['id']}: `{old}` occurs {text.count(old)} times in {mutant['spec']}")
        p.write_text(text.replace(old, mutant["new"].replace("\\n", "\n")))
    if e["pluscal"] or any(re.search(r"--(fair )?algorithm", (scratch / f.name).read_text()) for f in scratch.glob("*.tla")):
        # spectra translates its PlusCal before checking; the Rust checkers read the translation.
        for f in sorted(scratch.glob("*.tla")):
            if re.search(r"--(fair )?algorithm", f.read_text()):
                r = subprocess.run(["java", "-cp", str(jar), "pcal.trans", "-nocfg", f.name], cwd=scratch,
                                   capture_output=True, text=True)
                if r.returncode != 0:
                    die(f"pcal.trans failed on {f.name}: {r.stdout[-300:]}")
    cfg = (scratch / cfgname).read_text()
    if variant == "no-alias":
        cfg = re.sub(r"^\s*ALIAS\b.*\n?", "", cfg, flags=re.M)
    if tool == "tla-mc" and e["deadlock_off"] and not re.search(r"^\s*CHECK_DEADLOCK\b", cfg, re.M):
        cfg += "\nCHECK_DEADLOCK FALSE\n"
    (scratch / cfgname).write_text(cfg)
    return scratch, spec, cfgname


def run_once(cmd, cwd, timeout):
    out = Path(cwd) / "out.log"
    t0 = time.monotonic()
    with open(out, "wb") as fh:
        p = subprocess.Popen(cmd, cwd=cwd, stdout=fh, stderr=subprocess.STDOUT, start_new_session=True)
        status = ru = None
        while True:
            pid, status, ru = os.wait4(p.pid, os.WNOHANG)
            if pid:
                break
            if time.monotonic() - t0 > timeout:
                os.killpg(p.pid, 9)
                _, status, ru = os.wait4(p.pid, 0)
                status = "timeout"
                break
            time.sleep(0.02)
    wall = time.monotonic() - t0
    if status == "timeout":
        rc = None
    elif os.WIFEXITED(status):
        rc = os.WEXITSTATUS(status)
    else:
        rc = -os.WTERMSIG(status)
    text = out.read_text(errors="replace")
    return dict(rc=rc, wall=wall, rss_mb=ru.ru_maxrss / (1024 * 1024 if sys.platform == "darwin" else 1024), out=text, timeout=status == "timeout")


NUM = r"([\d,]+)"


def parse(out, rc, timeout=False):
    """The verdict and counts of a TLC-style log (tla-mc and tlx print TLC's lines)."""
    if timeout:
        return dict(verdict="TIMEOUT", trace=0)
    r = {}
    m = list(re.finditer(NUM + r" states generated, " + NUM + r" distinct states found", out))
    if m:
        r["generated"] = int(m[-1].group(1).replace(",", ""))
        r["distinct"] = int(m[-1].group(2).replace(",", ""))
    m = re.search(r"depth of the complete state graph search is (\d+)|[Dd]epth (\d+)\.", out)
    if m:
        r["depth"] = int(m.group(1) or m.group(2))
    states = [int(x) for x in re.findall(r"^State (\d+):", out, re.M)]
    r["trace"] = len(states)
    if "No error has been found" in out:
        r["verdict"] = "pass"
    elif m := re.search(r"Invariant (\S+?) is violated", out):
        r["verdict"] = "invariant " + m.group(1)
    elif m := re.search(r"Action property (\S+?) is violated", out):
        r["verdict"] = "action property " + m.group(1)
    elif re.search(r"Temporal (property|properties)[^\n]*violated", out):
        r["verdict"] = "temporal property"
    elif "Deadlock reached" in out:
        r["verdict"] = "deadlock"
    else:
        err = [ln.strip() for ln in out.splitlines() if re.match(r"\s*(Error|error|FATAL)", ln)
               and "Picked up" not in ln]
        last = [ln.strip() for ln in out.splitlines() if ln.strip() and "Picked up" not in ln]
        r["verdict"] = "error: " + (err[0][:140] if err else (last[-1][:140] if last and rc else f"no verdict, exit {rc}"))
    return r


def measure(tool, e, variant, timeout, mutant=None, repeat=True):
    scratch, spec, cfg = prepare(tool, e, variant, mutant)
    cmd = tool_cmd(tool, e, spec, cfg, str(scratch / "states"))
    runs = [run_once(cmd, scratch, timeout)]
    if repeat and not runs[0]["timeout"] and runs[0]["wall"] < REPEAT_UNDER_SECONDS:
        for _ in range(2):
            shutil.rmtree(scratch / "states", ignore_errors=True)
            runs.append(run_once(cmd, scratch, timeout))
    first = runs[0]
    res = parse(first["out"], first["rc"], first["timeout"])
    res.update(rc=first["rc"], n=len(runs), wall=statistics.median(r["wall"] for r in runs),
               rss_mb=max(r["rss_mb"] for r in runs), cmd=" ".join(os.path.basename(c) if i == 0 else c for i, c in enumerate(cmd)),
               tail="\n".join(first["out"].splitlines()[-6:])[-600:])
    # The repeated runs must give the same answer; say so if not.
    for r in runs[1:]:
        p = parse(r["out"], r["rc"], r["timeout"])
        if (p["verdict"], p.get("distinct")) != (res["verdict"], res.get("distinct")) and not res["verdict"].startswith(("invariant", "temporal", "action")):
            res["unstable"] = f"{p['verdict']} {p.get('distinct')}"
    shutil.rmtree(scratch, ignore_errors=True)
    return res


def measure_with_fallback(tool, e, timeout, mutant=None, repeat=True):
    """Run as the repository writes it; if the tool rejects ALIAS (TLC 1.7.4 does), run again without it."""
    res = measure(tool, e, "as-is", timeout, mutant, repeat)
    if e["alias"] and res["verdict"].startswith("error") and "ALIAS" in (res["verdict"] + res["tail"]):
        first = res["verdict"]
        res = measure(tool, e, "no-alias", timeout, mutant, repeat)
        res["alias_stripped"] = first
    return res


# ---------------------------------------------------------------- the result store

def load(path):
    out = {}
    if Path(path).exists():
        for line in Path(path).read_text().splitlines():
            d = json.loads(line)
            out[d["key"]] = d
    return out


def append(path, d):
    with open(path, "a") as fh:
        fh.write(json.dumps(d) + "\n")


def selected(entries, a):
    out = []
    for e in entries:
        if a.repo and e["repo"] not in a.repo:
            continue
        if a.cfg and a.cfg not in e["cfg"]:
            continue
        out.append(e)
    return out


def each(jobs, work, items):
    """Calls `work` for each item, `jobs` at a time."""
    with ThreadPoolExecutor(jobs) as pool:
        for _ in pool.map(work, items):
            pass


def cmd_run(a):
    entries, _ = collect()
    path = WORK / "baseline.jsonl"
    if a.fresh and path.exists():
        path.unlink()
    done = load(path)
    tools = a.tools.split(",")

    def check(e):
        ref = None
        for tool in tools:
            key = f"{tool}|{e['repo']}|{e['cfg']}"
            if key in done:
                if tool == "tlc":
                    ref = done[key]
                continue
            t = a.timeout
            if tool != "tlc" and ref:
                t = int(min(a.timeout, max(120, 10 * ref["wall"])))
            res = measure_with_fallback(tool, e, t, repeat=a.jobs == 1)
            res.update(key=key, tool=tool, repo=e["repo"], cfg=e["cfg"], when=time.strftime("%Y-%m-%d"))
            append(path, res)
            if tool == "tlc":
                ref = res
            print(f"{key}: {res['verdict']} distinct={res.get('distinct')} trace={res['trace']} "
                  f"rc={res['rc']} {res['wall']:.2f}s {res['rss_mb']:.0f}MB n={res['n']}", flush=True)

    each(a.jobs, check, selected(entries, a))


def cmd_cases(a):
    """The small cases of compare/cases: one construct each, checked by every tool."""
    path = RESULTS / "cases.tsv"
    rows = ["\t".join(["case", "deadlock_flag", "tool", "verdict", "exit", "states", "trace_states"])]
    for cfg in sorted((HERE / "cases").glob("*.cfg")):
        stem = cfg.name[:-4].split(".")[0]
        for off in ([False, True] if stem == "NoDeadlockFlag" else [False]):
            e = dict(repo="cases", cfg=cfg.name, spec=stem + ".tla", src=str(HERE / "cases"), jar="1.7.4",
                     alias=cfg.read_text().find("ALIAS") >= 0, pluscal=False, deadlock_off=off)
            for tool in DEFAULT_TOOLS:
                res = measure_with_fallback(tool, e, 120, repeat=False)
                v = res["verdict"] + (" (ALIAS line removed)" if res.get("alias_stripped") else "")
                if tool == "tla-mc" and off and res["verdict"].startswith("error"):
                    v += "; " + res["tail"].splitlines()[-1][:80]
                rows.append("\t".join(map(str, [cfg.name, "-deadlock" if off else "", tool, v, res["rc"],
                                                 res.get("distinct", ""), res["trace"]])))
                print(rows[-1], flush=True)
    RESULTS.mkdir(exist_ok=True)
    path.write_text("\n".join(rows) + "\n")


def cmd_shortest(a):
    """TLC with one worker, where a Rust checker's counterexample is not the length TLC's several workers found."""
    entries, _ = collect()
    by = {(e["repo"], e["cfg"]): e for e in entries}
    for name, store in (("baseline.jsonl", "tlc|{repo}|{cfg}"), ("mutants.jsonl", None)):
        path = WORK / name
        done = load(path)
        for k, ref in list(done.items()):
            if ref["tool"] != "tlc" or ref["verdict"] == "pass" or ref["verdict"].startswith(("error", "TIMEOUT")) or is_live(ref["verdict"]):
                continue
            ident = k.split("|", 1)[1]
            others = [done.get(f"{t}|{ident}") for t in ("tla-mc", "tlx", "tlala")]
            if not any(o and o["verdict"] == ref["verdict"] and o["trace"] != ref["trace"] for o in others):
                continue
            key = "tlc-w1|" + ident
            if key in done:
                continue
            e = by[(ref["repo"], ref["cfg"])]
            m = None
            if name == "mutants.jsonl":
                row = next(r for r in read_tsv(HERE / "mutants.tsv") if r[0] == ref["id"])
                m = dict(zip(["id", "repo", "spec", "kind", "cfg", "old", "new", "note"], row))
            res = measure_with_fallback("tlc-w1", e, a.timeout, mutant=m, repeat=False)
            res.update(key=key, tool="tlc-w1", repo=ref["repo"], cfg=ref["cfg"], when=time.strftime("%Y-%m-%d"))
            if m:
                res.update(id=ref["id"], kind=ref["kind"])
            append(path, res)
            print(f"{key}: {res['verdict']} trace={res['trace']} (several workers: {ref['trace']})", flush=True)


def cmd_mutants(a):
    entries, _ = collect()
    by = {(e["repo"], e["cfg"]): e for e in entries}
    path = WORK / "mutants.jsonl"
    if a.fresh and path.exists():
        path.unlink()
    done = load(path)
    chosen = []
    for row in read_tsv(HERE / "mutants.tsv"):
        m = dict(zip(["id", "repo", "spec", "kind", "cfg", "old", "new", "note"], row))
        if (a.repo and m["repo"] not in a.repo) or (a.cfg and a.cfg not in m["id"]):
            continue
        if (m["repo"], m["cfg"]) not in by:
            die(f"mutant {m['id']}: no such config {m['repo']}:{m['cfg']}")
        chosen.append(m)

    def check(m):
        for tool in a.tools.split(","):
            key = f"{tool}|{m['id']}"
            if key in done:
                continue
            res = measure_with_fallback(tool, by[(m["repo"], m["cfg"])], a.timeout, mutant=m, repeat=False)
            res.update(key=key, tool=tool, id=m["id"], repo=m["repo"], cfg=m["cfg"], kind=m["kind"],
                       when=time.strftime("%Y-%m-%d"))
            append(path, res)
            print(f"{key}: {res['verdict']} distinct={res.get('distinct')} trace={res['trace']} rc={res['rc']} "
                  f"{res['wall']:.1f}s", flush=True)

    each(a.jobs, check, chosen)


def cmd_parse(a):
    """`tlala parse` on every module of every repository, into results/parse.tsv: file, exit code, and what it
    said if that isn't 0. Fails on a syntax error (1) or a file that can't be read (3): TLC reads every one of
    these modules. Exit 4 names TLA+ that tlala doesn't read yet."""
    if not os.access(TLALA, os.X_OK):
        die(f"no tlala at {TLALA}: cargo build --release, or set TLALA")
    rows, codes = [], {}
    for repo in PROFILE:
        if a.repo and repo not in a.repo:
            continue
        if not (REPOS / repo / ".git").exists():
            die(f"{repo} is not fetched: run compare/run.sh setup")
        for f in [f for f in git_files(repo) if f.endswith(".tla")]:
            r = subprocess.run([TLALA, "parse", f], cwd=REPOS / repo, capture_output=True, text=True)
            codes[r.returncode] = codes.get(r.returncode, 0) + 1
            said = " ".join(r.stderr.split()).removeprefix(f + ":") if r.returncode else ""
            rows.append((repo, f, str(r.returncode), said))
    if not rows:
        die("no module to parse")
    if not a.repo:
        lines = [("repo", "module", "exit", "said"), *rows]
        (RESULTS / "parse.tsv").write_text("".join("\t".join(r) + "\n" for r in lines))
    for r in rows:
        if r[2] != "0":
            print("\t".join(r))
    print(f"{len(rows)} modules: " + ", ".join(f"{n} exit {c}" for c, n in sorted(codes.items())))
    if set(codes) - {0, 4}:
        sys.exit(1)


# ---------------------------------------------------------------- the report

def is_live(v):
    return v.startswith("temporal")


def same(ref, r, short=None, rc=True):
    """Whether r gives the answer ref gives: verdict, the count of distinct states on a pass, the
    length of the counterexample on a violation, and the exit code. `short`, TLC with one worker,
    stands in for ref's counterexample length when it has one: TLC with several workers does not
    always find a shortest one. A liveness counterexample (a lasso) has no canonical length, so only its
    existence is compared."""
    if ref["verdict"] != r["verdict"]:
        return False
    if ref["verdict"] == "pass" and ref.get("distinct") != r.get("distinct"):
        return False
    want = short["trace"] if short else ref["trace"]
    if ref["verdict"] != "pass" and not is_live(ref["verdict"]) and want != r["trace"]:
        return False
    return not rc or ref["rc"] == r["rc"]


def why(ref, r, short=None):
    bits = []
    want = short["trace"] if short else ref["trace"]
    if ref["verdict"] != r["verdict"]:
        bits.append(f"verdict {r['verdict']}")
    elif ref["verdict"] == "pass" and ref.get("distinct") != r.get("distinct"):
        bits.append(f"{r.get('distinct')} states")
    elif ref["verdict"] != "pass" and not is_live(ref["verdict"]) and want != r["trace"]:
        bits.append(f"trace {r['trace']}")
    if ref["rc"] != r["rc"]:
        bits.append(f"exit {r['rc']}")
    return ", ".join(bits)


def short(v):
    return {"pass": "pass"}.get(v, v)


def cmd_report(a):
    entries, skipped = collect()
    base = load(WORK / "baseline.jsonl")
    mut = load(WORK / "mutants.jsonl")
    RESULTS.mkdir(exist_ok=True)
    tools = ["tlc", "tlc-w1", "tla-mc", "tlx", "tlx-default", "tlala"]
    # results/baseline.tsv: one row per config and tool.
    rows = ["\t".join(["repo", "config", "tool", "verdict", "distinct_states", "trace_states", "exit", "wall_s_median",
                       "runs", "peak_rss_mb", "agrees_with_tlc", "note"])]
    for e in entries:
        ref = base.get(f"tlc|{e['repo']}|{e['cfg']}")
        for t in tools:
            r = base.get(f"{t}|{e['repo']}|{e['cfg']}")
            if not r:
                continue
            sh = base.get(f"tlc-w1|{e['repo']}|{e['cfg']}")
            ok = "" if t == "tlc" or not ref else ("yes" if same(ref, r, sh) else "no: " + why(ref, r, sh))
            note = []
            if r.get("alias_stripped"):
                note.append("ALIAS line removed after: " + r["alias_stripped"][:80])
            if r.get("unstable"):
                note.append("repeat runs differed: " + r["unstable"])
            rows.append("\t".join(map(str, [e["repo"], e["cfg"], t, r["verdict"], r.get("distinct", ""), r["trace"], r["rc"],
                                            f"{r['wall']:.2f}", r["n"], f"{r['rss_mb']:.0f}", ok, "; ".join(note)])))
    (RESULTS / "baseline.tsv").write_text("\n".join(rows) + "\n")
    rows = ["\t".join(["mutant", "repo", "kind", "tool", "verdict", "distinct_states", "trace_states", "exit",
                       "wall_s", "agrees_with_tlc"])]
    for k, r in mut.items():
        ref = mut.get(f"tlc|{r['id']}")
        sh = mut.get(f"tlc-w1|{r['id']}")
        ok = "" if r["tool"] == "tlc" or not ref else ("yes" if same(ref, r, sh) else "no: " + why(ref, r, sh))
        rows.append("\t".join(map(str, [r["id"], r["repo"], r["kind"], r["tool"], r["verdict"], r.get("distinct", ""),
                                        r["trace"], r["rc"], f"{r['wall']:.1f}", ok])))
    (RESULTS / "mutants.tsv").write_text("\n".join(rows) + "\n")
    print(f"wrote {RESULTS}/baseline.tsv and mutants.tsv; the tables in RESULTS.md come from "
          f"compare/tables.py (run it next)")


def guard_candidates(text):
    """Single-line guards of actions: `/\\ expr` lines, in a definition that primes a variable, with no
    prime of their own. Each is returned as (old, new): the line after the one before it, with the
    guard turned into `/\\ TRUE`; only those that occur once in the module."""
    lines = text.split("\n")
    out = []
    defs = [i for i, ln in enumerate(lines) if re.match(r"[A-Za-z_]\w*(\([^)]*\))?\s*==", ln)] + [len(lines)]
    for a, b in zip(defs, defs[1:]):
        if not any("'" in ln for ln in lines[a:b]):
            continue
        for k in range(a + 1, b):
            ln = lines[k]
            m = re.match(r"^(\s*)/\\ ([^'\\]+)$", ln)
            if not m or "UNCHANGED" in ln or ln.count("(") != ln.count(")") or ln.count("[") != ln.count("]"):
                continue
            nxt = lines[k + 1] if k + 1 < b else ""
            if nxt.strip() and not nxt.lstrip().startswith("/\\"):
                continue  # a guard that continues on the next line
            if m.group(2).strip() in ("TRUE", "FALSE"):
                continue
            old = lines[k - 1] + "\n" + ln
            new = lines[k - 1] + "\n" + m.group(1) + "/\\ TRUE"
            if text.count(old) == 1:
                out.append((old, new))
    return out


def cmd_candidates(a):
    """For one config: turn each guard of the spec into TRUE and see what TLC says (rows for mutants.tsv)."""
    entries, _ = collect()
    for e in selected(entries, a):
        text = (REPOS / e["repo"] / e["spec"]).read_text()
        for n, (old, new) in enumerate(guard_candidates(text), 1):
            m = dict(id=f"cand{n}", spec=e["spec"], old=old, new=new)
            res = measure_with_fallback("tlc", e, a.timeout, mutant=m, repeat=False)
            line = old.split("\n")[-1].strip()
            print(f"{n:3} {res['verdict'][:36]:36} states={res.get('distinct')} {res['wall']:.1f}s trace={res['trace']} | "
                  f"{line[:90]}", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["collect", "run", "mutants", "report", "candidates", "cases", "shortest", "parse"])
    ap.add_argument("--repo", action="append")
    ap.add_argument("--cfg")
    ap.add_argument("--tools", default=",".join(DEFAULT_TOOLS))
    ap.add_argument("--timeout", type=int, default=900)
    ap.add_argument("--fresh", action="store_true")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--workers", default="auto")
    a = ap.parse_args()
    global WORKERS
    WORKERS = a.workers
    WORK.mkdir(parents=True, exist_ok=True)
    if a.cmd == "collect":
        entries, skipped = collect()
        for e in entries:
            print(f"{e['repo']:11} {e['cfg']:70} {e['spec']}")
        for s in skipped:
            print("skipped:", *s)
        print(len(entries), "configs,", len({(e['repo'], e['spec']) for e in entries}), "specs")
    else:
        {"run": cmd_run, "mutants": cmd_mutants, "report": cmd_report, "candidates": cmd_candidates, "cases": cmd_cases, "shortest": cmd_shortest,
         "parse": cmd_parse}[a.cmd](a)


if __name__ == "__main__":
    main()
