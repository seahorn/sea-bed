#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-bed Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Conformance of generated shallow programs with sea-run.

For each program of a benchmark family (default: the vcc family of
sea-mlir-bench, `<family-dir>/*.mlir` with `manifest.yaml`):

  1. sea-opt --sea-apply-tracking --mlir-print-op-generic: the generic form,
     with tracking markers turned into `tracked` updates (sea-run stops on
     a marker); both sides below read this one file;
  2. sea-run --missing=zero on it: the reference `status:`, and its
     warnings;
  3. sea-bed-gen: the shallow Lean program, or the list of unsupported ops;
  4. lake env lean on the generated file: its `#eval` prints the outcome on
     the all-zero oracle as `status: <word>`;
  5. compare the two statuses.

With --fuzz N, also: sea-run --fuzz=N writes a corpus of inputs that reach
new blocks; each input is run by sea-run (--input-file, --missing=zero)
and, in the same elaboration as step 4, by the Lean program
(SEA_BED_INPUTS), and the statuses are compared per input. This reaches
far more of a program than the all-zero oracle, which most vcc programs
leave at their first assume.

A run where sea-run warns interp.load-earlier-version,
interp.memmove-earlier-version or interp.is-modified-earlier-version is
flagged: sea-run reads the current contents of a memory chain there, the
Lean semantics reads the version it is given, and the two may differ by
design. A flagged run is counted apart, whether or not it matches. So is
a run that sea-run stops with interp.loop-input-version (a memory input
of a sea.loop that is not the current version of its chain: sea-run
executes memory in place and refuses it, the Lean semantics reads the
version it is given).

Of sea-run's output the comparison reads the `status:`, `message:`,
`at:` and `value:` lines and the reach lines; other lines, such as the
`assert-ctx:` line of an assert-failed run in a loop (sea-mlir fa8f224),
are not compared. The `print:`, `print.object:` and `print.note:` lines
of sea-mlir's print ops (sea.print*, which sea-bed accepts as no-ops)
are not compared: none of the readers matches them, and `--print=off`
is not passed, since it changes nothing else in the output (a known
gap: print output is not checked). A loop's summary regions (`inv`,
`post j`, fa8f224) are checked by sea-bed and ignored by both runs, as
sea-run ignores them.

A program with sea.loop or sea.box.all runs in Lean with every loop (box) cut after a loop
fuel of iterations per entry (sea-bed-gen and sea-bed-run --loop-fuel),
where running out of fuel is `assume-blocked`; sea-run stops a run after
--max-steps steps with `status: step-limit`, a cut-off, not a verdict.
--max-steps N passes N to both (sea-run --max-steps, Lean --loop-fuel;
default: neither is passed, and both defaults are 1000000). Each
iteration takes sea-run at least one step, so a run that sea-run
completes is not cut in Lean. A run that sea-run cuts is `cut` when
Lean's run ends by its loop fuel (`assume-blocked`), or, with --values,
when Lean's trace is longer than sea-run's; with --values sea-run's
trace must be a prefix of Lean's (a value divergence or a shorter Lean
trace is a mismatch). A cut run that Lean ends otherwise (assert-failed,
an error, stuck) with no more values than sea-run's is `unknown`: sea-run
might or might not end so after more steps. Cut and unknown runs are
counted apart, unknown ones are listed, and neither fails the exit code.

A run that sea-run stops at an op it does not execute is `cut` too. sea-run
executes memory in place only, while a memory update means a new memory
from the old (`inplace` only licenses reusing the storage), so sea-run
stops at an update without `inplace` and at a second update of one
version. Such a run is cut: with --values when sea-run's trace is a
prefix of Lean's (else a length mismatch), without --values by sea-run's
status alone.

With --values, the comparison is by values, not only by end status: the
program is generated with `sea-bed-gen --trace`, so that its runs print
every value they compute (SeaBed/Deep/Trace.lean), and sea-run runs with
--trace. Each run (the zero oracle, and each fuzz input) is compared as
the sequence of (location, value) pairs up to the end of the shorter, then
by trace length, end location (sea-run's `at:`) and status. A mismatch
reports the first divergence: the location, sea-run's value and Lean's.
The locations are those of the generic file both sides read: line and
column of the op's name, or of a block argument's `%`.

With --engine deep, steps 3 and 4 are replaced by one call of the
compiled evaluator `sea-bed-run` (SeaBedRun.lean), after the fuzz runs:
it parses and checks the generic form, and runs the program's denotation
(SeaBed/Deep/Denote.lean) on the same oracles, printing what the
generated file prints. Nothing is generated or elaborated, and the
words follow: the stages are `check` (a program outside the slice is
`unsupported` there), `checked` and `ran`; the verdicts `run-timeout`
and `run-error` replace `elab-timeout` and `elab-error`; the `elab_s`
column of results.tsv and the time column hold the evaluator's run time
(its parse and check included), printed as `run seconds`; the `split`
column is `-`, since nothing is split. An unsupported program is still
fuzzed by sea-run first, which only costs time.
The default engine, `gen`, is the generated shallow program.

With --engine passive, sea-bed-run runs with --passive: it also builds
the program's passive form (SeaBed/Deep/Passive.lean) and runs it on the
same oracles. The statuses compared with sea-run are the passive form's,
and every run where the passive form and the evaluator (`Prog.run`) end
differently is a `passive-mismatch`: the program is `mismatch`, the
mismatch is listed, and the exit code is 1, flagged or not (the two are
Lean definitions of the same run, so no flag excuses a difference).
results.tsv gets the column passive (`<runs>/<mismatches>`). The words
are those of --engine deep. --values is not supported with it.

Every sea-run run of the comparison also reports which checks (sea.assume,
sea.assert) it reaches (--reach-targets); the summary counts the checks
reached by some compared run. The programs of the benchmark families end
in `assert(false); halt` behind an assume of the negated property, so no
run of them halts and only a counterexample reaches the assert: a run that
reaches the last assume has computed the whole program.

With --reach, the inputs are chosen to reach those checks
(bench/conform/reach.py). The fuzzing run also gets --keep-going (it
fuzzes past the first failure) and writes, for each check it reaches, the
input of the first trial that reached it. For each check that no input
other than the zero oracle reaches yet, and for each assert that no input
fails, sea-vc --lower --reach=checks --reach-failures finds a model. Its
input, written for the lowered program, is translated to the program's
sites and objects and kept if sea-run confirms that it reaches the check.
The --out directory must not contain spaces (sea-vc's witness paths are
read up to the first space).
DIR/reach.tsv lists the checks the fuzzer missed with the solver's
answer: reachable (`input` when a translated input reaches it),
unreachable, unknown, or missing (the lowering removed the check).
Duplicate inputs (the same assignments) are compared once.

Environment:
  SEA_BIN       directory with sea-opt, sea-run and sea-vc (required)
  SEA_BED_GEN   the generator (default: .lake/build/bin/sea-bed-gen; build
                it with `lake build sea-bed-gen`)
  SEA_BED_RUN   the evaluator of --engine deep (default:
                .lake/build/bin/sea-bed-run; `lake build sea-bed-run`)
  LAKE          lake (default: `lake` on PATH)
  LEAN_NUM_THREADS  passed to Lean (default here: 1 per job)

Usage: bench/conform/run.py <family-dir> [--out DIR] [--jobs 4] [--fuzz N]
                            [--values] [--tier smoke,quick] [--only a,b]
                            [--max-steps N]
                            [--timeout 2400] [--split 250] [--no-tail-closure]
                            [--engine gen|deep|passive]
                            [--reach] [--reach-rlimit N] [--reach-timeout 300]
--timeout is the elaboration limit per program in seconds; the largest
programs need about 25 minutes and about 30 GB each, so run them with
--jobs 1.
--split N is passed to sea-bed-gen: a block of more than N statements is
generated as a chain of defs of at most N statements each, which keeps
the elaboration time of very long blocks (thousands of ops) in check; it
does not change what the program computes. --split 0 splits nothing.
sea-bed-gen also gets --tail-closure, unless --no-tail-closure is given:
each def that ends in a call builds the call first, which keeps the
compile time of blocks that pass many values on in check; it does not
change what the program computes either.
Writes DIR/results.tsv (one row per program, with its checks and those
reached), DIR/fuzz.tsv (one row per input, with its source: corpus,
fuzz-reach or solver), with --values DIR/values.tsv (one row per run),
with --reach DIR/reach.tsv, and prints the summary.
A program with a value mismatch on the zero oracle or on any unflagged
fuzz input is `mismatch` in results.tsv and in the per-program table, not
`match`. The exit code is 1 when any unflagged program or run mismatches,
in either mode; else 3 when a program fails to parse or elaborate, or a
tool errors (a broken pipeline, not a semantic disagreement); else 0.
Unsupported programs and elaboration timeouts are reported but do not
fail the exit code: they are coverage gaps. Flagged runs that mismatch are counted as flagged
mismatches and do not fail the exit code, since version-indexed memory may
differ from sea-run by design.
Without --values the comparison is by end status only. That is not
evidence that computed values agree: most fuzz runs end assume-blocked.
DIR (default: .lake/conform/<family>) holds the generic forms and the
generated Lean files; it is outside the sources.
"""

import argparse
import concurrent.futures as cf
import os
import re
import shutil
import statistics
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import reach  # noqa: E402
ROOT = HERE.parent.parent
FLAG_WARNINGS = [
    "interp.load-earlier-version",
    "interp.memmove-earlier-version",
    "interp.is-modified-earlier-version",
    "interp.loop-input-version",
]


# the messages of sea-run's Limit errors (the interpreter stops on a case
# the semantics leaves open). sea-run 067e18ac sets the kind Limit
# explicitly at: the cell limits of memset, memmove, memhavoc, mem.fill and
# box.set ("exceeds the interpreter limit"), box.set's offsets beyond
# 2^63, sea.shadow.key's refusals (a base that is not an object start, an
# object with no key, a key or pointer step that carries out of its
# offset bits) and --max-poison-sets; its other errors that are not memory
# safety or layout get the kind Limit by default, of which the rest of the
# list are those sea-bed meets.
LIMIT_MESSAGES = [
    "exceeds the interpreter limit",
    "pointer cell as an integer",
    "one whole pointer",
    "ptr.to_int",
    "ptr.from_int",
    "ordered ptr.cmp",
    "offsets beyond 2^63",
    "sea.shadow.key: the base is not the start of an object",
    "has no key in",
    "shadow key step: offset",
    "distinct sets of broken ptr.index promises",
]


# the messages of sea-run's refusals of ops it does not execute (the op has
# a meaning, the interpreter does not run it); such a run is `cut`
UNSUPPORTED_MESSAGES = [
    "memory update without inplace",
    "memory version consumed twice",
]


# the words of each engine: the stage where a program is found unsupported,
# the stage after it, the stage after the run, the verdicts of a run that
# times out or fails, and the name of the time column in the summary
WORDS = {
    "gen": {"check": "generate", "checked": "generated", "ran": "elaborated",
            "timeout": "elab-timeout", "error": "elab-error",
            "seconds": "elaboration seconds"},
    "deep": {"check": "check", "checked": "checked", "ran": "ran",
             "timeout": "run-timeout", "error": "run-error", "seconds": "run seconds"},
}
WORDS["passive"] = WORDS["deep"]


def die(msg):
    print(f"run.py: {msg}", file=sys.stderr)
    sys.exit(2)


def run(cmd, timeout, env=None, cwd=None):
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout,
                           env=env, cwd=cwd)
        return p.returncode, p.stdout, p.stderr, time.monotonic() - t0
    except subprocess.TimeoutExpired:
        return None, "", "timeout", time.monotonic() - t0


def status_of(text):
    """sea-run's status; an `error` is refined by its kind, read from the
    message (the text output does not print the kind): error:null,
    error:oob, error:free, error:limit for the known limit messages, and
    error:other for any other stop; `unsupported` for an op sea-run does
    not execute (UNSUPPORTED_MESSAGES)."""
    m = re.search(r"^status: (\S+)", text, re.M)
    if not m:
        return None
    st = m.group(1)
    if st == "error":
        msg = re.search(r"^message: (.*)$", text, re.M)
        msg = msg.group(1) if msg else ""
        if "through the null pointer" in msg:
            return "error:null"
        if "out of bounds" in msg:
            return "error:oob"
        if ("after it was freed" in msg or "double free of" in msg
                or "free of a pointer that is not the start" in msg):
            return "error:free"
        if any(k in msg for k in LIMIT_MESSAGES):
            return "error:limit"
        if any(k in msg for k in UNSUPPORTED_MESSAGES):
            return "unsupported"
        return "error:other"
    return st


def lean_status(word, detail):
    """The Lean outcome in the words of `status_of`."""
    if word != "error":
        return word
    if "MemErrorKind.null" in detail:
        return "error:null"
    if "MemErrorKind.oob" in detail:
        return "error:oob"
    return "error:limit" if "Outcome.limit" in detail else "error:?"


SEA_VALUE = re.compile(r'^value: (\S+) loc\((.*?)\) : (.*?) = (.*)$')
SEA_LOC = re.compile(r'^"[^"]*":(\d+):(\d+)$')


def sea_loc(text):
    """`L:C` of a sea-run location `"<file>":L:C`; any other location form
    is kept whole, so that it never matches a Lean location by accident."""
    m = SEA_LOC.match(text)
    return f"{m.group(1)}:{m.group(2)}" if m else f"?{text}"


def sea_trace(text):
    """The (location, value) pairs of a `sea-run --trace` output, and its
    end location."""
    vals = []
    for line in text.splitlines():
        m = SEA_VALUE.match(line)
        if m:
            vals.append((sea_loc(m.group(2)), m.group(4)))
    m = re.search(r"^at: loc\((.*)\)$", text, re.M)
    return vals, (sea_loc(m.group(1)) if m else "")


def lean_traces(text):
    """The runs printed by a generated trace file (`Sea.reportTraces`):
    run key (`zero` or the input path) -> (pairs, status word, detail,
    end location)."""
    runs = {}
    cur = None
    for line in text.splitlines():
        if line.startswith("trace: "):
            cur = {"vals": [], "status": None, "detail": "", "at": ""}
            runs[line[len("trace: "):]] = cur
        elif cur is None:
            continue
        elif line.startswith("value: "):
            loc, _, val = line[len("value: "):].partition(" = ")
            cur["vals"].append((loc, val))
        elif line.startswith("status: "):
            m = re.match(r"^status: (\S+)(?: \((.*)\))?$", line)
            cur["status"], cur["detail"] = m.group(1), m.group(2) or ""
        elif line.startswith("at: "):
            cur["at"] = line[len("at: "):]
    return runs


def step_verdict(sea_st, lean_st):
    """The verdict of a run by its end statuses: `match` or `mismatch`;
    a run that sea-run cuts at --max-steps is `cut` when Lean's ends by
    its loop fuel (`assume-blocked`), else `unknown` (sea-run might have
    ended so after more steps, or not); a run that sea-run stops at an op
    it does not execute (`unsupported`) is `cut`."""
    if sea_st == "unsupported":
        return "cut"
    if sea_st == "step-limit":
        return "cut" if lean_st == "assume-blocked" else "unknown"
    return "match" if sea_st == lean_st else "mismatch"


def compare_values(sea_vals, sea_at, sea_st, lean):
    """Compare one run. Returns (verdict, kind, where, sea-run side,
    Lean side, compared): kind is the first divergence: `value` (a pair
    differs), `length`, `at` or `status`; compared is the number of pairs
    compared (the index of the divergence, else the shorter length)."""
    lv = lean["vals"]
    for i, (a, b) in enumerate(zip(sea_vals, lv)):
        if a != b:
            return ("mismatch", "value", f"#{i}",
                    f"{a[0]} = {a[1]}", f"{b[0]} = {b[1]}", i)
    n = min(len(sea_vals), len(lv))
    lst = lean_status(lean["status"], lean["detail"])
    if sea_st == "unsupported":
        # sea-run stops at an op it does not execute: its trace must be a
        # prefix of Lean's, which goes on past the op
        if len(lv) < len(sea_vals):
            i = n
            return ("mismatch", "length", f"#{i}", f"{sea_vals[i][0]} = {sea_vals[i][1]}",
                    "(end)", n)
        return ("cut", "", "", "", "", n)
    if sea_st == "step-limit":
        # sea-run's run is cut: its trace must be a prefix of Lean's
        if len(lv) < len(sea_vals):
            i = n
            return ("mismatch", "length", f"#{i}", f"{sea_vals[i][0]} = {sea_vals[i][1]}",
                    "(end)", n)
        if len(lv) > len(sea_vals) or lst == "assume-blocked":
            return ("cut", "", "", "", "", n)
        # the same trace, and Lean ends otherwise than by its fuel cut:
        # sea-run may or may not have ended so after more steps
        return ("unknown", "step-limit", "end", f"step-limit at {sea_at}",
                f"{lst} at {lean['at']}", n)
    if sea_st != lst:
        return ("mismatch", "status", f"#{min(len(sea_vals), len(lv))}",
                f"{sea_st} at {sea_at}", f"{lst} at {lean['at']}", n)
    if sea_at != lean["at"]:
        return ("mismatch", "at", "end", sea_at, lean["at"], n)
    if len(sea_vals) != len(lv):
        i = n
        nxt = lambda xs: f"{xs[i][0]} = {xs[i][1]}" if i < len(xs) else "(end)"
        return ("mismatch", "length", f"#{i}", nxt(sea_vals), nxt(lv), n)
    return ("match", "", "", "", "", n)


def manifest_jobs(family_dir):
    path = family_dir / "manifest.yaml"
    if not path.exists():
        return {}
    import yaml
    with open(path) as f:
        return (yaml.safe_load(f) or {}).get("jobs", {}) or {}


def one(name, src, cfg):
    out = cfg["out"]
    row = {"name": name, "stage": "", "sea_run": "", "lean": "", "verdict": "",
           "flags": "", "elab_s": "", "detail": "", "fuzz": [], "values": [],
           "checks": "", "reached": "", "unreached": "", "reach": [], "reach_error": "",
           "passive": "", "passive_mismatch": []}
    values = cfg["values"]
    trace = ["--trace"] if values else []
    generic = out / f"{name}.mlir"
    rc, so, se, _ = run([cfg["sea_opt"], "--sea-apply-tracking", "--mlir-print-op-generic",
                         str(src), "-o", str(generic)], 120)
    if rc != 0:
        row.update(stage="sea-opt", verdict="error", detail=se.strip().splitlines()[-1:])
        return row
    steps = cfg["sea_steps"]
    rc, so, se, _ = run([cfg["sea_run"], "--missing=zero", "--reach-targets"] + trace + steps
                        + [str(generic)], 300)
    row["sea_run"] = status_of(so) or f"rc={rc}"
    checks = reach.targets_of(so)  # the program's checks (sea-run --reach-targets)
    hit = reach.reached(so)  # the checks the compared runs reach
    sea_runs = {"zero": (sea_trace(so), row["sea_run"])}
    row["flags"] = ",".join(w for w in FLAG_WARNINGS if w in so + se)
    lean_file = out / f"{name}.lean"
    if values:
        lean_file = out / f"{name}.trace.lean"
    deep = cfg["engine"] in ("deep", "passive")
    passive = ["--passive"] if cfg["engine"] == "passive" else []
    words = WORDS[cfg["engine"]]

    def front_end(rc, so, se):
        """Classify the exit of sea-bed-gen, or of sea-bed-run before it
        runs: True when the program goes on."""
        first = so.strip().splitlines()[0] if so.strip() else se.strip()
        if rc == 1:
            row.update(stage="parse", verdict="parse-error", detail=first)
            return False
        if rc == 2 or (not deep and rc != 0):
            row.update(stage=words["check"], verdict="unsupported",
                       detail="; ".join(l.strip() for l in so.strip().splitlines()[1:]))
            return False
        return True

    if not deep:
        rc, so, se, _ = run([cfg["gen"]] + trace + cfg["lean_fuel"]
                            + ["--split", str(cfg["split"])]
                            + (["--tail-closure"] if cfg["tail_closure"] else [])
                            + [str(generic), str(lean_file), name], 120)
        if not front_end(rc, so, se):
            return row
        row["stage"] = words["checked"]
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "1")
    fuzz = {}  # input path -> (sea-run status, flags)
    inputs = []  # (input path, source): corpus, fuzz-reach, solver
    if cfg["fuzz"]:
        fdir = out / f"{name}.fuzz"
        shutil.rmtree(fdir, ignore_errors=True)
        fdir.mkdir()
        rdir = out / f"{name}.reach-fuzz"
        shutil.rmtree(rdir, ignore_errors=True)
        extra = (reach.fuzz_args(rdir) + ["--keep-going"]) if cfg["reach"] else []
        rc, so, se, _ = run([cfg["sea_run"], f"--fuzz={cfg['fuzz']}", f"--fuzz-out={fdir}",
                             "--seed=1"] + extra + steps + [str(generic)], 600)
        inputs = [(f, "corpus") for f in sorted(fdir.glob("*.txt"))]
        if cfg["reach"]:
            inputs += [(f, "fuzz-reach") for f in sorted(rdir.glob("*.txt"))]
    if cfg["reach"]:
        known = set()  # not the zero oracle's checks: its all-zero values are a degenerate run
        for f, _ in inputs:
            rc, so, se, _ = run([cfg["sea_run"], "--missing=zero", f"--input-file={f}",
                                 "--reach-targets"] + steps + [str(generic)], 300)
            known |= reach.reached(so)
        paths, row["reach"], err = reach.solver_inputs(cfg, name, generic, out, known, checks)
        if err:
            row["reach_error"] = err
        inputs += [(f, "solver") for f in paths]
    seen = set()
    for f, source in inputs:
        body = tuple(l for l in f.read_text().splitlines() if l.strip() and not l.startswith("#"))
        if body in seen:
            continue  # the same input as an earlier file
        seen.add(body)
        rc, so, se, _ = run([cfg["sea_run"], "--missing=zero", f"--input-file={f}",
                             "--reach-targets"] + trace + steps + [str(generic)], 300)
        fuzz[str(f)] = (status_of(so) or f"rc={rc}",
                        ",".join(w for w in FLAG_WARNINGS if w in so + se), source)
        sea_runs[str(f)] = (sea_trace(so), fuzz[str(f)][0])
        hit |= reach.reached(so)
    row["checks"], row["reached"] = len(checks), len(hit & set(checks))
    row["unreached"] = ",".join(sorted(set(checks) - hit))
    if fuzz:
        env["SEA_BED_INPUTS"] = "\n".join(fuzz)
    if deep:
        # one call: parse, check and run (exit 1: parse error, 2: unsupported)
        rc, so, se, dt = run([cfg["run"]] + trace + passive + cfg["lean_fuel"] + [str(generic)],
                             cfg["timeout"],
                             env=env)
        if rc is not None and not front_end(rc, so, se):
            return row
        row["stage"] = words["checked"]
    else:
        rc, so, se, dt = run([cfg["lake"], "env", "lean", str(lean_file)], cfg["timeout"],
                             env=env, cwd=ROOT)
    row["elab_s"] = f"{dt:.2f}"
    m = re.search(r"^status: (\S+)", so, re.M)  # the Lean word, not refined
    st = m.group(1) if m else None
    if rc is None:
        row.update(verdict=words["timeout"])
        return row
    if rc != 0 or st is None:
        err = next((l for l in (so + se).splitlines() if "error" in l), (so + se).strip()[:200])
        row.update(verdict=words["error"], detail=err)
        return row
    row["stage"] = words["ran"]
    if passive:
        row["passive_mismatch"] = re.findall(r"^passive-mismatch (.*)$", so, re.M)
        m = re.search(r"^passive: runs (\d+) mismatches (\d+)$", so, re.M)
        row["passive"] = f"{m.group(1)}/{m.group(2)}" if m else "missing"
        if not m:
            row["passive_mismatch"].append("no passive summary line")
    if values:
        runs = lean_traces(so)
        for key, ((sv, sat), sst) in sea_runs.items():
            flags = row["flags"] if key == "zero" else fuzz[key][1]
            source = "zero" if key == "zero" else fuzz[key][2]
            lean = runs.get(key)
            if lean is None or lean["status"] is None:
                res = ("mismatch", "missing", "", "", "", 0)
            else:
                res = compare_values(sv, sat, sst, lean)
            row["values"].append({
                "name": name, "run": "zero" if key == "zero" else Path(key).name,
                "source": source,
                "verdict": res[0], "kind": res[1], "where": res[2], "sea_run": res[3],
                "lean": res[4], "flags": flags, "sea_n": len(sv),
                "lean_n": len(lean["vals"]) if lean else 0,
                "compared": res[5]})
        z = runs.get("zero") or {"status": "missing", "detail": ""}
        row["detail"] = z["detail"]
        row["lean"] = lean_status(z["status"], z["detail"])
        lean_in = {k: (r["status"] or "missing", r["detail"]) for k, r in runs.items()}
    else:
        m = re.search(r"^status: \S+ \((.*)\)$", so, re.M)
        row["detail"] = m.group(1) if m else ""
        row["lean"] = lean_status(st, row["detail"])
        lean_in = {m.group(1): (m.group(2), m.group(3) or "")
                   for m in re.finditer(r"^input (\S+) status: (\S+)(?: \((.*)\))?$", so, re.M)}
    row["verdict"] = step_verdict(row["sea_run"], row["lean"])
    if values:
        z = next((v for v in row["values"] if v["run"] == "zero"), None)
        if z is not None and z["verdict"] in ("cut", "unknown"):
            row["verdict"] = z["verdict"]  # by the trace, not only the statuses
    if values and any(v["verdict"] == "mismatch" and not v["flags"] for v in row["values"]):
        row["verdict"] = "mismatch"  # a value mismatch on the zero oracle or a fuzz input
    if row["passive_mismatch"]:
        row["verdict"] = "mismatch"  # the passive form and the evaluator disagree
    for path, (sr, flags, source) in fuzz.items():
        ls, detail = lean_in.get(path, ("missing", ""))
        ls = lean_status(ls, detail)
        verdict = step_verdict(sr, ls)
        if values:
            fv = next((v for v in row["values"] if v["run"] == Path(path).name), None)
            if fv is not None and fv["verdict"] in ("cut", "unknown"):
                verdict = fv["verdict"]  # by the trace, as for the zero run
        row["fuzz"].append({"name": name, "input": Path(path).name, "sea_run": sr, "lean": ls,
                            "flags": flags, "detail": detail, "source": source,
                            "verdict": verdict})
    return row


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("family_dir", type=Path)
    ap.add_argument("--out", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--tier", default="")
    ap.add_argument("--only", default="")
    ap.add_argument("--timeout", type=int, default=2400)
    ap.add_argument("--fuzz", type=int, default=0)
    ap.add_argument("--values", action="store_true",
                    help="compare value traces (sea-bed-gen --trace, sea-run --trace)")
    ap.add_argument("--split", type=int, default=250,
                    help="split blocks longer than N statements (sea-bed-gen --split; 0: never)")
    ap.add_argument("--no-tail-closure", action="store_true",
                    help="do not pass --tail-closure to sea-bed-gen")
    ap.add_argument("--engine", choices=["gen", "deep", "passive"], default="gen",
                    help="gen: generate and elaborate shallow Lean; deep: run the "
                         "denotation with the compiled sea-bed-run; passive: also run the "
                         "passive form and compare it with the evaluator (sea-bed-run --passive)")
    ap.add_argument("--max-steps", type=int, default=None,
                    help="sea-run --max-steps and Lean's --loop-fuel (default: neither passed; "
                         "both default to 1000000)")
    ap.add_argument("--reach", action="store_true",
                    help="add inputs that reach the program's checks: the fuzzer's witness per "
                         "check, then sea-vc --reach models for the checks it misses "
                         "(bench/conform/reach.py)")
    ap.add_argument("--reach-rlimit", type=int, default=20000000,
                    help="z3 resource limit per sea-vc reach query (--reach)")
    ap.add_argument("--reach-timeout", type=int, default=300,
                    help="seconds for the sea-vc reach run of one program (--reach)")
    args = ap.parse_args()
    if args.engine == "passive" and args.values:
        die("--values is not supported with --engine passive")

    sea_bin = os.environ.get("SEA_BIN") or die("set SEA_BIN to the directory with sea-opt and sea-run")
    cfg = {
        "sea_opt": str(Path(sea_bin) / "sea-opt"),
        "sea_run": str(Path(sea_bin) / "sea-run"),
        "sea_vc": str(Path(sea_bin) / "sea-vc"),
        "gen": os.environ.get("SEA_BED_GEN") or str(ROOT / ".lake/build/bin/sea-bed-gen"),
        "lake": os.environ.get("LAKE") or shutil.which("lake")
                or ("" if args.engine != "gen" else die("lake not found: set LAKE")),
        "timeout": args.timeout,
        "fuzz": args.fuzz,
        "values": args.values,
        "split": args.split,
        "tail_closure": not args.no_tail_closure,
        "engine": args.engine,
        "run": os.environ.get("SEA_BED_RUN") or str(ROOT / ".lake/build/bin/sea-bed-run"),
        "reach": args.reach,
        "reach_rlimit": args.reach_rlimit,
        "reach_timeout": args.reach_timeout,
        "sea_steps": [] if args.max_steps is None else [f"--max-steps={args.max_steps}"],
        "lean_fuel": [] if args.max_steps is None else [f"--loop-fuel={args.max_steps}"],
    }
    if args.engine == "passive" and args.max_steps is not None:
        die("--max-steps is not supported with --engine passive (it refuses loops and boxes)")
    if args.engine == "gen" and not Path(cfg["gen"]).exists():
        die(f"{cfg['gen']} not found: run `lake build sea-bed-gen` or set SEA_BED_GEN")
    if args.engine != "gen" and not Path(cfg["run"]).exists():
        die(f"{cfg['run']} not found: run `lake build sea-bed-run` or set SEA_BED_RUN")
    fam = args.family_dir.resolve()
    out = (args.out or ROOT / ".lake/conform" / fam.name).resolve()
    out.mkdir(parents=True, exist_ok=True)
    cfg["out"] = out

    jobs = manifest_jobs(fam)
    names = sorted(p.stem for p in fam.glob("*.mlir"))
    if args.only:
        keep = set(args.only.split(","))
        names = [n for n in names if n in keep]
    if args.tier:
        tiers = set(args.tier.split(","))
        names = [n for n in names if jobs.get(n, {}).get("tier") in tiers]
    if not names:
        die("no programs selected")

    rows = []
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        futs = {ex.submit(one, n, fam / f"{n}.mlir", cfg): n for n in names}
        for f in cf.as_completed(futs):
            r = f.result()
            rows.append(r)
            print(f"{r['name']:45} {r['verdict']:12} sea-run={r['sea_run']:15} "
                  f"lean={r['lean']:15} {r['elab_s']:>7} {r['flags']}", flush=True)
    rows.sort(key=lambda r: r["name"])
    cols = ["name", "stage", "verdict", "sea_run", "lean", "flags", "elab_s", "detail", "split",
            "engine", "checks", "reached", "unreached"] + (
                ["passive"] if args.engine == "passive" else [])
    words = WORDS[args.engine]
    split = "-" if args.engine != "gen" else args.split
    for r in rows:
        r["split"] = split
        r["engine"] = args.engine
    with open(out / "results.tsv", "w") as f:
        f.write("\t".join(cols) + "\n")
        for r in rows:
            f.write("\t".join(str(r[c]).replace("\t", " ") for c in cols) + "\n")

    fz = [f for r in rows for f in r["fuzz"]]
    with open(out / "fuzz.tsv", "w") as f:
        fcols = ["name", "input", "source", "verdict", "sea_run", "lean", "flags", "detail"]
        f.write("\t".join(fcols) + "\n")
        for x in fz:
            f.write("\t".join(str(x[c]) for c in fcols) + "\n")

    n = len(rows)
    parsed = sum(r["verdict"] != "parse-error" and r["stage"] != "sea-opt" for r in rows)
    generated = sum(r["stage"] in (words["checked"], words["ran"]) for r in rows)
    elaborated = sum(r["stage"] == words["ran"] for r in rows)
    flagged = [r for r in rows if r["stage"] == words["ran"] and r["flags"]]
    clean = [r for r in rows if r["stage"] == words["ran"] and not r["flags"]]
    match = sum(r["verdict"] == "match" for r in clean)
    mism = [r for r in clean if r["verdict"] == "mismatch"]
    times = [float(r["elab_s"]) for r in rows if r["elab_s"]]
    print()
    print(f"engine {args.engine}  split {split}")
    print(f"programs {n}  parsed {parsed}  {words['checked']} {generated}  "
          f"{words['ran']} {elaborated}  "
          f"matching {match}  mismatching {len(mism)}  flagged {len(flagged)} "
          f"(matching {sum(r['verdict'] == 'match' for r in flagged)})  "
          f"cut {sum(r['verdict'] == 'cut' for r in clean)}  "
          f"unknown {sum(r['verdict'] == 'unknown' for r in clean)}")
    for r in clean:
        if r["verdict"] == "unknown":
            print(f"  unknown {r['name']}: sea-run step-limit, lean {r['lean']} ({r['detail']})")
    if times:
        print(f"{words['seconds']}: median {statistics.median(times):.2f}  max {max(times):.2f}")
    for r in mism:
        print(f"  mismatch {r['name']}: sea-run {r['sea_run']}, lean {r['lean']} ({r['detail']})")
    pm = [(r["name"], x) for r in rows for x in r["passive_mismatch"]]
    if args.engine == "passive":
        pruns = sum(int(r["passive"].split("/")[0]) for r in rows
                    if r["passive"] and r["passive"] != "missing")
        print(f"passive form against the evaluator: runs {pruns}  mismatches {len(pm)}")
        for name, x in pm:
            print(f"  passive-mismatch {name} {x}")
    if fz:
        fclean = [x for x in fz if not x["flags"]]
        fflag = [x for x in fz if x["flags"]]
        from collections import Counter
        print(f"fuzz inputs {len(fz)} in {sum(1 for r in rows if r['fuzz'])} programs: "
              f"matching {sum(x['verdict'] == 'match' for x in fclean)}  "
              f"mismatching {sum(x['verdict'] == 'mismatch' for x in fclean)}  "
              f"flagged {len(fflag)} (matching {sum(x['verdict'] == 'match' for x in fflag)})  "
              f"cut {sum(x['verdict'] == 'cut' for x in fclean)}  "
              f"unknown {sum(x['verdict'] == 'unknown' for x in fclean)}")
        print("  sea-run statuses: " + ", ".join(f"{k} {v}" for k, v in
                                               Counter(x["sea_run"] for x in fz).most_common()))
        if args.reach:
            for src in ("corpus", "fuzz-reach", "solver"):
                sel = [x for x in fz if x["source"] == src]
                print(f"  {src} inputs {len(sel)}: " + ", ".join(
                    f"{k} {v}" for k, v in Counter(x["sea_run"] for x in sel).most_common()))
        for x in fclean:
            if x["verdict"] == "unknown":
                print(f"  fuzz unknown {x['name']} {x['input']}: sea-run step-limit, "
                      f"lean {x['lean']} ({x['detail']})")
            if x["verdict"] == "mismatch":
                print(f"  fuzz mismatch {x['name']} {x['input']}: sea-run {x['sea_run']}, "
                      f"lean {x['lean']} ({x['detail']})")
    vs = [v for r in rows for v in r["values"]]
    if args.values:
        vcols = ["name", "run", "source", "verdict", "kind", "where", "sea_run", "lean", "flags",
                 "sea_n", "lean_n", "compared"]
        with open(out / "values.tsv", "w") as f:
            f.write("\t".join(vcols) + "\n")
            for x in vs:
                f.write("\t".join(str(x[c]).replace("\t", " ") for c in vcols) + "\n")
        from collections import Counter
        for label, sel in (("zero-oracle runs", [v for v in vs if v["run"] == "zero"]),
                           ("fuzz runs", [v for v in vs if v["run"] != "zero"])):
            clean = [v for v in sel if not v["flags"]]
            flg = [v for v in sel if v["flags"]]
            print(f"values, {label} {len(sel)}: matching "
                  f"{sum(v['verdict'] == 'match' for v in clean)}  mismatching "
                  f"{sum(v['verdict'] == 'mismatch' for v in clean)}  flagged {len(flg)} "
                  f"(matching {sum(v['verdict'] == 'match' for v in flg)})  "
                  f"cut {sum(v['verdict'] == 'cut' for v in clean)}  "
                  f"unknown {sum(v['verdict'] == 'unknown' for v in clean)}  "
                  f"values compared {sum(v['compared'] for v in clean)}")
        kinds = Counter((v["kind"], "flagged" if v["flags"] else "clean")
                        for v in vs if v["verdict"] == "mismatch")
        if kinds:
            print("  divergences by kind: " + ", ".join(f"{k} ({c}) {n}"
                                                        for (k, c), n in kinds.most_common()))
        for v in vs:
            if v["verdict"] == "unknown" and not v["flags"]:
                print(f"  value unknown {v['name']} {v['run']}: sea-run {v['sea_run']!r}, "
                      f"lean {v['lean']!r}")
            if v["verdict"] == "mismatch" and not v["flags"]:
                print(f"  value mismatch {v['name']} {v['run']}: {v['kind']} {v['where']}: "
                      f"sea-run {v['sea_run']!r}, lean {v['lean']!r}")
    # the checks (sea.assume, sea.assert) the compared runs reach, as sea-run
    # --reach-targets counts them: the run is about to execute the check
    ran = [r for r in rows if r["checks"] != ""]
    if ran:
        tot = sum(r["checks"] for r in ran)
        got = sum(r["reached"] for r in ran)
        print(f"checks {tot} in {len(ran)} programs: reached by a compared run {got}")
    if args.reach:
        from collections import Counter
        with open(out / "reach.tsv", "w") as f:
            f.write("name\tcheck\tsolver\tnote\n")
            for r in rows:
                for tid, ans, note in r["reach"]:
                    f.write(f"{r['name']}\t{tid}\t{ans}\t{note.strip()}\n")
        ans = Counter((a, n.split(" ")[0] if a == "reachable" else "")
                      for r in rows for _, a, n in r["reach"])
        print("  checks the fuzzer missed, by the solver's answer: " + ", ".join(
            f"{a}{'/' + n if n else ''} {c}" for (a, n), c in ans.most_common()))
        open_ = [r for r in ran if any(t in r["unreached"].split(",") for t, a, _ in r["reach"]
                                       if a != "unreachable")]
        print(f"  programs with every check reached that the solver does not prove "
              f"unreachable: {len(ran) - len(open_)} of {len(ran)}")
        for r in rows:
            if r["reach_error"]:
                print(f"  reach error {r['name']}: {r['reach_error']}")
    unsupported = {}
    for r in rows:
        if r["verdict"] == "unsupported":
            for item in r["detail"].split("; "):
                key = re.sub(r" \(x\d+\)$", "", item)
                key = re.sub(r"%\S+", "%v", key)
                unsupported[key] = unsupported.get(key, 0) + 1
    for k, v in sorted(unsupported.items(), key=lambda kv: -kv[1]):
        print(f"  unsupported in {v:3} programs: {k}")
    for r in rows:
        if r["verdict"] in (words["error"], words["timeout"], "parse-error", "error"):
            print(f"  {r['verdict']} {r['name']}: {r['detail']}")
    print(f"results: {out / 'results.tsv'}")
    failed = bool(mism) or any(x["verdict"] == "mismatch" for x in fz if not x["flags"]) \
        or any(v["verdict"] == "mismatch" and not v["flags"] for v in vs) or bool(pm)
    broken = any(r["verdict"] in (words["error"], "parse-error", "error") for r in rows)
    sys.exit(1 if failed else 3 if broken else 0)


if __name__ == "__main__":
    main()
