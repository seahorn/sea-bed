#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-bed Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Run the baselines of the arithmetic benchmarks and write the results table.

For each program `bench/arith/<name>.mlir` (ground truth in its header):

  sea-vc        sea-vc's default query and solver (z3), `--timeout=T`.
  intblast-smt  the query of `sea-vc --smt2`, solved by the z3 binary with
                `sat.smt=true smt.bv.solver=2 tactic.default_tactic=smt`
                (z3's int-blasting bit-vector solver; see README.md).
  intblast-sat  the same with `tactic.default_tactic=sat`.
  bv_decide     `lake env lean SeaBed/Bench/Arith/BvDecide/<Lean>.lean`:
                Lean's vcgen on the shallow program, then bv_decide with a
                SAT timeout of T seconds.
  sea-run       for a FALSE property, sea-run on the counterexample input of
                the header; `assert-failed` confirms it.

Environment:
  SEA_BIN   directory with sea-vc and sea-run (required)
  Z3        the z3 binary for the intblast columns (required); use the z3
            that sea-vc links (intblast needs z3 >= 4.13)
  LAKE      lake (default: `lake` on PATH)
  LEAN_NUM_THREADS  passed to Lean (default here: 1 per job)

Usage: bench/arith/run.py [--jobs 4] [--timeout 60] [--only a,b]
                          [--columns sea-vc,intblast-smt,...]
Writes bench/arith/results.json and bench/arith/results.md.
"""

import argparse
import concurrent.futures as cf
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
COLUMNS = ["sea-vc", "intblast-smt", "intblast-sat", "bv_decide", "sea-run"]
INTBLAST = ["sat.smt=true", "smt.bv.solver=2"]
# Extra wall-clock seconds past the solver timeout before a process is
# killed: VC generation, Lean elaboration, LRAT checking.
GRACE = 30


def die(msg):
    print(f"run.py: {msg}", file=sys.stderr)
    sys.exit(2)


def tool(name, env, default):
    path = os.environ.get(env) or shutil.which(default)
    if not path:
        die(f"{default} not found: set {env}")
    return path


def parse_header(path):
    text = path.read_text()
    truth = re.search(r"^// Ground truth: (TRUE|FALSE)", text, re.M)
    lean = re.search(r"^// Lean: (\S+)", text, re.M)
    cls = re.search(r"^// Class: (.*(?:\n//   .*)*)", text, re.M)
    cex = re.search(r"sea-run ((?:--input=\S+ ?)+)", text)
    if not truth or not lean:
        die(f"{path.name}: header lacks `Ground truth:` or `Lean:`")
    return {
        "name": path.stem,
        "truth": truth.group(1),
        "lean": lean.group(1),
        "class": " ".join(cls.group(1).replace("//", " ").split()) if cls else "",
        "cex": cex.group(1).split() if cex else None,
    }


def run(cmd, timeout, env=None, cwd=None):
    """Run cmd in its own process group; return (output, wall seconds,
    killed, exit code). On timeout the whole group is killed, so that
    children (lean under lake, cadical under lean) do not outlive it."""
    t0 = time.monotonic()
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         text=True, env=env, cwd=cwd, start_new_session=True)
    try:
        out, _ = p.communicate(timeout=timeout)
        return out, time.monotonic() - t0, False, p.returncode
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out, _ = p.communicate()
        return out or "", time.monotonic() - t0, True, None


def verdict(answer, truth):
    """Map a raw answer to solved / wrong / timeout / unknown / error."""
    if answer in ("unsat", "proved"):
        return "solved" if truth == "TRUE" else "WRONG"
    if answer in ("sat", "cex"):
        return "solved" if truth == "FALSE" else "WRONG"
    return answer


def col_seavc(b, T, tools):
    out, t, killed, _ = run([tools["sea-vc"], f"--timeout={T}", str(b["path"])], T + GRACE)
    if killed:
        return {"answer": "timeout", "time": t}
    m = re.search(r"^result: (\w+)", out, re.M)
    ans = m.group(1) if m else "error"
    if ans == "unknown":
        ans = "timeout" if "solve-timeout: true" in out else "unknown"
    r = {"answer": ans, "time": t}
    if ans == "sat":
        r["replay"] = (re.search(r"^replay: (\S+)", out, re.M) or [None, None])[1]
    if ans == "error":
        r["detail"] = out.strip().splitlines()[-1:] if out.strip() else []
    return r


def smt2_query(b, tools, workdir, tactic):
    try:
        out = subprocess.run([tools["sea-vc"], "--smt2", str(b["path"])],
                             stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                             text=True, check=True, timeout=120).stdout
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
        return None
    i = out.find("; sea.smt2-dialect")
    if i < 0:
        return None
    f = Path(workdir) / f"{b['name']}.{tactic}.smt2"
    f.write_text(out[i:])
    return f


def col_intblast(b, T, tools, tactic, workdir):
    q = smt2_query(b, tools, workdir, tactic)
    if q is None:
        return {"answer": "error", "time": 0.0, "intblast": False,
                "detail": ["sea-vc --smt2 failed"]}
    params = INTBLAST + [f"tactic.default_tactic={tactic}"]
    out, t, killed, _ = run([tools["z3"], f"-T:{T}", "-st", str(q)] + params, T + GRACE)
    first = out.strip().splitlines()[0] if out.strip() else ""
    ans = "timeout" if killed else (first if first in ("sat", "unsat", "unknown", "timeout") else "error")
    # Evidence that the int-blasting solver ran: its arithmetic counters in
    # the statistics (printed when z3 answers), else, for a run that timed
    # out, the int-blasted terms (ubv_to_int) in a short verbose run.
    # "intblast" records the kind of evidence: "stats", "trace", or None.
    ev = "stats" if re.search(r":(arith|nlsat)-", out) else None
    if ev is None:
        vout, _, _, _ = run([tools["z3"], "-T:3", "-v:10", str(q)] + params, 3 + GRACE)
        ev = "trace" if "ubv_to_int" in vout else None
    r = {"answer": ans, "time": t, "intblast": ev}
    if ans == "error":
        r["detail"] = out.strip().splitlines()[:2]
    return r


def col_bvdecide(b, T, tools):
    lean = ROOT / "SeaBed/Bench/Arith/BvDecide" / Path(b["lean"]).name
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "1")
    out, t, killed, code = run([tools["lake"], "env", "lean", str(lean)], T + GRACE,
                               env=env, cwd=ROOT)
    if killed:
        ans = "timeout"
    elif code == 0:
        ans = "proved"
    elif "counterexample" in out:
        ans = "cex"
    elif "timed out" in out:
        ans = "timeout"
    else:
        ans = "error"
    r = {"answer": ans, "time": t}
    if ans == "error":
        r["detail"] = out.strip().splitlines()[:3]
    return r


def col_searun(b, T, tools):
    if not b["cex"]:
        return {"answer": "-", "time": 0.0}
    out, t, killed, _ = run([tools["sea-run"], str(b["path"])] + b["cex"], T + GRACE)
    m = re.search(r"^status: (\S+)", out, re.M)
    return {"answer": m.group(1) if m else "error", "time": t}


def cell(r, truth, col):
    a = r["answer"]
    if col == "sea-run":
        return a
    v = verdict(a, truth)
    s = f"{v} {r['time']:.1f}s"
    if v not in ("solved", "WRONG", "timeout"):
        s = f"{v} ({a}) {r['time']:.1f}s" if v != a else s
    if col.startswith("intblast") and not r.get("intblast"):
        s += " [no intblast]"
    if col == "sea-vc" and a == "sat" and r.get("replay") != "assert-failed":
        s += f" [replay {r.get('replay')}]"
    return s


def versions(tools):
    def first(cmd, pat):
        try:
            out = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, cwd=ROOT).stdout
        except OSError:
            return "?"
        m = re.search(pat, out, re.M)
        return m.group(1).strip() if m else "?"
    return {
        "sea-vc": first([tools["sea-vc"], "--version"], r"^sea-vc \((.*)\)$"),
        "sea-vc z3": first([tools["sea-vc"], "--version"], r"^\s*(z3 \S+)"),
        "z3": first([tools["z3"], "--version"], r"(Z3 version \S+)"),
        "lean": first([tools["lake"], "env", "lean", "--version"], r"^Lean \(version ([^,)]*)"),
    }


def write_md(results, cols, T, vers, path):
    lines = [
        "# Arithmetic benchmarks: baseline results",
        "",
        f"Generated by `bench/arith/run.py` (timeout {T} s per solver run).",
        f"Tools: sea-vc of {vers['sea-vc']}, linked with {vers['sea-vc z3']}; "
        f"the z3 binary of the intblast columns: {vers['z3']}; Lean {vers['lean']}.",
        "See `README.md` for what each column runs and how a cell reads.",
        "",
        "| program | truth | " + " | ".join(cols) + " |",
        "|---|---|" + "---|" * len(cols),
    ]
    for r in results:
        cells = [cell(r["cols"][c], r["truth"], c) if c in r["cols"] else "" for c in cols]
        lines.append(f"| {r['name']} | {r['truth']} | " + " | ".join(cells) + " |")
    solvers = [c for c in cols if c != "sea-run"]
    beaten = [r["name"] for r in results
              if solvers and all(verdict(r["cols"][c]["answer"], r["truth"]) != "solved"
                                 for c in solvers if c in r["cols"])]
    lines += ["", "Not solved by any solver column: " + (", ".join(beaten) or "none") + "."]
    wrong = [f"{r['name']} ({c})" for r in results for c in solvers
             if c in r["cols"] and verdict(r["cols"][c]["answer"], r["truth"]) == "WRONG"]
    lines += ["", "Wrong answers: " + (", ".join(wrong) or "none") + "."]
    path.write_text("\n".join(lines) + "\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=60)
    ap.add_argument("--only", default="")
    ap.add_argument("--columns", default=",".join(COLUMNS))
    ap.add_argument("--out", default=str(HERE / "results"),
                    help="path prefix of the .json and .md outputs")
    args = ap.parse_args()
    Path(args.out).parent.mkdir(parents=True, exist_ok=True)

    sea_bin = os.environ.get("SEA_BIN")
    if not sea_bin:
        die("set SEA_BIN to the directory with sea-vc and sea-run")
    tools = {
        "sea-vc": str(Path(sea_bin) / "sea-vc"),
        "sea-run": str(Path(sea_bin) / "sea-run"),
        "z3": os.environ.get("Z3") or die("set Z3 to the z3 binary that sea-vc links (intblast needs z3 >= 4.13)"),
        "lake": tool("lake", "LAKE", "lake"),
    }
    for k in ("sea-vc", "sea-run"):
        if not os.access(tools[k], os.X_OK):
            die(f"{tools[k]} is not executable")
    cols = [c for c in args.columns.split(",") if c]
    for c in cols:
        if c not in COLUMNS:
            die(f"unknown column {c}; known: {', '.join(COLUMNS)}")
    only = set(filter(None, args.only.split(",")))
    benches = []
    for p in sorted(HERE.glob("*.mlir")):
        if only and p.stem not in only:
            continue
        b = parse_header(p)
        b["path"] = p
        benches.append(b)
    if only - {b["name"] for b in benches}:
        die(f"unknown programs: {', '.join(sorted(only - {b['name'] for b in benches}))}")

    if "bv_decide" in cols:
        # The attempts import the benchmark modules; build those first.
        subprocess.run([tools["lake"], "build", "SeaBed.Bench.Arith"], cwd=ROOT, check=True)

    T = args.timeout
    with tempfile.TemporaryDirectory(prefix="arith-bench-") as work:
        fns = {
            "sea-vc": lambda b: col_seavc(b, T, tools),
            "intblast-smt": lambda b: col_intblast(b, T, tools, "smt", work),
            "intblast-sat": lambda b: col_intblast(b, T, tools, "sat", work),
            "bv_decide": lambda b: col_bvdecide(b, T, tools),
            "sea-run": lambda b: col_searun(b, T, tools),
        }
        jobs = {}
        with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex:
            for b in benches:
                for c in cols:
                    jobs[ex.submit(fns[c], b)] = (b, c)
            for fut in cf.as_completed(jobs):
                b, c = jobs[fut]
                r = fut.result()
                b.setdefault("cols", {})[c] = r
                print(f"{b['name']:28} {c:13} {cell(r, b['truth'], c)}", flush=True)

    results = [{k: v for k, v in b.items() if k != "path"} for b in benches]
    vers = versions(tools)
    out = Path(args.out)
    out.with_suffix(".json").write_text(json.dumps(
        {"timeout": T, "versions": vers, "results": results}, indent=1) + "\n")
    write_md(results, cols, T, vers, out.with_suffix(".md"))
    print(f"wrote {out.with_suffix('.json')} and {out.with_suffix('.md')}")


if __name__ == "__main__":
    main()
