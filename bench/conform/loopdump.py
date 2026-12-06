#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-bed Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Conformance of sea-bed-run with sea-run on a dumped loop corpus.

The corpus is the dump of sea-mlir's inline-loops generator (`--dump`).
Its directory holds, per seed n, a program `seed-n.mlir` and inputs
`seed-n.input-k.txt` (sea-run input files, keys with contexts), each with
`seed-n.expect-k.txt`, sea-run's recorded run: a `status:` line, then
`read:` lines. For each seed this script

  1. writes the generic form (sea-opt --mlir-print-op-generic);
  2. runs sea-bed-run --trace on it with every input of the seed
     (SEA_BED_INPUTS); a program outside sea-bed's slice is `unsupported`,
     with the checker's reasons;
  3. runs sea-run --missing=zero --trace --input-file on each input;
  4. compares, per input, the expected status with sea-run's (a check of
     the corpus against the binary) and sea-run's run with sea-bed's, by
     value trace, end location and status (run.py's compare_values; a
     run that sea-run cuts at --max-steps is `cut` or `unknown`, and one
     it stops at a memory update without inplace is `cut` or a length
     mismatch, as in run.py).

The `read:` lines are not compared: sea-bed's runs do not log the keys
they read.

Environment: SEA_BIN (sea-opt, sea-run; required), SEA_BED_RUN (default
.lake/build/bin/sea-bed-run).

Usage: bench/conform/loopdump.py <corpus-dir> [--out DIR] [--jobs 4]
                                 [--only seed-0,seed-3] [--max-steps N]
Prints one line per seed and a summary, with the first divergence of each
mismatching run, and writes DIR/loopdump.tsv (one row per run). The exit
code is 1 on a mismatch, 3 when a tool fails, else 0.
"""

import argparse
import concurrent.futures as cf
import os
import re
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from run import (ROOT, compare_values, die, lean_status, lean_traces, run,  # noqa: E402
                 sea_trace, status_of)


def one(seed, corpus, cfg):
    """The rows of one seed, and its program-level verdict and detail."""
    out = cfg["out"]
    generic = out / f"{seed}.mlir"
    rc, so, se, _ = run([cfg["sea_opt"], "--mlir-print-op-generic", str(corpus / f"{seed}.mlir"),
                         "-o", str(generic)], 120)
    if rc != 0:
        return [], "error", "sea-opt: " + " ".join(se.strip().splitlines()[-1:])
    inputs = sorted(corpus.glob(f"{seed}.input-*.txt"),
                    key=lambda p: int(re.search(r"input-(\d+)", p.name).group(1)))
    env = dict(os.environ)
    env["SEA_BED_INPUTS"] = "\n".join(str(p.resolve()) for p in inputs)
    rc, lo, le, _ = run([cfg["run"], "--trace"] + cfg["lean_fuel"] + [str(generic)],
                        cfg["timeout"], env=env)
    if rc is None:
        return [], "run-timeout", ""
    if rc == 1:
        return [], "parse-error", (lo + le).strip()[:200]
    if rc == 2:
        reasons = [l.strip() for l in lo.strip().splitlines()[1:]]
        return [], "unsupported", "; ".join(reasons)
    if rc != 0:
        return [], "run-error", (lo + le).strip()[:200]
    lean = lean_traces(lo)
    rows = []
    for inp in inputs:
        k = re.search(r"input-(\d+)", inp.name).group(1)
        exp_path = corpus / f"{seed}.expect-{k}.txt"
        exp = status_of(exp_path.read_text()) if exp_path.exists() else None
        rc, so, se, _ = run([cfg["sea_run"], "--missing=zero", "--trace",
                             f"--input-file={inp}"] + cfg["sea_steps"] + [str(generic)], 300)
        sst = status_of(so) or f"rc={rc}"
        sv, sat = sea_trace(so)
        lr = lean.get(str(inp.resolve()))
        if lr is None or lr["status"] is None:
            res = ("mismatch", "missing", "", "", "", 0)
            lst = "missing"
        else:
            res = compare_values(sv, sat, sst, lr)
            lst = lean_status(lr["status"], lr["detail"])
        rows.append({"seed": seed, "input": k, "expect": exp or "-", "sea_run": sst,
                     "lean": lst, "verdict": res[0], "kind": res[1], "where": res[2],
                     "sea_side": res[3], "lean_side": res[4], "compared": res[5],
                     "corpus": "-" if exp is None else ("ok" if exp == sst else "differs")})
    bad = [r for r in rows if r["verdict"] == "mismatch"]
    unknown = [r for r in rows if r["verdict"] == "unknown"]
    return rows, ("mismatch" if bad else "unknown" if unknown else "match"), ""


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("corpus", type=Path)
    ap.add_argument("--out", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--only", default="")
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--max-steps", type=int, default=None,
                    help="sea-run --max-steps and sea-bed-run --loop-fuel (default: neither "
                         "passed; both default to 1000000)")
    args = ap.parse_args()
    sea_bin = os.environ.get("SEA_BIN") or die("set SEA_BIN to the directory with sea-opt and sea-run")
    corpus = args.corpus.resolve()
    out = (args.out or ROOT / ".lake/conform" / corpus.name).resolve()
    out.mkdir(parents=True, exist_ok=True)
    cfg = {
        "sea_opt": str(Path(sea_bin) / "sea-opt"),
        "sea_run": str(Path(sea_bin) / "sea-run"),
        "run": os.environ.get("SEA_BED_RUN") or str(ROOT / ".lake/build/bin/sea-bed-run"),
        "out": out,
        "timeout": args.timeout,
        "sea_steps": [] if args.max_steps is None else [f"--max-steps={args.max_steps}"],
        "lean_fuel": [] if args.max_steps is None else [f"--loop-fuel={args.max_steps}"],
    }
    if not Path(cfg["run"]).exists():
        die(f"{cfg['run']} not found: run `lake build sea-bed-run` or set SEA_BED_RUN")
    seeds = sorted((p.stem for p in corpus.glob("seed-*.mlir")),
                   key=lambda s: int(s.split("-")[1]))
    if args.only:
        keep = set(args.only.split(","))
        seeds = [s for s in seeds if s in keep]
    if not seeds:
        die("no seeds selected")

    progs = {}
    rows = []
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        futs = {ex.submit(one, s, corpus, cfg): s for s in seeds}
        for f in cf.as_completed(futs):
            s = futs[f]
            rs, verdict, detail = f.result()
            progs[s] = (verdict, detail)
            rows += rs
            print(f"{s:12} {verdict:12} runs {len(rs)} {detail[:100]}", flush=True)
    rows.sort(key=lambda r: (int(r["seed"].split("-")[1]), int(r["input"])))
    cols = ["seed", "input", "expect", "corpus", "sea_run", "lean", "verdict", "kind", "where",
            "sea_side", "lean_side", "compared"]
    with open(out / "loopdump.tsv", "w") as f:
        f.write("\t".join(cols) + "\n")
        for r in rows:
            f.write("\t".join(str(r[c]).replace("\t", " ") for c in cols) + "\n")

    pv = Counter(v for v, _ in progs.values())
    print()
    print("programs " + str(len(progs)) + ": " + ", ".join(f"{k} {v}" for k, v in pv.most_common()))
    reasons = Counter()
    for v, d in progs.values():
        if v == "unsupported":
            for item in d.split("; "):
                reasons[re.sub(r"%\S+", "%v", re.sub(r" \(x\d+\)$", "", item))] += 1
    for k, v in reasons.most_common():
        print(f"  unsupported in {v:3} programs: {k}")
    rv = Counter(r["verdict"] for r in rows)
    print(f"runs {len(rows)}: " + ", ".join(f"{k} {v}" for k, v in rv.most_common())
          + f"  values compared {sum(r['compared'] for r in rows)}")
    print("  sea-run statuses: " + ", ".join(f"{k} {v}" for k, v in
                                           Counter(r["sea_run"] for r in rows).most_common()))
    cd = [r for r in rows if r["corpus"] == "differs"]
    print(f"  expect files that sea-run does not reproduce: {len(cd)}")
    for r in cd[:10]:
        print(f"    {r['seed']} input {r['input']}: expect {r['expect']}, sea-run {r['sea_run']}")
    for r in rows:
        if r["verdict"] in ("mismatch", "unknown"):
            print(f"  {r['verdict']} {r['seed']} input {r['input']}: {r['kind']} {r['where']}: "
                  f"sea-run {r['sea_side']!r}, lean {r['lean_side']!r}")
    for s, (v, d) in sorted(progs.items()):
        if v in ("error", "run-error", "run-timeout", "parse-error"):
            print(f"  {v} {s}: {d}")
    print(f"results: {out / 'loopdump.tsv'}")
    failed = rv.get("mismatch", 0) > 0
    broken = any(v in ("error", "run-error", "run-timeout", "parse-error")
                 for v, _ in progs.values())
    sys.exit(1 if failed else 3 if broken else 0)


if __name__ == "__main__":
    main()
