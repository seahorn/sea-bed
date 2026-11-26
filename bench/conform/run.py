#!/usr/bin/env python3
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
design. A flagged run is counted apart, whether or not it matches.

Environment:
  SEA_BIN       directory with sea-opt and sea-run (required)
  SEA_BED_GEN   the generator (default: .lake/build/bin/sea-bed-gen; build
                it with `lake build sea-bed-gen`)
  LAKE          lake (default: `lake` on PATH)
  LEAN_NUM_THREADS  passed to Lean (default here: 1 per job)

Usage: bench/conform/run.py <family-dir> [--out DIR] [--jobs 4] [--fuzz N]
                            [--tier smoke,quick] [--only a,b] [--timeout 600]
Writes DIR/results.tsv (one row per program), DIR/fuzz.tsv (one row per
fuzz input) and prints the summary.
The comparison is by end status only. It is not evidence that computed
values agree: most fuzz runs end assume-blocked. A value-trace comparison
is planned.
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
ROOT = HERE.parent.parent
FLAG_WARNINGS = [
    "interp.load-earlier-version",
    "interp.memmove-earlier-version",
    "interp.is-modified-earlier-version",
]


# the messages of sea-run's Limit errors (the interpreter stops on a case
# the semantics leaves open)
LIMIT_MESSAGES = [
    "exceeds the interpreter limit",
    "pointer cell as an integer",
    "one whole pointer",
    "ptr.to_int",
    "ptr.from_int",
    "ordered ptr.cmp",
]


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
    error:other for any other stop."""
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
           "flags": "", "elab_s": "", "detail": "", "fuzz": []}
    generic = out / f"{name}.mlir"
    rc, so, se, _ = run([cfg["sea_opt"], "--sea-apply-tracking", "--mlir-print-op-generic",
                         str(src), "-o", str(generic)], 120)
    if rc != 0:
        row.update(stage="sea-opt", verdict="error", detail=se.strip().splitlines()[-1:])
        return row
    rc, so, se, _ = run([cfg["sea_run"], "--missing=zero", str(generic)], 300)
    row["sea_run"] = status_of(so) or f"rc={rc}"
    row["flags"] = ",".join(w for w in FLAG_WARNINGS if w in so + se)
    lean_file = out / f"{name}.lean"
    rc, so, se, _ = run([cfg["gen"], str(generic), str(lean_file), name], 120)
    first = so.strip().splitlines()[0] if so.strip() else se.strip()
    if rc == 1:
        row.update(stage="parse", verdict="parse-error", detail=first)
        return row
    if rc != 0:
        row.update(stage="generate", verdict="unsupported",
                   detail="; ".join(l.strip() for l in so.strip().splitlines()[1:]))
        return row
    row["stage"] = "generated"
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "1")
    fuzz = {}  # input path -> (sea-run status, flags)
    if cfg["fuzz"]:
        fdir = out / f"{name}.fuzz"
        shutil.rmtree(fdir, ignore_errors=True)
        fdir.mkdir()
        run([cfg["sea_run"], f"--fuzz={cfg['fuzz']}", f"--fuzz-out={fdir}", "--seed=1",
             str(generic)], 600)
        for f in sorted(fdir.glob("*.txt")):
            rc, so, se, _ = run([cfg["sea_run"], "--missing=zero", f"--input-file={f}",
                                 str(generic)], 300)
            fuzz[str(f)] = (status_of(so) or f"rc={rc}",
                            ",".join(w for w in FLAG_WARNINGS if w in so + se))
        env["SEA_BED_INPUTS"] = "\n".join(fuzz)
    rc, so, se, dt = run([cfg["lake"], "env", "lean", str(lean_file)], cfg["timeout"],
                         env=env, cwd=ROOT)
    row["elab_s"] = f"{dt:.2f}"
    m = re.search(r"^status: (\S+)", so, re.M)  # the Lean word, not refined
    st = m.group(1) if m else None
    if rc is None:
        row.update(verdict="elab-timeout")
        return row
    if rc != 0 or st is None:
        err = next((l for l in (so + se).splitlines() if "error" in l), (so + se).strip()[:200])
        row.update(verdict="elab-error", detail=err)
        return row
    row["stage"] = "elaborated"
    m = re.search(r"^status: \S+ \((.*)\)$", so, re.M)
    row["detail"] = m.group(1) if m else ""
    row["lean"] = lean_status(st, row["detail"])
    st = row["lean"]
    row["verdict"] = "match" if st == row["sea_run"] else "mismatch"
    lean_in = {m.group(1): (m.group(2), m.group(3) or "")
               for m in re.finditer(r"^input (\S+) status: (\S+)(?: \((.*)\))?$", so, re.M)}
    for path, (sr, flags) in fuzz.items():
        ls, detail = lean_in.get(path, ("missing", ""))
        ls = lean_status(ls, detail)
        row["fuzz"].append({"name": name, "input": Path(path).name, "sea_run": sr, "lean": ls,
                            "flags": flags, "detail": detail,
                            "verdict": "match" if sr == ls else "mismatch"})
    return row


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("family_dir", type=Path)
    ap.add_argument("--out", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--tier", default="")
    ap.add_argument("--only", default="")
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--fuzz", type=int, default=0)
    args = ap.parse_args()

    sea_bin = os.environ.get("SEA_BIN") or die("set SEA_BIN to the directory with sea-opt and sea-run")
    cfg = {
        "sea_opt": str(Path(sea_bin) / "sea-opt"),
        "sea_run": str(Path(sea_bin) / "sea-run"),
        "gen": os.environ.get("SEA_BED_GEN") or str(ROOT / ".lake/build/bin/sea-bed-gen"),
        "lake": os.environ.get("LAKE") or shutil.which("lake") or die("lake not found: set LAKE"),
        "timeout": args.timeout,
        "fuzz": args.fuzz,
    }
    if not Path(cfg["gen"]).exists():
        die(f"{cfg['gen']} not found: run `lake build sea-bed-gen` or set SEA_BED_GEN")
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
    cols = ["name", "stage", "verdict", "sea_run", "lean", "flags", "elab_s", "detail"]
    with open(out / "results.tsv", "w") as f:
        f.write("\t".join(cols) + "\n")
        for r in rows:
            f.write("\t".join(str(r[c]).replace("\t", " ") for c in cols) + "\n")

    fz = [f for r in rows for f in r["fuzz"]]
    with open(out / "fuzz.tsv", "w") as f:
        fcols = ["name", "input", "verdict", "sea_run", "lean", "flags", "detail"]
        f.write("\t".join(fcols) + "\n")
        for x in fz:
            f.write("\t".join(str(x[c]) for c in fcols) + "\n")

    n = len(rows)
    parsed = sum(r["verdict"] != "parse-error" and r["stage"] != "sea-opt" for r in rows)
    generated = sum(r["stage"] in ("generated", "elaborated") for r in rows)
    elaborated = sum(r["stage"] == "elaborated" for r in rows)
    flagged = [r for r in rows if r["stage"] == "elaborated" and r["flags"]]
    clean = [r for r in rows if r["stage"] == "elaborated" and not r["flags"]]
    match = sum(r["verdict"] == "match" for r in clean)
    mism = [r for r in clean if r["verdict"] == "mismatch"]
    times = [float(r["elab_s"]) for r in rows if r["elab_s"]]
    print()
    print(f"programs {n}  parsed {parsed}  generated {generated}  elaborated {elaborated}  "
          f"matching {match}  mismatching {len(mism)}  flagged {len(flagged)} "
          f"(matching {sum(r['verdict'] == 'match' for r in flagged)})")
    if times:
        print(f"elaboration seconds: median {statistics.median(times):.2f}  max {max(times):.2f}")
    for r in mism:
        print(f"  mismatch {r['name']}: sea-run {r['sea_run']}, lean {r['lean']} ({r['detail']})")
    if fz:
        fclean = [x for x in fz if not x["flags"]]
        fflag = [x for x in fz if x["flags"]]
        from collections import Counter
        print(f"fuzz inputs {len(fz)} in {sum(1 for r in rows if r['fuzz'])} programs: "
              f"matching {sum(x['verdict'] == 'match' for x in fclean)}  "
              f"mismatching {sum(x['verdict'] == 'mismatch' for x in fclean)}  "
              f"flagged {len(fflag)} (matching {sum(x['verdict'] == 'match' for x in fflag)})")
        print("  sea-run statuses: " + ", ".join(f"{k} {v}" for k, v in
                                               Counter(x["sea_run"] for x in fz).most_common()))
        for x in fclean:
            if x["verdict"] == "mismatch":
                print(f"  fuzz mismatch {x['name']} {x['input']}: sea-run {x['sea_run']}, "
                      f"lean {x['lean']} ({x['detail']})")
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
        if r["verdict"] in ("elab-error", "elab-timeout", "parse-error", "error"):
            print(f"  {r['verdict']} {r['name']}: {r['detail']}")
    print(f"results: {out / 'results.tsv'}")


if __name__ == "__main__":
    main()
