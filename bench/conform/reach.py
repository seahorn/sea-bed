# SPDX-FileCopyrightText: 2026 The sea-bed Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Inputs that reach the checks of a program, for run.py --reach.

Most fuzz runs of a benchmark program end at an assume near the start: the
harness bounds its sizes, ties lengths to capacities, requires valid
pointers, and random values rarely pass. The value comparison then covers
short prefixes only. This module gets inputs that reach every check
(sea.assume, sea.assert) that some execution reaches, with sea-mlir's own
tools:

  1. the fuzzer, `sea-run --fuzz --reach-targets --reach-witness`: the input
     of the first trial that reached each check, in the terms of the
     program (`site=v`, `site@obj+off=v`);
  2. the solver, `sea-vc --lower --reach=checks --reach-failures
     --reach-witness`: an input for each check an execution reaches with
     every earlier assume holding, and for each assert an execution fails,
     found from a model. sea-vc writes it for the lowered program, whose
     objects are placed at addresses (`--place-out`) and whose memories may
     be merged, so it is translated: a nondet value goes to the same site
     (and callee); a memory cell `<obj>+<off>` that the program reads gets
     the model's byte at the object's placed base plus the offset. The
     cells a run reads depend on the values it reads, so the translation
     runs the program (sea-run --missing=zero) and fills the cells it read
     until no new one is read, as sea-vc's replay on the original program
     does. The translated input is then run with --reach-targets: it is
     kept only if it reaches the check it was made for.

The zero oracle does not count as reaching a check: its values are all 0,
a degenerate run, so a check only it reaches still gets a solver input.
The checks no input reaches are reported, with the solver's answer
(unreachable, unknown, or reachable but not translated).
"""

import re
import shutil
import subprocess
from pathlib import Path

REACH_LINE = re.compile(r"^reach: (\S+) (reached|not-reached|reachable|unreachable|unknown)\b(.*)$",
                        re.M)


def _run(cmd, timeout):
    """(exit code, stdout, stderr); on a timeout the code is None and the
    output is what the command wrote before it was stopped."""
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired as e:
        dec = lambda b: b.decode(errors="replace") if isinstance(b, bytes) else (b or "")
        return None, dec(e.stdout), dec(e.stderr) + "\ntimeout"


def targets_of(text):
    """The reach lines of a sea-run or sea-vc output: id -> (answer, rest)."""
    return {m.group(1): (m.group(2), m.group(3)) for m in REACH_LINE.finditer(text)}


def reached(text):
    """The check ids a sea-run --reach-targets output says were reached,
    and `<id>.fail` for the assert the run fails, if it fails one (the id
    of sea-vc --reach-failures)."""
    got = {k for k, (a, _) in targets_of(text).items() if a == "reached"}
    if re.search(r"^status: assert-failed$", text, re.M):
        m = re.search(r'^at: loc\("([^"]*)":(\d+):(\d+)\)$', text, re.M)
        if m:
            got.add(f"{Path(m.group(1)).name}:{m.group(2)}:{m.group(3)}.fail")
    return got


def fuzz_args(wdir):
    """Extra arguments of the fuzzing run: a witness per reached check."""
    return ["--reach-targets", f"--reach-witness={wdir}"]


def _sites(sea_run, generic):
    """site -> callee of the program's value sites (`sea-run --fuzz-sites`)."""
    rc, so, _ = _run([sea_run, "--fuzz-sites", str(generic)], 120)
    sites = {}
    for m in re.finditer(r"^fuzz\.site: (\d+) callee=(\S+) width=\d+ input=value", so, re.M):
        sites[int(m.group(1))] = m.group(2)
    return sites


def _placement(path):
    """object name -> base address, from a --place-out file."""
    bases = {}
    if not path.exists():
        return bases
    for line in path.read_text().splitlines():
        m = re.match(r"^name=(\S+) kind=\S+ base=(0x[0-9a-fA-F]+|\d+) size=(\d+)", line)
        if m:
            bases[m.group(1)] = int(m.group(2), 0)
    return bases


def _model(text):
    """The nondet values (site -> (callee, value)) and the memory bytes
    (address -> {site: byte}) of a sea-vc witness file."""
    scalars, mem = {}, {}
    for line in text.splitlines():
        m = re.match(r"^nondet: site=(\d+) callee=(\S+) width=\d+ value=(-?\d+)", line)
        if m:
            scalars[int(m.group(1))] = (m.group(2), int(m.group(3)))
            continue
        m = re.match(r"^memread: site=(\d+) addr=(\d+) width=(\d+) value=(-?\d+)", line)
        if m:
            site, addr, width, v = (int(m.group(i)) for i in range(1, 5))
            v %= 1 << width
            for i in range(max(1, width // 8)):  # little-endian bytes of a word
                mem.setdefault(addr + i, {}).setdefault(site, (v >> (8 * i)) & 0xff)
    return scalars, mem


def _cell(mem, bases, site, addr):
    """The model's byte for the cell `addr` (`<obj>+<off>`) of memory site
    `site`: the byte at the object's base plus the offset, of the same site
    if the model has it there, else of the one site that has it."""
    m = re.match(r"^(.*)\+(\d+)$", addr)
    if not m or m.group(1) not in bases:
        return None
    by_site = mem.get(bases[m.group(1)] + int(m.group(2)))
    if not by_site:
        return None
    if site in by_site:
        return by_site[site]
    vals = set(by_site.values())
    return vals.pop() if len(vals) == 1 else None


def translate(sea_run, generic, sites, bases, witness_text, out_path, rounds=16):
    """Write the input of a lowered-program witness for the program to
    `out_path`. Returns (dropped scalar sites, untranslated cells)."""
    scalars, mem = _model(witness_text)
    lines, dropped = [], []
    for site, (callee, v) in sorted(scalars.items()):
        if sites.get(site) == callee:
            lines.append(f"{site}={v}")
        else:
            dropped.append(site)
    cells, missed = {}, set()
    for _ in range(rounds):
        out_path.write_text("\n".join(lines + [f"{s}@{a}={v}" for (s, a), v in cells.items()])
                            + "\n")
        rc, so, _ = _run([sea_run, "--missing=zero", f"--input-file={out_path}", str(generic)], 300)
        new = False
        for m in re.finditer(r"^memread: site=(\d+) addr=(\S+) width=\d+ value=\S+ origin=zero$",
                             so, re.M):
            key = (int(m.group(1)), m.group(2))
            if key in cells or key in missed:
                continue
            v = _cell(mem, bases, *key)
            if v is None:
                missed.add(key)
            else:
                cells[key] = v
                new = True
        if not new:
            break
    return dropped, sorted(missed)


def solver_inputs(cfg, name, generic, out, have, ids):
    """Inputs from sea-vc --reach for the checks `ids` of the program that
    no input reaches yet (`have`: the ids reached), and for the failure of
    each assert (`<id>.fail`, sea-vc --reach-failures: reached when an
    input fails it). `ids` maps each check to its sea-run reach line.
    Returns (input paths, rows, error): a row (id, answer, note) for each
    check and failure not in `have`: the solver's answer (reachable,
    unreachable, unknown, or missing when the lowering removed the check)
    and, for a reachable one, whether a translated input reaches it
    (`input` / `no-input`)."""
    vdir = out / f"{name}.reach-vc"
    shutil.rmtree(vdir, ignore_errors=True)
    raw = vdir / "raw"
    raw.mkdir(parents=True)
    place = vdir / "place.txt"
    todo = (set(ids) | {f"{t}.fail" for t, (_, rest) in ids.items()
                        if "op=sea.assert" in rest}) - have
    if not todo:
        return [], [], ""
    cmd = [cfg["sea_vc"], str(generic), "--lower", "--reach=checks", "--reach-failures",
           f"--reach-witness={raw}",
           f"--place-out={place}", f"--reach-rlimit={cfg['reach_rlimit']}"]
    rc, so, se = _run(cmd, cfg["reach_timeout"])
    (vdir / "sea-vc.out").write_text(so + se)
    answers = targets_of(so)
    err = ""
    if rc is None:  # keep the answers sea-vc gave before the timeout
        err = f"sea-vc: timeout after {cfg['reach_timeout']} s"
    if not answers:
        why = err or "sea-vc: " + (se.strip().splitlines() or ["no reach lines"])[-1]
        return [], [(t, "error", why) for t in sorted(todo)], why
    sites = _sites(cfg["sea_run"], generic)
    bases = _placement(place)
    want = {}  # witness file -> the checks still to reach that it is for
    for tid in todo:
        ans, rest = answers.get(tid, ("missing", ""))
        m = re.search(r"\bwitness=(\S+)", rest)
        if ans == "reachable" and m:
            want.setdefault(m.group(1), []).append(tid)
    paths, notes = [], {}
    for k, (wpath, for_ids) in enumerate(sorted(want.items())):
        dst = vdir / f"vc-{k}.txt"
        dropped, missed = translate(cfg["sea_run"], generic, sites, bases,
                                    Path(wpath).read_text(), dst)
        rc, so, _ = _run([cfg["sea_run"], "--missing=zero", f"--input-file={dst}",
                          "--reach-targets", str(generic)], 300)
        got = reached(so)
        note = ""
        if dropped:
            note += f" dropped-sites={','.join(map(str, dropped))}"
        if missed:
            note += f" untranslated-cells={len(missed)}"
        for t in for_ids:
            notes[t] = ("input" if t in got else "no-input") + note
        if got & todo - have:
            paths.append(dst)
            have = have | got
    rows = []
    for tid in sorted(todo):
        ans = answers.get(tid, ("missing", ""))[0]
        note = notes.get(tid, "no-witness" if ans == "reachable" else "")
        if tid in have and not note.startswith("input"):
            note = "input (of another check)"
        if ans == "missing" and err:
            ans = "timeout"
        rows.append((tid, ans, note))
    return paths, rows, err
