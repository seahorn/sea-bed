-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Parse
import SeaBed.Deep.Check
import SeaBed.Deep.Passive

/-!
# `sea-bed-run`: run a sea program by its denotation

    sea-bed-run [--trace | --check | --passive] [--loop-fuel=<n>] <input.mlir>

Reads a module in MLIR's generic form (`sea-opt --mlir-print-op-generic`)
with one `sea.program`, resolves and checks it (`SeaBed.Deep.Check`),
and runs its denotation (`SeaBed.Deep.Denote`), compiled, on the
all-zero oracle and on the sea-run input files named by the environment
variable `SEA_BED_INPUTS` (one path per line; `SeaBed.Deep.Inputs`).

The output is what the file of `sea-bed-gen` prints when Lean
elaborates it, so a conformance driver reads either:

* without `--trace`: `status: <word> (<outcome>)` for the zero oracle,
  then `input <path> status: ...` per input file (`Sea.report`,
  `Sea.reportInputs`);
* with `--trace`: per run, `trace: zero` or `trace: <path>`, then the
  `value:` lines, `status:` and `at:` (`Sea.reportTraces`).

With `--passive` it also builds the program's passive form
(`SeaBed.Deep.Passive`) and runs it on the same oracles: the `status:`
lines are the passive form's outcomes, and each run whose outcome differs
from the evaluator's (`Prog.run`) adds a line
`passive-mismatch <run> run: <outcome> passive: <outcome>`, where `<run>`
is `zero` or the input path. A last line
`passive: runs <n> mismatches <m>` counts them.

Floats are bits (`SeaBed.Shallow.Float`): a program that moves float
values (`sea.const`, `sea.select`, `sea.bitcast`, block arguments, loads
and stores through a bitcast) runs as any other. The `sea.fp` ops are
uninterpreted, a parameter of the semantics, so a program with one is
refused after the check, with a line per op (`run: unsupported`).

With `--check` it only resolves and checks the program, and prints
`run: ok blocks=<n>`. `bench/conform/run.py --engine deep` does not use
it: one call without it parses, checks and runs, and its exit code
tells a parse error or an unsupported program from a run.

A program with `sea.loop` runs with every loop cut after `--loop-fuel`
iterations per entry (`Prog.runAt`; every `sea.box.all` is also cut after
`--loop-fuel` indices; default 1000000, sea-run's default
`--max-steps`): a loop that runs out of fuel ends the run `blocked`
(`Sea.loop`), reported as `status: assume-blocked`, with `at:` the
`sea.loop.next` of its last iteration in a trace. Every iteration takes
sea-run at least one step, so a run that sea-run completes within
`--max-steps` steps is not cut at a loop fuel of at least that many. A
nest of loops may run the product of their fuels. `--passive` refuses a
program with a loop: the passive form covers loop-free programs.

It exits with 0 after the runs, with 1 on a parse error or a bad option,
and with 2, after a line `run: unsupported` and one line per problem,
when the program is outside the slice.
-/

open SeaBed SeaBed.Deep

/-- The status line of an outcome, as `Sea.report` prints it. -/
def statusOf : Except Outcome Unit → String
  | .ok _ => "status: halted"
  | .error e => s!"status: {e.seaRunStatus} ({reprStr e})"

/-- The report of one plain run, as `Sea.report` prints it. -/
def plainReport (p : Prog) (lf : Nat) (o : Oracle) : String :=
  statusOf ((p.runAt lf o .empty).map (·.1))

/-- Print one traced run, as `Sea.reportTrace` prints it. -/
def printTrace (out : IO.FS.Stream) (p : Prog) (lf : Nat) (o : Oracle) : IO Unit := do
  let (r, log) := p.runTrAt lf o .empty {}
  for v in log.values do
    out.putStr "value: "
    out.putStrLn v
  match r with
  | .ok _ => out.putStrLn "status: halted"
  | .error e => out.putStrLn s!"status: {e.seaRunStatus} ({reprStr e})"
  out.putStrLn s!"at: {log.last}"

/-- Run the passive form `pp` of `p` on `o`, print its status line (after
`pre`), and a `passive-mismatch` line if the evaluator ends otherwise.
Returns whether they agree. -/
def passiveRun (out : IO.FS.Stream) (p : Prog) (pp : PassiveProg) (key pre : String)
    (o : Oracle) : IO Bool := do
  let r := (p.run o .empty).map (·.1)
  let q := pp.outcome o .empty
  out.putStrLn (pre ++ statusOf q)
  let same := match r, q with
    | .ok (), .ok () => true
    | .error a, .error b => decide (a = b)
    | _, _ => false
  unless same do
    out.putStrLn s!"passive-mismatch {key} run: {statusOf r} passive: {statusOf q}"
  return same

/-- The loop fuel of the options `--loop-fuel=<n>` (the last one), 1000000
without one; none for a value that is not a number. -/
def loopFuelOf (args : List String) : Option Nat :=
  args.foldl (init := some 1000000) fun acc a =>
    if a.startsWith "--loop-fuel=" then acc.bind fun _ => (a.drop 12).toString.toNat?
    else acc

def main (args : List String) : IO UInt32 := do
  let trace := args.contains "--trace"
  let checkOnly := args.contains "--check"
  let passive := args.contains "--passive"
  let usage := "usage: sea-bed-run [--trace | --check | --passive] [--loop-fuel=<n>] <input.mlir>"
  let some lf := loopFuelOf args
    | IO.eprintln usage; return 1
  let args := args.filter (fun a => a != "--trace" && a != "--check" && a != "--passive"
    && !a.startsWith "--loop-fuel=")
  let [inp] := args
    | IO.eprintln usage; return 1
  if passive && (trace || checkOnly) then
    IO.eprintln usage; return 1
  let text ← IO.FS.readFile inp
  let ps ← match parsePrograms text with
    | .error e => IO.println s!"run: parse-error {e}"; return 1
    | .ok ps => pure ps
  let some prog := ps[0]?
    | IO.println "run: parse-error no sea.program"; return 1
  if ps.size > 1 then
    IO.println s!"run: unsupported\n  {ps.size} programs in one module"
    return 2
  let r := checkProgram prog
  let some p := r.prog
    | IO.println "run: unsupported"
      let mut counts : Std.HashMap String Nat := {}
      for m in r.problems do counts := counts.insert m (counts.getD m 0 + 1)
      for (m, k) in counts.toList do
        IO.println (s!"  {m}" ++ (if k > 1 then s!" (x{k})" else ""))
      return 2
  if checkOnly then
    IO.println s!"run: ok blocks={r.blocks}"
    return 0
  let fps := p.fpOpNames
  unless fps.isEmpty do
    IO.println "run: unsupported"
    for n in fps do
      IO.println s!"  {n}: the sea.fp ops are uninterpreted in sea-bed (a parameter of the \
        semantics, Oracle.fp); sea-bed-run runs programs that only move float bits"
    return 2
  let out ← IO.getStdout
  let inputs := ((← IO.getEnv "SEA_BED_INPUTS").getD "").splitOn "\n"
    |>.filter (!·.trimAscii.isEmpty)
  if passive then
    if p.blocks.any (·.term matches .loop ..) then
      IO.println "run: unsupported\n  a sea.loop (the passive form covers loop-free programs)"
      return 2
    if p.blocks.any (!·.loopFree) then
      IO.println "run: unsupported\n  a sea.box.all (the passive form covers programs whose run does not depend on the loop fuel)"
      return 2
    let pp := passivize p
    let mut runs := 1
    let mut bad := if ← passiveRun out p pp "zero" "" Oracle.zero then 0 else 1
    for path in inputs do
      let text ← IO.FS.readFile path
      match Inputs.parse text with
      | .error e => out.putStrLn s!"input {path} error: {e}"
      | .ok i =>
        runs := runs + 1
        unless ← passiveRun out p pp path s!"input {path} " (Oracle.ofInputs i) do
          bad := bad + 1
    out.putStrLn s!"passive: runs {runs} mismatches {bad}"
    out.flush
    return 0
  if trace then
    out.putStrLn "trace: zero"
    printTrace out p lf Oracle.zero
  else
    out.putStrLn (plainReport p lf Oracle.zero)
  for path in inputs do
    let text ← IO.FS.readFile path
    match Inputs.parse text with
    | .error e =>
      if trace then out.putStrLn s!"trace: {path}\ninput error: {e}"
      else out.putStrLn s!"input {path} error: {e}"
    | .ok i =>
      let o := Oracle.ofInputs i
      if trace then
        out.putStrLn s!"trace: {path}"
        printTrace out p lf o
      else
        out.putStrLn s!"input {path} {plainReport p lf o}"
  out.flush
  return 0
