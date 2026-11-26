import SeaBed.Deep.Parse
import SeaBed.Deep.Check

/-!
# `sea-bed-run`: run a sea program by its denotation

    sea-bed-run [--trace | --check] <input.mlir>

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

With `--check` it only resolves and checks the program, and prints
`run: ok blocks=<n>`. `bench/conform/run.py --engine deep` does not use
it: one call without it parses, checks and runs, and its exit code
tells a parse error or an unsupported program from a run.

It exits with 0 after the runs, with 1 on a parse error, and with 2,
after a line `run: unsupported` and one line per problem, when the
program is outside the slice.
-/

open SeaBed SeaBed.Deep

/-- The report of one plain run, as `Sea.report` prints it. -/
def plainReport (p : Prog) (o : Oracle) : String :=
  match p.run o .empty with
  | .ok _ => "status: halted"
  | .error e => s!"status: {e.seaRunStatus} ({reprStr e})"

/-- Print one traced run, as `Sea.reportTrace` prints it. -/
def printTrace (out : IO.FS.Stream) (p : Prog) (o : Oracle) : IO Unit := do
  let (r, log) := p.runTr o .empty {}
  for v in log.values do
    out.putStr "value: "
    out.putStrLn v
  match r with
  | .ok _ => out.putStrLn "status: halted"
  | .error e => out.putStrLn s!"status: {e.seaRunStatus} ({reprStr e})"
  out.putStrLn s!"at: {log.last}"

def main (args : List String) : IO UInt32 := do
  let trace := args.contains "--trace"
  let checkOnly := args.contains "--check"
  let args := args.filter (fun a => a != "--trace" && a != "--check")
  let [inp] := args
    | IO.eprintln "usage: sea-bed-run [--trace | --check] <input.mlir>"; return 1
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
  let out ← IO.getStdout
  let inputs := ((← IO.getEnv "SEA_BED_INPUTS").getD "").splitOn "\n"
    |>.filter (!·.trimAscii.isEmpty)
  if trace then
    out.putStrLn "trace: zero"
    printTrace out p Oracle.zero
  else
    out.putStrLn (plainReport p Oracle.zero)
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
        printTrace out p o
      else
        out.putStrLn s!"input {path} {plainReport p o}"
  out.flush
  return 0
