import SeaBed.Deep.Parse
import SeaBed.Deep.Gen

/-!
# `sea-bed-gen`: sea MLIR (generic form) to shallow Lean

    sea-bed-gen [--trace] <input.mlir> <output.lean> [<module-name>]

Reads a module in MLIR's generic form (`sea-opt --mlir-print-op-generic`)
with one `sea.program`, and writes the program as a Lean file over the
shallow embedding (see `SeaBed.Deep.Gen`). The definitions go in the
namespace `SeaBed.Gen.<module-name>`; the default module name is the
input's file name without its extension.

With `--trace`, the file prints the run's values in the format of
`sea-run --trace` (`SeaBed.Deep.Trace`); without it, the file is the
plain shallow program.

It prints one line, `gen: ok blocks=<n> joins=<n>`, or
`gen: unsupported` followed by one line per problem; then it exits with
0 or 2. A parse error exits with 1.
-/

open SeaBed.Deep

/-- A Lean identifier for a module name: characters outside
`[A-Za-z0-9_]` become `_`, and the result is quoted with `«»`. -/
def modIdent (s : String) : String :=
  "«" ++ String.map (fun c => if c.isAlphanum || c == '_' then c else '_') s ++ "»"

def main (args : List String) : IO UInt32 := do
  let trace := args.contains "--trace"
  let args := args.filter (· != "--trace")
  match args with
  | inp :: out :: rest =>
    let stem := (System.FilePath.mk inp).fileStem.getD "program"
    let name := rest.head?.getD stem
    let text ← IO.FS.readFile inp
    match parsePrograms text with
    | .error e =>
      IO.println s!"gen: parse-error {e}"
      return 1
    | .ok ps =>
      let some p := ps[0]?
        | IO.println "gen: parse-error no sea.program"; return 1
      if ps.size > 1 then
        IO.println s!"gen: unsupported\n  {ps.size} programs in one module"
        return 2
      let r := genProgram p (modIdent name) trace
      match r.source with
      | some src =>
        IO.FS.writeFile out src
        IO.println s!"gen: ok blocks={r.blocks} joins={r.joins}"
        return 0
      | none =>
        IO.println "gen: unsupported"
        -- one line per distinct problem, with its count
        let mut counts : Std.HashMap String Nat := {}
        for m in r.problems do counts := counts.insert m (counts.getD m 0 + 1)
        for (m, k) in counts.toList do
          IO.println (s!"  {m}" ++ (if k > 1 then s!" (x{k})" else ""))
        return 2
  | _ =>
    IO.eprintln "usage: sea-bed-gen [--trace] <input.mlir> <output.lean> [<module-name>]"
    return 1
