-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Parse
import SeaBed.Deep.Gen
import SeaBed.Deep.Check
import SeaBed.Deep.PassivePrint

/-!
# `sea-bed-gen`: sea MLIR (generic form) to shallow Lean

    sea-bed-gen [--trace] [--split N] [--tail-closure] [--loop-fuel=<n>] <input.mlir> <output.lean> [<module-name>]
    sea-bed-gen --passive <input.mlir> <output.lean> [<module-name>]

Reads a module in MLIR's generic form (`sea-opt --mlir-print-op-generic`)
with one `sea.program`, and writes the program as a Lean file over the
shallow embedding (see `SeaBed.Deep.Gen`). The definitions go in the
namespace `SeaBed.Gen.<module-name>`; the default module name is the
input's file name without its extension.

With `--trace`, the file prints the run's values in the format of
`sea-run --trace` (`SeaBed.Deep.Trace`); without it, the file is the
plain shallow program.

With `--split N`, a block of more than `N` statements is written as a
chain of defs of at most `N` statements each (`SeaBed.Deep.splitBlock`),
which bounds the time Lean takes per def; `--split 0` splits nothing.
The default is `defaultSplit`.

With `--tail-closure`, a def that ends in a call builds the call first,
as a closure of the values it passes on (`SeaBed.Deep.genProgram`,
`tailClosure`): the same program, which Lean compiles much faster when
a block passes many values on to its successors. The default is off.

A program with `sea.loop` or `sea.box.all` gives defs that take the loop fuel first
(`Sea.loop fuel`); the file's last `#eval`s run them with the fuel of
`--loop-fuel` (default 1000000, sea-run's default `--max-steps`; see
`sea-bed-run`).

With `--passive`, it resolves and checks the program
(`SeaBed.Deep.Check`), builds its passive form (`passivize`) and writes
it as one `sea_passive SeaBed.Gen.<module-name>` command
(`SeaBed.Deep.PassivePrint`), which `SeaBed.Deep.PassiveElab`
elaborates; it prints `gen: ok passive blocks=<n>` or `gen: unsupported`
and the reason; a program with a `sea.loop` is unsupported there.
`--passive` with `--trace`, `--split`, `--tail-closure` or `--loop-fuel`
is a usage error.

It prints one line, `gen: ok blocks=<n> joins=<n>`, or
`gen: unsupported` followed by one line per problem; then it exits with
0 or 2. A parse error exits with 1.
-/

open SeaBed.Deep

/-- A Lean identifier for a module name: characters outside
`[A-Za-z0-9_]` become `_`, and the result is quoted with `«»`. -/
def modIdent (s : String) : String :=
  "«" ++ String.map (fun c => if c.isAlphanum || c == '_' then c else '_') s ++ "»"

/-- The default of `--split`. -/
def defaultSplit : Nat := 0

/-- The value of `--split N` and the other arguments, or an error. -/
def splitArg : List String → Except String (Option Nat × List String)
  | [] => .ok (none, [])
  | "--split" :: n :: rest => match n.toNat? with
    | some k => do let (k', r) ← splitArg rest; return (k'.orElse fun _ => some k, r)
    | none => .error s!"--split expects a number, got {n}"
  | ["--split"] => .error "--split expects a number"
  | a :: rest => do let (k, r) ← splitArg rest; return (k, a :: r)

/-- The command line. -/
def usage : String :=
  "usage: sea-bed-gen [--trace] [--split N] [--tail-closure] [--loop-fuel=<n>] [--passive] <input.mlir> <output.lean> [<module-name>]"

/-- `sea-bed-gen --passive`: the passive form of the program as text. -/
def mainPassive (p : SeaBed.Deep.Program) (out name : String) : IO UInt32 := do
  let r := checkProgram p
  let some core := r.prog
    | IO.println "gen: unsupported"
      for m in r.problems.toList.eraseDups do IO.println s!"  {m}"
      return 2
  if core.blocks.any (·.term matches .loop ..) then
    IO.println "gen: unsupported\n  passive: a sea.loop (the passive form covers loop-free programs)"
    return 2
  if core.blocks.any (!·.loopFree) then
    IO.println "gen: unsupported\n  passive: a sea.box.all (the passive form covers programs whose run does not depend on the loop fuel)"
    return 2
  if core.blocks.any (·.body.any fun | .eff _ op _ _ _ => op.ownCtx | _ => false) then
    IO.println "gen: unsupported\n  passive: a site with a ctx attribute (the passive printer covers sites read at the run's context)"
    return 2
  let pp := passivize core
  match SeaBed.Deep.PassivePrint.passiveFile pp s!"SeaBed.Gen.{modIdent name}" with
  | .ok src =>
    IO.FS.writeFile out src
    IO.println s!"gen: ok passive blocks={pp.blocks.size}"
    return 0
  | .error e =>
    IO.println s!"gen: unsupported\n  passive: {e}"
    return 2

def main (args : List String) : IO UInt32 := do
  let passive := args.contains "--passive"
  let args := args.filter (· != "--passive")
  let trace := args.contains "--trace"
  let args := args.filter (· != "--trace")
  let tailClosure := args.contains "--tail-closure"
  let args := args.filter (· != "--tail-closure")
  let (split?, args) ← match splitArg args with
    | .ok (k, r) => pure (k, r)
    | .error e => do IO.eprintln s!"sea-bed-gen: {e}"; return 1
  let split := split?.getD defaultSplit
  if args.contains "--loop-fuel" then
    IO.eprintln usage
    return 1
  let fuelArg := args.find? (·.startsWith "--loop-fuel=")
  let args := args.filter (!·.startsWith "--loop-fuel=")
  let some loopFuel := (fuelArg.map fun a => (a.drop 12).toString.toNat?).getD (some 1000000)
    | IO.eprintln "sea-bed-gen: --loop-fuel expects a number"; return 1
  if passive && (trace || tailClosure || split?.isSome || fuelArg.isSome) then
    IO.eprintln "sea-bed-gen: --passive does not take --trace, --split, --tail-closure or --loop-fuel"
    return 1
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
      if passive then return ← mainPassive p out name
      let r := genProgram p (modIdent name) trace split tailClosure loopFuel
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
    IO.eprintln usage
    return 1
