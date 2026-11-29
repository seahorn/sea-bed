-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.PassiveElab
import SeaBed.Deep.CertElab

/-!
# `sea-bed-elab`: elaborate a Lean file with the passive elaborator compiled

    lake env .lake/build/bin/sea-bed-elab <file.lean>

Runs Lean's frontend on the file, as `lake env lean <file.lean>` does,
in a process that has `SeaBed.Deep.PassiveElab` compiled in: the
`sea_passive` command then runs as native code instead of in Lean's
interpreter (the interpreter calls a compiled function when the process
has it, which `supportInterpreter` makes possible). The file must import
`SeaBed.Deep.PassiveElab` (or a module that imports it), as the files
of `sea-bed-gen --passive` do. Messages are printed as `lean` prints
them; the exit code is 0 when there is no error, 1 otherwise.
-/

open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let [file] := args
    | IO.eprintln "usage: sea-bed-elab <file.lean>"; return 1
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  match ← Elab.runFrontend input {} file `Main with
  | some _ => return 0
  | none => return 1
