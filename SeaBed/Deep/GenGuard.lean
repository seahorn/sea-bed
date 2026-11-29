-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Lean.Elab.Command
import Lean.Elab.Eval
import SeaBed.Deep.Parse
import SeaBed.Deep.Gen

/-!
# `#guard_generated`: a copy of generated defs is the generator's output

A file that states theorems about the shallow program `sea-bed-gen`
writes for a sea program (`SeaBed.Examples.Deep`, `SeaBed.Tests.DeepOps`)
keeps a copy of the generated defs, so that the reader sees them. The
command

    #guard_generated text in GenX

checks that copy: the lines of the current file strictly between
`namespace GenX` and `end GenX` are, up to leading and trailing blank
lines, the defs that `genProgram` writes for the program `text` (a
`String` term), that is the lines of the generated file strictly between
its `open` line and the comment before its first `#eval`. It fails at
elaboration otherwise, and prints the generator's text.
-/

namespace SeaBed.Deep

/-- The lines of `text` strictly between the first line equal to `start`
and the next line after it equal to `stop`. -/
def linesBetween (text start stop : String) : Option String :=
  let ls := text.splitOn "\n"
  match ls.idxOf? start with
  | none => none
  | some i =>
    let rest := ls.drop (i + 1)
    match rest.idxOf? stop with
    | none => none
    | some j => some ("\n".intercalate (rest.take j))

/-- The defs of the plain (untraced, unsplit) generated file of the one
program of `text`. -/
def generatedDefs (text : String) : Except String String := do
  let ps ← parsePrograms text
  let some p := ps[0]? | throw "no sea.program"
  let r := genProgram p "X"
  let some src := r.source | throw s!"not generated: {r.problems}"
  let some d := linesBetween src "open SeaBed Std.WP Lean.Order"
      "-- The run on the all-zero oracle (sea-run's `--missing=zero`)."
    | throw "the generated file does not have the expected layout"
  return d

open Lean Elab Command in
/-- `#guard_generated text in GenX`: the lines between `namespace GenX`
and `end GenX` in this file are the generator's defs for `text`. -/
elab "#guard_generated " t:term " in " ns:ident : command => do
  let text ← liftTermElabM do
    unsafe Term.evalTerm String (mkConst ``String) t
  let src := (← getFileMap).source
  let n := ns.getId.toString
  let some copy := linesBetween src s!"namespace {n}" s!"end {n}"
    | throwError "#guard_generated: no lines `namespace {n}` and `end {n}` in this file"
  match generatedDefs text with
  | .error e => throwError "#guard_generated: {e}"
  | .ok gen =>
    unless copy.trimAscii == gen.trimAscii do
      throwError "#guard_generated: namespace {n} is not the generator's output, which is:\n{gen}"

end SeaBed.Deep
