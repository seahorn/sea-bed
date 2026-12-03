-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Monad

/-!
# Oracles from sea-run input files

sea-run takes the values of a run's nondeterministic choices as inputs,
one per line of an input file (`--input-file`; the corpus files of
`sea-run --fuzz`): `<site>=<v>` for `sea.nondet [site]`, and
`<site>@<obj>+<off>=<v>` for the cell at offset `off` of object `obj` in
the memory of `sea.mem.nondet [site]` or `sea.memhavoc [site]`. `obj` is
sea-run's name for the object: `stack.<site>`, `heap.<site>`,
`nondet.<site>`, a second and later object of the same op `#n` after
it, `global.<name>`, `func.<name>`. Lines starting with `#` are comments.

`Oracle.ofInputs` turns such a file into an `Oracle`, with 0 for every
site and cell the file does not give, as sea-run's `--missing=zero`.
`Sea.reportInputs` runs a program on the files named by the environment
variable `SEA_BED_INPUTS`; a generated program calls it from its last
`#eval`, so a conformance driver can compare the Lean outcome with
sea-run's on the same inputs without generating the file again.
-/

namespace SeaBed

/-- Read sea-run's name of an object (`stack.3`, `heap.2#2`,
`global.g`, ...). -/
def ObjId.ofSeaRun (s : String) : Option ObjId :=
  match s.splitOn "." with
  | [] | [_] => none
  | kind :: rest =>
    let body := ".".intercalate rest
    let (siteText, n) := match body.splitOn "#" with
      | [a, b] => (a, b.toNat?.getD 1)
      | _ => (body, 1)
    match kind with
    | "stack" => siteText.toNat?.map (ObjId.mk .stack · n)
    | "heap" => siteText.toNat?.map (ObjId.mk .heap · n)
    | "nondet" => siteText.toNat?.map (ObjId.mk .nondet · n)
    | "global" => some (.global body)
    | "func" => some (.func body)
    | _ => none

/-- A value as sea-run writes it: decimal, negative decimal, or `0x` hex. -/
def parseInputValue (s : String) : Option Int :=
  let s := s.trimAscii.toString
  let (neg, s) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
  let v : Option Nat :=
    if s.startsWith "0x" || s.startsWith "0X" then
      (s.drop 2).toString.foldl (init := some 0) fun acc c =>
        acc.bind fun a =>
          if c.isDigit then some (16 * a + (c.toNat - '0'.toNat))
          else if 'a' ≤ c && c ≤ 'f' then some (16 * a + (c.toNat - 'a'.toNat + 10))
          else if 'A' ≤ c && c ≤ 'F' then some (16 * a + (c.toNat - 'A'.toNat + 10))
          else none
    else s.toNat?
  v.map fun n => if neg then -(n : Int) else n

/-- The inputs of one file: scalar values by site, cell values by site,
object and offset. -/
structure Inputs where
  scalars : List (Nat × Int) := []
  cells : List ((Nat × ObjId × Nat) × Int) := []

/-- Parse an input file; an unreadable line is an error. -/
def Inputs.parse (text : String) : Except String Inputs := do
  let mut r : Inputs := {}
  for line in text.splitOn "\n" do
    let l := line.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then continue
    let some (lhs, rhs) := (match l.splitOn "=" with
        | [a, b] => some (a, b) | _ => none)
      | throw s!"input line not understood: {l}"
    let some v := parseInputValue rhs | throw s!"input value not understood: {l}"
    match lhs.splitOn "@" with
    | [site] =>
      let some s := site.toNat? | throw s!"input site not understood: {l}"
      r := { r with scalars := (s, v) :: r.scalars }
    | [site, addr] =>
      let some s := site.toNat? | throw s!"input site not understood: {l}"
      let parts := addr.splitOn "+"
      let some off := (parts.getLast?.bind String.toNat?) | throw s!"input offset not understood: {l}"
      let some obj := ObjId.ofSeaRun ("+".intercalate parts.dropLast)
        | throw s!"input object not understood: {l}"
      r := { r with cells := ((s, obj, off), v) :: r.cells }
    | _ => throw s!"input line not understood: {l}"
  return r

/-- The oracle of a set of inputs; 0 where none is given. A later line
for the same site wins, as in sea-run. The keys of a file have no context,
so they are the keys at context `[]`; every other context reads 0. -/
def Oracle.ofInputs (i : Inputs) : Oracle where
  scalarAt c s w := match c with
    | [] => BitVec.ofInt w ((i.scalars.lookup s).getD 0)
    | _ :: _ => 0#w
  cellAt c s o x := match c with
    | [] => BitVec.ofInt 8 ((i.cells.lookup (s, o, x.toNat)).getD 0)
    | _ :: _ => 0

/-- Run `x` on the input files listed in the environment variable
`SEA_BED_INPUTS` (paths separated by newlines) and print one line per
file: `input <path> status: <word> (<outcome>)`. Nothing is printed when
the variable is not set. -/
def Sea.reportInputs (x : Sea α) : IO Unit := do
  let some list ← IO.getEnv "SEA_BED_INPUTS" | return
  for path in list.splitOn "\n" do
    if path.trimAscii.isEmpty then continue
    let text ← IO.FS.readFile path
    match Inputs.parse text with
    | .error e => IO.println s!"input {path} error: {e}"
    | .ok i => IO.println s!"input {path} {Sea.report x (Oracle.ofInputs i)}"

end SeaBed
