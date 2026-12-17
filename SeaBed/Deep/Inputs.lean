-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Monad
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Oracles from sea-run input files

sea-run takes the values of a run's nondeterministic choices as inputs,
one per line of an input file (`--input-file`; the corpus files of
`sea-run --fuzz`): `<site>=<v>` for `sea.nondet [site]`, and
`<site>@<obj>+<off>=<v>` for the cell at offset `off` of object `obj` in
the memory of `sea.mem.nondet [site]` or `sea.memhavoc [site]`. `obj` is
sea-run's name for the object: `stack.<site>`, `heap.<site>`,
`nondet.<site>`, a second and later object of the same op `#n` after
it, `global.<name>`, `func.<name>`, and `null` for the null object, whose
cells a shadow memory may hold. The offset is read as LLVM reads a
number at radix 0 (`0x` hexadecimal, a leading `0` octal). Lines starting
with `#` are comments.

A key may name a context after the site: `7@[3,0]=5`, `2@[1]@stack.1+0=5`
hold in that context only (iteration 0 of the inner loop in iteration 3
of the outer one), and `7@[]=5` in the empty context only. An entry `*`
is the summary entry (`CtxEntry.summary`, sea-mlir's summary context of
a summarized loop, PureLoops.md D6): `7@[3,*]=5` holds at
`[.iter 3, .summary]`. A key without
a context holds in every context; a key with the context read wins over
it. A key (site, context, cell) given twice is an error
(`interp.input-duplicate`), unless both lines are records of a saved run.

A saved run (`sea-run --trace` output) is an input file too: its
`nondet:` and `memread:` lines give the values they record (fields
`site=`, `ctx=`, `addr=`, `value=`; without `ctx=` the key holds in every
context, and among records the later wins), and its other `key: ...`
lines are skipped.

`Oracle.ofInputs` turns such a file into an `Oracle`, with 0 for every
site and cell the file does not give, as sea-run's `--missing=zero`.
`Sea.reportInputs` runs a program on the files named by the environment
variable `SEA_BED_INPUTS`; a generated program calls it from its last
`#eval`, so a conformance driver can compare the Lean outcome with
sea-run's on the same inputs without generating the file again.

Two differences with sea-run remain: a value is read when the file is
read, not when the run reads it, so an unreadable value is an error even
if no run reads it; and a value too wide for its site is truncated, where
sea-run stops with an error. A cell keyed by a bare address (sea-run's key
of a placed program) is not supported.
-/

namespace SeaBed

deriving instance Hashable for ObjKind
deriving instance Hashable for ObjId
deriving instance Hashable for CtxEntry

/-- Read sea-run's name of an object (`stack.3`, `heap.2#2`,
`global.g`, ..., and `null`, the object of the null pointer, whose cells
a shadow memory may hold). -/
def ObjId.ofSeaRun (s : String) : Option ObjId :=
  if s == "null" then some .null else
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

/-- sea-run's reading of a number with LLVM's `getAsInteger` at radix 0:
`0x` / `0X` hexadecimal, `0b` / `0B` binary, `0o` or a leading `0`
followed by a digit octal, decimal otherwise. Used for the offset of a
cell key. -/
def parseAutoRadix (s : String) : Option Nat :=
  let cs := s.toList
  let (radix, ds) : Nat × List Char := match cs with
    | '0' :: c :: rest =>
      if c == 'x' || c == 'X' then (16, rest)
      else if c == 'b' || c == 'B' then (2, rest)
      else if c == 'o' then (8, rest)
      else if c.isDigit then (8, c :: rest)
      else (10, cs)
    | _ => (10, cs)
  if ds.isEmpty then none else
  ds.foldl (init := some 0) fun acc c =>
    acc.bind fun a =>
      let d := if c.isDigit then some (c.toNat - '0'.toNat)
        else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat + 10)
        else if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat + 10)
        else none
      d.bind fun d => if d < radix then some (radix * a + d) else none

/-- A decimal number of digits only (LLVM's `getAsInteger(10, ...)`). -/
def parseDecimal (s : String) : Option Nat :=
  if !s.isEmpty && s.all Char.isDigit then s.toNat? else none

/-- A context as sea-run writes it: `[]`, `[3]`, `[3,0]`, `[3,*]`, the
entries outermost first: iteration indices, and `*` for the summary
entry (sea-mlir's `parseCtxText`). -/
def parseCtx (s : String) : Option Ctx :=
  if !(s.startsWith "[" && s.endsWith "]") || s.length < 2 then none else
  let body := ((s.drop 1).dropEnd 1).toString
  if body.trimAscii.isEmpty then some [] else
  (body.splitOn ",").foldr (init := some []) fun p acc =>
    acc.bind fun l =>
      let p := p.trimAscii.toString
      if p == "*" then some (.summary :: l) else (parseDecimal p).map (.iter · :: l)

/-- The key of an input: a site, the context it holds in (`none`: every
context, the key written without one), and for a memory cell its object
and offset. -/
structure InputKey where
  site : Nat
  ctx : Option Ctx
  cell : Option (ObjId × Nat)
  deriving BEq, Hashable

/-- The inputs of one file. `scalars` and `cells` map a site, a context
(`none` for every context) and a cell to the value. `handWritten` holds
the keys given by a line that is not a record of a saved run, for the
duplicate check. -/
structure Inputs where
  scalars : Std.HashMap (Nat × Option Ctx) Int := {}
  cells : Std.HashMap (Nat × Option Ctx × ObjId × Nat) Int := {}
  handWritten : Std.HashSet InputKey := {}

/-- Add one input. A key given twice is an error
(`interp.input-duplicate`), unless both lines are records of a saved run;
then the later one wins, as in sea-run. -/
def Inputs.add (r : Inputs) (k : InputKey) (v : Int) (record : Bool) (line : String) :
    Except String Inputs := do
  let present := match k.cell with
    | none => r.scalars.contains (k.site, k.ctx)
    | some (o, off) => r.cells.contains (k.site, k.ctx, o, off)
  if present && (!record || r.handWritten.contains k) then
    throw s!"interp.input-duplicate: a second value for the key of '{line}' (one value per site, context and cell)"
  let r := if record then r else { r with handWritten := r.handWritten.insert k }
  return match k.cell with
    | none => { r with scalars := r.scalars.insert (k.site, k.ctx) v }
    | some (o, off) => { r with cells := r.cells.insert (k.site, k.ctx, o, off) v }

/-- A cell as sea-run keys it: `<obj>+<offset>`, the offset read with
`parseAutoRadix`. An address without an object (sea-run's key of a cell
of a placed program) is not supported. -/
def parseCellKey (addr : String) : Option (ObjId × Nat) := do
  let parts := addr.splitOn "+"
  guard (parts.length ≥ 2)
  let off ← parseAutoRadix (parts.getLast?.getD "")
  let obj ← ObjId.ofSeaRun ("+".intercalate parts.dropLast)
  return (obj, off)

/-- Parse an input line (`--input` syntax): `<site>=<v>`,
`<site>@<obj>+<off>=<v>`, each with an optional context after the site:
`<site>@[3,0]=<v>`, `<site>@[3,0]@<obj>+<off>=<v>`. -/
def parseAssignment (l : String) : Except String (InputKey × Int) := do
  let (key, value) ← match l.splitOn "=" with
    | k :: v :: more => pure (k, "=".intercalate (v :: more))
    | _ => throw s!"input line not understood: {l}"
  let some v := parseInputValue value | throw s!"input value not understood: {l}"
  let (siteText, addrText) := match key.splitOn "@" with
    | [s] => (s, none)
    | s :: rest => (s, some ("@".intercalate rest))
    | [] => (key, none)
  let some site := parseDecimal siteText | throw s!"input site not understood: {l}"
  let (ctx, addr) ← match addrText with
    | none => pure (none, none)
    | some a =>
      if a.startsWith "[" then
        match a.splitOn "]" with
        | c :: rest@(_ :: _) =>
          let rest := "]".intercalate rest
          let some ctx := parseCtx (c ++ "]") | throw s!"input context not understood: {l}"
          if rest.isEmpty then pure (some ctx, none)
          else if rest.startsWith "@" then pure (some ctx, some (rest.drop 1).toString)
          else throw s!"input context not understood: {l}"
        | _ => throw s!"input context not understood: {l}"
      else pure (none, some a)
  match addr with
  | none => return ({ site, ctx, cell := none }, v)
  | some a =>
    let some cell := parseCellKey a | throw s!"input cell not understood: {l}"
    return ({ site, ctx, cell := some cell }, v)

/-- The `k=v` fields of a record line. -/
def recordFields (rest : String) : List (String × String) :=
  (rest.splitOn " ").filterMap fun t =>
    match t.splitOn "=" with
    | k :: v :: more => if v.isEmpty && more.isEmpty then none else some (k, "=".intercalate (v :: more))
    | _ => none

/-- Parse an input file; an unreadable line is an error.

The file is sea-run's `--input-file`: lines of the `--input` syntax
(`parseAssignment`), `#` comments, and the lines of a saved run
(`sea-run --trace` output): its `nondet:` and `memread:` records give
inputs (fields `site=`, `ctx=`, `addr=`, `value=`; a record without
`ctx=` holds in every context), and its other `key: ...` lines are
skipped. -/
def Inputs.parse (text : String) : Except String Inputs := do
  let mut r : Inputs := {}
  for line in text.splitOn "\n" do
    let l := line.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then continue
    let (head, rest) := match l.splitOn ": " with
      | [_] => (l, "")
      | h :: more => (h, ": ".intercalate more)
      | [] => (l, "")
    let isRecord := head != l && !head.contains '=' && !head.contains ' '
    if !isRecord then
      let (k, v) ← parseAssignment l
      r ← r.add k v false l
      continue
    if head != "nondet" && head != "memread" then continue
    let f := recordFields rest
    let bad : String := s!"bad record line: {l}"
    let some site := (f.lookup "site").bind parseDecimal | throw bad
    let some v := (f.lookup "value").bind parseInputValue | throw bad
    let ctx ← match f.lookup "ctx" with
      | none => pure none
      | some c => match parseCtx c with
        | some c => pure (some c)
        | none => throw bad
    let cell ← if head == "memread" then
        match (f.lookup "addr").bind parseCellKey with
        | some c => pure (some c)
        | none => throw bad
      else pure none
    r ← r.add { site, ctx, cell } v true l
  return r

/-- The oracle of a set of inputs, as sea-run's `--missing=zero`: the
value of a key at the context read, else of the key without a context,
else 0. A cell key gives the byte of a byte memory (`cellAt`) and the
cell of a memory of wider cells (`wcellAt`) alike, at the width read.
The `sea.fp` ops read `FPInterp.zero` (sea-bed-run refuses a program with
one). -/
def Oracle.ofInputs (i : Inputs) : Oracle where
  scalarAt c s w :=
    let v := (i.scalars.get? (s, some c)).orElse fun _ => i.scalars.get? (s, none)
    BitVec.ofInt w (v.getD 0)
  cellAt c s o x :=
    let k := x.toNat
    let v := (i.cells.get? (s, some c, o, k)).orElse fun _ => i.cells.get? (s, none, o, k)
    BitVec.ofInt 8 (v.getD 0)
  wcellAt c s w o x :=
    let v := (i.cells.get? (s, some c, o, x)).orElse fun _ => i.cells.get? (s, none, o, x)
    BitVec.ofInt w (v.getD 0)
  fp := .zero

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
