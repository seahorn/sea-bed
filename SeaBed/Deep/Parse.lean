-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Syntax

/-!
# A parser for the MLIR generic form

Reads the output of `sea-opt --mlir-print-op-generic` into the AST of
`SeaBed.Deep.Syntax`. It is a hand-written recursive-descent parser over
the UTF-8 bytes of the input, with the position as its only state, so it
runs in time linear in the input (the vcc benchmarks reach about 400 KB).

It accepts the generic form of any dialect: an op is
`results = "name"(operands)[successors] <{properties}> (regions) {attributes} : type loc`,
and every part but the name, the operand list and the type is optional.
Attribute values and types it does not decode are kept as text
(`Attr.other`, `Ty.other`), so an unknown op or attribute is never a parse
error: deciding what to do with it is the generator's job. Line comments
(`// ...`) and locations (`loc(...)`) are skipped. The position of each
op's name and of each block argument is recorded (`Op.loc`,
`Block.argLocs`): it is the location MLIR gives them, which a value
trace needs to name them as `sea-run --trace` does.
-/

namespace SeaBed.Deep

/-- The parser's input: the UTF-8 bytes, and the offset of the first
byte of each line (computed once, so that a position becomes a line and
column by binary search). -/
structure Src where
  bytes : ByteArray
  lines : Array Nat

/-- The input `s` with its line table. -/
def Src.ofBytes (s : ByteArray) : Src := Id.run do
  let mut lines := #[0]
  for i in [0:s.size] do
    if s[i]! == 10 then lines := lines.push (i + 1)
  return ⟨s, lines⟩

/-- The line and column (both from 1) of byte offset `pos`. The column
counts bytes, as MLIR's locations do. -/
def Src.lineCol (s : Src) (pos : Nat) : Nat × Nat := Id.run do
  -- the last line start at or before `pos`: lines[lo] ≤ pos < lines[hi]
  let mut lo := 0
  let mut hi := s.lines.size
  while lo + 1 < hi do
    let mid := (lo + hi) / 2
    if s.lines[mid]! ≤ pos then lo := mid else hi := mid
  return (lo + 1, pos - s.lines[lo]! + 1)

/-- The parser monad: the input, the position, and an error. -/
abbrev P := ReaderT Src (EStateM String Nat)

namespace P

@[inline] def peek : P UInt8 := fun s pos =>
  .ok (if h : pos < s.bytes.size then s.bytes[pos] else 0) pos

@[inline] def peekAt (k : Nat) : P UInt8 := fun s pos =>
  .ok (if h : pos + k < s.bytes.size then s.bytes[pos + k] else 0) pos

@[inline] def advance (k : Nat := 1) : P Unit := fun _ pos => .ok () (pos + k)

@[inline] def atEnd : P Bool := fun s pos => .ok (pos ≥ s.bytes.size) pos

/-- The line and column of the current position. -/
def here : P (Nat × Nat) := fun s pos => .ok (s.lineCol pos) pos

def fail (msg : String) : P α := fun s pos =>
  let (l, c) := s.lineCol pos
  .error s!"{l}:{c}: {msg}" pos

@[inline] def isSpace (c : UInt8) : Bool := c == 32 || c == 10 || c == 9 || c == 13

/-- Skip white space and `//` comments. -/
partial def ws : P Unit := do
  let c ← peek
  if isSpace c then advance; ws
  else if c == 47 && (← peekAt 1) == 47 then
    skipLine; ws
where
  skipLine : P Unit := do
    let c ← peek
    if c == 0 && (← atEnd) then return
    advance
    if c != 10 then skipLine

/-- The text of bytes `[a, b)`. -/
def slice (a b : Nat) : P String := fun s pos =>
  .ok (String.fromUTF8! (s.bytes.extract a b)) pos

def getPos : P Nat := fun _ pos => .ok pos pos

/-- Consume the literal `lit` after white space, or fail. -/
def expect (lit : String) : P Unit := do
  ws
  let bs := lit.toUTF8
  for i in [0:bs.size] do
    if (← peekAt i) != bs[i]! then
      fail s!"expected `{lit}`"
  advance bs.size

/-- Consume the literal `lit` after white space if it is next. -/
def accept (lit : String) : P Bool := do
  ws
  let bs := lit.toUTF8
  for i in [0:bs.size] do
    if (← peekAt i) != bs[i]! then return false
  advance bs.size
  return true

@[inline] def isIdChar (c : UInt8) : Bool :=
  (c ≥ 48 && c ≤ 57) || (c ≥ 65 && c ≤ 90) || (c ≥ 97 && c ≤ 122) ||
  c == 95 || c == 36 || c == 46 || c == 45

/-- An identifier: letters, digits, `_ $ . -`. -/
partial def ident : P String := do
  let a ← getPos
  let rec go : P Unit := do
    if isIdChar (← peek) then advance; go
  go
  let b ← getPos
  if a == b then fail "expected an identifier"
  slice a b

/-- A string literal; the escapes `\"` and `\\` are kept as written
except for the quote itself. -/
partial def strLit : P String := do
  expect "\""
  let a ← getPos
  let rec go : P Unit := do
    let c ← peek
    if c == 0 && (← atEnd) then fail "unterminated string"
    else if c == 92 then advance 2; go
    else if c == 34 then pure ()
    else advance; go
  go
  let b ← getPos
  advance
  slice a b

/-- Skip balanced text from an opening bracket (`(`, `<`, `[` or `{`) to
its closing one, strings respected. The position must be at the opening
bracket. -/
partial def skipBalanced : P Unit := do
  let rec go (depth : Nat) : P Unit := do
    let c ← peek
    if c == 0 && (← atEnd) then fail "unbalanced brackets"
    if c == 34 then
      discard strLit; go depth
    else if c == 40 || c == 60 || c == 91 || c == 123 then
      advance; go (depth + 1)
    else if c == 41 || c == 62 || c == 93 || c == 125 then
      -- `->` inside a balanced type is not a closing bracket
      advance
      if depth > 1 then go (depth - 1)
    else if c == 45 && (← peekAt 1) == 62 then
      advance 2; go depth
    else
      advance; go depth
  go 0

/-- A natural number. -/
partial def nat : P Nat := do
  ws
  let a ← getPos
  let rec go (n : Nat) : P Nat := do
    let c ← peek
    if c ≥ 48 && c ≤ 57 then advance; go (10 * n + (c - 48).toNat) else pure n
  let n ← go 0
  if (← getPos) == a then fail "expected a number"
  return n

/-- An integer, possibly negative, decimal or `0x` hex. -/
partial def int : P Int := do
  ws
  let neg ← accept "-"
  ws
  let v ← if (← peek) == 48 && (← peekAt 1) == 120 then do
      advance 2
      let rec hex (n : Nat) : P Nat := do
        let c ← peek
        if c ≥ 48 && c ≤ 57 then advance; hex (16 * n + (c - 48).toNat)
        else if c ≥ 97 && c ≤ 102 then advance; hex (16 * n + (c - 87).toNat)
        else if c ≥ 65 && c ≤ 70 then advance; hex (16 * n + (c - 55).toNat)
        else pure n
      hex 0
    else nat
  return if neg then -(v : Int) else v

/-! ## Types -/

mutual
/-- A type. -/
partial def ty : P Ty := do
  ws
  let a ← getPos
  let c ← peek
  if c == 105 && (← peekAt 1) ≥ 48 && (← peekAt 1) ≤ 57 then
    advance
    return .int (← nat)
  if c == 33 then
    advance
    let name ← ident
    if name == "sea.ptr" then
      expect "<"; let w ← nat; expect ">"
      return .ptr w
    if name == "sea.key" then
      expect "<"; let w ← nat; expect ">"
      return .key w
    if name == "sea.mem" then
      expect "<"
      let i ← ty
      expect ","
      let cell ← ty
      let layout ← if (← accept ",") then do
          ws
          let la ← getPos
          let rec go : P Unit := do
            let c ← peek
            if c == 60 then skipBalanced; go
            else if c == 62 || (c == 0 && (← atEnd)) then pure ()
            else advance; go
          go
          slice la (← getPos)
        else pure ""
      expect ">"
      return .mem i cell layout.trimAscii.toString
    if name == "sea.struct" then
      expect "<"
      let mut fs := #[]
      if !(← accept ">") then
        fs := fs.push (← ty)
        while (← accept ",") do fs := fs.push (← ty)
        expect ">"
      return .struct fs
    if (← peek) == 60 then skipBalanced
    return .other (← slice a (← getPos))
  if c == 40 then
    -- a function type `(...) -> ...`, kept as text
    skipBalanced
    if (← accept "->") then discard ty
    return .other (← slice a (← getPos))
  let name ← ident
  if let some f := FpFormat.ofName? name then return .float f
  if (← peek) == 60 then skipBalanced
  return .other (← slice a (← getPos))
end

/-- A type list in parentheses, `(t, t)`, or a single type. -/
def tyList : P (Array Ty) := do
  if (← accept "(") then
    if (← accept ")") then return #[]
    let mut ts := #[← ty]
    while (← accept ",") do ts := ts.push (← ty)
    expect ")"
    return ts
  else return #[← ty]

/-! ## Attributes -/

/-- Run `x`; if it fails, return `none` at the position before it. -/
def tryP (x : P α) : P (Option α) := fun s pos =>
  match x s pos with
  | .ok a pos' => .ok (some a) pos'
  | .error _ _ => .ok none pos

/-- Move to byte offset `pos`. -/
def setPos (pos : Nat) : P Unit := fun _ _ => .ok () pos

/-- An element of a dense integer list: an integer, or `true` / `false`. -/
def denseInt : P Int := do
  ws
  if (← accept "true") then return 1
  if (← accept "false") then return 0
  let v ← int
  if (← peek) == 46 then fail "a float in a dense attribute"
  return v

/-- A (nested) list of a dense attribute, `[1, 2]` or `[[1, 2], [3, 4]]`:
its elements in row-major order and its shape (`#[2, 2]`), as MLIR infers
it. The sublists of a list must all have one shape, and a list does not
mix sublists and integers. -/
partial def denseList : P (Array Int × Array Nat) := do
  expect "["
  if (← accept "]") then return (#[], #[0])
  let mut acc : Array Int := #[]
  let mut sub : Option (Array Nat) := none
  let mut n := 0
  repeat
    ws
    if (← peek) == 91 then
      let (vs, sh) ← denseList
      if n > 0 && sub != some sh then fail "a dense list of uneven shape"
      acc := acc ++ vs
      sub := some sh
    else
      if sub.isSome then fail "a dense list of uneven shape"
      acc := acc.push (← denseInt)
    n := n + 1
    if !(← accept ",") then break
  expect "]"
  return (acc, #[n] ++ sub.getD #[])

/-- The value of a hex digit. -/
def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The bytes of MLIR's hex form of a dense attribute, `0x0102FF`. -/
def hexBytes (s : String) : Option (Array Nat) := do
  let cs := s.toList
  let ds ← match cs with
    | '0' :: 'x' :: ds => some ds
    | _ => none
  if ds.length % 2 != 0 then none
  let rec go : List Char → Array Nat → Option (Array Nat)
    | [], acc => some acc
    | hi :: lo :: rest, acc => do go rest (acc.push (16 * (← hexDigit hi) + (← hexDigit lo)))
    | [_], _ => none
  go ds #[]

/-- The body of `dense<...> : tensor<...>` after `dense<`. The elements
are a list, one integer (a splat), or MLIR's hex form: a string of the
raw little-endian storage, `⌈w / 8⌉` bytes per element of `w > 1` bits,
the bytes of one element for a splat. Fails on any other form (a float,
a count that does not match the shape). Of more than `maxDenseElems`
elements, only the shape and the element type are kept
(`Attr.denseLarge`), the elements checked as far as they were read (a
list, a splat), and a hex string only checked for its length (the bytes
of one element, or of all `n`) and its digits, not decoded. -/
def denseBody : P Attr := do
  ws
  let c ← peek
  -- the elements: a list, a splat, or the bytes of the hex form
  let (list, splat, hex) ← if c == 91 then do pure (some (← denseList), none, none)
    else if c == 34 then do
      let s ← strLit
      pure (none, none, some s)
    else do pure (none, some (← denseInt), none)
  expect ">"
  expect ":"
  expect "tensor<"
  let mut dims : Array Nat := #[]
  repeat
    ws
    let d ← peek
    if d ≥ 48 && d ≤ 57 then
      dims := dims.push (← nat)
      expect "x"
    else break
  let elem ← ty
  expect ">"
  let n := dims.foldl (· * ·) 1
  -- as MLIR: an element of `iN` is in `-2^(N-1) .. 2^N - 1`
  let outOfRange (vs : Array Int) : Bool := match elem with
    | .int w => vs.any fun v => v < -(2 ^ (w - 1) : Nat) || v ≥ (2 ^ w : Nat)
    | _ => false
  if n > maxDenseElems then
    match list, splat with
    | some (_, shape), _ => if shape != dims then fail "a dense list that does not match its shape"
    | _, _ => pure ()
    let read : Array Int := match list, splat with
      | some (vs, _), _ => vs
      | _, some v => #[v]
      | _, _ => #[]
    if outOfRange read then fail "an integer constant out of range for its type"
    match hex with
    | some s =>
      let w ← match elem with
        | .int w => if w > 1 then pure w else fail "a dense hex string of i1"
        | _ => fail "a dense hex string of a non-integer type"
      let k := (w + 7) / 8
      let ok := match s.toList with
        | '0' :: 'x' :: ds =>
          (ds.length == 2 * k || ds.length == 2 * n * k) && ds.all fun c => (hexDigit c).isSome
        | _ => false
      if !ok then fail "a dense hex string that does not match its shape"
    | none => pure ()
    return .denseLarge dims elem
  let vals ← match list, splat, hex with
    | some (vs, shape), _, _ =>
      if shape == dims then pure vs else fail "a dense list that does not match its shape"
    | _, some v, _ => pure (Array.replicate n v)
    | _, _, some s =>
      let some bs := hexBytes s | fail "a dense hex string"
      let w ← match elem with
        | .int w => if w > 1 then pure w else fail "a dense hex string of i1"
        | _ => fail "a dense hex string of a non-integer type"
      let k := (w + 7) / 8
      let elemAt (i : Nat) : Int :=
        ((List.range k).foldr (fun j acc => 256 * acc + bs[i * k + j]!) 0 : Nat)
      if bs.size == k then pure (Array.replicate n (elemAt 0))
      else if bs.size == n * k then pure ((Array.range n).map elemAt)
      else fail "a dense hex string that does not match its shape"
    | none, none, none => fail "a dense attribute"
  if outOfRange vals then fail "an integer constant out of range for its type"
  return .dense dims elem vals

/-- The text of a decimal float literal, `[-]d*[.d*][(e|E)[+-]d+]`. -/
partial def floatLit : P String := do
  ws
  let a ← getPos
  discard (accept "-")
  let rec digits : P Unit := do
    let c ← peek
    if c ≥ 48 && c ≤ 57 then advance; digits else pure ()
  digits
  if (← accept ".") then digits
  let c ← peek
  if c == 101 || c == 69 then
    advance
    let s ← peek
    if s == 43 || s == 45 then advance
    digits
  slice a (← getPos)

/-- An attribute value. Unknown forms are kept as text up to the next `,`
or closing bracket at depth 0. -/
partial def attrValue : P Attr := do
  ws
  let a ← getPos
  let c ← peek
  if c == 34 then
    let s ← strLit
    if (← accept ":") then discard ty
    return .str s
  if c == 64 then
    advance
    if (← peek) == 34 then return .sym (← strLit)
    return .sym (← ident)
  if c == 45 || (c ≥ 48 && c ≤ 57) then
    let hex := (← peekAt (if c == 45 then 1 else 0)) == 48 &&
      (← peekAt (if c == 45 then 2 else 1)) == 120
    let v ← int
    -- a decimal float continues with `.` or an exponent
    let c' ← peek
    if !hex && (c' == 46 || c' == 101 || c' == 69) then
      setPos a
      let lit ← floatLit
      if (← accept ":") then
        if let .float f ← ty then
          let some bits := f.ofDecimal? lit | fail s!"a float literal {lit}"
          return .int bits (.int f.width)
      setPos a
      return .other (← restOther a)
    let t ← if (← accept ":") then ty else pure (.int 64)
    if let .float f := t then
      -- a float written as an integer is its bits in hex (MLIR's form)
      if !hex || v < 0 || v ≥ 2 ^ f.width then fail s!"a float constant {v} : {f}"
      return .int v (.int f.width)
    return .int v t
  if (← accept "true") then return .int 1 (.int 1)
  if (← accept "false") then return .int 0 (.int 1)
  if (← accept "dense<") then
    if let some d ← tryP denseBody then return d
    setPos a
    return .other (← restOther a)
  if (← accept "array<") then
    let t ← ty
    let mut vs := #[]
    if (← accept ":") then
      vs := vs.push (← int)
      while (← accept ",") do vs := vs.push (← int)
    expect ">"
    return .array t vs
  return .other (← restOther a)
where
  restOther (a : Nat) : P String := do
    let rec go : P Unit := do
      let c ← peek
      if c == 0 && (← atEnd) then pure ()
      else if c == 44 || c == 125 || c == 41 || c == 93 || c == 62 then pure ()
      else if c == 40 || c == 60 || c == 91 || c == 123 then skipBalanced; go
      else if c == 34 then discard strLit; go
      else advance; go
    go
    let b ← getPos
    return (← slice a b).trimAscii.toString

/-- An attribute dictionary body, after its opening bracket and up to
(not including) the closing `close`. -/
def attrDict (close : String) : P (Array (String × Attr)) := do
  let mut out := #[]
  if (← accept close) then return out
  repeat
    ws
    let key ← if (← peek) == 34 then strLit else ident
    let v ← if (← accept "=") then attrValue else pure .unit
    out := out.push (key, v)
    if !(← accept ",") then break
  expect close
  return out

/-! ## Ops, blocks and regions -/

/-- A value name after `%`. -/
def valueName : P String := do
  expect "%"
  let r ← ident
  -- `%r#i`: result i of a multi-result op, named as the results are
  if (← peek) == 35 && (← peekAt 1).toNat ≥ 48 && (← peekAt 1).toNat ≤ 57 then
    advance
    return s!"{r}#{← ident}"
  return r

/-- Skip a trailing `loc(...)`. -/
def skipLoc : P Unit := do
  ws
  if (← accept "loc") then
    ws
    if (← peek) == 40 then skipBalanced

mutual
/-- One op. -/
partial def op : P Op := do
  ws
  let mut results := #[]
  if (← peek) == 37 then
    repeat
      let r ← valueName
      if (← accept ":") then
        -- `%r:n`: n results, named `r#0` .. `r#(n-1)`
        let n ← nat
        for i in [0:n] do results := results.push s!"{r}#{i}"
      else results := results.push r
      if !(← accept ",") then break
    expect "="
  ws
  let loc ← here
  let name ← strLit
  expect "("
  let mut operands := #[]
  if !(← accept ")") then
    operands := operands.push (← valueName)
    while (← accept ",") do operands := operands.push (← valueName)
    expect ")"
  let mut succs := #[]
  if (← accept "[") then
    repeat
      expect "^"
      succs := succs.push (← ident)
      if !(← accept ",") then break
    expect "]"
  let props ← if (← accept "<{") then attrDict "}>" else pure #[]
  let mut regions := #[]
  if (← accept "(") then
    regions := regions.push (← region)
    while (← accept ",") do regions := regions.push (← region)
    expect ")"
  let attrs ← if (← accept "{") then attrDict "}" else pure #[]
  expect ":"
  let ins ← tyList
  expect "->"
  let outs ← tyList
  skipLoc
  let fmts := (ins ++ outs).map Ty.format?
  return { results, name, operands, successors := succs, props, attrs, regions,
           operandTypes := ins.map Ty.bits, resultTypes := outs.map Ty.bits, loc,
           formats := if fmts.any Option.isSome then fmts else #[] }

/-- A region `{ blocks }`. The first block may be unlabelled; it is then
named `bb0`. -/
partial def region : P (Array Block) := do
  expect "{"
  let mut blocks : Array Block := #[]
  let mut label := "bb0"
  let mut args : Array (String × Ty) := #[]
  let mut argLocs : Array (Nat × Nat) := #[]
  let mut ops : Array Op := #[]
  let mut started := false
  repeat
    ws
    let c ← peek
    if c == 125 then
      advance
      break
    if c == 94 then
      if started || !ops.isEmpty then
        blocks := blocks.push ⟨label, args, ops, argLocs⟩
      advance
      label ← ident
      args := #[]
      argLocs := #[]
      ops := #[]
      if (← accept "(") then
        if !(← accept ")") then
          repeat
            ws
            argLocs := argLocs.push (← here)
            let n ← valueName
            expect ":"
            let t ← ty
            skipLoc
            args := args.push (n, t.bits)
            if !(← accept ",") then break
          expect ")"
      expect ":"
      started := true
    else if c == 0 && (← atEnd) then
      fail "unterminated region"
    else
      ops := ops.push (← op)
      started := true
  if started then blocks := blocks.push ⟨label, args, ops, argLocs⟩
  return blocks
end

/-- A whole file: a list of top-level ops. -/
partial def file : P (Array Op) := do
  let mut ops := #[]
  repeat
    ws
    if (← atEnd) then break
    ops := ops.push (← op)
  return ops

end P

/-- Parse the generic form of a module into its top-level ops. -/
def parseOps (input : String) : Except String (Array Op) :=
  match (P.file.run (Src.ofBytes input.toUTF8)).run 0 with
  | .ok ops _ => .ok ops
  | .error e _ => .error e

/-- The FP environment of a module's `sea.fp_env` attribute, a dictionary
of the three keys `nan`, `denormal` and `fp_to_int`, each with its one
value sea-mlir supports (`canonical`, `ieee`, `saturate`); or why not, in
sea-mlir's words (`fp.env-key`, `fp.env-missing`, `fp.env-unsupported`). -/
def FpEnv.ofAttr (a : Attr) : Except String FpEnv := do
  let .other text := a | throw "sea.fp_env is not a dictionary (fp.env-key)"
  let entries ← match ((do P.ws; P.expect "{"; P.attrDict "}" : P _).run
      (Src.ofBytes text.toUTF8)).run 0 with
    | .ok es _ => pure es
    | .error _ _ => throw "sea.fp_env is not a dictionary (fp.env-key)"
  let known := [("nan", "canonical"), ("denormal", "ieee"), ("fp_to_int", "saturate")]
  for (k, v) in entries do
    match known.lookup k, v with
    | none, _ => throw s!"sea.fp_env: unknown key {k} (fp.env-key)"
    | some want, .str got =>
      if got != want then throw s!"sea.fp_env: {k} = {got} is not supported (fp.env-unsupported)"
    | some _, _ => throw s!"sea.fp_env: {k} is not a string (fp.env-key)"
  for (k, _) in known do
    unless entries.any (·.1 == k) do throw s!"sea.fp_env without {k} (fp.env-missing)"
  return {}

/-- Parse the generic form of a module and return its `sea.program` ops. -/
def parsePrograms (input : String) : Except String (Array Program) :=
  (programsOf ·) <$> parseOps input

end SeaBed.Deep
