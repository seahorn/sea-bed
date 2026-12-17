-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Float

/-!
# The syntax of imported sea programs

A small, generic AST of MLIR in its generic form (`sea-opt
--mlir-print-op-generic`), as `SeaBed.Deep.Parse` reads it. It knows the
shape of MLIR (regions, blocks with arguments, ops with operands, results,
successors, properties, attributes and types) and the sea types, but not
the meaning of any op: an op is its name and its fields. What an op means
is decided where it is used, by the generator (`SeaBed.Deep.Gen`).

Values and blocks keep the names MLIR prints: a value `%12` is `"12"`, a
block `^bb3` is `"bb3"`. The entry block of a region, which the generic
form prints without a label when it has no arguments, is named `"bb0"`.

Floats are bits. The parser reads the float types `f32`, `f16` and
`bf16` as the integer types of their width (`i32`, `i16`), everywhere:
operands, results, block arguments, struct fields. An op keeps the
formats of its own types in `Op.formats`, so that an op whose meaning
depends on the format (`sea.fp.*`, `sea.bitcast`) still tells `f16` from
`bf16`. A float attribute (`1.5 : f32`, `0x7FC00001 : f32`) is read as
the integer of its bits. The module's `sea.fp_env` attribute is kept with
each of its programs (`Program.fpEnv`).
-/

namespace SeaBed.Deep

/-- A type. The sea types and the builtin integer types are decoded; any
other type is kept as its text, so the parser never rejects a type, and
the generator decides whether it can handle it. -/
inductive Ty where
  /-- `iN`: an `N`-bit signless integer. -/
  | int (w : Nat)
  /-- `!sea.ptr<w>`: an abstract pointer with a `w`-bit offset. -/
  | ptr (w : Nat)
  /-- `!sea.key<w>`: a key of a key-indexed shadow memory, `2 w + 1`
  bits (`sea.shadow.key`). -/
  | key (w : Nat)
  /-- `!sea.mem<index, cell>` or `!sea.mem<index, cell, layout>`: a memory
  version. `layout` is the text of the third parameter, empty when absent
  (the exact layout). The checker and the generator mark the type of a
  shadow memory value (`SeaBed.Deep.Roles`) by `shadow` after the layout:
  `!sea.mem<!sea.ptr<64>, i8, shadow>`, `!sea.mem<!sea.ptr<64>, i16,
  keyed, shadow>`; that is sea-bed's notation for the role, not MLIR's. -/
  | mem (index : Ty) (cell : Ty) (layout : String)
  /-- `!sea.struct<...>`: a register tuple of its fields. -/
  | struct (fields : Array Ty)
  /-- A float type. The parser reads it, and then replaces it by the
  integer type of its width (`Ty.bits`); it is not found in a parsed
  program. -/
  | float (f : FpFormat)
  /-- Any other type, as written. -/
  | other (text : String)
  deriving Repr, Inhabited, BEq

/-- An attribute value. -/
inductive Attr where
  /-- An integer of the given type, `5 : i64`; also the value of an `i1`
  written `true` or `false`, with type `i1`. -/
  | int (v : Int) (ty : Ty)
  /-- A string, `"nd_size_t"`. -/
  | str (s : String)
  /-- A symbol reference, `@s_allocator_static` (without the `@`). -/
  | sym (s : String)
  /-- A unit attribute: a name with no value, `inplace`. -/
  | unit
  /-- A dense integer array, `array<i64: 1, 2>`. -/
  | array (elem : Ty) (vals : Array Int)
  /-- A dense integer elements attribute of a tensor type, `dense<[1, -2,
  3]> : tensor<3xi8>`: its shape, its element type and its elements in
  row-major order, a splat (`dense<0> : tensor<4xi8>`) expanded and the
  hex form (`dense<"0x0102"> : tensor<2xi8>`) decoded (`SeaBed.Deep.Parse`). -/
  | dense (shape : Array Nat) (elem : Ty) (vals : Array Int)
  /-- A dense integer elements attribute of more than `maxDenseElems`
  elements: its shape and element type, its elements not kept. -/
  | denseLarge (shape : Array Nat) (elem : Ty)
  /-- Any other attribute, as written. -/
  | other (text : String)
  deriving Repr, Inhabited, BEq

/-- The most elements a dense attribute may have to be read
(`Attr.dense`): a splat is expanded, and of a larger attribute only the
shape and the element type are kept (`Attr.denseLarge`). -/
def maxDenseElems : Nat := 2 ^ 24

mutual
/-- A block: its label, its arguments (name and type), and its ops. The
last op is the terminator. `argLocs` holds the line and column of each
argument's `%` in the input, in the order of `args` (see `Op.loc`). -/
structure Block where
  label : String
  args : Array (String × Ty)
  ops : Array Op
  argLocs : Array (Nat × Nat) := #[]

/-- An op in generic form:
`%r0, %r1 = "name"(%a, %b)[^s0, ^s1] <{props}> ({regions}) {attrs} : (types) -> (types)`.
`props` are the inherent attributes (`<{...}>`), `attrs` the discardable
ones (`{...}`). A region is its list of blocks.

`loc` is the line and column (both from 1, the column in bytes) of the
op's quoted name in the input. MLIR gives an op parsed without an
explicit `loc(...)` this position as its location, so `loc` names the op
the way `sea-run` does when it runs the same file (its `value:` and `at:`
lines). An explicit `loc(...)` in the input is skipped, not read. -/
structure Op where
  results : Array String
  name : String
  operands : Array String
  successors : Array String
  props : Array (String × Attr)
  attrs : Array (String × Attr)
  regions : Array (Array Block)
  operandTypes : Array Ty
  resultTypes : Array Ty
  loc : Nat × Nat := (0, 0)
  /-- The float formats of `operandTypes` followed by `resultTypes`, in
  order, `none` for a type that is not a float; empty when the op has no
  float type. The types themselves are read as integers of the same
  width. -/
  formats : Array (Option FpFormat) := #[]
end

instance : Inhabited Op := ⟨⟨#[], "", #[], #[], #[], #[], #[], #[], #[], (0, 0), #[]⟩⟩
instance : Inhabited Block := ⟨⟨"", #[], #[], #[]⟩⟩

/-- The value of property or attribute `key`, properties first. -/
def Op.attr? (op : Op) (key : String) : Option Attr :=
  match op.props.find? (·.1 == key) with
  | some (_, a) => some a
  | none => (op.attrs.find? (·.1 == key)).map (·.2)

/-- Whether the op has the property or attribute `key`. -/
def Op.hasAttr (op : Op) (key : String) : Bool := (op.attr? key).isSome

/-- The integer value of property or attribute `key`, if it is one. -/
def Op.intAttr? (op : Op) (key : String) : Option Int :=
  match op.attr? key with
  | some (.int v _) => some v
  | _ => none

/-- A program: the `sym_name` of a `sea.program` op and its body, and the
`sea.fp_env` attribute of the nearest module around it, if it has one (as
text; the checker reads it, `SeaBed.Deep.Check`). `misplacedFpEnv` names
the ops other than a `builtin.module` that carry `sea.fp_env` and enclose
or are in the program: sea-mlir reads the attribute on modules only, and
the checker rejects them (`fp.env-key`). -/
structure Program where
  name : String
  blocks : Array Block
  fpEnv : Option Attr := none
  misplacedFpEnv : List String := []

/-- The ops in `op` (itself included) that carry `sea.fp_env` and are not
a `builtin.module`. -/
partial def Op.misplacedFpEnv (op : Op) : List String :=
  (if op.name != "builtin.module" && (op.attr? "sea.fp_env").isSome then [op.name] else []) ++
    op.regions.toList.flatMap fun r => r.toList.flatMap fun b => b.ops.toList.flatMap
      Op.misplacedFpEnv

/-- The `sea.program` ops of a module, in order. The module is the
top-level op list (normally one `builtin.module`); programs nested in
`builtin.module` are found too. A program gets the `sea.fp_env` of the
nearest `builtin.module` around it, as in sea-mlir: an inner module
without the attribute hides an outer one's. -/
partial def programsOf (ops : Array Op) (fpEnv : Option Attr := none)
    (misplaced : List String := []) : Array Program :=
  ops.foldl (init := #[]) fun acc op =>
    if op.name == "sea.program" then
      let name := match op.attr? "sym_name" with
        | some (.str s) => s
        | _ => ""
      acc.push { name, blocks := (op.regions[0]?).getD #[], fpEnv,
                 misplacedFpEnv := misplaced ++ op.misplacedFpEnv }
    else
      let env := if op.name == "builtin.module" then op.attr? "sea.fp_env" else fpEnv
      let mis := if op.name != "builtin.module" && (op.attr? "sea.fp_env").isSome then
          misplaced ++ [op.name]
        else misplaced
      op.regions.foldl (init := acc) fun acc r =>
        r.foldl (init := acc) fun acc b => acc ++ programsOf b.ops env mis

/-- The text of a type, as MLIR writes it. -/
partial def Ty.toString : Ty → String
  | .int w => s!"i{w}"
  | .ptr w => s!"!sea.ptr<{w}>"
  | .key w => s!"!sea.key<{w}>"
  | .mem i c l => s!"!sea.mem<{i.toString}, {c.toString}" ++
      (if l.isEmpty then "" else s!", {l}") ++ ">"
  | .struct fs => "!sea.struct<" ++ ", ".intercalate (fs.toList.map Ty.toString) ++ ">"
  | .float f => f.name
  | .other t => t

instance : ToString Ty := ⟨Ty.toString⟩

/-- The type with every float type replaced by the integer type of its
width: a float is its bits. -/
partial def Ty.bits : Ty → Ty
  | .float f => .int f.width
  | .mem i c l => .mem i.bits c.bits l
  | .struct fs => .struct (fs.map Ty.bits)
  | t => t

/-- The float format of a type, if it is a float type. -/
def Ty.format? : Ty → Option FpFormat
  | .float f => some f
  | _ => none

/-- The static form of a memory other than the data byte memory
(`SeaBed.Shallow.KMem`): its index (`!sea.ptr<64>`, or `!sea.key<64>`
when `keyIdx`), its cell width, its layout (`keyed`, else exact) and its
role (`shadow`, `SeaBed.Deep.Roles`). Its values are `KMem cell`; the
rest says how an access reads its operands. -/
structure MemForm where
  keyIdx : Bool
  cell : Nat
  keyed : Bool
  shadow : Bool
  deriving Repr, BEq, DecidableEq, Hashable

/-- The type of a memory of this form, with the shadow mark of
`SeaBed.Deep.Roles`. -/
def MemForm.ty (f : MemForm) : Ty :=
  let l := if f.keyed then "keyed" else ""
  .mem (if f.keyIdx then .key 64 else .ptr 64) (.int f.cell)
    (if f.shadow then (if l.isEmpty then "shadow" else l ++ ", shadow") else l)

/-- The type of a range op's length on a memory of the form `f`: the
index width (sea-mlir's `verifyAccess`). -/
def MemForm.lenTy (f : MemForm) : Ty := .int (if f.keyIdx then 129 else 64)

/-- The type of a memset's value: one index unit (sea-mlir's
`getUnitType`), a byte on a keyed memory, the cell on the exact layout. -/
def MemForm.unitTy (f : MemForm) : Ty := .int (if f.keyed then 8 else f.cell)

/-- The form of a memory type, if sea-bed reads it as a `KMem`, or why
not. The data byte memory `!sea.mem<!sea.ptr<64>, i8>` is a `Mem`, not
a `KMem` (`.ok none`). sea-mlir's type verifier (`MemType::verify`,
lib/Dialect/Sea/SeaDialect.cpp:44-79 at 067e18ac) admits keyed cells of
whole bytes and, for the exact layout, byte cells of a pointer index and
any cell of a key index; word layouts (`aligned`, `unaligned`) and other
indices are not modelled. -/
def Ty.memForm (t : Ty) : Except String (Option MemForm) :=
  match t with
  | .mem idx (.int c) l => do
    let (shadow, l) :=
      if l == "shadow" then (true, "")
      else if l.endsWith ", shadow" then (true, (l.dropEnd 8).toString)
      else (false, l)
    let keyIdx ← match idx with
      | .ptr 64 => pure false
      | .key 64 => pure true
      | i => throw s!"a memory indexed by {i} (sea-bed reads !sea.ptr<64> and !sea.key<64>)"
    let keyed ← match l with
      | "" => pure false
      | "keyed" => pure true
      | "aligned" | "unaligned" => throw s!"the word layout {l} (not modelled)"
      | _ => throw s!"the layout {l}"
    if c ≤ 1 then throw s!"a memory of i{c} cells (not modelled)"
    if keyed && c % 8 != 0 then throw s!"a keyed memory of i{c} cells (sea-mlir: whole bytes)"
    if !keyed && !keyIdx && c != 8 then
      throw s!"a pointer-indexed exact memory of i{c} cells (sea-mlir: i8)"
    if !keyIdx && c == 8 && !keyed && !shadow then return none
    return some { keyIdx, cell := c, keyed, shadow }
  | t => throw s!"the type {t} is not a memory type sea-bed reads"

end SeaBed.Deep
