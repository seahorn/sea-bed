-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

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
  /-- `!sea.mem<index, cell>` or `!sea.mem<index, cell, layout>`: a memory
  version. `layout` is the text of the third parameter, empty when absent
  (the exact layout). -/
  | mem (index : Ty) (cell : Ty) (layout : String)
  /-- `!sea.struct<...>`: a register tuple of its fields. -/
  | struct (fields : Array Ty)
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
  /-- Any other attribute, as written. -/
  | other (text : String)
  deriving Repr, Inhabited, BEq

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
end

instance : Inhabited Op := ⟨⟨#[], "", #[], #[], #[], #[], #[], #[], #[], (0, 0)⟩⟩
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

/-- A program: the `sym_name` of a `sea.program` op and its body. -/
structure Program where
  name : String
  blocks : Array Block

/-- The `sea.program` ops of a module, in order. The module is the
top-level op list (normally one `builtin.module`); programs nested in
`builtin.module` are found too. -/
partial def programsOf (ops : Array Op) : Array Program :=
  ops.foldl (init := #[]) fun acc op =>
    if op.name == "sea.program" then
      let name := match op.attr? "sym_name" with
        | some (.str s) => s
        | _ => ""
      acc.push ⟨name, (op.regions[0]?).getD #[]⟩
    else
      op.regions.foldl (init := acc) fun acc r =>
        r.foldl (init := acc) fun acc b => acc ++ programsOf b.ops

/-- The text of a type, as MLIR writes it. -/
partial def Ty.toString : Ty → String
  | .int w => s!"i{w}"
  | .ptr w => s!"!sea.ptr<{w}>"
  | .mem i c l => s!"!sea.mem<{i.toString}, {c.toString}" ++
      (if l.isEmpty then "" else s!", {l}") ++ ">"
  | .struct fs => "!sea.struct<" ++ ", ".intercalate (fs.toList.map Ty.toString) ++ ">"
  | .other t => t

instance : ToString Ty := ⟨Ty.toString⟩

end SeaBed.Deep
