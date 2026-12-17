-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Syntax
import SeaBed.Deep.Regions
import SeaBed.Deep.Roles
import SeaBed.Shallow.Monad
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# From imported sea programs to shallow Lean

The generator turns a `sea.program` (as `SeaBed.Deep.Parse` reads it)
into a Lean file in the style of `SeaBed.Examples`: one `def` per block,
written as `do` code over the shallow embedding, following the recipe of
`SeaBed.Shallow.Blocks`.

## Layout of the output

* Each reachable block `^bbN` becomes `def bbN ... : Sea Unit`. Its
  parameters are the block's own arguments, then the values it uses that
  are defined in blocks dominating it (see below).
* `sea.br` is a tail call to the target block; `sea.cond_br` is an `if`
  with a tail call in each branch; `sea.halt` is `pure ()`.
* Blocks are emitted in reverse topological order (every block after the
  blocks it branches to), so each `def` only refers to earlier ones. A
  cycle of blocks (a CFG loop) is not handled; a `sea.loop` is (see
  `genProgram`, "Loops"), its body blocks emitted as defs of their own.
* A `sea.box.all` is a `let` of `Sea.boxAll1` or `Sea.boxAll2` with the
  loop fuel, the box's bounds and its body as a `do` block that ends in
  `pure` of the yielded value (see "Boxes"); its body is checked as
  sea-mlir's verifier checks it (`checkBoxAll`).
* A `sea.box.set` is a `let` of `Sea.boxSet` or `Sea.kboxSet` with its
  body as a Lean function of the cell number (see "Box sets"), checked
  as sea-mlir's verifier checks it (`checkBoxSet`).
* Every join (a block with several predecessors) gets its contract as a
  statement, `bbN_spec : Prop`, with the default precondition `bbN_pre`
  of the recipe. The statement is not proved here.
* The file ends with `#eval` of the entry block on the all-zero oracle,
  and on the sea-run input files named by `$SEA_BED_INPUTS`
  (`SeaBed.Deep.Inputs`).

## Values from dominating blocks

A block can use a value defined in any block that dominates it. In the
shallow embedding a block is a function, so such a value must be passed
in. The *free values* of a block are the values it uses, or that one of
its successors needs, that it neither defines nor receives as arguments:

    free(B) = (uses(B) ∪ ⋃ { free(S) | S successor of B }) \ defs(B)

computed over the blocks in reverse topological order. A free value of
a successor `S` of `B` is defined in a block `D` that dominates `S`;
every path to `B` continues to `S`, so `D` dominates `B` too or is `B`.
The value is therefore available in `B`, defined there or free there,
and `B` can pass it on. The entry block has no free values in a
well-formed program; the generator checks that.

## Attributes that are dropped

Attributes that only make sea-run warn, and never change a value or an
outcome, are not carried over (sea-mlir e15adaa, `I:`
lib/Interp/Interpreter.cpp, `S:` lib/Dialect/Sea/Semantics.cpp):
`nsw` and `nuw` (S:191-228), the `align` and `src_align` of accesses
(`checkAlign`, I:1150), and the `inbounds`, `nusw` and `nuw` promises of
`sea.ptr.index` (I:1838-1865). sea-run also stops with an error when more
than 65535 distinct broken `ptr.index` promise sets arise (I:2181-2187),
which the embedding ignores. The `inplace` of a memory update is
dropped too: it only promises that the old memory is dead (sea-mlir
067e18ac, SeaOps.td), and an update makes a new memory from the old one
either way. sea-run refuses an update without it, since it executes
memory in place only; sea-bed reads the old version as it was.

## Types

`iN` is `BitVec N`, except `i1`, which is `Bool` (the conditions of
`sea.assume`, `sea.assert`, `sea.cond_br` and `sea.select`, as in
`SeaBed.Examples`). `!sea.ptr<64>` is `Ptr`,
`!sea.mem<!sea.ptr<64>, i8>` is `Mem`, `!sea.key<64>` is `Key`, and a
keyed, shadow or key-indexed memory of `iC` cells is `KMem C`
(`SeaBed.Shallow.KMem`; the shadow role comes from `markShadow`,
`SeaBed.Deep.Roles`). Any other type, and any op the generator does not
know, makes the program unsupported; the generator then reports every
such op and emits nothing.
-/

namespace SeaBed.Deep

/-! ## Names and types -/

/-- The Lean name of a value: `%12` is `v12`, a multi-result `%r#i` is
`vr_i`. Characters outside `[A-Za-z0-9_]` become `_`. -/
def valName (s : String) : String :=
  "v" ++ String.map (fun c => if c.isAlphanum || c == '_' then c else '_') s

/-- The Lean name of a block. -/
def blockName (s : String) : String :=
  String.map (fun c => if c.isAlphanum || c == '_' then c else '_') s

/-- The Lean type of a sea type, if the generator supports it. -/
def leanTy : Ty → Option String
  | .int 1 => some "Bool"
  | .int w => some s!"BitVec {w}"
  | .ptr 64 => some "Ptr"
  | .key 64 => some "Key"
  | t@(.mem ..) => match t.memForm with
    | .ok none => some "Mem"
    | .ok (some f) => some s!"(KMem {f.cell})"
    | .error _ => none
  | _ => none

/-- Whether a Lean type of `leanTy` is a memory, which a trace does not
log. -/
def isMemLeanTy (t : String) : Bool := t == "Mem" || t.startsWith "(KMem "

/-- The address of an access to a memory of the form `f` as a Lean
term (`KAddr`). -/
def kaddrLit (f : MemForm) (a : String) : String :=
  if f.keyIdx then s!"(KAddr.key {a})" else if f.shadow then s!"(KAddr.shadow {a})"
  else s!"(KAddr.data {a})"

/-! ## Statements -/

/-- One line of a block's `do` code. -/
inductive Stmt where
  /-- `let x : T := e`: a pure op. -/
  | pure (x : String) (ty : String) (e : String)
  /-- `let x : T ← e`: an op with an effect and a result. -/
  | bind (x : String) (ty : String) (e : String)
  /-- `e`: an op with an effect and no result. -/
  | eff (e : String)
  /-- An `assume` or `assert` of a condition, kept apart so that the
  default precondition can read it. -/
  | assume (c : String)
  | check (site : Nat) (c : String)
  /-- The terminator: the block's last expression. -/
  | term (e : String)
  /-- Trace mode: log the block argument `x`, at `loc`. -/
  | observe (loc : String) (x : String)
  /-- `let x : Bool ← e`: a `sea.box.all`, whose `e` spans several lines
  (its body, indented by 4) and is written as it is in trace mode
  (`boxStmt`). -/
  | box (x : String) (e : String)

/-- The generator's state for one program: the type of every value, the
assert counter, and the problems found. -/
structure GenState where
  types : Std.HashMap String Ty := {}
  asserts : Nat := 0
  errors : Array String := #[]
  /-- The FP environment of the program's module (`sea.fp_env`), if it
  has a valid one; the checker reads it (`SeaBed.Deep.Check`). -/
  fpEnv : Option FpEnv := none

abbrev GenM := StateM GenState

def problem (msg : String) : GenM Unit :=
  modify fun s => { s with errors := s.errors.push msg }

def tyOf (v : String) : GenM Ty := do
  match (← get).types.get? v with
  | some t => return t
  | none => problem s!"value %{v} has no known type"; return .other "?"

/-- A number literal of width `w`. Negative values are written as their
two's complement through `BitVec.ofInt`. -/
def bvLit (v : Int) (w : Nat) : String :=
  if v ≥ 0 then s!"{v}#{w}" else s!"(BitVec.ofInt {w} ({v}))"

/-- The 64-bit value of an integer operand, zero-extended when narrower
(sizes and lengths). -/
def asU64 (v : String) : GenM String := do
  match ← tyOf v with
  | .int 64 => return valName v
  | .int 1 => return s!"(Bv.ofBool {valName v}).setWidth 64"
  | .int w => if w < 64 then return s!"({valName v}.setWidth 64)"
              else problem s!"a {w}-bit size operand"; return valName v
  | t => problem s!"an operand of type {t} where an integer is needed"; return valName v

/-- An operand as a bit-vector: an `i1` (a `Bool` in Lean) is converted. -/
def asBv (v : String) : GenM String := do
  match ← tyOf v with
  | .int 1 => return s!"(Bv.ofBool {valName v})"
  | _ => return valName v

/-- The width of an integer type, or a problem. -/
def intWidth (t : Ty) (what : String) : GenM Nat := do
  match t with
  | .int w => return w
  | _ => problem s!"{what}: expected an integer type, got {t}"; return 0

/-- The predicates of `sea.icmp` and `sea.ptr.cmp` by number (O:243-253). -/
def predName : Int → Option String
  | 0 => some "eq" | 1 => some "ne" | 2 => some "slt" | 3 => some "sle"
  | 4 => some "sgt" | 5 => some "sge" | 6 => some "ult" | 7 => some "ule"
  | 8 => some "ugt" | 9 => some "uge" | _ => none

/-- A bit-vector comparison as a Boolean expression. -/
def cmpExpr (pred : String) (a b : String) : String :=
  match pred with
  | "eq" => s!"{a} == {b}" | "ne" => s!"{a} != {b}"
  | "slt" => s!"{a}.slt {b}" | "sle" => s!"{a}.sle {b}"
  | "sgt" => s!"{b}.slt {a}" | "sge" => s!"{b}.sle {a}"
  | "ult" => s!"{a}.ult {b}" | "ule" => s!"{a}.ule {b}"
  | "ugt" => s!"{b}.ult {a}" | _ => s!"{b}.ule {a}"

/-! ## Ops -/

/-- The Lean binary operator of a sea bit-vector op on `BitVec`, and on
`Bool` (`i1`) where it has one. -/
def binOp : String → Option (String × Option String)
  | "sea.add" => some ("+", some "^^")
  | "sea.sub" => some ("-", some "^^")
  | "sea.mul" => some ("*", some "&&")
  | "sea.and" => some ("&&&", some "&&")
  | "sea.or" => some ("|||", some "||")
  | "sea.xor" => some ("^^^", some "^^")
  | "sea.shl" => some ("<<<", none)
  | "sea.lshr" => some (">>>", none)
  | "sea.urem" => some ("%", none)
  | _ => none

/-- Sea ops written as a Lean function of two bit-vectors. -/
def binFun : String → Option String
  | "sea.udiv" => some "BitVec.smtUDiv"
  | "sea.sdiv" => some "BitVec.smtSDiv"
  | "sea.srem" => some "BitVec.srem"
  | "sea.ashr" => some "BitVec.sshiftRight'"
  | "sea.umin" => some "Bv.umin"
  | "sea.umax" => some "Bv.umax"
  | "sea.smin" => some "Bv.smin"
  | "sea.smax" => some "Bv.smax"
  | "sea.uaddo" => some "BitVec.uaddOverflow"
  | "sea.saddo" => some "BitVec.saddOverflow"
  | "sea.usubo" => some "BitVec.usubOverflow"
  | "sea.ssubo" => some "BitVec.ssubOverflow"
  | "sea.umulo" => some "BitVec.umulOverflow"
  | "sea.smulo" => some "BitVec.smulOverflow"
  | _ => none

/-- The `tracked` flag of an update, as a Lean literal. -/
def trackedArg (op : Op) : String := if op.hasAttr "tracked" then " (tracked := true)" else ""

/-- The site of an op. -/
def siteOf (op : Op) : GenM Nat := do
  match op.intAttr? "site" with
  | some s => return s.toNat
  | none => problem s!"{op.name} without a site"; return 0

/-- The `ctx` attribute of a site op (sea-unroll's copies, `ctx = [3 : i64,
0 : i64]`, or `ctx = [3, 0]` as MLIR prints i64 entries): the context it
reads at, outermost first. None without the attribute, which is the run's
context outside a loop. An entry is an iteration index, or `-1`, the
summary entry that sea-mlir's custom form writes `*` (`kSummaryCtxEntry`,
PureLoops.md D6; the generic form prints the stored i64): `ctx [3, *]`
is `ctx = [3, -1]`, read at `[.iter 3, .summary]`. As in sea-mlir's
verifier (`verifySiteContext`), `ctx = []` is a problem (the empty
context is written by leaving out `ctx`), and so is an entry that is
neither a non-negative i64 nor `-1`. -/
def ctxOf (op : Op) : GenM (Option Ctx) := do
  match op.attr? "ctx" with
  | none => return none
  | some (.other t) =>
    let t := t.trimAscii.toString
    if !(t.startsWith "[" && t.endsWith "]") then
      problem s!"{op.name}: ctx is not a list of indices"; return none
    let body := ((t.drop 1).dropEnd 1).toString.trimAscii.toString
    if body.isEmpty then
      problem s!"{op.name}: context must not be empty (the empty context is written by leaving out ctx)"
      return none
    let mut c : Ctx := []
    for e in body.splitOn "," do
      let parts := e.splitOn ":"
      let n := (parts[0]!).trimAscii.toString
      let ty := match parts with
        | [_] => "i64"
        | [_, t] => t.trimAscii.toString
        | _ => ""
      match n.toNat?, n == "-1", ty == "i64" with
      | some k, _, true => c := c ++ [.iter k]
      | none, true, true => c := c ++ [.summary]
      | _, _, _ =>
        problem s!"{op.name}: context entries must be non-negative i64 iteration indices or the summary entry `*` (-1), got {e.trimAscii}"
        return none
    return some c
  | some _ => problem s!"{op.name}: ctx is not a list of indices"; return none

/-- A context as a Lean literal, `[.iter 3, .summary]`. -/
def ctxLit (c : Ctx) : String :=
  "[" ++ ", ".intercalate (c.map fun | .iter k => s!".iter {k}" | .summary => ".summary") ++ "]"

/-- The computation `e` of a site op, read at the op's own context if it
has one (`Sea.atCtx`). -/
def atOwnCtx (op : Op) (e : String) : GenM String := do
  match ← ctxOf op with
  | some c => return s!"Sea.atCtx {ctxLit c} ({e})"
  | none => return e

/-- An object-making op with a `ctx` attribute: sea-run names its object
by the site and the context (`stack.1.3`), and sea-bed's objects
(`ObjId.mk`) have no context. -/
def noObjCtx (op : Op) : GenM Unit := do
  if op.hasAttr "ctx" then
    problem s!"{op.name} with a ctx (sea-run names its object by site and context; sea-bed's objects have no context)"

/-- The form of a memory operand that sea-bed reads as a `KMem`, or none
for the data byte memory (`Mem`); a problem for any other type. -/
def memFormOf (v : String) : GenM (Option MemForm) := do
  match (← tyOf v).memForm with
  | .ok f => return f
  | .error m => problem s!"unsupported memory %{v}: {m}"; return none

/-- The number of cells of a load or store of a value of type `t` from a
memory of the form `f`: a positive multiple of the cell width, one cell
on a keyed memory (sea-mlir's `verifyCellValue`,
lib/Dialect/Sea/SeaOps.cpp:1010-1027 at 067e18ac). A pointer value is
refused: `KMem` holds integer cells (`SeaBed.Shallow.KMem`). -/
def kAccessCells (f : MemForm) (t : Ty) : GenM (Option Nat) := do
  match t with
  | .int w =>
    if w == 0 || w % f.cell != 0 || (f.keyed && w != f.cell) then
      problem s!"an access of i{w} to a memory of i{f.cell} cells{if f.keyed then " (keyed: one cell)" else ""}"
      return none
    return some (w / f.cell)
  | .ptr _ =>
    problem s!"a pointer in a memory of type {f.ty} (sea-bed models integer cells only there)"
    return none
  | t => problem s!"an access of {t} to a memory of type {f.ty}"; return none

/-- Modification tracking of a keyed, shadow or key-indexed memory is not
modelled (sea-mlir refuses it of a shadow memory in sea-lower-shadow,
`shadow.tracked`). -/
def noKTracked (op : Op) : GenM Unit := do
  if op.hasAttr "tracked" then
    problem s!"{op.name} tracked on a keyed, shadow or key-indexed memory (modification tracking is not modelled there)"

/-- `sea.mem.is_modified` or `sea.mem.reset_modified` of a keyed, shadow
or key-indexed memory (see `noKTracked`). -/
def noKTrackedOp (name : String) : GenM Unit :=
  problem s!"{name} of a keyed, shadow or key-indexed memory (modification tracking is not modelled there)"

/-- A `sea.mem.nondet` or `sea.memhavoc` of a key-indexed memory: sea-run
keys its inputs by the 129-bit key, which holds sea-run's object number,
not the object's name, and sea-bed's oracle is keyed by names. -/
def keyedInputs : String :=
  "sea.mem.nondet or sea.memhavoc of a key-indexed memory (sea-run keys its inputs by the key's integer, with its object number; not modelled)"

/-- A `sea.select` of a key or of a keyed, shadow or key-indexed memory:
sea-mlir's `SelectOp` takes only bit vectors, addresses, pointers and
structs (SeaOps.td), so it is not valid MLIR. (`PureOp.select` has the
kinds `.key` and `.kmem`, which no checked program reaches.) -/
def keySelect : String :=
  "sea.select of a key or of a keyed, shadow or key-indexed memory (not valid in sea-mlir)"

/-- A report when the length operand `v` of a range op on a memory of
the form `f` is not of its index width (`MemForm.lenTy`), as the checker
reports it. -/
def checkLen (name : String) (f : MemForm) (v : String) : GenM Unit := do
  let t ← tyOf v
  if t != f.lenTy then problem s!"{name}: operand %{v} of type {t}, expected {f.lenTy}"

/-- The data of a `sea.mem.fill` as sea-bed reads it: its cells, or,
for more than `maxDenseElems` cells (`Attr.denseLarge`), their number
alone. -/
inductive FillData where
  /-- The cells, each a natural number below `2^c`. -/
  | cells (vals : Array Nat)
  /-- The number of cells, above `maxDenseElems` (and so above
  `maxMemOpCells`): the fill stops with `limit` whatever its cells
  (`Sea.fillOver`). -/
  | over (n : Nat)

/-- The data of a `sea.mem.fill` of a memory of type `mt`, or none with
a problem. As sea-mlir's verifier (`verifyMemFillData`,
lib/Dialect/Sea/SeaOps.cpp at 067e18ac): a 1-D dense integer attribute
(`Attr.dense`, or `Attr.denseLarge` beyond `maxDenseElems` cells) of the
memory's cell type, at least one cell, and cells that fit the index
space (one index unit per cell on the layouts sea-bed reads). -/
def fillData (op : Op) (mt : Ty) : GenM (Option FillData) := do
  let (shape, elem, vals) ← match op.attr? "data" with
    | some (.dense shape elem vals) => pure (shape, elem, some vals)
    | some (.denseLarge shape elem) => pure (shape, elem, none)
    | _ =>
      problem s!"{op.name} without data sea-bed reads (a dense integer attribute)"
      return none
  let .mem idx (.int c) _ := mt | return none  -- the memory operand's problem is reported
  if shape.size != 1 then
    problem s!"{op.name}: data must be a 1-D list of cells, got rank {shape.size}"; return none
  if elem != .int c then
    problem s!"{op.name}: data cells {elem} are not the memory's cells i{c}"; return none
  let n := shape.foldl (· * ·) 1
  if n == 0 then problem s!"{op.name}: data must have at least one cell"; return none
  let w := match idx with
    | .ptr w => w
    | .key w => 2 * w + 1
    | _ => 64
  if n ≥ 2 ^ w then
    problem s!"{op.name}: data of {n} cells does not fit the {w}-bit index space"
    return none
  return some (match vals with
    | some vals => .cells (vals.map fun v => (v % (2 ^ c : Int)).toNat)
    | none => .over n)

/-- The cells of a fill as a Lean term, `(cellsOf 8 #[1, 2, 255])`; a
constant array of two or more cells as `(cellsOf 8 (Array.replicate 128 5))`. -/
def cellsLit (w : Nat) (cells : Array Nat) : String :=
  match cells[0]? with
  | some v =>
    if cells.size ≥ 2 && cells.all (· == v) then s!"(cellsOf {w} (Array.replicate {cells.size} {v}))"
    else s!"(cellsOf {w} #[{", ".intercalate (cells.toList.map toString)}])"
  | none => s!"(cellsOf {w} #[])"

/-- The statement of one non-terminator op. -/
def opStmt (op : Op) : GenM Stmt := do
  let a (i : Nat) : String := valName (op.operands[i]?.getD "?")
  let o (i : Nat) : String := op.operands[i]?.getD "?"
  let res := op.results[0]?.getD "_"
  let x := valName res
  let rty := op.resultTypes[0]?.getD (.other "()")
  let lty := (leanTy rty).getD "?"
  let isBool := rty == .int 1
  let name := op.name
  if let some (bv, bool) := binOp name then
    if isBool then
      match bool with
      | some b => return .pure x lty s!"{a 0} {b} {a 1}"
      | none => problem s!"{name} on i1"; return .eff ""
    return .pure x lty s!"{a 0} {bv} {a 1}"
  if let some f := binFun name then
    if (← tyOf (o 0)) == .int 1 then
      problem s!"{name} on i1"
    return .pure x lty s!"{f} {a 0} {a 1}"
  match name with
  | "sea.const" =>
    match op.attr? "value", rty with
    | some (.int v _), .int 1 => return .pure x lty (if v == 0 then "false" else "true")
    | some (.int v _), .int w => return .pure x lty (bvLit v w)
    | _, _ => problem s!"sea.const of {rty}"; return .eff ""
  | "sea.icmp" =>
    let some p := (op.intAttr? "predicate").bind predName
      | problem "sea.icmp without a known predicate"; return .eff ""
    if (← tyOf (o 0)) == .int 1 && (p == "eq" || p == "ne") then
      return .pure x lty (cmpExpr p (a 0) (a 1))
    return .pure x lty (cmpExpr p (← asBv (o 0)) (← asBv (o 1)))
  | "sea.select" =>
    if rty matches .key _ then problem keySelect
    if let .ok (some _) := rty.memForm then problem keySelect
    return .pure x lty s!"if {a 0} then {a 1} else {a 2}"
  | "sea.zext" | "sea.sext" =>
    let w ← intWidth rty name
    let f := if name == "sea.zext" then "setWidth" else "signExtend"
    return .pure x lty s!"{← asBv (o 0)}.{f} {w}"
  | "sea.trunc" =>
    let w ← intWidth rty name
    if w == 1 then return .pure x lty s!"{a 0}.getLsbD 0"
    return .pure x lty s!"{a 0}.setWidth {w}"
  | "sea.bswap" => return .pure x lty s!"Bv.bswap {a 0}"
  | "sea.fshl" | "sea.fshr" =>
    if isBool then problem s!"{name} on i1"
    let f := if name == "sea.fshl" then "Bv.fshl" else "Bv.fshr"
    return .pure x lty s!"{f} {a 0} {a 1} {a 2}"
  | "sea.ctpop" =>
    if isBool then return .pure x lty (a 0)
    return .pure x lty s!"{a 0}.cpop"
  | "sea.concat" => return .pure x lty s!"{← asBv (o 0)} ++ {← asBv (o 1)}"
  | "sea.extract" =>
    let w ← intWidth rty name
    let some low := op.intAttr? "low"
      | problem "sea.extract without an integer low"; return .eff ""
    if w == 1 then return .pure x lty s!"{a 0}.getLsbD {low}"
    return .pure x lty s!"{a 0}.extractLsb' {low} {w}"
  | "sea.nondet" =>
    let s ← siteOf op
    if isBool then return .bind x lty (← atOwnCtx op s!"Sea.nondetBool {s}")
    return .bind x lty (← atOwnCtx op s!"Sea.nondet {← intWidth rty name} {s}")
  | "sea.assume" => return .assume (a 0)
  | "sea.assert" =>
    let k := (← get).asserts
    modify fun s => { s with asserts := k + 1 }
    return .check k (a 0)
  | "sea.ptr.null" => return .pure x lty "Ptr.null"
  | "sea.ptr.add" => return .pure x lty s!"{a 0}.add {← asU64 (o 1)}"
  | "sea.ptr.base" => return .pure x lty s!"Ptr.mk {a 0}.obj 0"
  | "sea.ptr.index" =>
    let some c := op.intAttr? "offset"
      | problem "sea.ptr.index without an integer offset"; return .eff ""
    let strides := match op.attr? "strides" with
      | some (.array _ vs) => vs
      | _ => #[]
    if strides.size + 1 != op.operands.size then
      problem "sea.ptr.index: strides do not match the indices"
    let mut terms : Array String := #[]
    for i in [1:op.operands.size] do
      let v := o i
      let iv ← match ← tyOf v with
        | .int 64 => pure (valName v)
        | .int w => if w < 64 then pure s!"({← asBv v}.signExtend 64)"
                    else do problem "sea.ptr.index: an index wider than 64 bits"; pure ""
        | t => do problem s!"sea.ptr.index: an index of type {t}"; pure ""
      let s := strides[i - 1]?.getD 0
      terms := terms.push (if s == 1 then iv else s!"{iv} * {bvLit s 64}")
    if c != 0 then terms := terms.push (bvLit c 64)
    if terms.isEmpty then return .pure x lty (a 0)
    return .pure x lty s!"{a 0}.add ({" + ".intercalate terms.toList})"
  | "sea.ptr.cmp" =>
    let some p := (op.intAttr? "predicate").bind predName
      | problem "sea.ptr.cmp without a known predicate"; return .eff ""
    if p == "eq" then return .pure x lty s!"{a 0} == {a 1}"
    if p == "ne" then return .pure x lty s!"{a 0} != {a 1}"
    return .bind x lty s!"Sea.ptrCmp .{p} {a 0} {a 1}"
  | "sea.ptr.dereferenceable" =>
    return .bind x lty s!"Sea.ptrDeref {a 0} {← asU64 (o 1)}"
  | "sea.ptr.nondet" => noObjCtx op; return .bind x lty s!"Sea.ptrNondet {← siteOf op}"
  | "sea.ptr.to_int" =>
    if rty != .int 64 then problem s!"sea.ptr.to_int to {rty}"
    return .bind x lty s!"Sea.ptrToInt {a 0}"
  | "sea.ptr.from_int" =>
    if (← tyOf (o 0)) != .int 64 then problem "sea.ptr.from_int of a non-i64"
    return .bind x lty s!"Sea.ptrFromInt {a 0}"
  | "sea.global" =>
    let some (.sym n) := op.attr? "name"
      | problem "sea.global without a symbol name"; return .eff ""
    let some size := op.intAttr? "size"
      | problem "sea.global without an integer size"; return .eff ""
    return .bind x lty s!"Sea.global {repr n} {bvLit size 64}"
  | "sea.func_addr" =>
    let some (.sym n) := op.attr? "name"
      | problem "sea.func_addr without a symbol name"; return .eff ""
    return .bind x lty s!"Sea.funcAddr {repr n}"
  | "sea.alloca" =>
    noObjCtx op; return .bind x lty s!"Sea.alloca {← asU64 (o 0)} {← siteOf op}"
  | "sea.malloc" =>
    noObjCtx op; return .bind x lty s!"Sea.malloc {← asU64 (o 0)} {← siteOf op}"
  | "sea.mem.nondet" =>
    if let .ok (some f) := rty.memForm then
      if f.keyIdx then problem keyedInputs
      return .bind x lty (← atOwnCtx op s!"Sea.kmemNondet {f.cell} {← siteOf op}")
    return .bind x lty (← atOwnCtx op s!"Sea.memNondet {← siteOf op}")
  | "sea.mem.const" =>
    match rty.memForm with
    | .ok (some _) => return .pure x lty s!"KMem.const {a 0}"
    | .ok none => return .pure x lty s!"Mem.const {a 0}"
    | .error m => problem s!"unsupported memory: {m}"; return .eff ""
  | "sea.shadow.key" =>
    if rty != .key 64 then problem s!"sea.shadow.key of {rty}"
    return .bind x lty s!"Sea.shadowKey {a 0} {a 1}"
  | "sea.load" =>
    if let some f ← memFormOf (o 0) then
      let some n ← kAccessCells f rty | return .eff ""
      return .bind x lty s!"Sea.kload {n} {a 0} {kaddrLit f (a 1)}"
    match rty with
    | .ptr 64 => return .bind x lty s!"Sea.loadPtr {a 0} {a 1}"
    | .int w =>
      if w % 8 != 0 || w == 0 then problem s!"sea.load of i{w}"
      return .bind x lty s!"Sea.load {w / 8} {a 0} {a 1}"
    | t => problem s!"sea.load of {t}"; return .eff ""
  | "sea.store" =>
    if let some f ← memFormOf (o 0) then
      noKTracked op
      let some n ← kAccessCells f (← tyOf (o 2)) | return .eff ""
      return .bind x lty s!"Sea.kstore {n} {a 0} {kaddrLit f (a 1)} {a 2}"
    let st ← match ← tyOf (o 2) with
      | .ptr 64 => pure s!"Sea.storePtr {a 0} {a 1} {a 2}"
      | .int w => do
        if w % 8 != 0 then problem s!"sea.store of i{w}"
        pure s!"Sea.store {w / 8} {a 0} {a 1} {a 2}"
      | t => do problem s!"sea.store of {t}"; pure ""
    if op.hasAttr "tracked" then
      return .bind x lty s!"(Mem.track · {a 1}) <$> {st}"
    return .bind x lty st
  | "sea.memset" =>
    if let some f ← memFormOf (o 0) then
      noKTracked op
      checkLen op.name f (o 3)
      let vt ← tyOf (o 2)
      if vt != f.unitTy then
        problem s!"{op.name}: operand %{o 2} of type {vt}, expected {f.unitTy}"
      let v := if f.keyed then s!"((BitVec.replicate {f.cell / 8} {a 2}).setWidth {f.cell})" else a 2
      return .bind x lty s!"Sea.kmemset {a 0} {kaddrLit f (a 1)} {v} {a 3}.toNat"
    if (← tyOf (o 2)) != .int 8 then problem "sea.memset of a non-i8 value"
    return .bind x lty s!"Sea.memset {a 0} {a 1} {a 2} {← asU64 (o 3)}{trackedArg op}"
  | "sea.memmove" =>
    if let some f ← memFormOf (o 0) then
      noKTracked op
      checkLen op.name f (o 4)
      return .bind x lty
        s!"Sea.kmemmove {a 0} {kaddrLit f (a 1)} {a 2} {kaddrLit f (a 3)} {a 4}.toNat"
    return .bind x lty s!"Sea.memmove {a 0} {a 1} {a 2} {a 3} {← asU64 (o 4)}{trackedArg op}"
  | "sea.memhavoc" =>
    if let some f ← memFormOf (o 0) then
      noKTracked op
      if f.keyIdx then problem keyedInputs
      checkLen op.name f (o 2)
      return .bind x lty
        (← atOwnCtx op s!"Sea.kmemhavoc {← siteOf op} {a 0} {kaddrLit f (a 1)} {a 2}.toNat")
    return .bind x lty
      (← atOwnCtx op s!"Sea.memhavoc {← siteOf op} {a 0} {a 1} {← asU64 (o 2)}{trackedArg op}")
  | "sea.mem.fill" =>
    let mf ← memFormOf (o 0)
    let some data ← fillData op (← tyOf (o 0)) | return .eff ""
    if mf.isSome then noKTracked op
    match data, mf with
    | .over n, _ => return .bind x lty s!"Sea.fillOver {a 0} {n}"
    | .cells cells, some f =>
      return .bind x lty s!"Sea.kmemFill {a 0} {kaddrLit f (a 1)} {cellsLit f.cell cells}"
    | .cells cells, none =>
      return .bind x lty s!"Sea.memFill {a 0} {a 1} {cellsLit 8 cells}{trackedArg op}"
  | "sea.mem.is_modified" =>
    if let some _ ← memFormOf (o 0) then noKTrackedOp name
    return .pure x lty s!"{a 0}.isModified {a 1}"
  | "sea.mem.reset_modified" =>
    if let some _ ← memFormOf (o 0) then noKTrackedOp name
    return .pure x lty s!"{a 0}.resetModified {a 1}"
  | "sea.bitcast" =>
    -- a float is its bits: the identity (`PureOp.bitcast`)
    match op.formats with
    | #[some _, none] | #[none, some _] => return .pure x lty (a 0)
    | _ =>
      problem "sea.bitcast other than between a float type and the integer of its width"
      return .eff ""
  | _ =>
    if name.startsWith "sea.fp." then
      problem s!"{name}: sea-bed-gen does not write the sea.fp ops (their meaning is the \
        oracle's interpretation, read by the deep denotation, Program.denote)"
    else problem s!"unsupported op {name}"
    return .eff ""

/-- Whether an op can be part of a join's default precondition: it is
pure, or an assume or an assert (the recipe of `SeaBed.Shallow.Blocks`). -/
def Stmt.isPrefix : Stmt → Bool
  | .pure .. | .assume .. | .check .. => true
  | _ => false

/-! ## Blocks -/

/-- What the generator knows of a block. -/
structure BlockInfo where
  block : Block
  /-- Successor labels with the operands passed to each. -/
  succs : Array (String × Array String)
  /-- Values used by the block's ops, in order of first use. -/
  uses : Array String
  /-- Values the block defines: its arguments and its op results. -/
  defs : Std.HashSet String
  deriving Inhabited

/-- The successors of a terminator with the operands passed to each. -/
def succsOf (op : Op) : GenM (Array (String × Array String)) := do
  match op.name with
  | "sea.br" =>
    return #[(op.successors[0]?.getD "?", op.operands)]
  | "sea.cond_br" =>
    let seg ← match op.attr? "operandSegmentSizes" with
      | some (.array _ vs) =>
        if vs.size == 3 then pure (vs.map Int.toNat)
        else do problem "sea.cond_br: operandSegmentSizes is not an array of 3"; pure #[1, 0, 0]
      | _ => do problem "sea.cond_br without operandSegmentSizes"; pure #[1, 0, 0]
    let nt := seg[1]?.getD 0
    let t := op.operands.extract 1 (1 + nt)
    let f := op.operands.extract (1 + nt) op.operands.size
    return #[(op.successors[0]?.getD "?", t), (op.successors[1]?.getD "?", f)]
  | "sea.halt" | "sea.unreachable" | "sea.loop.next" | "sea.loop.exit" => return #[]
  -- the exits of a sea.loop: no values are passed from this block (the
  -- loop's `sea.loop.exit` passes them)
  | "sea.loop" => return op.successors.map (·, #[])
  | n => problem s!"unsupported terminator {n}"; return #[]

/-- The body block of a `sea.box.all`, if it has one region of one block. -/
def boxBody? (op : Op) : Option Block :=
  match op.regions with
  | #[#[bb]] => some bb
  | _ => none

/-- The values the body of a `sea.box.all` reads from outside the body
(`sea.box.all` is not isolated from above), in order of first use. -/
def boxOuterUses (bb : Block) : Array String := Id.run do
  let mut inner : Std.HashSet String := Std.HashSet.ofArray (bb.args.map (·.1))
  let mut out : Array String := #[]
  for o in bb.ops do
    for v in o.operands do
      if !inner.contains v && !out.contains v then out := out.push v
    for r in o.results do inner := inner.insert r
  return out

/-- The values an op reads: its operands, and for a `sea.box.all` the
values its body reads from outside the body. -/
def opUses (op : Op) : Array String :=
  match boxBody? op with
  | some bb => op.operands ++ (boxOuterUses bb).filter (!op.operands.contains ·)
  | none => op.operands

def blockInfo (b : Block) : GenM BlockInfo := do
  let mut defs : Std.HashSet String := {}
  for (n, t) in b.args do
    defs := defs.insert n
    modify fun s => { s with types := s.types.insert n t }
  let mut uses : Array String := #[]
  let mut seen : Std.HashSet String := {}
  for op in b.ops do
    -- the types of a box body's values; they are not defined in the
    -- block (they are local to the body)
    if let some bb := boxBody? op then
      for (n, t) in bb.args do modify fun s => { s with types := s.types.insert n t }
      for o in bb.ops do
        for (r, t) in o.results.zip o.resultTypes do
          modify fun s => { s with types := s.types.insert r t }
    for v in opUses op do
      if !seen.contains v then
        seen := seen.insert v
        uses := uses.push v
    for (r, t) in op.results.zip op.resultTypes do
      defs := defs.insert r
      modify fun s => { s with types := s.types.insert r t }
  let succs ← match b.ops.back? with
    | some t => succsOf t
    | none => do problem s!"block {b.label} has no terminator"; pure #[]
  return { block := b, succs, uses, defs }

/-- The blocks reachable from the entry, in postorder of a depth-first
search (every block after its successors: a reverse topological order),
or the problem that keeps it from existing: a loop (through a block on
a cycle) or a branch to a label that is not a block of the program. -/
partial def postorder (infos : Std.HashMap String BlockInfo) (entry : String) :
    Except String (Array String) := do
  let rec visit (l : String) (onPath : Std.HashSet String) (done : Std.HashSet String)
      (out : Array String) : Except String (Std.HashSet String × Array String) := do
    if done.contains l then return (done, out)
    if onPath.contains l then throw s!"a loop through block {l}"
    let some bi := infos.get? l | throw s!"a branch to an undefined block ^{l}"
    let mut d := done
    let mut o := out
    for (s, _) in bi.succs do
      (d, o) ← visit s (onPath.insert l) d o
    return (d.insert l, o.push l)
  let (_, out) ← visit entry {} {} #[]
  return out

/-- The numeric part of a value name, for a stable parameter order. -/
def nameKey (s : String) : Nat × String :=
  ((s.takeWhile Char.isDigit).toString.toNat?.getD 0, s)

def sortNames (xs : Array String) : Array String :=
  xs.qsort fun a b =>
    let (na, sa) := nameKey a
    let (nb, sb) := nameKey b
    na < nb || (na == nb && sa < sb)

/-- The Lean text of a statement as a `do` line. -/
def Stmt.line : Stmt → String
  | .pure x t e => s!"let {x} : {t} := {e}"
  | .bind x t e => s!"let {x} : {t} ← {e}"
  | .eff e => e
  | .assume c => s!"Sea.assume {c}"
  | .check k c => s!"Sea.check {k} {c}"
  | .term e => e
  | .observe l x => s!"Sea.observe {repr l} {x}"
  | .box x e => s!"let {x} : Bool ← {e}"

/-- The default precondition of a join from its statements: the weakest
precondition of its leading pure ops, assumes and asserts for the
postcondition `True` (`SeaBed.Shallow.Blocks`). Lets whose value is not
used are dropped, and `True` is simplified away. Returns the lines of a
`Prop` term. -/
def defaultPre (stmts : Array Stmt) : Array String := Id.run do
  let pre := stmts.toList.takeWhile Stmt.isPrefix
  -- Built back to front: `body` is the condition after the statement.
  let mut body : List String := []   -- empty means `True`
  for s in pre.reverse do
    match s with
    | .check _ c =>
      body := if body.isEmpty then [s!"{c} = true"] else s!"{c} = true ∧" :: body
    | .assume c =>
      body := if body.isEmpty then [] else s!"{c} = true →" :: body
    | .pure x t e =>
      let used := body.any fun l =>
        (l.splitOn x).length > 1 &&
        -- a whole-word occurrence: not followed by a digit or letter
        ((l.splitOn x).drop 1).any fun rest =>
          match rest.toList.head? with
          | some ch => !(ch.isAlphanum || ch == '_')
          | none => true
      if used then body := s!"let {x} : {t} := {e}" :: body
    | _ => pure ()
  return (if body.isEmpty then #["True"] else body.toArray)

/-- `first` followed by `items`, separated by spaces, broken into lines
of at most 100 characters; continuation lines start with `indent`. -/
def wrapWords (first : String) (items : Array String) (indent : String) (last : String := "") :
    String := Id.run do
  let mut lines : Array String := #[]
  let mut cur := first
  for it in items do
    if cur.length + 1 + it.length > 100 && cur != first && cur != indent then
      lines := lines.push cur
      cur := indent ++ it
    else
      cur := if cur.isEmpty || cur == indent then cur ++ it else cur ++ " " ++ it
  if cur.length + last.length > 100 && !last.isEmpty then
    lines := lines.push cur
    cur := indent ++ last.trimAsciiStart.toString
  else cur := cur ++ last
  return "\n".intercalate (lines.push cur).toList

/-- A location as a trace prints it, `"<line>:<col>"`. -/
def locText (l : Nat × Nat) : String := s!"{l.1}:{l.2}"

/-- A statement in trace mode (`SeaBed.Deep.Trace`), at location `loc`.
`sea-run --trace` prints integers and pointers, not memory versions: a
pure op logs its value (`Sea.val`) unless it is a memory; an op with an
effect records its location, and logs its value unless it is a memory
(`Sea.traced`, `Sea.step`). The result is one statement, as in the
plain program. A value that is not logged this way makes the traces of
a run differ in length, which the conformance driver reports. -/
def Stmt.traced (loc : String) : Stmt → Stmt
  | .pure x t e => if isMemLeanTy t then .pure x t e else .bind x t s!"Sea.val {repr loc} ({e})"
  | .bind x t e =>
    let f := if isMemLeanTy t then "Sea.step" else "Sea.traced"
    .bind x t s!"{f} {repr loc} ({e})"
  | .eff e => .eff s!"Sea.step {repr loc} ({e})"
  | .assume c => .eff s!"Sea.step {repr loc} (Sea.assume {c})"
  | .check k c => .eff s!"Sea.step {repr loc} (Sea.check {k} {c})"
  | s => s

/-- The Lean name of part `k + 1` of block `l` (`k ≥ 1`), when the block is
split. Block labels are `bbN`, so the name cannot clash with a block. -/
def chunkName (l : String) (k : Nat) : String := s!"{blockName l}_part{k + 1}"

/-- The call of part `k + 1` of block `l` with the values `live`. -/
def chunkCall (indent : String) (l : String) (k : Nat) (live : Array String) : String :=
  wrapWords (indent ++ chunkName l k) (live.map valName) (indent ++ "    ")

/-- Cut the statements of a block into parts of at most `n` statements
(`n = 0`: one part). Each part after the first becomes its own def, which
the part before it calls in tail position, with the values live at the
cut as arguments: the values that the rest of the block (its statements
and its terminator, `termUses`) uses and does not define. This is the
shape of a block that ends in `sea.br` to a block with one predecessor,
so the parts mean what the whole block means, and a long block costs
the elaborator and the compiler several short defs instead of one long
one, whose cost grows faster than its length.

`vals` gives, for each statement, the values it uses and defines. The
result has, for each part, the live values at its start (sorted, empty
for the first part) and its statements. -/
def splitBlock (n : Nat) (stmts : Array Stmt) (vals : Array (Array String × Array String))
    (termUses : Array String) : Array (Array String × Array Stmt) := Id.run do
  if n == 0 || stmts.size ≤ n then return #[(#[], stmts)]
  -- live values before each statement, from the end
  let mut live : Std.HashSet String := Std.HashSet.ofArray termUses
  let mut liveAt : Array (Std.HashSet String) := Array.replicate stmts.size {}
  for j in (List.range stmts.size).reverse do
    let (us, ds) := vals[j]!
    for d in ds do live := live.erase d
    for u in us do live := live.insert u
    liveAt := liveAt.set! j live
  let mut out : Array (Array String × Array Stmt) := #[]
  let mut i := 0
  while i < stmts.size do
    let cut := if i == 0 then #[] else sortNames liveAt[i]!.toArray
    out := out.push (cut, stmts.extract i (i + n))
    i := i + n
  return out

/-- The generated Lean for one program, or the problems that prevent it. -/
structure GenResult where
  /-- The Lean source, when the program is supported. -/
  source : Option String
  /-- The problems, one line each. -/
  problems : Array String
  blocks : Nat
  joins : Nat

/-- The ops that sea-mlir's verifier refuses in a `sea.loop` body: they
create or name an object (PureLoops.md, section 1), or end the run. -/
def forbiddenInLoop : List String :=
  ["sea.alloca", "sea.malloc", "sea.ptr.nondet", "sea.global", "sea.segment", "sea.halt",
   "sea.unreachable"]

/-- The print ops. They write to sea-mlir's print resource and have no
effect on the state, the status, the oracle or the run location, so the
generator and the checker drop them after checking that their operands
are defined values. -/
def printOps : List String :=
  ["sea.print", "sea.print.mem", "sea.print.scope", "sea.print.end"]

/-- Why a print op is refused although its operands are defined, if it
is: sea-mlir requires zero results, regions and successors of every
print op, and no operands on `sea.print.scope` and `sea.print.end`. -/
def printShapeProblem (op : Op) : Option String :=
  if !op.results.isEmpty || !op.regions.isEmpty || !op.successors.isEmpty then
    some s!"{op.name} with results, regions or successors (sea-mlir: requires zero)"
  else if (op.name == "sea.print.scope" || op.name == "sea.print.end") && !op.operands.isEmpty then
    some s!"{op.name} with operands (sea-mlir: requires none)"
  else none

/-! ## Sites -/

/-- The ops with a site (sea-mlir's `NondetSiteOpInterface`). -/
def siteOps : List String :=
  ["sea.nondet", "sea.struct.nondet", "sea.mem.nondet", "sea.memhavoc", "sea.alloca",
   "sea.malloc", "sea.ptr.nondet"]

/-- The text of a `ctx` attribute with its `: i64` types dropped, so that
`[3 : i64, -1 : i64]` and `[3, -1]` are one key; empty without one. -/
def ctxKey (op : Op) : String :=
  match op.attr? "ctx" with
  | some (.other t) =>
    (t.replace ": i64" "").replace " " ""
  | some a => toString (repr a)
  | none => ""

/-- sea-mlir's `ProgramOp::verifyRegions`: (site, context) is unique in a
program, over all its regions (loop bodies and summary regions
included): a second site op with the same site and `ctx` is a problem,
`duplicate nondet site 1 ctx [*]`. -/
partial def checkSiteKeys (blocks : Array Block) : GenM Unit := do
  let rec walk (bs : Array Block) (seen : Std.HashSet (Int × String)) :
      GenM (Std.HashSet (Int × String)) := do
    let mut seen := seen
    for b in bs do
      for op in b.ops do
        if siteOps.contains op.name then
          if let some site := op.intAttr? "site" then
            let key := (site, ctxKey op)
            if seen.contains key then
              problem (s!"duplicate nondet site {site}" ++
                (if key.2.isEmpty then "" else s!" ctx {key.2.replace "-1" "*"}"))
            seen := seen.insert key
        for r in op.regions do seen ← walk r seen
    return seen
  discard <| walk blocks {}

/-! ## Loop summaries -/

/-- The sea ops whose operands and results are all integers (or that
have none) but that have an effect, which sea-mlir's verifier refuses
in a summary region as "an op with effects" (`summaryOpRefusal`; they
are not memory-effect free). -/
def summaryEffectOps : List String :=
  ["sea.nondet", "sea.assume", "sea.assert", "sea.print", "sea.print.mem", "sea.print.scope", "sea.print.end",
   "sea.tracking_on", "sea.tracking_off", "sea.free"]

/-- The terminators of sea programs other than `sea.yield`. -/
def nonYieldTerminators : List String :=
  ["sea.br", "sea.cond_br", "sea.halt", "sea.unreachable", "sea.loop", "sea.loop.next",
   "sea.loop.exit"]

/-- Why `op` may not be in a summary region (`inv`, `post j`) of a
`sea.loop`, or none: sea-mlir's `summaryOpRefusal` (SeaOps.cpp, at
fa8f224), in its order. The ops are pure integer ops, so Inv and Post_j
cannot fail. `last` says whether the op ends the block; `tyOf'` gives
the operand types. `sea.loop.next` and `sea.loop.exit` are refused by
their own verifier first, with its message. -/
def summaryOpRefusal (op : Op) (last : Bool) (tyOf' : String → Ty) : Option String :=
  let isInt : Ty → Bool := fun | .int _ => true | _ => false
  if op.name == "sea.loop.next" || op.name == "sea.loop.exit" then
    some "only in the body of its sea.loop (not in a summary region)"
  else if op.name == "sea.yield" then
    if last then none else some "a sea.yield before the end"
  else if !op.name.startsWith "sea." then some "an op of another dialect"
  else if !op.regions.isEmpty || !op.successors.isEmpty || nonYieldTerminators.contains op.name then
    some "control flow or a nested region"
  else if summaryEffectOps.contains op.name then
    some "an op with effects (nondet, assume, assert, store, print)"
  else if !(op.operands.all (isInt ∘ tyOf')) || !(op.resultTypes.all isInt) then
    some "a non-integer operand or result (memory, pointer, address or struct: a load or pointer op could fail)"
  else if op.hasAttr "nsw" || op.hasAttr "nuw" then
    some "a no-wrap promise (nsw / nuw)"
  else none

/-- The summary blocks of a loop: `inv`, then each `post j` there is,
with their names in sea-mlir's messages and the argument types sea-mlir
requires: Inv over the `iter` types then the `ins` types, Post_j over
the `ins` types, the `iter` types (the initial state) and the argument
types of exit `j`. `opTy` gives the types of the loop's operands,
`exitTys j` those of exit `j`'s arguments. -/
def summaryBlocks (lp : LoopInfo) (opTy : String → Ty) (exitTys : Nat → Array Ty) :
    Array (String × Block × Array Ty) := Id.run do
  let st := (lp.op.operands.extract 0 lp.nIter).map opTy
  let ins := (lp.op.operands.extract lp.nIter lp.op.operands.size).map opTy
  let mut out := #[]
  if let some b := lp.inv then out := out.push ("inv", b, st ++ ins)
  for (pj, j) in lp.posts.zipIdx do
    if let some b := pj then out := out.push (s!"post {j}", b, ins ++ st ++ exitTys j)
  return out

/-- Check the summary regions of loop `k` (`lp`) as sea-mlir's verifier
does (`LoopOp::verifyRegions`, `verifySummaryRegion`): the block's
argument types, a last op `sea.yield` of one `i1` value, and every op
allowed (`summaryOpRefusal`). Each value a summary op uses must be
defined before it in the block (a summary region sees nothing else:
`sea.loop` is isolated from above, and its regions are siblings). The
types of the block's values are recorded (`tyOf`). `decode` checks an
allowed op further (that sea-bed supports it); the shape of the regions
is checked by `flatten`. -/
def checkSummary (k : Nat) (lp : LoopInfo) (exitTys : Nat → Array Ty)
    (decode : Op → GenM Unit) : GenM Unit := do
  let types0 := (← get).types
  for (what, b, want) in summaryBlocks lp (fun v => types0.getD v (.other "?")) exitTys do
    let pre := s!"sea.loop {k}: {what}"
    -- `sea.loop.next` / `sea.loop.exit` fail their own verifier first
    if let some op := b.ops.find? fun op => op.name == "sea.loop.next" || op.name == "sea.loop.exit" then
      problem s!"{op.name} in the {what} region of loop {k}: only in the body of its sea.loop (not in a summary region)"
      continue
    for (n, t) in b.args do modify fun s => { s with types := s.types.insert n t }
    for op in b.ops do
      for (r, t) in op.results.zip op.resultTypes do
        modify fun s => { s with types := s.types.insert r t }
    if b.args.map (·.2) != want then
      problem (pre ++ " region arguments must be " ++ (if what == "inv" then
        "the iter types followed by the ins types" else
        "the ins types, the iter types (the initial state) and the exit's argument types") ++
        s!": got {b.args.toList.map (·.2)}, expected {want.toList}")
      continue
    match b.ops.back? with
    | some y =>
      if y.name != "sea.yield" then
        problem s!"{pre} region must end with sea.yield"; continue
    | none => problem s!"{pre} region must end with sea.yield"; continue
    let types := (← get).types
    let tyOf' (v : String) : Ty := types.getD v (.other "?")
    let mut defined : Std.HashSet String := Std.HashSet.ofArray (b.args.map (·.1))
    let mut ok := true
    for (op, i) in b.ops.zipIdx do
      match summaryOpRefusal op (i + 1 == b.ops.size) tyOf' with
      | some why =>
        problem s!"{op.name} not allowed in a sea.loop summary ({what}) of loop {k}: {why}"
        ok := false
      | none => pure ()
      for v in op.operands do
        if !defined.contains v then
          problem s!"{pre} region uses %{v}, not defined before it in the region"
          ok := false
      for r in op.results do defined := defined.insert r
    if !ok then continue
    let y := b.ops.back!
    if y.operands.size != 1 || !y.results.isEmpty || tyOf' (y.operands[0]!) != .int 1 then
      problem s!"{pre} region: sea.yield must yield one i1 value"
    for op in b.ops.pop do decode op

/-- The problem of a `sea.loop` body block that ends in `sea.yield`, as
sea-mlir's verifier words it. -/
def yieldInBody : String :=
  "sea.yield in a sea.loop body (the body ends with sea.loop.next or sea.loop.exit; sea.yield ends a summary region)"

/-! ## Boxes -/

/-- The sea ops that are not memory-effect free and have no memory
result, which sea-mlir refuses in a `sea.box.all` body as "an op with
effects" (`boxBodyRefusal`, lib/Dialect/Sea/SeaOps.cpp at 067e18ac). -/
def boxEffectOps : List String :=
  ["sea.nondet", "sea.struct.nondet", "sea.assume", "sea.assert", "sea.alloca", "sea.malloc",
   "sea.free", "sea.ptr.nondet", "sea.print", "sea.print.mem", "sea.print.scope", "sea.print.end",
   "sea.tracking_on", "sea.tracking_off"]

/-- Why `op` may not be in the body of a `sea.box.all`, or none: sea-mlir's
`boxBodyRefusal` (SeaOps.cpp at 067e18ac), in its order. `last` says
whether the op ends the body. A read of a dialect lowered to sea
(`seaimp.load`), which sea-mlir admits, is an op of another dialect
here: sea-bed does not read `seaimp`. -/
def boxBodyRefusal (op : Op) (last : Bool) : Option String :=
  if op.name == "sea.yield" then
    if last then none else some "a sea.yield before the end"
  else if !op.regions.isEmpty then some "a nested region"
  else if !op.successors.isEmpty || nonYieldTerminators.contains op.name then
    some "control flow"
  else if !op.name.startsWith "sea." then some "an op of another dialect"
  else if ["sea.segment", "sea.global", "sea.func_addr"].contains op.name then
    some "an op that names an object (define it outside the box)"
  else if op.resultTypes.any (· matches .mem ..) then
    some "a memory result (no stores, havocs or memories in a box)"
  else if boxEffectOps.contains op.name then
    some "an op with effects (store, nondet, assume, assert, allocation, print)"
  else none

/-- The dense `i64` array attribute `key` of a box op, or a problem. -/
def boxArray (op : Op) (key : String) : GenM (Array Int) := do
  match op.attr? key with
  | some (.array (.int 64) vs) => return vs
  | _ => problem s!"sea.box.all without an i64 array {key}"; return #[]

/-- Check a `sea.box.all` as sea-mlir's op definition and verifier do
(`BoxAllOp::verifyRegions`, SeaOps.cpp at 067e18ac): one region of one
block; 1 or 2 dimensions, each with a lower bound in `[0, 2^63)`, a step
in `[1, 2^63)` and an `i64` upper bound; an `i1` result; a body whose
arguments are one `i64` per dimension, that ends with `sea.yield` of an
`i1`, and whose ops are allowed (`boxBodyRefusal`) and defined before
their uses. `decode` checks an allowed op further (that sea-bed covers
it). Returns the lower bounds and steps when the checks pass. -/
def checkBoxAll (op : Op) (decode : Op → GenM Unit) :
    GenM (Option (Array (Int × Int) × Block)) := do
  let n0 := (← get).errors.size
  let some bb := boxBody? op
    | problem "sea.box.all needs one region of one block"; return none
  let n := op.operands.size
  let lo ← boxArray op "lowerBounds"
  let st ← boxArray op "steps"
  if n < 1 || n > 2 then
    problem s!"sea.box.all needs 1 to 2 dimensions, got {n}"; return none
  if lo.size != n || st.size != n then
    problem "sea.box.all needs one lower bound, step and upper bound per dimension"; return none
  for d in [0:n] do
    if lo[d]! < 0 then
      problem s!"sea.box.all: lower bound of dimension {d} must be in [0, 2^63), got {lo[d]!}"
    if st[d]! < 1 then
      problem s!"sea.box.all: step of dimension {d} must be in [1, 2^63), got {st[d]!}"
  for v in op.operands do
    let t ← tyOf v
    if t != .int 64 then problem s!"sea.box.all: upper bound %{v} of type {t}, expected i64"
  if op.resultTypes.toList != [.int 1] then
    problem s!"sea.box.all with results of types {op.resultTypes.toList}, expected [i1]"
  if bb.args.size != n || !(bb.args.all (·.2 == .int 64)) then
    problem "sea.box.all: body needs one i64 argument per dimension"; return none
  match bb.ops.back? with
  | some y =>
    if y.name != "sea.yield" then problem "sea.box.all: body must end with sea.yield"; return none
    if y.operands.size != 1 || !y.results.isEmpty || (← tyOf y.operands[0]!) != .int 1 then
      problem "sea.box.all: body must yield an i1"; return none
  | none => problem "sea.box.all: body must end with sea.yield"; return none
  let mut defined : Std.HashSet String := Std.HashSet.ofArray (bb.args.map (·.1))
  let mut ok := true
  for (o, i) in bb.ops.zipIdx do
    if let some why := boxBodyRefusal o (i + 1 == bb.ops.size) then
      problem s!"{o.name} not allowed in a sea.box.all body: {why}"
      ok := false
    for v in o.operands do
      if bb.ops.any (·.results.contains v) && !defined.contains v then
        problem s!"value %{v} is used before its definition in a sea.box.all body"
        ok := false
    for r in o.results do defined := defined.insert r
  if !ok then return none
  for o in bb.ops.pop do decode o
  if (← get).errors.size != n0 then return none
  return some (lo.zip st, bb)

/-- A statement of a box body in trace mode: as `Stmt.traced`, except
that a pointer result is not logged. sea-run's interpreter logs a
pointer when the next op of the program starts (`afterValue`), which
the ops of a box body do not do (`execBodyOp`, lib/Interp/Interpreter.cpp
at 067e18ac); integers are logged where they are defined, also in a
box body. -/
def Stmt.tracedBox (loc : String) : Stmt → Stmt
  | .pure x "Ptr" e => .pure x "Ptr" e
  | .bind x "Ptr" e => .bind x "Ptr" s!"Sea.step {repr loc} ({e})"
  | s => s.traced loc

/-- The statement of a `sea.box.all` (checked by `checkBoxAll`):

    let x : Bool ← Sea.boxAll1 fuel lo step ub fun i => do
      <body>
      pure y

(`Sea.boxAll2 fuel lo1 step1 ub1 lo2 step2 ub2 fun i j => do` for two
dimensions), with the loop fuel `fuel` of the program's defs. In trace
mode, `Sea.boxTraced "<loc>" (SeaTr.boxAll1 ... fun i => do ...)`, whose
body logs the indices on entry (`Sea.observe`) and the values of its
ops (`Stmt.tracedBox`). -/
def boxStmt (op : Op) (trace : Bool) : GenM Stmt := do
  let some (bounds, bb) ← checkBoxAll op (fun o => discard (opStmt o)) | return .eff ""
  let x := valName (op.results[0]?.getD "_")
  let mut ss : Array Stmt := #[]
  if trace then
    for ((n, _), l) in bb.args.zip (bb.argLocs.map locText) do
      ss := ss.push (.observe l (valName n))
  for o in bb.ops.pop do
    let st ← opStmt o
    ss := ss.push (if trace then st.tracedBox (locText o.loc) else st)
  let y := valName ((bb.ops.back?.bind (·.operands[0]?)).getD "?")
  let dimArgs := String.join ((bounds.zip op.operands).toList.map fun ((lo, st), ub) =>
    s!" {bvLit lo 64} {bvLit st 64} {valName ub}")
  let m := if trace then "SeaTr" else "Sea"
  let idx := " ".intercalate (bb.args.toList.map (valName ·.1))
  let head := s!"{m}.boxAll{bounds.size} fuel{dimArgs} fun {idx} => do"
  let body := String.join ((ss.map (·.line)).push s!"pure {y}" |>.toList.map ("\n    " ++ ·))
  if trace then
    return .box x s!"Sea.boxTraced {repr (locText op.loc)} ({head}{body})"
  return .box x (head ++ body)

/-! ## Box sets -/

/-- The sea ops that are not memory-effect free and have integer or no
results, which sea-mlir refuses in a `sea.box.set` body as "an op with
effects" (`boxSetBodyRefusal`, lib/Dialect/Sea/SeaOps.cpp at 067e18ac),
and the memory updates and `sea.mem.nondet`, which have effects too
(`sea.load` is pure in sea-mlir and is refused as a non-integer op). -/
def boxSetEffectOps : List String :=
  boxEffectOps ++ ["sea.store", "sea.memset", "sea.memmove", "sea.memhavoc",
    "sea.mem.fill", "sea.mem.nondet", "sea.mem.reset_modified"]

/-- Why `op` may not be in the body of a `sea.box.set`, or none:
sea-mlir's `boxSetBodyRefusal` (SeaOps.cpp at 067e18ac), in its order:
only pure integer ops (no op of another dialect, control flow or nested
region, op with effects, op without one result, non-integer operand or
result, `nsw` / `nuw`). `last` says whether the op ends the body. -/
def boxSetBodyRefusal (op : Op) (last : Bool) (tyOf' : String → Ty) : Option String :=
  let isInt : Ty → Bool := fun | .int _ => true | _ => false
  if op.name == "sea.yield" then
    if last then none else some "a sea.yield before the end"
  else if !op.name.startsWith "sea." then some "an op of another dialect"
  else if !op.regions.isEmpty || !op.successors.isEmpty || nonYieldTerminators.contains op.name then
    some "control flow or a nested region"
  else if boxSetEffectOps.contains op.name then
    some "an op with effects (nondet, assume, assert, store, print)"
  else if op.results.size != 1 then some "an op without one result"
  else if !(op.operands.all (isInt ∘ tyOf')) || !(op.resultTypes.all isInt) then
    some "a non-integer operand or result (a load, a pointer, address, key or struct op)"
  else if op.hasAttr "nsw" || op.hasAttr "nuw" then some "a no-wrap promise (nsw / nuw)"
  else none

/-- A `sea.box.set` that passed `checkBoxSet`: the form of its memory
(none for the data byte memory), `log2` of its stride, and its body. -/
structure BoxSetShape where
  form : Option MemForm
  lg : Nat
  body : Block

/-- Check a `sea.box.set` as sea-mlir's op definition, its verifier
(`BoxSetOp::verifyRegions`, SeaOps.cpp at 067e18ac) and
`verifyShadowMemories` (ShadowMemory.cpp) do, and refuse what sea-bed
does not model: one region of one block; operands a memory, an address of
its index type and an `i64` count, and a result of the memory's type;
a memory sea-bed reads (`Ty.memForm`: no word layout, `box-set.layout`)
that is not key-indexed (`box-set.key-index`); a stride that is a power of two in
`[1, 2^62]` (a positive `i64`, `box-set.stride`), and 1 on a data memory
of the exact layout (`box-set.stride-layout`); no `tracked` on a `KMem`
(modification tracking is not modelled there); a body with one `i64`
argument that ends with `sea.yield` of a value of the memory's cell type
(`box-set.value-type`), whose ops are pure integer ops
(`boxSetBodyRefusal`, `box-set.body`) defined before their uses. `decode`
checks an allowed op further (that sea-bed covers it as a pure op). -/
def checkBoxSet (op : Op) (decode : Op → GenM Unit) : GenM (Option BoxSetShape) := do
  let n0 := (← get).errors.size
  let some bb := boxBody? op
    | problem "sea.box.set needs one region of one block"; return none
  if op.operands.size != 3 || op.results.size != 1 then
    problem "sea.box.set needs a memory, an address and a count, and one result"; return none
  let mt ← tyOf op.operands[0]!
  let form ← match mt.memForm with
    | .ok f => pure f
    | .error m => do problem s!"unsupported memory %{op.operands[0]!}: {m}"; return none
  if op.resultTypes[0]! != mt then
    problem s!"sea.box.set: result of type {op.resultTypes[0]!}, expected {mt}"
  let cell := match form with
    | some f => f.cell
    | none => 8
  if let some f := form then
    if f.keyIdx then
      problem "sea.box.set of a key-indexed (pair-keyed shadow) memory (sea-mlir's verifier refuses it: box-set.key-index)"
      return none
    noKTracked op
  let adt ← tyOf op.operands[1]!
  if adt != .ptr 64 then problem s!"sea.box.set: address %{op.operands[1]!} of type {adt}, expected !sea.ptr<64>"
  let nt ← tyOf op.operands[2]!
  if nt != .int 64 then problem s!"sea.box.set: count %{op.operands[2]!} of type {nt}, expected i64"
  let s : Int ← match op.attr? "stride" with
    | none => pure 1
    | some (.int v _) => pure v
    | some _ => do problem "sea.box.set: stride must be an integer"; return none
  if s < 1 || s ≥ 2 ^ 63 || s.toNat != 2 ^ s.toNat.log2 then
    problem s!"sea.box.set: stride must be a power of two in [1, 2^62], got {s} (box-set.stride)"
    return none
  let lg := s.toNat.log2
  let exactData := match form with
    | none => true
    | some f => !f.keyed && !f.shadow
  if lg > 0 && exactData then
    problem s!"sea.box.set with stride {s} on a data memory of the exact layout (sea-mlir refuses it: box-set.stride-layout; strides need a keyed or a shadow memory)"
  if bb.args.size != 1 || bb.args[0]!.2 != .int 64 then
    problem "sea.box.set: body needs one i64 argument"; return none
  match bb.ops.back? with
  | some y =>
    if y.name != "sea.yield" then problem "sea.box.set: body must end with sea.yield"; return none
    if y.operands.size != 1 || !y.results.isEmpty then
      problem "sea.box.set: body must yield one value"; return none
    let yt ← tyOf y.operands[0]!
    if yt != .int cell then
      problem s!"sea.box.set: body must yield the memory's cell type i{cell}, got {yt} (box-set.value-type)"
      return none
  | none => problem "sea.box.set: body must end with sea.yield"; return none
  let types := (← get).types
  let tyOf' (v : String) : Ty := types.getD v (.other "?")
  let mut defined : Std.HashSet String := Std.HashSet.ofArray (bb.args.map (·.1))
  let mut ok := true
  for (o, i) in bb.ops.zipIdx do
    if let some why := boxSetBodyRefusal o (i + 1 == bb.ops.size) tyOf' then
      problem s!"{o.name} not allowed in a sea.box.set body: {why} (box-set.body)"
      ok := false
    for v in o.operands do
      if bb.ops.any (·.results.contains v) && !defined.contains v then
        problem s!"value %{v} is used before its definition in a sea.box.set body"
        ok := false
    for r in o.results do defined := defined.insert r
  if !ok then return none
  for o in bb.ops.pop do decode o
  if (← get).errors.size != n0 then return none
  return some { form, lg, body := bb }

/-- A body op that sea-bed does not cover as a pure op. -/
def boxSetNotPure (o : Op) : String :=
  s!"{o.name} in a sea.box.set body (sea-bed covers pure integer ops there)"

/-- The statement of a `sea.box.set` (checked by `checkBoxSet`):

    let x : Mem ← Sea.boxSet m p n tracked fun t =>
      let v : BitVec 8 := ...
      v

(`Sea.kboxSet m addr n lg fun t => ...` for a `KMem`). In trace mode,
`Sea.boxSetTraced "<loc>" (Sea.boxSetCells n lg) (fun t => do ...) (...)`,
whose second function logs the index and the body's values at every
written cell, as sea-run does (`SeaBed.Deep.Trace`). -/
def boxSetStmt (op : Op) (trace : Bool) : GenM Stmt := do
  let some sh ← checkBoxSet op (fun o => do
      match ← opStmt o with
      | .pure .. => pure ()
      | .eff "" => pure ()  -- its problem is reported
      | _ => problem (boxSetNotPure o)) | return .eff ""
  let bb := sh.body
  let a (i : Nat) : String := valName (op.operands[i]?.getD "?")
  let x := valName (op.results[0]?.getD "_")
  let lty := (leanTy (op.resultTypes[0]?.getD (.other "?"))).getD "?"
  let t := valName bb.args[0]!.1
  let y := valName ((bb.ops.back?.bind (·.operands[0]?)).getD "?")
  let mut lets : Array String := #[]
  let mut tlines : Array String := #[]
  for o in bb.ops.pop do
    if let .pure v ty e ← opStmt o then
      lets := lets.push s!"let {v} : {ty} := {e}"
      tlines := tlines.push s!"let {v} : {ty} ← Sea.val {repr (locText o.loc)} ({e})"
  let fnText (ind : String) : String :=
    s!"fun {t} =>" ++ String.join ((lets.push y).toList.map fun l => "\n" ++ ind ++ l)
  let call (ind : String) : String := match sh.form with
    | none => s!"Sea.boxSet {a 0} {a 1} {a 2} {op.hasAttr "tracked"} {fnText ind}"
    | some f => s!"Sea.kboxSet {a 0} {kaddrLit f (a 1)} {a 2} {sh.lg} {fnText ind}"
  if !trace then return .bind x lty (call "    ")
  let idxLoc := locText (bb.argLocs[0]?.getD (0, 0))
  let tbody := (#[s!"Sea.observe {repr idxLoc} {t}"] ++ tlines).push "pure ()"
  let tfun := s!"fun {t} => do" ++ String.join (tbody.toList.map ("\n      " ++ ·))
  return .bind x lty
    s!"Sea.boxSetTraced {repr (locText op.loc)} (Sea.boxSetCells {a 2} {sh.lg}) ({tfun})\n    ({call "      "})"

/-- The Lean type of a tuple of values of the types `ts`, as `Kinds.T`
nests it: `Unit`, the one type, or `A × B × C`. -/
def tupleTy (ts : Array Ty) : String :=
  match ts.toList with
  | [] => "Unit"
  | [t] => (leanTy t).getD "?"
  | ts => " × ".intercalate (ts.map fun t => (leanTy t).getD "?")

/-- The Lean type of a loop's exits, as `Exits.T` nests it: `Empty`, the
one exit's tuple, or `A ⊕ B ⊕ C`. -/
def exitsTy (es : Array (Array Ty)) : String :=
  match es.toList with
  | [] => "Empty"
  | [e] => tupleTy e
  | es => " ⊕ ".intercalate (es.map fun e => match e.toList with
      | [] | [_] => tupleTy e
      | _ => s!"({tupleTy e})")

/-- The tuple of the values `vs`, as Lean writes it. -/
def tupleExpr (vs : Array String) : String :=
  match vs.toList with
  | [] => "()"
  | [v] => v
  | vs => "(" ++ ", ".intercalate vs ++ ")"

/-- Component `i` of a tuple variable `v` of `n` components. -/
def tupleComp (v : String) (n i : Nat) : String :=
  if n ≤ 1 then v
  else String.join (List.replicate i ".2") |> (v ++ ·) |> fun s => if i + 1 < n then s ++ ".1" else s

/-- Exit `j` of `n` with the value `e`, as `Exits.T` injects it. -/
def exitInj (n j : Nat) (e : String) : String :=
  if n ≤ 1 then e
  else
    let inner := if j + 1 < n then s!".inl {e}" else s!".inr {e}"
    let depth := if j + 1 < n then j else n - 2
    (List.range depth).foldl (fun acc _ => s!".inr ({acc})") inner

/-- The pattern of exit `j` of `n` (`n ≥ 2`), binding `v`. -/
def exitPat (n j : Nat) : String := exitInj n j "v"

/-- Generate the Lean file of a program. `modName` is the namespace of
the program's definitions.

With `trace`, the file prints the run's values as `sea-run --trace`
does (`SeaBed.Deep.Trace`): the blocks are written in the trace monad
`SeaTr`, each op is wrapped with its location (`Stmt.traced`), so that
its value is logged where it is defined and an op that ends the run is
known; block arguments are logged with `Sea.observe` on entry to their
block (integers first, then pointers, as sea-run binds them). The join
contracts are left out (they are stated over `Sea`), and the `#eval`s
print the traces.
Without `trace` the output is as before.

With `split = n > 0`, a block of more than `n` statements is written as
a chain of defs of at most `n` statements each (`splitBlock`); with
`split = 0` (the default) no block is split.

With `tailClosure`, a def (a block or a part) that has statements and
ends in a call (a branch, or the call of the next part) builds that call
first, as a function of the values the def defines and the call passes:

    def bb7 (v1 : Ptr) ... (v900 : Mem) : Sea Unit := do
      let k := Sea.cont fun (v12 : Bool) =>
        if v12 then
          bb8 v1 ... v900
        else
          bb9 v1 ... v900
      let v12 : Bool ← ...
      k v12

It is the same program (`Sea.cont` is the identity), shaped for Lean's
compiler, whose cost on a `do` block is about its length times the
number of values that stay live across it: the values the def only
passes on (`v1 ... v900` above) are then captured once, by `k`, and no
longer by the closure of every statement (see `Sea.cont`). The default
is off; the join contracts read the block's statements, not `k`.

## Loops

A program with `sea.loop` ops (`SeaBed.Deep.Regions`) is written with
`Sea.loop` (`SeaBed.Shallow.Loop`). Every def then takes the loop fuel
`fuel : Nat` first, the iterations each loop may run, and passes it on.
The blocks of the body of loop `k` are defs `loop<k>_<label>` that
compute one iteration, a `Sea (LoopStep S E)`: the state `S` is the
tuple of the `iter` types (`BitVec 32 × Mem`), and the exits `E` the sum
of the exits' tuples (`BitVec 32 ⊕ Unit`), as `SeaBed.Deep.Kinds.T` and
`SeaBed.Deep.Exits.T` nest them. `sea.loop.next` is `pure (.next s)`,
`sea.loop.exit j` is `pure (.exit e)` with `e` injected into exit `j`.
A block that ends in `sea.loop` runs

    let e : E ← Sea.loop fuel (fun x s => loop<k>_<head> fuel s.1 s.2 x) ins iter

and continues at the exit `e` names, with its values. The `#eval`s run
the program with `loopFuel` (`sea-bed-gen --loop-fuel`). In trace mode
the loop is `SeaTr.loop`; the values a loop binds to its head's
arguments are logged on entry and at each `sea.loop.next`, as sea-run
logs them.

A loop's summary regions (`inv`, `post j`) are checked
(`checkSummary`) and not written: the generated program runs the loop
as sea-run does, which ignores summaries. The generator writes Lean,
not `sea.loop` source, so there is nothing to round-trip. -/
def genProgram (p : Program) (modName : String) (trace : Bool := false) (split : Nat := 0)
    (tailClosure : Bool := false) (loopFuel : Nat := 1000000) : GenResult := Id.run do
  let (p, roleProblems) := markShadow p
  let flat := flatten p
  let hasLoops := !flat.loops.isEmpty
  -- a site with a context of its own reads under `Sea.atCtx`
  let hasCtx := flat.regions.any fun r => r.blocks.any fun b => b.ops.any (·.hasAttr "ctx")
  let hasBoxes := flat.regions.any fun r => r.blocks.any fun b =>
    b.ops.any (·.name == "sea.box.all")
  let hasBoxSets := flat.regions.any fun r => r.blocks.any fun b =>
    b.ops.any (·.name == "sea.box.set")
  -- the defs take the loop fuel when a loop or a box is cut by it
  let usesFuel := hasLoops || hasBoxes
  let fuelArgs : Array String := if usesFuel then #["fuel"] else #[]
  let act : GenM (Option String × Nat × Nat) := do
    for m in roleProblems do problem m
    for m in flat.problems do problem m
    let mut infos : Std.HashMap String BlockInfo := {}
    for r in flat.regions do
      for b in r.blocks do
        infos := infos.insert b.label (← blockInfo b)
    let some entry := p.blocks[0]? | problem "a program without blocks"; return (none, 0, 0)
    -- check the types
    for (v, t) in (← get).types.toList do
      if (leanTy t).isNone then problem s!"value %{v} of unsupported type {t}"
    -- the order of each region, and the reachable blocks; a region is
    -- reachable when its loop's block is (parents come before children)
    let mut orders : Array (Array String) := #[]
    let mut reach : Std.HashSet String := {}
    let mut ok := true
    for r in flat.regions do
      let live := match r.loop with
        | none => true
        | some k => reach.contains (flat.loops[k]!).block
      let some e := r.blocks[0]? | orders := orders.push #[]; continue
      if !live then orders := orders.push #[]; continue
      match postorder infos e.label with
      | .ok o =>
        orders := orders.push o
        for l in o do reach := reach.insert l
      | .error m =>
        problem m
        ok := false
        orders := orders.push #[]
        for b in r.blocks do reach := reach.insert b.label
    let order := orders.flatten
    -- after a loop, translate every block, so that all the problems are
    -- reported at once
    if !ok then
      for r in flat.regions do
        for b in r.blocks do reach := reach.insert b.label
    -- the region of each block
    let mut regionOf : Std.HashMap String Nat := {}
    for (r, rid) in flat.regions.zipIdx do
      for b in r.blocks do regionOf := regionOf.insert b.label rid
    -- predecessor counts over reachable blocks
    let mut preds : Std.HashMap String Nat := {}
    for l in order do
      for (s, _) in (infos.get! l).succs do
        preds := preds.insert s (preds.getD s 0 + 1)
    -- free values, in reverse topological order, region by region
    let mut free : Std.HashMap String (Array String) := {}
    for o in orders do
      for l in o do
        let bi := infos.get! l
        let mut fs : Std.HashSet String := {}
        for v in bi.uses do
          if !bi.defs.contains v then fs := fs.insert v
        for (s, _) in bi.succs do
          for v in free.getD s #[] do
            if !bi.defs.contains v then fs := fs.insert v
        free := free.insert l (sortNames fs.toArray)
    if !(free.getD entry.label #[]).isEmpty then
      problem s!"the entry block uses undefined values {free.getD entry.label #[]}"
    for (lp, k) in flat.loops.zipIdx do
      if !(free.getD lp.head #[]).isEmpty then
        problem s!"the body of loop {k} uses values defined outside it: {free.getD lp.head #[]}"
    -- the loop each head belongs to
    let mut headOf : Std.HashMap String Nat := {}
    for (lp, k) in flat.loops.zipIdx do headOf := headOf.insert lp.head k
    let types0 := (← get).types
    let tyOfV (v : String) : Ty := types0.getD v (.other "?")
    -- the types of a loop's state, inputs and exits
    let stateTys (k : Nat) : Array Ty :=
      let lp := flat.loops[k]!
      lp.op.operands.extract 0 lp.nIter |>.map tyOfV
    let exitTys (k : Nat) : Array (Array Ty) :=
      (flat.loops[k]!).exits.map fun l => match infos.get? l with
        | some bi => bi.block.args.map (·.2)
        | none => #[]
    -- the head's arguments, with their locations
    let headArgs (k : Nat) : Array ((String × Ty) × String) :=
      match infos.get? (flat.loops[k]!).head with
      | some bi => bi.block.args.zip (bi.block.argLocs.map locText)
      | none => #[]
    checkSiteKeys p.blocks
    -- the summaries: checked, not generated (sea-run ignores them)
    for (lp, k) in flat.loops.zipIdx do
      checkSummary k lp (fun j => (exitTys k)[j]?.getD #[]) fun op => discard (opStmt op)
    -- statements, in program order so that asserts are numbered in order
    let mut stmts : Std.HashMap String (Array Stmt) := {}
    -- the values each statement uses and defines, for `splitBlock`
    let mut vals : Std.HashMap String (Array (Array String × Array String)) := {}
    for r in flat.regions do
      for b in r.blocks do
        if !reach.contains b.label then continue
        let inBody := r.loop.isSome
        let mut ss := #[]
        let mut vs := #[]
        -- a head's arguments are logged by its loop, not on entry
        if trace && !headOf.contains b.label then
          -- sea-run binds the integer arguments first, then the pointers
          let args := b.args.zip (b.argLocs.map locText)
          for ((n, _), l) in args.filter (fun ((_, t), _) => (t matches .int _) || (t matches .key _)) ++
              args.filter (fun ((_, t), _) => t matches .ptr _) do
            ss := ss.push (.observe l (valName n))
            vs := vs.push (#[n], #[])
        for op in b.ops do
          if inBody && forbiddenInLoop.contains op.name then
            problem s!"{op.name} in a sea.loop body (sea-mlir refuses it: a loop body creates no object and does not end the run)"
          if inBody && op.hasAttr "ctx" then
            problem s!"{op.name} with a ctx in a sea.loop body (sea-mlir's verifier refuses it: the context of a body site is computed when it runs)"
        if inBody && (b.ops.back?.map (·.name)) == some "sea.yield" then
          problem yieldInBody
        -- a use in the block of a value the block defines later
        let bdefs := (infos.get! b.label).defs
        let mut bound : Std.HashSet String := Std.HashSet.ofArray (b.args.map (·.1))
        for op in b.ops do
          for v in op.operands do
            if bdefs.contains v && !bound.contains v then
              problem s!"value %{v} is used before its definition in block ^{b.label}"
          for r in op.results do bound := bound.insert r
        for op in b.ops.pop do
          if printOps.contains op.name then
            if let some m := printShapeProblem op then problem m
            for v in op.operands do discard (tyOf v)
            continue
          if op.name == "sea.box.all" then
            ss := ss.push (← boxStmt op trace)
          else if op.name == "sea.box.set" then
            ss := ss.push (← boxSetStmt op trace)
          else
            let st ← opStmt op
            ss := ss.push (if trace then st.traced (locText op.loc) else st)
          vs := vs.push (opUses op, op.results)
        stmts := stmts.insert b.label ss
        vals := vals.insert b.label vs
    if !(← get).errors.isEmpty then return (none, order.size, 0)
    let types := (← get).types
    let tyStr (v : String) : String := (leanTy (types.getD v (.other "?"))).getD "?"
    let fuelParam : Array String := if usesFuel then #["(fuel : Nat)"] else #[]
    let params (l : String) : Array String :=
      let bi := infos.get! l
      fuelParam ++
      bi.block.args.map (fun (n, t) => s!"({valName n} : {(leanTy t).getD "?"})") ++
      (free.getD l #[]).map fun v => s!"({valName v} : {tyStr v})"
    let paramNames (l : String) : Array String :=
      fuelArgs ++ (infos.get! l).block.args.map (valName ·.1) ++ (free.getD l #[]).map valName
    let call (indent : String) (l : String) (args : Array String) : String :=
      let all := fuelArgs ++ args.map valName ++ (free.getD l #[]).map valName
      wrapWords (indent ++ blockName l) all (indent ++ "    ")
    -- a call with the arguments as Lean expressions
    let callE (indent : String) (l : String) (args : Array String) : String :=
      let all := fuelArgs ++ args ++ (free.getD l #[]).map valName
      wrapWords (indent ++ blockName l) all (indent ++ "    ")
    -- `tailClosure`: the statements `ss` of a def (or a part) whose tail
    -- `e` (written at indentation 4) is a call, with the tail built first
    -- as `k`, a function of the values among `needs` that `ss` defines
    -- (`defs`), and the def ending in `k` applied to them
    let tailFirst (ss : Array Stmt) (defs needs : Array String) (e : String) : Array Stmt :=
      Id.run do
        let defSet := Std.HashSet.ofArray defs
        let mut seen : Std.HashSet String := {}
        let mut bs : Array String := #[]
        for v in needs do
          if defSet.contains v && !seen.contains v then
            seen := seen.insert v
            bs := bs.push v
        let items := if bs.isEmpty then #["()"] else bs.map fun v => s!"({valName v} : {tyStr v})"
        let head := (wrapWords "  let k := Sea.cont fun" items "      " " =>").drop 2 |>.toString
        let tail := if bs.isEmpty then "k ()"
          else (wrapWords "  k" (bs.map valName) "      ").drop 2 |>.toString
        return (#[Stmt.eff (head ++ "\n    " ++ e)] ++ ss).push (.term tail)
    -- the loop whose body region `rid` is
    let loopOfRegion (rid : Nat) : Option Nat := (flat.regions[rid]!).loop
    -- the result type of the defs of region `rid`
    let resultTy (rid : Nat) : String :=
      match loopOfRegion rid with
      | none => "Unit"
      | some k => s!"(LoopStep ({tupleTy (stateTys k)}) ({exitsTy (exitTys k)}))"
    -- the values a loop logs on entry (operand, head argument location):
    -- the integers of the state, its pointers, then the integer and pointer
    -- inputs in order
    let entryObs (k : Nat) : Array (String × String) := Id.run do
      let lp := flat.loops[k]!
      let ha := headArgs k
      let st := (lp.op.operands.extract 0 lp.nIter).zip (ha.extract 0 lp.nIter)
      let ins := (lp.op.operands.extract lp.nIter lp.op.operands.size).zip
        (ha.extract lp.nIter ha.size)
      let isInt := fun (((_, t), _) : (String × Ty) × String) => (t matches .int _) || (t matches .key _)
      let isPtr := fun (((_, t), _) : (String × Ty) × String) => t matches .ptr _
      return (st.filter (isInt ·.2) ++ st.filter (isPtr ·.2) ++
        ins.filter (fun (_, a) => isInt a || isPtr a)).map fun (v, (_, l)) => (v, l)
    -- the values `sea.loop.next` logs: its operands for the state's
    -- integers, then its pointers
    let nextObs (k : Nat) (vs : Array String) : Array (String × String) :=
      let st := vs.zip ((headArgs k).extract 0 (flat.loops[k]!).nIter)
      (st.filter (fun (_, ((_, t), _)) => (t matches .int _) || (t matches .key _)) ++
        st.filter (fun (_, ((_, t), _)) => t matches .ptr _)).map fun (v, (_, l)) => (v, l)
    let observeLines (ind : String) (obs : Array (String × String)) : String :=
      String.join (obs.toList.map fun (v, l) => s!"Sea.observe {repr l} {valName v}\n{ind}")
    let mut out : Array String := #[]
    let mut joins := 0
    for rid in (List.range flat.regions.size).reverse do
      for l in orders[rid]! do
        let bi := infos.get! l
        let term := bi.block.ops.back!
        -- the terminator as the last expression of a `do` block indented by
        -- `ind`: its first line without the indentation, the others with it;
        -- `none` for a terminator that is not a branch
        let branchAt (ind : String) : Option String := match term.name, bi.succs with
          | "sea.br", #[(s, as)] => some ((call ind s as).drop ind.length |>.toString)
          | "sea.cond_br", #[(s, as), (f, bs)] =>
            some s!"if {valName (term.operands[0]?.getD "?")} then\n{call (ind ++ "  ") s as}\n{ind}else\n{call (ind ++ "  ") f bs}"
          | _, _ => none
        -- `sea.loop`, `sea.loop.next` and `sea.loop.exit`, at indentation `ind`
        let loopTerm (ind : String) : Option String :=
          match term.name with
          | "sea.loop" =>
            let k := (flat.loops.findIdx? (·.block == l)).getD 0
            let lp := flat.loops[k]!
            let st := (lp.op.operands.extract 0 lp.nIter).map valName
            let ins := (lp.op.operands.extract lp.nIter lp.op.operands.size).map valName
            let ns := st.size
            let nx := ins.size
            let headCall := (callE "" lp.head
              ((List.range ns).toArray.map (tupleComp "s" ns) ++
                (List.range nx).toArray.map (tupleComp "x" nx))).replace "\n" " "
            let loopFn := if trace then "SeaTr.loop" else "Sea.loop"
            let eTy := exitsTy (exitTys k)
            let first := s!"let e : {eTy} ← {loopFn} fuel (fun x s => {headCall})\n{ind}    {tupleExpr ins} {tupleExpr st}"
            let ne := lp.exits.size
            let argsOf (j : Nat) (v : String) : Array String :=
              let n := (exitTys k)[j]!.size
              (List.range n).toArray.map (tupleComp v n)
            let dispatch :=
              if ne == 0 then "nomatch e"
              else if ne == 1 then (callE ind lp.exits[0]! (argsOf 0 "e")).drop ind.length |>.toString
              else
                "match e with" ++ String.join ((List.range ne).map fun j =>
                  s!"\n{ind}| {exitPat ne j} =>\n" ++ callE (ind ++ "  ") lp.exits[j]! (argsOf j "v"))
            let obs := if trace then observeLines ind (entryObs k) else ""
            some (obs ++ first ++ "\n" ++ ind ++ dispatch)
          | "sea.loop.next" =>
            let k := (loopOfRegion (regionOf.getD l 0)).getD 0
            let v := s!"pure (.next {tupleExpr (term.operands.map valName)})"
            if trace then
              some (observeLines ind (nextObs k term.operands) ++
                s!"Sea.step {repr (locText term.loc)} ({v})")
            else some v
          | "sea.loop.exit" =>
            let k := (loopOfRegion (regionOf.getD l 0)).getD 0
            let j := (term.intAttr? "exit").getD 0 |>.toNat
            let n := (flat.loops[k]!).exits.size
            let inj := exitInj n j (tupleExpr (term.operands.map valName))
            some (if n ≤ 1 then s!"pure (.exit {inj})" else s!"pure (.exit ({inj}))")
          | _ => none
        let termExpr := match branchAt "  ", loopTerm "  ", term.name with
          | some e, _, _ => e
          | none, some e, _ => e
          | none, none, "sea.unreachable" =>
            if trace then s!"Sea.step {repr (locText term.loc)} Sea.unreachable"
            else "Sea.unreachable"
          | none, none, _ =>
            if trace then s!"Sea.step {repr (locText term.loc)} (pure ())" else "pure ()"
        let rty := resultTy rid
        let monad := if trace then s!" : SeaTr {rty} := do" else s!" : Sea {rty} := do"
        let ps := params l
        let argText := if bi.block.args.isEmpty then "" else
          "(" ++ ", ".intercalate (bi.block.args.toList.map fun (n, _) => "%" ++ n) ++ ")"
        -- the values the terminator needs: its operands and the free values
        -- of its successors
        let termUses := term.operands ++ bi.succs.flatMap fun (s, _) => free.getD s #[]
        let allVals := vals.getD l #[]
        let chunks := splitBlock split (stmts.getD l #[]) allVals termUses
        -- The statements of part `k` and its tail: a call of the next part,
        -- or the terminator. With `tailClosure`, a tail that is a call is
        -- built first (`tailFirst`).
        let body (k : Nat) : Array Stmt :=
          let ss := chunks[k]!.2
          let tailAt (ind : String) : Option String :=
            if k + 1 < chunks.size then
              some (wrapWords (ind ++ chunkName l (k + 1)) (fuelArgs ++ (chunks[k + 1]!.1).map valName)
                (ind ++ "    ") |>.drop ind.length |>.toString)
            else branchAt ind
          let needs := if k + 1 < chunks.size then chunks[k + 1]!.1 else termUses
          let start := if chunks.size > 1 then k * split else 0
          let defs := (allVals.extract start (start + ss.size)).flatMap (·.2)
          match tailClosure && !ss.isEmpty, tailAt "    " with
          | true, some e => tailFirst ss defs needs e
          | _, _ => ss.push (.term ((tailAt "  ").getD termExpr))
        -- the chunks after the first, last first, so that each def only
        -- refers to earlier ones
        for k in (List.range chunks.size).reverse do
          if k == 0 then continue
          let live := chunks[k]!.1
          out := out.push s!"/-- Part {k + 1} of `^{l}`. -/"
          out := out.push (wrapWords s!"def {chunkName l k}"
            (fuelParam ++ live.map fun v => s!"({valName v} : {tyStr v})") "    " monad)
          for s in body k do
            out := out.push ("  " ++ s.line)
          out := out.push ""
        let ss := body 0
        let head := wrapWords s!"def {blockName l}" ps "    " monad
        out := out.push s!"/-- `^{l}{argText}`. -/"
        out := out.push head
        for s in ss do
          out := out.push ("  " ++ s.line)
        out := out.push ""
        if preds.getD l 0 ≥ 2 then joins := joins + 1
        if preds.getD l 0 ≥ 2 && !trace then
          let pn := paramNames l
          let app := wrapWords "" pn "      "
          out := out.push s!"/-- The default precondition of the join `^{l}`: its leading asserts and assumes. -/"
          out := out.push (wrapWords s!"def {blockName l}_pre" ps "    " " : Prop :=")
          for line in defaultPre (stmts.getD l #[]) do
            out := out.push ("  " ++ line)
          out := out.push ""
          out := out.push s!"/-- The contract of the join `^{l}` (stated, not proved). -/"
          out := out.push s!"def {blockName l}_spec : Prop :="
          if !ps.isEmpty then out := out.push (wrapWords "  ∀" ps "     " ",")
          let sp := if app.isEmpty then "" else " "
          out := out.push s!"    Sea.SafeFrom ⌜{blockName l}_pre{sp}{app}⌝\n      ({blockName l}{sp}{app})"
          out := out.push ""
    -- a keyed, shadow or key-indexed memory is a `KMem`
    let hasKMem := types.toList.any fun (_, t) => t.memForm matches .ok (some _)
    let header := #[
      s!"-- Generated by sea-bed-gen from the sea program @{p.name}. Do not edit.",
      "import SeaBed.Shallow.Blocks",
      "import SeaBed.Shallow.Ops",
      "import SeaBed.Shallow.MemOps",
      "import SeaBed.Shallow.MemFill"] ++
      (if hasLoops || hasCtx then #["import SeaBed.Shallow.Loop"] else #[]) ++
      (if hasBoxes then #["import SeaBed.Shallow.Box"] else #[]) ++
      (if hasBoxSets then #["import SeaBed.Shallow.BoxSet"] else #[]) ++
      (if hasKMem then #["import SeaBed.Shallow.KMem"] else #[]) ++ #[
      "import SeaBed.Deep.Inputs"] ++
      (if trace then #["import SeaBed.Deep.Trace"] else #[]) ++ #[
      "",
      "set_option maxRecDepth 100000",
      "set_option maxHeartbeats 0",
      "set_option linter.unusedVariables false",
      "",
      s!"namespace SeaBed.Gen.{modName}",
      "",
      "open SeaBed Std.WP Lean.Order",
      ""]
    let run0 := if usesFuel then s!"({blockName entry.label} {loopFuel})" else blockName entry.label
    let fuelNote := if hasLoops && hasBoxes then
        #[s!"-- Every loop runs at most {loopFuel} iterations, and every sea.box.all at most",
          s!"-- {loopFuel} indices (sea-bed-gen --loop-fuel)."]
      else if hasLoops then
        #[s!"-- Every loop runs at most {loopFuel} iterations (sea-bed-gen --loop-fuel)."]
      else if hasBoxes then
        #[s!"-- Every sea.box.all evaluates at most {loopFuel} indices (sea-bed-gen --loop-fuel)."]
      else #[]
    let footer := if trace then #[
      "-- The traced runs: the all-zero oracle (sea-run's `--missing=zero`), then",
      "-- the sea-run input files named by $SEA_BED_INPUTS, if set."] ++ fuelNote ++ #[
      s!"#eval Sea.reportTraces {run0}",
      "",
      s!"end SeaBed.Gen.{modName}",
      ""] else #[
      "-- The run on the all-zero oracle (sea-run's `--missing=zero`)."] ++ fuelNote ++ #[
      s!"#eval IO.println (Sea.report {run0} Oracle.zero)",
      "-- The runs on the sea-run input files named by $SEA_BED_INPUTS, if set.",
      s!"#eval Sea.reportInputs {run0}",
      "",
      s!"end SeaBed.Gen.{modName}",
      ""]
    return (some ("\n".intercalate (header ++ out ++ footer).toList), order.size, joins)
  let ((src, nb, nj), st) := act.run {}
  return { source := src, problems := st.errors, blocks := nb, joins := nj }

end SeaBed.Deep
