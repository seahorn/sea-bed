-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Gen
import SeaBed.Deep.Parse
import SeaBed.Deep.Denote
import SeaBed.Deep.Roles

/-!
# From the syntax to the core: resolve and check

`checkProgram` turns a parsed `sea.program` into a `Prog`: every SSA
value gets a slot, every block an index (the entry is 0), and every op
is decoded into a `PureOp` or an `EffOp`. It reports the problems the
generator (`SeaBed.Deep.Gen`) reports: unsupported types and ops, a
cycle of blocks (a CFG loop), a branch to a label that is not a block, a
value used where it is not defined. Asserts are numbered as the
generator numbers them, so a denotation and a generated program fail
with the same `Outcome.failed k`.

It also checks what the Lean elaborator checks on the generated file,
the part of sea-opt's verifier that the denotation relies on:

* every operand of an op has the type the op expects, kind and width
  (`PureOp.sig`, `EffOp.sig`), and its results have the op's result
  types; `sea.zext` and `sea.sext` widen, `sea.trunc` narrows, and
  `sea.extract` stays within its operand;
* every branch passes as many values as its target has arguments, each
  of its argument's type, and the condition of `sea.cond_br` is an `i1`;
* every value is defined once, and every use comes after the definition
  in its block, or is in a block that the defining block dominates (the
  generator's free values: a use that is not dominated is free up to
  the entry block).

A `sea.loop` (sea-mlir's pure loop) is read through `flatten`
(`SeaBed.Deep.Regions`): the blocks of every loop body are blocks of the
program, indexed after the program's own, region by region. The checker
checks each region as it checks the program's: its blocks are acyclic, a
nested `sea.loop` is a terminator and not a cycle, and its values are
defined in it (a body reads nothing from outside its loop; the head has
no free values). It also checks the loop ops: the head's arguments have
the `iter` types followed by the `ins` types, `sea.loop.next` passes
values of the `iter` types, `sea.loop.exit j` names an exit of the loop
and passes values of its successor's argument types, and neither is
outside a body. A body makes no object and does not end the run: an
`sea.alloca`, `sea.malloc`, `sea.ptr.nondet`, `sea.global`,
`sea.segment`, `sea.halt` or `sea.unreachable` in a body is reported, as
sea-mlir's verifier refuses it.

A loop's summary regions (`inv`, `post j`) are checked as sea-mlir's
verifier checks them (`flatten`, `checkSummary`), resolved
(`compileSum`) and kept in `Term.loop`; the denotation ignores them. As
sea-mlir's program verifier, a second site op with the same site and
`ctx` is refused (`checkSiteKeys`).

A `sea.box.all` is checked as sea-mlir's verifier checks it
(`checkBoxAll`) and ends its block in the core: the block is split after
it, the box becomes the terminator `Term.box`, and the ops after it a new
block, appended after all others, so that the denotation can cut the box
by the loop fuel. Its body is compiled with slots of its own (`BoxBody`):
first the outer values it reads, then its index arguments and its
results.

A `sea.box.set` is checked as sea-mlir's verifier checks it
(`checkBoxSet`) and is one instruction, `EffOp.boxSet` or
`EffOp.kboxSet`: its operands are the memory, the address, the count and
then the outer values its body reads, and its body (`SetBody`, pure ops
only) has slots of its own as a box body's. A set writes at most `2^20`
cells (sea-run's limit) and its body is total, so it is not cut by the
loop fuel and its block is not split.

A site op with a `ctx` attribute (sea-unroll's copies; an entry may be
the summary entry `*`, `-1` in the generic form) reads at that
context, as sea-run does (`EffOp.nondetAt`, `nondetBoolAt`,
`memNondetAt`, `memhavocAt`); in a loop body sea-mlir's verifier refuses
it, and so does the checker. An `alloca`, `malloc` or `ptr.nondet` with a
`ctx` is refused: sea-run names its object by site and context
(`stack.1.3`), and sea-bed's objects have no context.

The checker accepts some programs that sea-mlir's verifier rejects: it
does not check the memory-version rules of `sea.loop.next` and
`sea.loop.exit` (they pass the last version of each chain) or that a
loop input is not consumed in the body. With functional memory these
programs still have a meaning; that is over-acceptance, not a difference
from sea-run on the programs both accept.

A program it accepts does not reach the `stuck` cases of the denotation
for a wrong kind of operand, an unwritten slot, or a block out of
range; the denotation keeps them, so that a checker bug shows up as
`stuck` and not as a value.

Only the reachable blocks are decoded (with a loop, every block, so that
all problems are reported at once), as in the generator; the types of all
values are checked.
-/

namespace SeaBed.Deep

/-- The pure op or op with an effect of a non-terminator op, with its
operands. -/
inductive Decoded where
  | pure (op : PureOp)
  | eff (op : EffOp)
  | none

/-- The `BinK` of a sea op name and its `i1` form, if any. -/
def binK : String → Option (BinK × Option BoolK)
  | "sea.add" => some (.add, some .xor)
  | "sea.sub" => some (.sub, some .xor)
  | "sea.mul" => some (.mul, some .and)
  | "sea.and" => some (.and, some .and)
  | "sea.or" => some (.or, some .or)
  | "sea.xor" => some (.xor, some .xor)
  | "sea.shl" => some (.shl, none)
  | "sea.lshr" => some (.lshr, none)
  | "sea.urem" => some (.urem, none)
  | "sea.udiv" => some (.udiv, none)
  | "sea.sdiv" => some (.sdiv, none)
  | "sea.srem" => some (.srem, none)
  | "sea.ashr" => some (.ashr, none)
  | "sea.umin" => some (.umin, none)
  | "sea.umax" => some (.umax, none)
  | "sea.smin" => some (.smin, none)
  | "sea.smax" => some (.smax, none)
  | _ => none

def ovfK : String → Option OvfK
  | "sea.uaddo" => some .uadd
  | "sea.saddo" => some .sadd
  | "sea.usubo" => some .usub
  | "sea.ssubo" => some .ssub
  | "sea.umulo" => some .umul
  | "sea.smulo" => some .smul
  | _ => none

def predOf : String → Sea.Pred
  | "eq" => .eq | "ne" => .ne | "slt" => .slt | "sle" => .sle | "sgt" => .sgt
  | "sge" => .sge | "ult" => .ult | "ule" => .ule | "ugt" => .ugt | _ => .uge

/-- The width of an integer operand, an `i1` counting as 1. -/
def opndWidth (v : String) : GenM Nat := do
  match ← tyOf v with
  | .int w => return w
  | t => problem s!"an operand of type {t} where an integer is needed"; return 0

/-- A size or length operand (`asU64` of the generator). -/
def checkU64 (v : String) : GenM Unit := do
  match ← tyOf v with
  | .int w => if w > 64 then problem s!"a {w}-bit size operand"
  | t => problem s!"an operand of type {t} where an integer is needed"

/-- Decode a `sea.fp` op (`SeaBed.Shallow.Float`): its formats from its
own types (`Op.formats`), its rounding mode, predicate or class mask, and
the module's FP environment, which sea-mlir requires on a module with a
`sea.fp` op (`fp.env-missing`). -/
def decodeFp (op : Op) : GenM Decoded := do
  let name := op.name
  let fm := op.formats
  let fmt (i : Nat) : Option FpFormat := (fm[i]?).getD none
  let some e := (← get).fpEnv
    | problem s!"{name} in a module without a valid sea.fp_env (fp.env-missing)"; return .none
  let rm? := (op.intAttr? "roundingmode").bind fun v => RoundingMode.ofNat? v.toNat
  let needRm : GenM (Option RoundingMode) := do
    if rm?.isNone then problem s!"{name} without a known rounding mode"
    return rm?
  let bad := fun (what : String) => do
    problem s!"{name} on {what}"
    return Decoded.none
  let n := op.operands.size
  match name with
  | "sea.fp.add" | "sea.fp.sub" | "sea.fp.mul" =>
    let k := if name == "sea.fp.add" then FpBin.add else if name == "sea.fp.sub" then .sub else .mul
    let some rm ← needRm | return .none
    match fmt 0, fmt 1, fmt 2 with
    | some f, some g, some h => if f == g && g == h && n == 2 then return .eff (.fp e (.bin k rm f))
                                else bad "operands and result of different formats"
    | _, _, _ => bad "non-float operands or result"
  | "sea.fp.fma" =>
    let some rm ← needRm | return .none
    match fmt 0, fmt 1, fmt 2, fmt 3 with
    | some f, some g, some h, some i =>
      if f == g && g == h && h == i && n == 3 then return .eff (.fp e (.fma rm f))
      else bad "operands and result of different formats"
    | _, _, _, _ => bad "non-float operands or result"
  | "sea.fp.convert" =>
    let some rm ← needRm | return .none
    match fmt 0, fmt 1 with
    | some s, some d => if s != d then return .eff (.fp e (.convert rm s d))
                        else bad "one format (a conversion between two formats)"
    | _, _ => bad "a non-float operand or result"
  | "sea.fp.from_si" | "sea.fp.from_ui" =>
    let some rm ← needRm | return .none
    match fmt 0, fmt 1 with
    | none, some f => return .eff (.fp e (.fromInt (name == "sea.fp.from_si") rm
        (← opndWidth (op.operands[0]?.getD "?")) f))
    | _, _ => bad "a float operand or a non-float result"
  | "sea.fp.to_si" | "sea.fp.to_ui" =>
    let some rm ← needRm | return .none
    match fmt 0, fmt 1 with
    | some f, none => return .eff (.fp e (.toInt (name == "sea.fp.to_si") rm f
        (← intWidth (op.resultTypes[0]?.getD (.other "()")) name) (op.hasAttr "saturating")))
    | _, _ => bad "a non-float operand or a float result"
  | "sea.fp.cmp" =>
    let some p := (op.intAttr? "predicate").bind fun v => FCmpPred.ofNat? v.toNat
      | problem s!"{name} without a known predicate"; return .none
    match fmt 0, fmt 1 with
    | some f, some g => if f == g then return .eff (.fp e (.cmp p f))
                        else bad "operands of different formats"
    | _, _ => bad "non-float operands"
  | "sea.fp.class" =>
    let some m := op.intAttr? "mask"
      | problem s!"{name} without an integer mask"; return .none
    if m ≤ 0 || m ≥ 1024 then return ← bad s!"the class mask {m} (1 to 1023)"
    match fmt 0 with
    | some f => return .eff (.fp e (.classify m.toNat f))
    | none => bad "a non-float operand"
  | _ =>
    problem s!"unsupported op {name}"
    return .none

/-- Decode one non-terminator op; the cases and problems are those of the
generator's `opStmt`. -/
def decodeOp (op : Op) : GenM Decoded := do
  let o (i : Nat) : String := op.operands[i]?.getD "?"
  let rty := op.resultTypes[0]?.getD (.other "()")
  let isBool := rty == .int 1
  let name := op.name
  if let some (k, bk) := binK name then
    if (← tyOf (o 0)) == .int 1 then
      match bk with
      | some b => return .pure (.boolBin b)
      | none => problem s!"{name} on i1"; return .none
    return .pure (.bin k (← intWidth rty name))
  if let some k := ovfK name then
    if (← tyOf (o 0)) == .int 1 then problem s!"{name} on i1"
    return .pure (.ovf k (← opndWidth (o 0)))
  match name with
  | "sea.const" =>
    match op.attr? "value", rty with
    | some (.int v _), .int w => return .pure (.const (Val.ofInt w v))
    | _, _ => problem s!"sea.const of {rty}"; return .none
  | "sea.icmp" =>
    let some p := (op.intAttr? "predicate").bind predName
      | problem "sea.icmp without a known predicate"; return .none
    if (← tyOf (o 0)) == .int 1 && (p == "eq" || p == "ne") then
      return .pure (.boolCmp (p == "ne"))
    return .pure (.icmp (predOf p) (← opndWidth (o 0)))
  | "sea.select" =>
    match rty with
    | .int 1 => return .pure (.select .bool)
    | .int w => return .pure (.select (.bv w))
    | .ptr _ => return .pure (.select .ptr)
    | .key _ => problem keySelect; return .none
    | .mem .. =>
      match rty.memForm with
      | .ok (some _) => problem keySelect; return .none
      | _ => return .pure (.select .mem)
    | t => problem s!"sea.select of {t}"; return .none
  | "sea.zext" | "sea.sext" =>
    let w ← intWidth rty name
    if w == 1 then problem s!"{name} to i1"
    let s ← opndWidth (o 0)
    if w ≤ s then problem s!"{name} from i{s} to i{w}, not wider"
    return .pure (if name == "sea.zext" then .zext s w else .sext s w)
  | "sea.trunc" =>
    let w ← intWidth rty name
    let s ← opndWidth (o 0)
    if s ≤ w then problem s!"{name} from i{s} to i{w}, not narrower"
    if w == 1 then return .pure (.truncBool s)
    return .pure (.trunc s w)
  | "sea.bswap" =>
    if isBool then problem s!"{name} on i1"
    return .pure (.bswap (← intWidth rty name))
  | "sea.fshl" | "sea.fshr" =>
    if isBool then problem s!"{name} on i1"
    let w ← intWidth rty name
    return .pure (if name == "sea.fshl" then .fshl w else .fshr w)
  | "sea.ctpop" =>
    if isBool then return .pure .ctpopBool
    return .pure (.ctpop (← intWidth rty name))
  | "sea.concat" => return .pure (.concat (← opndWidth (o 0)) (← opndWidth (o 1)))
  | "sea.extract" =>
    let w ← intWidth rty name
    let some low := op.intAttr? "low"
      | problem "sea.extract without an integer low"; return .none
    let s ← opndWidth (o 0)
    if low < 0 || low.toNat + w > s then problem s!"{name} of i{w} at bit {low} from i{s}"
    if w == 1 then return .pure (.extractBool s low.toNat)
    return .pure (.extract s low.toNat w)
  | "sea.nondet" =>
    let s ← siteOf op
    let c ← ctxOf op
    if isBool then return .eff (match c with | some c => .nondetBoolAt c s | none => .nondetBool s)
    let w ← intWidth rty name
    return .eff (match c with | some c => .nondetAt c w s | none => .nondet w s)
  | "sea.assume" => return .eff .assume
  | "sea.assert" =>
    let k := (← get).asserts
    modify fun s => { s with asserts := k + 1 }
    return .eff (.check k)
  | "sea.ptr.null" => return .pure .ptrNull
  | "sea.ptr.add" => checkU64 (o 1); return .pure .ptrAdd
  | "sea.ptr.base" => return .pure .ptrBase
  | "sea.ptr.index" =>
    let some c := op.intAttr? "offset"
      | problem "sea.ptr.index without an integer offset"; return .none
    let strides := match op.attr? "strides" with
      | some (.array _ vs) => vs
      | _ => #[]
    if strides.size + 1 != op.operands.size then
      problem "sea.ptr.index: strides do not match the indices"
    for i in [1:op.operands.size] do
      match ← tyOf (o i) with
      | .int w => if w > 64 then problem "sea.ptr.index: an index wider than 64 bits"
      | t => problem s!"sea.ptr.index: an index of type {t}"
    return .pure (.ptrIndex strides.toList c)
  | "sea.ptr.cmp" =>
    let some p := (op.intAttr? "predicate").bind predName
      | problem "sea.ptr.cmp without a known predicate"; return .none
    if p == "eq" then return .pure .ptrEq
    if p == "ne" then return .pure .ptrNe
    return .eff (.ptrCmp (predOf p))
  | "sea.ptr.dereferenceable" => checkU64 (o 1); return .eff .ptrDeref
  | "sea.ptr.nondet" => noObjCtx op; return .eff (.ptrNondet (← siteOf op))
  | "sea.ptr.to_int" =>
    if rty != .int 64 then problem s!"sea.ptr.to_int to {rty}"
    return .eff .ptrToInt
  | "sea.ptr.from_int" =>
    if (← tyOf (o 0)) != .int 64 then problem "sea.ptr.from_int of a non-i64"
    return .eff .ptrFromInt
  | "sea.global" =>
    let some (.sym n) := op.attr? "name"
      | problem "sea.global without a symbol name"; return .none
    let some size := op.intAttr? "size"
      | problem "sea.global without an integer size"; return .none
    -- `BitVec.ofInt 64 size`: the value of the generator's `size#64`
    -- (`bvLit`), not the same term
    return .eff (.global n (BitVec.ofInt 64 size))
  | "sea.func_addr" =>
    let some (.sym n) := op.attr? "name"
      | problem "sea.func_addr without a symbol name"; return .none
    return .eff (.funcAddr n)
  | "sea.alloca" => checkU64 (o 0); noObjCtx op; return .eff (.alloca (← siteOf op))
  | "sea.malloc" => checkU64 (o 0); noObjCtx op; return .eff (.malloc (← siteOf op))
  | "sea.mem.nondet" =>
    let s ← siteOf op
    let c ← ctxOf op
    match rty.memForm with
    | .ok (some f) =>
      if f.keyIdx then problem keyedInputs
      return .eff (.kmemNondet f s c)
    | _ => return .eff (match c with | some c => .memNondetAt c s | none => .memNondet s)
  | "sea.mem.const" =>
    match rty.memForm with
    | .ok (some f) => return .pure (.kmemConst f)
    | .ok none => return .pure .memConst
    | .error m => problem s!"unsupported memory: {m}"; return .none
  | "sea.shadow.key" =>
    if rty != .key 64 then problem s!"sea.shadow.key of {rty}"
    return .pure .shadowKey
  | "sea.load" =>
    if let some f ← memFormOf (o 0) then
      let some n ← kAccessCells f rty | return .none
      return .eff (.kload f n)
    match rty with
    | .ptr 64 => return .eff .loadPtr
    | .int w =>
      if w % 8 != 0 || w == 0 then problem s!"sea.load of i{w}"
      return .eff (.load (w / 8))
    | t => problem s!"sea.load of {t}"; return .none
  | "sea.store" =>
    let tr := op.hasAttr "tracked"
    if let some f ← memFormOf (o 0) then
      noKTracked op
      let some n ← kAccessCells f (← tyOf (o 2)) | return .none
      return .eff (.kstore f n)
    match ← tyOf (o 2) with
    | .ptr 64 => return .eff (.storePtr tr)
    | .int w =>
      if w % 8 != 0 then problem s!"sea.store of i{w}"
      return .eff (.store (w / 8) tr)
    | t => problem s!"sea.store of {t}"; return .none
  | "sea.memset" =>
    if let some f ← memFormOf (o 0) then
      noKTracked op
      return .eff (.kmemset f)
    if (← tyOf (o 2)) != .int 8 then problem "sea.memset of a non-i8 value"
    checkU64 (o 3)
    return .eff (.memset (op.hasAttr "tracked"))
  | "sea.memmove" =>
    if let some f ← memFormOf (o 0) then
      noKTracked op
      return .eff (.kmemmove f)
    checkU64 (o 4)
    return .eff (.memmove (op.hasAttr "tracked"))
  | "sea.memhavoc" =>
    let s ← siteOf op
    let c ← ctxOf op
    if let some f ← memFormOf (o 0) then
      noKTracked op
      if f.keyIdx then problem keyedInputs
      return .eff (.kmemhavoc f s c)
    checkU64 (o 2)
    let tr := op.hasAttr "tracked"
    return .eff (match c with | some c => .memhavocAt c s tr | none => .memhavoc s tr)
  | "sea.mem.fill" =>
    let mf ← memFormOf (o 0)
    let some data ← fillData op (← tyOf (o 0)) | return .none
    if mf.isSome then noKTracked op
    match data, mf with
    | .over n, _ => return .eff (.fillOver mf n)
    | .cells cells, some f => return .eff (.kmemFill f cells)
    | .cells cells, none => return .eff (.memFill cells (op.hasAttr "tracked"))
  | "sea.mem.is_modified" =>
    if let some _ ← memFormOf (o 0) then
      noKTrackedOp name
      return .none
    return .pure .isModified
  | "sea.mem.reset_modified" =>
    if let some _ ← memFormOf (o 0) then
      noKTrackedOp name
      return .none
    return .pure .resetModified
  | "sea.bitcast" =>
    -- a float is its bits: the identity between a float type and the
    -- integer type of its width (sea-mlir refuses a bitcast between two
    -- float types, or between two integer types)
    match op.formats with
    | #[some f, none] | #[none, some f] =>
      if (← opndWidth (o 0)) != f.width || rty != .int f.width then
        problem s!"sea.bitcast between {f} and an integer of another width"
      return .pure (.bitcast f.width)
    | _ =>
      problem "sea.bitcast other than between a float type and the integer of its width"
      return .none
  | _ =>
    if name.startsWith "sea.fp." then return ← decodeFp op
    if printOps.contains name then
      if let some m := printShapeProblem op then problem m
      for v in op.operands do discard (tyOf v)
      return .none
    problem s!"unsupported op {name}"
    return .none

/-! ## Types of operands and results -/

/-- The type an operand must have. -/
inductive TyP where
  | is (t : Ty)
  /-- An integer of at most 64 bits, which the op extends to 64 bits (a
  size, a length, an offset of `sea.ptr.add`, an index of
  `sea.ptr.index`). -/
  | upTo64
  deriving BEq

def TyP.admits : TyP → Ty → Bool
  | .is t, u => t == u
  | .upTo64, .int w => 0 < w && w ≤ 64
  | .upTo64, _ => false

instance : ToString TyP where
  toString
    | .is t => toString t
    | .upTo64 => "an integer of at most 64 bits"

def boolTy : Ty := .int 1
def ptrTy : Ty := .ptr 64
def memTy : Ty := .mem (.ptr 64) (.int 8) ""
def keyTy : Ty := .key 64

def Kind.ty : Kind → Ty
  | .bool => boolTy
  | .bv w => .int w
  | .ptr => ptrTy
  | .mem => memTy
  | .kmem f => f.ty
  | .key => keyTy

/-- The type of the address of an access to a memory of the form `f`. -/
def MemForm.addrTy (f : MemForm) : Ty := if f.keyIdx then keyTy else ptrTy

/-- The types of a pure op's operands and of its result: those its
`PureOp.eval` tests. -/
def PureOp.sig : PureOp → List TyP × Ty
  | .const v => ([], match v with | .bool _ => boolTy | .bv w _ => .int w | _ => .other "?")
  | .bin _ w => ([.is (.int w), .is (.int w)], .int w)
  | .boolBin _ => ([.is boolTy, .is boolTy], boolTy)
  | .ovf _ w => ([.is (.int w), .is (.int w)], boolTy)
  | .icmp _ w => ([.is (.int w), .is (.int w)], boolTy)
  | .boolCmp _ => ([.is boolTy, .is boolTy], boolTy)
  | .select k => ([.is boolTy, .is k.ty, .is k.ty], k.ty)
  | .bitcast w => ([.is (.int w)], .int w)
  | .zext src w => ([.is (.int src)], .int w)
  | .sext src w => ([.is (.int src)], .int w)
  | .truncBool src => ([.is (.int src)], boolTy)
  | .trunc src w => ([.is (.int src)], .int w)
  | .bswap w => ([.is (.int w)], .int w)
  | .fshl w => ([.is (.int w), .is (.int w), .is (.int w)], .int w)
  | .fshr w => ([.is (.int w), .is (.int w), .is (.int w)], .int w)
  | .ctpopBool => ([.is boolTy], boolTy)
  | .ctpop w => ([.is (.int w)], .int w)
  | .concat w1 w2 => ([.is (.int w1), .is (.int w2)], .int (w1 + w2))
  | .extractBool src _ => ([.is (.int src)], boolTy)
  | .extract src _ w => ([.is (.int src)], .int w)
  | .ptrNull => ([], ptrTy)
  | .ptrAdd => ([.is ptrTy, .upTo64], ptrTy)
  | .ptrBase => ([.is ptrTy], ptrTy)
  | .ptrIndex strides _ => (.is ptrTy :: strides.map fun _ => .upTo64, ptrTy)
  | .ptrEq | .ptrNe => ([.is ptrTy, .is ptrTy], boolTy)
  | .isModified => ([.is memTy, .is ptrTy], boolTy)
  | .resetModified => ([.is memTy, .is ptrTy], memTy)
  | .memConst => ([.is (.int 8)], memTy)
  | .kmemConst f => ([.is (.int f.cell)], f.ty)
  | .shadowKey => ([.is ptrTy, .is (.int 65)], keyTy)

/-- The types of a `sea.fp` op's operands and result, floats read as
the integers of their width: those its `FpOp.eval` tests. -/
def _root_.SeaBed.FpOp.sig : FpOp → List TyP × List Ty
  | .bin _ _ f => ([.is (.int f.width), .is (.int f.width)], [.int f.width])
  | .fma _ f => ([.is (.int f.width), .is (.int f.width), .is (.int f.width)], [.int f.width])
  | .convert _ src dst => ([.is (.int src.width)], [.int dst.width])
  | .fromInt _ _ w f => ([.is (.int w)], [.int f.width])
  | .toInt _ _ f w _ => ([.is (.int f.width)], [.int w])
  | .cmp _ f => ([.is (.int f.width), .is (.int f.width)], [boolTy])
  | .classify _ f => ([.is (.int f.width)], [boolTy])

/-- The types of an op's operands and of its results (none or one):
those its `EffOp.denote` tests. -/
def EffOp.sig : EffOp → List TyP × List Ty
  | .nondet w _ => ([], [.int w])
  | .nondetBool _ => ([], [boolTy])
  | .assume | .check _ => ([.is boolTy], [])
  | .ptrCmp _ => ([.is ptrTy, .is ptrTy], [boolTy])
  | .ptrDeref => ([.is ptrTy, .upTo64], [boolTy])
  | .ptrNondet _ => ([], [ptrTy])
  | .ptrToInt => ([.is ptrTy], [.int 64])
  | .ptrFromInt => ([.is (.int 64)], [ptrTy])
  | .global .. | .funcAddr _ => ([], [ptrTy])
  | .alloca _ | .malloc _ => ([.upTo64], [ptrTy])
  | .memNondet _ => ([], [memTy])
  | .load n => ([.is memTy, .is ptrTy], [.int (8 * n)])
  | .loadPtr => ([.is memTy, .is ptrTy], [ptrTy])
  | .store n _ => ([.is memTy, .is ptrTy, .is (.int (8 * n))], [memTy])
  | .storePtr _ => ([.is memTy, .is ptrTy, .is ptrTy], [memTy])
  | .memset _ => ([.is memTy, .is ptrTy, .is (.int 8), .upTo64], [memTy])
  | .memmove _ => ([.is memTy, .is ptrTy, .is memTy, .is ptrTy, .upTo64], [memTy])
  | .memhavoc _ _ => ([.is memTy, .is ptrTy, .upTo64], [memTy])
  | .nondetAt _ w _ => ([], [.int w])
  | .nondetBoolAt _ _ => ([], [boolTy])
  | .memNondetAt _ _ => ([], [memTy])
  | .memhavocAt _ _ _ => ([.is memTy, .is ptrTy, .upTo64], [memTy])
  | .kmemNondet f _ _ => ([], [f.ty])
  | .kload f n => ([.is f.ty, .is f.addrTy], [.int (f.cell * n)])
  | .kstore f n => ([.is f.ty, .is f.addrTy, .is (.int (f.cell * n))], [f.ty])
  | .kmemset f => ([.is f.ty, .is f.addrTy, .is f.unitTy, .is f.lenTy], [f.ty])
  | .kmemmove f => ([.is f.ty, .is f.addrTy, .is f.ty, .is f.addrTy, .is f.lenTy], [f.ty])
  | .kmemhavoc f _ _ => ([.is f.ty, .is f.addrTy, .is f.lenTy], [f.ty])
  | .memFill _ _ => ([.is memTy, .is ptrTy], [memTy])
  | .kmemFill f _ => ([.is f.ty, .is f.addrTy], [f.ty])
  | .fillOver (some f) _ => ([.is f.ty, .is f.addrTy], [f.ty])
  | .fillOver none _ => ([.is memTy, .is ptrTy], [memTy])
  -- the outer values a set body reads follow; `checkBoxSet` checks the
  -- three operands and the checker gives the body's ops their slots
  | .boxSet _ _ => ([.is memTy, .is ptrTy, .is (.int 64)], [memTy])
  | .kboxSet f _ _ => ([.is f.ty, .is f.addrTy, .is (.int 64)], [f.ty])
  | .fp _ op => op.sig

/-- Check that the operands and results of `op` have the types `ps` and
`rs`. -/
def checkSig (op : Op) (ps : List TyP) (rs : List Ty) : GenM Unit := do
  if op.operands.size != ps.length then
    problem s!"{op.name} with {op.operands.size} operands, expected {ps.length}"
  else
    for (v, p) in op.operands.toList.zip ps do
      let t ← tyOf v
      if !p.admits t then problem s!"{op.name}: operand %{v} of type {t}, expected {p}"
  if op.results.size != rs.length || op.resultTypes.toList != rs then
    problem s!"{op.name} with results of types {op.resultTypes.toList}, expected {rs}"

/-- Check a branch to `s` that passes the values `as`: as many values as
the block has arguments, each of the argument's type. A label that is
not a block is reported by `postorder`. -/
def checkBranch (infos : Std.HashMap String BlockInfo) (s : String) (as : Array String) :
    GenM Unit := do
  let some ti := infos.get? s | return
  let ps := ti.block.args
  if as.size != ps.size then
    problem s!"a branch to ^{s} with {as.size} values for {ps.size} arguments"
  else
    for (v, (n, t)) in as.zip ps do
      let u ← tyOf v
      if u != t then problem s!"a branch to ^{s} passes %{v} of type {u} for %{n} of type {t}"

/-- The kind of a value of a supported type. -/
def tyKind : Ty → Option Kind
  | .int 1 => some .bool
  | .int w => some (.bv w)
  | .ptr 64 => some .ptr
  | .key 64 => some .key
  | t@(.mem ..) => match t.memForm with
    | .ok none => some .mem
    | .ok (some f) => some (.kmem f)
    | .error _ => none
  | _ => none

/-- A summary block of a `sea.loop`, resolved (`SumRegion`): its values
get slots from 0 in the block, every op is decoded and its types checked
as in a block of the program, and must be a pure op (sea-mlir's
`summaryOpRefusal` keeps out the others; `checkSummary` reports them). -/
def compileSum (b : Block) : GenM SumRegion := do
  let mut slot : Std.HashMap String Nat := {}
  for (n, _) in b.args do slot := slot.insert n slot.size
  for op in b.ops do
    for r in op.results do slot := slot.insert r slot.size
  let sl (v : String) : GenM Nat := do
    match slot.get? v with
    | some i => return i
    | none => problem s!"value %{v} has no slot in its summary region"; return 0
  let mut body : Array Instr := #[]
  for op in b.ops.pop do
    match ← decodeOp op with
    | .pure pop =>
      checkSig op pop.sig.1 [pop.sig.2]
      match op.results[0]? with
      | some r => body := body.push (.pure (← sl r) pop (← op.operands.toList.mapM sl) false
          (locText op.loc))
      | none => problem s!"{op.name} without a result in a sea.loop summary"
    | .eff (.fp ..) => problem s!"{op.name} in a sea.loop summary (sea-bed reads no sea.fp op there)"
    | .eff _ => problem s!"{op.name} in a sea.loop summary: an op with an effect"
    | .none => pure ()
  let result ← sl ((b.ops.back?.bind (·.operands[0]?)).getD "?")
  return { slots := slot.size, params := ← b.args.toList.mapM (sl ·.1), body := body.toList,
           result }

/-- The result of checking a program. -/
structure CheckResult where
  prog : Option Prog
  problems : Array String
  blocks : Nat

/-- Resolve and check a program (see the module docstring). -/
def checkProgram (p : Program) : CheckResult := Id.run do
  let (p, roleProblems) := markShadow p
  let flat := flatten p
  let act : GenM (Option Prog × Nat) := do
    for m in roleProblems do problem m
    for n in p.misplacedFpEnv.eraseDups do
      problem s!"sea.fp_env on {n}: only a builtin.module carries it (fp.env-key)"
    if let some a := p.fpEnv then
      match FpEnv.ofAttr a with
      | .ok e => modify fun s => { s with fpEnv := some e }
      | .error m => problem m
    for m in flat.problems do problem m
    let mut infos : Std.HashMap String BlockInfo := {}
    for r in flat.regions do
      for b in r.blocks do
        if infos.contains b.label then problem s!"block ^{b.label} is defined twice"
        infos := infos.insert b.label (← blockInfo b)
    let some entry := p.blocks[0]? | problem "a program without blocks"; return (none, 0)
    if !entry.args.isEmpty then problem "the entry block has arguments"
    for (v, t) in (← get).types.toList do
      if (leanTy t).isNone then problem s!"value %{v} of unsupported type {t}"
    -- SSA: one definition per value, in the whole program, the summary
    -- regions of loops included
    let mut defined : Std.HashSet String := {}
    let sumBlocks := flat.loops.flatMap fun lp => (#[lp.inv] ++ lp.posts).filterMap id
    -- and the bodies of boxes
    let boxBlocks := (flat.regions.flatMap (·.blocks)).flatMap fun b =>
      b.ops.filterMap fun op =>
        if op.name == "sea.box.all" || op.name == "sea.box.set" then boxBody? op else none
    for b in flat.regions.flatMap (·.blocks) ++ sumBlocks ++ boxBlocks do
      for v in b.args.map (·.1) ++ b.ops.flatMap (·.results) do
        if defined.contains v then problem s!"value %{v} is defined twice"
        defined := defined.insert v
    -- the order of each region from its entry; a loop's region is
    -- reachable when the block of its loop is (parents come first). A
    -- cycle in a region (a loop of the CFG, also in a loop body) is
    -- reported, and then every block is decoded.
    let mut orders : Array (Array String) := #[]
    let mut reach : Std.HashSet String := {}
    let mut acyclic := true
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
        acyclic := false
        orders := orders.push #[]
    if !acyclic then
      for r in flat.regions do
        for b in r.blocks do reach := reach.insert b.label
    let nOrder := orders.foldl (· + ·.size) 0
    -- free values (as in the generator): a use not defined on every path.
    -- A use in a block of a value defined in another block that does not
    -- dominate it is free all the way back to the entry of its region.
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
        free := free.insert l fs.toArray
    if !(free.getD entry.label #[]).isEmpty then
      problem s!"the entry block uses undefined values {sortNames (free.getD entry.label #[])}"
    for (lp, k) in flat.loops.zipIdx do
      if !(free.getD lp.head #[]).isEmpty then
        problem s!"the body of loop {k} uses values defined outside it: {sortNames (free.getD lp.head #[])}"
    -- block indices: the reachable blocks region by region, each in file
    -- order; the entry first
    let mut index : Std.HashMap String Nat := {}
    for r in flat.regions do
      for b in r.blocks do
        if reach.contains b.label then index := index.insert b.label index.size
    -- slots: block arguments and op results of the reachable blocks
    let mut slot : Std.HashMap String Nat := {}
    for r in flat.regions do
      for b in r.blocks do
        if !reach.contains b.label then continue
        for (n, _) in b.args do slot := slot.insert n slot.size
        for op in b.ops do
          for r in op.results do slot := slot.insert r slot.size
    -- after the checks above a used value has a slot and a successor an
    -- index; a miss is reported, not mapped to slot or block 0
    let sl (v : String) : GenM Nat := do
      match slot.get? v with
      | some i => return i
      | none => problem s!"value %{v} has no slot"; return 0
    let idx (l : String) : GenM Nat := do
      match index.get? l with
      | some i => return i
      | none =>
        -- a label that is not a block is already reported by the walk
        -- from the entry; report a miss only if nothing was
        if (← get).errors.isEmpty then problem s!"block ^{l} has no index"
        return 0
    let kindOf (v : String) : GenM Kind := do
      match tyKind (← tyOf v) with
      | some k => return k
      | none => problem s!"value %{v} of unsupported type"; return .bool
    -- the loop of each head, and the head's arguments with their locations
    let mut headOf : Std.HashMap String Nat := {}
    for (lp, k) in flat.loops.zipIdx do headOf := headOf.insert lp.head k
    let headArgs (k : Nat) : Array ((String × Ty) × String) :=
      match infos.get? (flat.loops[k]!).head with
      | some bi => bi.block.args.zip (bi.block.argLocs.map locText)
      | none => #[]
    let exitArgs (k : Nat) (j : Nat) : Option (Array (String × Ty)) :=
      match (flat.loops[k]!).exits[j]? with
      | some l => (infos.get? l).map (·.block.args)
      | none => none
    checkSiteKeys p.blocks
    -- the summaries (`checkSummary`, then `compileSum` when the checks
    -- pass): kept in `Term.loop`, ignored by the denotation
    let mut sums : Array (Option LoopSum) := #[]
    for (lp, k) in flat.loops.zipIdx do
      let n0 := (← get).errors.size
      let exitTys (j : Nat) : Array Ty := ((exitArgs k j).getD #[]).map (·.2)
      checkSummary k lp exitTys fun _ => pure ()
      match lp.inv with
      | some ib =>
        if (← get).errors.size != n0 then sums := sums.push none; continue
        let inv ← compileSum ib
        let posts ← lp.posts.toList.mapM fun pb => pb.mapM compileSum
        sums := sums.push (some { inv, posts })
      | none => sums := sums.push none
    -- the values a trace logs: integers first, then pointers (sea-run's
    -- `bindArgs`)
    let intsThenPtrs (xs : Array (String × ((String × Ty) × String))) : Array (String × String) :=
      (xs.filter (fun (_, ((_, t), _)) => (t matches .int _) || (t matches .key _)) ++
        xs.filter (fun (_, ((_, t), _)) => t matches .ptr _)).map fun (v, (_, l)) => (v, l)
    let mut blocks : Array CBlock := #[]
    -- the blocks that continue a block after each of its boxes, indexed
    -- after the program's blocks (`Term.box`)
    let nBase := index.size
    let mut conts : Array CBlock := #[]
    for r in flat.regions do
      for b in r.blocks do
        if !reach.contains b.label then continue
        let bi := infos.get! b.label
        -- a use in the block of a value the block defines later
        let mut seen : Std.HashSet String := Std.HashSet.ofArray (b.args.map (·.1))
        for op in b.ops do
          for v in opUses op do
            if bi.defs.contains v && !seen.contains v then
              problem s!"value %{v} is used before its definition in block ^{b.label}"
          for r in op.results do seen := seen.insert r
        if r.loop.isSome then
          for op in b.ops do
            if forbiddenInLoop.contains op.name then
              problem s!"{op.name} in a sea.loop body (sea-mlir refuses it: a loop body creates no object and does not end the run)"
            if op.hasAttr "ctx" then
              problem s!"{op.name} with a ctx in a sea.loop body (sea-mlir's verifier refuses it: the context of a body site is computed when it runs)"
          if (b.ops.back?.map (·.name)) == some "sea.yield" then problem yieldInBody
        let mut body : Array Instr := #[]
        -- the parts of the block before each box, with the box
        let mut parts : Array (Array Instr × Term) := #[]
        for op in b.ops.pop do
          if op.name == "sea.box.all" then
            let next := nBase + conts.size + parts.size
            match ← checkBoxAll op (fun o => discard (decodeOp o)) with
            | none => pure ()
            | some (bounds, bb) =>
              let dims ← (bounds.zip op.operands).toList.mapM fun ((lo, st), ub) => do
                return { lo := BitVec.ofInt 64 lo, step := BitVec.ofInt 64 st, ub := ← sl ub }
              -- the body's own slots: the values it reads from outside
              -- (`caps`), then its arguments and results
              let outer := boxOuterUses bb
              let mut lslot : Std.HashMap String Nat := {}
              for v in outer do lslot := lslot.insert v lslot.size
              for (n, _) in bb.args do lslot := lslot.insert n lslot.size
              for o in bb.ops do
                for r in o.results do lslot := lslot.insert r lslot.size
              let lsl (v : String) : GenM Nat := do
                match lslot.get? v with
                | some i => return i
                | none => problem s!"value %{v} has no slot in its sea.box.all body"; return 0
              let mut ops : Array Instr := #[]
              for o in bb.ops.pop do
                let args ← o.operands.toList.mapM lsl
                -- sea-run logs the integers a box body computes, not its
                -- pointers (`Stmt.tracedBox`)
                let traced := match o.resultTypes[0]? with
                  | some (.mem ..) | some (.ptr _) | none => false
                  | _ => true
                match ← decodeOp o with
                | .pure pop =>
                  checkSig o pop.sig.1 [pop.sig.2]
                  if let some r := o.results[0]? then
                    ops := ops.push (.pure (← lsl r) pop args traced (locText o.loc))
                | .eff eop =>
                  checkSig o eop.sig.1 eop.sig.2
                  ops := ops.push (.eff (← o.results[0]?.mapM lsl) eop args traced (locText o.loc))
                | .none => pure ()
              let idx ← bb.args.toList.mapM (lsl ·.1)
              let obs := idx.zip (bb.argLocs.toList.map locText)
              let yield ← lsl ((bb.ops.back?.bind (·.operands[0]?)).getD "?")
              parts := parts.push (body, .box (← sl ((op.results[0]?).getD "?")) dims
                { slots := lslot.size, caps := ← outer.toList.mapM sl, idx, obs, ops := ops.toList,
                  yield } (locText op.loc) next)
            body := #[]
            continue
          if op.name == "sea.box.set" then
            let decodeBody (o : Op) : GenM Unit := do
              match ← decodeOp o with
              | .pure _ | .none => pure ()
              | .eff _ => problem (boxSetNotPure o)
            match ← checkBoxSet op decodeBody with
            | none => pure ()
            | some sh =>
              let bb := sh.body
              -- the body's own slots: the values it reads from outside
              -- (the op's operands after its count), then its argument
              -- and its results
              let outer := boxOuterUses bb
              let mut lslot : Std.HashMap String Nat := {}
              for v in outer do lslot := lslot.insert v lslot.size
              for (n, _) in bb.args do lslot := lslot.insert n lslot.size
              for o in bb.ops do
                for r in o.results do lslot := lslot.insert r lslot.size
              let lsl (v : String) : GenM Nat := do
                match lslot.get? v with
                | some i => return i
                | none => problem s!"value %{v} has no slot in its sea.box.set body"; return 0
              let mut ops : Array SetOp := #[]
              for o in bb.ops.pop do
                match ← decodeOp o with
                | .pure pop =>
                  checkSig o pop.sig.1 [pop.sig.2]
                  if let some r := o.results[0]? then
                    ops := ops.push { dst := ← lsl r, op := pop, args := ← o.operands.toList.mapM lsl,
                                      loc := locText o.loc }
                | _ => pure ()
              let sb : SetBody :=
                { slots := lslot.size, ncaps := outer.size, idx := ← lsl bb.args[0]!.1,
                  idxLoc := locText (bb.argLocs[0]?.getD (0, 0)), ops := ops.toList,
                  yield := ← lsl ((bb.ops.back?.bind (·.operands[0]?)).getD "?") }
              let eop := match sh.form with
                | none => EffOp.boxSet sb (op.hasAttr "tracked")
                | some f => EffOp.kboxSet f sh.lg sb
              let args ← (op.operands ++ outer).toList.mapM sl
              body := body.push
                (.eff (← op.results[0]?.mapM sl) eop args false (locText op.loc))
            continue
          let d ← decodeOp op
          let loc := locText op.loc
          let args ← op.operands.toList.mapM sl
          let res := op.results[0]?
          let traced := match op.resultTypes[0]? with
            | some (.mem ..) | none => false
            | _ => true
          match d with
          | .pure pop =>
            checkSig op pop.sig.1 [pop.sig.2]
            match res with
            | some r => body := body.push (.pure (← sl r) pop args traced loc)
            | none => pure ()
          | .eff eop =>
            checkSig op eop.sig.1 eop.sig.2
            body := body.push (.eff (← res.mapM sl) eop args traced loc)
          | .none => pure ()
        -- a head's arguments are logged by its loop (on entry and at
        -- `sea.loop.next`), not on entry to the block
        let args := b.args.zip (b.argLocs.map locText)
        let obs ← if headOf.contains b.label then pure #[] else
          (args.filter (fun ((_, t), _) => (t matches .int _) || (t matches .key _)) ++
            args.filter (fun ((_, t), _) => t matches .ptr _)).mapM fun ((n, _), l) => do
              return (← sl n, l)
        let term := b.ops.back?.getD default
        let inLoop := r.loop
        let t : Term ← match term.name, bi.succs with
          | "sea.br", #[(s, as)] =>
            if term.successors.size != 1 then problem "sea.br without exactly one successor"
            checkBranch infos s as
            pure (.br (← idx s) (← as.toList.mapM sl))
          | "sea.cond_br", #[(s, as), (f, bs)] =>
            if term.successors.size != 2 then problem "sea.cond_br without exactly two successors"
            if as.size + bs.size + 1 != term.operands.size then
              problem "sea.cond_br: operandSegmentSizes do not match the operands"
            checkBranch infos s as
            checkBranch infos f bs
            let c := term.operands[0]?.getD "?"
            let ct ← tyOf c
            if ct != boolTy then problem s!"sea.cond_br on %{c} of type {ct}, expected i1"
            pure (.condBr (← sl c) (← idx s) (← as.toList.mapM sl) (← idx f)
              (← bs.toList.mapM sl))
          | "sea.unreachable", _ => pure (.unreachable (locText term.loc))
          | "sea.halt", _ => pure (.halt (locText term.loc))
          | "sea.loop", _ =>
            let k := (flat.loops.findIdx? (·.block == b.label)).getD 0
            let lp := flat.loops[k]!
            if !term.results.isEmpty then problem "sea.loop with results"
            let st := lp.op.operands.extract 0 lp.nIter
            let ins := lp.op.operands.extract lp.nIter lp.op.operands.size
            let ha := headArgs k
            let want := (← lp.op.operands.mapM tyOf).toList
            if ha.toList.map (·.1.2) != want then
              problem s!"sea.loop: the head arguments have types {ha.toList.map (·.1.2)}, expected the iter types followed by the ins types {want}"
            let mut exitK : List (List Kind) := []
            for j in [0:lp.exits.size] do
              match exitArgs k j with
              | some as => exitK := exitK ++ [← as.toList.mapM fun (n, _) => kindOf n]
              | none => pure ()
            let obs := intsThenPtrs (st.zip (ha.extract 0 lp.nIter)) ++
              ((ins.zip (ha.extract lp.nIter ha.size)).filter (fun (_, ((_, t), _)) =>
                (t matches .int _) || (t matches .key _) || (t matches .ptr _))).map
                  fun (v, (_, l)) => (v, l)
            pure (.loop (← st.toList.mapM sl) (← ins.toList.mapM sl) (← st.toList.mapM kindOf)
              (← ins.toList.mapM kindOf) exitK (← idx lp.head) (← lp.exits.toList.mapM idx)
              (← obs.toList.mapM fun (v, l) => return (← sl v, l)) (sums[k]?.join))
          | "sea.loop.next", _ =>
            match inLoop with
            | none => problem "sea.loop.next outside a sea.loop body"; pure (.halt "")
            | some k =>
              let lp := flat.loops[k]!
              let want ← (lp.op.operands.extract 0 lp.nIter).toList.mapM tyOf
              let got ← term.operands.toList.mapM tyOf
              if got != want then
                problem s!"sea.loop.next passes values of types {got}, expected the iter types {want}"
              let obs := intsThenPtrs (term.operands.zip ((headArgs k).extract 0 lp.nIter))
              pure (.next (← term.operands.toList.mapM sl)
                (← obs.toList.mapM fun (v, l) => return (← sl v, l)) (locText term.loc))
          | "sea.loop.exit", _ =>
            match inLoop with
            | none => problem "sea.loop.exit outside a sea.loop body"; pure (.halt "")
            | some k =>
              let some j := term.intAttr? "exit"
                | problem "sea.loop.exit without an integer exit"; pure (.halt "")
              match exitArgs k j.toNat with
              | none => problem s!"sea.loop.exit {j}: the loop has {(flat.loops[k]!).exits.size} exits"
                        pure (.halt "")
              | some as =>
                let got ← term.operands.toList.mapM tyOf
                if got != as.toList.map (·.2) then
                  problem s!"sea.loop.exit {j} passes values of types {got}, expected the arguments of exit {j}, {as.toList.map (·.2)}"
                pure (.exit j.toNat (← term.operands.toList.mapM sl) (locText term.loc))
          | n, _ => do problem s!"unsupported terminator {n}"; pure (.halt "")
        -- the block up to its first box, and a block of its own for the
        -- ops after each box
        let all := parts.push (body, t)
        let (body0, t0) := all[0]!
        blocks := blocks.push
          { params := ← b.args.toList.mapM (sl ·.1), observe := obs.toList, body := body0.toList,
            term := t0 }
        for (bd, tm) in all.extract 1 all.size do
          conts := conts.push { params := [], observe := [], body := bd.toList, term := tm }
    if !(← get).errors.isEmpty then return (none, nOrder)
    return (some { slots := slot.size, blocks := blocks ++ conts }, nOrder)
  let ((prog, nb), st) := act.run {}
  return { prog, problems := st.errors, blocks := nb }

/-- The denotation of a parsed program at each loop fuel, or the problems
that keep it from having one in this slice. -/
def Program.denote (p : Program) : Except (Array String) (Nat → Sea Unit) :=
  let r := checkProgram p
  match r.prog with
  | some c => .ok c.denoteAt
  | none => .error r.problems

end SeaBed.Deep
