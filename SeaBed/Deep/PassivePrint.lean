-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Std.Data.HashMap
import Std.Data.HashSet
import SeaBed.Deep.Passive

/-!
# Printing the passive form as typed shallow Lean

`printPassive p ns` writes a passive program (`SeaBed.Deep.Passive`) as
one `sea_passive` command (`SeaBed.Deep.PassiveElab`), one item per line,
each with a leading keyword:

    sea_passive <ns>
    sea_block bb2 (o : SeaBed.Oracle) (t : SeaBed.ObjTable) (v7 : BitVec 64)
    sea_let v31 : BitVec 64 := @SeaBed.Deep.BinK.eval 64 SeaBed.Deep.BinK.add v7 v7
    sea_check @SeaBed.Guard.load t v5 v31 8
    sea_halt
    sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
    ...
    sea_br bb2 o t1 v12

Each block is one def, `bbI (o : Oracle) (t : ObjTable) <params> :
Except Outcome Unit`, its successors before it, a branch a call. The
parameters after `o` and `t` are the block's arguments, then the values
it uses (or a successor needs) from the blocks that dominate it, as
`SeaBed.Deep.Gen` passes them.

## The explicit fragment

Every right-hand side is either a name or `@f a₁ … aₙ` with `f` a
fully qualified constant and each `aᵢ` a name, a natural number or
string literal, or a fully qualified constant (an enumeration value such
as `SeaBed.Deep.BinK.add`); widths are explicit, there is no notation
that needs instance search, no pattern `let`, and no proof. The
functions are those of `PureOp.eval` and `EffOp.value`, or the names
`SeaBed.Deep.PassiveOps` gives to the core's own expressions. An
operand that the core decodes with a conversion (`Bv.ofBool` for an
`i1` used as a bit vector, `setWidth 64` and `signExtend 64` for sizes
and indices) gets a let of its own, `vN_b`, `vN_u`, `vN_i`; other
intermediate values (an `Int` stride, a sum of index terms, a store
before `track`) are lets `aN`.

Names are a reserved class: `o` (the oracle), `t` and `tK` (the table on
entry and table `K` of the block), `rK` (the pointer and table of the op
that makes table `K`), `vN` (slot `N`), `vN_b`/`vN_u`/`vN_i` and `aN`
(above). The checks are printed in program order as `sea_check g`; the
elaborators bind them as `kI` (a `have` chain, see
`SeaBed.Deep.PassiveElab`).

## What the printer leaves out, and what it requires

* The operand-kind checks (a wrong kind or `poison` is `stuck`): the
  typed text cannot express them. Instead the printer computes the type
  of every value and fails on an operand whose type the op does not
  accept, so the text exists only for programs where those checks pass.
  A check that is only a kind check (`PCheck.pure`, `alloca` and
  `malloc`) prints nothing.
* Global single assignment: each original slot is written in one place
  in the program, as a block argument of one block or by the lets of
  one block (the copy-back of `PBlock.exits`). A use of the slot in a
  later block is then the value of that one write, and its name is the
  binder of that write (`v` of the fresh slot, or of the argument). A
  slot written in two places, read in its own block before its write,
  read but never written, or not available at the entry (a use that a
  path from the entry reaches without the write) is reported. A slot
  written twice in one block is fine: within a block every use reads a
  fresh slot.
* Loop-free control flow; each branch passes as many values as its
  target has arguments, of one type for each argument; the entry has no
  arguments; every successor exists. Blocks that the entry does not
  reach are not printed.

The guards are printed as the typed `Guard.*` of `EffOp.guard`, in the
`check` mode (`PassiveProg.outcome`).

The printer makes no other decision: each let, check and terminator is
the case of `PureOp.value`, `EffOp.value`, `EffOp.guard` and `Term` that
the passive form holds, written out.
-/

namespace SeaBed.Deep.PassivePrint

open Std

/-- The static type of a value. -/
inductive Ty where
  | bool
  | bv (w : Nat)
  | ptr
  | mem
  deriving BEq, Repr, Inhabited

def Ty.text : Ty → String
  | .bool => "Bool"
  | .bv w => s!"BitVec {w}"
  | .ptr => "SeaBed.Ptr"
  | .mem => "SeaBed.Mem"

def tyTable : String := "SeaBed.ObjTable"
def tyPair : String := "SeaBed.Ptr × SeaBed.ObjTable"

/-- The name of slot `n`. -/
def slotName (n : Nat) : String := s!"v{n}"

/-- The name of table `k` of a block. -/
def tableName (k : Nat) : String := if k = 0 then "t" else s!"t{k}"

/-- The text of a literal of a constructor name. -/
def binKName : BinK → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .and => "and" | .or => "or"
  | .xor => "xor" | .shl => "shl" | .lshr => "lshr" | .urem => "urem" | .udiv => "udiv"
  | .sdiv => "sdiv" | .srem => "srem" | .ashr => "ashr" | .umin => "umin" | .umax => "umax"
  | .smin => "smin" | .smax => "smax"

def boolKName : BoolK → String
  | .xor => "xor" | .and => "and" | .or => "or"

def ovfKName : OvfK → String
  | .uadd => "uadd" | .sadd => "sadd" | .usub => "usub" | .ssub => "ssub"
  | .umul => "umul" | .smul => "smul"

def predName : Sea.Pred → String
  | .eq => "eq" | .ne => "ne" | .slt => "slt" | .sle => "sle" | .sgt => "sgt"
  | .sge => "sge" | .ult => "ult" | .ule => "ule" | .ugt => "ugt" | .uge => "uge"

def boolText (b : Bool) : String := if b then "Bool.true" else "Bool.false"

/-- An `Int` as an application of a constructor to a literal. -/
def intText (i : Int) : String :=
  match i with
  | .ofNat n => s!"@Int.ofNat {n}"
  | .negSucc n => s!"@Int.negSucc {n}"

/-! ## One block -/

/-- What the printer knows of the whole program while it prints a block. -/
structure Ctx where
  /-- The name of each original slot: the binder of its one write. -/
  names : HashMap Nat String
  /-- The original slots that the lets of this block write. -/
  writtenHere : HashSet Nat
  /-- The fresh slots of all blocks. -/
  fresh : HashSet Nat
  /-- The block index, for messages. -/
  blk : Nat

/-- The state of the printer in a block. -/
structure BState where
  /-- The type of every name with a known type (all blocks). -/
  tys : HashMap String Ty
  /-- The lets of the block, as text. -/
  lets : Array String := #[]
  checks : Array String := #[]
  /-- Names defined in the block, and names it uses. -/
  defs : HashSet String := {}
  uses : Array String := #[]
  aux : Nat := 0

abbrev M := ReaderT Ctx (StateT BState (Except String))

def fail (msg : String) : M α := do throw s!"block {(← read).blk}: {msg}"

/-- The name of slot `x` as an operand of a let or a check of the
block: a fresh slot of the block, or an original slot as the block
found it. -/
def operand (x : Nat) : M String := do
  let c ← read
  if c.fresh.contains x then
    let n := slotName x
    unless (← get).defs.contains n do fail s!"slot {x} is used before its let"
    return n
  if c.writtenHere.contains x then
    fail s!"slot {x} is read before its write in the same block"
  match c.names[x]? with
  | some n => modify (fun s => { s with uses := s.uses.push n }); return n
  | none => fail s!"slot {x} is read but never written"

/-- The name of an original slot `x` at the end of the block (a
terminator's operand). -/
def exitName (x : Nat) : M String := do
  match (← read).names[x]? with
  | some n =>
    unless (← get).defs.contains n do modify fun s => { s with uses := s.uses.push n }
    return n
  | none => fail s!"slot {x} is passed on but never written"

def tyOf (n : String) : M Ty := do
  match (← get).tys[n]? with
  | some t => return t
  | none => fail s!"the type of {n} is not known (not available on every path)"

/-- Emit `sea_let name : ty := rhs`. -/
def emitLet (name ty rhs : String) : M Unit := do
  if (← get).defs.contains name then fail s!"{name} is defined twice"
  modify fun s => { s with
    lets := s.lets.push s!"sea_let {name} : {ty} := {rhs}"
    defs := s.defs.insert name }

def emitTyped (name : String) (ty : Ty) (rhs : String) : M Unit := do
  emitLet name ty.text rhs
  modify fun s => { s with tys := s.tys.insert name ty }

/-- A fresh intermediate let `aN`. -/
def auxLet (ty rhs : String) : M String := do
  let s ← get
  let n := s!"a{s.aux}"
  set { s with aux := s.aux + 1 }
  emitLet n ty rhs
  return n

/-- A conversion of name `x` (shared within the block). -/
def conv (x suffix : String) (ty : Ty) (rhs : String) : M String := do
  let n := s!"{x}_{suffix}"
  unless (← get).defs.contains n do emitTyped n ty rhs
  return n

/-! ### Operand decoding, as `Val.getBool` ... -/

def getBool (x : Nat) : M String := do
  let n ← operand x
  match ← tyOf n with
  | .bool => return n
  | t => fail s!"{n} : {t.text} where Bool is expected"

def getBv (w : Nat) (x : Nat) : M String := do
  let n ← operand x
  match ← tyOf n with
  | .bv w' =>
    if w' = w then return n
    else fail s!"{n} : BitVec {w'} where BitVec {w} is expected"
  | .bool =>
    if w = 1 then conv n "b" (.bv 1) s!"@SeaBed.Bv.ofBool {n}"
    else fail s!"{n} : Bool where BitVec {w} is expected"
  | t => fail s!"{n} : {t.text} where BitVec {w} is expected"

/-- `Val.getU64` (zero-extend) and `Val.getI64` (sign-extend). -/
def get64 (signed : Bool) (x : Nat) : M String := do
  let n ← operand x
  let (sfx, f) := if signed then ("i", "BitVec.signExtend") else ("u", "BitVec.setWidth")
  match ← tyOf n with
  | .bv 64 => return n
  | .bv w => conv n sfx (.bv 64) s!"@{f} {w} 64 {n}"
  | .bool =>
    let b ← conv n "b" (.bv 1) s!"@SeaBed.Bv.ofBool {n}"
    conv n sfx (.bv 64) s!"@{f} 1 64 {b}"
  | t => fail s!"{n} : {t.text} where an integer is expected"

def getPtr (x : Nat) : M String := do
  let n ← operand x
  match ← tyOf n with
  | .ptr => return n
  | t => fail s!"{n} : {t.text} where SeaBed.Ptr is expected"

def getMem (x : Nat) : M String := do
  let n ← operand x
  match ← tyOf n with
  | .mem => return n
  | t => fail s!"{n} : {t.text} where SeaBed.Mem is expected"

/-! ### Values -/

/-- The right-hand side and type of a pure op, as `PureOp.eval`. -/
def pureValue (op : PureOp) (args : List Nat) : M (String × Ty) := do
  match op, args with
  | .const (.bool b), [] => return (boolText b, .bool)
  | .const (.bv w x), [] => return (s!"@BitVec.ofNat {w} {x.toNat}", .bv w)
  | .const (.ptr p), [] =>
    if p == Ptr.null then return ("SeaBed.Ptr.null", .ptr)
    else fail "a pointer constant other than null cannot be printed"
  | .const _, [] => fail "a constant memory or poison cannot be printed"
  | .bin k w, [a, b] =>
    let a ← getBv w a; let b ← getBv w b
    return (s!"@SeaBed.Deep.BinK.eval {w} SeaBed.Deep.BinK.{binKName k} {a} {b}", .bv w)
  | .boolBin k, [a, b] =>
    let a ← getBool a; let b ← getBool b
    return (s!"@SeaBed.Deep.BoolK.eval SeaBed.Deep.BoolK.{boolKName k} {a} {b}", .bool)
  | .ovf k w, [a, b] =>
    let a ← getBv w a; let b ← getBv w b
    return (s!"@SeaBed.Deep.OvfK.eval {w} SeaBed.Deep.OvfK.{ovfKName k} {a} {b}", .bool)
  | .icmp p w, [a, b] =>
    let a ← getBv w a; let b ← getBv w b
    return (s!"@SeaBed.Sea.Pred.eval {w} SeaBed.Sea.Pred.{predName p} {a} {b}", .bool)
  | .boolCmp ne, [a, b] =>
    let a ← getBool a; let b ← getBool b
    return (s!"@SeaBed.Passive.boolCmp {boolText ne} {a} {b}", .bool)
  | .select k, [c, a, b] =>
    match k with
    | .bool =>
      let x ← getBool a; let y ← getBool b; let c ← getBool c
      return (s!"@SeaBed.Passive.selectBool {c} {x} {y}", .bool)
    | .bv w =>
      let x ← getBv w a; let y ← getBv w b; let c ← getBool c
      return (s!"@SeaBed.Passive.selectBv {w} {c} {x} {y}", .bv w)
    | .ptr =>
      let x ← getPtr a; let y ← getPtr b; let c ← getBool c
      return (s!"@SeaBed.Passive.selectPtr {c} {x} {y}", .ptr)
    | .mem =>
      let x ← getMem a; let y ← getMem b; let c ← getBool c
      return (s!"@SeaBed.Passive.selectMem {c} {x} {y}", .mem)
    | .kmem _ | .key =>
      fail "a select of a keyed, shadow or key-indexed memory or of a key cannot be printed"
  | .zext src w, [a] => let a ← getBv src a; return (s!"@BitVec.setWidth {src} {w} {a}", .bv w)
  | .sext src w, [a] =>
    let a ← getBv src a; return (s!"@BitVec.signExtend {src} {w} {a}", .bv w)
  | .truncBool src, [a] => let a ← getBv src a; return (s!"@BitVec.getLsbD {src} {a} 0", .bool)
  | .trunc src w, [a] => let a ← getBv src a; return (s!"@BitVec.setWidth {src} {w} {a}", .bv w)
  | .bswap w, [a] => let a ← getBv w a; return (s!"@SeaBed.Bv.bswap {w} {a}", .bv w)
  | .fshl w, [a, b, c] =>
    let a ← getBv w a; let b ← getBv w b; let c ← getBv w c
    return (s!"@SeaBed.Bv.fshl {w} {a} {b} {c}", .bv w)
  | .fshr w, [a, b, c] =>
    let a ← getBv w a; let b ← getBv w b; let c ← getBv w c
    return (s!"@SeaBed.Bv.fshr {w} {a} {b} {c}", .bv w)
  | .ctpopBool, [a] => let a ← getBool a; return (a, .bool)
  | .ctpop w, [a] => let a ← getBv w a; return (s!"@BitVec.cpop {w} {a}", .bv w)
  | .concat w1 w2, [a, b] =>
    let a ← getBv w1 a; let b ← getBv w2 b
    return (s!"@SeaBed.Passive.concat {w1} {w2} {a} {b}", .bv (w1 + w2))
  | .extractBool src low, [a] =>
    let a ← getBv src a; return (s!"@BitVec.getLsbD {src} {a} {low}", .bool)
  | .extract src low w, [a] =>
    let a ← getBv src a; return (s!"@BitVec.extractLsb' {src} {low} {w} {a}", .bv w)
  | .ptrNull, [] => return ("SeaBed.Ptr.null", .ptr)
  | .ptrAdd, [p, k] =>
    let p ← getPtr p; let k ← get64 false k
    return (s!"@SeaBed.Ptr.add {p} {k}", .ptr)
  | .ptrBase, [p] => let p ← getPtr p; return (s!"@SeaBed.Passive.ptrBase {p}", .ptr)
  | .ptrIndex strides c, p :: idx =>
    let p ← getPtr p
    if idx.length != strides.length then fail "sea.ptr.index with a stride per index expected"
    let mut terms : Array String := #[]
    for (i, s) in idx.zip strides do
      let x ← get64 true i
      let sa ← auxLet "Int" (intText s)
      terms := terms.push (← auxLet "BitVec 64" s!"@SeaBed.Deep.indexTerm {x} {sa}")
    if c != 0 then
      let ca ← auxLet "Int" (intText c)
      terms := terms.push (← auxLet "BitVec 64" s!"@BitVec.ofInt 64 {ca}")
    match terms.toList with
    | [] => return (p, .ptr)
    | x :: xs =>
      let mut acc := x
      for y in xs do
        acc ← auxLet "BitVec 64" s!"@SeaBed.Deep.BinK.eval 64 SeaBed.Deep.BinK.add {acc} {y}"
      return (s!"@SeaBed.Ptr.add {p} {acc}", .ptr)
  | .ptrEq, [a, b] =>
    let a ← getPtr a; let b ← getPtr b; return (s!"@SeaBed.Passive.ptrEq {a} {b}", .bool)
  | .ptrNe, [a, b] =>
    let a ← getPtr a; let b ← getPtr b; return (s!"@SeaBed.Passive.ptrNe {a} {b}", .bool)
  | .isModified, [m, p] =>
    let m ← getMem m; let p ← getPtr p; return (s!"@SeaBed.Mem.isModified {m} {p}", .bool)
  | .resetModified, [m, p] =>
    let m ← getMem m; let p ← getPtr p; return (s!"@SeaBed.Mem.resetModified {m} {p}", .mem)
  | .memConst, _ | .kmemConst _, _ =>
    fail "sea.mem.const (the passive printer covers memories from sea.mem.nondet)"
  | .shadowKey, _ => fail "sea.shadow.key (the passive printer covers byte data memories)"
  -- floats are bits: a cast between a float and its integer is the identity
  | .bitcast w, [a] => let a ← getBv w a; return (a, .bv w)
  | _, _ => fail s!"{reprStr op} with {args.length} operands"

/-- What the value of an op with an effect is: a value, or a pointer
and a table (an op that extends the table). -/
inductive EffRes where
  | val (rhs : String) (ty : Ty)
  | pair (rhs : String)

/-- The value of an op with an effect, as `EffOp.value`, on table `t`. -/
def effValue (op : EffOp) (args : List Nat) (t : String) : M EffRes := do
  match op, args with
  | .nondet w site, [] => return .val s!"@SeaBed.Oracle.scalar o {site} {w}" (.bv w)
  | .nondetBool site, [] => return .val s!"@SeaBed.Passive.nondetBool o {site}" .bool
  | .assume, [c] | .check _, [c] => let _ ← getBool c; return .val "Bool.true" .bool
  | .ptrCmp p, [a, b] =>
    let a ← getPtr a; let b ← getPtr b
    return .val s!"@SeaBed.Total.ptrCmp SeaBed.Sea.Pred.{predName p} {a} {b}" .bool
  | .ptrDeref, [p, n] =>
    let p ← getPtr p; let n ← get64 false n
    return .val s!"@SeaBed.Total.ptrDeref {t} {p} {n}" .bool
  | .ptrNondet site, [] => return .pair s!"@SeaBed.Passive.ptrNondet {t} {site}"
  | .ptrToInt, [p] => let _ ← getPtr p; return .val "@BitVec.ofNat 64 0" (.bv 64)
  | .ptrFromInt, [v] => let _ ← getBv 64 v; return .val "SeaBed.Ptr.null" .ptr
  | .global name size, [] =>
    let s ← auxLet "BitVec 64" s!"@BitVec.ofNat 64 {size.toNat}"
    return .pair s!"@SeaBed.Passive.global {t} {name.quote} {s}"
  | .funcAddr name, [] => return .pair s!"@SeaBed.Passive.funcAddr {t} {name.quote}"
  | .alloca site, [n] =>
    let n ← get64 false n
    return .pair s!"@SeaBed.ObjTable.alloc {t} SeaBed.ObjKind.stack {n} {site}"
  | .malloc site, [n] =>
    let n ← get64 false n
    return .pair s!"@SeaBed.ObjTable.alloc {t} SeaBed.ObjKind.heap {n} {site}"
  | .memNondet site, [] => return .val s!"@SeaBed.Passive.memNondet o {site}" .mem
  | .load n, [m, p] =>
    let m ← getMem m; let p ← getPtr p
    return .val s!"@SeaBed.Mem.readBytes {m} {p} {n}" (.bv (8 * n))
  | .loadPtr, [m, p] =>
    let m ← getMem m; let p ← getPtr p
    return .val s!"@SeaBed.Total.loadPtr {m} {p}" .ptr
  | .store n tracked, [m, p, v] =>
    let m ← getMem m; let p ← getPtr p; let v ← getBv (8 * n) v
    let w := s!"@SeaBed.Mem.writeBytes {m} {p} {n} {v}"
    if tracked then
      let x ← auxLet "SeaBed.Mem" w
      return .val s!"@SeaBed.Mem.track {x} {p}" .mem
    else return .val w .mem
  | .storePtr tracked, [m, p, q] =>
    let m ← getMem m; let p ← getPtr p; let q ← getPtr q
    let w := s!"@SeaBed.Mem.writePtr {m} {p} {q}"
    if tracked then
      let x ← auxLet "SeaBed.Mem" w
      return .val s!"@SeaBed.Mem.track {x} {p}" .mem
    else return .val w .mem
  | .memset tracked, [m, p, v, n] =>
    let m ← getMem m; let p ← getPtr p; let v ← getBv 8 v; let n ← get64 false n
    return .val s!"@SeaBed.Total.memset {m} {p} {v} {n} {boolText tracked}" .mem
  | .memmove tracked, [m, p, src, q, n] =>
    let m ← getMem m; let p ← getPtr p; let src ← getMem src; let q ← getPtr q
    let n ← get64 false n
    return .val s!"@SeaBed.Total.memmove {m} {p} {src} {q} {n} {boolText tracked}" .mem
  | .memhavoc site tracked, [m, p, n] =>
    let m ← getMem m; let p ← getPtr p; let n ← get64 false n
    return .val s!"@SeaBed.Passive.memhavoc o {site} {m} {p} {n} {boolText tracked}" .mem
  | .kmemNondet .., _ | .kload .., _ | .kstore .., _ | .kmemset .., _ | .kmemmove .., _
  | .kmemhavoc .., _ =>
    fail "a keyed, shadow or key-indexed memory (the passive printer covers byte data memories)"
  | .memFill .., _ | .kmemFill .., _ | .fillOver .., _ =>
    fail "sea.mem.fill (the passive printer does not cover it yet)"
  | .boxSet .., _ | .kboxSet .., _ =>
    fail "sea.box.set (the passive printer does not cover it yet)"
  | .fp _ fop, _ =>
    fail s!"{fop.name}: the sea.fp ops are uninterpreted (the oracle's FP interpretation); \
      the passive printer has no rule for them"
  | _, _ => fail s!"{reprStr op} with {args.length} operands"

/-- The guard of an op with an effect, as `EffOp.guard` without the
operand kinds (checked here instead); `none` for a kind check only. -/
def effGuard (op : EffOp) (args : List Nat) (t : String) : M (Option String) := do
  match op, args with
  | .assume, [c] => let c ← getBool c; return some s!"@SeaBed.Guard.assume {c}"
  | .check k, [c] => let c ← getBool c; return some s!"@SeaBed.Guard.check {k} {c}"
  | .ptrCmp _, [a, b] =>
    let a ← getPtr a; let b ← getPtr b; return some s!"@SeaBed.Guard.ptrCmp {a} {b}"
  | .ptrDeref, [p, n] =>
    let p ← getPtr p; let _ ← get64 false n; return some s!"@SeaBed.Guard.ptrDeref {t} {p}"
  | .ptrToInt, [p] => let p ← getPtr p; return some s!"@SeaBed.Guard.ptrToInt {p}"
  | .ptrFromInt, [v] => let v ← getBv 64 v; return some s!"@SeaBed.Guard.ptrFromInt {v}"
  | .alloca _, [n] | .malloc _, [n] => let _ ← get64 false n; return none
  | .load n, [m, p] =>
    let m ← getMem m; let p ← getPtr p; return some s!"@SeaBed.Guard.load {t} {m} {p} {n}"
  | .loadPtr, [m, p] =>
    let m ← getMem m; let p ← getPtr p; return some s!"@SeaBed.Guard.loadPtr {t} {m} {p}"
  | .store n _, [m, p, v] =>
    let _ ← getMem m; let p ← getPtr p; let _ ← getBv (8 * n) v
    return some s!"@SeaBed.Guard.store {t} {p} {n}"
  | .storePtr _, [m, p, q] =>
    let _ ← getMem m; let p ← getPtr p; let _ ← getPtr q
    return some s!"@SeaBed.Guard.store {t} {p} 8"
  | .memset _, [m, p, v, n] =>
    let _ ← getMem m; let p ← getPtr p; let _ ← getBv 8 v; let n ← get64 false n
    return some s!"@SeaBed.Guard.memset {t} {p} {n}"
  | .memmove _, [m, p, src, q, n] =>
    let _ ← getMem m; let p ← getPtr p; let _ ← getMem src; let q ← getPtr q
    let n ← get64 false n
    return some s!"@SeaBed.Guard.memmove {t} {p} {q} {n}"
  | .memhavoc _ _, [m, p, n] =>
    let _ ← getMem m; let p ← getPtr p; let n ← get64 false n
    return some s!"@SeaBed.Guard.memhavoc {t} {p} {n}"
  | .fp _ fop, _ =>
    fail s!"{fop.name}: the sea.fp ops are uninterpreted (the oracle's FP interpretation); \
      the passive printer has no rule for them"
  | _, _ => fail s!"the check of {reprStr op} with {args.length} operands"

/-- Print the lets of a block. -/
def printLet : PLet → M Unit
  | .pure dst op args => do
    let (rhs, ty) ← pureValue op args
    emitTyped (slotName dst) ty rhs
  | .eff dst op args tin tout => do
    match ← effValue op args (tableName tin), tout, dst with
    | .val rhs ty, none, some d => emitTyped (slotName d) ty rhs
    | .val _ _, none, none => pure ()
    | .pair rhs, some k, dst =>
      let r := s!"r{k}"
      emitLet r tyPair rhs
      emitLet (tableName k) tyTable s!"@Prod.snd SeaBed.Ptr SeaBed.ObjTable {r}"
      if let some d := dst then
        emitTyped (slotName d) .ptr s!"@Prod.fst SeaBed.Ptr SeaBed.ObjTable {r}"
    | _, _, _ => fail s!"{reprStr op}: the table it writes does not match its kind"

/-- Print a check of a block (after its lets). -/
def printCheck : PCheck → M Unit
  | .pure op args => do
    -- only the operands' kinds: check them, print nothing
    let s ← get
    let _ ← pureValue op args
    set s
  | .eff op args tab => do
    if let some g ← effGuard op args (tableName tab) then
      modify fun s => { s with checks := s.checks.push s!"sea_check {g}" }

/-! ## The program -/

/-- The successors of a terminator. -/
def succs : Term → List Nat
  | .br d _ => [d]
  | .condBr _ t _ f _ => [t, f]
  | _ => []

/-- The blocks reachable from the entry, successors first (postorder);
`none` on a cycle or a missing block. -/
partial def postorder (p : PassiveProg) : Except String (Array Nat) := do
  let rec go (b : Nat) (state : HashMap Nat Bool) (out : Array Nat) :
      Except String (HashMap Nat Bool × Array Nat) := do
    match state[b]? with
    | some true => return (state, out)
    | some false => throw s!"block {b} is on a cycle"
    | none =>
      let some blk := p.blocks[b]? | throw s!"a branch to block {b}, which does not exist"
      let mut st := state.insert b false
      let mut out := out
      for s in succs blk.term do
        (st, out) ← go s st out
      return (st.insert b true, out.push b)
  let (_, out) ← go 0 {} #[]
  return out

/-- The printed block before its header and terminator are known. -/
structure Body where
  lets : Array String
  checks : Array String
  defs : HashSet String
  uses : Array String
  deriving Inhabited

/-- Sort names `vN` by `N`. -/
def sortNames (xs : Array String) : Array String :=
  let key (s : String) : Nat := ((s.drop 1).toString.toNat?).getD 0
  xs.qsort fun a b => key a < key b

/-- Print a passive program as a `sea_passive <ns>` command, or the
reasons it cannot be printed. -/
def printPassive (p : PassiveProg) (ns : String) : Except String String := do
  let order ← postorder p
  let topo := order.reverse
  -- the one write of every original slot, and the fresh slots
  let mut names : HashMap Nat String := {}
  let mut fresh : HashSet Nat := {}
  for b in topo do
    let blk := p.blocks[b]!
    for l in blk.lets do
      match l with
      | .pure d _ _ | .eff (some d) _ _ _ _ => fresh := fresh.insert d
      | _ => pure ()
  for b in topo do
    let blk := p.blocks[b]!
    if b == 0 && !blk.params.isEmpty then throw "the entry block has arguments"
    for x in blk.params do
      if names.contains x then throw s!"slot {x} is written in two places (block {b})"
      names := names.insert x (slotName x)
    for (x, f) in blk.exits do
      if names.contains x then throw s!"slot {x} is written in two places (block {b})"
      names := names.insert x (slotName f)
  -- the lets and checks of each block, entry first, with the types
  let mut tys : HashMap String Ty := {}
  let mut bodies : HashMap Nat Body := {}
  let mut termText : HashMap Nat (Nat → (Nat → Array String) → String) := {}
  let mut paramTys : HashMap Nat Ty := {}
  for b in topo do
    let blk := p.blocks[b]!
    -- the arguments' types are known from the branches into the block
    let mut st : BState := { tys }
    for x in blk.params do
      match paramTys[x]? with
      | some t =>
        st := { st with tys := st.tys.insert (slotName x) t, defs := st.defs.insert (slotName x) }
      | none => throw s!"block {b}: the type of argument {x} is not known"
    let ctx : Ctx := { names, writtenHere := HashSet.ofList (blk.exits.map (·.1)), fresh, blk := b }
    let run : M (List (Nat × List String) × String) := do
      for l in blk.lets do printLet l
      for c in blk.checks do printCheck c
      -- the terminator: its operands, and the types of the targets' arguments
      let edge (d : Nat) (args : List Nat) : M (Nat × List String) := do
        let some tb := p.blocks[d]? | fail s!"a branch to block {d}, which does not exist"
        if tb.params.length != args.length then
          fail s!"a branch to block {d} with {args.length} values for {tb.params.length} arguments"
        let names ← args.mapM exitName
        return (d, names)
      match blk.term with
      | .br d args => return ([← edge d args], "br")
      | .condBr c t ta f fa =>
        let cn ← exitName c
        match ← tyOf cn with
        | .bool => pure ()
        | ty => fail s!"the condition {cn} : {ty.text} is not a Bool"
        let e1 ← edge t ta
        let e2 ← edge f fa
        return ([e1, e2], cn)
      | .halt _ => return ([], "halt")
      | .unreachable _ => return ([], "unreachable")
      | .loop .. | .next .. | .exit .. =>
        fail "a sea.loop (the passive form covers loop-free programs)"
      | .box .. =>
        fail "a sea.box.all (the passive form covers programs whose run does not depend on the loop fuel)"
    let ((edges, how), st') ← match (run.run ctx).run st with
      | .ok r => pure r
      | .error e => throw e
    tys := st'.tys
    for (d, args) in edges do
      for (x, a) in p.blocks[d]!.params.zip args do
        let some ta := tys[a]? | throw s!"block {b}: the type of {a} is not known"
        match paramTys[x]? with
        | some t' => if !(t' == ta) then
            throw s!"block {d}: argument {x} gets {t'.text} and {ta.text}"
        | none => paramTys := paramTys.insert x ta
    bodies := bodies.insert b { lets := st'.lets, checks := st'.checks, defs := st'.defs, uses := st'.uses }
    let tOut := tableName blk.tableOut
    -- the terminator's text, given the live-ins of the targets
    let call (free : Nat → Array String) (e : Nat × List String) : String :=
      " ".intercalate ([s!"bb{e.1}", "o", tOut] ++ e.2 ++ (free e.1).toList)
    let t : Nat → (Nat → Array String) → String := fun _ free =>
      match how, edges with
      | "halt", _ => "sea_halt"
      | "unreachable", _ => "sea_unreachable"
      | "br", [e] => s!"sea_br {call free e}"
      | c, [e1, e2] => s!"sea_cond {c} ({call free e1}) ({call free e2})"
      | _, _ => "sea_unreachable"
    termText := termText.insert b t
  -- the live-ins, successors first, and the text
  let mut free : HashMap Nat (Array String) := {}
  let mut out := s!"sea_passive {ns}\n"
  for b in order do
    let blk := p.blocks[b]!
    let body := bodies[b]!
    let mut need : HashSet String := {}
    for u in body.uses do need := need.insert u
    for s in succs blk.term do
      for u in free.getD s #[] do need := need.insert u
    let paramNames := blk.params.map slotName
    let fv := sortNames (need.toArray.filter fun n => !body.defs.contains n)
    if b == 0 && !fv.isEmpty then
      throw s!"values used without a write on some path from the entry: {fv.toList}"
    free := free.insert b fv
    let binders := (paramNames.toArray ++ fv).map fun n => s!"({n} : {tys[n]!.text})"
    out := out ++ " ".intercalate (s!"sea_block bb{b} (o : SeaBed.Oracle) (t : SeaBed.ObjTable)" ::
      binders.toList) ++ "\n"
    for l in body.lets do out := out ++ l ++ "\n"
    for c in body.checks do out := out ++ c ++ "\n"
    out := out ++ termText[b]! b (fun s => free.getD s #[]) ++ "\n"
  return out

/-- The text of a Lean file with the printed program. -/
def passiveFile (p : PassiveProg) (ns : String) : Except String String := do
  let body ← printPassive p ns
  return "import SeaBed.Deep.PassiveElab\n\n" ++ body

end SeaBed.Deep.PassivePrint
