-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Memory

/-!
# Scalar and pointer ops

The ops of sea programs besides control flow and memory updates: the
bit-vector intrinsics that Lean's `BitVec` does not have under the same
name, and the pointer ops that read the object table. Each follows
sea-run's abstract mode at sea-mlir e15adaa, with the citations of
`SeaBed.Shallow.Monad` (`I:` lib/Interp/Interpreter.cpp, `S:`
lib/Dialect/Sea/Semantics.cpp, `O:` include/sea/Dialect/Sea/SeaOps.td).

The bit-vector ops that Lean has with sea-run's meaning are used
directly by generated programs: `+ - * &&& ||| ^^^` (modulo 2^N),
`<<<` and `>>>` (an amount of at least N gives 0, as S:54-64),
`BitVec.smtUDiv` and `BitVec.smtSDiv` (division by zero as SMT-LIB, as
S:18-41), `%` (`x % 0 = x`, S:24-28), `BitVec.srem` (`x % 0 = x`, sign of
the dividend, S:43-52), `BitVec.sshiftRight'`, `setWidth`, `signExtend`,
`BitVec.cpop` (S:172), `BitVec.uaddOverflow` and `BitVec.umulOverflow`
(S:177-182). The definitions are naive, as everywhere in the shallow
embedding.
-/

namespace SeaBed

namespace Bv

/-- `sea.umin` (S:167): the unsigned minimum. -/
def umin (x y : BitVec w) : BitVec w := if x.ule y then x else y

/-- `sea.umax` (S:168): the unsigned maximum. -/
def umax (x y : BitVec w) : BitVec w := if x.ule y then y else x

/-- `sea.smin` (S:169): the signed minimum. -/
def smin (x y : BitVec w) : BitVec w := if x.sle y then x else y

/-- `sea.smax` (S:170): the signed maximum. -/
def smax (x y : BitVec w) : BitVec w := if x.sle y then y else x

/-- Bytes `0 .. k-1` of `x`, in reverse order: byte 0 is the highest. -/
def bswapAux (x : BitVec w) : (k : Nat) → BitVec (8 * k)
  | 0 => 0#0
  | k + 1 => bswapAux x k ++ x.extractLsb' (8 * k) 8

/-- `sea.bswap` (S:171; the verifier requires `N % 16 = 0`): the bytes of
`x` in reverse order, as LLVM's `APInt::byteSwap`. -/
def bswap (x : BitVec w) : BitVec w :=
  (bswapAux x (w / 8)).setWidth w

/-- `sea.fshl %hi, %lo, %s` (O:382-396; S:175, LLVM's
`APIntOps::fshl`): the funnel shift left. The shift amount is taken
modulo the width `w`; the `2w`-bit concatenation `hi:lo` is shifted left
by it and the high half is kept. A shift of 0 (modulo `w`) gives `hi`. -/
def fshl (hi lo s : BitVec w) : BitVec w :=
  ((hi ++ lo) <<< (s.toNat % w)).extractLsb' w w

/-- `sea.fshr %hi, %lo, %s` (O:382-397; S:176, LLVM's
`APIntOps::fshr`): the funnel shift right. The shift amount is taken
modulo the width `w`; the concatenation `hi:lo` is shifted right by it
and the low half is kept. A shift of 0 (modulo `w`) gives `lo`. -/
def fshr (hi lo s : BitVec w) : BitVec w :=
  ((hi ++ lo) >>> (s.toNat % w)).setWidth w

/-- An `i1` value as a bit-vector, for an op on `i1` that is not a
Boolean connective (`sea.zext` of an `i1`, an `i1` compare). -/
abbrev ofBool (b : Bool) : BitVec 1 := BitVec.ofBool b

/-- info: 0x3412#16 -/
#guard_msgs in #eval bswap 0x1234#16

end Bv

namespace Sea

/-- `sea.nondet [site] : i1`: the oracle's 1-bit value for the site, as a
Boolean. -/
def nondetBool (site : Nat) : Sea Bool := do
  return (← Sea.nondet 1 site) == 1#1

/-- `sea.unreachable` (O:81-90; I:2207-2208): sea-run reports it as
`assume-blocked`, so it is `Sea.assume false`. -/
def unreachable : Sea Unit := Sea.assume false

/-- The info of the object of `p`, or `stuck` for an object that is not in
the table (which sea-run cannot reach). -/
def objInfo (p : Ptr) : Sea ObjInfo := fun _ t =>
  match t.lookup p.obj with
  | some i => .ok (i, t)
  | none => .error .stuck

/-- `sea.ptr.dereferenceable %p, %len` (O:1004-1019; I:1918-1928): the
pointer is not null, its offset is at most the object's size, and `len`
bytes fit from it: `off ≤ size ∧ len ≤ size - off`, unsigned. Liveness is
not consulted. A size-0 object (`sea.ptr.nondet`, `sea.func_addr`) with
`len = 0` gives `true`, as sea-run does; the op's documentation at
e15adaa said 0 for `sea.ptr.nondet`, an open point that sea-mlir settled
for the interpreter's answer after e15adaa. Null is object 0, which is
not in the table, so it is tested first. -/
def ptrDeref (p : Ptr) (len : BitVec 64) : Sea Bool :=
  match p.obj with
  | .null => pure false
  | _ => do
    let i ← objInfo p
    return p.off.ule i.size && len.ule (i.size - p.off)

/-- The predicates of `sea.icmp`, `sea.ptr.cmp` and `sea.addr.cmp`, with
the numbers of their attribute (O:243-253). -/
inductive Pred where
  | eq | ne | slt | sle | sgt | sge | ult | ule | ugt | uge
  deriving DecidableEq, Repr

/-- Compare two bit-vectors by a predicate (S:73-97). -/
def Pred.eval (p : Pred) (x y : BitVec w) : Bool :=
  match p with
  | .eq => x == y | .ne => x != y
  | .slt => x.slt y | .sle => x.sle y | .sgt => y.slt x | .sge => y.sle x
  | .ult => x.ult y | .ule => x.ule y | .ugt => y.ult x | .uge => y.ule x

/-- An ordered `sea.ptr.cmp` (O:974-990; I:1881-1905). Pointers into
different objects, null included, have no order before placement: a
`limit` error. Within one object sea-run compares the offsets at a
notional base 2^62, unsigned or signed as the predicate says, so that
offsets in [-2^62, 2^62) cross neither boundary. sea-run warns when an
offset lies past the object's end; that warning has no effect on the
value and is not modelled. `eq` and `ne` are pure (`==` on `Ptr`) and do
not come here. -/
def ptrCmp (pred : Pred) (a b : Ptr) : Sea Bool := fun _ t =>
  if a.obj = b.obj then
    let base : BitVec 64 := 1 <<< 62
    .ok (pred.eval (base + a.off) (base + b.off), t)
  else .error .limit

/-- A named object: the existing one, or a new one of size `size`
(sea-run's `named`, I:1774-1784). -/
def named (id : ObjId) (size : BitVec 64) : Sea Ptr := fun _ t =>
  match t.lookup id with
  | some _ => .ok (⟨id, 0⟩, t)
  | none => .ok (⟨id, 0⟩, t.push ⟨id, size⟩)

/-- `sea.global @g size S align A` (O:871-889; I:1805-1808): the object
`global.g`, made at its first execution with size `S`, and the same object
at every later one. Its contents come from the memory, not from the op. -/
def global (name : String) (size : BitVec 64) : Sea Ptr := named (.global name) size

/-- `sea.func_addr @f` (O:891-899; I:1809-1812): the object `func.f`, of
size 0, one per name. -/
def funcAddr (name : String) : Sea Ptr := named (.func name) 0

/-- `sea.ptr.nondet [site]` (O:1021-1036; I:1794-1804): a fresh object
`nondet.<site>` of size 0 at each execution; no input is read. -/
def ptrNondet (site : Nat) : Sea Ptr := alloc .nondet 0 site

/-- `sea.ptr.to_int` (O:1051-1062; I:1929-1940): the null pointer at
offset 0 is 0 (the default `--addr0-is-null`); any other pointer has no
address before placement, a `limit` error. -/
def ptrToInt (p : Ptr) : Sea (BitVec 64) := fun _ t =>
  if p = Ptr.null then .ok (0, t) else .error .limit

/-- `sea.ptr.from_int` (O:1064-1076; I:1941-1950): 0 is the null pointer
(whatever `--addr0-is-null` says); any other value is a `limit` error. -/
def ptrFromInt (v : BitVec 64) : Sea Ptr := fun _ t =>
  if v = 0 then .ok (Ptr.null, t) else .error .limit

end Sea

end SeaBed
