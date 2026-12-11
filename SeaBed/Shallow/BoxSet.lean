-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.MemFill

/-!
# A run of cells written with a function of the index: `sea.box.set`

sea-mlir's `sea.box.set` (docs/design/BoxSet.md at sea-mlir 067e18ac;
`I:` lib/Interp/Interpreter.cpp, `execBoxSet`) writes cell
`p + stride * t` with `f t` for every cell number `t < n`:

    %m1 = sea.box.set %m0[%p] (%t) = 0 to %n stride s { ...; sea.yield %v : iC } inplace

With `w = 64` the index width, `k = j - p` and `a = log2 s`, the new
memory is

    M'[j] = (aligned(k) ∧ (k >>u a) <u n) ? f(k >>u a) : M[j]

where `aligned(k)` says that the low `a` bits of `k` are 0. The cells
written are those with `t < min(n, 2^(w-a))` (`Sea.boxSetCells`, the
clamp: `stride * t < 2^w`). The body `f` is a pure integer function of
`t` (sea-mlir's verifier admits only pure integer ops without `nsw` /
`nuw`, so it is total), and is given here as a Lean function
`BitVec 64 → BitVec c`: the new memory reads `f` where it is read, which
is the definition above.

## What sea-run does

sea-run (I:2494-2570 at 067e18ac), with memory errors not deferred (its
default):

1. `cells := min(n, 2^(w-a))`; nothing below happens when `cells = 0`
   (no check, no mark: `n = 0` with a null address is fine);
2. a data memory checks the whole extent first, as memset does: null,
   liveness, and `p.off + stride * (cells - 1) + 1 ≤ size` without wrap
   (`checkRange`); a shadow memory checks nothing;
3. then `limit` errors: more than `maxMemOpCells = 2^20` cells, or
   offsets beyond `2^63` (`cells > 1` and `a + ⌈log2 cells⌉ > 63`, that
   is `cells * 2^a > 2^63`);
4. with `tracked` the object of `p` is marked;
5. for `t = 0 … cells - 1`: the body, then cell `p + (t << a)` gets its
   value as plain bits (a pointer piece there is gone, as under memset).
   The key of a data cell is checked again as a store's, which passes
   after step 2. A shadow cell is keyed (object, `p.off + (t << a)`)
   computed in 65 bits, without wrap.

The body cannot fail (it is total), so the order of its evaluations is
not observable here; the value is the definition.

sea-run counts a step per cell and per body op, and stops at its step
limit (`status: step-limit`, a cut-off). sea-bed's set is not cut: it
writes at most `2^20` cells (step 3), so a set that sea-run stops at its
step limit is written whole here.

## The forms

* the data byte memory `Mem` (the exact layout): `Sea.boxSet`, stride 1
  only (sea-mlir's `sea-verify-shadow` and the interpreter refuse a
  stride above 1 on a data memory of the exact layout,
  `box-set.stride-layout`; the deep embedding refuses it), with
  `tracked`;
* a `KMem` (`SeaBed.Shallow.KMem`): `Sea.kboxSet`, any power-of-two
  stride `2^a` with `a ≤ 62` (sea-mlir's attribute is a positive `i64`).
  A data access of a keyed memory is checked as above; a shadow access
  checks nothing. A key-indexed memory is refused by sea-mlir's verifier
  (`box-set.key-index`) and by the deep embedding; its guard here is
  `stuck`.

Cells are numbered without wrap: the cell of `t` is offset
`p.off + 2^a * t` as a natural number. For a data access the range check
keeps every written cell below the object's size, so this is the
definition's offset modulo `2^64`; for a shadow access it is sea-run's
65-bit offset (`2^a * t < 2^63` after step 3). sea-mlir's expansion
(`sea-expand-box-set`, a wrapping `ptr.add`) differs from sea-run there
only past offset `2^64`; sea-run is the reference.

Each op is given as its guard and its total value, as in
`SeaBed.Shallow.Guards`. Read lemmas (a written cell, a cell outside the
run, a cell between strided cells) at the end.
-/

namespace SeaBed

namespace Sea

/-- The number of cells a `sea.box.set` of `n` cells and stride `2^a`
writes: `min(n, 2^(64-a))`, sea-mlir's `boxSetCells`
(include/sea/Dialect/Sea/Semantics.h at 067e18ac). -/
def boxSetCells (n : BitVec 64) (a : Nat) : Nat := min n.toNat (2 ^ (64 - a))

/-- sea-run's limits on a set of `cells ≥ 1` cells of stride `2^a`, after
the range check (I:2523-2535): `limit` above `maxMemOpCells`, and for
offsets beyond `2^63` (`cells > 1` and `a + ⌈log2 cells⌉ > 63`). -/
def boxSetLimit (cells a : Nat) : Except Outcome Unit :=
  if cells > maxMemOpCells then .error .limit
  else if 1 < cells ∧ 2 ^ 63 < cells * 2 ^ a then .error .limit
  else .ok ()

end Sea

/-! ## The data byte memory -/

namespace Mem

/-- Cell `p + i` holds `f i` for `i < n`, as plain bits (no pointer
piece); every other cell is unchanged. -/
def setRun (m : Mem) (p : Ptr) (n : Nat) (f : BitVec 64 → BitVec 8) : Mem :=
  { m with
    byte := fun o x => if inRange p n o x then f (x - p.off) else m.byte o x
    piece := fun o x => if inRange p n o x then none else m.piece o x }

end Mem

namespace Guard

/-- `sea.box.set` of `n` cells of the data byte memory (stride 1):
nothing for `n = 0`; else the range of the cells, then sea-run's limits. -/
def boxSet (t : ObjTable) (p : Ptr) (n : BitVec 64) : Except Outcome Unit :=
  let cells := Sea.boxSetCells n 0
  if cells = 0 then .ok ()
  else match checkRange t p cells with
    | .ok () => Sea.boxSetLimit cells 0
    | .error e => .error e

end Guard

namespace Total

/-- The value of `sea.box.set` on the data byte memory: the cells
written, and with `tracked` the object of `p` marked when a cell is
written. -/
def boxSet (m : Mem) (p : Ptr) (n : BitVec 64) (tracked : Bool) (f : BitVec 64 → BitVec 8) :
    Mem :=
  let cells := Sea.boxSetCells n 0
  let m' := m.setRun p cells f
  if tracked ∧ cells ≠ 0 then m'.track p else m'

end Total

namespace Sea

/-- `sea.box.set %m[%p] (%t) = 0 to %n { f }` on the data byte memory,
stride 1 (I:2494-2570 at 067e18ac): the guard, then cell `p + t` holds
`f t` for `t < n`; with `tracked`, the object of `p` is marked when
`n ≠ 0`. -/
def boxSet (m : Mem) (p : Ptr) (n : BitVec 64) (tracked : Bool) (f : BitVec 64 → BitVec 8) :
    Sea Mem :=
  fun _ t => (Guard.boxSet t p n).map fun _ => (Total.boxSet m p n tracked f, t)

theorem boxSet_eq_guard (m : Mem) (p : Ptr) (n : BitVec 64) (tracked : Bool)
    (f : BitVec 64 → BitVec 8) (o : Oracle) (t : ObjTable) :
    Sea.boxSet m p n tracked f o t =
      (Guard.boxSet t p n).map fun _ => (Total.boxSet m p n tracked f, t) := rfl

end Sea

/-! ## Keyed and shadow memories -/

namespace KMem

/-- Whether offset `y` of object `o'` is a cell of the run of `cells`
cells of stride `2^a` from offset `x` of object `o`: `y = x + 2^a * t`
with `t < cells`. -/
def setHit (o : ObjId) (x a cells : Nat) (o' : ObjId) (y : Nat) : Bool :=
  decide (o' = o) && decide (x ≤ y) && decide ((y - x) % 2 ^ a = 0) &&
    decide ((y - x) / 2 ^ a < cells)

/-- Cell `x + 2^a * t` of `o` holds `f t`, for `t < cells`; every other
cell is unchanged. -/
def setRun (m : KMem c) (o : ObjId) (x a cells : Nat) (f : BitVec 64 → BitVec c) : KMem c :=
  ⟨fun o' y => if setHit o x a cells o' y then f (BitVec.ofNat 64 ((y - x) / 2 ^ a))
    else m.cell o' y⟩

end KMem

namespace KGuard

/-- `sea.box.set` of `n` cells of stride `2^a`: nothing when no cell is
written; else a data access checks the extent `2^a * (cells - 1) + 1`
from its address, a shadow access nothing; then sea-run's limits. A key
address is `stuck`: sea-mlir's verifier refuses a set of a key-indexed
memory, and so does the deep embedding. -/
def boxSet (t : ObjTable) (ad : KAddr) (n : BitVec 64) (a : Nat) : Except Outcome Unit :=
  let cells := Sea.boxSetCells n a
  if cells = 0 then .ok ()
  else match ad with
    | .data p =>
      match checkRange t p (2 ^ a * (cells - 1) + 1) with
      | .ok () => Sea.boxSetLimit cells a
      | .error e => .error e
    | .shadow _ => Sea.boxSetLimit cells a
    | .key _ => .error .stuck

end KGuard

namespace KTotal

/-- The value of `sea.box.set` of stride `2^a` on a `KMem`. -/
def boxSet (m : KMem c) (ad : KAddr) (n : BitVec 64) (a : Nat) (f : BitVec 64 → BitVec c) :
    KMem c :=
  m.setRun ad.obj ad.off a (Sea.boxSetCells n a) f

end KTotal

namespace Sea

/-- `sea.box.set %m[%p] (%t) = 0 to %n stride 2^a { f }` on a `KMem`
(I:2494-2570 at 067e18ac): the guard of the access, then cell
`p + 2^a * t` holds `f t` for `t < boxSetCells n a`. -/
def kboxSet (m : KMem c) (ad : KAddr) (n : BitVec 64) (a : Nat) (f : BitVec 64 → BitVec c) :
    Sea (KMem c) :=
  fun _ t => (KGuard.boxSet t ad n a).map fun _ => (KTotal.boxSet m ad n a f, t)

end Sea

/-! ## Lemmas: the cell count and the guards -/

namespace Sea

/-- Below the clamp, the cells written are the `n` of the op. -/
theorem boxSetCells_of_le {n : BitVec 64} {a : Nat} (h : n.toNat ≤ 2 ^ (64 - a)) :
    boxSetCells n a = n.toNat := Nat.min_eq_left h

/-- Stride 1: the cells written are the `n` of the op. -/
theorem boxSetCells_zero (n : BitVec 64) : boxSetCells n 0 = n.toNat :=
  boxSetCells_of_le (by have := n.isLt; simp only [Nat.sub_zero]; omega)

/-- The clamp: at most `2^(64-a)` cells. -/
theorem boxSetCells_le (n : BitVec 64) (a : Nat) : boxSetCells n a ≤ 2 ^ (64 - a) :=
  Nat.min_le_right _ _

/-- No cell for `n = 0`. -/
@[simp] theorem boxSetCells_zero_n (a : Nat) : boxSetCells 0 a = 0 := by simp [boxSetCells]

/-- A set of the data byte memory with `n = 0` checks nothing and leaves
the memory as it is. -/
theorem boxSet_zero (m : Mem) (p : Ptr) (tracked : Bool) (f : BitVec 64 → BitVec 8) :
    Sea.boxSet m p 0 tracked f = pure m := by
  funext o t
  have hm : m.setRun p 0 f = m := by
    cases m; simp [Mem.setRun, inRange]
  simp [Sea.boxSet, Guard.boxSet, Total.boxSet, boxSetCells, hm, Except.map, pure, ReaderT.pure, StateT.pure,
    Except.pure]

/-- A set of a `KMem` with `n = 0` checks nothing and leaves the memory as
it is. -/
theorem kboxSet_zero (m : KMem c) (ad : KAddr) (a : Nat) (f : BitVec 64 → BitVec c) :
    Sea.kboxSet m ad 0 a f = pure m := by
  funext o t
  have hm : m.setRun ad.obj ad.off a 0 f = m := by
    cases m; simp [KMem.setRun, KMem.setHit]
  simp [Sea.kboxSet, KGuard.boxSet, KTotal.boxSet, boxSetCells, hm, Except.map, pure, ReaderT.pure,
    StateT.pure, Except.pure]

end Sea

/-- A shadow access checks nothing but sea-run's limits. -/
theorem KGuard.boxSet_shadow (t : ObjTable) (p : Ptr) (n : BitVec 64) (a : Nat) :
    KGuard.boxSet t (.shadow p) n a =
      if Sea.boxSetCells n a = 0 then .ok () else Sea.boxSetLimit (Sea.boxSetCells n a) a := by
  rfl

/-! ## Proof interface: reading a set -/

namespace Mem

/-- A set of no cell is the memory itself. -/
theorem setRun_zero (m : Mem) (p : Ptr) (f : BitVec 64 → BitVec 8) : m.setRun p 0 f = m := by
  cases m; simp [setRun, inRange]

theorem byte_setRun (m : Mem) (p : Ptr) (n : Nat) (f : BitVec 64 → BitVec 8) (o : ObjId)
    (x : BitVec 64) : (m.setRun p n f).byte o x =
      if inRange p n o x then f (x - p.off) else m.byte o x := rfl

/-- **Hit.** Cell `p + i` of a set holds `f i`, for `i < n ≤ 2^64`. -/
theorem byte_setRun_of_lt (m : Mem) (p : Ptr) (n : Nat) (f : BitVec 64 → BitVec 8) (i : Nat)
    (hi : i < n) (hn : n ≤ 2 ^ 64) :
    (m.setRun p n f).byte p.obj (p.off + BitVec.ofNat 64 i) = f (BitVec.ofNat 64 i) := by
  have hx : (p.off + BitVec.ofNat 64 i - p.off).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hx' : p.off + BitVec.ofNat 64 i - p.off = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have hin : inRange p n p.obj (p.off + BitVec.ofNat 64 i) = true := by
    simp only [inRange, hx, hi, decide_true, Bool.and_self]
  rw [byte_setRun]
  simp only [hin, ↓reduceIte, hx']

/-- **Skip.** A set leaves every cell outside its run unchanged. -/
theorem byte_setRun_of_not_mem (m : Mem) (p : Ptr) (n : Nat) (f : BitVec 64 → BitVec 8)
    (o : ObjId) (x : BitVec 64) (h : o ≠ p.obj ∨ ∀ i < n, x ≠ p.off + BitVec.ofNat 64 i) :
    (m.setRun p n f).byte o x = m.byte o x := by
  rw [byte_setRun]
  split
  · rename_i hin
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨ho, hlt⟩ := hin
    rcases h with h | h
    · exact absurd ho h
    · exact absurd (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
        BitVec.sub_add_cancel]) (h _ hlt)
  · rfl

/-- **Different objects:** a read gives the old contents. -/
theorem readBytes_setRun_of_obj_ne (m : Mem) (p q : Ptr) (n : Nat) (f : BitVec 64 → BitVec 8)
    (k : Nat) (h : q.obj ≠ p.obj) : (m.setRun p n f).readBytes q k = m.readBytes q k :=
  readBytes_congr _ _ _ _ fun _ _ => byte_setRun_of_not_mem _ _ _ _ _ _ (.inl h)

/-- **Same object, disjoint byte ranges:** a read gives the old
contents. -/
theorem readBytes_setRun_of_disjoint (m : Mem) (p q : Ptr) (n : Nat) (f : BitVec 64 → BitVec 8)
    (k : Nat) (h : Disjoint p n q k) : (m.setRun p n f).readBytes q k = m.readBytes q k :=
  readBytes_congr _ _ _ _ fun j hj =>
    byte_setRun_of_not_mem _ _ _ _ _ _ (.inr fun i hi heq => h i hi j hj heq.symm)

/-- A set writes plain bits: it adds no pointer piece. -/
theorem noPtr_setRun (m : Mem) (p : Ptr) (n : Nat) (f : BitVec 64 → BitVec 8) (h : NoPtr m) :
    NoPtr (m.setRun p n f) := by
  intro o x
  simp only [setRun]
  split <;> simp_all [NoPtr]

/-- A written cell holds no pointer piece: a pointer stored there before
is gone. -/
theorem piece_setRun_of_lt (m : Mem) (p : Ptr) (n : Nat) (f : BitVec 64 → BitVec 8) (i : Nat)
    (hi : i < n) (hn : n ≤ 2 ^ 64) :
    (m.setRun p n f).piece p.obj (p.off + BitVec.ofNat 64 i) = none := by
  have hx : (p.off + BitVec.ofNat 64 i - p.off).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hin : inRange p n p.obj (p.off + BitVec.ofNat 64 i) = true := by
    simp only [inRange, hx, hi, decide_true, Bool.and_self]
  show (if inRange p n p.obj (p.off + BitVec.ofNat 64 i) = true then none else _) = none
  simp only [hin, ↓reduceIte]

end Mem

namespace KMem

theorem cell_setRun (m : KMem c) (o : ObjId) (x a cells : Nat) (f : BitVec 64 → BitVec c)
    (o' : ObjId) (y : Nat) : (m.setRun o x a cells f).cell o' y =
      if setHit o x a cells o' y then f (BitVec.ofNat 64 ((y - x) / 2 ^ a)) else m.cell o' y :=
  rfl

/-- **Hit.** Cell `x + 2^a * t` of a set holds `f t`, for `t < cells`. -/
theorem cell_setRun_hit (m : KMem c) (o : ObjId) (x a cells : Nat) (f : BitVec 64 → BitVec c)
    (t : Nat) (ht : t < cells) :
    (m.setRun o x a cells f).cell o (x + 2 ^ a * t) = f (BitVec.ofNat 64 t) := by
  have hp : 0 < 2 ^ a := Nat.two_pow_pos a
  have hd : 2 ^ a * t / 2 ^ a = t := Nat.mul_div_cancel_left _ hp
  simp [cell_setRun, setHit, hd, ht, Nat.add_sub_cancel_left]

/-- **Skip, outside the run.** A cell of another object, before the run,
or past its last cell keeps its old value. -/
theorem cell_setRun_of_outside (m : KMem c) (o o' : ObjId) (x a cells y : Nat)
    (f : BitVec 64 → BitVec c) (h : o' ≠ o ∨ y < x ∨ x + 2 ^ a * cells ≤ y) :
    (m.setRun o x a cells f).cell o' y = m.cell o' y := by
  rw [cell_setRun]
  split
  · rename_i hin
    simp only [setHit, Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨⟨⟨ho, hxy⟩, _⟩, hlt⟩ := hin
    have hp : 0 < 2 ^ a := Nat.two_pow_pos a
    rcases h with h | h | h
    · exact absurd ho h
    · omega
    · have := (Nat.div_lt_iff_lt_mul hp).mp hlt
      rw [Nat.mul_comm] at this
      omega
  · rfl

/-- **Skip, between strided cells.** A cell whose distance from the
start is not a multiple of the stride keeps its old value. -/
theorem cell_setRun_of_unaligned (m : KMem c) (o o' : ObjId) (x a cells y : Nat)
    (f : BitVec 64 → BitVec c) (h : (y - x) % 2 ^ a ≠ 0) :
    (m.setRun o x a cells f).cell o' y = m.cell o' y := by
  rw [cell_setRun]
  split
  · rename_i hin
    simp only [setHit, Bool.and_eq_true, decide_eq_true_eq] at hin
    exact absurd hin.1.2 h
  · rfl

/-- **Read one written cell.** A one-cell read at `x + 2^a * t` of a set
gives `f t`, for `t < cells`. -/
theorem read_setRun_hit (m : KMem c) (o : ObjId) (x a cells : Nat) (f : BitVec 64 → BitVec c)
    (t : Nat) (ht : t < cells) :
    (m.setRun o x a cells f).read o (x + 2 ^ a * t) 1 = 0#0 ++ f (BitVec.ofNat 64 t) := by
  simp only [read, cell_setRun_hit _ _ _ _ _ _ _ ht]

/-- **Disjoint cells:** a read of `k` cells outside the run's extent gives
the old contents. -/
theorem read_setRun_of_disjoint (m : KMem c) (o o' : ObjId) (x a cells y k : Nat)
    (f : BitVec 64 → BitVec c) (h : o' ≠ o ∨ y + k ≤ x ∨ x + 2 ^ a * cells ≤ y) :
    (m.setRun o x a cells f).read o' y k = m.read o' y k :=
  read_congr _ _ _ _ _ fun j hj => cell_setRun_of_outside _ _ _ _ _ _ _ _ (by
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (by omega)))

end KMem

end SeaBed
