-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Guards
import SeaBed.Shallow.KMem

/-!
# Constant data in memory: `sea.mem.fill`

`sea.mem.fill %m[%p], dense<[d₀, d₁, …]> : tensor<NxiC>` writes cell `k`
of the data at `p + k` (sea-mlir's SeaOps.td `Sea_MemFillOp` and
docs/design/MemFill.md at 067e18ac; `I:` lib/Interp/Interpreter.cpp,
`execMem`). It is a memcpy from constant data, the form of an LLVM global
initializer, not a memset. The op verifier (`verifyMemFillData`) gives a
1-D list of at least one cell of the memory's cell type, with `N` cells
that fit the index space (`N < 2^w`, one index unit per cell on the exact
and keyed layouts; word layouts are not modelled, as elsewhere).

## What sea-run does

With memory errors not deferred (sea-run's default), sea-run consumes the
memory, marks the object of `p` when the fill is `tracked` (a fill always
writes, so there is no length-0 exception as for memset), stops with a
`limit` error when `N` exceeds the cell limit of the other range ops
(`maxMemOpCells = 2^20`: "fill of N cells exceeds the interpreter
limit", before any cell is checked), and then, for `k = 0 … N-1` in
order, computes the key of cell `k` (`cellKey`, which checks a data
access as a load does: null, liveness, `p.off + k <u size` in 64 bits)
and writes the cell, plain bits, no pointer piece. The first failing
cell stops the run. So a fill of `2^20` cells runs, and one of `2^20 + 1`
cells stops with `limit` even when its cells are out of bounds.

The checks of the `N` cells are one comparison here (`checkRange`): every
cell lies in one object, so they fail for the same reason, and with
`N ≤ 2^64` all are in bounds exactly when `p.off + N ≤ size`
(`checkCells_eq_checkRange`, which proves the closed form equal to the
cell-by-cell checks). The cells written before a failing one are not
observable and are not modelled.

A fill of more than `maxDenseElems` cells (`SeaBed.Deep.Syntax`) has
data sea-bed does not read; its verdict is the limit whatever the data,
so the deep embedding gives it as `Sea.fillOver`, the limit alone.

## The forms

* the data byte memory `Mem`: `Sea.memFill`, with `tracked`;
* a `KMem` (`SeaBed.Shallow.KMem`): `Sea.kmemFill`. A data access of a
  keyed memory is checked as above (`KGuard.range`); a shadow access
  checks nothing and its offsets do not wrap (cell `k` is offset
  `p.off + k` in 65 bits); an access through a key has the `keyRoom`
  limit of the other key ops.

Each op is given as its guard and its total value, as in
`SeaBed.Shallow.Guards`; `Sea.memFill_eq_guard` and `Sea.kmemFill` are
those by definition. The data is an array of cells (`cellsOf` makes it
from the attribute's integers). Read-over-write lemmas at the end.
-/

namespace SeaBed

/-- The cells of a dense integer attribute of `w`-bit elements: each
integer modulo `2^w` (the checker gives them as natural numbers below
`2^w`). -/
def cellsOf (w : Nat) (data : Array Nat) : Array (BitVec w) := data.map (BitVec.ofNat w)

/-- The `k` cells `data[a] … data[a+k-1]` as one integer, little-endian
(cell `a` holds the low bits): what a read of `k` cells from cell `a` of
a fill gives. Cells past the data are 0 (no lemma reads them). -/
def cellsLE (data : Array (BitVec c)) (a : Nat) : (k : Nat) → BitVec (c * k)
  | 0 => 0#0
  | k + 1 => cellsLE data (a + 1) k ++ data.getD a 0

namespace Mem

/-- Cell `p + k` holds `data[k]` for `k < data.size`, as plain bits (no
pointer piece); every other cell is unchanged. -/
def fillCells (m : Mem) (p : Ptr) (data : Array (BitVec 8)) : Mem :=
  { m with
    byte := fun o x => if inRange p data.size o x then data.getD (x - p.off).toNat 0 else m.byte o x
    piece := fun o x => if inRange p data.size o x then none else m.piece o x }

end Mem

namespace Guard

/-- `sea.mem.fill` of `n` cells: nothing for `n = 0` (the verifier
refuses it; sea-run's loop then checks no cell), `limit` above
`maxMemOpCells` (I:1906-1911), else the range. -/
def memFill (t : ObjTable) (p : Ptr) (n : Nat) : Except Outcome Unit :=
  if n = 0 then .ok ()
  else if n > maxMemOpCells then .error .limit
  else checkRange t p n

end Guard

namespace Total

/-- The value of `sea.mem.fill`: the cells written, and with `tracked`
the object of `p` marked. -/
def memFill (m : Mem) (p : Ptr) (data : Array (BitVec 8)) (tracked : Bool) : Mem :=
  let m' := m.fillCells p data
  if tracked then m'.track p else m'

end Total

namespace Sea

/-- `sea.mem.fill %m[%p], data` on the data byte memory (SeaOps.td
`Sea_MemFillOp`; I:1903-1919 at 067e18ac): the cell limit, then the
range check of the cells, then cell `k` of `data` at `p + k`; with
`tracked`, the object of `p` is marked. -/
def memFill (m : Mem) (p : Ptr) (data : Array (BitVec 8)) (tracked : Bool := false) :
    Sea Mem :=
  fun _ t => (Guard.memFill t p data.size).map fun _ => (Total.memFill m p data tracked, t)

theorem memFill_eq_guard (m : Mem) (p : Ptr) (data : Array (BitVec 8)) (tracked : Bool)
    (o : Oracle) (t : ObjTable) :
    Sea.memFill m p data tracked o t =
      (Guard.memFill t p data.size).map fun _ => (Total.memFill m p data tracked, t) := rfl

end Sea

/-! ## Keyed, shadow and key-indexed memories -/

namespace KMem

/-- Cell `x + k` of `o` holds `data[k]`, for `k < data.size`. -/
def writeCells (m : KMem c) (o : ObjId) (x : Nat) (data : Array (BitVec c)) : KMem c :=
  ⟨fun o' y => if inCells o x data.size o' y then data.getD (y - x) 0 else m.cell o' y⟩

end KMem

namespace KGuard

/-- `sea.mem.fill` of `n` cells: nothing for `n = 0`, `limit` above
`maxMemOpCells`, else the range of the access (`range`: a data range in
one comparison, nothing for a shadow access, `keyRoom` for a key). -/
def fill (t : ObjTable) (a : KAddr) (n : Nat) : Except Outcome Unit :=
  if n = 0 then .ok ()
  else if n > maxMemOpCells then .error .limit
  else range t a n

end KGuard

namespace KTotal

/-- The value of `sea.mem.fill`. -/
def fill (m : KMem c) (a : KAddr) (data : Array (BitVec c)) : KMem c :=
  m.writeCells a.obj a.off data

end KTotal

namespace Sea

/-- `sea.mem.fill` of a `KMem` (I:1903-1919): the guard of the access,
then cell `k` of `data` at cell `k` from the address. -/
def kmemFill (m : KMem c) (a : KAddr) (data : Array (BitVec c)) : Sea (KMem c) :=
  fun _ t => (KGuard.fill t a data.size).map fun _ => (KTotal.fill m a data, t)

/-- `sea.mem.fill` of `n` cells, `n > maxDenseElems`, of a memory `m` of
any form, whose data sea-bed does not read: sea-run's cell limit stops
it before any cell is read or checked (I:1906-1911), so it is `limit`
whatever the data and the address. The deep embedding gives only such
fills this form; `n` is kept for the reader. -/
def fillOver (_m : α) (_n : Nat) : Sea α := fun _ _ => .error .limit

end Sea

/-! ## The range check is sea-run's cell-by-cell check -/

theorem checkCell_of_ne (t : ObjTable) (p : Ptr) (h : p.obj ≠ .null) :
    checkCell t p = match t.lookup p.obj with
      | none => .error .stuck
      | some info => if p.off < info.size then .ok () else .error (.memError .oob) := by
  unfold checkCell
  split
  · contradiction
  · rfl

theorem checkRange_of_ne (t : ObjTable) (p : Ptr) (n : Nat) (h : p.obj ≠ .null) :
    checkRange t p n = match t.lookup p.obj with
      | none => .error .stuck
      | some info =>
        if p.off.toNat + n ≤ info.size.toNat then .ok () else .error (.memError .oob) := by
  unfold checkRange
  split
  · contradiction
  · rfl

/-- The cell-by-cell checks of a known object, as a test of every cell's
offset. -/
theorem checkCells_of_lookup (t : ObjTable) (p : Ptr) (info : ObjInfo) (n : Nat)
    (hnull : p.obj ≠ .null) (hl : t.lookup p.obj = some info) :
    checkCells t p n =
      if ∀ i < n, p.off + BitVec.ofNat 64 i < info.size then .ok () else .error (.memError .oob) := by
  induction n generalizing p with
  | zero => simp [checkCells]
  | succ n ih =>
    have hc : checkCell t p =
        if p.off < info.size then .ok () else .error (.memError .oob) := by
      rw [checkCell_of_ne t p hnull, hl]
    by_cases h0 : p.off < info.size
    · simp only [checkCells, hc, h0, ite_true, bind, Except.bind]
      rw [ih (p.add 1) (by simpa using hnull) (by simpa using hl)]
      simp only [Ptr.add_off, off_add_one_add]
      by_cases hall : ∀ i < n + 1, p.off + BitVec.ofNat 64 i < info.size
      · have : ∀ i < n, p.off + BitVec.ofNat 64 (i + 1) < info.size :=
          fun i hi => hall (i + 1) (by omega)
        rw [ite_eq_left this, ite_eq_left hall]
      · have : ¬ ∀ i < n, p.off + BitVec.ofNat 64 (i + 1) < info.size := fun h =>
          hall fun i hi => by
            cases i with
            | zero => simpa using h0
            | succ i => exact h i (by omega)
        rw [ite_eq_right this, ite_eq_right hall]
    · have : ¬ ∀ i < n + 1, p.off + BitVec.ofNat 64 i < info.size :=
        fun h => h0 (by simpa using h 0 (by omega))
      simp only [checkCells, hc, h0, this, ite_false]
      rfl

/-- Every cell of `n ≤ 2^64` cells from offset `off` is below `size`
(offsets modulo 2^64) exactly when `off + n ≤ size` as numbers: a range
that wraps contains offset `2^64 - 1`, which no 64-bit size exceeds. -/
theorem allCells_lt_iff (off size : BitVec 64) (n : Nat) (h0 : 0 < n) (hn : n ≤ 2 ^ 64) :
    (∀ i < n, off + BitVec.ofNat 64 i < size) ↔ off.toNat + n ≤ size.toNat := by
  have hs := size.isLt
  have ho := off.isLt
  constructor
  · intro h
    apply Classical.byContradiction
    intro hlt
    by_cases hge : size.toNat ≤ off.toNat
    · have := h 0 h0
      simp [BitVec.lt_def] at this
      omega
    · have := h (size.toNat - off.toNat) (by omega)
      simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (a := size.toNat - off.toNat) (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
      omega
  · intro h i hi
    simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- **The closed form is the cell-by-cell check.** For `0 < n ≤ 2^64`,
checking the `n` cells from `p` one by one, as sea-run does for the
cells of a fill (`cellKey`), gives the outcome of `checkRange`: null,
then an object that is not in the table, then out of bounds. -/
theorem checkCells_eq_checkRange (t : ObjTable) (p : Ptr) (n : Nat) (h0 : 0 < n)
    (hn : n ≤ 2 ^ 64) : checkCells t p n = checkRange t p n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  by_cases hp : p.obj = .null
  · simp only [checkCells, checkCell, checkRange, hp]
    rfl
  · rw [checkRange_of_ne t p _ hp]
    cases hl : t.lookup p.obj with
    | none => simp only [checkCells, checkCell_of_ne t p hp, hl]; rfl
    | some info =>
      rw [checkCells_of_lookup t p info _ hp hl]
      simp only [allCells_lt_iff _ _ _ h0 hn]

/-! ## Proof interface: reading a fill -/

namespace Mem

theorem byte_fillCells (m : Mem) (p : Ptr) (data : Array (BitVec 8)) (o : ObjId)
    (x : BitVec 64) : (m.fillCells p data).byte o x =
      if inRange p data.size o x then data.getD (x - p.off).toNat 0 else m.byte o x := rfl

/-- Cell `p + i` of a fill holds `data[i]`, for `i < data.size ≤ 2^64`. -/
theorem byte_fillCells_of_lt (m : Mem) (p : Ptr) (data : Array (BitVec 8)) (i : Nat)
    (hi : i < data.size) (hn : data.size ≤ 2 ^ 64) :
    (m.fillCells p data).byte p.obj (p.off + BitVec.ofNat 64 i) = data.getD i 0 := by
  have hx : (p.off + BitVec.ofNat 64 i - p.off).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp [byte_fillCells, inRange, hx, hi]

/-- A fill leaves every cell outside its range unchanged. -/
theorem byte_fillCells_of_not_mem (m : Mem) (p : Ptr) (data : Array (BitVec 8)) (o : ObjId)
    (x : BitVec 64) (h : o ≠ p.obj ∨ ∀ i < data.size, x ≠ p.off + BitVec.ofNat 64 i) :
    (m.fillCells p data).byte o x = m.byte o x := by
  rw [byte_fillCells]
  split
  · rename_i hin
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨ho, hlt⟩ := hin
    rcases h with h | h
    · exact absurd ho h
    · exact absurd (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
        BitVec.sub_add_cancel]) (h _ hlt)
  · rfl

/-- **Read inside a fill.** Reading `k` bytes at `p + a` from a fill at
`p`, with `a + k ≤ data.size ≤ 2^64`, gives the cells `a … a+k-1` of the
data, little-endian. -/
theorem readBytes_fillCells_inside (m : Mem) (p q : Ptr) (data : Array (BitVec 8)) (a k : Nat)
    (hobj : q.obj = p.obj) (hoff : q.off = p.off + BitVec.ofNat 64 a)
    (hk : a + k ≤ data.size) (hn : data.size ≤ 2 ^ 64) :
    (m.fillCells p data).readBytes q k = cellsLE data a k := by
  induction k generalizing q a with
  | zero => rfl
  | succ k ih =>
    simp only [readBytes, cellsLE]
    congr 1
    · apply ih (q.add 1) (a + 1) (by simpa using hobj) _ (by omega)
      rw [Ptr.add_off, hoff, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    · rw [hobj, hoff, byte_fillCells_of_lt _ _ _ _ (by omega) hn]

/-- **Different objects:** the old contents. -/
theorem readBytes_fillCells_of_obj_ne (m : Mem) (p q : Ptr) (data : Array (BitVec 8)) (k : Nat)
    (h : q.obj ≠ p.obj) : (m.fillCells p data).readBytes q k = m.readBytes q k :=
  readBytes_congr _ _ _ _ fun _ _ => byte_fillCells_of_not_mem _ _ _ _ _ (.inl h)

/-- **Same object, disjoint byte ranges:** the old contents. -/
theorem readBytes_fillCells_of_disjoint (m : Mem) (p q : Ptr) (data : Array (BitVec 8))
    (k : Nat) (h : Disjoint p data.size q k) :
    (m.fillCells p data).readBytes q k = m.readBytes q k :=
  readBytes_congr _ _ _ _ fun j hj =>
    byte_fillCells_of_not_mem _ _ _ _ _ (.inr fun i hi heq => h i hi j hj heq.symm)

/-- A fill writes plain bits: it adds no pointer piece. -/
theorem noPtr_fillCells (m : Mem) (p : Ptr) (data : Array (BitVec 8)) (h : NoPtr m) :
    NoPtr (m.fillCells p data) := by
  intro o x
  simp only [fillCells]
  split <;> simp_all [NoPtr]

end Mem

namespace KMem

theorem cell_writeCells (m : KMem c) (o : ObjId) (x : Nat) (data : Array (BitVec c))
    (o' : ObjId) (y : Nat) : (m.writeCells o x data).cell o' y =
      if inCells o x data.size o' y then data.getD (y - x) 0 else m.cell o' y := rfl

/-- **Read inside a fill.** Reading `k` cells from cell `a` of a fill,
`a + k ≤ data.size`, gives the cells `a … a+k-1` of the data,
little-endian. -/
theorem read_writeCells_inside (m : KMem c) (o : ObjId) (x : Nat) (data : Array (BitVec c))
    (a k : Nat) (hk : a + k ≤ data.size) :
    (m.writeCells o x data).read o (x + a) k = cellsLE data a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [read, cellsLE]
    congr 1
    · rw [show x + a + 1 = x + (a + 1) by omega]
      exact ih (a + 1) (by omega)
    · simp [cell_writeCells, inCells, show a < data.size by omega]

/-- **Disjoint cells:** a read outside a fill's cells gives the old
contents. -/
theorem read_writeCells_of_disjoint (m : KMem c) (o o' : ObjId) (x y k : Nat)
    (data : Array (BitVec c)) (h : o' ≠ o ∨ y + k ≤ x ∨ x + data.size ≤ y) :
    (m.writeCells o x data).read o' y k = m.read o' y k :=
  read_congr _ _ _ _ _ fun j hj => by
    rw [cell_writeCells]
    split
    · rename_i hin
      simp only [inCells, Bool.and_eq_true, decide_eq_true_eq] at hin
      obtain ⟨⟨ho, h1⟩, h2⟩ := hin
      rcases h with h | h | h
      · exact absurd ho h
      · omega
      · omega
    · rfl

end KMem

end SeaBed
