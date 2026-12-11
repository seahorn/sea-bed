-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.LoopWriteMulti

/-!
# Address-indexed memories

A model of the two memories indexed by a plain 64-bit address that a
placed program uses, with no object and no pointer:

* `!sea.mem<!sea.addr<64>, iC, keyed>`: a `C`-bit cell at every address,
  independent of its neighbours;
* `!sea.mem<!sea.addr<64>, i8>`, the exact layout: a byte at every
  address.

Both are an `AMem c`, a map from addresses to `c`-bit cells. sea-bed
has no `!sea.addr` type: neither the deep embedding nor the parser reads
these memories, so **this model is unchecked against sea-run** until the
deep embedding reads `!sea.addr`. It follows sea-run at sea-mlir
067e18ac, equal on the files cited to the tag v0.9.0 (`I:`
lib/Interp/Interpreter.cpp, `T:` include/sea/Dialect/Sea/SeaTypes.td,
`V:` lib/Dialect/Sea/SeaDialect.cpp, `O:` lib/Dialect/Sea/SeaOps.cpp,
`M:` docs/design/Memory.md):

* The cell key of an access at address `a` is `a + k` in the address's
  64 bits (`key`, I:1244-1249): addresses wrap modulo 2^64, as the
  design's ranges do (M:57-63). Both layouts take the key unchanged
  (`cellKey`, I:1482-1488).
* No check: no null, bounds or liveness check (`key` returns before the
  pointer checks; `checkRange` passes every non-pointer index,
  I:1276-1279). The `align` and promise checks only warn
  (`checkAlign`, I:1313-1336; `checkPromise`, I:1453-1480).
* A load of `n` cells reads cells `a, a + 1, ..., a + n - 1`,
  little-endian (I:1641-1718), and a store writes them (`cellOf`,
  I:976-987; I:1893-1901). In the keyed layout an access is one whole
  cell (`verifyCellValue`, O:1010-1023), whose width is whole bytes
  (V:52-58). In the exact layout of a byte-addressed index the cell is
  one byte (V:72-75), and a load of `n` bytes reads the `n` consecutive
  bytes from `a`, wrapping past 2^64 - 1.
* Initial contents: `sea.mem.const %v` fills every cell with `v`
  (`Buffer::fill`, I:1618-1621; I:1575-1576); `sea.mem.nondet [site]`
  reads the input of the site at the address, keyed by the address in
  decimal with no object (I:33-39, I:1577-1585).

A store of `n` cells is modelled for `n ≤ 2^64`: cell `y` holds piece
`(y - a) mod 2^64` of the value. sea-run writes the cells in order, so
for more cells the last write would win; no access has that many cells,
since an MLIR integer has fewer than 2^24 bits.

## What is left out

`sea.mem.nondet` of an address memory is not modelled: sea-bed's oracle
keys memory cells by (object, offset), and a cell keyed by a bare
address is not read (`SeaBed.Deep.Inputs`); any initial memory is an
`AMem` all the same. The range ops (`sea.memset`, `sea.memmove`,
`sea.memhavoc`, `sea.mem.fill`), the provenance of placed address bits
(`trackProv`, read only by the print ops), addresses stored as cells,
word-addressed memories and other address widths are not modelled.

## Free views

`AMem.cell` is the view a `sea.box.all` body reads through a keyed load
(`run'_akload`) or a one-byte load (`run'_aload_one`); its cells can be
set to any values (`LoopWrite.amem_cell_free`), the `hfree` premise of
`LoopWrite.allCells_complete`. For `w`-byte entries at stride `w` the
view is the `w`-cell load (`run'_aload`); `LoopWrite.amem_entry_free`
sets the `N` entries to any values, keeping every other cell, when
`w N ≤ 2^64` so that they do not overlap (`LoopWrite.entries_of_guard`
gives it from a 64-bit guard). Entries may wrap past address 2^64 - 1:
the premise is all that keeps them apart.

`KMem` is not reused: its offsets are numbers that do not wrap and its
cells are keyed by an object as well. An `AMem` read at an address near
2^64 continues at address 0, where a `KMem` read continues past 2^64.
-/

namespace SeaBed

/-- A memory of `c`-bit cells indexed by a 64-bit address: the keyed
layout at any `c`, the exact byte layout at `c = 8`. -/
structure AMem (c : Nat) where
  cell : BitVec 64 → BitVec c

namespace AMem

/-- `sea.mem.const %v`: every cell holds `v` (I:1618-1621). -/
def const (v : BitVec c) : AMem c := ⟨fun _ => v⟩

/-- The `n` cells from address `a`, little-endian, the addresses
wrapping: the cell at `a` holds the low bits (I:1641-1718). -/
def read (m : AMem c) (a : BitVec 64) : (n : Nat) → BitVec (c * n)
  | 0 => 0#0
  | n + 1 => m.read (a + 1) n ++ m.cell a

/-- Whether address `y` is one of the `n` cells from `a`, wrapping. -/
def inCells (a : BitVec 64) (n : Nat) (y : BitVec 64) : Bool :=
  decide ((y - a).toNat < n)

/-- Write the `n ≤ 2^64` cells of `v` from address `a`: cell `a + i`
holds bits `c i .. c i + c - 1` of `v` (I:1893-1901). -/
def write (m : AMem c) (a : BitVec 64) (n : Nat) (v : BitVec (c * n)) : AMem c :=
  ⟨fun y => if inCells a n y then v.extractLsb' (c * (y - a).toNat) c else m.cell y⟩

/-- The cell at `a` holds `v`: a store of one cell. -/
def set (m : AMem c) (a : BitVec 64) (v : BitVec c) : AMem c :=
  ⟨fun y => if y = a then v else m.cell y⟩

end AMem

/-! ## The ops -/

namespace Sea

/-- `sea.load` of a keyed address memory: one whole cell, no check. -/
def akload (m : AMem c) (a : BitVec 64) : Sea (BitVec c) := pure (m.cell a)

/-- `sea.store` of a keyed address memory: one whole cell, no check. -/
def akstore (m : AMem c) (a : BitVec 64) (v : BitVec c) : Sea (AMem c) := pure (m.set a v)

/-- `sea.load` of `n` bytes from an exact byte address memory: the `n`
bytes from `a`, wrapping, little-endian, no check. -/
def aload (n : Nat) (m : AMem 8) (a : BitVec 64) : Sea (BitVec (8 * n)) :=
  pure (m.read a n)

/-- `sea.store` of `n` bytes to an exact byte address memory, no check. -/
def astore (n : Nat) (m : AMem 8) (a : BitVec 64) (v : BitVec (8 * n)) : Sea (AMem 8) :=
  pure (m.write a n v)

end Sea

/-! ## Proof interface -/

namespace AMem

/-- A keyed load reads the cell, whatever the oracle and the table. -/
theorem run'_akload (m : AMem c) (a : BitVec 64) (o : Oracle) (t : ObjTable) :
    (Sea.akload m a).run' o t = .ok (m.cell a, t) := rfl

/-- A byte load reads the bytes from its address. -/
theorem run'_aload (n : Nat) (m : AMem 8) (a : BitVec 64) (o : Oracle) (t : ObjTable) :
    (Sea.aload n m a).run' o t = .ok (m.read a n, t) := rfl

/-- One cell read is the cell. -/
theorem read_one (m : AMem 8) (a : BitVec 64) : m.read a 1 = m.cell a := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [read, BitVec.getLsbD_append]
  simp [show j < 8 by omega]

/-- A one-byte load reads the byte at its address. -/
theorem run'_aload_one (m : AMem 8) (a : BitVec 64) (o : Oracle) (t : ObjTable) :
    (Sea.aload 1 m a).run' o t = .ok (m.cell a, t) := by
  rw [run'_aload, read_one]

/-- A keyed store sets the cell and only it. -/
theorem cell_set (m : AMem c) (a v y) : (m.set a v).cell y = if y = a then v else m.cell y := rfl

private theorem add_ofNat_succ (a : BitVec 64) (q : Nat) :
    a + 1 + BitVec.ofNat 64 q = a + BitVec.ofNat 64 (q + 1) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1]
  rfl

/-- Reading `k` cells is reading cell `j / c` from `a` for bit `j`,
little-endian, the address wrapping. -/
theorem getLsbD_read (m : AMem c) (a : BitVec 64) (k j : Nat) (hc : 0 < c) (hj : j < c * k) :
    (m.read a k).getLsbD j = (m.cell (a + BitVec.ofNat 64 (j / c))).getLsbD (j % c) := by
  induction k generalizing a j with
  | zero => simp at hj
  | succ k ih =>
    simp only [read, BitVec.getLsbD_append]
    by_cases hlt : j < c
    · simp [hlt, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ite_false]
      have hk : j - c < c * k := by rw [Nat.mul_succ] at hj; omega
      rw [ih _ _ hk]
      have hd : (j - c) / c + 1 = j / c := (Nat.div_eq_sub_div hc (by omega)).symm
      have hm : (j - c) % c = j % c := (Nat.mod_eq_sub_mod (by omega)).symm
      rw [hm, ← hd, add_ofNat_succ]

/-- The distance from `a` to `a + x` is `x`, for `x < 2^64`. -/
theorem toNat_add_ofNat_sub (a : BitVec 64) (x : Nat) (h : x < 2 ^ 64) :
    (a + BitVec.ofNat 64 x - a).toNat = x := by
  have : a + BitVec.ofNat 64 x - a = BitVec.ofNat 64 x := by bv_omega
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- **Store then load:** a read of the `n ≤ 2^64` cells a write wrote
gives the written value, also when they wrap past 2^64 - 1. -/
theorem read_write_self (m : AMem c) (a : BitVec 64) (n : Nat) (hn : n ≤ 2 ^ 64)
    (v : BitVec (c * n)) : (m.write a n v).read a n = v := by
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp at hj
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_read _ _ _ _ hc hj]
  have hjc : j / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]; rwa [Nat.mul_comm] at hj
  have hd := toNat_add_ofNat_sub a (j / c) (by omega)
  simp only [write, inCells, hd, hjc, decide_true, ↓reduceIte, BitVec.getLsbD_extractLsb',
    Nat.mod_lt _ hc, Bool.true_and]
  congr 1
  have := Nat.div_add_mod j c
  rw [Nat.mul_comm] at this ⊢
  omega

/-- A write leaves every cell outside its `n` cells unchanged: in a keyed
memory a store at `a + 1` does not touch the cell at `a`. -/
theorem cell_write_of_not_mem (m : AMem c) (a : BitVec 64) (n : Nat) (v : BitVec (c * n))
    (y : BitVec 64) (h : n ≤ (y - a).toNat) : (m.write a n v).cell y = m.cell y := by
  simp only [write, inCells, show ¬ (y - a).toNat < n by omega, decide_false,
    Bool.false_eq_true, ↓reduceIte]

end AMem

/-! ## Memories whose cells can be set freely -/

namespace LoopWrite

/-- **The cells of an address memory can be set freely**, at any cell
width: the `hfree` of `allCells_complete` for the view `AMem.cell`, the
view of a keyed load (`AMem.run'_akload`) and of a one-byte load
(`AMem.run'_aload_one`). -/
theorem amem_cell_free {c : Nat} (g : BitVec 64 → BitVec c) :
    ∃ m' : AMem c, ∀ a, m'.cell a = g a :=
  ⟨⟨g⟩, fun _ => rfl⟩

/-- The address of entry `i` of `w` cells from `p`, wrapping. -/
def entryAddr (p : BitVec 64) (w i : Nat) : BitVec 64 := p + BitVec.ofNat 64 (w * i)

private theorem entry_div (w i r : Nat) (hr : r < w) : (w * i + r) / w = i := by
  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr]
  omega

private theorem entry_mod (w i r : Nat) (hr : r < w) : (w * i + r) % w = r := by
  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private theorem entry_lt (w N i r : Nat) (hi : i < N) (hr : r < w) : w * i + r < w * N := by
  have : w * (i + 1) ≤ w * N := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at this
  omega

/-- **Entries of an address memory can be set freely.** For `w N ≤
2^64` (the `N` entries of `w` cells from `p` do not overlap, wrapping
or not), any values `g` of the `w`-cell reads of the entries are taken
by a memory that keeps every cell outside the entries. The `hfree` of
`allCells_complete` for the view of `w`-byte loads (`AMem.run'_aload`)
at `c = 8`. -/
theorem amem_entry_free {c : Nat} (p : BitVec 64) (w N : Nat) (hN : w * N ≤ 2 ^ 64)
    (m : AMem c) (g : Fin N → BitVec (c * w)) :
    ∃ m' : AMem c, (∀ i : Fin N, m'.read (entryAddr p w i) w = g i) ∧
      ∀ y, w * N ≤ (y - p).toNat → m'.cell y = m.cell y := by
  refine ⟨⟨fun y => if h : (y - p).toNat < w * N then
      (g ⟨(y - p).toNat / w, Nat.div_lt_of_lt_mul h⟩).extractLsb' (c * ((y - p).toNat % w)) c
      else m.cell y⟩, fun i => ?_, fun y hy => ?_⟩
  · rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp at hj
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [AMem.getLsbD_read _ _ _ _ hc hj]
    have hjc : j / c < w := by
      rw [Nat.div_lt_iff_lt_mul hc]; rwa [Nat.mul_comm] at hj
    have hlt := entry_lt w N i (j / c) i.2 hjc
    have hk : (entryAddr p w i + BitVec.ofNat 64 (j / c) - p).toNat = w * i + j / c := by
      have : entryAddr p w i + BitVec.ofNat 64 (j / c) =
          p + BitVec.ofNat 64 (w * i + j / c) := by
        rw [entryAddr, BitVec.ofNat_add, BitVec.add_assoc]
      rw [this, AMem.toNat_add_ofNat_sub _ _ (by omega)]
    have hi : (⟨(w * i + j / c) / w, by rw [entry_div w i _ hjc]; exact i.2⟩ : Fin N) = i :=
      Fin.ext (entry_div w i _ hjc)
    simp only [hk, hlt, dite_true, entry_mod w i _ hjc, BitVec.getLsbD_extractLsb',
      Nat.mod_lt _ hc, decide_true, Bool.true_and]
    rw [hi]
    congr 1
    have := Nat.div_add_mod j c
    rw [Nat.mul_comm] at this ⊢
    omega
  · simp only [show ¬ (y - p).toNat < w * N by omega, dite_false]

end LoopWrite

end SeaBed
