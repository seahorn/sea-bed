-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.AMem

/-!
# Address-indexed memories

Checks of `SeaBed.Shallow.AMem`: runs of the loads and stores of a keyed
and of an exact byte address memory, among them a store that wraps past
address 2^64 - 1, and the free lemmas as the `hfree` of
`allCells_complete` on small regions: the cells of a keyed memory, the
bytes of a byte memory, and three 4-byte entries that wrap past
2^64 - 1.
-/

namespace SeaBed.Tests.AMem

open SeaBed SeaBed.LoopWrite

/-- The value of a run, if it halts. -/
def val : Except Outcome (α × ObjTable) → Option α
  | .ok (v, _) => some v
  | .error _ => none

/-- The last address, 2^64 - 1. -/
def top : BitVec 64 := BitVec.allOnes 64

/-! ## Runs -/

/-- A keyed `i16` memory of zeros, `0x1234` stored at 5, then `0xabcd` at 6. -/
def keyed : Sea (AMem 16) := do
  let m ← Sea.akstore (AMem.const 0) 5 0x1234
  Sea.akstore m 6 0xabcd

-- Cells are independent: the store at 6 leaves the whole cell at 5.
#guard (val ((do let m ← keyed; Sea.akload m 5).run' Oracle.zero)) == some 0x1234
#guard (val ((do let m ← keyed; Sea.akload m 6).run' Oracle.zero)) == some 0xabcd
#guard (val ((do let m ← keyed; Sea.akload m 7).run' Oracle.zero)) == some 0
-- No check: address 0 is a cell like any other.
#guard (val ((do let m ← Sea.akstore (AMem.const 7) 0 1; Sea.akload m 0).run' Oracle.zero)) ==
  some (1 : BitVec 16)

/-- A byte memory of zeros, `0x44332211` stored at 2^64 - 2: its bytes
wrap to addresses 0 and 1. -/
def wrapped : Sea (AMem 8) := Sea.astore 4 (AMem.const 0) (top - 1) 0x44332211

#guard (val ((do let m ← wrapped; Sea.aload 4 m (top - 1)).run' Oracle.zero)) ==
  some 0x44332211
#guard (val ((do let m ← wrapped; Sea.aload 1 m (top - 1)).run' Oracle.zero)) == some 0x11
#guard (val ((do let m ← wrapped; Sea.aload 1 m top).run' Oracle.zero)) == some 0x22
#guard (val ((do let m ← wrapped; Sea.aload 1 m 0).run' Oracle.zero)) == some 0x33
#guard (val ((do let m ← wrapped; Sea.aload 2 m 0).run' Oracle.zero)) == some 0x4433
#guard (val ((do let m ← wrapped; Sea.aload 1 m 2).run' Oracle.zero)) == some 0
-- A load across the wrapped bytes and an untouched one.
#guard (val ((do let m ← wrapped; Sea.aload 4 m top).run' Oracle.zero)) == some 0x00443322

/-! ## Free views

Each `allCells_complete` below: a region of cells or entries, one
instance, a per-cell predicate `P` that is satisfiable, and an obligation
`φ` that reads only the instance. Then a countermodel under the instance
is a real one. -/

/-- The view of a keyed `i16` memory, what `Sea.akload` reads. -/
def kview (m : AMem 16) (a : BitVec 64) : BitVec 16 := m.cell a

/-- Keyed cells: the region `a < 10`, the instance at 3, `P` "the cell is
below 100". -/
theorem keyed_complete (φ : AMem 16 → Prop)
    (hrd : ∀ m m' : AMem 16, (∀ a, a = 3 → m.cell a = m'.cell a) → φ m' → φ m)
    (m : AMem 16) (hinst : Instances kview (fun a => a < 10) (fun a => a = 3)
      (fun _ v => v < 100) m) (hφ : ¬ φ m) :
    ∃ m', AllCells kview (fun a => a < 10) (fun _ v => v < 100) m' ∧ ¬ φ m' :=
  allCells_complete kview (Rd := fun a => a = 3) (fun _ _ => True)
    (fun _ g => (amem_cell_free g).imp fun _ h => ⟨h, trivial⟩)
    (fun m m' _ h => hrd m m' h) (fun _ hc _ => hc) (fun _ _ _ => ⟨0, by decide⟩) m hinst hφ

/-- The view is the keyed load's value. -/
example (m : AMem 16) (a : BitVec 64) (o : Oracle) (t : ObjTable) :
    (Sea.akload m a).run' o t = .ok (kview m a, t) := AMem.run'_akload m a o t

/-- The byte view of an exact byte memory, what a one-byte `Sea.aload` reads. -/
def bview (m : AMem 8) (a : BitVec 64) : BitVec 8 := m.cell a

/-- Bytes: the region `a < 16`, the instance at 0, `P` "the byte is odd". -/
theorem bytes_complete (φ : AMem 8 → Prop)
    (hrd : ∀ m m' : AMem 8, (∀ a, a = 0 → m.cell a = m'.cell a) → φ m' → φ m)
    (m : AMem 8) (hinst : Instances bview (fun a => a < 16) (fun a => a = 0)
      (fun _ v => v &&& 1 = 1) m) (hφ : ¬ φ m) :
    ∃ m', AllCells bview (fun a => a < 16) (fun _ v => v &&& 1 = 1) m' ∧ ¬ φ m' :=
  allCells_complete bview (Rd := fun a => a = 0) (fun _ _ => True)
    (fun _ g => (amem_cell_free g).imp fun _ h => ⟨h, trivial⟩)
    (fun m m' _ h => hrd m m' h) (fun _ hc _ => hc) (fun _ _ _ => ⟨1, by decide⟩) m hinst hφ

example (m : AMem 8) (a : BitVec 64) (o : Oracle) (t : ObjTable) :
    (Sea.aload 1 m a).run' o t = .ok (bview m a, t) := AMem.run'_aload_one m a o t

/-- The base of three 4-byte entries at 2^64 - 4, 0 and 4: the first
ends at the last address, so the second starts at 0. -/
def base : BitVec 64 := top - 3

#guard entryAddr base 4 1 == 0
#guard entryAddr base 4 2 == 4

/-- The view of the three entries, what a 4-byte `Sea.aload` reads. -/
def eview (m : AMem 8) (i : Fin 3) : BitVec 32 := m.read (entryAddr base 4 i) 4

/-- The cells outside the entries are kept. -/
def Outside (m m' : AMem 8) : Prop := ∀ y, 4 * 3 ≤ (y - base).toNat → m'.cell y = m.cell y

/-- Entries: the region is entries 0 and 1, the instance entry 0, `P` "the
entry is not 0"; `φ` may also read cells outside the entries. -/
theorem entries_complete (φ : AMem 8 → Prop)
    (hrd : ∀ m m' : AMem 8, Outside m m' → (∀ i : Fin 3, i = 0 → eview m i = eview m' i) →
      φ m' → φ m)
    (m : AMem 8) (hinst : Instances eview (fun i => i.val < 2) (fun i => i = 0)
      (fun _ v => v ≠ 0) m) (hφ : ¬ φ m) :
    ∃ m', AllCells eview (fun i => i.val < 2) (fun _ v => v ≠ 0) m' ∧ ¬ φ m' :=
  allCells_complete eview (Rd := fun i => i = 0) Outside
    (fun m g => amem_entry_free base 4 3 (by decide) m g)
    hrd (fun _ hc _ => hc) (fun _ _ _ => ⟨1, by decide⟩) m hinst hφ

example (m : AMem 8) (i : Fin 3) (o : Oracle) (t : ObjTable) :
    (Sea.aload 4 m (entryAddr base 4 i)).run' o t = .ok (eview m i, t) := AMem.run'_aload 4 m _ o t

-- A guard `N ≤ (2^64 - 1) / w` on 64-bit values gives the premise.
example (N w : BitVec 64) (h : N ≤ BitVec.allOnes 64 / w) : w.toNat * N.toNat ≤ 2 ^ 64 :=
  entries_of_guard N w h

/-! ## Axioms -/

/--
info: 'SeaBed.LoopWrite.amem_cell_free' does not depend on any axioms
-/
#guard_msgs in #print axioms amem_cell_free
/--
info: 'SeaBed.LoopWrite.amem_entry_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms amem_entry_free
/--
info: 'SeaBed.AMem.read_write_self' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms AMem.read_write_self
/--
info: 'SeaBed.AMem.run'_aload_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms AMem.run'_aload_one
/--
info: 'SeaBed.Tests.AMem.entries_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms entries_complete

end SeaBed.Tests.AMem
