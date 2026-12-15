-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.LoopWrite
import SeaBed.Shallow.LoopWriteMask

/-!
# Loops that write memory

Checks of `SeaBed.Shallow.LoopWrite`: a store loop and its
`sea.box.set` write the same cells on a run; a copy loop meets
`Footprint`, `Pair` and `KeepsTable` but reads a cell an earlier
iteration wrote, and its result is not the `Summary` of its iterations
on the initial memory (`copy_not_summary`), so `NoReadEarlier` cannot be
dropped; the premises of `tile_effect` are met by the store loop
(`storeLoop_tile_effect`) and those of `allCells_complete` by a small
byte memory; the main theorems use only the standard axioms.
-/

namespace SeaBed.Tests.LoopWrite

open SeaBed SeaBed.Sea SeaBed.LoopWrite

/-- A heap object of 16 bytes, and a pointer to its start. -/
def obj : ObjId := .mk .heap 1 1
def tbl : ObjTable := ObjTable.empty.push ⟨obj, 16⟩
def p0 : Ptr := ⟨obj, 0⟩

/-- The initial memory: the byte at offset `x` is `x`. -/
def m0 : Mem := { byte := fun _ x => x.setWidth 8 }

/-- The bytes at offsets `0 .. k-1` of the memory a run ends with. -/
def bytesOf (k : Nat) : Except Outcome (Mem × ObjTable) → Option (List Nat)
  | .ok (m, _) => some ((List.range k).map fun i => (m.byte obj (BitVec.ofNat 64 i)).toNat)
  | .error _ => none

/-- `p[i] := 10 + i` for `i < 4`. -/
def g (i : BitVec 64) : BitVec 8 := (i + 10).setWidth 8

-- The loop and the `sea.box.set` write the same cells.
#guard bytesOf 6 ((loop 10 (storeBody p0 4 g) () (0, m0)).run' Oracle.zero tbl) =
  some [10, 11, 12, 13, 4, 5]
#guard bytesOf 6 ((Sea.boxSet m0 p0 4 false g).run' Oracle.zero tbl) = some [10, 11, 12, 13, 4, 5]

/-- The same, from the theorem. -/
example : (loop 10 (storeBody p0 4 g) () (0, m0)).run' Oracle.zero tbl =
    (Sea.boxSet m0 p0 4 false g).run' Oracle.zero tbl :=
  storeLoop_eq_boxSet p0 g 4 m0 Oracle.zero tbl 10 (by decide) (by decide) (by decide)
    ⟨obj, 16⟩ rfl (by decide)

/-- Iteration `i` copies byte `i` to byte `i + 1`: its footprint is the
cell `p + i + 1`, footprints are pairwise disjoint, but it reads the
cell iteration `i - 1` wrote. -/
def copyStep (i : Nat) (m : Mem) : Sea Mem := do
  let v ← Sea.load 1 m (p0.add (BitVec.ofNat 64 i))
  Sea.store 1 m (p0.add (BitVec.ofNat 64 (i + 1))) v

-- The loop propagates byte 0 to the right.
#guard bytesOf 5 ((loop 10 (counted 4 copyStep) () (0, m0)).run' Oracle.zero tbl) =
  some [0, 0, 0, 0, 0]

-- Its effect from the initial memory would shift instead: iteration 1
-- run on `m0` writes 1 at offset 2, where the loop has 0.
#guard bytesOf 3 ((copyStep 1 m0).run' Oracle.zero tbl) = some [0, 1, 1]

/-! ## The copy loop meets every premise of `loop_effect` but one -/

/-- The footprint of copy iteration `i`: the byte cell `p0 + i + 1`. -/
def copyW (i : Nat) (c : MemCell) : Prop := c = .byte obj (BitVec.ofNat 64 (i + 1))

theorem run'_copyStep (i : Nat) (m : Mem) (v : Oracle) (t : ObjTable) :
    (copyStep i m).run' v t =
      match checkCells t (p0.add (BitVec.ofNat 64 i)) 1 with
      | .ok () =>
        if m.bitsOnly (p0.add (BitVec.ofNat 64 i)) 1 then
          match checkCells t (p0.add (BitVec.ofNat 64 (i + 1))) 1 with
          | .ok () => .ok (m.writeByte (p0.add (BitVec.ofNat 64 (i + 1)))
              ((m.readBytes (p0.add (BitVec.ofNat 64 i)) 1).extractLsb' 0 8), t)
          | .error e => .error e
        else .error .limit
      | .error e => .error e := by
  have hl : (Sea.load 1 m (p0.add (BitVec.ofNat 64 i))).run' v t =
      (match checkCells t (p0.add (BitVec.ofNat 64 i)) 1 with
      | .ok () => if m.bitsOnly (p0.add (BitVec.ofNat 64 i)) 1 then
          Except.ok (m.readBytes (p0.add (BitVec.ofNat 64 i)) 1, t) else .error Outcome.limit
      | .error e => .error e) := rfl
  have hs : ∀ (a : BitVec (8 * 1)) t',
      (Sea.store 1 m (p0.add (BitVec.ofNat 64 (i + 1))) a).run' v t' =
      (match checkCells t' (p0.add (BitVec.ofNat 64 (i + 1))) 1 with
      | .ok () => Except.ok (m.writeByte (p0.add (BitVec.ofNat 64 (i + 1))) (a.extractLsb' 0 8), t')
      | .error e => .error e) := fun _ _ => rfl
  unfold copyStep
  rw [run'_bind, hl]
  rcases checkCells t (p0.add (BitVec.ofNat 64 i)) 1 with e | ⟨⟩
  · rfl
  · by_cases hb : m.bitsOnly (p0.add (BitVec.ofNat 64 i)) 1 = true
    · simp only [hb, ↓reduceIte]
      exact hs _ _
    · simp only [hb]; rfl

theorem copy_footprint (N : Nat) (m00 : Mem) : Footprint memView copyW copyStep N m00 := by
  intro i _ v t m m' t' _ h c hc
  rw [run'_copyStep] at h
  split at h
  · split at h
    · split at h
      · cases h
        exact memView_writeByte_of_ne _ _ _ _ (by simpa [copyW, p0, Ptr.add] using hc)
      · cases h
    · cases h
  · cases h

theorem copy_pair : Pair copyW 4 := by
  intro i hi j hj hij c hci hcj
  rw [copyW] at hci hcj
  rw [hci] at hcj
  simp only [MemCell.byte.injEq, true_and] at hcj
  have := congrArg BitVec.toNat hcj
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem copy_keepsTable (i : Nat) (m : Mem) : KeepsTable (copyStep i m) := by
  intro v t m' t' h
  rw [run'_copyStep] at h
  split at h
  · split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  · cases h

theorem copy_loop_bytes :
    bytesOf 5 ((loop 10 (counted 4 copyStep) () (0, m0)).run' Oracle.zero tbl) =
      some [0, 0, 0, 0, 0] := by decide

theorem copy_iter1_bytes :
    bytesOf 3 ((copyStep 1 m0).run' (Oracle.zero.shift [.iter 1]) tbl) = some [0, 1, 1] := by
  decide

/-- **The read premise cannot be dropped.** The copy loop has footprints
(`copy_footprint`), they are pairwise disjoint (`copy_pair`), and it
creates no object (`copy_keepsTable`), but its result is not the
`Summary` of its iterations run on the initial memory: it reads the
cell the iteration before wrote, so `NoReadEarlier` fails. -/
theorem copy_not_summary :
    ¬ ∃ mN, (loop 10 (counted 4 copyStep) () (0, m0)).run' Oracle.zero tbl = .ok (mN, tbl) ∧
      Summary memView copyW copyStep 4 m0 Oracle.zero tbl mN := by
  rintro ⟨mN, hrun, hsum⟩
  have h1 := congrArg (fun r => (r.getD []).getD 2 0) copy_loop_bytes
  rw [hrun] at h1
  cases hr : (copyStep 1 m0).run' (Oracle.zero.shift [.iter 1]) tbl with
  | error e => have h2 := copy_iter1_bytes; rw [hr] at h2; cases h2
  | ok q =>
    obtain ⟨r, t'⟩ := q
    have h2 := congrArg (fun r => (r.getD []).getD 2 0) copy_iter1_bytes
    rw [hr] at h2
    have hc := hsum.1 1 (by decide) r t' hr (.byte obj (BitVec.ofNat 64 2)) rfl
    simp only [memView, Sum.inl.injEq, Prod.mk.injEq] at hc
    simp [bytesOf] at h1 h2
    rw [hc.1] at h1
    omega

/-! ## The premises of `tile_effect` can be met: the store loop -/

theorem run'_storeAt (p : Ptr) (g : BitVec 64 → BitVec 8) (i : BitVec 64) (m : Mem) (v : Oracle)
    (t : ObjTable) :
    (storeAt p g i m).run' v t =
      match checkCells t (p.add i) 1 with
      | .ok () => .ok (m.writeByte (p.add i) (g i), t)
      | .error e => .error e := by
  have hx : (g i : BitVec (8 * 1)).extractLsb' 0 8 = g i := BitVec.extractLsb'_eq_self
  have hw : ∀ (q : Ptr) (b : BitVec (8 * 1)),
      m.writeBytes q 1 b = m.writeByte q (b.extractLsb' 0 8) := fun _ _ => rfl
  show (match checkCells t (p.add i) 1 with
    | .ok () => (Except.ok (m.writeBytes (p.add i) 1 (g i), t) : Except Outcome (Mem × ObjTable))
    | .error e => Except.error e) = _
  rw [hw, hx]

theorem run'_storeBody (p : Ptr) (n : BitVec 64) (g : BitVec 64 → BitVec 8) (i : BitVec 64)
    (m : Mem) (v : Oracle) (t : ObjTable) :
    (storeBody p n g () (i, m)).run' v t =
      if i < n then
        match checkCells t (p.add i) 1 with
        | .ok () => .ok (LoopStep.next (i + 1, m.writeByte (p.add i) (g i)), t)
        | .error e => .error e
      else .ok (.exit m, t) := by
  unfold storeBody
  split
  · rw [run'_bind, run'_storeAt]
    rcases checkCells t (p.add i) 1 with e | ⟨⟩ <;> rfl
  · rfl

/-- `tile_effect` applied to the store loop: tile `[i, i + 1)` at state
`(i, m)`, value `g`, exit count `n`, invariant `i ≤ n`. Every premise is
discharged. -/
theorem storeLoop_tile_effect (p : Ptr) (n : BitVec 64) (g : BitVec 64 → BitVec 8) (m0 : Mem)
    (fuel : Nat) (o : Oracle) (t : ObjTable) (e : Mem) (t' : ObjTable)
    (h : (loop fuel (storeBody p n g) () (0, m0)).run' o t = .ok (e, t')) :
    e = Total.boxSet m0 (p.add 0) (n - 0) false (fun k => g (0 + k)) := by
  have hstep : ∀ v t (s : BitVec 64 × Mem) s' t', s.1 ≤ n →
      (storeBody p n g () s).run' v t = .ok (.next s', t') →
      s.1 < n ∧ s' = (s.1 + 1, s.2.writeByte (p.add s.1) (g s.1)) := by
    rintro v t ⟨i, m⟩ s' t' _ hb
    rw [run'_storeBody] at hb
    split at hb
    · split at hb
      · cases hb; exact ⟨by assumption, rfl⟩
      · cases hb
    · cases hb
  refine tile_effect (storeBody p n g) () (fun s => s.1 ≤ n) (fun s => s.2) id p
    (fun s => s.1) (fun _ => 1) (fun _ => n) g (0, m0) (BitVec.le_def.mpr (Nat.zero_le _))
    ?_ ?_ ?_ ?_ ?_ ?_ fuel o t e t' h
  · intro v t s s' t' hs hb
    obtain ⟨hlt, rfl⟩ := hstep v t s s' t' hs hb
    show s.1 + 1 ≤ n
    bv_omega
  · intro v t s s' t' hs hb o' k hk
    obtain ⟨_, rfl⟩ := hstep v t s s' t' hs hb
    obtain ⟨ho, hk⟩ := hk
    have : k = p.off + s.1 := by
      have : (k - (p.off + s.1)).toNat = 0 := by simpa using hk
      bv_omega
    subst ho; subst this
    simp [Mem.writeByte, Ptr.add]
  · intro v t s s' t' hs hb
    obtain ⟨_, rfl⟩ := hstep v t s s' t' hs hb
    refine ⟨rfl, fun o' k hk => ?_⟩
    have hne : ¬ (o' = (p.add s.1).obj ∧ k = (p.add s.1).off) := by
      rintro ⟨rfl, rfl⟩
      exact hk ⟨rfl, by simp⟩
    simp only [Mem.writeByte, hne, ↓reduceIte, and_self]
  · intro v t s s' t' hs hb k hk
    obtain ⟨_, rfl⟩ := hstep v t s s' t' hs hb
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [Mem.writeByte, Ptr.add]
  · intro v t s s' t' hs hb
    obtain ⟨hlt, rfl⟩ := hstep v t s s' t' hs hb
    refine ⟨rfl, ?_⟩
    have := (BitVec.lt_def.mp hlt)
    have := n.isLt
    simp
    omega
  · rintro v t ⟨i, m⟩ e' t' hs hb
    rw [run'_storeBody] at hb
    split at hb
    · split at hb <;> cases hb
    · cases hb
      refine ⟨rfl, ?_⟩
      show n = i
      simp only at hs
      bv_omega

/-! ## The premises of `allCells_complete` can be met -/

/-- A countermodel under the one instance at cell `(obj, 0)` of the
assumption "every byte of `obj` is nonzero", for the obligation "byte 0
is not 1", is a real one: the obligation reads only the instance's cell,
and every other cell can take a nonzero byte. -/
example : ∃ m' : Mem,
    AllCells (fun (m : Mem) (c : ObjId × BitVec 64) => m.byte c.1 c.2) (fun c => c.1 = obj)
      (fun _ v => v ≠ 0) m' ∧ ¬ m'.byte obj 0 ≠ 1 := by
  refine allCells_complete (fun (m : Mem) (c : ObjId × BitVec 64) => m.byte c.1 c.2)
    (Region := fun c => c.1 = obj) (I := fun c => c = (obj, 0)) (Rd := fun c => c = (obj, 0))
    (P := fun _ v => v ≠ 0) (φ := fun m => m.byte obj 0 ≠ 1)
    (fun m m' => m'.piece = m.piece ∧ m'.modified = m.modified)
    (fun m g => mem_byte_free m g) ?_ (fun c hc _ => hc) (fun _ _ _ => ⟨1, by decide⟩)
    { byte := fun _ _ => 1 } (fun c hc _ => by subst hc; decide) (by simp)
  intro m m' _ hrd h
  rw [hrd (obj, 0) rfl]
  exact h

/-! ## Axioms -/

/-- info: 'SeaBed.Tests.LoopWrite.copy_not_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms copy_not_summary
/--
info: 'SeaBed.Tests.LoopWrite.storeLoop_tile_effect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms storeLoop_tile_effect

/-- info: 'SeaBed.LoopWrite.loop_effect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms loop_effect
/-- info: 'SeaBed.LoopWrite.loopFrom_sim' does not depend on any axioms -/
#guard_msgs in #print axioms loopFrom_sim
/-- info: 'SeaBed.LoopWrite.storeLoop_eq_boxSet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms storeLoop_eq_boxSet
/--
info: 'SeaBed.LoopWrite.tile_effect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tile_effect
/--
info: 'SeaBed.LoopWrite.tile_effect_noPtr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tile_effect_noPtr
/-- info: 'SeaBed.LoopWrite.noPtr_run'_store' depends on axioms: [propext] -/
#guard_msgs in #print axioms noPtr_run'_store
/-- info: 'SeaBed.LoopWrite.noPtr_run'_memset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms noPtr_run'_memset
/-- info: 'SeaBed.LoopWrite.noPtr_memset' depends on axioms: [propext] -/
#guard_msgs in #print axioms noPtr_memset
/-- info: 'SeaBed.LoopWrite.allCells_sound' does not depend on any axioms -/
#guard_msgs in #print axioms allCells_sound
/--
info: 'SeaBed.LoopWrite.allCells_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms allCells_complete
/-- info: 'SeaBed.LoopWrite.boxAll1_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms boxAll1_pure

end SeaBed.Tests.LoopWrite
