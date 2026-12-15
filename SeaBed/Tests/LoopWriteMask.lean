-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.LoopWriteMask

/-!
# Loops that write a masked tile per iteration

Checks of `SeaBed.Shallow.LoopWriteMask` on a byte shadow memory. A
pitched loop of shadow stores writes cell `2 i` of each tile `[2 i,
2 i + 2)` and leaves the odd cells alone: it is the shadow `sea.box.set`
of the hull with the stored value on even offsets and the gap value on
odd ones, when the initial memory holds the gap value there
(`pitchedLoop_effect`, every premise of `masked_tile_effect_shadow`
discharged). Runs show that the gap condition is needed: from a memory
whose odd cells do not hold the gap value, the set and the loop differ.
The unmasked theorems are the masked ones with the mask that selects
every offset (`tile_effect_of_masked`).
-/

namespace SeaBed.Tests.LoopWriteMask

open SeaBed SeaBed.Sea SeaBed.LoopWrite

def obj : ObjId := .mk .heap 1 1
def tbl : ObjTable := ObjTable.empty.push ⟨obj, 16⟩
def p0 : Ptr := ⟨obj, 0⟩

/-- A shadow memory of zeros. -/
def z : KMem 8 := KMem.const 0

/-- A shadow memory of 5s. -/
def five : KMem 8 := KMem.const 5

/-- The cells at offsets `x .. x+k-1` of `obj` of the memory a run ends with. -/
def cellsOf (x k : Nat) : Except Outcome (KMem 8 × ObjTable) → Option (List Nat)
  | .ok (m, _) => some ((List.range k).map fun i => (m.cell obj (x + i)).toNat)
  | .error _ => none

/-! ## A pitched loop of shadow stores -/

/-- `p[2 i] := g(2 i)` on a shadow memory, for `i <u n`: rows of width 1
at pitch 2. -/
def pitchedBody (p : Ptr) (n : BitVec 64) (g : BitVec 64 → BitVec 8) (_ : Unit)
    (s : BitVec 64 × KMem 8) : Sea (LoopStep (BitVec 64 × KMem 8) (KMem 8)) :=
  if s.1 < n then do
    let m' ← Sea.kstore 1 s.2 (.shadow (p.add (2 * s.1))) (g (2 * s.1))
    pure (.next (s.1 + 1, m'))
  else pure (.exit s.2)

theorem run'_pitchedBody (p : Ptr) (n : BitVec 64) (g : BitVec 64 → BitVec 8) (i : BitVec 64)
    (m : KMem 8) (v : Oracle) (t : ObjTable) :
    (pitchedBody p n g () (i, m)).run' v t =
      if i < n then
        .ok (LoopStep.next (i + 1, m.write p.obj (p.off + 2 * i).toNat 1 (g (2 * i))), t)
      else .ok (.exit m, t) := by
  unfold pitchedBody
  split
  · rw [run'_bind]; rfl
  · rfl

/-- The even offsets: the rows. -/
def even (e : BitVec 64) : Bool := e % 2 == 0

/-- `p[e] := 10 + e`. -/
def g (e : BitVec 64) : BitVec 8 := (e + 10).setWidth 8

-- From zeros, the loop and the masked set with gap 0 write the same
-- cells: the rows hold `g`, the gaps 0.
#guard cellsOf 4 8 ((loop 30 (pitchedBody (p0.add 4) 3 g) () (0, z)).run' Oracle.zero tbl) =
  some [10, 0, 12, 0, 14, 0, 0, 0]
#guard cellsOf 4 8 ((Sea.kboxSet z (.shadow (p0.add 4)) 6 0
  (maskedValue even g (fun _ => 0))).run' Oracle.zero tbl) =
  some [10, 0, 12, 0, 14, 0, 0, 0]
-- From 5s, the gaps keep 5: the set with gap 0 differs from the loop
-- there; the gap condition (the gaps hold 0 in the initial memory) fails.
#guard cellsOf 4 8 ((loop 30 (pitchedBody (p0.add 4) 3 g) () (0, five)).run' Oracle.zero tbl) =
  some [10, 5, 12, 5, 14, 5, 5, 5]
#guard cellsOf 4 8 ((Sea.kboxSet five (.shadow (p0.add 4)) 6 0
  (maskedValue even g (fun _ => 0))).run' Oracle.zero tbl) =
  some [10, 0, 12, 0, 14, 0, 5, 5]

/-- `masked_tile_effect_shadow` applied to the pitched loop: tile
`[2 i, 2 i + 2)` at state `(i, m)`, mask `even`, value `g`, exit count
`2 n`, invariant `i ≤ n`, and the cells below offset 2^64. Every premise
is discharged; the gap condition is the conclusion's own premise. -/
theorem pitchedLoop_effect (p : Ptr) (n : BitVec 64) (g gap : BitVec 64 → BitVec 8)
    (m0 : KMem 8) (hn : p.off.toNat + 2 * n.toNat < 2 ^ 64)
    (fuel : Nat) (o : Oracle) (t : ObjTable) (e : KMem 8) (t' : ObjTable)
    (h : (loop fuel (pitchedBody p n g) () (0, m0)).run' o t = .ok (e, t'))
    (hgap : ∀ k < (2 * n).toNat, even (BitVec.ofNat 64 k) = false →
      m0.cell p.obj (p.off.toNat + k) = gap (BitVec.ofNat 64 k)) :
    e = KTotal.boxSet m0 (.shadow p) (2 * n) 0 (maskedValue even g gap) := by
  have hstep : ∀ v t (s : BitVec 64 × KMem 8) s' t',
      (pitchedBody p n g () s).run' v t = .ok (.next s', t') →
      s.1 < n ∧ s' = (s.1 + 1, s.2.write p.obj (p.off + 2 * s.1).toNat 1 (g (2 * s.1))) := by
    rintro v t ⟨i, m⟩ s' t' hb
    rw [run'_pitchedBody] at hb
    split at hb
    · cases hb; exact ⟨by assumption, rfl⟩
    · cases hb
  have hoff : ∀ i : BitVec 64, i ≤ n → (p.off + 2 * i).toNat = p.off.toNat + 2 * i.toNat := by
    intro i hi
    rw [BitVec.le_def] at hi
    have h2 : (2 * i).toNat = 2 * i.toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt] <;> simp <;> omega
    rw [BitVec.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]
  have h2n : (2 * n).toNat = 2 * n.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt] <;> simp <;> omega
  have he := masked_tile_effect_shadow (pitchedBody p n g) () (fun s => s.1 ≤ n) (fun s => s.2)
    id p (fun s => 2 * s.1) (fun _ => 2) (fun _ => 2 * n) even g gap (0, m0)
    (BitVec.le_def.mpr (Nat.zero_le _)) ?_ ?_ ?_ ?_ ?_ fuel o t e t' h ?_
  · simpa [Ptr.add] using he
  · intro v t s s' t' hs hb
    obtain ⟨hlt, rfl⟩ := hstep v t s s' t' hb
    show s.1 + 1 ≤ n
    bv_omega
  · -- the store writes cell 2 i, which is in the masked tile
    intro v t s s' t' hs hb o' y hy
    obtain ⟨hlt, rfl⟩ := hstep v t s s' t' hb
    apply KMem.cell_write_of_not_mem
    by_cases ho : o' = p.obj
    · subst ho
      by_cases hy1 : y = (p.off + 2 * s.1).toNat
      · subst hy1
        refine absurd ⟨⟨rfl, ?_, ?_⟩, ?_⟩ hy
        · simp
        · have : (2 : BitVec 64).toNat = 2 := rfl
          rw [this]; omega
        · have hc : p.off + 2 * s.1 - p.off = 2 * s.1 := by bv_omega
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hc]
          simp only [even, beq_iff_eq]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_umod, BitVec.toNat_mul]
      · omega
    · exact .inl ho
  · intro v t s s' t' hs hb k hk hm
    obtain ⟨hlt, rfl⟩ := hstep v t s s' t' hb
    have hk2 : k < 2 := by simpa using hk
    have hk0 : k = 0 := by
      rcases (by omega : k = 0 ∨ k = 1) with h0 | h1
      · exact h0
      · subst h1
        simp only [even, beq_iff_eq] at hm
        have := congrArg BitVec.toNat hm
        simp [BitVec.toNat_umod, BitVec.toNat_mul, BitVec.toNat_add] at this
    subst hk0
    simp [KMem.cell_write, KMem.inCells]
  · intro v t s s' t' hs hb
    obtain ⟨hlt, rfl⟩ := hstep v t s s' t' hb
    refine ⟨by simp only; bv_omega, ?_⟩
    have hle : s.1 ≤ n := hs
    rw [hoff s.1 hle]
    have := BitVec.lt_def.mp hlt
    have h2 : (2 : BitVec 64).toNat = 2 := rfl
    simp only [h2]
    omega
  · rintro v t ⟨i, m⟩ e' t' hs hb
    rw [run'_pitchedBody] at hb
    split at hb
    · cases hb
    · cases hb
      refine ⟨rfl, ?_⟩
      simp only at hs ⊢
      have : i = n := by bv_omega
      rw [this]
  · intro k hk hm
    simpa using hgap k (by simpa using hk) (by simpa using hm)

/-! ## The unmasked form is the masked one with every offset selected -/

/-- `tile_effect` from `masked_tile_effect`: the mask that selects every
offset, any gap (the gap condition holds vacuously). -/
theorem tile_effect_of_masked {X S E : Type} (body : X → S → Sea (LoopStep S E)) (x : X)
    (inv : S → Prop) (mem : S → Mem) (emem : E → Mem) (b : Ptr) (lo len : S → BitVec 64)
    (count : E → BitVec 64) (value : BitVec 64 → BitVec 8) (s0 : S)
    (hinit : inv s0)
    (hind : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') → inv s')
    (hclean : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      ∀ o k, Tile b (lo s) (len s) o k → (mem s').piece o k = none)
    (hwithin : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      Frame (Tile b (lo s) (len s)) (mem s) (mem s'))
    (hvalue : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      ∀ k < (len s).toNat,
        (mem s').byte b.obj (b.off + lo s + BitVec.ofNat 64 k) = value (lo s + BitVec.ofNat 64 k))
    (htile : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      lo s' = lo s + len s ∧ (lo s).toNat + (len s).toNat < 2 ^ 64)
    (hexit : ∀ v t s e t', inv s → (body x s).run' v t = .ok (.exit e, t') →
      emem e = mem s ∧ count e = lo s) :
    ∀ fuel o t e t', (Sea.loop fuel body x s0).run' o t = .ok (e, t') →
      emem e = Total.boxSet (mem s0) (b.add (lo s0)) (count e - lo s0) false
        (fun k => value (lo s0 + k)) := by
  intro fuel o t e t' h
  have := masked_tile_effect body x inv mem emem b lo len count (fun _ => true) value value s0
    hinit hind (fun v t s s' t' hs hb o k hk => hclean v t s s' t' hs hb o k hk.1)
    (fun v t s s' t' hs hb => ⟨(hwithin v t s s' t' hs hb).1, fun o k hk =>
      (hwithin v t s s' t' hs hb).2 o k (fun ht => hk ⟨ht, rfl⟩)⟩)
    (fun v t s s' t' hs hb k hk _ => hvalue v t s s' t' hs hb k hk) htile hexit
    fuel o t e t' h (fun _ _ hf => absurd hf (by simp))
  simpa [maskedValue] using this

/-! ## Axioms -/

/--
info: 'SeaBed.LoopWrite.masked_tile_effect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms masked_tile_effect
/--
info: 'SeaBed.LoopWrite.masked_tile_effect_noPtr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms masked_tile_effect_noPtr
/--
info: 'SeaBed.LoopWrite.masked_tile_effect_shadow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms masked_tile_effect_shadow
/--
info: 'SeaBed.Tests.LoopWriteMask.pitchedLoop_effect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms pitchedLoop_effect
/--
info: 'SeaBed.Tests.LoopWriteMask.tile_effect_of_masked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tile_effect_of_masked

end SeaBed.Tests.LoopWriteMask
