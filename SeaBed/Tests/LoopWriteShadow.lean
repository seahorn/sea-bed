-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.LoopWriteShadow
import SeaBed.Shallow.LoopWriteMask

/-!
# Loops that write a shadow memory

Checks of `SeaBed.Shallow.LoopWriteShadow` and of
`distinct_of_ghost_shadow`, on a byte shadow memory (`KMem 8` accessed
through `.shadow` addresses, as the deep embedding reads
`!sea.mem<!sea.ptr<64>, i8>` with a shadow root). A loop of shadow
stores is the shadow `sea.box.set` of its values (`sstoreLoop_effect`,
every premise of `tile_effect_shadow` discharged). Two loops of shadow
memsets that write the halves of tiles of 4 cells are one set when
their exit counters agree (`twoLoopsC_effect`, every premise of
`two_loop_effect_count_shadow` discharged). Runs show that the shadow
cells do not wrap where a pointer offset does, so tiles that pass
offset 2^64 are not one run, and that the ghost check proves updates
that pass offset 2^64 disjoint as shadow updates, though not as data
updates.
-/

namespace SeaBed.Tests.LoopWriteShadow

open SeaBed SeaBed.Sea SeaBed.LoopWrite

def obj : ObjId := .mk .heap 1 1
def tbl : ObjTable := ObjTable.empty.push ⟨obj, 16⟩
def p0 : Ptr := ⟨obj, 0⟩

/-- A shadow memory of zeros. -/
def z : KMem 8 := KMem.const 0

/-- The cells at offsets `x .. x+k-1` of `obj` of the memory a run ends with. -/
def cellsOf (x k : Nat) : Except Outcome (KMem 8 × ObjTable) → Option (List Nat)
  | .ok (m, _) => some ((List.range k).map fun i => (m.cell obj (x + i)).toNat)
  | .error _ => none

/-! ## A loop of shadow stores -/

/-- `p[i] := g(i)` on a shadow memory, for `i <u n`. -/
def sstoreBody (p : Ptr) (n : BitVec 64) (g : BitVec 64 → BitVec 8) (_ : Unit)
    (s : BitVec 64 × KMem 8) : Sea (LoopStep (BitVec 64 × KMem 8) (KMem 8)) :=
  if s.1 < n then do
    let m' ← Sea.kstore 1 s.2 (.shadow (p.add s.1)) (g s.1)
    pure (.next (s.1 + 1, m'))
  else pure (.exit s.2)

theorem run'_sstoreBody (p : Ptr) (n : BitVec 64) (g : BitVec 64 → BitVec 8) (i : BitVec 64)
    (m : KMem 8) (v : Oracle) (t : ObjTable) :
    (sstoreBody p n g () (i, m)).run' v t =
      if i < n then .ok (LoopStep.next (i + 1, m.write p.obj (p.off + i).toNat 1 (g i)), t)
      else .ok (.exit m, t) := by
  unfold sstoreBody
  split
  · rw [run'_bind]; rfl
  · rfl

/-- `p[i] := 10 + i`. -/
def g (i : BitVec 64) : BitVec 8 := (i + 10).setWidth 8

-- The loop and the shadow `sea.box.set` write the same cells. No check:
-- the object has 16 bytes, the cells past it are written all the same.
#guard cellsOf 14 6 ((loop 30 (sstoreBody (p0.add 14) 4 g) () (0, z)).run' Oracle.zero tbl) =
  some [10, 11, 12, 13, 0, 0]
#guard cellsOf 14 6 ((Sea.kboxSet z (.shadow (p0.add 14)) 4 0 g).run' Oracle.zero tbl) =
  some [10, 11, 12, 13, 0, 0]

/-- `tile_effect_shadow` applied to the shadow store loop: tile
`[i, i + 1)` at state `(i, m)`, value `g`, exit count `n`, invariant
`i ≤ n`, and the cells below offset 2^64. Every premise is discharged. -/
theorem sstoreLoop_effect (p : Ptr) (n : BitVec 64) (g : BitVec 64 → BitVec 8) (m0 : KMem 8)
    (hn : p.off.toNat + n.toNat < 2 ^ 64)
    (fuel : Nat) (o : Oracle) (t : ObjTable) (e : KMem 8) (t' : ObjTable)
    (h : (loop fuel (sstoreBody p n g) () (0, m0)).run' o t = .ok (e, t')) :
    e = KTotal.boxSet m0 (.shadow p) n 0 g := by
  have hstep : ∀ v t (s : BitVec 64 × KMem 8) s' t',
      (sstoreBody p n g () s).run' v t = .ok (.next s', t') →
      s.1 < n ∧ s' = (s.1 + 1, s.2.write p.obj (p.off + s.1).toNat 1 (g s.1)) := by
    rintro v t ⟨i, m⟩ s' t' hb
    rw [run'_sstoreBody] at hb
    split at hb
    · cases hb; exact ⟨by assumption, rfl⟩
    · cases hb
  have hoff : ∀ i : BitVec 64, i ≤ n → (p.off + i).toNat = p.off.toNat + i.toNat := by
    intro i hi
    rw [BitVec.le_def] at hi
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have he := tile_effect_shadow (sstoreBody p n g) () (fun s => s.1 ≤ n) (fun s => s.2) id p
    (fun s => s.1) (fun _ => 1) (fun _ => n) g (0, m0) (BitVec.le_def.mpr (Nat.zero_le _))
    ?_ ?_ ?_ ?_ ?_ fuel o t e t' h
  · simpa [Ptr.add] using he
  · intro v t s s' t' hs hb
    obtain ⟨hlt, rfl⟩ := hstep v t s s' t' hb
    show s.1 + 1 ≤ n
    bv_omega
  · intro v t s s' t' hs hb o' y hy
    obtain ⟨_, rfl⟩ := hstep v t s s' t' hb
    apply KMem.cell_write_of_not_mem
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    simp only [ShadowTile, h1] at hy
    by_cases ho : o' = p.obj
    · subst ho
      by_cases hy1 : y < (p.off + s.1).toNat
      · exact .inr (.inl hy1)
      · exact .inr (.inr (Nat.not_lt.mp fun hc => hy ⟨rfl, by omega, hc⟩))
    · exact .inl ho
  · intro v t s s' t' hs hb k hk
    obtain ⟨_, rfl⟩ := hstep v t s s' t' hb
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [KMem.cell_write, KMem.inCells]
  · intro v t s s' t' hs hb
    obtain ⟨hlt, rfl⟩ := hstep v t s s' t' hb
    refine ⟨rfl, ?_⟩
    rw [hoff s.1 hs]
    have := BitVec.lt_def.mp hlt
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    omega
  · rintro v t ⟨i, m⟩ e' t' hs hb
    rw [run'_sstoreBody] at hb
    split at hb
    · cases hb
    · cases hb
      refine ⟨rfl, ?_⟩
      simp only at hs ⊢
      bv_omega

-- A base near the top: from offset 2^64 - 2, the third store goes to
-- offset 0 (`p.add i` wraps), while the set writes cell 2^64 (a shadow
-- set's cells do not wrap). The premise `hn` is needed.
#guard cellsOf (2 ^ 64 - 2) 3
  ((loop 30 (sstoreBody ⟨obj, BitVec.ofNat 64 (2 ^ 64 - 2)⟩ 3 g) () (0, z)).run'
    Oracle.zero tbl) = some [10, 11, 0]
#guard cellsOf (2 ^ 64 - 2) 3
  ((Sea.kboxSet z (.shadow ⟨obj, BitVec.ofNat 64 (2 ^ 64 - 2)⟩) 3 0 g).run'
    Oracle.zero tbl) = some [10, 11, 12]
#guard cellsOf 0 1
  ((loop 30 (sstoreBody ⟨obj, BitVec.ofNat 64 (2 ^ 64 - 2)⟩ 3 g) () (0, z)).run'
    Oracle.zero tbl) = some [12]

/-! ## Two loops with trip counts read at the exits -/

/-- Iteration `i` of a half loop: `memset p[4i + off], 1, 2` on a shadow
memory; the exit returns the counter with the memory. -/
def halfBodyC (p : Ptr) (n off : BitVec 64) (_ : Unit) (s : BitVec 64 × KMem 8) :
    Sea (LoopStep (BitVec 64 × KMem 8) (BitVec 64 × KMem 8)) :=
  if s.1 < n then do
    let m' ← Sea.kmemset s.2 (.shadow (p.add (4 * s.1 + off))) 1 2
    pure (.next (s.1 + 1, m'))
  else pure (.exit s)

/-- Two loops of their own bounds `n₁`, `n₂`; the result is the second
loop's exit, counter and memory. -/
def twoLoopsC (fuel : Nat) (p : Ptr) (n₁ n₂ : BitVec 64) (m0 : KMem 8) :
    Sea (BitVec 64 × KMem 8) := do
  let e₁ ← Sea.loop fuel (halfBodyC p n₁ 0) () (0, m0)
  Sea.loop fuel (halfBodyC p n₂ 2) () (0, e₁.2)

/-- The tile of iteration `r` of the half loop at `off`. -/
def lo (off : BitVec 64) (r : Nat) : BitVec 64 := 4 * BitVec.ofNat 64 r + off

theorem run'_halfBodyC (p : Ptr) (n off i : BitVec 64) (m : KMem 8) (v : Oracle)
    (t : ObjTable) :
    (halfBodyC p n off () (i, m)).run' v t =
      if i < n then
        .ok (LoopStep.next (i + 1, m.fill p.obj (p.off + (4 * i + off)).toNat 2 1), t)
      else .ok (.exit (i, m), t) := by
  unfold halfBodyC
  split
  · rw [run'_bind]; rfl
  · rfl

section Premises

variable (p : Ptr) (n off : BitVec 64)

theorem half_next {v : Oracle} {t : ObjTable} {s s' : BitVec 64 × KMem 8} {t' : ObjTable}
    (h : (halfBodyC p n off () s).run' v t = .ok (.next s', t')) :
    s.1 < n ∧ s' = (s.1 + 1, s.2.fill p.obj (p.off + (4 * s.1 + off)).toNat 2 1) := by
  obtain ⟨i, m⟩ := s
  rw [run'_halfBodyC] at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem half_lo (s : BitVec 64 × KMem 8) : lo off s.1.toNat = 4 * s.1 + off := by
  simp [lo]

theorem half_within (v : Oracle) (t : ObjTable) (s s' : BitVec 64 × KMem 8) (t' : ObjTable)
    (h : (halfBodyC p n off () s).run' v t = .ok (.next s', t')) :
    KFrame (ShadowTile p (lo off s.1.toNat) 2) s.2 s'.2 := by
  obtain ⟨_, rfl⟩ := half_next p n off h
  intro o y hy
  rw [half_lo] at hy
  have : KMem.inCells p.obj (p.off + (4 * s.1 + off)).toNat 2 o y = false := by
    cases hr : KMem.inCells p.obj (p.off + (4 * s.1 + off)).toNat 2 o y
    · rfl
    · simp only [KMem.inCells, Bool.and_eq_true, decide_eq_true_eq] at hr
      exact absurd ⟨hr.1.1, hr.1.2, by simpa using hr.2⟩ hy
  simp only [KMem.fill, this, Bool.false_eq_true, ↓reduceIte]

theorem half_value (v : Oracle) (t : ObjTable) (s s' : BitVec 64 × KMem 8) (t' : ObjTable)
    (h : (halfBodyC p n off () s).run' v t = .ok (.next s', t')) :
    ∀ k < (2 : BitVec 64).toNat, s'.2.cell p.obj ((p.off + lo off s.1.toNat).toNat + k) =
      (fun _ => (1 : BitVec 8)) (lo off s.1.toNat + BitVec.ofNat 64 k) := by
  intro k hk
  obtain ⟨_, rfl⟩ := half_next p n off h
  rw [half_lo]
  have hk2 : k < 2 := by simpa using hk
  simp [KMem.fill, KMem.inCells, hk2]

theorem half_exit (v : Oracle) (t : ObjTable) (s e : BitVec 64 × KMem 8) (t' : ObjTable)
    (hs : s.1 ≤ n) (h : (halfBodyC p n off () s).run' v t = .ok (.exit e, t')) :
    e.2 = s.2 ∧ s.1.toNat = e.1.toNat ∧ e.1 = n := by
  obtain ⟨i, m⟩ := s
  rw [run'_halfBodyC] at h
  split at h
  · cases h
  · cases h
    refine ⟨rfl, rfl, ?_⟩
    simp only at hs
    bv_omega

end Premises

/-- **Trip counts read at the exits, on a shadow memory.** Each loop's
count is its exit counter. If the second loop's exit counter equals the
first one's, both loops are the shadow `sea.box.set` of the `4 e₁.1`
cells from `p` to 1, when `p.off + 4 n₁` stays below 2^64. The
adjacency is discharged on the first loop's actual exit
(`loop_exit_post`): there `e₁.1 = n₁`. -/
theorem twoLoopsC_effect (fuel : Nat) (p : Ptr) (n₁ n₂ : BitVec 64) (m0 : KMem 8) (o : Oracle)
    (t : ObjTable) (e : BitVec 64 × KMem 8) (t' : ObjTable)
    (h4 : p.off.toNat + 4 * n₁.toNat < 2 ^ 64)
    (h : (twoLoopsC fuel p n₁ n₂ m0).run' o t = .ok (e, t')) :
    ∀ e₁ t₁, (Sea.loop fuel (halfBodyC p n₁ 0) () (0, m0)).run' o t = .ok (e₁, t₁) →
      (e.1 = e₁.1 →
        e.2 = KTotal.boxSet m0 (.shadow (p.add (lo 0 0))) (lo 0 e₁.1.toNat - lo 0 0) 0
          (fun _ => 1)) := by
  intro e₁ t₁ h₁ heq
  have hind : ∀ n off v t (s s' : BitVec 64 × KMem 8) t', s.1 ≤ n →
      (halfBodyC p n off () s).run' v t = .ok (.next s', t') → s'.1 ≤ n := by
    intro n off v t s s' t' _ hb
    obtain ⟨hlt, rfl⟩ := half_next p n off hb
    show s.1 + 1 ≤ n
    bv_omega
  have hrank : ∀ n off v t (s s' : BitVec 64 × KMem 8) t', s.1 ≤ n →
      (halfBodyC p n off () s).run' v t = .ok (.next s', t') →
        s'.1.toNat = s.1.toNat + 1 := by
    intro n off v t s s' t' _ hb
    obtain ⟨hlt, rfl⟩ := half_next p n off hb
    show (s.1 + 1).toNat = s.1.toNat + 1
    bv_omega
  have hexit : ∀ n off v t (s e : BitVec 64 × KMem 8) t', s.1 ≤ n →
      (halfBodyC p n off () s).run' v t = .ok (.exit e, t') →
        Prod.snd e = s.2 ∧ s.1.toNat = e.1.toNat := fun n off v t s e t' hs hb =>
    (half_exit p n off v t s e t' hs hb).imp_right And.left
  have hc := two_loop_effect_count_shadow (halfBodyC p n₁ 0) ()
    (fun s => s.1 ≤ n₁) Prod.snd Prod.snd (fun s => s.1.toNat) (halfBodyC p n₂ 2) ()
    (fun s => s.1 ≤ n₂) Prod.snd Prod.snd (fun s => s.1.toNat) (fun m => (0, m)) p (lo 0)
    (fun _ => 2) (lo 2) (fun _ => 2) (fun _ => 1) (fun e => e.1.toNat) (fun e => e.1.toNat)
    (0, m0) (BitVec.le_def.mpr (Nat.zero_le _)) rfl
    (fun _ => ⟨BitVec.le_def.mpr (Nat.zero_le _), rfl, rfl⟩)
    (hind n₁ 0) (hrank n₁ 0)
    (fun v t s s' t' _ hb => half_within p n₁ 0 v t s s' t' hb)
    (fun v t s s' t' _ hb => half_value p n₁ 0 v t s s' t' hb)
    (hexit n₁ 0)
    (hind n₂ 2) (hrank n₂ 2)
    (fun v t s s' t' _ hb => half_within p n₂ 2 v t s s' t' hb)
    (fun v t s s' t' _ hb => half_value p n₂ 2 v t s s' t' hb)
    (hexit n₂ 2) fuel fuel o t e t' h e₁ t₁ h₁
  have he₁ : e₁.1 = n₁ := loop_exit_post (halfBodyC p n₁ 0) () (fun s => s.1 ≤ n₁)
    (fun e => e.1 = n₁) (hind n₁ 0)
    (fun v t s e t' hs hb => (half_exit p n₁ 0 v t s e t' hs hb).2.2)
    fuel (0, m0) o t e₁ t₁ (BitVec.le_def.mpr (Nat.zero_le _)) h₁
  refine hc ?_ (congrArg BitVec.toNat heq)
  intro r hr
  rw [he₁] at hr
  have h2 : (2 : BitVec 64).toNat = 2 := rfl
  have hl0 : (p.off + lo 0 r).toNat = p.off.toNat + 4 * r := by
    simp only [lo]; bv_omega
  have hl2 : (p.off + lo 2 r).toNat = p.off.toNat + 4 * r + 2 := by
    simp only [lo]; bv_omega
  refine ⟨?_, by rw [hl0, h2]; omega, ?_, by rw [hl2, h2]; omega⟩
  · simp only [lo]; bv_omega
  · simp only [lo, BitVec.ofNat_add]; bv_omega

/-- The cells of the memory of an exit `(counter, memory)`. -/
def cellsOfC (x k : Nat) : Except Outcome ((BitVec 64 × KMem 8) × ObjTable) → Option (List Nat)
  | .ok (e, t) => cellsOf x k (.ok (e.2, t))
  | .error _ => none

-- Equal counts: one range, past the end of the 16-byte object. Counts 5
-- and 4: the second loop stops early, and the last tile is half written.
#guard cellsOfC 0 22 ((twoLoopsC 10 p0 5 5 z).run' Oracle.zero tbl) =
  some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0]
#guard cellsOfC 0 22 ((twoLoopsC 10 p0 5 4 z).run' Oracle.zero tbl) =
  some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0]

-- From offset 2^64 - 4 the first tile pair ends at 2^64 and the next
-- starts at offset 0 (`p.add` wraps): the cells from 2^64 are not
-- written, so the tiles are not one run; `h4` fails.
#guard cellsOfC (2 ^ 64 - 4) 6
  ((twoLoopsC 10 ⟨obj, BitVec.ofNat 64 (2 ^ 64 - 4)⟩ 2 2 z).run' Oracle.zero tbl) =
  some [1, 1, 1, 1, 0, 0]
#guard cellsOfC 0 4
  ((twoLoopsC 10 ⟨obj, BitVec.ofNat 64 (2 ^ 64 - 4)⟩ 2 2 z).run' Oracle.zero tbl) =
  some [1, 1, 1, 1]

/-! ## Distinct shadow updates -/

/-- The pointer at offset 2^64 - 2 of `obj`. -/
def top2 : Ptr := ⟨obj, BitVec.ofNat 64 (2 ^ 64 - 2)⟩

-- Four cells from 2^64 - 2 and two from 0: the ghost check passes. As
-- shadow updates they are disjoint (the first reaches 2^64 + 1, not 0);
-- as data updates (offsets modulo 2^64) they are not, and the no-wrap
-- premise of `distinct_of_ghost` fails.
#guard ((distinctGhost 7 100 (KMem.const 0) [(top2, 4), (p0, 2)]).run' Oracle.zero tbl
  matches .ok _)

example : [(top2, (4 : BitVec 64)), (p0, 2)].Pairwise ShadowDisjointUpd :=
  distinct_of_ghost_shadow 7 100 _ Oracle.zero tbl tbl (by decide) rfl

example : ¬ DisjointUpd (top2, 4) (p0, 2) := by
  rintro (h | h)
  · exact h rfl
  · exact h 2 (by decide) 0 (by decide) (by decide)

-- In the other order the check fails: it reads the first update's cell
-- 0 at `ptr.add(top2, 2)`. The check is sound for shadow updates, not
-- complete for those that pass offset 2^64.
#guard ((distinctGhost 7 100 (KMem.const 0) [(p0, 2), (top2, 4)]).run' Oracle.zero tbl
  matches .error (.failed 7))

-- Overlapping shadow updates fail it.
#guard ((distinctGhost 7 100 (KMem.const 0) [(p0, 4), (p0.add 3, 4)]).run' Oracle.zero tbl
  matches .error (.failed 7))

/-! ## The cell view -/

/-- `kmem_ext` is the `hext` of `summary_unique` for the cell view of a
`KMem`. -/
example : ∀ m m' : KMem 8, (∀ a : ObjId × Nat, m.cell a.1 a.2 = m'.cell a.1 a.2) → m = m' :=
  kmem_ext

/-! ## Axioms -/

/--
info: 'SeaBed.LoopWrite.tile_effect_shadow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms tile_effect_shadow
/--
info: 'SeaBed.LoopWrite.two_loop_effect_count_shadow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms two_loop_effect_count_shadow
/--
info: 'SeaBed.LoopWrite.two_loop_effect_shadow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms two_loop_effect_shadow
/--
info: 'SeaBed.LoopWrite.kpainted_loop_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms kpainted_loop_count
/--
info: 'SeaBed.LoopWrite.distinct_of_ghost_shadow' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms distinct_of_ghost_shadow
/--
info: 'SeaBed.LoopWrite.kmem_ext' depends on axioms: [Quot.sound]
-/
#guard_msgs in #print axioms kmem_ext
/--
info: 'SeaBed.Tests.LoopWriteShadow.sstoreLoop_effect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms sstoreLoop_effect
/--
info: 'SeaBed.Tests.LoopWriteShadow.twoLoopsC_effect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms twoLoopsC_effect

end SeaBed.Tests.LoopWriteShadow
