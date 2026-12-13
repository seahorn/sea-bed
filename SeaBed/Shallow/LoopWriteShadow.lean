-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.LoopWriteMulti

/-!
# Loops that write a shadow memory

`SeaBed.Shallow.LoopWrite` and `SeaBed.Shallow.LoopWriteMulti` prove the
effect of loops that write the data byte memory `Mem`. This module gives
the same theorems for a loop whose written memory is a pointer-indexed
**shadow memory** (`SeaBed.Shallow.KMem`): a `KMem c` of `c`-bit cells
keyed by (object, offset), accessed through `KAddr.shadow` addresses.
Both shadow forms are a `KMem c`: byte cells (`!sea.mem<!sea.ptr<64>,
i8>` with a shadow root, `c = 8`) and keyed cells (`c` the cell width).

## What changes from the data memory

A shadow access checks nothing, and cell `j` of an access at `p` is
offset `p.off.toNat + j`, a number that does not wrap. A shadow memory
holds no pointer piece and no modification mark. So:

* the tile of an iteration is `ShadowTile b lo len`, the `len` cells from
  offset `(b.off + lo).toNat` of `b`'s object, as numbers: the cells a
  shadow access of `len` cells at `b.add lo` reaches;
* `KFrame` keeps the cells outside the tile, with no pieces and no marks;
* the value premise reads cell `(b.off + lo).toNat + k`, in the shadow's
  own numbering, and has no companion on pointer pieces (no `hclean`);
* nothing is in bounds of an object, and no premise asks for it.

What does not go away is a no-wrap premise, and it is absolute: the next
tile starts at `b.off + lo + len`, a 64-bit sum that wraps, while the
cells of a shadow access do not. So the tiles are one run of cells only
if `(b.off + lo).toNat + len.toNat < 2^64` at each step; a relative bound
on `lo + len`, as for the data memory, does not suffice, because the
shadow memory has no object bound to keep `b.off + lo` low. Under that
bound a load at `b.add (lo + k)` reads the cell of the value premise
(`shadow_off_add`).

## The theorems

* `tile_effect_shadow`: a loop whose iterations fill adjacent tiles of a
  shadow memory with `value` of the offset from `b` ends with the memory
  a shadow `sea.box.set` of stride 1 writes (`KTotal.boxSet` of
  `.shadow (b.add (lo s0))`, without its guard). The guard of a shadow
  set is only sea-run's limits (`KGuard.boxSet_shadow`).
* `two_loop_effect_count_shadow` and `two_loop_effect_shadow`: two loops
  with interleaved tiles, as `two_loop_effect_count` and
  `two_loop_effect`. The proof tracks the written set (`KPainted`) with
  `kpainted_loop_count`, the shadow form of `painted_loop_count`.
* `distinct_of_ghost_shadow` (in `SeaBed.Shallow.LoopWriteMulti`, beside
  the ghost check it shares with `distinct_of_ghost`).
* `kmem_ext`: two `KMem`s with the same cells are equal, the `hext` of
  `summary_unique` for the cell view of a `KMem`; the premises of
  `loop_effect` (`Footprint`, `Pair`, `NoReadEarlier`) are stated over any
  view and need no shadow form.

Strides other than 1 are not covered: the tiles are runs of consecutive
cells, as the sets of `Sea.boxSet` on the data memory.
-/

namespace SeaBed

namespace LoopWrite

open Sea

variable {c : Nat}

/-! ## Cells of a `KMem` -/

/-- Two `KMem`s with the same cells are equal: the `hext` of
`summary_unique` for the view `fun m a => m.cell a.1 a.2`. -/
theorem kmem_ext (m m' : KMem c) (h : ∀ a : ObjId × Nat, m.cell a.1 a.2 = m'.cell a.1 a.2) :
    m = m' := by
  cases m; cases m'
  congr
  funext o y
  exact h (o, y)

/-- The tile of an iteration on a shadow memory: the `len` cells from
offset `(b.off + lo).toNat` of `b`'s object, as numbers. These are the
cells a shadow access of `len` cells at `b.add lo` reaches. -/
def ShadowTile (b : Ptr) (lo len : BitVec 64) (o : ObjId) (y : Nat) : Prop :=
  o = b.obj ∧ (b.off + lo).toNat ≤ y ∧ y < (b.off + lo).toNat + len.toNat

/-- `m'` differs from `m` only on the cells of `F`. -/
def KFrame (F : ObjId → Nat → Prop) (m m' : KMem c) : Prop :=
  ∀ o y, ¬ F o y → m'.cell o y = m.cell o y

/-- `m` is `m0` with `paint` on the cells of `U`, and unchanged
elsewhere. -/
def KPainted (paint : ObjId → Nat → BitVec c) (m0 : KMem c) (U : ObjId → Nat → Prop)
    (m : KMem c) : Prop :=
  ∀ o y, (U o y → m.cell o y = paint o y) ∧ (¬ U o y → m.cell o y = m0.cell o y)

/-- `value` of the offset from `b`, at cell `y`: the paint of an effect
based at `b`. -/
def shadowPaint (b : Ptr) (value : BitVec 64 → BitVec c) (_ : ObjId) (y : Nat) : BitVec c :=
  value (BitVec.ofNat 64 y - b.off)

/-- Nothing is painted in the start memory. -/
theorem KPainted.empty (paint : ObjId → Nat → BitVec c) (m0 : KMem c) :
    KPainted paint m0 (fun _ _ => False) m0 :=
  fun _ _ => ⟨False.elim, fun _ => rfl⟩

/-- `KPainted` depends on the set `U` only up to equivalence. -/
theorem KPainted.congr {paint : ObjId → Nat → BitVec c} {m0 m : KMem c}
    {U U' : ObjId → Nat → Prop} (h : KPainted paint m0 U m) (hU : ∀ o y, U o y ↔ U' o y) :
    KPainted paint m0 U' m :=
  fun o y => ⟨fun hu => (h o y).1 ((hU o y).mpr hu),
    fun hu => (h o y).2 (fun h' => hu ((hU o y).mp h'))⟩

/-- **One more write.** A memory painted on `U`, changed only on `T`,
with `T` holding `paint`, is painted on `U ∪ T`. No disjointness. -/
theorem KPainted.step {paint : ObjId → Nat → BitVec c} {m0 m m' : KMem c}
    {U T : ObjId → Nat → Prop} (h : KPainted paint m0 U m) (hframe : KFrame T m m')
    (hval : ∀ o y, T o y → m'.cell o y = paint o y) :
    KPainted paint m0 (fun o y => U o y ∨ T o y) m' := by
  classical
  intro o y
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · by_cases ht : T o y
    · exact hval o y ht
    · rw [hframe o y ht]
      exact (h o y).1 (hu.resolve_right ht)
  · rw [hframe o y (fun ht => hu (.inr ht))]
    exact (h o y).2 (fun h' => hu (.inl h'))

/-! ## Offsets -/

/-- **A load at `b.add (lo + k)` reads the tile's cell `k`.** Without
wrap of `b.off + lo + len`, the 64-bit offset of `b.add (lo + k)` is the
shadow cell `(b.off + lo).toNat + k`, for `k < len`. -/
theorem shadow_off_add (b : Ptr) (lo len : BitVec 64) (k : Nat)
    (hnw : (b.off + lo).toNat + len.toNat < 2 ^ 64) (hk : k < len.toNat) :
    (b.add (lo + BitVec.ofNat 64 k)).off.toNat = (b.off + lo).toNat + k := by
  rw [Ptr.add_off, ← BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ofNat_sub_off (b lo : BitVec 64) (t : Nat) :
    BitVec.ofNat 64 ((b + lo).toNat + t) - b = lo + BitVec.ofNat 64 t := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

/-- The value premise of a tile, in the shadow's cells, gives the tile
painted with `value` of the offset from `b`. -/
theorem shadowTile_painted (b : Ptr) (lo len : BitVec 64) (value : BitVec 64 → BitVec c)
    (m : KMem c)
    (hvalue : ∀ k < len.toNat,
      m.cell b.obj ((b.off + lo).toNat + k) = value (lo + BitVec.ofNat 64 k)) :
    ∀ o y, ShadowTile b lo len o y → m.cell o y = shadowPaint b value o y := by
  rintro o y ⟨rfl, h1, h2⟩
  obtain ⟨k, rfl⟩ : ∃ k, y = (b.off + lo).toNat + k := ⟨y - (b.off + lo).toNat, by omega⟩
  rw [hvalue k (by omega), shadowPaint, ofNat_sub_off]

/-- A memory painted with `value` of the offset from `b` on the `n`
cells from offset `(b.off + lo).toNat` of `b`'s object is the stride-1
set of those cells. -/
theorem kpainted_range_eq (value : BitVec 64 → BitVec c) (m0 m : KMem c) (b : Ptr)
    (lo : BitVec 64) (n : Nat)
    (h : KPainted (shadowPaint b value) m0
      (fun o y => o = b.obj ∧ (b.off + lo).toNat ≤ y ∧ y < (b.off + lo).toNat + n) m) :
    m = m0.setRun b.obj (b.off + lo).toNat 0 n (fun j => value (lo + j)) := by
  apply kmem_ext
  rintro ⟨o, y⟩
  rw [KMem.cell_setRun]
  by_cases hin : o = b.obj ∧ (b.off + lo).toNat ≤ y ∧ y < (b.off + lo).toNat + n
  · have hs : KMem.setHit b.obj (b.off + lo).toNat 0 n o y = true := by
      simp only [KMem.setHit, Nat.pow_zero, Nat.mod_one, Nat.div_one, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨⟨hin.1, hin.2.1⟩, trivial⟩, by omega⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs), (h o y).1 hin, shadowPaint, Nat.pow_zero,
      Nat.div_one]
    obtain ⟨k, rfl⟩ : ∃ k, y = (b.off + lo).toNat + k := ⟨y - (b.off + lo).toNat, by omega⟩
    rw [ofNat_sub_off, Nat.add_sub_cancel_left]
  · have hs : KMem.setHit b.obj (b.off + lo).toNat 0 n o y = false := by
      cases hh : KMem.setHit b.obj (b.off + lo).toNat 0 n o y
      · rfl
      · simp only [KMem.setHit, Nat.pow_zero, Nat.mod_one, Nat.div_one, Bool.and_eq_true,
          decide_eq_true_eq] at hh
        exact absurd ⟨hh.1.1.1, hh.1.1.2, by omega⟩ hin
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hs]; decide)), (h o y).2 hin]

/-- The stride-1 shadow set from `b.add lo` of `n` cells. -/
theorem kboxSet_shadow_eq (m : KMem c) (b : Ptr) (lo n : BitVec 64)
    (f : BitVec 64 → BitVec c) :
    KTotal.boxSet m (.shadow (b.add lo)) n 0 f = m.setRun b.obj (b.off + lo).toNat 0 n.toNat f := by
  simp only [KTotal.boxSet, KAddr.obj, KAddr.off, Ptr.add_obj, Ptr.add_off,
    Sea.boxSetCells_zero]

/-- The cells between two offsets of a 64-bit difference `hi - lo` from
`b`, without wrap: `(hi - lo).toNat` is the difference of the shadow
offsets. -/
theorem shadow_sub_toNat (b : Ptr) (lo hi : BitVec 64)
    (h : (b.off + lo).toNat ≤ (b.off + hi).toNat) :
    (hi - lo).toNat = (b.off + hi).toNat - (b.off + lo).toNat := by
  have : hi - lo = (b.off + hi) - (b.off + lo) := by bv_omega
  rw [this, BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using h)]

/-! ## The written set of one loop -/

section Loop

variable {X S E : Type}

/-- **The written set of one loop, on a `KMem`.** The shadow form of
`painted_loop_count`: a loop whose iterations are numbered exactly by
`rank`, whose continuing iteration `r` changes only `W r` and leaves it
holding `paint`, and whose exit `e` passes the memory unchanged at
`rank s = count e`, adds the cells `W r`, `r < count e`, to the cells a
memory is painted on. -/
theorem kpainted_loop_count (body : X → S → Sea (LoopStep S E)) (x : X) (inv : S → Prop)
    (mem : S → KMem c) (emem : E → KMem c) (rank : S → Nat) (W : Nat → ObjId → Nat → Prop)
    (paint : ObjId → Nat → BitVec c) (count : E → Nat) (m0 : KMem c) (U : ObjId → Nat → Prop)
    (hind : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') → inv s')
    (hrank : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      rank s' = rank s + 1)
    (hwithin : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      KFrame (W (rank s)) (mem s) (mem s'))
    (hvalue : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      ∀ o y, W (rank s) o y → (mem s').cell o y = paint o y)
    (hexit : ∀ v t s e t', inv s → (body x s).run' v t = .ok (.exit e, t') →
      emem e = mem s ∧ rank s = count e) :
    ∀ fuel s0 o t e t', inv s0 → rank s0 = 0 → KPainted paint m0 U (mem s0) →
      (Sea.loop fuel body x s0).run' o t = .ok (e, t') →
      KPainted paint m0 (fun o y => U o y ∨ ∃ r < count e, W r o y) (emem e) := by
  intro fuel s0 o t e t' hs hr hp h
  refine loop_exit_post body x
    (fun s => inv s ∧ KPainted paint m0 (fun o y => U o y ∨ ∃ r < rank s, W r o y) (mem s))
    (fun e => KPainted paint m0 (fun o y => U o y ∨ ∃ r < count e, W r o y) (emem e))
    ?_ ?_ fuel s0 o t e t' ⟨hs, hp.congr ?_⟩ h
  · rintro v t s s' t' ⟨hs, hp⟩ hb
    refine ⟨hind _ _ _ _ _ hs hb, ?_⟩
    refine (hp.step (hwithin _ _ _ _ _ hs hb) (hvalue _ _ _ _ _ hs hb)).congr ?_
    intro o' y
    rw [hrank _ _ _ _ _ hs hb]
    constructor
    · rintro ((hu | ⟨r, hr, hw⟩) | hw)
      · exact .inl hu
      · exact .inr ⟨r, by omega, hw⟩
      · exact .inr ⟨rank s, by omega, hw⟩
    · rintro (hu | ⟨r, hr, hw⟩)
      · exact .inl (.inl hu)
      · by_cases hrs : r = rank s
        · subst hrs; exact .inr hw
        · exact .inl (.inr ⟨r, by omega, hw⟩)
  · rintro v t s e t' ⟨hs, hp⟩ hb
    obtain ⟨he, hT⟩ := hexit _ _ _ _ _ hs hb
    rw [he, ← hT]
    exact hp
  · intro o' y
    rw [hr]
    exact ⟨.inl, fun h => h.resolve_right (fun ⟨_, hr', _⟩ => absurd hr' (Nat.not_lt_zero _))⟩

/-! ## The effect by tiling -/

/-- **The memory at the exit, by tiling, on a shadow memory.** The shadow
form of `tile_effect`: a `sea.loop` whose continuing iteration, from a
state with the invariant `inv`, changes only its tile
`ShadowTile b (lo s) (len s)`, leaves the tile holding `value` of each
offset, and starts the next tile where this one ends, with
`b.off + lo s + len s` below 2^64, and whose exit passes the memory
unchanged with `count e = lo s`, ends with the shadow `sea.box.set` of
stride 1 of the initial memory: cell `(b.off + lo s0).toNat + k` holds
`value (lo s0 + k)` for `k < count e - lo s0`. A shadow memory has no
pointer pieces, so there is no `hclean`; it has no bounds, so the no-wrap
bound is on the offset `b.off + lo s` itself, not on `lo s`. -/
theorem tile_effect_shadow (body : X → S → Sea (LoopStep S E)) (x : X) (inv : S → Prop)
    (mem : S → KMem c) (emem : E → KMem c) (b : Ptr) (lo len : S → BitVec 64)
    (count : E → BitVec 64) (value : BitVec 64 → BitVec c) (s0 : S)
    (hinit : inv s0)
    (hind : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') → inv s')
    (hwithin : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      KFrame (ShadowTile b (lo s) (len s)) (mem s) (mem s'))
    (hvalue : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      ∀ k < (len s).toNat,
        (mem s').cell b.obj ((b.off + lo s).toNat + k) = value (lo s + BitVec.ofNat 64 k))
    (htile : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      lo s' = lo s + len s ∧ (b.off + lo s).toNat + (len s).toNat < 2 ^ 64)
    (hexit : ∀ v t s e t', inv s → (body x s).run' v t = .ok (.exit e, t') →
      emem e = mem s ∧ count e = lo s) :
    ∀ fuel o t e t', (Sea.loop fuel body x s0).run' o t = .ok (e, t') →
      emem e = KTotal.boxSet (mem s0) (.shadow (b.add (lo s0))) (count e - lo s0) 0
        (fun k => value (lo s0 + k)) := by
  intro fuel o t e t' h
  refine loop_exit_post body x
    (fun s => inv s ∧ (b.off + lo s0).toNat ≤ (b.off + lo s).toNat ∧
      KPainted (shadowPaint b value) (mem s0)
        (fun o y => o = b.obj ∧ (b.off + lo s0).toNat ≤ y ∧ y < (b.off + lo s).toNat) (mem s))
    (fun e => emem e = KTotal.boxSet (mem s0) (.shadow (b.add (lo s0))) (count e - lo s0) 0
      (fun k => value (lo s0 + k))) ?_ ?_ fuel s0 o t e t' ⟨hinit, Nat.le_refl _, ?_⟩ h
  · rintro v t s s' t' ⟨hs, hle, hp⟩ hb
    obtain ⟨hlo, hnw⟩ := htile _ _ _ _ _ hs hb
    have hA : (b.off + lo s').toNat = (b.off + lo s).toNat + (len s).toNat := by
      rw [hlo, ← BitVec.add_assoc, BitVec.toNat_add, Nat.mod_eq_of_lt hnw]
    refine ⟨hind _ _ _ _ _ hs hb, by omega, ?_⟩
    refine (hp.step (hwithin _ _ _ _ _ hs hb)
      (shadowTile_painted b _ _ value _ (hvalue _ _ _ _ _ hs hb))).congr ?_
    intro o' y
    simp only [ShadowTile, hA]
    constructor
    · rintro (⟨ho, h1, h2⟩ | ⟨ho, h1, h2⟩) <;> exact ⟨ho, by omega, by omega⟩
    · rintro ⟨ho, h1, h2⟩
      by_cases hy : y < (b.off + lo s).toNat
      · exact .inl ⟨ho, h1, hy⟩
      · exact .inr ⟨ho, by omega, by omega⟩
  · rintro v t s e t' ⟨hs, hle, hp⟩ hb
    obtain ⟨he, hc⟩ := hexit _ _ _ _ _ hs hb
    rw [he, hc, kboxSet_shadow_eq, shadow_sub_toNat b _ _ hle]
    apply kpainted_range_eq value _ _ b (lo s0)
    refine hp.congr fun o' y => ?_
    constructor
    · rintro ⟨ho, h1, h2⟩; exact ⟨ho, h1, by omega⟩
    · rintro ⟨ho, h1, h2⟩; exact ⟨ho, h1, by omega⟩
  · refine (KPainted.empty _ _).congr fun o' y => ?_
    constructor
    · exact False.elim
    · rintro ⟨_, h1, h2⟩; omega

end Loop

/-! ## Two loops -/

section Two

variable {X₁ S₁ E₁ X₂ S₂ E₂ : Type}

/-- **Interleaved shadow tiles of two loops make one range.** If, for
every `r < T`, the tile of iteration `r` of the second loop starts where
that of the first ends, and the tile of iteration `r + 1` of the first
where that of the second ends, each with `b.off + lo + len` below 2^64,
the tiles of both loops for `r < T` are the cells from offset
`(b.off + lo1 0).toNat` to `(b.off + lo1 T).toNat` of `b`'s object. -/
theorem shadowTiles2_union (b : Ptr) (lo1 len1 lo2 len2 : Nat → BitVec 64) (T : Nat)
    (hadj : ∀ r < T, lo2 r = lo1 r + len1 r ∧ (b.off + lo1 r).toNat + (len1 r).toNat < 2 ^ 64 ∧
      lo1 (r + 1) = lo2 r + len2 r ∧ (b.off + lo2 r).toNat + (len2 r).toNat < 2 ^ 64) :
    (b.off + lo1 0).toNat ≤ (b.off + lo1 T).toNat ∧ ∀ o y,
      (∃ r < T, ShadowTile b (lo1 r) (len1 r) o y ∨ ShadowTile b (lo2 r) (len2 r) o y) ↔
        (o = b.obj ∧ (b.off + lo1 0).toNat ≤ y ∧ y < (b.off + lo1 T).toNat) := by
  induction T with
  | zero =>
    refine ⟨Nat.le_refl _, fun o y => ⟨fun ⟨r, hr, _⟩ => absurd hr (Nat.not_lt_zero _), ?_⟩⟩
    rintro ⟨_, h1, h2⟩
    omega
  | succ T ih =>
    obtain ⟨hle, hu⟩ := ih fun r hr => hadj r (by omega)
    obtain ⟨h2, hnw1, h1, hnw2⟩ := hadj T (by omega)
    have hl2 : (b.off + lo2 T).toNat = (b.off + lo1 T).toNat + (len1 T).toNat := by
      rw [h2, ← BitVec.add_assoc, BitVec.toNat_add, Nat.mod_eq_of_lt hnw1]
    have hl1 : (b.off + lo1 (T + 1)).toNat = (b.off + lo2 T).toNat + (len2 T).toNat := by
      rw [h1, ← BitVec.add_assoc, BitVec.toNat_add, Nat.mod_eq_of_lt hnw2]
    refine ⟨by omega, fun o y => ?_⟩
    constructor
    · rintro ⟨r, hr, h⟩
      by_cases hrT : r = T
      · subst hrT
        rcases h with ⟨ho, h3, h4⟩ | ⟨ho, h3, h4⟩ <;> exact ⟨ho, by omega, by omega⟩
      · obtain ⟨ho, h3, h4⟩ := (hu o y).mp ⟨r, by omega, h⟩
        exact ⟨ho, h3, by omega⟩
    · rintro ⟨ho, h3, h4⟩
      by_cases hy : y < (b.off + lo1 T).toNat
      · obtain ⟨r, hr, h⟩ := (hu o y).mpr ⟨ho, h3, hy⟩
        exact ⟨r, by omega, h⟩
      · by_cases hy2 : y < (b.off + lo2 T).toNat
        · exact ⟨T, by omega, .inl ⟨ho, by omega, by omega⟩⟩
        · exact ⟨T, by omega, .inr ⟨ho, by omega, by omega⟩⟩

private theorem two_loop_effect_count_shadow_aux
    (body₁ : X₁ → S₁ → Sea (LoopStep S₁ E₁)) (x₁ : X₁) (inv₁ : S₁ → Prop)
    (mem₁ : S₁ → KMem c) (emem₁ : E₁ → KMem c) (rank₁ : S₁ → Nat)
    (body₂ : X₂ → S₂ → Sea (LoopStep S₂ E₂)) (x₂ : X₂) (inv₂ : S₂ → Prop)
    (mem₂ : S₂ → KMem c) (emem₂ : E₂ → KMem c) (rank₂ : S₂ → Nat) (init₂ : KMem c → S₂)
    (b : Ptr) (lo1 len1 lo2 len2 : Nat → BitVec 64) (value : BitVec 64 → BitVec c)
    (count₁ : E₁ → Nat) (count₂ : E₂ → Nat)
    (s₀ : S₁) (hinit₁ : inv₁ s₀) (hrank₁0 : rank₁ s₀ = 0)
    (hinit₂ : ∀ m, inv₂ (init₂ m) ∧ rank₂ (init₂ m) = 0 ∧ mem₂ (init₂ m) = m)
    (hind₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') → inv₁ s')
    (hrank₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      rank₁ s' = rank₁ s + 1)
    (hwithin₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      KFrame (ShadowTile b (lo1 (rank₁ s)) (len1 (rank₁ s))) (mem₁ s) (mem₁ s'))
    (hvalue₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      ∀ k < (len1 (rank₁ s)).toNat,
        (mem₁ s').cell b.obj ((b.off + lo1 (rank₁ s)).toNat + k) =
          value (lo1 (rank₁ s) + BitVec.ofNat 64 k))
    (hexit₁ : ∀ v t s e t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.exit e, t') →
      emem₁ e = mem₁ s ∧ rank₁ s = count₁ e)
    (hind₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') → inv₂ s')
    (hrank₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      rank₂ s' = rank₂ s + 1)
    (hwithin₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      KFrame (ShadowTile b (lo2 (rank₂ s)) (len2 (rank₂ s))) (mem₂ s) (mem₂ s'))
    (hvalue₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      ∀ k < (len2 (rank₂ s)).toNat,
        (mem₂ s').cell b.obj ((b.off + lo2 (rank₂ s)).toNat + k) =
          value (lo2 (rank₂ s) + BitVec.ofNat 64 k))
    (hexit₂ : ∀ v t s e t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.exit e, t') →
      emem₂ e = mem₂ s ∧ rank₂ s = count₂ e)
    (fuel₁ fuel₂ : Nat) (o : Oracle) (t : ObjTable) (e : E₂) (t' : ObjTable)
    (h : (do
        let e₁ ← Sea.loop fuel₁ body₁ x₁ s₀
        Sea.loop fuel₂ body₂ x₂ (init₂ (emem₁ e₁))).run' o t = .ok (e, t')) :
    ∃ e₁ t₁, (Sea.loop fuel₁ body₁ x₁ s₀).run' o t = .ok (e₁, t₁) ∧
      ((∀ r < count₁ e₁, lo2 r = lo1 r + len1 r ∧
          (b.off + lo1 r).toNat + (len1 r).toNat < 2 ^ 64 ∧
          lo1 (r + 1) = lo2 r + len2 r ∧ (b.off + lo2 r).toNat + (len2 r).toNat < 2 ^ 64) →
        count₂ e = count₁ e₁ →
        emem₂ e = KTotal.boxSet (mem₁ s₀) (.shadow (b.add (lo1 0))) (lo1 (count₁ e₁) - lo1 0) 0
          (fun j => value (lo1 0 + j))) := by
  rw [run'_bind] at h
  cases h₁ : (Sea.loop fuel₁ body₁ x₁ s₀).run' o t with
  | error e' => rw [h₁] at h; cases h
  | ok p =>
    obtain ⟨e₁, t₁⟩ := p
    rw [h₁] at h
    refine ⟨e₁, t₁, rfl, fun hadj hc => ?_⟩
    have p1 := kpainted_loop_count body₁ x₁ inv₁ mem₁ emem₁ rank₁
      (fun r => ShadowTile b (lo1 r) (len1 r)) (shadowPaint b value) count₁ (mem₁ s₀)
      (fun _ _ => False) hind₁ hrank₁ hwithin₁
      (fun v t s s' t' hs hb => shadowTile_painted b _ _ value _ (hvalue₁ v t s s' t' hs hb))
      hexit₁ fuel₁ s₀ o t e₁ t₁ hinit₁ hrank₁0 (KPainted.empty _ _) h₁
    obtain ⟨hi2, hr2, hm2⟩ := hinit₂ (emem₁ e₁)
    have p2 := kpainted_loop_count body₂ x₂ inv₂ mem₂ emem₂ rank₂
      (fun r => ShadowTile b (lo2 r) (len2 r)) (shadowPaint b value) count₂ (mem₁ s₀) _
      hind₂ hrank₂ hwithin₂
      (fun v t s s' t' hs hb => shadowTile_painted b _ _ value _ (hvalue₂ v t s s' t' hs hb))
      hexit₂ fuel₂ (init₂ (emem₁ e₁)) o t₁ e t' hi2 hr2 (by rw [hm2]; exact p1) h
    rw [hc] at p2
    obtain ⟨hle, hu⟩ := shadowTiles2_union b lo1 len1 lo2 len2 (count₁ e₁) hadj
    rw [kboxSet_shadow_eq, shadow_sub_toNat b _ _ hle]
    apply kpainted_range_eq value _ _ b (lo1 0)
    refine p2.congr fun o' y => ?_
    have hy : y < (b.off + lo1 0).toNat +
        ((b.off + lo1 (count₁ e₁)).toNat - (b.off + lo1 0).toNat) ↔
        y < (b.off + lo1 (count₁ e₁)).toNat := by omega
    rw [hy, ← hu]
    constructor
    · rintro ((hf | ⟨r, hr, hw⟩) | ⟨r, hr, hw⟩)
      · exact hf.elim
      · exact ⟨r, hr, .inl hw⟩
      · exact ⟨r, hr, .inr hw⟩
    · rintro ⟨r, hr, hw | hw⟩
      · exact .inl (.inr ⟨r, hr, hw⟩)
      · exact .inr ⟨r, hr, hw⟩

/-- **The effect of two loops with interleaved tiles on a shadow memory,
with trip counts read at the exits.** The shadow form of
`two_loop_effect_count`: iteration `r` of loop `j` changes only
`ShadowTile b (loj r) (lenj r)` and leaves it holding `value` of the
offset from `b` (no pointer pieces, so no `hclean`). For any exit `e₁`
at which the first loop of the run stops, if the tiles are interleaved
and adjacent for `r < count₁ e₁`, each with `b.off + lo + len` below
2^64, and the second loop's count at its exit equals `count₁ e₁`, the
second loop ends with the memory that a shadow `sea.box.set` of stride
1 writes over the cells from `b.add (lo1 0)` to `b.add (lo1 (count₁ e₁))`. -/
theorem two_loop_effect_count_shadow
    (body₁ : X₁ → S₁ → Sea (LoopStep S₁ E₁)) (x₁ : X₁) (inv₁ : S₁ → Prop)
    (mem₁ : S₁ → KMem c) (emem₁ : E₁ → KMem c) (rank₁ : S₁ → Nat)
    (body₂ : X₂ → S₂ → Sea (LoopStep S₂ E₂)) (x₂ : X₂) (inv₂ : S₂ → Prop)
    (mem₂ : S₂ → KMem c) (emem₂ : E₂ → KMem c) (rank₂ : S₂ → Nat) (init₂ : KMem c → S₂)
    (b : Ptr) (lo1 len1 lo2 len2 : Nat → BitVec 64) (value : BitVec 64 → BitVec c)
    (count₁ : E₁ → Nat) (count₂ : E₂ → Nat)
    (s₀ : S₁) (hinit₁ : inv₁ s₀) (hrank₁0 : rank₁ s₀ = 0)
    (hinit₂ : ∀ m, inv₂ (init₂ m) ∧ rank₂ (init₂ m) = 0 ∧ mem₂ (init₂ m) = m)
    (hind₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') → inv₁ s')
    (hrank₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      rank₁ s' = rank₁ s + 1)
    (hwithin₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      KFrame (ShadowTile b (lo1 (rank₁ s)) (len1 (rank₁ s))) (mem₁ s) (mem₁ s'))
    (hvalue₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      ∀ k < (len1 (rank₁ s)).toNat,
        (mem₁ s').cell b.obj ((b.off + lo1 (rank₁ s)).toNat + k) =
          value (lo1 (rank₁ s) + BitVec.ofNat 64 k))
    (hexit₁ : ∀ v t s e t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.exit e, t') →
      emem₁ e = mem₁ s ∧ rank₁ s = count₁ e)
    (hind₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') → inv₂ s')
    (hrank₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      rank₂ s' = rank₂ s + 1)
    (hwithin₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      KFrame (ShadowTile b (lo2 (rank₂ s)) (len2 (rank₂ s))) (mem₂ s) (mem₂ s'))
    (hvalue₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      ∀ k < (len2 (rank₂ s)).toNat,
        (mem₂ s').cell b.obj ((b.off + lo2 (rank₂ s)).toNat + k) =
          value (lo2 (rank₂ s) + BitVec.ofNat 64 k))
    (hexit₂ : ∀ v t s e t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.exit e, t') →
      emem₂ e = mem₂ s ∧ rank₂ s = count₂ e)
    (fuel₁ fuel₂ : Nat) (o : Oracle) (t : ObjTable) (e : E₂) (t' : ObjTable)
    (h : (do
        let e₁ ← Sea.loop fuel₁ body₁ x₁ s₀
        Sea.loop fuel₂ body₂ x₂ (init₂ (emem₁ e₁))).run' o t = .ok (e, t')) :
    ∀ e₁ t₁, (Sea.loop fuel₁ body₁ x₁ s₀).run' o t = .ok (e₁, t₁) →
      (∀ r < count₁ e₁, lo2 r = lo1 r + len1 r ∧
        (b.off + lo1 r).toNat + (len1 r).toNat < 2 ^ 64 ∧
        lo1 (r + 1) = lo2 r + len2 r ∧ (b.off + lo2 r).toNat + (len2 r).toNat < 2 ^ 64) →
      count₂ e = count₁ e₁ →
      emem₂ e = KTotal.boxSet (mem₁ s₀) (.shadow (b.add (lo1 0))) (lo1 (count₁ e₁) - lo1 0) 0
        (fun j => value (lo1 0 + j)) := by
  intro e₁ t₁ h₁ hadj hc
  obtain ⟨e₁', t₁', h₁', hr⟩ := two_loop_effect_count_shadow_aux body₁ x₁ inv₁ mem₁ emem₁
    rank₁ body₂ x₂ inv₂ mem₂ emem₂ rank₂ init₂ b lo1 len1 lo2 len2 value count₁ count₂ s₀
    hinit₁ hrank₁0 hinit₂ hind₁ hrank₁ hwithin₁ hvalue₁ hexit₁ hind₂ hrank₂ hwithin₂ hvalue₂
    hexit₂ fuel₁ fuel₂ o t e t' h
  rw [h₁] at h₁'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h₁')
  exact hr hadj hc

/-- **The effect of two loops with interleaved tiles on a shadow
memory.** The fixed count of `two_loop_effect_count_shadow`, and the
shadow form of `two_loop_effect`: both loops exit at `rank = T`, and the
tiles are interleaved and adjacent for `r < T`, each with
`b.off + lo + len` below 2^64. -/
theorem two_loop_effect_shadow
    (body₁ : X₁ → S₁ → Sea (LoopStep S₁ E₁)) (x₁ : X₁) (inv₁ : S₁ → Prop)
    (mem₁ : S₁ → KMem c) (emem₁ : E₁ → KMem c) (rank₁ : S₁ → Nat)
    (body₂ : X₂ → S₂ → Sea (LoopStep S₂ E₂)) (x₂ : X₂) (inv₂ : S₂ → Prop)
    (mem₂ : S₂ → KMem c) (emem₂ : E₂ → KMem c) (rank₂ : S₂ → Nat) (init₂ : KMem c → S₂)
    (b : Ptr) (lo1 len1 lo2 len2 : Nat → BitVec 64) (value : BitVec 64 → BitVec c) (T : Nat)
    (s₀ : S₁) (hinit₁ : inv₁ s₀) (hrank₁0 : rank₁ s₀ = 0)
    (hinit₂ : ∀ m, inv₂ (init₂ m) ∧ rank₂ (init₂ m) = 0 ∧ mem₂ (init₂ m) = m)
    (hind₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') → inv₁ s')
    (hrank₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      rank₁ s' = rank₁ s + 1)
    (hwithin₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      KFrame (ShadowTile b (lo1 (rank₁ s)) (len1 (rank₁ s))) (mem₁ s) (mem₁ s'))
    (hvalue₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      ∀ k < (len1 (rank₁ s)).toNat,
        (mem₁ s').cell b.obj ((b.off + lo1 (rank₁ s)).toNat + k) =
          value (lo1 (rank₁ s) + BitVec.ofNat 64 k))
    (hexit₁ : ∀ v t s e t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.exit e, t') →
      emem₁ e = mem₁ s ∧ rank₁ s = T)
    (hind₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') → inv₂ s')
    (hrank₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      rank₂ s' = rank₂ s + 1)
    (hwithin₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      KFrame (ShadowTile b (lo2 (rank₂ s)) (len2 (rank₂ s))) (mem₂ s) (mem₂ s'))
    (hvalue₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      ∀ k < (len2 (rank₂ s)).toNat,
        (mem₂ s').cell b.obj ((b.off + lo2 (rank₂ s)).toNat + k) =
          value (lo2 (rank₂ s) + BitVec.ofNat 64 k))
    (hexit₂ : ∀ v t s e t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.exit e, t') →
      emem₂ e = mem₂ s ∧ rank₂ s = T)
    (hadj : ∀ r < T, lo2 r = lo1 r + len1 r ∧ (b.off + lo1 r).toNat + (len1 r).toNat < 2 ^ 64 ∧
      lo1 (r + 1) = lo2 r + len2 r ∧ (b.off + lo2 r).toNat + (len2 r).toNat < 2 ^ 64)
    (fuel₁ fuel₂ : Nat) (o : Oracle) (t : ObjTable) (e : E₂) (t' : ObjTable)
    (h : (do
        let e₁ ← Sea.loop fuel₁ body₁ x₁ s₀
        Sea.loop fuel₂ body₂ x₂ (init₂ (emem₁ e₁))).run' o t = .ok (e, t')) :
    emem₂ e = KTotal.boxSet (mem₁ s₀) (.shadow (b.add (lo1 0))) (lo1 T - lo1 0) 0
      (fun j => value (lo1 0 + j)) := by
  obtain ⟨_, _, _, hc⟩ := two_loop_effect_count_shadow_aux body₁ x₁ inv₁ mem₁ emem₁ rank₁
    body₂ x₂ inv₂ mem₂ emem₂ rank₂ init₂ b lo1 len1 lo2 len2 value (fun _ => T) (fun _ => T)
    s₀ hinit₁ hrank₁0 hinit₂ hind₁ hrank₁ hwithin₁ hvalue₁ hexit₁ hind₂ hrank₂ hwithin₂
    hvalue₂ hexit₂ fuel₁ fuel₂ o t e t' h
  exact hc hadj rfl

end Two

end LoopWrite

end SeaBed
