-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.LoopWriteShadow

/-!
# Loops that write a masked tile per iteration

`tile_effect` (below) covers a loop whose iteration
writes every cell of its tile. A loop over a pitched two-dimensional
block writes rows of width `w` at a pitch `P > w`: its tile, the hull
`[lo, lo + len)` of the rows it writes, has gaps the loop does not write.
The masked form covers it: a `mask` of the offset from `b` says which
cells of each tile the iteration writes, and the gaps keep the initial
memory.

## The statement

The premises of `tile_effect` change as follows:

* `hwithin`: the iteration changes only the masked cells of its tile,
  `Frame (MaskTile b (lo s) (len s) mask)`;
* `hvalue`: the masked cells of the tile hold `value` when the iteration
  continues; the unmasked ones are not read;
* `hclean`: the masked cells of the tile hold no pointer piece;
* `htile` and `hexit` are unchanged: the hulls are one ascending run.

The conclusion holds for the exit `e` the run takes, under the **gap
condition** of that exit: every unmasked cell of the hull `[lo s0,
count e)` holds `gap` of its offset in the initial memory, as plain bits.
The exit memory is then `Total.boxSet` of the initial memory over the
hull with `maskedValue mask value gap`: `value` on masked offsets, `gap`
elsewhere. A `sea.box.set` body is pure integer code, so it cannot read
the initial memory at the gaps; `gap` is the client's statement of what
they hold, and the gap condition is its check. The condition is on the
initial memory only, so a client checks it once, after the loop, over
the hull of the exit it takes (sea-mlir's `sea.loop.gap`), instead of in
each iteration.

The proof tracks the memory as `Painted` (`SeaBed.Shallow.LoopWriteMulti`)
on the masked cells of the prefix of the hulls written so far: a step
adds the masked cells of its tile (no premise on the gaps), and at the
exit the gap condition makes the unmasked cells of the hull hold `gap`.

* `masked_tile_effect`: the data byte memory;
* `masked_tile_effect_noPtr`: `hclean` and the pieces of the gap
  condition replaced by "no pointer piece" in the memory each continuing
  iteration ends with and in the initial memory, as `tile_effect_noPtr`;
* `masked_tile_effect_shadow`: a shadow memory (`KMem`), with the
  absolute no-wrap of `tile_effect_shadow` and no pieces.

With the mask `fun _ => true` each is its unmasked form, with a gap
condition that holds vacuously: `tile_effect`, `tile_effect_noPtr` and
`tile_effect_shadow` are stated here and proved so. One loop only: no
two-loop masked form is stated.
-/

namespace SeaBed

namespace LoopWrite

open Sea

/-- `value` on the offsets `mask` selects, `gap` on the others: the body
of the `sea.box.set` of a masked effect. -/
def maskedValue {V : Type} (mask : BitVec 64 → Bool) (value gap : BitVec 64 → V)
    (e : BitVec 64) : V :=
  if mask e then value e else gap e

/-- The masked tile of an iteration: the cells of `Tile b lo len` whose
offset from `b` the mask selects. -/
def MaskTile (b : Ptr) (lo len : BitVec 64) (mask : BitVec 64 → Bool) (o : ObjId)
    (k : BitVec 64) : Prop :=
  Tile b lo len o k ∧ mask (k - b.off) = true

/-- The masked tile of an iteration on a shadow memory: the cells of
`ShadowTile b lo len` whose offset from `b` (modulo 2^64) the mask
selects. -/
def MaskShadowTile (b : Ptr) (lo len : BitVec 64) (mask : BitVec 64 → Bool) (o : ObjId)
    (y : Nat) : Prop :=
  ShadowTile b lo len o y ∧ mask (BitVec.ofNat 64 y - b.off) = true

private theorem mask_cell (b : Ptr) (a : BitVec 64) (n : Nat) (o : ObjId) (k : BitVec 64)
    (h : TileN b a n o k) :
    o = b.obj ∧ (k - (b.off + a)).toNat < n ∧
      k = b.off + a + BitVec.ofNat 64 (k - (b.off + a)).toNat ∧
      k - b.off = a + BitVec.ofNat 64 (k - (b.off + a)).toNat := by
  refine ⟨h.1, h.2, ?_, ?_⟩ <;> rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> bv_omega

private theorem mask_lo (l0 lj : BitVec 64) (h : l0.toNat ≤ lj.toNat) :
    l0 + BitVec.ofNat 64 (lj.toNat - l0.toNat) = lj := by
  apply BitVec.eq_of_toNat_eq
  have := lj.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem mask_ofNat_sub_off (b lo : BitVec 64) (t : Nat) :
    BitVec.ofNat 64 ((b + lo).toNat + t) - b = lo + BitVec.ofNat 64 t := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

section Loop

variable {X S E : Type}

/-- **The memory at the exit, by masked tiling.** A `sea.loop` whose
continuing iteration, from a state with the invariant `inv`, changes
only the masked cells of its tile, leaves them holding `value` of their
offset and no pointer piece, and starts the next tile where this one
ends without wrap, and whose exit passes the memory unchanged with
`count e = lo s`, ends, when the unmasked cells of the hull `[lo s0,
count e)` hold `gap` in the initial memory as plain bits, with
`Total.boxSet` of the initial memory over the hull with `value` on the
masked offsets and `gap` on the others. -/
theorem masked_tile_effect (body : X → S → Sea (LoopStep S E)) (x : X) (inv : S → Prop)
    (mem : S → Mem) (emem : E → Mem) (b : Ptr) (lo len : S → BitVec 64)
    (count : E → BitVec 64) (mask : BitVec 64 → Bool) (value gap : BitVec 64 → BitVec 8)
    (s0 : S)
    (hinit : inv s0)
    (hind : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') → inv s')
    (hclean : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      ∀ o k, MaskTile b (lo s) (len s) mask o k → (mem s').piece o k = none)
    (hwithin : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      Frame (MaskTile b (lo s) (len s) mask) (mem s) (mem s'))
    (hvalue : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      ∀ k < (len s).toNat, mask (lo s + BitVec.ofNat 64 k) = true →
        (mem s').byte b.obj (b.off + lo s + BitVec.ofNat 64 k) = value (lo s + BitVec.ofNat 64 k))
    (htile : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      lo s' = lo s + len s ∧ (lo s).toNat + (len s).toNat < 2 ^ 64)
    (hexit : ∀ v t s e t', inv s → (body x s).run' v t = .ok (.exit e, t') →
      emem e = mem s ∧ count e = lo s) :
    ∀ fuel o t e t', (Sea.loop fuel body x s0).run' o t = .ok (e, t') →
      (∀ k < (count e - lo s0).toNat, mask (lo s0 + BitVec.ofNat 64 k) = false →
        (mem s0).byte b.obj (b.off + lo s0 + BitVec.ofNat 64 k) =
            gap (lo s0 + BitVec.ofNat 64 k) ∧
          (mem s0).piece b.obj (b.off + lo s0 + BitVec.ofNat 64 k) = none) →
      emem e = Total.boxSet (mem s0) (b.add (lo s0)) (count e - lo s0) false
        (fun k => maskedValue mask value gap (lo s0 + k)) := by
  intro fuel o t e t' h
  -- the masked cells of the prefix [lo s0, lo s) hold `value`; every
  -- other cell is the initial memory's
  let U : S → ObjId → BitVec 64 → Prop := fun s o k =>
    TileN b (lo s0) ((lo s).toNat - (lo s0).toNat) o k ∧ mask (k - b.off) = true
  refine loop_exit_post body x
    (fun s => inv s ∧ (lo s0).toNat ≤ (lo s).toNat ∧
      Painted (fun _ k => value (k - b.off)) (mem s0) (U s) (mem s))
    (fun e => (∀ k < (count e - lo s0).toNat, mask (lo s0 + BitVec.ofNat 64 k) = false →
        (mem s0).byte b.obj (b.off + lo s0 + BitVec.ofNat 64 k) =
            gap (lo s0 + BitVec.ofNat 64 k) ∧
          (mem s0).piece b.obj (b.off + lo s0 + BitVec.ofNat 64 k) = none) →
      emem e = Total.boxSet (mem s0) (b.add (lo s0)) (count e - lo s0) false
        (fun k => maskedValue mask value gap (lo s0 + k)))
    ?_ ?_ fuel s0 o t e t' ⟨hinit, Nat.le_refl _, ?_⟩ h
  · -- a continuing iteration adds the masked cells of its tile
    rintro v t s s' t' ⟨hs, hle, hp⟩ hb
    obtain ⟨hlo, hnw⟩ := htile _ _ _ _ _ hs hb
    have hA : (lo s').toNat = (lo s).toNat + (len s).toNat := by
      rw [hlo, BitVec.toNat_add, Nat.mod_eq_of_lt hnw]
    refine ⟨hind _ _ _ _ _ hs hb, by omega, ?_⟩
    have hval : ∀ o k, MaskTile b (lo s) (len s) mask o k →
        (mem s').byte o k = (fun (_ : ObjId) k => value (k - b.off)) o k ∧
          (mem s').piece o k = none := by
      intro o' k ⟨ht, hm⟩
      refine ⟨?_, hclean _ _ _ _ _ hs hb o' k ⟨ht, hm⟩⟩
      obtain ⟨ho, hlt, hk, hv⟩ := mask_cell b (lo s) (len s).toNat o' k ht
      subst ho
      show (mem s').byte b.obj k = value (k - b.off)
      generalize (k - (b.off + lo s)).toNat = j at hlt hk hv
      rw [hv] at hm ⊢
      rw [hk]
      exact hvalue _ _ _ _ _ hs hb j hlt hm
    refine (hp.step (hwithin _ _ _ _ _ hs hb) hval).congr ?_
    intro o' k
    have hn : (lo s).toNat - (lo s0).toNat + (len s).toNat < 2 ^ 64 := by omega
    have m1 := tileN_merge b (lo s0) (len s) ((lo s).toNat - (lo s0).toNat) hn o' k
    rw [mask_lo _ _ hle] at m1
    have hlen : (lo s).toNat - (lo s0).toNat + (len s).toNat =
        (lo s').toNat - (lo s0).toNat := by omega
    rw [hlen] at m1
    simp only [U, MaskTile]
    rw [← m1]
    constructor
    · rintro (⟨h1, hm⟩ | ⟨h1, hm⟩)
      · exact ⟨.inl h1, hm⟩
      · exact ⟨.inr h1, hm⟩
    · rintro ⟨h1 | h1, hm⟩
      · exact .inl ⟨h1, hm⟩
      · exact .inr ⟨h1, hm⟩
  · -- the exit: with the gap condition, the hull holds `maskedValue`
    rintro v t s e t' ⟨hs, hle, hp⟩ hb hgap
    obtain ⟨he, hc⟩ := hexit _ _ _ _ _ hs hb
    have hn : (count e - lo s0).toNat = (lo s).toNat - (lo s0).toNat := by
      rw [hc]; exact BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hle)
    rw [he]
    simp only [Total.boxSet, Sea.boxSetCells_zero, Bool.false_eq_true, false_and,
      ↓reduceIte]
    rw [hn]
    apply painted_range_eq (maskedValue mask value gap) (mem s0) (mem s) b (lo s0)
    refine ⟨hp.1, fun o' k => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · by_cases hm : mask (k - b.off) = true
      · obtain ⟨hbt, hpc⟩ := (hp.2 o' k).1 ⟨ht, hm⟩
        exact ⟨by rw [hbt]; simp [maskedValue, hm], hpc⟩
      · have hm' : mask (k - b.off) = false := by simpa using hm
        obtain ⟨hbt, hpc⟩ := (hp.2 o' k).2 (fun hu => hm hu.2)
        obtain ⟨ho, hlt, hk, hv⟩ := mask_cell b (lo s0) _ o' k ht
        subst ho
        rw [hv] at hm'
        obtain ⟨hg, hgp⟩ := hgap _ (by rw [hn]; exact hlt) hm'
        rw [← hk] at hg hgp
        refine ⟨?_, by rw [hpc, hgp]⟩
        show (mem s).byte b.obj k = maskedValue mask value gap (k - b.off)
        rw [hbt, hg, hv, maskedValue, hm']
        rfl
    · exact (hp.2 o' k).2 (fun hu => ht hu.1)
  · refine (Painted.empty _ _).congr fun o' k => ?_
    simp only [U, TileN, Nat.sub_self]
    constructor
    · exact False.elim
    · rintro ⟨⟨_, h1⟩, _⟩; omega

/-- **`masked_tile_effect` with no pointer piece anywhere.** As
`masked_tile_effect`, with `hclean` replaced by `hnoptr` (the memory
each continuing iteration ends with holds no pointer piece) and the
pieces of the gap condition by `hnoptr0` (the initial memory holds
none), as `tile_effect_noPtr`. The gap condition is then on bytes
only. -/
theorem masked_tile_effect_noPtr (body : X → S → Sea (LoopStep S E)) (x : X) (inv : S → Prop)
    (mem : S → Mem) (emem : E → Mem) (b : Ptr) (lo len : S → BitVec 64)
    (count : E → BitVec 64) (mask : BitVec 64 → Bool) (value gap : BitVec 64 → BitVec 8)
    (s0 : S)
    (hinit : inv s0)
    (hind : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') → inv s')
    (hnoptr0 : (mem s0).NoPtr)
    (hnoptr : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      (mem s').NoPtr)
    (hwithin : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      Frame (MaskTile b (lo s) (len s) mask) (mem s) (mem s'))
    (hvalue : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      ∀ k < (len s).toNat, mask (lo s + BitVec.ofNat 64 k) = true →
        (mem s').byte b.obj (b.off + lo s + BitVec.ofNat 64 k) = value (lo s + BitVec.ofNat 64 k))
    (htile : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      lo s' = lo s + len s ∧ (lo s).toNat + (len s).toNat < 2 ^ 64)
    (hexit : ∀ v t s e t', inv s → (body x s).run' v t = .ok (.exit e, t') →
      emem e = mem s ∧ count e = lo s) :
    ∀ fuel o t e t', (Sea.loop fuel body x s0).run' o t = .ok (e, t') →
      (∀ k < (count e - lo s0).toNat, mask (lo s0 + BitVec.ofNat 64 k) = false →
        (mem s0).byte b.obj (b.off + lo s0 + BitVec.ofNat 64 k) =
          gap (lo s0 + BitVec.ofNat 64 k)) →
      emem e = Total.boxSet (mem s0) (b.add (lo s0)) (count e - lo s0) false
        (fun k => maskedValue mask value gap (lo s0 + k)) := by
  intro fuel o t e t' h hgap
  exact masked_tile_effect body x inv mem emem b lo len count mask value gap s0 hinit hind
    (fun v t s s' t' hs hb o k _ => hnoptr v t s s' t' hs hb o k) hwithin hvalue htile hexit
    fuel o t e t' h (fun k hk hm => ⟨hgap k hk hm, hnoptr0 _ _⟩)

variable {c : Nat}

/-- **The memory at the exit, by masked tiling, on a shadow memory.**
The shadow form of `masked_tile_effect`: the iteration changes only the
masked cells of its tile `ShadowTile b (lo s) (len s)`, leaves them
holding `value` of their offset, and starts the next tile where this one
ends, with `b.off + lo s + len s` below 2^64; the exit passes the memory
unchanged with `count e = lo s`. When the unmasked cells of the hull
hold `gap` in the initial memory, the exit memory is the shadow
`sea.box.set` of stride 1 of the initial memory with `maskedValue`. -/
theorem masked_tile_effect_shadow (body : X → S → Sea (LoopStep S E)) (x : X)
    (inv : S → Prop) (mem : S → KMem c) (emem : E → KMem c) (b : Ptr)
    (lo len : S → BitVec 64) (count : E → BitVec 64) (mask : BitVec 64 → Bool)
    (value gap : BitVec 64 → BitVec c) (s0 : S)
    (hinit : inv s0)
    (hind : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') → inv s')
    (hwithin : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      KFrame (MaskShadowTile b (lo s) (len s) mask) (mem s) (mem s'))
    (hvalue : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      ∀ k < (len s).toNat, mask (lo s + BitVec.ofNat 64 k) = true →
        (mem s').cell b.obj ((b.off + lo s).toNat + k) = value (lo s + BitVec.ofNat 64 k))
    (htile : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      lo s' = lo s + len s ∧ (b.off + lo s).toNat + (len s).toNat < 2 ^ 64)
    (hexit : ∀ v t s e t', inv s → (body x s).run' v t = .ok (.exit e, t') →
      emem e = mem s ∧ count e = lo s) :
    ∀ fuel o t e t', (Sea.loop fuel body x s0).run' o t = .ok (e, t') →
      (∀ k < (count e - lo s0).toNat, mask (lo s0 + BitVec.ofNat 64 k) = false →
        (mem s0).cell b.obj ((b.off + lo s0).toNat + k) = gap (lo s0 + BitVec.ofNat 64 k)) →
      emem e = KTotal.boxSet (mem s0) (.shadow (b.add (lo s0))) (count e - lo s0) 0
        (fun k => maskedValue mask value gap (lo s0 + k)) := by
  intro fuel o t e t' h
  let L0 := (b.off + lo s0).toNat
  let U : S → ObjId → Nat → Prop := fun s o y =>
    (o = b.obj ∧ L0 ≤ y ∧ y < (b.off + lo s).toNat) ∧ mask (BitVec.ofNat 64 y - b.off) = true
  refine loop_exit_post body x
    (fun s => inv s ∧ L0 ≤ (b.off + lo s).toNat ∧
      KPainted (shadowPaint b value) (mem s0) (U s) (mem s))
    (fun e => (∀ k < (count e - lo s0).toNat, mask (lo s0 + BitVec.ofNat 64 k) = false →
        (mem s0).cell b.obj ((b.off + lo s0).toNat + k) = gap (lo s0 + BitVec.ofNat 64 k)) →
      emem e = KTotal.boxSet (mem s0) (.shadow (b.add (lo s0))) (count e - lo s0) 0
        (fun k => maskedValue mask value gap (lo s0 + k)))
    ?_ ?_ fuel s0 o t e t' ⟨hinit, Nat.le_refl _, ?_⟩ h
  · rintro v t s s' t' ⟨hs, hle, hp⟩ hb
    obtain ⟨hlo, hnw⟩ := htile _ _ _ _ _ hs hb
    have hA : (b.off + lo s').toNat = (b.off + lo s).toNat + (len s).toNat := by
      rw [hlo, ← BitVec.add_assoc, BitVec.toNat_add, Nat.mod_eq_of_lt hnw]
    refine ⟨hind _ _ _ _ _ hs hb, by omega, ?_⟩
    have hval : ∀ o y, MaskShadowTile b (lo s) (len s) mask o y →
        (mem s').cell o y = shadowPaint b value o y := by
      rintro o' y ⟨⟨rfl, h1, h2⟩, hm⟩
      obtain ⟨k, rfl⟩ : ∃ k, y = (b.off + lo s).toNat + k := ⟨y - (b.off + lo s).toNat, by omega⟩
      rw [mask_ofNat_sub_off] at hm
      rw [hvalue _ _ _ _ _ hs hb k (by omega) hm, shadowPaint, mask_ofNat_sub_off]
    refine (hp.step (hwithin _ _ _ _ _ hs hb) hval).congr ?_
    intro o' y
    simp only [U, MaskShadowTile, ShadowTile, hA]
    constructor
    · rintro (⟨⟨ho, h1, h2⟩, hm⟩ | ⟨⟨ho, h1, h2⟩, hm⟩) <;> exact ⟨⟨ho, by omega, by omega⟩, hm⟩
    · rintro ⟨⟨ho, h1, h2⟩, hm⟩
      by_cases hy : y < (b.off + lo s).toNat
      · exact .inl ⟨⟨ho, h1, hy⟩, hm⟩
      · exact .inr ⟨⟨ho, by omega, by omega⟩, hm⟩
  · rintro v t s e t' ⟨hs, hle, hp⟩ hb hgap
    obtain ⟨he, hc⟩ := hexit _ _ _ _ _ hs hb
    have hn : (count e - lo s0).toNat = (b.off + lo s).toNat - L0 := by
      rw [hc]; exact shadow_sub_toNat b _ _ hle
    rw [he, kboxSet_shadow_eq, hn]
    apply kpainted_range_eq (maskedValue mask value gap) _ _ b (lo s0)
    intro o' y
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨ho, h1, h2⟩ := ht
      by_cases hm : mask (BitVec.ofNat 64 y - b.off) = true
      · rw [(hp o' y).1 ⟨⟨ho, h1, by omega⟩, hm⟩]
        simp [shadowPaint, maskedValue, hm]
      · have hm' : mask (BitVec.ofNat 64 y - b.off) = false := by simpa using hm
        rw [(hp o' y).2 (fun hu => hm hu.2)]
        subst ho
        obtain ⟨k, rfl⟩ : ∃ k, y = L0 + k := ⟨y - L0, by omega⟩
        have hv : BitVec.ofNat 64 (L0 + k) - b.off = lo s0 + BitVec.ofNat 64 k :=
          mask_ofNat_sub_off _ _ _
        rw [hv] at hm'
        rw [hgap k (by omega) hm', shadowPaint, hv]
        simp [maskedValue, hm']
    · exact (hp o' y).2 (fun hu => ht ⟨hu.1.1, hu.1.2.1, by omega⟩)
  · refine (KPainted.empty _ _).congr fun o' y => ?_
    simp only [U]
    constructor
    · exact False.elim
    · rintro ⟨⟨_, h1, h2⟩, _⟩; omega

/-! ## The unmasked forms

With the mask `fun _ => true` the masked tile is the tile, every offset
of the hull is written, and the gap condition holds vacuously. -/

/-- **The memory at the exit, by tiling.** A `sea.loop` whose
continuing iteration, from a state with the invariant `inv`, changes
only its tile `Tile b (lo s) (len s)`, leaves the tile holding `value`
of each offset and no pointer piece, and starts the next tile where this one ends without wrap, and
whose exit passes the memory unchanged with `count e = lo s`, ends with
`Total.boxSet` of the initial memory: cell `b + lo s0 + k` holds
`value (lo s0 + k)` for `k < count e - lo s0`. No premise on what the
body reads, on the oracle, or on the table is needed: `hvalue` is
checked on the memory the iteration ends with. -/
theorem tile_effect (body : X → S → Sea (LoopStep S E)) (x : X) (inv : S → Prop)
    (mem : S → Mem) (emem : E → Mem) (b : Ptr) (lo len : S → BitVec 64)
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
        (fun k => value (lo s0 + k)) :=
  fun fuel o t e t' h =>
    masked_tile_effect body x inv mem emem b lo len count (fun _ => true) value value s0 hinit
      hind (fun v t s s' t' hs hb o k hk => hclean v t s s' t' hs hb o k hk.1)
      (fun v t s s' t' hs hb => let hf := hwithin v t s s' t' hs hb
        ⟨hf.1, fun o k hk => hf.2 o k (fun ht => hk ⟨ht, rfl⟩)⟩)
      (fun v t s s' t' hs hb k hk _ => hvalue v t s s' t' hs hb k hk) htile hexit fuel o t e t' h
      (fun _ _ hm => Bool.noConfusion hm)

/-- **`tile_effect` with no pointer piece anywhere.** As `tile_effect`,
with `hclean` replaced by `hnoptr`: the memory each continuing iteration
ends with holds no pointer piece. A body whose memory is built from
`mem s` by integer stores and memsets of any length gives it when the
invariant says `(mem s).NoPtr` (`noPtr_run'_store`,
`noPtr_run'_memset`); the writes need not cover the tile. -/
theorem tile_effect_noPtr (body : X → S → Sea (LoopStep S E)) (x : X) (inv : S → Prop)
    (mem : S → Mem) (emem : E → Mem) (b : Ptr) (lo len : S → BitVec 64)
    (count : E → BitVec 64) (value : BitVec 64 → BitVec 8) (s0 : S)
    (hinit : inv s0)
    (hind : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') → inv s')
    (hnoptr : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      (mem s').NoPtr)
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
        (fun k => value (lo s0 + k)) :=
  tile_effect body x inv mem emem b lo len count value s0 hinit hind
    (fun v t s s' t' hs hb o k _ => hnoptr v t s s' t' hs hb o k) hwithin hvalue htile hexit

end Loop

section LoopShadow

variable {c : Nat} {X S E : Type}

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
        (fun k => value (lo s0 + k)) :=
  fun fuel o t e t' h =>
    masked_tile_effect_shadow body x inv mem emem b lo len count (fun _ => true) value value s0
      hinit hind
      (fun v t s s' t' hs hb o y hy => hwithin v t s s' t' hs hb o y (fun ht => hy ⟨ht, rfl⟩))
      (fun v t s s' t' hs hb k hk _ => hvalue v t s s' t' hs hb k hk) htile hexit fuel o t e t' h
      (fun _ _ hm => Bool.noConfusion hm)

end LoopShadow

end LoopWrite

end SeaBed
