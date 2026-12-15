-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.LoopWrite
import SeaBed.Shallow.Guards

/-!
# Several loops that write one memory, and distinct writes in one iteration

`SeaBed.Shallow.LoopWrite` proves that one loop whose iterations fill
adjacent tiles is a `sea.box.set` (`tile_effect`, stated in
`SeaBed.Shallow.LoopWriteMask`). This module takes
the written set, not a written prefix, as the invariant, so that loops
whose tiles interleave are covered together, and proves that a ghost
check inside one iteration shows its updates write distinct cells.

## The written set

`Painted paint m0 U m` says that `m` is `m0` with `paint` on the cells
of `U` (plain bits there) and unchanged elsewhere, marks included.
`Painted.step`: a memory painted on `U`, changed only on `T`, with `T`
holding `paint` and no pointer piece, is painted on `U ∪ T`. There is
no disjointness premise: a cell of `U ∩ T` holds `paint` either way,
because `paint` is one function of the cell. `painted_loop` lifts this
to a loop whose iterations are numbered exactly by `rank` (0 at the
start, one more at each continuing iteration) and exit at `rank = T`
with the memory unchanged: the loop adds the tiles `W r`, `r < T`.
`painted_loop_count` is the same with the count read at the exit taken,
`rank = count e`; `painted_loop` is its case of a fixed `T`. The loop
part of the argument is proved once, over any memory, by
`Painting.loop_count`: a `Painting` is a painted-set predicate with
`step` and `congr`, and `Painted` and the shadow memory's `KPainted`
(`SeaBed.Shallow.LoopWriteShadow`) are instances. The tiling theorems do
not go through it: their offsets are 64-bit and wrap on `Mem` and are
numbers on a `KMem`, so their arithmetic differs.
`loop_exit_post` gives a property of the exit a run takes from an
inductive invariant.

## Two loops with interleaved tiles

`two_loop_effect`: two loops in sequence, the second started from the
first's exit memory at rank 0, both exiting at the same `T`, iteration
`r` of loop `j` changing only `Tile b (loj r) (lenj r)` and leaving it
holding `value` of the offset from `b`. If the tiles are adjacent in
the order `L1(r)`, `L2(r)`, `L1(r + 1)`, each sum without wrap
(`tiles2_union`), the memory after the second loop is the set of the
range from `lo1 0` to `lo1 T` (`Total.boxSet`, without its guard).
Adjacency is used only to show that the union of the tiles is one
range; `painted_loop` needs no adjacency and no disjointness. More
loops compose the same way: each adds its tiles to the painted set.
Both loops are based at the one pointer `b`, a value fixed before the
first loop. A base `b₂` of the same object is `b` with `b₂.off - b.off`
added to the tiles; `tile_rebase` is what reduces a second base to the
common one. The adjacency premise then holds only if the shifted tiles
still interleave.

`two_loop_effect_count` reads each loop's trip count at its exit
(`count₁ e₁`, `count₂ e`), as a program does that checks the iteration
number against a count computed from the exit values. Its conclusion
names the first loop's exit `e₁` of the run; the adjacency below
`count₁ e₁` and the equality `count₂ e = count₁ e₁` (a check after the
second loop) are premises on that pair of exits, not on all exits.
`two_loop_effect` is its case of one fixed `T`.

## Distinct writes

`distinctGhost` is the ghost check of one iteration whose updates are
the list `us` of (pointer, length): before each update, a `sea.box.all`
over its cells asserts that a shadow ghost `D` is unmarked there, then
a `sea.memset` of `D` marks them. `distinct_of_ghost`: if this check
runs to its end from an unmarked ghost, the updates are pairwise
disjoint (`DisjointUpd`), provided no update's range passes offset
2^64 and each box has fuel for its cells. The no-wrap premise is
needed because the shadow memory keys a memset's cells by offsets that
do not wrap while the check reads `ptr.add(p, t)`, which does; a data
update's range check gives it. The fuel premise is needed because a box
cut by its fuel ends the run `blocked`, which is not a violation, so a
safe program would prove nothing about such a run.

`distinct_of_ghost_shadow` reads the same check for updates of a shadow
memory, whose cells are the numbers `p.off.toNat + i` that do not wrap
(`ShadowDisjointUpd`). It needs only the fuel premise: two such ranges
that share a cell share the larger of their starts, a cell below 2^64
that the later check reads at its own offset. The check is not complete
there: an update that passes offset 2^64 is read by `ptr.add` at
wrapped offsets, which may hold an earlier update's marks.

## Views that can be set freely

`allCells_complete` needs a view of the memory whose cells can be set
to any values (`hfree`). A `KMem`'s cells are such a view
(`kmem_cell_free`), at any cell width; so are its entries of `w` cells
at stride `w` (`kmem_entry_free`): offsets there are numbers and do not
wrap. For a byte memory, the view must be what the box body reads. A
load of a cell that holds a piece of a pointer other than null stops
with `limit`, whatever the cell's byte, so the byte view of
`mem_byte_free`, which keeps the pieces, is the loads' view only when
the memory holds no pieces in the region (`Mem.NoPtr` suffices,
`loadView_of_noPtr`). `loadView` is the view of a `w`-byte load
itself, its bytes or none; `mem_entry_free` sets the `N` entries of `w`
bytes at stride `w` from `p` to any such values, keeping every other
cell and the marks, when `w > 0` and `w N ≤ 2^64`, so the entries do not
overlap. A bound `N ≤ (2^64 - 1) / w` on 64-bit values gives it
(`entries_of_guard`).
-/

namespace SeaBed

namespace LoopWrite

open Sea

/-! ## A memory painted on a set of cells -/

/-- `m` is `m0` with `paint` on the cells of `U`: there each byte is
`paint o k` as plain bits; elsewhere bytes and pieces are those of `m0`;
the marks are those of `m0`. -/
def Painted (paint : ObjId → BitVec 64 → BitVec 8) (m0 : Mem) (U : ObjId → BitVec 64 → Prop)
    (m : Mem) : Prop :=
  m.modified = m0.modified ∧ ∀ o k,
    (U o k → m.byte o k = paint o k ∧ m.piece o k = none) ∧
    (¬ U o k → m.byte o k = m0.byte o k ∧ m.piece o k = m0.piece o k)

/-- Nothing is painted in the start memory. -/
theorem Painted.empty (paint : ObjId → BitVec 64 → BitVec 8) (m0 : Mem) :
    Painted paint m0 (fun _ _ => False) m0 :=
  ⟨rfl, fun _ _ => ⟨False.elim, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- `Painted` depends on the set `U` only up to equivalence. -/
theorem Painted.congr {paint : ObjId → BitVec 64 → BitVec 8} {m0 m : Mem}
    {U U' : ObjId → BitVec 64 → Prop} (h : Painted paint m0 U m) (hU : ∀ o k, U o k ↔ U' o k) :
    Painted paint m0 U' m :=
  ⟨h.1, fun o k => ⟨fun hu => (h.2 o k).1 ((hU o k).mpr hu),
    fun hu => (h.2 o k).2 (fun h' => hu ((hU o k).mp h'))⟩⟩

/-- **One more write.** A memory painted on `U`, changed only on `T`,
with `T` holding `paint` and no pointer piece, is painted on `U ∪ T`.
No disjointness: a cell of `U ∩ T` holds `paint` either way. -/
theorem Painted.step {paint : ObjId → BitVec 64 → BitVec 8} {m0 m m' : Mem}
    {U T : ObjId → BitVec 64 → Prop} (h : Painted paint m0 U m) (hframe : Frame T m m')
    (hval : ∀ o k, T o k → m'.byte o k = paint o k ∧ m'.piece o k = none) :
    Painted paint m0 (fun o k => U o k ∨ T o k) m' := by
  classical
  refine ⟨hframe.1.trans h.1, fun o k => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · by_cases ht : T o k
    · exact hval o k ht
    · obtain ⟨hb, hp⟩ := hframe.2 o k ht
      rw [hb, hp]
      exact (h.2 o k).1 (hu.resolve_right ht)
  · obtain ⟨hb, hp⟩ := hframe.2 o k (fun ht => hu (.inr ht))
    rw [hb, hp]
    exact (h.2 o k).2 (fun h' => hu (.inl h'))

/-! ## The written set, over any memory -/

/-- **A written set that grows by writes**, over a memory type `M` whose
cells are `(object, offset)` with offsets in `K`. `painted U m` says that
`m` agrees with a fixed start memory off the cells of `U` and holds a
fixed paint on them; `write T m m'` that `m'` is `m` changed only on `T`,
with `T` painted.
`step` adds the cells of one write to the set, and `congr` lets the set
be restated. `Painting.loop_count` is the loop over them, once for every
memory: `Painted` (`Painted.painting`) and `KPainted`
(`KPainted.painting`) are the instances. -/
structure Painting (M K : Type) where
  /-- `m` agrees with the start memory off the cells of the set and holds the
  paint on them. -/
  painted : (ObjId → K → Prop) → M → Prop
  /-- `m'` is `m` changed only on the cells of the set, which hold the
  paint. -/
  write : (ObjId → K → Prop) → M → M → Prop
  /-- The set matters only up to equivalence. -/
  congr {U U' : ObjId → K → Prop} {m : M} :
    painted U m → (∀ o k, U o k ↔ U' o k) → painted U' m
  /-- One more write adds its cells to the set. -/
  step {U T : ObjId → K → Prop} {m m' : M} :
    painted U m → write T m m' → painted (fun o k => U o k ∨ T o k) m'

/-- `Painted` as a `Painting`: a write on `T` is a `Frame` of `T` that
leaves `T` holding `paint` with no pointer piece. -/
def Painted.painting (paint : ObjId → BitVec 64 → BitVec 8) (m0 : Mem) :
    Painting Mem (BitVec 64) where
  painted := Painted paint m0
  write T m m' := Frame T m m' ∧ ∀ o k, T o k → m'.byte o k = paint o k ∧ m'.piece o k = none
  congr := Painted.congr
  step h hw := h.step hw.1 hw.2

section Loop

variable {X S E : Type}

/-- **A property of the exit taken.** If the invariant is inductive and
every exit from a state of the invariant satisfies `post`, the exit a
run of the loop ends with satisfies `post`. This is how a premise on the
exit actually taken (as the adjacency of `two_loop_effect_count`, for
`r` below the first loop's count) is discharged. It is the loop rule
`Sea.Holds.loopFrom` read on run equations, with an invariant that
ignores the head index and the table. -/
theorem loop_exit_post (body : X → S → Sea (LoopStep S E)) (x : X) (inv : S → Prop)
    (post : E → Prop)
    (hind : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') → inv s')
    (hexit : ∀ v t s e t', inv s → (body x s).run' v t = .ok (.exit e, t') → post e) :
    ∀ fuel s0 o t e t', inv s0 → (Sea.loop fuel body x s0).run' o t = .ok (e, t') → post e :=
  fun fuel s0 _ t _ _ hs h =>
    (Holds.loopFrom (inv := fun _ s _ => inv s) (Q := fun e _ => post e)
      (fun _ _ _ hs => Holds.intro (fun st _ hb => match st with
        | .next _ => hind _ _ _ _ _ hs hb
        | .exit _ => hexit _ _ _ _ _ hs hb) fun _ _ => trivial)
      trivial fuel 0 s0 t hs).ok h

/-- **The written set of one loop, over any `Painting`.** A loop whose
iterations are numbered exactly by `rank` (0 at the start, one more at
each `next`), whose continuing iteration `r` is a write of `W r`, and
whose exit `e` passes the memory unchanged at `rank s = count e`, adds
the cells `W r`, `r < count e`, for the exit `e` it takes, to the
painted set. `count` is used only at the exit taken. -/
theorem Painting.loop_count {M K : Type} (P : Painting M K) (body : X → S → Sea (LoopStep S E))
    (x : X) (inv : S → Prop) (mem : S → M) (emem : E → M) (rank : S → Nat)
    (W : Nat → ObjId → K → Prop) (count : E → Nat) (U : ObjId → K → Prop)
    (hind : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') → inv s')
    (hrank : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      rank s' = rank s + 1)
    (hwrite : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      P.write (W (rank s)) (mem s) (mem s'))
    (hexit : ∀ v t s e t', inv s → (body x s).run' v t = .ok (.exit e, t') →
      emem e = mem s ∧ rank s = count e) :
    ∀ fuel s0 o t e t', inv s0 → rank s0 = 0 → P.painted U (mem s0) →
      (Sea.loop fuel body x s0).run' o t = .ok (e, t') →
      P.painted (fun o k => U o k ∨ ∃ r < count e, W r o k) (emem e) := by
  intro fuel s0 o t e t' hs hr hp h
  refine loop_exit_post body x
    (fun s => inv s ∧ P.painted (fun o k => U o k ∨ ∃ r < rank s, W r o k) (mem s))
    (fun e => P.painted (fun o k => U o k ∨ ∃ r < count e, W r o k) (emem e))
    ?_ ?_ fuel s0 o t e t' ⟨hs, P.congr hp ?_⟩ h
  · rintro v t s s' t' ⟨hs, hp⟩ hb
    refine ⟨hind _ _ _ _ _ hs hb, P.congr (P.step hp (hwrite _ _ _ _ _ hs hb)) ?_⟩
    intro o' k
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
  · intro o' k
    rw [hr]
    exact ⟨.inl, fun h => h.resolve_right (fun ⟨_, hr', _⟩ => absurd hr' (Nat.not_lt_zero _))⟩

/-- **The written set of one loop, with the trip count read at the
exit.** A loop whose iterations are numbered exactly by `rank` (0 at the
start, one more at each `next`), whose continuing iteration `r` changes
only `W r` and leaves it holding `paint` with no pointer piece, and
whose exit `e` passes the memory unchanged at `rank s = count e`, adds
the cells `W r`, `r < count e`, for the exit `e` it takes, to the cells
a memory is painted on. `count` is used only at the exit taken. It is
`Painting.loop_count` for `Painted`. -/
theorem painted_loop_count (body : X → S → Sea (LoopStep S E)) (x : X) (inv : S → Prop)
    (mem : S → Mem) (emem : E → Mem) (rank : S → Nat) (W : Nat → ObjId → BitVec 64 → Prop)
    (paint : ObjId → BitVec 64 → BitVec 8) (count : E → Nat) (m0 : Mem)
    (U : ObjId → BitVec 64 → Prop)
    (hind : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') → inv s')
    (hrank : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      rank s' = rank s + 1)
    (hwithin : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      Frame (W (rank s)) (mem s) (mem s'))
    (hvalue : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      ∀ o k, W (rank s) o k → (mem s').byte o k = paint o k ∧ (mem s').piece o k = none)
    (hexit : ∀ v t s e t', inv s → (body x s).run' v t = .ok (.exit e, t') →
      emem e = mem s ∧ rank s = count e) :
    ∀ fuel s0 o t e t', inv s0 → rank s0 = 0 → Painted paint m0 U (mem s0) →
      (Sea.loop fuel body x s0).run' o t = .ok (e, t') →
      Painted paint m0 (fun o k => U o k ∨ ∃ r < count e, W r o k) (emem e) :=
  (Painted.painting paint m0).loop_count body x inv mem emem rank W count U hind hrank
    (fun v t s s' t' hs hb => ⟨hwithin v t s s' t' hs hb, hvalue v t s s' t' hs hb⟩) hexit

/-- **The written set of one loop.** A loop whose iterations are
numbered exactly by `rank` (0 at the start, one more at each `next`),
whose continuing iteration `r` changes only `W r` and leaves it holding
`paint` with no pointer piece, and whose exit passes the memory
unchanged at `rank s = T`, adds the cells `W r`, `r < T`, to the cells a
memory is painted on. The fixed count of `painted_loop_count`. -/
theorem painted_loop (body : X → S → Sea (LoopStep S E)) (x : X) (inv : S → Prop)
    (mem : S → Mem) (emem : E → Mem) (rank : S → Nat) (W : Nat → ObjId → BitVec 64 → Prop)
    (paint : ObjId → BitVec 64 → BitVec 8) (T : Nat) (m0 : Mem) (U : ObjId → BitVec 64 → Prop)
    (hind : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') → inv s')
    (hrank : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      rank s' = rank s + 1)
    (hwithin : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      Frame (W (rank s)) (mem s) (mem s'))
    (hvalue : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      ∀ o k, W (rank s) o k → (mem s').byte o k = paint o k ∧ (mem s').piece o k = none)
    (hexit : ∀ v t s e t', inv s → (body x s).run' v t = .ok (.exit e, t') →
      emem e = mem s ∧ rank s = T) :
    ∀ fuel s0 o t e t', inv s0 → rank s0 = 0 → Painted paint m0 U (mem s0) →
      (Sea.loop fuel body x s0).run' o t = .ok (e, t') →
      Painted paint m0 (fun o k => U o k ∨ ∃ r < T, W r o k) (emem e) :=
  painted_loop_count body x inv mem emem rank W paint (fun _ => T) m0 U hind hrank hwithin
    hvalue hexit

end Loop

/-! ## Adjacent tiles make one range -/

/-- The `n` cells of `b`'s object from offset `b.off + a` (modulo 2^64),
with a length that is a number. `Tile b a len` is `TileN b a len.toNat`. -/
def TileN (b : Ptr) (a : BitVec 64) (n : Nat) (o : ObjId) (k : BitVec 64) : Prop :=
  o = b.obj ∧ (k - (b.off + a)).toNat < n

private theorem multi_sub (k o a d : BitVec 64) : k - (o + (a + d)) = (k - (o + a)) - d := by
  bv_omega
private theorem multi_toNat_sub (x y : BitVec 64) :
    (x - y).toNat = (x.toNat + (2 ^ 64 - y.toNat)) % 2 ^ 64 := by
  rw [BitVec.toNat_sub]; omega
private theorem multi_merge_nat (d n l ds : Nat) (h0 : d < 2 ^ 64) (hn : n + l < 2 ^ 64)
    (hds : ds = (d + (2 ^ 64 - n)) % 2 ^ 64) : (d < n ∨ ds < l) ↔ d < n + l := by omega

/-- Two adjacent ranges make one, when their lengths add up below 2^64. -/
theorem tileN_merge (b : Ptr) (a len : BitVec 64) (n : Nat) (hn : n + len.toNat < 2 ^ 64)
    (o : ObjId) (k : BitVec 64) :
    (TileN b a n o k ∨ Tile b (a + BitVec.ofNat 64 n) len o k) ↔ TileN b a (n + len.toNat) o k := by
  have hd := (k - (b.off + a)).isLt
  have hds : (k - (b.off + (a + BitVec.ofNat 64 n))).toNat =
      ((k - (b.off + a)).toNat + (2 ^ 64 - n)) % 2 ^ 64 := by
    rw [multi_sub, multi_toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega)]
  have := multi_merge_nat _ _ _ _ hd hn hds
  simp only [TileN, Tile]
  constructor
  · rintro (⟨ho, h⟩ | ⟨ho, h⟩) <;> exact ⟨ho, this.mp (by first | exact .inl h | exact .inr h)⟩
  · rintro ⟨ho, h⟩
    rcases this.mpr h with h' | h'
    · exact .inl ⟨ho, h'⟩
    · exact .inr ⟨ho, h'⟩

private theorem multi_lo (l0 lj : BitVec 64) (h : l0.toNat ≤ lj.toNat) :
    l0 + BitVec.ofNat 64 (lj.toNat - l0.toNat) = lj := by
  apply BitVec.eq_of_toNat_eq
  have := lj.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Interleaved tiles of two loops make one range.** If, for every
`r < T`, the tile of iteration `r` of the second loop starts where that
of the first ends, and the tile of iteration `r + 1` of the first where
that of the second ends, each without wrap, the tiles of both loops for
`r < T` are the cells from `lo1 0` to `lo1 T`. -/
theorem tiles2_union (b : Ptr) (lo1 len1 lo2 len2 : Nat → BitVec 64) (T : Nat)
    (hadj : ∀ r < T, lo2 r = lo1 r + len1 r ∧ (lo1 r).toNat + (len1 r).toNat < 2 ^ 64 ∧
      lo1 (r + 1) = lo2 r + len2 r ∧ (lo2 r).toNat + (len2 r).toNat < 2 ^ 64) :
    (lo1 0).toNat ≤ (lo1 T).toNat ∧ ∀ o k,
      (∃ r < T, Tile b (lo1 r) (len1 r) o k ∨ Tile b (lo2 r) (len2 r) o k) ↔
        TileN b (lo1 0) ((lo1 T).toNat - (lo1 0).toNat) o k := by
  induction T with
  | zero =>
    refine ⟨Nat.le_refl _, fun o k => ⟨fun ⟨r, hr, _⟩ => absurd hr (Nat.not_lt_zero _), ?_⟩⟩
    rintro ⟨_, h⟩
    simp at h
  | succ T ih =>
    obtain ⟨hle, hu⟩ := ih fun r hr => hadj r (by omega)
    obtain ⟨h2, hnw1, h1, hnw2⟩ := hadj T (by omega)
    have hl2 : (lo2 T).toNat = (lo1 T).toNat + (len1 T).toNat := by
      rw [h2, BitVec.toNat_add, Nat.mod_eq_of_lt hnw1]
    have hl1 : (lo1 (T + 1)).toNat = (lo2 T).toNat + (len2 T).toNat := by
      rw [h1, BitVec.toNat_add, Nat.mod_eq_of_lt hnw2]
    refine ⟨by omega, fun o k => ?_⟩
    have e1 : lo1 T = lo1 0 + BitVec.ofNat 64 ((lo1 T).toNat - (lo1 0).toNat) :=
      (multi_lo _ _ hle).symm
    have e2 : lo2 T = lo1 0 + BitVec.ofNat 64 ((lo1 T).toNat - (lo1 0).toNat + (len1 T).toNat) := by
      rw [← multi_lo (lo1 0) (lo2 T) (by omega)]; congr 2; omega
    have m1 := tileN_merge b (lo1 0) (len1 T) ((lo1 T).toNat - (lo1 0).toNat) (by omega) o k
    have m2 := tileN_merge b (lo1 0) (len2 T)
      ((lo1 T).toNat - (lo1 0).toNat + (len1 T).toNat) (by omega) o k
    rw [← e1] at m1
    rw [← e2] at m2
    have hlen : (lo1 T).toNat - (lo1 0).toNat + (len1 T).toNat + (len2 T).toNat =
        (lo1 (T + 1)).toNat - (lo1 0).toNat := by omega
    rw [hlen] at m2
    rw [← m2, ← m1, ← hu]
    constructor
    · rintro ⟨r, hr, h⟩
      by_cases hrT : r = T
      · subst hrT
        rcases h with h | h
        · exact .inl (.inr h)
        · exact .inr h
      · exact .inl (.inl ⟨r, by omega, h⟩)
    · rintro ((⟨r, hr, h⟩ | h) | h)
      · exact ⟨r, by omega, h⟩
      · exact ⟨T, by omega, .inl h⟩
      · exact ⟨T, by omega, .inr h⟩

/-! ## A memory painted on a range is a set -/

private theorem multi_val (k o a : BitVec 64) : k - o = a + (k - (o + a)) := by bv_omega

/-- A memory painted with `value` of the offset from `b` on the cells
`[a, a + n)` is the set of those cells. -/
theorem painted_range_eq (value : BitVec 64 → BitVec 8) (m0 m : Mem) (b : Ptr) (a : BitVec 64)
    (n : Nat) (h : Painted (fun _ k => value (k - b.off)) m0 (TileN b a n) m) :
    m = m0.setRun (b.add a) n (fun j => value (a + j)) := by
  apply memView_ext
  intro c
  cases c with
  | mark o => simp only [memView, h.1]; rfl
  | byte o k =>
    have hin : inRange (b.add a) n o k = true ↔ TileN b a n o k := by
      simp only [inRange, TileN, Ptr.add_obj, Ptr.add_off, Bool.and_eq_true]
      exact ⟨fun ⟨h1, h2⟩ => ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩,
        fun ⟨h1, h2⟩ => ⟨decide_eq_true h1, decide_eq_true h2⟩⟩
    by_cases ht : TileN b a n o k
    · obtain ⟨hb, hp⟩ := (h.2 o k).1 ht
      simp only [memView, Mem.setRun, hin.mpr ht, ↓reduceIte, hb, hp, Ptr.add_off]
      rw [multi_val k b.off a]
    · obtain ⟨hb, hp⟩ := (h.2 o k).2 ht
      have : inRange (b.add a) n o k = false := by
        cases hr : inRange (b.add a) n o k
        · rfl
        · exact absurd (hin.mp hr) ht
      simp only [memView, Mem.setRun, this, Bool.false_eq_true, ↓reduceIte, hb, hp]

/-! ## Two loops -/

section Two

variable {X₁ S₁ E₁ X₂ S₂ E₂ : Type}

private theorem multi_cell (b : Ptr) (lo len : BitVec 64) (o : ObjId) (k : BitVec 64)
    (h : Tile b lo len o k) :
    o = b.obj ∧ (k - (b.off + lo)).toNat < len.toNat ∧
      k = b.off + lo + BitVec.ofNat 64 (k - (b.off + lo)).toNat ∧
      k - b.off = lo + BitVec.ofNat 64 (k - (b.off + lo)).toNat := by
  refine ⟨h.1, h.2, ?_, ?_⟩ <;> rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> bv_omega

/-- The value premise of a tile, by offset, gives the cells of the
tile painted with `value` of the offset from `b`. -/
theorem tile_painted (b : Ptr) (lo len : BitVec 64) (value : BitVec 64 → BitVec 8) (m : Mem)
    (hvalue : ∀ k < len.toNat,
      m.byte b.obj (b.off + lo + BitVec.ofNat 64 k) = value (lo + BitVec.ofNat 64 k))
    (hclean : ∀ o k, Tile b lo len o k → m.piece o k = none) :
    ∀ o k, Tile b lo len o k → m.byte o k = (fun _ k => value (k - b.off)) o k ∧
      m.piece o k = none := by
  intro o k ht
  obtain ⟨ho, hlt, hk, hv⟩ := multi_cell b lo len o k ht
  refine ⟨?_, hclean o k ht⟩
  subst ho
  simp only
  rw [hv, hk, ← hk]
  conv => lhs; rw [hk]
  exact hvalue _ hlt

private theorem two_loop_effect_count_aux
    (body₁ : X₁ → S₁ → Sea (LoopStep S₁ E₁)) (x₁ : X₁) (inv₁ : S₁ → Prop) (mem₁ : S₁ → Mem)
    (emem₁ : E₁ → Mem) (rank₁ : S₁ → Nat)
    (body₂ : X₂ → S₂ → Sea (LoopStep S₂ E₂)) (x₂ : X₂) (inv₂ : S₂ → Prop) (mem₂ : S₂ → Mem)
    (emem₂ : E₂ → Mem) (rank₂ : S₂ → Nat) (init₂ : Mem → S₂)
    (b : Ptr) (lo1 len1 lo2 len2 : Nat → BitVec 64) (value : BitVec 64 → BitVec 8)
    (count₁ : E₁ → Nat) (count₂ : E₂ → Nat)
    (s₀ : S₁) (hinit₁ : inv₁ s₀) (hrank₁0 : rank₁ s₀ = 0)
    (hinit₂ : ∀ m, inv₂ (init₂ m) ∧ rank₂ (init₂ m) = 0 ∧ mem₂ (init₂ m) = m)
    (hind₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') → inv₁ s')
    (hrank₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      rank₁ s' = rank₁ s + 1)
    (hwithin₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      Frame (Tile b (lo1 (rank₁ s)) (len1 (rank₁ s))) (mem₁ s) (mem₁ s'))
    (hvalue₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      ∀ k < (len1 (rank₁ s)).toNat,
        (mem₁ s').byte b.obj (b.off + lo1 (rank₁ s) + BitVec.ofNat 64 k) =
          value (lo1 (rank₁ s) + BitVec.ofNat 64 k))
    (hclean₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      ∀ o k, Tile b (lo1 (rank₁ s)) (len1 (rank₁ s)) o k → (mem₁ s').piece o k = none)
    (hexit₁ : ∀ v t s e t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.exit e, t') →
      emem₁ e = mem₁ s ∧ rank₁ s = count₁ e)
    (hind₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') → inv₂ s')
    (hrank₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      rank₂ s' = rank₂ s + 1)
    (hwithin₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      Frame (Tile b (lo2 (rank₂ s)) (len2 (rank₂ s))) (mem₂ s) (mem₂ s'))
    (hvalue₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      ∀ k < (len2 (rank₂ s)).toNat,
        (mem₂ s').byte b.obj (b.off + lo2 (rank₂ s) + BitVec.ofNat 64 k) =
          value (lo2 (rank₂ s) + BitVec.ofNat 64 k))
    (hclean₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      ∀ o k, Tile b (lo2 (rank₂ s)) (len2 (rank₂ s)) o k → (mem₂ s').piece o k = none)
    (hexit₂ : ∀ v t s e t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.exit e, t') →
      emem₂ e = mem₂ s ∧ rank₂ s = count₂ e)
    (fuel₁ fuel₂ : Nat) (o : Oracle) (t : ObjTable) (e : E₂) (t' : ObjTable)
    (h : (do
        let e₁ ← Sea.loop fuel₁ body₁ x₁ s₀
        Sea.loop fuel₂ body₂ x₂ (init₂ (emem₁ e₁))).run' o t = .ok (e, t')) :
    ∃ e₁ t₁, (Sea.loop fuel₁ body₁ x₁ s₀).run' o t = .ok (e₁, t₁) ∧
      ((∀ r < count₁ e₁, lo2 r = lo1 r + len1 r ∧ (lo1 r).toNat + (len1 r).toNat < 2 ^ 64 ∧
        lo1 (r + 1) = lo2 r + len2 r ∧ (lo2 r).toNat + (len2 r).toNat < 2 ^ 64) →
        count₂ e = count₁ e₁ →
        emem₂ e = Total.boxSet (mem₁ s₀) (b.add (lo1 0)) (lo1 (count₁ e₁) - lo1 0) false
          (fun j => value (lo1 0 + j))) := by
  let paint : ObjId → BitVec 64 → BitVec 8 := fun _ k => value (k - b.off)
  rw [run'_bind] at h
  cases h₁ : (Sea.loop fuel₁ body₁ x₁ s₀).run' o t with
  | error e' => rw [h₁] at h; cases h
  | ok p =>
    obtain ⟨e₁, t₁⟩ := p
    rw [h₁] at h
    refine ⟨e₁, t₁, rfl, fun hadj hc => ?_⟩
    have p1 := painted_loop_count body₁ x₁ inv₁ mem₁ emem₁ rank₁
      (fun r => Tile b (lo1 r) (len1 r)) paint count₁ (mem₁ s₀) (fun _ _ => False)
      hind₁ hrank₁ hwithin₁
      (fun v t s s' t' hs hb => tile_painted b _ _ value _ (hvalue₁ v t s s' t' hs hb)
        (hclean₁ v t s s' t' hs hb))
      hexit₁ fuel₁ s₀ o t e₁ t₁ hinit₁ hrank₁0 (Painted.empty paint _) h₁
    obtain ⟨hi2, hr2, hm2⟩ := hinit₂ (emem₁ e₁)
    have p2 := painted_loop_count body₂ x₂ inv₂ mem₂ emem₂ rank₂
      (fun r => Tile b (lo2 r) (len2 r)) paint count₂ (mem₁ s₀) _
      hind₂ hrank₂ hwithin₂
      (fun v t s s' t' hs hb => tile_painted b _ _ value _ (hvalue₂ v t s s' t' hs hb)
        (hclean₂ v t s s' t' hs hb))
      hexit₂ fuel₂ (init₂ (emem₁ e₁)) o t₁ e t' hi2 hr2 (by rw [hm2]; exact p1) h
    rw [hc] at p2
    obtain ⟨hle, hu⟩ := tiles2_union b lo1 len1 lo2 len2 (count₁ e₁) hadj
    have p3 := p2.congr (U' := TileN b (lo1 0) ((lo1 (count₁ e₁)).toNat - (lo1 0).toNat)) (by
      intro o' k
      rw [← hu]
      constructor
      · rintro ((hf | ⟨r, hr, hw⟩) | ⟨r, hr, hw⟩)
        · exact hf.elim
        · exact ⟨r, hr, .inl hw⟩
        · exact ⟨r, hr, .inr hw⟩
      · rintro ⟨r, hr, hw | hw⟩
        · exact .inl (.inr ⟨r, hr, hw⟩)
        · exact .inr ⟨r, hr, hw⟩)
    rw [painted_range_eq value _ _ b (lo1 0) _ p3]
    have hsub : (lo1 (count₁ e₁) - lo1 0).toNat = (lo1 (count₁ e₁)).toNat - (lo1 0).toNat :=
      BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hle)
    simp [Total.boxSet, Sea.boxSetCells_zero, hsub]

/-- **The effect of two loops with interleaved tiles, with trip counts
read at the exits.** As `two_loop_effect`, but loop `j` exits at
`rank = countj e` for the exit `e` it takes, a count that may depend on
the exit's values. The conclusion is stated for any exit `e₁` and
time `t₁` at which the first loop of the run stops, so a consumer
applies it to its own split run: if the tiles are interleaved and
adjacent for `r < count₁ e₁` and the second loop's count at its exit
equals `count₁ e₁` (a check after the second loop, on this pair of
exits), the second loop ends with the memory that an untracked
`sea.box.set` writes over the range from `lo1 0` to `lo1 (count₁ e₁)`. Counts are numbers; a
64-bit trip count `trips` is `count e = (trips e).toNat`, and an equality
of the 64-bit counts gives the one of the numbers. -/
theorem two_loop_effect_count
    (body₁ : X₁ → S₁ → Sea (LoopStep S₁ E₁)) (x₁ : X₁) (inv₁ : S₁ → Prop) (mem₁ : S₁ → Mem)
    (emem₁ : E₁ → Mem) (rank₁ : S₁ → Nat)
    (body₂ : X₂ → S₂ → Sea (LoopStep S₂ E₂)) (x₂ : X₂) (inv₂ : S₂ → Prop) (mem₂ : S₂ → Mem)
    (emem₂ : E₂ → Mem) (rank₂ : S₂ → Nat) (init₂ : Mem → S₂)
    (b : Ptr) (lo1 len1 lo2 len2 : Nat → BitVec 64) (value : BitVec 64 → BitVec 8)
    (count₁ : E₁ → Nat) (count₂ : E₂ → Nat)
    (s₀ : S₁) (hinit₁ : inv₁ s₀) (hrank₁0 : rank₁ s₀ = 0)
    (hinit₂ : ∀ m, inv₂ (init₂ m) ∧ rank₂ (init₂ m) = 0 ∧ mem₂ (init₂ m) = m)
    (hind₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') → inv₁ s')
    (hrank₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      rank₁ s' = rank₁ s + 1)
    (hwithin₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      Frame (Tile b (lo1 (rank₁ s)) (len1 (rank₁ s))) (mem₁ s) (mem₁ s'))
    (hvalue₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      ∀ k < (len1 (rank₁ s)).toNat,
        (mem₁ s').byte b.obj (b.off + lo1 (rank₁ s) + BitVec.ofNat 64 k) =
          value (lo1 (rank₁ s) + BitVec.ofNat 64 k))
    (hclean₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      ∀ o k, Tile b (lo1 (rank₁ s)) (len1 (rank₁ s)) o k → (mem₁ s').piece o k = none)
    (hexit₁ : ∀ v t s e t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.exit e, t') →
      emem₁ e = mem₁ s ∧ rank₁ s = count₁ e)
    (hind₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') → inv₂ s')
    (hrank₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      rank₂ s' = rank₂ s + 1)
    (hwithin₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      Frame (Tile b (lo2 (rank₂ s)) (len2 (rank₂ s))) (mem₂ s) (mem₂ s'))
    (hvalue₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      ∀ k < (len2 (rank₂ s)).toNat,
        (mem₂ s').byte b.obj (b.off + lo2 (rank₂ s) + BitVec.ofNat 64 k) =
          value (lo2 (rank₂ s) + BitVec.ofNat 64 k))
    (hclean₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      ∀ o k, Tile b (lo2 (rank₂ s)) (len2 (rank₂ s)) o k → (mem₂ s').piece o k = none)
    (hexit₂ : ∀ v t s e t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.exit e, t') →
      emem₂ e = mem₂ s ∧ rank₂ s = count₂ e)
    (fuel₁ fuel₂ : Nat) (o : Oracle) (t : ObjTable) (e : E₂) (t' : ObjTable)
    (h : (do
        let e₁ ← Sea.loop fuel₁ body₁ x₁ s₀
        Sea.loop fuel₂ body₂ x₂ (init₂ (emem₁ e₁))).run' o t = .ok (e, t')) :
    ∀ e₁ t₁, (Sea.loop fuel₁ body₁ x₁ s₀).run' o t = .ok (e₁, t₁) →
      (∀ r < count₁ e₁, lo2 r = lo1 r + len1 r ∧ (lo1 r).toNat + (len1 r).toNat < 2 ^ 64 ∧
        lo1 (r + 1) = lo2 r + len2 r ∧ (lo2 r).toNat + (len2 r).toNat < 2 ^ 64) →
      count₂ e = count₁ e₁ →
      emem₂ e = Total.boxSet (mem₁ s₀) (b.add (lo1 0)) (lo1 (count₁ e₁) - lo1 0) false
        (fun j => value (lo1 0 + j)) := by
  intro e₁ t₁ h₁ hadj hc
  obtain ⟨e₁', t₁', h₁', hr⟩ := two_loop_effect_count_aux body₁ x₁ inv₁ mem₁ emem₁ rank₁ body₂ x₂
    inv₂ mem₂ emem₂ rank₂ init₂ b lo1 len1 lo2 len2 value count₁ count₂ s₀ hinit₁ hrank₁0
    hinit₂ hind₁ hrank₁ hwithin₁ hvalue₁ hclean₁ hexit₁ hind₂ hrank₂ hwithin₂ hvalue₂ hclean₂
    hexit₂ fuel₁ fuel₂ o t e t' h
  rw [h₁] at h₁'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h₁')
  exact hr hadj hc

/-- **The effect of two loops with interleaved tiles.** Two loops in
sequence, the second started from the first's exit memory, each with
exact iteration numbers `rank`, iteration `r` of loop `j` changing only
the tile `Tile b (loj r) (lenj r)` and leaving it holding `value` of
the offset with no pointer piece, both exiting at `rank = T` with the
memory unchanged, and the tiles interleaved and adjacent for `r < T`
(`tiles2_union`): the second loop ends with the memory that
an untracked `sea.box.set` writes over the whole range from `lo1 0` to `lo1 T`. No
disjointness premise: a cell written twice holds `value` either way.
The fixed count of `two_loop_effect_count`. -/
theorem two_loop_effect
    (body₁ : X₁ → S₁ → Sea (LoopStep S₁ E₁)) (x₁ : X₁) (inv₁ : S₁ → Prop) (mem₁ : S₁ → Mem)
    (emem₁ : E₁ → Mem) (rank₁ : S₁ → Nat)
    (body₂ : X₂ → S₂ → Sea (LoopStep S₂ E₂)) (x₂ : X₂) (inv₂ : S₂ → Prop) (mem₂ : S₂ → Mem)
    (emem₂ : E₂ → Mem) (rank₂ : S₂ → Nat) (init₂ : Mem → S₂)
    (b : Ptr) (lo1 len1 lo2 len2 : Nat → BitVec 64) (value : BitVec 64 → BitVec 8) (T : Nat)
    (s₀ : S₁) (hinit₁ : inv₁ s₀) (hrank₁0 : rank₁ s₀ = 0)
    (hinit₂ : ∀ m, inv₂ (init₂ m) ∧ rank₂ (init₂ m) = 0 ∧ mem₂ (init₂ m) = m)
    (hind₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') → inv₁ s')
    (hrank₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      rank₁ s' = rank₁ s + 1)
    (hwithin₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      Frame (Tile b (lo1 (rank₁ s)) (len1 (rank₁ s))) (mem₁ s) (mem₁ s'))
    (hvalue₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      ∀ k < (len1 (rank₁ s)).toNat,
        (mem₁ s').byte b.obj (b.off + lo1 (rank₁ s) + BitVec.ofNat 64 k) =
          value (lo1 (rank₁ s) + BitVec.ofNat 64 k))
    (hclean₁ : ∀ v t s s' t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.next s', t') →
      ∀ o k, Tile b (lo1 (rank₁ s)) (len1 (rank₁ s)) o k → (mem₁ s').piece o k = none)
    (hexit₁ : ∀ v t s e t', inv₁ s → (body₁ x₁ s).run' v t = .ok (.exit e, t') →
      emem₁ e = mem₁ s ∧ rank₁ s = T)
    (hind₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') → inv₂ s')
    (hrank₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      rank₂ s' = rank₂ s + 1)
    (hwithin₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      Frame (Tile b (lo2 (rank₂ s)) (len2 (rank₂ s))) (mem₂ s) (mem₂ s'))
    (hvalue₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      ∀ k < (len2 (rank₂ s)).toNat,
        (mem₂ s').byte b.obj (b.off + lo2 (rank₂ s) + BitVec.ofNat 64 k) =
          value (lo2 (rank₂ s) + BitVec.ofNat 64 k))
    (hclean₂ : ∀ v t s s' t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.next s', t') →
      ∀ o k, Tile b (lo2 (rank₂ s)) (len2 (rank₂ s)) o k → (mem₂ s').piece o k = none)
    (hexit₂ : ∀ v t s e t', inv₂ s → (body₂ x₂ s).run' v t = .ok (.exit e, t') →
      emem₂ e = mem₂ s ∧ rank₂ s = T)
    (hadj : ∀ r < T, lo2 r = lo1 r + len1 r ∧ (lo1 r).toNat + (len1 r).toNat < 2 ^ 64 ∧
      lo1 (r + 1) = lo2 r + len2 r ∧ (lo2 r).toNat + (len2 r).toNat < 2 ^ 64)
    (fuel₁ fuel₂ : Nat) (o : Oracle) (t : ObjTable) (e : E₂) (t' : ObjTable)
    (h : (do
        let e₁ ← Sea.loop fuel₁ body₁ x₁ s₀
        Sea.loop fuel₂ body₂ x₂ (init₂ (emem₁ e₁))).run' o t = .ok (e, t')) :
    emem₂ e = Total.boxSet (mem₁ s₀) (b.add (lo1 0)) (lo1 T - lo1 0) false
      (fun j => value (lo1 0 + j)) := by
  obtain ⟨_, _, _, hc⟩ := two_loop_effect_count_aux body₁ x₁ inv₁ mem₁ emem₁ rank₁ body₂ x₂ inv₂
    mem₂
    emem₂ rank₂ init₂ b lo1 len1 lo2 len2 value (fun _ => T) (fun _ => T) s₀ hinit₁ hrank₁0
    hinit₂ hind₁ hrank₁ hwithin₁ hvalue₁ hclean₁ hexit₁ hind₂ hrank₂ hwithin₂ hvalue₂ hclean₂
    hexit₂ fuel₁ fuel₂ o t e t' h
  exact hc hadj rfl

/-- A tile of base `b₂` is a tile of base `b` with the offset `b₂.off - b.off` added. -/
theorem tile_rebase (b b₂ : Ptr) (lo len : BitVec 64) (hobj : b₂.obj = b.obj) (o : ObjId)
    (k : BitVec 64) : Tile b₂ lo len o k ↔ Tile b (b₂.off - b.off + lo) len o k := by
  have : k - (b₂.off + lo) = k - (b.off + (b₂.off - b.off + lo)) := by bv_omega
  simp only [Tile, hobj, this]

end Two

/-! ## Distinct writes in one iteration -/

section Distinct

/-- Two updates, a pointer and a length each, write no common cell:
different objects, or disjoint ranges of offsets. -/
def DisjointUpd (u w : Ptr × BitVec 64) : Prop :=
  u.1.obj ≠ w.1.obj ∨ Mem.Disjoint u.1 u.2.toNat w.1 w.2.toNat

/-- The ghost check of `distinct` over the updates `us` of one
iteration, in order: before an update `(p, len)`, assert that no cell of
its range is marked in the shadow ghost `D`
(`box.all (t) = (0) to (len) { load D[ptr.add(p, t)] == 0 }`, cut after
`fuel` indices), then mark them (`memset D[p], 1, len`). The ghost starts
unmarked in each iteration. -/
def distinctGhost (site fuel : Nat) : KMem 8 → List (Ptr × BitVec 64) → Sea Unit
  | _, [] => pure ()
  | D, (p, len) :: us => do
    let ok ← Sea.boxAll1 fuel 0 1 len (fun t => do
      let v ← Sea.kload 1 D (.shadow (p.add t))
      pure (v == 0))
    Sea.check site ok
    let D' ← Sea.kmemset D (.shadow p) 1 len.toNat
    distinctGhost site fuel D' us

/-- The cell `(o, y)` of the ghost is in the range of an update of `us`
(offsets as numbers, as the shadow memory keys them). -/
def Covered (us : List (Ptr × BitVec 64)) (o : ObjId) (y : Nat) : Prop :=
  ∃ u ∈ us, o = u.1.obj ∧ u.1.off.toNat ≤ y ∧ y < u.1.off.toNat + u.2.toNat

private theorem boxTrips_zero_one (len : BitVec 64) : Sea.boxTrips 0 1 len = len.toNat := by
  unfold Sea.boxTrips
  split
  · rename_i h; simp [BitVec.ule] at h; omega
  · rename_i h
    simp [BitVec.ule] at h
    rw [show (len - 0 - 1).toNat = len.toNat - 1 by bv_omega,
      show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
    omega

private theorem ghost_check (D : KMem 8) (p : Ptr) (len : BitVec 64) (fuel : Nat)
    (hfuel : len.toNat ≤ fuel) (o : Oracle) (t : ObjTable) :
    (Sea.boxAll1 fuel 0 1 len (fun t => do
      let v ← Sea.kload 1 D (.shadow (p.add t))
      pure (v == 0))).run' o t =
      .ok (decide (∀ j < len.toNat,
        (D.read p.obj (p.off + BitVec.ofNat 64 j).toNat 1 == 0) = true), t) := by
  have hb : (fun t => (do
      let v ← Sea.kload 1 D (.shadow (p.add t))
      pure (v == 0) : Sea Bool)) =
      fun t => pure (D.read p.obj (p.off + t).toNat 1 == 0) := by
    funext t' o' t''
    rfl
  rw [hb, boxAll1_pure _ _ _ _ o t fuel (by rw [boxTrips_zero_one]; exact hfuel),
    boxTrips_zero_one]
  simp [Sea.boxIndex]

/-- The ghost marks exactly the covered cells. -/
def Marks (D : KMem 8) (prev : List (Ptr × BitVec 64)) : Prop :=
  ∀ o y, D.cell o y = 0 ↔ ¬ Covered prev o y

private theorem cell_ghost_memset (D : KMem 8) (p : Ptr) (L : Nat) (o' : ObjId) (y : Nat) :
    (KTotal.memset D (.shadow p) 1 L).cell o' y =
      if L = 0 then D.cell o' y
      else if o' = p.obj ∧ p.off.toNat ≤ y ∧ y < p.off.toNat + L then 1 else D.cell o' y := by
  unfold KTotal.memset
  split
  · rfl
  · simp only [KMem.fill, KMem.inCells, KAddr.obj, KAddr.off, Bool.and_eq_true, and_assoc]
    by_cases hc : o' = p.obj ∧ p.off.toNat ≤ y ∧ y < p.off.toNat + L
    · rw [ite_eq_left_of_eq_true _ _
        (eq_true ⟨decide_eq_true hc.1, decide_eq_true hc.2.1, decide_eq_true hc.2.2⟩),
        ite_eq_left_of_eq_true _ _ (eq_true hc)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hc
          ⟨of_decide_eq_true h'.1, of_decide_eq_true h'.2.1, of_decide_eq_true h'.2.2⟩)),
        ite_eq_right_of_eq_false _ _ (eq_false hc)]

private theorem ghost_aux (site fuel : Nat) (o : Oracle) :
    ∀ (us prev : List (Ptr × BitVec 64)) (D : KMem 8) (t t' : ObjTable),
      (∀ u ∈ us, u.1.off.toNat + u.2.toNat ≤ 2 ^ 64 ∧ u.2.toNat ≤ fuel) →
      (∀ w ∈ prev, w.1.off.toNat + w.2.toNat ≤ 2 ^ 64) →
      Marks D prev → (distinctGhost site fuel D us).run' o t = .ok ((), t') →
      us.Pairwise DisjointUpd ∧ ∀ u ∈ us, ∀ w ∈ prev, DisjointUpd w u := by
  intro us
  induction us with
  | nil => intro _ _ _ _ _ _ _ _; exact ⟨.nil, fun _ h => by cases h⟩
  | cons u us ih =>
    obtain ⟨p, len⟩ := u
    intro prev D t t' hus hprev hmarks h
    obtain ⟨hnw, hf⟩ := hus (p, len) (by simp)
    simp only at hnw hf
    simp only [distinctGhost, run'_bind, ghost_check D p len fuel hf] at h
    by_cases hall : ∀ j < len.toNat, (D.read p.obj (p.off + BitVec.ofNat 64 j).toNat 1 == 0) = true
    · have hd := decide_eq_true hall
      simp only [run'_check, hd, ↓reduceIte] at h
      -- the new range is uncovered
      have hfree : ∀ y, p.off.toNat ≤ y → y < p.off.toNat + len.toNat → ¬ Covered prev p.obj y := by
        intro y h1 h2
        have hj := hall (y - p.off.toNat) (by omega)
        have hoff : (p.off + BitVec.ofNat 64 (y - p.off.toNat)).toNat = y := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (a := y - p.off.toNat) (by omega),
            Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hoff] at hj
        simp only [KMem.read, beq_iff_eq] at hj
        apply (hmarks p.obj y).mp
        have h0 : (0#0 ++ D.cell p.obj y : BitVec (8 * 1)) = 0 := hj
        have := congrArg BitVec.toNat h0
        simp only [BitVec.zero_width_append, BitVec.toNat_cast] at this
        exact BitVec.eq_of_toNat_eq (by simpa using this)
      have hdisj : ∀ w ∈ prev, DisjointUpd w (p, len) := by
        intro w hw
        by_cases ho : w.1.obj = p.obj
        · right
          by_cases h0 : w.2.toNat = 0 ∨ len.toNat = 0
          · intro i hi j hj; simp only at hj; omega
          apply Mem.disjoint_of_toNat _ _ _ _ (hprev w hw) hnw
          by_cases hc : w.1.off.toNat + w.2.toNat ≤ p.off.toNat ∨
              p.off.toNat + len.toNat ≤ w.1.off.toNat
          · exact hc
          · exfalso
            rcases Nat.lt_or_ge p.off.toNat w.1.off.toNat with hlt | hge
            · exact hfree w.1.off.toNat (by omega) (by omega)
                ⟨w, hw, ho.symm, Nat.le_refl _, by omega⟩
            · exact hfree p.off.toNat (Nat.le_refl _) (by omega) ⟨w, hw, ho.symm, hge, by omega⟩
        · exact .inl ho
      -- the kmemset
      have hk : (Sea.kmemset D (.shadow p) 1 len.toNat).run' o t =
          (KGuard.memset t (.shadow p) len.toNat).map
            fun _ => (KTotal.memset D (.shadow p) 1 len.toNat, t) := rfl
      rw [hk] at h
      cases hg : KGuard.memset t (.shadow p) len.toNat with
      | error e => rw [hg] at h; cases h
      | ok u =>
        rw [hg] at h
        simp only [Except.map] at h
        have hm' : Marks (KTotal.memset D (.shadow p) 1 len.toNat) (prev ++ [(p, len)]) := by
          intro o' y
          rw [cell_ghost_memset]
          have hcov : Covered (prev ++ [(p, len)]) o' y ↔ Covered prev o' y ∨
              (o' = p.obj ∧ p.off.toNat ≤ y ∧ y < p.off.toNat + len.toNat) := by
            constructor
            · rintro ⟨w, hw, h'⟩
              rcases List.mem_append.mp hw with hw | hw
              · exact .inl ⟨w, hw, h'⟩
              · simp only [List.mem_singleton] at hw; subst hw; exact .inr h'
            · rintro (⟨w, hw, h'⟩ | h')
              · exact ⟨w, List.mem_append_left _ hw, h'⟩
              · exact ⟨(p, len), by simp, h'⟩
          rw [hcov]
          by_cases hin : o' = p.obj ∧ p.off.toNat ≤ y ∧ y < p.off.toNat + len.toNat
          · have hl : len.toNat ≠ 0 := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hl),
              ite_eq_left_of_eq_true _ _ (eq_true hin)]
            exact ⟨fun h0 => absurd h0 (by decide), fun hn => absurd (.inr hin) hn⟩
          · have : (if len.toNat = 0 then D.cell o' y
                else if o' = p.obj ∧ p.off.toNat ≤ y ∧ y < p.off.toNat + len.toNat then 1
                else D.cell o' y) = D.cell o' y := by
              rw [ite_eq_right_of_eq_false _ _ (eq_false hin), ite_self]
            rw [this, hmarks o' y]
            constructor
            · intro hn hc; rcases hc with hc | hc
              · exact hn hc
              · exact hin hc
            · intro hn hc; exact hn (.inl hc)
        obtain ⟨hpw, hpr⟩ := ih (prev ++ [(p, len)]) _ t t'
          (fun u hu => hus u (by simp [hu])) (by
            intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact hprev w hw
            · simp only [List.mem_singleton] at hw; subst hw; exact hnw) hm' h
        refine ⟨List.Pairwise.cons (fun w hw => ?_) hpw, fun w hw w' hw' => ?_⟩
        · exact hpr w hw (p, len) (by simp)
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact hdisj w' hw'
          · exact hpr w hw w' (List.mem_append_left _ hw')
    · have hd := decide_eq_false hall
      simp only [run'_check, hd, Bool.false_eq_true, ↓reduceIte] at h
      cases h

/-- **Distinct.** If the ghost check of one iteration's updates runs to
its end from an unmarked ghost, the updates write pairwise disjoint
cells, when no update's range wraps past offset 2^64 and the box of each
check has fuel for its indices. -/
theorem distinct_of_ghost (site fuel : Nat) (us : List (Ptr × BitVec 64)) (o : Oracle)
    (t t' : ObjTable) (hus : ∀ u ∈ us, u.1.off.toNat + u.2.toNat ≤ 2 ^ 64 ∧ u.2.toNat ≤ fuel)
    (h : (distinctGhost site fuel (KMem.const 0) us).run' o t = .ok ((), t')) :
    us.Pairwise DisjointUpd :=
  (ghost_aux site fuel o us [] _ t t' hus (fun _ h => by cases h)
    (fun _ _ => ⟨fun _ ⟨_, h, _⟩ => (by cases h), fun _ => rfl⟩) h).1

/-- Two shadow updates, a pointer and a length each, write no common
cell: different objects, or no common offset, offsets being the numbers
a shadow access reaches (`p.off.toNat + i`, without wrap). -/
def ShadowDisjointUpd (u w : Ptr × BitVec 64) : Prop :=
  u.1.obj ≠ w.1.obj ∨ ∀ i < u.2.toNat, ∀ j < w.2.toNat, u.1.off.toNat + i ≠ w.1.off.toNat + j

private theorem ghost_aux_shadow (site fuel : Nat) (o : Oracle) :
    ∀ (us prev : List (Ptr × BitVec 64)) (D : KMem 8) (t t' : ObjTable),
      (∀ u ∈ us, u.2.toNat ≤ fuel) →
      Marks D prev → (distinctGhost site fuel D us).run' o t = .ok ((), t') →
      us.Pairwise ShadowDisjointUpd ∧ ∀ u ∈ us, ∀ w ∈ prev, ShadowDisjointUpd w u := by
  intro us
  induction us with
  | nil => intro _ _ _ _ _ _ _; exact ⟨.nil, fun _ h => by cases h⟩
  | cons u us ih =>
    obtain ⟨p, len⟩ := u
    intro prev D t t' hus hmarks h
    have hf := hus (p, len) (by simp)
    simp only at hf
    simp only [distinctGhost, run'_bind, ghost_check D p len fuel hf] at h
    by_cases hall : ∀ j < len.toNat, (D.read p.obj (p.off + BitVec.ofNat 64 j).toNat 1 == 0) = true
    · have hd := decide_eq_true hall
      simp only [run'_check, hd, ↓reduceIte] at h
      -- a cell of the new range below offset 2^64 is uncovered
      have hfree : ∀ y, p.off.toNat ≤ y → y < p.off.toNat + len.toNat → y < 2 ^ 64 →
          ¬ Covered prev p.obj y := by
        intro y h1 h2 h3
        have hj := hall (y - p.off.toNat) (by omega)
        have hoff : (p.off + BitVec.ofNat 64 (y - p.off.toNat)).toNat = y := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (a := y - p.off.toNat) (by omega),
            Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hoff] at hj
        simp only [KMem.read, beq_iff_eq] at hj
        apply (hmarks p.obj y).mp
        have h0 : (0#0 ++ D.cell p.obj y : BitVec (8 * 1)) = 0 := hj
        have := congrArg BitVec.toNat h0
        simp only [BitVec.zero_width_append, BitVec.toNat_cast] at this
        exact BitVec.eq_of_toNat_eq (by simpa using this)
      -- an overlap has a common cell at the larger start, below 2^64
      have hdisj : ∀ w ∈ prev, ShadowDisjointUpd w (p, len) := by
        intro w hw
        by_cases ho : w.1.obj = p.obj
        · right
          intro i hi j hj heq
          simp only at hj heq
          have hw64 := w.1.off.isLt
          have hp64 := p.off.isLt
          by_cases hle : w.1.off.toNat ≤ p.off.toNat
          · exact hfree p.off.toNat (Nat.le_refl _) (by omega) hp64
              ⟨w, hw, ho.symm, hle, by omega⟩
          · exact hfree w.1.off.toNat (by omega) (by omega) hw64
              ⟨w, hw, ho.symm, Nat.le_refl _, by omega⟩
        · exact .inl ho
      -- the kmemset
      have hk : (Sea.kmemset D (.shadow p) 1 len.toNat).run' o t =
          (KGuard.memset t (.shadow p) len.toNat).map
            fun _ => (KTotal.memset D (.shadow p) 1 len.toNat, t) := rfl
      rw [hk] at h
      cases hg : KGuard.memset t (.shadow p) len.toNat with
      | error e => rw [hg] at h; cases h
      | ok u =>
        rw [hg] at h
        simp only [Except.map] at h
        have hm' : Marks (KTotal.memset D (.shadow p) 1 len.toNat) (prev ++ [(p, len)]) := by
          intro o' y
          rw [cell_ghost_memset]
          have hcov : Covered (prev ++ [(p, len)]) o' y ↔ Covered prev o' y ∨
              (o' = p.obj ∧ p.off.toNat ≤ y ∧ y < p.off.toNat + len.toNat) := by
            constructor
            · rintro ⟨w, hw, h'⟩
              rcases List.mem_append.mp hw with hw | hw
              · exact .inl ⟨w, hw, h'⟩
              · simp only [List.mem_singleton] at hw; subst hw; exact .inr h'
            · rintro (⟨w, hw, h'⟩ | h')
              · exact ⟨w, List.mem_append_left _ hw, h'⟩
              · exact ⟨(p, len), by simp, h'⟩
          rw [hcov]
          by_cases hin : o' = p.obj ∧ p.off.toNat ≤ y ∧ y < p.off.toNat + len.toNat
          · have hl : len.toNat ≠ 0 := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hl),
              ite_eq_left_of_eq_true _ _ (eq_true hin)]
            exact ⟨fun h0 => absurd h0 (by decide), fun hn => absurd (.inr hin) hn⟩
          · have : (if len.toNat = 0 then D.cell o' y
                else if o' = p.obj ∧ p.off.toNat ≤ y ∧ y < p.off.toNat + len.toNat then 1
                else D.cell o' y) = D.cell o' y := by
              rw [ite_eq_right_of_eq_false _ _ (eq_false hin), ite_self]
            rw [this, hmarks o' y]
            constructor
            · intro hn hc; rcases hc with hc | hc
              · exact hn hc
              · exact hin hc
            · intro hn hc; exact hn (.inl hc)
        obtain ⟨hpw, hpr⟩ := ih (prev ++ [(p, len)]) _ t t'
          (fun u hu => hus u (by simp [hu])) hm' h
        refine ⟨List.Pairwise.cons (fun w hw => ?_) hpw, fun w hw w' hw' => ?_⟩
        · exact hpr w hw (p, len) (by simp)
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact hdisj w' hw'
          · exact hpr w hw w' (List.mem_append_left _ hw')
    · have hd := decide_eq_false hall
      simp only [run'_check, hd, Bool.false_eq_true, ↓reduceIte] at h
      cases h

/-- **Distinct, for shadow updates.** If the ghost check of one
iteration's updates runs to its end from an unmarked ghost, the updates,
read as shadow accesses, write pairwise disjoint cells, when the box of
each check has fuel for its indices. No no-wrap premise: two ranges that
share a cell share the larger of their starts, a cell below 2^64 that
the later check reads at its own offset. -/
theorem distinct_of_ghost_shadow (site fuel : Nat) (us : List (Ptr × BitVec 64))
    (o : Oracle) (t t' : ObjTable) (hus : ∀ u ∈ us, u.2.toNat ≤ fuel)
    (h : (distinctGhost site fuel (KMem.const 0) us).run' o t = .ok ((), t')) :
    us.Pairwise ShadowDisjointUpd :=
  (ghost_aux_shadow site fuel o us [] _ t t' hus
    (fun _ _ => ⟨fun _ ⟨_, h, _⟩ => (by cases h), fun _ => rfl⟩) h).1

end Distinct

/-! ## Memories whose cells can be set freely

The `hfree` premise of `allCells_complete`, for the views a
`sea.box.all` body reads. -/

section Free

/-- The cells of a `KMem` can be set freely. -/
theorem kmem_cell_free {c : Nat} (g : ObjId × Nat → BitVec c) :
    ∃ m' : KMem c, ∀ a, m'.cell a.1 a.2 = g a :=
  ⟨⟨fun o y => g (o, y)⟩, fun _ => rfl⟩

/-- Division of an entry index: `(w i + r) / w = i` for `r < w`. -/
theorem entry_div (w i r : Nat) (hr : r < w) : (w * i + r) / w = i := by
  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr]
  omega

/-- Remainder of an entry offset: `(w i + r) % w = r` for `r < w`. -/
theorem entry_mod (w i r : Nat) (hr : r < w) : (w * i + r) % w = r := by
  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- The entries of `w` cells of a `KMem`, entry `(o, i)` at offset
`x0 + w i` of `o`, can be set freely, keeping the cells below `x0`.
Offsets are numbers, so entries never wrap. -/
theorem kmem_entry_free {c : Nat} (w x0 : Nat) (m : KMem c)
    (g : ObjId × Nat → BitVec (c * w)) :
    ∃ m' : KMem c, (∀ a, m'.read a.1 (x0 + w * a.2) w = g a) ∧
      ∀ o y, y < x0 → m'.cell o y = m.cell o y := by
  refine ⟨⟨fun o y => if x0 ≤ y then
      (g (o, (y - x0) / w)).extractLsb' (c * ((y - x0) % w)) c else m.cell o y⟩, ?_, ?_⟩
  · intro ⟨o, i⟩
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp at hj
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [KMem.getLsbD_read _ _ _ _ _ hc hj]
    have hjc : j / c < w := by
      rw [Nat.div_lt_iff_lt_mul hc]; rwa [Nat.mul_comm] at hj
    have h1 : x0 ≤ x0 + w * i + j / c := by rw [Nat.add_assoc]; exact Nat.le_add_right _ _
    have h2 : x0 + w * i + j / c - x0 = w * i + j / c := by
      rw [Nat.add_assoc]; exact Nat.add_sub_cancel_left _ _
    simp only [h1, ↓reduceIte, h2, entry_div w i _ hjc,
      entry_mod w i _ hjc, BitVec.getLsbD_extractLsb', Nat.mod_lt _ hc, decide_true,
      Bool.true_and]
    congr 1
    have := Nat.div_add_mod j c
    rw [Nat.mul_comm] at this ⊢
    omega
  · intro o y hy
    simp only [show ¬ x0 ≤ y by omega, ↓reduceIte]

/-- What a `w`-byte load at `q` gives when its cells are in bounds: the
bytes, or nothing (a `limit` error) when a cell holds a piece of a
pointer other than null. -/
def loadView (w : Nat) (m : Mem) (q : Ptr) : Option (BitVec (8 * w)) :=
  if m.bitsOnly q w then some (m.readBytes q w) else none

/-- A load whose cells pass their check gives `loadView`: the bytes, or `limit`. -/
theorem load_loadView (w : Nat) (m : Mem) (q : Ptr) (o : Oracle) (t : ObjTable)
    (h : checkCells t q w = .ok ()) :
    (Sea.load w m q).run' o t =
      match loadView w m q with
      | some v => .ok (v, t)
      | none => .error .limit := by
  show (match checkCells t q w with
    | .ok () =>
      if m.bitsOnly q w then Except.ok (m.readBytes q w, t) else Except.error Outcome.limit
    | .error e => Except.error e : Except Outcome (BitVec (8 * w) × ObjTable)) = _
  rw [h, loadView]
  cases m.bitsOnly q w <;> rfl

/-- A load's check passes at `q` exactly when each of its `n` cells holds bits. -/
theorem bitsOnly_iff (m : Mem) (q : Ptr) (n : Nat) :
    m.bitsOnly q n = true ↔ ∀ j < n, m.bitsCell (q.add (BitVec.ofNat 64 j)) = true := by
  induction n generalizing q with
  | zero => simp [Mem.bitsOnly]
  | succ n ih =>
    simp only [Mem.bitsOnly, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, h⟩ j hj
      rcases j with _ | j
      · simpa [Ptr.add] using h0
      · have := h j (by omega)
        simpa only [Ptr.add, Mem.bitsCell, off_add_one_add] using this
    · intro h
      refine ⟨by simpa [Ptr.add] using h 0 (by omega), fun j hj => ?_⟩
      have := h (j + 1) (by omega)
      simpa only [Ptr.add, Mem.bitsCell, off_add_one_add] using this

private theorem entry_off (a : BitVec 64) (x y : Nat) (h : x + y < 2 ^ 64) :
    (a + BitVec.ofNat 64 x + BitVec.ofNat 64 y - a).toNat = x + y := by
  have : a + BitVec.ofNat 64 x + BitVec.ofNat 64 y - a = BitVec.ofNat 64 x + BitVec.ofNat 64 y := by
    bv_omega
  rw [this, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Cell `r` of entry `i < N` is below `w N`. -/
theorem entry_lt (w N i r : Nat) (hi : i < N) (hr : r < w) : w * i + r < w * N := by
  have : w * (i + 1) ≤ w * N := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at this
  omega

/-- Entry `i` of `w` bytes from `p`. -/
def entryPtr (p : Ptr) (w i : Nat) : Ptr := p.add (BitVec.ofNat 64 (w * i))

/-- A pointer that is not null, for a cell that must not load. -/
def notNull : Ptr := ⟨.null, 1⟩

/-- The memory `m` with entry `i` of `w` bytes from `p` set to `g i`
for each `i < N`: the bytes of `v` and no pointer piece for `some v`,
and the first piece of a pointer other than null for `none`. -/
def setEntries (p : Ptr) (w N : Nat) (m : Mem) (g : Fin N → Option (BitVec (8 * w))) : Mem :=
  { m with
    byte := fun o x =>
      if h : o = p.obj ∧ (x - p.off).toNat < w * N then
        match g ⟨(x - p.off).toNat / w, Nat.div_lt_of_lt_mul h.2⟩ with
        | some v => v.extractLsb' (8 * ((x - p.off).toNat % w)) 8
        | none => 0
      else m.byte o x
    piece := fun o x =>
      if h : o = p.obj ∧ (x - p.off).toNat < w * N then
        match g ⟨(x - p.off).toNat / w, Nat.div_lt_of_lt_mul h.2⟩ with
        | some _ => none
        | none => if (x - p.off).toNat % w = 0 then some (notNull, 0) else none
      else m.piece o x }

private theorem setEntries_at (p : Ptr) (w N : Nat) (m : Mem) (g : Fin N → Option (BitVec (8 * w)))
    (hN : w * N ≤ 2 ^ 64) (i : Fin N) (r : Nat) (hr : r < w) :
    (setEntries p w N m g).byte p.obj (p.off + BitVec.ofNat 64 (w * i) + BitVec.ofNat 64 r) =
      (match g i with
        | some v => v.extractLsb' (8 * r) 8
        | none => 0) ∧
    (setEntries p w N m g).piece p.obj (p.off + BitVec.ofNat 64 (w * i) + BitVec.ofNat 64 r) =
      (match g i with
        | some _ => none
        | none => if r = 0 then some (notNull, 0) else none) := by
  have hlt := entry_lt w N i r i.2 hr
  have hk : (p.off + BitVec.ofNat 64 (w * i) + BitVec.ofNat 64 r - p.off).toNat = w * i + r :=
    entry_off _ _ _ (by omega)
  have hc : p.obj = p.obj ∧ (p.off + BitVec.ofNat 64 (w * i) + BitVec.ofNat 64 r - p.off).toNat
      < w * N := ⟨rfl, by rw [hk]; exact hlt⟩
  have hi : (⟨(p.off + BitVec.ofNat 64 (w * i) + BitVec.ofNat 64 r - p.off).toNat / w,
      Nat.div_lt_of_lt_mul hc.2⟩ : Fin N) = i := Fin.ext (by simp only [hk, entry_div w i r hr])
  simp only [setEntries, hk, entry_mod w i r hr, entry_div w i r hr, hlt, and_self,
    dite_true, Fin.eta]

/-- **Entries of a byte memory can be set freely.** For `w > 0` and
`w N ≤ 2^64` (the `N` entries of `w` bytes from `p` do not overlap), any
values `g` of the `w`-byte loads of the entries are taken by a memory
that keeps the marks and every cell outside the entries. -/
theorem mem_entry_free (p : Ptr) (w N : Nat) (hw : 0 < w) (hN : w * N ≤ 2 ^ 64) (m : Mem)
    (g : Fin N → Option (BitVec (8 * w))) :
    ∃ m' : Mem, (∀ i : Fin N, loadView w m' (entryPtr p w i) = g i) ∧
      m'.modified = m.modified ∧
      ∀ o x, ¬ (o = p.obj ∧ (x - p.off).toNat < w * N) →
        m'.byte o x = m.byte o x ∧ m'.piece o x = m.piece o x := by
  refine ⟨setEntries p w N m g, fun i => ?_, rfl, fun o x hx => ?_⟩
  · unfold loadView
    have hcell := setEntries_at p w N m g hN i
    cases hg : g i with
    | some v =>
      have hb : (setEntries p w N m g).bitsOnly (entryPtr p w i) w = true := by
        rw [bitsOnly_iff]
        intro r hr
        have := (hcell r hr).2
        rw [hg] at this
        simp only [Mem.bitsCell, entryPtr, Ptr.add_obj, Ptr.add_off, this]
      rw [hb]
      simp only [ite_true]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [Mem.getLsbD_readBytes _ _ _ _ hj]
      have hr : j / 8 < w := by omega
      have := (hcell (j / 8) hr).1
      rw [hg] at this
      simp only [entryPtr, Ptr.add_obj, Ptr.add_off, this, BitVec.getLsbD_extractLsb']
      have h8 : j % 8 < 8 := Nat.mod_lt _ (by omega)
      simp only [h8, decide_true, Bool.true_and]
      congr 1
      omega
    | none =>
      have hb : (setEntries p w N m g).bitsOnly (entryPtr p w i) w = false := by
        cases h : (setEntries p w N m g).bitsOnly (entryPtr p w i) w with
        | false => rfl
        | true =>
          have := (bitsOnly_iff _ _ _).mp h 0 hw
          have hp := (hcell 0 hw).2
          rw [hg] at hp
          simp only [Mem.bitsCell, entryPtr, Ptr.add_obj, Ptr.add_off, hp] at this
          exact absurd this (by decide)
      rw [hb]
      rfl
  · simp only [setEntries, hx, dite_false, and_self]

/-- The guard `N ≤ (2^64 - 1) / w` on 64-bit values gives `w N ≤ 2^64`. -/
theorem entries_of_guard (N w : BitVec 64) (h : N ≤ BitVec.allOnes 64 / w) :
    w.toNat * N.toNat ≤ 2 ^ 64 := by
  rw [BitVec.le_def, BitVec.toNat_udiv, BitVec.toNat_allOnes] at h
  rcases Nat.eq_zero_or_pos w.toNat with hw | hw
  · rw [hw]; omega
  · have := (Nat.le_div_iff_mul_le hw).mp h
    rw [Nat.mul_comm]; omega

/-- Without pointer pieces, a load's view is its bytes. -/
theorem loadView_of_noPtr (w : Nat) (m : Mem) (h : m.NoPtr) (q : Ptr) :
    loadView w m q = some (m.readBytes q w) := by
  simp [loadView, Mem.bitsOnly_of_noPtr m q w h]

end Free

end LoopWrite

end SeaBed
