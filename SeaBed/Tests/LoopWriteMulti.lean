-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.LoopWriteMulti

/-!
# Two loops with interleaved tiles, and distinct writes

Checks of `SeaBed.Shallow.LoopWriteMulti`. Two loops of the same trip
count `n` write the halves of tiles of 4 bytes with `sea.memset` of the
value 1: iteration `i` of the first writes `[4i, 4i + 2)`, of the second
`[4i + 2, 4i + 4)`. Neither loop alone is a `sea.box.set`; together they
are (`twoLoops_effect`, every premise of `two_loop_effect` discharged),
so every byte below `4n` is 1 (`twoLoops_bytes`). With trip counts
read at the exits (`two_loop_effect_count`), loops of their own bounds
are one range when their exit counters agree (`twoLoopsC_effect`). With
the second loop based elsewhere the written set has gaps. A pointer
piece makes a load stop where the byte view reads 0, and `mem_entry_free`
is the `hfree` of `allCells_complete` for entry loads. The ghost check of
`distinct` passes on disjoint updates and fails on overlapping ones.
-/

namespace SeaBed.Tests.LoopWriteMulti

open SeaBed SeaBed.Sea SeaBed.LoopWrite

/-- Iteration `i` of a half loop: `memset p[4i + off], 1, 2`. -/
def halfBody (p : Ptr) (n off : BitVec 64) (_ : Unit) (s : BitVec 64 × Mem) :
    Sea (LoopStep (BitVec 64 × Mem) Mem) :=
  if s.1 < n then do
    let m' ← Sea.memset s.2 (p.add (4 * s.1 + off)) 1 2
    pure (.next (s.1 + 1, m'))
  else pure (.exit s.2)

/-- The two loops in sequence over one memory. -/
def twoLoops (fuel : Nat) (p : Ptr) (n : BitVec 64) (m0 : Mem) : Sea Mem := do
  let e₁ ← Sea.loop fuel (halfBody p n 0) () (0, m0)
  Sea.loop fuel (halfBody p n 2) () (0, e₁)

/-- The tile of iteration `r` of the half loop at `off`. -/
def lo (off : BitVec 64) (r : Nat) : BitVec 64 := 4 * BitVec.ofNat 64 r + off

theorem run'_halfBody (p : Ptr) (n off i : BitVec 64) (m : Mem) (v : Oracle) (t : ObjTable) :
    (halfBody p n off () (i, m)).run' v t =
      if i < n then
        match Guard.memset t (p.add (4 * i + off)) 2 with
        | .ok () => .ok (LoopStep.next (i + 1, m.fill (p.add (4 * i + off)) 2 1), t)
        | .error e => .error e
      else .ok (.exit m, t) := by
  unfold halfBody
  split
  · rw [run'_bind]
    have : (Sea.memset m (p.add (4 * i + off)) 1 2).run' v t =
        (Guard.memset t (p.add (4 * i + off)) 2).map
          fun _ => (Total.memset m (p.add (4 * i + off)) 1 2 false, t) :=
      Sea.memset_eq_guard (o := v) (t := t) m _ 1 2 false
    rw [this]
    rcases Guard.memset t (p.add (4 * i + off)) 2 with e | ⟨⟩
    · rfl
    · simp [Except.map, Total.memset]
  · rfl

section Premises

variable (p : Ptr) (n off : BitVec 64)

theorem half_next {v : Oracle} {t : ObjTable} {s s' : BitVec 64 × Mem} {t' : ObjTable}
    (h : (halfBody p n off () s).run' v t = .ok (.next s', t')) :
    s.1 < n ∧ s' = (s.1 + 1, s.2.fill (p.add (4 * s.1 + off)) 2 1) := by
  obtain ⟨i, m⟩ := s
  rw [run'_halfBody] at h
  split at h
  · split at h
    · cases h; exact ⟨by assumption, rfl⟩
    · cases h
  · cases h

theorem half_lo (s : BitVec 64 × Mem) : lo off s.1.toNat = 4 * s.1 + off := by
  simp [lo]

theorem half_inRange (s : BitVec 64 × Mem) (o : ObjId) (k : BitVec 64) :
    inRange (p.add (4 * s.1 + off)) 2 o k = true ↔ Tile p (lo off s.1.toNat) 2 o k := by
  rw [half_lo]
  simp only [inRange, Tile, Ptr.add_obj, Ptr.add_off, Bool.and_eq_true]
  exact ⟨fun ⟨h1, h2⟩ => ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩,
    fun ⟨h1, h2⟩ => ⟨decide_eq_true h1, decide_eq_true h2⟩⟩

theorem half_within (v : Oracle) (t : ObjTable) (s s' : BitVec 64 × Mem) (t' : ObjTable)
    (h : (halfBody p n off () s).run' v t = .ok (.next s', t')) :
    Frame (Tile p (lo off s.1.toNat) 2) s.2 s'.2 := by
  obtain ⟨_, rfl⟩ := half_next p n off h
  refine ⟨rfl, fun o k hk => ?_⟩
  have : inRange (p.add (4 * s.1 + off)) 2 o k = false := by
    cases hr : inRange (p.add (4 * s.1 + off)) 2 o k
    · rfl
    · exact absurd ((half_inRange p off s o k).mp hr) hk
  simp only [Mem.fill, this, Bool.false_eq_true, ↓reduceIte, and_self]

theorem half_value (v : Oracle) (t : ObjTable) (s s' : BitVec 64 × Mem) (t' : ObjTable)
    (h : (halfBody p n off () s).run' v t = .ok (.next s', t')) :
    ∀ k < (2 : BitVec 64).toNat, s'.2.byte p.obj (p.off + lo off s.1.toNat + BitVec.ofNat 64 k) =
      (fun _ => (1 : BitVec 8)) (lo off s.1.toNat + BitVec.ofNat 64 k) := by
  intro k hk
  obtain ⟨_, rfl⟩ := half_next p n off h
  have hin : inRange (p.add (4 * s.1 + off)) 2 p.obj
      (p.off + lo off s.1.toNat + BitVec.ofNat 64 k) = true := by
    rw [half_inRange]
    refine ⟨rfl, ?_⟩
    have : p.off + lo off s.1.toNat + BitVec.ofNat 64 k - (p.off + lo off s.1.toNat) =
        BitVec.ofNat 64 k := by bv_omega
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hk; omega)]
    exact hk
  simp only [Mem.fill, hin, ↓reduceIte]

theorem half_clean (v : Oracle) (t : ObjTable) (s s' : BitVec 64 × Mem) (t' : ObjTable)
    (h : (halfBody p n off () s).run' v t = .ok (.next s', t')) :
    ∀ o k, Tile p (lo off s.1.toNat) 2 o k → s'.2.piece o k = none := by
  intro o k hk
  obtain ⟨_, rfl⟩ := half_next p n off h
  simp only [Mem.fill, (half_inRange p off s o k).mpr hk, ↓reduceIte]

theorem half_exit (v : Oracle) (t : ObjTable) (s : BitVec 64 × Mem) (e : Mem) (t' : ObjTable)
    (hs : s.1 ≤ n) (h : (halfBody p n off () s).run' v t = .ok (.exit e, t')) :
    id e = s.2 ∧ s.1.toNat = n.toNat := by
  obtain ⟨i, m⟩ := s
  rw [run'_halfBody] at h
  split at h
  · split at h <;> cases h
  · cases h
    refine ⟨rfl, ?_⟩
    simp only at hs
    bv_omega

end Premises

/-- **The two loops are one `sea.box.set`.** With `4n < 2^64`, after
both loops the memory is the set of the `4n` bytes from `p` to 1. -/
theorem twoLoops_effect (fuel : Nat) (p : Ptr) (n : BitVec 64) (m0 : Mem) (o : Oracle)
    (t : ObjTable) (e : Mem) (t' : ObjTable) (h4 : 4 * n.toNat < 2 ^ 64)
    (h : (twoLoops fuel p n m0).run' o t = .ok (e, t')) :
    e = Total.boxSet m0 (p.add (lo 0 0)) (lo 0 n.toNat - lo 0 0) false (fun _ => 1) := by
  have hind : ∀ off v t (s s' : BitVec 64 × Mem) t', s.1 ≤ n →
      (halfBody p n off () s).run' v t = .ok (.next s', t') → s'.1 ≤ n := by
    intro off v t s s' t' _ hb
    obtain ⟨hlt, rfl⟩ := half_next p n off hb
    show s.1 + 1 ≤ n
    bv_omega
  have hrank : ∀ off v t (s s' : BitVec 64 × Mem) t', s.1 ≤ n →
      (halfBody p n off () s).run' v t = .ok (.next s', t') → s'.1.toNat = s.1.toNat + 1 := by
    intro off v t s s' t' _ hb
    obtain ⟨hlt, rfl⟩ := half_next p n off hb
    show (s.1 + 1).toNat = s.1.toNat + 1
    bv_omega
  refine two_loop_effect (halfBody p n 0) () (fun s => s.1 ≤ n) Prod.snd id
    (fun s => s.1.toNat) (halfBody p n 2) () (fun s => s.1 ≤ n) Prod.snd id
    (fun s => s.1.toNat) (fun m => (0, m)) p (lo 0) (fun _ => 2) (lo 2) (fun _ => 2)
    (fun _ => 1) n.toNat (0, m0) (BitVec.le_def.mpr (Nat.zero_le _)) rfl
    (fun _ => ⟨BitVec.le_def.mpr (Nat.zero_le _), rfl, rfl⟩)
    (hind 0) (hrank 0) (fun v t s s' t' _ => half_within p n 0 v t s s' t')
    (fun v t s s' t' _ => half_value p n 0 v t s s' t')
    (fun v t s s' t' _ => half_clean p n 0 v t s s' t')
    (half_exit p n 0)
    (hind 2) (hrank 2) (fun v t s s' t' _ => half_within p n 2 v t s s' t')
    (fun v t s s' t' _ => half_value p n 2 v t s s' t')
    (fun v t s s' t' _ => half_clean p n 2 v t s s' t')
    (half_exit p n 2) ?_ fuel fuel o t e t' h
  intro r hr
  have h2 : (2 : BitVec 64).toNat = 2 := rfl
  have hl0 : (lo 0 r).toNat = 4 * r := by
    simp only [lo]; bv_omega
  have hl2 : (lo 2 r).toNat = 4 * r + 2 := by
    simp only [lo]; bv_omega
  refine ⟨?_, by rw [hl0, h2]; omega, ?_, by rw [hl2, h2]; omega⟩
  · simp only [lo]; bv_omega
  · simp only [lo, BitVec.ofNat_add]; bv_omega

/-- Every byte below `4n` from `p` is 1 after both loops. -/
theorem twoLoops_bytes (fuel : Nat) (p : Ptr) (n : BitVec 64) (m0 : Mem) (o : Oracle)
    (t : ObjTable) (e : Mem) (t' : ObjTable) (h4 : 4 * n.toNat < 2 ^ 64)
    (h : (twoLoops fuel p n m0).run' o t = .ok (e, t')) :
    ∀ j < 4 * n.toNat, e.byte p.obj (p.off + BitVec.ofNat 64 j) = 1 := by
  intro j hj
  rw [twoLoops_effect fuel p n m0 o t e t' h4 h]
  have hlen : (lo 0 n.toNat - lo 0 0).toNat = 4 * n.toNat := by
    simp only [lo]; bv_omega
  have hp : (p.add (lo 0 0)) = p := by simp [lo, Ptr.add]
  simp only [Total.boxSet, Sea.boxSetCells_zero, hlen, hp]
  have hne : ¬ (false = true ∧ 4 * n.toNat ≠ 0) := by simp
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  exact Mem.byte_setRun_of_lt _ _ _ _ _ hj (by omega)

/-! ## A run -/

def obj : ObjId := .mk .heap 1 1
def tbl : ObjTable := ObjTable.empty.push ⟨obj, 32⟩
def p0 : Ptr := ⟨obj, 0⟩
def m0 : Mem := { byte := fun _ _ => 0 }

/-- The bytes at offsets `0 .. k-1` of the memory a run ends with. -/
def bytesOf (k : Nat) : Except Outcome (Mem × ObjTable) → Option (List Nat)
  | .ok (m, _) => some ((List.range k).map fun i => (m.byte obj (BitVec.ofNat 64 i)).toNat)
  | .error _ => none

-- After the first loop the tiles are half written; after both, whole.
#guard bytesOf 14 ((Sea.loop 10 (halfBody p0 3 0) () (0, m0)).run' Oracle.zero tbl) =
  some [1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0]
#guard bytesOf 14 ((twoLoops 10 p0 3 m0).run' Oracle.zero tbl) =
  some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0]

/-! ## Trip counts read at the exits -/

/-- The half loop whose exit returns its counter with the memory, so that
its trip count is read from the exit value. -/
def halfBodyC (p : Ptr) (n off : BitVec 64) (_ : Unit) (s : BitVec 64 × Mem) :
    Sea (LoopStep (BitVec 64 × Mem) (BitVec 64 × Mem)) :=
  if s.1 < n then do
    let m' ← Sea.memset s.2 (p.add (4 * s.1 + off)) 1 2
    pure (.next (s.1 + 1, m'))
  else pure (.exit s)

/-- Two loops of their own bounds `n₁`, `n₂`; the result is the second
loop's exit, counter and memory. -/
def twoLoopsC (fuel : Nat) (p : Ptr) (n₁ n₂ : BitVec 64) (m0 : Mem) :
    Sea (BitVec 64 × Mem) := do
  let e₁ ← Sea.loop fuel (halfBodyC p n₁ 0) () (0, m0)
  Sea.loop fuel (halfBodyC p n₂ 2) () (0, e₁.2)

/-- A continuing iteration of `halfBodyC` is one of `halfBody`. -/
theorem halfC_next {p : Ptr} {n off : BitVec 64} {v : Oracle} {t : ObjTable}
    {s s' : BitVec 64 × Mem} {t' : ObjTable}
    (h : (halfBodyC p n off () s).run' v t = .ok (.next s', t')) :
    (halfBody p n off () s).run' v t = .ok (.next s', t') := by
  unfold halfBodyC at h
  unfold halfBody
  split at h
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›), run'_bind]
    rw [run'_bind] at h
    revert h
    cases (Sea.memset s.2 (p.add (4 * s.1 + off)) 1 2).run' v t with
    | error _ => intro h; cases h
    | ok q => intro h; cases h; rfl
  · cases h

theorem halfC_exit (p : Ptr) (n off : BitVec 64) (v : Oracle) (t : ObjTable)
    (s e : BitVec 64 × Mem) (t' : ObjTable) (hs : s.1 ≤ n)
    (h : (halfBodyC p n off () s).run' v t = .ok (.exit e, t')) :
    e.2 = s.2 ∧ s.1.toNat = e.1.toNat ∧ e.1 = n := by
  unfold halfBodyC at h
  split at h
  · rw [run'_bind] at h
    revert h
    cases (Sea.memset s.2 (p.add (4 * s.1 + off)) 1 2).run' v t with
    | error _ => intro h; cases h
    | ok _ => intro h; cases h
  · cases h
    refine ⟨rfl, rfl, ?_⟩
    bv_omega

/-- **Trip counts read at the exits.** Each loop's count is its exit
counter, `count e = e.1.toNat`. If the second loop's exit counter equals
the first one's (the check after the second loop), both loops are the
`sea.box.set` of the `4 e₁.1` bytes from `p` to 1. The adjacency is
discharged on the first loop's actual exit (`loop_exit_post`): there
`e₁.1 = n₁`. -/
theorem twoLoopsC_effect (fuel : Nat) (p : Ptr) (n₁ n₂ : BitVec 64) (m0 : Mem) (o : Oracle)
    (t : ObjTable) (e : BitVec 64 × Mem) (t' : ObjTable) (h4 : 4 * n₁.toNat < 2 ^ 64)
    (h : (twoLoopsC fuel p n₁ n₂ m0).run' o t = .ok (e, t')) :
    ∀ e₁ t₁, (Sea.loop fuel (halfBodyC p n₁ 0) () (0, m0)).run' o t = .ok (e₁, t₁) →
      (e.1 = e₁.1 →
        e.2 = Total.boxSet m0 (p.add (lo 0 0)) (lo 0 e₁.1.toNat - lo 0 0) false
          (fun _ => 1)) := by
  intro e₁ t₁ h₁ heq
  have hind : ∀ n off v t (s s' : BitVec 64 × Mem) t', s.1 ≤ n →
      (halfBodyC p n off () s).run' v t = .ok (.next s', t') → s'.1 ≤ n := by
    intro n off v t s s' t' _ hb
    obtain ⟨hlt, rfl⟩ := half_next p n off (halfC_next hb)
    show s.1 + 1 ≤ n
    bv_omega
  have hrank : ∀ n off v t (s s' : BitVec 64 × Mem) t', s.1 ≤ n →
      (halfBodyC p n off () s).run' v t = .ok (.next s', t') →
        s'.1.toNat = s.1.toNat + 1 := by
    intro n off v t s s' t' _ hb
    obtain ⟨hlt, rfl⟩ := half_next p n off (halfC_next hb)
    show (s.1 + 1).toNat = s.1.toNat + 1
    bv_omega
  have hexit : ∀ n off v t (s e : BitVec 64 × Mem) t', s.1 ≤ n →
      (halfBodyC p n off () s).run' v t = .ok (.exit e, t') →
        Prod.snd e = s.2 ∧ s.1.toNat = e.1.toNat := fun n off v t s e t' hs hb =>
    (halfC_exit p n off v t s e t' hs hb).imp_right And.left
  have hc := two_loop_effect_count (halfBodyC p n₁ 0) ()
    (fun s => s.1 ≤ n₁) Prod.snd Prod.snd (fun s => s.1.toNat) (halfBodyC p n₂ 2) ()
    (fun s => s.1 ≤ n₂) Prod.snd Prod.snd (fun s => s.1.toNat) (fun m => (0, m)) p (lo 0)
    (fun _ => 2) (lo 2) (fun _ => 2) (fun _ => 1) (fun e => e.1.toNat) (fun e => e.1.toNat)
    (0, m0) (BitVec.le_def.mpr (Nat.zero_le _)) rfl
    (fun _ => ⟨BitVec.le_def.mpr (Nat.zero_le _), rfl, rfl⟩)
    (hind n₁ 0) (hrank n₁ 0)
    (fun v t s s' t' _ hb => half_within p n₁ 0 v t s s' t' (halfC_next hb))
    (fun v t s s' t' _ hb => half_value p n₁ 0 v t s s' t' (halfC_next hb))
    (fun v t s s' t' _ hb => half_clean p n₁ 0 v t s s' t' (halfC_next hb))
    (hexit n₁ 0)
    (hind n₂ 2) (hrank n₂ 2)
    (fun v t s s' t' _ hb => half_within p n₂ 2 v t s s' t' (halfC_next hb))
    (fun v t s s' t' _ hb => half_value p n₂ 2 v t s s' t' (halfC_next hb))
    (fun v t s s' t' _ hb => half_clean p n₂ 2 v t s s' t' (halfC_next hb))
    (hexit n₂ 2) fuel fuel o t e t' h e₁ t₁ h₁
  have he₁ : e₁.1 = n₁ := loop_exit_post (halfBodyC p n₁ 0) () (fun s => s.1 ≤ n₁)
    (fun e => e.1 = n₁) (hind n₁ 0)
    (fun v t s e t' hs hb => (halfC_exit p n₁ 0 v t s e t' hs hb).2.2)
    fuel (0, m0) o t e₁ t₁ (BitVec.le_def.mpr (Nat.zero_le _)) h₁
  refine hc ?_ (congrArg BitVec.toNat heq)
  intro r hr
  rw [he₁] at hr
  have h2 : (2 : BitVec 64).toNat = 2 := rfl
  have hl0 : (lo 0 r).toNat = 4 * r := by
    simp only [lo]; bv_omega
  have hl2 : (lo 2 r).toNat = 4 * r + 2 := by
    simp only [lo]; bv_omega
  refine ⟨?_, by rw [hl0, h2]; omega, ?_, by rw [hl2, h2]; omega⟩
  · simp only [lo]; bv_omega
  · simp only [lo, BitVec.ofNat_add]; bv_omega

/-- The bytes of the memory of an exit `(counter, memory)`. -/
def bytesOfC (k : Nat) : Except Outcome ((BitVec 64 × Mem) × ObjTable) → Option (List Nat)
  | .ok (e, t) => bytesOf k (.ok (e.2, t))
  | .error _ => none

-- Equal counts: one range. Counts 3 and 2: the second loop stops early
-- (a check after it would fail), and the last tile is half written.
#guard bytesOfC 14 ((twoLoopsC 10 p0 3 3 m0).run' Oracle.zero tbl) =
  some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0]
#guard bytesOfC 14 ((twoLoopsC 10 p0 3 2 m0).run' Oracle.zero tbl) =
  some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0]

/-! ## A common base is needed -/

/-- A tile of base `b + 16` is a tile of base `b` with 16 added to its start. -/
example (b : Ptr) (lo len : BitVec 64) (o : ObjId) (k : BitVec 64) :
    Tile (b.add 16) lo len o k ↔ Tile b (16 + lo) len o k := by
  have h : (b.add 16).off - b.off = 16 := by
    show b.off + 16 - b.off = 16
    bv_omega
  rw [tile_rebase b (b.add 16) lo len rfl, h]

/-- The two loops, the second based at `q`. -/
def twoLoopsAt (fuel : Nat) (p q : Ptr) (n : BitVec 64) (m0 : Mem) : Sea Mem := do
  let e₁ ← Sea.loop fuel (halfBody p n 0) () (0, m0)
  Sea.loop fuel (halfBody q n 2) () (0, e₁)

-- Based at `p + 16`, the second loop leaves the first one's gaps: the
-- written set is not one range. In `two_loop_effect` both loops have
-- the base `b`; a second base of the same object is the first with its
-- offset added to the tiles (`tile_rebase`), and these tiles then fail
-- the adjacency premise.
#guard bytesOf 32 ((twoLoopsAt 10 p0 (p0.add 16) 3 m0).run' Oracle.zero tbl) =
  some [1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0,
        0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0]

/-! ## Free views -/

/-- `kmem_cell_free` is the `hfree` of `allCells_complete`: over a region of
one object, with a satisfiable per-entry `P`, a countermodel under the
instances is a real one. -/
example (o : ObjId) (φ : KMem 8 → Prop)
    (hrd : ∀ m m' : KMem 8, True → (∀ c, c = (o, 0) → m.cell c.1 c.2 = m'.cell c.1 c.2) →
      φ m' → φ m)
    (m : KMem 8) (hinst : Instances (fun (m : KMem 8) (c : ObjId × Nat) => m.cell c.1 c.2)
      (fun c => c.1 = o) (fun c => c = (o, 0)) (fun _ v => v = 0) m) (hφ : ¬ φ m) :
    ∃ m', AllCells (fun (m : KMem 8) (c : ObjId × Nat) => m.cell c.1 c.2) (fun c => c.1 = o)
      (fun _ v => v = 0) m' ∧ ¬ φ m' :=
  allCells_complete _ (Region := fun c => c.1 = o) (I := fun c => c = (o, 0))
    (Rd := fun c => c = (o, 0)) (P := fun _ v => v = 0) (φ := φ) (fun _ _ => True)
    (fun _ g => (kmem_cell_free (c := 8) g).imp fun _ h => ⟨h, trivial⟩)
    (fun m m' h => hrd m m' h) (fun _ hc _ => hc) (fun _ _ _ => ⟨0, rfl⟩) m hinst hφ

-- A cell holding a pointer piece has the byte 0, but a load of it stops
-- with `limit`: the byte view is the load's value only without pieces.
#guard (m0.writePtr p0 p0).byte obj 0 == 0
#guard ((Sea.load 1 (m0.writePtr p0 p0) p0).run' Oracle.zero tbl) matches .error .limit
#guard loadView 1 (m0.writePtr p0 p0) p0 == none

/-- `mem_entry_free` is the `hfree` of `allCells_complete` for the view
of the `w`-byte loads of `N` entries, keeping the cells outside them. -/
example (p : Ptr) (w N : Nat) (hw : 0 < w) (hN : w * N ≤ 2 ^ 64) :
    ∀ (m : Mem) (g : Fin N → Option (BitVec (8 * w))), ∃ m',
      (∀ i, (fun m (i : Fin N) => loadView w m (entryPtr p w i)) m' i = g i) ∧
      (m'.modified = m.modified ∧ ∀ o x, ¬ (o = p.obj ∧ (x - p.off).toNat < w * N) →
        m'.byte o x = m.byte o x ∧ m'.piece o x = m.piece o x) :=
  fun m g => mem_entry_free p w N hw hN m g

-- A guard `N ≤ (2^64 - 1) / w` on 64-bit values gives the premise.
example (N w : BitVec 64) (h : N ≤ BitVec.allOnes 64 / w) : w.toNat * N.toNat ≤ 2 ^ 64 :=
  entries_of_guard N w h

/-! ## Distinct -/

-- Two disjoint memsets pass the ghost check; overlapping ones fail it.
#guard ((distinctGhost 7 100 (KMem.const 0) [(p0, 4), (p0.add 4, 4)]).run' Oracle.zero tbl
  matches .ok _)
#guard ((distinctGhost 7 100 (KMem.const 0) [(p0, 4), (p0.add 3, 4)]).run' Oracle.zero tbl
  matches .error (.failed 7))

example : [(p0, (4 : BitVec 64)), (p0.add 4, 4)].Pairwise DisjointUpd :=
  distinct_of_ghost 7 100 _ Oracle.zero tbl tbl (by decide) rfl

/-! ## Axioms -/

/--
info: 'SeaBed.LoopWrite.two_loop_effect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms two_loop_effect
/--
info: 'SeaBed.LoopWrite.two_loop_effect_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms two_loop_effect_count
/--
info: 'SeaBed.LoopWrite.painted_loop_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms painted_loop_count
/--
info: 'SeaBed.LoopWrite.Painting.loop_count' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Painting.loop_count
/--
info: 'SeaBed.LoopWrite.loop_exit_post' does not depend on any axioms
-/
#guard_msgs in #print axioms loop_exit_post
/--
info: 'SeaBed.Tests.LoopWriteMulti.twoLoopsC_effect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms twoLoopsC_effect
/--
info: 'SeaBed.LoopWrite.distinct_of_ghost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms distinct_of_ghost
/--
info: 'SeaBed.Tests.LoopWriteMulti.twoLoops_effect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms twoLoops_effect
/--
info: 'SeaBed.LoopWrite.mem_entry_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms mem_entry_free
/--
info: 'SeaBed.LoopWrite.kmem_entry_free' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms kmem_entry_free

end SeaBed.Tests.LoopWriteMulti
