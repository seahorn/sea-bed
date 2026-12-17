-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Loop
import SeaBed.Shallow.Memory
import Std.Tactic.BVDecide

/-!
# A memset loop with a memory in its state

The program, in C terms:

    m := nondet memory;  p := malloc(16);
    for (i = 0; i < 16; ++i) p[i] := 0;
    assert(p[5] == 0);

and in the planned `sea.loop` form (PureLoops.md, section 1):

```mlir
  %m0 = sea.mem.nondet [0] : !sea.mem<!sea.ptr<64>, i8>
  %n = sea.const 16 : i64
  %p = sea.malloc %n align 1 [1] : i64 -> !sea.ptr<64>
  %c0 = sea.const 0 : i64
  sea.loop iter(%c0, %m0 : i64, !sea.mem<!sea.ptr<64>, i8>) ins(%p : !sea.ptr<64>)
      exits [^done] {
  ^head(%i: i64, %m: !sea.mem<!sea.ptr<64>, i8>, %p_: !sea.ptr<64>):
    %c16 = sea.const 16 : i64
    %lt = sea.icmp ult, %i, %c16 : i64
    sea.cond_br %lt, ^body, ^out
  ^body:
    %q = sea.ptr.add %p_, %i : !sea.ptr<64>, i64
    %z = sea.const 0 : i8
    %m1 = sea.store %m[%q], %z inplace : !sea.mem<!sea.ptr<64>, i8>, i8
    %c1 = sea.const 1 : i64
    %i1 = sea.add %i, %c1 : i64
    sea.loop.next %i1, %m1 : i64, !sea.mem<!sea.ptr<64>, i8>
  ^out:
    sea.loop.exit 0 (%m : !sea.mem<!sea.ptr<64>, i8>)
  }
^done(%m2: !sea.mem<!sea.ptr<64>, i8>):
  %c5 = sea.const 5 : i64
  %q5 = sea.ptr.add %p, %c5 : !sea.ptr<64>, i64
  %b = sea.load %m2[%q5] : !sea.mem<!sea.ptr<64>, i8> -> i8
  %z0 = sea.const 0 : i8
  %eq = sea.icmp eq, %b, %z0 : i8
  sea.assert %eq
  sea.halt
```

The state is `(i, m)`, a counter and a memory; the input is the pointer
`p`. The invariant says that `i ≤ 16`, that the cells below `i` are 0, and
that `m` is a memory of plain bytes that no tracked update wrote
(`Clean`). The last part is what lets the havoc, a nondet counter and
`sea.mem.nondet`, reach every state with the invariant: `sea.mem.nondet`
makes exactly the clean memories. The havoc reads sites 1 and 2 under
`[.summary]`; the body reads no input.

This is the limit of the first slice (PureLoops.md, decision D8): a
memory that holds a pointer piece or a tracked mark is not `Clean`
(`m.writePtr p q` never is), and summaries are only for loops whose
carried memory has neither; sea-mlir checks that. The planned extension,
a havoc limited to the body's write footprint that keeps the other cells
from `s0`, is described in `SeaBed.Shallow.Loop`, "The summary".

`fill_safe` proves the program safe at every fuel: the summarized program
is safe (`fillSum_safe`) and refines it (`fill_refines`).
-/

namespace SeaBed.Examples.MemsetLoop

open SeaBed.Sea

/-- A memory of plain bytes that no tracked update wrote: what
`sea.mem.nondet` makes, and what integer stores keep. -/
def Clean (m : Mem) : Prop := m.piece = (fun _ _ => none) ∧ m.modified = (fun _ => false)

theorem Clean.eq {m : Mem} (h : Clean m) : ({ byte := m.byte } : Mem) = m := by
  cases m; cases h; simp_all

theorem Clean.writeByte {m : Mem} (h : Clean m) (p : Ptr) (b : BitVec 8) : Clean (m.writeByte p b) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  funext o x
  simp [Mem.writeByte, h1]

/-- One iteration: below 16, store 0 at `p + i` and count on; at 16, exit
with the memory. -/
def body (p : Ptr) (s : BitVec 64 × Mem) : Sea (LoopStep (BitVec 64 × Mem) Mem) :=
  if s.1 < 16 then do
    let m' ← Sea.store 1 s.2 (p.add s.1) 0
    pure (.next (s.1 + 1, m'))
  else pure (.exit s.2)

/-- The invariant. -/
def inv (p : Ptr) (s : BitVec 64 × Mem) : Prop :=
  s.1 ≤ 16 ∧ Clean s.2 ∧ ∀ j : BitVec 64, j < s.1 → s.2.byte p.obj (p.off + j) = 0

noncomputable instance (p : Ptr) (s : BitVec 64 × Mem) : Decidable (inv p s) :=
  Classical.propDecidable _

/-- The havoc of the state: a counter at site 1 and a memory at site 2. -/
def havoc (_ : Ptr) : Sea (BitVec 64 × Mem) := do
  let i ← Sea.nondet 64 1
  let m ← Sea.memNondet 2
  pure (i, m)

/-- The program with the loop, cut after `fuel` iterations. -/
def fill (fuel : Nat) : Sea Unit := do
  let m0 ← Sea.memNondet 0
  let p ← Sea.malloc 16 1
  let m ← Sea.loop fuel body p (0, m0)
  let b ← Sea.load 1 m (p.add 5)
  Sea.check 2 (b == 0)

/-- The program with the loop summarized; the summary's asserts are
labelled 3. -/
noncomputable def fillSum : Sea Unit := do
  let m0 ← Sea.memNondet 0
  let p ← Sea.malloc 16 1
  let m ← Sea.summary inv 3 havoc body p (0, m0)
  let b ← Sea.load 1 m (p.add 5)
  Sea.check 2 (b == 0)

/-- info: "halted" -/
#guard_msgs in #eval (fill 20).status Oracle.zero
/-- info: "SeaBed.Outcome.blocked" -/
#guard_msgs in #eval (fill 10).status Oracle.zero

/-! ## Runs of the ops -/

theorem run'_memNondet (site : Nat) (o : Oracle) (t : ObjTable) :
    (Sea.memNondet site).run' o t = .ok ({ byte := o.cell site }, t) := rfl

theorem run'_malloc (size : BitVec 64) (site : Nat) (o : Oracle) (t : ObjTable) :
    (Sea.malloc size site).run' o t =
      .ok (⟨.mk .heap site (t.allocCount .heap site + 1), 0⟩,
        t.push ⟨.mk .heap site (t.allocCount .heap site + 1), size⟩) := rfl

theorem run'_store (n : Nat) (m : Mem) (p : Ptr) (v : BitVec (8 * n)) (o : Oracle) (t : ObjTable)
    (h : checkCells t p n = .ok ()) : (Sea.store n m p v).run' o t = .ok (m.writeBytes p n v, t) := by
  simp [Sea.store, Sea.run', ReaderT.run, StateT.run, h]

theorem run'_load (n : Nat) (m : Mem) (p : Ptr) (o : Oracle) (t : ObjTable)
    (h : checkCells t p n = .ok ()) (hb : m.bitsOnly p n = true) :
    (Sea.load n m p).run' o t = .ok (m.readBytes p n, t) := by
  simp [Sea.load, Sea.run', ReaderT.run, StateT.run, h, hb]

/-! ## The hypotheses of the summary theorem -/

theorem body_keepsTable (p : Ptr) (s : BitVec 64 × Mem) : KeepsTable (body p s) := by
  intro o t a t' h
  unfold body at h
  split at h
  · rw [run'_bind] at h
    cases hc : checkCells t (p.add s.1) 1 with
    | error e => simp [Sea.store, Sea.run', ReaderT.run, StateT.run, hc] at h
    | ok u =>
      rw [run'_store _ _ _ _ _ _ hc] at h
      cases h; rfl
  · cases h; rfl

theorem body_dependsOn (p : Ptr) (s : BitVec 64 × Mem) : DependsOn Keys.none (body p s) := by
  refine Ignores.of_run (fun o' o t => ?_) _
  unfold body
  split <;> rfl

/-- The keys the havoc reads: sites 1 and 2 at `[]`. -/
def havocKeys : Keys := fun c s => c = [] ∧ (s = 1 ∨ s = 2)

theorem havoc_dependsOn (p : Ptr) : DependsOn havocKeys (havoc p) := by
  intro o' o t ha
  have h1 := (ha.2 [] 1 fun h => h ⟨rfl, .inl rfl⟩).1
  have h2 := (ha.2 [] 2 fun h => h ⟨rfl, .inr rfl⟩).2
  simp only [havoc, run'_bind, run'_nondet, run'_memNondet, run'_pure, Oracle.scalar, Oracle.cell,
    h1, h2]

/-- An oracle on which the havoc returns `(i, m)`, for a clean `m`, with
the interpretation `I` of the `sea.fp` ops. -/
def havocOracle (i : BitVec 64) (m : Mem) (I : FPInterp) : Oracle :=
  ({ Oracle.ofFlat (fun _ w => 0#w) (fun _ => m.byte) with fp := I }).setScalar 1 64 i

theorem havocs : HavocsFrom inv havoc body (Keys.none.union havocKeys) :=
  havocsFrom_of_footprints (fun p s => body_dependsOn p s) (fun p => havoc_dependsOn p)
    (fun _ _ h _ => h)
    (fun _ s t I hs => ⟨havocOracle s.1 s.2 I, rfl, by
      simp only [havoc, run'_bind, run'_nondet, run'_memNondet, run'_pure, havocOracle,
        Oracle.scalar_setScalar]
      show Except.ok ((s.1, ({ byte := s.2.byte } : Mem)), t) = .ok (s, t)
      rw [hs.2.1.eq]⟩)

/-! ## The summarized program is safe -/

/-- One step keeps the invariant. -/
theorem inv_step (p : Ptr) (i : BitVec 64) (m : Mem) (h : inv p (i, m)) (hi : i < 16) :
    inv p (i + 1, m.writeBytes (p.add i) 1 0) := by
  obtain ⟨-, hc, hz⟩ := h
  refine ⟨by bv_omega, ?_, fun j hj => ?_⟩
  · exact hc.writeByte _ _
  · simp only [Mem.writeBytes, Mem.byte_writeByte, Ptr.add_obj, Ptr.add_off]
    by_cases hji : j = i
    · subst hji; simp
    · have : ¬ (p.off + j = p.off + i) := fun h => hji (by bv_omega)
      simp only [this, and_false, ↓reduceIte]
      exact hz j (by bv_omega)

/-- The body on the fresh object of `fill`: every store is in bounds. -/
theorem body_run_fresh (c : Nat) (t : ObjTable) (i : BitVec 64) (m : Mem) (w : Oracle) :
    (body ⟨.mk .heap 1 c, 0⟩ (i, m)).run' w (t.push ⟨.mk .heap 1 c, 16⟩) =
      if i < 16 then
        .ok (.next (i + 1, m.writeBytes (Ptr.add ⟨.mk .heap 1 c, 0⟩ i) 1 0),
          t.push ⟨.mk .heap 1 c, 16⟩)
      else .ok (.exit m, t.push ⟨.mk .heap 1 c, 16⟩) := by
  unfold body
  by_cases hi : i < 16
  · simp only [hi, ↓reduceIte, run'_bind]
    rw [run'_store]
    · rfl
    · exact checkCells_push_self t .heap 1 c 16 (0 + i) 1 fun k hk => by
        have : k = 0 := by omega
        subst this; simp only [BitVec.ofNat_eq_ofNat]; bv_omega
  · simp only [hi, ↓reduceIte]; rfl

/-- The summary on the fresh object of `fill`: it exits with a memory
whose first 16 cells from `p` are 0, or it blocks. -/
theorem summary_run (c : Nat) (t : ObjTable) (m0 : Mem) (hm0 : Clean m0) (v : Oracle) :
    (summary inv 3 havoc body ⟨.mk .heap 1 c, 0⟩ (0, m0)).run' v (t.push ⟨.mk .heap 1 c, 16⟩)
        = .error .blocked ∨
      ∃ m, (summary inv 3 havoc body ⟨.mk .heap 1 c, 0⟩ (0, m0)).run' v
          (t.push ⟨.mk .heap 1 c, 16⟩) = .ok (m, t.push ⟨.mk .heap 1 c, 16⟩) ∧
        inv ⟨.mk .heap 1 c, 0⟩ (16, m) := by
  have h0 : inv ⟨.mk .heap 1 c, 0⟩ (0, m0) :=
    ⟨by show (0 : BitVec 64) ≤ 16; decide, hm0, fun j hj => absurd hj (by simp)⟩
  have hh : ∀ w t, (havoc ⟨.mk .heap 1 c, 0⟩).run' w t =
      .ok ((w.scalar 1 64, ({ byte := w.cell 2 } : Mem)), t) := fun _ _ => rfl
  simp only [summary, summaryIter, run'_bind, run'_check, h0, decide_true, ↓reduceIte,
    run'_atCtx, hh, run'_assume]
  generalize (v.shift [.summary]).scalar 1 64 = i
  generalize ({ byte := (v.shift [.summary]).cell 2 } : Mem) = m
  by_cases hi : inv ⟨.mk .heap 1 c, 0⟩ (i, m)
  · simp only [decide_eq_true hi, ↓reduceIte, body_run_fresh]
    by_cases hlt : i < 16
    · simp only [hlt, ↓reduceIte, run'_bind, run'_check, decide_eq_true (inv_step _ _ _ hi hlt)]
      exact Or.inl rfl
    · have : i = 16 := by have := hi.1; simp only at this; bv_omega
      subst this
      simp only [hlt, ↓reduceIte]
      exact Or.inr ⟨m, rfl, hi⟩
  · simp only [decide_eq_false hi]
    exact Or.inl rfl

theorem fillSum_safe : Sea.Safe fillSum := by
  rw [safe_iff_run]
  intro o t e he
  simp only [fillSum, run'_bind, run'_memNondet, run'_malloc] at he
  rcases summary_run (t.allocCount .heap 1 + 1) t ({ byte := o.cell 0 } : Mem) ⟨rfl, rfl⟩ o with h | ⟨m, h, hinv⟩ <;>
    rw [h] at he
  · cases he; rfl
  · simp only at he
    have hcheck := checkCells_push_self t .heap 1 (t.allocCount .heap 1 + 1) 16 (0 + 5) 1
      fun k hk => by
        have : k = 0 := by omega
        subst this; decide
    have hbits : m.bitsOnly (Ptr.add ⟨.mk .heap 1 (t.allocCount .heap 1 + 1), 0⟩ 5) 1 = true :=
      Mem.bitsOnly_of_noPtr _ _ _ fun o x => by rw [hinv.2.1.1]
    rw [run'_load 1 m (Ptr.add ⟨.mk .heap 1 (t.allocCount .heap 1 + 1), 0⟩ 5) o _ hcheck hbits] at he
    have hz := hinv.2.2 5 (by show (5 : BitVec 64) < 16; decide)
    simp only [Mem.readBytes, Ptr.add_obj, Ptr.add_off] at he hz
    rw [hz] at he
    simp at he

/-! ## The program refines its summary -/

theorem fill_refines (fuel : Nat) :
    Refines (Keys.none.union (Keys.none.union
        (((Keys.none.union havocKeys).under [.summary]).union Keys.none)))
      (fill fuel) fillSum :=
  (Refines.refl _).bind (fun m0 =>
    (Refines.refl _).bind (fun p =>
      (summary_refines body_keepsTable havocs fuel p (0, m0)).bind
        (fun _ => Refines.refl _) (Ignores.none _)
        (fun _ => Ignores.of_run (fun _ _ _ => rfl) _))
      (Ignores.of_run (fun _ _ _ => rfl) _) (fun _ => Ignores.none _))
    (Ignores.memNondet 0 (by simp [Keys.union, Keys.under, Keys.none]))
    (fun _ => Ignores.none _)

/-- The memset loop is safe at every fuel: partial correctness. -/
theorem fill_safe (fuel : Nat) : Sea.Safe (fill fuel) :=
  (fill_refines fuel).safe fillSum_safe

end SeaBed.Examples.MemsetLoop
