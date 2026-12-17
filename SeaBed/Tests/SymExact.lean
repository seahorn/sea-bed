-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Sym

/-!
# Tests and regressions for `SeaBed.Sym.Exact`

Exercises the secondary proved-exact typed VC core (`SeaBed.Sym.Exact`) on:
1. `./sym_concat.mlir` loaded via `sea_deep_file` (`ConcatCheck`), plus
   `ConcatAdd` and an unsafe `ConcatNe` control (`¬ Sea.Safe`).
2. `EdgeCopy` — edge copying across `br` and permuted caller `Rd` witnesses
   reconciled via `reads_agree` + `parameter_read_iff` + `block_exact`.
3. `RelatedBlock` — exact characterization
   `SafeAt Related.A lf 1 .top 1 #[.bool x, .bool y, old] Q o t ↔ (x = y ∧ Q () t)`
   via `block_exact`, `arbitrary_post`, unequal-input refutation, and
   `apply_positional_eq`.
4. `WideExact` — 32-op chain proved via `safe_iff_vc` with zero `Rd.frame_ne`
   proof transports.
-/

namespace SeaBed.Tests.SymExact

open SeaBed SeaBed.Deep SeaBed.Sym.Deep SeaBed.Sym.Exact

private theorem blockIdx_lt {α : Type} {xs : Array α} {b : Nat} {blk : α}
    (hb : xs[b]? = some blk) : b < xs.size :=
  (Array.getElem?_eq_some_iff.mp hb).1

/-! ## 1. `concat` width checks (`./sym_concat.mlir`, `ConcatAdd`, `ConcatNe`) -/

section ConcatExact

sea_deep_file ExactConcatCheck "./sym_concat.mlir"

private def concatCheckKmap : Nat → Option Kind
  | 0 => some (.bv 8)
  | 1 => some (.bv 16)
  | 2 => some .bool
  | _ => none

private theorem concatCheck_wf :
    ProgWF ExactConcatCheck.A concatCheckKmap (fun _ => 1) (fun _ _ => False) where
  nonempty := by delta ExactConcatCheck.A; decide
  entryDef := fun _ h => h
  blocks := by
    intro b blk hb
    have h0 : b = 0 := by
      have hlt : b < ExactConcatCheck.A.blocks.size := blockIdx_lt hb
      have hsz : ExactConcatCheck.A.blocks.size = 1 := by delta ExactConcatCheck.A; rfl
      omega
    subst h0
    delta ExactConcatCheck.A ExactConcatCheck.L0 ExactConcatCheck.L1 ExactConcatCheck.B0 at hb ⊢
    simp only [List.getElem?_toArray, List.getElem?_cons_zero] at hb
    cases hb
    refine ⟨Nat.le_refl _, (fun x => x = 2 ∨ x = 1 ∨ x = 0 ∨ False), ?_, .halt _⟩
    refine .eff (some 0) (.nondet 8 0) [] _ _ _ (fun d hd => by cases hd; decide)
      (.nondet 0 8 0 rfl) ?_
    refine .pure 1 (.concat 8 8) [0, 0] _ _ _ (by decide)
      (.concat 8 8 16 0 0 rfl (Or.inl rfl) (Or.inl rfl) rfl rfl rfl) ?_
    refine .pure 2 (.icmp .eq 16) [1, 1] _ _ _ (by decide)
      (.icmpBv .eq 16 1 1 (Or.inl rfl) (Or.inl rfl) rfl rfl rfl) ?_
    refine .eff none (.check 0) [2] _ _ _ (fun _ hd => by cases hd)
      (.check 0 2 (Or.inl rfl) rfl) .nil

theorem concat_check_exact_safe : Sea.Safe ExactConcatCheck.A.denote := by
  refine (safe_iff_vc concatCheck_wf (by delta ExactConcatCheck.A; decide) _).mpr (fun o t => ?_)
  let σ0 := TState.zero concatCheckKmap
  let v0 : BitVec 8 := o.scalar 0 8
  let σ1 := σ0.set 0 rfl v0
  let v1 : BitVec 16 := v0 ++ v0
  let σ2 := σ1.set 1 rfl v1
  let v2 : Bool := Sea.Pred.eq.eval v1 v1
  let σ3 := σ2.set 2 rfl v2
  have h10 : σ1.get 0 (.bv 8) rfl = v0 := TState.get_set_self (k := .bv 8) σ0 0 rfl v0
  have h21 : σ2.get 1 (.bv 16) rfl = v1 := TState.get_set_self (k := .bv 16) σ1 1 rfl v1
  have h32 : σ3.get 2 .bool rfl = v2 := TState.get_set_self (k := .bool) σ2 2 rfl v2
  refine ⟨.assert (v2 = true) (.post (fun _ _ => True) t), rfl, ?_⟩
  · simp [VC.eval, v2, Sea.Pred.eval]

sea_deep_text ExactConcatAdd "
\"builtin.module\"() ({
\"sea.program\"() <{sym_name = \"concat_add\"}> ({
%0 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
%1 = \"sea.concat\"(%0, %0) : (i8, i8) -> i16
%2 = \"sea.add\"(%1, %1) : (i16, i16) -> i16
%3 = \"sea.const\"() <{value = 514 : i16}> : () -> i16
%4 = \"sea.icmp\"(%2, %3) <{predicate = 0 : i64}> : (i16, i16) -> i1
\"sea.assert\"(%4) : (i1) -> ()
\"sea.halt\"() : () -> ()
}) : () -> ()
}) : () -> ()"

private def concatAddKmap : Nat → Option Kind
  | 0 => some (.bv 8)
  | 1 => some (.bv 16)
  | 2 => some (.bv 16)
  | 3 => some (.bv 16)
  | 4 => some .bool
  | _ => none

private theorem concatAdd_wf :
    ProgWF ExactConcatAdd.A concatAddKmap (fun _ => 1) (fun _ _ => False) where
  nonempty := by delta ExactConcatAdd.A; decide
  entryDef := fun _ h => h
  blocks := by
    intro b blk hb
    have h0 : b = 0 := by
      have hlt : b < ExactConcatAdd.A.blocks.size := blockIdx_lt hb
      have hsz : ExactConcatAdd.A.blocks.size = 1 := by delta ExactConcatAdd.A; rfl
      omega
    subst h0
    delta ExactConcatAdd.A ExactConcatAdd.L0 ExactConcatAdd.L1 ExactConcatAdd.B0 at hb ⊢
    simp only [List.getElem?_toArray, List.getElem?_cons_zero] at hb
    cases hb
    refine ⟨Nat.le_refl _, (fun x => x = 4 ∨ x = 3 ∨ x = 2 ∨ x = 1 ∨ x = 0 ∨ False), ?_, .halt _⟩
    refine .pure 0 (.const (.bv 8 1#8)) [] _ _ _ (by decide) (.constBv 8 1#8 rfl) ?_
    refine .pure 1 (.concat 8 8) [0, 0] _ _ _ (by decide)
      (.concat 8 8 16 0 0 rfl (Or.inl rfl) (Or.inl rfl) rfl rfl rfl) ?_
    refine .pure 2 (.bin .add 16) [1, 1] _ _ _ (by decide)
      (.bin .add 16 1 1 (Or.inl rfl) (Or.inl rfl) rfl rfl rfl) ?_
    refine .pure 3 (.const (.bv 16 514#16)) [] _ _ _ (by decide) (.constBv 16 514#16 rfl) ?_
    refine .pure 4 (.icmp .eq 16) [2, 3] _ _ _ (by decide)
      (.icmpBv .eq 16 2 3 (Or.inr (Or.inl rfl)) (Or.inl rfl) rfl rfl rfl) ?_
    refine .eff none (.check 0) [4] _ _ _ (fun _ hd => by cases hd)
      (.check 0 4 (Or.inl rfl) rfl) .nil

theorem concat_add_exact_safe : Sea.Safe ExactConcatAdd.A.denote := by
  refine (safe_iff_vc concatAdd_wf (by delta ExactConcatAdd.A; decide) _).mpr (fun o t => ?_)
  let σ0 := TState.zero concatAddKmap
  let σ1 := σ0.set 0 rfl (1#8)
  let σ2 := σ1.set 1 rfl (1#8 ++ 1#8)
  let v2 : BitVec 16 := BinK.add.eval (1#8 ++ 1#8) (1#8 ++ 1#8)
  let σ3 := σ2.set 2 rfl v2
  let σ4 := σ3.set 3 rfl (514#16)
  let v4 : Bool := Sea.Pred.eq.eval v2 (514#16)
  let σ5 := σ4.set 4 rfl v4
  have h10 : σ1.get 0 (.bv 8) rfl = 1#8 := TState.get_set_self (k := .bv 8) σ0 0 rfl (1#8)
  have h21 : σ2.get 1 (.bv 16) rfl = 1#8 ++ 1#8 :=
    TState.get_set_self (k := .bv 16) σ1 1 rfl (1#8 ++ 1#8)
  have h32 : σ3.get 2 (.bv 16) rfl = v2 := TState.get_set_self (k := .bv 16) σ2 2 rfl v2
  have h42 : σ4.get 2 (.bv 16) rfl = v2 := by
    rw [TState.get_set_ne (dst := 3) (x := 2) (kd := .bv 16) (kx := .bv 16) σ3 rfl rfl (514#16)
      (by decide), h32]
  have h43 : σ4.get 3 (.bv 16) rfl = 514#16 := TState.get_set_self (k := .bv 16) σ3 3 rfl (514#16)
  have h54 : σ5.get 4 .bool rfl = v4 := TState.get_set_self (k := .bool) σ4 4 rfl v4
  refine ⟨.assert (v4 = true) (.post (fun _ _ => True) t), rfl, ?_⟩
  · simp [VC.eval]; decide

sea_deep_text ExactConcatNe "
\"builtin.module\"() ({
\"sea.program\"() <{sym_name = \"concat_ne\"}> ({
%0 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
%1 = \"sea.concat\"(%0, %0) : (i8, i8) -> i16
%2 = \"sea.const\"() <{value = 257 : i16}> : () -> i16
%3 = \"sea.icmp\"(%1, %2) <{predicate = 1 : i64}> : (i16, i16) -> i1
\"sea.assert\"(%3) : (i1) -> ()
\"sea.halt\"() : () -> ()
}) : () -> ()
}) : () -> ()"

private def concatNeKmap : Nat → Option Kind
  | 0 => some (.bv 8)
  | 1 => some (.bv 16)
  | 2 => some (.bv 16)
  | 3 => some .bool
  | _ => none

private theorem concatNe_wf :
    ProgWF ExactConcatNe.A concatNeKmap (fun _ => 1) (fun _ _ => False) where
  nonempty := by delta ExactConcatNe.A; decide
  entryDef := fun _ h => h
  blocks := by
    intro b blk hb
    have h0 : b = 0 := by
      have hlt : b < ExactConcatNe.A.blocks.size := blockIdx_lt hb
      have hsz : ExactConcatNe.A.blocks.size = 1 := by delta ExactConcatNe.A; rfl
      omega
    subst h0
    delta ExactConcatNe.A ExactConcatNe.L0 ExactConcatNe.L1 ExactConcatNe.B0 at hb ⊢
    simp only [List.getElem?_toArray, List.getElem?_cons_zero] at hb
    cases hb
    refine ⟨Nat.le_refl _, (fun x => x = 3 ∨ x = 2 ∨ x = 1 ∨ x = 0 ∨ False), ?_, .halt _⟩
    refine .pure 0 (.const (.bv 8 1#8)) [] _ _ _ (by decide) (.constBv 8 1#8 rfl) ?_
    refine .pure 1 (.concat 8 8) [0, 0] _ _ _ (by decide)
      (.concat 8 8 16 0 0 rfl (Or.inl rfl) (Or.inl rfl) rfl rfl rfl) ?_
    refine .pure 2 (.const (.bv 16 257#16)) [] _ _ _ (by decide) (.constBv 16 257#16 rfl) ?_
    refine .pure 3 (.icmp .ne 16) [1, 2] _ _ _ (by decide)
      (.icmpBv .ne 16 1 2 (Or.inr (Or.inl rfl)) (Or.inl rfl) rfl rfl rfl) ?_
    refine .eff none (.check 0) [3] _ _ _ (fun _ hd => by cases hd)
      (.check 0 3 (Or.inl rfl) rfl) .nil

theorem concat_ne_unsafe : ¬ Sea.Safe ExactConcatNe.A.denote := by
  intro hsafe
  have hvc := (safe_iff_vc concatNe_wf (by delta ExactConcatNe.A; decide) _).mp hsafe
  let o0 : Oracle :=
    { scalarAt := fun _ _ w => 0#w
      cellAt := fun _ _ _ _ => 0#8
      wcellAt := fun _ _ w _ _ => 0#w
      fp := .zero }
  obtain ⟨vc, hgen, heval⟩ := hvc o0 ObjTable.empty
  let σ0 := TState.zero concatNeKmap
  let σ1 := σ0.set 0 rfl (1#8)
  let σ2 := σ1.set 1 rfl (1#8 ++ 1#8)
  let σ3 := σ2.set 2 rfl (257#16)
  let v3 : Bool := Sea.Pred.ne.eval (1#8 ++ 1#8) (257#16)
  let σ4 := σ3.set 3 rfl v3
  have h10 : σ1.get 0 (.bv 8) rfl = 1#8 := TState.get_set_self (k := .bv 8) σ0 0 rfl (1#8)
  have h21 : σ2.get 1 (.bv 16) rfl = 1#8 ++ 1#8 :=
    TState.get_set_self (k := .bv 16) σ1 1 rfl (1#8 ++ 1#8)
  have h31 : σ3.get 1 (.bv 16) rfl = 1#8 ++ 1#8 := by
    rw [TState.get_set_ne (dst := 2) (x := 1) (kd := .bv 16) (kx := .bv 16) σ2 rfl rfl (257#16)
      (by decide), h21]
  have h32 : σ3.get 2 (.bv 16) rfl = 257#16 := TState.get_set_self (k := .bv 16) σ2 2 rfl (257#16)
  have h43 : σ4.get 3 .bool rfl = v3 := TState.get_set_self (k := .bool) σ3 3 rfl v3
  have hgen' :
      genProgVC? ExactConcatNe.A concatNeKmap o0 ObjTable.empty =
        some (.assert (v3 = true) (.post (fun _ _ => True) ObjTable.empty)) := rfl
  rw [hgen'] at hgen
  cases hgen
  exact (by decide : v3 ≠ true) heval.1

end ConcatExact

/-! ## 2. Edge copies and permuted caller `Rd` witnesses -/

section EdgeCopyExact

sea_deep_text ExactEdgeCopy "
\"builtin.module\"() ({
\"sea.program\"() <{sym_name = \"edge_copy\"}> ({
%0 = \"sea.const\"() <{value = true}> : () -> i1
\"sea.br\"()[^bb1] : () -> ()
^bb1:
\"sea.br\"(%0)[^bb2] : (i1) -> ()
^bb2(%1: i1):
\"sea.assert\"(%1) : (i1) -> ()
\"sea.halt\"() : () -> ()
}) : () -> ()
}) : () -> ()"

private def edgeCopyKmap : Nat → Option Kind
  | 0 => some .bool
  | 1 => some .bool
  | _ => none

private def edgeCopyRank : Nat → Nat
  | 0 => 3
  | 1 => 2
  | _ => 1

private def edgeCopyDefdAt : Nat → Nat → Prop
  | 0, _ => False
  | 1, x => x = 0
  | 2, x => x = 1
  | _, _ => False

private theorem edgeCopy_wf :
    ProgWF ExactEdgeCopy.A edgeCopyKmap edgeCopyRank edgeCopyDefdAt where
  nonempty := by delta ExactEdgeCopy.A; decide
  entryDef := fun _ h => h
  blocks := by
    intro b blk hb
    have hlt : b < 3 := by
      have h1 : b < ExactEdgeCopy.A.blocks.size := blockIdx_lt hb
      have h2 : ExactEdgeCopy.A.blocks.size = 3 := by delta ExactEdgeCopy.A; rfl
      omega
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
    · delta ExactEdgeCopy.A ExactEdgeCopy.L0 ExactEdgeCopy.L1 ExactEdgeCopy.L2 ExactEdgeCopy.L3 ExactEdgeCopy.B0 at hb ⊢
      simp only [List.getElem?_toArray, List.getElem?_cons_zero] at hb
      cases hb
      refine ⟨by decide, (fun x => x = 0 ∨ False), ?_, .br 1 [] (by decide) (by decide)
          (fun blkD hD => ?_)⟩
      · exact .pure 0 (.const (.bool true)) [] _ _ _ (by decide)
          (.constBool true rfl) .nil
      · have hp : blkD.params = [] := by
          simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero] at hD
          cases hD
          rfl
        rw [hp]
        exact ⟨.nil, rfl, (fun _ _ hm => nomatch hm), fun x hx => Or.inr (Or.inl hx)⟩
    · delta ExactEdgeCopy.A ExactEdgeCopy.L0 ExactEdgeCopy.L1 ExactEdgeCopy.L2 ExactEdgeCopy.L3 ExactEdgeCopy.B1 at hb ⊢
      simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero] at hb
      cases hb
      refine ⟨by decide, (fun x => x = 0), .nil, .br 2 [0] (by decide) (by decide)
          (fun blkD hD => ?_)⟩
      have hp : blkD.params = [1] := by
        simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero] at hD
        cases hD
        rfl
      rw [hp]
      exact ⟨by decide, rfl,
        (fun q a hm => by
          simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
            or_false, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          exact ⟨by decide, rfl, .bool, rfl, rfl, Or.inl rfl⟩),
        fun x hx => Or.inl (by simp [edgeCopyDefdAt] at hx; simp [hx])⟩
    · delta ExactEdgeCopy.A ExactEdgeCopy.L0 ExactEdgeCopy.L1 ExactEdgeCopy.L2 ExactEdgeCopy.L3 ExactEdgeCopy.B2 at hb ⊢
      simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero] at hb
      cases hb
      refine ⟨by decide, (fun x => x = 1), ?_, .halt _⟩
      exact .eff none (.check 0) [1] _ _ _ (fun _ hd => by cases hd) (.check 0 1 rfl rfl) .nil

theorem edge_copy_permuted_rd (env : Env) (o : Oracle) (t : ObjTable) (v : Val)
    (hs : env.size = 2) (hu : Rd env 0 v) (ht : Rd env 0 (.bool true)) :
    SafeAt ExactEdgeCopy.A 0 2 .top 1 env (fun _ _ => True) o t ∧ v = .bool true := by
  let σ : TState edgeCopyKmap := (TState.zero edgeCopyKmap).set 0 rfl true
  have hreal : Realizes ExactEdgeCopy.A.slots edgeCopyKmap (edgeCopyDefdAt 1) env σ := by
    refine ⟨hs, fun x k hx hk => ?_⟩
    subst hx
    simp only [edgeCopyKmap] at hk
    cases hk
    have h0 : σ.get 0 .bool hk = true := TState.get_set_self (k := .bool) _ 0 rfl true
    simpa [Kind.toVal, h0] using ht
  let vc := VC.assert (true = true) (.post (fun _ _ => True) t)
  have hgen :
      genBlockVC? ExactEdgeCopy.A edgeCopyKmap 2 1 σ o t (fun _ _ => True) = some vc := rfl
  exact ⟨(block_exact (lf := 0) edgeCopy_wf (b := 1) (by decide) (by decide) hreal hgen).mpr ⟨rfl, trivial⟩,
    reads_agree hu ht⟩

example (src dst : Env) (h : Cert.ParSat src dst [1] [0]) (b : Bool) :
    Rd dst 1 (.bool b) ↔ Rd src 0 (.bool b) :=
  parameter_read_iff h (.bool b)

end EdgeCopyExact

/-! ## 3. Exact block equivalence, arbitrary postcondition, and positional apply -/

section RelatedExact

sea_deep_text ExactRelated "
\"builtin.module\"() ({
\"sea.program\"() <{sym_name = \"related\"}> ({
%0 = \"sea.const\"() <{value = true}> : () -> i1
%1 = \"sea.const\"() <{value = true}> : () -> i1
\"sea.br\"()[^bb1] : () -> ()
^bb1:
%2 = \"sea.icmp\"(%0, %1) <{predicate = 0 : i64}> : (i1, i1) -> i1
\"sea.assert\"(%2) : (i1) -> ()
\"sea.halt\"() : () -> ()
}) : () -> ()
}) : () -> ()"

private def relKmap : Nat → Option Kind
  | 0 => some .bool
  | 1 => some .bool
  | 2 => some .bool
  | _ => none

private def relRank : Nat → Nat
  | 0 => 2
  | _ => 1

private def relDefdAt : Nat → Nat → Prop
  | 0, _ => False
  | 1, x => x = 0 ∨ x = 1
  | _, _ => False

private theorem related_wf : ProgWF ExactRelated.A relKmap relRank relDefdAt where
  nonempty := by delta ExactRelated.A; decide
  entryDef := fun _ h => h
  blocks := by
    intro b blk hb
    have hlt : b < 2 := by
      have h1 : b < ExactRelated.A.blocks.size := blockIdx_lt hb
      have h2 : ExactRelated.A.blocks.size = 2 := by delta ExactRelated.A; rfl
      omega
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · delta ExactRelated.A ExactRelated.L0 ExactRelated.L1 ExactRelated.L2 ExactRelated.B0 at hb ⊢
      simp only [List.getElem?_toArray, List.getElem?_cons_zero] at hb
      cases hb
      refine ⟨by decide, (fun x => x = 1 ∨ x = 0 ∨ False), ?_, .br 1 [] (by decide) (by decide)
          (fun blkD hD => ?_)⟩
      · refine .pure 0 (.const (.bool true)) [] _ _ _ (by decide)
          (.constBool true rfl) ?_
        exact .pure 1 (.const (.bool true)) [] _ _ _ (by decide)
          (.constBool true rfl) .nil
      · have hp : blkD.params = [] := by
          simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero] at hD
          cases hD
          rfl
        rw [hp]
        exact ⟨.nil, rfl, (fun _ _ hm => nomatch hm),
          fun x hx => Or.inr (hx.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inl h))⟩
    · delta ExactRelated.A ExactRelated.L0 ExactRelated.L1 ExactRelated.L2 ExactRelated.B1 at hb ⊢
      simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero] at hb
      cases hb
      refine ⟨by decide, (fun x => x = 2 ∨ x = 0 ∨ x = 1), ?_, .halt _⟩
      refine .pure 2 (.boolCmp false) [0, 1] _ _ _ (by decide)
        (.boolCmp false 0 1 (Or.inl rfl) (Or.inr rfl) rfl rfl rfl) ?_
      exact .eff none (.check 0) [2] _ _ _ (fun _ hd => by cases hd)
        (.check 0 2 (Or.inl rfl) rfl) .nil

theorem equality_block_exact (lf : Nat) (x y : Bool) (old : Val)
    (Q : Unit → ObjTable → Prop) (o : Oracle) (t : ObjTable) :
    SafeAt ExactRelated.A lf 1 .top 1 #[.bool x, .bool y, old] Q o t ↔ (x = y ∧ Q () t) := by
  let σ0 := (TState.zero relKmap).set 0 rfl x
  let σ : TState relKmap := σ0.set 1 rfl y
  have h0 : σ.get 0 .bool rfl = x := by
    rw [TState.get_set_ne (dst := 1) (x := 0) (kd := .bool) (kx := .bool) σ0 rfl rfl y (by decide),
      TState.get_set_self (k := .bool) _ 0 rfl x]
  have h1 : σ.get 1 .bool rfl = y := TState.get_set_self (k := .bool) σ0 1 rfl y
  have hreal : Realizes ExactRelated.A.slots relKmap (relDefdAt 1) #[.bool x, .bool y, old] σ := by
    refine ⟨by delta ExactRelated.A; rfl, fun z kz hz hk => ?_⟩
    rcases hz with rfl | rfl
    · simp only [relKmap] at hk; cases hk
      change #[.bool x, .bool y, old][0]! = Val.bool (σ.get 0 .bool rfl)
      simp [h0]
    · simp only [relKmap] at hk; cases hk
      change #[.bool x, .bool y, old][1]! = Val.bool (σ.get 1 .bool rfl)
      simp [h1]
  let σ' := σ.set 2 rfl (x == y)
  have h2 : σ'.get 2 .bool rfl = (x == y) := TState.get_set_self (k := .bool) σ 2 rfl (x == y)
  let vc := VC.assert ((x == y) = true) (.post Q t)
  have hgen : genBlockVC? ExactRelated.A relKmap 1 1 σ o t Q = some vc := by
    dsimp only [genBlockVC?]
    delta ExactRelated.A ExactRelated.L0 ExactRelated.L1 ExactRelated.L2 ExactRelated.B1
    simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_cons_zero,
      genBodyVC?, evalPureTyped?, genTermVC?, Bool.false_eq_true, ↓reduceIte,
      TState.getBool?_eq σ 0 rfl, h0,
      TState.getBool?_eq σ 1 rfl, h1]
    rw [TState.setBool?_eq σ 2 rfl (x == y)]
    dsimp only
    rw [TState.getBool?_eq σ' 2 rfl, h2]
  refine (block_exact (lf := lf) related_wf (b := 1) (by decide) (by decide) hreal hgen).trans ?_
  have hz : (x == y) = true ↔ x = y := beq_iff_eq
  simp [vc, VC.eval, hz]

theorem arbitrary_post (lf : Nat) (x y : Bool) (old : Val)
    (Q : Unit → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hxy : x = y) (hq : Q () t) :
    SafeAt ExactRelated.A lf 1 .top 1 #[.bool x, .bool y, old] Q o t :=
  (equality_block_exact lf x y old Q o t).mpr ⟨hxy, hq⟩

theorem unequal_inputs_unsafe (lf : Nat) (x y : Bool) (old : Val)
    (Q : Unit → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hne : x ≠ y) :
    ¬ SafeAt ExactRelated.A lf 1 .top 1 #[.bool x, .bool y, old] Q o t :=
  fun h => hne ((equality_block_exact lf x y old Q o t).mp h).1

theorem positional_from_diagonal (lf : Nat) (x y : Bool) (old : Val)
    (Q : Unit → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hxy : x = y) (hq : Q () t) :
    SafeAt ExactRelated.A lf 1 .top 1 #[.bool x, .bool y, old] Q o t :=
  apply_positional_eq
    (fun a b => SafeAt ExactRelated.A lf 1 .top 1 #[.bool a, .bool b, old] Q o t)
    (fun b => (equality_block_exact lf b b old Q o t).mpr ⟨rfl, hq⟩)
    x y hxy

end RelatedExact

/-! ## 4. Wide chain proved with zero `Rd.frame_ne` proof transports -/

section WideExact

private def wideInstrs : Nat → List Instr
  | 0 => []
  | k + 1 =>
    wideInstrs k ++ [.pure (k + 1) (.bin .xor 8) [k, 0] false "wide"]

private def wideProg (n : Nat) : Prog where
  slots := n + 2
  blocks := #[{
    params := []
    observe := []
    body :=
      .eff (some 0) (.nondet 8 0) [] false "nondet" ::
        (wideInstrs n ++ [
          .pure (n + 1) (.icmp .eq 8) [n, n] false "cmp",
          .eff none (.check 0) [n + 1] false "check"
        ])
    term := .halt "halt"
  }]

private def wideKmap (n : Nat) (x : Nat) : Option Kind :=
  if x ≤ n then some (.bv 8)
  else if x = n + 1 then some .bool
  else none

private theorem wideTailWF (n : Nat) (defd : Nat → Prop) (hn : defd n) :
    BodyWF (n + 2) (wideKmap n) defd
      [.pure (n + 1) (.icmp .eq 8) [n, n] false "cmp",
       .eff none (.check 0) [n + 1] false "check"]
      (fun x => x = n + 1 ∨ defd x) := by
  have hkN : wideKmap n n = some (.bv 8) := by simp [wideKmap]
  have hkCmp : wideKmap n (n + 1) = some .bool := by simp [wideKmap]
  refine .pure (n + 1) (.icmp .eq 8) [n, n] false "cmp" _ (by omega)
    (.icmpBv .eq 8 n n hn hn hkN hkN hkCmp) ?_
  exact .eff none (.check 0) [n + 1] false "check" _ (fun _ hd => by cases hd)
    (.check 0 (n + 1) (Or.inl rfl) hkCmp) .nil

private theorem wideChainWF (n k : Nat) (hk : k ≤ n)
    (defd0 : Nat → Prop) (h0 : defd0 0)
    (cont : List Instr)
    (hcont : ∀ defd, defd k → defd 0 → ∃ defdEnd, BodyWF (n + 2) (wideKmap n) defd cont defdEnd) :
    ∃ defdEnd, BodyWF (n + 2) (wideKmap n) defd0 (wideInstrs k ++ cont) defdEnd := by
  induction k generalizing cont with
  | zero => exact hcont defd0 h0 h0
  | succ k ih =>
    have hkLe : k ≤ n := by omega
    have hkSlot : wideKmap n k = some (.bv 8) := by simp [wideKmap, hkLe]
    have h0Slot : wideKmap n 0 = some (.bv 8) := by simp [wideKmap]
    have hdSlot : wideKmap n (k + 1) = some (.bv 8) := by simp [wideKmap, hk]
    rw [wideInstrs, List.append_assoc, List.singleton_append]
    refine ih hkLe (.pure (k + 1) (.bin .xor 8) [k, 0] false "wide" :: cont) (fun defd hkD h0D => ?_)
    obtain ⟨defdEnd, hrest⟩ := hcont (fun x => x = k + 1 ∨ defd x) (Or.inl rfl) (Or.inr h0D)
    exact ⟨defdEnd, .pure (k + 1) (.bin .xor 8) [k, 0] false "wide" _ (by omega)
      (.bin .xor 8 k 0 hkD h0D hkSlot h0Slot hdSlot) hrest⟩

private theorem wideProg_wf (n : Nat) :
    ProgWF (wideProg n) (wideKmap n) (fun _ => 1)
      (fun b x => if b = 0 then False else x < n + 2) where
  nonempty := by simp [wideProg]
  entryDef := fun _ h => h
  blocks := by
    intro b blk hb
    have h0 : b = 0 := by
      have hlt : b < (wideProg n).blocks.size := blockIdx_lt hb
      have hsz : (wideProg n).blocks.size = 1 := rfl
      omega
    subst h0
    simp only [wideProg] at hb
    rw [List.getElem?_toArray, List.getElem?_cons_zero] at hb
    cases hb
    have h0Slot : wideKmap n 0 = some (.bv 8) := by simp [wideKmap]
    obtain ⟨defdEnd, hchain⟩ := wideChainWF n n (Nat.le_refl n) (fun x => x = 0 ∨ False)
      (Or.inl rfl)
      [.pure (n + 1) (.icmp .eq 8) [n, n] false "cmp",
       .eff none (.check 0) [n + 1] false "check"]
      (fun defd hnD _ => ⟨fun x => x = n + 1 ∨ defd x, wideTailWF n defd hnD⟩)
    refine ⟨Nat.le_refl _, defdEnd, ?_, .halt _⟩
    exact .eff (some 0) (.nondet 8 0) [] false "nondet" _
      (fun d hd => by cases hd; dsimp [wideProg]; omega) (.nondet 0 8 0 h0Slot) hchain

private theorem genBodyVC_wideChain (n k : Nat) (hk : k ≤ n)
    (σ : TState (wideKmap n)) (o : Oracle) (cont : List Instr)
    (kCont : TState (wideKmap n) → Option VC) :
    ∃ σ', genBodyVC? (wideKmap n) (wideInstrs k ++ cont) σ o kCont =
      genBodyVC? (wideKmap n) cont σ' o kCont := by
  induction k generalizing σ cont with
  | zero => exact ⟨σ, rfl⟩
  | succ k ih =>
    have hkLe : k ≤ n := by omega
    rw [wideInstrs, List.append_assoc, List.singleton_append]
    obtain ⟨σ1, hrec⟩ := ih hkLe σ (.pure (k + 1) (.bin .xor 8) [k, 0] false "wide" :: cont)
    have hkSlot : wideKmap n k = some (.bv 8) := by simp [wideKmap, hkLe]
    have h0Slot : wideKmap n 0 = some (.bv 8) := by simp [wideKmap]
    have hdSlot : wideKmap n (k + 1) = some (.bv 8) := by simp [wideKmap, hk]
    let vOut : BitVec 8 := BinK.xor.eval (σ1.get k (.bv 8) hkSlot) (σ1.get 0 (.bv 8) h0Slot)
    refine ⟨σ1.set (k + 1) hdSlot vOut, ?_⟩
    rw [hrec]
    simp only [genBodyVC?, evalPureTyped?,
      TState.getBv?_eq σ1 k 8 hkSlot,
      TState.getBv?_eq σ1 0 8 h0Slot]
    rw [TState.setBv?_eq σ1 (k + 1) 8 hdSlot vOut]

theorem wide_exact_safe (n : Nat) : Sea.Safe (wideProg n).denote := by
  refine (safe_iff_vc (wideProg_wf n) (by simp [wideProg]) _).mpr (fun o t => ?_)
  have h0Slot : wideKmap n 0 = some (.bv 8) := by simp [wideKmap]
  have hkN : wideKmap n n = some (.bv 8) := by simp [wideKmap]
  have hkCmp : wideKmap n (n + 1) = some .bool := by simp [wideKmap]
  have hblk0 : (wideProg n).blocks[0]? = some {
      params := []
      observe := []
      body :=
        .eff (some 0) (.nondet 8 0) [] false "nondet" ::
          (wideInstrs n ++ [
            .pure (n + 1) (.icmp .eq 8) [n, n] false "cmp",
            .eff none (.check 0) [n + 1] false "check"
          ])
      term := .halt "halt"
    } := rfl
  let σ0 := (TState.zero (wideKmap n)).set 0 h0Slot (o.scalar 0 8)
  obtain ⟨σMid, hchain⟩ := genBodyVC_wideChain n n (Nat.le_refl n) σ0 o
    [.pure (n + 1) (.icmp .eq 8) [n, n] false "cmp",
     .eff none (.check 0) [n + 1] false "check"]
    (fun σ' => genTermVC? (wideProg n) (wideKmap n) (.halt "halt") σ' t (fun _ _ => True)
      fun _ _ => none)
  let vCmp : Bool := Sea.Pred.eq.eval (σMid.get n (.bv 8) hkN) (σMid.get n (.bv 8) hkN)
  let σEnd := σMid.set (n + 1) hkCmp vCmp
  have hEnd : σEnd.get (n + 1) .bool hkCmp = vCmp := TState.get_set_self (k := .bool) σMid (n + 1) hkCmp vCmp
  refine ⟨.assert (vCmp = true) (.post (fun _ _ => True) t), ?_, ?_⟩
  · change genBlockVC? (wideProg n) (wideKmap n) 1 0 (TState.zero (wideKmap n)) o t (fun _ _ => True) = _
    dsimp only [genBlockVC?]
    rw [hblk0]
    simp only [genBodyVC?]
    rw [TState.setBv?_eq (TState.zero (wideKmap n)) 0 8 h0Slot (o.scalar 0 8)]
    dsimp only
    change genBodyVC? (wideKmap n)
        (wideInstrs n ++
          [.pure (n + 1) (.icmp .eq 8) [n, n] false "cmp",
           .eff none (.check 0) [n + 1] false "check"])
        σ0 o _ = _
    rw [hchain]
    simp only [genBodyVC?, evalPureTyped?, genTermVC?,
      TState.getBv?_eq σMid n 8 hkN]
    rw [TState.setBool?_eq σMid (n + 1) hkCmp vCmp]
    dsimp only
    rw [TState.getBool?_eq σEnd (n + 1) hkCmp, hEnd]
  · simp only [VC.eval, vCmp, Sea.Pred.eval, and_true]
    let xbv : BitVec 8 := σMid.get n (.bv 8) hkN
    exact beq_self_eq_true xbv

theorem wide_32_exact_safe : Sea.Safe (wideProg 32).denote :=
  wide_exact_safe 32

end WideExact

/-! ## 5. Axiom verification -/

/-- info: 'SeaBed.Sym.Exact.block_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SeaBed.Sym.Exact.block_coverage

/-- info: 'SeaBed.Sym.Exact.block_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SeaBed.Sym.Exact.block_exact

/-- info: 'SeaBed.Sym.Exact.safe_iff_vc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SeaBed.Sym.Exact.safe_iff_vc

/-- info: 'SeaBed.Tests.SymExact.concat_check_exact_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms concat_check_exact_safe

/-- info: 'SeaBed.Tests.SymExact.concat_ne_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms concat_ne_unsafe

/-- info: 'SeaBed.Tests.SymExact.edge_copy_permuted_rd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms edge_copy_permuted_rd

/-- info: 'SeaBed.Tests.SymExact.equality_block_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms equality_block_exact

/-- info: 'SeaBed.Tests.SymExact.wide_32_exact_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wide_32_exact_safe

end SeaBed.Tests.SymExact
