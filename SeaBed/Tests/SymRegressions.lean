-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Sym
import SeaBed.Deep.KernelRfl

/-!
# Self-contained regression suite for `SeaBed.Sym`

Covers every correctness, completeness, loader-safety, and termination fix:
1. All 4 repaired instruction rules (`extract`, `ptr.base`, `mem.nondet`, `alloca` i64 + narrow i16/i1).
2. 3-exit `sea.loop` (`ExitsTrue` + `ExitsNontrivial` preserving per-exit `hpost`).
3. Shifted-oracle `sea_deep_loop` (`LoopOracle`: proving exact exit value `(o.shift [.iter 0]).scalar 7 8`).
4. Nested single-exit `sea.loop` (`Nested`).
5. Multi-program selection/rejection (`sym_name` disambiguation + `#guard_msgs (error)`).
6. Per-path spec-cycle guard in both `sea_deep_vcgen` and `sea_passive_vcgen`.
7. Loop-safe `At<b>` contracts (`∀ lf fuel`, loop-aware `rank`, explicit `adapters [b]`).
8. Preservation of caller-supplied `Rd` / `EnvSize` / `FrameExcept` hypotheses in `cleanResidualVC` and `probeGrind`.
9. Preservation of caller hypotheses behind reducible abbreviations (`BlockObligation`).
10. Multi-predecessor `FrameExcept` resolution independent of hypothesis order (and cycle-safe).
11. Nested outer quantifiers around reducible abbreviations (`∀ env, BlockObligation env o t`).
12. Shape-aware `Rd` resolution (`Val` vs `.bool true`) and DAG-linear visited tracking over overlapping diamonds.
13. Definitional bit-vector width matching across `concat` (`./sym_concat.mlir` & arithmetic).
14. Preservation of alternate `Rd` witnesses across `Term.br` edges and backtracking relational specs.
-/

namespace SeaBed.Tests.SymRegressions

open SeaBed SeaBed.Deep SeaBed.Sym.Deep

/-! ## 1. Repaired instruction rules (`extract`, `ptr.base`, `mem.nondet`, `alloca`) -/

section Ops

sea_deep_text ExtractOp "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"extract\"}> ({
    %0 = \"sea.const\"() <{value = 42 : i16}> : () -> i16
    %1 = \"sea.extract\"(%0) <{low = 4 : i64}> : (i16) -> i8
    %2 = \"sea.const\"() <{value = 2 : i8}> : () -> i8
    %3 = \"sea.icmp\"(%1, %2) <{predicate = 0 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%3) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

theorem extract_safe : Sea.Safe ExtractOp.A.denote := by sea_deep_vcgen

/-- info: 'SeaBed.Tests.SymRegressions.extract_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extract_safe

sea_deep_text PtrBaseOp "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"ptr_base\"}> ({
    %0 = \"sea.ptr.null\"() : () -> !sea.ptr<64>
    %1 = \"sea.ptr.base\"(%0) : (!sea.ptr<64>) -> !sea.ptr<64>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

theorem ptrBase_safe : Sea.Safe PtrBaseOp.A.denote := by sea_deep_vcgen

sea_deep_text MemNondetOp "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"mem_nondet\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

theorem memNondet_safe : Sea.Safe MemNondetOp.A.denote := by sea_deep_vcgen

sea_deep_text AllocaOp "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"alloca_widths\"}> ({
    %0 = \"sea.const\"() <{value = 32 : i64}> : () -> i64
    %1 = \"sea.alloca\"(%0) <{align = 8 : i64, site = 5 : i64}> : (i64) -> !sea.ptr<64>
    %2 = \"sea.const\"() <{value = 16 : i16}> : () -> i16
    %3 = \"sea.alloca\"(%2) <{align = 4 : i64, site = 6 : i64}> : (i16) -> !sea.ptr<64>
    %4 = \"sea.const\"() <{value = true}> : () -> i1
    %5 = \"sea.alloca\"(%4) <{align = 1 : i64, site = 7 : i64}> : (i1) -> !sea.ptr<64>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

theorem alloca_safe : Sea.Safe AllocaOp.A.denote := by sea_deep_vcgen

/-- info: 'SeaBed.Tests.SymRegressions.alloca_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alloca_safe

end Ops

/-! ## 2. Multi-exit loops (`ExitsTrue` + `ExitsNontrivial` using `hpost`) -/

section MultiExit

sea_deep_text ExitsTrue "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"exits_true\"}> ({
    %0 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %1 = \"sea.const\"() <{value = true}> : () -> i1
    \"sea.loop\"(%0, %1)[^bb1, ^bb2, ^bb3] <{operandSegmentSizes = array<i32: 2, 0>}> ({
    ^bb0(%arg0: i8, %arg1: i1):
      %6 = \"sea.nondet\"() <{callee = \"v\", site = 3 : i64}> : () -> i8
      %7 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
      %8 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
      %9 = \"sea.const\"() <{value = 2 : i8}> : () -> i8
      %10 = \"sea.icmp\"(%6, %7) <{predicate = 0 : i64}> : (i8, i8) -> i1
      \"sea.cond_br\"(%10)[^bb3, ^bb1] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb1:
      %11 = \"sea.icmp\"(%6, %8) <{predicate = 0 : i64}> : (i8, i8) -> i1
      \"sea.cond_br\"(%11)[^bb4, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb2:
      %12 = \"sea.icmp\"(%6, %9) <{predicate = 0 : i64}> : (i8, i8) -> i1
      \"sea.cond_br\"(%12)[^bb5, ^bb6] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb3:
      \"sea.loop.exit\"(%arg0) <{exit = 0 : i64}> : (i8) -> ()
    ^bb4:
      \"sea.loop.exit\"() <{exit = 1 : i64}> : () -> ()
    ^bb5:
      \"sea.loop.exit\"(%arg0, %arg1, %6) <{exit = 2 : i64}> : (i8, i1, i8) -> ()
    ^bb6:
      %13 = \"sea.const\"() <{value = true}> : () -> i1
      %14 = \"sea.add\"(%arg0, %8) : (i8, i8) -> i8
      %15 = \"sea.xor\"(%arg1, %13) : (i1, i1) -> i1
      \"sea.loop.next\"(%14, %15) : (i8, i1) -> ()
    }, {
    }) : (i8, i1) -> ()
  ^bb1(%2: i8):
    \"sea.halt\"() : () -> ()
  ^bb2:
    \"sea.unreachable\"() : () -> ()
  ^bb3(%3: i8, %4: i1, %5: i8):
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

theorem exits_true_safe (lf : Nat) : Sea.Safe (ExitsTrue.A.denoteAt lf) := by
  sea_deep_vcgen
  sea_deep_loop (fun _ _ _ => True), (fun _ _ => True)
  · trivial
  · sea_deep_vcgen
  · sea_deep_vcgen
    all_goals try trivial

sea_deep_text ExitsNontrivial "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"exits_nontrivial\"}> ({
    %0 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %1 = \"sea.const\"() <{value = true}> : () -> i1
    \"sea.loop\"(%0, %1)[^bb1, ^bb2, ^bb3] <{operandSegmentSizes = array<i32: 2, 0>}> ({
    ^bb0(%arg0: i8, %arg1: i1):
      %6 = \"sea.nondet\"() <{callee = \"v\", site = 3 : i64}> : () -> i8
      %7 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
      %8 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
      %9 = \"sea.const\"() <{value = 2 : i8}> : () -> i8
      %10 = \"sea.icmp\"(%6, %7) <{predicate = 0 : i64}> : (i8, i8) -> i1
      \"sea.cond_br\"(%10)[^bb3, ^bb1] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb1:
      %11 = \"sea.icmp\"(%6, %8) <{predicate = 0 : i64}> : (i8, i8) -> i1
      \"sea.cond_br\"(%11)[^bb4, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb2:
      %12 = \"sea.icmp\"(%6, %9) <{predicate = 0 : i64}> : (i8, i8) -> i1
      \"sea.cond_br\"(%12)[^bb5, ^bb6] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb3:
      \"sea.loop.exit\"(%arg0) <{exit = 0 : i64}> : (i8) -> ()
    ^bb4:
      \"sea.loop.exit\"() <{exit = 1 : i64}> : () -> ()
    ^bb5:
      \"sea.loop.exit\"(%6, %arg1, %8) <{exit = 2 : i64}> : (i8, i1, i8) -> ()
    ^bb6:
      %14 = \"sea.add\"(%arg0, %8) : (i8, i8) -> i8
      \"sea.loop.next\"(%14, %arg1) : (i8, i1) -> ()
    }, {
    }) : (i8, i1) -> ()
  ^bb1(%2: i8):
    \"sea.halt\"() : () -> ()
  ^bb2:
    \"sea.unreachable\"() : () -> ()
  ^bb3(%3: i8, %4: i1, %5: i8):
    \"sea.assert\"(%4) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

theorem exits_nontrivial_safe (lf : Nat) : Sea.Safe (ExitsNontrivial.A.denoteAt lf) := by
  sea_deep_vcgen
  sea_deep_loop
    (fun _ s _ => s.2 = true),
    (fun e _ => match e with
      | .inl _ => True
      | .inr (.inl _) => True
      | .inr (.inr p) => p.1 = 2#8 ∧ p.2.1 = true)
  · simp [h_v1]
  · sea_deep_vcgen
  · sea_deep_vcgen

/-- info: 'SeaBed.Tests.SymRegressions.exits_nontrivial_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exits_nontrivial_safe

end MultiExit

/-! ## 3. Shifted-oracle `sea_deep_loop` completeness test (`LoopOracle`) -/

section LoopOracle

private def readOnce (_ _ : Unit) : Sea (LoopStep Unit (BitVec 8)) := do
  let v ← Sea.nondet 8 7
  pure (.exit v)

theorem loop_exact_oracle (o : Oracle) (t : ObjTable) :
    SafePost (Sea.loop 1 readOnce () () >>= fun v => pure v)
      (fun v _ => v = (o.shift [.iter 0]).scalar 7 8) o t := by
  sea_deep_loop
    (fun n _ _ => n = 0),
    (fun v _ => v = (o.shift [.iter 0]).scalar 7 8)
  · rfl
  · rw [hinv]
    simp [SafePost, readOnce, Functor.map]
    rfl
  · simp [SafePost, Sea.Holds, hpost]

/-- info: 'SeaBed.Tests.SymRegressions.loop_exact_oracle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms loop_exact_oracle

end LoopOracle

/-! ## 4. Nested single-exit `sea.loop` -/

section Nested

sea_deep_text NestedLoops "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"nested\"}> ({
    %0 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
    \"sea.loop\"(%0)[^bb1] <{operandSegmentSizes = array<i32: 1, 0>}> ({
    ^bb0(%arg0: i8):
      \"sea.loop\"(%arg0)[^bb1] <{operandSegmentSizes = array<i32: 1, 0>}> ({
      ^bb0(%arg1: i8):
        \"sea.loop.exit\"(%arg1) <{exit = 0 : i64}> : (i8) -> ()
      }, {
      }) : (i8) -> ()
    ^bb1(%1: i8):
      \"sea.loop.exit\"(%1) <{exit = 0 : i64}> : (i8) -> ()
    }, {
    }) : (i8) -> ()
  ^bb1(%2: i8):
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

theorem nested_safe (lf : Nat) : Sea.Safe (NestedLoops.A.denoteAt lf) := by
  sea_deep_vcgen
  sea_deep_loop (fun _ _ _ => True), (fun _ _ => True)
  · trivial
  · sea_deep_vcgen
    sea_deep_loop (fun _ _ _ => True), (fun _ _ => True)
    · trivial
    · sea_deep_vcgen
    · sea_deep_vcgen
  · sea_deep_vcgen

end Nested

/-! ## 5. Multi-program rejection and `sym_name` selection -/

section MultiProgram

/-- error: sea_deep: expected a single sea.program or explicit sym_name, found [safe_prog, unsafe_prog] -/
#guard_msgs (error) in
sea_deep_text AmbiguousModule "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"safe_prog\"}> ({
    \"sea.halt\"() : () -> ()
  }) : () -> ()
  \"sea.program\"() <{sym_name = \"unsafe_prog\"}> ({
    %0 = \"sea.const\"() <{value = false}> : () -> i1
    \"sea.assert\"(%0) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

sea_deep_text SelectedSafe "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"safe_prog\"}> ({
    \"sea.halt\"() : () -> ()
  }) : () -> ()
  \"sea.program\"() <{sym_name = \"unsafe_prog\"}> ({
    %0 = \"sea.const\"() <{value = false}> : () -> i1
    \"sea.assert\"(%0) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()" "safe_prog"

theorem selected_safe : Sea.Safe SelectedSafe.A.denote := by sea_deep_vcgen

end MultiProgram

/-! ## 6. Per-path spec-cycle guard (deep & passive) -/

section CycleGuard

sea_deep_text CycleDeep "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"main\"}> ({
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

theorem same_deep_block (lf fuel : Nat) (env : Env) (o : Oracle) (t : ObjTable)
    (h : SafeAt CycleDeep.A lf fuel .top 0 env (fun _ _ => True) o t) :
    SafeAt CycleDeep.A lf fuel .top 0 env (fun _ _ => True) o t := h

set_option maxHeartbeats 5000 in
theorem cycle_deep_terminates : Sea.Safe CycleDeep.A.denote := by
  sea_deep_vcgen [same_deep_block]

private def cyclePassiveProg (_o : Oracle) (_t : ObjTable) : Except Outcome Unit :=
  .ok ()

theorem same_passive_block (_o : Oracle) (_t : ObjTable)
    (h : SeaBed.Sym.SafeOutcome (cyclePassiveProg _o _t)) :
    SeaBed.Sym.SafeOutcome (cyclePassiveProg _o _t) := h

set_option maxHeartbeats 5000 in
theorem cycle_passive_terminates (o : Oracle) (t : ObjTable) :
    SeaBed.Sym.SafeOutcome (cyclePassiveProg o t) := by
  sea_passive_vcgen [same_passive_block]

end CycleGuard

/-! ## 7. Loop-safe `At<b>` (`∀ lf fuel`, loop-aware `rank`, opt-in `adapters [...]`) -/

section AdapterLoop

sea_deep_text AdapterLoop "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"adapter_loop\"}> ({
    \"sea.br\"()[^bb1] : () -> ()
  ^bb1:
    \"sea.loop\"()[^bb2] <{operandSegmentSizes = array<i32: 0, 0>}> ({
    ^bb0:
      \"sea.br\"()[^bb1] : () -> ()
    ^bb1:
      %bad = \"sea.const\"() <{value = false}> : () -> i1
      \"sea.assert\"(%bad) : (i1) -> ()
      \"sea.loop.exit\"() <{exit = 0 : i64}> : () -> ()
    }, {
    }) : () -> ()
  ^bb2:
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()" adapters [1]

theorem adapter_loop_not_vacuous :
    ¬ AdapterLoop.At1 Oracle.zero ObjTable.empty (fun _ _ => False) := by
  intro h
  have h1 := h 1 3 (by decide) AdapterLoop.A.env0 rfl
  have heq :
      (AdapterLoop.A.denoteBlocks 1 3 .top 1 AdapterLoop.A.env0).run' Oracle.zero ObjTable.empty =
        .error (.failed 0) := by
    kernel_rfl
  simp [SafeAt, SafePost, Sea.Holds, heq] at h1

/-- info: 'SeaBed.Tests.SymRegressions.adapter_loop_not_vacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms adapter_loop_not_vacuous

end AdapterLoop

/-! ## 8. Caller-supplied `Rd` hypotheses preserved by `sea_deep_vcgen` -/

section CallerHypCleanup

private def verifyCallerHyps (env : Env) (o : Oracle) (t : ObjTable) :=
  SafeBody [.eff none (.check 0) [0] false "loc"] env
    (fun _ => Frame.halt .top) (fun _ _ => True) o t

theorem caller_rd_preserved (env : Env) (b : Bool) (o : Oracle) (t : ObjTable)
    (ht : Rd env 0 (.bool true)) (hb : Rd env 0 (.bool b)) :
    verifyCallerHyps env o t := by
  unfold verifyCallerHyps
  sea_deep_vcgen
  exact Val.bool.inj (hb.eq.symm.trans ht.eq)

theorem caller_rd_used_before_vcgen (env : Env) (b : Bool) (o : Oracle) (t : ObjTable)
    (ht : Rd env 0 (.bool true)) (hb : Rd env 0 (.bool b)) :
    verifyCallerHyps env o t := by
  have h : b = true := Val.bool.inj (hb.eq.symm.trans ht.eq)
  unfold verifyCallerHyps
  sea_deep_vcgen

/-- info: 'SeaBed.Tests.SymRegressions.caller_rd_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms caller_rd_preserved

end CallerHypCleanup

/-! ## 9. Caller hypotheses behind a reducible abbreviation -/

section ReducibleWrapper

set_option linter.unusedVariables false in
private abbrev BlockObligation (env : Env) (o : Oracle) (t : ObjTable) : Prop :=
  ∀ (b : Bool) (ht : Rd env 0 (.bool true)) (hb : Rd env 0 (.bool b)),
    SafeBody [.eff none (.check 0) [0] false "loc"] env
      (fun _ => Frame.halt .top) (fun _ _ => True) o t

theorem wrapper_explicit_intro (env : Env) (o : Oracle) (t : ObjTable) :
    BlockObligation env o t := by
  intro b ht hb
  sea_deep_vcgen
  exact Val.bool.inj (hb.eq.symm.trans ht.eq)

theorem wrapper_direct_vcgen (env : Env) (o : Oracle) (t : ObjTable) :
    BlockObligation env o t := by
  sea_deep_vcgen
  exact Val.bool.inj (hb.eq.symm.trans ht.eq)

/-- info: 'SeaBed.Tests.SymRegressions.wrapper_direct_vcgen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wrapper_direct_vcgen

end ReducibleWrapper

/-! ## 10. Multi-predecessor `FrameExcept` lookup independent of hypothesis order -/

section MultiFrameOrder

private abbrev ChecksValue (dest : Env) (o : Oracle) (t : ObjTable) : Prop :=
  SafeBody [.eff none (.check 0) [0] false "loc"] dest
    (fun _ => Frame.halt .top) (fun _ _ => True) o t

theorem frame_order_useful_last (src dest other : Env) (o : Oracle) (t : ObjTable)
    (_hr : Rd src 0 (.bool true))
    (_f0 : FrameExcept 0 dest other) (_f1 : FrameExcept 1 dest src) :
    ChecksValue dest o t := by
  unfold ChecksValue
  sea_deep_vcgen

theorem frame_order_useful_first (src dest other : Env) (o : Oracle) (t : ObjTable)
    (_hr : Rd src 0 (.bool true))
    (_f1 : FrameExcept 1 dest src) (_f0 : FrameExcept 0 dest other) :
    ChecksValue dest o t := by
  unfold ChecksValue
  sea_deep_vcgen

theorem frame_cycle_and_good_edge (src dest other : Env) (o : Oracle) (t : ObjTable)
    (_hr : Rd src 0 (.bool true))
    (_fc1 : FrameExcept 1 dest other) (_fc2 : FrameExcept 2 other dest)
    (_fgood : FrameExcept 3 dest src) :
    ChecksValue dest o t := by
  unfold ChecksValue
  sea_deep_vcgen

/-- info: 'SeaBed.Tests.SymRegressions.frame_order_useful_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_order_useful_first

end MultiFrameOrder

/-! ## 11. Nested outer quantifiers around reducible abbreviations -/

section NestedReducibleWrapper

private abbrev ProgramObligation (o : Oracle) (t : ObjTable) : Prop :=
  ∀ env : Env, BlockObligation env o t

theorem nested_wrapper_forall (o : Oracle) (t : ObjTable) :
    ∀ env : Env, BlockObligation env o t := by
  sea_deep_vcgen
  exact Val.bool.inj (hb.eq.symm.trans ht.eq)

theorem nested_wrapper_abbrev (o : Oracle) (t : ObjTable) :
    ProgramObligation o t := by
  sea_deep_vcgen
  exact Val.bool.inj (hb.eq.symm.trans ht.eq)

/-- info: 'SeaBed.Tests.SymRegressions.nested_wrapper_abbrev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nested_wrapper_abbrev

end NestedReducibleWrapper

/-! ## 12. Shape-aware `Rd` lookup and diamond DAG deduplication -/

section TypedMultiFrame

theorem typed_frame_abstract_first (envU envB dest : Env) (v : Val) (o : Oracle) (t : ObjTable)
    (_raw : Rd envU 0 v) (_typed : Rd envB 0 (.bool true))
    (_u : FrameExcept 1 dest envU) (_b : FrameExcept 1 dest envB) :
    ChecksValue dest o t := by
  unfold ChecksValue
  sea_deep_vcgen

theorem typed_frame_typed_first (envU envB dest : Env) (v : Val) (o : Oracle) (t : ObjTable)
    (_raw : Rd envU 0 v) (_typed : Rd envB 0 (.bool true))
    (_b : FrameExcept 1 dest envB) (_u : FrameExcept 1 dest envU) :
    ChecksValue dest o t := by
  unfold ChecksValue
  sea_deep_vcgen

set_option maxHeartbeats 20000 in
theorem overlapping_frame_diamonds (src d j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
    a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7
    a8 b8 a9 b9 a10 b10 a11 b11 a12 b12 a13 b13 a14 b14 a15 b15 : Env)
    (o : Oracle) (t : ObjTable) (_r : Rd src 0 (.bool true))
    (_h0 : FrameExcept 1 d a0) (_h1 : FrameExcept 1 d b0)
    (_h2 : FrameExcept 1 a0 j1) (_h3 : FrameExcept 1 b0 j1)
    (_h4 : FrameExcept 1 j1 a1) (_h5 : FrameExcept 1 j1 b1)
    (_h6 : FrameExcept 1 a1 j2) (_h7 : FrameExcept 1 b1 j2)
    (_h8 : FrameExcept 1 j2 a2) (_h9 : FrameExcept 1 j2 b2)
    (_h10 : FrameExcept 1 a2 j3) (_h11 : FrameExcept 1 b2 j3)
    (_h12 : FrameExcept 1 j3 a3) (_h13 : FrameExcept 1 j3 b3)
    (_h14 : FrameExcept 1 a3 j4) (_h15 : FrameExcept 1 b3 j4)
    (_h16 : FrameExcept 1 j4 a4) (_h17 : FrameExcept 1 j4 b4)
    (_h18 : FrameExcept 1 a4 j5) (_h19 : FrameExcept 1 b4 j5)
    (_h20 : FrameExcept 1 j5 a5) (_h21 : FrameExcept 1 j5 b5)
    (_h22 : FrameExcept 1 a5 j6) (_h23 : FrameExcept 1 b5 j6)
    (_h24 : FrameExcept 1 j6 a6) (_h25 : FrameExcept 1 j6 b6)
    (_h26 : FrameExcept 1 a6 j7) (_h27 : FrameExcept 1 b6 j7)
    (_h28 : FrameExcept 1 j7 a7) (_h29 : FrameExcept 1 j7 b7)
    (_h30 : FrameExcept 1 a7 j8) (_h31 : FrameExcept 1 b7 j8)
    (_h32 : FrameExcept 1 j8 a8) (_h33 : FrameExcept 1 j8 b8)
    (_h34 : FrameExcept 1 a8 j9) (_h35 : FrameExcept 1 b8 j9)
    (_h36 : FrameExcept 1 j9 a9) (_h37 : FrameExcept 1 j9 b9)
    (_h38 : FrameExcept 1 a9 j10) (_h39 : FrameExcept 1 b9 j10)
    (_h40 : FrameExcept 1 j10 a10) (_h41 : FrameExcept 1 j10 b10)
    (_h42 : FrameExcept 1 a10 j11) (_h43 : FrameExcept 1 b10 j11)
    (_h44 : FrameExcept 1 j11 a11) (_h45 : FrameExcept 1 j11 b11)
    (_h46 : FrameExcept 1 a11 j12) (_h47 : FrameExcept 1 b11 j12)
    (_h48 : FrameExcept 1 j12 a12) (_h49 : FrameExcept 1 j12 b12)
    (_h50 : FrameExcept 1 a12 j13) (_h51 : FrameExcept 1 b12 j13)
    (_h52 : FrameExcept 1 j13 a13) (_h53 : FrameExcept 1 j13 b13)
    (_h54 : FrameExcept 1 a13 j14) (_h55 : FrameExcept 1 b13 j14)
    (_h56 : FrameExcept 1 j14 a14) (_h57 : FrameExcept 1 j14 b14)
    (_h58 : FrameExcept 1 a14 j15) (_h59 : FrameExcept 1 b14 j15)
    (_h60 : FrameExcept 1 j15 a15) (_h61 : FrameExcept 1 j15 b15)
    (_h62 : FrameExcept 1 a15 j16) (_h63 : FrameExcept 1 b15 j16)
    (_h64 : FrameExcept 1 d src) : ChecksValue d o t := by
  unfold ChecksValue
  sea_deep_vcgen

/-- info: 'SeaBed.Tests.SymRegressions.typed_frame_abstract_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms typed_frame_abstract_first

/-- info: 'SeaBed.Tests.SymRegressions.overlapping_frame_diamonds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms overlapping_frame_diamonds

end TypedMultiFrame

/-! ## 13. Definitional width matching across `sea.concat` -/

section ConcatWidth

sea_deep_file ConcatCheck "./sym_concat.mlir"

theorem concat_check_safe : Sea.Safe ConcatCheck.A.denote := by
  sea_deep_vcgen

sea_deep_text ConcatAdd "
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

theorem concat_add_safe : Sea.Safe ConcatAdd.A.denote := by
  sea_deep_vcgen

/-- info: 'SeaBed.Tests.SymRegressions.concat_check_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms concat_check_safe

end ConcatWidth

/-! ## 14. Branch witness preservation and backtracking relational specs -/

section EdgeAndRelationalSpec

sea_deep_text EdgeCopy "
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
}) : () -> ()" adapters [1, 2]

theorem edge_copy_typed_first (env : Env) (o : Oracle) (t : ObjTable) (v : Val)
    (_hs : EnvSize env 2) (ht : Rd env 0 (.bool true)) (_hu : Rd env 0 v) :
    SafeAt EdgeCopy.A 0 2 .top 1 env (fun _ _ => True) o t := by
  sea_deep_vcgen

theorem edge_copy_abstract_first (env : Env) (o : Oracle) (t : ObjTable) (v : Val)
    (_hs : EnvSize env 2) (_hu : Rd env 0 v) (ht : Rd env 0 (.bool true)) :
    SafeAt EdgeCopy.A 0 2 .top 1 env (fun _ _ => True) o t := by
  sea_deep_vcgen

sea_deep_text RelationalSpec "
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
}) : () -> ()" adapters [1]

theorem equal_inputs (o : Oracle) (t : ObjTable) (b : Bool) : RelationalSpec.At1 o t b b := by
  sea_deep_vcgen
  all_goals simp_all

theorem relational_spec_true_first (env : Env) (o : Oracle) (t : ObjTable) (b : Bool)
    (_hs : EnvSize env 3) (hT : Rd env 0 (.bool true)) (_hB : Rd env 0 (.bool b))
    (_h1 : Rd env 1 (.bool true)) :
    SafeAt RelationalSpec.A 0 1 .top 1 env (fun _ _ => True) o t := by
  sea_deep_vcgen [equal_inputs]

theorem relational_spec_var_first (env : Env) (o : Oracle) (t : ObjTable) (b : Bool)
    (_hs : EnvSize env 3) (_hB : Rd env 0 (.bool b)) (hT : Rd env 0 (.bool true))
    (_h1 : Rd env 1 (.bool true)) :
    SafeAt RelationalSpec.A 0 1 .top 1 env (fun _ _ => True) o t := by
  sea_deep_vcgen [equal_inputs]

/-- info: 'SeaBed.Tests.SymRegressions.edge_copy_abstract_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms edge_copy_abstract_first

/-- info: 'SeaBed.Tests.SymRegressions.relational_spec_var_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms relational_spec_var_first

end EdgeAndRelationalSpec

end SeaBed.Tests.SymRegressions
