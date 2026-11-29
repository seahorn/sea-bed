-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Parse
import SeaBed.Deep.Check
import SeaBed.Deep.KernelRfl
import SeaBed.Deep.GenGuard
import SeaBed.Examples.Join
import SeaBed.Examples.StoreLoad

/-!
# The denotation of imported programs is the shallow program

Two programs of `SeaBed.Examples`, `Join` (a join with two
predecessors) and `StoreLoad` (memory, allocation, nondet values), in
MLIR's generic form as `sea-opt --mlir-print-op-generic` prints them.
For each:

1. the resolved core program (`Prog`), written out, and a check that the
   parser and the checker produce exactly it from the text;
2. the shallow program that `sea-bed-gen` writes for the text: its
   defs, copied from its output, and `#guard_generated`, which checks
   that the copy is what the generator writes now;
3. `core.denote = bb0`: the denotation is the generated program. The
   proof is the kernel's definitional equality (`kernel_rfl`): the
   denotation is written so that it unfolds to the generated terms
   (`SeaBed.Deep.Denote`);
4. `core.denote = <the hand-written example>`, from 3 and the monad laws
   and the `BitVec` comparison lemmas (the hand-written programs end
   without `pure ()` and compare with `<` and `≤`);
5. safety of the denotation, from the safety proof of the hand-written
   program.

The parser is a `partial def`, and so is the generator's `postorder`,
which the checker calls: the kernel unfolds neither, so
`Program.denote` (parse, check, denote) cannot be unfolded in a proof.
The theorems are about the core literal; the link from the text to the
core is the `#guard` of step 1, which runs the compiled parser and
checker.
-/

namespace SeaBed.Examples.Deep

open SeaBed SeaBed.Deep Std.WP Lean.Order

/-- The program of a module text, resolved and checked. -/
def checked (text : String) : Option Prog :=
  match parsePrograms text with
  | .ok #[p] => (checkProgram p).prog
  | _ => none

/-! ## `Join` -/

/-- `SeaBed.Examples.Join` in generic form. -/
def joinText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"join\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"nd_u8\", site = 0 : i64}> : () -> i8
    %1 = \"sea.const\"() <{value = 100 : i8}> : () -> i8
    %2 = \"sea.icmp\"(%0, %1) <{predicate = 6 : i64}> : (i8, i8) -> i1
    \"sea.cond_br\"(%2)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^bb1:  // pred: ^bb0
    %3 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
    %4 = \"sea.add\"(%0, %3) : (i8, i8) -> i8
    \"sea.br\"(%4)[^bb3] : (i8) -> ()
  ^bb2:  // pred: ^bb0
    %5 = \"sea.const\"() <{value = -106 : i8}> : () -> i8
    %6 = \"sea.icmp\"(%0, %5) <{predicate = 6 : i64}> : (i8, i8) -> i1
    \"sea.assume\"(%6) : (i1) -> ()
    %7 = \"sea.sub\"(%0, %1) : (i8, i8) -> i8
    \"sea.br\"(%7)[^bb3] : (i8) -> ()
  ^bb3(%8: i8):  // 2 preds: ^bb1, ^bb2
    %9 = \"sea.icmp\"(%8, %1) <{predicate = 7 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%9) : (i1) -> ()
    %10 = \"sea.const\"() <{value = 5 : i8}> : () -> i8
    %11 = \"sea.add\"(%8, %10) : (i8, i8) -> i8
    %12 = \"sea.const\"() <{value = 50 : i8}> : () -> i8
    %13 = \"sea.icmp\"(%11, %12) <{predicate = 6 : i64}> : (i8, i8) -> i1
    \"sea.cond_br\"(%13)[^bb4, ^bb5] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^bb4:  // pred: ^bb3
    %14 = \"sea.const\"() <{value = 106 : i8}> : () -> i8
    %15 = \"sea.icmp\"(%11, %14) <{predicate = 6 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%15) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  ^bb5:  // pred: ^bb3
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()

"

/-- The core of `joinText`. -/
def joinCore : Prog :=
  { slots := 16,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.eff (some 0) (EffOp.nondet 8 0) [] true "3:10",
                           Instr.pure 1 (PureOp.const (Val.bv 8 100#8)) [] true "4:10",
                           Instr.pure 2 (PureOp.icmp (Sea.Pred.ult) 8) [0, 1] true "5:10"],
                  term := Term.condBr 2 1 [] 2 [] },
                { params := [],
                  observe := [],
                  body := [Instr.pure 3 (PureOp.const (Val.bv 8 1#8)) [] true "8:10",
                           Instr.pure 4 (PureOp.bin (BinK.add) 8) [0, 3] true "9:10"],
                  term := Term.br 3 [4] },
                { params := [],
                  observe := [],
                  body := [Instr.pure 5 (PureOp.const (Val.bv 8 150#8)) [] true "12:10",
                           Instr.pure 6 (PureOp.icmp (Sea.Pred.ult) 8) [0, 5] true "13:10",
                           Instr.eff none (EffOp.assume) [6] false "14:5",
                           Instr.pure
                             7
                             (PureOp.bin (BinK.sub) 8)
                             [0, 1]
                             true
                             "15:10"],
                  term := Term.br 3 [7] },
                { params := [8],
                  observe := [(8, "17:8")],
                  body := [Instr.pure 9 (PureOp.icmp (Sea.Pred.ule) 8) [8, 1] true "18:10",
                           Instr.eff none (EffOp.check 0) [9] false "19:5",
                           Instr.pure 10 (PureOp.const (Val.bv 8 5#8)) [] true "20:11",
                           Instr.pure
                             11
                             (PureOp.bin (BinK.add) 8)
                             [8, 10]
                             true
                             "21:11",
                           Instr.pure 12 (PureOp.const (Val.bv 8 50#8)) [] true "22:11",
                           Instr.pure
                             13
                             (PureOp.icmp (Sea.Pred.ult) 8)
                             [11, 12]
                             true
                             "23:11"],
                  term := Term.condBr 13 4 [] 5 [] },
                { params := [],
                  observe := [],
                  body := [Instr.pure 14 (PureOp.const (Val.bv 8 106#8)) [] true "26:11",
                           Instr.pure
                             15
                             (PureOp.icmp (Sea.Pred.ult) 8)
                             [11, 14]
                             true
                             "27:11",
                           Instr.eff none (EffOp.check 1) [15] false "28:5"],
                  term := Term.halt "29:5" },
                { params := [], observe := [], body := [], term := Term.halt "31:5" }] }

#guard checked joinText == some joinCore

namespace GenJoin

/-- `^bb4`. -/
def bb4 (v11 : BitVec 8) : Sea Unit := do
  let v14 : BitVec 8 := 106#8
  let v15 : Bool := v11.ult v14
  Sea.check 1 v15
  pure ()

/-- `^bb5`. -/
def bb5 : Sea Unit := do
  pure ()

/-- `^bb3(%8)`. -/
def bb3 (v8 : BitVec 8) (v1 : BitVec 8) : Sea Unit := do
  let v9 : Bool := v8.ule v1
  Sea.check 0 v9
  let v10 : BitVec 8 := 5#8
  let v11 : BitVec 8 := v8 + v10
  let v12 : BitVec 8 := 50#8
  let v13 : Bool := v11.ult v12
  if v13 then
    bb4 v11
  else
    bb5

/-- The default precondition of the join `^bb3`: its leading asserts and assumes. -/
def bb3_pre (v8 : BitVec 8) (v1 : BitVec 8) : Prop :=
  let v9 : Bool := v8.ule v1
  v9 = true

/-- The contract of the join `^bb3` (stated, not proved). -/
def bb3_spec : Prop :=
  ∀ (v8 : BitVec 8) (v1 : BitVec 8),
    Sea.SafeFrom ⌜bb3_pre v8 v1⌝
      (bb3 v8 v1)

/-- `^bb1`. -/
def bb1 (v0 : BitVec 8) (v1 : BitVec 8) : Sea Unit := do
  let v3 : BitVec 8 := 1#8
  let v4 : BitVec 8 := v0 + v3
  bb3 v4 v1

/-- `^bb2`. -/
def bb2 (v0 : BitVec 8) (v1 : BitVec 8) : Sea Unit := do
  let v5 : BitVec 8 := (BitVec.ofInt 8 (-106))
  let v6 : Bool := v0.ult v5
  Sea.assume v6
  let v7 : BitVec 8 := v0 - v1
  bb3 v7 v1

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : BitVec 8 ← Sea.nondet 8 0
  let v1 : BitVec 8 := 100#8
  let v2 : Bool := v0.ult v1
  if v2 then
    bb1 v0 v1
  else
    bb2 v0 v1

end GenJoin

#guard_generated joinText in GenJoin

set_option maxHeartbeats 20000 in
/-- The denotation is the generated program. -/
theorem join_denote_gen : joinCore.denote = GenJoin.bb0 := by kernel_rfl

/-- The denotation is the hand-written program. -/
theorem join_denote : joinCore.denote = Join.entry := by
  rw [join_denote_gen]
  simp only [GenJoin.bb0, GenJoin.bb1, GenJoin.bb2, GenJoin.bb3, GenJoin.bb4, GenJoin.bb5,
    Join.entry, Join.a, Join.b, Join.join, Join.c, Join.exit]
  simp [BitVec.ult, BitVec.ule, BitVec.lt_def, BitVec.le_def]

theorem join_safe : Sea.Safe joinCore.denote := join_denote ▸ Join.entry_safe

/-! ## `StoreLoad` -/

/-- `SeaBed.Examples.storeLoad` in generic form. -/
def storeLoadText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"store_load\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %1 = \"sea.const\"() <{value = 16 : i64}> : () -> i64
    %2 = \"sea.malloc\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.nondet\"() <{callee = \"nondet_u64\", site = 2 : i64}> : () -> i64
    %4 = \"sea.nondet\"() <{callee = \"nondet_u32\", site = 3 : i64}> : () -> i32
    %5 = \"sea.store\"(%0, %2, %3) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %6 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %7 = \"sea.ptr.add\"(%2, %6) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %8 = \"sea.store\"(%5, %7, %4) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i32) -> !sea.mem<!sea.ptr<64>, i8>
    %9 = \"sea.load\"(%8, %2) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i64
    %10 = \"sea.icmp\"(%9, %3) <{predicate = 0 : i64}> : (i64, i64) -> i1
    \"sea.assert\"(%10) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()

"

/-- The core of `storeLoadText`. -/
def storeLoadCore : Prog :=
  { slots := 11,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.eff (some 0) (EffOp.memNondet 0) [] false "3:10",
                           Instr.pure 1 (PureOp.const (Val.bv 64 16#64)) [] true "4:10",
                           Instr.eff (some 2) (EffOp.malloc 1) [1] true "5:10",
                           Instr.eff (some 3) (EffOp.nondet 64 2) [] true "6:10",
                           Instr.eff (some 4) (EffOp.nondet 32 3) [] true "7:10",
                           Instr.eff (some 5) (EffOp.store 8 false) [0, 2, 3] false "8:10",
                           Instr.pure 6 (PureOp.const (Val.bv 64 8#64)) [] true "9:10",
                           Instr.pure 7 (PureOp.ptrAdd) [2, 6] true "10:10",
                           Instr.eff (some 8) (EffOp.store 4 false) [5, 7, 4] false "11:10",
                           Instr.eff (some 9) (EffOp.load 8) [8, 2] true "12:10",
                           Instr.pure
                             10
                             (PureOp.icmp (Sea.Pred.eq) 64)
                             [9, 3]
                             true
                             "13:11",
                           Instr.eff none (EffOp.check 0) [10] false "14:5"],
                  term := Term.halt "15:5" }] }

#guard checked storeLoadText == some storeLoadCore

namespace GenStoreLoad

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : Mem ← Sea.memNondet 0
  let v1 : BitVec 64 := 16#64
  let v2 : Ptr ← Sea.malloc v1 1
  let v3 : BitVec 64 ← Sea.nondet 64 2
  let v4 : BitVec 32 ← Sea.nondet 32 3
  let v5 : Mem ← Sea.store 8 v0 v2 v3
  let v6 : BitVec 64 := 8#64
  let v7 : Ptr := v2.add v6
  let v8 : Mem ← Sea.store 4 v5 v7 v4
  let v9 : BitVec 64 ← Sea.load 8 v8 v2
  let v10 : Bool := v9 == v3
  Sea.check 0 v10
  pure ()

end GenStoreLoad

#guard_generated storeLoadText in GenStoreLoad

set_option maxHeartbeats 20000 in
theorem storeLoad_denote_gen : storeLoadCore.denote = GenStoreLoad.bb0 := by kernel_rfl

theorem storeLoad_denote : storeLoadCore.denote = storeLoad := by
  rw [storeLoad_denote_gen]
  simp [GenStoreLoad.bb0, storeLoad]

theorem storeLoad_safe' : Sea.Safe storeLoadCore.denote :=
  storeLoad_denote ▸ storeLoad_safe

/-! ## The evaluator -/

-- The compiled evaluator agrees with the denotation (`Prog.run_eq_denote`);
-- here on two oracles of `SeaBed.Examples`.
#guard (joinCore.run (Join.oracleN 7) .empty).toBool
#guard (joinCore.run (Join.oracleN 200) .empty) matches .error .blocked
#guard (storeLoadCore.run oracleA .empty).toBool

end SeaBed.Examples.Deep
