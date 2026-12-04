-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Parse
import SeaBed.Deep.Check
import SeaBed.Deep.Inputs
import SeaBed.Deep.KernelRfl
import SeaBed.Deep.GenGuard
import SeaBed.Deep.CertElab
import SeaBed.Deep.CertMultiElab

/-!
# `sea.loop` in the deep embedding, against the generator and sea-run

Seven small programs with `sea.loop` (sea-mlir's pure loops,
PureLoops.md): one loop, a nest with an exit out of the inner loop, three
exits, memory and pointers in the state, memory and a pointer as loop
inputs, an assert that fails in iteration 2, and a loop that does not
exit. Each is in MLIR's generic form, as `sea-opt --mlir-print-op-generic`
prints it from sea-mlir fa8f224.

For each program, as in `SeaBed.Tests.DeepOps`:

1. its core (`Prog`), checked to be what the parser and checker give;
2. the defs `sea-bed-gen` writes for it, checked by `#guard_generated`
   to be the generator's output;
3. `core.denoteAt = bb0` by `kernel_rfl`, at every loop fuel: the
   denotation of a loop (`Sea.loop` of the body's blocks, the state and
   exits as typed tuples, `Kinds.T` and `Exits.T`) is the generator's;
4. the evaluator's traced runs (`Prog.runTrAt`) on the all-zero oracle
   and on an input file: the value lines, the end location and the
   status, each copied from `sea-run --missing=zero --trace` on the same
   text and inputs (sea-run prints `"<file>":L:C`, here `L:C`). The
   inputs key values by context (`1@[2]=5`), and one is a saved run.

Then the checker's refusals of a loop body that makes an object or ends
the run, and the context rules of input files (`SeaBed.Deep.Inputs`).

To update this file after a change: `#guard_generated` prints the
generator's text when it fails; `#eval checked <name>Text` prints the
core; the traces come from `sea-run --missing=zero --trace
[--input-file=F]` on the program text with `\"` unescaped.
-/

-- the generated defs bind values they do not use
set_option linter.unusedVariables false

namespace SeaBed.Tests.DeepLoops

open SeaBed SeaBed.Deep Std.WP Lean.Order

/-- The program of a module text, resolved and checked. -/
def checked (text : String) : Option Prog :=
  match parsePrograms text with
  | .ok #[p] => (checkProgram p).prog
  | _ => none

/-- The checker's problems with the program of a module text. -/
def problems (text : String) : Array String :=
  match parsePrograms text with
  | .ok #[p] => (checkProgram p).problems
  | _ => #["parse"]

/-- The oracle of a sea-run input file. -/
def oracleOf (text : String) : Oracle :=
  match Inputs.parse text with
  | .ok i => Oracle.ofInputs i
  | .error _ => Oracle.zero

/-- The value lines, the end location and the sea-run status word of a
traced run with loop fuel `lf`. -/
def traceAtFuel (lf : Nat) (p : Prog) (o : Oracle) : Array String × String × String :=
  let (r, l) := p.runTrAt lf o .empty {}
  (l.values, l.last, match r with | .ok _ => "halted" | .error e => e.seaRunStatus)

/-- `traceAtFuel` at sea-bed-run's default loop fuel. -/
def traceAt (p : Prog) (o : Oracle) : Array String × String × String :=
  traceAtFuel 1000000 p o

/-! ## `single`

One loop with a state of two `i32`, an `i8` input (`ins`) and a nondet in its body: it sums `n` values of site 1, read at the contexts `[0]`, `[1]`, ...; the input sets `n = 3` and the three values, keyed by their contexts, to sum to 10. -/

def singleText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"single\"}> ({
    %0 = \"sea.const\"() <{value = 0 : i32}> : () -> i32
    %1 = \"sea.nondet\"() <{callee = \"n\", site = 0 : i64}> : () -> i8
    \"sea.loop\"(%0, %0, %1)[^bb1] <{operandSegmentSizes = array<i32: 2, 1>}> ({
    ^bb0(%arg0: i32, %arg1: i32, %arg2: i8):
      %5 = \"sea.zext\"(%arg2) : (i8) -> i32
      %6 = \"sea.icmp\"(%arg0, %5) <{predicate = 6 : i64}> : (i32, i32) -> i1
      \"sea.cond_br\"(%6)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb1:  // pred: ^bb0
      %7 = \"sea.nondet\"() <{callee = \"v\", site = 1 : i64}> : () -> i32
      %8 = \"sea.add\"(%arg1, %7) : (i32, i32) -> i32
      %9 = \"sea.const\"() <{value = 1 : i32}> : () -> i32
      %10 = \"sea.add\"(%arg0, %9) : (i32, i32) -> i32
      \"sea.loop.next\"(%10, %8) : (i32, i32) -> ()
    ^bb2:  // pred: ^bb0
      \"sea.loop.exit\"(%arg1) <{exit = 0 : i64}> : (i32) -> ()
    }, {
    }) : (i32, i32, i8) -> ()
  ^bb1(%2: i32):  // pred: ^bb0
    %3 = \"sea.const\"() <{value = 10 : i32}> : () -> i32
    %4 = \"sea.icmp\"(%2, %3) <{predicate = 1 : i64}> : (i32, i32) -> i1
    \"sea.assert\"(%4) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def singleCore : Prog :=
  { slots := 14,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.pure 0 (PureOp.const (Val.bv 32 0#32)) [] true "3:10",
                           Instr.eff (some 1) (EffOp.nondet 8 0) [] true "4:10"],
                  term := Term.loop
                            [0, 0]
                            [1]
                            [Kind.bv 32, Kind.bv 32]
                            [Kind.bv 8]
                            [[Kind.bv 32]]
                            2
                            [1]
                            [(0, "6:10"), (0, "6:22"), (1, "6:34")] none },
                { params := [2],
                  observe := [(2, "20:8")],
                  body := [Instr.pure 3 (PureOp.const (Val.bv 32 10#32)) [] true "21:10",
                           Instr.pure 4 (PureOp.icmp (Sea.Pred.ne) 32) [2, 3] true "22:10",
                           Instr.eff none (EffOp.check 0) [4] false "23:5"],
                  term := Term.halt "24:5" },
                { params := [5, 6, 7],
                  observe := [],
                  body := [Instr.pure 8 (PureOp.zext 8 32) [7] true "7:12",
                           Instr.pure 9 (PureOp.icmp (Sea.Pred.ult) 32) [5, 8] true "8:12"],
                  term := Term.condBr 9 3 [] 4 [] },
                { params := [],
                  observe := [],
                  body := [Instr.eff (some 10) (EffOp.nondet 32 1) [] true "11:12",
                           Instr.pure 11 (PureOp.bin (BinK.add) 32) [6, 10] true "12:12",
                           Instr.pure 12 (PureOp.const (Val.bv 32 1#32)) [] true "13:12",
                           Instr.pure 13 (PureOp.bin (BinK.add) 32) [5, 12] true "14:13"],
                  term := Term.next [13, 11] [(13, "6:10"), (11, "6:22")] "15:7" },
                { params := [], observe := [], body := [], term := Term.exit 0 [6] "17:7" }] }

#guard checked singleText == some singleCore

namespace GenSingle

/-- `^loop0_bb1`. -/
def loop0_bb1 (fuel : Nat) (varg0 : BitVec 32) (varg1 : BitVec 32)
    : Sea (LoopStep (BitVec 32 × BitVec 32) (BitVec 32)) := do
  let v7 : BitVec 32 ← Sea.nondet 32 1
  let v8 : BitVec 32 := varg1 + v7
  let v9 : BitVec 32 := 1#32
  let v10 : BitVec 32 := varg0 + v9
  pure (.next (v10, v8))

/-- `^loop0_bb2`. -/
def loop0_bb2 (fuel : Nat) (varg1 : BitVec 32)
    : Sea (LoopStep (BitVec 32 × BitVec 32) (BitVec 32)) := do
  pure (.exit varg1)

/-- `^loop0_bb0(%arg0, %arg1, %arg2)`. -/
def loop0_bb0 (fuel : Nat) (varg0 : BitVec 32) (varg1 : BitVec 32) (varg2 : BitVec 8)
    : Sea (LoopStep (BitVec 32 × BitVec 32) (BitVec 32)) := do
  let v5 : BitVec 32 := varg2.setWidth 32
  let v6 : Bool := varg0.ult v5
  if v6 then
    loop0_bb1 fuel varg0 varg1
  else
    loop0_bb2 fuel varg1

/-- `^bb1(%2)`. -/
def bb1 (fuel : Nat) (v2 : BitVec 32) : Sea Unit := do
  let v3 : BitVec 32 := 10#32
  let v4 : Bool := v2 != v3
  Sea.check 0 v4
  pure ()

/-- `^bb0`. -/
def bb0 (fuel : Nat) : Sea Unit := do
  let v0 : BitVec 32 := 0#32
  let v1 : BitVec 8 ← Sea.nondet 8 0
  let e : BitVec 32 ← Sea.loop fuel (fun x s => loop0_bb0 fuel s.1 s.2 x)
      v1 (v0, v0)
  bb1 fuel e

end GenSingle

#guard_generated singleText in GenSingle

theorem single_denote_gen : singleCore.denoteAt = GenSingle.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceAt singleCore Oracle.zero ==
  (#["3:10 = 0", "4:10 = 0", "6:10 = 0", "6:22 = 0", "6:34 = 0", "7:12 = 0", "8:12 = 0",
    "20:8 = 0", "21:10 = 10", "22:10 = 1"],
   "24:5", "halted")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt singleCore (oracleOf "0=3
1@[0]=4
1@[1]=5
1@[2]=1
") ==
  (#["3:10 = 0", "4:10 = 3", "6:10 = 0", "6:22 = 0", "6:34 = 3", "7:12 = 3", "8:12 = 1",
    "11:12 = 4", "12:12 = 4", "13:12 = 1", "14:13 = 1", "6:10 = 1", "6:22 = 4", "7:12 = 3",
    "8:12 = 1", "11:12 = 5", "12:12 = 9", "13:12 = 1", "14:13 = 2", "6:10 = 2", "6:22 = 9",
    "7:12 = 3", "8:12 = 1", "11:12 = 1", "12:12 = 10", "13:12 = 1", "14:13 = 3", "6:10 = 3",
    "6:22 = 10", "7:12 = 3", "8:12 = 0", "20:8 = 10", "21:10 = 10", "22:10 = 0"],
   "23:5", "assert-failed")

/-! ## `nested`

A loop in a loop, the inner one with two exits: exit 1 leaves the outer loop with values (`^out`). Site 7 is read at the contexts `[i, j]`; the input sets it to 1 at `[1,1]` only, which takes exit 1 in iteration 1 of both loops. -/

def nestedText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"nested\"}> ({
    %0 = \"sea.const\"() <{value = 0 : i32}> : () -> i32
    \"sea.loop\"(%0)[^bb1] <{operandSegmentSizes = array<i32: 1, 0>}> ({
    ^bb0(%arg0: i32):
      %4 = \"sea.const\"() <{value = 3 : i32}> : () -> i32
      %5 = \"sea.icmp\"(%arg0, %4) <{predicate = 6 : i64}> : (i32, i32) -> i1
      \"sea.cond_br\"(%5)[^bb1, ^bb4] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb1:  // pred: ^bb0
      %6 = \"sea.const\"() <{value = 0 : i32}> : () -> i32
      \"sea.loop\"(%6, %arg0)[^bb2, ^bb3] <{operandSegmentSizes = array<i32: 1, 1>}> ({
      ^bb0(%arg1: i32, %arg2: i32):
        %12 = \"sea.nondet\"() <{callee = \"v\", site = 7 : i64}> : () -> i8
        %13 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
        %14 = \"sea.icmp\"(%12, %13) <{predicate = 0 : i64}> : (i8, i8) -> i1
        \"sea.cond_br\"(%14)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
      ^bb1:  // pred: ^bb0
        \"sea.loop.exit\"(%arg2, %arg1) <{exit = 1 : i64}> : (i32, i32) -> ()
      ^bb2:  // pred: ^bb0
        %15 = \"sea.const\"() <{value = 1 : i32}> : () -> i32
        %16 = \"sea.add\"(%arg1, %15) : (i32, i32) -> i32
        %17 = \"sea.const\"() <{value = 2 : i32}> : () -> i32
        %18 = \"sea.icmp\"(%16, %17) <{predicate = 6 : i64}> : (i32, i32) -> i1
        \"sea.cond_br\"(%18)[^bb3, ^bb4] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
      ^bb3:  // pred: ^bb2
        \"sea.loop.next\"(%16) : (i32) -> ()
      ^bb4:  // pred: ^bb2
        \"sea.loop.exit\"() <{exit = 0 : i64}> : () -> ()
      }, {
      }) : (i32, i32) -> ()
    ^bb2:  // pred: ^bb1
      %7 = \"sea.const\"() <{value = 1 : i32}> : () -> i32
      %8 = \"sea.add\"(%arg0, %7) : (i32, i32) -> i32
      \"sea.loop.next\"(%8) : (i32) -> ()
    ^bb3(%9: i32, %10: i32):  // pred: ^bb1
      %11 = \"sea.add\"(%9, %10) : (i32, i32) -> i32
      \"sea.loop.exit\"(%11) <{exit = 0 : i64}> : (i32) -> ()
    ^bb4:  // pred: ^bb0
      \"sea.loop.exit\"(%arg0) <{exit = 0 : i64}> : (i32) -> ()
    }, {
    }) : (i32) -> ()
  ^bb1(%1: i32):  // pred: ^bb0
    %2 = \"sea.const\"() <{value = 2 : i32}> : () -> i32
    %3 = \"sea.icmp\"(%1, %2) <{predicate = 1 : i64}> : (i32, i32) -> i1
    \"sea.assert\"(%3) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def nestedCore : Prog :=
  { slots := 22,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.pure 0 (PureOp.const (Val.bv 32 0#32)) [] true "3:10"],
                  term := Term.loop [0] [] [Kind.bv 32] [] [[Kind.bv 32]] 2 [1] [(0, "5:10")] none },
                { params := [1],
                  observe := [(1, "42:8")],
                  body := [Instr.pure 2 (PureOp.const (Val.bv 32 2#32)) [] true "43:10",
                           Instr.pure 3 (PureOp.icmp (Sea.Pred.ne) 32) [1, 2] true "44:10",
                           Instr.eff none (EffOp.check 0) [3] false "45:5"],
                  term := Term.halt "46:5" },
                { params := [4],
                  observe := [],
                  body := [Instr.pure 5 (PureOp.const (Val.bv 32 3#32)) [] true "6:12",
                           Instr.pure 6 (PureOp.icmp (Sea.Pred.ult) 32) [4, 5] true "7:12"],
                  term := Term.condBr 6 3 [] 6 [] },
                { params := [],
                  observe := [],
                  body := [Instr.pure 7 (PureOp.const (Val.bv 32 0#32)) [] true "10:12"],
                  term := Term.loop
                            [7]
                            [4]
                            [Kind.bv 32]
                            [Kind.bv 32]
                            [[], [Kind.bv 32, Kind.bv 32]]
                            7
                            [4, 5]
                            [(7, "12:12"), (4, "12:24")] none },
                { params := [],
                  observe := [],
                  body := [Instr.pure 8 (PureOp.const (Val.bv 32 1#32)) [] true "32:12",
                           Instr.pure 9 (PureOp.bin (BinK.add) 32) [4, 8] true "33:12"],
                  term := Term.next [9] [(9, "5:10")] "34:7" },
                { params := [10, 11],
                  observe := [(10, "35:10"), (11, "35:19")],
                  body := [Instr.pure 12 (PureOp.bin (BinK.add) 32) [10, 11] true "36:13"],
                  term := Term.exit 0 [12] "37:7" },
                { params := [], observe := [], body := [], term := Term.exit 0 [4] "39:7" },
                { params := [13, 14],
                  observe := [],
                  body := [Instr.eff (some 15) (EffOp.nondet 8 7) [] true "13:15",
                           Instr.pure 16 (PureOp.const (Val.bv 8 1#8)) [] true "14:15",
                           Instr.pure 17 (PureOp.icmp (Sea.Pred.eq) 8) [15, 16] true "15:15"],
                  term := Term.condBr 17 8 [] 9 [] },
                { params := [], observe := [], body := [], term := Term.exit 1 [14, 13] "18:9" },
                { params := [],
                  observe := [],
                  body := [Instr.pure 18 (PureOp.const (Val.bv 32 1#32)) [] true "20:15",
                           Instr.pure 19 (PureOp.bin (BinK.add) 32) [13, 18] true "21:15",
                           Instr.pure 20 (PureOp.const (Val.bv 32 2#32)) [] true "22:15",
                           Instr.pure 21 (PureOp.icmp (Sea.Pred.ult) 32) [19, 20] true "23:15"],
                  term := Term.condBr 21 10 [] 11 [] },
                { params := [], observe := [], body := [], term := Term.next [19] [(19, "12:12")] "26:9" },
                { params := [], observe := [], body := [], term := Term.exit 0 [] "28:9" }] }

#guard checked nestedText == some nestedCore

namespace GenNested

/-- `^loop1_bb1`. -/
def loop1_bb1 (fuel : Nat) (varg1 : BitVec 32) (varg2 : BitVec 32)
    : Sea (LoopStep (BitVec 32) (Unit ⊕ (BitVec 32 × BitVec 32))) := do
  pure (.exit (.inr (varg2, varg1)))

/-- `^loop1_bb3`. -/
def loop1_bb3 (fuel : Nat) (v16 : BitVec 32)
    : Sea (LoopStep (BitVec 32) (Unit ⊕ (BitVec 32 × BitVec 32))) := do
  pure (.next v16)

/-- `^loop1_bb4`. -/
def loop1_bb4 (fuel : Nat) : Sea (LoopStep (BitVec 32) (Unit ⊕ (BitVec 32 × BitVec 32))) := do
  pure (.exit (.inl ()))

/-- `^loop1_bb2`. -/
def loop1_bb2 (fuel : Nat) (varg1 : BitVec 32)
    : Sea (LoopStep (BitVec 32) (Unit ⊕ (BitVec 32 × BitVec 32))) := do
  let v15 : BitVec 32 := 1#32
  let v16 : BitVec 32 := varg1 + v15
  let v17 : BitVec 32 := 2#32
  let v18 : Bool := v16.ult v17
  if v18 then
    loop1_bb3 fuel v16
  else
    loop1_bb4 fuel

/-- `^loop1_bb0(%arg1, %arg2)`. -/
def loop1_bb0 (fuel : Nat) (varg1 : BitVec 32) (varg2 : BitVec 32)
    : Sea (LoopStep (BitVec 32) (Unit ⊕ (BitVec 32 × BitVec 32))) := do
  let v12 : BitVec 8 ← Sea.nondet 8 7
  let v13 : BitVec 8 := 1#8
  let v14 : Bool := v12 == v13
  if v14 then
    loop1_bb1 fuel varg1 varg2
  else
    loop1_bb2 fuel varg1

/-- `^loop0_bb2`. -/
def loop0_bb2 (fuel : Nat) (varg0 : BitVec 32) : Sea (LoopStep (BitVec 32) (BitVec 32)) := do
  let v7 : BitVec 32 := 1#32
  let v8 : BitVec 32 := varg0 + v7
  pure (.next v8)

/-- `^loop0_bb3(%9, %10)`. -/
def loop0_bb3 (fuel : Nat) (v9 : BitVec 32) (v10 : BitVec 32)
    : Sea (LoopStep (BitVec 32) (BitVec 32)) := do
  let v11 : BitVec 32 := v9 + v10
  pure (.exit v11)

/-- `^loop0_bb1`. -/
def loop0_bb1 (fuel : Nat) (varg0 : BitVec 32) : Sea (LoopStep (BitVec 32) (BitVec 32)) := do
  let v6 : BitVec 32 := 0#32
  let e : Unit ⊕ (BitVec 32 × BitVec 32) ← Sea.loop fuel (fun x s => loop1_bb0 fuel s x)
      varg0 v6
  match e with
  | .inl v =>
    loop0_bb2 fuel varg0
  | .inr v =>
    loop0_bb3 fuel v.1 v.2

/-- `^loop0_bb4`. -/
def loop0_bb4 (fuel : Nat) (varg0 : BitVec 32) : Sea (LoopStep (BitVec 32) (BitVec 32)) := do
  pure (.exit varg0)

/-- `^loop0_bb0(%arg0)`. -/
def loop0_bb0 (fuel : Nat) (varg0 : BitVec 32) : Sea (LoopStep (BitVec 32) (BitVec 32)) := do
  let v4 : BitVec 32 := 3#32
  let v5 : Bool := varg0.ult v4
  if v5 then
    loop0_bb1 fuel varg0
  else
    loop0_bb4 fuel varg0

/-- `^bb1(%1)`. -/
def bb1 (fuel : Nat) (v1 : BitVec 32) : Sea Unit := do
  let v2 : BitVec 32 := 2#32
  let v3 : Bool := v1 != v2
  Sea.check 0 v3
  pure ()

/-- `^bb0`. -/
def bb0 (fuel : Nat) : Sea Unit := do
  let v0 : BitVec 32 := 0#32
  let e : BitVec 32 ← Sea.loop fuel (fun x s => loop0_bb0 fuel s)
      () v0
  bb1 fuel e

end GenNested

#guard_generated nestedText in GenNested

theorem nested_denote_gen : nestedCore.denoteAt = GenNested.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceAt nestedCore Oracle.zero ==
  (#["3:10 = 0", "5:10 = 0", "6:12 = 3", "7:12 = 1", "10:12 = 0", "12:12 = 0", "12:24 = 0",
    "13:15 = 0", "14:15 = 1", "15:15 = 0", "20:15 = 1", "21:15 = 1", "22:15 = 2", "23:15 = 1",
    "12:12 = 1", "13:15 = 0", "14:15 = 1", "15:15 = 0", "20:15 = 1", "21:15 = 2", "22:15 = 2",
    "23:15 = 0", "32:12 = 1", "33:12 = 1", "5:10 = 1", "6:12 = 3", "7:12 = 1", "10:12 = 0",
    "12:12 = 0", "12:24 = 1", "13:15 = 0", "14:15 = 1", "15:15 = 0", "20:15 = 1", "21:15 = 1",
    "22:15 = 2", "23:15 = 1", "12:12 = 1", "13:15 = 0", "14:15 = 1", "15:15 = 0", "20:15 = 1",
    "21:15 = 2", "22:15 = 2", "23:15 = 0", "32:12 = 1", "33:12 = 2", "5:10 = 2", "6:12 = 3",
    "7:12 = 1", "10:12 = 0", "12:12 = 0", "12:24 = 2", "13:15 = 0", "14:15 = 1", "15:15 = 0",
    "20:15 = 1", "21:15 = 1", "22:15 = 2", "23:15 = 1", "12:12 = 1", "13:15 = 0", "14:15 = 1",
    "15:15 = 0", "20:15 = 1", "21:15 = 2", "22:15 = 2", "23:15 = 0", "32:12 = 1", "33:12 = 3",
    "5:10 = 3", "6:12 = 3", "7:12 = 0", "42:8 = 3", "43:10 = 2", "44:10 = 1"],
   "46:5", "halted")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt nestedCore (oracleOf "7@[1,1]=1
") ==
  (#["3:10 = 0", "5:10 = 0", "6:12 = 3", "7:12 = 1", "10:12 = 0", "12:12 = 0", "12:24 = 0",
    "13:15 = 0", "14:15 = 1", "15:15 = 0", "20:15 = 1", "21:15 = 1", "22:15 = 2", "23:15 = 1",
    "12:12 = 1", "13:15 = 0", "14:15 = 1", "15:15 = 0", "20:15 = 1", "21:15 = 2", "22:15 = 2",
    "23:15 = 0", "32:12 = 1", "33:12 = 1", "5:10 = 1", "6:12 = 3", "7:12 = 1", "10:12 = 0",
    "12:12 = 0", "12:24 = 1", "13:15 = 0", "14:15 = 1", "15:15 = 0", "20:15 = 1", "21:15 = 1",
    "22:15 = 2", "23:15 = 1", "12:12 = 1", "13:15 = 1", "14:15 = 1", "15:15 = 1", "35:10 = 1",
    "35:19 = 1", "36:13 = 2", "42:8 = 2", "43:10 = 2", "44:10 = 0"],
   "45:5", "assert-failed")

/-! ## `exits`

Three exits: with values, without values, and with an `i1` among them (the `Sum` of the generated code). The nondet of site 3 picks the exit; the input takes exit 2 in iteration 1, where the `i1` of the state is false, and its assert fails. -/

def exitsText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"exits\"}> ({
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
    ^bb1:  // pred: ^bb0
      %11 = \"sea.icmp\"(%6, %8) <{predicate = 0 : i64}> : (i8, i8) -> i1
      \"sea.cond_br\"(%11)[^bb4, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb2:  // pred: ^bb1
      %12 = \"sea.icmp\"(%6, %9) <{predicate = 0 : i64}> : (i8, i8) -> i1
      \"sea.cond_br\"(%12)[^bb5, ^bb6] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb3:  // pred: ^bb0
      \"sea.loop.exit\"(%arg0) <{exit = 0 : i64}> : (i8) -> ()
    ^bb4:  // pred: ^bb1
      \"sea.loop.exit\"() <{exit = 1 : i64}> : () -> ()
    ^bb5:  // pred: ^bb2
      \"sea.loop.exit\"(%arg0, %arg1, %6) <{exit = 2 : i64}> : (i8, i1, i8) -> ()
    ^bb6:  // pred: ^bb2
      %13 = \"sea.const\"() <{value = true}> : () -> i1
      %14 = \"sea.add\"(%arg0, %8) : (i8, i8) -> i8
      %15 = \"sea.xor\"(%arg1, %13) : (i1, i1) -> i1
      \"sea.loop.next\"(%14, %15) : (i8, i1) -> ()
    }, {
    }) : (i8, i1) -> ()
  ^bb1(%2: i8):  // pred: ^bb0
    \"sea.halt\"() : () -> ()
  ^bb2:  // pred: ^bb0
    \"sea.unreachable\"() : () -> ()
  ^bb3(%3: i8, %4: i1, %5: i8):  // pred: ^bb0
    \"sea.assert\"(%4) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def exitsCore : Prog :=
  { slots := 18,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.pure 0 (PureOp.const (Val.bv 8 0#8)) [] true "3:10",
                           Instr.pure 1 (PureOp.const (Val.bool true)) [] true "4:10"],
                  term := Term.loop
                            [0, 1]
                            []
                            [Kind.bv 8, Kind.bool]
                            []
                            [[Kind.bv 8], [], [Kind.bv 8, Kind.bool, Kind.bv 8]]
                            4
                            [1, 2, 3]
                            [(0, "6:10"), (1, "6:21")] none },
                { params := [2], observe := [(2, "32:8")], body := [], term := Term.halt "33:5" },
                { params := [], observe := [], body := [], term := Term.unreachable "35:5" },
                { params := [3, 4, 5],
                  observe := [(3, "36:8"), (4, "36:16"), (5, "36:24")],
                  body := [Instr.eff none (EffOp.check 0) [4] false "37:5"],
                  term := Term.halt "38:5" },
                { params := [6, 7],
                  observe := [],
                  body := [Instr.eff (some 8) (EffOp.nondet 8 3) [] true "7:12",
                           Instr.pure 9 (PureOp.const (Val.bv 8 0#8)) [] true "8:12",
                           Instr.pure 10 (PureOp.const (Val.bv 8 1#8)) [] true "9:12",
                           Instr.pure 11 (PureOp.const (Val.bv 8 2#8)) [] true "10:12",
                           Instr.pure 12 (PureOp.icmp (Sea.Pred.eq) 8) [8, 9] true "11:13"],
                  term := Term.condBr 12 7 [] 5 [] },
                { params := [],
                  observe := [],
                  body := [Instr.pure 13 (PureOp.icmp (Sea.Pred.eq) 8) [8, 10] true "14:13"],
                  term := Term.condBr 13 8 [] 6 [] },
                { params := [],
                  observe := [],
                  body := [Instr.pure 14 (PureOp.icmp (Sea.Pred.eq) 8) [8, 11] true "17:13"],
                  term := Term.condBr 14 9 [] 10 [] },
                { params := [], observe := [], body := [], term := Term.exit 0 [6] "20:7" },
                { params := [], observe := [], body := [], term := Term.exit 1 [] "22:7" },
                { params := [], observe := [], body := [], term := Term.exit 2 [6, 7, 8] "24:7" },
                { params := [],
                  observe := [],
                  body := [Instr.pure 15 (PureOp.const (Val.bool true)) [] true "26:13",
                           Instr.pure 16 (PureOp.bin (BinK.add) 8) [6, 10] true "27:13",
                           Instr.pure 17 (PureOp.boolBin (BoolK.xor)) [7, 15] true "28:13"],
                  term := Term.next [16, 17] [(16, "6:10"), (17, "6:21")] "29:7" }] }

#guard checked exitsText == some exitsCore

namespace GenExits

/-- `^loop0_bb3`. -/
def loop0_bb3 (fuel : Nat) (varg0 : BitVec 8)
    : Sea (LoopStep (BitVec 8 × Bool) (BitVec 8 ⊕ Unit ⊕ (BitVec 8 × Bool × BitVec 8))) := do
  pure (.exit (.inl varg0))

/-- `^loop0_bb4`. -/
def loop0_bb4 (fuel : Nat)
    : Sea (LoopStep (BitVec 8 × Bool) (BitVec 8 ⊕ Unit ⊕ (BitVec 8 × Bool × BitVec 8))) := do
  pure (.exit (.inr (.inl ())))

/-- `^loop0_bb5`. -/
def loop0_bb5 (fuel : Nat) (varg0 : BitVec 8) (varg1 : Bool) (v6 : BitVec 8)
    : Sea (LoopStep (BitVec 8 × Bool) (BitVec 8 ⊕ Unit ⊕ (BitVec 8 × Bool × BitVec 8))) := do
  pure (.exit (.inr (.inr (varg0, varg1, v6))))

/-- `^loop0_bb6`. -/
def loop0_bb6 (fuel : Nat) (varg0 : BitVec 8) (varg1 : Bool) (v8 : BitVec 8)
    : Sea (LoopStep (BitVec 8 × Bool) (BitVec 8 ⊕ Unit ⊕ (BitVec 8 × Bool × BitVec 8))) := do
  let v13 : Bool := true
  let v14 : BitVec 8 := varg0 + v8
  let v15 : Bool := varg1 ^^ v13
  pure (.next (v14, v15))

/-- `^loop0_bb2`. -/
def loop0_bb2 (fuel : Nat) (varg0 : BitVec 8) (varg1 : Bool) (v6 : BitVec 8) (v8 : BitVec 8)
    (v9 : BitVec 8)
    : Sea (LoopStep (BitVec 8 × Bool) (BitVec 8 ⊕ Unit ⊕ (BitVec 8 × Bool × BitVec 8))) := do
  let v12 : Bool := v6 == v9
  if v12 then
    loop0_bb5 fuel varg0 varg1 v6
  else
    loop0_bb6 fuel varg0 varg1 v8

/-- `^loop0_bb1`. -/
def loop0_bb1 (fuel : Nat) (varg0 : BitVec 8) (varg1 : Bool) (v6 : BitVec 8) (v8 : BitVec 8)
    (v9 : BitVec 8)
    : Sea (LoopStep (BitVec 8 × Bool) (BitVec 8 ⊕ Unit ⊕ (BitVec 8 × Bool × BitVec 8))) := do
  let v11 : Bool := v6 == v8
  if v11 then
    loop0_bb4 fuel
  else
    loop0_bb2 fuel varg0 varg1 v6 v8 v9

/-- `^loop0_bb0(%arg0, %arg1)`. -/
def loop0_bb0 (fuel : Nat) (varg0 : BitVec 8) (varg1 : Bool)
    : Sea (LoopStep (BitVec 8 × Bool) (BitVec 8 ⊕ Unit ⊕ (BitVec 8 × Bool × BitVec 8))) := do
  let v6 : BitVec 8 ← Sea.nondet 8 3
  let v7 : BitVec 8 := 0#8
  let v8 : BitVec 8 := 1#8
  let v9 : BitVec 8 := 2#8
  let v10 : Bool := v6 == v7
  if v10 then
    loop0_bb3 fuel varg0
  else
    loop0_bb1 fuel varg0 varg1 v6 v8 v9

/-- `^bb1(%2)`. -/
def bb1 (fuel : Nat) (v2 : BitVec 8) : Sea Unit := do
  pure ()

/-- `^bb2`. -/
def bb2 (fuel : Nat) : Sea Unit := do
  Sea.unreachable

/-- `^bb3(%3, %4, %5)`. -/
def bb3 (fuel : Nat) (v3 : BitVec 8) (v4 : Bool) (v5 : BitVec 8) : Sea Unit := do
  Sea.check 0 v4
  pure ()

/-- `^bb0`. -/
def bb0 (fuel : Nat) : Sea Unit := do
  let v0 : BitVec 8 := 0#8
  let v1 : Bool := true
  let e : BitVec 8 ⊕ Unit ⊕ (BitVec 8 × Bool × BitVec 8) ← Sea.loop fuel (fun x s => loop0_bb0 fuel s.1 s.2)
      () (v0, v1)
  match e with
  | .inl v =>
    bb1 fuel v
  | .inr (.inl v) =>
    bb2 fuel
  | .inr (.inr v) =>
    bb3 fuel v.1 v.2.1 v.2.2

end GenExits

#guard_generated exitsText in GenExits

theorem exits_denote_gen : exitsCore.denoteAt = GenExits.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceAt exitsCore Oracle.zero ==
  (#["3:10 = 0", "4:10 = 1", "6:10 = 0", "6:21 = 1", "7:12 = 0", "8:12 = 0", "9:12 = 1",
    "10:12 = 2", "11:13 = 1", "32:8 = 0"],
   "33:5", "halted")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt exitsCore (oracleOf "3@[0]=9
3@[1]=2
") ==
  (#["3:10 = 0", "4:10 = 1", "6:10 = 0", "6:21 = 1", "7:12 = 9", "8:12 = 0", "9:12 = 1",
    "10:12 = 2", "11:13 = 0", "14:13 = 0", "17:13 = 0", "26:13 = 1", "27:13 = 1", "28:13 = 0",
    "6:10 = 1", "6:21 = 0", "7:12 = 2", "8:12 = 0", "9:12 = 1", "10:12 = 2", "11:13 = 0",
    "14:13 = 0", "17:13 = 1", "36:8 = 1", "36:16 = 0", "36:24 = 2"],
   "37:5", "assert-failed")

/-! ## `memst`

Memory and pointers in the state: the body loads from the state memory, stores into it in place, and havocs a cell (`sea.memhavoc [5]`, read at the context of its iteration); the object is allocated before the loop. The input is a saved run: its `nondet:` and `memread:` records are the inputs. -/

def memstText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"memst\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.alloca\"(%0) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %2 = \"sea.mem.nondet\"() <{name = \"m\", site = 2 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %3 = \"sea.mem.nondet\"() <{name = \"c\", site = 3 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %4 = \"sea.const\"() <{value = 0 : i64}> : () -> i64
    \"sea.loop\"(%1, %4, %2, %1, %3)[^bb1] <{operandSegmentSizes = array<i32: 3, 2>}> ({
    ^bb0(%arg0: !sea.ptr<64>, %arg1: i64, %arg2: !sea.mem<!sea.ptr<64>, i8>, %arg3: !sea.ptr<64>, %arg4: !sea.mem<!sea.ptr<64>, i8>):
      %12 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
      %13 = \"sea.icmp\"(%arg1, %12) <{predicate = 6 : i64}> : (i64, i64) -> i1
      \"sea.cond_br\"(%13)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb1:  // pred: ^bb0
      %14 = \"sea.ptr.add\"(%arg3, %arg1) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
      %15 = \"sea.load\"(%arg2, %14) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
      %16 = \"sea.nondet\"() <{callee = \"d\", site = 4 : i64}> : () -> i8
      %17 = \"sea.add\"(%15, %16) : (i8, i8) -> i8
      %18 = \"sea.store\"(%arg2, %arg0, %17) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i8) -> !sea.mem<!sea.ptr<64>, i8>
      %19 = \"sea.const\"() <{value = 7 : i64}> : () -> i64
      %20 = \"sea.ptr.add\"(%arg3, %19) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
      %21 = \"sea.const\"() <{value = 1 : i64}> : () -> i64
      %22 = \"sea.memhavoc\"(%18, %20, %21) <{inplace, site = 5 : i64}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
      %23 = \"sea.ptr.add\"(%arg0, %21) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
      %24 = \"sea.add\"(%arg1, %21) : (i64, i64) -> i64
      \"sea.loop.next\"(%23, %24, %22) : (!sea.ptr<64>, i64, !sea.mem<!sea.ptr<64>, i8>) -> ()
    ^bb2:  // pred: ^bb0
      \"sea.loop.exit\"(%arg2, %arg0) <{exit = 0 : i64}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> ()
    }, {
    }) : (!sea.ptr<64>, i64, !sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, !sea.mem<!sea.ptr<64>, i8>) -> ()
  ^bb1(%5: !sea.mem<!sea.ptr<64>, i8>, %6: !sea.ptr<64>):  // pred: ^bb0
    %7 = \"sea.const\"() <{value = 7 : i64}> : () -> i64
    %8 = \"sea.ptr.add\"(%1, %7) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %9 = \"sea.load\"(%5, %8) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %10 = \"sea.const\"() <{value = 9 : i8}> : () -> i8
    %11 = \"sea.icmp\"(%9, %10) <{predicate = 1 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%11) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def memstCore : Prog :=
  { slots := 30,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.pure 0 (PureOp.const (Val.bv 64 8#64)) [] true "3:10",
                           Instr.eff (some 1) (EffOp.alloca 1) [0] true "4:10",
                           Instr.eff (some 2) (EffOp.memNondet 2) [] false "5:10",
                           Instr.eff (some 3) (EffOp.memNondet 3) [] false "6:10",
                           Instr.pure 4 (PureOp.const (Val.bv 64 0#64)) [] true "7:10"],
                  term := Term.loop
                            [1, 4, 2]
                            [1, 3]
                            [Kind.ptr, Kind.bv 64, Kind.mem]
                            [Kind.ptr, Kind.mem]
                            [[Kind.mem, Kind.ptr]]
                            2
                            [1]
                            [(4, "9:31"), (1, "9:10"), (1, "9:78")] none },
                { params := [5, 6],
                  observe := [(6, "30:40")],
                  body := [Instr.pure 7 (PureOp.const (Val.bv 64 7#64)) [] true "31:10",
                           Instr.pure 8 (PureOp.ptrAdd) [1, 7] true "32:10",
                           Instr.eff (some 9) (EffOp.load 1) [5, 8] true "33:10",
                           Instr.pure 10 (PureOp.const (Val.bv 8 9#8)) [] true "34:11",
                           Instr.pure 11 (PureOp.icmp (Sea.Pred.ne) 8) [9, 10] true "35:11",
                           Instr.eff none (EffOp.check 0) [11] false "36:5"],
                  term := Term.halt "37:5" },
                { params := [12, 13, 14, 15, 16],
                  observe := [],
                  body := [Instr.pure 17 (PureOp.const (Val.bv 64 4#64)) [] true "10:13",
                           Instr.pure 18 (PureOp.icmp (Sea.Pred.ult) 64) [13, 17] true "11:13"],
                  term := Term.condBr 18 3 [] 4 [] },
                { params := [],
                  observe := [],
                  body := [Instr.pure 19 (PureOp.ptrAdd) [15, 13] true "14:13",
                           Instr.eff (some 20) (EffOp.load 1) [14, 19] true "15:13",
                           Instr.eff (some 21) (EffOp.nondet 8 4) [] true "16:13",
                           Instr.pure 22 (PureOp.bin (BinK.add) 8) [20, 21] true "17:13",
                           Instr.eff (some 23) (EffOp.store 1 false) [14, 12, 22] false "18:13",
                           Instr.pure 24 (PureOp.const (Val.bv 64 7#64)) [] true "19:13",
                           Instr.pure 25 (PureOp.ptrAdd) [15, 24] true "20:13",
                           Instr.pure 26 (PureOp.const (Val.bv 64 1#64)) [] true "21:13",
                           Instr.eff (some 27) (EffOp.memhavoc 5 false) [23, 25, 26] false "22:13",
                           Instr.pure 28 (PureOp.ptrAdd) [12, 26] true "23:13",
                           Instr.pure 29 (PureOp.bin (BinK.add) 64) [13, 26] true "24:13"],
                  term := Term.next [28, 29, 27] [(29, "9:31"), (28, "9:10")] "25:7" },
                { params := [], observe := [], body := [], term := Term.exit 0 [14, 12] "27:7" }] }

#guard checked memstText == some memstCore

namespace GenMemst

/-- `^loop0_bb1`. -/
def loop0_bb1 (fuel : Nat) (varg0 : Ptr) (varg1 : BitVec 64) (varg2 : Mem) (varg3 : Ptr)
    : Sea (LoopStep (Ptr × BitVec 64 × Mem) (Mem × Ptr)) := do
  let v14 : Ptr := varg3.add varg1
  let v15 : BitVec 8 ← Sea.load 1 varg2 v14
  let v16 : BitVec 8 ← Sea.nondet 8 4
  let v17 : BitVec 8 := v15 + v16
  let v18 : Mem ← Sea.store 1 varg2 varg0 v17
  let v19 : BitVec 64 := 7#64
  let v20 : Ptr := varg3.add v19
  let v21 : BitVec 64 := 1#64
  let v22 : Mem ← Sea.memhavoc 5 v18 v20 v21
  let v23 : Ptr := varg0.add v21
  let v24 : BitVec 64 := varg1 + v21
  pure (.next (v23, v24, v22))

/-- `^loop0_bb2`. -/
def loop0_bb2 (fuel : Nat) (varg0 : Ptr) (varg2 : Mem)
    : Sea (LoopStep (Ptr × BitVec 64 × Mem) (Mem × Ptr)) := do
  pure (.exit (varg2, varg0))

/-- `^loop0_bb0(%arg0, %arg1, %arg2, %arg3, %arg4)`. -/
def loop0_bb0 (fuel : Nat) (varg0 : Ptr) (varg1 : BitVec 64) (varg2 : Mem) (varg3 : Ptr)
    (varg4 : Mem) : Sea (LoopStep (Ptr × BitVec 64 × Mem) (Mem × Ptr)) := do
  let v12 : BitVec 64 := 4#64
  let v13 : Bool := varg1.ult v12
  if v13 then
    loop0_bb1 fuel varg0 varg1 varg2 varg3
  else
    loop0_bb2 fuel varg0 varg2

/-- `^bb1(%5, %6)`. -/
def bb1 (fuel : Nat) (v5 : Mem) (v6 : Ptr) (v1 : Ptr) : Sea Unit := do
  let v7 : BitVec 64 := 7#64
  let v8 : Ptr := v1.add v7
  let v9 : BitVec 8 ← Sea.load 1 v5 v8
  let v10 : BitVec 8 := 9#8
  let v11 : Bool := v9 != v10
  Sea.check 0 v11
  pure ()

/-- `^bb0`. -/
def bb0 (fuel : Nat) : Sea Unit := do
  let v0 : BitVec 64 := 8#64
  let v1 : Ptr ← Sea.alloca v0 1
  let v2 : Mem ← Sea.memNondet 2
  let v3 : Mem ← Sea.memNondet 3
  let v4 : BitVec 64 := 0#64
  let e : Mem × Ptr ← Sea.loop fuel (fun x s => loop0_bb0 fuel s.1 s.2.1 s.2.2 x.1 x.2)
      (v1, v3) (v1, v4, v2)
  bb1 fuel e.1 e.2 v1

end GenMemst

#guard_generated memstText in GenMemst

theorem memst_denote_gen : memstCore.denoteAt = GenMemst.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceAt memstCore Oracle.zero ==
  (#["3:10 = 8", "4:10 = &stack.1[0]", "7:10 = 0", "9:31 = 0", "9:10 = &stack.1[0]",
    "9:78 = &stack.1[0]", "10:13 = 4", "11:13 = 1", "14:13 = &stack.1[0]", "15:13 = 0",
    "16:13 = 0", "17:13 = 0", "19:13 = 7", "20:13 = &stack.1[7]", "21:13 = 1",
    "23:13 = &stack.1[1]", "24:13 = 1", "9:31 = 1", "9:10 = &stack.1[1]", "10:13 = 4",
    "11:13 = 1", "14:13 = &stack.1[1]", "15:13 = 0", "16:13 = 0", "17:13 = 0", "19:13 = 7",
    "20:13 = &stack.1[7]", "21:13 = 1", "23:13 = &stack.1[2]", "24:13 = 2", "9:31 = 2",
    "9:10 = &stack.1[2]", "10:13 = 4", "11:13 = 1", "14:13 = &stack.1[2]", "15:13 = 0",
    "16:13 = 0", "17:13 = 0", "19:13 = 7", "20:13 = &stack.1[7]", "21:13 = 1",
    "23:13 = &stack.1[3]", "24:13 = 3", "9:31 = 3", "9:10 = &stack.1[3]", "10:13 = 4",
    "11:13 = 1", "14:13 = &stack.1[3]", "15:13 = 0", "16:13 = 0", "17:13 = 0", "19:13 = 7",
    "20:13 = &stack.1[7]", "21:13 = 1", "23:13 = &stack.1[4]", "24:13 = 4", "9:31 = 4",
    "9:10 = &stack.1[4]", "10:13 = 4", "11:13 = 0", "30:40 = &stack.1[4]", "31:10 = 7",
    "32:10 = &stack.1[7]", "33:10 = 0", "34:11 = 9", "35:11 = 1"],
   "37:5", "halted")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt memstCore (oracleOf "# a saved run: its nondet: and memread: records are inputs
nondet: site=4 ctx=[1] callee=d width=8 value=3 origin=input
memread: site=5 ctx=[3] addr=stack.1+7 width=8 value=9 origin=input
status: halted
") ==
  (#["3:10 = 8", "4:10 = &stack.1[0]", "7:10 = 0", "9:31 = 0", "9:10 = &stack.1[0]",
    "9:78 = &stack.1[0]", "10:13 = 4", "11:13 = 1", "14:13 = &stack.1[0]", "15:13 = 0",
    "16:13 = 0", "17:13 = 0", "19:13 = 7", "20:13 = &stack.1[7]", "21:13 = 1",
    "23:13 = &stack.1[1]", "24:13 = 1", "9:31 = 1", "9:10 = &stack.1[1]", "10:13 = 4",
    "11:13 = 1", "14:13 = &stack.1[1]", "15:13 = 0", "16:13 = 3", "17:13 = 3", "19:13 = 7",
    "20:13 = &stack.1[7]", "21:13 = 1", "23:13 = &stack.1[2]", "24:13 = 2", "9:31 = 2",
    "9:10 = &stack.1[2]", "10:13 = 4", "11:13 = 1", "14:13 = &stack.1[2]", "15:13 = 0",
    "16:13 = 0", "17:13 = 0", "19:13 = 7", "20:13 = &stack.1[7]", "21:13 = 1",
    "23:13 = &stack.1[3]", "24:13 = 3", "9:31 = 3", "9:10 = &stack.1[3]", "10:13 = 4",
    "11:13 = 1", "14:13 = &stack.1[3]", "15:13 = 0", "16:13 = 0", "17:13 = 0", "19:13 = 7",
    "20:13 = &stack.1[7]", "21:13 = 1", "23:13 = &stack.1[4]", "24:13 = 4", "9:31 = 4",
    "9:10 = &stack.1[4]", "10:13 = 4", "11:13 = 0", "30:40 = &stack.1[4]", "31:10 = 7",
    "32:10 = &stack.1[7]", "33:10 = 9", "34:11 = 9", "35:11 = 0"],
   "36:5", "assert-failed")

/-! ## `memin`

A memory and a pointer as loop inputs (`ins`): the body reads the input memory, whose cells are keyed without a context (its `sea.mem.nondet` is outside the loop). The input gives a cell with a hexadecimal offset. -/

def meminText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"memin\"}> ({
    %0 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %1 = \"sea.alloca\"(%0) <{align = 1 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %2 = \"sea.mem.nondet\"() <{name = \"c\", site = 2 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %3 = \"sea.const\"() <{value = 0 : i64}> : () -> i64
    %4 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    \"sea.loop\"(%3, %4, %2, %1)[^bb1] <{operandSegmentSizes = array<i32: 2, 2>}> ({
    ^bb0(%arg0: i64, %arg1: i8, %arg2: !sea.mem<!sea.ptr<64>, i8>, %arg3: !sea.ptr<64>):
      %8 = \"sea.const\"() <{value = 2 : i64}> : () -> i64
      %9 = \"sea.icmp\"(%arg0, %8) <{predicate = 6 : i64}> : (i64, i64) -> i1
      \"sea.cond_br\"(%9)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb1:  // pred: ^bb0
      %10 = \"sea.ptr.add\"(%arg3, %arg0) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
      %11 = \"sea.load\"(%arg2, %10) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
      %12 = \"sea.add\"(%arg1, %11) : (i8, i8) -> i8
      %13 = \"sea.const\"() <{value = 1 : i64}> : () -> i64
      %14 = \"sea.add\"(%arg0, %13) : (i64, i64) -> i64
      \"sea.loop.next\"(%14, %12) : (i64, i8) -> ()
    ^bb2:  // pred: ^bb0
      \"sea.loop.exit\"(%arg1) <{exit = 0 : i64}> : (i8) -> ()
    }, {
    }) : (i64, i8, !sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> ()
  ^bb1(%5: i8):  // pred: ^bb0
    %6 = \"sea.const\"() <{value = 7 : i8}> : () -> i8
    %7 = \"sea.icmp\"(%5, %6) <{predicate = 1 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%7) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def meminCore : Prog :=
  { slots := 19,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.pure 0 (PureOp.const (Val.bv 64 4#64)) [] true "3:10",
                           Instr.eff (some 1) (EffOp.alloca 1) [0] true "4:10",
                           Instr.eff (some 2) (EffOp.memNondet 2) [] false "5:10",
                           Instr.pure 3 (PureOp.const (Val.bv 64 0#64)) [] true "6:10",
                           Instr.pure 4 (PureOp.const (Val.bv 8 0#8)) [] true "7:10"],
                  term := Term.loop
                            [3, 4]
                            [2, 1]
                            [Kind.bv 64, Kind.bv 8]
                            [Kind.mem, Kind.ptr]
                            [[Kind.bv 8]]
                            2
                            [1]
                            [(3, "9:10"), (4, "9:22"), (1, "9:68")] none },
                { params := [5],
                  observe := [(5, "24:8")],
                  body := [Instr.pure 6 (PureOp.const (Val.bv 8 7#8)) [] true "25:10",
                           Instr.pure 7 (PureOp.icmp (Sea.Pred.ne) 8) [5, 6] true "26:10",
                           Instr.eff none (EffOp.check 0) [7] false "27:5"],
                  term := Term.halt "28:5" },
                { params := [8, 9, 10, 11],
                  observe := [],
                  body := [Instr.pure 12 (PureOp.const (Val.bv 64 2#64)) [] true "10:12",
                           Instr.pure 13 (PureOp.icmp (Sea.Pred.ult) 64) [8, 12] true "11:12"],
                  term := Term.condBr 13 3 [] 4 [] },
                { params := [],
                  observe := [],
                  body := [Instr.pure 14 (PureOp.ptrAdd) [11, 8] true "14:13",
                           Instr.eff (some 15) (EffOp.load 1) [10, 14] true "15:13",
                           Instr.pure 16 (PureOp.bin (BinK.add) 8) [9, 15] true "16:13",
                           Instr.pure 17 (PureOp.const (Val.bv 64 1#64)) [] true "17:13",
                           Instr.pure 18 (PureOp.bin (BinK.add) 64) [8, 17] true "18:13"],
                  term := Term.next [18, 16] [(18, "9:10"), (16, "9:22")] "19:7" },
                { params := [], observe := [], body := [], term := Term.exit 0 [9] "21:7" }] }

#guard checked meminText == some meminCore

namespace GenMemin

/-- `^loop0_bb1`. -/
def loop0_bb1 (fuel : Nat) (varg0 : BitVec 64) (varg1 : BitVec 8) (varg2 : Mem) (varg3 : Ptr)
    : Sea (LoopStep (BitVec 64 × BitVec 8) (BitVec 8)) := do
  let v10 : Ptr := varg3.add varg0
  let v11 : BitVec 8 ← Sea.load 1 varg2 v10
  let v12 : BitVec 8 := varg1 + v11
  let v13 : BitVec 64 := 1#64
  let v14 : BitVec 64 := varg0 + v13
  pure (.next (v14, v12))

/-- `^loop0_bb2`. -/
def loop0_bb2 (fuel : Nat) (varg1 : BitVec 8)
    : Sea (LoopStep (BitVec 64 × BitVec 8) (BitVec 8)) := do
  pure (.exit varg1)

/-- `^loop0_bb0(%arg0, %arg1, %arg2, %arg3)`. -/
def loop0_bb0 (fuel : Nat) (varg0 : BitVec 64) (varg1 : BitVec 8) (varg2 : Mem) (varg3 : Ptr)
    : Sea (LoopStep (BitVec 64 × BitVec 8) (BitVec 8)) := do
  let v8 : BitVec 64 := 2#64
  let v9 : Bool := varg0.ult v8
  if v9 then
    loop0_bb1 fuel varg0 varg1 varg2 varg3
  else
    loop0_bb2 fuel varg1

/-- `^bb1(%5)`. -/
def bb1 (fuel : Nat) (v5 : BitVec 8) : Sea Unit := do
  let v6 : BitVec 8 := 7#8
  let v7 : Bool := v5 != v6
  Sea.check 0 v7
  pure ()

/-- `^bb0`. -/
def bb0 (fuel : Nat) : Sea Unit := do
  let v0 : BitVec 64 := 4#64
  let v1 : Ptr ← Sea.alloca v0 1
  let v2 : Mem ← Sea.memNondet 2
  let v3 : BitVec 64 := 0#64
  let v4 : BitVec 8 := 0#8
  let e : BitVec 8 ← Sea.loop fuel (fun x s => loop0_bb0 fuel s.1 s.2 x.1 x.2)
      (v2, v1) (v3, v4)
  bb1 fuel e

end GenMemin

#guard_generated meminText in GenMemin

theorem memin_denote_gen : meminCore.denoteAt = GenMemin.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceAt meminCore Oracle.zero ==
  (#["3:10 = 4", "4:10 = &stack.1[0]", "6:10 = 0", "7:10 = 0", "9:10 = 0", "9:22 = 0",
    "9:68 = &stack.1[0]", "10:12 = 2", "11:12 = 1", "14:13 = &stack.1[0]", "15:13 = 0",
    "16:13 = 0", "17:13 = 1", "18:13 = 1", "9:10 = 1", "9:22 = 0", "10:12 = 2", "11:12 = 1",
    "14:13 = &stack.1[1]", "15:13 = 0", "16:13 = 0", "17:13 = 1", "18:13 = 2", "9:10 = 2",
    "9:22 = 0", "10:12 = 2", "11:12 = 0", "24:8 = 0", "25:10 = 7", "26:10 = 1"],
   "28:5", "halted")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt meminCore (oracleOf "2@stack.1+0x1=7
") ==
  (#["3:10 = 4", "4:10 = &stack.1[0]", "6:10 = 0", "7:10 = 0", "9:10 = 0", "9:22 = 0",
    "9:68 = &stack.1[0]", "10:12 = 2", "11:12 = 1", "14:13 = &stack.1[0]", "15:13 = 0",
    "16:13 = 0", "17:13 = 1", "18:13 = 1", "9:10 = 1", "9:22 = 0", "10:12 = 2", "11:12 = 1",
    "14:13 = &stack.1[1]", "15:13 = 7", "16:13 = 7", "17:13 = 1", "18:13 = 2", "9:10 = 2",
    "9:22 = 7", "10:12 = 2", "11:12 = 0", "24:8 = 7", "25:10 = 7", "26:10 = 0"],
   "27:5", "assert-failed")

/-! ## `fail`

An assert in the head that fails in iteration 2 on the input, which gives site 1 a value in every context (`1=9`) and another in context `[2]` (`1@[2]=5`), which wins there. -/

def failText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"fail\"}> ({
    %0 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    \"sea.loop\"(%0)[^bb1] <{operandSegmentSizes = array<i32: 1, 0>}> ({
    ^bb0(%arg0: i8):
      %1 = \"sea.nondet\"() <{callee = \"v\", site = 1 : i64}> : () -> i8
      %2 = \"sea.icmp\"(%1, %arg0) <{predicate = 6 : i64}> : (i8, i8) -> i1
      %3 = \"sea.const\"() <{value = 2 : i8}> : () -> i8
      %4 = \"sea.icmp\"(%arg0, %3) <{predicate = 6 : i64}> : (i8, i8) -> i1
      %5 = \"sea.or\"(%2, %4) : (i1, i1) -> i1
      \"sea.assert\"(%5) : (i1) -> ()
      %6 = \"sea.const\"() <{value = 4 : i8}> : () -> i8
      %7 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
      %8 = \"sea.add\"(%arg0, %7) : (i8, i8) -> i8
      %9 = \"sea.icmp\"(%8, %6) <{predicate = 6 : i64}> : (i8, i8) -> i1
      \"sea.cond_br\"(%9)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb1:  // pred: ^bb0
      \"sea.loop.next\"(%8) : (i8) -> ()
    ^bb2:  // pred: ^bb0
      \"sea.loop.exit\"() <{exit = 0 : i64}> : () -> ()
    }, {
    }) : (i8) -> ()
  ^bb1:  // pred: ^bb0
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def failCore : Prog :=
  { slots := 11,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.pure 0 (PureOp.const (Val.bv 8 0#8)) [] true "3:10"],
                  term := Term.loop [0] [] [Kind.bv 8] [] [[]] 2 [1] [(0, "5:10")] none },
                { params := [], observe := [], body := [], term := Term.halt "24:5" },
                { params := [1],
                  observe := [],
                  body := [Instr.eff (some 2) (EffOp.nondet 8 1) [] true "6:12",
                           Instr.pure 3 (PureOp.icmp (Sea.Pred.ult) 8) [2, 1] true "7:12",
                           Instr.pure 4 (PureOp.const (Val.bv 8 2#8)) [] true "8:12",
                           Instr.pure 5 (PureOp.icmp (Sea.Pred.ult) 8) [1, 4] true "9:12",
                           Instr.pure 6 (PureOp.boolBin (BoolK.or)) [3, 5] true "10:12",
                           Instr.eff none (EffOp.check 0) [6] false "11:7",
                           Instr.pure 7 (PureOp.const (Val.bv 8 4#8)) [] true "12:12",
                           Instr.pure 8 (PureOp.const (Val.bv 8 1#8)) [] true "13:12",
                           Instr.pure 9 (PureOp.bin (BinK.add) 8) [1, 8] true "14:12",
                           Instr.pure 10 (PureOp.icmp (Sea.Pred.ult) 8) [9, 7] true "15:12"],
                  term := Term.condBr 10 3 [] 4 [] },
                { params := [], observe := [], body := [], term := Term.next [9] [(9, "5:10")] "18:7" },
                { params := [], observe := [], body := [], term := Term.exit 0 [] "20:7" }] }

#guard checked failText == some failCore

namespace GenFail

/-- `^loop0_bb1`. -/
def loop0_bb1 (fuel : Nat) (v8 : BitVec 8) : Sea (LoopStep (BitVec 8) (Unit)) := do
  pure (.next v8)

/-- `^loop0_bb2`. -/
def loop0_bb2 (fuel : Nat) : Sea (LoopStep (BitVec 8) (Unit)) := do
  pure (.exit ())

/-- `^loop0_bb0(%arg0)`. -/
def loop0_bb0 (fuel : Nat) (varg0 : BitVec 8) : Sea (LoopStep (BitVec 8) (Unit)) := do
  let v1 : BitVec 8 ← Sea.nondet 8 1
  let v2 : Bool := v1.ult varg0
  let v3 : BitVec 8 := 2#8
  let v4 : Bool := varg0.ult v3
  let v5 : Bool := v2 || v4
  Sea.check 0 v5
  let v6 : BitVec 8 := 4#8
  let v7 : BitVec 8 := 1#8
  let v8 : BitVec 8 := varg0 + v7
  let v9 : Bool := v8.ult v6
  if v9 then
    loop0_bb1 fuel v8
  else
    loop0_bb2 fuel

/-- `^bb1`. -/
def bb1 (fuel : Nat) : Sea Unit := do
  pure ()

/-- `^bb0`. -/
def bb0 (fuel : Nat) : Sea Unit := do
  let v0 : BitVec 8 := 0#8
  let e : Unit ← Sea.loop fuel (fun x s => loop0_bb0 fuel s)
      () v0
  bb1 fuel

end GenFail

#guard_generated failText in GenFail

theorem fail_denote_gen : failCore.denoteAt = GenFail.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceAt failCore Oracle.zero ==
  (#["3:10 = 0", "5:10 = 0", "6:12 = 0", "7:12 = 0", "8:12 = 2", "9:12 = 1", "10:12 = 1",
    "12:12 = 4", "13:12 = 1", "14:12 = 1", "15:12 = 1", "5:10 = 1", "6:12 = 0", "7:12 = 1",
    "8:12 = 2", "9:12 = 1", "10:12 = 1", "12:12 = 4", "13:12 = 1", "14:12 = 2", "15:12 = 1",
    "5:10 = 2", "6:12 = 0", "7:12 = 1", "8:12 = 2", "9:12 = 0", "10:12 = 1", "12:12 = 4",
    "13:12 = 1", "14:12 = 3", "15:12 = 1", "5:10 = 3", "6:12 = 0", "7:12 = 1", "8:12 = 2",
    "9:12 = 0", "10:12 = 1", "12:12 = 4", "13:12 = 1", "14:12 = 4", "15:12 = 0"],
   "24:5", "halted")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt failCore (oracleOf "1@[2]=5
1=9
") ==
  (#["3:10 = 0", "5:10 = 0", "6:12 = 9", "7:12 = 0", "8:12 = 2", "9:12 = 1", "10:12 = 1",
    "12:12 = 4", "13:12 = 1", "14:12 = 1", "15:12 = 1", "5:10 = 1", "6:12 = 9", "7:12 = 0",
    "8:12 = 2", "9:12 = 1", "10:12 = 1", "12:12 = 4", "13:12 = 1", "14:12 = 2", "15:12 = 1",
    "5:10 = 2", "6:12 = 5", "7:12 = 0", "8:12 = 2", "9:12 = 0", "10:12 = 0"],
   "11:7", "assert-failed")

/-! ## `forever`

A loop that does not exit. sea-run stops it at `--max-steps` with `status: step-limit`, a cut-off; its trace up to there is a prefix of the evaluator's with a larger loop fuel. Out of loop fuel, the evaluator ends `blocked` (`Sea.loop`), at the `sea.loop.next` of the last iteration. -/

def foreverText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"forever\"}> ({
    %0 = \"sea.const\"() <{value = 0 : i16}> : () -> i16
    \"sea.loop\"(%0)[^bb1] <{operandSegmentSizes = array<i32: 1, 0>}> ({
    ^bb0(%arg0: i16):
      %1 = \"sea.const\"() <{value = 1 : i16}> : () -> i16
      %2 = \"sea.add\"(%arg0, %1) : (i16, i16) -> i16
      \"sea.loop.next\"(%2) : (i16) -> ()
    }, {
    }) : (i16) -> ()
  ^bb1:  // pred: ^bb0
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def foreverCore : Prog :=
  { slots := 4,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.pure 0 (PureOp.const (Val.bv 16 0#16)) [] true "3:10"],
                  term := Term.loop [0] [] [Kind.bv 16] [] [[]] 2 [1] [(0, "5:10")] none },
                { params := [], observe := [], body := [], term := Term.halt "12:5" },
                { params := [1],
                  observe := [],
                  body := [Instr.pure 2 (PureOp.const (Val.bv 16 1#16)) [] true "6:12",
                           Instr.pure 3 (PureOp.bin (BinK.add) 16) [1, 2] true "7:12"],
                  term := Term.next [3] [(3, "5:10")] "8:7" }] }

#guard checked foreverText == some foreverCore

namespace GenForever

/-- `^loop0_bb0(%arg0)`. -/
def loop0_bb0 (fuel : Nat) (varg0 : BitVec 16) : Sea (LoopStep (BitVec 16) (Unit)) := do
  let v1 : BitVec 16 := 1#16
  let v2 : BitVec 16 := varg0 + v1
  pure (.next v2)

/-- `^bb1`. -/
def bb1 (fuel : Nat) : Sea Unit := do
  pure ()

/-- `^bb0`. -/
def bb0 (fuel : Nat) : Sea Unit := do
  let v0 : BitVec 16 := 0#16
  let e : Unit ← Sea.loop fuel (fun x s => loop0_bb0 fuel s)
      () v0
  bb1 fuel

end GenForever

#guard_generated foreverText in GenForever

theorem forever_denote_gen : foreverCore.denoteAt = GenForever.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace --max-steps=17 ends `step-limit` with these values
#guard (traceAtFuel 6 foreverCore Oracle.zero).1.extract 0 17 ==
  #["3:10 = 0", "5:10 = 0", "6:12 = 1", "7:12 = 1", "5:10 = 1", "6:12 = 1", "7:12 = 2",
    "5:10 = 2", "6:12 = 1", "7:12 = 3", "5:10 = 3", "6:12 = 1", "7:12 = 4", "5:10 = 4",
    "6:12 = 1", "7:12 = 5", "5:10 = 5"]

-- six iterations, then out of fuel at the `sea.loop.next`
#guard (traceAtFuel 6 foreverCore Oracle.zero).2 == ("8:7", "assume-blocked")
-- the constant, then per iteration the state, the constant and the sum;
-- the state of iteration 6 is logged at the `sea.loop.next` that binds it,
-- as sea-run logs it there
#guard (traceAtFuel 6 foreverCore Oracle.zero).1.size == 1 + 6 * 3 + 1

/-! ## Sites with a context of their own

A site op may carry a context (`ctx`, which sea-unroll gives the copies
it makes): sea-run reads it at that context instead of the run's
(`siteCtxOf`). Outside a loop body the run's context is `[]`, so the op
reads under `Sea.atCtx` of its context: `sea.nondet` (integer and
`i1`), `sea.mem.nondet` (its cells) and `sea.memhavoc` (the cells it
havocs). The input gives site 7 a value in every context, another in
`[]` and another in `[3]`, and the memories' cells at their contexts. -/

def ctxsText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"ctxs\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"v\", ctx = [3], site = 7 : i64}> : () -> i8
    %1 = \"sea.nondet\"() <{callee = \"v\", site = 7 : i64}> : () -> i8
    %2 = \"sea.nondet\"() <{callee = \"b\", ctx = [1, 2], site = 8 : i64}> : () -> i1
    %3 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %4 = \"sea.alloca\"(%3) <{align = 1 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %5 = \"sea.mem.nondet\"() <{ctx = [2], name = \"m\", site = 2 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %6 = \"sea.load\"(%5, %4) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %7 = \"sea.const\"() <{value = 2 : i64}> : () -> i64
    %8 = \"sea.memhavoc\"(%5, %4, %7) <{ctx = [0, 1], inplace, site = 5 : i64}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %9 = \"sea.const\"() <{value = 1 : i64}> : () -> i64
    %10 = \"sea.ptr.add\"(%4, %9) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %11 = \"sea.load\"(%8, %10) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %12 = \"sea.add\"(%0, %1) : (i8, i8) -> i8
    %13 = \"sea.add\"(%12, %6) : (i8, i8) -> i8
    %14 = \"sea.add\"(%13, %11) : (i8, i8) -> i8
    %15 = \"sea.const\"() <{value = 16 : i8}> : () -> i8
    %16 = \"sea.icmp\"(%14, %15) <{predicate = 1 : i64}> : (i8, i8) -> i1
    %17 = \"sea.or\"(%16, %2) : (i1, i1) -> i1
    \"sea.assert\"(%17) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def ctxsCore : Prog :=
  { slots := 18,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.eff (some 0) (EffOp.nondetAt [.iter 3] 8 7) [] true "3:10",
                           Instr.eff (some 1) (EffOp.nondet 8 7) [] true "4:10",
                           Instr.eff (some 2) (EffOp.nondetBoolAt [.iter 1, .iter 2] 8) [] true "5:10",
                           Instr.pure 3 (PureOp.const (Val.bv 64 4#64)) [] true "6:10",
                           Instr.eff (some 4) (EffOp.alloca 1) [3] true "7:10",
                           Instr.eff (some 5) (EffOp.memNondetAt [.iter 2] 2) [] false "8:10",
                           Instr.eff (some 6) (EffOp.load 1) [5, 4] true "9:10",
                           Instr.pure 7 (PureOp.const (Val.bv 64 2#64)) [] true "10:10",
                           Instr.eff (some 8) (EffOp.memhavocAt [.iter 0, .iter 1] 5 false) [5, 4, 7] false "11:10",
                           Instr.pure 9 (PureOp.const (Val.bv 64 1#64)) [] true "12:10",
                           Instr.pure 10 (PureOp.ptrAdd) [4, 9] true "13:11",
                           Instr.eff (some 11) (EffOp.load 1) [8, 10] true "14:11",
                           Instr.pure 12 (PureOp.bin (BinK.add) 8) [0, 1] true "15:11",
                           Instr.pure 13 (PureOp.bin (BinK.add) 8) [12, 6] true "16:11",
                           Instr.pure 14 (PureOp.bin (BinK.add) 8) [13, 11] true "17:11",
                           Instr.pure 15 (PureOp.const (Val.bv 8 16#8)) [] true "18:11",
                           Instr.pure 16 (PureOp.icmp (Sea.Pred.ne) 8) [14, 15] true "19:11",
                           Instr.pure 17 (PureOp.boolBin (BoolK.or)) [16, 2] true "20:11",
                           Instr.eff none (EffOp.check 0) [17] false "21:5"],
                  term := Term.halt "22:5" }] }

#guard checked ctxsText == some ctxsCore

namespace GenCtxs

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : BitVec 8 ← Sea.atCtx [.iter 3] (Sea.nondet 8 7)
  let v1 : BitVec 8 ← Sea.nondet 8 7
  let v2 : Bool ← Sea.atCtx [.iter 1, .iter 2] (Sea.nondetBool 8)
  let v3 : BitVec 64 := 4#64
  let v4 : Ptr ← Sea.alloca v3 1
  let v5 : Mem ← Sea.atCtx [.iter 2] (Sea.memNondet 2)
  let v6 : BitVec 8 ← Sea.load 1 v5 v4
  let v7 : BitVec 64 := 2#64
  let v8 : Mem ← Sea.atCtx [.iter 0, .iter 1] (Sea.memhavoc 5 v5 v4 v7)
  let v9 : BitVec 64 := 1#64
  let v10 : Ptr := v4.add v9
  let v11 : BitVec 8 ← Sea.load 1 v8 v10
  let v12 : BitVec 8 := v0 + v1
  let v13 : BitVec 8 := v12 + v6
  let v14 : BitVec 8 := v13 + v11
  let v15 : BitVec 8 := 16#8
  let v16 : Bool := v14 != v15
  let v17 : Bool := v16 || v2
  Sea.check 0 v17
  pure ()

end GenCtxs

#guard_generated ctxsText in GenCtxs

theorem ctxs_denote_gen : ctxsCore.denote = GenCtxs.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceAt ctxsCore Oracle.zero ==
  (#["3:10 = 0", "4:10 = 0", "5:10 = 0", "6:10 = 4", "7:10 = &stack.1[0]", "9:10 = 0",
    "10:10 = 2", "12:10 = 1", "13:11 = &stack.1[1]", "14:11 = 0", "15:11 = 0", "16:11 = 0",
    "17:11 = 0", "18:11 = 16", "19:11 = 1", "20:11 = 1"],
   "22:5", "halted")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt ctxsCore (oracleOf "7@[3]=5
7=9
7@[]=1
8=1
8@[1,2]=0
2@[2]@stack.1+0=4
2@stack.1+0=100
5@[0,1]@stack.1+1=6
5@stack.1+1=50
") ==
  (#["3:10 = 5", "4:10 = 1", "5:10 = 0", "6:10 = 4", "7:10 = &stack.1[0]", "9:10 = 4",
    "10:10 = 2", "12:10 = 1", "13:11 = &stack.1[1]", "14:11 = 6", "15:11 = 6", "16:11 = 10",
    "17:11 = 16", "18:11 = 16", "19:11 = 0", "20:11 = 0"],
   "21:5", "assert-failed")

/-! ## The checker's refusals

A loop body makes no object (`sea.alloca`, `sea.malloc`,
`sea.ptr.nondet`, `sea.global`, `sea.segment`) and does not end the run
(`sea.halt`, `sea.unreachable`): sea-mlir's verifier refuses both, and
the checker reports them. A cycle inside a body, other than through a
nested `sea.loop`, is a CFG loop, which the deep embedding does not
cover; `sea.loop.next` passes the state's arity. -/

/-- A program whose loop body is `body` (generic form, no state). -/
def withBody (body : String) : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"bad\"}> ({
    \"sea.loop\"()[^bb1] <{operandSegmentSizes = array<i32: 0, 0>}> ({
" ++ body ++ "
    }, {
    }) : () -> ()
  ^bb1:
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

-- the program with an empty iteration is accepted
#guard (checked (withBody "    ^bb0:
      \"sea.loop.next\"() : () -> ()")).isSome

#guard (problems (withBody "    ^bb0:
      %0 = \"sea.const\"() <{value = 1 : i64}> : () -> i64
      %1 = \"sea.alloca\"(%0) <{align = 1 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
      \"sea.loop.next\"() : () -> ()")).any (·.startsWith "sea.alloca in a sea.loop body")

#guard (problems (withBody "    ^bb0:
      \"sea.halt\"() : () -> ()")).any (·.startsWith "sea.halt in a sea.loop body")

#guard (problems (withBody "    ^bb0:
      \"sea.br\"()[^bb1] : () -> ()
    ^bb1:
      \"sea.br\"()[^bb0] : () -> ()")).any (·.startsWith "a loop through block")

-- a site with a context in a body: sea-mlir's verifier refuses it
#guard (problems (withBody "    ^bb0:
      %0 = \"sea.nondet\"() <{callee = \"v\", ctx = [3], site = 7 : i64}> : () -> i8
      \"sea.loop.next\"() : () -> ()")).any (·.startsWith "sea.nondet with a ctx in a sea.loop body")

-- an object-making op with a context: sea-run names its object `stack.1.3`,
-- and sea-bed's objects have no context
#guard (problems "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"a\"}> ({
    %0 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %1 = \"sea.alloca\"(%0) <{align = 1 : i64, ctx = [3], site = 1 : i64}> : (i64) -> !sea.ptr<64>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()").any (·.startsWith "sea.alloca with a ctx")

/-- A one-block program around `ops`. -/
def topLevel (ops : String) : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"a\"}> ({
" ++ ops ++ "
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

#guard (problems (topLevel "    %0 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %1 = \"sea.malloc\"(%0) <{ctx = [3], site = 1 : i64}> : (i64) -> !sea.ptr<64>")).any
  (·.startsWith "sea.malloc with a ctx")

#guard (problems (topLevel "    %0 = \"sea.ptr.nondet\"() <{ctx = [3], site = 1 : i64}> : () -> !sea.ptr<64>")).any
  (·.startsWith "sea.ptr.nondet with a ctx")

-- the ctx forms sea-mlir's verifier refuses: an empty one, and an entry
-- that is neither a non-negative i64 nor -1 (the summary entry `*`)
#guard (problems (topLevel "    %0 = \"sea.nondet\"() <{callee = \"v\", ctx = [], site = 7 : i64}> : () -> i8")).any
  (·.startsWith "sea.nondet: context must not be empty")

#guard (problems (topLevel "    %0 = \"sea.nondet\"() <{callee = \"v\", ctx = [3 : i32], site = 7 : i64}> : () -> i8")).any
  (·.startsWith "sea.nondet: context entries must be non-negative i64")

#guard (problems (topLevel "    %0 = \"sea.nondet\"() <{callee = \"v\", ctx = [-2], site = 7 : i64}> : () -> i8")).any
  (·.startsWith "sea.nondet: context entries must be non-negative i64")

-- the i64 forms are taken
#guard (problems (topLevel "    %0 = \"sea.nondet\"() <{callee = \"v\", ctx = [3 : i64, 0], site = 7 : i64}> : () -> i8")).isEmpty

#guard !(problems (withBody "    ^bb0:
      %0 = \"sea.const\"() <{value = 1 : i64}> : () -> i64
      \"sea.loop.next\"(%0) : (i64) -> ()")).isEmpty

/-! ## The certificates refuse loops and sites with a context

The certificate commands cover loop-free programs whose sites read at the
run's context; they say so instead of failing in the proof. -/

/-- error: sea_cert: the program has a sea.loop; certificates cover loop-free programs -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.DeepLoops.CertSingle singleCore

-- a loop program has more than one block (its body's), which `sea_cert_prog`
-- refuses first
/-- error: sea_cert: one block only (multi-block is not covered) -/
#guard_msgs in
sea_cert_prog SeaBed.Tests.DeepLoops.CertSingleOne singleCore

/-- error: sea_cert: the program has a site with a ctx attribute; certificates cover sites read at the run's context -/
#guard_msgs in
sea_cert_prog SeaBed.Tests.DeepLoops.CertCtxs ctxsCore

/-- error: sea_cert: the program has a site with a ctx attribute; certificates cover sites read at the run's context -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.DeepLoops.CertCtxsMulti ctxsCore

/-! ## Inputs with contexts

sea-run's rules (sea-mlir main 4bac58c, `--input` and `--input-file`; the
summary entry `*` since fa8f224): a key with a context holds in that
context only, `[]` included; a key
without one holds in every context, and the key with the context read
wins over it. A key given twice is an error, unless both lines are
records of a saved run, where the later wins. A record without `ctx=`
holds in every context. A cell offset is read at radix 0 (`0x`
hexadecimal, a leading `0` octal). -/

#guard (oracleOf "7=5\n7@[3,0]=6\n").scalarAt [] 7 8 == 5
#guard (oracleOf "7=5\n7@[3,0]=6\n").scalarAt [.iter 3, .iter 0] 7 8 == 6
#guard (oracleOf "7=5\n7@[3,0]=6\n").scalarAt [.iter 3] 7 8 == 5
#guard (oracleOf "7@[]=5\n").scalarAt [] 7 8 == 5
#guard (oracleOf "7@[]=5\n").scalarAt [.iter 0] 7 8 == 0
-- the summary entry `*`: a key at `[*]` holds at `[.summary]` only, and
-- one without a context there too
#guard (oracleOf "7=5\n7@[0]=6\n").scalarAt [.summary] 7 8 == 5
#guard (oracleOf "7=5\n7@[*]=6\n").scalarAt [.summary] 7 8 == 6
#guard (oracleOf "7=5\n7@[*]=6\n").scalarAt [.iter 0] 7 8 == 5
#guard (oracleOf "7@[3,*]=6\n").scalarAt [.iter 3, .summary] 7 8 == 6
#guard (oracleOf "7@[3, *]=6\n").scalarAt [.iter 3, .summary] 7 8 == 6
#guard (oracleOf "7=5\n7@[3,*]=6\n").scalarAt [.iter 3] 7 8 == 5
#guard (oracleOf "7@[*,2]=6\n").scalarAt [.summary, .iter 2] 7 8 == 6
#guard (oracleOf "nondet: site=7 ctx=[3,*] callee=v width=8 value=4 origin=input\n").scalarAt
  [.iter 3, .summary] 7 8 == 4
#guard (oracleOf "2@[*]@stack.1+1=9\n").cellAt [.summary] 2 (.mk .stack 1 1) 1 == 9
#guard (oracleOf "memread: site=2 ctx=[*] addr=stack.1+1 width=8 value=9 origin=input\n").cellAt
  [.summary] 2 (.mk .stack 1 1) 1 == 9
#guard (oracleOf "2@[1]@stack.1+0x10=9\n").cellAt [.iter 1] 2 (.mk .stack 1 1) 16 == 9
#guard (oracleOf "2@[1]@stack.1+010=9\n").cellAt [.iter 1] 2 (.mk .stack 1 1) 8 == 9
#guard (oracleOf "2@[1]@stack.1+010=9\n").cellAt [.iter 0] 2 (.mk .stack 1 1) 8 == 0
#guard (oracleOf "2@stack.1+3=-1\n").cellAt [.iter 4] 2 (.mk .stack 1 1) 3 == 0xff
#guard (oracleOf "nondet: site=4 ctx=[0] value=1\nnondet: site=4 ctx=[0] value=2\n").scalarAt
  [.iter 0] 4 8 == 2
#guard (oracleOf "memread: site=3 addr=stack.1+2 width=8 value=7 origin=input\n").cellAt
  [.iter 5] 3 (.mk .stack 1 1) 2 == 7
-- the other lines of a saved run are skipped
#guard (Inputs.parse "status: halted\nat: loc(\"a\":1:2)\nsteps: 3\n").toOption.isSome

/-- Whether an input file is refused as a duplicate. -/
def duplicate (text : String) : Bool :=
  match Inputs.parse text with
  | .error e => e.startsWith "interp.input-duplicate"
  | .ok _ => false

#guard duplicate "7=5\n7=6\n"
#guard !duplicate "7=5\n7@[]=6\n"
#guard duplicate "7@[0]=1\nnondet: site=7 ctx=[0] value=2\n"
#guard duplicate "nondet: site=7 ctx=[0] value=2\n7@[0]=1\n"
#guard !duplicate "nondet: site=7 ctx=[0] value=2\nnondet: site=7 ctx=[0] value=3\n"
#guard duplicate "7@[*]=5\n7@[*]=6\n"
#guard (Inputs.parse "7@[*]=5\n7@[0]=6\n").toOption.isSome
-- an unclosed context and a context that is not a list of indices are errors
#guard (Inputs.parse "7@[0=1\n").toOption.isNone
#guard (Inputs.parse "7@[a]=1\n").toOption.isNone
-- as in sea-mlir's `parseCtxText`: a negative entry, `**` and an empty entry
#guard (Inputs.parse "7@[-1]=1\n").toOption.isNone
#guard (Inputs.parse "7@[**]=1\n").toOption.isNone
#guard (Inputs.parse "7@[3,]=1\n").toOption.isNone

end SeaBed.Tests.DeepLoops
