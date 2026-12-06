-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Parse
import SeaBed.Deep.Check
import SeaBed.Deep.Inputs
import SeaBed.Deep.KernelRfl
import SeaBed.Deep.GenGuard
import SeaBed.Deep.Gen
import SeaBed.Deep.PassivePrint
import SeaBed.Deep.CertMultiElab

/-!
# `sea.box.all` in the deep embedding, against the generator and sea-run

Three small programs with `sea.box.all` (sea-mlir's docs/design/BoxAll.md
at 067e18ac), in MLIR's generic form as `sea-opt --mlir-print-op-generic`
prints them: a box of one dimension over a byte memory, two boxes in one
block (one of two dimensions with lower bounds and steps), and a box in
a `sea.loop` body over a keyed memory. For each, as in
`SeaBed.Tests.DeepLoops`:

1. its core (`Prog`), checked to be what the parser and checker give:
   each box ends its block (`Term.box`), and the ops after it are a block
   of their own;
2. the defs `sea-bed-gen` writes for it (`Sea.boxAll1`, `Sea.boxAll2`),
   checked by `#guard_generated`;
3. `core.denoteAt = bb0` by `kernel_rfl`, at every loop fuel;
4. the evaluator's traced runs (`Prog.runTrAt`) on the all-zero oracle and
   on input files: the value lines, the end location and the status, each
   copied from `sea-run --missing=zero --trace` on the same text and
   inputs (sea-run prints `"<file>":L:C`, here `L:C`).

Then the cut of a box by the loop fuel, `sea.shadow.key` in a box body
(on which sea-run ad732ed differed), the checker's
refusals (sea-mlir's verifier, and the ops sea-bed does not cover), the
refusals of the passive printer and the certificates, and the lemmas of
`SeaBed.Shallow.Box` on small boxes.

To update this file after a change: `#guard_generated` prints the
generator's text when it fails; `#eval checked <name>Text` prints the
core; the traces come from `sea-run --missing=zero --trace
[--input-file=F]` on the program text with `\"` unescaped.
-/

-- the generated defs bind values they do not use
set_option linter.unusedVariables false

namespace SeaBed.Tests.BoxAll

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

/-! ## `zeros`

A box of one dimension over the bytes of an object, read from a byte memory with a store at offset 3: the box is true when every byte is at most 1. The upper bound is a nondet: 0 gives the empty box (halted); 4 with the byte at offset 1 set to 7 makes index 1 false (assert-failed); 9 reads offset 8, one past the object, after the false index 1: the run ends with the load's error (out of bounds), as sea-run evaluates the whole box. -/

def zerosText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"zeros\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"n\", site = 0 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 3 : i64}> : () -> i64
    %2 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %3 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
    %4 = \"sea.mem.nondet\"() <{name = \"m\", site = 1 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %5 = \"sea.alloca\"(%2) <{align = 8 : i64, site = 2 : i64}> : (i64) -> !sea.ptr<64>
    %6 = \"sea.ptr.add\"(%5, %1) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %7 = \"sea.store\"(%4, %6, %3) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i8) -> !sea.mem<!sea.ptr<64>, i8>
    %8 = \"sea.box.all\"(%0) <{lowerBounds = array<i64: 0>, steps = array<i64: 1>}> ({
    ^bb0(%arg0: i64):
      %9 = \"sea.ptr.add\"(%5, %arg0) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
      %10 = \"sea.load\"(%7, %9) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
      %11 = \"sea.icmp\"(%10, %3) <{predicate = 7 : i64}> : (i8, i8) -> i1
      \"sea.yield\"(%11) : (i1) -> ()
    }) : (i64) -> i1
    \"sea.assert\"(%8) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def zerosCore : Prog :=
  { slots := 9,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.eff (some 0) (EffOp.nondet 64 0) [] true "3:10",
                           Instr.pure 1 (PureOp.const (Val.bv 64 3#64)) [] true "4:10",
                           Instr.pure 2 (PureOp.const (Val.bv 64 8#64)) [] true "5:10",
                           Instr.pure 3 (PureOp.const (Val.bv 8 1#8)) [] true "6:10",
                           Instr.eff (some 4) (EffOp.memNondet 1) [] false "7:10",
                           Instr.eff (some 5) (EffOp.alloca 2) [2] true "8:10",
                           Instr.pure 6 (PureOp.ptrAdd) [5, 1] true "9:10",
                           Instr.eff (some 7) (EffOp.store 1 false) [4, 6, 3] false "10:10"],
                  term := Term.box
                            8
                            [{ lo := 0#64, step := 1#64, ub := 0 }]
                            { slots := 7,
                              caps := [5, 7, 3],
                              idx := [3],
                              obs := [(3, "12:10")],
                              ops := [Instr.pure 4 (PureOp.ptrAdd) [0, 3] false "13:12",
                                      Instr.eff (some 5) (EffOp.load 1) [1, 4] true "14:13",
                                      Instr.pure
                                        6
                                        (PureOp.icmp (Sea.Pred.ule) 8)
                                        [5, 2]
                                        true
                                        "15:13"],
                              yield := 6 }
                            "11:10"
                            1 },
                { params := [],
                  observe := [],
                  body := [Instr.eff none (EffOp.check 0) [8] false "18:5"],
                  term := Term.halt "19:5" }] }

#guard checked zerosText == some zerosCore

namespace GenZeros

/-- `^bb0`. -/
def bb0 (fuel : Nat) : Sea Unit := do
  let v0 : BitVec 64 ← Sea.nondet 64 0
  let v1 : BitVec 64 := 3#64
  let v2 : BitVec 64 := 8#64
  let v3 : BitVec 8 := 1#8
  let v4 : Mem ← Sea.memNondet 1
  let v5 : Ptr ← Sea.alloca v2 2
  let v6 : Ptr := v5.add v1
  let v7 : Mem ← Sea.store 1 v4 v6 v3
  let v8 : Bool ← Sea.boxAll1 fuel 0#64 1#64 v0 fun varg0 => do
    let v9 : Ptr := v5.add varg0
    let v10 : BitVec 8 ← Sea.load 1 v7 v9
    let v11 : Bool := v10.ule v3
    pure v11
  Sea.check 0 v8
  pure ()

end GenZeros

#guard_generated zerosText in GenZeros

theorem zeros_denote_gen : zerosCore.denoteAt = GenZeros.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceAt zerosCore Oracle.zero ==
  (#["3:10 = 0", "4:10 = 3", "5:10 = 8", "6:10 = 1", "8:10 = &stack.2[0]", "9:10 = &stack.2[3]",
    "11:10 = 1"],
   "19:5", "halted")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt zerosCore (oracleOf "0=4
1@stack.2+1=7
") ==
  (#["3:10 = 4", "4:10 = 3", "5:10 = 8", "6:10 = 1", "8:10 = &stack.2[0]", "9:10 = &stack.2[3]",
    "12:10 = 0", "14:13 = 0", "15:13 = 1", "12:10 = 1", "14:13 = 7", "15:13 = 0", "12:10 = 2",
    "14:13 = 0", "15:13 = 1", "12:10 = 3", "14:13 = 1", "15:13 = 1", "11:10 = 0"],
   "18:5", "assert-failed")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt zerosCore (oracleOf "0=9
1@stack.2+1=7
") ==
  (#["3:10 = 9", "4:10 = 3", "5:10 = 8", "6:10 = 1", "8:10 = &stack.2[0]", "9:10 = &stack.2[3]",
    "12:10 = 0", "14:13 = 0", "15:13 = 1", "12:10 = 1", "14:13 = 7", "15:13 = 0", "12:10 = 2",
    "14:13 = 0", "15:13 = 1", "12:10 = 3", "14:13 = 1", "15:13 = 1", "12:10 = 4", "14:13 = 0",
    "15:13 = 1", "12:10 = 5", "14:13 = 0", "15:13 = 1", "12:10 = 6", "14:13 = 0", "15:13 = 1",
    "12:10 = 7", "14:13 = 0", "15:13 = 1", "12:10 = 8"],
   "14:13", "error")


/-! ## `grid`

Two boxes in one block, so that the block is cut twice: a box of two dimensions (lower bounds 1 and 0, steps 2 and 3) whose body is false at the index where `7 i + j` is the nondet `x`, and a box of one dimension from 5. The first upper bound is a nondet `r`; 0 gives an empty box. With `x = 24` and `r = 6`, index (3, 3) is false. -/

def gridText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"grid\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"x\", site = 0 : i64}> : () -> i64
    %1 = \"sea.nondet\"() <{callee = \"r\", site = 1 : i64}> : () -> i64
    %2 = \"sea.const\"() <{value = 7 : i64}> : () -> i64
    %3 = \"sea.box.all\"(%1, %2) <{lowerBounds = array<i64: 1, 0>, steps = array<i64: 2, 3>}> ({
    ^bb0(%arg1: i64, %arg2: i64):
      %9 = \"sea.mul\"(%arg1, %2) : (i64, i64) -> i64
      %10 = \"sea.add\"(%9, %arg2) : (i64, i64) -> i64
      %11 = \"sea.icmp\"(%10, %0) <{predicate = 1 : i64}> : (i64, i64) -> i1
      \"sea.yield\"(%11) : (i1) -> ()
    }) : (i64, i64) -> i1
    %4 = \"sea.const\"() <{value = true}> : () -> i1
    %5 = \"sea.box.all\"(%2) <{lowerBounds = array<i64: 5>, steps = array<i64: 1>}> ({
    ^bb0(%arg0: i64):
      %7 = \"sea.icmp\"(%arg0, %0) <{predicate = 6 : i64}> : (i64, i64) -> i1
      %8 = \"sea.xor\"(%7, %4) : (i1, i1) -> i1
      \"sea.yield\"(%8) : (i1) -> ()
    }) : (i64) -> i1
    %6 = \"sea.or\"(%3, %5) : (i1, i1) -> i1
    \"sea.assert\"(%6) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def gridCore : Prog :=
  { slots := 7,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.eff (some 0) (EffOp.nondet 64 0) [] true "3:10",
                           Instr.eff (some 1) (EffOp.nondet 64 1) [] true "4:10",
                           Instr.pure 2 (PureOp.const (Val.bv 64 7#64)) [] true "5:10"],
                  term := Term.box
                            3
                            [{ lo := 1#64, step := 2#64, ub := 1 },
                             { lo := 0#64, step := 3#64, ub := 2 }]
                            { slots := 7,
                              caps := [2, 0],
                              idx := [2, 3],
                              obs := [(2, "7:10"), (3, "7:22")],
                              ops := [Instr.pure
                                        4
                                        (PureOp.bin (BinK.mul) 64)
                                        [2, 0]
                                        true
                                        "8:12",
                                      Instr.pure
                                        5
                                        (PureOp.bin (BinK.add) 64)
                                        [4, 3]
                                        true
                                        "9:13",
                                      Instr.pure
                                        6
                                        (PureOp.icmp (Sea.Pred.ne) 64)
                                        [5, 1]
                                        true
                                        "10:13"],
                              yield := 6 }
                            "6:10"
                            1 },
                { params := [],
                  observe := [],
                  body := [Instr.pure 4 (PureOp.const (Val.bool true)) [] true "13:10"],
                  term := Term.box
                            5
                            [{ lo := 5#64, step := 1#64, ub := 2 }]
                            { slots := 5,
                              caps := [0, 4],
                              idx := [2],
                              obs := [(2, "15:10")],
                              ops := [Instr.pure
                                        3
                                        (PureOp.icmp (Sea.Pred.ult) 64)
                                        [2, 0]
                                        true
                                        "16:12",
                                      Instr.pure
                                        4
                                        (PureOp.boolBin (BoolK.xor))
                                        [3, 1]
                                        true
                                        "17:12"],
                              yield := 4 }
                            "14:10"
                            2 },
                { params := [],
                  observe := [],
                  body := [Instr.pure
                             6
                             (PureOp.boolBin (BoolK.or))
                             [3, 5]
                             true
                             "20:10",
                           Instr.eff none (EffOp.check 0) [6] false "21:5"],
                  term := Term.halt "22:5" }] }

#guard checked gridText == some gridCore

namespace GenGrid

/-- `^bb0`. -/
def bb0 (fuel : Nat) : Sea Unit := do
  let v0 : BitVec 64 ← Sea.nondet 64 0
  let v1 : BitVec 64 ← Sea.nondet 64 1
  let v2 : BitVec 64 := 7#64
  let v3 : Bool ← Sea.boxAll2 fuel 1#64 2#64 v1 0#64 3#64 v2 fun varg1 varg2 => do
    let v9 : BitVec 64 := varg1 * v2
    let v10 : BitVec 64 := v9 + varg2
    let v11 : Bool := v10 != v0
    pure v11
  let v4 : Bool := true
  let v5 : Bool ← Sea.boxAll1 fuel 5#64 1#64 v2 fun varg0 => do
    let v7 : Bool := varg0.ult v0
    let v8 : Bool := v7 ^^ v4
    pure v8
  let v6 : Bool := v3 || v5
  Sea.check 0 v6
  pure ()

end GenGrid

#guard_generated gridText in GenGrid

theorem grid_denote_gen : gridCore.denoteAt = GenGrid.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceAt gridCore Oracle.zero ==
  (#["3:10 = 0", "4:10 = 0", "5:10 = 7", "6:10 = 1", "13:10 = 1", "15:10 = 5", "16:12 = 0",
    "17:12 = 1", "15:10 = 6", "16:12 = 0", "17:12 = 1", "14:10 = 1", "20:10 = 1"],
   "22:5", "halted")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt gridCore (oracleOf "0=24
1=6
") ==
  (#["3:10 = 24", "4:10 = 6", "5:10 = 7", "7:10 = 1", "7:22 = 0", "8:12 = 7", "9:13 = 7",
    "10:13 = 1", "7:10 = 1", "7:22 = 3", "8:12 = 7", "9:13 = 10", "10:13 = 1", "7:10 = 1",
    "7:22 = 6", "8:12 = 7", "9:13 = 13", "10:13 = 1", "7:10 = 3", "7:22 = 0", "8:12 = 21",
    "9:13 = 21", "10:13 = 1", "7:10 = 3", "7:22 = 3", "8:12 = 21", "9:13 = 24", "10:13 = 0",
    "7:10 = 3", "7:22 = 6", "8:12 = 21", "9:13 = 27", "10:13 = 1", "7:10 = 5", "7:22 = 0",
    "8:12 = 35", "9:13 = 35", "10:13 = 1", "7:10 = 5", "7:22 = 3", "8:12 = 35", "9:13 = 38",
    "10:13 = 1", "7:10 = 5", "7:22 = 6", "8:12 = 35", "9:13 = 41", "10:13 = 1", "6:10 = 0",
    "13:10 = 1", "15:10 = 5", "16:12 = 1", "17:12 = 0", "15:10 = 6", "16:12 = 1", "17:12 = 0",
    "14:10 = 0", "20:10 = 0"],
   "21:5", "assert-failed")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt gridCore (oracleOf "0=6
1=6
") ==
  (#["3:10 = 6", "4:10 = 6", "5:10 = 7", "7:10 = 1", "7:22 = 0", "8:12 = 7", "9:13 = 7",
    "10:13 = 1", "7:10 = 1", "7:22 = 3", "8:12 = 7", "9:13 = 10", "10:13 = 1", "7:10 = 1",
    "7:22 = 6", "8:12 = 7", "9:13 = 13", "10:13 = 1", "7:10 = 3", "7:22 = 0", "8:12 = 21",
    "9:13 = 21", "10:13 = 1", "7:10 = 3", "7:22 = 3", "8:12 = 21", "9:13 = 24", "10:13 = 1",
    "7:10 = 3", "7:22 = 6", "8:12 = 21", "9:13 = 27", "10:13 = 1", "7:10 = 5", "7:22 = 0",
    "8:12 = 35", "9:13 = 35", "10:13 = 1", "7:10 = 5", "7:22 = 3", "8:12 = 35", "9:13 = 38",
    "10:13 = 1", "7:10 = 5", "7:22 = 6", "8:12 = 35", "9:13 = 41", "10:13 = 1", "6:10 = 1",
    "13:10 = 1", "15:10 = 5", "16:12 = 1", "17:12 = 0", "15:10 = 6", "16:12 = 0", "17:12 = 1",
    "14:10 = 0", "20:10 = 1"],
   "22:5", "halted")


/-! ## `kloop`

A box in a `sea.loop` body, over a keyed memory of `i16` cells and a pointer, both loop inputs: the body has pointer ops, whose values sea-run does not log in a box body, and an `i1` pointer comparison, which it logs. The input sets the cell at offset 2 to 300, which makes index 2 false in iteration 0. -/

def kloopText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"kloop\"}> ({
    %0 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 0 : i32}> : () -> i32
    %2 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %3 = \"sea.alloca\"(%0) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    \"sea.loop\"(%1, %2, %3)[^bb1] <{operandSegmentSizes = array<i32: 1, 2>}> ({
    ^bb0(%arg0: i32, %arg1: !sea.mem<!sea.ptr<64>, i16, keyed>, %arg2: !sea.ptr<64>):
      %5 = \"sea.const\"() <{value = 2 : i32}> : () -> i32
      %6 = \"sea.icmp\"(%arg0, %5) <{predicate = 6 : i64}> : (i32, i32) -> i1
      \"sea.cond_br\"(%6)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb1:  // pred: ^bb0
      %7 = \"sea.const\"() <{value = 100 : i16}> : () -> i16
      %8 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
      %9 = \"sea.box.all\"(%8) <{lowerBounds = array<i64: 0>, steps = array<i64: 2>}> ({
      ^bb0(%arg3: i64):
        %12 = \"sea.ptr.add\"(%arg2, %arg3) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
        %13 = \"sea.ptr.base\"(%12) : (!sea.ptr<64>) -> !sea.ptr<64>
        %14 = \"sea.load\"(%arg1, %12) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
        %15 = \"sea.ptr.cmp\"(%12, %13) <{predicate = 0 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
        %16 = \"sea.icmp\"(%14, %7) <{predicate = 6 : i64}> : (i16, i16) -> i1
        %17 = \"sea.or\"(%16, %15) : (i1, i1) -> i1
        \"sea.yield\"(%17) : (i1) -> ()
      }) : (i64) -> i1
      \"sea.assert\"(%9) : (i1) -> ()
      %10 = \"sea.const\"() <{value = 1 : i32}> : () -> i32
      %11 = \"sea.add\"(%arg0, %10) : (i32, i32) -> i32
      \"sea.loop.next\"(%11) : (i32) -> ()
    ^bb2:  // pred: ^bb0
      \"sea.loop.exit\"(%arg0) <{exit = 0 : i64}> : (i32) -> ()
    }, {
    }) : (i32, !sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> ()
  ^bb1(%4: i32):  // pred: ^bb0
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def kloopCore : Prog :=
  { slots := 15,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.pure 0 (PureOp.const (Val.bv 64 4#64)) [] true "3:10",
                           Instr.pure 1 (PureOp.const (Val.bv 32 0#32)) [] true "4:10",
                           Instr.eff
                             (some 2)
                             (EffOp.kmemNondet
                               { keyIdx := false, cell := 16, keyed := true, shadow := false }
                               0
                               none)
                             []
                             false
                             "5:10",
                           Instr.eff (some 3) (EffOp.alloca 1) [0] true "6:10"],
                  term := Term.loop
                            [1]
                            [2, 3]
                            [Kind.bv 32]
                            [Kind.kmem { keyIdx := false, cell := 16, keyed := true, shadow := false },
                             Kind.ptr]
                            [[Kind.bv 32]]
                            2
                            [1]
                            [(1, "8:10"), (3, "8:65")]
                            none },
                { params := [4], observe := [(4, "33:8")], body := [], term := Term.halt "34:5" },
                { params := [5, 6, 7],
                  observe := [],
                  body := [Instr.pure 8 (PureOp.const (Val.bv 32 2#32)) [] true "9:12",
                           Instr.pure
                             9
                             (PureOp.icmp (Sea.Pred.ult) 32)
                             [5, 8]
                             true
                             "10:12"],
                  term := Term.condBr 9 3 [] 4 [] },
                { params := [],
                  observe := [],
                  body := [Instr.pure 10 (PureOp.const (Val.bv 16 100#16)) [] true "13:12",
                           Instr.pure 11 (PureOp.const (Val.bv 64 4#64)) [] true "14:12"],
                  term := Term.box
                            12
                            [{ lo := 0#64, step := 2#64, ub := 11 }]
                            { slots := 10,
                              caps := [7, 6, 10],
                              idx := [3],
                              obs := [(3, "16:12")],
                              ops := [Instr.pure 4 (PureOp.ptrAdd) [0, 3] false "17:15",
                                      Instr.pure 5 (PureOp.ptrBase) [4] false "18:15",
                                      Instr.eff
                                        (some 6)
                                        (EffOp.kload
                                          { keyIdx := false, cell := 16, keyed := true, shadow := false }
                                          1)
                                        [1, 4]
                                        true
                                        "19:15",
                                      Instr.pure 7 (PureOp.ptrEq) [4, 5] true "20:15",
                                      Instr.pure
                                        8
                                        (PureOp.icmp (Sea.Pred.ult) 16)
                                        [6, 2]
                                        true
                                        "21:15",
                                      Instr.pure
                                        9
                                        (PureOp.boolBin (BoolK.or))
                                        [8, 7]
                                        true
                                        "22:15"],
                              yield := 9 }
                            "15:12"
                            5 },
                { params := [], observe := [], body := [], term := Term.exit 0 [5] "30:7" },
                { params := [],
                  observe := [],
                  body := [Instr.eff none (EffOp.check 0) [12] false "25:7",
                           Instr.pure 13 (PureOp.const (Val.bv 32 1#32)) [] true "26:13",
                           Instr.pure
                             14
                             (PureOp.bin (BinK.add) 32)
                             [5, 13]
                             true
                             "27:13"],
                  term := Term.next [14] [(14, "8:10")] "28:7" }] }

#guard checked kloopText == some kloopCore

namespace GenKloop

/-- `^loop0_bb1`. -/
def loop0_bb1 (fuel : Nat) (varg0 : BitVec 32) (varg1 : (KMem 16)) (varg2 : Ptr)
    : Sea (LoopStep (BitVec 32) (BitVec 32)) := do
  let v7 : BitVec 16 := 100#16
  let v8 : BitVec 64 := 4#64
  let v9 : Bool ← Sea.boxAll1 fuel 0#64 2#64 v8 fun varg3 => do
    let v12 : Ptr := varg2.add varg3
    let v13 : Ptr := Ptr.mk v12.obj 0
    let v14 : BitVec 16 ← Sea.kload 1 varg1 (KAddr.data v12)
    let v15 : Bool := v12 == v13
    let v16 : Bool := v14.ult v7
    let v17 : Bool := v16 || v15
    pure v17
  Sea.check 0 v9
  let v10 : BitVec 32 := 1#32
  let v11 : BitVec 32 := varg0 + v10
  pure (.next v11)

/-- `^loop0_bb2`. -/
def loop0_bb2 (fuel : Nat) (varg0 : BitVec 32) : Sea (LoopStep (BitVec 32) (BitVec 32)) := do
  pure (.exit varg0)

/-- `^loop0_bb0(%arg0, %arg1, %arg2)`. -/
def loop0_bb0 (fuel : Nat) (varg0 : BitVec 32) (varg1 : (KMem 16)) (varg2 : Ptr)
    : Sea (LoopStep (BitVec 32) (BitVec 32)) := do
  let v5 : BitVec 32 := 2#32
  let v6 : Bool := varg0.ult v5
  if v6 then
    loop0_bb1 fuel varg0 varg1 varg2
  else
    loop0_bb2 fuel varg0

/-- `^bb1(%4)`. -/
def bb1 (fuel : Nat) (v4 : BitVec 32) : Sea Unit := do
  pure ()

/-- `^bb0`. -/
def bb0 (fuel : Nat) : Sea Unit := do
  let v0 : BitVec 64 := 4#64
  let v1 : BitVec 32 := 0#32
  let v2 : (KMem 16) ← Sea.kmemNondet 16 0
  let v3 : Ptr ← Sea.alloca v0 1
  let e : BitVec 32 ← Sea.loop fuel (fun x s => loop0_bb0 fuel s x.1 x.2)
      (v2, v3) v1
  bb1 fuel e

end GenKloop

#guard_generated kloopText in GenKloop

theorem kloop_denote_gen : kloopCore.denoteAt = GenKloop.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceAt kloopCore Oracle.zero ==
  (#["3:10 = 4", "4:10 = 0", "6:10 = &stack.1[0]", "8:10 = 0", "8:65 = &stack.1[0]", "9:12 = 2",
    "10:12 = 1", "13:12 = 100", "14:12 = 4", "16:12 = 0", "19:15 = 0", "20:15 = 1", "21:15 = 1",
    "22:15 = 1", "16:12 = 2", "19:15 = 0", "20:15 = 0", "21:15 = 1", "22:15 = 1", "15:12 = 1",
    "26:13 = 1", "27:13 = 1", "8:10 = 1", "9:12 = 2", "10:12 = 1", "13:12 = 100", "14:12 = 4",
    "16:12 = 0", "19:15 = 0", "20:15 = 1", "21:15 = 1", "22:15 = 1", "16:12 = 2", "19:15 = 0",
    "20:15 = 0", "21:15 = 1", "22:15 = 1", "15:12 = 1", "26:13 = 1", "27:13 = 2", "8:10 = 2",
    "9:12 = 2", "10:12 = 0", "33:8 = 2"],
   "34:5", "halted")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt kloopCore (oracleOf "0@stack.1+2=300
") ==
  (#["3:10 = 4", "4:10 = 0", "6:10 = &stack.1[0]", "8:10 = 0", "8:65 = &stack.1[0]", "9:12 = 2",
    "10:12 = 1", "13:12 = 100", "14:12 = 4", "16:12 = 0", "19:15 = 0", "20:15 = 1", "21:15 = 1",
    "22:15 = 1", "16:12 = 2", "19:15 = 300", "20:15 = 0", "21:15 = 0", "22:15 = 0", "15:12 = 0"],
   "25:7", "assert-failed")


/-! ## The cut

A box is cut by the loop fuel when it reaches its first index beyond the
fuel, as `blocked` (`Sea.boxFrom`): `grid` with `r = 6` has 3 × 3 indices in
its first box and 2 in its second; at fuel 9 neither is cut, at fuel 8 the
first is cut at its ninth index, after the values of the eight before it.
With `r = 2^64 - 1` the first box has about `1.5 * 2^64` indices; sea-run
stops at its step limit (`status: step-limit` at the box), and sea-bed at
its fuel. -/

#guard (traceAtFuel 9 gridCore (oracleOf "0=6\n1=6\n")).2.2 == "halted"
#guard traceAtFuel 8 gridCore (oracleOf "0=6\n1=6\n") ==
  ((traceAt gridCore (oracleOf "0=6\n1=6\n")).1.extract 0 (3 + 8 * 5), "6:10", "assume-blocked")
#guard (traceAtFuel 100 gridCore (oracleOf "0=0\n1=-1\n")).2 == ("6:10", "assume-blocked")
#guard (traceAtFuel 100 gridCore (oracleOf "0=0\n1=-1\n")).1.size == 3 + 100 * 5

-- `zeros` with the bound `2^64 - 1`: the load at index 8 is out of bounds.
-- At fuel 9 the run ends with its error, as sea-run's (whose step limit is
-- far away); at fuel 8 the box is cut before index 8, after eight indices.
#guard (traceAtFuel 9 zerosCore (oracleOf "0=-1\n")).2 == ("14:13", "error")
#guard (traceAtFuel 8 zerosCore (oracleOf "0=-1\n")).2.2 == "assume-blocked"
#guard (traceAtFuel 8 zerosCore (oracleOf "0=-1\n")).1.size == 6 + 8 * 3

/-! ## `sea.shadow.key` in a box body

The body reads a key-indexed shadow memory at `sea.shadow.key %a, %i`,
the key (object of `%a`, offset `i`), after a store of 1 at offset 3.
Index 3 reads the 1, so the box is false and the assert fails: in sea-bed
(`Sea.shadowKey`, as outside a box) and in sea-run 067e18ac, which keys
an abstract base by its object in a box body as outside one
(`execShadowKey`: the key `(obj << 65) | off`, with the same refusals).
sea-run ad732ed took the base's bits there and dropped its object (the
keys `0, ..., 7`), and its run halted. -/

def keyText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"key\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %2 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
    %3 = \"sea.alloca\"(%0) <{align = 8 : i64, site = 3 : i64}> : (i64) -> !sea.ptr<64>
    %4 = \"sea.mem.const\"(%1) <{shadow}> : (i8) -> !sea.mem<!sea.key<64>, i8>
    %5 = \"sea.const\"() <{value = 3 : i65}> : () -> i65
    %6 = \"sea.shadow.key\"(%3, %5) : (!sea.ptr<64>, i65) -> !sea.key<64>
    %7 = \"sea.store\"(%4, %6, %2) <{inplace}> : (!sea.mem<!sea.key<64>, i8>, !sea.key<64>, i8) -> !sea.mem<!sea.key<64>, i8>
    %8 = \"sea.box.all\"(%0) <{lowerBounds = array<i64: 0>, steps = array<i64: 1>}> ({
    ^bb0(%arg0: i64):
      %9 = \"sea.zext\"(%arg0) : (i64) -> i65
      %10 = \"sea.shadow.key\"(%3, %9) : (!sea.ptr<64>, i65) -> !sea.key<64>
      %11 = \"sea.load\"(%7, %10) : (!sea.mem<!sea.key<64>, i8>, !sea.key<64>) -> i8
      %12 = \"sea.icmp\"(%11, %1) <{predicate = 0 : i64}> : (i8, i8) -> i1
      \"sea.yield\"(%12) : (i1) -> ()
    }) : (i64) -> i1
    \"sea.assert\"(%8) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-- The core of `keyText`. -/
def keyCore : Prog := (checked keyText).getD { slots := 0, blocks := #[] }

-- sea-run --missing=zero --trace: assert-failed (`box-all-false: index=(3)`)
#guard traceAt keyCore Oracle.zero == (#[
    "3:10 = 8", "4:10 = 0", "5:10 = 1", "6:10 = &stack.3[0]", "8:10 = 3",
    "9:10 = 36893488147419103235", "12:10 = 0", "13:12 = 0", "14:13 = 36893488147419103232",
    "15:13 = 0", "16:13 = 1", "12:10 = 1", "13:12 = 1", "14:13 = 36893488147419103233",
    "15:13 = 0", "16:13 = 1", "12:10 = 2", "13:12 = 2", "14:13 = 36893488147419103234",
    "15:13 = 0", "16:13 = 1", "12:10 = 3", "13:12 = 3", "14:13 = 36893488147419103235",
    "15:13 = 1", "16:13 = 0", "12:10 = 4", "13:12 = 4", "14:13 = 36893488147419103236",
    "15:13 = 0", "16:13 = 1", "12:10 = 5", "13:12 = 5", "14:13 = 36893488147419103237",
    "15:13 = 0", "16:13 = 1", "12:10 = 6", "13:12 = 6", "14:13 = 36893488147419103238",
    "15:13 = 0", "16:13 = 1", "12:10 = 7", "13:12 = 7", "14:13 = 36893488147419103239",
    "15:13 = 0", "16:13 = 1", "11:10 = 0"],
  "19:5", "assert-failed")

/-- `keyText` with the body's key based at `%a + 1`, not an object
start: `limit` at the body's `sea.shadow.key` at its first index, in
sea-bed (`Sea.shadowKey`) and in sea-run 067e18ac, which refuses such a
base in a box body as outside one. -/
def offkeyText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"offkey\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %2 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
    %3 = \"sea.alloca\"(%0) <{align = 8 : i64, site = 3 : i64}> : (i64) -> !sea.ptr<64>
    %4 = \"sea.mem.const\"(%1) <{shadow}> : (i8) -> !sea.mem<!sea.key<64>, i8>
    %5 = \"sea.const\"() <{value = 3 : i65}> : () -> i65
    %13 = \"sea.const\"() <{value = 1 : i64}> : () -> i64
    %14 = \"sea.ptr.add\"(%3, %13) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %6 = \"sea.shadow.key\"(%3, %5) : (!sea.ptr<64>, i65) -> !sea.key<64>
    %7 = \"sea.store\"(%4, %6, %2) <{inplace}> : (!sea.mem<!sea.key<64>, i8>, !sea.key<64>, i8) -> !sea.mem<!sea.key<64>, i8>
    %8 = \"sea.box.all\"(%0) <{lowerBounds = array<i64: 0>, steps = array<i64: 1>}> ({
    ^bb0(%arg0: i64):
      %9 = \"sea.zext\"(%arg0) : (i64) -> i65
      %10 = \"sea.shadow.key\"(%14, %9) : (!sea.ptr<64>, i65) -> !sea.key<64>
      %11 = \"sea.load\"(%7, %10) : (!sea.mem<!sea.key<64>, i8>, !sea.key<64>) -> i8
      %12 = \"sea.icmp\"(%11, %1) <{predicate = 0 : i64}> : (i8, i8) -> i1
      \"sea.yield\"(%12) : (i1) -> ()
    }) : (i64) -> i1
    \"sea.assert\"(%8) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

-- sea-run --missing=zero --trace: error (sea.shadow.key: the base is not the
-- start of an object (offset 1 in stack.3)) at 16:13
#guard ((checked offkeyText).map (traceAt · Oracle.zero)) == some (#[
    "3:10 = 8", "4:10 = 0", "5:10 = 1", "6:10 = &stack.3[0]", "8:10 = 3", "9:11 = 1",
    "10:11 = &stack.3[1]", "11:10 = 36893488147419103235", "14:10 = 0", "15:12 = 0"],
  "16:13", "error")
#guard ((checked offkeyText).map fun p => (p.runTrAt 8 Oracle.zero .empty {}).1 matches .error .limit) ==
  some true

-- The generator imports `KMem` for a program with a keyed memory.
#guard ((match parsePrograms keyText with
  | .ok #[p] => (genProgram p "key").source
  | _ => none).getD "").contains "import SeaBed.Shallow.KMem"

/-! ## The checker's refusals

What sea-mlir's verifier refuses (`BoxAllOp::verifyRegions`,
`boxBodyRefusal`, lib/Dialect/Sea/SeaOps.cpp at 067e18ac), and the body ops
sea-bed does not cover. -/

/-- A program with the ops `ops` (indented by 4) after `%0 = 4 : i64` and
`%c = 1 : i1`. -/
def withOps (ops : String) : String :=
  "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"r\"}> ({
    %0 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %c = \"sea.const\"() <{value = true}> : () -> i1
" ++ ops ++ "
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-- A box over `(%0)` with the body ops `body` before `sea.yield %y`. -/
def withBody (body : String) (y : String := "%c") : String := withOps <|
  "    %1 = \"sea.box.all\"(%0) <{lowerBounds = array<i64: 0>, steps = array<i64: 1>}> ({
    ^bb0(%i: i64):
" ++ body ++ "
      \"sea.yield\"(" ++ y ++ ") : (i1) -> ()
    }) : (i64) -> i1"

/-- Whether the checker refuses `text` with a problem that starts with
`msg`. -/
def refused (text : String) (msg : String) : Bool :=
  (problems text).any (·.startsWith msg)

-- the frame itself is accepted
#guard (problems (withBody "")).isEmpty
#guard refused (withOps "    %1 = \"sea.box.all\"(%0, %0, %0) <{lowerBounds = array<i64: 0, 0, 0>, steps = array<i64: 1, 1, 1>}> ({
    ^bb0(%i: i64, %j: i64, %k: i64):
      \"sea.yield\"(%c) : (i1) -> ()
    }) : (i64, i64, i64) -> i1") "sea.box.all needs 1 to 2 dimensions, got 3"
#guard refused (withOps "    %1 = \"sea.box.all\"(%0) <{lowerBounds = array<i64: 0, 0>, steps = array<i64: 1>}> ({
    ^bb0(%i: i64):
      \"sea.yield\"(%c) : (i1) -> ()
    }) : (i64) -> i1") "sea.box.all needs one lower bound, step and upper bound per dimension"
#guard refused (withOps "    %1 = \"sea.box.all\"(%0) <{lowerBounds = array<i64: -1>, steps = array<i64: 1>}> ({
    ^bb0(%i: i64):
      \"sea.yield\"(%c) : (i1) -> ()
    }) : (i64) -> i1") "sea.box.all: lower bound of dimension 0 must be in [0, 2^63), got -1"
#guard refused (withOps "    %1 = \"sea.box.all\"(%0) <{lowerBounds = array<i64: 0>, steps = array<i64: 0>}> ({
    ^bb0(%i: i64):
      \"sea.yield\"(%c) : (i1) -> ()
    }) : (i64) -> i1") "sea.box.all: step of dimension 0 must be in [1, 2^63), got 0"
#guard refused (withOps "    %1 = \"sea.box.all\"(%0) <{lowerBounds = array<i64: 0>, steps = array<i64: 1>}> ({
    ^bb0(%i: i32):
      \"sea.yield\"(%c) : (i1) -> ()
    }) : (i64) -> i1") "sea.box.all: body needs one i64 argument per dimension"
#guard refused (withOps "    %2 = \"sea.const\"() <{value = 4 : i32}> : () -> i32
    %1 = \"sea.box.all\"(%2) <{lowerBounds = array<i64: 0>, steps = array<i64: 1>}> ({
    ^bb0(%i: i64):
      \"sea.yield\"(%c) : (i1) -> ()
    }) : (i32) -> i1") "sea.box.all: upper bound %2 of type i32, expected i64"
#guard refused (withBody "" "%i") "sea.box.all: body must yield an i1"
#guard refused (withBody "      %n = \"sea.nondet\"() <{callee = \"n\", site = 0 : i64}> : () -> i1")
  "sea.nondet not allowed in a sea.box.all body: an op with effects"
#guard refused (withBody "      \"sea.assume\"(%c) : (i1) -> ()")
  "sea.assume not allowed in a sea.box.all body: an op with effects"
#guard refused (withBody "      %g = \"sea.global\"() <{name = @g, size = 8 : i64}> : () -> !sea.ptr<64>")
  "sea.global not allowed in a sea.box.all body: an op that names an object"
#guard refused (withBody "      %z = \"sea.const\"() <{value = 0 : i8}> : () -> i8
      %m = \"sea.mem.const\"(%z) : (i8) -> !sea.mem<!sea.ptr<64>, i8>")
  "sea.mem.const not allowed in a sea.box.all body: a memory result"
#guard refused (withBody "      %b = \"sea.box.all\"(%0) <{lowerBounds = array<i64: 0>, steps = array<i64: 1>}> ({
      ^bb0(%j: i64):
        \"sea.yield\"(%c) : (i1) -> ()
      }) : (i64) -> i1")
  "sea.box.all not allowed in a sea.box.all body: a nested region"
#guard refused (withBody "      \"sea.yield\"(%c) : (i1) -> ()")
  "sea.yield not allowed in a sea.box.all body: a sea.yield before the end"
#guard refused (withBody "      %x = \"sea.trunc\"(%i) : (i64) -> i8
      %a = \"sea.abs\"(%x) : (i8) -> i8") "unsupported op sea.abs"

-- a `sea.box.set` in a box body (its own refusals and its meaning are
-- in `SeaBed.Tests.BoxSet`)
#guard refused (withOps "    %z = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %p = \"sea.ptr.null\"() : () -> !sea.ptr<64>
    %1 = \"sea.box.all\"(%0) <{lowerBounds = array<i64: 0>, steps = array<i64: 1>}> ({
    ^bb0(%i: i64):
      %s = \"sea.box.set\"(%z, %p, %i) <{inplace, stride = 1 : i64}> ({
      ^bb0(%t: i64):
        %v = \"sea.trunc\"(%t) : (i64) -> i8
        \"sea.yield\"(%v) : (i8) -> ()
      }) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
      \"sea.yield\"(%c) : (i1) -> ()
    }) : (i64) -> i1") "sea.box.set not allowed in a sea.box.all body: a nested region"

/-! ## The passive printer and the certificates

Both cover programs whose run does not depend on the loop fuel, and say
so for a box. -/

/-- The passive printer's refusal of a program, if it refuses it. -/
def printRefusal (p : Prog) : Option String :=
  match PassivePrint.printPassive (passivize p) "X" with
  | .ok _ => none
  | .error e => some e

#guard (printRefusal zerosCore).any (·.endsWith "a sea.box.all (the passive form covers programs whose run does not depend on the loop fuel)")
#guard !zerosCore.blocks.all (·.loopFree)

/-- error: sea_cert: the program has a sea.box.all; certificates cover programs whose run does not depend on the loop fuel -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.BoxAll.ZerosCert zerosCore

/-! ## The shallow lemmas on small boxes -/

-- an empty box is `true` at every fuel, whatever the body
example (fuel : Nat) (f : BitVec 64 → Sea Bool) : Sea.boxAll1 fuel 3#64 1#64 3#64 f = pure true :=
  Sea.boxAll1_empty (by decide) fuel f

example (fuel : Nat) (f : BitVec 64 → BitVec 64 → Sea Bool) :
    Sea.boxAll2 fuel 0#64 1#64 5#64 7#64 2#64 1#64 f = pure true :=
  Sea.boxAll2_empty (Or.inr (by decide)) fuel f

-- trip counts: indices 3, 5, 7, 9 below 10; a top-bit bound is not empty
#guard Sea.boxTrips 3#64 2#64 10#64 == 4
#guard Sea.boxTrips 0#64 1#64 (BitVec.ofInt 64 (-1)) == 2 ^ 64 - 1
#guard (List.range 4).map (Sea.boxIndex 3#64 2#64) == [3#64, 5#64, 7#64, 9#64]

-- beyond the indices, the fuel does not matter
example (f : BitVec 64 → Sea Bool) :
    Sea.boxAll1 4 3#64 2#64 10#64 f = Sea.boxAll1 1000 3#64 2#64 10#64 f :=
  Sea.boxFrom_fuel_enough _ _ 4 1000 0 true (by decide) (by decide)

end SeaBed.Tests.BoxAll
