-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Tests.DeepOps
import SeaBed.Tests.DeepLoops
import SeaBed.Deep.CertCheck
import SeaBed.Deep.CertMultiElab
import SeaBed.Deep.PassivePrint

/-!
# Keyed, shadow and key-indexed memories in the deep embedding

The memories other than the byte data memory (`SeaBed.Shallow.KMem`,
docs/Details.md, "Memory"), against the generator and sea-run, in the
form of `SeaBed.Tests.DeepOps`: for each program its core, the
generator's defs (`#guard_generated`), `core.denote = bb0` by
`kernel_rfl`, and the evaluator's traced runs, each copied from `sea-run
--missing=zero --trace` (sea-mlir 067e18ac) on the same text and inputs.
The programs: a keyed memory, a shadow memory indexed by pointers, a
key-indexed shadow memory, the no-wrap rule of shadow offsets, and a
shadow memory carried by a `sea.loop`.

Then the refusals: the three of sea-mlir's shadow-memory verifier
(`shadow.mixed-chain`, `shadow.memmove-mixed`, `shadow.pointer-cell`),
which sea-run refuses with the same kinds, and the forms sea-bed does
not model (word layouts, memories indexed by `!sea.ptr<w>` with `w` not
64, pointers in keyed memories, the tracking ops on them, the inputs of
key-indexed memories). Last, the certificate builder and the passive
printer refuse these memories; the passive form itself covers them
(`passivize_sound` has no hypothesis on the ops).

To update this file after a change: as in `SeaBed.Tests.DeepOps`.
-/

-- the generated defs bind values they do not use
set_option linter.unusedVariables false

namespace SeaBed.Tests.KeyedMem

open SeaBed SeaBed.Deep Std.WP Lean.Order
open SeaBed.Tests.DeepOps (checked oracleOf traceOf)
open SeaBed.Tests.DeepLoops (traceAt problems)

/-- The generated file of the program of a module text, if any. -/
def genOf (text : String) : Option String :=
  match parsePrograms text with
  | .ok #[p] => (genProgram p "X").source
  | _ => none

/-- The checker refuses the program of `text` with a problem that starts
with `msg`, and the generator writes no file for it. -/
def refused (text msg : String) : Bool :=
  (problems text).any (·.startsWith msg) && (genOf text).isNone

/-! ## `keyed`

A keyed memory of `i16` cells (`!sea.mem<!sea.ptr<64>, i16, keyed>`) from `sea.mem.nondet`: loads of one cell, a `sea.memset` (each cell the byte repeated), a `sea.memhavoc` of one address, a store, an overlapping `sea.memmove` of two addresses, and a load one past the object, which fails (`error`, out of bounds). The input file gives wide cells (`0@stack.1+0=64078`) and a havoc cell. -/

def keyedText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"keyed16\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %1 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.const\"() <{value = 1 : i64}> : () -> i64
    %4 = \"sea.const\"() <{value = 2 : i64}> : () -> i64
    %5 = \"sea.ptr.add\"(%2, %3) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %6 = \"sea.ptr.add\"(%2, %4) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %7 = \"sea.load\"(%0, %2) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    %8 = \"sea.load\"(%0, %5) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    %9 = \"sea.const\"() <{value = 126 : i8}> : () -> i8
    %10 = \"sea.memset\"(%0, %5, %9, %4) <{inplace}> : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>, i8, i64) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %11 = \"sea.load\"(%10, %6) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    %12 = \"sea.memhavoc\"(%10, %2, %3) <{inplace, site = 2 : i64}> : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %13 = \"sea.load\"(%12, %2) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    %14 = \"sea.load\"(%12, %5) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    %15 = \"sea.const\"() <{value = -16657 : i16}> : () -> i16
    %16 = \"sea.store\"(%12, %6, %15) <{inplace}> : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>, i16) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %17 = \"sea.memmove\"(%16, %2, %16, %5, %4) <{inplace}> : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>, !sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %18 = \"sea.load\"(%17, %5) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    %19 = \"sea.const\"() <{value = 3 : i64}> : () -> i64
    %20 = \"sea.ptr.add\"(%2, %19) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %21 = \"sea.load\"(%17, %20) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    %22 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %23 = \"sea.ptr.add\"(%2, %22) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %24 = \"sea.load\"(%17, %23) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-- A memory form of `keyed`. -/
def keyedF : MemForm := { keyIdx := false, cell := 16, keyed := true, shadow := false }

def keyedCore : Prog :=
  { slots := 25, blocks := #[
    { params := [], observe := [], body := [
      Instr.eff (some 0) (EffOp.kmemNondet keyedF 0 none) [] false "3:10",
      Instr.pure 1 (PureOp.const (Val.bv 64 4#64)) [] true "4:10",
      Instr.eff (some 2) (EffOp.alloca 1) [1] true "5:10",
      Instr.pure 3 (PureOp.const (Val.bv 64 1#64)) [] true "6:10",
      Instr.pure 4 (PureOp.const (Val.bv 64 2#64)) [] true "7:10",
      Instr.pure 5 (PureOp.ptrAdd) [2, 3] true "8:10",
      Instr.pure 6 (PureOp.ptrAdd) [2, 4] true "9:10",
      Instr.eff (some 7) (EffOp.kload keyedF 1) [0, 2] true "10:10",
      Instr.eff (some 8) (EffOp.kload keyedF 1) [0, 5] true "11:10",
      Instr.pure 9 (PureOp.const (Val.bv 8 126#8)) [] true "12:10",
      Instr.eff (some 10) (EffOp.kmemset keyedF) [0, 5, 9, 4] false "13:11",
      Instr.eff (some 11) (EffOp.kload keyedF 1) [10, 6] true "14:11",
      Instr.eff (some 12) (EffOp.kmemhavoc keyedF 2 none) [10, 2, 3] false "15:11",
      Instr.eff (some 13) (EffOp.kload keyedF 1) [12, 2] true "16:11",
      Instr.eff (some 14) (EffOp.kload keyedF 1) [12, 5] true "17:11",
      Instr.pure 15 (PureOp.const (Val.bv 16 48879#16)) [] true "18:11",
      Instr.eff (some 16) (EffOp.kstore keyedF 1) [12, 6, 15] false "19:11",
      Instr.eff (some 17) (EffOp.kmemmove keyedF) [16, 2, 16, 5, 4] false "20:11",
      Instr.eff (some 18) (EffOp.kload keyedF 1) [17, 5] true "21:11",
      Instr.pure 19 (PureOp.const (Val.bv 64 3#64)) [] true "22:11",
      Instr.pure 20 (PureOp.ptrAdd) [2, 19] true "23:11",
      Instr.eff (some 21) (EffOp.kload keyedF 1) [17, 20] true "24:11",
      Instr.pure 22 (PureOp.const (Val.bv 64 4#64)) [] true "25:11",
      Instr.pure 23 (PureOp.ptrAdd) [2, 22] true "26:11",
      Instr.eff (some 24) (EffOp.kload keyedF 1) [17, 23] true "27:11"],
      term := Term.halt "28:5" }] }

#guard checked keyedText == some keyedCore

namespace GenKeyed

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : (KMem 16) ← Sea.kmemNondet 16 0
  let v1 : BitVec 64 := 4#64
  let v2 : Ptr ← Sea.alloca v1 1
  let v3 : BitVec 64 := 1#64
  let v4 : BitVec 64 := 2#64
  let v5 : Ptr := v2.add v3
  let v6 : Ptr := v2.add v4
  let v7 : BitVec 16 ← Sea.kload 1 v0 (KAddr.data v2)
  let v8 : BitVec 16 ← Sea.kload 1 v0 (KAddr.data v5)
  let v9 : BitVec 8 := 126#8
  let v10 : (KMem 16) ← Sea.kmemset v0 (KAddr.data v5) ((BitVec.replicate 2 v9).setWidth 16) v4.toNat
  let v11 : BitVec 16 ← Sea.kload 1 v10 (KAddr.data v6)
  let v12 : (KMem 16) ← Sea.kmemhavoc 2 v10 (KAddr.data v2) v3.toNat
  let v13 : BitVec 16 ← Sea.kload 1 v12 (KAddr.data v2)
  let v14 : BitVec 16 ← Sea.kload 1 v12 (KAddr.data v5)
  let v15 : BitVec 16 := (BitVec.ofInt 16 (-16657))
  let v16 : (KMem 16) ← Sea.kstore 1 v12 (KAddr.data v6) v15
  let v17 : (KMem 16) ← Sea.kmemmove v16 (KAddr.data v2) v16 (KAddr.data v5) v4.toNat
  let v18 : BitVec 16 ← Sea.kload 1 v17 (KAddr.data v5)
  let v19 : BitVec 64 := 3#64
  let v20 : Ptr := v2.add v19
  let v21 : BitVec 16 ← Sea.kload 1 v17 (KAddr.data v20)
  let v22 : BitVec 64 := 4#64
  let v23 : Ptr := v2.add v22
  let v24 : BitVec 16 ← Sea.kload 1 v17 (KAddr.data v23)
  pure ()

end GenKeyed

#guard_generated keyedText in GenKeyed

theorem keyed_denote_gen : keyedCore.denote = GenKeyed.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf keyedCore Oracle.zero ==
  (#[
    "4:10 = 4",
    "5:10 = &stack.1[0]",
    "6:10 = 1",
    "7:10 = 2",
    "8:10 = &stack.1[1]",
    "9:10 = &stack.1[2]",
    "10:10 = 0",
    "11:10 = 0",
    "12:10 = 126",
    "14:11 = 32382",
    "16:11 = 0",
    "17:11 = 32382",
    "18:11 = 48879",
    "21:11 = 48879",
    "22:11 = 3",
    "23:11 = &stack.1[3]",
    "24:11 = 0",
    "25:11 = 4",
    "26:11 = &stack.1[4] end"],
  "27:11", "error")

-- sea-run --missing=zero --trace --input-file=F
#guard traceOf keyedCore (oracleOf "0@stack.1+0=64078\n0@stack.1+1=17818\n0@stack.1+3=26424\n2@stack.1+0=49294\n") ==
  (#[
    "4:10 = 4",
    "5:10 = &stack.1[0]",
    "6:10 = 1",
    "7:10 = 2",
    "8:10 = &stack.1[1]",
    "9:10 = &stack.1[2]",
    "10:10 = 64078",
    "11:10 = 17818",
    "12:10 = 126",
    "14:11 = 32382",
    "16:11 = 49294",
    "17:11 = 32382",
    "18:11 = 48879",
    "21:11 = 48879",
    "22:11 = 3",
    "23:11 = &stack.1[3]",
    "24:11 = 26424",
    "25:11 = 4",
    "26:11 = &stack.1[4] end"],
  "27:11", "error")

/-! ## `shadow`

A shadow memory (`sea.mem.const 0 shadow`) of bytes indexed by pointers: a memset one past the end of an object, a memmove to the null pointer, a memhavoc across the end of the object, loads there, and the memory passed through a branch to block arguments, which are shadow memories too (their class has the shadow root only). No access is checked. -/

def shadowText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"shops\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %2 = \"sea.const\"() <{value = 2 : i64}> : () -> i64
    %3 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %4 = \"sea.const\"() <{value = 90 : i8}> : () -> i8
    %5 = \"sea.ptr.null\"() : () -> !sea.ptr<64>
    %6 = \"sea.alloca\"(%0) <{align = 1 : i64, site = 0 : i64}> : (i64) -> !sea.ptr<64>
    %7 = \"sea.ptr.add\"(%6, %1) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %8 = \"sea.ptr.add\"(%6, %0) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %9 = \"sea.mem.const\"(%3) <{shadow}> : (i8) -> !sea.mem<!sea.ptr<64>, i8>
    %10 = \"sea.memset\"(%9, %8, %4, %1) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i8, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %11 = \"sea.memmove\"(%10, %5, %10, %8, %1) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, !sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %12 = \"sea.load\"(%11, %5) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i32
    %13 = \"sea.memhavoc\"(%11, %7, %0) <{inplace, site = 1 : i64}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %14 = \"sea.load\"(%13, %8) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i32
    %15 = \"sea.load\"(%13, %6) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i32
    %16 = \"sea.nondet\"() <{callee = \"x\", site = 2 : i64}> : () -> i1
    \"sea.cond_br\"(%16, %13, %13)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 1, 1>}> : (i1, !sea.mem<!sea.ptr<64>, i8>, !sea.mem<!sea.ptr<64>, i8>) -> ()
  ^bb1(%17: !sea.mem<!sea.ptr<64>, i8>):  // pred: ^bb0
    %18 = \"sea.load\"(%17, %8) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i16
    \"sea.halt\"() : () -> ()
  ^bb2(%19: !sea.mem<!sea.ptr<64>, i8>):  // pred: ^bb0
    %20 = \"sea.load\"(%19, %5) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i16
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-- A memory form of `shadow`. -/
def shadowF : MemForm := { keyIdx := false, cell := 8, keyed := false, shadow := true }

def shadowCore : Prog :=
  { slots := 21, blocks := #[
    { params := [], observe := [], body := [
      Instr.pure 0 (PureOp.const (Val.bv 64 8#64)) [] true "3:10",
      Instr.pure 1 (PureOp.const (Val.bv 64 4#64)) [] true "4:10",
      Instr.pure 2 (PureOp.const (Val.bv 64 2#64)) [] true "5:10",
      Instr.pure 3 (PureOp.const (Val.bv 8 0#8)) [] true "6:10",
      Instr.pure 4 (PureOp.const (Val.bv 8 90#8)) [] true "7:10",
      Instr.pure 5 (PureOp.ptrNull) [] true "8:10",
      Instr.eff (some 6) (EffOp.alloca 0) [0] true "9:10",
      Instr.pure 7 (PureOp.ptrAdd) [6, 1] true "10:10",
      Instr.pure 8 (PureOp.ptrAdd) [6, 0] true "11:10",
      Instr.pure 9 (PureOp.kmemConst shadowF) [3] false "12:10",
      Instr.eff (some 10) (EffOp.kmemset shadowF) [9, 8, 4, 1] false "13:11",
      Instr.eff (some 11) (EffOp.kmemmove shadowF) [10, 5, 10, 8, 1] false "14:11",
      Instr.eff (some 12) (EffOp.kload shadowF 4) [11, 5] true "15:11",
      Instr.eff (some 13) (EffOp.kmemhavoc shadowF 1 none) [11, 7, 0] false "16:11",
      Instr.eff (some 14) (EffOp.kload shadowF 4) [13, 8] true "17:11",
      Instr.eff (some 15) (EffOp.kload shadowF 4) [13, 6] true "18:11",
      Instr.eff (some 16) (EffOp.nondetBool 2) [] true "19:11"],
      term := Term.condBr 16 1 [13] 2 [13] },
    { params := [17], observe := [], body := [
      Instr.eff (some 18) (EffOp.kload shadowF 2) [17, 8] true "22:11"],
      term := Term.halt "23:5" },
    { params := [19], observe := [], body := [
      Instr.eff (some 20) (EffOp.kload shadowF 2) [19, 5] true "25:11"],
      term := Term.halt "26:5" }] }

#guard checked shadowText == some shadowCore

namespace GenShadow

/-- `^bb1(%17)`. -/
def bb1 (v17 : (KMem 8)) (v8 : Ptr) : Sea Unit := do
  let v18 : BitVec 16 ← Sea.kload 2 v17 (KAddr.shadow v8)
  pure ()

/-- `^bb2(%19)`. -/
def bb2 (v19 : (KMem 8)) (v5 : Ptr) : Sea Unit := do
  let v20 : BitVec 16 ← Sea.kload 2 v19 (KAddr.shadow v5)
  pure ()

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : BitVec 64 := 8#64
  let v1 : BitVec 64 := 4#64
  let v2 : BitVec 64 := 2#64
  let v3 : BitVec 8 := 0#8
  let v4 : BitVec 8 := 90#8
  let v5 : Ptr := Ptr.null
  let v6 : Ptr ← Sea.alloca v0 0
  let v7 : Ptr := v6.add v1
  let v8 : Ptr := v6.add v0
  let v9 : (KMem 8) := KMem.const v3
  let v10 : (KMem 8) ← Sea.kmemset v9 (KAddr.shadow v8) v4 v1.toNat
  let v11 : (KMem 8) ← Sea.kmemmove v10 (KAddr.shadow v5) v10 (KAddr.shadow v8) v1.toNat
  let v12 : BitVec 32 ← Sea.kload 4 v11 (KAddr.shadow v5)
  let v13 : (KMem 8) ← Sea.kmemhavoc 1 v11 (KAddr.shadow v7) v0.toNat
  let v14 : BitVec 32 ← Sea.kload 4 v13 (KAddr.shadow v8)
  let v15 : BitVec 32 ← Sea.kload 4 v13 (KAddr.shadow v6)
  let v16 : Bool ← Sea.nondetBool 2
  if v16 then
    bb1 v13 v8
  else
    bb2 v13 v5

end GenShadow

#guard_generated shadowText in GenShadow

theorem shadow_denote_gen : shadowCore.denote = GenShadow.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf shadowCore Oracle.zero ==
  (#[
    "3:10 = 8",
    "4:10 = 4",
    "5:10 = 2",
    "6:10 = 0",
    "7:10 = 90",
    "8:10 = null",
    "9:10 = &stack.0[0]",
    "10:10 = &stack.0[4]",
    "11:10 = &stack.0[8] end",
    "15:11 = 1515870810",
    "17:11 = 0",
    "18:11 = 0",
    "19:11 = 0",
    "25:11 = 23130"],
  "26:5", "halted")

-- sea-run --missing=zero --trace --input-file=F
#guard traceOf shadowCore (oracleOf "1@stack.0+10=142\n1@stack.0+11=56\n1@stack.0+8=78\n1@stack.0+9=154\n2=1\n") ==
  (#[
    "3:10 = 8",
    "4:10 = 4",
    "5:10 = 2",
    "6:10 = 0",
    "7:10 = 90",
    "8:10 = null",
    "9:10 = &stack.0[0]",
    "10:10 = &stack.0[4]",
    "11:10 = &stack.0[8] end",
    "15:11 = 1515870810",
    "17:11 = 948869710",
    "18:11 = 0",
    "19:11 = 1",
    "22:11 = 39502"],
  "23:5", "halted")

/-! ## `keys`

A key-indexed shadow memory of `i32` cells (`!sea.mem<!sea.key<64>, i32>`) with `sea.shadow.key` keys: an `i64` store and load spanning two cells, a memset of two cells (an `i32` value per cell), a load at the largest offset of the object, and an overlapping memmove. The key prints as `obj * 2^65 + off`, as sea-run prints it. -/

def keysText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"keymem\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 0 : i65}> : () -> i65
    %2 = \"sea.const\"() <{value = 1 : i65}> : () -> i65
    %3 = \"sea.const\"() <{value = -1 : i65}> : () -> i65
    %4 = \"sea.const\"() <{value = 7 : i32}> : () -> i32
    %5 = \"sea.alloca\"(%0) <{align = 1 : i64, site = 0 : i64}> : (i64) -> !sea.ptr<64>
    %6 = \"sea.shadow.key\"(%5, %1) : (!sea.ptr<64>, i65) -> !sea.key<64>
    %7 = \"sea.shadow.key\"(%5, %2) : (!sea.ptr<64>, i65) -> !sea.key<64>
    %8 = \"sea.shadow.key\"(%5, %3) : (!sea.ptr<64>, i65) -> !sea.key<64>
    %9 = \"sea.mem.const\"(%4) <{shadow}> : (i32) -> !sea.mem<!sea.key<64>, i32>
    %10 = \"sea.const\"() <{value = 72623859790382856 : i64}> : () -> i64
    %11 = \"sea.store\"(%9, %6, %10) <{inplace}> : (!sea.mem<!sea.key<64>, i32>, !sea.key<64>, i64) -> !sea.mem<!sea.key<64>, i32>
    %12 = \"sea.load\"(%11, %7) : (!sea.mem<!sea.key<64>, i32>, !sea.key<64>) -> i32
    %13 = \"sea.load\"(%11, %6) : (!sea.mem<!sea.key<64>, i32>, !sea.key<64>) -> i64
    %14 = \"sea.const\"() <{value = 2 : i129}> : () -> i129
    %15 = \"sea.const\"() <{value = 17 : i32}> : () -> i32
    %16 = \"sea.memset\"(%11, %7, %15, %14) <{inplace}> : (!sea.mem<!sea.key<64>, i32>, !sea.key<64>, i32, i129) -> !sea.mem<!sea.key<64>, i32>
    %17 = \"sea.load\"(%16, %6) : (!sea.mem<!sea.key<64>, i32>, !sea.key<64>) -> i64
    %18 = \"sea.load\"(%16, %8) : (!sea.mem<!sea.key<64>, i32>, !sea.key<64>) -> i32
    %19 = \"sea.memmove\"(%16, %6, %16, %7, %14) <{inplace}> : (!sea.mem<!sea.key<64>, i32>, !sea.key<64>, !sea.mem<!sea.key<64>, i32>, !sea.key<64>, i129) -> !sea.mem<!sea.key<64>, i32>
    %20 = \"sea.load\"(%19, %6) : (!sea.mem<!sea.key<64>, i32>, !sea.key<64>) -> i64
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-- A memory form of `keys`. -/
def keysF : MemForm := { keyIdx := true, cell := 32, keyed := false, shadow := true }

def keysCore : Prog :=
  { slots := 21, blocks := #[
    { params := [], observe := [], body := [
      Instr.pure 0 (PureOp.const (Val.bv 64 8#64)) [] true "3:10",
      Instr.pure 1 (PureOp.const (Val.bv 65 0#65)) [] true "4:10",
      Instr.pure 2 (PureOp.const (Val.bv 65 1#65)) [] true "5:10",
      Instr.pure 3 (PureOp.const (Val.bv 65 36893488147419103231#65)) [] true "6:10",
      Instr.pure 4 (PureOp.const (Val.bv 32 7#32)) [] true "7:10",
      Instr.eff (some 5) (EffOp.alloca 0) [0] true "8:10",
      Instr.pure 6 (PureOp.shadowKey) [5, 1] true "9:10",
      Instr.pure 7 (PureOp.shadowKey) [5, 2] true "10:10",
      Instr.pure 8 (PureOp.shadowKey) [5, 3] true "11:10",
      Instr.pure 9 (PureOp.kmemConst keysF) [4] false "12:10",
      Instr.pure 10 (PureOp.const (Val.bv 64 72623859790382856#64)) [] true "13:11",
      Instr.eff (some 11) (EffOp.kstore keysF 2) [9, 6, 10] false "14:11",
      Instr.eff (some 12) (EffOp.kload keysF 1) [11, 7] true "15:11",
      Instr.eff (some 13) (EffOp.kload keysF 2) [11, 6] true "16:11",
      Instr.pure 14 (PureOp.const (Val.bv 129 2#129)) [] true "17:11",
      Instr.pure 15 (PureOp.const (Val.bv 32 17#32)) [] true "18:11",
      Instr.eff (some 16) (EffOp.kmemset keysF) [11, 7, 15, 14] false "19:11",
      Instr.eff (some 17) (EffOp.kload keysF 2) [16, 6] true "20:11",
      Instr.eff (some 18) (EffOp.kload keysF 1) [16, 8] true "21:11",
      Instr.eff (some 19) (EffOp.kmemmove keysF) [16, 6, 16, 7, 14] false "22:11",
      Instr.eff (some 20) (EffOp.kload keysF 2) [19, 6] true "23:11"],
      term := Term.halt "24:5" }] }

#guard checked keysText == some keysCore

namespace GenKeys

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : BitVec 64 := 8#64
  let v1 : BitVec 65 := 0#65
  let v2 : BitVec 65 := 1#65
  let v3 : BitVec 65 := (BitVec.ofInt 65 (-1))
  let v4 : BitVec 32 := 7#32
  let v5 : Ptr ← Sea.alloca v0 0
  let v6 : Key ← Sea.shadowKey v5 v1
  let v7 : Key ← Sea.shadowKey v5 v2
  let v8 : Key ← Sea.shadowKey v5 v3
  let v9 : (KMem 32) := KMem.const v4
  let v10 : BitVec 64 := 72623859790382856#64
  let v11 : (KMem 32) ← Sea.kstore 2 v9 (KAddr.key v6) v10
  let v12 : BitVec 32 ← Sea.kload 1 v11 (KAddr.key v7)
  let v13 : BitVec 64 ← Sea.kload 2 v11 (KAddr.key v6)
  let v14 : BitVec 129 := 2#129
  let v15 : BitVec 32 := 17#32
  let v16 : (KMem 32) ← Sea.kmemset v11 (KAddr.key v7) v15 v14.toNat
  let v17 : BitVec 64 ← Sea.kload 2 v16 (KAddr.key v6)
  let v18 : BitVec 32 ← Sea.kload 1 v16 (KAddr.key v8)
  let v19 : (KMem 32) ← Sea.kmemmove v16 (KAddr.key v6) v16 (KAddr.key v7) v14.toNat
  let v20 : BitVec 64 ← Sea.kload 2 v19 (KAddr.key v6)
  pure ()

end GenKeys

#guard_generated keysText in GenKeys

theorem keys_denote_gen : keysCore.denote = GenKeys.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf keysCore Oracle.zero ==
  (#[
    "3:10 = 8",
    "4:10 = 0",
    "5:10 = 1",
    "6:10 = 36893488147419103231",
    "7:10 = 7",
    "8:10 = &stack.0[0]",
    "9:10 = 36893488147419103232",
    "10:10 = 36893488147419103233",
    "11:10 = 73786976294838206463",
    "13:11 = 72623859790382856",
    "15:11 = 16909060",
    "16:11 = 72623859790382856",
    "17:11 = 2",
    "18:11 = 17",
    "20:11 = 73098725128",
    "21:11 = 7",
    "23:11 = 73014444049"],
  "24:5", "halted")

/-! ## `nowrap`

Shadow offsets do not wrap: an `i16` store at offset `2^64 - 1` of an object writes the offsets `2^64 - 1` and `2^64`, and the byte at offset `0` stays `0`. -/

def nowrapText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"nowrap\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = -1 : i64}> : () -> i64
    %2 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %3 = \"sea.const\"() <{value = 4660 : i16}> : () -> i16
    %4 = \"sea.alloca\"(%0) <{align = 1 : i64, site = 0 : i64}> : (i64) -> !sea.ptr<64>
    %5 = \"sea.ptr.add\"(%4, %1) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %6 = \"sea.mem.const\"(%2) <{shadow}> : (i8) -> !sea.mem<!sea.ptr<64>, i8>
    %7 = \"sea.store\"(%6, %5, %3) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i16) -> !sea.mem<!sea.ptr<64>, i8>
    %8 = \"sea.load\"(%7, %4) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %9 = \"sea.load\"(%7, %5) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i16
    %10 = \"sea.icmp\"(%8, %2) <{predicate = 0 : i64}> : (i8, i8) -> i1
    %11 = \"sea.icmp\"(%9, %3) <{predicate = 0 : i64}> : (i16, i16) -> i1
    %12 = \"sea.and\"(%10, %11) : (i1, i1) -> i1
    \"sea.assert\"(%12) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-- A memory form of `nowrap`. -/
def nowrapF : MemForm := { keyIdx := false, cell := 8, keyed := false, shadow := true }

def nowrapCore : Prog :=
  { slots := 13, blocks := #[
    { params := [], observe := [], body := [
      Instr.pure 0 (PureOp.const (Val.bv 64 8#64)) [] true "3:10",
      Instr.pure 1 (PureOp.const (Val.bv 64 18446744073709551615#64)) [] true "4:10",
      Instr.pure 2 (PureOp.const (Val.bv 8 0#8)) [] true "5:10",
      Instr.pure 3 (PureOp.const (Val.bv 16 4660#16)) [] true "6:10",
      Instr.eff (some 4) (EffOp.alloca 0) [0] true "7:10",
      Instr.pure 5 (PureOp.ptrAdd) [4, 1] true "8:10",
      Instr.pure 6 (PureOp.kmemConst nowrapF) [2] false "9:10",
      Instr.eff (some 7) (EffOp.kstore nowrapF 2) [6, 5, 3] false "10:10",
      Instr.eff (some 8) (EffOp.kload nowrapF 1) [7, 4] true "11:10",
      Instr.eff (some 9) (EffOp.kload nowrapF 2) [7, 5] true "12:10",
      Instr.pure 10 (PureOp.icmp (SeaBed.Sea.Pred.eq) 8) [8, 2] true "13:11",
      Instr.pure 11 (PureOp.icmp (SeaBed.Sea.Pred.eq) 16) [9, 3] true "14:11",
      Instr.pure 12 (PureOp.boolBin (BoolK.and)) [10, 11] true "15:11",
      Instr.eff none (EffOp.check 0) [12] false "16:5"],
      term := Term.halt "17:5" }] }

#guard checked nowrapText == some nowrapCore

namespace GenNowrap

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : BitVec 64 := 8#64
  let v1 : BitVec 64 := (BitVec.ofInt 64 (-1))
  let v2 : BitVec 8 := 0#8
  let v3 : BitVec 16 := 4660#16
  let v4 : Ptr ← Sea.alloca v0 0
  let v5 : Ptr := v4.add v1
  let v6 : (KMem 8) := KMem.const v2
  let v7 : (KMem 8) ← Sea.kstore 2 v6 (KAddr.shadow v5) v3
  let v8 : BitVec 8 ← Sea.kload 1 v7 (KAddr.shadow v4)
  let v9 : BitVec 16 ← Sea.kload 2 v7 (KAddr.shadow v5)
  let v10 : Bool := v8 == v2
  let v11 : Bool := v9 == v3
  let v12 : Bool := v10 && v11
  Sea.check 0 v12
  pure ()

end GenNowrap

#guard_generated nowrapText in GenNowrap

theorem nowrap_denote_gen : nowrapCore.denote = GenNowrap.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf nowrapCore Oracle.zero ==
  (#[
    "3:10 = 8",
    "4:10 = 18446744073709551615",
    "5:10 = 0",
    "6:10 = 4660",
    "7:10 = &stack.0[0]",
    "8:10 = &stack.0[-1] oob",
    "11:10 = 0",
    "12:10 = 4660",
    "13:11 = 1",
    "14:11 = 1",
    "15:11 = 1"],
  "17:5", "halted")

/-! ## A shadow memory in a `sea.loop`

The shadow memory is a loop state (`iter`), passed on by
`sea.loop.next` and out by `sea.loop.exit`: the head argument and the
exit block's argument are in its class, so they are shadow memories. The
stores one past the end of the object are not checked. -/

def loopText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"shloop\"}> ({
    %0 = \"sea.const\"() <{value = 0 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %2 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %3 = \"sea.alloca\"(%1) <{align = 1 : i64, site = 0 : i64}> : (i64) -> !sea.ptr<64>
    %4 = \"sea.mem.const\"(%2) <{shadow}> : (i8) -> !sea.mem<!sea.ptr<64>, i8>
    \"sea.loop\"(%0, %4, %3)[^bb1] <{operandSegmentSizes = array<i32: 2, 1>}> ({
    ^bb0(%arg0: i64, %arg1: !sea.mem<!sea.ptr<64>, i8>, %arg2: !sea.ptr<64>):
      %11 = \"sea.const\"() <{value = 3 : i64}> : () -> i64
      %12 = \"sea.icmp\"(%arg0, %11) <{predicate = 6 : i64}> : (i64, i64) -> i1
      \"sea.cond_br\"(%12)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb1:  // pred: ^bb0
      %13 = \"sea.const\"() <{value = 1 : i64}> : () -> i64
      %14 = \"sea.const\"() <{value = 10 : i64}> : () -> i64
      %15 = \"sea.add\"(%arg0, %14) : (i64, i64) -> i64
      %16 = \"sea.ptr.add\"(%arg2, %15) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
      %17 = \"sea.trunc\"(%15) : (i64) -> i8
      %18 = \"sea.store\"(%arg1, %16, %17) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i8) -> !sea.mem<!sea.ptr<64>, i8>
      %19 = \"sea.add\"(%arg0, %13) : (i64, i64) -> i64
      \"sea.loop.next\"(%19, %18) : (i64, !sea.mem<!sea.ptr<64>, i8>) -> ()
    ^bb2:  // pred: ^bb0
      \"sea.loop.exit\"(%arg1) <{exit = 0 : i64}> : (!sea.mem<!sea.ptr<64>, i8>) -> ()
    }, {
    }) : (i64, !sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> ()
  ^bb1(%5: !sea.mem<!sea.ptr<64>, i8>):  // pred: ^bb0
    %6 = \"sea.const\"() <{value = 11 : i64}> : () -> i64
    %7 = \"sea.ptr.add\"(%3, %6) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %8 = \"sea.load\"(%5, %7) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %9 = \"sea.const\"() <{value = 11 : i8}> : () -> i8
    %10 = \"sea.icmp\"(%8, %9) <{predicate = 0 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%10) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

-- sea-run --missing=zero --trace
#guard traceAt ((checked loopText).getD { slots := 0, blocks := #[] }) Oracle.zero ==
  (#[
    "3:10 = 0",
    "4:10 = 8",
    "5:10 = 0",
    "6:10 = &stack.0[0]",
    "9:10 = 0",
    "9:57 = &stack.0[0]",
    "10:13 = 3",
    "11:13 = 1",
    "14:13 = 1",
    "15:13 = 10",
    "16:13 = 10",
    "17:13 = &stack.0[10] oob",
    "18:13 = 10",
    "20:13 = 1",
    "9:10 = 1",
    "10:13 = 3",
    "11:13 = 1",
    "14:13 = 1",
    "15:13 = 10",
    "16:13 = 11",
    "17:13 = &stack.0[11] oob",
    "18:13 = 11",
    "20:13 = 2",
    "9:10 = 2",
    "10:13 = 3",
    "11:13 = 1",
    "14:13 = 1",
    "15:13 = 10",
    "16:13 = 12",
    "17:13 = &stack.0[12] oob",
    "18:13 = 12",
    "20:13 = 3",
    "9:10 = 3",
    "10:13 = 3",
    "11:13 = 0",
    "27:10 = 11",
    "28:10 = &stack.0[11] oob",
    "29:10 = 11",
    "30:10 = 11",
    "31:11 = 1"],
  "33:5", "halted")

/-! ## Refusals

Each program here is refused by the checker (and so by the generator).
The first three are the refusals of sea-mlir's `verifyShadowMemories`,
which sea-run reports with the same kind before it runs the program;
the others are forms that sea-mlir accepts and sea-bed does not model
(docs/Details.md, "Memory"). The program `wide` is refused by sea-mlir's
verifier too (a keyed access is one whole cell); sea-bed refuses it on
its own, as it does not run the verifier. -/

def mixedText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"mixed\"}> ({
    %0 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %1 = \"sea.mem.const\"(%0) <{shadow}> : (i8) -> !sea.mem<!sea.ptr<64>, i8>
    %2 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %3 = \"sea.nondet\"() <{callee = \"x\", site = 1 : i64}> : () -> i1
    \"sea.cond_br\"(%3, %1, %2)[^bb1, ^bb1] <{operandSegmentSizes = array<i32: 1, 1, 1>}> : (i1, !sea.mem<!sea.ptr<64>, i8>, !sea.mem<!sea.ptr<64>, i8>) -> ()
  ^bb1(%4: !sea.mem<!sea.ptr<64>, i8>):  // 2 preds: ^bb0, ^bb0
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def memmoveMixedText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"mvmixed\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %2 = \"sea.alloca\"(%0) <{align = 1 : i64, site = 0 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.mem.const\"(%1) <{shadow}> : (i8) -> !sea.mem<!sea.ptr<64>, i8>
    %4 = \"sea.mem.nondet\"() <{name = \"m\", site = 1 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %5 = \"sea.memmove\"(%4, %2, %3, %2, %0) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, !sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def pointerCellText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"ptrcell\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %2 = \"sea.alloca\"(%0) <{align = 1 : i64, site = 0 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.mem.const\"(%1) <{shadow}> : (i8) -> !sea.mem<!sea.ptr<64>, i8>
    %4 = \"sea.store\"(%3, %2, %2) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def alignedText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"aligned\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i32, aligned>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def ptr8Text : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"ptr8\"}> ({
    %0 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %1 = \"sea.mem.const\"(%0) <{shadow}> : (i8) -> !sea.mem<!sea.ptr<8>, i8>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def keyedPtrText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"keyedptr\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i64, keyed>
    %2 = \"sea.alloca\"(%0) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.store\"(%1, %2, %2) <{inplace}> : (!sea.mem<!sea.ptr<64>, i64, keyed>, !sea.ptr<64>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i64, keyed>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def wideText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"wide\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %1 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.load\"(%0, %2) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i32
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def keyedTrackedText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"keyedtracked\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %2 = \"sea.alloca\"(%0) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.mem.is_modified\"(%1, %2) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i1
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def keyNondetText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"keynondet\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.key<64>, i8>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def keyHavocText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"keyhavoc\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 0 : i65}> : () -> i65
    %2 = \"sea.const\"() <{value = 4 : i129}> : () -> i129
    %3 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %4 = \"sea.alloca\"(%0) <{align = 1 : i64, site = 0 : i64}> : (i64) -> !sea.ptr<64>
    %5 = \"sea.shadow.key\"(%4, %1) : (!sea.ptr<64>, i65) -> !sea.key<64>
    %6 = \"sea.mem.const\"(%3) <{shadow}> : (i8) -> !sea.mem<!sea.key<64>, i8>
    %7 = \"sea.memhavoc\"(%6, %5, %2) <{inplace, site = 1 : i64}> : (!sea.mem<!sea.key<64>, i8>, !sea.key<64>, i129) -> !sea.mem<!sea.key<64>, i8>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

#guard refused mixedText "shadow.mixed-chain:"
#guard refused memmoveMixedText "shadow.memmove-mixed:"
#guard refused pointerCellText "shadow.pointer-cell:"
#guard refused alignedText "value %0 of unsupported type !sea.mem<!sea.ptr<64>, i32, aligned>"
#guard refused ptr8Text "unsupported memory: a memory indexed by !sea.ptr<8>"
#guard refused keyedPtrText "a pointer in a memory of type !sea.mem<!sea.ptr<64>, i64, keyed>"
#guard refused wideText "an access of i32 to a memory of i16 cells"
#guard refused keyedTrackedText "sea.mem.is_modified of a keyed, shadow or key-indexed memory"
#guard refused keyNondetText "sea.mem.nondet or sea.memhavoc of a key-indexed memory"
#guard refused keyHavocText "sea.mem.nondet or sea.memhavoc of a key-indexed memory"


/-! ## Regression programs

Each is also run by sea-run (`--missing=zero --trace`, with the input file
where one is given): the values it prints are those below.

* `havnull`: a `sea.memhavoc` of the null pointer is a no-op on a data
  keyed memory (sea-run's default `--memhavoc-null=noop`), so the run
  reaches the load through the null pointer, which fails (`null`); on a
  shadow memory it is a havoc like any other, and the load after it gives
  the input cell (5).
* `keywrap`: a store of two cells from the last offset of a key: its
  second cell would carry out of the key's 65 offset bits, and sea-run
  067e18ac stops with a `limit` error ("shadow key step: offset ...
  carries out of the key's 65 offset bits into its base"), as sea-bed
  does (`keyRoom`). sea-run ad732ed carried into the next object's key.
* `keysetwrap`: the same for a `sea.memset` through a key: two cells
  from offset `2^65 - 2` run, three stop with `limit`.
* `ptrstep`: a pointer-indexed shadow access at offset `2^64 - 1`: its
  second cell is offset `2^64` of the object, its own cell (it does not
  wrap to offset 0). sea-run 067e18ac refuses a pointer-indexed step that
  carries out of the pointer's `w + 1` offset bits ("shadow key step:
  offset ... carries out of the pointer's W+1 offset bits", `limit`);
  at `w = 64` no access reaches it (the offset is below `2^64` and an
  access has fewer than `2^64` cells), and sea-bed refuses other pointer
  widths (`ptr8`).
* `oobrange`: a `sea.memset` of four cells from offset 6 of an object of
  size 8 on a data keyed memory: `oob`.
* `offkey`: a `sea.shadow.key` of a base that is not an object start:
  `limit` at the op, in sea-bed (`Sea.shadowKey`) and in sea-run 067e18ac
  ("sea.shadow.key: the base is not the start of an object (offset 4 in
  stack.0)"). sea-run ad732ed ignored the offset of the base and went on.
* `loopmix`: a shadow memory and a data memory that meet at the same
  `sea.loop`: refused, as sea-run refuses it (`shadow.mixed-chain`).
* `spoof`: the layout `shadow` written in an MLIR type, which sea-mlir
  does not parse, is sea-bed's own mark, and is refused.
* `selkey`, `selmem`: a `sea.select` of a key or of a keyed memory, which
  sea-mlir's verifier refuses (the select takes bit vectors, addresses,
  pointers and structs).
* `i1mem`: a memory of `i1` cells, not modelled. -/

def havnullText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"p3\"}> ({
    %0 = \"sea.const\"() <{value = 2 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 3 : i16}> : () -> i16
    %2 = \"sea.ptr.null\"() : () -> !sea.ptr<64>
    %3 = \"sea.mem.const\"(%1) : (i16) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %4 = \"sea.memhavoc\"(%3, %2, %0) <{inplace, site = 1 : i64}> : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %5 = \"sea.mem.const\"(%1) <{shadow}> : (i16) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %6 = \"sea.memhavoc\"(%5, %2, %0) <{inplace, site = 2 : i64}> : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %7 = \"sea.load\"(%6, %2) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    %8 = \"sea.load\"(%4, %2) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def keywrapText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"p1\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = -1 : i65}> : () -> i65
    %2 = \"sea.const\"() <{value = 0 : i65}> : () -> i65
    %3 = \"sea.const\"() <{value = 7 : i32}> : () -> i32
    %4 = \"sea.alloca\"(%0) <{align = 1 : i64, site = 0 : i64}> : (i64) -> !sea.ptr<64>
    %5 = \"sea.alloca\"(%0) <{align = 1 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %6 = \"sea.shadow.key\"(%4, %1) : (!sea.ptr<64>, i65) -> !sea.key<64>
    %7 = \"sea.shadow.key\"(%5, %2) : (!sea.ptr<64>, i65) -> !sea.key<64>
    %8 = \"sea.mem.const\"(%3) <{shadow}> : (i32) -> !sea.mem<!sea.key<64>, i32>
    %9 = \"sea.const\"() <{value = 5 : i64}> : () -> i64
    %10 = \"sea.const\"() <{value = -1 : i64}> : () -> i64
    %11 = \"sea.store\"(%8, %6, %10) <{inplace}> : (!sea.mem<!sea.key<64>, i32>, !sea.key<64>, i64) -> !sea.mem<!sea.key<64>, i32>
    %12 = \"sea.load\"(%11, %7) : (!sea.mem<!sea.key<64>, i32>, !sea.key<64>) -> i32
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def keysetwrapText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"keysetwrap\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = -2 : i65}> : () -> i65
    %2 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %3 = \"sea.const\"() <{value = 2 : i129}> : () -> i129
    %4 = \"sea.const\"() <{value = 3 : i129}> : () -> i129
    %5 = \"sea.alloca\"(%0) <{align = 1 : i64, site = 0 : i64}> : (i64) -> !sea.ptr<64>
    %6 = \"sea.shadow.key\"(%5, %1) : (!sea.ptr<64>, i65) -> !sea.key<64>
    %7 = \"sea.mem.const\"(%2) <{shadow}> : (i8) -> !sea.mem<!sea.key<64>, i8>
    %8 = \"sea.memset\"(%7, %6, %2, %3) <{inplace}> : (!sea.mem<!sea.key<64>, i8>, !sea.key<64>, i8, i129) -> !sea.mem<!sea.key<64>, i8>
    %9 = \"sea.memset\"(%8, %6, %2, %4) <{inplace}> : (!sea.mem<!sea.key<64>, i8>, !sea.key<64>, i8, i129) -> !sea.mem<!sea.key<64>, i8>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def ptrstepText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"ptrstep\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = -1 : i64}> : () -> i64
    %2 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %3 = \"sea.const\"() <{value = 258 : i16}> : () -> i16
    %4 = \"sea.alloca\"(%0) <{align = 1 : i64, site = 0 : i64}> : (i64) -> !sea.ptr<64>
    %5 = \"sea.ptr.add\"(%4, %1) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %6 = \"sea.mem.const\"(%2) <{shadow}> : (i8) -> !sea.mem<!sea.ptr<64>, i8>
    %7 = \"sea.store\"(%6, %5, %3) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i16) -> !sea.mem<!sea.ptr<64>, i8>
    %8 = \"sea.load\"(%7, %5) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i16
    %9 = \"sea.load\"(%7, %4) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def oobText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"oobrange\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 6 : i64}> : () -> i64
    %2 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %3 = \"sea.const\"() <{value = 7 : i8}> : () -> i8
    %4 = \"sea.const\"() <{value = 3 : i16}> : () -> i16
    %5 = \"sea.alloca\"(%0) <{align = 2 : i64, site = 0 : i64}> : (i64) -> !sea.ptr<64>
    %6 = \"sea.ptr.add\"(%5, %1) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %7 = \"sea.mem.const\"(%4) : (i16) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %8 = \"sea.memset\"(%7, %6, %3, %2) <{inplace}> : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>, i8, i64) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def offkeyText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"offkey\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %2 = \"sea.const\"() <{value = 0 : i65}> : () -> i65
    %3 = \"sea.const\"() <{value = 5 : i32}> : () -> i32
    %4 = \"sea.alloca\"(%0) <{align = 1 : i64, site = 0 : i64}> : (i64) -> !sea.ptr<64>
    %5 = \"sea.ptr.add\"(%4, %1) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %6 = \"sea.shadow.key\"(%5, %2) : (!sea.ptr<64>, i65) -> !sea.key<64>
    %7 = \"sea.mem.const\"(%3) <{shadow}> : (i32) -> !sea.mem<!sea.key<64>, i32>
    %8 = \"sea.load\"(%7, %6) : (!sea.mem<!sea.key<64>, i32>, !sea.key<64>) -> i32
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def loopmixText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"shloop\"}> ({
    %0 = \"sea.const\"() <{value = 0 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %2 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %3 = \"sea.alloca\"(%1) <{align = 1 : i64, site = 0 : i64}> : (i64) -> !sea.ptr<64>
    %4 = \"sea.mem.const\"(%2) <{shadow}> : (i8) -> !sea.mem<!sea.ptr<64>, i8>
    \"sea.loop\"(%0, %4, %3)[^bb1] <{operandSegmentSizes = array<i32: 2, 1>}> ({
    ^bb0(%arg0: i64, %arg1: !sea.mem<!sea.ptr<64>, i8>, %arg2: !sea.ptr<64>):
      %11 = \"sea.const\"() <{value = 3 : i64}> : () -> i64
      %12 = \"sea.icmp\"(%arg0, %11) <{predicate = 6 : i64}> : (i64, i64) -> i1
      \"sea.cond_br\"(%12)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb1:  // pred: ^bb0
      %13 = \"sea.const\"() <{value = 1 : i64}> : () -> i64
      %14 = \"sea.const\"() <{value = 10 : i64}> : () -> i64
      %15 = \"sea.add\"(%arg0, %14) : (i64, i64) -> i64
      %16 = \"sea.ptr.add\"(%arg2, %15) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
      %17 = \"sea.trunc\"(%15) : (i64) -> i8
      %18 = \"sea.store\"(%arg1, %16, %17) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i8) -> !sea.mem<!sea.ptr<64>, i8>
      %19 = \"sea.add\"(%arg0, %13) : (i64, i64) -> i64
      %90 = \"sea.mem.nondet\"() <{name = \"d\", site = 9 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
      \"sea.loop.next\"(%19, %90) : (i64, !sea.mem<!sea.ptr<64>, i8>) -> ()
    ^bb2:  // pred: ^bb0
      \"sea.loop.exit\"(%arg1) <{exit = 0 : i64}> : (!sea.mem<!sea.ptr<64>, i8>) -> ()
    }, {
    }) : (i64, !sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> ()
  ^bb1(%5: !sea.mem<!sea.ptr<64>, i8>):  // pred: ^bb0
    %6 = \"sea.const\"() <{value = 11 : i64}> : () -> i64
    %7 = \"sea.ptr.add\"(%3, %6) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %8 = \"sea.load\"(%5, %7) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %9 = \"sea.const\"() <{value = 11 : i8}> : () -> i8
    %10 = \"sea.icmp\"(%8, %9) <{predicate = 0 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%10) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def spoofText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"p7\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8, shadow>
    %1 = \"sea.ptr.null\"() : () -> !sea.ptr<64>
    %2 = \"sea.load\"(%0, %1) : (!sea.mem<!sea.ptr<64>, i8, shadow>, !sea.ptr<64>) -> i8
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def selkeyText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"selkey\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 0 : i65}> : () -> i65
    %2 = \"sea.alloca\"(%0) <{align = 1 : i64, site = 0 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.shadow.key\"(%2, %1) : (!sea.ptr<64>, i65) -> !sea.key<64>
    %4 = \"sea.nondet\"() <{callee = \"c\", site = 1 : i64}> : () -> i1
    %5 = \"sea.select\"(%4, %3, %3) : (i1, !sea.key<64>, !sea.key<64>) -> !sea.key<64>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def selmemText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"selmem\"}> ({
    %0 = \"sea.const\"() <{value = 3 : i16}> : () -> i16
    %1 = \"sea.mem.const\"(%0) : (i16) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %2 = \"sea.nondet\"() <{callee = \"c\", site = 1 : i64}> : () -> i1
    %3 = \"sea.select\"(%2, %1, %1) : (i1, !sea.mem<!sea.ptr<64>, i16, keyed>, !sea.mem<!sea.ptr<64>, i16, keyed>) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def i1Text : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"i1mem\"}> ({
    %0 = \"sea.const\"() <{value = 1 : i1}> : () -> i1
    %1 = \"sea.mem.const\"(%0) <{shadow}> : (i1) -> !sea.mem<!sea.key<64>, i1>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-- How the program of `text` ends on the oracle `o`: `none` if it is
refused, else `some none` for a halt or `some (some e)` for the outcome
`e`; with the values it printed. -/
def endOf (text : String) (o : Oracle) : Option (Array String × Option Outcome) :=
  (checked text).map fun p =>
    let (r, l) := p.runTr o .empty {}
    (l.values, match r with | .ok _ => none | .error e => some e)

/-- The input file `2@null+0=5` of sea-run (`null` is sea-run's name of
the null object). -/
def havnullOracle : Oracle := oracleOf "2@null+0=5\n"

-- sea-run --input-file with `2@null+0=5`: error (memory access through the
-- null pointer), the shadow load 5
#guard endOf havnullText havnullOracle ==
  some (#["3:10 = 2", "4:10 = 3", "5:10 = null", "10:10 = 5"], some (.memError .null))

-- sea-run: error (shadow key step: offset 36893488147419103231 + 1 carries
-- out of the key's 65 offset bits into its base) at 14:11
#guard endOf keywrapText Oracle.zero ==
  some (#["3:10 = 8", "4:10 = 36893488147419103231", "5:10 = 0", "6:10 = 7",
    "7:10 = &stack.0[0]", "8:10 = &stack.1[0]", "9:10 = 73786976294838206463",
    "10:10 = 73786976294838206464", "12:10 = 5", "13:11 = 18446744073709551615"], some .limit)
#guard (checked keywrapText).map (traceOf · Oracle.zero |>.2.1) == some "14:11"

-- sea-run: error (shadow key step: offset 36893488147419103230 + 2 carries
-- out of the key's 65 offset bits into its base) at 12:10
#guard endOf keysetwrapText Oracle.zero ==
  some (#["3:10 = 8", "4:10 = 36893488147419103230", "5:10 = 0", "6:10 = 2", "7:10 = 3",
    "8:10 = &stack.0[0]", "9:10 = 73786976294838206462"], some .limit)
#guard (checked keysetwrapText).map (traceOf · Oracle.zero |>.2.1) == some "12:10"

-- sea-run: halted (`interp.shadow-outside: 2`)
#guard (checked ptrstepText).map (traceOf · Oracle.zero) ==
  some (#["3:10 = 8", "4:10 = 18446744073709551615", "5:10 = 0", "6:10 = 258",
    "7:10 = &stack.0[0]", "8:10 = &stack.0[-1] oob", "11:10 = 258", "12:10 = 0"],
    "13:5", "halted")

-- sea-run: error (memory access out of bounds: offset 8 in stack.0 of size 8)
#guard endOf oobText Oracle.zero ==
  some (#["3:10 = 8", "4:10 = 6", "5:10 = 4", "6:10 = 7", "7:10 = 3", "8:10 = &stack.0[0]", "9:10 = &stack.0[6]"], some (.memError .oob))

-- sea-run: error (sea.shadow.key: the base is not the start of an object
-- (offset 4 in stack.0)) at 9:10
#guard endOf offkeyText Oracle.zero ==
  some (#["3:10 = 8", "4:10 = 4", "5:10 = 0", "6:10 = 5", "7:10 = &stack.0[0]",
    "8:10 = &stack.0[4]"], some .limit)
#guard (checked offkeyText).map (traceOf · Oracle.zero |>.2.1) == some "9:10"

#guard refused loopmixText "shadow.mixed-chain:"
#guard refused spoofText "the layout `shadow` is sea-bed's mark, not an MLIR layout"
#guard refused selkeyText "sea.select of a key or of a keyed, shadow or key-indexed memory"
#guard refused selmemText "sea.select of a key or of a keyed, shadow or key-indexed memory"
#guard refused i1Text "unsupported memory: a memory of i1 cells (not modelled)"

/-! ## Certificates and the passive printer

Both cover the byte data memory only, and say so. -/

#guard (Cert.Check.progExpr keyedCore) matches .error _
#guard (Cert.Check.progExpr shadowCore) matches .error _
#guard (Cert.Check.progExpr keysCore) matches .error _

/-- The passive printer's refusal of a program, if it refuses it. -/
def printRefusal (p : Prog) : Option String :=
  match PassivePrint.printPassive (passivize p) "X" with
  | .ok _ => none
  | .error e => some e

#guard (printRefusal keyedCore).any (·.endsWith "(the passive printer covers byte data memories)")
#guard (printRefusal shadowCore).any (·.endsWith "(the passive printer covers memories from sea.mem.nondet)")
#guard (printRefusal keysCore).any (·.endsWith "(the passive printer covers byte data memories)")

/-- error: sea_cert: not covered: a keyed, shadow or key-indexed memory -/
#guard_msgs in
sea_cert_prog SeaBed.Tests.KeyedMem.KeyedCert keyedCore

/-- error: sea_cert: not covered: sea.shadow.key -/
#guard_msgs in
sea_cert_prog SeaBed.Tests.KeyedMem.KeysCert keysCore

/-- error: sea_cert: not covered: sea.mem.const -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.KeyedMem.ShadowCert shadowCore

end SeaBed.Tests.KeyedMem
