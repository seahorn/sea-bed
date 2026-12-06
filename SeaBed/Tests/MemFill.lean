-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Tests.KeyedMem

/-!
# `sea.mem.fill` in the deep embedding

`sea.mem.fill %m[%p], data` (`SeaBed.Shallow.MemFill`) against the
generator and sea-run, in the form of `SeaBed.Tests.DeepOps`: for each
program its core, the generator's defs (`#guard_generated`),
`core.denote = bb0` by `kernel_rfl`, and the evaluator's traced runs,
each copied from `sea-run --missing=zero --trace` (sea-mlir 067e18ac) on
the same text and inputs. The programs: fills of the data byte memory
(tracked, over a stored pointer, out of bounds, through null), of a keyed
memory, of shadow memories (no check, no wrap), of a key-indexed memory,
data in MLIR's hex and splat forms, and an input file that names the
null object (`ObjId.ofSeaRun "null"`).

Then the refusals of the checker and the generator (what sea-mlir's
verifier refuses, and the forms sea-bed does not model), of the passive
printer and of the certificate builder, and a few uses of the
read-over-write lemmas.

To update this file after a change: as in `SeaBed.Tests.DeepOps`.
-/

-- the generated defs bind values they do not use
set_option linter.unusedVariables false

namespace SeaBed.Tests.MemFill

open SeaBed SeaBed.Deep Std.WP Lean.Order
open SeaBed.Tests.DeepOps (checked oracleOf traceOf)
open SeaBed.Tests.KeyedMem (refused printRefusal genOf)

#guard ObjId.ofSeaRun "null" == some .null
#guard ObjId.ofSeaRun "stack.1#2" == some (.mk .stack 1 2)

/-! ## `fillByte`

A fill of the data byte memory (`!sea.mem<!sea.ptr<64>, i8>`): a tracked fill of four cells inside an object, read back as an `i32` (cell `k` at `p + k`, little-endian) and around it (the cells before and after keep the `sea.mem.nondet` contents, an `i16` load straddles the fill's end), the tracked mark; a fill over the cells of a stored pointer, read back as an integer (the fill clears the pointer pieces); and a fill of five cells at offset 12 of an object of 16, out of bounds at its fifth cell (`error`, at the fill). -/

def fillByteText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"fillbyte\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %1 = \"sea.const\"() <{value = 16 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.const\"() <{value = 1 : i64}> : () -> i64
    %4 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %5 = \"sea.ptr.add\"(%2, %3) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %6 = \"sea.ptr.add\"(%2, %4) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %7 = \"sea.store\"(%0, %6, %2) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %8 = \"sea.mem.fill\"(%7, %5) <{data = dense<[1, 2, -1, 4]> : tensor<4xi8>, inplace, tracked}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %9 = \"sea.load\"(%8, %5) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i32
    %10 = \"sea.load\"(%8, %2) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %11 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %12 = \"sea.ptr.add\"(%2, %11) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %13 = \"sea.load\"(%8, %12) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i16
    %14 = \"sea.mem.is_modified\"(%8, %2) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    %15 = \"sea.mem.fill\"(%8, %6) <{data = dense<[9, 8, 7, 6, 5, 4, 3, 2]> : tensor<8xi8>, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %16 = \"sea.load\"(%15, %6) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i64
    %17 = \"sea.const\"() <{value = 12 : i64}> : () -> i64
    %18 = \"sea.ptr.add\"(%2, %17) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %19 = \"sea.mem.fill\"(%15, %18) <{data = dense<[1, 2, 3, 4, 5]> : tensor<5xi8>, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %20 = \"sea.load\"(%19, %2) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def fillByteCore : Prog :=
  { slots := 21, blocks := #[
    { params := [], observe := [], body := [
      Instr.eff (some 0) (EffOp.memNondet 0) [] false "3:10",
      Instr.pure 1 (PureOp.const (Val.bv 64 16#64)) [] true "4:10",
      Instr.eff (some 2) (EffOp.alloca 1) [1] true "5:10",
      Instr.pure 3 (PureOp.const (Val.bv 64 1#64)) [] true "6:10",
      Instr.pure 4 (PureOp.const (Val.bv 64 8#64)) [] true "7:10",
      Instr.pure 5 (PureOp.ptrAdd) [2, 3] true "8:10",
      Instr.pure 6 (PureOp.ptrAdd) [2, 4] true "9:10",
      Instr.eff (some 7) (EffOp.storePtr false) [0, 6, 2] false "10:10",
      Instr.eff (some 8) (EffOp.memFill #[1, 2, 255, 4] true) [7, 5] false "11:10",
      Instr.eff (some 9) (EffOp.load 4) [8, 5] true "12:10",
      Instr.eff (some 10) (EffOp.load 1) [8, 2] true "13:11",
      Instr.pure 11 (PureOp.const (Val.bv 64 4#64)) [] true "14:11",
      Instr.pure 12 (PureOp.ptrAdd) [2, 11] true "15:11",
      Instr.eff (some 13) (EffOp.load 2) [8, 12] true "16:11",
      Instr.pure 14 (PureOp.isModified) [8, 2] true "17:11",
      Instr.eff (some 15) (EffOp.memFill #[9, 8, 7, 6, 5, 4, 3, 2] false) [8, 6] false "18:11",
      Instr.eff (some 16) (EffOp.load 8) [15, 6] true "19:11",
      Instr.pure 17 (PureOp.const (Val.bv 64 12#64)) [] true "20:11",
      Instr.pure 18 (PureOp.ptrAdd) [2, 17] true "21:11",
      Instr.eff (some 19) (EffOp.memFill #[1, 2, 3, 4, 5] false) [15, 18] false "22:11",
      Instr.eff (some 20) (EffOp.load 1) [19, 2] true "23:11"],
      term := Term.halt "24:5" }] }

#guard checked fillByteText == some fillByteCore

namespace GenFillByte

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : Mem ← Sea.memNondet 0
  let v1 : BitVec 64 := 16#64
  let v2 : Ptr ← Sea.alloca v1 1
  let v3 : BitVec 64 := 1#64
  let v4 : BitVec 64 := 8#64
  let v5 : Ptr := v2.add v3
  let v6 : Ptr := v2.add v4
  let v7 : Mem ← Sea.storePtr v0 v6 v2
  let v8 : Mem ← Sea.memFill v7 v5 (cellsOf 8 #[1, 2, 255, 4]) (tracked := true)
  let v9 : BitVec 32 ← Sea.load 4 v8 v5
  let v10 : BitVec 8 ← Sea.load 1 v8 v2
  let v11 : BitVec 64 := 4#64
  let v12 : Ptr := v2.add v11
  let v13 : BitVec 16 ← Sea.load 2 v8 v12
  let v14 : Bool := v8.isModified v2
  let v15 : Mem ← Sea.memFill v8 v6 (cellsOf 8 #[9, 8, 7, 6, 5, 4, 3, 2])
  let v16 : BitVec 64 ← Sea.load 8 v15 v6
  let v17 : BitVec 64 := 12#64
  let v18 : Ptr := v2.add v17
  let v19 : Mem ← Sea.memFill v15 v18 (cellsOf 8 #[1, 2, 3, 4, 5])
  let v20 : BitVec 8 ← Sea.load 1 v19 v2
  pure ()

end GenFillByte

#guard_generated fillByteText in GenFillByte

-- the whole file `sea-bed-gen` writes imports the fill's definitions
#guard ((match parsePrograms fillByteText with
  | .ok #[p] => (genProgram p "FillByte").source.getD ""
  | _ => "").splitOn "\nimport SeaBed.Shallow.MemFill\n").length == 2
#guard ((match parsePrograms fillByteText with
  | .ok #[p] => (genProgram p "FillByte" (trace := true)).source.getD ""
  | _ => "").splitOn "\nimport SeaBed.Shallow.MemFill\n").length == 2

theorem fillByte_denote_gen : fillByteCore.denote = GenFillByte.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf fillByteCore Oracle.zero ==
  (#[
    "4:10 = 16",
    "5:10 = &stack.1[0]",
    "6:10 = 1",
    "7:10 = 8",
    "8:10 = &stack.1[1]",
    "9:10 = &stack.1[8]",
    "12:10 = 83821057",
    "13:11 = 0",
    "14:11 = 4",
    "15:11 = &stack.1[4]",
    "16:11 = 4",
    "17:11 = 1",
    "19:11 = 144964032628459529",
    "20:11 = 12",
    "21:11 = &stack.1[12]"],
  "22:11", "error")

-- sea-run --missing=zero --trace --input-file=F
#guard traceOf fillByteCore (oracleOf "0@stack.1+0=77\n0@stack.1+5=200\n") ==
  (#[
    "4:10 = 16",
    "5:10 = &stack.1[0]",
    "6:10 = 1",
    "7:10 = 8",
    "8:10 = &stack.1[1]",
    "9:10 = &stack.1[8]",
    "12:10 = 83821057",
    "13:11 = 77",
    "14:11 = 4",
    "15:11 = &stack.1[4]",
    "16:11 = 51204",
    "17:11 = 1",
    "19:11 = 144964032628459529",
    "20:11 = 12",
    "21:11 = &stack.1[12]"],
  "22:11", "error")


/-! ## `fillNull`

A fill through `null + 1`: a `null` error at the fill (sea-run checks the first cell first). -/

def fillNullText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"fillnull\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %1 = \"sea.const\"() <{value = 1 : i64}> : () -> i64
    %2 = \"sea.ptr.null\"() : () -> !sea.ptr<64>
    %3 = \"sea.ptr.add\"(%2, %1) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %4 = \"sea.mem.fill\"(%0, %3) <{data = dense<[1, 2]> : tensor<2xi8>, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %5 = \"sea.load\"(%4, %3) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def fillNullCore : Prog :=
  { slots := 6, blocks := #[
    { params := [], observe := [], body := [
      Instr.eff (some 0) (EffOp.memNondet 0) [] false "3:10",
      Instr.pure 1 (PureOp.const (Val.bv 64 1#64)) [] true "4:10",
      Instr.pure 2 (PureOp.ptrNull) [] true "5:10",
      Instr.pure 3 (PureOp.ptrAdd) [2, 1] true "6:10",
      Instr.eff (some 4) (EffOp.memFill #[1, 2] false) [0, 3] false "7:10",
      Instr.eff (some 5) (EffOp.load 1) [4, 3] true "8:10"],
      term := Term.halt "9:5" }] }

#guard checked fillNullText == some fillNullCore

namespace GenFillNull

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : Mem ← Sea.memNondet 0
  let v1 : BitVec 64 := 1#64
  let v2 : Ptr := Ptr.null
  let v3 : Ptr := v2.add v1
  let v4 : Mem ← Sea.memFill v0 v3 (cellsOf 8 #[1, 2])
  let v5 : BitVec 8 ← Sea.load 1 v4 v3
  pure ()

end GenFillNull

#guard_generated fillNullText in GenFillNull

theorem fillNull_denote_gen : fillNullCore.denote = GenFillNull.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf fillNullCore Oracle.zero ==
  (#[
    "4:10 = 1",
    "5:10 = null",
    "6:10 = &null[1]"],
  "7:10", "error")


/-! ## `fillKeyed`

A keyed memory of `i16` cells: a fill of three cells (a cell per address, each a whole data cell, `-1` as `65535`), read back one cell at a time, the cell after it from the input; then a fill of four cells from offset 1 of an object of 4, out of bounds at its last cell. -/

def fillKeyedText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"fillkeyed\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %1 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.const\"() <{value = 1 : i64}> : () -> i64
    %4 = \"sea.ptr.add\"(%2, %3) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %5 = \"sea.mem.fill\"(%0, %2) <{data = dense<[-1, 2, 3]> : tensor<3xi16>, inplace}> : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %6 = \"sea.load\"(%5, %4) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    %7 = \"sea.load\"(%5, %2) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    %8 = \"sea.const\"() <{value = 3 : i64}> : () -> i64
    %9 = \"sea.ptr.add\"(%2, %8) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %10 = \"sea.load\"(%5, %9) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    %11 = \"sea.mem.fill\"(%5, %4) <{data = dense<[5, 6, 7, 8]> : tensor<4xi16>, inplace}> : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %12 = \"sea.load\"(%11, %2) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def fillKeyedCore : Prog :=
  { slots := 13, blocks := #[
    { params := [], observe := [], body := [
      Instr.eff (some 0) (EffOp.kmemNondet { keyIdx := false, cell := 16, keyed := true, shadow := false } 0 none) [] false "3:10",
      Instr.pure 1 (PureOp.const (Val.bv 64 4#64)) [] true "4:10",
      Instr.eff (some 2) (EffOp.alloca 1) [1] true "5:10",
      Instr.pure 3 (PureOp.const (Val.bv 64 1#64)) [] true "6:10",
      Instr.pure 4 (PureOp.ptrAdd) [2, 3] true "7:10",
      Instr.eff (some 5) (EffOp.kmemFill { keyIdx := false, cell := 16, keyed := true, shadow := false } #[65535, 2, 3]) [0, 2] false "8:10",
      Instr.eff (some 6) (EffOp.kload { keyIdx := false, cell := 16, keyed := true, shadow := false } 1) [5, 4] true "9:10",
      Instr.eff (some 7) (EffOp.kload { keyIdx := false, cell := 16, keyed := true, shadow := false } 1) [5, 2] true "10:10",
      Instr.pure 8 (PureOp.const (Val.bv 64 3#64)) [] true "11:10",
      Instr.pure 9 (PureOp.ptrAdd) [2, 8] true "12:10",
      Instr.eff (some 10) (EffOp.kload { keyIdx := false, cell := 16, keyed := true, shadow := false } 1) [5, 9] true "13:11",
      Instr.eff (some 11) (EffOp.kmemFill { keyIdx := false, cell := 16, keyed := true, shadow := false } #[5, 6, 7, 8]) [5, 4] false "14:11",
      Instr.eff (some 12) (EffOp.kload { keyIdx := false, cell := 16, keyed := true, shadow := false } 1) [11, 2] true "15:11"],
      term := Term.halt "16:5" }] }

#guard checked fillKeyedText == some fillKeyedCore

namespace GenFillKeyed

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : (KMem 16) ← Sea.kmemNondet 16 0
  let v1 : BitVec 64 := 4#64
  let v2 : Ptr ← Sea.alloca v1 1
  let v3 : BitVec 64 := 1#64
  let v4 : Ptr := v2.add v3
  let v5 : (KMem 16) ← Sea.kmemFill v0 (KAddr.data v2) (cellsOf 16 #[65535, 2, 3])
  let v6 : BitVec 16 ← Sea.kload 1 v5 (KAddr.data v4)
  let v7 : BitVec 16 ← Sea.kload 1 v5 (KAddr.data v2)
  let v8 : BitVec 64 := 3#64
  let v9 : Ptr := v2.add v8
  let v10 : BitVec 16 ← Sea.kload 1 v5 (KAddr.data v9)
  let v11 : (KMem 16) ← Sea.kmemFill v5 (KAddr.data v4) (cellsOf 16 #[5, 6, 7, 8])
  let v12 : BitVec 16 ← Sea.kload 1 v11 (KAddr.data v2)
  pure ()

end GenFillKeyed

#guard_generated fillKeyedText in GenFillKeyed

theorem fillKeyed_denote_gen : fillKeyedCore.denote = GenFillKeyed.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf fillKeyedCore Oracle.zero ==
  (#[
    "4:10 = 4",
    "5:10 = &stack.1[0]",
    "6:10 = 1",
    "7:10 = &stack.1[1]",
    "9:10 = 2",
    "10:10 = 65535",
    "11:10 = 3",
    "12:10 = &stack.1[3]",
    "13:11 = 0"],
  "14:11", "error")

-- sea-run --missing=zero --trace --input-file=F
#guard traceOf fillKeyedCore (oracleOf "0@stack.1+3=4660\n") ==
  (#[
    "4:10 = 4",
    "5:10 = &stack.1[0]",
    "6:10 = 1",
    "7:10 = &stack.1[1]",
    "9:10 = 2",
    "10:10 = 65535",
    "11:10 = 3",
    "12:10 = &stack.1[3]",
    "13:11 = 4660"],
  "14:11", "error")


/-! ## `fillShadow`

Shadow memories (`sea.mem.const 0 shadow`) of bytes and of keyed `i16` cells: fills past the end of an object, at the null pointer, and at offset `2^64 - 1`, where the second cell is offset `2^64` of the object (shadow offsets do not wrap) and offset 0 keeps its value. No fill is checked. -/

def fillShadowText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"fillshadow\"}> ({
    %0 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %1 = \"sea.mem.const\"(%0) <{shadow}> : (i8) -> !sea.mem<!sea.ptr<64>, i8>
    %2 = \"sea.const\"() <{value = 2 : i64}> : () -> i64
    %3 = \"sea.alloca\"(%2) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %4 = \"sea.ptr.add\"(%3, %2) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %5 = \"sea.mem.fill\"(%1, %4) <{data = dense<[1, 2, 3]> : tensor<3xi8>, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %6 = \"sea.load\"(%5, %4) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i24
    %7 = \"sea.ptr.null\"() : () -> !sea.ptr<64>
    %8 = \"sea.mem.fill\"(%5, %7) <{data = dense<-86> : tensor<1xi8>, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %9 = \"sea.load\"(%8, %7) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %10 = \"sea.const\"() <{value = -1 : i64}> : () -> i64
    %11 = \"sea.ptr.add\"(%3, %10) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %12 = \"sea.mem.fill\"(%8, %11) <{data = dense<[17, 34]> : tensor<2xi8>, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %13 = \"sea.load\"(%12, %11) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i16
    %14 = \"sea.load\"(%12, %3) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %15 = \"sea.const\"() <{value = 0 : i16}> : () -> i16
    %16 = \"sea.mem.const\"(%15) <{shadow}> : (i16) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %17 = \"sea.mem.fill\"(%16, %4) <{data = dense<[300, -2]> : tensor<2xi16>, inplace}> : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %18 = \"sea.const\"() <{value = 3 : i64}> : () -> i64
    %19 = \"sea.ptr.add\"(%3, %18) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %20 = \"sea.load\"(%17, %19) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def fillShadowCore : Prog :=
  { slots := 21, blocks := #[
    { params := [], observe := [], body := [
      Instr.pure 0 (PureOp.const (Val.bv 8 0#8)) [] true "3:10",
      Instr.pure 1 (PureOp.kmemConst { keyIdx := false, cell := 8, keyed := false, shadow := true }) [0] false "4:10",
      Instr.pure 2 (PureOp.const (Val.bv 64 2#64)) [] true "5:10",
      Instr.eff (some 3) (EffOp.alloca 1) [2] true "6:10",
      Instr.pure 4 (PureOp.ptrAdd) [3, 2] true "7:10",
      Instr.eff (some 5) (EffOp.kmemFill { keyIdx := false, cell := 8, keyed := false, shadow := true } #[1, 2, 3]) [1, 4] false "8:10",
      Instr.eff (some 6) (EffOp.kload { keyIdx := false, cell := 8, keyed := false, shadow := true } 3) [5, 4] true "9:10",
      Instr.pure 7 (PureOp.ptrNull) [] true "10:10",
      Instr.eff (some 8) (EffOp.kmemFill { keyIdx := false, cell := 8, keyed := false, shadow := true } #[170]) [5, 7] false "11:10",
      Instr.eff (some 9) (EffOp.kload { keyIdx := false, cell := 8, keyed := false, shadow := true } 1) [8, 7] true "12:10",
      Instr.pure 10 (PureOp.const (Val.bv 64 18446744073709551615#64)) [] true "13:11",
      Instr.pure 11 (PureOp.ptrAdd) [3, 10] true "14:11",
      Instr.eff (some 12) (EffOp.kmemFill { keyIdx := false, cell := 8, keyed := false, shadow := true } #[17, 34]) [8, 11] false "15:11",
      Instr.eff (some 13) (EffOp.kload { keyIdx := false, cell := 8, keyed := false, shadow := true } 2) [12, 11] true "16:11",
      Instr.eff (some 14) (EffOp.kload { keyIdx := false, cell := 8, keyed := false, shadow := true } 1) [12, 3] true "17:11",
      Instr.pure 15 (PureOp.const (Val.bv 16 0#16)) [] true "18:11",
      Instr.pure 16 (PureOp.kmemConst { keyIdx := false, cell := 16, keyed := true, shadow := true }) [15] false "19:11",
      Instr.eff (some 17) (EffOp.kmemFill { keyIdx := false, cell := 16, keyed := true, shadow := true } #[300, 65534]) [16, 4] false "20:11",
      Instr.pure 18 (PureOp.const (Val.bv 64 3#64)) [] true "21:11",
      Instr.pure 19 (PureOp.ptrAdd) [3, 18] true "22:11",
      Instr.eff (some 20) (EffOp.kload { keyIdx := false, cell := 16, keyed := true, shadow := true } 1) [17, 19] true "23:11"],
      term := Term.halt "24:5" }] }

#guard checked fillShadowText == some fillShadowCore

namespace GenFillShadow

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : BitVec 8 := 0#8
  let v1 : (KMem 8) := KMem.const v0
  let v2 : BitVec 64 := 2#64
  let v3 : Ptr ← Sea.alloca v2 1
  let v4 : Ptr := v3.add v2
  let v5 : (KMem 8) ← Sea.kmemFill v1 (KAddr.shadow v4) (cellsOf 8 #[1, 2, 3])
  let v6 : BitVec 24 ← Sea.kload 3 v5 (KAddr.shadow v4)
  let v7 : Ptr := Ptr.null
  let v8 : (KMem 8) ← Sea.kmemFill v5 (KAddr.shadow v7) (cellsOf 8 #[170])
  let v9 : BitVec 8 ← Sea.kload 1 v8 (KAddr.shadow v7)
  let v10 : BitVec 64 := (BitVec.ofInt 64 (-1))
  let v11 : Ptr := v3.add v10
  let v12 : (KMem 8) ← Sea.kmemFill v8 (KAddr.shadow v11) (cellsOf 8 #[17, 34])
  let v13 : BitVec 16 ← Sea.kload 2 v12 (KAddr.shadow v11)
  let v14 : BitVec 8 ← Sea.kload 1 v12 (KAddr.shadow v3)
  let v15 : BitVec 16 := 0#16
  let v16 : (KMem 16) := KMem.const v15
  let v17 : (KMem 16) ← Sea.kmemFill v16 (KAddr.shadow v4) (cellsOf 16 #[300, 65534])
  let v18 : BitVec 64 := 3#64
  let v19 : Ptr := v3.add v18
  let v20 : BitVec 16 ← Sea.kload 1 v17 (KAddr.shadow v19)
  pure ()

end GenFillShadow

#guard_generated fillShadowText in GenFillShadow

theorem fillShadow_denote_gen : fillShadowCore.denote = GenFillShadow.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf fillShadowCore Oracle.zero ==
  (#[
    "3:10 = 0",
    "5:10 = 2",
    "6:10 = &stack.1[0]",
    "7:10 = &stack.1[2] end",
    "9:10 = 197121",
    "10:10 = null",
    "12:10 = 170",
    "13:11 = 18446744073709551615",
    "14:11 = &stack.1[-1] oob",
    "16:11 = 8721",
    "17:11 = 0",
    "18:11 = 0",
    "21:11 = 3",
    "22:11 = &stack.1[3] oob",
    "23:11 = 65534"],
  "24:5", "halted")


/-! ## `fillKey`

A key-indexed shadow memory of `i32` cells: a fill of three cells from a `sea.shadow.key` key, read back as an `i64` from the next key (cells 1 and 2) and as an `i32`. -/

def fillKeyText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"fillkey\"}> ({
    %0 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %1 = \"sea.alloca\"(%0) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %2 = \"sea.const\"() <{value = 0 : i65}> : () -> i65
    %3 = \"sea.const\"() <{value = 1 : i65}> : () -> i65
    %4 = \"sea.shadow.key\"(%1, %2) : (!sea.ptr<64>, i65) -> !sea.key<64>
    %5 = \"sea.shadow.key\"(%1, %3) : (!sea.ptr<64>, i65) -> !sea.key<64>
    %6 = \"sea.const\"() <{value = 0 : i32}> : () -> i32
    %7 = \"sea.mem.const\"(%6) <{shadow}> : (i32) -> !sea.mem<!sea.key<64>, i32>
    %8 = \"sea.mem.fill\"(%7, %4) <{data = dense<[7, -8, 9]> : tensor<3xi32>, inplace}> : (!sea.mem<!sea.key<64>, i32>, !sea.key<64>) -> !sea.mem<!sea.key<64>, i32>
    %9 = \"sea.load\"(%8, %5) : (!sea.mem<!sea.key<64>, i32>, !sea.key<64>) -> i64
    %10 = \"sea.load\"(%8, %4) : (!sea.mem<!sea.key<64>, i32>, !sea.key<64>) -> i32
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def fillKeyCore : Prog :=
  { slots := 11, blocks := #[
    { params := [], observe := [], body := [
      Instr.pure 0 (PureOp.const (Val.bv 64 8#64)) [] true "3:10",
      Instr.eff (some 1) (EffOp.alloca 1) [0] true "4:10",
      Instr.pure 2 (PureOp.const (Val.bv 65 0#65)) [] true "5:10",
      Instr.pure 3 (PureOp.const (Val.bv 65 1#65)) [] true "6:10",
      Instr.pure 4 (PureOp.shadowKey) [1, 2] true "7:10",
      Instr.pure 5 (PureOp.shadowKey) [1, 3] true "8:10",
      Instr.pure 6 (PureOp.const (Val.bv 32 0#32)) [] true "9:10",
      Instr.pure 7 (PureOp.kmemConst { keyIdx := true, cell := 32, keyed := false, shadow := true }) [6] false "10:10",
      Instr.eff (some 8) (EffOp.kmemFill { keyIdx := true, cell := 32, keyed := false, shadow := true } #[7, 4294967288, 9]) [7, 4] false "11:10",
      Instr.eff (some 9) (EffOp.kload { keyIdx := true, cell := 32, keyed := false, shadow := true } 2) [8, 5] true "12:10",
      Instr.eff (some 10) (EffOp.kload { keyIdx := true, cell := 32, keyed := false, shadow := true } 1) [8, 4] true "13:11"],
      term := Term.halt "14:5" }] }

#guard checked fillKeyText == some fillKeyCore

namespace GenFillKey

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : BitVec 64 := 8#64
  let v1 : Ptr ← Sea.alloca v0 1
  let v2 : BitVec 65 := 0#65
  let v3 : BitVec 65 := 1#65
  let v4 : Key ← Sea.shadowKey v1 v2
  let v5 : Key ← Sea.shadowKey v1 v3
  let v6 : BitVec 32 := 0#32
  let v7 : (KMem 32) := KMem.const v6
  let v8 : (KMem 32) ← Sea.kmemFill v7 (KAddr.key v4) (cellsOf 32 #[7, 4294967288, 9])
  let v9 : BitVec 64 ← Sea.kload 2 v8 (KAddr.key v5)
  let v10 : BitVec 32 ← Sea.kload 1 v8 (KAddr.key v4)
  pure ()

end GenFillKey

#guard_generated fillKeyText in GenFillKey

theorem fillKey_denote_gen : fillKeyCore.denote = GenFillKey.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf fillKeyCore Oracle.zero ==
  (#[
    "3:10 = 8",
    "4:10 = &stack.1[0]",
    "5:10 = 0",
    "6:10 = 1",
    "7:10 = 36893488147419103232",
    "8:10 = 36893488147419103233",
    "9:10 = 0",
    "12:10 = 42949672952",
    "13:11 = 7"],
  "14:5", "halted")


/-! ## `fillHex`

Data as `sea-opt` prints it beyond 100 elements, in MLIR's hex form (`dense<"0x80A5...">`, the raw little-endian storage): 120 bytes, 101 keyed `i16` cells (two bytes each), and a splat `dense<5> : tensor<128xi8>`. -/

def fillHexText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"fillhex\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %1 = \"sea.const\"() <{value = 128 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.mem.fill\"(%0, %2) <{data = dense<\"0x80A5CAEF14395E83A8CDF2173C6186ABD0F51A3F6489AED3F81D42678CB1D6FB20456A8FB4D9FE23486D92B7DC01264B7095BADF04294E7398BDE2072C51769BC0E50A2F54799EC3E80D32577CA1C6EB10355A7FA4C9EE13385D82A7CCF1163B6085AACFF4193E6388ADD2F71C41668BB0D5FA1F44698EB3\"> : tensor<120xi8>, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %4 = \"sea.const\"() <{value = 100 : i64}> : () -> i64
    %5 = \"sea.ptr.add\"(%2, %4) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %6 = \"sea.load\"(%3, %5) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i32
    %7 = \"sea.mem.nondet\"() <{name = \"k\", site = 2 : i64}> : () -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %8 = \"sea.mem.fill\"(%7, %2) <{data = dense<\"0x78ECA4EDD0EEFCEF28F154F280F3ACF4D8F504F730F85CF988FAB4FBE0FC0CFE38FF64009001BC02E803140540066C079808C409F00A1C0C480D740EA00FCC10F811241350147C15A816D41700192C1A581B841CB01DDC1E0820342160228C23B824E42510273C286829942AC02BEC2C182E442F70309C31C832F43320354C367837A438D039FC3A283C543D803EAC3FD840044230435C448845B446E0470C49384A644B904CBC4DE84E145040516C529853C454F0551C5748587459A05ACC5BF85C245E505F7C60A861\"> : tensor<101xi16>, inplace}> : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %9 = \"sea.load\"(%8, %5) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    %10 = \"sea.mem.fill\"(%3, %2) <{data = dense<5> : tensor<128xi8>, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %11 = \"sea.load\"(%10, %5) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i32
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def fillHexCore : Prog :=
  { slots := 12, blocks := #[
    { params := [], observe := [], body := [
      Instr.eff (some 0) (EffOp.memNondet 0) [] false "3:10",
      Instr.pure 1 (PureOp.const (Val.bv 64 128#64)) [] true "4:10",
      Instr.eff (some 2) (EffOp.alloca 1) [1] true "5:10",
      Instr.eff (some 3) (EffOp.memFill #[128, 165, 202, 239, 20, 57, 94, 131, 168, 205, 242, 23, 60, 97, 134, 171, 208, 245, 26, 63, 100, 137, 174, 211, 248, 29, 66, 103, 140, 177, 214, 251, 32, 69, 106, 143, 180, 217, 254, 35, 72, 109, 146, 183, 220, 1, 38, 75, 112, 149, 186, 223, 4, 41, 78, 115, 152, 189, 226, 7, 44, 81, 118, 155, 192, 229, 10, 47, 84, 121, 158, 195, 232, 13, 50, 87, 124, 161, 198, 235, 16, 53, 90, 127, 164, 201, 238, 19, 56, 93, 130, 167, 204, 241, 22, 59, 96, 133, 170, 207, 244, 25, 62, 99, 136, 173, 210, 247, 28, 65, 102, 139, 176, 213, 250, 31, 68, 105, 142, 179] false) [0, 2] false "6:10",
      Instr.pure 4 (PureOp.const (Val.bv 64 100#64)) [] true "7:10",
      Instr.pure 5 (PureOp.ptrAdd) [2, 4] true "8:10",
      Instr.eff (some 6) (EffOp.load 4) [3, 5] true "9:10",
      Instr.eff (some 7) (EffOp.kmemNondet { keyIdx := false, cell := 16, keyed := true, shadow := false } 2 none) [] false "10:10",
      Instr.eff (some 8) (EffOp.kmemFill { keyIdx := false, cell := 16, keyed := true, shadow := false } #[60536, 60836, 61136, 61436, 61736, 62036, 62336, 62636, 62936, 63236, 63536, 63836, 64136, 64436, 64736, 65036, 65336, 100, 400, 700, 1000, 1300, 1600, 1900, 2200, 2500, 2800, 3100, 3400, 3700, 4000, 4300, 4600, 4900, 5200, 5500, 5800, 6100, 6400, 6700, 7000, 7300, 7600, 7900, 8200, 8500, 8800, 9100, 9400, 9700, 10000, 10300, 10600, 10900, 11200, 11500, 11800, 12100, 12400, 12700, 13000, 13300, 13600, 13900, 14200, 14500, 14800, 15100, 15400, 15700, 16000, 16300, 16600, 16900, 17200, 17500, 17800, 18100, 18400, 18700, 19000, 19300, 19600, 19900, 20200, 20500, 20800, 21100, 21400, 21700, 22000, 22300, 22600, 22900, 23200, 23500, 23800, 24100, 24400, 24700, 25000]) [7, 2] false "11:10",
      Instr.eff (some 9) (EffOp.kload { keyIdx := false, cell := 16, keyed := true, shadow := false } 1) [8, 5] true "12:10",
      Instr.eff (some 10) (EffOp.memFill #[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] false) [3, 2] false "13:11",
      Instr.eff (some 11) (EffOp.load 4) [10, 5] true "14:11"],
      term := Term.halt "15:5" }] }

#guard checked fillHexText == some fillHexCore

namespace GenFillHex

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : Mem ← Sea.memNondet 0
  let v1 : BitVec 64 := 128#64
  let v2 : Ptr ← Sea.alloca v1 1
  let v3 : Mem ← Sea.memFill v0 v2 (cellsOf 8 #[128, 165, 202, 239, 20, 57, 94, 131, 168, 205, 242, 23, 60, 97, 134, 171, 208, 245, 26, 63, 100, 137, 174, 211, 248, 29, 66, 103, 140, 177, 214, 251, 32, 69, 106, 143, 180, 217, 254, 35, 72, 109, 146, 183, 220, 1, 38, 75, 112, 149, 186, 223, 4, 41, 78, 115, 152, 189, 226, 7, 44, 81, 118, 155, 192, 229, 10, 47, 84, 121, 158, 195, 232, 13, 50, 87, 124, 161, 198, 235, 16, 53, 90, 127, 164, 201, 238, 19, 56, 93, 130, 167, 204, 241, 22, 59, 96, 133, 170, 207, 244, 25, 62, 99, 136, 173, 210, 247, 28, 65, 102, 139, 176, 213, 250, 31, 68, 105, 142, 179])
  let v4 : BitVec 64 := 100#64
  let v5 : Ptr := v2.add v4
  let v6 : BitVec 32 ← Sea.load 4 v3 v5
  let v7 : (KMem 16) ← Sea.kmemNondet 16 2
  let v8 : (KMem 16) ← Sea.kmemFill v7 (KAddr.data v2) (cellsOf 16 #[60536, 60836, 61136, 61436, 61736, 62036, 62336, 62636, 62936, 63236, 63536, 63836, 64136, 64436, 64736, 65036, 65336, 100, 400, 700, 1000, 1300, 1600, 1900, 2200, 2500, 2800, 3100, 3400, 3700, 4000, 4300, 4600, 4900, 5200, 5500, 5800, 6100, 6400, 6700, 7000, 7300, 7600, 7900, 8200, 8500, 8800, 9100, 9400, 9700, 10000, 10300, 10600, 10900, 11200, 11500, 11800, 12100, 12400, 12700, 13000, 13300, 13600, 13900, 14200, 14500, 14800, 15100, 15400, 15700, 16000, 16300, 16600, 16900, 17200, 17500, 17800, 18100, 18400, 18700, 19000, 19300, 19600, 19900, 20200, 20500, 20800, 21100, 21400, 21700, 22000, 22300, 22600, 22900, 23200, 23500, 23800, 24100, 24400, 24700, 25000])
  let v9 : BitVec 16 ← Sea.kload 1 v8 (KAddr.data v5)
  let v10 : Mem ← Sea.memFill v3 v2 (cellsOf 8 (Array.replicate 128 5))
  let v11 : BitVec 32 ← Sea.load 4 v10 v5
  pure ()

end GenFillHex

#guard_generated fillHexText in GenFillHex

theorem fillHex_denote_gen : fillHexCore.denote = GenFillHex.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf fillHexCore Oracle.zero ==
  (#[
    "4:10 = 128",
    "5:10 = &stack.1[0]",
    "7:10 = 100",
    "8:10 = &stack.1[100]",
    "9:10 = 1665014260",
    "12:10 = 25000",
    "14:11 = 84215045"],
  "15:5", "halted")


/-! ## `nullIn`

A shadow memory read at the null pointer: `sea.memhavoc` at `null` (a key like any other in a shadow memory) gives the input cells `2@null+0` and `2@null+1`, which an input file names by sea-run's name of the null object, `null`. -/

def nullInText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"nullin\"}> ({
    %0 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %1 = \"sea.mem.const\"(%0) <{shadow}> : (i8) -> !sea.mem<!sea.ptr<64>, i8>
    %2 = \"sea.ptr.null\"() : () -> !sea.ptr<64>
    %3 = \"sea.const\"() <{value = 2 : i64}> : () -> i64
    %4 = \"sea.memhavoc\"(%1, %2, %3) <{inplace, site = 2 : i64}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %5 = \"sea.load\"(%4, %2) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i16
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def nullInCore : Prog :=
  { slots := 6, blocks := #[
    { params := [], observe := [], body := [
      Instr.pure 0 (PureOp.const (Val.bv 8 0#8)) [] true "3:10",
      Instr.pure 1 (PureOp.kmemConst { keyIdx := false, cell := 8, keyed := false, shadow := true }) [0] false "4:10",
      Instr.pure 2 (PureOp.ptrNull) [] true "5:10",
      Instr.pure 3 (PureOp.const (Val.bv 64 2#64)) [] true "6:10",
      Instr.eff (some 4) (EffOp.kmemhavoc { keyIdx := false, cell := 8, keyed := false, shadow := true } 2 none) [1, 2, 3] false "7:10",
      Instr.eff (some 5) (EffOp.kload { keyIdx := false, cell := 8, keyed := false, shadow := true } 2) [4, 2] true "8:10"],
      term := Term.halt "9:5" }] }

#guard checked nullInText == some nullInCore

namespace GenNullIn

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : BitVec 8 := 0#8
  let v1 : (KMem 8) := KMem.const v0
  let v2 : Ptr := Ptr.null
  let v3 : BitVec 64 := 2#64
  let v4 : (KMem 8) ← Sea.kmemhavoc 2 v1 (KAddr.shadow v2) v3.toNat
  let v5 : BitVec 16 ← Sea.kload 2 v4 (KAddr.shadow v2)
  pure ()

end GenNullIn

#guard_generated nullInText in GenNullIn

theorem nullIn_denote_gen : nullInCore.denote = GenNullIn.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf nullInCore Oracle.zero ==
  (#[
    "3:10 = 0",
    "5:10 = null",
    "6:10 = 2",
    "8:10 = 0"],
  "9:5", "halted")

-- sea-run --missing=zero --trace --input-file=F
#guard traceOf nullInCore (oracleOf "2@null+0=5\n2@null+1=7\n") ==
  (#[
    "3:10 = 0",
    "5:10 = null",
    "6:10 = 2",
    "8:10 = 1797"],
  "9:5", "halted")



/-! ## The cell limit

sea-run stops a fill of more than `maxMemOpCells = 2^20` cells with a
`limit` error ("fill of N cells exceeds the interpreter limit",
I:1906-1911 at 067e18ac) before it checks any cell. A fill of `2^20`
cells runs (`fillmax`: the load straddles its end); one of `2^20 + 1`
cells is `limit` though its cells are out of bounds (`fillover`) or
through null (`fillKeyedOver`). A fill of more than `maxDenseElems`
cells, whose data sea-bed does not read (`Attr.denseLarge`), is
`EffOp.fillOver` (`Sea.fillOver`), `limit` too, on the data byte memory
(a splat) and on a keyed memory (MLIR's hex form). -/

#guard Guard.memFill .empty Ptr.null (2 ^ 20 + 1) matches .error .limit
#guard Guard.memFill .empty Ptr.null (2 ^ 20) matches .error (.memError .null)
#guard KGuard.fill .empty (.data Ptr.null) (2 ^ 20 + 1) matches .error .limit
#guard KGuard.fill .empty (.data Ptr.null) (2 ^ 20) matches .error (.memError .null)

/-- A fill of `cells` cells of 7 (a splat) at an object of `size` bytes,
then an `i16` load at offset `2^20 - 1`. -/
def fillLimitText (name size cells : String) : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"" ++ name ++ "\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %1 = \"sea.const\"() <{value = " ++ size ++ " : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.mem.fill\"(%0, %2) <{data = dense<7> : tensor<" ++ cells ++ "xi8>, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %4 = \"sea.const\"() <{value = 1048575 : i64}> : () -> i64
    %5 = \"sea.ptr.add\"(%2, %4) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %6 = \"sea.load\"(%3, %5) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i16
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def fillKeyedOverText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"fillkeyedover\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %1 = \"sea.ptr.null\"() : () -> !sea.ptr<64>
    %2 = \"sea.mem.fill\"(%0, %1) <{data = dense<-1> : tensor<1048577xi16>, inplace}> : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def fillLargeKeyedText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"filllargekeyed\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %1 = \"sea.ptr.null\"() : () -> !sea.ptr<64>
    %2 = \"sea.mem.fill\"(%0, %1) <{data = dense<\"0x0100\"> : tensor<16777217xi16>, inplace}> : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-- The value lines, the end location and the outcome (`none` for a
halt) of the run of `text` on the all-zero oracle, if it is checked. -/
def limitRun (text : String) : Option (Array String × String × Option Outcome) :=
  (checked text).map fun p =>
    let (r, l) := p.runTr Oracle.zero .empty {}
    (l.values, l.last, match r with | .ok _ => none | .error e => some e)

def fillLargeCore : Prog :=
  { slots := 7, blocks := #[
    { params := [], observe := [], body := [
      Instr.eff (some 0) (EffOp.memNondet 0) [] false "3:10",
      Instr.pure 1 (PureOp.const (Val.bv 64 8#64)) [] true "4:10",
      Instr.eff (some 2) (EffOp.alloca 1) [1] true "5:10",
      Instr.eff (some 3) (EffOp.fillOver none 16777217) [0, 2] false "6:10",
      Instr.pure 4 (PureOp.const (Val.bv 64 1048575#64)) [] true "7:10",
      Instr.pure 5 (PureOp.ptrAdd) [2, 4] true "8:10",
      Instr.eff (some 6) (EffOp.load 2) [3, 5] true "9:10"],
      term := Term.halt "10:5" }] }

#guard checked (fillLimitText "filllarge" "8" "16777217") == some fillLargeCore

namespace GenFillLarge

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : Mem ← Sea.memNondet 0
  let v1 : BitVec 64 := 8#64
  let v2 : Ptr ← Sea.alloca v1 1
  let v3 : Mem ← Sea.fillOver v0 16777217
  let v4 : BitVec 64 := 1048575#64
  let v5 : Ptr := v2.add v4
  let v6 : BitVec 16 ← Sea.load 2 v3 v5
  pure ()

end GenFillLarge

#guard_generated (fillLimitText "filllarge" "8" "16777217") in GenFillLarge

theorem fillLarge_denote_gen : fillLargeCore.denote = GenFillLarge.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace: halted (the load is cell 2^20 - 1 of the
-- fill, 7, and the input cell after it, 0)
#guard limitRun (fillLimitText "fillmax" "1048577" "1048576") ==
  some (#["4:10 = 1048577", "5:10 = &stack.1[0]", "7:10 = 1048575",
    "8:10 = &stack.1[1048575]", "9:10 = 7"], "10:5", none)

-- sea-run: error (fill of 1048577 cells exceeds the interpreter limit) at 6:10
#guard limitRun (fillLimitText "fillover" "8" "1048577") ==
  some (#["4:10 = 8", "5:10 = &stack.1[0]"], "6:10", some .limit)

-- sea-run: error (fill of 16777217 cells exceeds the interpreter limit) at 6:10
#guard limitRun (fillLimitText "filllarge" "8" "16777217") ==
  some (#["4:10 = 8", "5:10 = &stack.1[0]"], "6:10", some .limit)

-- sea-run: error (fill of 1048577 cells exceeds the interpreter limit) at 5:10;
-- with 1048576 cells: error (memory access through the null pointer)
#guard limitRun fillKeyedOverText == some (#["4:10 = null"], "5:10", some .limit)
#guard limitRun (fillKeyedOverText.replace "1048577" "1048576") ==
  some (#["4:10 = null"], "5:10", some (.memError .null))

-- sea-run: error (fill of 16777217 cells exceeds the interpreter limit) at 5:10
#guard limitRun fillLargeKeyedText == some (#["4:10 = null"], "5:10", some .limit)

-- a hex string of more than `maxDenseElems` elements: the bytes of one element
-- (a splat) or of all of them, valid digits only
#guard (checked fillLargeKeyedText).isSome
#guard (checked (fillLargeKeyedText.replace "0x0100" "0x01")).isNone
#guard (checked (fillLargeKeyedText.replace "0x0100" "0x01000")).isNone
#guard (checked (fillLargeKeyedText.replace "0x0100" "0x01zz")).isNone

-- the forms of the fills sea-bed does not read the data of
#guard ((checked (fillLimitText "filllarge" "8" "16777217")).map (·.blocks[0]!.body)).any
  fun b => b.any fun | .eff _ (.fillOver none 16777217) _ _ _ => true | _ => false
#guard ((checked fillLargeKeyedText).map (·.blocks[0]!.body)).any
  fun b => b.any fun | .eff _ (.fillOver (some f) 16777217) _ _ _ => f.cell == 16 | _ => false
#guard (genOf (fillLimitText "filllarge" "8" "16777217")).any
  (·.contains "let v3 : Mem ← Sea.fillOver v0 16777217")
#guard (genOf fillLargeKeyedText).any (·.contains "let v2 : (KMem 16) ← Sea.fillOver v0 16777217")
#guard ((checked fillLargeKeyedText).map Cert.Check.progExpr).any (· matches .error _)
#guard ((checked (fillLimitText "filllarge" "8" "16777217")).bind printRefusal).any
  (·.endsWith "sea.mem.fill (the passive printer does not cover it yet)")

/-! ## Refusals

A fill without `inplace` is accepted: `inplace` only promises that the
old memory is dead, so the fill is the same (sea-run, which runs memory
in place only, refuses it; `SeaBed.Tests.MemValue` reads the old memory
after such a fill). The checker and the generator refuse, with the same
problem: data that sea-mlir's verifier refuses (cells of another type, a
rank other than 1, no cell) or that sea-bed does not read (not a dense
integer attribute), a tracked fill of a keyed memory (tracking is not
modelled there), and a fill of a word layout. -/

def noInplaceText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"noInplace\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %1 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.mem.fill\"(%0, %2) <{data = dense<[1, 2]> : tensor<2xi8>}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def wrongCellText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"wrongCell\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %1 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.mem.fill\"(%0, %2) <{data = dense<[1, 2]> : tensor<2xi16>, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def rank2Text : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"rank2\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %1 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.mem.fill\"(%0, %2) <{data = dense<[[1, 2], [3, 4]]> : tensor<2x2xi8>, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def emptyText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"empty\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %1 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.mem.fill\"(%0, %2) <{data = dense<[]> : tensor<0xi8>, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def floatDataText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"floatData\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %1 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.mem.fill\"(%0, %2) <{data = dense<[1.0]> : tensor<1xf32>, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def keyedTrackedText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"keyedTracked\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %1 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.mem.fill\"(%0, %2) <{data = dense<[1, 2]> : tensor<2xi16>, inplace, tracked}> : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def alignedText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"aligned\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i32, aligned>
    %1 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.mem.fill\"(%0, %2) <{data = dense<[1, 2]> : tensor<2xi32>, inplace}> : (!sea.mem<!sea.ptr<64>, i32, aligned>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i32, aligned>
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-- A fill of the data byte memory with the attribute `data = dense<body> : tensor<shape>`. -/
def denseText (body shape : String) (cell : String := "i8") : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"dense\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, " ++ cell ++ ">
    %1 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.mem.fill\"(%0, %2) <{data = dense<" ++ body ++ "> : tensor<" ++ shape ++ ">, inplace}> : (!sea.mem<!sea.ptr<64>, " ++ cell ++ ">, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, " ++ cell ++ ">
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-- The cells of the fill in `text`, as the checker reads them. -/
def fillCells (text : String) : Option (Array Nat) :=
  match checked text with
  | some p => p.blocks.toList.flatMap (·.body) |>.findSome? fun
    | Instr.eff _ (EffOp.memFill d _) _ _ _ => some d
    | Instr.eff _ (EffOp.kmemFill _ d) _ _ _ => some d
    | _ => none
  | none => none

-- sea-opt's rule: the shape of the list is the tensor's, and an element
-- of `iN` is in `-2^(N-1) .. 2^N - 1`
#guard fillCells (denseText "[1, 2]" "2xi8") == some #[1, 2]
#guard fillCells (denseText "[-128, 255]" "2xi8") == some #[128, 255]
#guard fillCells (denseText "[-1, 65535]" "2xi16" "i16, keyed") == some #[65535, 65535]
#guard fillCells (denseText "255" "2xi8") == some #[255, 255]
#guard fillCells (denseText "[[1, 2]]" "2xi8") == none
#guard fillCells (denseText "[[1], [2]]" "2xi8") == none
#guard fillCells (denseText "[1, 2, 3]" "2xi8") == none
#guard fillCells (denseText "[1]" "2xi8") == none
#guard fillCells (denseText "[1, [2]]" "2xi8") == none
#guard fillCells (denseText "[256]" "1xi8") == none
#guard fillCells (denseText "[1, -129]" "2xi8") == none
#guard fillCells (denseText "256" "2xi8") == none
#guard fillCells (denseText "-129" "2xi8") == none
#guard fillCells (denseText "65536" "1xi16" "i16, keyed") == none
#guard refused (denseText "[256]" "1xi8") "sea.mem.fill without data sea-bed reads (a dense integer attribute)"
-- beyond `maxDenseElems` cells, the shape and the splat are still checked
#guard refused (denseText "[1]" "16777217xi8") "sea.mem.fill without data sea-bed reads"
#guard refused (denseText "256" "16777217xi8") "sea.mem.fill without data sea-bed reads"
#guard refused (denseText "1" "16777217x1xi8") "sea.mem.fill: data must be a 1-D list of cells, got rank 2"

#guard (checked noInplaceText).isSome && (genOf noInplaceText).isSome
#guard checked noInplaceText ==
  checked (noInplaceText.replace "tensor<2xi8>}>" "tensor<2xi8>, inplace}>")
#guard refused wrongCellText "sea.mem.fill: data cells i16 are not the memory's cells i8"
#guard refused rank2Text "sea.mem.fill: data must be a 1-D list of cells, got rank 2"
#guard refused emptyText "sea.mem.fill: data must have at least one cell"
#guard refused floatDataText "sea.mem.fill without data sea-bed reads"
#guard refused keyedTrackedText "sea.mem.fill tracked on a keyed, shadow or key-indexed memory"
#guard refused alignedText "value %0 of unsupported type !sea.mem<!sea.ptr<64>, i32, aligned>"

/-! ## Certificates and the passive printer

Neither covers `sea.mem.fill` yet, and both say so; the passive form
itself covers it (`passivize_sound` has no hypothesis on the ops). -/

#guard (Cert.Check.progExpr fillNullCore) matches .error _
#guard (printRefusal fillNullCore).any (·.endsWith "sea.mem.fill (the passive printer does not cover it yet)")

/-- error: sea_cert: not covered: sea.mem.fill -/
#guard_msgs in
sea_cert_prog SeaBed.Tests.MemFill.FillNullCert fillNullCore

/-! ## Reading a fill

The read-over-write lemmas of `SeaBed.Shallow.MemFill`, on constant
data: a read inside a fill is its cells, little-endian; a read of
another object or of a disjoint range is the old contents. -/

example (m : Mem) (p : Ptr) :
    (m.fillCells p (cellsOf 8 #[1, 2, 3, 4])).readBytes (p.add 1) 2 = 0x0302#16 := by
  rw [Mem.readBytes_fillCells_inside m p (p.add 1) _ 1 2 rfl (by simp) (by simp [cellsOf])
    (by simp [cellsOf])]
  simp [cellsOf, cellsLE]

example (m : Mem) (p q : Ptr) (h : q.obj ≠ p.obj) :
    (m.fillCells p (cellsOf 8 #[1, 2, 3, 4])).readBytes q 8 = m.readBytes q 8 :=
  Mem.readBytes_fillCells_of_obj_ne m p q _ 8 h

example (m : KMem 16) (o : ObjId) :
    (m.writeCells o 5 (cellsOf 16 #[65535, 2, 3])).read o (5 + 1) 2 = 0x00030002#32 := by
  rw [KMem.read_writeCells_inside m o 5 _ 1 2 (by simp [cellsOf])]
  simp [cellsOf, cellsLE]

end SeaBed.Tests.MemFill
