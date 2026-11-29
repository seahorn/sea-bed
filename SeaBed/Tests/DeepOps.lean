-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Parse
import SeaBed.Deep.Check
import SeaBed.Deep.Inputs
import SeaBed.Deep.KernelRfl
import SeaBed.Deep.GenGuard

/-!
# Every op the checker decodes, against the generator and sea-run

Five small programs that together use every op `SeaBed.Deep.Check`
decodes, in every form: the bit-vector ops and their `i1` forms, the
overflow tests, all `sea.icmp` predicates (also on `i1`), `sea.select`
of `i1`, integers and pointers, the casts, `sea.bswap`, `sea.fshl`,
`sea.fshr`, `sea.ctpop`, `sea.concat`, `sea.extract`, the pointer ops
(`sea.ptr.index` with strides and a negative narrow index, `sea.ptr.cmp`
equality and order), the allocations, `sea.global` and `sea.func_addr`,
loads and stores of integers and pointers, `sea.memset`,
`sea.memmove` and `sea.memhavoc` with and without `tracked`,
`sea.mem.is_modified` and `sea.mem.reset_modified`, the nondet ops, and
every way a run ends. Each is in MLIR's generic form, as `sea-opt
--sea-apply-tracking --mlir-print-op-generic` prints it.

What is not covered, and so rests on `kernel_rfl` alone or on nothing:
ordered `sea.ptr.cmp` is run only where it fails on two objects, so its
value is never used; sizes and offsets are all `i64`, so the narrow and
`i1` paths of `getU64` and its `setWidth 64` path are not exercised; the
inputs of the `i1` truncation do not tell the low bit from the high bit,
so that case relies on `kernel_rfl`.

A value that no later op uses is not part of the meaning of a program,
and the kernel drops it when it unfolds `core.denote = bb0`: an op
whose result is unused would agree with any other op there. So the
first four programs end with ops that use every result: an `xor` chain
per width with `sea.assert` of `chain == chain`, and each pointer
compared with itself into the `i1` chain. They do not change the runs.

For each program:

1. its core (`Prog`), checked to be what the parser and checker give;
2. the defs `sea-bed-gen` writes for it, checked by `#guard_generated`
   to be the generator's output;
3. `core.denote = bb0` by `kernel_rfl`: the denotation's table of ops
   (`PureOp.eval`, `EffOp.denote`) agrees with the generator's
   (`opStmt`) on every op here;
4. the evaluator's traced runs (`Prog.runTr`) on the all-zero oracle and
   on input files: the value lines, the end location and the status,
   each copied from `sea-run --missing=zero --trace` on the same text
   and inputs (sea-run prints `"<file>":L:C`, here `L:C`).

To update this file after a change: `#guard_generated` prints the
generator's text when it fails; `#eval checked <name>Text` prints the
core; the traces come from `sea-run --missing=zero --trace
[--input-file=F]` on the program text with `\"` unescaped.

The programs are kept small: the kernel's check of step 3 grows faster
than the program (docs/Details.md, "The deep embedding").
-/

-- the generated defs bind values they do not use
set_option linter.unusedVariables false

namespace SeaBed.Tests.DeepOps

open SeaBed SeaBed.Deep Std.WP Lean.Order

/-- The program of a module text, resolved and checked. -/
def checked (text : String) : Option Prog :=
  match parsePrograms text with
  | .ok #[p] => (checkProgram p).prog
  | _ => none

/-- The oracle of a sea-run input file. -/
def oracleOf (text : String) : Oracle :=
  match Inputs.parse text with
  | .ok i => Oracle.ofInputs i
  | .error _ => Oracle.zero

/-- The value lines, the end location and the sea-run status word of a
traced run. -/
def traceOf (p : Prog) (o : Oracle) : Array String × String × String :=
  let (r, l) := p.runTr o .empty {}
  (l.values, l.last, match r with | .ok _ => "halted" | .error e => e.seaRunStatus)

/-! ## `ints` -/

def intsText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"ints\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"a\", site = 0 : i64}> : () -> i8
    %1 = \"sea.nondet\"() <{callee = \"b\", site = 1 : i64}> : () -> i8
    %2 = \"sea.nondet\"() <{callee = \"c\", site = 2 : i64}> : () -> i1
    %3 = \"sea.nondet\"() <{callee = \"d\", site = 3 : i64}> : () -> i1
    %4 = \"sea.add\"(%0, %1) : (i8, i8) -> i8
    %5 = \"sea.sub\"(%0, %1) : (i8, i8) -> i8
    %6 = \"sea.mul\"(%0, %1) : (i8, i8) -> i8
    %7 = \"sea.and\"(%0, %1) : (i8, i8) -> i8
    %8 = \"sea.or\"(%0, %1) : (i8, i8) -> i8
    %9 = \"sea.xor\"(%0, %1) : (i8, i8) -> i8
    %10 = \"sea.shl\"(%0, %1) : (i8, i8) -> i8
    %11 = \"sea.lshr\"(%0, %1) : (i8, i8) -> i8
    %12 = \"sea.ashr\"(%0, %1) : (i8, i8) -> i8
    %13 = \"sea.urem\"(%0, %1) : (i8, i8) -> i8
    %14 = \"sea.udiv\"(%0, %1) : (i8, i8) -> i8
    %15 = \"sea.sdiv\"(%0, %1) : (i8, i8) -> i8
    %16 = \"sea.srem\"(%0, %1) : (i8, i8) -> i8
    %17 = \"sea.umin\"(%0, %1) : (i8, i8) -> i8
    %18 = \"sea.umax\"(%0, %1) : (i8, i8) -> i8
    %19 = \"sea.smin\"(%0, %1) : (i8, i8) -> i8
    %20 = \"sea.smax\"(%0, %1) : (i8, i8) -> i8
    %21 = \"sea.add\"(%2, %3) : (i1, i1) -> i1
    %22 = \"sea.sub\"(%2, %3) : (i1, i1) -> i1
    %23 = \"sea.mul\"(%2, %3) : (i1, i1) -> i1
    %24 = \"sea.and\"(%2, %3) : (i1, i1) -> i1
    %25 = \"sea.or\"(%2, %3) : (i1, i1) -> i1
    %26 = \"sea.xor\"(%2, %3) : (i1, i1) -> i1
    %27 = \"sea.uaddo\"(%0, %1) : (i8, i8) -> i1
    %28 = \"sea.saddo\"(%0, %1) : (i8, i8) -> i1
    %29 = \"sea.usubo\"(%0, %1) : (i8, i8) -> i1
    %30 = \"sea.ssubo\"(%0, %1) : (i8, i8) -> i1
    %31 = \"sea.umulo\"(%0, %1) : (i8, i8) -> i1
    %32 = \"sea.smulo\"(%0, %1) : (i8, i8) -> i1
    %33 = \"sea.xor\"(%4, %5) : (i8, i8) -> i8
    %34 = \"sea.xor\"(%33, %6) : (i8, i8) -> i8
    %35 = \"sea.xor\"(%34, %7) : (i8, i8) -> i8
    %36 = \"sea.xor\"(%35, %8) : (i8, i8) -> i8
    %37 = \"sea.xor\"(%36, %9) : (i8, i8) -> i8
    %38 = \"sea.xor\"(%37, %10) : (i8, i8) -> i8
    %39 = \"sea.xor\"(%38, %11) : (i8, i8) -> i8
    %40 = \"sea.xor\"(%39, %12) : (i8, i8) -> i8
    %41 = \"sea.xor\"(%40, %13) : (i8, i8) -> i8
    %42 = \"sea.xor\"(%41, %14) : (i8, i8) -> i8
    %43 = \"sea.xor\"(%42, %15) : (i8, i8) -> i8
    %44 = \"sea.xor\"(%43, %16) : (i8, i8) -> i8
    %45 = \"sea.xor\"(%44, %17) : (i8, i8) -> i8
    %46 = \"sea.xor\"(%45, %18) : (i8, i8) -> i8
    %47 = \"sea.xor\"(%46, %19) : (i8, i8) -> i8
    %48 = \"sea.xor\"(%47, %20) : (i8, i8) -> i8
    %49 = \"sea.icmp\"(%48, %48) <{predicate = 0 : i64}> : (i8, i8) -> i1
    %50 = \"sea.xor\"(%21, %22) : (i1, i1) -> i1
    %51 = \"sea.xor\"(%50, %23) : (i1, i1) -> i1
    %52 = \"sea.xor\"(%51, %24) : (i1, i1) -> i1
    %53 = \"sea.xor\"(%52, %25) : (i1, i1) -> i1
    %54 = \"sea.xor\"(%53, %26) : (i1, i1) -> i1
    %55 = \"sea.xor\"(%54, %27) : (i1, i1) -> i1
    %56 = \"sea.xor\"(%55, %28) : (i1, i1) -> i1
    %57 = \"sea.xor\"(%56, %29) : (i1, i1) -> i1
    %58 = \"sea.xor\"(%57, %30) : (i1, i1) -> i1
    %59 = \"sea.xor\"(%58, %31) : (i1, i1) -> i1
    %60 = \"sea.xor\"(%59, %32) : (i1, i1) -> i1
    %61 = \"sea.icmp\"(%60, %60) <{predicate = 0 : i64}> : (i1, i1) -> i1
    \"sea.assert\"(%49) : (i1) -> ()
    \"sea.assert\"(%61) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()

"

def intsCore : Prog :=
  { slots := 62, blocks := #[
    { params := [], observe := [], body := [
      Instr.eff (some 0) (EffOp.nondet 8 0) [] true "3:10",
      Instr.eff (some 1) (EffOp.nondet 8 1) [] true "4:10",
      Instr.eff (some 2) (EffOp.nondetBool 2) [] true "5:10",
      Instr.eff (some 3) (EffOp.nondetBool 3) [] true "6:10",
      Instr.pure 4 (PureOp.bin BinK.add 8) [0, 1] true "7:10",
      Instr.pure 5 (PureOp.bin BinK.sub 8) [0, 1] true "8:10",
      Instr.pure 6 (PureOp.bin BinK.mul 8) [0, 1] true "9:10",
      Instr.pure 7 (PureOp.bin BinK.and 8) [0, 1] true "10:10",
      Instr.pure 8 (PureOp.bin BinK.or 8) [0, 1] true "11:10",
      Instr.pure 9 (PureOp.bin BinK.xor 8) [0, 1] true "12:10",
      Instr.pure 10 (PureOp.bin BinK.shl 8) [0, 1] true "13:11",
      Instr.pure 11 (PureOp.bin BinK.lshr 8) [0, 1] true "14:11",
      Instr.pure 12 (PureOp.bin BinK.ashr 8) [0, 1] true "15:11",
      Instr.pure 13 (PureOp.bin BinK.urem 8) [0, 1] true "16:11",
      Instr.pure 14 (PureOp.bin BinK.udiv 8) [0, 1] true "17:11",
      Instr.pure 15 (PureOp.bin BinK.sdiv 8) [0, 1] true "18:11",
      Instr.pure 16 (PureOp.bin BinK.srem 8) [0, 1] true "19:11",
      Instr.pure 17 (PureOp.bin BinK.umin 8) [0, 1] true "20:11",
      Instr.pure 18 (PureOp.bin BinK.umax 8) [0, 1] true "21:11",
      Instr.pure 19 (PureOp.bin BinK.smin 8) [0, 1] true "22:11",
      Instr.pure 20 (PureOp.bin BinK.smax 8) [0, 1] true "23:11",
      Instr.pure 21 (PureOp.boolBin BoolK.xor) [2, 3] true "24:11",
      Instr.pure 22 (PureOp.boolBin BoolK.xor) [2, 3] true "25:11",
      Instr.pure 23 (PureOp.boolBin BoolK.and) [2, 3] true "26:11",
      Instr.pure 24 (PureOp.boolBin BoolK.and) [2, 3] true "27:11",
      Instr.pure 25 (PureOp.boolBin BoolK.or) [2, 3] true "28:11",
      Instr.pure 26 (PureOp.boolBin BoolK.xor) [2, 3] true "29:11",
      Instr.pure 27 (PureOp.ovf OvfK.uadd 8) [0, 1] true "30:11",
      Instr.pure 28 (PureOp.ovf OvfK.sadd 8) [0, 1] true "31:11",
      Instr.pure 29 (PureOp.ovf OvfK.usub 8) [0, 1] true "32:11",
      Instr.pure 30 (PureOp.ovf OvfK.ssub 8) [0, 1] true "33:11",
      Instr.pure 31 (PureOp.ovf OvfK.umul 8) [0, 1] true "34:11",
      Instr.pure 32 (PureOp.ovf OvfK.smul 8) [0, 1] true "35:11",
      Instr.pure 33 (PureOp.bin BinK.xor 8) [4, 5] true "36:11",
      Instr.pure 34 (PureOp.bin BinK.xor 8) [33, 6] true "37:11",
      Instr.pure 35 (PureOp.bin BinK.xor 8) [34, 7] true "38:11",
      Instr.pure 36 (PureOp.bin BinK.xor 8) [35, 8] true "39:11",
      Instr.pure 37 (PureOp.bin BinK.xor 8) [36, 9] true "40:11",
      Instr.pure 38 (PureOp.bin BinK.xor 8) [37, 10] true "41:11",
      Instr.pure 39 (PureOp.bin BinK.xor 8) [38, 11] true "42:11",
      Instr.pure 40 (PureOp.bin BinK.xor 8) [39, 12] true "43:11",
      Instr.pure 41 (PureOp.bin BinK.xor 8) [40, 13] true "44:11",
      Instr.pure 42 (PureOp.bin BinK.xor 8) [41, 14] true "45:11",
      Instr.pure 43 (PureOp.bin BinK.xor 8) [42, 15] true "46:11",
      Instr.pure 44 (PureOp.bin BinK.xor 8) [43, 16] true "47:11",
      Instr.pure 45 (PureOp.bin BinK.xor 8) [44, 17] true "48:11",
      Instr.pure 46 (PureOp.bin BinK.xor 8) [45, 18] true "49:11",
      Instr.pure 47 (PureOp.bin BinK.xor 8) [46, 19] true "50:11",
      Instr.pure 48 (PureOp.bin BinK.xor 8) [47, 20] true "51:11",
      Instr.pure 49 (PureOp.icmp Sea.Pred.eq 8) [48, 48] true "52:11",
      Instr.pure 50 (PureOp.boolBin BoolK.xor) [21, 22] true "53:11",
      Instr.pure 51 (PureOp.boolBin BoolK.xor) [50, 23] true "54:11",
      Instr.pure 52 (PureOp.boolBin BoolK.xor) [51, 24] true "55:11",
      Instr.pure 53 (PureOp.boolBin BoolK.xor) [52, 25] true "56:11",
      Instr.pure 54 (PureOp.boolBin BoolK.xor) [53, 26] true "57:11",
      Instr.pure 55 (PureOp.boolBin BoolK.xor) [54, 27] true "58:11",
      Instr.pure 56 (PureOp.boolBin BoolK.xor) [55, 28] true "59:11",
      Instr.pure 57 (PureOp.boolBin BoolK.xor) [56, 29] true "60:11",
      Instr.pure 58 (PureOp.boolBin BoolK.xor) [57, 30] true "61:11",
      Instr.pure 59 (PureOp.boolBin BoolK.xor) [58, 31] true "62:11",
      Instr.pure 60 (PureOp.boolBin BoolK.xor) [59, 32] true "63:11",
      Instr.pure 61 (PureOp.boolCmp false) [60, 60] true "64:11",
      Instr.eff none (EffOp.check 0) [49] false "65:5",
      Instr.eff none (EffOp.check 1) [61] false "66:5"],
      term := Term.halt "67:5" }] }

#guard checked intsText == some intsCore

namespace GenInts

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : BitVec 8 ← Sea.nondet 8 0
  let v1 : BitVec 8 ← Sea.nondet 8 1
  let v2 : Bool ← Sea.nondetBool 2
  let v3 : Bool ← Sea.nondetBool 3
  let v4 : BitVec 8 := v0 + v1
  let v5 : BitVec 8 := v0 - v1
  let v6 : BitVec 8 := v0 * v1
  let v7 : BitVec 8 := v0 &&& v1
  let v8 : BitVec 8 := v0 ||| v1
  let v9 : BitVec 8 := v0 ^^^ v1
  let v10 : BitVec 8 := v0 <<< v1
  let v11 : BitVec 8 := v0 >>> v1
  let v12 : BitVec 8 := BitVec.sshiftRight' v0 v1
  let v13 : BitVec 8 := v0 % v1
  let v14 : BitVec 8 := BitVec.smtUDiv v0 v1
  let v15 : BitVec 8 := BitVec.smtSDiv v0 v1
  let v16 : BitVec 8 := BitVec.srem v0 v1
  let v17 : BitVec 8 := Bv.umin v0 v1
  let v18 : BitVec 8 := Bv.umax v0 v1
  let v19 : BitVec 8 := Bv.smin v0 v1
  let v20 : BitVec 8 := Bv.smax v0 v1
  let v21 : Bool := v2 ^^ v3
  let v22 : Bool := v2 ^^ v3
  let v23 : Bool := v2 && v3
  let v24 : Bool := v2 && v3
  let v25 : Bool := v2 || v3
  let v26 : Bool := v2 ^^ v3
  let v27 : Bool := BitVec.uaddOverflow v0 v1
  let v28 : Bool := BitVec.saddOverflow v0 v1
  let v29 : Bool := BitVec.usubOverflow v0 v1
  let v30 : Bool := BitVec.ssubOverflow v0 v1
  let v31 : Bool := BitVec.umulOverflow v0 v1
  let v32 : Bool := BitVec.smulOverflow v0 v1
  let v33 : BitVec 8 := v4 ^^^ v5
  let v34 : BitVec 8 := v33 ^^^ v6
  let v35 : BitVec 8 := v34 ^^^ v7
  let v36 : BitVec 8 := v35 ^^^ v8
  let v37 : BitVec 8 := v36 ^^^ v9
  let v38 : BitVec 8 := v37 ^^^ v10
  let v39 : BitVec 8 := v38 ^^^ v11
  let v40 : BitVec 8 := v39 ^^^ v12
  let v41 : BitVec 8 := v40 ^^^ v13
  let v42 : BitVec 8 := v41 ^^^ v14
  let v43 : BitVec 8 := v42 ^^^ v15
  let v44 : BitVec 8 := v43 ^^^ v16
  let v45 : BitVec 8 := v44 ^^^ v17
  let v46 : BitVec 8 := v45 ^^^ v18
  let v47 : BitVec 8 := v46 ^^^ v19
  let v48 : BitVec 8 := v47 ^^^ v20
  let v49 : Bool := v48 == v48
  let v50 : Bool := v21 ^^ v22
  let v51 : Bool := v50 ^^ v23
  let v52 : Bool := v51 ^^ v24
  let v53 : Bool := v52 ^^ v25
  let v54 : Bool := v53 ^^ v26
  let v55 : Bool := v54 ^^ v27
  let v56 : Bool := v55 ^^ v28
  let v57 : Bool := v56 ^^ v29
  let v58 : Bool := v57 ^^ v30
  let v59 : Bool := v58 ^^ v31
  let v60 : Bool := v59 ^^ v32
  let v61 : Bool := v60 == v60
  Sea.check 0 v49
  Sea.check 1 v61
  pure ()

end GenInts

#guard_generated intsText in GenInts

set_option maxHeartbeats 20000 in
theorem ints_denote_gen : intsCore.denote = GenInts.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf intsCore Oracle.zero ==
  (#["3:10 = 0",
    "4:10 = 0",
    "5:10 = 0",
    "6:10 = 0",
    "7:10 = 0",
    "8:10 = 0",
    "9:10 = 0",
    "10:10 = 0",
    "11:10 = 0",
    "12:10 = 0",
    "13:11 = 0",
    "14:11 = 0",
    "15:11 = 0",
    "16:11 = 0",
    "17:11 = 255",
    "18:11 = 255",
    "19:11 = 0",
    "20:11 = 0",
    "21:11 = 0",
    "22:11 = 0",
    "23:11 = 0",
    "24:11 = 0",
    "25:11 = 0",
    "26:11 = 0",
    "27:11 = 0",
    "28:11 = 0",
    "29:11 = 0",
    "30:11 = 0",
    "31:11 = 0",
    "32:11 = 0",
    "33:11 = 0",
    "34:11 = 0",
    "35:11 = 0",
    "36:11 = 0",
    "37:11 = 0",
    "38:11 = 0",
    "39:11 = 0",
    "40:11 = 0",
    "41:11 = 0",
    "42:11 = 0",
    "43:11 = 0",
    "44:11 = 0",
    "45:11 = 255",
    "46:11 = 0",
    "47:11 = 0",
    "48:11 = 0",
    "49:11 = 0",
    "50:11 = 0",
    "51:11 = 0",
    "52:11 = 1",
    "53:11 = 0",
    "54:11 = 0",
    "55:11 = 0",
    "56:11 = 0",
    "57:11 = 0",
    "58:11 = 0",
    "59:11 = 0",
    "60:11 = 0",
    "61:11 = 0",
    "62:11 = 0",
    "63:11 = 0",
    "64:11 = 1"],
   "67:5", "halted")

-- sea-run --missing=zero --trace with the input file below
#guard traceOf intsCore (oracleOf "0=-75
1=7
2=1
3=0
4=0x1234
") ==
  (#["3:10 = 181",
    "4:10 = 7",
    "5:10 = 1",
    "6:10 = 0",
    "7:10 = 188",
    "8:10 = 174",
    "9:10 = 243",
    "10:10 = 5",
    "11:10 = 183",
    "12:10 = 178",
    "13:11 = 128",
    "14:11 = 1",
    "15:11 = 255",
    "16:11 = 6",
    "17:11 = 25",
    "18:11 = 246",
    "19:11 = 251",
    "20:11 = 7",
    "21:11 = 181",
    "22:11 = 181",
    "23:11 = 7",
    "24:11 = 1",
    "25:11 = 1",
    "26:11 = 0",
    "27:11 = 0",
    "28:11 = 1",
    "29:11 = 1",
    "30:11 = 0",
    "31:11 = 0",
    "32:11 = 0",
    "33:11 = 0",
    "34:11 = 1",
    "35:11 = 1",
    "36:11 = 18",
    "37:11 = 225",
    "38:11 = 228",
    "39:11 = 83",
    "40:11 = 225",
    "41:11 = 97",
    "42:11 = 96",
    "43:11 = 159",
    "44:11 = 153",
    "45:11 = 128",
    "46:11 = 118",
    "47:11 = 141",
    "48:11 = 138",
    "49:11 = 63",
    "50:11 = 138",
    "51:11 = 141",
    "52:11 = 1",
    "53:11 = 0",
    "54:11 = 0",
    "55:11 = 0",
    "56:11 = 1",
    "57:11 = 0",
    "58:11 = 0",
    "59:11 = 0",
    "60:11 = 0",
    "61:11 = 0",
    "62:11 = 1",
    "63:11 = 0",
    "64:11 = 1"],
   "67:5", "halted")

/-! ## `cmps` -/

def cmpsText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"cmps\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"a\", site = 0 : i64}> : () -> i8
    %1 = \"sea.nondet\"() <{callee = \"b\", site = 1 : i64}> : () -> i8
    %2 = \"sea.nondet\"() <{callee = \"c\", site = 2 : i64}> : () -> i1
    %3 = \"sea.nondet\"() <{callee = \"d\", site = 3 : i64}> : () -> i1
    %4 = \"sea.nondet\"() <{callee = \"h\", site = 4 : i64}> : () -> i16
    %5 = \"sea.icmp\"(%0, %1) <{predicate = 0 : i64}> : (i8, i8) -> i1
    %6 = \"sea.icmp\"(%0, %1) <{predicate = 1 : i64}> : (i8, i8) -> i1
    %7 = \"sea.icmp\"(%0, %1) <{predicate = 2 : i64}> : (i8, i8) -> i1
    %8 = \"sea.icmp\"(%0, %1) <{predicate = 3 : i64}> : (i8, i8) -> i1
    %9 = \"sea.icmp\"(%0, %1) <{predicate = 4 : i64}> : (i8, i8) -> i1
    %10 = \"sea.icmp\"(%0, %1) <{predicate = 5 : i64}> : (i8, i8) -> i1
    %11 = \"sea.icmp\"(%0, %1) <{predicate = 6 : i64}> : (i8, i8) -> i1
    %12 = \"sea.icmp\"(%0, %1) <{predicate = 7 : i64}> : (i8, i8) -> i1
    %13 = \"sea.icmp\"(%0, %1) <{predicate = 8 : i64}> : (i8, i8) -> i1
    %14 = \"sea.icmp\"(%0, %1) <{predicate = 9 : i64}> : (i8, i8) -> i1
    %15 = \"sea.icmp\"(%2, %3) <{predicate = 0 : i64}> : (i1, i1) -> i1
    %16 = \"sea.icmp\"(%2, %3) <{predicate = 1 : i64}> : (i1, i1) -> i1
    %17 = \"sea.icmp\"(%2, %3) <{predicate = 6 : i64}> : (i1, i1) -> i1
    %18 = \"sea.select\"(%2, %0, %1) : (i1, i8, i8) -> i8
    %19 = \"sea.select\"(%3, %2, %3) : (i1, i1, i1) -> i1
    %20 = \"sea.zext\"(%0) : (i8) -> i16
    %21 = \"sea.zext\"(%2) : (i1) -> i8
    %22 = \"sea.sext\"(%0) : (i8) -> i16
    %23 = \"sea.trunc\"(%4) : (i16) -> i8
    %24 = \"sea.trunc\"(%0) : (i8) -> i1
    %25 = \"sea.bswap\"(%4) : (i16) -> i16
    %26 = \"sea.fshl\"(%0, %1, %1) : (i8, i8, i8) -> i8
    %27 = \"sea.fshr\"(%0, %1, %1) : (i8, i8, i8) -> i8
    %28 = \"sea.ctpop\"(%0) : (i8) -> i8
    %29 = \"sea.ctpop\"(%2) : (i1) -> i1
    %30 = \"sea.concat\"(%0, %1) : (i8, i8) -> i16
    %31 = \"sea.extract\"(%4) <{low = 4 : i64}> : (i16) -> i8
    %32 = \"sea.extract\"(%4) <{low = 3 : i64}> : (i16) -> i1
    %33 = \"sea.const\"() <{value = -100 : i8}> : () -> i8
    %34 = \"sea.const\"() <{value = true}> : () -> i1
    %35 = \"sea.xor\"(%5, %6) : (i1, i1) -> i1
    %36 = \"sea.xor\"(%35, %7) : (i1, i1) -> i1
    %37 = \"sea.xor\"(%36, %8) : (i1, i1) -> i1
    %38 = \"sea.xor\"(%37, %9) : (i1, i1) -> i1
    %39 = \"sea.xor\"(%38, %10) : (i1, i1) -> i1
    %40 = \"sea.xor\"(%39, %11) : (i1, i1) -> i1
    %41 = \"sea.xor\"(%40, %12) : (i1, i1) -> i1
    %42 = \"sea.xor\"(%41, %13) : (i1, i1) -> i1
    %43 = \"sea.xor\"(%42, %14) : (i1, i1) -> i1
    %44 = \"sea.xor\"(%43, %15) : (i1, i1) -> i1
    %45 = \"sea.xor\"(%44, %16) : (i1, i1) -> i1
    %46 = \"sea.xor\"(%45, %17) : (i1, i1) -> i1
    %47 = \"sea.xor\"(%46, %19) : (i1, i1) -> i1
    %48 = \"sea.xor\"(%47, %24) : (i1, i1) -> i1
    %49 = \"sea.xor\"(%48, %29) : (i1, i1) -> i1
    %50 = \"sea.xor\"(%49, %32) : (i1, i1) -> i1
    %51 = \"sea.xor\"(%50, %34) : (i1, i1) -> i1
    %52 = \"sea.icmp\"(%51, %51) <{predicate = 0 : i64}> : (i1, i1) -> i1
    %53 = \"sea.xor\"(%18, %21) : (i8, i8) -> i8
    %54 = \"sea.xor\"(%53, %23) : (i8, i8) -> i8
    %55 = \"sea.xor\"(%54, %26) : (i8, i8) -> i8
    %56 = \"sea.xor\"(%55, %27) : (i8, i8) -> i8
    %57 = \"sea.xor\"(%56, %28) : (i8, i8) -> i8
    %58 = \"sea.xor\"(%57, %31) : (i8, i8) -> i8
    %59 = \"sea.xor\"(%58, %33) : (i8, i8) -> i8
    %60 = \"sea.icmp\"(%59, %59) <{predicate = 0 : i64}> : (i8, i8) -> i1
    %61 = \"sea.xor\"(%20, %22) : (i16, i16) -> i16
    %62 = \"sea.xor\"(%61, %25) : (i16, i16) -> i16
    %63 = \"sea.xor\"(%62, %30) : (i16, i16) -> i16
    %64 = \"sea.icmp\"(%63, %63) <{predicate = 0 : i64}> : (i16, i16) -> i1
    \"sea.assert\"(%52) : (i1) -> ()
    \"sea.assert\"(%60) : (i1) -> ()
    \"sea.assert\"(%64) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()

"

def cmpsCore : Prog :=
  { slots := 65, blocks := #[
    { params := [], observe := [], body := [
      Instr.eff (some 0) (EffOp.nondet 8 0) [] true "3:10",
      Instr.eff (some 1) (EffOp.nondet 8 1) [] true "4:10",
      Instr.eff (some 2) (EffOp.nondetBool 2) [] true "5:10",
      Instr.eff (some 3) (EffOp.nondetBool 3) [] true "6:10",
      Instr.eff (some 4) (EffOp.nondet 16 4) [] true "7:10",
      Instr.pure 5 (PureOp.icmp Sea.Pred.eq 8) [0, 1] true "8:10",
      Instr.pure 6 (PureOp.icmp Sea.Pred.ne 8) [0, 1] true "9:10",
      Instr.pure 7 (PureOp.icmp Sea.Pred.slt 8) [0, 1] true "10:10",
      Instr.pure 8 (PureOp.icmp Sea.Pred.sle 8) [0, 1] true "11:10",
      Instr.pure 9 (PureOp.icmp Sea.Pred.sgt 8) [0, 1] true "12:10",
      Instr.pure 10 (PureOp.icmp Sea.Pred.sge 8) [0, 1] true "13:11",
      Instr.pure 11 (PureOp.icmp Sea.Pred.ult 8) [0, 1] true "14:11",
      Instr.pure 12 (PureOp.icmp Sea.Pred.ule 8) [0, 1] true "15:11",
      Instr.pure 13 (PureOp.icmp Sea.Pred.ugt 8) [0, 1] true "16:11",
      Instr.pure 14 (PureOp.icmp Sea.Pred.uge 8) [0, 1] true "17:11",
      Instr.pure 15 (PureOp.boolCmp false) [2, 3] true "18:11",
      Instr.pure 16 (PureOp.boolCmp true) [2, 3] true "19:11",
      Instr.pure 17 (PureOp.icmp Sea.Pred.ult 1) [2, 3] true "20:11",
      Instr.pure 18 (PureOp.select (Kind.bv 8)) [2, 0, 1] true "21:11",
      Instr.pure 19 (PureOp.select Kind.bool) [3, 2, 3] true "22:11",
      Instr.pure 20 (PureOp.zext 8 16) [0] true "23:11",
      Instr.pure 21 (PureOp.zext 1 8) [2] true "24:11",
      Instr.pure 22 (PureOp.sext 8 16) [0] true "25:11",
      Instr.pure 23 (PureOp.trunc 16 8) [4] true "26:11",
      Instr.pure 24 (PureOp.truncBool 8) [0] true "27:11",
      Instr.pure 25 (PureOp.bswap 16) [4] true "28:11",
      Instr.pure 26 (PureOp.fshl 8) [0, 1, 1] true "29:11",
      Instr.pure 27 (PureOp.fshr 8) [0, 1, 1] true "30:11",
      Instr.pure 28 (PureOp.ctpop 8) [0] true "31:11",
      Instr.pure 29 PureOp.ctpopBool [2] true "32:11",
      Instr.pure 30 (PureOp.concat 8 8) [0, 1] true "33:11",
      Instr.pure 31 (PureOp.extract 16 4 8) [4] true "34:11",
      Instr.pure 32 (PureOp.extractBool 16 3) [4] true "35:11",
      Instr.pure 33 (PureOp.const (Val.bv 8 156#8)) [] true "36:11",
      Instr.pure 34 (PureOp.const (Val.bool true)) [] true "37:11",
      Instr.pure 35 (PureOp.boolBin BoolK.xor) [5, 6] true "38:11",
      Instr.pure 36 (PureOp.boolBin BoolK.xor) [35, 7] true "39:11",
      Instr.pure 37 (PureOp.boolBin BoolK.xor) [36, 8] true "40:11",
      Instr.pure 38 (PureOp.boolBin BoolK.xor) [37, 9] true "41:11",
      Instr.pure 39 (PureOp.boolBin BoolK.xor) [38, 10] true "42:11",
      Instr.pure 40 (PureOp.boolBin BoolK.xor) [39, 11] true "43:11",
      Instr.pure 41 (PureOp.boolBin BoolK.xor) [40, 12] true "44:11",
      Instr.pure 42 (PureOp.boolBin BoolK.xor) [41, 13] true "45:11",
      Instr.pure 43 (PureOp.boolBin BoolK.xor) [42, 14] true "46:11",
      Instr.pure 44 (PureOp.boolBin BoolK.xor) [43, 15] true "47:11",
      Instr.pure 45 (PureOp.boolBin BoolK.xor) [44, 16] true "48:11",
      Instr.pure 46 (PureOp.boolBin BoolK.xor) [45, 17] true "49:11",
      Instr.pure 47 (PureOp.boolBin BoolK.xor) [46, 19] true "50:11",
      Instr.pure 48 (PureOp.boolBin BoolK.xor) [47, 24] true "51:11",
      Instr.pure 49 (PureOp.boolBin BoolK.xor) [48, 29] true "52:11",
      Instr.pure 50 (PureOp.boolBin BoolK.xor) [49, 32] true "53:11",
      Instr.pure 51 (PureOp.boolBin BoolK.xor) [50, 34] true "54:11",
      Instr.pure 52 (PureOp.boolCmp false) [51, 51] true "55:11",
      Instr.pure 53 (PureOp.bin BinK.xor 8) [18, 21] true "56:11",
      Instr.pure 54 (PureOp.bin BinK.xor 8) [53, 23] true "57:11",
      Instr.pure 55 (PureOp.bin BinK.xor 8) [54, 26] true "58:11",
      Instr.pure 56 (PureOp.bin BinK.xor 8) [55, 27] true "59:11",
      Instr.pure 57 (PureOp.bin BinK.xor 8) [56, 28] true "60:11",
      Instr.pure 58 (PureOp.bin BinK.xor 8) [57, 31] true "61:11",
      Instr.pure 59 (PureOp.bin BinK.xor 8) [58, 33] true "62:11",
      Instr.pure 60 (PureOp.icmp Sea.Pred.eq 8) [59, 59] true "63:11",
      Instr.pure 61 (PureOp.bin BinK.xor 16) [20, 22] true "64:11",
      Instr.pure 62 (PureOp.bin BinK.xor 16) [61, 25] true "65:11",
      Instr.pure 63 (PureOp.bin BinK.xor 16) [62, 30] true "66:11",
      Instr.pure 64 (PureOp.icmp Sea.Pred.eq 16) [63, 63] true "67:11",
      Instr.eff none (EffOp.check 0) [52] false "68:5",
      Instr.eff none (EffOp.check 1) [60] false "69:5",
      Instr.eff none (EffOp.check 2) [64] false "70:5"],
      term := Term.halt "71:5" }] }

#guard checked cmpsText == some cmpsCore

namespace GenCmps

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : BitVec 8 ← Sea.nondet 8 0
  let v1 : BitVec 8 ← Sea.nondet 8 1
  let v2 : Bool ← Sea.nondetBool 2
  let v3 : Bool ← Sea.nondetBool 3
  let v4 : BitVec 16 ← Sea.nondet 16 4
  let v5 : Bool := v0 == v1
  let v6 : Bool := v0 != v1
  let v7 : Bool := v0.slt v1
  let v8 : Bool := v0.sle v1
  let v9 : Bool := v1.slt v0
  let v10 : Bool := v1.sle v0
  let v11 : Bool := v0.ult v1
  let v12 : Bool := v0.ule v1
  let v13 : Bool := v1.ult v0
  let v14 : Bool := v1.ule v0
  let v15 : Bool := v2 == v3
  let v16 : Bool := v2 != v3
  let v17 : Bool := (Bv.ofBool v2).ult (Bv.ofBool v3)
  let v18 : BitVec 8 := if v2 then v0 else v1
  let v19 : Bool := if v3 then v2 else v3
  let v20 : BitVec 16 := v0.setWidth 16
  let v21 : BitVec 8 := (Bv.ofBool v2).setWidth 8
  let v22 : BitVec 16 := v0.signExtend 16
  let v23 : BitVec 8 := v4.setWidth 8
  let v24 : Bool := v0.getLsbD 0
  let v25 : BitVec 16 := Bv.bswap v4
  let v26 : BitVec 8 := Bv.fshl v0 v1 v1
  let v27 : BitVec 8 := Bv.fshr v0 v1 v1
  let v28 : BitVec 8 := v0.cpop
  let v29 : Bool := v2
  let v30 : BitVec 16 := v0 ++ v1
  let v31 : BitVec 8 := v4.extractLsb' 4 8
  let v32 : Bool := v4.getLsbD 3
  let v33 : BitVec 8 := (BitVec.ofInt 8 (-100))
  let v34 : Bool := true
  let v35 : Bool := v5 ^^ v6
  let v36 : Bool := v35 ^^ v7
  let v37 : Bool := v36 ^^ v8
  let v38 : Bool := v37 ^^ v9
  let v39 : Bool := v38 ^^ v10
  let v40 : Bool := v39 ^^ v11
  let v41 : Bool := v40 ^^ v12
  let v42 : Bool := v41 ^^ v13
  let v43 : Bool := v42 ^^ v14
  let v44 : Bool := v43 ^^ v15
  let v45 : Bool := v44 ^^ v16
  let v46 : Bool := v45 ^^ v17
  let v47 : Bool := v46 ^^ v19
  let v48 : Bool := v47 ^^ v24
  let v49 : Bool := v48 ^^ v29
  let v50 : Bool := v49 ^^ v32
  let v51 : Bool := v50 ^^ v34
  let v52 : Bool := v51 == v51
  let v53 : BitVec 8 := v18 ^^^ v21
  let v54 : BitVec 8 := v53 ^^^ v23
  let v55 : BitVec 8 := v54 ^^^ v26
  let v56 : BitVec 8 := v55 ^^^ v27
  let v57 : BitVec 8 := v56 ^^^ v28
  let v58 : BitVec 8 := v57 ^^^ v31
  let v59 : BitVec 8 := v58 ^^^ v33
  let v60 : Bool := v59 == v59
  let v61 : BitVec 16 := v20 ^^^ v22
  let v62 : BitVec 16 := v61 ^^^ v25
  let v63 : BitVec 16 := v62 ^^^ v30
  let v64 : Bool := v63 == v63
  Sea.check 0 v52
  Sea.check 1 v60
  Sea.check 2 v64
  pure ()

end GenCmps

#guard_generated cmpsText in GenCmps

set_option maxHeartbeats 20000 in
theorem cmps_denote_gen : cmpsCore.denote = GenCmps.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf cmpsCore Oracle.zero ==
  (#["3:10 = 0",
    "4:10 = 0",
    "5:10 = 0",
    "6:10 = 0",
    "7:10 = 0",
    "8:10 = 1",
    "9:10 = 0",
    "10:10 = 0",
    "11:10 = 1",
    "12:10 = 0",
    "13:11 = 1",
    "14:11 = 0",
    "15:11 = 1",
    "16:11 = 0",
    "17:11 = 1",
    "18:11 = 1",
    "19:11 = 0",
    "20:11 = 0",
    "21:11 = 0",
    "22:11 = 0",
    "23:11 = 0",
    "24:11 = 0",
    "25:11 = 0",
    "26:11 = 0",
    "27:11 = 0",
    "28:11 = 0",
    "29:11 = 0",
    "30:11 = 0",
    "31:11 = 0",
    "32:11 = 0",
    "33:11 = 0",
    "34:11 = 0",
    "35:11 = 0",
    "36:11 = 156",
    "37:11 = 1",
    "38:11 = 1",
    "39:11 = 1",
    "40:11 = 0",
    "41:11 = 0",
    "42:11 = 1",
    "43:11 = 1",
    "44:11 = 0",
    "45:11 = 0",
    "46:11 = 1",
    "47:11 = 0",
    "48:11 = 0",
    "49:11 = 0",
    "50:11 = 0",
    "51:11 = 0",
    "52:11 = 0",
    "53:11 = 0",
    "54:11 = 1",
    "55:11 = 1",
    "56:11 = 0",
    "57:11 = 0",
    "58:11 = 0",
    "59:11 = 0",
    "60:11 = 0",
    "61:11 = 0",
    "62:11 = 156",
    "63:11 = 1",
    "64:11 = 0",
    "65:11 = 0",
    "66:11 = 0",
    "67:11 = 1"],
   "71:5", "halted")

-- sea-run --missing=zero --trace with the input file below
#guard traceOf cmpsCore (oracleOf "0=-75
1=7
2=1
3=0
4=0x1234
") ==
  (#["3:10 = 181",
    "4:10 = 7",
    "5:10 = 1",
    "6:10 = 0",
    "7:10 = 4660",
    "8:10 = 0",
    "9:10 = 1",
    "10:10 = 1",
    "11:10 = 1",
    "12:10 = 0",
    "13:11 = 0",
    "14:11 = 0",
    "15:11 = 0",
    "16:11 = 1",
    "17:11 = 1",
    "18:11 = 0",
    "19:11 = 1",
    "20:11 = 0",
    "21:11 = 181",
    "22:11 = 0",
    "23:11 = 181",
    "24:11 = 1",
    "25:11 = 65461",
    "26:11 = 52",
    "27:11 = 1",
    "28:11 = 13330",
    "29:11 = 131",
    "30:11 = 106",
    "31:11 = 5",
    "32:11 = 1",
    "33:11 = 46343",
    "34:11 = 35",
    "35:11 = 0",
    "36:11 = 156",
    "37:11 = 1",
    "38:11 = 1",
    "39:11 = 0",
    "40:11 = 1",
    "41:11 = 1",
    "42:11 = 1",
    "43:11 = 1",
    "44:11 = 1",
    "45:11 = 0",
    "46:11 = 1",
    "47:11 = 1",
    "48:11 = 0",
    "49:11 = 0",
    "50:11 = 0",
    "51:11 = 1",
    "52:11 = 0",
    "53:11 = 0",
    "54:11 = 1",
    "55:11 = 1",
    "56:11 = 180",
    "57:11 = 128",
    "58:11 = 3",
    "59:11 = 105",
    "60:11 = 108",
    "61:11 = 79",
    "62:11 = 211",
    "63:11 = 1",
    "64:11 = 65280",
    "65:11 = 51986",
    "66:11 = 32277",
    "67:11 = 1"],
   "71:5", "halted")

/-! ## `ptrs` -/

def ptrsText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"ptrs\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %1 = \"sea.nondet\"() <{callee = \"i\", site = 1 : i64}> : () -> i8
    %2 = \"sea.nondet\"() <{callee = \"j\", site = 2 : i64}> : () -> i32
    %3 = \"sea.nondet\"() <{callee = \"v\", site = 3 : i64}> : () -> i32
    %4 = \"sea.nondet\"() <{callee = \"w\", site = 4 : i64}> : () -> i8
    %5 = \"sea.const\"() <{value = 32 : i64}> : () -> i64
    %6 = \"sea.alloca\"(%5) <{align = 8 : i64, site = 5 : i64}> : (i64) -> !sea.ptr<64>
    %7 = \"sea.malloc\"(%5) <{align = 8 : i64, site = 6 : i64}> : (i64) -> !sea.ptr<64>
    %8 = \"sea.global\"() <{align = 8 : i64, name = @gv, size = 16 : i64}> : () -> !sea.ptr<64>
    %9 = \"sea.func_addr\"() <{name = @main}> : () -> !sea.ptr<64>
    %10 = \"sea.ptr.null\"() : () -> !sea.ptr<64>
    %11 = \"sea.const\"() <{value = 16 : i64}> : () -> i64
    %12 = \"sea.ptr.add\"(%6, %11) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %13 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %14 = \"sea.ptr.add\"(%6, %13) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %15 = \"sea.ptr.base\"(%12) : (!sea.ptr<64>) -> !sea.ptr<64>
    %16 = \"sea.ptr.index\"(%12, %1, %2) <{offset = 3 : i64, strides = array<i64: 4, 2>}> : (!sea.ptr<64>, i8, i32) -> !sea.ptr<64>
    %17 = \"sea.ptr.cmp\"(%6, %15) <{predicate = 0 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
    %18 = \"sea.ptr.cmp\"(%6, %15) <{predicate = 1 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
    %19 = \"sea.ptr.cmp\"(%6, %12) <{predicate = 0 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
    %20 = \"sea.ptr.dereferenceable\"(%12, %11) : (!sea.ptr<64>, i64) -> i1
    %21 = \"sea.select\"(%19, %6, %7) : (i1, !sea.ptr<64>, !sea.ptr<64>) -> !sea.ptr<64>
    %22 = \"sea.store\"(%0, %6, %3) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i32) -> !sea.mem<!sea.ptr<64>, i8>
    %23 = \"sea.store\"(%22, %12, %14) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %24 = \"sea.load\"(%23, %6) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i32
    %25 = \"sea.load\"(%23, %12) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.ptr<64>
    %26 = \"sea.load\"(%23, %14) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %27 = \"sea.store\"(%23, %7, %4) <{inplace, tracked}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i8) -> !sea.mem<!sea.ptr<64>, i8>
    %28 = \"sea.store\"(%27, %8, %7) <{inplace, tracked}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %29 = \"sea.mem.is_modified\"(%28, %7) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    %30 = \"sea.mem.is_modified\"(%28, %8) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    %31 = \"sea.mem.is_modified\"(%28, %6) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    %32 = \"sea.mem.reset_modified\"(%28, %7) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %33 = \"sea.mem.is_modified\"(%32, %7) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    %34 = \"sea.ptr.cmp\"(%10, %10) <{predicate = 0 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
    %35 = \"sea.ptr.cmp\"(%9, %9) <{predicate = 0 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
    %36 = \"sea.ptr.cmp\"(%8, %8) <{predicate = 0 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
    %37 = \"sea.ptr.cmp\"(%12, %12) <{predicate = 0 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
    %38 = \"sea.ptr.cmp\"(%14, %14) <{predicate = 0 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
    %39 = \"sea.ptr.cmp\"(%15, %15) <{predicate = 0 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
    %40 = \"sea.ptr.cmp\"(%16, %16) <{predicate = 0 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
    %41 = \"sea.ptr.cmp\"(%21, %21) <{predicate = 0 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
    %42 = \"sea.ptr.cmp\"(%25, %25) <{predicate = 0 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
    %43 = \"sea.xor\"(%17, %18) : (i1, i1) -> i1
    %44 = \"sea.xor\"(%43, %19) : (i1, i1) -> i1
    %45 = \"sea.xor\"(%44, %20) : (i1, i1) -> i1
    %46 = \"sea.xor\"(%45, %29) : (i1, i1) -> i1
    %47 = \"sea.xor\"(%46, %30) : (i1, i1) -> i1
    %48 = \"sea.xor\"(%47, %31) : (i1, i1) -> i1
    %49 = \"sea.xor\"(%48, %33) : (i1, i1) -> i1
    %50 = \"sea.xor\"(%49, %34) : (i1, i1) -> i1
    %51 = \"sea.xor\"(%50, %35) : (i1, i1) -> i1
    %52 = \"sea.xor\"(%51, %36) : (i1, i1) -> i1
    %53 = \"sea.xor\"(%52, %37) : (i1, i1) -> i1
    %54 = \"sea.xor\"(%53, %38) : (i1, i1) -> i1
    %55 = \"sea.xor\"(%54, %39) : (i1, i1) -> i1
    %56 = \"sea.xor\"(%55, %40) : (i1, i1) -> i1
    %57 = \"sea.xor\"(%56, %41) : (i1, i1) -> i1
    %58 = \"sea.xor\"(%57, %42) : (i1, i1) -> i1
    %59 = \"sea.icmp\"(%58, %58) <{predicate = 0 : i64}> : (i1, i1) -> i1
    %60 = \"sea.icmp\"(%24, %24) <{predicate = 0 : i64}> : (i32, i32) -> i1
    %61 = \"sea.icmp\"(%26, %26) <{predicate = 0 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%59) : (i1) -> ()
    \"sea.assert\"(%60) : (i1) -> ()
    \"sea.assert\"(%61) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()

"

def ptrsCore : Prog :=
  { slots := 62, blocks := #[
    { params := [], observe := [], body := [
      Instr.eff (some 0) (EffOp.memNondet 0) [] false "3:10",
      Instr.eff (some 1) (EffOp.nondet 8 1) [] true "4:10",
      Instr.eff (some 2) (EffOp.nondet 32 2) [] true "5:10",
      Instr.eff (some 3) (EffOp.nondet 32 3) [] true "6:10",
      Instr.eff (some 4) (EffOp.nondet 8 4) [] true "7:10",
      Instr.pure 5 (PureOp.const (Val.bv 64 32#64)) [] true "8:10",
      Instr.eff (some 6) (EffOp.alloca 5) [5] true "9:10",
      Instr.eff (some 7) (EffOp.malloc 6) [5] true "10:10",
      Instr.eff (some 8) (EffOp.global "gv" 0x0000000000000010#64) [] true "11:10",
      Instr.eff (some 9) (EffOp.funcAddr "main") [] true "12:10",
      Instr.pure 10 PureOp.ptrNull [] true "13:11",
      Instr.pure 11 (PureOp.const (Val.bv 64 16#64)) [] true "14:11",
      Instr.pure 12 PureOp.ptrAdd [6, 11] true "15:11",
      Instr.pure 13 (PureOp.const (Val.bv 64 8#64)) [] true "16:11",
      Instr.pure 14 PureOp.ptrAdd [6, 13] true "17:11",
      Instr.pure 15 PureOp.ptrBase [12] true "18:11",
      Instr.pure 16 (PureOp.ptrIndex [4, 2] 3) [12, 1, 2] true "19:11",
      Instr.pure 17 PureOp.ptrEq [6, 15] true "20:11",
      Instr.pure 18 PureOp.ptrNe [6, 15] true "21:11",
      Instr.pure 19 PureOp.ptrEq [6, 12] true "22:11",
      Instr.eff (some 20) EffOp.ptrDeref [12, 11] true "23:11",
      Instr.pure 21 (PureOp.select Kind.ptr) [19, 6, 7] true "24:11",
      Instr.eff (some 22) (EffOp.store 4 false) [0, 6, 3] false "25:11",
      Instr.eff (some 23) (EffOp.storePtr false) [22, 12, 14] false "26:11",
      Instr.eff (some 24) (EffOp.load 4) [23, 6] true "27:11",
      Instr.eff (some 25) EffOp.loadPtr [23, 12] true "28:11",
      Instr.eff (some 26) (EffOp.load 1) [23, 14] true "29:11",
      Instr.eff (some 27) (EffOp.store 1 true) [23, 7, 4] false "30:11",
      Instr.eff (some 28) (EffOp.storePtr true) [27, 8, 7] false "31:11",
      Instr.pure 29 PureOp.isModified [28, 7] true "32:11",
      Instr.pure 30 PureOp.isModified [28, 8] true "33:11",
      Instr.pure 31 PureOp.isModified [28, 6] true "34:11",
      Instr.pure 32 PureOp.resetModified [28, 7] false "35:11",
      Instr.pure 33 PureOp.isModified [32, 7] true "36:11",
      Instr.pure 34 PureOp.ptrEq [10, 10] true "37:11",
      Instr.pure 35 PureOp.ptrEq [9, 9] true "38:11",
      Instr.pure 36 PureOp.ptrEq [8, 8] true "39:11",
      Instr.pure 37 PureOp.ptrEq [12, 12] true "40:11",
      Instr.pure 38 PureOp.ptrEq [14, 14] true "41:11",
      Instr.pure 39 PureOp.ptrEq [15, 15] true "42:11",
      Instr.pure 40 PureOp.ptrEq [16, 16] true "43:11",
      Instr.pure 41 PureOp.ptrEq [21, 21] true "44:11",
      Instr.pure 42 PureOp.ptrEq [25, 25] true "45:11",
      Instr.pure 43 (PureOp.boolBin BoolK.xor) [17, 18] true "46:11",
      Instr.pure 44 (PureOp.boolBin BoolK.xor) [43, 19] true "47:11",
      Instr.pure 45 (PureOp.boolBin BoolK.xor) [44, 20] true "48:11",
      Instr.pure 46 (PureOp.boolBin BoolK.xor) [45, 29] true "49:11",
      Instr.pure 47 (PureOp.boolBin BoolK.xor) [46, 30] true "50:11",
      Instr.pure 48 (PureOp.boolBin BoolK.xor) [47, 31] true "51:11",
      Instr.pure 49 (PureOp.boolBin BoolK.xor) [48, 33] true "52:11",
      Instr.pure 50 (PureOp.boolBin BoolK.xor) [49, 34] true "53:11",
      Instr.pure 51 (PureOp.boolBin BoolK.xor) [50, 35] true "54:11",
      Instr.pure 52 (PureOp.boolBin BoolK.xor) [51, 36] true "55:11",
      Instr.pure 53 (PureOp.boolBin BoolK.xor) [52, 37] true "56:11",
      Instr.pure 54 (PureOp.boolBin BoolK.xor) [53, 38] true "57:11",
      Instr.pure 55 (PureOp.boolBin BoolK.xor) [54, 39] true "58:11",
      Instr.pure 56 (PureOp.boolBin BoolK.xor) [55, 40] true "59:11",
      Instr.pure 57 (PureOp.boolBin BoolK.xor) [56, 41] true "60:11",
      Instr.pure 58 (PureOp.boolBin BoolK.xor) [57, 42] true "61:11",
      Instr.pure 59 (PureOp.boolCmp false) [58, 58] true "62:11",
      Instr.pure 60 (PureOp.icmp Sea.Pred.eq 32) [24, 24] true "63:11",
      Instr.pure 61 (PureOp.icmp Sea.Pred.eq 8) [26, 26] true "64:11",
      Instr.eff none (EffOp.check 0) [59] false "65:5",
      Instr.eff none (EffOp.check 1) [60] false "66:5",
      Instr.eff none (EffOp.check 2) [61] false "67:5"],
      term := Term.halt "68:5" }] }

#guard checked ptrsText == some ptrsCore

namespace GenPtrs

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : Mem ← Sea.memNondet 0
  let v1 : BitVec 8 ← Sea.nondet 8 1
  let v2 : BitVec 32 ← Sea.nondet 32 2
  let v3 : BitVec 32 ← Sea.nondet 32 3
  let v4 : BitVec 8 ← Sea.nondet 8 4
  let v5 : BitVec 64 := 32#64
  let v6 : Ptr ← Sea.alloca v5 5
  let v7 : Ptr ← Sea.malloc v5 6
  let v8 : Ptr ← Sea.global "gv" 16#64
  let v9 : Ptr ← Sea.funcAddr "main"
  let v10 : Ptr := Ptr.null
  let v11 : BitVec 64 := 16#64
  let v12 : Ptr := v6.add v11
  let v13 : BitVec 64 := 8#64
  let v14 : Ptr := v6.add v13
  let v15 : Ptr := Ptr.mk v12.obj 0
  let v16 : Ptr := v12.add ((v1.signExtend 64) * 4#64 + (v2.signExtend 64) * 2#64 + 3#64)
  let v17 : Bool := v6 == v15
  let v18 : Bool := v6 != v15
  let v19 : Bool := v6 == v12
  let v20 : Bool ← Sea.ptrDeref v12 v11
  let v21 : Ptr := if v19 then v6 else v7
  let v22 : Mem ← Sea.store 4 v0 v6 v3
  let v23 : Mem ← Sea.storePtr v22 v12 v14
  let v24 : BitVec 32 ← Sea.load 4 v23 v6
  let v25 : Ptr ← Sea.loadPtr v23 v12
  let v26 : BitVec 8 ← Sea.load 1 v23 v14
  let v27 : Mem ← (Mem.track · v7) <$> Sea.store 1 v23 v7 v4
  let v28 : Mem ← (Mem.track · v8) <$> Sea.storePtr v27 v8 v7
  let v29 : Bool := v28.isModified v7
  let v30 : Bool := v28.isModified v8
  let v31 : Bool := v28.isModified v6
  let v32 : Mem := v28.resetModified v7
  let v33 : Bool := v32.isModified v7
  let v34 : Bool := v10 == v10
  let v35 : Bool := v9 == v9
  let v36 : Bool := v8 == v8
  let v37 : Bool := v12 == v12
  let v38 : Bool := v14 == v14
  let v39 : Bool := v15 == v15
  let v40 : Bool := v16 == v16
  let v41 : Bool := v21 == v21
  let v42 : Bool := v25 == v25
  let v43 : Bool := v17 ^^ v18
  let v44 : Bool := v43 ^^ v19
  let v45 : Bool := v44 ^^ v20
  let v46 : Bool := v45 ^^ v29
  let v47 : Bool := v46 ^^ v30
  let v48 : Bool := v47 ^^ v31
  let v49 : Bool := v48 ^^ v33
  let v50 : Bool := v49 ^^ v34
  let v51 : Bool := v50 ^^ v35
  let v52 : Bool := v51 ^^ v36
  let v53 : Bool := v52 ^^ v37
  let v54 : Bool := v53 ^^ v38
  let v55 : Bool := v54 ^^ v39
  let v56 : Bool := v55 ^^ v40
  let v57 : Bool := v56 ^^ v41
  let v58 : Bool := v57 ^^ v42
  let v59 : Bool := v58 == v58
  let v60 : Bool := v24 == v24
  let v61 : Bool := v26 == v26
  Sea.check 0 v59
  Sea.check 1 v60
  Sea.check 2 v61
  pure ()

end GenPtrs

#guard_generated ptrsText in GenPtrs

set_option maxHeartbeats 20000 in
theorem ptrs_denote_gen : ptrsCore.denote = GenPtrs.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf ptrsCore Oracle.zero ==
  (#["4:10 = 0",
    "5:10 = 0",
    "6:10 = 0",
    "7:10 = 0",
    "8:10 = 32",
    "9:10 = &stack.5[0]",
    "10:10 = &heap.6[0]",
    "11:10 = &global.gv[0]",
    "12:10 = &func.main",
    "13:11 = null",
    "14:11 = 16",
    "15:11 = &stack.5[16]",
    "16:11 = 8",
    "17:11 = &stack.5[8]",
    "18:11 = &stack.5[0]",
    "19:11 = &stack.5[19]",
    "20:11 = 1",
    "21:11 = 0",
    "22:11 = 0",
    "23:11 = 1",
    "24:11 = &heap.6[0]",
    "27:11 = 0",
    "28:11 = &stack.5[8]",
    "29:11 = 0",
    "32:11 = 1",
    "33:11 = 1",
    "34:11 = 0",
    "36:11 = 0",
    "37:11 = 1",
    "38:11 = 1",
    "39:11 = 1",
    "40:11 = 1",
    "41:11 = 1",
    "42:11 = 1",
    "43:11 = 1",
    "44:11 = 1",
    "45:11 = 1",
    "46:11 = 1",
    "47:11 = 1",
    "48:11 = 0",
    "49:11 = 1",
    "50:11 = 0",
    "51:11 = 0",
    "52:11 = 0",
    "53:11 = 1",
    "54:11 = 0",
    "55:11 = 1",
    "56:11 = 0",
    "57:11 = 1",
    "58:11 = 0",
    "59:11 = 1",
    "60:11 = 0",
    "61:11 = 1",
    "62:11 = 1",
    "63:11 = 1",
    "64:11 = 1"],
   "68:5", "halted")

-- sea-run --missing=zero --trace with the input file below
#guard traceOf ptrsCore (oracleOf "1=-2
2=1
3=0x11223344
4=0x5a
0@stack.5+8=0x77
") ==
  (#["4:10 = 254",
    "5:10 = 1",
    "6:10 = 287454020",
    "7:10 = 90",
    "8:10 = 32",
    "9:10 = &stack.5[0]",
    "10:10 = &heap.6[0]",
    "11:10 = &global.gv[0]",
    "12:10 = &func.main",
    "13:11 = null",
    "14:11 = 16",
    "15:11 = &stack.5[16]",
    "16:11 = 8",
    "17:11 = &stack.5[8]",
    "18:11 = &stack.5[0]",
    "19:11 = &stack.5[13]",
    "20:11 = 1",
    "21:11 = 0",
    "22:11 = 0",
    "23:11 = 1",
    "24:11 = &heap.6[0]",
    "27:11 = 287454020",
    "28:11 = &stack.5[8]",
    "29:11 = 119",
    "32:11 = 1",
    "33:11 = 1",
    "34:11 = 0",
    "36:11 = 0",
    "37:11 = 1",
    "38:11 = 1",
    "39:11 = 1",
    "40:11 = 1",
    "41:11 = 1",
    "42:11 = 1",
    "43:11 = 1",
    "44:11 = 1",
    "45:11 = 1",
    "46:11 = 1",
    "47:11 = 1",
    "48:11 = 0",
    "49:11 = 1",
    "50:11 = 0",
    "51:11 = 0",
    "52:11 = 0",
    "53:11 = 1",
    "54:11 = 0",
    "55:11 = 1",
    "56:11 = 0",
    "57:11 = 1",
    "58:11 = 0",
    "59:11 = 1",
    "60:11 = 0",
    "61:11 = 1",
    "62:11 = 1",
    "63:11 = 1",
    "64:11 = 1"],
   "68:5", "halted")

/-! ## `mems` -/

def memsText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"mems\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %1 = \"sea.nondet\"() <{callee = \"x\", site = 1 : i64}> : () -> i8
    %2 = \"sea.nondet\"() <{callee = \"c\", site = 2 : i64}> : () -> i1
    %3 = \"sea.const\"() <{value = 16 : i64}> : () -> i64
    %4 = \"sea.alloca\"(%3) <{align = 8 : i64, site = 3 : i64}> : (i64) -> !sea.ptr<64>
    %5 = \"sea.alloca\"(%3) <{align = 8 : i64, site = 4 : i64}> : (i64) -> !sea.ptr<64>
    %6 = \"sea.alloca\"(%3) <{align = 8 : i64, site = 5 : i64}> : (i64) -> !sea.ptr<64>
    %7 = \"sea.alloca\"(%3) <{align = 8 : i64, site = 6 : i64}> : (i64) -> !sea.ptr<64>
    %8 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %9 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %10 = \"sea.memset\"(%0, %4, %1, %8) <{inplace, tracked}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i8, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %11 = \"sea.memset\"(%10, %5, %1, %9) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i8, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %12 = \"sea.memmove\"(%11, %6, %11, %4, %9) <{inplace, tracked}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, !sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %13 = \"sea.memmove\"(%12, %7, %12, %4, %8) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, !sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %14 = \"sea.memhavoc\"(%13, %5, %9) <{inplace, site = 7 : i64, tracked}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %15 = \"sea.mem.is_modified\"(%14, %4) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    %16 = \"sea.mem.is_modified\"(%14, %5) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    %17 = \"sea.mem.is_modified\"(%14, %6) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    %18 = \"sea.mem.is_modified\"(%14, %7) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    %19 = \"sea.memhavoc\"(%14, %7, %8) <{inplace, site = 8 : i64}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %20 = \"sea.mem.is_modified\"(%19, %7) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    %21 = \"sea.load\"(%19, %4) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i32
    %22 = \"sea.load\"(%19, %5) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i64
    %23 = \"sea.load\"(%19, %6) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i64
    %24 = \"sea.load\"(%19, %7) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i64
    %25 = \"sea.ptr.nondet\"() <{name = \"r\", site = 9 : i64}> : () -> !sea.ptr<64>
    %26 = \"sea.icmp\"(%1, %1) <{predicate = 1 : i64}> : (i8, i8) -> i1
    %27 = \"sea.xor\"(%26, %2) : (i1, i1) -> i1
    \"sea.assume\"(%27) : (i1) -> ()
    \"sea.assert\"(%2) : (i1) -> ()
    %28 = \"sea.ptr.cmp\"(%25, %25) <{predicate = 0 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
    %29 = \"sea.xor\"(%15, %16) : (i1, i1) -> i1
    %30 = \"sea.xor\"(%29, %17) : (i1, i1) -> i1
    %31 = \"sea.xor\"(%30, %18) : (i1, i1) -> i1
    %32 = \"sea.xor\"(%31, %20) : (i1, i1) -> i1
    %33 = \"sea.xor\"(%32, %28) : (i1, i1) -> i1
    %34 = \"sea.icmp\"(%33, %33) <{predicate = 0 : i64}> : (i1, i1) -> i1
    %35 = \"sea.icmp\"(%21, %21) <{predicate = 0 : i64}> : (i32, i32) -> i1
    %36 = \"sea.xor\"(%22, %23) : (i64, i64) -> i64
    %37 = \"sea.xor\"(%36, %24) : (i64, i64) -> i64
    %38 = \"sea.icmp\"(%37, %37) <{predicate = 0 : i64}> : (i64, i64) -> i1
    \"sea.assert\"(%34) : (i1) -> ()
    \"sea.assert\"(%35) : (i1) -> ()
    \"sea.assert\"(%38) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()

"

def memsCore : Prog :=
  { slots := 39, blocks := #[
    { params := [], observe := [], body := [
      Instr.eff (some 0) (EffOp.memNondet 0) [] false "3:10",
      Instr.eff (some 1) (EffOp.nondet 8 1) [] true "4:10",
      Instr.eff (some 2) (EffOp.nondetBool 2) [] true "5:10",
      Instr.pure 3 (PureOp.const (Val.bv 64 16#64)) [] true "6:10",
      Instr.eff (some 4) (EffOp.alloca 3) [3] true "7:10",
      Instr.eff (some 5) (EffOp.alloca 4) [3] true "8:10",
      Instr.eff (some 6) (EffOp.alloca 5) [3] true "9:10",
      Instr.eff (some 7) (EffOp.alloca 6) [3] true "10:10",
      Instr.pure 8 (PureOp.const (Val.bv 64 4#64)) [] true "11:10",
      Instr.pure 9 (PureOp.const (Val.bv 64 8#64)) [] true "12:10",
      Instr.eff (some 10) (EffOp.memset true) [0, 4, 1, 8] false "13:11",
      Instr.eff (some 11) (EffOp.memset false) [10, 5, 1, 9] false "14:11",
      Instr.eff (some 12) (EffOp.memmove true) [11, 6, 11, 4, 9] false "15:11",
      Instr.eff (some 13) (EffOp.memmove false) [12, 7, 12, 4, 8] false "16:11",
      Instr.eff (some 14) (EffOp.memhavoc 7 true) [13, 5, 9] false "17:11",
      Instr.pure 15 PureOp.isModified [14, 4] true "18:11",
      Instr.pure 16 PureOp.isModified [14, 5] true "19:11",
      Instr.pure 17 PureOp.isModified [14, 6] true "20:11",
      Instr.pure 18 PureOp.isModified [14, 7] true "21:11",
      Instr.eff (some 19) (EffOp.memhavoc 8 false) [14, 7, 8] false "22:11",
      Instr.pure 20 PureOp.isModified [19, 7] true "23:11",
      Instr.eff (some 21) (EffOp.load 4) [19, 4] true "24:11",
      Instr.eff (some 22) (EffOp.load 8) [19, 5] true "25:11",
      Instr.eff (some 23) (EffOp.load 8) [19, 6] true "26:11",
      Instr.eff (some 24) (EffOp.load 8) [19, 7] true "27:11",
      Instr.eff (some 25) (EffOp.ptrNondet 9) [] true "28:11",
      Instr.pure 26 (PureOp.icmp Sea.Pred.ne 8) [1, 1] true "29:11",
      Instr.pure 27 (PureOp.boolBin BoolK.xor) [26, 2] true "30:11",
      Instr.eff none EffOp.assume [27] false "31:5",
      Instr.eff none (EffOp.check 0) [2] false "32:5",
      Instr.pure 28 PureOp.ptrEq [25, 25] true "33:11",
      Instr.pure 29 (PureOp.boolBin BoolK.xor) [15, 16] true "34:11",
      Instr.pure 30 (PureOp.boolBin BoolK.xor) [29, 17] true "35:11",
      Instr.pure 31 (PureOp.boolBin BoolK.xor) [30, 18] true "36:11",
      Instr.pure 32 (PureOp.boolBin BoolK.xor) [31, 20] true "37:11",
      Instr.pure 33 (PureOp.boolBin BoolK.xor) [32, 28] true "38:11",
      Instr.pure 34 (PureOp.boolCmp false) [33, 33] true "39:11",
      Instr.pure 35 (PureOp.icmp Sea.Pred.eq 32) [21, 21] true "40:11",
      Instr.pure 36 (PureOp.bin BinK.xor 64) [22, 23] true "41:11",
      Instr.pure 37 (PureOp.bin BinK.xor 64) [36, 24] true "42:11",
      Instr.pure 38 (PureOp.icmp Sea.Pred.eq 64) [37, 37] true "43:11",
      Instr.eff none (EffOp.check 1) [34] false "44:5",
      Instr.eff none (EffOp.check 2) [35] false "45:5",
      Instr.eff none (EffOp.check 3) [38] false "46:5"],
      term := Term.halt "47:5" }] }

#guard checked memsText == some memsCore

namespace GenMems

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : Mem ← Sea.memNondet 0
  let v1 : BitVec 8 ← Sea.nondet 8 1
  let v2 : Bool ← Sea.nondetBool 2
  let v3 : BitVec 64 := 16#64
  let v4 : Ptr ← Sea.alloca v3 3
  let v5 : Ptr ← Sea.alloca v3 4
  let v6 : Ptr ← Sea.alloca v3 5
  let v7 : Ptr ← Sea.alloca v3 6
  let v8 : BitVec 64 := 4#64
  let v9 : BitVec 64 := 8#64
  let v10 : Mem ← Sea.memset v0 v4 v1 v8 (tracked := true)
  let v11 : Mem ← Sea.memset v10 v5 v1 v9
  let v12 : Mem ← Sea.memmove v11 v6 v11 v4 v9 (tracked := true)
  let v13 : Mem ← Sea.memmove v12 v7 v12 v4 v8
  let v14 : Mem ← Sea.memhavoc 7 v13 v5 v9 (tracked := true)
  let v15 : Bool := v14.isModified v4
  let v16 : Bool := v14.isModified v5
  let v17 : Bool := v14.isModified v6
  let v18 : Bool := v14.isModified v7
  let v19 : Mem ← Sea.memhavoc 8 v14 v7 v8
  let v20 : Bool := v19.isModified v7
  let v21 : BitVec 32 ← Sea.load 4 v19 v4
  let v22 : BitVec 64 ← Sea.load 8 v19 v5
  let v23 : BitVec 64 ← Sea.load 8 v19 v6
  let v24 : BitVec 64 ← Sea.load 8 v19 v7
  let v25 : Ptr ← Sea.ptrNondet 9
  let v26 : Bool := v1 != v1
  let v27 : Bool := v26 ^^ v2
  Sea.assume v27
  Sea.check 0 v2
  let v28 : Bool := v25 == v25
  let v29 : Bool := v15 ^^ v16
  let v30 : Bool := v29 ^^ v17
  let v31 : Bool := v30 ^^ v18
  let v32 : Bool := v31 ^^ v20
  let v33 : Bool := v32 ^^ v28
  let v34 : Bool := v33 == v33
  let v35 : Bool := v21 == v21
  let v36 : BitVec 64 := v22 ^^^ v23
  let v37 : BitVec 64 := v36 ^^^ v24
  let v38 : Bool := v37 == v37
  Sea.check 1 v34
  Sea.check 2 v35
  Sea.check 3 v38
  pure ()

end GenMems

#guard_generated memsText in GenMems

set_option maxHeartbeats 20000 in
theorem mems_denote_gen : memsCore.denote = GenMems.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace
#guard traceOf memsCore Oracle.zero ==
  (#["4:10 = 0",
    "5:10 = 0",
    "6:10 = 16",
    "7:10 = &stack.3[0]",
    "8:10 = &stack.4[0]",
    "9:10 = &stack.5[0]",
    "10:10 = &stack.6[0]",
    "11:10 = 4",
    "12:10 = 8",
    "18:11 = 1",
    "19:11 = 1",
    "20:11 = 1",
    "21:11 = 0",
    "23:11 = 0",
    "24:11 = 0",
    "25:11 = 0",
    "26:11 = 0",
    "27:11 = 0",
    "28:11 = &nondet.9[0]",
    "29:11 = 0",
    "30:11 = 0"],
   "31:5", "assume-blocked")

-- sea-run --missing=zero --trace with the input file below
#guard traceOf memsCore (oracleOf "1=0x5a
2=1
7@stack.4+3=0x42
8@stack.6+1=0x99
0@stack.6+5=0x55
") ==
  (#["4:10 = 90",
    "5:10 = 1",
    "6:10 = 16",
    "7:10 = &stack.3[0]",
    "8:10 = &stack.4[0]",
    "9:10 = &stack.5[0]",
    "10:10 = &stack.6[0]",
    "11:10 = 4",
    "12:10 = 8",
    "18:11 = 1",
    "19:11 = 1",
    "20:11 = 1",
    "21:11 = 0",
    "23:11 = 0",
    "24:11 = 1515870810",
    "25:11 = 1107296256",
    "26:11 = 1515870810",
    "27:11 = 93458488400128",
    "28:11 = &nondet.9[0]",
    "29:11 = 0",
    "30:11 = 1",
    "33:11 = 1",
    "34:11 = 0",
    "35:11 = 1",
    "36:11 = 1",
    "37:11 = 1",
    "38:11 = 0",
    "39:11 = 1",
    "40:11 = 1",
    "41:11 = 408574554",
    "42:11 = 93458896962394",
    "43:11 = 1"],
   "47:5", "halted")

/-! ## `ends` -/

def endsText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"ends\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"s\", site = 0 : i64}> : () -> i8
    %1 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 2 : i64}> : (i64) -> !sea.ptr<64>
    %4 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %5 = \"sea.icmp\"(%0, %4) <{predicate = 0 : i64}> : (i8, i8) -> i1
    \"sea.cond_br\"(%5)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^bb1:  // pred: ^bb0
    %6 = \"sea.ptr.to_int\"(%2) : (!sea.ptr<64>) -> i64
    \"sea.halt\"() : () -> ()
  ^bb2:  // pred: ^bb0
    %7 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
    %8 = \"sea.icmp\"(%0, %7) <{predicate = 0 : i64}> : (i8, i8) -> i1
    \"sea.cond_br\"(%8, %0, %2)[^bb3, ^bb4] <{operandSegmentSizes = array<i32: 1, 0, 2>}> : (i1, i8, !sea.ptr<64>) -> ()
  ^bb3:  // pred: ^bb2
    %9 = \"sea.ptr.from_int\"(%1) : (i64) -> !sea.ptr<64>
    \"sea.halt\"() : () -> ()
  ^bb4(%10: i8, %11: !sea.ptr<64>):  // pred: ^bb2
    %12 = \"sea.const\"() <{value = 2 : i8}> : () -> i8
    %13 = \"sea.icmp\"(%10, %12) <{predicate = 0 : i64}> : (i8, i8) -> i1
    \"sea.cond_br\"(%13)[^bb5, ^bb6] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^bb5:  // pred: ^bb4
    %14 = \"sea.ptr.cmp\"(%11, %3) <{predicate = 6 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
    \"sea.halt\"() : () -> ()
  ^bb6:  // pred: ^bb4
    %15 = \"sea.const\"() <{value = 3 : i8}> : () -> i8
    %16 = \"sea.icmp\"(%10, %15) <{predicate = 0 : i64}> : (i8, i8) -> i1
    \"sea.cond_br\"(%16)[^bb7, ^bb8] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^bb7:  // pred: ^bb6
    \"sea.unreachable\"() : () -> ()
  ^bb8:  // pred: ^bb6
    %17 = \"sea.const\"() <{value = 4 : i8}> : () -> i8
    %18 = \"sea.icmp\"(%10, %17) <{predicate = 1 : i64}> : (i8, i8) -> i1
    \"sea.assume\"(%18) : (i1) -> ()
    %19 = \"sea.const\"() <{value = 5 : i8}> : () -> i8
    %20 = \"sea.icmp\"(%10, %19) <{predicate = 1 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%20) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()

"

def endsCore : Prog :=
  { slots := 21, blocks := #[
    { params := [], observe := [], body := [
      Instr.eff (some 0) (EffOp.nondet 8 0) [] true "3:10",
      Instr.pure 1 (PureOp.const (Val.bv 64 8#64)) [] true "4:10",
      Instr.eff (some 2) (EffOp.alloca 1) [1] true "5:10",
      Instr.eff (some 3) (EffOp.alloca 2) [1] true "6:10",
      Instr.pure 4 (PureOp.const (Val.bv 8 0#8)) [] true "7:10",
      Instr.pure 5 (PureOp.icmp Sea.Pred.eq 8) [0, 4] true "8:10"],
      term := Term.condBr 5 1 [] 2 [] },
    { params := [], observe := [], body := [
      Instr.eff (some 6) EffOp.ptrToInt [2] true "11:10"],
      term := Term.halt "12:5" },
    { params := [], observe := [], body := [
      Instr.pure 7 (PureOp.const (Val.bv 8 1#8)) [] true "14:10",
      Instr.pure 8 (PureOp.icmp Sea.Pred.eq 8) [0, 7] true "15:10"],
      term := Term.condBr 8 3 [] 4 [0, 2] },
    { params := [], observe := [], body := [
      Instr.eff (some 9) EffOp.ptrFromInt [1] true "18:10"],
      term := Term.halt "19:5" },
    { params := [10, 11], observe := [(10, "20:8"), (11, "20:17")], body := [
      Instr.pure 12 (PureOp.const (Val.bv 8 2#8)) [] true "21:11",
      Instr.pure 13 (PureOp.icmp Sea.Pred.eq 8) [10, 12] true "22:11"],
      term := Term.condBr 13 5 [] 6 [] },
    { params := [], observe := [], body := [
      Instr.eff (some 14) (EffOp.ptrCmp Sea.Pred.ult) [11, 3] true "25:11"],
      term := Term.halt "26:5" },
    { params := [], observe := [], body := [
      Instr.pure 15 (PureOp.const (Val.bv 8 3#8)) [] true "28:11",
      Instr.pure 16 (PureOp.icmp Sea.Pred.eq 8) [10, 15] true "29:11"],
      term := Term.condBr 16 7 [] 8 [] },
    { params := [], observe := [], body := [],
      term := Term.unreachable "32:5" },
    { params := [], observe := [], body := [
      Instr.pure 17 (PureOp.const (Val.bv 8 4#8)) [] true "34:11",
      Instr.pure 18 (PureOp.icmp Sea.Pred.ne 8) [10, 17] true "35:11",
      Instr.eff none EffOp.assume [18] false "36:5",
      Instr.pure 19 (PureOp.const (Val.bv 8 5#8)) [] true "37:11",
      Instr.pure 20 (PureOp.icmp Sea.Pred.ne 8) [10, 19] true "38:11",
      Instr.eff none (EffOp.check 0) [20] false "39:5"],
      term := Term.halt "40:5" }] }

#guard checked endsText == some endsCore

namespace GenEnds

/-- `^bb1`. -/
def bb1 (v2 : Ptr) : Sea Unit := do
  let v6 : BitVec 64 ← Sea.ptrToInt v2
  pure ()

/-- `^bb3`. -/
def bb3 (v1 : BitVec 64) : Sea Unit := do
  let v9 : Ptr ← Sea.ptrFromInt v1
  pure ()

/-- `^bb5`. -/
def bb5 (v3 : Ptr) (v11 : Ptr) : Sea Unit := do
  let v14 : Bool ← Sea.ptrCmp .ult v11 v3
  pure ()

/-- `^bb7`. -/
def bb7 : Sea Unit := do
  Sea.unreachable

/-- `^bb8`. -/
def bb8 (v10 : BitVec 8) : Sea Unit := do
  let v17 : BitVec 8 := 4#8
  let v18 : Bool := v10 != v17
  Sea.assume v18
  let v19 : BitVec 8 := 5#8
  let v20 : Bool := v10 != v19
  Sea.check 0 v20
  pure ()

/-- `^bb6`. -/
def bb6 (v10 : BitVec 8) : Sea Unit := do
  let v15 : BitVec 8 := 3#8
  let v16 : Bool := v10 == v15
  if v16 then
    bb7
  else
    bb8 v10

/-- `^bb4(%10, %11)`. -/
def bb4 (v10 : BitVec 8) (v11 : Ptr) (v3 : Ptr) : Sea Unit := do
  let v12 : BitVec 8 := 2#8
  let v13 : Bool := v10 == v12
  if v13 then
    bb5 v3 v11
  else
    bb6 v10

/-- `^bb2`. -/
def bb2 (v0 : BitVec 8) (v1 : BitVec 64) (v2 : Ptr) (v3 : Ptr) : Sea Unit := do
  let v7 : BitVec 8 := 1#8
  let v8 : Bool := v0 == v7
  if v8 then
    bb3 v1
  else
    bb4 v0 v2 v3

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : BitVec 8 ← Sea.nondet 8 0
  let v1 : BitVec 64 := 8#64
  let v2 : Ptr ← Sea.alloca v1 1
  let v3 : Ptr ← Sea.alloca v1 2
  let v4 : BitVec 8 := 0#8
  let v5 : Bool := v0 == v4
  if v5 then
    bb1 v2
  else
    bb2 v0 v1 v2 v3

end GenEnds

#guard_generated endsText in GenEnds

set_option maxHeartbeats 20000 in
theorem ends_denote_gen : endsCore.denote = GenEnds.bb0 := by kernel_rfl

-- sea-run --missing=zero --trace with the input file below
#guard traceOf endsCore (oracleOf "0=0
") ==
  (#["3:10 = 0",
    "4:10 = 8",
    "5:10 = &stack.1[0]",
    "6:10 = &stack.2[0]",
    "7:10 = 0",
    "8:10 = 1"],
   "11:10", "error")

-- sea-run --missing=zero --trace with the input file below
#guard traceOf endsCore (oracleOf "0=1
") ==
  (#["3:10 = 1",
    "4:10 = 8",
    "5:10 = &stack.1[0]",
    "6:10 = &stack.2[0]",
    "7:10 = 0",
    "8:10 = 0",
    "14:10 = 1",
    "15:10 = 1"],
   "18:10", "error")

-- sea-run --missing=zero --trace with the input file below
#guard traceOf endsCore (oracleOf "0=2
") ==
  (#["3:10 = 2",
    "4:10 = 8",
    "5:10 = &stack.1[0]",
    "6:10 = &stack.2[0]",
    "7:10 = 0",
    "8:10 = 0",
    "14:10 = 1",
    "15:10 = 0",
    "20:8 = 2",
    "20:17 = &stack.1[0]",
    "21:11 = 2",
    "22:11 = 1"],
   "25:11", "error")

-- sea-run --missing=zero --trace with the input file below
#guard traceOf endsCore (oracleOf "0=3
") ==
  (#["3:10 = 3",
    "4:10 = 8",
    "5:10 = &stack.1[0]",
    "6:10 = &stack.2[0]",
    "7:10 = 0",
    "8:10 = 0",
    "14:10 = 1",
    "15:10 = 0",
    "20:8 = 3",
    "20:17 = &stack.1[0]",
    "21:11 = 2",
    "22:11 = 0",
    "28:11 = 3",
    "29:11 = 1"],
   "32:5", "assume-blocked")

-- sea-run --missing=zero --trace with the input file below
#guard traceOf endsCore (oracleOf "0=4
") ==
  (#["3:10 = 4",
    "4:10 = 8",
    "5:10 = &stack.1[0]",
    "6:10 = &stack.2[0]",
    "7:10 = 0",
    "8:10 = 0",
    "14:10 = 1",
    "15:10 = 0",
    "20:8 = 4",
    "20:17 = &stack.1[0]",
    "21:11 = 2",
    "22:11 = 0",
    "28:11 = 3",
    "29:11 = 0",
    "34:11 = 4",
    "35:11 = 0"],
   "36:5", "assume-blocked")

-- sea-run --missing=zero --trace with the input file below
#guard traceOf endsCore (oracleOf "0=5
") ==
  (#["3:10 = 5",
    "4:10 = 8",
    "5:10 = &stack.1[0]",
    "6:10 = &stack.2[0]",
    "7:10 = 0",
    "8:10 = 0",
    "14:10 = 1",
    "15:10 = 0",
    "20:8 = 5",
    "20:17 = &stack.1[0]",
    "21:11 = 2",
    "22:11 = 0",
    "28:11 = 3",
    "29:11 = 0",
    "34:11 = 4",
    "35:11 = 1",
    "37:11 = 5",
    "38:11 = 0"],
   "39:5", "assert-failed")

-- sea-run --missing=zero --trace with the input file below
#guard traceOf endsCore (oracleOf "0=6
") ==
  (#["3:10 = 6",
    "4:10 = 8",
    "5:10 = &stack.1[0]",
    "6:10 = &stack.2[0]",
    "7:10 = 0",
    "8:10 = 0",
    "14:10 = 1",
    "15:10 = 0",
    "20:8 = 6",
    "20:17 = &stack.1[0]",
    "21:11 = 2",
    "22:11 = 0",
    "28:11 = 3",
    "29:11 = 0",
    "34:11 = 4",
    "35:11 = 1",
    "37:11 = 5",
    "38:11 = 1"],
   "40:5", "halted")

end SeaBed.Tests.DeepOps
