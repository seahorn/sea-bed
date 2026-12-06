-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Parse
import SeaBed.Deep.Check
import SeaBed.Deep.Inputs
import SeaBed.Deep.KernelRfl
import SeaBed.Deep.GenGuard
import SeaBed.Deep.Gen
import SeaBed.Deep.Passive
import SeaBed.Deep.PassivePrint
import SeaBed.Deep.CertMultiElab

/-!
# `sea.box.set` in the deep embedding, against the generator and sea-run

Two small programs with `sea.box.set` (sea-mlir's docs/design/BoxSet.md
at 067e18ac), in MLIR's generic form as `sea-opt --mlir-print-op-generic`
prints them: a tracked set of a symbolic number of cells over the data
byte memory, on an object that holds a pointer, and a set of stride 4
over a keyed shadow memory, whose body reads an outer value. For each,
as in `SeaBed.Tests.BoxAll`:

1. its core (`Prog`), checked to be what the parser and checker give:
   the set is one `EffOp.boxSet` / `EffOp.kboxSet`, with its body in
   slots of its own and the outer values it reads as operands after the
   count;
2. the defs `sea-bed-gen` writes for it (`Sea.boxSet`, `Sea.kboxSet`),
   checked by `#guard_generated`, and the imports of the whole generated
   file, plain and traced;
3. `core.denote = bb0` by `kernel_rfl`;
4. the evaluator's traced runs (`Prog.runTrAt`) on the all-zero oracle
   and on input files: the value lines (the index and the body's values
   at every written cell), the end location and the status, each copied
   from `sea-run --missing=zero --trace` on the same text and inputs
   (sea-run prints `"<file>":L:C`, here `L:C`), and the outcome of each
   error run.

Then the passive form, the checker's refusals (sea-mlir's verifier and
`verifyShadowMemories`, and what sea-bed does not model), the refusals of
the passive printer and the certificates, and the lemmas of
`SeaBed.Shallow.BoxSet` on small sets.

To update this file after a change: `#guard_generated` prints the
generator's text when it fails; `#eval checked <name>Text` prints the
core; the traces come from `sea-run --missing=zero --trace
[--input-file=F]` on the program text with `\"` unescaped.
-/

-- the generated defs bind values they do not use
set_option linter.unusedVariables false

namespace SeaBed.Tests.BoxSet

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

/-- The generator's problems with the program of a module text. -/
def genProblems (text : String) : Array String :=
  match parsePrograms text with
  | .ok #[p] => (genProgram p "X").problems
  | _ => #["parse"]

/-- The whole file `sea-bed-gen` writes for a module text, plain or
traced. -/
def genSource (text : String) (trace : Bool := false) : String :=
  match parsePrograms text with
  | .ok #[p] => ((genProgram p "X" trace).source).getD ""
  | _ => ""

/-- The oracle of a sea-run input file. -/
def oracleOf (text : String) : Oracle :=
  match Inputs.parse text with
  | .ok i => Oracle.ofInputs i
  | .error _ => Oracle.zero

/-- The value lines, the end location and the sea-run status word of a
traced run. -/
def traceAt (p : Prog) (o : Oracle) : Array String × String × String :=
  let (r, l) := p.runTrAt 1000000 o .empty {}
  (l.values, l.last, match r with | .ok _ => "halted" | .error e => e.seaRunStatus)

/-- The outcome of a run that ends early, or none for a halt. -/
def outcome (p : Prog) (o : Oracle) : Option Outcome :=
  match p.run o .empty with
  | .ok _ => none
  | .error e => some e

/-- The modules a generated file must import for the names it uses: a
guard against a generated file that does not elaborate because a module
is missing from its header (each name, then the module that defines it). -/
def neededImports : List (String × String) :=
  [("Sea.boxSet ", "SeaBed.Shallow.BoxSet"), ("Sea.kboxSet ", "SeaBed.Shallow.BoxSet"),
   ("Sea.boxSetCells ", "SeaBed.Shallow.BoxSet"), ("Sea.boxSetTraced ", "SeaBed.Deep.Trace"),
   ("KMem", "SeaBed.Shallow.KMem"), ("KAddr.", "SeaBed.Shallow.KMem"),
   ("Sea.boxAll", "SeaBed.Shallow.Box"), ("cellsOf ", "SeaBed.Shallow.MemFill"),
   ("Sea.loop ", "SeaBed.Shallow.Loop"), ("SeaTr", "SeaBed.Deep.Trace"),
   ("Sea.observe ", "SeaBed.Deep.Trace")]

/-- Whether the generated file `src` imports, in its header, the module
of every name of `neededImports` it uses. -/
def importsCover (src : String) : Bool :=
  let (header, rest) := match src.splitOn "\nset_option " with
    | h :: r => (h, "\nset_option ".intercalate r)
    | [] => ("", "")
  !src.isEmpty && neededImports.all fun (name, m) =>
    (rest.splitOn name).length == 1 || (header.splitOn s!"\nimport {m}\n").length == 2

/-! ## `ramp`

A tracked set of `n` cells (a nondet) of the data byte memory, cell `t`
of an 8-byte object getting `3 t`, after a store of a pointer in the
object's first 8 bytes. The program reads the byte at offset 3 and
asserts that it is 9 and that the object is marked modified. With
`n = 4` the set clears the pointer's pieces in cells 0 to 3 and writes
9 at offset 3 (halted); with `n = 3` cell 3 still holds a piece of the
pointer, and the load of it as an integer is a `limit` error; with
`n = 0` nothing is written or marked, the same error; with `n = 9` the
set is out of bounds, an error at the set, before any cell is written or
the body is evaluated. -/

def rampText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"ramp\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"n\", site = 0 : i64}> : () -> i64
    %1 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %2 = \"sea.const\"() <{value = 3 : i64}> : () -> i64
    %3 = \"sea.mem.nondet\"() <{name = \"m\", site = 1 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %4 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 2 : i64}> : (i64) -> !sea.ptr<64>
    %5 = \"sea.store\"(%3, %4, %4) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %6 = \"sea.box.set\"(%5, %4, %0) <{inplace, stride = 1 : i64, tracked}> ({
    ^bb0(%arg0: i64):
      %12 = \"sea.mul\"(%arg0, %2) : (i64, i64) -> i64
      %13 = \"sea.trunc\"(%12) : (i64) -> i8
      \"sea.yield\"(%13) : (i8) -> ()
    }) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %7 = \"sea.ptr.add\"(%4, %2) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %8 = \"sea.load\"(%6, %7) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %9 = \"sea.const\"() <{value = 9 : i8}> : () -> i8
    %10 = \"sea.icmp\"(%8, %9) <{predicate = 0 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%10) : (i1) -> ()
    %11 = \"sea.mem.is_modified\"(%6, %4) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    \"sea.assert\"(%11) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def rampCore : Prog :=
  { slots := 12,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.eff (some 0) (EffOp.nondet 64 0) [] true "3:10",
                           Instr.pure 1 (PureOp.const (Val.bv 64 8#64)) [] true "4:10",
                           Instr.pure 2 (PureOp.const (Val.bv 64 3#64)) [] true "5:10",
                           Instr.eff (some 3) (EffOp.memNondet 1) [] false "6:10",
                           Instr.eff (some 4) (EffOp.alloca 2) [1] true "7:10",
                           Instr.eff (some 5) (EffOp.storePtr false) [3, 4, 4] false "8:10",
                           Instr.eff
                             (some 6)
                             (EffOp.boxSet
                               { slots := 4,
                                 ncaps := 1,
                                 idx := 1,
                                 idxLoc := "10:10",
                                 ops := [{ dst := 2,
                                           op := PureOp.bin (BinK.mul) 64,
                                           args := [1, 0],
                                           loc := "11:13" },
                                         { dst := 3, op := PureOp.trunc 64 8, args := [2], loc := "12:13" }],
                                 yield := 3 }
                               true)
                             [5, 4, 0, 2]
                             false
                             "9:10",
                           Instr.pure 7 (PureOp.ptrAdd) [4, 2] true "15:10",
                           Instr.eff (some 8) (EffOp.load 1) [6, 7] true "16:10",
                           Instr.pure 9 (PureOp.const (Val.bv 8 9#8)) [] true "17:10",
                           Instr.pure 10 (PureOp.icmp (Sea.Pred.eq) 8) [8, 9] true "18:11",
                           Instr.eff none (EffOp.check 0) [10] false "19:5",
                           Instr.pure 11 (PureOp.isModified) [6, 4] true "20:11",
                           Instr.eff none (EffOp.check 1) [11] false "21:5"],
                  term := Term.halt "22:5" }] }

#guard checked rampText == some rampCore

namespace GenRamp

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : BitVec 64 ← Sea.nondet 64 0
  let v1 : BitVec 64 := 8#64
  let v2 : BitVec 64 := 3#64
  let v3 : Mem ← Sea.memNondet 1
  let v4 : Ptr ← Sea.alloca v1 2
  let v5 : Mem ← Sea.storePtr v3 v4 v4
  let v6 : Mem ← Sea.boxSet v5 v4 v0 true fun varg0 =>
    let v12 : BitVec 64 := varg0 * v2
    let v13 : BitVec 8 := v12.setWidth 8
    v13
  let v7 : Ptr := v4.add v2
  let v8 : BitVec 8 ← Sea.load 1 v6 v7
  let v9 : BitVec 8 := 9#8
  let v10 : Bool := v8 == v9
  Sea.check 0 v10
  let v11 : Bool := v6.isModified v4
  Sea.check 1 v11
  pure ()

end GenRamp

#guard_generated rampText in GenRamp

theorem ramp_denote_gen : rampCore.denote = GenRamp.bb0 := by kernel_rfl

-- the whole generated file, plain and traced, imports what it uses
#guard importsCover (genSource rampText)
#guard importsCover (genSource rampText (trace := true))
-- and the guard sees a missing import
#guard !importsCover ((genSource rampText).replace "import SeaBed.Shallow.BoxSet\n" "")

-- sea-run --missing=zero --trace
#guard traceAt rampCore Oracle.zero ==
  (#["3:10 = 0", "4:10 = 8", "5:10 = 3", "7:10 = &stack.2[0]", "15:10 = &stack.2[3]"],
   "16:10", "error")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt rampCore (oracleOf "0=4
") ==
  (#["3:10 = 4", "4:10 = 8", "5:10 = 3", "7:10 = &stack.2[0]", "10:10 = 0", "11:13 = 0",
    "12:13 = 0", "10:10 = 1", "11:13 = 3", "12:13 = 3", "10:10 = 2", "11:13 = 6", "12:13 = 6",
    "10:10 = 3", "11:13 = 9", "12:13 = 9", "15:10 = &stack.2[3]", "16:10 = 9", "17:10 = 9",
    "18:11 = 1", "20:11 = 1"],
   "22:5", "halted")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt rampCore (oracleOf "0=3
") ==
  (#["3:10 = 3", "4:10 = 8", "5:10 = 3", "7:10 = &stack.2[0]", "10:10 = 0", "11:13 = 0",
    "12:13 = 0", "10:10 = 1", "11:13 = 3", "12:13 = 3", "10:10 = 2", "11:13 = 6", "12:13 = 6",
    "15:10 = &stack.2[3]"],
   "16:10", "error")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt rampCore (oracleOf "0=9
") ==
  (#["3:10 = 9", "4:10 = 8", "5:10 = 3", "7:10 = &stack.2[0]"],
   "9:10", "error")

-- the kinds of the errors: a pointer piece read as an integer, and the
-- set out of bounds
#guard outcome rampCore Oracle.zero == some .limit
#guard outcome rampCore (oracleOf "0=3\n") == some .limit
#guard outcome rampCore (oracleOf "0=9\n") == some (.memError .oob)

/-! ## `kstride`

A set of 3 cells of stride 4 over a keyed shadow memory of `i16` cells
(every cell 7 before), from a 4-byte object: cell `4 t` gets `t + b`
with `b` a nondet read outside the body. The cells at 4 and 8 are past
the object, which a shadow memory does not check. The program reads the
cell at offset `i` (a nondet) and asserts that it is not 9: with `b = 7`
and `i = 8` it is (assert-failed); offset 6 is between written cells and
keeps 7; offset 4 holds `1 + b`. -/

def kstrideText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"kstride\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"b\", site = 0 : i64}> : () -> i16
    %1 = \"sea.nondet\"() <{callee = \"i\", site = 1 : i64}> : () -> i64
    %2 = \"sea.const\"() <{value = 7 : i16}> : () -> i16
    %3 = \"sea.mem.const\"(%2) <{shadow}> : (i16) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %4 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %5 = \"sea.alloca\"(%4) <{align = 8 : i64, site = 2 : i64}> : (i64) -> !sea.ptr<64>
    %6 = \"sea.const\"() <{value = 3 : i64}> : () -> i64
    %7 = \"sea.box.set\"(%3, %5, %6) <{inplace, stride = 4 : i64}> ({
    ^bb0(%arg0: i64):
      %12 = \"sea.trunc\"(%arg0) : (i64) -> i16
      %13 = \"sea.add\"(%12, %0) : (i16, i16) -> i16
      \"sea.yield\"(%13) : (i16) -> ()
    }) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i16, keyed>
    %8 = \"sea.ptr.add\"(%5, %1) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %9 = \"sea.load\"(%7, %8) : (!sea.mem<!sea.ptr<64>, i16, keyed>, !sea.ptr<64>) -> i16
    %10 = \"sea.const\"() <{value = 9 : i16}> : () -> i16
    %11 = \"sea.icmp\"(%9, %10) <{predicate = 1 : i64}> : (i16, i16) -> i1
    \"sea.assert\"(%11) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

def kstrideCore : Prog :=
  { slots := 12,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.eff (some 0) (EffOp.nondet 16 0) [] true "3:10",
                           Instr.eff (some 1) (EffOp.nondet 64 1) [] true "4:10",
                           Instr.pure 2 (PureOp.const (Val.bv 16 7#16)) [] true "5:10",
                           Instr.pure
                             3
                             (PureOp.kmemConst { keyIdx := false, cell := 16, keyed := true, shadow := true })
                             [2]
                             false
                             "6:10",
                           Instr.pure 4 (PureOp.const (Val.bv 64 4#64)) [] true "7:10",
                           Instr.eff (some 5) (EffOp.alloca 2) [4] true "8:10",
                           Instr.pure 6 (PureOp.const (Val.bv 64 3#64)) [] true "9:10",
                           Instr.eff
                             (some 7)
                             (EffOp.kboxSet
                               { keyIdx := false, cell := 16, keyed := true, shadow := true }
                               2
                               { slots := 4,
                                 ncaps := 1,
                                 idx := 1,
                                 idxLoc := "11:10",
                                 ops := [{ dst := 2, op := PureOp.trunc 64 16, args := [1], loc := "12:13" },
                                         { dst := 3,
                                           op := PureOp.bin (BinK.add) 16,
                                           args := [2, 0],
                                           loc := "13:13" }],
                                 yield := 3 })
                             [3, 5, 6, 0]
                             false
                             "10:10",
                           Instr.pure 8 (PureOp.ptrAdd) [5, 1] true "16:10",
                           Instr.eff
                             (some 9)
                             (EffOp.kload { keyIdx := false, cell := 16, keyed := true, shadow := true } 1)
                             [7, 8]
                             true
                             "17:10",
                           Instr.pure 10 (PureOp.const (Val.bv 16 9#16)) [] true "18:11",
                           Instr.pure
                             11
                             (PureOp.icmp (Sea.Pred.ne) 16)
                             [9, 10]
                             true
                             "19:11",
                           Instr.eff none (EffOp.check 0) [11] false "20:5"],
                  term := Term.halt "21:5" }] }

#guard checked kstrideText == some kstrideCore

namespace GenKstride

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let v0 : BitVec 16 ← Sea.nondet 16 0
  let v1 : BitVec 64 ← Sea.nondet 64 1
  let v2 : BitVec 16 := 7#16
  let v3 : (KMem 16) := KMem.const v2
  let v4 : BitVec 64 := 4#64
  let v5 : Ptr ← Sea.alloca v4 2
  let v6 : BitVec 64 := 3#64
  let v7 : (KMem 16) ← Sea.kboxSet v3 (KAddr.shadow v5) v6 2 fun varg0 =>
    let v12 : BitVec 16 := varg0.setWidth 16
    let v13 : BitVec 16 := v12 + v0
    v13
  let v8 : Ptr := v5.add v1
  let v9 : BitVec 16 ← Sea.kload 1 v7 (KAddr.shadow v8)
  let v10 : BitVec 16 := 9#16
  let v11 : Bool := v9 != v10
  Sea.check 0 v11
  pure ()

end GenKstride

#guard_generated kstrideText in GenKstride

theorem kstride_denote_gen : kstrideCore.denote = GenKstride.bb0 := by kernel_rfl

#guard importsCover (genSource kstrideText)
#guard importsCover (genSource kstrideText (trace := true))

-- sea-run --missing=zero --trace
#guard traceAt kstrideCore Oracle.zero ==
  (#["3:10 = 0", "4:10 = 0", "5:10 = 7", "7:10 = 4", "8:10 = &stack.2[0]", "9:10 = 3", "11:10 = 0",
    "12:13 = 0", "13:13 = 0", "11:10 = 1", "12:13 = 1", "13:13 = 1", "11:10 = 2", "12:13 = 2",
    "13:13 = 2", "16:10 = &stack.2[0]", "17:10 = 0", "18:11 = 9", "19:11 = 1"],
   "21:5", "halted")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt kstrideCore (oracleOf "0=7
1=8
") ==
  (#["3:10 = 7", "4:10 = 8", "5:10 = 7", "7:10 = 4", "8:10 = &stack.2[0]", "9:10 = 3", "11:10 = 0",
    "12:13 = 0", "13:13 = 7", "11:10 = 1", "12:13 = 1", "13:13 = 8", "11:10 = 2", "12:13 = 2",
    "13:13 = 9", "16:10 = &stack.2[8] oob", "17:10 = 9", "18:11 = 9", "19:11 = 0"],
   "20:5", "assert-failed")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt kstrideCore (oracleOf "0=2
1=6
") ==
  (#["3:10 = 2", "4:10 = 6", "5:10 = 7", "7:10 = 4", "8:10 = &stack.2[0]", "9:10 = 3", "11:10 = 0",
    "12:13 = 0", "13:13 = 2", "11:10 = 1", "12:13 = 1", "13:13 = 3", "11:10 = 2", "12:13 = 2",
    "13:13 = 4", "16:10 = &stack.2[6] oob", "17:10 = 7", "18:11 = 9", "19:11 = 1"],
   "21:5", "halted")

-- sea-run --missing=zero --trace --input-file (the text below)
#guard traceAt kstrideCore (oracleOf "0=5
1=4
") ==
  (#["3:10 = 5", "4:10 = 4", "5:10 = 7", "7:10 = 4", "8:10 = &stack.2[0]", "9:10 = 3", "11:10 = 0",
    "12:13 = 0", "13:13 = 5", "11:10 = 1", "12:13 = 1", "13:13 = 6", "11:10 = 2", "12:13 = 2",
    "13:13 = 7", "16:10 = &stack.2[4] end", "17:10 = 6", "18:11 = 9", "19:11 = 1"],
   "21:5", "halted")

/-! ## The passive form

The passive form covers `sea.box.set` (its guard and value,
`EffOp.eval_eq_guard_boxSet`, `EffOp.eval_eq_guard_kboxSet`): on these
runs its outcome is the evaluator's. -/

/-- Whether the passive form's outcome is the evaluator's on `o`. -/
def passiveAgrees (p : Prog) (o : Oracle) : Bool :=
  match (passivize p).outcome o .empty, p.run o .empty with
  | .ok _, .ok _ => true
  | .error e, .error e' => e == e'
  | _, _ => false

#guard ["", "0=4\n", "0=3\n", "0=9\n"].all fun i => passiveAgrees rampCore (oracleOf i)
#guard ["", "0=7\n1=8\n", "0=2\n1=6\n"].all fun i => passiveAgrees kstrideCore (oracleOf i)

/-! ## The checker's refusals

What sea-mlir's verifier refuses (`BoxSetOp::verifyRegions`,
`boxSetBodyRefusal`, lib/Dialect/Sea/SeaOps.cpp at 067e18ac) and
`verifyShadowMemories` (`box-set.stride-layout`), and what sea-bed does
not model. The checker and the generator refuse the same programs. -/

/-- A program with one set of the memory `mty` (from `root`, a
`sea.mem.nondet` by default) at an alloca of 4 bytes: the set's
attributes `attrs`, the type `argTy` of its body argument `%t`, its body
ops `body` (indented by 6), its yield of `y` of type `yty`, and its
count `cnt`. The outer values `%n` (4 : i64), `%c` (true) and `%k`
(1 : i8) are defined before. -/
def setText (mty : String := "!sea.mem<!sea.ptr<64>, i8>") (attrs : String := "inplace, stride = 1 : i64")
    (body : String := "      %v = \"sea.trunc\"(%t) : (i64) -> i8") (y : String := "%v")
    (yty : String := "i8") (argTy : String := "i64") (cnt : String := "%n")
    (root : String := "\"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : ()") : String :=
  "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"r\"}> ({
    %n = \"sea.const\"() <{value = 4 : i64}> : () -> i64
    %c = \"sea.const\"() <{value = true}> : () -> i1
    %k = \"sea.const\"() <{value = 1 : i8}> : () -> i8
    %j = \"sea.const\"() <{value = 4 : i32}> : () -> i32
    %a = \"sea.alloca\"(%n) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %m = " ++ root ++ " -> " ++ mty ++ "
    %s = \"sea.box.set\"(%m, %a, " ++ cnt ++ ") <{" ++ attrs ++ "}> ({
    ^bb0(%t: " ++ argTy ++ "):
" ++ body ++ "
      \"sea.yield\"(" ++ y ++ ") : (" ++ yty ++ ") -> ()
    }) : (" ++ mty ++ ", !sea.ptr<64>, i64) -> " ++ mty ++ "
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-- A shadow root of `i8` cells. -/
def shadowRoot : String := "\"sea.mem.const\"(%k) <{shadow}> : (i8)"

/-- Whether both the checker and the generator refuse `text` with a
problem that starts with `msg`. -/
def refused (text : String) (msg : String) : Bool :=
  (problems text).any (·.startsWith msg) && (genProblems text).any (·.startsWith msg)

/-- Whether both the checker and the generator accept `text`. -/
def accepted (text : String) : Bool := (problems text).isEmpty && (genProblems text).isEmpty

-- the frame itself, a default stride, a stride on a keyed data memory and
-- on a shadow memory of either layout, tracked on the byte memory, an
-- outer value yielded, and a count of zero cells
#guard accepted (setText)
#guard accepted (setText (attrs := "inplace"))
#guard accepted (setText (mty := "!sea.mem<!sea.ptr<64>, i8, keyed>")
  (attrs := "inplace, stride = 4611686018427387904 : i64"))
#guard accepted (setText (attrs := "inplace, stride = 16 : i64") (root := shadowRoot))
#guard accepted (setText (mty := "!sea.mem<!sea.ptr<64>, i8, keyed>")
  (attrs := "inplace, stride = 2 : i64") (root := shadowRoot))
#guard accepted (setText (attrs := "inplace, stride = 1 : i64, tracked"))
#guard accepted (setText (body := "") (y := "%k"))
-- not in place: `inplace` only promises that the old memory is dead, so
-- the set is the same (sea-run, which runs memory in place only, refuses
-- it; `SeaBed.Tests.MemValue` reads the old memory after such a set)
#guard accepted (setText (attrs := "stride = 1 : i64"))
#guard checked (setText (attrs := "stride = 1 : i64")) == checked setText
#guard (checked setText).isSome
-- box-set.stride
#guard refused (setText (attrs := "inplace, stride = 3 : i64"))
  "sea.box.set: stride must be a power of two in [1, 2^62], got 3 (box-set.stride)"
#guard refused (setText (attrs := "inplace, stride = 0 : i64"))
  "sea.box.set: stride must be a power of two in [1, 2^62], got 0 (box-set.stride)"
-- box-set.stride-layout: a stride on a data memory of the exact layout
#guard refused (setText (attrs := "inplace, stride = 2 : i64"))
  "sea.box.set with stride 2 on a data memory of the exact layout"
-- box-set.key-index
#guard refused (setText (mty := "!sea.mem<!sea.key<64>, i8>"))
  "sea.box.set of a key-indexed (pair-keyed shadow) memory"
-- box-set.layout: word layouts are not modelled
#guard refused (setText (mty := "!sea.mem<!sea.ptr<64>, i32, aligned>")) "unsupported memory"
-- tracking of a `KMem` is not modelled
#guard refused (setText (mty := "!sea.mem<!sea.ptr<64>, i8, keyed>")
  (attrs := "inplace, stride = 1 : i64, tracked")) "sea.box.set tracked on a keyed"
-- the operands
#guard refused (setText (cnt := "%j")) "sea.box.set: count %j of type i32, expected i64"
-- the body: its argument, its yield (box-set.value-type) and its ops
-- (box-set.body)
#guard refused (setText (argTy := "i32") (body := "      %v = \"sea.trunc\"(%t) : (i32) -> i8"))
  "sea.box.set: body needs one i64 argument"
#guard refused (setText (body := "      %v = \"sea.trunc\"(%t) : (i64) -> i16") (yty := "i16"))
  "sea.box.set: body must yield the memory's cell type i8, got i16 (box-set.value-type)"
#guard refused (setText (body := "      %v = \"sea.nondet\"() <{callee = \"x\", site = 3 : i64}> : () -> i8"))
  "sea.nondet not allowed in a sea.box.set body: an op with effects"
#guard refused (setText (body := "      %v = \"sea.load\"(%m, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8"))
  "sea.load not allowed in a sea.box.set body: a non-integer operand or result"
#guard refused (setText (body := "      %v = \"sea.add\"(%k, %k) <{nsw}> : (i8, i8) -> i8"))
  "sea.add not allowed in a sea.box.set body: a no-wrap promise (nsw / nuw)"
#guard refused (setText (body := "      %q = \"sea.ptr.add\"(%a, %t) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
      %v = \"sea.trunc\"(%t) : (i64) -> i8"))
  "sea.ptr.add not allowed in a sea.box.set body: a non-integer operand or result"
#guard refused (setText (body := "      %v = \"arith.addi\"(%k, %k) : (i8, i8) -> i8"))
  "arith.addi not allowed in a sea.box.set body: an op of another dialect"
#guard refused (setText (body := "      %v = \"sea.trunc\"(%w) : (i64) -> i8
      %w = \"sea.mul\"(%t, %t) : (i64, i64) -> i64"))
  "value %w is used before its definition in a sea.box.set body"
#guard refused (setText (body := "      %v = \"sea.abs\"(%k) : (i8) -> i8")) "unsupported op sea.abs"
#guard refused (setText (body := "      %r = \"sea.box.set\"(%m, %a, %n) <{inplace, stride = 1 : i64}> ({
      ^bb1(%u: i64):
        %w = \"sea.trunc\"(%u) : (i64) -> i8
        \"sea.yield\"(%w) : (i8) -> ()
      }) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
      %v = \"sea.trunc\"(%t) : (i64) -> i8"))
  "sea.box.set not allowed in a sea.box.set body: control flow or a nested region"

/-! ## The passive printer and the certificates

Neither covers `sea.box.set` yet, and both say so; the passive form
itself covers it (above). -/

/-- The passive printer's refusal of a program, if it refuses it. -/
def printRefusal (p : Prog) : Option String :=
  match PassivePrint.printPassive (passivize p) "X" with
  | .ok _ => none
  | .error e => some e

#guard (printRefusal rampCore).any (·.endsWith "sea.box.set (the passive printer does not cover it yet)")
#guard (printRefusal kstrideCore).any (·.endsWith "(the passive printer covers memories from sea.mem.nondet)")
#guard (Cert.Check.progExpr rampCore) matches .error _

/-! ## The shallow lemmas on small sets -/

-- the clamp: stride 2^62 leaves room for 4 cells; below it, `n` cells
#guard Sea.boxSetCells 5#64 62 == 4
#guard Sea.boxSetCells 5#64 3 == 5
#guard Sea.boxSetCells (BitVec.ofInt 64 (-1)) 0 == 2 ^ 64 - 1
-- sea-run's limits: 2 cells of stride 2^62 fit, 3 do not; more than 2^20
-- cells do not
#guard Sea.boxSetLimit 2 62 matches .ok ()
#guard Sea.boxSetLimit 3 62 matches .error .limit
#guard Sea.boxSetLimit (2 ^ 20 + 1) 0 matches .error .limit
-- a shadow set checks nothing else: the null pointer is a key like any other
#guard KGuard.boxSet .empty (.shadow Ptr.null) 3#64 4 matches .ok ()
-- a data set of no cell checks nothing; of one cell, the null pointer
#guard KGuard.boxSet .empty (.data Ptr.null) 0#64 4 matches .ok ()
#guard KGuard.boxSet .empty (.data Ptr.null) 1#64 4 matches .error (.memError .null)
-- a tracked set of no cell marks nothing
#guard !(Total.boxSet (Mem.const 0) ⟨.null, 0⟩ 0#64 true fun _ => 0).isModified ⟨.null, 0⟩
#guard (Total.boxSet (Mem.const 0) ⟨.null, 0⟩ 1#64 true fun _ => 0).isModified ⟨.null, 0⟩

-- hit, skip and unaligned skip in a set of stride 4 from offset 0
example (o : ObjId) (f : BitVec 64 → BitVec 16) :
    ((KMem.const 7#16).setRun o 0 2 3 f).cell o 8 = f 2#64 :=
  KMem.cell_setRun_hit _ o 0 2 3 f 2 (by decide)
example (o : ObjId) (f : BitVec 64 → BitVec 16) :
    ((KMem.const 7#16).setRun o 0 2 3 f).cell o 6 = 7#16 :=
  KMem.cell_setRun_of_unaligned _ o o 0 2 3 6 f (by decide)
example (o : ObjId) (f : BitVec 64 → BitVec 16) :
    ((KMem.const 7#16).setRun o 0 2 3 f).cell o 12 = 7#16 :=
  KMem.cell_setRun_of_outside _ o o 0 2 3 12 f (.inr (.inr (by decide)))

-- a set of no cell is the memory as it was, at any stride
example (m : KMem 16) (a : KAddr) (f : BitVec 64 → BitVec 16) :
    Sea.kboxSet m a 0#64 5 f = pure m := Sea.kboxSet_zero m a 5 f

end SeaBed.Tests.BoxSet
