-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Parse
import SeaBed.Deep.Check
import SeaBed.Deep.KernelRfl
import SeaBed.Deep.GenGuard
import SeaBed.Deep.Gen
import SeaBed.Deep.Passive

/-!
# Memory updates without `inplace` are value updates

A memory update (`sea.store`, `sea.memset`, `sea.memmove`,
`sea.memhavoc`, `sea.mem.fill`, `sea.box.set`,
`sea.mem.reset_modified`) makes a new memory from the old one. Its
`inplace` attribute only promises that the old memory is dead (sea-mlir
067e18ac, SeaOps.td), so an update without it means the same, and a later
read of the old memory reads it as it was before the update.

sea-run executes memory in place only and refuses an update without
`inplace` ("memory update without inplace; the interpreter executes
memory in place only"), so these programs have no sea-run trace to
compare with. With `inplace`, sea-run reads the current contents for a
load of the old memory and warns `interp.load-earlier-version`: the
difference by design that `SeaBed.Shallow.Memory` describes.

Each program below stores 7 at `b` and then 5 at `a`, making `%m1`,
updates `%m1` without `inplace` into `%m2`, and asserts that the cell at
`a` is still 5 in `%m1` and is the new value in `%m2`. For each update,
on the byte memory, on a keyed data memory of `i16` cells and on a
shadow memory of `i16` cells: the checker and the generator accept it,
the evaluator halts on the all-zero oracle (both asserts hold), and the
passive form agrees. One program on the byte memory updates `%m1` with
every op, each without `inplace`, and reads `%m1` after all of them; its
generated defs are checked by `#guard_generated` and by `kernel_rfl`
against the denotation, and run.
-/

-- the generated defs bind values they do not use
set_option linter.unusedVariables false

namespace SeaBed.Tests.MemValue

open SeaBed SeaBed.Deep Std.WP Lean.Order

/-- The program of a module text, resolved and checked. -/
def checked (text : String) : Option Prog :=
  match parsePrograms text with
  | .ok #[p] => (checkProgram p).prog
  | _ => none

/-- Whether both the checker and the generator accept a module text. -/
def accepted (text : String) : Bool :=
  match parsePrograms text with
  | .ok #[p] => (checkProgram p).problems.isEmpty && (genProgram p "X").problems.isEmpty
  | _ => false

/-- Whether the evaluator halts on the all-zero oracle, and the passive
form has the same outcome. -/
def haltsAndPassiveAgrees (text : String) : Bool :=
  match checked text with
  | some p =>
    (match p.run Oracle.zero .empty with | .ok _ => true | .error _ => false) &&
    (match (passivize p).outcome Oracle.zero .empty with | .ok _ => true | .error _ => false)
  | none => false

/-- The byte memory. -/
def byteMem : String := "!sea.mem<!sea.ptr<64>, i8>"
/-- A keyed memory of `i16` cells. -/
def keyedMem : String := "!sea.mem<!sea.ptr<64>, i16, keyed>"
/-- A data root (`sea.mem.nondet`, all zero on the zero oracle). -/
def dataRoot : String := "\"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : ()"
/-- A shadow root of the cells `%z` (0). -/
def shadowRoot (cty : String) : String := "\"sea.mem.const\"(%z) <{shadow}> : (" ++ cty ++ ")"

/-- A program over the memory `mty` of `cty` cells, from `root`: `%m1`
holds 7 at `b` (an 8-byte alloca) and 5 at `a` (another); `update`
defines `%m2` from `%m1`; the program asserts that the cell at `a` is 5
in `%m1` and `newv` in `%m2`. `%two` (2 : i64), `%s` (7 : i8) and the
cell constants `%old` (5), `%new` (7) and `%z` (0) are defined before. -/
def valueText (name mty cty root update : String) (newv : String := "7") : String :=
  "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"" ++ name ++ "\"}> ({
    %n = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %two = \"sea.const\"() <{value = 2 : i64}> : () -> i64
    %s = \"sea.const\"() <{value = 7 : i8}> : () -> i8
    %z = \"sea.const\"() <{value = 0 : " ++ cty ++ "}> : () -> " ++ cty ++ "
    %old = \"sea.const\"() <{value = 5 : " ++ cty ++ "}> : () -> " ++ cty ++ "
    %new = \"sea.const\"() <{value = 7 : " ++ cty ++ "}> : () -> " ++ cty ++ "
    %want = \"sea.const\"() <{value = " ++ newv ++ " : " ++ cty ++ "}> : () -> " ++ cty ++ "
    %a = \"sea.alloca\"(%n) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %b = \"sea.alloca\"(%n) <{align = 8 : i64, site = 2 : i64}> : (i64) -> !sea.ptr<64>
    %m0 = " ++ root ++ " -> " ++ mty ++ "
    %mb = \"sea.store\"(%m0, %b, %new) <{inplace}> : (" ++ mty ++ ", !sea.ptr<64>, " ++ cty ++ ") -> " ++ mty ++ "
    %m1 = \"sea.store\"(%mb, %a, %old) <{inplace}> : (" ++ mty ++ ", !sea.ptr<64>, " ++ cty ++ ") -> " ++ mty ++ "
    " ++ update ++ "
    %x = \"sea.load\"(%m1, %a) : (" ++ mty ++ ", !sea.ptr<64>) -> " ++ cty ++ "
    %y = \"sea.load\"(%m2, %a) : (" ++ mty ++ ", !sea.ptr<64>) -> " ++ cty ++ "
    %c1 = \"sea.icmp\"(%x, %old) <{predicate = 0 : i64}> : (" ++ cty ++ ", " ++ cty ++ ") -> i1
    \"sea.assert\"(%c1) : (i1) -> ()
    %c2 = \"sea.icmp\"(%y, %want) <{predicate = 0 : i64}> : (" ++ cty ++ ", " ++ cty ++ ") -> i1
    \"sea.assert\"(%c2) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-! ## Each update, on each memory -/

/-- `sea.store` of `%new` at `a`. -/
def storeOp (mty cty : String) : String :=
  "%m2 = \"sea.store\"(%m1, %a, %new) : (" ++ mty ++ ", !sea.ptr<64>, " ++ cty ++ ") -> " ++ mty

/-- `sea.memset` of 2 cells at `a` with the byte 7. -/
def memsetOp (mty : String) : String :=
  "%m2 = \"sea.memset\"(%m1, %a, %s, %two) : (" ++ mty ++ ", !sea.ptr<64>, i8, i64) -> " ++ mty

/-- `sea.memmove` of 2 cells from `b` to `a`, within `%m1`. -/
def memmoveOp (mty : String) : String :=
  "%m2 = \"sea.memmove\"(%m1, %a, %m1, %b, %two) : (" ++ mty ++ ", !sea.ptr<64>, " ++ mty ++
    ", !sea.ptr<64>, i64) -> " ++ mty

/-- `sea.memhavoc` of 2 cells at `a` (0 on the zero oracle). -/
def memhavocOp (mty : String) : String :=
  "%m2 = \"sea.memhavoc\"(%m1, %a, %two) <{site = 3 : i64}> : (" ++ mty ++ ", !sea.ptr<64>, i64) -> " ++ mty

/-- `sea.mem.fill` of two cells 7 at `a`. -/
def fillOp (mty cty : String) : String :=
  "%m2 = \"sea.mem.fill\"(%m1, %a) <{data = dense<[7, 7]> : tensor<2x" ++ cty ++ ">}> : (" ++ mty ++
    ", !sea.ptr<64>) -> " ++ mty

/-- `sea.box.set` of 2 cells at `a` to `%new`. -/
def boxSetOp (mty cty : String) : String :=
  "%m2 = \"sea.box.set\"(%m1, %a, %two) <{stride = 1 : i64}> ({
    ^bb0(%t: i64):
      \"sea.yield\"(%new) : (" ++ cty ++ ") -> ()
    }) : (" ++ mty ++ ", !sea.ptr<64>, i64) -> " ++ mty

/-- The programs of one memory: each update, with the value it leaves at
`a` (`sea.memset` writes the byte 7 into every byte of a cell, 1799 in
an `i16` cell). -/
def programs (tag mty cty root memsetv : String) : List String :=
  [valueText (tag ++ "_store") mty cty root (storeOp mty cty),
   valueText (tag ++ "_memset") mty cty root (memsetOp mty) memsetv,
   valueText (tag ++ "_memmove") mty cty root (memmoveOp mty),
   valueText (tag ++ "_memhavoc") mty cty root (memhavocOp mty) "0",
   valueText (tag ++ "_fill") mty cty root (fillOp mty cty),
   valueText (tag ++ "_boxset") mty cty root (boxSetOp mty cty)]

def bytePrograms : List String := programs "byte" byteMem "i8" dataRoot "7"
def keyedPrograms : List String := programs "keyed" keyedMem "i16" dataRoot "1799"
def shadowPrograms : List String := programs "shadow" keyedMem "i16" (shadowRoot "i16") "1799"

#guard bytePrograms.all accepted
#guard keyedPrograms.all accepted
#guard shadowPrograms.all accepted
#guard bytePrograms.all haltsAndPassiveAgrees
#guard keyedPrograms.all haltsAndPassiveAgrees
#guard shadowPrograms.all haltsAndPassiveAgrees

-- the asserts pin the values: reading `%m2` where `%m1` is read fails
-- the first assert, on every memory
#guard (bytePrograms ++ keyedPrograms ++ shadowPrograms).all fun t =>
  match checked (t.replace "%x = \"sea.load\"(%m1," "%x = \"sea.load\"(%m2,") with
  | some p => match p.run Oracle.zero .empty with
    | .error (.failed 0) => true
    | _ => false
  | none => false

/-! ## `sea.mem.reset_modified`

A tracked store at `a` makes `%m1`; a reset of `a` without `inplace`
makes `%m2`. `a` is still modified in `%m1` and no longer in `%m2`. -/

def resetText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"reset\"}> ({
    %n = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %s = \"sea.const\"() <{value = 7 : i8}> : () -> i8
    %f = \"sea.const\"() <{value = false}> : () -> i1
    %a = \"sea.alloca\"(%n) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %m0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %m1 = \"sea.store\"(%m0, %a, %s) <{inplace, tracked}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i8) -> !sea.mem<!sea.ptr<64>, i8>
    %m2 = \"sea.mem.reset_modified\"(%m1, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %x = \"sea.mem.is_modified\"(%m1, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    \"sea.assert\"(%x) : (i1) -> ()
    %y = \"sea.mem.is_modified\"(%m2, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    %c = \"sea.icmp\"(%y, %f) <{predicate = 0 : i64}> : (i1, i1) -> i1
    \"sea.assert\"(%c) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

#guard accepted resetText
#guard haltsAndPassiveAgrees resetText

/-! ## Every update of one memory, and the generator

`%m1` is updated by each op without `inplace`; each new memory is read
at `a`, and so is `%m1` after all of them. On the zero oracle the reads
are 7, 7, 7, 0, 7, 7 and then 5: the program halts. -/

def allText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"all\"}> ({
    %n = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %two = \"sea.const\"() <{value = 2 : i64}> : () -> i64
    %s = \"sea.const\"() <{value = 7 : i8}> : () -> i8
    %old = \"sea.const\"() <{value = 5 : i8}> : () -> i8
    %new = \"sea.const\"() <{value = 7 : i8}> : () -> i8
    %a = \"sea.alloca\"(%n) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %b = \"sea.alloca\"(%n) <{align = 8 : i64, site = 2 : i64}> : (i64) -> !sea.ptr<64>
    %m0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %mb = \"sea.store\"(%m0, %b, %new) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i8) -> !sea.mem<!sea.ptr<64>, i8>
    %m1 = \"sea.store\"(%mb, %a, %old) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i8) -> !sea.mem<!sea.ptr<64>, i8>
    %u1 = \"sea.memset\"(%m1, %a, %s, %two) <{tracked}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i8, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %u2 = \"sea.memmove\"(%m1, %a, %m1, %b, %two) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, !sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %u3 = \"sea.memhavoc\"(%m1, %a, %two) <{site = 3 : i64}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %u4 = \"sea.mem.fill\"(%m1, %a) <{data = dense<[7, 7]> : tensor<2xi8>}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %u5 = \"sea.box.set\"(%m1, %a, %two) <{stride = 1 : i64}> ({
    ^bb0(%t: i64):
      \"sea.yield\"(%new) : (i8) -> ()
    }) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64) -> !sea.mem<!sea.ptr<64>, i8>
    %u6 = \"sea.store\"(%m1, %a, %new) <{tracked}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i8) -> !sea.mem<!sea.ptr<64>, i8>
    %u7 = \"sea.mem.reset_modified\"(%u1, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> !sea.mem<!sea.ptr<64>, i8>
    %y1 = \"sea.load\"(%u1, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %y2 = \"sea.load\"(%u2, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %y3 = \"sea.load\"(%u3, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %y4 = \"sea.load\"(%u4, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %y5 = \"sea.load\"(%u5, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %y6 = \"sea.load\"(%u6, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %x = \"sea.load\"(%m1, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %k1 = \"sea.mem.is_modified\"(%u1, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    %k7 = \"sea.mem.is_modified\"(%u7, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    %k0 = \"sea.mem.is_modified\"(%m1, %a) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i1
    %s1 = \"sea.add\"(%y1, %y2) : (i8, i8) -> i8
    %s2 = \"sea.add\"(%s1, %y3) : (i8, i8) -> i8
    %s3 = \"sea.add\"(%s2, %y4) : (i8, i8) -> i8
    %s4 = \"sea.add\"(%s3, %y5) : (i8, i8) -> i8
    %s5 = \"sea.add\"(%s4, %y6) : (i8, i8) -> i8
    %w = \"sea.const\"() <{value = 35 : i8}> : () -> i8
    %c1 = \"sea.icmp\"(%s5, %w) <{predicate = 0 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%c1) : (i1) -> ()
    %c2 = \"sea.icmp\"(%x, %old) <{predicate = 0 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%c2) : (i1) -> ()
    \"sea.assert\"(%k1) : (i1) -> ()
    %c3 = \"sea.icmp\"(%k7, %k0) <{predicate = 0 : i64}> : (i1, i1) -> i1
    \"sea.assert\"(%c3) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

#guard accepted allText
#guard haltsAndPassiveAgrees allText

def allCore : Prog :=
  { slots := 36,
    blocks := #[{ params := [],
                  observe := [],
                  body := [Instr.pure 0 (PureOp.const (Val.bv 64 8#64)) [] true "3:10",
                           Instr.pure 1 (PureOp.const (Val.bv 64 2#64)) [] true "4:12",
                           Instr.pure 2 (PureOp.const (Val.bv 8 7#8)) [] true "5:10",
                           Instr.pure 3 (PureOp.const (Val.bv 8 5#8)) [] true "6:12",
                           Instr.pure 4 (PureOp.const (Val.bv 8 7#8)) [] true "7:12",
                           Instr.eff (some 5) (EffOp.alloca 1) [0] true "8:10",
                           Instr.eff (some 6) (EffOp.alloca 2) [0] true "9:10",
                           Instr.eff (some 7) (EffOp.memNondet 0) [] false "10:11",
                           Instr.eff (some 8) (EffOp.store 1 false) [7, 6, 4] false "11:11",
                           Instr.eff (some 9) (EffOp.store 1 false) [8, 5, 3] false "12:11",
                           Instr.eff (some 10) (EffOp.memset true) [9, 5, 2, 1] false "13:11",
                           Instr.eff
                             (some 11)
                             (EffOp.memmove false)
                             [9, 5, 9, 6, 1]
                             false
                             "14:11",
                           Instr.eff (some 12) (EffOp.memhavoc 3 false) [9, 5, 1] false "15:11",
                           Instr.eff (some 13) (EffOp.memFill #[7, 7] false) [9, 5] false "16:11",
                           Instr.eff
                             (some 14)
                             (EffOp.boxSet
                               { slots := 2, ncaps := 1, idx := 1, idxLoc := "18:10", ops := [], yield := 0 }
                               false)
                             [9, 5, 1, 4]
                             false
                             "17:11",
                           Instr.eff (some 15) (EffOp.store 1 true) [9, 5, 4] false "21:11",
                           Instr.pure 16 (PureOp.resetModified) [10, 5] false "22:11",
                           Instr.eff (some 17) (EffOp.load 1) [10, 5] true "23:11",
                           Instr.eff (some 18) (EffOp.load 1) [11, 5] true "24:11",
                           Instr.eff (some 19) (EffOp.load 1) [12, 5] true "25:11",
                           Instr.eff (some 20) (EffOp.load 1) [13, 5] true "26:11",
                           Instr.eff (some 21) (EffOp.load 1) [14, 5] true "27:11",
                           Instr.eff (some 22) (EffOp.load 1) [15, 5] true "28:11",
                           Instr.eff (some 23) (EffOp.load 1) [9, 5] true "29:10",
                           Instr.pure 24 (PureOp.isModified) [10, 5] true "30:11",
                           Instr.pure 25 (PureOp.isModified) [16, 5] true "31:11",
                           Instr.pure 26 (PureOp.isModified) [9, 5] true "32:11",
                           Instr.pure
                             27
                             (PureOp.bin (BinK.add) 8)
                             [17, 18]
                             true
                             "33:11",
                           Instr.pure
                             28
                             (PureOp.bin (BinK.add) 8)
                             [27, 19]
                             true
                             "34:11",
                           Instr.pure
                             29
                             (PureOp.bin (BinK.add) 8)
                             [28, 20]
                             true
                             "35:11",
                           Instr.pure
                             30
                             (PureOp.bin (BinK.add) 8)
                             [29, 21]
                             true
                             "36:11",
                           Instr.pure
                             31
                             (PureOp.bin (BinK.add) 8)
                             [30, 22]
                             true
                             "37:11",
                           Instr.pure 32 (PureOp.const (Val.bv 8 35#8)) [] true "38:10",
                           Instr.pure
                             33
                             (PureOp.icmp (SeaBed.Sea.Pred.eq) 8)
                             [31, 32]
                             true
                             "39:11",
                           Instr.eff none (EffOp.check 0) [33] false "40:5",
                           Instr.pure
                             34
                             (PureOp.icmp (SeaBed.Sea.Pred.eq) 8)
                             [23, 3]
                             true
                             "41:11",
                           Instr.eff none (EffOp.check 1) [34] false "42:5",
                           Instr.eff none (EffOp.check 2) [24] false "43:5",
                           Instr.pure 35 (PureOp.boolCmp false) [25, 26] true "44:11",
                           Instr.eff none (EffOp.check 3) [35] false "45:5"],
                  term := Term.halt "46:5" }] }

#guard checked allText == some allCore

namespace GenAll

/-- `^bb0`. -/
def bb0 : Sea Unit := do
  let vn : BitVec 64 := 8#64
  let vtwo : BitVec 64 := 2#64
  let vs : BitVec 8 := 7#8
  let vold : BitVec 8 := 5#8
  let vnew : BitVec 8 := 7#8
  let va : Ptr ← Sea.alloca vn 1
  let vb : Ptr ← Sea.alloca vn 2
  let vm0 : Mem ← Sea.memNondet 0
  let vmb : Mem ← Sea.store 1 vm0 vb vnew
  let vm1 : Mem ← Sea.store 1 vmb va vold
  let vu1 : Mem ← Sea.memset vm1 va vs vtwo (tracked := true)
  let vu2 : Mem ← Sea.memmove vm1 va vm1 vb vtwo
  let vu3 : Mem ← Sea.memhavoc 3 vm1 va vtwo
  let vu4 : Mem ← Sea.memFill vm1 va (cellsOf 8 (Array.replicate 2 7))
  let vu5 : Mem ← Sea.boxSet vm1 va vtwo false fun vt =>
    vnew
  let vu6 : Mem ← (Mem.track · va) <$> Sea.store 1 vm1 va vnew
  let vu7 : Mem := vu1.resetModified va
  let vy1 : BitVec 8 ← Sea.load 1 vu1 va
  let vy2 : BitVec 8 ← Sea.load 1 vu2 va
  let vy3 : BitVec 8 ← Sea.load 1 vu3 va
  let vy4 : BitVec 8 ← Sea.load 1 vu4 va
  let vy5 : BitVec 8 ← Sea.load 1 vu5 va
  let vy6 : BitVec 8 ← Sea.load 1 vu6 va
  let vx : BitVec 8 ← Sea.load 1 vm1 va
  let vk1 : Bool := vu1.isModified va
  let vk7 : Bool := vu7.isModified va
  let vk0 : Bool := vm1.isModified va
  let vs1 : BitVec 8 := vy1 + vy2
  let vs2 : BitVec 8 := vs1 + vy3
  let vs3 : BitVec 8 := vs2 + vy4
  let vs4 : BitVec 8 := vs3 + vy5
  let vs5 : BitVec 8 := vs4 + vy6
  let vw : BitVec 8 := 35#8
  let vc1 : Bool := vs5 == vw
  Sea.check 0 vc1
  let vc2 : Bool := vx == vold
  Sea.check 1 vc2
  Sea.check 2 vk1
  let vc3 : Bool := vk7 == vk0
  Sea.check 3 vc3
  pure ()

end GenAll

#guard_generated allText in GenAll

theorem all_denote_gen : allCore.denote = GenAll.bb0 := by kernel_rfl

-- the generated program halts on the all-zero oracle
#guard match GenAll.bb0.run' Oracle.zero with | .ok _ => true | .error _ => false

end SeaBed.Tests.MemValue
