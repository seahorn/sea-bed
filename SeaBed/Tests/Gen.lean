-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Parse
import SeaBed.Deep.Gen
import SeaBed.Shallow.Blocks

/-!
# Parser and generator checks

Small programs in MLIR's generic form, parsed and generated, with checks
of the properties the generator promises: the CFG is read correctly,
values from dominating blocks become parameters, blocks come in reverse
topological order, joins get a contract with their default
precondition, and loops and unknown ops are reported.
-/

namespace SeaBed.Tests.Gen

open SeaBed.Deep

/-- The diamond of `SeaBed.Examples.Join` in generic form, with a
comment, a location and an unknown discardable attribute thrown in. -/
def joinText : String := "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"join\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"nd_u8\", site = 0 : i64}> : () -> i8 loc(\"x.c\":1:2)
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
    \"sea.br\"(%7)[^bb3] {note = #foo<\"a, b\">} : (i8) -> ()
  ^bb3(%8: i8 loc(\"x.c\":3:4)):  // 2 preds: ^bb1, ^bb2
    %9 = \"sea.icmp\"(%8, %1) <{predicate = 7 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%9) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()
"

def joinProg : Program :=
  match parsePrograms joinText with
  | .ok #[p] => p
  | _ => { name := "", blocks := #[] }

-- The parse: four blocks, the entry unlabelled, the join's argument.
#guard joinProg.name == "join"
#guard joinProg.blocks.map (·.label) == #["bb0", "bb1", "bb2", "bb3"]
#guard joinProg.blocks[3]!.args == #[("8", .int 8)]
#guard (joinProg.blocks[0]!.ops[3]!).successors == #["bb1", "bb2"]
#guard (joinProg.blocks[0]!.ops[3]!).attr? "operandSegmentSizes" == some (.array (.int 32) #[1, 0, 0])
#guard (joinProg.blocks[2]!.ops[0]!).intAttr? "value" == some (-106)
#guard (joinProg.blocks[2]!.ops[4]!).attrs.map (·.1) == #["note"]

def joinGen : GenResult := genProgram joinProg "join"
def joinSrc : String := joinGen.source.getD ""

/-- The position of the first occurrence of `pat` in `joinSrc`. -/
def pos (pat : String) : Nat := ((joinSrc.splitOn pat)[0]!).length

#guard joinGen.problems.isEmpty && joinGen.blocks == 4 && joinGen.joins == 1
-- `^bb3` uses `%1` from the entry, so it takes it as a parameter after
-- its own argument, and its predecessors pass it on.
#guard (joinSrc.splitOn "def bb3 (v8 : BitVec 8) (v1 : BitVec 8) : Sea Unit").length == 2
#guard (joinSrc.splitOn "def bb1 (v0 : BitVec 8) (v1 : BitVec 8) : Sea Unit").length == 2
#guard (joinSrc.splitOn "bb3 v4 v1").length == 2
-- Reverse topological order.
#guard pos "def bb3 " < pos "def bb1 " && pos "def bb3 " < pos "def bb2 " &&
  pos "def bb1 " < pos "def bb0 " && pos "def bb2 " < pos "def bb0 "
-- The join's default precondition is its leading assert.
#guard (joinSrc.splitOn "def bb3_pre (v8 : BitVec 8) (v1 : BitVec 8) : Prop :=\n  let v9 : Bool := v8.ule v1\n  v9 = true\n").length == 2
#guard (joinSrc.splitOn "def bb3_spec : Prop :=").length == 2
-- Asserts are numbered, and the file ends with the zero-oracle run.
#guard (joinSrc.splitOn "Sea.check 0 v9").length == 2
#guard (joinSrc.splitOn "#eval IO.println (Sea.report bb0 Oracle.zero)").length == 2

/-- A program with a loop and an op the generator does not know. -/
def loopText : String := "
\"sea.program\"() <{sym_name = \"loop\"}> ({
  \"sea.br\"()[^bb1] : () -> ()
^bb1:
  %0 = \"sea.frobnicate\"() : () -> i8
  \"sea.br\"()[^bb1] : () -> ()
}) : () -> ()
"

def loopGen : GenResult :=
  match parsePrograms loopText with
  | .ok #[p] => genProgram p "loop"
  | _ => ⟨some "", #[], 0, 0⟩

#guard loopGen.source.isNone
#guard loopGen.problems.contains "a loop through block bb1"
#guard loopGen.problems.contains "unsupported op sea.frobnicate"

-- A use `%0#1` of the second result of `%0:2` names the result as it is defined.
def multiText : String := "
\"sea.program\"() <{sym_name = \"multi\"}> ({
  %0:2 = \"sea.frobnicate\"() : () -> (i8, i8)
  %1 = \"sea.add\"(%0#0, %0#1) : (i8, i8) -> i8
  \"sea.halt\"() : () -> ()
}) : () -> ()
"

#guard match parsePrograms multiText with
  | .ok #[p] => (p.blocks[0]!.ops[0]!).results == #["0#0", "0#1"] &&
      (p.blocks[0]!.ops[1]!).operands == #["0#0", "0#1"]
  | _ => false

-- A parse error is reported with its position.
#guard match parsePrograms "\"sea.program\"() ({" with
  | .error e => e.startsWith "1:"
  | .ok _ => false

-- `sea.fshl` and `sea.fshr` become `Bv.fshl` and `Bv.fshr` of their three operands.
def fshText : String := "
\"sea.program\"() <{sym_name = \"fsh\"}> ({
  %0 = \"sea.nondet\"() <{site = 0 : i64}> : () -> i64
  %9 = \"sea.nondet\"() <{site = 1 : i64}> : () -> i64
  %1 = \"sea.fshl\"(%0, %9, %0) : (i64, i64, i64) -> i64
  %2 = \"sea.fshr\"(%1, %0, %1) : (i64, i64, i64) -> i64
  \"sea.halt\"() : () -> ()
}) : () -> ()
"

def fshSrc : String :=
  match parsePrograms fshText with
  | .ok #[p] => (genProgram p "fsh").source.getD ""
  | _ => ""

#guard (fshSrc.splitOn "let v1 : BitVec 64 := Bv.fshl v0 v9 v0").length == 2
#guard (fshSrc.splitOn "let v2 : BitVec 64 := Bv.fshr v1 v0 v1").length == 2

-- A block of 6 statements split into parts of 2: each part after the
-- first is a def that takes the values live at its cut, and the part
-- before it ends by calling it.
def splitText : String := "
\"sea.program\"() <{sym_name = \"split\"}> ({
  %0 = \"sea.nondet\"() <{site = 0 : i64}> : () -> i8
  %1 = \"sea.add\"(%0, %0) : (i8, i8) -> i8
  %2 = \"sea.add\"(%1, %0) : (i8, i8) -> i8
  %3 = \"sea.add\"(%2, %1) : (i8, i8) -> i8
  %4 = \"sea.icmp\"(%3, %0) <{predicate = 0 : i64}> : (i8, i8) -> i1
  \"sea.assert\"(%4) : (i1) -> ()
  \"sea.halt\"() : () -> ()
}) : () -> ()
"

def splitSrc (n : Nat) : String :=
  match parsePrograms splitText with
  | .ok #[p] => (genProgram p "split" (split := n)).source.getD ""
  | _ => ""

/-- Whether `s` occurs exactly once in the split program. -/
def once (n : Nat) (s : String) : Bool := ((splitSrc n).splitOn s).length == 2

#guard once 2 "def bb0_part2 (v0 : BitVec 8) (v1 : BitVec 8) : Sea Unit := do\n  let v2"
#guard once 2 "def bb0_part3 (v0 : BitVec 8) (v3 : BitVec 8) : Sea Unit := do\n  let v4"
#guard once 2 "let v1 : BitVec 8 := v0 + v0\n  bb0_part2 v0 v1\n"
#guard once 2 "let v3 : BitVec 8 := v2 + v1\n  bb0_part3 v0 v3\n"
#guard once 2 "Sea.check 0 v4\n  pure ()\n"
-- each part is defined before the part that calls it
#guard ((splitSrc 2).splitOn "def bb0_part3")[0]!.length < ((splitSrc 2).splitOn "def bb0_part2")[0]!.length
-- no split when the block is not longer than the bound, or with 0
#guard splitSrc 6 == splitSrc 0 && ((splitSrc 0).splitOn "_part").length == 1

-- Two blocks: `%5` is used only in `^bb1` and `%6` is passed as its argument.
-- The last part of bb0 takes both and ends by calling bb1.
def split2Text : String := "
\"sea.program\"() <{sym_name = \"split2\"}> ({
^bb0:
  %0 = \"sea.nondet\"() <{site = 0 : i64}> : () -> i8
  %1 = \"sea.add\"(%0, %0) : (i8, i8) -> i8
  %5 = \"sea.add\"(%1, %0) : (i8, i8) -> i8
  %6 = \"sea.add\"(%1, %1) : (i8, i8) -> i8
  %7 = \"sea.add\"(%0, %1) : (i8, i8) -> i8
  %8 = \"sea.add\"(%7, %0) : (i8, i8) -> i8
  \"sea.br\"(%6)[^bb1] : (i8) -> ()
^bb1(%2: i8):
  %3 = \"sea.add\"(%2, %5) : (i8, i8) -> i8
  \"sea.halt\"() : () -> ()
}) : () -> ()
"

def split2Src : String :=
  match parsePrograms split2Text with
  | .ok #[p] => (genProgram p "split2" (split := 2)).source.getD ""
  | _ => ""

#guard (split2Src.splitOn "def bb0_part3 (v0 : BitVec 8) (v1 : BitVec 8) (v5 : BitVec 8) (v6 : BitVec 8) : Sea Unit := do\n  let v7").length == 2
#guard (split2Src.splitOn "let v8 : BitVec 8 := v7 + v0\n  bb1 v6 v5\n").length == 2

-- With `tailClosure`, a def that ends in a call builds the call first,
-- as a function of the values it defines and passes on, and ends by
-- applying it: a branch (`^bb1`), a conditional branch (`^bb0`), the
-- call of the next part of a split block; a def that ends in `halt`
-- is as before.
def joinTc : String :=
  match parsePrograms joinText with
  | .ok #[p] => (genProgram p "join" (tailClosure := true)).source.getD ""
  | _ => ""

#guard (joinTc.splitOn "def bb1 (v0 : BitVec 8) (v1 : BitVec 8) : Sea Unit := do
  let k := Sea.cont fun (v4 : BitVec 8) =>
    bb3 v4 v1
  let v3 : BitVec 8 := 1#8
  let v4 : BitVec 8 := v0 + v3
  k v4
").length == 2
#guard (joinTc.splitOn "def bb0 : Sea Unit := do
  let k := Sea.cont fun (v2 : Bool) (v0 : BitVec 8) (v1 : BitVec 8) =>
    if v2 then
      bb1 v0 v1
    else
      bb2 v0 v1
  let v0 : BitVec 8 ← Sea.nondet 8 0
  let v1 : BitVec 8 := 100#8
  let v2 : Bool := v0.ult v1
  k v2 v0 v1
").length == 2
#guard (joinTc.splitOn "  Sea.check 0 v9\n  pure ()\n").length == 2
-- the join's default precondition reads the statements, not `k`
#guard (joinTc.splitOn "def bb3_pre (v8 : BitVec 8) (v1 : BitVec 8) : Prop :=\n  let v9 : Bool := v8.ule v1\n  v9 = true\n").length == 2
#guard ((match parsePrograms splitText with
  | .ok #[p] => (genProgram p "split" (split := 2) (tailClosure := true)).source.getD ""
  | _ => "").splitOn "  let k := Sea.cont fun (v3 : BitVec 8) =>\n    bb0_part3 v0 v3\n").length == 2
-- the default is off
#guard (match parsePrograms joinText with
  | .ok #[p] => (genProgram p "join" (tailClosure := false)).source.getD ""
  | _ => "") == joinSrc

/-! The shape `tailClosure` writes is the same program: `^bb0` of the
join above, as the generator writes it with and without it, is the same
function. -/

section TailClosure
open SeaBed

def tcBb1 (v0 v1 : BitVec 8) : Sea Unit := do
  Sea.check 0 (v0.ule v1)
def tcBb2 (v0 v1 : BitVec 8) : Sea Unit := do
  Sea.assume (v0 == v1)

def tcBb0 : Sea Unit := do
  let v0 : BitVec 8 ← Sea.nondet 8 0
  let v1 : BitVec 8 := 100#8
  let v2 : Bool := v0.ult v1
  if v2 then
    tcBb1 v0 v1
  else
    tcBb2 v0 v1

def tcBb0' : Sea Unit := do
  let k := Sea.cont fun (v2 : Bool) (v0 : BitVec 8) (v1 : BitVec 8) =>
    if v2 then
      tcBb1 v0 v1
    else
      tcBb2 v0 v1
  let v0 : BitVec 8 ← Sea.nondet 8 0
  let v1 : BitVec 8 := 100#8
  let v2 : Bool := v0.ult v1
  k v2 v0 v1

example : tcBb0' = tcBb0 := rfl

end TailClosure

end SeaBed.Tests.Gen
