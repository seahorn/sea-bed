-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Parse
import SeaBed.Deep.Check
import SeaBed.Deep.KernelRfl
import SeaBed.Tests.Trace
import SeaBed.Tests.Gen

/-!
# The checker, the evaluator and its trace

Checks of `SeaBed.Deep.Check` (problems are reported as the generator
reports them), of the traced evaluator `Prog.runTr` against the lines
`sea-run --trace` prints (the program `argsText` of
`SeaBed.Tests.Trace`), and of `kernel_rfl`.
-/

namespace SeaBed.Tests.Deep

open SeaBed SeaBed.Deep

def check (text : String) : CheckResult :=
  match parsePrograms text with
  | .ok #[p] => checkProgram p
  | _ => ⟨none, #["no single program"], 0⟩

/-! ## The checker -/

-- A loop and an unknown op are reported, with the generator's words.
#guard (check Tests.Gen.loopText).prog.isNone
#guard (check Tests.Gen.loopText).problems.contains "a loop through block bb1"
#guard (check Tests.Gen.loopText).problems.contains "unsupported op sea.frobnicate"

-- The join of `SeaBed.Tests.Gen`: four blocks, the join's argument a slot,
-- the asserts numbered from 0.
#guard match (check Tests.Gen.joinText).prog with
  | some p => p.blocks.size == 4 && (p.blocks[3]!).params.length == 1 &&
      (p.blocks[3]!).body.any (· matches .eff none (.check 0) _ _ _)
  | none => false

/-- A value used in a block that its definition does not dominate. -/
def undefText : String := "
\"sea.program\"() <{sym_name = \"undef\"}> ({
  %0 = \"sea.nondet\"() <{site = 0 : i64}> : () -> i1
  \"sea.cond_br\"(%0)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
^bb1:
  %1 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
  \"sea.br\"()[^bb2] : () -> ()
^bb2:
  %2 = \"sea.add\"(%1, %1) : (i8, i8) -> i8
  \"sea.halt\"() : () -> ()
}) : () -> ()
"

#guard (check undefText).prog.isNone
#guard (check undefText).problems.any (·.startsWith "the entry block uses undefined values")

/-! ## Programs that sea-opt rejects

Each is rejected by the checker, with the problem named, rather than
run to an outcome that a missing value or block would decide. -/

/-- A `sea.cond_br` to a label that is not a block. -/
def badLabelText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"p\"}> ({
    %0 = \"sea.nondet\"() <{site = 0 : i64}> : () -> i1
    \"sea.cond_br\"(%0)[^bb7, ^bb1] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^bb1:
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()
"

#guard (check badLabelText).prog.isNone
#guard (check badLabelText).problems.contains "a branch to an undefined block ^bb7"

/-- An assert of a value defined after it, in the same block. -/
def useBeforeText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"p\"}> ({
    \"sea.assert\"(%1) : (i1) -> ()
    %1 = \"sea.const\"() <{value = 1 : i1}> : () -> i1
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()
"

#guard (check useBeforeText).prog.isNone
#guard (check useBeforeText).problems.contains "value %1 is used before its definition in block ^bb0"

/-- A branch with no value to a block with one argument. -/
def argCountText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"p\"}> ({
    %0 = \"sea.const\"() <{value = 1 : i1}> : () -> i1
    \"sea.br\"()[^bb1] : () -> ()
  ^bb1(%1: i1):
    \"sea.assert\"(%1) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()
"

#guard (check argCountText).prog.isNone
#guard (check argCountText).problems.contains "a branch to ^bb1 with 0 values for 1 arguments"

/-- A branch that passes an `i8` for an `i1` argument. -/
def argTypeText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"p\"}> ({
    %0 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
    \"sea.br\"(%0)[^bb1] : (i8) -> ()
  ^bb1(%1: i1):
    \"sea.assert\"(%1) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()
"

#guard (check argTypeText).prog.isNone
#guard (check argTypeText).problems.contains "a branch to ^bb1 passes %0 of type i8 for %1 of type i1"

/-- `sea.add` of an `i8` and an `i16`. -/
def widthsText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"p\"}> ({
    %0 = \"sea.nondet\"() <{site = 0 : i64}> : () -> i8
    %1 = \"sea.nondet\"() <{site = 1 : i64}> : () -> i16
    %2 = \"sea.add\"(%0, %1) : (i8, i16) -> i8
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()
"

#guard (check widthsText).prog.isNone
#guard (check widthsText).problems.contains "sea.add: operand %1 of type i16, expected i8"

/-- `sea.cond_br` on an `i8`. -/
def condTyText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"p\"}> ({
    %0 = \"sea.const\"() <{value = 1 : i8}> : () -> i8
    \"sea.cond_br\"(%0)[^bb1, ^bb1] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i8) -> ()
  ^bb1:
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()
"

#guard (check condTyText).prog.isNone
#guard (check condTyText).problems.contains "sea.cond_br on %0 of type i8, expected i1"

-- The generator reports the undefined label too (it used to skip it and
-- write a call of an undefined def).
#guard match parsePrograms badLabelText with
  | .ok #[p] => (genProgram p "bad").problems.contains "a branch to an undefined block ^bb7"
  | _ => false

/-! ## Holes at run time are `stuck`

A core program that the checker would not produce: an assert of a slot
that nothing writes, and a branch to a block that does not exist. Both
end as `stuck`, not with a default value or block. -/

def unwrittenCore : Prog :=
  { slots := 1,
    blocks := #[{ params := [], observe := [],
                  body := [.eff none (.check 0) [0] false "1:1"], term := .halt "2:1" }] }

/-- Block 0 logs one value and branches to block 5 of three. -/
def noBlockCore : Prog :=
  { slots := 1,
    blocks := #[{ params := [], observe := [],
                  body := [.pure 0 (.const (.bv 8 7#8)) [] true "1:1"], term := .br 5 [] },
                { params := [], observe := [], body := [], term := .halt "2:1" },
                { params := [], observe := [], body := [], term := .halt "3:1" }] }

#guard unwrittenCore.run Oracle.zero .empty matches .error .stuck
-- stuck at the branch, without running another block (block 0 again)
#guard match noBlockCore.runTr Oracle.zero .empty {} with
  | (.error .stuck, l) => l.values == #["1:1 = 7"]
  | _ => false

/-! ## The traced run -/

def argsCore : Prog := (check Tests.Trace.argsText).prog.getD ⟨0, #[]⟩

/-- The value lines, the end and the outcome of a traced run. -/
def traceOf (o : Oracle) : Array String × String × String :=
  let (r, l) := argsCore.runTr o .empty {}
  (l.values, l.last, match r with | .ok _ => "halted" | .error e => reprStr e)

-- sea-run's lines (see `SeaBed.Tests.Trace.argsText`): the integer
-- block argument before the pointer, the end at the assume.
#guard traceOf Oracle.zero ==
  (#["3:8 = 0", "4:8 = 4", "5:8 = &stack.1[0]", "7:24 = 0", "7:6 = &stack.1[0]"], "8:3",
    "SeaBed.Outcome.blocked")
-- With the input `0=1`, the run halts at the halt.
#guard (traceOf (.ofFlat (fun _ w => BitVec.ofNat w 1) (fun _ _ _ => 0))).2 == ("9:3", "halted")

-- The plain evaluator has the traced run's outcome.
#guard (argsCore.run Oracle.zero .empty) matches .error .blocked

/-! ## `kernel_rfl` -/

example : (2 + 2 : Nat) = 4 := by kernel_rfl

/--
error: (kernel) declaration type mismatch, 'SeaBed.Tests.Deep.wrong' has type
  2 + 2 = 2 + 2
but it is expected to have type
  2 + 2 = 5
-/
#guard_msgs in
theorem wrong : (2 + 2 : Nat) = 5 := by kernel_rfl

end SeaBed.Tests.Deep
