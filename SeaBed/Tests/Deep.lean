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
#guard (traceOf ⟨fun _ w => BitVec.ofNat w 1, fun _ _ _ => 0⟩).2 == ("9:3", "halted")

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
