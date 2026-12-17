-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Ops
import SeaBed.Deep.Trace
import SeaBed.Deep.Parse
import SeaBed.Deep.Gen

/-!
# Value traces

Checks of the value printer against sea-run's format, of the trace monad
(the log is in program order and survives an early end), of the
locations the parser records, and of the statements `sea-bed-gen
--trace` emits. The format is documented in `SeaBed.Deep.Trace`.
-/

namespace SeaBed.Tests.Trace

open SeaBed SeaBed.Deep

/-! ## The printer -/

/-- A table with `stack.1` of size 4, `stack.1#2` of size 0,
`nondet.3` (size 0), `global.g` of size 16 and `func.f`. -/
def table : ObjTable :=
  ⟨[⟨.mk .stack 1 1, 4⟩, ⟨.mk .stack 1 2, 0⟩, ⟨.mk .nondet 3 1, 0⟩,
    ⟨.global "g", 16⟩, ⟨.func "f", 0⟩]⟩

def tok (p : Ptr) : String := p.seaRunToken table

-- Integers in unsigned decimal, i1 as 0 or 1.
#guard TraceValue.render table (-1#8) == "255"
#guard TraceValue.render table (0x8000000000000000#64) == "9223372036854775808"
#guard TraceValue.render table true == "1" && TraceValue.render table false == "0"
-- Null, and null plus an offset (signed).
#guard tok Ptr.null == "null"
#guard tok (Ptr.null.add (-8)) == "&null[-8]"
-- Objects by sea-run's names; offsets signed; `end` and `oob` suffixes.
#guard tok ⟨.mk .stack 1 1, 0⟩ == "&stack.1[0]"
#guard tok ⟨.mk .stack 1 1, 3⟩ == "&stack.1[3]"
#guard tok ⟨.mk .stack 1 1, 4⟩ == "&stack.1[4] end"
#guard tok ⟨.mk .stack 1 1, 5⟩ == "&stack.1[5] oob"
#guard tok ⟨.mk .stack 1 1, -1⟩ == "&stack.1[-1] oob"
#guard tok ⟨.mk .stack 1 2, 0⟩ == "&stack.1#2[0]"
#guard tok ⟨.mk .nondet 3 1, 0⟩ == "&nondet.3[0]"
#guard tok ⟨.global "g", 8⟩ == "&global.g[8]"
-- A function at offset 0 has no brackets; elsewhere it is out of bounds.
#guard tok ⟨.func "f", 0⟩ == "&func.f"
#guard tok ⟨.func "f", 8⟩ == "&func.f[8] oob"
-- An object not in the table (sea-run cannot reach it) is marked.
#guard tok ⟨.mk .heap 2 1, 0⟩ == "&heap.2[0] ?"

/-! ## The trace monad -/

/-- Values in program order, then an assume that blocks: the log is
kept, and the end location is the assume's. -/
def blocked : SeaTr Unit := do
  let x : BitVec 8 ← Sea.nondet 8 0
  Sea.observe "1:1" x
  let p : Ptr ← Sea.alloca 4 7
  Sea.observe "2:1" p
  Sea.observe "3:1" (p.add 4)
  Sea.atOp "4:1"
  Sea.assume (x == 1)
  Sea.observe "5:1" true

#guard Sea.reportTrace blocked Oracle.zero ==
  "value: 1:1 = 0\nvalue: 2:1 = &stack.7[0]\nvalue: 3:1 = &stack.7[4] end\n" ++
  "status: assume-blocked (SeaBed.Outcome.blocked)\nat: 4:1"

/-- A memory error, with the statements the generator writes: the log
up to the failing load is kept, and the load is the end location. -/
def oob : SeaTr Unit := do
  let p : Ptr ← Sea.traced "1:1" (Sea.alloca 4 7)
  let m : Mem ← Sea.step "1:9" (Sea.memNondet 0)
  let k : BitVec 64 ← Sea.val "1:17" 1#64
  let v : BitVec 32 ← Sea.traced "2:1" (Sea.load 4 m (p.add k))
  Sea.step "3:1" (Sea.check 0 (v == 0))

#guard Sea.reportTrace oob Oracle.zero ==
  "value: 1:1 = &stack.7[0]\nvalue: 1:17 = 1\n" ++
  "status: error (SeaBed.Outcome.memError (SeaBed.MemErrorKind.oob))\nat: 2:1"

/-- Lifting a `Sea` program into `SeaTr` keeps its outcome. -/
def plain : Sea (BitVec 8) := do
  let x ← Sea.nondet 8 0
  Sea.check 3 (x == 0)
  return x + 1

#guard match (Sea.runTrace (liftM plain : SeaTr (BitVec 8)) Oracle.zero).1,
    plain.run' Oracle.zero with
  | .ok (a, _), .ok (b, _) => a == b
  | _, _ => false

/-! ## Locations and trace statements from the generator -/

/-- A block with a pointer argument before an integer argument: sea-run
binds and prints the integer first. `sea-run --missing=zero --trace` on
this text (sea-mlir 7883f99) prints

    value: sea.nondet loc("args.mlir":3:8) : i1 = 0
    value: sea.const loc("args.mlir":4:8) : i64 = 4
    value: sea.alloca loc("args.mlir":5:8) : !sea.ptr<64> = &stack.1[0]
    value: block-arg loc("args.mlir":7:24) : i1 = 0
    value: block-arg loc("args.mlir":7:6) : !sea.ptr<64> = &stack.1[0]
    status: assume-blocked
    at: loc("args.mlir":8:3)

and with the input `0=1` it ends `status: halted`, `at: loc("args.mlir":9:3)`. -/
def argsText : String := "
\"sea.program\"() <{sym_name = \"args\"}> ({
  %0 = \"sea.nondet\"() <{callee = \"nd\", site = 0 : i64}> : () -> i1
  %1 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
  %2 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
  \"sea.br\"(%2, %0)[^bb1] : (!sea.ptr<64>, i1) -> ()
^bb1(%3: !sea.ptr<64>, %4: i1):
  \"sea.assume\"(%4) : (i1) -> ()
  \"sea.halt\"() : () -> ()
}) : () -> ()
"

def argsProg : Program :=
  match parsePrograms argsText with
  | .ok #[p] => p
  | _ => { name := "", blocks := #[] }

-- The location of an op is its quoted name; of an argument, its `%`.
#guard argsProg.blocks[0]!.ops.map (·.loc) == #[(3, 8), (4, 8), (5, 8), (6, 3)]
#guard argsProg.blocks[1]!.argLocs == #[(7, 6), (7, 24)]
#guard argsProg.blocks[1]!.ops.map (·.loc) == #[(8, 3), (9, 3)]

def argsSrc : String := (genProgram argsProg "args" (trace := true)).source.getD ""
def plainSrc : String := (genProgram argsProg "args").source.getD ""

/-- Whether `pat` occurs in `src`. -/
def has (src pat : String) : Bool := (src.splitOn pat).length > 1

#guard has argsSrc ("def bb1 (v3 : Ptr) (v4 : Bool) : SeaTr Unit := do\n" ++
  "  Sea.observe \"7:24\" v4\n  Sea.observe \"7:6\" v3\n" ++
  "  Sea.step \"8:3\" (Sea.assume v4)\n  Sea.step \"9:3\" (pure ())\n")
#guard has argsSrc ("  let v0 : Bool ← Sea.traced \"3:8\" (Sea.nondetBool 0)\n" ++
  "  let v1 : BitVec 64 ← Sea.val \"4:8\" (4#64)\n" ++
  "  let v2 : Ptr ← Sea.traced \"5:8\" (Sea.alloca v1 1)\n")
#guard has argsSrc "import SeaBed.Deep.Trace" && has argsSrc "#eval Sea.reportTraces bb0"
-- Without trace mode, none of it.
#guard !has plainSrc "Sea.observe" && !has plainSrc "Sea.step" && !has plainSrc "SeaTr" &&
  !has plainSrc "SeaBed.Deep.Trace"

end SeaBed.Tests.Trace
