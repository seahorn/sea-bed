-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.PassivePrint
import SeaBed.Deep.PassiveElab
import SeaBed.Tests.Passive

/-!
# The printed passive form and its two elaborators

* **Differential:** each program of `SeaBed.Tests.DeepOps` (every op the
  checker decodes) is printed (`printPassive`) and elaborated by the
  macro path and by the manual elaborator from the same `Syntax`
  (`sea_passive.mode "diff"`): the defs must be `Expr.equal` (type,
  value, hints, level parameters, safety). The manual elaborator also
  checks each template key against Lean's elaborator on a one-item def,
  in every run.
* **Semantics:** the manual defs, compiled (`sea_passive.compile`), run
  on several oracles and agree with `(passivize p).outcome`.
* **Mutations:** faults injected into the manual elaborator
  (`sea_passive.mutate`) are caught: swapped operands, a wrong table
  version, a wrong width, a wrong site and a let `kN` shadowed by a
  check binder by the glue check in the default (manual) mode, swapped
  operands and a wrong table version also by the differential check
  alone, a wrong width by the glue check
  and the kernel, a template with swapped operands by the key check.
* **Fail closed:** text outside the fragment, or whose meaning could
  depend on the context (a let `kN`, a type naming a binder, a constant
  `t.foo`, a coercion), is an error, and so is a program the printer
  cannot type (an operand of the wrong kind, a slot written in two
  blocks, ...).
-/

namespace SeaBed.Tests.PassiveElab

open Lean Elab Command Term Meta
open SeaBed SeaBed.Deep SeaBed.Deep.PassivePrint

instance : Inhabited PassiveProg := ⟨{ slots := 0, blocks := #[] }⟩

unsafe def evalProgUnsafe (stx : Syntax) : TermElabM PassiveProg := do
  let e ← elabTermEnsuringType stx (Lean.mkConst ``PassiveProg)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  evalExpr PassiveProg (Lean.mkConst ``PassiveProg) e

@[implemented_by evalProgUnsafe] opaque evalProg (stx : Syntax) : TermElabM PassiveProg

/-- `#sea_passive_of ns p`: print the passive program `p` in namespace
`ns` and elaborate the text (in the mode of `sea_passive.mode`). -/
elab "#sea_passive_of " ns:ident p:term : command => do
  let pp ← liftTermElabM (evalProg p)
  match printPassive pp ns.getId.toString with
  | .error e => throwError "print: {e}"
  | .ok text =>
    match Parser.runParserCategory (← getEnv) `command text "<printed>" with
    | .error e => throwError "parse: {e}"
    | .ok cmd => elabCommand cmd

unsafe def evalStrUnsafe (stx : Syntax) : TermElabM String := do
  let e ← elabTermEnsuringType stx (Lean.mkConst ``String)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  evalExpr String (Lean.mkConst ``String) e

@[implemented_by evalStrUnsafe] opaque evalStr (stx : Syntax) : TermElabM String

/-- `#sea_passive_text s`: elaborate the text `s` (a `sea_passive` command). -/
elab "#sea_passive_text " s:term : command => do
  let text ← liftTermElabM (evalStr s)
  match Parser.runParserCategory (← getEnv) `command text "<text>" with
  | .error e => throwError "parse: {e}"
  | .ok cmd => elabCommand cmd

/-- `#sea_print_fails p "s"`: printing `p` fails with a reason containing `s`. -/
elab "#sea_print_fails " p:term:max s:str : command => do
  let pp ← liftTermElabM (evalProg p)
  match printPassive pp "X" with
  | .ok _ => throwError "the program was printed"
  | .error e =>
    unless (e.splitOn s.getString).length > 1 do throwError "printer: {e}, expected {s.getString}"

/-- `#sea_expect_error "s" in cmd`: `cmd` logs an error containing `s`
(the messages of `cmd` are dropped). -/
elab "#sea_expect_error " s:str " in " cmd:command : command => do
  let saved := (← get).messages
  modify fun st => { st with messages := {} }
  elabCommand cmd
  let msgs := (← get).messages
  modify fun st => { st with messages := saved }
  let errs ← (msgs.toList.filter (·.severity == .error)).mapM (·.data.toString)
  unless errs.any (fun e => (e.splitOn s.getString).length > 1) do
    throwError "expected an error containing {s.getString}, got {errs}"

/-! ## Differential: every op, macro path against the manual elaborator -/

open SeaBed.Tests.DeepOps

/-- info: sea_passive SeaBed.Tests.PassiveElab.Ints: 1 blocks, macro path and manual elaborator equal -/
#guard_msgs in
set_option sea_passive.mode "diff" in
#sea_passive_of SeaBed.Tests.PassiveElab.Ints (passivize intsCore)

/-- info: sea_passive SeaBed.Tests.PassiveElab.Cmps: 1 blocks, macro path and manual elaborator equal -/
#guard_msgs in
set_option sea_passive.mode "diff" in
#sea_passive_of SeaBed.Tests.PassiveElab.Cmps (passivize cmpsCore)

/-- info: sea_passive SeaBed.Tests.PassiveElab.Ptrs: 1 blocks, macro path and manual elaborator equal -/
#guard_msgs in
set_option sea_passive.mode "diff" in
#sea_passive_of SeaBed.Tests.PassiveElab.Ptrs (passivize ptrsCore)

/-- info: sea_passive SeaBed.Tests.PassiveElab.Mems: 1 blocks, macro path and manual elaborator equal -/
#guard_msgs in
set_option sea_passive.mode "diff" in
#sea_passive_of SeaBed.Tests.PassiveElab.Mems (passivize memsCore)

/-- info: sea_passive SeaBed.Tests.PassiveElab.Ends: 9 blocks, macro path and manual elaborator equal -/
#guard_msgs in
set_option sea_passive.mode "diff" in
#sea_passive_of SeaBed.Tests.PassiveElab.Ends (passivize endsCore)

/-! ## Semantics: the manual defs, compiled, against `PassiveProg.outcome` -/

set_option sea_passive.compile true in
#sea_passive_of SeaBed.Tests.PassiveElab.CInts (passivize intsCore)
set_option sea_passive.compile true in
#sea_passive_of SeaBed.Tests.PassiveElab.CCmps (passivize cmpsCore)
set_option sea_passive.compile true in
#sea_passive_of SeaBed.Tests.PassiveElab.CPtrs (passivize ptrsCore)
set_option sea_passive.compile true in
#sea_passive_of SeaBed.Tests.PassiveElab.CMems (passivize memsCore)
set_option sea_passive.compile true in
#sea_passive_of SeaBed.Tests.PassiveElab.CEnds (passivize endsCore)

/-- The oracles: all zero, and inputs that change values and outcomes. -/
def oracles : List Oracle :=
  [.zero, oracleOf "0=-75\n1=7\n2=1\n3=0\n4=0x1234\n", oracleOf "0=-75\n1=3\n2=1\n",
   oracleOf "1=-2\n2=1\n3=0x11223344\n4=0x5a\n0@stack.5+8=0x77\n",
   oracleOf "1=0x5a\n2=1\n7@stack.4+3=0x42\n8@stack.6+1=0x99\n0@stack.6+5=0x55\n"] ++
  (List.range 7).map fun k => oracleOf s!"0={k}\n"

open SeaBed.Tests.Passive in
/-- The compiled def agrees with the passive form on every oracle. -/
def agreesAll (bb0 : Oracle → ObjTable → Except Outcome Unit) (p : Prog) : Bool :=
  oracles.all fun o => same (bb0 o .empty) ((passivize p).outcome o .empty)

#guard agreesAll CInts.bb0 intsCore
#guard agreesAll CCmps.bb0 cmpsCore
#guard agreesAll CPtrs.bb0 ptrsCore
#guard agreesAll CMems.bb0 memsCore
#guard agreesAll CEnds.bb0 endsCore
-- the runs end in different ways (not all halt)
#guard (oracles.map fun o => match (passivize endsCore).outcome o .empty with
  | .ok _ => "halt" | .error e => reprStr e).eraseDups.length ≥ 3

/-! ## Mutations of the manual elaborator are caught -/

/-- A small text: two nondets, a subtraction of them (two operands of
one type), an allocation (table 1) and a load check on table 1. -/
def mutText (ns : String) : String := s!"sea_passive SeaBed.Tests.PassiveElab.{ns}
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let v1 : BitVec 64 := @SeaBed.Oracle.scalar o 1 64
sea_let v2 : BitVec 64 := @SeaBed.Oracle.scalar o 2 64
sea_let v3 : BitVec 64 := @SeaBed.Deep.BinK.eval 64 SeaBed.Deep.BinK.sub v1 v2
sea_let v5 : BitVec 64 := @BitVec.ofNat 64 8
sea_let r1 : SeaBed.Ptr × SeaBed.ObjTable := @SeaBed.ObjTable.alloc t SeaBed.ObjKind.stack v5 1
sea_let t1 : SeaBed.ObjTable := @Prod.snd SeaBed.Ptr SeaBed.ObjTable r1
sea_let v6 : SeaBed.Ptr := @Prod.fst SeaBed.Ptr SeaBed.ObjTable r1
sea_let v7 : SeaBed.Mem := @SeaBed.Passive.memNondet o 0
sea_check @SeaBed.Guard.load t1 v7 v6 8
sea_halt
"

/-- info: sea_passive SeaBed.Tests.PassiveElab.M0: 1 blocks, macro path and manual elaborator equal -/
#guard_msgs in
set_option sea_passive.mode "diff" in
#sea_passive_text mutText "M0"

-- swapped operands: the glue check, in every run
#sea_expect_error "the glue check fails: v1 is #0, but the innermost binder named v1 is #1" in
set_option sea_passive.testing true in
set_option sea_passive.mutate "swap" in
#sea_passive_text mutText "M5"

-- a check on the table before the one it reads: the glue check, in every run
#sea_expect_error "the glue check fails: t1 is #8, but the innermost binder named t1 is #2" in
set_option sea_passive.testing true in
set_option sea_passive.mutate "table" in
#sea_passive_text mutText "M6"

-- the same two, the glue check off: the differential check alone
#sea_expect_error "differ" in
set_option sea_passive.mode "diff" in
set_option sea_passive.glue_check false in
set_option sea_passive.mutate "swap" in
#sea_passive_text mutText "M1"

#sea_expect_error "differ" in
set_option sea_passive.mode "diff" in
set_option sea_passive.glue_check false in
set_option sea_passive.mutate "table" in
#sea_passive_text mutText "M2"

-- a wrong width: the glue check, in every run
#sea_expect_error "the glue check fails: the `have` v1 has type BitVec 128, not BitVec 64" in
set_option sea_passive.testing true in
set_option sea_passive.mutate "width" in
#sea_passive_text mutText "M10"

-- and with the glue check off, the kernel
#sea_expect_error "kernel" in
set_option Elab.async false in
set_option sea_passive.testing true in
set_option sea_passive.glue_check false in
set_option sea_passive.mutate "width" in
#sea_passive_text mutText "M3"

-- a template with its operands swapped: the key check, in every run (the glue
-- check, which also catches it, off)
#sea_expect_error "differs from Lean's elaboration" in
set_option sea_passive.testing true in
set_option sea_passive.glue_check false in
set_option sea_passive.mutate "tmplswap" in
#sea_passive_text mutText "M4"

/-- A let `k1` read by the second check: Lean resolves the name to the
check binder `k1`, which shadows the let. -/
def kText (ns : String) : String := s!"sea_passive SeaBed.Tests.PassiveElab.{ns}
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let k1 : Except SeaBed.Outcome Unit := @Except.error SeaBed.Outcome Unit SeaBed.Outcome.blocked
sea_check @Except.ok SeaBed.Outcome Unit Unit.unit
sea_check k1
sea_halt
"

-- the let `k1` accepted (mutation): the glue check, in every run
#sea_expect_error "the glue check fails: k1 is #1, but the innermost binder named k1 is #0" in
set_option sea_passive.testing true in
set_option sea_passive.mutate "kname" in
#sea_passive_text kText "M7"

-- a wrong value literal (the site of the first nondet): the glue check, in every run
#sea_expect_error "the glue check fails: argument 1 is the literal 2, the text 1" in
set_option sea_passive.testing true in
set_option sea_passive.mutate "lit" in
#sea_passive_text mutText "M11"

-- a mutation or the glue check off is for tests
#sea_expect_error "sea_passive.mutate is for tests" in
set_option sea_passive.mutate "swap" in
#sea_passive_text mutText "M8"

#sea_expect_error "sea_passive.glue_check false is for tests" in
set_option sea_passive.glue_check false in
#sea_passive_text mutText "M9"

/-! ## Fail closed -/

#sea_expect_error "a name or `@f" in
sea_passive SeaBed.Tests.PassiveElab.F1
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let v1 : BitVec 64 := @BitVec.ofNat 64 1
sea_let v2 : BitVec 64 := v1 + v1
sea_halt

#sea_expect_error "not a fully qualified constant" in
sea_passive SeaBed.Tests.PassiveElab.F2
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let v1 : BitVec 64 := @ofNat 64 1
sea_halt

#sea_expect_error "not bound before this item" in
sea_passive SeaBed.Tests.PassiveElab.F3
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let v1 : BitVec 64 := @SeaBed.Deep.BinK.eval 64 SeaBed.Deep.BinK.add v2 v2
sea_halt

#sea_expect_error "not a name of the reserved class" in
sea_passive SeaBed.Tests.PassiveElab.F4
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let x : BitVec 64 := @BitVec.ofNat 64 1
sea_halt

#sea_expect_error "bound twice" in
sea_passive SeaBed.Tests.PassiveElab.F5
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let v1 : BitVec 64 := @BitVec.ofNat 64 1
sea_let v1 : BitVec 64 := @BitVec.ofNat 64 2
sea_halt

-- an operand of another width: Lean's elaborator rejects the template
#sea_expect_error "mismatch" in
sea_passive SeaBed.Tests.PassiveElab.F6
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let v1 : BitVec 32 := @BitVec.ofNat 32 1
sea_let v2 : BitVec 64 := @SeaBed.Deep.BinK.eval 64 SeaBed.Deep.BinK.add v1 v1
sea_halt

#sea_expect_error "not a block defined before this one" in
sea_passive SeaBed.Tests.PassiveElab.F7
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_br bb1 o t

#sea_expect_error "sea_let after a sea_check" in
sea_passive SeaBed.Tests.PassiveElab.F8
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_check @SeaBed.Guard.assume Bool.true
sea_let v1 : BitVec 64 := @BitVec.ofNat 64 1
sea_halt

#sea_expect_error "argument 2 of bb1 has another type" in
sea_passive SeaBed.Tests.PassiveElab.F9
sea_block bb1 (o : SeaBed.Oracle) (t : SeaBed.ObjTable) (v1 : BitVec 32)
sea_halt
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let v2 : BitVec 64 := @BitVec.ofNat 64 1
sea_br bb1 o t v2

-- a let named `k1` (a check binder would shadow it)
#sea_expect_error "k1 is the name of a check binder" in
#sea_passive_text kText "F10"

def _root_.v9.seaPassiveTest : Nat := 8
def _root_.t.seaPassiveTest : Bool := Bool.true

-- a name of the block in a let type (Lean reads the binder `v1`, the manual
-- elaborator's empty context would read the constant)
#sea_expect_error "a type names v9, a name of the reserved class" in
sea_passive SeaBed.Tests.PassiveElab.F11
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable) (v9 : Nat)
sea_let v2 : @Function.const Type Nat Nat v9 := Nat.zero
sea_halt

-- a name whose root is reserved, in a type
#sea_expect_error "a type names v9.seaPassiveTest, a name of the reserved class" in
sea_passive SeaBed.Tests.PassiveElab.F12
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let v2 : BitVec v9.seaPassiveTest := @BitVec.ofNat 8 0
sea_halt

-- a constant `t.foo` (Lean reads a field of the binder `t`)
#sea_expect_error "t.seaPassiveTest is neither a name bound in the block nor a fully qualified constant" in
sea_passive SeaBed.Tests.PassiveElab.F13
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let v1 : Bool := t.seaPassiveTest
sea_halt

#sea_expect_error "t.seaPassiveTest is neither a name bound in the block nor a fully qualified constant" in
sea_passive SeaBed.Tests.PassiveElab.F14
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let v1 : Bool := @Bool.not t.seaPassiveTest
sea_halt

-- a class as a type
#sea_expect_error "is a class" in
sea_passive SeaBed.Tests.PassiveElab.F15
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let v1 : Inhabited Nat := @Inhabited.mk Nat 0
sea_halt

-- a coercion inserted at an operand, or at the whole right-hand side
#sea_expect_error "not to its operand" in
sea_passive SeaBed.Tests.PassiveElab.F16
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable) (v1 : Nat)
sea_let v2 : Int := @Int.neg v1
sea_halt

#sea_expect_error "not to itself" in
sea_passive SeaBed.Tests.PassiveElab.F17
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable) (v1 : Nat)
sea_let v2 : Int := v1
sea_halt

/-! ## The printer refuses what the typed text cannot express -/

open SeaBed.Tests.Passive

-- a Bool where a pointer goes
#sea_print_fails (passivize (prog [blk (setup ++ [eff (some 5) (.load 4) [2, 3]])]))
  "where SeaBed.Ptr is expected"
-- a slot nothing writes
#sea_print_fails (passivize (prog [blk (setup ++ [pur 5 (.bin .add 64) [19, 19]])]))
  "never written"
-- a read before the write in the same block
#sea_print_fails
  (passivize (prog [blk (setup ++ [eff none (.check 0) [14], pur 14 (.const (.bool true)) []])]))
  "before its write"
-- a slot written in two blocks
#sea_print_fails
  (passivize (prog [blk [pur 3 (.const (.bool true)) []] (.br 1 []),
                    blk [pur 3 (.const (.bool false)) []]]))
  "two places"
-- a pointer constant other than null
#sea_print_fails (passivize (prog [blk (setup ++ [ghost])])) "pointer constant"
-- a branch to a block that does not exist
#sea_print_fails (passivize (prog [blk setup (.br 7 [])])) "does not exist"

-- a slot written twice in one block is printed: every use reads its fresh slot
set_option sea_passive.compile true in
#sea_passive_of SeaBed.Tests.PassiveElab.Twice (passivize twiceBr)
#guard same (Twice.bb0 .zero .empty) (.ok ())
-- block arguments
set_option sea_passive.compile true in
#sea_passive_of SeaBed.Tests.PassiveElab.Args
  (passivize (prog [blk setup (.br 1 [4, 3]), blk [eff none (.check 0) [15]] (params := [14, 15])]))
#guard same (Args.bb0 .zero .empty) (.error (.failed 0))

end SeaBed.Tests.PassiveElab
