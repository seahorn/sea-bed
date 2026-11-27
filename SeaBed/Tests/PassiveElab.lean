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
  (`sea_passive.mutate`) are caught: swapped operands and a wrong table
  version by the differential check, a wrong width by the kernel, a
  template with swapped operands by the key check.
* **Fail closed:** text outside the fragment is an error, and so is a
  program the printer cannot type (an operand of the wrong kind, a slot
  written in two blocks, ...).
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

-- swapped operands: the differential check
#sea_expect_error "differ" in
set_option sea_passive.mode "diff" in
set_option sea_passive.mutate "swap" in
#sea_passive_text mutText "M1"

-- a check on the table before the one it reads: the differential check
#sea_expect_error "differ" in
set_option sea_passive.mode "diff" in
set_option sea_passive.mutate "table" in
#sea_passive_text mutText "M2"

-- a wrong width: the kernel
#sea_expect_error "kernel" in
set_option Elab.async false in
set_option sea_passive.mutate "width" in
#sea_passive_text mutText "M3"

-- a template with its operands swapped: the key check, in every run
#sea_expect_error "differs from Lean's elaboration" in
set_option sea_passive.mutate "tmplswap" in
#sea_passive_text mutText "M4"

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
