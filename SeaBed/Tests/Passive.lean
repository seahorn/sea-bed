-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Passive
import SeaBed.Deep.PassiveSound
import SeaBed.Tests.DeepOps

/-!
# The passive form against the evaluator

Each program here is run by `Prog.run` and by its passive form
(`passivize`, `PassiveProg.outcome`), and the two outcomes must be equal
and the expected one. The crafted programs put two failures in one block
in both orders (the first in program order decides), the failures of
one op in their order (a memmove's `limit` before its ranges, its source
before its destination), a lookup of an object that is not in the table,
operands of the wrong kind, and programs the checker would reject (a
read before the write, a slot written twice, a slot out of range), whose
meaning the passive form keeps. The programs of `SeaBed.Tests.DeepOps`
are run on their oracles too.
-/

namespace SeaBed.Tests.Passive

open SeaBed SeaBed.Deep

/-- Equality of outcomes. -/
def same : Except Outcome Unit → Except Outcome Unit → Bool
  | .ok (), .ok () => true
  | .error a, .error b => decide (a = b)
  | _, _ => false

/-- The outcome of the evaluator. -/
def runOutcome (p : Prog) (o : Oracle := .zero) (t : ObjTable := .empty) : Except Outcome Unit :=
  (p.run o t).map (·.1)

/-- The passive form agrees with the evaluator, and both give `r`. -/
def agrees (p : Prog) (r : Except Outcome Unit) (o : Oracle := .zero)
    (t : ObjTable := .empty) : Bool :=
  same ((passivize p).outcome o t) (runOutcome p o t) && same (runOutcome p o t) r

/-! ## Building programs -/

def pur (dst : Nat) (op : PureOp) (args : List Nat) : Instr := .pure dst op args false ""
def eff (dst : Option Nat) (op : EffOp) (args : List Nat) : Instr := .eff dst op args false ""
def blk (body : List Instr) (term : Term := .halt "") (params : List Nat := []) : CBlock :=
  { params, observe := [], body, term }
def prog (blocks : List CBlock) : Prog := { slots := 20, blocks := blocks.toArray }

/-- Slots 0-4: a 4-byte stack object (slot 1), a memory (2), `false`
(3), `true` (4). -/
def setup : List Instr :=
  [pur 0 (.const (.bv 64 4)) [], eff (some 1) (.alloca 3) [0], eff (some 2) (.memNondet 0) [],
   pur 3 (.const (.bool false)) [], pur 4 (.const (.bool true)) []]

/-- An 8-byte load from the 4-byte object: out of bounds. -/
def oobLoad : Instr := eff (some 5) (.load 8) [2, 1]
def assertFalse : Instr := eff none (.check 0) [3]
def assumeFalse : Instr := eff none .assume [3]

/-! ## Two failures in one block -/

#guard agrees (prog [blk (setup ++ [assertFalse, oobLoad])]) (.error (.failed 0))
#guard agrees (prog [blk (setup ++ [oobLoad, assertFalse])]) (.error (.memError .oob))
#guard agrees (prog [blk (setup ++ [assumeFalse, oobLoad])]) (.error .blocked)
#guard agrees (prog [blk (setup ++ [oobLoad, assumeFalse])]) (.error (.memError .oob))
-- no failure: the load of 4 bytes is in bounds
#guard agrees (prog [blk (setup ++ [eff (some 5) (.load 4) [2, 1]])]) (.ok ())

/-! ## memmove: `limit` before the ranges, source before destination -/

/-- Slots 6-9 and 16: lengths 8 and 2^20 + 1, the null pointer, a
pointer one past the object, a byte. -/
def lens : List Instr :=
  [pur 6 (.const (.bv 64 8)) [], pur 7 (.const (.bv 64 (2 ^ 20 + 1))) [],
   pur 8 .ptrNull [], pur 9 .ptrAdd [1, 0], pur 16 (.const (.bv 8 0)) []]

/-- `memmove(m, p, m, q, n)` into slot `dst`. -/
def mv (dst p q n : Nat) : Instr := eff (some dst) (.memmove false) [2, p, 2, q, n]

-- one op: the length is over the limit and both ranges are out of bounds
#guard agrees (prog [blk (setup ++ lens ++ [mv 10 1 1 7])]) (.error .limit)
-- two ops: an out-of-bounds memmove and one over the limit, both orders
#guard agrees (prog [blk (setup ++ lens ++ [mv 10 1 1 6, mv 11 1 1 7])])
  (.error (.memError .oob))
#guard agrees (prog [blk (setup ++ lens ++ [mv 11 1 1 7, mv 10 1 1 6])]) (.error .limit)
-- the source is checked first: null destination, out-of-bounds source
#guard agrees (prog [blk (setup ++ lens ++ [mv 10 8 9 6])]) (.error (.memError .oob))
-- out-of-bounds destination, null source
#guard agrees (prog [blk (setup ++ lens ++ [mv 10 9 8 6])]) (.error (.memError .null))
-- length 0 checks nothing, even at null
#guard agrees (prog [blk (setup ++ lens ++ [pur 12 (.const (.bv 64 0)) [], mv 10 8 8 12])])
  (.ok ())
-- memset: limit before the range; memhavoc of the null pointer itself is a no-op
#guard agrees (prog [blk (setup ++ lens ++ [eff (some 10) (.memset false) [2, 8, 16, 7]])])
  (.error .limit)
#guard agrees (prog [blk (setup ++ lens ++ [eff (some 10) (.memhavoc 1 false) [2, 8, 6]])])
  (.ok ())
-- memhavoc: the first cell before the last
#guard agrees (prog [blk (setup ++ lens ++ [eff (some 10) (.memhavoc 1 false) [2, 9, 6]])])
  (.error (.memError .oob))

/-! ## `stuck`: an object that is not in the table, an operand of the wrong kind -/

/-- A pointer to `stack.9`, which no op allocated. -/
def ghost : Instr := pur 13 (.const (.ptr ⟨.mk .stack 9 1, 0⟩)) []

#guard agrees (prog [blk (setup ++ [ghost, eff (some 5) (.load 4) [2, 13]])]) (.error .stuck)
#guard agrees (prog [blk (setup ++ [ghost, assertFalse, eff (some 5) (.load 4) [2, 13]])])
  (.error (.failed 0))
#guard agrees (prog [blk (setup ++ [ghost, eff (some 5) (.load 4) [2, 13], assertFalse])])
  (.error .stuck)
#guard agrees (prog [blk (setup ++ [ghost, eff (some 5) .ptrDeref [13, 0]])]) (.error .stuck)
-- the check reads the table at its op, not the block's last table
#guard agrees
  (prog [blk (setup ++ [ghost, eff (some 5) (.load 4) [2, 13], eff (some 6) (.alloca 9) [0]])])
  (.error .stuck)
-- the same pointer is found once the table has the object (from an earlier block)
def allocated : Prog :=
  prog [blk [pur 0 (.const (.bv 64 4)) [], eff (some 1) (.alloca 9) [0]] (.br 1 []),
        blk [eff (some 2) (.memNondet 0) [], ghost, eff (some 5) (.load 4) [2, 13]]]
#guard agrees allocated (.ok ())
-- a wrong kind (a Bool where a pointer goes) and a slot nothing wrote
#guard agrees (prog [blk (setup ++ [eff (some 5) (.load 4) [2, 3]])]) (.error .stuck)
#guard agrees (prog [blk (setup ++ [pur 5 (.bin .add 64) [19, 19], assertFalse])])
  (.error .stuck)
#guard agrees (prog [blk (setup ++ [assertFalse, pur 5 (.bin .add 64) [19, 19]])])
  (.error (.failed 0))

/-! ## Programs the checker rejects -/

-- a read before the write in the same block reads poison, as in the core
#guard agrees (prog [blk (setup ++ [eff none (.check 0) [14], pur 14 (.const (.bool true)) []])])
  (.error .stuck)
-- a slot written twice: the assert reads the first value, the branch the second
def twice : Prog :=
  prog [blk (setup ++ [pur 14 (.const (.bool false)) [], eff none (.check 0) [14],
              pur 14 (.const (.bool true)) []]),
        blk []]
#guard agrees twice (.error (.failed 0))
def twiceBr : Prog :=
  prog [blk (setup ++ [pur 14 (.const (.bool false)) [], pur 14 (.const (.bool true)) []])
          (.condBr 14 1 [] 2 []),
        blk [], blk [] (.unreachable "")]
#guard agrees twiceBr (.ok ())
-- a branch to a block that does not exist, and block arguments
#guard agrees (prog [blk setup (.br 7 [])]) (.error .stuck)
#guard agrees (prog [blk setup (.br 1 [3, 4]), blk [eff none (.check 0) [15]] (params := [14, 15])])
  (.ok ())
#guard agrees (prog [blk setup (.br 1 [4, 3]), blk [eff none (.check 0) [15]] (params := [14, 15])])
  (.error (.failed 0))

/-! ## Modes -/

#guard same ((passivize (prog [blk (setup ++ [oobLoad])])).outcomeIn .assume .zero .empty)
  (.error .blocked)
#guard same ((passivize (prog [blk (setup ++ lens ++ [mv 10 1 1 7])])).outcomeIn .assume .zero
  .empty) (.error .limit)
#guard same ((passivize (prog [blk (setup ++ [ghost, eff (some 5) (.load 4) [2, 13]])])).outcomeIn
  .assume .zero .empty) (.error .stuck)
#guard same ((passivize (prog [blk (setup ++ [oobLoad, assertFalse])])).outcomeIn .assume .zero
  .empty) (.error .blocked)

/-! ## The programs of `SeaBed.Tests.DeepOps` -/

open SeaBed.Tests.DeepOps in
/-- The passive form and the evaluator agree on a program and an oracle. -/
def agreesOn (p : Prog) (o : Oracle) : Bool :=
  same ((passivize p).outcome o .empty) (runOutcome p o)

open SeaBed.Tests.DeepOps in
#guard [intsCore, cmpsCore, ptrsCore, memsCore].all fun p =>
  agreesOn p .zero && agreesOn p (oracleOf "0=-75\n1=3\n2=1\n") &&
    agreesOn p (oracleOf "1=-2\n2=1\n0@stack.3+0=7\n")

/-! ## The generic theorem uses only the standard axioms -/

/--
info: 'SeaBed.Deep.passivize_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms passivize_sound

end SeaBed.Tests.Passive
