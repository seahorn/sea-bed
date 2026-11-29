-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.CertMultiElab

/-!
# The certificate of a loop-free program

`sea_cert_multi_prog` adds one shallow def per block (a branch is a call
of the target's def) and the theorem that the entry's def is the
program's outcome, checked by the kernel against `Prog.denote`
(`SeaBed.Deep.CertMultiElab`). Here: joins with arguments, a
`condBr` to one target with two sets of values, empty blocks,
`unreachable`, values live across chunks and blocks, a dominator later
in the file than the blocks it dominates; and the programs the builder
refuses, with its message.
-/

namespace SeaBed.Tests.CertMulti

open SeaBed.Deep

/-- A diamond with a join that takes an argument: block 0 branches on
`v0 < 1` to block 1 or block 2; each adds and passes its sum to block 3
(argument slot 7), which asserts `v7 ≤ v0` and halts. -/
def diamondProg : Prog :=
  { slots := 9
    blocks := #[
      ⟨[], [], [.eff (some 0) (.nondet 64 0) [] true "1:1", .pure 1 (.const (.bv 64 1)) [] true "2:1",
        .pure 2 (.icmp .ult 64) [0, 1] true "3:1"], .condBr 2 1 [] 2 []⟩,
      ⟨[], [], [.pure 3 (.bin .add 64) [0, 1] true "4:1"], .br 3 [3]⟩,
      ⟨[], [], [.pure 4 (.bin .sub 64) [0, 1] true "5:1", .pure 5 (.bin .add 64) [4, 0] true "6:1"],
        .br 3 [5]⟩,
      ⟨[7], [], [.pure 8 (.icmp .ule 64) [7, 0] true "7:1", .eff none (.check 0) [8] false "8:1"],
        .halt "9:1"⟩] }

sea_cert_multi_prog SeaBed.Tests.CertMulti.Diamond diamondProg

/--
info: SeaBed.Tests.CertMulti.Diamond.cert (o : Oracle) (t : ObjTable) :
  Except.map (fun x => x.fst) (diamondProg.denote o t) = Diamond.bb0 o t
-/
#guard_msgs in
#check Diamond.cert

/-- info: 'SeaBed.Tests.CertMulti.Diamond.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Diamond.cert

-- The join's def takes its argument and the value of the entry it reads.
/--
info: SeaBed.Tests.CertMulti.Diamond.bb3 (o : Oracle) (t : ObjTable) (v0 v7 : BitVec 64) : Except Outcome Unit
-/
#guard_msgs in
#check Diamond.bb3

/-- A fact about the shallow term transfers to the program. -/
example (o : Oracle) (t : ObjTable) (h : Diamond.bb0 o t = .ok ()) :
    (diamondProg.denote o t).map (·.1) = .ok () := (Diamond.cert o t).trans h

/-- `condBr` to the same block with different values (and the condition
passed as a value), an empty block on the way, and `unreachable`:
block 0 goes to block 1 with `(v0, v2)` or `(v1, v2)`; block 1 (`v3 v4`)
goes to the empty block 2, which goes to block 3 with `v3`, or to the
`unreachable` block 4. -/
def sameTargetProg : Prog :=
  { slots := 8
    blocks := #[
      ⟨[], [], [.eff (some 0) (.nondet 8 0) [] true "1:1", .eff (some 1) (.nondet 8 1) [] true "2:1",
        .pure 2 (.icmp .eq 8) [0, 1] true "3:1"], .condBr 2 1 [0, 2] 1 [1, 2]⟩,
      ⟨[3, 4], [], [], .condBr 4 2 [] 4 []⟩,
      ⟨[], [], [], .br 3 [3]⟩,
      ⟨[6], [], [.pure 7 (.icmp .ne 8) [6, 0] true "4:1", .eff none (.check 1) [7] false "5:1"],
        .halt "6:1"⟩,
      ⟨[], [], [], .unreachable "7:1"⟩] }

sea_cert_multi_prog SeaBed.Tests.CertMulti.SameTarget sameTargetProg

/-- info: 'SeaBed.Tests.CertMulti.SameTarget.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SameTarget.cert

/-- The unreachable block's term is `blocked` after its (empty) body. -/
example (o : Oracle) (t : ObjTable) :
    SameTarget.bb4 o t = .error .blocked := rfl

/-- One block that is empty and ends in `halt`, and one that ends in
`unreachable`. -/
def emptyProg : Prog :=
  { slots := 1
    blocks := #[⟨[], [], [.eff (some 0) (.nondet 1 0) [] true "1:1"], .br 1 []⟩,
                ⟨[], [], [], .halt "2:1"⟩] }

sea_cert_multi_prog SeaBed.Tests.CertMulti.Empty emptyProg

example (o : Oracle) (t : ObjTable) : Empty.bb1 o t = .ok () := rfl

example (o : Oracle) (t : ObjTable) : (emptyProg.denote o t).map (·.1) = .ok () := Empty.cert o t

/-- Values live across chunks of a block and into the values a branch
passes, and across blocks: with chunks of 2 ops, block 0's `v0` and
`v1` are read at its end (the values passed and the condition) and by
block 2 (not its argument). -/
def liveProg : Prog :=
  { slots := 12
    blocks := #[
      ⟨[], [], [.eff (some 0) (.nondet 32 0) [] true "1:1", .eff (some 1) (.nondet 32 1) [] true "2:1",
        .pure 2 (.bin .add 32) [0, 1] true "3:1", .pure 3 (.bin .mul 32) [2, 2] true "4:1",
        .pure 4 (.bin .xor 32) [3, 0] true "5:1", .pure 5 (.icmp .slt 32) [4, 1] true "6:1",
        .pure 6 (.const (.bv 32 7)) [] true "7:1"],
        .condBr 5 1 [0, 6] 2 [1]⟩,
      ⟨[7, 8], [], [.pure 9 (.bin .sub 32) [7, 8] true "8:1"], .br 2 [9]⟩,
      ⟨[10], [], [.pure 11 (.icmp .ne 32) [10, 1] true "9:1", .eff none (.check 2) [11] false "10:1"],
        .halt "11:1"⟩] }

set_option sea_cert.chunk 2 in
sea_cert_multi_prog SeaBed.Tests.CertMulti.Live liveProg

/-- info: 'SeaBed.Tests.CertMulti.Live.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Live.cert

/-- A dominator later in the file: block 0 goes to block 2, which
defines `v1` and goes to block 1, which reads it. -/
def laterDomProg : Prog :=
  { slots := 3
    blocks := #[
      ⟨[], [], [], .br 2 []⟩,
      ⟨[], [], [.pure 0 (.icmp .eq 16) [1, 1] true "1:1", .eff none (.check 0) [0] false "2:1"],
        .halt "3:1"⟩,
      ⟨[], [], [.eff (some 1) (.nondet 16 0) [] true "4:1"], .br 1 []⟩] }

sea_cert_multi_prog SeaBed.Tests.CertMulti.LaterDom laterDomProg

/-- info: 'SeaBed.Tests.CertMulti.LaterDom.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LaterDom.cert

/-- Arguments that the block does not read are not its def's
parameters: block 1 reads only its second argument. -/
def deadArgProg : Prog :=
  { slots := 4
    blocks := #[
      ⟨[], [], [.eff (some 0) (.nondet 8 0) [] true "1:1"], .br 1 [0, 0]⟩,
      ⟨[1, 2], [], [.pure 3 (.icmp .eq 8) [2, 0] true "2:1", .eff none (.check 0) [3] false "3:1"],
        .halt "4:1"⟩] }

sea_cert_multi_prog SeaBed.Tests.CertMulti.DeadArg deadArgProg

/--
info: SeaBed.Tests.CertMulti.DeadArg.bb1 (o : Oracle) (t : ObjTable) (v0 v2 : BitVec 8) : Except Outcome Unit
-/
#guard_msgs in
#check DeadArg.bb1

/-- info: 'SeaBed.Tests.CertMulti.DeadArg.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DeadArg.cert

-- A checked program from its generic form (a join of `condBr` targets
-- with arguments): the statement is about the builder's `File.A`, whose
-- value, its lists and blocks unfolded, is the term of the checked program.
sea_cert_multi_file SeaBed.Tests.CertMulti.File "SeaBed/Tests/cert_join.mlir"

/--
info: SeaBed.Tests.CertMulti.File.cert (o : Oracle) (t : ObjTable) :
  Except.map (fun x => x.fst) (File.A.denote o t) = File.bb0 o t
-/
#guard_msgs in
#check File.cert

/-- info: 'SeaBed.Tests.CertMulti.File.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms File.cert

-- The mismatch branch of the final check: the program the builder
-- encoded (`Empty.A`) is not this one (a changed `loc`).
def emptyProg' : Prog := { emptyProg with blocks := emptyProg.blocks.set! 1 ⟨[], [], [], .halt "2:2"⟩ }

/-- error: sea_cert: SeaBed.Tests.CertMulti.Empty.A, the program the builder encoded, differs from the checked program -/
#guard_msgs in
run_cmd SeaBed.Deep.Cert.Check.checkBuilt `SeaBed.Tests.CertMulti.Empty emptyProg'

-- and the program itself passes silently.
run_cmd SeaBed.Deep.Cert.Check.checkBuilt `SeaBed.Tests.CertMulti.Empty emptyProg

/-! ## Refused programs -/

/-- error: sea_cert: block 0 branches on slot 0 : BitVec 8, where Bool is expected -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.CertMulti.BadCond
  { slots := 1
    blocks := #[⟨[], [], [.eff (some 0) (.nondet 8 0) [] true ""], .condBr 0 1 [] 1 []⟩,
                ⟨[], [], [], .halt ""⟩] }

/-- error: sea_cert: block 0 passes 2 values to block 1, which has 1 arguments -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.CertMulti.BadArity
  { slots := 2
    blocks := #[⟨[], [], [.eff (some 0) (.nondet 8 0) [] true ""], .br 1 [0, 0]⟩,
                ⟨[1], [], [], .halt ""⟩] }

/-- error: sea_cert: block 1 passes slot 1 : BitVec 16 to argument 3 of block 2 : BitVec 8 -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.CertMulti.BadArgTy
  { slots := 4
    blocks := #[⟨[], [], [.eff (some 0) (.nondet 8 0) [] true "", .pure 2 (.const (.bool true)) [] true ""],
                 .condBr 2 2 [0] 1 []⟩,
                ⟨[], [], [.eff (some 1) (.nondet 16 1) [] true ""], .br 2 [1]⟩,
                ⟨[3], [], [], .halt ""⟩] }

-- A use that the defining block does not dominate: block 2 reads `v1` of
-- block 1, but block 0 also goes to block 2 directly.
/-- error: sea_cert: slots [1] are read but not written on every path from the entry -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.CertMulti.NotDom
  { slots := 3
    blocks := #[⟨[], [], [.pure 0 (.const (.bool true)) [] true ""], .condBr 0 1 [] 2 []⟩,
                ⟨[], [], [.eff (some 1) (.nondet 8 0) [] true ""], .br 2 []⟩,
                ⟨[], [], [.pure 2 (.icmp .eq 8) [1, 1] true ""], .halt ""⟩] }

/-- error: sea_cert: a loop through block 0 (only loop-free programs are covered) -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.CertMulti.Loop
  { slots := 0, blocks := #[⟨[], [], [], .br 1 []⟩, ⟨[], [], [], .br 0 []⟩] }

/-- error: sea_cert: block 1 reads slot 1 from before it, inside the slots [0, 3) it writes -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.CertMulti.BadRange
  { slots := 3
    blocks := #[⟨[], [], [.eff (some 1) (.nondet 8 0) [] true ""], .br 1 []⟩,
                ⟨[], [], [.pure 0 (.bin .add 8) [1, 1] true "", .pure 2 (.bin .add 8) [0, 1] true ""],
                 .halt ""⟩] }

/-- error: sea_cert: block 1 is not reachable from the entry -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.CertMulti.Unreach
  { slots := 0, blocks := #[⟨[], [], [], .halt ""⟩, ⟨[], [], [], .halt ""⟩] }

/-- error: sea_cert: slot 0 is written by block 0 and by block 1 -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.CertMulti.TwiceWritten
  { slots := 1
    blocks := #[⟨[], [], [.eff (some 0) (.nondet 8 0) [] true ""], .br 1 []⟩,
                ⟨[], [], [.eff (some 0) (.nondet 8 0) [] true ""], .halt ""⟩] }

/-- error: sea_cert: slot 0 is written twice by block 0 -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.CertMulti.TwiceInBlock
  { slots := 1
    blocks := #[⟨[], [], [.eff (some 0) (.nondet 8 0) [] true "", .eff (some 0) (.nondet 8 0) [] true ""],
                 .halt ""⟩] }

/-- error: sea_cert: the entry block has arguments -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.CertMulti.EntryArgs
  { slots := 1, blocks := #[⟨[0], [], [], .halt ""⟩] }

/-- error: sea_cert: block 0 branches to block 5, which does not exist -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.CertMulti.NoTarget
  { slots := 0, blocks := #[⟨[], [], [], .br 5 []⟩] }

/-- error: sea_cert: block 1 reads slot 1 from before it, inside the range [0, 3) of its arguments -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.CertMulti.BadArgRange
  { slots := 5
    blocks := #[⟨[], [], [.eff (some 1) (.nondet 8 0) [] true "", .eff (some 4) (.nondet 8 0) [] true ""],
                 .br 1 [4, 4]⟩,
                ⟨[0, 2], [], [.pure 3 (.bin .add 8) [1, 1] true ""], .halt ""⟩] }

/-- error: sea_cert: block 0 writes slot 3, out of the program's 1 slots -/
#guard_msgs in
sea_cert_multi_prog SeaBed.Tests.CertMulti.SlotRange
  { slots := 1
    blocks := #[⟨[], [], [.eff (some 3) (.nondet 8 0) [] true ""], .halt ""⟩] }

end SeaBed.Tests.CertMulti
