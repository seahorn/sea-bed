-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.CertElab

/-!
# The certificate of a one-block program

`sea_cert_chain` and `sea_cert_prog` add the shallow term of a program
and the theorem that it is the program's outcome, checked by the
kernel against `Prog.denote` (`SeaBed.Deep.CertElab`). Here: a chain of
adds cut into several chunks, a block with every op shape the builder
covers, a block that skips slots, and an empty block; the final check
of the file commands on the builder's program, which fails on any other
program; the theorems use
the standard axioms only.
-/

namespace SeaBed.Tests.Cert

open SeaBed.Deep

set_option sea_cert.chunk 7 in
sea_cert_chain SeaBed.Tests.Cert.Chain 40

/--
info: SeaBed.Tests.Cert.Chain.cert (o : Oracle) (t : ObjTable) :
  Except.map (fun x => x.fst) (Chain.A.denote o t) = Chain.bb0 o t
-/
#guard_msgs in
#check Chain.cert

/-- info: 'SeaBed.Tests.Cert.Chain.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chain.cert

/-- Memory, an alloca, a load, a memmove and an assert. -/
def memProg : Prog :=
  { slots := 14
    blocks := #[{
      params := []
      observe := []
      body := [
        .eff (some 0) (.memNondet 0) [] false "1:1",
        .pure 1 (.const (.bv 64 16)) [] true "2:1",
        .eff (some 2) (.alloca 0) [1] true "3:1",
        .eff (some 3) (.alloca 1) [1] true "4:1",
        .pure 4 (.const (.bv 64 8)) [] true "5:1",
        .pure 5 .ptrAdd [2, 4] true "6:1",
        .eff (some 6) (.load 8) [0, 5] true "7:1",
        .eff (some 7) (.nondet 32 1) [] true "8:1",
        .pure 8 (.sext 32 64) [7] true "9:1",
        .pure 9 (.bin .mul 64) [6, 8] true "10:1",
        .eff (some 10) (.memmove false) [0, 3, 0, 2, 4] false "11:1",
        .pure 11 (.icmp .ule 64) [9, 1] true "12:1",
        .pure 12 (.const (.bool true)) [] true "13:1",
        .pure 13 (.boolBin .and) [11, 12] true "14:1",
        .eff none (.check 0) [13] false "15:1"]
      term := .halt "16:1" }] }

set_option sea_cert.chunk 4 in
sea_cert_prog SeaBed.Tests.Cert.Mem memProg

/--
info: SeaBed.Tests.Cert.Mem.cert (o : Oracle) (t : ObjTable) : Except.map (fun x => x.fst) (memProg.denote o t) = Mem.bb0 o t
-/
#guard_msgs in
#check Mem.cert

example : Mem.A = memProg := rfl

/-- info: 'SeaBed.Tests.Cert.Mem.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mem.cert

/-! The final check of the file commands (`SeaBed.Deep.CertCheck`):
`Mem.A`, its lists `Mem.R0`, …, `Mem.R3` unfolded, is the term of the
program, and of no other. -/

run_cmd SeaBed.Deep.Cert.Check.checkBuilt `SeaBed.Tests.Cert.Mem memProg

/-- The last op, in the last chunk, with another check number. -/
def memProg' : Prog :=
  { memProg with blocks := #[{ memProg.blocks[0]! with
      body := memProg.blocks[0]!.body.set 14 (.eff none (.check 1) [13] false "15:1") }] }

/-- error: sea_cert: SeaBed.Tests.Cert.Mem.A, the program the builder encoded, differs from the checked program -/
#guard_msgs in
run_cmd SeaBed.Deep.Cert.Check.checkBuilt `SeaBed.Tests.Cert.Mem memProg'

/-- The constant of the second op with another value. -/
def memProg'' : Prog :=
  { memProg with blocks := #[{ memProg.blocks[0]! with
      body := memProg.blocks[0]!.body.set 1 (.pure 1 (.const (.bv 64 17)) [] true "2:1") }] }

/-- error: sea_cert: SeaBed.Tests.Cert.Mem.A, the program the builder encoded, differs from the checked program -/
#guard_msgs in
run_cmd SeaBed.Deep.Cert.Check.checkBuilt `SeaBed.Tests.Cert.Mem memProg''

/-- A pointer constant has no term to compare with. -/
def ptrConstProg : Prog :=
  { memProg with blocks := #[{ memProg.blocks[0]! with
      body := memProg.blocks[0]!.body.set 1 (.pure 1 (.const (.ptr SeaBed.Ptr.null)) [] true "2:1") }] }

/--
error: sea_cert: the checked program has a pointer constant, which has no term to compare SeaBed.Tests.Cert.Mem.A with
-/
#guard_msgs in
run_cmd SeaBed.Deep.Cert.Check.checkBuilt `SeaBed.Tests.Cert.Mem ptrConstProg

/-! The encoder of the final check is trusted: every constructor of
`Val`, `PureOp`, `EffOp`, `Term` and `CBlock` goes through it and back
(by evaluation and by the kernel). -/

def rtOps : List Instr :=
  let ps : List PureOp := [.const (.bool true), .const (.bv 7 100), .bin .add 3, .bin .sub 4, .bin .mul 5, .bin .and 6,
    .bin .or 7, .bin .xor 8, .bin .shl 9, .bin .lshr 10, .bin .urem 11, .bin .udiv 12, .bin .sdiv 13,
    .bin .srem 14, .bin .ashr 15, .bin .umin 16, .bin .umax 17, .bin .smin 18, .bin .smax 19,
    .boolBin .xor, .boolBin .and, .boolBin .or, .ovf .uadd 1, .ovf .sadd 2, .ovf .usub 3, .ovf .ssub 4,
    .ovf .umul 5, .ovf .smul 6, .icmp .eq 1, .icmp .ne 2, .icmp .slt 3, .icmp .sle 4, .icmp .sgt 5,
    .icmp .sge 6, .icmp .ult 7, .icmp .ule 8, .icmp .ugt 9, .icmp .uge 10, .boolCmp true, .boolCmp false,
    .select .bool, .select (.bv 9), .select .ptr, .select .mem, .zext 3 8, .sext 4 9, .truncBool 5,
    .trunc 9 2, .bswap 16, .fshl 8, .fshr 9, .ctpopBool, .ctpop 7, .concat 3 5, .extractBool 9 2,
    .extract 10 3 4, .ptrNull, .ptrAdd, .ptrBase, .ptrIndex [-3, 0, 5] (-7), .ptrIndex [] 4, .ptrEq, .ptrNe,
    .isModified, .resetModified]
  let es : List EffOp := [.nondet 8 3, .nondetBool 4, .assume, .check 2, .ptrCmp .sgt, .ptrDeref,
    .ptrNondet 5, .ptrToInt, .ptrFromInt, .global "g" 123, .funcAddr "f", .alloca 6, .malloc 7,
    .memNondet 8, .load 4, .loadPtr, .store 2 true, .store 3 false, .storePtr true, .memset false,
    .memmove true, .memhavoc 9 false]
  (ps.zipIdx.map fun (op, i) => Instr.pure (i+1) op [i, i+2] (i % 2 == 0) s!"l{i}") ++
  (es.zipIdx.map fun (op, i) => Instr.eff (if i % 3 == 0 then none else some (i+100)) op [i, 1] (i % 2 == 1) s!"e{i}")

def rtProg : Prog := { slots := 321, blocks := #[
  { params := [1, 2], observe := [(3, "x"), (4, "y")], body := rtOps, term := .condBr 1 2 [3] 4 [5, 6] },
  { params := [], observe := [], body := [], term := .br 0 [7] },
  { params := [9], observe := [], body := [], term := .halt "h" },
  { params := [], observe := [(0, "")], body := [], term := .unreachable "u" }] }

/-- info: round trip ok (eval and kernel) -/
#guard_msgs in
open Lean Meta in
run_meta do
  let .ok e := SeaBed.Deep.Cert.Check.progExpr rtProg | throwError "encode failed"
  check e
  let ty ← inferType e
  unless ← isDefEq ty (mkConst ``Prog) do throwError "type {ty}"
  let p' ← unsafe evalExpr Prog (mkConst ``Prog) e
  unless p' == rtProg do throwError "round trip differs"
  -- kernel: progExpr rtProg is defeq to the elaborated program
  let pf ← mkEqRefl e
  addDecl (.thmDecl { name := `SeaBed.Tests.Cert.rt_kernel, levelParams := [], type := ← mkEq e (mkConst ``rtProg), value := pf })
  logInfo "round trip ok (eval and kernel)"

/-- The certificate transfers a fact about the shallow term to the
program: here, that the denotation is the term on every oracle. -/
example (o : Oracle) (t : ObjTable) (h : Mem.bb0 o t = .ok ()) :
    (memProg.denote o t).map (·.1) = .ok () := (Mem.cert o t).trans h

/-- Result slots with gaps (slot 1 and 3 are never written), so that
well-formedness compares the bound with the slot. -/
def gapProg : Prog :=
  { slots := 6
    blocks := #[{
      params := []
      observe := []
      body := [
        .eff (some 0) (.nondet 8 0) [] true "1:1",
        .pure 2 (.bin .xor 8) [0, 0] true "2:1",
        .pure 4 (.icmp .eq 8) [2, 0] true "3:1",
        .eff none (.check 1) [4] false "4:1",
        .pure 5 (.boolBin .or) [4, 4] true "5:1"]
      term := .halt "6:1" }] }

set_option sea_cert.chunk 2 in
sea_cert_prog SeaBed.Tests.Cert.Gap gapProg

/--
info: SeaBed.Tests.Cert.Gap.cert (o : Oracle) (t : ObjTable) : Except.map (fun x => x.fst) (gapProg.denote o t) = Gap.bb0 o t
-/
#guard_msgs in
#check Gap.cert

example : Gap.A = gapProg := rfl

/-- info: 'SeaBed.Tests.Cert.Gap.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gap.cert

/-- An empty block: the outcome is `.ok ()`. -/
def emptyProg : Prog := { slots := 0, blocks := #[{ params := [], observe := [], body := [], term := .halt "1:1" }] }

sea_cert_prog SeaBed.Tests.Cert.Empty emptyProg

example (o : Oracle) (t : ObjTable) : (emptyProg.denote o t).map (·.1) = .ok () := Empty.cert o t

end SeaBed.Tests.Cert
