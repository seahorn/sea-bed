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
the standard axioms only, except with `sea_cert.native`, whose
well-formedness proof is an axiom added by `Lean.Meta.nativeEqTrue`.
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

-- Well-formedness by compiled code: one axiom for `wfB … = true`.
-- (The suffix of the axiom's name is not stable, so the axioms are checked in meta code.)
/--
info: sea_cert SeaBed.Tests.Cert.MemN: sea_cert.native is set, so SeaBed.Tests.Cert.MemN.cert depends on a native_decide axiom (well-formedness by compiled code)
-/
#guard_msgs in
set_option sea_cert.native true in
set_option sea_cert.chunk 4 in
sea_cert_prog SeaBed.Tests.Cert.MemN memProg

run_meta do
  let axs ← Lean.collectAxioms ``MemN.cert
  let std := #[``propext, ``Classical.choice, ``Quot.sound]
  let other := axs.filter (!std.contains ·)
  unless other.size == 1 && other[0]!.components.contains `_native do
    throwError "MemN.cert: expected one native axiom besides the standard ones, got {axs}"

end SeaBed.Tests.Cert
