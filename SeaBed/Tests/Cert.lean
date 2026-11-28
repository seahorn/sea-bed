import SeaBed.Deep.CertElab

/-!
# The certificate of a one-block program (spike)

`sea_cert_chain` and `sea_cert_prog` add the shallow term of a program
and the theorem that it is the program's outcome, checked by the
kernel against `Prog.denote` (`SeaBed.Deep.CertElab`). Here: a chain of
adds cut into several chunks, and a block with every op the spike
covers; the theorems use the standard axioms only.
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

/-- info: 'SeaBed.Tests.Cert.Mem.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mem.cert

/-- The certificate transfers a fact about the shallow term to the
program: here, that the denotation is the term on every oracle. -/
example (o : Oracle) (t : ObjTable) (h : Mem.bb0 o t = .ok ()) :
    (Mem.A.denote o t).map (·.1) = .ok () := (Mem.cert o t).trans h

end SeaBed.Tests.Cert
