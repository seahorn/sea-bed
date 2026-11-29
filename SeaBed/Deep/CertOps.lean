-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Cert

/-!
# Certificates: the step lemmas of the remaining ops

`SeaBed.Deep.Cert` gives the step lemmas of the ops on the hot path of
the test programs (`S.const`, `S.bin`, `S.icmp`, `S.load`, ...). This
module gives one for every other op shape of the core (`PureOp`,
`EffOp`), with the same interface (see "The steps of a per-program
proof" in `SeaBed.Deep.Cert`), and the facts of operands that an op
converts:

* `U64 ρ a x`: slot `a` of `ρ`, as `Val.getU64` reads it, is `x` (a
  size, a length, the offset of `sea.ptr.add`: an integer of at most 64
  bits, zero-extended); made from a fact `Rd ρ a w` by `U64.bv64`,
  `U64.bv` (a narrower integer, `x.setWidth 64`) or `U64.bool` (an
  `i1`);
* `I64 ρ a x`: the same as `Val.getI64` reads it (an index of
  `sea.ptr.index`, sign-extended), by `I64.bv64`, `I64.bv`, `I64.bool`.

A step lemma of an op with such an operand takes the converted fact in
place of the `Rd` fact; the elaborator passes the conversion lemma
applied to the `Rd` fact (one application per use, no `have`).

An `i1` operand of an op on `w`-bit vectors (`w = 1`) is a `Bool` that
the op converts with `Bv.ofBool` (`Val.getBv`): those shapes have their
own lemmas (`S.icmpB`, `S.zextB`, `S.sextB`, ...), whose operand facts
are `Rd ρ a (.bool x)`.

`sea.store` and `sea.store_ptr` have one lemma per value of `tracked`
(`S.store`, `S.storeTr`, ...), so that the value is the shallow
function itself and not an `if` on a literal.
-/

namespace SeaBed.Deep.Cert

open SeaBed.Passive (chk)

/-! ## Converted operands -/

section Conv
variable {ρ : Env} {a w : Nat}

/-- Slot `a` of `ρ`, zero-extended to 64 bits, is `x`. -/
def U64 (ρ : Env) (a : Nat) (x : BitVec 64) : Prop := (ρ[a]!).getU64 = .ok x

/-- Slot `a` of `ρ`, sign-extended to 64 bits, is `x`. -/
def I64 (ρ : Env) (a : Nat) (x : BitVec 64) : Prop := (ρ[a]!).getI64 = .ok x

theorem U64.bv64 {x : BitVec 64} (h : Rd ρ a (.bv 64 x)) : U64 ρ a x := by
  unfold U64; rw [h]; simp [Val.getU64]

theorem U64.bv {x : BitVec w} (h : Rd ρ a (.bv w x)) (hw : Nat.beq w 64 = false) :
    U64 ρ a (x.setWidth 64) := by
  have : w ≠ 64 := Nat.ne_of_beq_eq_false hw
  unfold U64; rw [h]; simp [Val.getU64, this]

theorem U64.bool {x : Bool} (h : Rd ρ a (.bool x)) : U64 ρ a ((Bv.ofBool x).setWidth 64) := by
  unfold U64; rw [h]; rfl

theorem I64.bv64 {x : BitVec 64} (h : Rd ρ a (.bv 64 x)) : I64 ρ a x := by
  unfold I64; rw [h]; simp [Val.getI64]

theorem I64.bv {x : BitVec w} (h : Rd ρ a (.bv w x)) (hw : Nat.beq w 64 = false) :
    I64 ρ a (x.signExtend 64) := by
  have : w ≠ 64 := Nat.ne_of_beq_eq_false hw
  unfold I64; rw [h]; simp [Val.getI64, this]

theorem I64.bool {x : Bool} (h : Rd ρ a (.bool x)) : I64 ρ a ((Bv.ofBool x).signExtend 64) := by
  unfold I64; rw [h]; rfl

end Conv

/-! ## Values and checks on operands of the right kinds -/

section Ops
variable {o : Oracle} {ρ : Env} {t : ObjTable} {a b c e : Nat}

theorem gets0 : ρ.gets [] = [] := rfl

theorem gets3 {x y z : Val} (ha : Rd ρ a x) (hb : Rd ρ b y) (hc : Rd ρ c z) :
    ρ.gets [a, b, c] = [x, y, z] := by
  simp only [Env.gets, List.map]; rw [ha, hb, hc]

theorem gets4 {x y z u : Val} (ha : Rd ρ a x) (hb : Rd ρ b y) (hc : Rd ρ c z) (he : Rd ρ e u) :
    ρ.gets [a, b, c, e] = [x, y, z, u] := by
  simp only [Env.gets, List.map]; rw [ha, hb, hc, he]

/-- The last operand as it is, for an op that converts it. -/
theorem gets2r {x : Val} (ha : Rd ρ a x) : ρ.gets [a, b] = [x, ρ[b]!] := by
  simp only [Env.gets, List.map]; rw [ha]

theorem gets3r {x y : Val} (ha : Rd ρ a x) (hb : Rd ρ b y) :
    ρ.gets [a, b, c] = [x, y, ρ[c]!] := by
  simp only [Env.gets, List.map]; rw [ha, hb]

theorem gets4r {x y z : Val} (ha : Rd ρ a x) (hb : Rd ρ b y) (hc : Rd ρ c z) :
    ρ.gets [a, b, c, e] = [x, y, z, ρ[e]!] := by
  simp only [Env.gets, List.map]; rw [ha, hb, hc]

theorem gets5r {f : Nat} {x y z u : Val} (ha : Rd ρ a x) (hb : Rd ρ b y) (hc : Rd ρ c z)
    (he : Rd ρ e u) : ρ.gets [a, b, c, e, f] = [x, y, z, u, ρ[f]!] := by
  simp only [Env.gets, List.map]; rw [ha, hb, hc, he]

theorem gets1r : ρ.gets [a] = [ρ[a]!] := rfl

end Ops

/-- Close the value-and-check goal of a pure op once its operands are
rewritten: `PureOp.eval` computes. -/
local macro "pure_ok" : tactic => `(tactic| (
  apply pure_of_eval
  simp [PureOp.eval, getBv_bv, Val.getBool, Val.getBv, Val.getPtr, Val.getMem, bind,
    Except.bind, pure, Except.pure, SeaBed.Passive.boolCmp, SeaBed.Passive.selectBool,
    SeaBed.Passive.selectBv, SeaBed.Passive.selectPtr, SeaBed.Passive.selectMem,
    SeaBed.Passive.concat, SeaBed.Passive.ptrBase, SeaBed.Passive.ptrEq,
    SeaBed.Passive.ptrNe]))

/-- An offset of `sea.ptr.index` that is not 0, by its constructor
(nothing for the kernel to evaluate). -/
theorem ne0pos (n : Nat) : Int.ofNat (n + 1) ≠ 0 := fun h => nomatch Int.ofNat.inj h

theorem ne0neg (n : Nat) : Int.negSucc n ≠ 0 := fun h => nomatch h

/-! ## The step lemmas -/

namespace S

section Pure
variable {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit}
  {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {d a b c : Nat}
  {L : List Instr}

theorem ptrNull (st : St o ρ X (.pure d .ptrNull [] tr loc :: L) t k) :
    Rd ρ d (.ptr Ptr.null) ∧ St o ρ X L t k := St.pure st (by rw [gets0]; pure_ok)

theorem ovf {kk : OvfK} {w : Nat} {x y : BitVec w}
    (st : St o ρ X (.pure d (.ovf kk w) [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.bv w x)) (hb : Rd ρ b (.bv w y)) :
    Rd ρ d (.bool (kk.eval x y)) ∧ St o ρ X L t k := St.pure st (by rw [gets2 ha hb]; pure_ok)

theorem icmpB {p : Sea.Pred} {x y : Bool}
    (st : St o ρ X (.pure d (.icmp p 1) [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.bool x)) (hb : Rd ρ b (.bool y)) :
    Rd ρ d (.bool (p.eval (Bv.ofBool x) (Bv.ofBool y))) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets2 ha hb]; pure_ok)

theorem boolCmp {ne : Bool} {x y : Bool}
    (st : St o ρ X (.pure d (.boolCmp ne) [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.bool x)) (hb : Rd ρ b (.bool y)) :
    Rd ρ d (.bool (SeaBed.Passive.boolCmp ne x y)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets2 ha hb]; exact pure_of_eval rfl)

theorem selectBool {x y z : Bool}
    (st : St o ρ X (.pure d (.select .bool) [a, b, c] tr loc :: L) t k)
    (ha : Rd ρ a (.bool x)) (hb : Rd ρ b (.bool y)) (hc : Rd ρ c (.bool z)) :
    Rd ρ d (.bool (SeaBed.Passive.selectBool x y z)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets3 ha hb hc]; exact pure_of_eval rfl)

theorem selectBv {w : Nat} {x : Bool} {y z : BitVec w}
    (st : St o ρ X (.pure d (.select (.bv w)) [a, b, c] tr loc :: L) t k)
    (ha : Rd ρ a (.bool x)) (hb : Rd ρ b (.bv w y)) (hc : Rd ρ c (.bv w z)) :
    Rd ρ d (.bv w (SeaBed.Passive.selectBv w x y z)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets3 ha hb hc]; pure_ok)

theorem selectPtr {x : Bool} {y z : Ptr}
    (st : St o ρ X (.pure d (.select .ptr) [a, b, c] tr loc :: L) t k)
    (ha : Rd ρ a (.bool x)) (hb : Rd ρ b (.ptr y)) (hc : Rd ρ c (.ptr z)) :
    Rd ρ d (.ptr (SeaBed.Passive.selectPtr x y z)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets3 ha hb hc]; exact pure_of_eval rfl)

theorem selectMem {x : Bool} {y z : Mem}
    (st : St o ρ X (.pure d (.select .mem) [a, b, c] tr loc :: L) t k)
    (ha : Rd ρ a (.bool x)) (hb : Rd ρ b (.mem y)) (hc : Rd ρ c (.mem z)) :
    Rd ρ d (.mem (SeaBed.Passive.selectMem x y z)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets3 ha hb hc]; exact pure_of_eval rfl)

theorem zext {src w : Nat} {x : BitVec src}
    (st : St o ρ X (.pure d (.zext src w) [a] tr loc :: L) t k) (ha : Rd ρ a (.bv src x)) :
    Rd ρ d (.bv w (x.setWidth w)) ∧ St o ρ X L t k := St.pure st (by rw [gets1 ha]; pure_ok)

theorem zextB {w : Nat} {x : Bool}
    (st : St o ρ X (.pure d (.zext 1 w) [a] tr loc :: L) t k) (ha : Rd ρ a (.bool x)) :
    Rd ρ d (.bv w ((Bv.ofBool x).setWidth w)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets1 ha]; pure_ok)

theorem sextB {w : Nat} {x : Bool}
    (st : St o ρ X (.pure d (.sext 1 w) [a] tr loc :: L) t k) (ha : Rd ρ a (.bool x)) :
    Rd ρ d (.bv w ((Bv.ofBool x).signExtend w)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets1 ha]; pure_ok)

theorem truncBool {src : Nat} {x : BitVec src}
    (st : St o ρ X (.pure d (.truncBool src) [a] tr loc :: L) t k) (ha : Rd ρ a (.bv src x)) :
    Rd ρ d (.bool (x.getLsbD 0)) ∧ St o ρ X L t k := St.pure st (by rw [gets1 ha]; pure_ok)

theorem trunc {src w : Nat} {x : BitVec src}
    (st : St o ρ X (.pure d (.trunc src w) [a] tr loc :: L) t k) (ha : Rd ρ a (.bv src x)) :
    Rd ρ d (.bv w (x.setWidth w)) ∧ St o ρ X L t k := St.pure st (by rw [gets1 ha]; pure_ok)

theorem bswap {w : Nat} {x : BitVec w}
    (st : St o ρ X (.pure d (.bswap w) [a] tr loc :: L) t k) (ha : Rd ρ a (.bv w x)) :
    Rd ρ d (.bv w (Bv.bswap x)) ∧ St o ρ X L t k := St.pure st (by rw [gets1 ha]; pure_ok)

theorem fshl {w : Nat} {x y z : BitVec w}
    (st : St o ρ X (.pure d (.fshl w) [a, b, c] tr loc :: L) t k)
    (ha : Rd ρ a (.bv w x)) (hb : Rd ρ b (.bv w y)) (hc : Rd ρ c (.bv w z)) :
    Rd ρ d (.bv w (Bv.fshl x y z)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets3 ha hb hc]; pure_ok)

theorem fshr {w : Nat} {x y z : BitVec w}
    (st : St o ρ X (.pure d (.fshr w) [a, b, c] tr loc :: L) t k)
    (ha : Rd ρ a (.bv w x)) (hb : Rd ρ b (.bv w y)) (hc : Rd ρ c (.bv w z)) :
    Rd ρ d (.bv w (Bv.fshr x y z)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets3 ha hb hc]; pure_ok)

theorem ctpopBool {x : Bool}
    (st : St o ρ X (.pure d .ctpopBool [a] tr loc :: L) t k) (ha : Rd ρ a (.bool x)) :
    Rd ρ d (.bool x) ∧ St o ρ X L t k := St.pure st (by rw [gets1 ha]; exact pure_of_eval rfl)

theorem ctpop {w : Nat} {x : BitVec w}
    (st : St o ρ X (.pure d (.ctpop w) [a] tr loc :: L) t k) (ha : Rd ρ a (.bv w x)) :
    Rd ρ d (.bv w x.cpop) ∧ St o ρ X L t k := St.pure st (by rw [gets1 ha]; pure_ok)

theorem concat {w1 w2 : Nat} {x : BitVec w1} {y : BitVec w2}
    (st : St o ρ X (.pure d (.concat w1 w2) [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.bv w1 x)) (hb : Rd ρ b (.bv w2 y)) :
    Rd ρ d (.bv (w1 + w2) (SeaBed.Passive.concat w1 w2 x y)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets2 ha hb]; pure_ok)

theorem extractBool {src low : Nat} {x : BitVec src}
    (st : St o ρ X (.pure d (.extractBool src low) [a] tr loc :: L) t k)
    (ha : Rd ρ a (.bv src x)) :
    Rd ρ d (.bool (x.getLsbD low)) ∧ St o ρ X L t k := St.pure st (by rw [gets1 ha]; pure_ok)

theorem extract {src low w : Nat} {x : BitVec src}
    (st : St o ρ X (.pure d (.extract src low w) [a] tr loc :: L) t k)
    (ha : Rd ρ a (.bv src x)) :
    Rd ρ d (.bv w (x.extractLsb' low w)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets1 ha]; pure_ok)

theorem ptrAddU {p : Ptr} {x : BitVec 64}
    (st : St o ρ X (.pure d .ptrAdd [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.ptr p)) (hb : U64 ρ b x) :
    Rd ρ d (.ptr (p.add x)) ∧ St o ρ X L t k :=
  St.pure st (by
    rw [gets2r ha]; apply pure_of_eval
    simp only [PureOp.eval, Val.getPtr, bind, Except.bind, pure, Except.pure]
    rw [show (ρ[b]!).getU64 = .ok x from hb])

theorem ptrBase {p : Ptr}
    (st : St o ρ X (.pure d .ptrBase [a] tr loc :: L) t k) (ha : Rd ρ a (.ptr p)) :
    Rd ρ d (.ptr (SeaBed.Passive.ptrBase p)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets1 ha]; exact pure_of_eval rfl)

theorem ptrEq {p q : Ptr}
    (st : St o ρ X (.pure d .ptrEq [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.ptr p)) (hb : Rd ρ b (.ptr q)) :
    Rd ρ d (.bool (SeaBed.Passive.ptrEq p q)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets2 ha hb]; exact pure_of_eval rfl)

theorem ptrNe {p q : Ptr}
    (st : St o ρ X (.pure d .ptrNe [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.ptr p)) (hb : Rd ρ b (.ptr q)) :
    Rd ρ d (.bool (SeaBed.Passive.ptrNe p q)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets2 ha hb]; exact pure_of_eval rfl)

theorem isModified {m : Mem} {p : Ptr}
    (st : St o ρ X (.pure d .isModified [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) :
    Rd ρ d (.bool (m.isModified p)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets2 ha hb]; exact pure_of_eval rfl)

theorem resetModified {m : Mem} {p : Ptr}
    (st : St o ρ X (.pure d .resetModified [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) :
    Rd ρ d (.mem (m.resetModified p)) ∧ St o ρ X L t k :=
  St.pure st (by rw [gets2 ha hb]; exact pure_of_eval rfl)

end Pure

/-! ### `sea.ptr.index`

One lemma per number of indices (0 to 2), with an offset `cc ≠ 0`
(proved by `ne0pos` or `ne0neg`) or none (`cc = 0`, `…Z`). The value is the core's sum written out:
`indexTerm` of each index and stride, left to right, then
`BitVec.ofInt 64 c`. -/

section Index
variable {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit}
  {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {d a b c e : Nat}
  {L : List Instr} {p : Ptr}

theorem ptrIndex0 {cc : Int} (hc : cc ≠ 0)
    (st : St o ρ X (.pure d (.ptrIndex [] cc) [a] tr loc :: L) t k) (ha : Rd ρ a (.ptr p)) :
    Rd ρ d (.ptr (p.add (BitVec.ofInt 64 cc))) ∧ St o ρ X L t k :=
  St.pure st (by
    rw [gets1 ha]; apply pure_of_eval
    simp [PureOp.eval, Val.getPtr, bind, Except.bind, pure, Except.pure, hc, sumTerms,
      forIn, ForIn.forIn, List.zip])

theorem ptrIndex0Z
    (st : St o ρ X (.pure d (.ptrIndex [] 0) [a] tr loc :: L) t k) (ha : Rd ρ a (.ptr p)) :
    Rd ρ d (.ptr p) ∧ St o ρ X L t k :=
  St.pure st (by
    rw [gets1 ha]; apply pure_of_eval
    simp [PureOp.eval, Val.getPtr, bind, Except.bind, pure, Except.pure, sumTerms,
      forIn, ForIn.forIn, List.zip])

theorem ptrIndex1 {s cc : Int} {x : BitVec 64} (hc : cc ≠ 0)
    (st : St o ρ X (.pure d (.ptrIndex [s] cc) [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.ptr p)) (hb : I64 ρ b x) :
    Rd ρ d (.ptr (p.add (indexTerm x s + BitVec.ofInt 64 cc))) ∧ St o ρ X L t k :=
  St.pure st (by
    rw [gets2r ha]; apply pure_of_eval
    have hb' : (ρ[b]!).getI64 = .ok x := hb
    simp [PureOp.eval, Val.getPtr, bind, Except.bind, pure, Except.pure, hc, sumTerms, hb',
      forIn, ForIn.forIn, List.zip, List.zipWith])

theorem ptrIndex1Z {s : Int} {x : BitVec 64}
    (st : St o ρ X (.pure d (.ptrIndex [s] 0) [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.ptr p)) (hb : I64 ρ b x) :
    Rd ρ d (.ptr (p.add (indexTerm x s))) ∧ St o ρ X L t k :=
  St.pure st (by
    rw [gets2r ha]; apply pure_of_eval
    have hb' : (ρ[b]!).getI64 = .ok x := hb
    simp [PureOp.eval, Val.getPtr, bind, Except.bind, pure, Except.pure, sumTerms, hb',
      forIn, ForIn.forIn, List.zip, List.zipWith])

theorem ptrIndex2 {s s' cc : Int} {x y : BitVec 64} (hc : cc ≠ 0)
    (st : St o ρ X (.pure d (.ptrIndex [s, s'] cc) [a, b, c] tr loc :: L) t k)
    (ha : Rd ρ a (.ptr p)) (hb : I64 ρ b x) (hc' : I64 ρ c y) :
    Rd ρ d (.ptr (p.add (indexTerm x s + indexTerm y s' + BitVec.ofInt 64 cc))) ∧
      St o ρ X L t k :=
  St.pure st (by
    simp only [Env.gets, List.map]; rw [ha]; apply pure_of_eval
    have hb' : (ρ[b]!).getI64 = .ok x := hb
    have hc'' : (ρ[c]!).getI64 = .ok y := hc'
    simp [PureOp.eval, Val.getPtr, bind, Except.bind, pure, Except.pure, hc, sumTerms, hb', hc'',
      forIn, ForIn.forIn, List.zip, List.zipWith])

theorem ptrIndex2Z {s s' : Int} {x y : BitVec 64}
    (st : St o ρ X (.pure d (.ptrIndex [s, s'] 0) [a, b, c] tr loc :: L) t k)
    (ha : Rd ρ a (.ptr p)) (hb : I64 ρ b x) (hc' : I64 ρ c y) :
    Rd ρ d (.ptr (p.add (indexTerm x s + indexTerm y s'))) ∧ St o ρ X L t k :=
  St.pure st (by
    simp only [Env.gets, List.map]; rw [ha]; apply pure_of_eval
    have hb' : (ρ[b]!).getI64 = .ok x := hb
    have hc'' : (ρ[c]!).getI64 = .ok y := hc'
    simp [PureOp.eval, Val.getPtr, bind, Except.bind, pure, Except.pure, sumTerms, hb', hc'',
      forIn, ForIn.forIn, List.zip, List.zipWith])

end Index

section Eff
variable {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit}
  {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {site d a b c e f : Nat}
  {L : List Instr}

theorem nondetBool (st : St o ρ X (.eff (some d) (.nondetBool site) [] tr loc :: L) t k) :
    Rd ρ d (.bool (SeaBed.Passive.nondetBool o site)) ∧ St o ρ X L t k :=
  St.effSome_ok st rfl rfl

theorem assume {x : Bool} (st : St o ρ X (.eff none .assume [a] tr loc :: L) t k)
    (ha : Rd ρ a (.bool x)) : St o ρ X L t (chk k (Guard.assume x)) :=
  St.eff st (by rw [gets1 ha]; rfl) (by rw [gets1 ha]; rfl)

theorem ptrCmp {pr : Sea.Pred} {p q : Ptr}
    (st : St o ρ X (.eff (some d) (.ptrCmp pr) [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.ptr p)) (hb : Rd ρ b (.ptr q)) :
    Rd ρ d (.bool (Total.ptrCmp pr p q)) ∧ St o ρ X L t (chk k (Guard.ptrCmp p q)) :=
  St.effSome st (by rw [gets2 ha hb]; rfl) (by rw [gets2 ha hb]; rfl)

theorem ptrDeref {p : Ptr} {x : BitVec 64}
    (st : St o ρ X (.eff (some d) .ptrDeref [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.ptr p)) (hb : U64 ρ b x) :
    Rd ρ d (.bool (Total.ptrDeref t p x)) ∧ St o ρ X L t (chk k (Guard.ptrDeref t p)) := by
  have hb' : (ρ[b]!).getU64 = .ok x := hb
  refine St.effSome st ?_ ?_ <;> rw [gets2r ha] <;>
    simp only [EffOp.value, EffOp.guard, Val.getPtr, hb', bind, Except.bind, pure, Except.pure,
      orPoison]

theorem ptrNondet (st : St o ρ X (.eff (some d) (.ptrNondet site) [] tr loc :: L) t k) :
    Rd ρ d (.ptr (SeaBed.Passive.ptrNondet t site).1) ∧
      St o ρ X L (SeaBed.Passive.ptrNondet t site).2 k :=
  St.effSome_ok st rfl rfl

theorem ptrToInt {p : Ptr}
    (st : St o ρ X (.eff (some d) .ptrToInt [a] tr loc :: L) t k) (ha : Rd ρ a (.ptr p)) :
    Rd ρ d (.bv 64 (BitVec.ofNat 64 0)) ∧ St o ρ X L t (chk k (Guard.ptrToInt p)) :=
  St.effSome st (by rw [gets1 ha]; rfl) (by rw [gets1 ha]; rfl)

theorem ptrFromInt {x : BitVec 64}
    (st : St o ρ X (.eff (some d) .ptrFromInt [a] tr loc :: L) t k) (ha : Rd ρ a (.bv 64 x)) :
    Rd ρ d (.ptr Ptr.null) ∧ St o ρ X L t (chk k (Guard.ptrFromInt x)) :=
  St.effSome st (by rw [gets1 ha]; simp [EffOp.value, Val.getBv, bind, Except.bind, pure,
      Except.pure, orPoison]) (by rw [gets1 ha]; simp [EffOp.guard, Val.getBv, bind,
      Except.bind])

theorem global {name : String} {size : BitVec 64}
    (st : St o ρ X (.eff (some d) (.global name size) [] tr loc :: L) t k) :
    Rd ρ d (.ptr (SeaBed.Passive.global t name size).1) ∧
      St o ρ X L (SeaBed.Passive.global t name size).2 k :=
  St.effSome_ok st rfl rfl

theorem funcAddr {name : String}
    (st : St o ρ X (.eff (some d) (.funcAddr name) [] tr loc :: L) t k) :
    Rd ρ d (.ptr (SeaBed.Passive.funcAddr t name).1) ∧
      St o ρ X L (SeaBed.Passive.funcAddr t name).2 k :=
  St.effSome_ok st rfl rfl

theorem allocaU {x : BitVec 64}
    (st : St o ρ X (.eff (some d) (.alloca site) [a] tr loc :: L) t k) (ha : U64 ρ a x) :
    Rd ρ d (.ptr (t.alloc .stack x site).1) ∧ St o ρ X L (t.alloc .stack x site).2 k := by
  have ha' : (ρ[a]!).getU64 = .ok x := ha
  refine St.effSome_ok st ?_ ?_ <;> rw [gets1r] <;>
    simp only [EffOp.value, EffOp.guard, ha', bind, Except.bind, pure, Except.pure, orPoison] <;>
    rfl

theorem malloc {x : BitVec 64}
    (st : St o ρ X (.eff (some d) (.malloc site) [a] tr loc :: L) t k) (ha : U64 ρ a x) :
    Rd ρ d (.ptr (t.alloc .heap x site).1) ∧ St o ρ X L (t.alloc .heap x site).2 k := by
  have ha' : (ρ[a]!).getU64 = .ok x := ha
  refine St.effSome_ok st ?_ ?_ <;> rw [gets1r] <;>
    simp only [EffOp.value, EffOp.guard, ha', bind, Except.bind, pure, Except.pure, orPoison] <;>
    rfl

theorem loadPtr {m : Mem} {p : Ptr}
    (st : St o ρ X (.eff (some d) .loadPtr [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) :
    Rd ρ d (.ptr (Total.loadPtr m p)) ∧ St o ρ X L t (chk k (Guard.loadPtr t m p)) :=
  St.effSome st (by rw [gets2 ha hb]; rfl) (by rw [gets2 ha hb]; rfl)

theorem store {n : Nat} {m : Mem} {p : Ptr} {v : BitVec (8 * n)}
    (st : St o ρ X (.eff (some d) (.store n false) [a, b, c] tr loc :: L) t k)
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) (hc : Rd ρ c (.bv (8 * n) v)) :
    Rd ρ d (.mem (m.writeBytes p n v)) ∧ St o ρ X L t (chk k (Guard.store t p n)) :=
  St.effSome st
    (by rw [gets3 ha hb hc]; simp [EffOp.value, Val.getMem, Val.getPtr, Val.getBv, bind,
      Except.bind, pure, Except.pure, orPoison])
    (by rw [gets3 ha hb hc]; simp [EffOp.guard, Val.getMem, Val.getPtr, Val.getBv, bind,
      Except.bind])

theorem storeTr {n : Nat} {m : Mem} {p : Ptr} {v : BitVec (8 * n)}
    (st : St o ρ X (.eff (some d) (.store n true) [a, b, c] tr loc :: L) t k)
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) (hc : Rd ρ c (.bv (8 * n) v)) :
    Rd ρ d (.mem ((m.writeBytes p n v).track p)) ∧ St o ρ X L t (chk k (Guard.store t p n)) :=
  St.effSome st
    (by rw [gets3 ha hb hc]; simp [EffOp.value, Val.getMem, Val.getPtr, Val.getBv, bind,
      Except.bind, pure, Except.pure, orPoison])
    (by rw [gets3 ha hb hc]; simp [EffOp.guard, Val.getMem, Val.getPtr, Val.getBv, bind,
      Except.bind])

theorem storePtr {m : Mem} {p q : Ptr}
    (st : St o ρ X (.eff (some d) (.storePtr false) [a, b, c] tr loc :: L) t k)
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) (hc : Rd ρ c (.ptr q)) :
    Rd ρ d (.mem (m.writePtr p q)) ∧ St o ρ X L t (chk k (Guard.store t p 8)) :=
  St.effSome st (by rw [gets3 ha hb hc]; rfl) (by rw [gets3 ha hb hc]; rfl)

theorem storePtrTr {m : Mem} {p q : Ptr}
    (st : St o ρ X (.eff (some d) (.storePtr true) [a, b, c] tr loc :: L) t k)
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) (hc : Rd ρ c (.ptr q)) :
    Rd ρ d (.mem ((m.writePtr p q).track p)) ∧ St o ρ X L t (chk k (Guard.store t p 8)) :=
  St.effSome st (by rw [gets3 ha hb hc]; rfl) (by rw [gets3 ha hb hc]; rfl)

theorem memset {tracked : Bool} {m : Mem} {p : Ptr} {v : BitVec 8} {x : BitVec 64}
    (st : St o ρ X (.eff (some d) (.memset tracked) [a, b, c, e] tr loc :: L) t k)
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) (hc : Rd ρ c (.bv 8 v)) (he : U64 ρ e x) :
    Rd ρ d (.mem (Total.memset m p v x tracked)) ∧ St o ρ X L t (chk k (Guard.memset t p x)) := by
  have he' : (ρ[e]!).getU64 = .ok x := he
  refine St.effSome st ?_ ?_ <;> rw [gets4r ha hb hc] <;>
    simp [EffOp.value, EffOp.guard, Val.getMem, Val.getPtr, getBv_bv, he', bind, Except.bind,
      pure, Except.pure, orPoison]

theorem memmoveU {tracked : Bool} {m src : Mem} {p q : Ptr} {x : BitVec 64}
    (st : St o ρ X (.eff (some d) (.memmove tracked) [a, b, c, e, f] tr loc :: L) t k)
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) (hc : Rd ρ c (.mem src))
    (he : Rd ρ e (.ptr q)) (hf : U64 ρ f x) :
    Rd ρ d (.mem (Total.memmove m p src q x tracked)) ∧
      St o ρ X L t (chk k (Guard.memmove t p q x)) := by
  have hf' : (ρ[f]!).getU64 = .ok x := hf
  refine St.effSome st ?_ ?_ <;> rw [gets5r ha hb hc he] <;>
    simp [EffOp.value, EffOp.guard, Val.getMem, Val.getPtr, hf', bind, Except.bind,
      pure, Except.pure, orPoison]

theorem memhavoc {tracked : Bool} {m : Mem} {p : Ptr} {x : BitVec 64}
    (st : St o ρ X (.eff (some d) (.memhavoc site tracked) [a, b, c] tr loc :: L) t k)
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) (hc : U64 ρ c x) :
    Rd ρ d (.mem (SeaBed.Passive.memhavoc o site m p x tracked)) ∧
      St o ρ X L t (chk k (Guard.memhavoc t p x)) := by
  have hc' : (ρ[c]!).getU64 = .ok x := hc
  refine St.effSome st ?_ ?_ <;> rw [gets3r ha hb] <;>
    simp [EffOp.value, EffOp.guard, Val.getMem, Val.getPtr, hc', bind, Except.bind,
      pure, Except.pure, orPoison, SeaBed.Passive.memhavoc]

end Eff

end S

end SeaBed.Deep.Cert
