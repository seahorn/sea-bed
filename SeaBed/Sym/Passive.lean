-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.CertMulti
import SeaBed.Deep.PassiveOps

/-!
# Lemmas for symbolic execution over `sea_cert_multi` passive certificates

This module provides the small, fixed rule set used by `sea_passive_vcgen`
(`SeaBed.Sym.PassiveTactic`) to step `SafeOutcome` through a `sea_cert_multi`
block without unfolding downstream block calls or re-evaluating `eval` chains.
-/

namespace SeaBed.Sym

open SeaBed.Deep

/-- An outcome of a passive certificate is safe iff it halted cleanly or was
blocked on an assumption (i.e. not a violation or error). -/
def SafeOutcome (r : Except Outcome Unit) : Prop :=
  match r with
  | .ok () => True
  | .error e => e = .blocked

/-- Convert a `SafeOutcome` proof about a `sea_cert_multi` entry term `r` and
certificate `hcert` into `Sea.Safe p.denote`. -/
theorem safe_of_cert (p : Prog) (r : Oracle → ObjTable → Except Outcome Unit)
    (hcert : ∀ o t, Except.map (·.1) (p.denote o t) = r o t)
    (hsafe : ∀ o t, SafeOutcome (r o t)) :
    Sea.Safe p.denote := by
  rw [Sea.safe_iff_run]
  intro o t e he
  have h1 := hsafe o t
  have hc := hcert o t
  change p.denote o t = .error e at he
  rw [he, Except.map] at hc
  rw [← hc] at h1
  exact h1

namespace SafeOutcome

@[simp] theorem ok : SafeOutcome (.ok ()) := trivial

@[simp] theorem error_blocked : SafeOutcome (.error .blocked) := rfl

@[simp] theorem error_failed (s : Nat) : SafeOutcome (.error (.failed s)) = False := by
  simp [SafeOutcome]

theorem error_ne_blocked {e : Outcome} (h : e ≠ .blocked) :
    SafeOutcome (.error e) = False := by
  simp [SafeOutcome, h]

theorem error_intro {e : Outcome} (h : e = .blocked) : SafeOutcome (.error e) := h

theorem of_eq {r₁ r₂ : Except Outcome Unit} (h : r₁ = r₂) (h₂ : SafeOutcome r₂) :
    SafeOutcome r₁ :=
  h ▸ h₂

theorem let_intro {α : Type} (v : α) (f : α → Except Outcome Unit)
    (h : ∀ x : α, x = v → SafeOutcome (f x)) :
    SafeOutcome (let x := v; f x) :=
  h v rfl

theorem let_intro_eq {α : Type} {v v' : α} (hv : v = v')
    (f : α → Except Outcome Unit) (h : ∀ x : α, x = v' → SafeOutcome (f x)) :
    SafeOutcome (let x := v; f x) :=
  h v hv

theorem cond_split (c : Bool) (e₁ e₂ : Except Outcome Unit)
    (ht : c = true → SafeOutcome e₁)
    (hf : c = false → SafeOutcome e₂) :
    SafeOutcome (cond c e₁ e₂) := by
  cases c
  · exact hf rfl
  · exact ht rfl

theorem chk_eq_left {a a' r : Except Outcome Unit} (ha : a = a')
    (h : SafeOutcome (Passive.chk a' r)) :
    SafeOutcome (Passive.chk a r) :=
  ha ▸ h

theorem chk_assoc (a b c : Except Outcome Unit)
    (h : SafeOutcome (Passive.chk a (Passive.chk b c))) :
    SafeOutcome (Passive.chk (Passive.chk a b) c) := by
  cases a <;> exact h

theorem chk_ok (r : Except Outcome Unit) (h : SafeOutcome r) :
    SafeOutcome (Passive.chk (.ok ()) r) :=
  h

theorem chk_error_blocked (r : Except Outcome Unit) :
    SafeOutcome (Passive.chk (.error .blocked) r) :=
  rfl

theorem chk_assume (c : Bool) (r : Except Outcome Unit)
    (h : c = true → SafeOutcome r) :
    SafeOutcome (Passive.chk (Guard.assume c) r) := by
  cases c
  · exact rfl
  · exact h rfl

theorem chk_check (site : Nat) (c : Bool) (r : Except Outcome Unit)
    (hc : c = true) (hr : c = true → SafeOutcome r) :
    SafeOutcome (Passive.chk (Guard.check site c) r) := by
  cases c
  · cases hc
  · exact hr rfl

theorem chk_ptrCmp (a b : Ptr) (r : Except Outcome Unit)
    (hp : a.obj = b.obj) (hr : a.obj = b.obj → SafeOutcome r) :
    SafeOutcome (Passive.chk (Guard.ptrCmp a b) r) := by
  simp only [Guard.ptrCmp]
  split
  · rename_i h
    exact hr h
  · contradiction

theorem chk_ptrToInt (p : Ptr) (r : Except Outcome Unit)
    (hp : p = Ptr.null) (hr : p = Ptr.null → SafeOutcome r) :
    SafeOutcome (Passive.chk (Guard.ptrToInt p) r) := by
  simp only [Guard.ptrToInt]
  split
  · rename_i h
    exact hr h
  · contradiction

theorem chk_ptrFromInt (v : BitVec 64) (r : Except Outcome Unit)
    (hv : v = 0) (hr : v = 0 → SafeOutcome r) :
    SafeOutcome (Passive.chk (Guard.ptrFromInt v) r) := by
  simp only [Guard.ptrFromInt]
  split
  · rename_i h
    exact hr h
  · contradiction

theorem chk_split (g r : Except Outcome Unit)
    (hok : g = .ok () → SafeOutcome r)
    (herr : ∀ e, g = .error e → e = .blocked) :
    SafeOutcome (Passive.chk g r) := by
  cases g with
  | ok _ => exact hok rfl
  | error e => exact herr e rfl

end SafeOutcome

section EvalRules

theorem eval_bin_add {w : Nat} (x y : BitVec w) : BinK.eval .add x y = x + y := rfl
theorem eval_bin_sub {w : Nat} (x y : BitVec w) : BinK.eval .sub x y = x - y := rfl
theorem eval_bin_mul {w : Nat} (x y : BitVec w) : BinK.eval .mul x y = x * y := rfl
theorem eval_bin_and {w : Nat} (x y : BitVec w) : BinK.eval .and x y = x &&& y := rfl
theorem eval_bin_or {w : Nat} (x y : BitVec w) : BinK.eval .or x y = x ||| y := rfl
theorem eval_bin_xor {w : Nat} (x y : BitVec w) : BinK.eval .xor x y = x ^^^ y := rfl
theorem eval_bin_shl {w : Nat} (x y : BitVec w) : BinK.eval .shl x y = x <<< y := rfl
theorem eval_bin_lshr {w : Nat} (x y : BitVec w) : BinK.eval .lshr x y = x >>> y := rfl
theorem eval_bin_urem {w : Nat} (x y : BitVec w) : BinK.eval .urem x y = x % y := rfl
theorem eval_bin_udiv {w : Nat} (x y : BitVec w) : BinK.eval .udiv x y = x.smtUDiv y := rfl
theorem eval_bin_sdiv {w : Nat} (x y : BitVec w) : BinK.eval .sdiv x y = x.smtSDiv y := rfl
theorem eval_bin_srem {w : Nat} (x y : BitVec w) : BinK.eval .srem x y = BitVec.srem x y := rfl
theorem eval_bin_ashr {w : Nat} (x y : BitVec w) : BinK.eval .ashr x y = x.sshiftRight' y := rfl
theorem eval_bin_umin {w : Nat} (x y : BitVec w) : BinK.eval .umin x y = Bv.umin x y := rfl
theorem eval_bin_umax {w : Nat} (x y : BitVec w) : BinK.eval .umax x y = Bv.umax x y := rfl
theorem eval_bin_smin {w : Nat} (x y : BitVec w) : BinK.eval .smin x y = Bv.smin x y := rfl
theorem eval_bin_smax {w : Nat} (x y : BitVec w) : BinK.eval .smax x y = Bv.smax x y := rfl

theorem eval_bool_xor (a b : Bool) : BoolK.eval .xor a b = (a ^^ b) := rfl
theorem eval_bool_and (a b : Bool) : BoolK.eval .and a b = (a && b) := rfl
theorem eval_bool_or (a b : Bool) : BoolK.eval .or a b = (a || b) := rfl

theorem eval_ovf_uadd {w : Nat} (x y : BitVec w) :
    OvfK.eval .uadd x y = BitVec.uaddOverflow x y := rfl
theorem eval_ovf_sadd {w : Nat} (x y : BitVec w) :
    OvfK.eval .sadd x y = BitVec.saddOverflow x y := rfl
theorem eval_ovf_usub {w : Nat} (x y : BitVec w) :
    OvfK.eval .usub x y = BitVec.usubOverflow x y := rfl
theorem eval_ovf_ssub {w : Nat} (x y : BitVec w) :
    OvfK.eval .ssub x y = BitVec.ssubOverflow x y := rfl
theorem eval_ovf_umul {w : Nat} (x y : BitVec w) :
    OvfK.eval .umul x y = BitVec.umulOverflow x y := rfl
theorem eval_ovf_smul {w : Nat} (x y : BitVec w) :
    OvfK.eval .smul x y = BitVec.smulOverflow x y := rfl

theorem eval_pred_eq {w : Nat} (x y : BitVec w) : Sea.Pred.eval .eq x y = (x == y) := rfl
theorem eval_pred_ne {w : Nat} (x y : BitVec w) : Sea.Pred.eval .ne x y = (x != y) := rfl
theorem eval_pred_slt {w : Nat} (x y : BitVec w) : Sea.Pred.eval .slt x y = x.slt y := rfl
theorem eval_pred_sle {w : Nat} (x y : BitVec w) : Sea.Pred.eval .sle x y = x.sle y := rfl
theorem eval_pred_sgt {w : Nat} (x y : BitVec w) : Sea.Pred.eval .sgt x y = y.slt x := rfl
theorem eval_pred_sge {w : Nat} (x y : BitVec w) : Sea.Pred.eval .sge x y = y.sle x := rfl
theorem eval_pred_ult {w : Nat} (x y : BitVec w) : Sea.Pred.eval .ult x y = x.ult y := rfl
theorem eval_pred_ule {w : Nat} (x y : BitVec w) : Sea.Pred.eval .ule x y = x.ule y := rfl
theorem eval_pred_ugt {w : Nat} (x y : BitVec w) : Sea.Pred.eval .ugt x y = y.ult x := rfl
theorem eval_pred_uge {w : Nat} (x y : BitVec w) : Sea.Pred.eval .uge x y = y.ule x := rfl

theorem eval_passive_boolCmp (ne a b : Bool) :
    Passive.boolCmp ne a b = (if ne then a != b else a == b) := rfl
theorem eval_passive_selectBool (c a b : Bool) :
    Passive.selectBool c a b = (if c then a else b) := rfl
theorem eval_passive_selectBv (w : Nat) (c : Bool) (a b : BitVec w) :
    Passive.selectBv w c a b = (if c then a else b) := rfl
theorem eval_passive_selectPtr (c : Bool) (a b : Ptr) :
    Passive.selectPtr c a b = (if c then a else b) := rfl
theorem eval_passive_selectMem (c : Bool) (a b : Mem) :
    Passive.selectMem c a b = (if c then a else b) := rfl
theorem eval_passive_concat (w₁ w₂ : Nat) (a : BitVec w₁) (b : BitVec w₂) :
    Passive.concat w₁ w₂ a b = a ++ b := rfl
theorem eval_passive_ptrBase (p : Ptr) :
    Passive.ptrBase p = Ptr.mk p.obj 0 := rfl
theorem eval_passive_ptrEq (a b : Ptr) :
    Passive.ptrEq a b = (a == b) := rfl
theorem eval_passive_ptrNe (a b : Ptr) :
    Passive.ptrNe a b = (a != b) := rfl

end EvalRules

end SeaBed.Sym
