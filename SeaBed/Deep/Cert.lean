import SeaBed.Deep.PassiveSound
import SeaBed.Deep.PassiveOps

/-!
# Certificates: a block's run as equations on its final environment (spike)

The generic half of a per-program proof that a shallow term is the
outcome of a core program,

    (A.denote o t).map (·.1) = bb0 o t,

that the kernel checks in time linear in the number of ops. Nothing
here is evaluated by the kernel on a program: each lemma is applied
once per op, with the op and the rest of the block as arguments.

## The idea

A block of a checked program writes each slot once, in increasing
order (`WF`). Then the environment at the end of the block, `ρ`,
already holds every value the block reads: a read by op `i` of a slot
is a read of `ρ`. So the run of the block is

* `Sat o ρ is t`: one equation per op, `ρ[dst]! = value (ρ.gets args)`;
* `evalFix o ρ is t k`: the tables and the checks of the ops in order,
  all read from the one `ρ`, the checks accumulated in `k` as
  `SeaBed.Passive.chk` accumulates them;

and `runBody_eq` says that this is `runBody` (`finalEnv` is `ρ`). A
per-program proof never mentions an intermediate environment: a fact
`Rd ρ d w` (`ρ[d]! = w`), once proved, is used as it is by every later
op, so a step costs the kernel O(1).

The rest of the block is written `is ++ R` so that a body can be given
in chunks (`c₁ ++ (c₂ ++ …)`): the kernel's recursion depth on the
program is then the chunk size, not the block size.

This file is a spike: one block, ending in `halt`.
-/

namespace SeaBed.Deep.Cert

open SeaBed.Passive (chk)
open SeaBed.Deep.PassiveSound (getElem!_set! size_set!)

/-! ## The run from a fixed environment -/

/-- The table and the checks of the ops in order, every operand read
from `ρ`. -/
def evalFix (o : Oracle) (ρ : Env) :
    List Instr → ObjTable → Except Outcome Unit → ObjTable × Except Outcome Unit
  | [], t, k => (t, k)
  | .pure _ op args _ _ :: is, t, k => evalFix o ρ is t (chk k (op.guard (ρ.gets args)))
  | .eff _ op args _ _ :: is, t, k =>
    evalFix o ρ is (op.value o t (ρ.gets args)).2 (chk k (op.guard t (ρ.gets args)))

/-- `ρ` holds the value of every op, computed from `ρ`. -/
def Sat (o : Oracle) (ρ : Env) : List Instr → ObjTable → Prop
  | [], _ => True
  | .pure d op args _ _ :: is, t => ρ[d]! = op.value (ρ.gets args) ∧ Sat o ρ is t
  | .eff d op args _ _ :: is, t =>
    (∀ x, d = some x → ρ[x]! = (op.value o t (ρ.gets args)).1) ∧
      Sat o ρ is (op.value o t (ρ.gets args)).2

/-- The environment after the lets of the ops (all of them, whatever the
checks say). -/
def finalEnv (o : Oracle) : List Instr → Env → ObjTable → Env
  | [], σ, _ => σ
  | .pure d op args _ _ :: is, σ, t => finalEnv o is (σ.set! d (op.value (σ.gets args))) t
  | .eff d op args _ _ :: is, σ, t =>
    finalEnv o is (σ.setDst d (op.value o t (σ.gets args)).1) (op.value o t (σ.gets args)).2

/-- The operands are slots outside `[b, hi)`. -/
def ArgsOk (b hi : Nat) (args : List Nat) : Prop := ∀ a ∈ args, a < b ∨ hi ≤ a

/-- The ops write increasing slots of `[b, hi)` and read none that a
later op (or the op itself) writes. -/
def WF (hi : Nat) : List Instr → Nat → Prop
  | [], _ => True
  | .pure d _ args _ _ :: is, b => ArgsOk b hi args ∧ b ≤ d ∧ d < hi ∧ WF hi is (d + 1)
  | .eff (some d) _ args _ _ :: is, b => ArgsOk b hi args ∧ b ≤ d ∧ d < hi ∧ WF hi is (d + 1)
  | .eff none _ args _ _ :: is, b => ArgsOk b hi args ∧ WF hi is b

/-- The run of the ops, from their table and checks. -/
def fin (ρ : Env) : ObjTable × Except Outcome Unit → Except Outcome (Env × ObjTable)
  | (t, .ok ()) => .ok (ρ, t)
  | (_, .error e) => .error e

theorem chk_error (e : Outcome) (g : Except Outcome Unit) : chk (.error e) g = .error e := rfl

theorem chk_ok (g : Except Outcome Unit) : chk (.ok ()) g = g := rfl

theorem chk_ok_right (k : Except Outcome Unit) : chk k (.ok ()) = k := by
  rcases k with e | ⟨⟩ <;> rfl

theorem evalFix_error (o : Oracle) (ρ : Env) (is : List Instr) (t : ObjTable) (e : Outcome) :
    (evalFix o ρ is t (.error e)).2 = .error e := by
  induction is generalizing t with
  | nil => rfl
  | cons i is ih => cases i <;> simp only [evalFix, chk_error, ih]

theorem fin_error (ρ : Env) (x : ObjTable × Except Outcome Unit) (e : Outcome)
    (h : x.2 = .error e) : fin ρ x = .error e := by
  obtain ⟨t, k⟩ := x
  simp only at h
  subst h
  rfl

theorem gets_congr {ρ σ : Env} {b hi : Nat} {args : List Nat} (h : ArgsOk b hi args)
    (hf : ∀ x, x < b ∨ hi ≤ x → ρ[x]! = σ[x]!) : ρ.gets args = σ.gets args := by
  simp only [Env.gets]
  exact List.map_congr_left fun a ha => hf a (h a ha)

/-- A well-formed block's run is its equations on the final
environment. -/
theorem runBody_eq (o : Oracle) (hi : Nat) (is : List Instr) (b : Nat) (σ : Env) (t : ObjTable)
    (hwf : WF hi is b) (hhi : hi ≤ σ.size) :
    (∀ x, x < b ∨ hi ≤ x → (finalEnv o is σ t)[x]! = σ[x]!) ∧
    Sat o (finalEnv o is σ t) is t ∧
    runBody is σ o t = fin (finalEnv o is σ t) (evalFix o (finalEnv o is σ t) is t (.ok ())) := by
  induction is generalizing b σ t with
  | nil => exact ⟨fun _ _ => rfl, trivial, rfl⟩
  | cons i is ih =>
    cases i with
    | pure d op args tr loc =>
      obtain ⟨ha, hbd, hd, hwf'⟩ := hwf
      obtain ⟨hfr, hsat, hrun⟩ := ih (d + 1) (σ.set! d (op.value (σ.gets args))) t hwf'
        (by rw [size_set!]; exact hhi)
      simp only [finalEnv, Sat, evalFix, chk_ok]
      generalize finalEnv o is (σ.set! d (op.value (σ.gets args))) t = ρ at hfr hsat hrun ⊢
      have hfr' : ∀ x, x < b ∨ hi ≤ x → ρ[x]! = σ[x]! := by
        intro x hx
        rw [hfr x (by omega), getElem!_set!, ite_eq_right_of_eq_false _ _ (by simp; omega)]
      have hg := gets_congr ha hfr'
      have hρd : ρ[d]! = op.value (σ.gets args) := by
        rw [hfr d (by omega), getElem!_set!, ite_eq_left_of_eq_true _ _ (by simp; omega)]
      rw [hg]
      refine ⟨hfr', ⟨hρd, hsat⟩, ?_⟩
      simp only [runBody, Instr.exec, PureOp.eval_eq_guard]
      cases hgd : op.guard (σ.gets args) with
      | error e =>
        simp only [Except.map]
        exact (fin_error _ _ e (evalFix_error ..)).symm
      | ok u => cases u; simpa [Except.map] using hrun
    | eff dst op args tr loc =>
      cases dst with
      | none =>
        obtain ⟨ha, hwf'⟩ := hwf
        obtain ⟨hfr, hsat, hrun⟩ := ih b σ (op.value o t (σ.gets args)).2 hwf' hhi
        simp only [finalEnv, Sat, evalFix, chk_ok, Env.setDst]
        generalize finalEnv o is σ (op.value o t (σ.gets args)).2 = ρ at hfr hsat hrun ⊢
        have hg := gets_congr ha hfr
        rw [hg]
        refine ⟨hfr, ?_, ?_⟩
        · exact ⟨fun x hx => (nomatch hx), hsat⟩
        simp only [runBody, Instr.exec, EffOp.eval_eq_guard]
        cases hgd : op.guard t (σ.gets args) with
        | error e =>
          simp only [Except.map]
          exact (fin_error _ _ e (evalFix_error ..)).symm
        | ok u => cases u; simpa [Except.map, Env.setDst] using hrun
      | some d =>
        obtain ⟨ha, hbd, hd, hwf'⟩ := hwf
        obtain ⟨hfr, hsat, hrun⟩ := ih (d + 1) (σ.set! d (op.value o t (σ.gets args)).1)
          (op.value o t (σ.gets args)).2 hwf' (by rw [size_set!]; exact hhi)
        simp only [finalEnv, Sat, evalFix, chk_ok, Env.setDst]
        generalize finalEnv o is (σ.set! d (op.value o t (σ.gets args)).1)
          (op.value o t (σ.gets args)).2 = ρ at hfr hsat hrun ⊢
        have hfr' : ∀ x, x < b ∨ hi ≤ x → ρ[x]! = σ[x]! := by
          intro x hx
          rw [hfr x (by omega), getElem!_set!, ite_eq_right_of_eq_false _ _ (by simp; omega)]
        have hg := gets_congr ha hfr'
        have hρd : ρ[d]! = (op.value o t (σ.gets args)).1 := by
          rw [hfr d (by omega), getElem!_set!, ite_eq_left_of_eq_true _ _ (by simp; omega)]
        rw [hg]
        refine ⟨hfr', ⟨fun x hx => (by cases hx; exact hρd), hsat⟩, ?_⟩
        simp only [runBody, Instr.exec, EffOp.eval_eq_guard]
        cases hgd : op.guard t (σ.gets args) with
        | error e =>
          simp only [Except.map]
          exact (fin_error _ _ e (evalFix_error ..)).symm
        | ok u => cases u; simpa [Except.map, Env.setDst] using hrun

/-! ## One block ending in `halt` -/

/-- The environment at the end of the one block of a program. -/
def envOf (o : Oracle) (slots : Nat) (body : List Instr) (t : ObjTable) : Env :=
  finalEnv o body (Array.replicate slots default) t

/-- The environment at the end of the block satisfies the block's
equations. -/
theorem single_sat (slots hi : Nat) (body : List Instr) (hwf : WF hi body 0)
    (hhi : Nat.ble hi slots = true) (o : Oracle) (t : ObjTable) :
    Sat o (envOf o slots body t) body t :=
  (runBody_eq o hi body 0 (Array.replicate slots default) t hwf
    (by simpa using Nat.le_of_ble_eq_true hhi)).2.1

/-- The outcome of a one-block program ending in `halt`: the checks of
its ops on the environment at the end of the block. -/
theorem single_halt (slots hi : Nat) (params : List Nat) (observe : List (Nat × String))
    (body : List Instr) (loc : String) (hwf : WF hi body 0) (hhi : Nat.ble hi slots = true)
    (o : Oracle) (t : ObjTable) :
    ((Prog.mk slots [CBlock.mk params observe body (.halt loc)].toArray).denote o t).map (·.1) =
      chk (evalFix o (envOf o slots body t) body t (.ok ())).2 (.ok ()) := by
  obtain ⟨-, -, hrun⟩ := runBody_eq o hi body 0 (Array.replicate slots default) t hwf
    (by simpa using Nat.le_of_ble_eq_true hhi)
  rw [← Prog.run_eq_denote]
  simp only [Prog.run, List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
    Prog.runBlocks, Prog.env0, List.getElem?_toArray, List.getElem?_cons_zero, hrun, envOf]
  generalize evalFix o _ body t (.ok ()) = x
  obtain ⟨t', k⟩ := x
  rcases k with e | ⟨⟩ <;> rfl

/-! ## The steps of a per-program proof -/

/-- Slot `d` of `ρ` holds `w`. -/
def Rd (ρ : Env) (d : Nat) (w : Val) : Prop := ρ[d]! = w

/-- The state of a per-program proof at the ops `L`: `ρ` satisfies their
equations from table `t`, and the block's checks `X` are those of `L`
from table `t` and the checks `k` so far. -/
structure St (o : Oracle) (ρ : Env) (X : ObjTable × Except Outcome Unit) (L : List Instr)
    (t : ObjTable) (k : Except Outcome Unit) : Prop where
  sat : Sat o ρ L t
  run : X = evalFix o ρ L t k

variable {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit} {is R : List Instr}
  {t t' : ObjTable} {k g : Except Outcome Unit} {d : Nat} {tr : Bool} {loc : String}
  {args : List Nat} {w v : Val}

theorem St.init (h : Sat o ρ is t) : St o ρ (evalFix o ρ is t (.ok ())) is t (.ok ()) := ⟨h, rfl⟩

theorem St.next (st : St o ρ X ([] ++ R) t k) : St o ρ X R t k := st

theorem St.done (st : St o ρ X [] t k) : chk X.2 (.ok ()) = chk k (.ok ()) := by
  rw [st.run]; rfl

/-- A pure op: its check passes (the operands have the right kinds). -/
theorem St.pure {op : PureOp} (st : St o ρ X ((.pure d op args tr loc :: is) ++ R) t k)
    (hg : op.guard (ρ.gets args) = .ok ()) : St o ρ X (is ++ R) t k :=
  ⟨st.sat.2, by rw [st.run]; show evalFix o ρ (is ++ R) t (chk k _) = _; rw [hg, chk_ok_right]⟩

theorem St.pure_rd {op : PureOp} (st : St o ρ X ((.pure d op args tr loc :: is) ++ R) t k)
    (hv : op.value (ρ.gets args) = w) : Rd ρ d w := st.sat.1.trans hv

/-- An op with an effect and a check `g`. -/
theorem St.eff {op : EffOp} {dst : Option Nat}
    (st : St o ρ X ((.eff dst op args tr loc :: is) ++ R) t k)
    (hv : op.value o t (ρ.gets args) = (v, t')) (hg : op.guard t (ρ.gets args) = g) :
    St o ρ X (is ++ R) t' (chk k g) :=
  ⟨by have := st.sat.2; rwa [hv] at this,
   by rw [st.run]; show evalFix o ρ (is ++ R) _ (chk k _) = _; rw [hv, hg]⟩

/-- An op with an effect whose check is the first of the block. -/
theorem St.eff_first {op : EffOp} {dst : Option Nat}
    (st : St o ρ X ((.eff dst op args tr loc :: is) ++ R) t (.ok ()))
    (hv : op.value o t (ρ.gets args) = (v, t')) (hg : op.guard t (ρ.gets args) = g) :
    St o ρ X (is ++ R) t' g := St.eff st hv hg

/-- An op with an effect whose check passes (only the operands' kinds). -/
theorem St.eff_ok {op : EffOp} {dst : Option Nat}
    (st : St o ρ X ((.eff dst op args tr loc :: is) ++ R) t k)
    (hv : op.value o t (ρ.gets args) = (v, t')) (hg : op.guard t (ρ.gets args) = .ok ()) :
    St o ρ X (is ++ R) t' k := by
  have := St.eff st hv hg; rwa [chk_ok_right] at this

theorem St.eff_rd {op : EffOp}
    (st : St o ρ X ((.eff (some d) op args tr loc :: is) ++ R) t k)
    (hv : op.value o t (ρ.gets args) = (v, t')) : Rd ρ d v := by
  have := st.sat.1 d rfl; rwa [hv] at this

/-! ### Well-formedness, built from the end of the block -/

/-- Slot `a` is outside `[b, hi)`. -/
def ok1 (b hi a : Nat) : Bool := (Nat.ble (Nat.succ a) b).or (Nat.ble hi a)

theorem ok1_iff {b hi a : Nat} : ok1 b hi a = true ↔ (a < b ∨ hi ≤ a) := by
  simp only [ok1, Bool.or_eq_true, Nat.ble_eq]; omega

theorem ArgsOk.nil {b hi : Nat} : ArgsOk b hi [] := fun _ h => nomatch h

/-- One operand at a time: a list is never matched by the kernel. -/
theorem ArgsOk.cons {b hi a : Nat} {as : List Nat} (h : ok1 b hi a = true) (hs : ArgsOk b hi as) :
    ArgsOk b hi (a :: as) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ok1_iff.mp h
  · exact hs x hx

/-- The test of an op's result slot: its range, and the next bound. -/
def dstOkB (b hi d b' : Nat) : Bool :=
  (Nat.ble b d).and ((Nat.ble (Nat.succ d) hi).and (Nat.beq b' (Nat.succ d)))

theorem WF.nil {hi b : Nat} : WF hi [] b := trivial

theorem WF.next {hi b : Nat} (h : WF hi R b) : WF hi ([] ++ R) b := h

theorem WF.pure {hi b b' : Nat} {op : PureOp} (ha : ArgsOk b hi args) (hc : dstOkB b hi d b' = true)
    (h : WF hi (is ++ R) b') : WF hi ((.pure d op args tr loc :: is) ++ R) b := by
  simp only [dstOkB, Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  cases Nat.eq_of_beq_eq_true h3
  exact ⟨ha, h1, h2, h⟩

theorem WF.effSome {hi b b' : Nat} {op : EffOp} (ha : ArgsOk b hi args)
    (hc : dstOkB b hi d b' = true) (h : WF hi (is ++ R) b') :
    WF hi ((.eff (some d) op args tr loc :: is) ++ R) b := by
  simp only [dstOkB, Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  cases Nat.eq_of_beq_eq_true h3
  exact ⟨ha, h1, h2, h⟩

theorem WF.effNone {hi b : Nat} {op : EffOp} (ha : ArgsOk b hi args)
    (h : WF hi (is ++ R) b) : WF hi ((.eff none op args tr loc :: is) ++ R) b :=
  ⟨ha, h⟩

/-! ### The ops: value and check on operands of the right kinds

One lemma per op and kind of operands, proved once here; a per-program
proof applies it to the `Rd` facts of the op's operands. -/

section Ops
variable {a b c e f : Nat} {n site : Nat}

theorem gets1 {x : Val} (ha : Rd ρ a x) : ρ.gets [a] = [x] := by
  simp only [Env.gets, List.map]; rw [ha]

theorem gets2 {x y : Val} (ha : Rd ρ a x) (hb : Rd ρ b y) : ρ.gets [a, b] = [x, y] := by
  simp only [Env.gets, List.map]; rw [ha, hb]

theorem gets5 {x y z u s : Val} (ha : Rd ρ a x) (hb : Rd ρ b y) (hc : Rd ρ c z)
    (he : Rd ρ e u) (hf : Rd ρ f s) : ρ.gets [a, b, c, e, f] = [x, y, z, u, s] := by
  simp only [Env.gets, List.map]; rw [ha, hb, hc, he, hf]

theorem getBv_bv (w : Nat) (x : BitVec w) : (Val.bv w x).getBv w = .ok x := by
  simp [Val.getBv]

theorem getU64_bv (x : BitVec 64) : (Val.bv 64 x).getU64 = .ok x := by
  simp [Val.getU64]

/-- The value and the check of a pure op whose `eval` is `ok x`. -/
theorem pure_of_eval {op : PureOp} {vs : List Val} {x : Val} (h : op.eval vs = .ok x) :
    op.value vs = x ∧ op.guard vs = .ok () := by
  simp [PureOp.value, PureOp.guard, h, Except.map]

theorem const_ok {x : Val} :
    (PureOp.const x).value (ρ.gets []) = x ∧ (PureOp.const x).guard (ρ.gets []) = .ok () :=
  pure_of_eval rfl

theorem bin_ok {kk : BinK} {w : Nat} {x y : BitVec w} (ha : Rd ρ a (.bv w x))
    (hb : Rd ρ b (.bv w y)) :
    (PureOp.bin kk w).value (ρ.gets [a, b]) = .bv w (kk.eval x y) ∧
      (PureOp.bin kk w).guard (ρ.gets [a, b]) = .ok () := by
  rw [gets2 ha hb]; apply pure_of_eval
  simp [PureOp.eval, getBv_bv, bind, Except.bind, pure, Except.pure]

theorem boolBin_ok {kk : BoolK} {x y : Bool} (ha : Rd ρ a (.bool x)) (hb : Rd ρ b (.bool y)) :
    (PureOp.boolBin kk).value (ρ.gets [a, b]) = .bool (kk.eval x y) ∧
      (PureOp.boolBin kk).guard (ρ.gets [a, b]) = .ok () := by
  rw [gets2 ha hb]; exact pure_of_eval rfl

theorem icmp_ok {p : Sea.Pred} {w : Nat} {x y : BitVec w} (ha : Rd ρ a (.bv w x))
    (hb : Rd ρ b (.bv w y)) :
    (PureOp.icmp p w).value (ρ.gets [a, b]) = .bool (p.eval x y) ∧
      (PureOp.icmp p w).guard (ρ.gets [a, b]) = .ok () := by
  rw [gets2 ha hb]; apply pure_of_eval
  simp [PureOp.eval, getBv_bv, bind, Except.bind, pure, Except.pure]

theorem sext_ok {src w : Nat} {x : BitVec src} (ha : Rd ρ a (.bv src x)) :
    (PureOp.sext src w).value (ρ.gets [a]) = .bv w (x.signExtend w) ∧
      (PureOp.sext src w).guard (ρ.gets [a]) = .ok () := by
  rw [gets1 ha]; apply pure_of_eval
  simp [PureOp.eval, getBv_bv, bind, Except.bind, pure, Except.pure]

theorem ptrAdd_ok {p : Ptr} {x : BitVec 64} (ha : Rd ρ a (.ptr p)) (hb : Rd ρ b (.bv 64 x)) :
    PureOp.ptrAdd.value (ρ.gets [a, b]) = .ptr (p.add x) ∧
      PureOp.ptrAdd.guard (ρ.gets [a, b]) = .ok () := by
  rw [gets2 ha hb]; exact pure_of_eval rfl

theorem const_v {x : Val} : (PureOp.const x).value (ρ.gets []) = x := const_ok.1
theorem const_g {x : Val} : (PureOp.const x).guard (ρ.gets []) = .ok () := const_ok.2

theorem bin_v {kk : BinK} {w : Nat} {x y : BitVec w} (ha : Rd ρ a (.bv w x))
    (hb : Rd ρ b (.bv w y)) : (PureOp.bin kk w).value (ρ.gets [a, b]) = .bv w (kk.eval x y) :=
  (bin_ok ha hb).1
theorem bin_g {kk : BinK} {w : Nat} {x y : BitVec w} (ha : Rd ρ a (.bv w x))
    (hb : Rd ρ b (.bv w y)) : (PureOp.bin kk w).guard (ρ.gets [a, b]) = .ok () :=
  (bin_ok ha hb).2

theorem boolBin_v {kk : BoolK} {x y : Bool} (ha : Rd ρ a (.bool x)) (hb : Rd ρ b (.bool y)) :
    (PureOp.boolBin kk).value (ρ.gets [a, b]) = .bool (kk.eval x y) := (boolBin_ok ha hb).1
theorem boolBin_g {kk : BoolK} {x y : Bool} (ha : Rd ρ a (.bool x)) (hb : Rd ρ b (.bool y)) :
    (PureOp.boolBin kk).guard (ρ.gets [a, b]) = .ok () := (boolBin_ok ha hb).2

theorem icmp_v {p : Sea.Pred} {w : Nat} {x y : BitVec w} (ha : Rd ρ a (.bv w x))
    (hb : Rd ρ b (.bv w y)) : (PureOp.icmp p w).value (ρ.gets [a, b]) = .bool (p.eval x y) :=
  (icmp_ok ha hb).1
theorem icmp_g {p : Sea.Pred} {w : Nat} {x y : BitVec w} (ha : Rd ρ a (.bv w x))
    (hb : Rd ρ b (.bv w y)) : (PureOp.icmp p w).guard (ρ.gets [a, b]) = .ok () :=
  (icmp_ok ha hb).2

theorem sext_v {src w : Nat} {x : BitVec src} (ha : Rd ρ a (.bv src x)) :
    (PureOp.sext src w).value (ρ.gets [a]) = .bv w (x.signExtend w) := (sext_ok ha).1
theorem sext_g {src w : Nat} {x : BitVec src} (ha : Rd ρ a (.bv src x)) :
    (PureOp.sext src w).guard (ρ.gets [a]) = .ok () := (sext_ok ha).2

theorem ptrAdd_v {p : Ptr} {x : BitVec 64} (ha : Rd ρ a (.ptr p)) (hb : Rd ρ b (.bv 64 x)) :
    PureOp.ptrAdd.value (ρ.gets [a, b]) = .ptr (p.add x) := (ptrAdd_ok ha hb).1
theorem ptrAdd_g {p : Ptr} {x : BitVec 64} (ha : Rd ρ a (.ptr p)) (hb : Rd ρ b (.bv 64 x)) :
    PureOp.ptrAdd.guard (ρ.gets [a, b]) = .ok () := (ptrAdd_ok ha hb).2

theorem nondet_v {w : Nat} :
    (EffOp.nondet w site).value o t (ρ.gets []) = (.bv w (o.scalar site w), t) := rfl

theorem nondet_g {w : Nat} : (EffOp.nondet w site).guard t (ρ.gets []) = .ok () := rfl

theorem memNondet_v :
    (EffOp.memNondet site).value o t (ρ.gets []) = (.mem (SeaBed.Passive.memNondet o site), t) :=
  rfl

theorem memNondet_g : (EffOp.memNondet site).guard t (ρ.gets []) = .ok () := rfl

theorem alloca_v {x : BitVec 64} (ha : Rd ρ a (.bv 64 x)) :
    (EffOp.alloca site).value o t (ρ.gets [a]) =
      (.ptr (t.alloc .stack x site).1, (t.alloc .stack x site).2) := by
  rw [gets1 ha]; rfl

theorem alloca_g {x : BitVec 64} (ha : Rd ρ a (.bv 64 x)) :
    (EffOp.alloca site).guard t (ρ.gets [a]) = .ok () := by
  rw [gets1 ha]; rfl

theorem load_v {m : Mem} {p : Ptr} (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) :
    (EffOp.load n).value o t (ρ.gets [a, b]) = (.bv (8 * n) (m.readBytes p n), t) := by
  rw [gets2 ha hb]; rfl

theorem load_g {m : Mem} {p : Ptr} (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) :
    (EffOp.load n).guard t (ρ.gets [a, b]) = Guard.load t m p n := by
  rw [gets2 ha hb]; rfl

theorem memmove_v {tracked : Bool} {m src : Mem} {p q : Ptr} {x : BitVec 64}
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) (hc : Rd ρ c (.mem src))
    (he : Rd ρ e (.ptr q)) (hf : Rd ρ f (.bv 64 x)) :
    (EffOp.memmove tracked).value o t (ρ.gets [a, b, c, e, f]) =
      (.mem (Total.memmove m p src q x tracked), t) := by
  rw [gets5 ha hb hc he hf]; rfl

theorem memmove_g {tracked : Bool} {m src : Mem} {p q : Ptr} {x : BitVec 64}
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) (hc : Rd ρ c (.mem src))
    (he : Rd ρ e (.ptr q)) (hf : Rd ρ f (.bv 64 x)) :
    (EffOp.memmove tracked).guard t (ρ.gets [a, b, c, e, f]) = Guard.memmove t p q x := by
  rw [gets5 ha hb hc he hf]; rfl

theorem check_v {x : Bool} (ha : Rd ρ a (.bool x)) :
    (EffOp.check n).value o t (ρ.gets [a]) = (.bool true, t) := by
  rw [gets1 ha]; rfl

theorem check_g {x : Bool} (ha : Rd ρ a (.bool x)) :
    (EffOp.check n).guard t (ρ.gets [a]) = Guard.check n x := by
  rw [gets1 ha]; rfl

/-! ### One step per op

The step of each op as one lemma (one application for the kernel): from
the state at the op and the `Rd` facts of its operands, the `Rd` fact
of its slot and the state after it. -/

/-- A step: slot `d` holds `w`, and the state after the op. -/
structure Stp (o : Oracle) (ρ : Env) (X : ObjTable × Except Outcome Unit) (d : Nat) (w : Val)
    (L : List Instr) (t : ObjTable) (k : Except Outcome Unit) : Prop where
  rd : Rd ρ d w
  st : St o ρ X L t k

/-- The first check of a block is the check itself. -/
theorem St.first (st : St o ρ X is t (chk (.ok ()) g)) : St o ρ X is t g := st

theorem Stp.first (s : Stp o ρ X d w is t (chk (.ok ()) g)) : Stp o ρ X d w is t g := s

theorem Stp.pure {op : PureOp} (st : St o ρ X ((.pure d op args tr loc :: is) ++ R) t k)
    (h : op.value (ρ.gets args) = w ∧ op.guard (ρ.gets args) = .ok ()) :
    Stp o ρ X d w (is ++ R) t k := ⟨St.pure_rd st h.1, St.pure st h.2⟩

theorem Stp.eff_ok {op : EffOp} (st : St o ρ X ((.eff (some d) op args tr loc :: is) ++ R) t k)
    (hv : op.value o t (ρ.gets args) = (v, t')) (hg : op.guard t (ρ.gets args) = .ok ()) :
    Stp o ρ X d v (is ++ R) t' k := ⟨St.eff_rd st hv, St.eff_ok st hv hg⟩

theorem Stp.eff {op : EffOp} (st : St o ρ X ((.eff (some d) op args tr loc :: is) ++ R) t k)
    (hv : op.value o t (ρ.gets args) = (v, t')) (hg : op.guard t (ρ.gets args) = g) :
    Stp o ρ X d v (is ++ R) t' (chk k g) := ⟨St.eff_rd st hv, St.eff st hv hg⟩

namespace S

theorem const {x : Val} (st : St o ρ X ((.pure d (.const x) [] tr loc :: is) ++ R) t k) :
    Stp o ρ X d x (is ++ R) t k := Stp.pure st const_ok

theorem bin {kk : BinK} {w : Nat} {x y : BitVec w}
    (st : St o ρ X ((.pure d (.bin kk w) [a, b] tr loc :: is) ++ R) t k)
    (ha : Rd ρ a (.bv w x)) (hb : Rd ρ b (.bv w y)) :
    Stp o ρ X d (.bv w (kk.eval x y)) (is ++ R) t k := Stp.pure st (bin_ok ha hb)

theorem boolBin {kk : BoolK} {x y : Bool}
    (st : St o ρ X ((.pure d (.boolBin kk) [a, b] tr loc :: is) ++ R) t k)
    (ha : Rd ρ a (.bool x)) (hb : Rd ρ b (.bool y)) :
    Stp o ρ X d (.bool (kk.eval x y)) (is ++ R) t k := Stp.pure st (boolBin_ok ha hb)

theorem icmp {p : Sea.Pred} {w : Nat} {x y : BitVec w}
    (st : St o ρ X ((.pure d (.icmp p w) [a, b] tr loc :: is) ++ R) t k)
    (ha : Rd ρ a (.bv w x)) (hb : Rd ρ b (.bv w y)) :
    Stp o ρ X d (.bool (p.eval x y)) (is ++ R) t k := Stp.pure st (icmp_ok ha hb)

theorem sext {src w : Nat} {x : BitVec src}
    (st : St o ρ X ((.pure d (.sext src w) [a] tr loc :: is) ++ R) t k)
    (ha : Rd ρ a (.bv src x)) :
    Stp o ρ X d (.bv w (x.signExtend w)) (is ++ R) t k := Stp.pure st (sext_ok ha)

theorem ptrAdd {p : Ptr} {x : BitVec 64}
    (st : St o ρ X ((.pure d .ptrAdd [a, b] tr loc :: is) ++ R) t k)
    (ha : Rd ρ a (.ptr p)) (hb : Rd ρ b (.bv 64 x)) :
    Stp o ρ X d (.ptr (p.add x)) (is ++ R) t k := Stp.pure st (ptrAdd_ok ha hb)

theorem nondet {w : Nat}
    (st : St o ρ X ((.eff (some d) (.nondet w site) [] tr loc :: is) ++ R) t k) :
    Stp o ρ X d (.bv w (o.scalar site w)) (is ++ R) t k := Stp.eff_ok st nondet_v nondet_g

theorem memNondet
    (st : St o ρ X ((.eff (some d) (.memNondet site) [] tr loc :: is) ++ R) t k) :
    Stp o ρ X d (.mem (SeaBed.Passive.memNondet o site)) (is ++ R) t k :=
  Stp.eff_ok st memNondet_v memNondet_g

theorem alloca {x : BitVec 64}
    (st : St o ρ X ((.eff (some d) (.alloca site) [a] tr loc :: is) ++ R) t k)
    (ha : Rd ρ a (.bv 64 x)) :
    Stp o ρ X d (.ptr (t.alloc .stack x site).1) (is ++ R) (t.alloc .stack x site).2 k :=
  Stp.eff_ok st (alloca_v ha) (alloca_g ha)

theorem load {m : Mem} {p : Ptr}
    (st : St o ρ X ((.eff (some d) (.load n) [a, b] tr loc :: is) ++ R) t k)
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) :
    Stp o ρ X d (.bv (8 * n) (m.readBytes p n)) (is ++ R) t (chk k (Guard.load t m p n)) :=
  Stp.eff st (load_v ha hb) (load_g ha hb)

theorem memmove {tracked : Bool} {m src : Mem} {p q : Ptr} {x : BitVec 64}
    (st : St o ρ X ((.eff (some d) (.memmove tracked) [a, b, c, e, f] tr loc :: is) ++ R) t k)
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) (hc : Rd ρ c (.mem src))
    (he : Rd ρ e (.ptr q)) (hf : Rd ρ f (.bv 64 x)) :
    Stp o ρ X d (.mem (Total.memmove m p src q x tracked)) (is ++ R) t
      (chk k (Guard.memmove t p q x)) :=
  Stp.eff st (memmove_v ha hb hc he hf) (memmove_g ha hb hc he hf)

theorem check {x : Bool}
    (st : St o ρ X ((.eff none (.check n) [a] tr loc :: is) ++ R) t k)
    (ha : Rd ρ a (.bool x)) :
    St o ρ X (is ++ R) t (chk k (Guard.check n x)) := St.eff st (check_v ha) (check_g ha)

end S

end Ops

end SeaBed.Deep.Cert
