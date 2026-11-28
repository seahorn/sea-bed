import SeaBed.Deep.PassiveSound
import SeaBed.Deep.PassiveOps

/-!
# Certificates: a block's run as equations on its final environment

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

The body of a block is given in chunks, `i₁ :: … :: R'` with `R'` the
constant of the next chunk: the kernel's recursion depth on the program
is then the chunk size, not the block size.

## The parts

* `body_run`, the contact lemma: the run of a well-formed body is its
  checks on any final environment `ρ` (framed by the block's slots) from
  the state `St o ρ X body t (.ok ())`; `single_halt` applies it to a
  program of one block that ends in `halt`.
* The step lemmas `S.*`, one per op shape, with one interface (see
  "The steps of a per-program proof"); `St.fin` and `St.done` end a body.
* `WF.*`: well-formedness of a concrete body in the kernel, one
  application per op; `wfB`/`wfB_sound`: the same by evaluation.

`SeaBed.Deep.CertElab` builds the per-program proofs, one theorem per
chunk. The step lemmas of the other ops are in `SeaBed.Deep.CertOps`.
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
  | [], b => b ≤ hi
  | .pure d _ args _ _ :: is, b => ArgsOk b hi args ∧ b ≤ d ∧ WF hi is (d + 1)
  | .eff (some d) _ args _ _ :: is, b => ArgsOk b hi args ∧ b ≤ d ∧ WF hi is (d + 1)
  | .eff none _ args _ _ :: is, b => ArgsOk b hi args ∧ WF hi is b

/-- The slots written are below `hi`. -/
theorem WF.le {hi : Nat} {is : List Instr} {b : Nat} (h : WF hi is b) : b ≤ hi := by
  induction is generalizing b with
  | nil => exact h
  | cons i is ih =>
    cases i with
    | pure d op args tr loc => exact Nat.le_trans h.2.1 (Nat.le_of_succ_le (ih h.2.2))
    | eff dst op args tr loc =>
      cases dst with
      | none => exact ih h.2
      | some d => exact Nat.le_trans h.2.1 (Nat.le_of_succ_le (ih h.2.2))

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
      obtain ⟨ha, hbd, hwf'⟩ := hwf
      have hd : d < hi := hwf'.le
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
        obtain ⟨ha, hbd, hwf'⟩ := hwf
        have hd : d < hi := hwf'.le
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

/-! ## The contact lemma: a block's run from its final environment -/

/-- `ρ` and `σ` agree outside `[lo, hi)`. -/
def Frame (lo hi : Nat) (ρ σ : Env) : Prop := ∀ x, x < lo ∨ hi ≤ x → ρ[x]! = σ[x]!

theorem finalEnv_size (o : Oracle) (is : List Instr) (σ : Env) (t : ObjTable) :
    (finalEnv o is σ t).size = σ.size := by
  induction is generalizing σ t with
  | nil => rfl
  | cons i is ih =>
    cases i with
    | pure d op args tr loc => simp only [finalEnv, ih, size_set!]
    | eff dst op args tr loc => cases dst <;> simp only [finalEnv, ih, Env.setDst, size_set!]

/-- The state of a per-program proof at the ops `L`: `ρ` satisfies their
equations from table `t`, and the block's table and checks `X` are those
of `L` from table `t` and the checks `k` so far. -/
structure St (o : Oracle) (ρ : Env) (X : ObjTable × Except Outcome Unit) (L : List Instr)
    (t : ObjTable) (k : Except Outcome Unit) : Prop where
  sat : Sat o ρ L t
  run : X = evalFix o ρ L t k

/-- The run of a well-formed block body from `σ` is its table and checks
`X` on an environment `ρ` that agrees with `σ` outside the slots it
writes: what holds of every such `ρ` and `X` from the state at the first
op holds of the run. The only use of `WF`, and the only lemma about a
block that mentions an intermediate environment. -/
theorem body_run {o : Oracle} {hi lo : Nat} {body : List Instr} {σ : Env} {t : ObjTable}
    {P : Env → ObjTable × Except Outcome Unit → Prop}
    (hwf : WF hi body lo) (hhi : hi ≤ σ.size)
    (h : ∀ ρ X, Frame lo hi ρ σ → ρ.size = σ.size → St o ρ X body t (.ok ()) → P ρ X) :
    ∃ ρ X, runBody body σ o t = fin ρ X ∧ P ρ X := by
  obtain ⟨hfr, hsat, hrun⟩ := runBody_eq o hi body lo σ t hwf hhi
  exact ⟨_, _, hrun, h _ _ hfr (finalEnv_size ..) ⟨hsat, rfl⟩⟩

/-! ## One block ending in `halt` -/

/-- The outcome of a one-block program ending in `halt` is `r o t` when
the block's checks are, from the state at its first op. -/
theorem single_halt {slots hi : Nat} {params : List Nat} {observe : List (Nat × String)}
    {body : List Instr} {loc : String} {r : Oracle → ObjTable → Except Outcome Unit}
    (hwf : WF hi body 0) (hhi : Nat.ble hi slots = true)
    (h : ∀ o t ρ X, St o ρ X body t (.ok ()) → chk X.2 (.ok ()) = r o t) (o : Oracle)
    (t : ObjTable) :
    ((Prog.mk slots [CBlock.mk params observe body (.halt loc)].toArray).denote o t).map (·.1) =
      r o t := by
  obtain ⟨ρ, X, hrun, hP⟩ := body_run (o := o) (t := t) (σ := Array.replicate slots default)
    (P := fun _ X => chk X.2 (.ok ()) = r o t) hwf
    (by simpa using Nat.le_of_ble_eq_true hhi) (fun ρ X _ _ st => h o t ρ X st)
  rw [← Prog.run_eq_denote, ← hP]
  simp only [Prog.run, List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
    Prog.runBlocks, Prog.env0, List.getElem?_toArray, List.getElem?_cons_zero, hrun]
  obtain ⟨t', k⟩ := X
  rcases k with e | ⟨⟩ <;> rfl

/-! ## The steps of a per-program proof

A per-program proof of a chunk of a block is a flat telescope under the
chunk's binders: one `have` per op, whose value is one application of
a step lemma `S.<shape>`. Every step lemma has the same interface:

* binders, in this order:
  1. the context `o ρ X` (the same in the whole chunk);
  2. the parameters of the op's shape that are not slots and repeat
     from op to op (`kk w`, `p w`, `n`, `tracked`, …);
  3. the state `t k` (the table and the checks at the op);
  4. the op's `tr loc`, its `site` if it has one, its result slot `d`,
     its operand slots `a b c e f`, and the ops after it `L`;
  5. the operands' typed values `x y …`;
  6. the proofs: `st : St o ρ X (op :: L) t k`, then one fact
     `Rd ρ a w` per operand;
* conclusion: `Rd ρ d w ∧ St o ρ X L t' k'` for an op with a result
  slot, `St o ρ X L t' k'` for one without; `w` is the op's value
  written out from the operands' values, `t'` the table after the op,
  and `k'` is `k` when the op's check passes on operands of the right
  kinds and `chk k g` when it is a guard `g`.

Why this order. The kernel infers the type of `f a₁ … aₙ` one argument
at a time, and instantiating argument `aⱼ` rebuilds the part of the
lemma's type that mentions it: the binders after it and the conclusion.
It caches the type of every prefix `f a₁ … aⱼ`, so the arguments that
repeat from op to op (1-3) cost nothing after the first op of a kind;
the proofs (6) are mentioned by nothing after them and cost O(1). What
remains is about one spine per data argument of (4) and (5). The
result is an `And`, not a structure with eight parameters, because a
projection costs the kernel one instantiation per parameter of the
structure at every use.
-/

theorem St.init {o : Oracle} {ρ : Env} {is : List Instr} {t : ObjTable} (h : Sat o ρ is t) :
    St o ρ (evalFix o ρ is t (.ok ())) is t (.ok ()) := ⟨h, rfl⟩

/-- The end of the body: `X` is the table and the checks so far. -/
theorem St.fin {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit} {t : ObjTable}
    {k : Except Outcome Unit} (st : St o ρ X [] t k) : X = (t, k) := st.run

/-- The terminator `halt`: the outcome is the checks of the body. -/
theorem St.done {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit} {t : ObjTable}
    {k : Except Outcome Unit} (st : St o ρ X [] t k) : chk X.2 (.ok ()) = chk k (.ok ()) := by
  rw [st.fin]

section Generic
variable {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit} {L : List Instr}
  {t t' : ObjTable} {k g : Except Outcome Unit} {d : Nat} {tr : Bool} {loc : String}
  {args : List Nat} {w v : Val}

/-- Slot `d` of `ρ` holds `w`. -/
def Rd (ρ : Env) (d : Nat) (w : Val) : Prop := ρ[d]! = w

/-- A pure op whose check passes. -/
theorem St.pure {op : PureOp} (st : St o ρ X (.pure d op args tr loc :: L) t k)
    (h : op.value (ρ.gets args) = w ∧ op.guard (ρ.gets args) = .ok ()) :
    Rd ρ d w ∧ St o ρ X L t k :=
  ⟨st.sat.1.trans h.1,
   ⟨st.sat.2, by rw [st.run]; show evalFix o ρ L t (chk k _) = _; rw [h.2, chk_ok_right]⟩⟩

/-- An op with an effect and a check `g`. -/
theorem St.eff {op : EffOp} {dst : Option Nat} (st : St o ρ X (.eff dst op args tr loc :: L) t k)
    (hv : op.value o t (ρ.gets args) = (v, t')) (hg : op.guard t (ρ.gets args) = g) :
    St o ρ X L t' (chk k g) :=
  ⟨by have := st.sat.2; rwa [hv] at this,
   by rw [st.run]; show evalFix o ρ L _ (chk k _) = _; rw [hv, hg]⟩

/-- An op with an effect whose check passes. -/
theorem St.eff_ok {op : EffOp} {dst : Option Nat}
    (st : St o ρ X (.eff dst op args tr loc :: L) t k)
    (hv : op.value o t (ρ.gets args) = (v, t')) (hg : op.guard t (ρ.gets args) = .ok ()) :
    St o ρ X L t' k := by
  have := St.eff st hv hg; rwa [chk_ok_right] at this

theorem St.eff_rd {op : EffOp} (st : St o ρ X (.eff (some d) op args tr loc :: L) t k)
    (hv : op.value o t (ρ.gets args) = (v, t')) : Rd ρ d v := by
  have := st.sat.1 d rfl; rwa [hv] at this

theorem St.effSome_ok {op : EffOp} (st : St o ρ X (.eff (some d) op args tr loc :: L) t k)
    (hv : op.value o t (ρ.gets args) = (v, t')) (hg : op.guard t (ρ.gets args) = .ok ()) :
    Rd ρ d v ∧ St o ρ X L t' k := ⟨St.eff_rd st hv, St.eff_ok st hv hg⟩

theorem St.effSome {op : EffOp} (st : St o ρ X (.eff (some d) op args tr loc :: L) t k)
    (hv : op.value o t (ρ.gets args) = (v, t')) (hg : op.guard t (ρ.gets args) = g) :
    Rd ρ d v ∧ St o ρ X L t' (chk k g) := ⟨St.eff_rd st hv, St.eff st hv hg⟩

end Generic

/-! ### Well-formedness in the kernel

`WF hi L lo` for a concrete list, from its end: one application per op,
`WF.<kind><n>` for an op of kind `pure`, `effSome` (an op with an effect
and a result slot) or `effNone` with `n ≤ 5` operands `a0 …`, else the
generic `WF.<kind>` with an `ArgsOk` proof built by `ArgsOk.cons`. The
index conditions are one Nat comparison each (`Nat.ble lo d` for the
result slot, `ok1 lo hi a` for an operand), decided by the kernel on
literals (`Eq.refl true`); the bound `hi` is checked once, at the end
(`WF.nil`). A Boolean function over the operand list would be one
proof, but the kernel's reduction of it costs more than the
comparisons it decides. -/

/-- Slot `a` is outside `[b, hi)`: `a < b || hi ≤ a`, by `Bool.rec`
(one reduction step for the kernel, where `||` unfolds a matcher). -/
noncomputable def ok1 (b hi a : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (Nat.ble hi a) true (Nat.ble (Nat.succ a) b)

theorem ok1_iff {b hi a : Nat} : ok1 b hi a = true ↔ (a < b ∨ hi ≤ a) := by
  unfold ok1
  cases h : Nat.ble (Nat.succ a) b
  · have : ¬ a + 1 ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; nomatch h
    show Nat.ble hi a = true ↔ _
    rw [Nat.ble_eq]; omega
  · have : a + 1 ≤ b := Nat.le_of_ble_eq_true h
    exact ⟨fun _ => .inl this, fun _ => rfl⟩

theorem ArgsOk.nil {b hi : Nat} : ArgsOk b hi [] := fun _ h => nomatch h

theorem ArgsOk.cons {b hi a : Nat} {as : List Nat} (h : ok1 b hi a = true) (hs : ArgsOk b hi as) :
    ArgsOk b hi (a :: as) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ok1_iff.mp h
  · exact hs x hx

namespace WF

theorem nil {hi lo : Nat} (h : Nat.ble lo hi = true) : WF hi [] lo := Nat.le_of_ble_eq_true h

theorem pure {hi : Nat} {op : PureOp} {tr : Bool} {loc : String} {d : Nat} {args : List Nat}
    {L : List Instr} {lo : Nat} (hd : Nat.ble lo d = true) (ha : ArgsOk lo hi args)
    (h : WF hi L d.succ) : WF hi (.pure d op args tr loc :: L) lo :=
  ⟨ha, Nat.le_of_ble_eq_true hd, h⟩

theorem effSome {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {d : Nat} {args : List Nat}
    {L : List Instr} {lo : Nat} (hd : Nat.ble lo d = true) (ha : ArgsOk lo hi args)
    (h : WF hi L d.succ) : WF hi (.eff (some d) op args tr loc :: L) lo :=
  ⟨ha, Nat.le_of_ble_eq_true hd, h⟩

theorem effNone {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {args : List Nat}
    {L : List Instr} {lo : Nat} (ha : ArgsOk lo hi args) (h : WF hi L lo) :
    WF hi (.eff none op args tr loc :: L) lo :=
  ⟨ha, h⟩

theorem pure0 {hi : Nat} {op : PureOp} {tr : Bool} {loc : String} {d : Nat}
    {L : List Instr} {lo : Nat} (hd : Nat.ble lo d = true)
    (h : WF hi L d.succ) : WF hi (.pure d op [] tr loc :: L) lo :=
  ⟨ArgsOk.nil, Nat.le_of_ble_eq_true hd, h⟩

theorem pure1 {hi : Nat} {op : PureOp} {tr : Bool} {loc : String} {d a0 : Nat}
    {L : List Instr} {lo : Nat} (hd : Nat.ble lo d = true) (c0 : ok1 lo hi a0 = true)
    (h : WF hi L d.succ) : WF hi (.pure d op [a0] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 ArgsOk.nil), Nat.le_of_ble_eq_true hd, h⟩

theorem pure2 {hi : Nat} {op : PureOp} {tr : Bool} {loc : String} {d a0 a1 : Nat}
    {L : List Instr} {lo : Nat} (hd : Nat.ble lo d = true) (c0 : ok1 lo hi a0 = true) (c1 : ok1 lo hi a1 = true)
    (h : WF hi L d.succ) : WF hi (.pure d op [a0, a1] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 ArgsOk.nil)), Nat.le_of_ble_eq_true hd, h⟩

theorem pure3 {hi : Nat} {op : PureOp} {tr : Bool} {loc : String} {d a0 a1 a2 : Nat}
    {L : List Instr} {lo : Nat} (hd : Nat.ble lo d = true) (c0 : ok1 lo hi a0 = true) (c1 : ok1 lo hi a1 = true) (c2 : ok1 lo hi a2 = true)
    (h : WF hi L d.succ) : WF hi (.pure d op [a0, a1, a2] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 ArgsOk.nil))), Nat.le_of_ble_eq_true hd, h⟩

theorem pure4 {hi : Nat} {op : PureOp} {tr : Bool} {loc : String} {d a0 a1 a2 a3 : Nat}
    {L : List Instr} {lo : Nat} (hd : Nat.ble lo d = true) (c0 : ok1 lo hi a0 = true) (c1 : ok1 lo hi a1 = true) (c2 : ok1 lo hi a2 = true) (c3 : ok1 lo hi a3 = true)
    (h : WF hi L d.succ) : WF hi (.pure d op [a0, a1, a2, a3] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 (ArgsOk.cons c3 ArgsOk.nil)))), Nat.le_of_ble_eq_true hd, h⟩

theorem pure5 {hi : Nat} {op : PureOp} {tr : Bool} {loc : String} {d a0 a1 a2 a3 a4 : Nat}
    {L : List Instr} {lo : Nat} (hd : Nat.ble lo d = true) (c0 : ok1 lo hi a0 = true) (c1 : ok1 lo hi a1 = true) (c2 : ok1 lo hi a2 = true) (c3 : ok1 lo hi a3 = true) (c4 : ok1 lo hi a4 = true)
    (h : WF hi L d.succ) : WF hi (.pure d op [a0, a1, a2, a3, a4] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 (ArgsOk.cons c3 (ArgsOk.cons c4 ArgsOk.nil))))), Nat.le_of_ble_eq_true hd, h⟩

theorem effSome0 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {d : Nat}
    {L : List Instr} {lo : Nat} (hd : Nat.ble lo d = true)
    (h : WF hi L d.succ) : WF hi (.eff (some d) op [] tr loc :: L) lo :=
  ⟨ArgsOk.nil, Nat.le_of_ble_eq_true hd, h⟩

theorem effSome1 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {d a0 : Nat}
    {L : List Instr} {lo : Nat} (hd : Nat.ble lo d = true) (c0 : ok1 lo hi a0 = true)
    (h : WF hi L d.succ) : WF hi (.eff (some d) op [a0] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 ArgsOk.nil), Nat.le_of_ble_eq_true hd, h⟩

theorem effSome2 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {d a0 a1 : Nat}
    {L : List Instr} {lo : Nat} (hd : Nat.ble lo d = true) (c0 : ok1 lo hi a0 = true) (c1 : ok1 lo hi a1 = true)
    (h : WF hi L d.succ) : WF hi (.eff (some d) op [a0, a1] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 ArgsOk.nil)), Nat.le_of_ble_eq_true hd, h⟩

theorem effSome3 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {d a0 a1 a2 : Nat}
    {L : List Instr} {lo : Nat} (hd : Nat.ble lo d = true) (c0 : ok1 lo hi a0 = true) (c1 : ok1 lo hi a1 = true) (c2 : ok1 lo hi a2 = true)
    (h : WF hi L d.succ) : WF hi (.eff (some d) op [a0, a1, a2] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 ArgsOk.nil))), Nat.le_of_ble_eq_true hd, h⟩

theorem effSome4 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {d a0 a1 a2 a3 : Nat}
    {L : List Instr} {lo : Nat} (hd : Nat.ble lo d = true) (c0 : ok1 lo hi a0 = true) (c1 : ok1 lo hi a1 = true) (c2 : ok1 lo hi a2 = true) (c3 : ok1 lo hi a3 = true)
    (h : WF hi L d.succ) : WF hi (.eff (some d) op [a0, a1, a2, a3] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 (ArgsOk.cons c3 ArgsOk.nil)))), Nat.le_of_ble_eq_true hd, h⟩

theorem effSome5 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {d a0 a1 a2 a3 a4 : Nat}
    {L : List Instr} {lo : Nat} (hd : Nat.ble lo d = true) (c0 : ok1 lo hi a0 = true) (c1 : ok1 lo hi a1 = true) (c2 : ok1 lo hi a2 = true) (c3 : ok1 lo hi a3 = true) (c4 : ok1 lo hi a4 = true)
    (h : WF hi L d.succ) : WF hi (.eff (some d) op [a0, a1, a2, a3, a4] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 (ArgsOk.cons c3 (ArgsOk.cons c4 ArgsOk.nil))))), Nat.le_of_ble_eq_true hd, h⟩

theorem effNone0 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String}
    {L : List Instr} {lo : Nat}
    (h : WF hi L lo) : WF hi (.eff none op [] tr loc :: L) lo :=
  ⟨ArgsOk.nil, h⟩

theorem effNone1 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {a0 : Nat}
    {L : List Instr} {lo : Nat} (c0 : ok1 lo hi a0 = true)
    (h : WF hi L lo) : WF hi (.eff none op [a0] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 ArgsOk.nil), h⟩

theorem effNone2 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {a0 a1 : Nat}
    {L : List Instr} {lo : Nat} (c0 : ok1 lo hi a0 = true) (c1 : ok1 lo hi a1 = true)
    (h : WF hi L lo) : WF hi (.eff none op [a0, a1] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 ArgsOk.nil)), h⟩

theorem effNone3 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {a0 a1 a2 : Nat}
    {L : List Instr} {lo : Nat} (c0 : ok1 lo hi a0 = true) (c1 : ok1 lo hi a1 = true) (c2 : ok1 lo hi a2 = true)
    (h : WF hi L lo) : WF hi (.eff none op [a0, a1, a2] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 ArgsOk.nil))), h⟩

theorem effNone4 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {a0 a1 a2 a3 : Nat}
    {L : List Instr} {lo : Nat} (c0 : ok1 lo hi a0 = true) (c1 : ok1 lo hi a1 = true) (c2 : ok1 lo hi a2 = true) (c3 : ok1 lo hi a3 = true)
    (h : WF hi L lo) : WF hi (.eff none op [a0, a1, a2, a3] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 (ArgsOk.cons c3 ArgsOk.nil)))), h⟩

theorem effNone5 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {a0 a1 a2 a3 a4 : Nat}
    {L : List Instr} {lo : Nat} (c0 : ok1 lo hi a0 = true) (c1 : ok1 lo hi a1 = true) (c2 : ok1 lo hi a2 = true) (c3 : ok1 lo hi a3 = true) (c4 : ok1 lo hi a4 = true)
    (h : WF hi L lo) : WF hi (.eff none op [a0, a1, a2, a3, a4] tr loc :: L) lo :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 (ArgsOk.cons c3 (ArgsOk.cons c4 ArgsOk.nil))))), h⟩

/-! The ops that write the first slot not yet written (`lo = d`), with
no comparison for the result slot. -/

theorem pureD0 {hi : Nat} {op : PureOp} {tr : Bool} {loc : String} {d : Nat}
    {L : List Instr}
    (h : WF hi L d.succ) : WF hi (.pure d op [] tr loc :: L) d :=
  ⟨ArgsOk.nil, Nat.le_refl d, h⟩

theorem pureD1 {hi : Nat} {op : PureOp} {tr : Bool} {loc : String} {d a0 : Nat}
    {L : List Instr} (c0 : ok1 d hi a0 = true)
    (h : WF hi L d.succ) : WF hi (.pure d op [a0] tr loc :: L) d :=
  ⟨(ArgsOk.cons c0 ArgsOk.nil), Nat.le_refl d, h⟩

theorem pureD2 {hi : Nat} {op : PureOp} {tr : Bool} {loc : String} {d a0 a1 : Nat}
    {L : List Instr} (c0 : ok1 d hi a0 = true) (c1 : ok1 d hi a1 = true)
    (h : WF hi L d.succ) : WF hi (.pure d op [a0, a1] tr loc :: L) d :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 ArgsOk.nil)), Nat.le_refl d, h⟩

theorem pureD3 {hi : Nat} {op : PureOp} {tr : Bool} {loc : String} {d a0 a1 a2 : Nat}
    {L : List Instr} (c0 : ok1 d hi a0 = true) (c1 : ok1 d hi a1 = true) (c2 : ok1 d hi a2 = true)
    (h : WF hi L d.succ) : WF hi (.pure d op [a0, a1, a2] tr loc :: L) d :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 ArgsOk.nil))), Nat.le_refl d, h⟩

theorem pureD4 {hi : Nat} {op : PureOp} {tr : Bool} {loc : String} {d a0 a1 a2 a3 : Nat}
    {L : List Instr} (c0 : ok1 d hi a0 = true) (c1 : ok1 d hi a1 = true) (c2 : ok1 d hi a2 = true) (c3 : ok1 d hi a3 = true)
    (h : WF hi L d.succ) : WF hi (.pure d op [a0, a1, a2, a3] tr loc :: L) d :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 (ArgsOk.cons c3 ArgsOk.nil)))), Nat.le_refl d, h⟩

theorem pureD5 {hi : Nat} {op : PureOp} {tr : Bool} {loc : String} {d a0 a1 a2 a3 a4 : Nat}
    {L : List Instr} (c0 : ok1 d hi a0 = true) (c1 : ok1 d hi a1 = true) (c2 : ok1 d hi a2 = true) (c3 : ok1 d hi a3 = true) (c4 : ok1 d hi a4 = true)
    (h : WF hi L d.succ) : WF hi (.pure d op [a0, a1, a2, a3, a4] tr loc :: L) d :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 (ArgsOk.cons c3 (ArgsOk.cons c4 ArgsOk.nil))))), Nat.le_refl d, h⟩

theorem effSomeD0 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {d : Nat}
    {L : List Instr}
    (h : WF hi L d.succ) : WF hi (.eff (some d) op [] tr loc :: L) d :=
  ⟨ArgsOk.nil, Nat.le_refl d, h⟩

theorem effSomeD1 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {d a0 : Nat}
    {L : List Instr} (c0 : ok1 d hi a0 = true)
    (h : WF hi L d.succ) : WF hi (.eff (some d) op [a0] tr loc :: L) d :=
  ⟨(ArgsOk.cons c0 ArgsOk.nil), Nat.le_refl d, h⟩

theorem effSomeD2 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {d a0 a1 : Nat}
    {L : List Instr} (c0 : ok1 d hi a0 = true) (c1 : ok1 d hi a1 = true)
    (h : WF hi L d.succ) : WF hi (.eff (some d) op [a0, a1] tr loc :: L) d :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 ArgsOk.nil)), Nat.le_refl d, h⟩

theorem effSomeD3 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {d a0 a1 a2 : Nat}
    {L : List Instr} (c0 : ok1 d hi a0 = true) (c1 : ok1 d hi a1 = true) (c2 : ok1 d hi a2 = true)
    (h : WF hi L d.succ) : WF hi (.eff (some d) op [a0, a1, a2] tr loc :: L) d :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 ArgsOk.nil))), Nat.le_refl d, h⟩

theorem effSomeD4 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {d a0 a1 a2 a3 : Nat}
    {L : List Instr} (c0 : ok1 d hi a0 = true) (c1 : ok1 d hi a1 = true) (c2 : ok1 d hi a2 = true) (c3 : ok1 d hi a3 = true)
    (h : WF hi L d.succ) : WF hi (.eff (some d) op [a0, a1, a2, a3] tr loc :: L) d :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 (ArgsOk.cons c3 ArgsOk.nil)))), Nat.le_refl d, h⟩

theorem effSomeD5 {hi : Nat} {op : EffOp} {tr : Bool} {loc : String} {d a0 a1 a2 a3 a4 : Nat}
    {L : List Instr} (c0 : ok1 d hi a0 = true) (c1 : ok1 d hi a1 = true) (c2 : ok1 d hi a2 = true) (c3 : ok1 d hi a3 = true) (c4 : ok1 d hi a4 = true)
    (h : WF hi L d.succ) : WF hi (.eff (some d) op [a0, a1, a2, a3, a4] tr loc :: L) d :=
  ⟨(ArgsOk.cons c0 (ArgsOk.cons c1 (ArgsOk.cons c2 (ArgsOk.cons c3 (ArgsOk.cons c4 ArgsOk.nil))))), Nat.le_refl d, h⟩

end WF

/-! ### Well-formedness by native evaluation

The alternative to the kernel proof: `wfB` is compiled code, and
`sea_cert.native` proves `wfB hi body lo = true` by `Lean.Meta.nativeEqTrue`
(as `native_decide` does: it adds an axiom for the evaluated fact). -/

/-- `WF` as a Boolean function. -/
def wfB (hi : Nat) : List Instr → Nat → Bool
  | [], lo => lo ≤ hi
  | .pure d _ args _ _ :: is, lo =>
    args.all (fun a => a < lo || hi ≤ a) && lo ≤ d && wfB hi is (d + 1)
  | .eff (some d) _ args _ _ :: is, lo =>
    args.all (fun a => a < lo || hi ≤ a) && lo ≤ d && wfB hi is (d + 1)
  | .eff none _ args _ _ :: is, lo => args.all (fun a => a < lo || hi ≤ a) && wfB hi is lo

theorem wfB_sound {hi : Nat} {l : List Instr} {lo : Nat} (h : wfB hi l lo = true) :
    WF hi l lo := by
  induction l generalizing lo with
  | nil => simpa [wfB, WF] using h
  | cons i is ih =>
    have hargs : ∀ args : List Nat, args.all (fun a => a < lo || hi ≤ a) = true →
        ArgsOk lo hi args := by
      intro args ha x hx
      have := List.all_eq_true.mp ha x hx
      simpa using this
    cases i with
    | pure d op args tr loc =>
      simp only [wfB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨hargs args h.1.1, h.1.2, ih h.2⟩
    | eff dst op args tr loc =>
      cases dst with
      | none =>
        simp only [wfB, Bool.and_eq_true] at h
        exact ⟨hargs args h.1, ih h.2⟩
      | some d =>
        simp only [wfB, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨hargs args h.1.1, h.1.2, ih h.2⟩

/-! ### The ops: value and check on operands of the right kinds

One lemma per op and kind of operands, proved once here; a step lemma
applies it to the `Rd` facts of the op's operands. -/

section Ops
variable {o : Oracle} {ρ : Env} {t : ObjTable}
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


end Ops

/-! ### The step lemmas -/

namespace S

theorem const {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit} {x : Val}
    {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {d : Nat}
    {L : List Instr} (st : St o ρ X (.pure d (.const x) [] tr loc :: L) t k) :
    Rd ρ d x ∧ St o ρ X L t k := St.pure st const_ok

theorem bin {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit} {kk : BinK} {w : Nat}
    {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {d a b : Nat}
    {L : List Instr} {x y : BitVec w}
    (st : St o ρ X (.pure d (.bin kk w) [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.bv w x)) (hb : Rd ρ b (.bv w y)) :
    Rd ρ d (.bv w (kk.eval x y)) ∧ St o ρ X L t k := St.pure st (bin_ok ha hb)

theorem boolBin {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit} {kk : BoolK}
    {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {d a b : Nat}
    {L : List Instr} {x y : Bool}
    (st : St o ρ X (.pure d (.boolBin kk) [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.bool x)) (hb : Rd ρ b (.bool y)) :
    Rd ρ d (.bool (kk.eval x y)) ∧ St o ρ X L t k := St.pure st (boolBin_ok ha hb)

theorem icmp {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit} {p : Sea.Pred} {w : Nat}
    {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {d a b : Nat}
    {L : List Instr} {x y : BitVec w}
    (st : St o ρ X (.pure d (.icmp p w) [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.bv w x)) (hb : Rd ρ b (.bv w y)) :
    Rd ρ d (.bool (p.eval x y)) ∧ St o ρ X L t k := St.pure st (icmp_ok ha hb)

theorem sext {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit} {src w : Nat}
    {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {d a : Nat}
    {L : List Instr} {x : BitVec src}
    (st : St o ρ X (.pure d (.sext src w) [a] tr loc :: L) t k) (ha : Rd ρ a (.bv src x)) :
    Rd ρ d (.bv w (x.signExtend w)) ∧ St o ρ X L t k := St.pure st (sext_ok ha)

theorem ptrAdd {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit}
    {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {d a b : Nat}
    {L : List Instr} {p : Ptr} {x : BitVec 64}
    (st : St o ρ X (.pure d .ptrAdd [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.ptr p)) (hb : Rd ρ b (.bv 64 x)) :
    Rd ρ d (.ptr (p.add x)) ∧ St o ρ X L t k := St.pure st (ptrAdd_ok ha hb)

theorem nondet {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit} {w : Nat}
    {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {site d : Nat}
    {L : List Instr} (st : St o ρ X (.eff (some d) (.nondet w site) [] tr loc :: L) t k) :
    Rd ρ d (.bv w (o.scalar site w)) ∧ St o ρ X L t k := St.effSome_ok st nondet_v nondet_g

theorem memNondet {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit}
    {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {site d : Nat}
    {L : List Instr} (st : St o ρ X (.eff (some d) (.memNondet site) [] tr loc :: L) t k) :
    Rd ρ d (.mem (SeaBed.Passive.memNondet o site)) ∧ St o ρ X L t k :=
  St.effSome_ok st memNondet_v memNondet_g

theorem alloca {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit}
    {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {site d a : Nat}
    {L : List Instr} {x : BitVec 64}
    (st : St o ρ X (.eff (some d) (.alloca site) [a] tr loc :: L) t k)
    (ha : Rd ρ a (.bv 64 x)) :
    Rd ρ d (.ptr (t.alloc .stack x site).1) ∧ St o ρ X L (t.alloc .stack x site).2 k :=
  St.effSome_ok st (alloca_v ha) (alloca_g ha)

theorem load {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit} {n : Nat}
    {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {d a b : Nat}
    {L : List Instr} {m : Mem} {p : Ptr}
    (st : St o ρ X (.eff (some d) (.load n) [a, b] tr loc :: L) t k)
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) :
    Rd ρ d (.bv (8 * n) (m.readBytes p n)) ∧ St o ρ X L t (chk k (Guard.load t m p n)) :=
  St.effSome st (load_v ha hb) (load_g ha hb)

theorem memmove {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit} {tracked : Bool}
    {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {d a b c e f : Nat}
    {L : List Instr} {m : Mem} {p : Ptr} {src : Mem} {q : Ptr} {x : BitVec 64}
    (st : St o ρ X (.eff (some d) (.memmove tracked) [a, b, c, e, f] tr loc :: L) t k)
    (ha : Rd ρ a (.mem m)) (hb : Rd ρ b (.ptr p)) (hc : Rd ρ c (.mem src))
    (he : Rd ρ e (.ptr q)) (hf : Rd ρ f (.bv 64 x)) :
    Rd ρ d (.mem (Total.memmove m p src q x tracked)) ∧
      St o ρ X L t (chk k (Guard.memmove t p q x)) :=
  St.effSome st (memmove_v ha hb hc he hf) (memmove_g ha hb hc he hf)

theorem check {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit} {n : Nat}
    {t : ObjTable} {k : Except Outcome Unit} {tr : Bool} {loc : String} {a : Nat}
    {L : List Instr} {x : Bool}
    (st : St o ρ X (.eff none (.check n) [a] tr loc :: L) t k) (ha : Rd ρ a (.bool x)) :
    St o ρ X L t (chk k (Guard.check n x)) := St.eff st (check_v ha) (check_g ha)

end S

end SeaBed.Deep.Cert
