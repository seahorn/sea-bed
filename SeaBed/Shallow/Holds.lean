-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Monad

/-!
# A program logic for runs of `Sea`

`Sea.Holds x Q Qe o t` says what the run of `x` on oracle `o` from object
table `t` ends with: a normal end `(a, t')` satisfies `Q a t'`, and an end
in an outcome `e` satisfies `Qe e`. A run of `Sea` is deterministic once
the oracle and the table are fixed, so this is one predicate on one end,
not a quantification over runs.

| the run ends with    | `Holds x Q Qe o t` asks |
|----------------------|-------------------------|
| `.ok (a, t')`        | `Q a t'`                |
| `.error .blocked`    | `Qe .blocked`           |
| `.error (.failed s)` | `Qe (.failed s)`        |
| `.error (.memError k)` | `Qe (.memError k)`    |
| `.error .limit`      | `Qe .limit`             |
| `.error .stuck`      | `Qe .stuck`             |

The facts about runs that sea-bed states in three ways are instances:

* a Hoare triple of `Std.WP` over `Sea` is `Holds` at every oracle and
  table that satisfy the precondition, with the oracle given to the
  postcondition (`Sea.triple_iff_holds`); safety is the instance with
  `Q` true and `Qe = Outcome.Benign` (`Sea.safe_iff_holds`);
* a fact stated on run equations, "if `x.run' o t = .ok (a, t')` then
  `Q a t'`", is `Holds` with `Qe` true, and `Sea.holds_iff_run` goes
  both ways;
* `SafePost` of the symbolic rules (`SeaBed.Sym.Deep`) is `Holds` with
  `Qe e` the equation `e = .blocked`.

The rules here are those of straight-line code: `pure`, `bind`,
consequence, conjunction, and the three effects `nondet`, `assume` and
`check`. The rule for a loop, and the strongest invariant of a loop, are
in `SeaBed.Shallow.Loop` (`Sea.Holds.loopFrom`, `Sea.Reach`), next to
the definition of the loop.
-/

namespace SeaBed

namespace Sea

open Std.WP Lean.Order

variable {α β : Type}

theorem run'_bind (x : Sea α) (f : α → Sea β) (o : Oracle) (t : ObjTable) :
    (x >>= f).run' o t =
      match x.run' o t with
      | .ok (a, t') => (f a).run' o t'
      | .error e => .error e := by
  simp only [Sea.run', bind, ReaderT.bind, ReaderT.run, StateT.bind, StateT.run]
  cases x o t <;> rfl

/-- `x` run on oracle `o` from table `t` ends as `Q` and `Qe` say: a normal
end `(a, t')` satisfies `Q a t'`, an end in outcome `e` satisfies `Qe e`.
The run is deterministic, so this is a predicate on its one end. -/
def Holds (x : Sea α) (Q : α → ObjTable → Prop) (Qe : Outcome → Prop) (o : Oracle)
    (t : ObjTable) : Prop :=
  match x.run' o t with
  | .ok r => Q r.1 r.2
  | .error e => Qe e

variable {x : Sea α} {Q Q' : α → ObjTable → Prop} {Qe Qe' : Outcome → Prop} {o : Oracle}
  {t : ObjTable}

/-! ## Runs -/

/-- `Holds` read on run equations: `Q` of every normal end, `Qe` of every
outcome. -/
theorem holds_iff_run :
    Holds x Q Qe o t ↔
      (∀ a t', x.run' o t = .ok (a, t') → Q a t') ∧ (∀ e, x.run' o t = .error e → Qe e) := by
  unfold Holds
  cases x.run' o t with
  | ok p =>
    exact ⟨fun h => ⟨fun _ _ hr => by cases hr; exact h, fun _ hr => (nomatch hr)⟩,
      fun h => h.1 _ _ rfl⟩
  | error e =>
    exact ⟨fun h => ⟨fun _ _ hr => (nomatch hr), fun _ hr => by cases hr; exact h⟩,
      fun h => h.2 _ rfl⟩

/-- `Holds` from run equations. -/
theorem Holds.intro (hok : ∀ a t', x.run' o t = .ok (a, t') → Q a t')
    (herr : ∀ e, x.run' o t = .error e → Qe e) : Holds x Q Qe o t :=
  holds_iff_run.mpr ⟨hok, herr⟩

/-- A normal end satisfies `Q`. -/
theorem Holds.ok {a : α} {t' : ObjTable} (h : Holds x Q Qe o t)
    (hr : x.run' o t = .ok (a, t')) : Q a t' :=
  (holds_iff_run.mp h).1 a t' hr

/-- An end in an outcome satisfies `Qe`. -/
theorem Holds.error {e : Outcome} (h : Holds x Q Qe o t) (hr : x.run' o t = .error e) : Qe e :=
  (holds_iff_run.mp h).2 e hr

/-! ## Triples -/

/-- **A triple is `Holds` at every start that satisfies the
precondition.** The postcondition of a triple over `Sea` also sees the
oracle, which a run does not change: it is the oracle of the start. -/
theorem triple_iff_holds {P : Oracle → ObjTable → Prop} {Q : α → Oracle → ObjTable → Prop} :
    Triple x P Q Qe ↔ ∀ o t, P o t → Holds x (fun a => Q a o) Qe o t := by
  have hw : ∀ o t, wp x Q Qe o t ↔ Holds x (fun a => Q a o) Qe o t := by
    intro o t
    simp only [wp, WP.wpTrans, pushExcept, PredTrans.pushArg, Holds, Sea.run', ReaderT.run,
      StateT.run]
    cases x o t <;> exact Iff.rfl
  exact ⟨fun h o t hp => (hw o t).mp (h.le_wp o t hp),
    fun h => ⟨fun o t hp => (hw o t).mpr (h o t hp)⟩⟩

/-- Safety is `Holds` with no condition on a normal end and only benign
outcomes, at every oracle and table. -/
theorem safe_iff_holds : Sea.Safe x ↔ ∀ o t, Holds x (fun _ _ => True) Outcome.Benign o t :=
  triple_iff_holds.trans ⟨fun h o t => h o t trivial, fun h o t _ => h o t⟩

/-! ## Rules -/

/-- **Consequence.** -/
theorem Holds.mono (h : Holds x Q Qe o t) (hQ : ∀ a t', Q a t' → Q' a t')
    (hQe : ∀ e, Qe e → Qe' e) : Holds x Q' Qe' o t := by
  unfold Holds at h ⊢
  revert h
  cases x.run' o t with
  | ok p => exact hQ _ _
  | error e => exact hQe _

/-- **Conjunction.** The run is deterministic, so two facts about it hold
together. -/
theorem Holds.and (h₁ : Holds x Q Qe o t) (h₂ : Holds x Q' Qe' o t) :
    Holds x (fun a t' => Q a t' ∧ Q' a t') (fun e => Qe e ∧ Qe' e) o t := by
  unfold Holds at h₁ h₂ ⊢
  revert h₁ h₂
  cases x.run' o t with
  | ok p => exact And.intro
  | error e => exact And.intro

/-- **Return.** -/
theorem Holds.pure {a : α} (h : Q a t) : Holds (Pure.pure a : Sea α) Q Qe o t := h

/-- **Sequence**, as an equivalence: the postcondition of `x` is that the
rest of the program satisfies `Q` and `Qe` from where `x` ends. -/
theorem holds_bind {k : α → Sea β} {Q : β → ObjTable → Prop} :
    Holds (x >>= k) Q Qe o t ↔ Holds x (fun a t' => Holds (k a) Q Qe o t') Qe o t := by
  unfold Holds
  rw [run'_bind]
  cases x.run' o t with
  | ok p => exact Iff.rfl
  | error e => exact Iff.rfl

/-- **Sequence.** -/
theorem Holds.bind {k : α → Sea β} {Q : β → ObjTable → Prop}
    (h : Holds x (fun a t' => Holds (k a) Q Qe o t') Qe o t) : Holds (x >>= k) Q Qe o t :=
  holds_bind.mpr h

/-- `sea.nondet` returns the oracle's value. -/
theorem Holds.nondet {w site : Nat} {Q : BitVec w → ObjTable → Prop}
    (h : Q (o.scalar site w) t) : Holds (Sea.nondet w site) Q Qe o t := h

/-- `sea.assume`: a true condition continues, a false one is `blocked`. -/
theorem Holds.assume {c : Bool} {Q : Unit → ObjTable → Prop} (ht : c = true → Q () t)
    (hf : c = false → Qe .blocked) : Holds (Sea.assume c) Q Qe o t := by
  cases c
  · exact hf rfl
  · exact ht rfl

/-- `sea.assert`: a true condition continues, a false one fails at its
site. -/
theorem Holds.check {site : Nat} {c : Bool} {Q : Unit → ObjTable → Prop}
    (ht : c = true → Q () t) (hf : c = false → Qe (.failed site)) :
    Holds (Sea.check site c) Q Qe o t := by
  cases c
  · exact hf rfl
  · exact ht rfl

end Sea

end SeaBed
