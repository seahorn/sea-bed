-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Cert

/-!
# Certificates of programs with several blocks

The generic half of a per-program proof

    (A.denote o t).map (·.1) = bb0 o t

for a loop-free program `A` with any terminators (`br`, `condBr`,
`halt`, `unreachable`). The shallow side has one non-recursive def per
block, and a branch is a call of the target's def. The proof has one
theorem per block, built from the per-block chunk theorems of
`SeaBed.Deep.Cert`; nothing here is evaluated by the kernel on a
program.

## The parts

* `RunsFrom p H b σ o t r`: from block `b` on `σ`, every fuel of at
  least `H` gives the outcome `r`. A block's theorem is about every
  `σ` that holds the values it reads from before it (its *live-ins*:
  its arguments and the values of the blocks that dominate it), because
  a join has several predecessors. `H` is the block's rank (the number
  of blocks on its longest path to an end), a literal; a call of a
  block of lower rank weakens `H` by one literal `Nat.ble`
  (`RunsFrom.mono`). The program has no loops, so no induction.
* `block_run`: the run of a block from `σ` is what its terminator does
  after its body on the body's final environment `ρ` (`BlockIs`); a
  live-in moves from `σ` to `ρ` by the frame of `body_run`
  (`Rd.frame`).
* `Blk.halt`, `Blk.unreachable`, `Blk.br`, `Blk.condBr`: one lemma per
  terminator, from the state at the end of the body (`St o ρ X [] t k`).
* `enter_spec`: entering a block binds its arguments (`ParSat`, one fact
  per argument, taken apart by `ParSat.rd` and `ParSat.tail`) and keeps
  every other slot outside the arguments' range (`Entered.frame`).
  `ParWF` (the arguments are increasing slots of a range, as many as the
  values passed) is proved one argument at a time (`ParWF.cons`).
* Block lookup: `drop_next` and `get_of_drop`, one step per block from
  the list of blocks, so that the kernel never evaluates `blocks[b]?`.
* `cert_of_entry`: the program's outcome from the entry block's theorem.
-/

namespace SeaBed.Deep.Cert

open SeaBed.Passive (chk)
open SeaBed.Deep.PassiveSound (getElem!_set! size_set!)

/-! ## A block's run -/

/-- From block `b` on `σ`, every fuel of at least `H` gives outcome `r`.
Certificates are for loop-free programs, run with loop fuel 0
(`Prog.denote`). -/
def RunsFrom (p : Prog) (H b : Nat) (σ : Env) (o : Oracle) (t : ObjTable)
    (r : Except Outcome Unit) : Prop :=
  ∀ n, H ≤ n → (p.runBlocks 0 n .top b σ o t).map (·.1) = r

/-- The terminator's part of `Prog.runBlocks`. -/
def termRun (p : Prog) (n : Nat) (tm : Term) (ρ : Env) (o : Oracle) (t : ObjTable) :
    Except Outcome (Unit × ObjTable) :=
  match tm with
  | .halt _ => .ok ((), t)
  | .unreachable _ => Sea.unreachable o t
  | .br d args => p.runBlocks 0 n .top d (p.enter d args ρ) o t
  | .condBr c tb ta fb fa =>
    match ρ[c]! with
    | .bool b =>
      if b then p.runBlocks 0 n .top tb (p.enter tb ta ρ) o t
      else p.runBlocks 0 n .top fb (p.enter fb fa ρ) o t
    | _ => .error .stuck
  | .loop it ins ss xs es head exits _ _ =>
    match Kinds.ofVals xs (ρ.gets ins), Kinds.ofVals ss (ρ.gets it) with
    | .ok x, .ok s0 =>
      afterLoop (Sea.loopFromTR (fun x s o t => p.runBlocks 0 n (.loop ss es) head
          (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0) o t)
          x 0 0 s0 o t) fun e t' =>
        Exits.elim es (fun j vs =>
          match exits[j]? with
          | some d => p.runBlocks 0 n .top d (p.enterVals d vs ρ) o t'
          | none => .error .stuck) e
    | .error e, _ => .error e
    | .ok _, .error e => .error e
  | .next args _ _ => Frame.next .top (ρ.gets args) o t
  | .exit j args _ => Frame.exit .top j (ρ.gets args) o t
  | .box dst dims bb _ next =>
    let base := bb.base ρ
    afterLoop (boxAllOf 0 dims ρ (fun ks o t => bb.run base ks o t) o t) fun v t' =>
      p.runBlocks 0 n .top next (ρ.set! dst (.bool v)) o t'

/-- What follows a block's body whose table and checks are `X`. -/
def afterBody (p : Prog) (n : Nat) (tm : Term) (o : Oracle) (ρ : Env) :
    ObjTable × Except Outcome Unit → Except Outcome Unit
  | (t, .ok ()) => (termRun p n tm ρ o t).map (·.1)
  | (_, .error e) => .error e

/-- The terminator `tm` after a body with final environment `ρ` and
table and checks `X` gives `r`, with every fuel of at least `H`. -/
def BlockIs (p : Prog) (H : Nat) (tm : Term) (o : Oracle) (ρ : Env)
    (X : ObjTable × Except Outcome Unit) (r : Except Outcome Unit) : Prop :=
  ∀ n, H ≤ n → afterBody p n tm o ρ X = r

/-- The run of block `b` (arguments `ps`, body `body` writing `[lo, hi)`,
terminator `tm`) from `σ`: what holds of the terminator after the body
on every final environment `ρ` (framed by `[lo, hi)`) holds of the
block, with one more unit of fuel. -/
theorem block_run {p : Prog} {b lo hi H s : Nat} {ps : List Nat} {obs : List (Nat × String)}
    {body : List Instr} {tm : Term} {σ : Env} {o : Oracle} {t : ObjTable}
    {r : Except Outcome Unit}
    (hb : p.blocks[b]? = some ⟨ps, obs, body, tm⟩) (hwf : WF hi body lo)
    (hhi : Nat.ble hi s = true) (hsz : σ.size = s)
    (h : ∀ ρ X, Frame lo hi ρ σ → ρ.size = s → St o ρ X body t (.ok ()) →
      BlockIs p H tm o ρ X r) :
    RunsFrom p (H + 1) b σ o t r := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ρ, X, hrun, hP⟩ := body_run (o := o) (t := t)
    (P := fun ρ X => BlockIs p H tm o ρ X r) hwf
    (by rw [hsz]; exact Nat.le_of_ble_eq_true hhi)
    (fun ρ X hfr hs st => h ρ X hfr (hs.trans hsz) st)
  rw [← hP m (by omega)]
  simp only [Prog.runBlocks, hb, hrun]
  obtain ⟨t', k⟩ := X
  rcases k with e | ⟨⟩
  · rfl
  · simp only [fin, afterBody, termRun]
    cases tm <;> rfl

/-- Weaken the fuel bound by a literal comparison. -/
theorem RunsFrom.mono {p : Prog} {H H' b : Nat} {σ : Env} {o : Oracle} {t : ObjTable}
    {r : Except Outcome Unit} (hle : Nat.ble H H' = true) (h : RunsFrom p H b σ o t r) :
    RunsFrom p H' b σ o t r :=
  fun n hn => h n (Nat.le_trans (Nat.le_of_ble_eq_true hle) hn)

/-! ## The terminators -/

section Term
variable {p : Prog} {H : Nat} {o : Oracle} {ρ : Env} {X : ObjTable × Except Outcome Unit}
  {t : ObjTable} {k : Except Outcome Unit} {loc : String}

theorem Blk.halt (st : St o ρ X [] t k) : BlockIs p H (.halt loc) o ρ X (chk k (.ok ())) := by
  intro n _; rw [st.fin]; rcases k with e | ⟨⟩ <;> rfl

theorem Blk.unreachable (st : St o ρ X [] t k) :
    BlockIs p H (.unreachable loc) o ρ X (chk k (.error .blocked)) := by
  intro n _; rw [st.fin]; rcases k with e | ⟨⟩ <;> rfl

theorem Blk.br {d : Nat} {args : List Nat} {r : Except Outcome Unit} (st : St o ρ X [] t k)
    (hd : RunsFrom p H d (p.enter d args ρ) o t r) :
    BlockIs p H (.br d args) o ρ X (chk k r) := by
  intro n hn; rw [st.fin]; rcases k with e | ⟨⟩
  · rfl
  · exact hd n hn

theorem Blk.condBr {c tb fb : Nat} {ta fa : List Nat} {x : Bool} {r₁ r₂ : Except Outcome Unit}
    (st : St o ρ X [] t k) (hc : Rd ρ c (.bool x))
    (ht : RunsFrom p H tb (p.enter tb ta ρ) o t r₁)
    (hf : RunsFrom p H fb (p.enter fb fa ρ) o t r₂) :
    BlockIs p H (.condBr c tb ta fb fa) o ρ X (chk k (cond x r₁ r₂)) := by
  intro n hn; rw [st.fin]; rcases k with e | ⟨⟩
  · rfl
  · simp only [afterBody, termRun, chk]
    rw [hc]
    cases x
    · exact hf n hn
    · exact ht n hn

end Term

/-! ## Entering a block -/

/-- The arguments `ps` are increasing slots of `[b, hi)`, as many as the
values `as` passed. -/
def ParWF (hi : Nat) : List Nat → List Nat → Nat → Prop
  | [], [], _ => True
  | q :: ps, _ :: as, b => b ≤ q ∧ q < hi ∧ ParWF hi ps as (q + 1)
  | _, _, _ => False

theorem ParWF.nil {hi b : Nat} : ParWF hi [] [] b := trivial

theorem ParWF.cons {hi b q a : Nat} {ps as : List Nat} (h1 : Nat.ble b q = true)
    (h2 : Nat.ble q.succ hi = true) (h : ParWF hi ps as q.succ) :
    ParWF hi (q :: ps) (a :: as) b :=
  ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, h⟩

/-- Argument `ps[i]` of `σ'` holds slot `as[i]` of `ρ`. -/
def ParSat (ρ σ' : Env) : List Nat → List Nat → Prop
  | q :: ps, a :: as => σ'[q]! = ρ[a]! ∧ ParSat ρ σ' ps as
  | [], [] => True
  | _, _ => False

theorem bindParams_spec (hi : Nat) (ρ : Env) (ps as : List Nat) (b : Nat) (env : Env)
    (hwf : ParWF hi ps as b) (hhi : hi ≤ env.size) :
    Frame b hi (bindParams ps (ρ.gets as) env) env ∧
    ParSat ρ (bindParams ps (ρ.gets as) env) ps as ∧
    (bindParams ps (ρ.gets as) env).size = env.size := by
  induction ps generalizing as b env with
  | nil =>
    cases as with
    | nil => exact ⟨fun _ _ => rfl, trivial, rfl⟩
    | cons => exact hwf.elim
  | cons q ps ih =>
    cases as with
    | nil => exact hwf.elim
    | cons a as =>
      obtain ⟨hbq, hq, hwf'⟩ := hwf
      obtain ⟨hfr, hsat, hsz⟩ := ih as (q + 1) (env.set! q ρ[a]!) hwf'
        (by rw [size_set!]; exact hhi)
      simp only [Env.gets, List.map, bindParams] at hfr hsat hsz ⊢
      refine ⟨?_, ⟨?_, hsat⟩, by rw [hsz, size_set!]⟩
      · intro x hx
        rw [hfr x (by omega), getElem!_set!, ite_eq_right_of_eq_false _ _ (by simp; omega)]
      · rw [hfr q (by omega), getElem!_set!, ite_eq_left_of_eq_true _ _ (by simp; omega)]

/-- What entering a block with arguments `ps` in `[lo, hi)` and values
`as` gives: the other slots are kept, the arguments are bound, the size
is kept. -/
structure Entered (lo hi : Nat) (ρ σ' : Env) (ps as : List Nat) : Prop where
  frame : Frame lo hi σ' ρ
  sat : ParSat ρ σ' ps as
  size : σ'.size = ρ.size

theorem enter_spec {p : Prog} {d lo hi s : Nat} {ps : List Nat} {obs : List (Nat × String)}
    {body : List Instr} {tm : Term} {as : List Nat} {ρ : Env}
    (hd : p.blocks[d]? = some ⟨ps, obs, body, tm⟩) (hwf : ParWF hi ps as lo)
    (hhi : Nat.ble hi s = true) (hsz : ρ.size = s) :
    Entered lo hi ρ (p.enter d as ρ) ps as := by
  obtain ⟨h1, h2, h3⟩ := bindParams_spec hi ρ ps as lo ρ hwf
    (by rw [hsz]; exact Nat.le_of_ble_eq_true hhi)
  simp only [Prog.enter, hd]
  exact ⟨h1, h2, h3⟩

/-- A fact of `σ` outside `[lo, hi)` is a fact of `ρ` when they agree
there. -/
theorem Rd.frame {lo hi : Nat} {ρ σ : Env} (hfr : Frame lo hi ρ σ) {a : Nat} {w : Val}
    (hx : ok1 lo hi a = true) (h : Rd σ a w) : Rd ρ a w :=
  (hfr a (ok1_iff.mp hx)).trans h

theorem ParSat.rd {ρ σ' : Env} {q a : Nat} {ps as : List Nat} {w : Val}
    (h : ParSat ρ σ' (q :: ps) (a :: as)) (ha : Rd ρ a w) : Rd σ' q w := h.1.trans ha

theorem ParSat.tail {ρ σ' : Env} {q a : Nat} {ps as : List Nat}
    (h : ParSat ρ σ' (q :: ps) (a :: as)) : ParSat ρ σ' ps as := h.2

/-! ## The program -/

/-- Block lookup, one step per block. -/
theorem drop_next {α} {L R : List α} {x : α} {i : Nat} (h : L.drop i = x :: R) :
    L.drop i.succ = R := by
  show L.drop (i + 1) = R
  rw [← List.drop_drop, h]; rfl

theorem get_of_drop {slots : Nat} {L R : List CBlock} {x : CBlock} {i : Nat}
    (h : L.drop i = x :: R) : (Prog.mk slots L.toArray).blocks[i]? = some x := by
  simp [← List.head?_drop, h]

theorem env0_size (p : Prog) : p.env0.size = p.slots := by simp [Prog.env0]

/-- The outcome of a program is that of its entry block from the empty
environment, with any fuel bound below the number of blocks. -/
theorem cert_of_entry {p : Prog} {H : Nat} {o : Oracle} {t : ObjTable}
    {r : Except Outcome Unit} (hH : Nat.ble H p.blocks.size = true)
    (h : RunsFrom p H 0 p.env0 o t r) : (p.denote o t).map (·.1) = r := by
  rw [← Prog.run_eq_denote]
  exact h _ (Nat.le_of_ble_eq_true hH)

end SeaBed.Deep.Cert
