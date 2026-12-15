-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Denote

/-!
# An invariant of the values of a run, parametric in a property

Given a property `P : Val → Prop` of run-time values, one theorem says:
if every op of a program, on operands with `P`, gives only values with
`P` when it ends normally (at every oracle and table; an op that fails
needs nothing), then every environment a run reaches has `P` in every
slot, and what a run computes has `P`: the next state or exit of a loop
body, the exit of a loop. The induction over the evaluator is done once
here; a property is an instance, which supplies one obligation per op.
`SeaBed.Deep.NoPtr` is the first: no data byte memory holds a pointer
piece.

## The obligation

`Instr.Keeps P i` is the obligation of one op: `PureOp.Keeps` for a pure
op (its value), `EffOp.Keeps` for an op with an effect, as `Sea.Holds`
of `EffOp.eval` with `Q` "the value has `P`" and `Qe` true. A property
of one kind of value is `True` on the others, so an op whose result is
of another kind has nothing to prove. A block keeps `P` when its ops and
the ops of the body of the box that ends it do (`CBlock.Keeps`).

`Prog.KeepsOn P p B` asks it of the blocks of a set `B` closed under the
terminators' successors (`Term.succs`). `B` is every block for a fact
about the whole program (`Prog.KeepsOn.of_blocks`), or the blocks of a
loop body for a fact about one loop: the body is a region of its own,
run from its head, so a fact about it needs nothing of the code around
it.

Besides the ops, a run makes a few values itself, which `GlueVals P`
asks to have `P`: `poison`, the value of an empty slot (a loop body and
a box body start from one); the index values of a box (`i64`) and its
result (`i1`); and a 1-bit vector read from an `i1` where a loop's
state or exit asks for one (`Val.getBv 1`). For a property of memories
these are all `True`.

## The theorems

* `Prog.runBlocks_all`: a run of the evaluator from a block of `B` and
  an environment with `P` that ends normally computes a result with `P`
  (`Frame.All`: nothing in the program's region; in a loop body the
  next state or the exit, lifted through the tuple types `Kinds.T` and
  `Exits.T` by `Kinds.All` and `Exits.All`). `Prog.denoteBlocks_all` is
  the same for the denotation, as `Sea.Holds`, by
  `Prog.runBlocks_eq_denoteBlocks`.
* `Prog.reaches_all`: every environment in `Prog.Reaches` has `P`.
  `Prog.Reaches` is the set of environments a run of the evaluator
  reaches, defined by the evaluator's own structure: after every prefix
  of a block's ops, in the run each terminator continues with, in each
  loop body at each iteration from a head the loop reaches
  (`Sea.Reach`), and in each box body at each trip the box reaches
  (`Sea.BoxReach`). `Prog.runAt_reaches_all` is the run of a whole
  program.
* `Prog.loop_all` and `Prog.loop_head_all`: a loop of the program
  exits with `P`, and its state has `P` at every head it reaches.

## The proof

The induction is on the block fuel of `Prog.runBlocks`. A loop is the
loop rule (`Sea.Holds.loopFrom`) with the invariant "the state has
`P`", whose obligation is the induction hypothesis for the body, run
from an environment of `poison` with the state and inputs bound
(`Prog.loopEnv_all`); `Sea.Reach.head` gives the heads. A box needs no
invariant over its trips: each trip starts again from the box's base
environment and its indices, and its result is an `i1`, so only the
environments inside the body, which `Prog.Reaches` names with
`Sea.BoxReach`, are proved, from the ops of the body.
-/

namespace SeaBed.Deep

open Sea

variable {P : Val → Prop}

/-! ## A property of values, lifted to environments and tuples -/

/-- Every slot of the environment satisfies `P`. -/
def Env.All (P : Val → Prop) (env : Env) : Prop := ∀ v ∈ env, P v

/-- Every value of the tuple satisfies `P`. -/
def Kinds.All (P : Val → Prop) (ks : List Kind) (x : Kinds.T ks) : Prop :=
  ∀ v ∈ Kinds.toVals ks x, P v

/-- An exit as its index and its values, as `Exits.elim` passes them on. -/
def Exits.toVals : (es : List (List Kind)) → Exits.T es → Nat × List Val
  | [], e => nomatch e
  | [ks], e => (0, Kinds.toVals ks e)
  | ks :: _ :: _, .inl a => (0, Kinds.toVals ks a)
  | _ :: ks' :: es, .inr b => ((Exits.toVals (ks' :: es) b).1 + 1, (Exits.toVals (ks' :: es) b).2)

/-- Every value of the exit satisfies `P`. -/
def Exits.All (P : Val → Prop) (es : List (List Kind)) (e : Exits.T es) : Prop :=
  ∀ v ∈ (Exits.toVals es e).2, P v

/-- Every value of an iteration's end satisfies `P`: of the next state,
or of the exit. -/
def StepAll (P : Val → Prop) (ss : List Kind) (es : List (List Kind)) :
    LoopStep (Kinds.T ss) (Exits.T es) → Prop
  | .next s => Kinds.All P ss s
  | .exit e => Exits.All P es e

/-- Every value of what a block computes in a frame satisfies `P`:
nothing in the program's region, the next state or the exit in a loop
body. -/
def Frame.All (P : Val → Prop) : (fr : Frame) → fr.R → Prop
  | .top, _ => True
  | .loop ss es, r => StepAll P ss es r

/-- The values a run makes outside its ops satisfy `P`: the empty slot
(`poison`), the indices of a box (`i64`) and its result (`i1`), and an
`i1` read as a 1-bit vector where a loop's state or exit asks for one
(`Val.getBv 1`). -/
structure GlueVals (P : Val → Prop) : Prop where
  poison : P .poison
  bool : ∀ b, P (.bool b)
  index : ∀ x : BitVec 64, P (.bv 64 x)
  bit : ∀ b, P (.bv 1 (Bv.ofBool b))

/-- `Exits.elim` continues with the exit's index and values. -/
theorem Exits.elim_eq_toVals {β : Type} :
    ∀ (es : List (List Kind)) (k : Nat → List Val → β) (e : Exits.T es),
      Exits.elim es k e = k (Exits.toVals es e).1 (Exits.toVals es e).2
  | [], _, e => nomatch e
  | [_], _, _ => rfl
  | _ :: _ :: _, _, .inl _ => rfl
  | _ :: ks' :: es, k, .inr b => Exits.elim_eq_toVals (ks' :: es) (fun j => k (j + 1)) b

/-! ### Environments -/

namespace Env.All

variable {env : Env}

/-- A slot read, in range or not (an empty slot is `poison`). -/
theorem getElem! (hg : GlueVals P) (h : Env.All P env) (i : Nat) : P env[i]! := by
  by_cases hi : i < env.size
  · rw [getElem!_pos env i hi]; exact h _ (Array.getElem_mem hi)
  · rw [getElem!_neg env i hi]; exact hg.poison

/-- The values of the slots an op reads. -/
theorem gets (hg : GlueVals P) (h : Env.All P env) (xs : List Nat) : ∀ v ∈ env.gets xs, P v := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  exact h.getElem! hg i

/-- A slot written with a value with `P`. -/
theorem set! (h : Env.All P env) {v : Val} (hv : P v) (i : Nat) : Env.All P (env.set! i v) := by
  intro w hw
  rcases Array.mem_or_eq_of_mem_setIfInBounds hw with hw | rfl
  · exact h w hw
  · exact hv

/-- An op's result written to its slot, if it has one. -/
theorem setDst (h : Env.All P env) {v : Val} (hv : P v) (d : Option Nat) :
    Env.All P (env.setDst d v) := by
  cases d with
  | none => exact h
  | some i => exact h.set! hv i

/-- A block's arguments bound to values with `P`. -/
theorem bindParams :
    ∀ {env : Env} (_ : Env.All P env) (ps : List Nat) (vs : List Val), (∀ v ∈ vs, P v) →
      Env.All P (Deep.bindParams ps vs env)
  | _, h, p :: ps, v :: vs, hv => by
    simp only [Deep.bindParams]
    exact Env.All.bindParams (h.set! (hv v (List.mem_cons_self ..)) p) ps vs
      fun w hw => hv w (List.mem_cons_of_mem _ hw)
  | _, h, [], _, _ => h
  | _, h, _ :: _, [], _ => h

/-- An environment of `poison`. -/
theorem replicate (hg : GlueVals P) (n : Nat) : Env.All P (Array.replicate n default) := by
  intro v hv
  rw [(Array.mem_replicate.mp hv).2]
  exact hg.poison

end Env.All

/-- The empty environment of a program. -/
theorem Prog.env0_all (hg : GlueVals P) (p : Prog) : Env.All P p.env0 := Env.All.replicate hg _

/-- A block entered with the values of slots. -/
theorem Prog.enter_all (hg : GlueVals P) (p : Prog) {env : Env} (h : Env.All P env) (b : Nat)
    (args : List Nat) : Env.All P (p.enter b args env) := by
  unfold Prog.enter
  split
  · exact h.bindParams _ _ (h.gets hg args)
  · exact h

/-- A block entered with values with `P`. -/
theorem Prog.enterVals_all (p : Prog) {env : Env} (h : Env.All P env) (b : Nat) {vs : List Val}
    (hv : ∀ v ∈ vs, P v) : Env.All P (p.enterVals b vs env) := by
  unfold Prog.enterVals
  split
  · exact h.bindParams _ _ hv
  · exact h

/-! ### Typed tuples -/

theorem Kind.ofVal_all (hg : GlueVals P) {k : Kind} {v : Val} {x : k.T} (hv : P v)
    (h : k.ofVal v = .ok x) : P (k.toVal x) := by
  cases k <;> cases v <;>
    simp only [Kind.ofVal, Val.getBool, Val.getBv, Val.getPtr, Val.getMem, Val.getKMem,
      Val.getKey] at h
  all_goals first
    | (cases h; exact hv)
    | (cases h)
    | (split at h
       · rename_i hw; subst hw; cases h; first | exact hv | exact hg.bit _
       · cases h)

/-- A tuple read from values with `P` has `P`. -/
theorem Kinds.ofVals_all (hg : GlueVals P) :
    ∀ {ks : List Kind} {vs : List Val}, (∀ v ∈ vs, P v) →
      ∀ {x : Kinds.T ks}, Kinds.ofVals ks vs = .ok x → Kinds.All P ks x
  | [], [], _, _, _ => fun _ h => nomatch h
  | [k], [v], hv, x, h => by
    intro w hw
    have he : Kinds.toVals [k] x = [k.toVal x] := rfl
    rw [he, List.mem_singleton] at hw
    subst hw
    exact Kind.ofVal_all hg (hv v (List.mem_singleton_self v)) h
  | k :: k' :: ks, v :: vs, hv, x, h => by
    have he : Kinds.ofVals (k :: k' :: ks) (v :: vs) =
        match k.ofVal v, Kinds.ofVals (k' :: ks) vs with
        | .ok a, .ok b => .ok (a, b)
        | .error e, _ => .error e
        | .ok _, .error e => .error e := rfl
    rw [he] at h
    split at h
    · rename_i a b ha hb
      cases h
      intro w hw
      have ht : Kinds.toVals (k :: k' :: ks) (a, b) = k.toVal a :: Kinds.toVals (k' :: ks) b :=
        rfl
      rw [ht, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact Kind.ofVal_all hg (hv v (List.mem_cons_self ..)) ha
      · exact Kinds.ofVals_all hg (fun w hw => hv w (List.mem_cons_of_mem _ hw)) hb w hw
    · cases h
    · cases h
  | [], _ :: _, _, _, h => nomatch h
  | [_], [], _, _, h => nomatch h
  | _ :: _ :: _, [], _, _, h => nomatch h
  | [_], _ :: _ :: _, _, _, h => nomatch h

/-- An exit read from values with `P` has `P`. -/
theorem Exits.ofVals_all (hg : GlueVals P) :
    ∀ {es : List (List Kind)} {j : Nat} {vs : List Val}, (∀ v ∈ vs, P v) →
      ∀ {e : Exits.T es}, Exits.ofVals es j vs = .ok e → Exits.All P es e
  | [], _, _, _, _, h => nomatch h
  | [ks], 0, _, hv, e, h => Kinds.ofVals_all (ks := ks) hg hv h
  | [_], _ + 1, _, _, _, h => nomatch h
  | ks :: ks' :: es, 0, vs, hv, e, h => by
    have he : Exits.ofVals (ks :: ks' :: es) 0 vs =
        match Kinds.ofVals ks vs with
        | .ok a => .ok (.inl a)
        | .error e => .error e := rfl
    rw [he] at h
    split at h
    · rename_i a ha
      cases h
      exact Kinds.ofVals_all hg hv ha
    · cases h
  | ks :: ks' :: es, j + 1, vs, hv, e, h => by
    have he : Exits.ofVals (ks :: ks' :: es) (j + 1) vs =
        match Exits.ofVals (ks' :: es) j vs with
        | .ok b => .ok (.inr b)
        | .error e => .error e := rfl
    rw [he] at h
    split at h
    · rename_i b hb
      cases h
      exact (Exits.ofVals_all hg hv hb : Exits.All P (ks' :: es) b)
    · cases h

/-! ### The ends of a block -/

theorem Frame.halt_all {fr : Frame} {o : Oracle} {t t' : ObjTable} {r : fr.R}
    (h : fr.halt o t = .ok (r, t')) : fr.All P r := by
  cases fr with
  | top => trivial
  | loop => cases h

/-- `sea.unreachable` computes nothing. -/
theorem Frame.unreachable_all {fr : Frame} {o : Oracle} {t t' : ObjTable} {r : fr.R}
    (h : fr.unreachable o t = .ok (r, t')) : fr.All P r := by
  cases fr with
  | top => trivial
  | loop => cases h

/-- `sea.loop.next` with values with `P` gives a state with `P`. -/
theorem Frame.next_all (hg : GlueVals P) {fr : Frame} {vs : List Val} (hv : ∀ v ∈ vs, P v)
    {o : Oracle} {t t' : ObjTable} {r : fr.R} (h : fr.next vs o t = .ok (r, t')) :
    fr.All P r := by
  cases fr with
  | top => cases h
  | loop ss es =>
    cases hs : Kinds.ofVals ss vs with
    | ok s =>
      simp only [Frame.next, hs] at h
      cases h
      exact Kinds.ofVals_all hg hv hs
    | error e => simp only [Frame.next, hs] at h; cases h

/-- `sea.loop.exit` with values with `P` gives an exit with `P`. -/
theorem Frame.exit_all (hg : GlueVals P) {fr : Frame} {j : Nat} {vs : List Val}
    (hv : ∀ v ∈ vs, P v) {o : Oracle} {t t' : ObjTable} {r : fr.R}
    (h : fr.exit j vs o t = .ok (r, t')) : fr.All P r := by
  cases fr with
  | top => cases h
  | loop ss es =>
    cases he : Exits.ofVals es j vs with
    | ok e =>
      simp only [Frame.exit, he] at h
      cases h
      exact Exits.ofVals_all hg hv he
    | error e => simp only [Frame.exit, he] at h; cases h

/-! ## Ops that keep the property -/

/-- A pure op keeps `P`: on operands that satisfy `P`, a value it
computes satisfies `P`. -/
def PureOp.Keeps (P : Val → Prop) (op : PureOp) : Prop :=
  ∀ args, (∀ a ∈ args, P a) → ∀ v, op.eval args = .ok v → P v

/-- An op with an effect keeps `P`: on operands that satisfy `P`, at every
oracle and table, a normal end's value satisfies `P`. An end in an
outcome needs nothing. -/
def EffOp.Keeps (P : Val → Prop) (op : EffOp) : Prop :=
  ∀ args, (∀ a ∈ args, P a) → ∀ o t, Holds (op.eval args) (fun v _ => P v) (fun _ => True) o t

/-- An op of a block keeps `P`. -/
def Instr.Keeps (P : Val → Prop) : Instr → Prop
  | .pure _ op _ _ _ => op.Keeps P
  | .eff _ op _ _ _ => op.Keeps P

/-- An op that keeps `P`, run on an environment with `P`, leaves one. -/
theorem Instr.exec_all (hg : GlueVals P) {i : Instr} (hi : i.Keeps P) {env : Env}
    (h : Env.All P env) {o : Oracle} {t : ObjTable} {env' : Env} {t' : ObjTable}
    (hr : i.exec env o t = .ok (env', t')) : Env.All P env' := by
  cases i with
  | pure dst op args _ _ =>
    simp only [Instr.exec] at hr
    split at hr
    · rename_i v hv
      cases hr
      exact h.set! (hi _ (h.gets hg args) v hv) dst
    · cases hr
  | eff dst op args _ _ =>
    simp only [Instr.exec] at hr
    split at hr
    · rename_i v t₁ hv
      cases hr
      exact h.setDst ((hi _ (h.gets hg args) o t).ok hv) dst
    · cases hr

/-- The ops of a block, each keeping `P`, keep the environment's `P`. It
is about the deep interpreter's ops, so it does its own induction on the
list of ops. -/
theorem runBody_all (hg : GlueVals P) :
    ∀ {is : List Instr}, (∀ i ∈ is, i.Keeps P) → ∀ {env : Env}, Env.All P env →
      ∀ {o : Oracle} {t : ObjTable} {env' : Env} {t' : ObjTable},
        runBody is env o t = .ok (env', t') → Env.All P env'
  | [], _, _, h, _, _, _, _, hr => by cases hr; exact h
  | i :: is, hk, env, h, o, t, env', t', hr => by
    simp only [runBody] at hr
    split at hr
    · rename_i env₁ t₁ he
      exact runBody_all hg (fun i hi => hk i (List.mem_cons_of_mem _ hi))
        (Instr.exec_all hg (hk i (List.mem_cons_self ..)) h he) hr
    · cases hr

/-- Every prefix of a block's ops, run, leaves an environment with `P`. -/
theorem runBody_take_all (hg : GlueVals P) {is : List Instr} (hk : ∀ i ∈ is, i.Keeps P)
    (k : Nat) {env : Env} (h : Env.All P env) {o : Oracle} {t : ObjTable} {env' : Env}
    {t' : ObjTable} (hr : runBody (is.take k) env o t = .ok (env', t')) : Env.All P env' :=
  runBody_all hg (fun i hi => hk i (List.mem_of_mem_take hi)) h hr

/-! ## Programs that keep the property -/

/-- The blocks a terminator continues at: a branch's targets, a loop's
head and exit successors, a box's next block. -/
def Term.succs : Term → List Nat
  | .br d _ => [d]
  | .condBr _ tb _ fb _ => [tb, fb]
  | .loop _ _ _ _ _ head exits _ _ => head :: exits
  | .box _ _ _ _ nb => [nb]
  | _ => []

/-- The ops of a box's body, if the terminator is a box. -/
def Term.boxOps : Term → List Instr
  | .box _ _ bb _ _ => bb.ops
  | _ => []

/-- The ops of a block keep `P`: its own, and those of the body of the box
that ends it. -/
def CBlock.Keeps (P : Val → Prop) (blk : CBlock) : Prop :=
  (∀ i ∈ blk.body, i.Keeps P) ∧ ∀ i ∈ blk.term.boxOps, i.Keeps P

/-- The blocks `B` keep `P`: the ops of each keep it, and the blocks each
continues at are in `B`. `B` is all the blocks for a fact about the
whole program, or the blocks of a loop body for a fact about the body
(its head, the blocks it reaches, and the blocks of the loops it holds). -/
structure Prog.KeepsOn (P : Val → Prop) (p : Prog) (B : Nat → Prop) : Prop where
  keeps : ∀ b blk, B b → p.blocks[b]? = some blk → blk.Keeps P
  closed : ∀ b blk, B b → p.blocks[b]? = some blk → ∀ d ∈ blk.term.succs, B d

/-- The body of the loop whose head is `head` with the state kinds `ss`,
input kinds `xs` and exits `es`, as the evaluator runs it
(`Prog.runBlocks`): the head entered with the state and the inputs, from
the empty environment, in the loop's frame. -/
def Prog.loopBody (p : Prog) (lf fuel : Nat) (ss xs : List Kind) (es : List (List Kind))
    (head : Nat) (x : Kinds.T xs) (s : Kinds.T ss) : Sea (LoopStep (Kinds.T ss) (Exits.T es)) :=
  fun o t => p.runBlocks lf fuel (.loop ss es) head
    (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0) o t

/-- The loop body as the denotation runs it. -/
theorem Prog.loopBody_eq_denote (p : Prog) (lf fuel : Nat) (ss xs : List Kind)
    (es : List (List Kind)) (head : Nat) :
    p.loopBody lf fuel ss xs es head = fun x s => p.denoteBlocks lf fuel (.loop ss es) head
      (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0) := by
  funext x s o t
  exact p.runBlocks_eq_denoteBlocks ..

/-- A loop whose iterations keep a predicate `I` of the state ends, if it
ends normally, in an exit with `Q`: the loop rule, read on the
evaluator's tail-recursive loop. -/
theorem loopFromTR_post {X S E : Type} {body : X → S → Sea (LoopStep S E)} {x : X}
    (I : S → Prop) (Q : E → Prop)
    (hstep : ∀ s v t st t', I s → body x s v t = .ok (st, t') →
      match st with
      | .next s' => I s'
      | .exit e => Q e)
    {fuel n : Nat} {s0 : S} (hs0 : I s0) {o : Oracle} {t : ObjTable} {e : E} {t' : ObjTable}
    (h : Sea.loopFromTR body x fuel n s0 o t = .ok (e, t')) : Q e := by
  rw [Sea.loopFromTR_eq] at h
  refine (Holds.loopFrom_anyOracle (o := o) (inv := fun _ s _ => I s) (Q := fun e _ => Q e)
    (Qe := fun _ => True) ?_ trivial fuel n s0 t hs0).ok h
  intro _ s v t hs
  refine Holds.intro (fun st t' hb => ?_) (fun _ _ => trivial)
  have := hstep s v t st t' hs hb
  cases st <;> exact this

/-- The state and inputs a loop body starts from, entered at its head:
an environment with `P` when both have it. -/
theorem Prog.loopEnv_all (hg : GlueVals P) (p : Prog) {ss xs : List Kind} {s : Kinds.T ss}
    {x : Kinds.T xs} (hs : Kinds.All P ss s) (hx : Kinds.All P xs x) (head : Nat) :
    Env.All P (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0) :=
  p.enterVals_all (p.env0_all hg) head fun v hv => by
    rcases List.mem_append.mp hv with hv | hv
    · exact hs v hv
    · exact hx v hv

/-- The exit of an evaluator loop keeps the property, given that a run of
its body's blocks does (the induction hypothesis of `Prog.runBlocks_all`
and `Prog.reaches_all`). -/
theorem Prog.loopTR_exits_all (hg : GlueVals P) {p : Prog} (lf fuel : Nat)
    {ss xs : List Kind} {es : List (List Kind)} {head : Nat}
    {x : Kinds.T xs} {s0 : Kinds.T ss} (hx : Kinds.All P xs x) (hs0 : Kinds.All P ss s0)
    (hrun : ∀ (env : Env) (v : Oracle) (t : ObjTable) (r : (Frame.loop ss es).R) (t' : ObjTable),
      Env.All P env → p.runBlocks lf fuel (.loop ss es) head env v t = .ok (r, t') →
        (Frame.loop ss es).All P r)
    {n : Nat} {o : Oracle} {t : ObjTable} {e : Exits.T es} {t' : ObjTable}
    (hl : Sea.loopFromTR (p.loopBody lf fuel ss xs es head) x lf n s0 o t = .ok (e, t')) :
    Exits.All P es e := by
  refine loopFromTR_post (body := p.loopBody lf fuel ss xs es head)
    (Kinds.All P ss) (Exits.All P es) ?_ hs0 hl
  intro s v t st t' hs hb'
  have := hrun _ v t st t' (p.loopEnv_all hg hs hx head) hb'
  cases st <;> exact this

/-- **What a run computes keeps the property.** In a program whose
blocks `B` keep `P`, a run of the evaluator from a block of `B`, from an
environment with `P`, that ends normally computes a result with `P`: in
a loop body, the next state or the exit. It is about the deep interpreter,
so it does its own induction on the block fuel; loops inside go through
the loop rule. -/
theorem Prog.runBlocks_all (hg : GlueVals P) {p : Prog} {B : Nat → Prop} (hp : p.KeepsOn P B)
    (lf : Nat) :
    ∀ (fuel : Nat) (fr : Frame) (b : Nat) (env : Env) (o : Oracle) (t : ObjTable) (r : fr.R)
      (t' : ObjTable), B b → Env.All P env →
        p.runBlocks lf fuel fr b env o t = .ok (r, t') → fr.All P r := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro fr b env o t r t' hb he h
    simp only [runBlocks] at h
    split at h
    · cases h
    · rename_i blk hblk
      have hk := hp.keeps b blk hb hblk
      have hc := hp.closed b blk hb hblk
      split at h
      · cases h
      · rename_i env₁ t₁ hrun
        have he₁ := runBody_all hg hk.1 he hrun
        split at h
        · exact Frame.halt_all h
        · exact Frame.unreachable_all h
        · rename_i d args hterm
          exact ih fr d _ o t₁ r t' (hc d (by simp [hterm, Term.succs]))
            (p.enter_all hg he₁ d args) h
        · rename_i c tb ta fb fa hterm
          split at h
          · rename_i cv _
            cases cv
            · exact ih fr fb _ o t₁ r t' (hc fb (by simp [hterm, Term.succs]))
                (p.enter_all hg he₁ fb fa) h
            · exact ih fr tb _ o t₁ r t' (hc tb (by simp [hterm, Term.succs]))
                (p.enter_all hg he₁ tb ta) h
          · cases h
        · rename_i it ins ss xs es head exits _ _ hterm
          split at h
          · rename_i x s0 hx hs0
            have hxa := Kinds.ofVals_all hg (he₁.gets hg ins) hx
            have hsa := Kinds.ofVals_all hg (he₁.gets hg it) hs0
            simp only [afterLoop] at h
            split at h
            · rename_i e t₂ hl
              have hea : Exits.All P es e :=
                p.loopTR_exits_all hg lf fuel hxa hsa
                  (fun env v t r t' he' hr => ih (.loop ss es) head env v t r t'
                    (hc head (by simp [hterm, Term.succs])) he' hr) hl
              rw [Exits.elim_eq_toVals] at h
              split at h
              · rename_i d hd
                exact ih fr d _ o t₂ r t' (hc d (by
                    simp only [hterm, Term.succs, List.mem_cons]
                    exact .inr (List.mem_of_getElem? hd)))
                  (p.enterVals_all he₁ d hea) h
              · cases h
            · cases h
          · cases h
          · cases h
        · exact Frame.next_all hg (he₁.gets hg _) h
        · exact Frame.exit_all hg (he₁.gets hg _) h
        · rename_i dst dims bb _ next hterm
          simp only [afterLoop] at h
          split at h
          · rename_i v t₂ _
            exact ih fr next _ o t₂ r t' (hc next (by simp [hterm, Term.succs]))
              (he₁.set! (hg.bool v) dst) h
          · cases h

/-- **The same for the denotation**, as `Sea.Holds`: a normal end of
`Prog.denoteBlocks` from a block of `B` and an environment with `P` has a
result with `P` (`Prog.runBlocks_eq_denoteBlocks`). -/
theorem Prog.denoteBlocks_all (hg : GlueVals P) {p : Prog} {B : Nat → Prop}
    (hp : p.KeepsOn P B) (lf fuel : Nat) (fr : Frame) {b : Nat} {env : Env} (hb : B b)
    (he : Env.All P env) (o : Oracle) (t : ObjTable) :
    Holds (p.denoteBlocks lf fuel fr b env) (fun r _ => fr.All P r) (fun _ => True) o t :=
  Holds.intro (fun r t' hr => by
      rw [Sea.run', ReaderT.run, StateT.run, ← p.runBlocks_eq_denoteBlocks] at hr
      exact p.runBlocks_all hg hp lf fuel fr b env o t r t' hb he hr)
    fun _ _ => trivial

/-- The obligation of the loop rule for a loop body whose head is in `B`,
with the invariant "the state has `P`" and the exit condition "the exit
has `P`". -/
theorem Prog.loopBody_step (hg : GlueVals P) {p : Prog} {B : Nat → Prop} (hp : p.KeepsOn P B)
    (lf fuel : Nat) {ss xs : List Kind} {es : List (List Kind)} {head : Nat} (hhead : B head)
    {x : Kinds.T xs} (hx : Kinds.All P xs x) (n : Nat) (s : Kinds.T ss) (v : Oracle)
    (t : ObjTable) (hs : Kinds.All P ss s) :
    Holds (p.loopBody lf fuel ss xs es head x s)
      (StepPost (fun _ s _ => Kinds.All P ss s) (fun e _ => Exits.All P es e) n)
      (fun _ => True) v t :=
  Holds.intro (fun st t' hb => by
    have := p.runBlocks_all hg hp lf fuel (.loop ss es) head _ v t st t' hhead
      (p.loopEnv_all hg hs hx head) hb
    cases st <;> exact this) fun _ _ => trivial

/-- **A loop of the program keeps the property**: from a state and inputs
with `P`, a loop whose head is in `B` ends, if it ends normally, in an
exit with `P` (the loop rule, `Sea.Holds.loop`). -/
theorem Prog.loop_all (hg : GlueVals P) {p : Prog} {B : Nat → Prop} (hp : p.KeepsOn P B)
    (lf fuel : Nat) {ss xs : List Kind} {es : List (List Kind)} {head : Nat} (hhead : B head)
    {x : Kinds.T xs} {s0 : Kinds.T ss} (hx : Kinds.All P xs x) (hs0 : Kinds.All P ss s0)
    (o : Oracle) (t : ObjTable) :
    Holds (Sea.loop lf (p.loopBody lf fuel ss xs es head) x s0) (fun e _ => Exits.All P es e)
      (fun _ => True) o t :=
  Holds.loop (fun n s t hs => p.loopBody_step hg hp lf fuel hhead hx n s _ t hs) trivial hs0

/-- **At every head a loop reaches, the state keeps the property**
(`Sea.Reach.head`). -/
theorem Prog.loop_head_all (hg : GlueVals P) {p : Prog} {B : Nat → Prop} (hp : p.KeepsOn P B)
    (lf fuel : Nat) {ss xs : List Kind} {es : List (List Kind)} {head : Nat} (hhead : B head)
    {x : Kinds.T xs} {s0 : Kinds.T ss} (hx : Kinds.All P xs x) (hs0 : Kinds.All P ss s0)
    {o : Oracle} {t0 : ObjTable} {n : Nat} {s : Kinds.T ss} {t : ObjTable}
    (h : Sea.Reach (p.loopBody lf fuel ss xs es head) x o 0 s0 t0 n s t) : Kinds.All P ss s :=
  Sea.Reach.head hs0 (fun n s t hs => p.loopBody_step hg hp lf fuel hhead hx n s _ t hs) h

/-- Blocks that all keep `P` keep it on every set of blocks, the whole
program in particular. -/
theorem Prog.KeepsOn.of_blocks {p : Prog} (h : ∀ blk ∈ p.blocks, blk.Keeps P) :
    p.KeepsOn P fun _ => True :=
  ⟨fun _ blk _ hb => h blk (Array.mem_of_getElem? hb), fun _ _ _ _ _ _ => trivial⟩

/-! ## The environments a run reaches -/

/-- The trips of a box and the index values of each trip, from the upper
bounds in `env`, as `boxAllOf` reads them (`boxAllOf_eq_boxFrom`). -/
def boxShape (dims : List BoxDim) (env : Env) :
    Except Outcome (Nat × (Nat → List (BitVec 64))) :=
  match dims with
  | [d] =>
    match env[d.ub]!.getBv 64 with
    | .ok ub => .ok (Sea.boxTrips d.lo d.step ub, fun k => [Sea.boxIndex d.lo d.step k])
    | .error e => .error e
  | [d1, d2] =>
    match env[d1.ub]!.getBv 64, env[d2.ub]!.getBv 64 with
    | .ok u1, .ok u2 =>
      .ok (Sea.boxTrips d1.lo d1.step u1 * Sea.boxTrips d2.lo d2.step u2, fun k =>
        [Sea.boxIndex d1.lo d1.step (k / Sea.boxTrips d2.lo d2.step u2),
         Sea.boxIndex d2.lo d2.step (k % Sea.boxTrips d2.lo d2.step u2)])
    | .error e, _ => .error e
    | .ok _, .error e => .error e
  | _ => .error .stuck

/-- A box is `Sea.boxFrom` over the trips of its shape. -/
theorem boxAllOf_eq_boxFrom (lf : Nat) (dims : List BoxDim) (env : Env)
    (f : List (BitVec 64) → Sea Bool) :
    boxAllOf lf dims env f =
      match boxShape dims env with
      | .ok (n, ix) => Sea.boxFrom (fun k => f (ix k)) n lf 0 true
      | .error e => fun _ _ => .error e := by
  match dims with
  | [] => rfl
  | [d] =>
    simp only [boxAllOf, boxShape]
    cases env[d.ub]!.getBv 64 <;> rfl
  | [d1, d2] =>
    simp only [boxAllOf, boxShape]
    cases env[d1.ub]!.getBv 64 <;> cases env[d2.ub]!.getBv 64 <;> rfl
  | _ :: _ :: _ :: _ => rfl

/-- The environments a run of the evaluator reaches, from block `b` in
frame `fr` with the environment `env`, on oracle `o` from table `t`,
with the block fuel `fuel` and the loop fuel `lf` of `Prog.runBlocks`:
the environment after each prefix of a block's ops (its entry included),
and, through the terminator, the environments of the run it continues
with. Into a loop body: the run of iteration `n < lf` from a head the
loop reaches (`Sea.Reach`), on that iteration's view of the oracle. Into
a box: the prefixes of the body's ops at a trip `k < lf` the box reaches
(`Sea.BoxReach`). After a loop or a box: the run from the block it
continues at. -/
inductive Prog.Reaches (p : Prog) (lf : Nat) :
    (fuel : Nat) → (fr : Frame) → Nat → Env → Oracle → ObjTable → Env → Prop
  /-- After a prefix of the block's ops. -/
  | ops {fuel fr b env o t blk env' t'} (k : Nat) :
      p.blocks[b]? = some blk → runBody (blk.body.take k) env o t = .ok (env', t') →
      Reaches p lf (fuel + 1) fr b env o t env'
  /-- In the run from the target of a `sea.br`. -/
  | br {fuel fr b env o t blk env₁ t₁ d args env'} :
      p.blocks[b]? = some blk → runBody blk.body env o t = .ok (env₁, t₁) →
      blk.term = .br d args → Reaches p lf fuel fr d (p.enter d args env₁) o t₁ env' →
      Reaches p lf (fuel + 1) fr b env o t env'
  /-- In the run from the target a `sea.cond_br` takes. -/
  | condBr {fuel fr b env o t blk env₁ t₁ c tb ta fb fa env'} {cv : Bool} :
      p.blocks[b]? = some blk → runBody blk.body env o t = .ok (env₁, t₁) →
      blk.term = .condBr c tb ta fb fa → env₁[c]! = .bool cv →
      Reaches p lf fuel fr (if cv then tb else fb)
        (p.enter (if cv then tb else fb) (if cv then ta else fa) env₁) o t₁ env' →
      Reaches p lf (fuel + 1) fr b env o t env'
  /-- In the body of a `sea.loop`, at iteration `n` from a head the loop
  reaches. -/
  | loopBody {fuel fr b env o t blk env₁ t₁ it ins ss xs es head exits obs sm x s0 n s tn env'} :
      p.blocks[b]? = some blk → runBody blk.body env o t = .ok (env₁, t₁) →
      blk.term = .loop it ins ss xs es head exits obs sm →
      Kinds.ofVals xs (env₁.gets ins) = .ok x → Kinds.ofVals ss (env₁.gets it) = .ok s0 →
      Sea.Reach (p.loopBody lf fuel ss xs es head) x o 0 s0 t₁ n s tn → n < lf →
      Reaches p lf fuel (.loop ss es) head
        (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0)
        (o.shift [.iter n]) tn env' →
      Reaches p lf (fuel + 1) fr b env o t env'
  /-- In the run from the block a `sea.loop`'s exit continues at. -/
  | loopExit {fuel fr b env o t blk env₁ t₁ it ins ss xs es head exits obs sm x s0 e t₂ d env'} :
      p.blocks[b]? = some blk → runBody blk.body env o t = .ok (env₁, t₁) →
      blk.term = .loop it ins ss xs es head exits obs sm →
      Kinds.ofVals xs (env₁.gets ins) = .ok x → Kinds.ofVals ss (env₁.gets it) = .ok s0 →
      Sea.loopFromTR (p.loopBody lf fuel ss xs es head) x lf 0 s0 o t₁ = .ok (e, t₂) →
      exits[(Exits.toVals es e).1]? = some d →
      Reaches p lf fuel fr d (p.enterVals d (Exits.toVals es e).2 env₁) o t₂ env' →
      Reaches p lf (fuel + 1) fr b env o t env'
  /-- After a prefix of the ops of a `sea.box.all`'s body, at trip `k` of a
  point the box reaches. -/
  | boxBody {fuel fr b env o t blk env₁ t₁ dst dims bb loc nb n ix k acc tk env' t'} (i : Nat) :
      p.blocks[b]? = some blk → runBody blk.body env o t = .ok (env₁, t₁) →
      blk.term = .box dst dims bb loc nb → boxShape dims env₁ = .ok (n, ix) →
      Sea.BoxReach (fun k o t => bb.run (bb.base env₁) (ix k) o t) n o 0 true t₁ k acc tk →
      k < n → k < lf →
      runBody (bb.ops.take i) (bb.bind (bb.base env₁) (ix k)) o tk = .ok (env', t') →
      Reaches p lf (fuel + 1) fr b env o t env'
  /-- In the run from the block after a `sea.box.all`. -/
  | boxNext {fuel fr b env o t blk env₁ t₁ dst dims bb loc nb v t₂ env'} :
      p.blocks[b]? = some blk → runBody blk.body env o t = .ok (env₁, t₁) →
      blk.term = .box dst dims bb loc nb →
      boxAllOf lf dims env₁ (fun ks o t => bb.run (bb.base env₁) ks o t) o t₁ = .ok (v, t₂) →
      Reaches p lf fuel fr nb (env₁.set! dst (.bool v)) o t₂ env' →
      Reaches p lf (fuel + 1) fr b env o t env'

/-- The environment a box body starts a trip from: the outer values it
reads, the index values, and `poison` in its other slots. -/
theorem BoxBody.bind_all (hg : GlueVals P) (bb : BoxBody) {env : Env} (h : Env.All P env)
    (ks : List (BitVec 64)) : Env.All P (bb.bind (bb.base env) ks) := by
  refine Env.All.bindParams ?_ _ _ fun v hv => ?_
  · exact (Env.All.replicate hg _).bindParams _ _ (h.gets hg _)
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
    exact hg.index x

/-- **Every environment a run reaches keeps the property.** In a program
whose blocks `B` keep `P`, a run of the evaluator from a block of `B`,
from an environment with `P`, reaches only environments with `P`: after
every op, in every block, in every loop body at every iteration, and in
every box body at every trip. It is about the deep interpreter, so it
does its own induction on `Prog.Reaches`; loop heads come from the loop
rule (`Sea.Reach.head`). -/
theorem Prog.reaches_all (hg : GlueVals P) {p : Prog} {B : Nat → Prop} (hp : p.KeepsOn P B)
    {lf fuel : Nat} {fr : Frame} {b : Nat} {env : Env} {o : Oracle} {t : ObjTable}
    {env' : Env} (h : p.Reaches lf fuel fr b env o t env') (hb : B b) (he : Env.All P env) :
    Env.All P env' := by
  induction h with
  | ops k hblk hr => exact runBody_take_all hg (hp.keeps _ _ hb hblk).1 k he hr
  | br hblk hr hterm _ ih =>
    exact ih (hp.closed _ _ hb hblk _ (by simp [hterm, Term.succs]))
      (p.enter_all hg (runBody_all hg (hp.keeps _ _ hb hblk).1 he hr) _ _)
  | condBr hblk hr hterm _ _ ih =>
    refine ih (hp.closed _ _ hb hblk _ ?_)
      (p.enter_all hg (runBody_all hg (hp.keeps _ _ hb hblk).1 he hr) _ _)
    split <;> simp [hterm, Term.succs]
  | @loopBody fuel _ _ _ o _ _ env₁ t₁ it ins ss xs es head _ _ _ x s0 _ _ _ _ hblk hr hterm
      hx hs0 hreach _ _ ih =>
    have he₁ := runBody_all hg (hp.keeps _ _ hb hblk).1 he hr
    have hhead : B head := hp.closed _ _ hb hblk head (by simp [hterm, Term.succs])
    have hxa := Kinds.ofVals_all hg (he₁.gets hg ins) hx
    have hs := p.loop_head_all hg hp lf fuel hhead hxa
      (Kinds.ofVals_all hg (he₁.gets hg it) hs0) hreach
    exact ih hhead (p.loopEnv_all hg hs hxa head)
  | @loopExit fuel fr _ _ o _ _ env₁ t₁ it ins ss xs es head exits _ _ x s0 e _ d _ hblk hr hterm
      hx hs0 hl hd _ ih =>
    have he₁ := runBody_all hg (hp.keeps _ _ hb hblk).1 he hr
    have hhead : B head := hp.closed _ _ hb hblk head (by simp [hterm, Term.succs])
    have hxa := Kinds.ofVals_all hg (he₁.gets hg ins) hx
    have hea : Exits.All P es e :=
      p.loopTR_exits_all hg lf fuel hxa (Kinds.ofVals_all hg (he₁.gets hg it) hs0)
        (fun env v t r t' he' hr => p.runBlocks_all hg hp lf fuel (.loop ss es) head env v t r t'
          hhead he' hr) hl
    exact ih (hp.closed _ _ hb hblk d (by
        simp only [hterm, Term.succs, List.mem_cons]
        exact .inr (List.mem_of_getElem? hd)))
      (p.enterVals_all he₁ d hea)
  | boxBody i hblk hr hterm _ _ _ _ hbody =>
    have he₁ := runBody_all hg (hp.keeps _ _ hb hblk).1 he hr
    have hk := (hp.keeps _ _ hb hblk).2
    rw [hterm] at hk
    exact runBody_take_all hg hk i (BoxBody.bind_all hg _ he₁ _) hbody
  | boxNext hblk hr hterm _ _ ih =>
    exact ih (hp.closed _ _ hb hblk _ (by simp [hterm, Term.succs]))
      ((runBody_all hg (hp.keeps _ _ hb hblk).1 he hr).set! (hg.bool _) _)

/-- **Every environment a run of the program reaches keeps the
property**, when every block keeps it: the run from the entry block and
the empty environment, as `Prog.runAt` runs it. -/
theorem Prog.runAt_reaches_all (hg : GlueVals P) {p : Prog}
    (hp : ∀ blk ∈ p.blocks, blk.Keeps P) {lf : Nat} {o : Oracle} {t : ObjTable} {env : Env}
    (h : p.Reaches lf p.blocks.size .top 0 p.env0 o t env) : Env.All P env :=
  p.reaches_all hg (Prog.KeepsOn.of_blocks hp) h trivial (p.env0_all hg)

end SeaBed.Deep
