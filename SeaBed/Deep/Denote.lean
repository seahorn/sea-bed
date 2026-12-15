-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Core

/-!
# The denotation of a resolved program, and its evaluator

`Prog.denoteAt p lf : Sea Unit` is the meaning of a program in the
shallow embedding, with every `sea.loop` cut after `lf` iterations per
entry. It is defined by desugaring: every op is the shallow op the
generator writes for it (`PureOp.eval`, `EffOp.denote`), the environment
of SSA values is an array of slots, a block runs its ops in order, and
its terminator continues with a successor. Written in continuation
style, the denotation of a program unfolds to the generated program's
own terms, so that `p.denoteAt = bb0` holds by `rfl` for a generated
`bb0` (`SeaBed.Examples.Deep`, `SeaBed.Tests.DeepLoops`).
`Prog.denote p = p.denoteAt 0` is the denotation of a loop-free program,
where the loop fuel does not matter (`Prog.denoteAt_loopFree`); the
passive form and the certificates use it, and refuse programs with loops.

`Prog.runAt` is the evaluator: the same run written as loops, with the
oracle and the object table as explicit arguments and the monad's bind
unfolded by hand, so that every recursive call is a tail call, except
the run of a loop body, and the compiled code does not grow the stack
with the length of a run. `Prog.runAt_eq_denoteAt` proves that the two
are the same function, for every program. `Prog.runTrAt` is the
evaluator with a value trace in the format of `sea-bed-gen --trace`;
`Prog.runTrAt_fst` proves that the trace does not change the run.
`Prog.run` and `Prog.runTr` are their forms at loop fuel 0.

## Blocks

The checker rejects a cycle of blocks in a region (a CFG loop); a
`sea.loop` is not a cycle of blocks but a terminator whose body is a
region of its own, whose blocks are blocks of the program
(`SeaBed.Deep.Regions`). So one run of a region, the body of one
iteration included, visits at most as many blocks as the program has.
The block functions recurse on that count as fuel: each branch uses one
unit, and running out is `stuck`, which a checked program never
reaches; so is a branch to a block index the program does not have.
The recursion is structural, so the kernel can unfold a denotation, and
the values a block uses from the blocks that dominate it are simply in
the environment, where the generator passes them as parameters.

## Loops

A block that ends in `sea.loop` (`Term.loop`) reads its state and
inputs into typed tuples (`Kinds.ofVals`: `Kinds.T` is `BitVec w`,
`Bool`, `Ptr` or `Mem` per value, nested pairs for several), and runs
`Sea.loop lf body x s0`, whose body is the run of the head block with
the state and the inputs as its arguments, on an empty environment (a
body reads nothing from outside: `sea.loop` is isolated from above). A
body block ends in `sea.loop.next` (`Term.next`: the next state) or
`sea.loop.exit j` (`Term.exit`: exit `j` and its values, an `Exits.T`,
nested sums for several exits). The block functions are indexed by the
`Frame` they run in, which gives their result type (`Frame.R`: `Unit`
for the program, `LoopStep` for a body). The exit's values enter its
successor block in the enclosing region, with the environment the loop
was entered with. Iteration `n` reads its sites at the context
`[.iter n]` relative to the loop's (`Sea.loop`).

A loop's summary (`Term.loop`'s last field: its `inv` and `post j`
regions) is ignored: the denotation and the evaluator run the loop as
it is, as sea-run does (sea-mlir's interpreter ignores summaries; only
`sea-summarize-loops` uses them). A program with a summary has the
denotation of the same program without it.

Two fuels: the block fuel above, structural and never exhausted by a
checked program, and the loop fuel `lf`, which bounds the iterations of
each loop entry and ends the run `blocked` when exhausted, as `Sea.loop`
does. `sea-bed-run --loop-fuel` sets it.

## Boxes

A block that ends in `sea.box.all` (`Term.box`) runs `Sea.boxAll1 lf` or
`Sea.boxAll2 lf` with its body (`BoxBody.denote`): at each index, the
body's ops in its own slots, from the outer values it reads (`caps`,
copied once per box by `BoxBody.base`) and the indices, and its yielded
value. The box's value enters the next block. The loop fuel `lf` bounds
the indices of each box, as `Sea.boxFrom` does; `CBlock.loopFree` is
false for a box, as for a loop.
-/

namespace SeaBed.Deep

/-- The values of the slots `xs`. -/
@[inline] def Env.gets (env : Env) (xs : List Nat) : List Val := xs.map fun i => env[i]!

/-- The environment after an op's result `v`. -/
@[inline] def Env.setDst (env : Env) (dst : Option Nat) (v : Val) : Env :=
  match dst with
  | some d => env.set! d v
  | none => env

/-- Bind the arguments of a block: slot `params[i]` gets `vals[i]`. -/
def bindParams : List Nat → List Val → Env → Env
  | p :: ps, v :: vs, env => bindParams ps vs (env.set! p v)
  | _, _, env => env

/-- Enter block `b` with the values of the slots `args` as its
arguments. A block that does not exist binds nothing (the run of it is
`stuck`). -/
@[inline] def Prog.enter (p : Prog) (b : Nat) (args : List Nat) (env : Env) : Env :=
  match p.blocks[b]? with
  | some blk => bindParams blk.params (env.gets args) env
  | none => env

/-- Enter block `b` with the values `vals` as its arguments (a loop's
head on each iteration, an exit block after the loop). -/
@[inline] def Prog.enterVals (p : Prog) (b : Nat) (vals : List Val) (env : Env) : Env :=
  match p.blocks[b]? with
  | some blk => bindParams blk.params vals env
  | none => env

/-- The empty environment of a program. -/
def Prog.env0 (p : Prog) : Env := Array.replicate p.slots default

/-! ## The denotation -/

/-- One op, then the continuation `k` with the environment it leaves. -/
def Instr.denote {β : Type} (i : Instr) (env : Env) (k : Env → Sea β) : Sea β :=
  match i with
  | .pure dst op args _ _ =>
    match op.eval (env.gets args) with
    | .ok v => k (env.set! dst v)
    | .error e => fun _ _ => .error e
  | .eff dst op args _ _ => op.denote (env.gets args) fun v => k (env.setDst dst v)

/-- The ops of a block in order, then `k`. -/
def denoteBody {β : Type} : List Instr → Env → (Env → Sea β) → Sea β
  | [], env, k => k env
  | i :: is, env, k => i.denote env fun env => denoteBody is env k

/-! ## Boxes -/

/-- A `sea.box.all` with the dimensions `dims` and the body `f` on the
index values, every box cut after `lf` indices (`Sea.boxAll1`,
`Sea.boxAll2`); the upper bounds are read from `env`. A box of another
number of dimensions is `stuck` (the checker refuses it). -/
def boxAllOf (lf : Nat) (dims : List BoxDim) (env : Env) (f : List (BitVec 64) → Sea Bool) :
    Sea Bool :=
  match dims with
  | [d] =>
    match env[d.ub]!.getBv 64 with
    | .ok ub => Sea.boxAll1 lf d.lo d.step ub fun i => f [i]
    | .error e => fun _ _ => .error e
  | [d1, d2] =>
    match env[d1.ub]!.getBv 64, env[d2.ub]!.getBv 64 with
    | .ok u1, .ok u2 => Sea.boxAll2 lf d1.lo d1.step u1 d2.lo d2.step u2 fun i j => f [i, j]
    | .error e, _ => fun _ _ => .error e
    | .ok _, .error e => fun _ _ => .error e
  | _ => fun _ _ => .error .stuck

/-- The environment of a box body before its first index: the values it
reads from the enclosing blocks, copied from `env`. -/
@[inline] def BoxBody.base (bb : BoxBody) (env : Env) : Env :=
  bindParams (List.range bb.caps.length) (env.gets bb.caps) (Array.replicate bb.slots default)

/-- The environment of a box body at the index values `ks`, from its
base `env`. -/
@[inline] def BoxBody.bind (bb : BoxBody) (env : Env) (ks : List (BitVec 64)) : Env :=
  bindParams bb.idx (ks.map (Val.bv 64)) env

/-- The body of a box at the index values `ks`: its ops, from its base
environment `env`, and the `i1` that `sea.yield` reads. -/
def BoxBody.denote (bb : BoxBody) (env : Env) (ks : List (BitVec 64)) : Sea Bool :=
  denoteBody bb.ops (bb.bind env ks) fun env' =>
    match env'[bb.yield]!.getBool with
    | .ok b => pure b
    | .error e => fun _ _ => .error e

/-! ## The ends of a block in a frame -/

/-- `sea.halt`: the end of the run in the program's region; a loop body
has none (`stuck`). -/
def Frame.halt : (fr : Frame) → Sea fr.R
  | .top => pure ()
  | .loop .. => fun _ _ => .error .stuck

/-- `sea.unreachable`, in the program's region only. -/
def Frame.unreachable : (fr : Frame) → Sea fr.R
  | .top => Sea.unreachable
  | .loop .. => fun _ _ => .error .stuck

/-- `sea.loop.next` with the values `vs`: the next state of the loop
whose body this is. -/
def Frame.next : (fr : Frame) → List Val → Sea fr.R
  | .top, _ => fun _ _ => .error .stuck
  | .loop ss _, vs =>
    match Kinds.ofVals ss vs with
    | .ok s => pure (.next s)
    | .error e => fun _ _ => .error e

/-- `sea.loop.exit j` with the values `vs`. -/
def Frame.exit : (fr : Frame) → Nat → List Val → Sea fr.R
  | .top, _, _ => fun _ _ => .error .stuck
  | .loop _ es, j, vs =>
    match Exits.ofVals es j vs with
    | .ok e => pure (.exit e)
    | .error e => fun _ _ => .error e

/-! ## The denotation -/

/-- From block `b` in frame `fr`, at most `fuel` blocks; every loop runs
at most `lf` iterations (`Sea.loop lf`). A loop's body is the run from
its head in the loop's frame, from the empty environment with the head's
arguments bound: the body reads nothing else (`sea.loop` is isolated
from above). After the loop, its exit goes on in this frame, with the
environment of the block that holds the loop. -/
def Prog.denoteBlocks (p : Prog) (lf : Nat) :
    (fuel : Nat) → (fr : Frame) → (b : Nat) → Env → Sea fr.R
  | 0, _, _, _ => fun _ _ => .error .stuck
  | fuel + 1, fr, b, env =>
    match p.blocks[b]? with
    | none => fun _ _ => .error .stuck
    | some blk =>
      denoteBody blk.body env fun env =>
        match blk.term with
        | .halt _ => fr.halt
        | .unreachable _ => fr.unreachable
        | .br d args => p.denoteBlocks lf fuel fr d (p.enter d args env)
        | .condBr c tb ta fb fa =>
          match env[c]! with
          | .bool b =>
            if b then p.denoteBlocks lf fuel fr tb (p.enter tb ta env)
            else p.denoteBlocks lf fuel fr fb (p.enter fb fa env)
          | _ => fun _ _ => .error .stuck
        | .loop it ins ss xs es head exits _ _ =>
          match Kinds.ofVals xs (env.gets ins), Kinds.ofVals ss (env.gets it) with
          | .ok x, .ok s0 => do
            let e ← Sea.loop lf (fun x s => p.denoteBlocks lf fuel (.loop ss es) head
              (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0)) x s0
            Exits.elim es (fun j vs =>
              match exits[j]? with
              | some d => p.denoteBlocks lf fuel fr d (p.enterVals d vs env)
              | none => fun _ _ => .error .stuck) e
          | .error e, _ => fun _ _ => .error e
          | .ok _, .error e => fun _ _ => .error e
        | .next args _ _ => fr.next (env.gets args)
        | .exit j args _ => fr.exit j (env.gets args)
        | .box dst dims bb _ next =>
          boxAllOf lf dims env (bb.denote (bb.base env)) >>= fun v =>
            p.denoteBlocks lf fuel fr next (env.set! dst (.bool v))

/-- The denotation of a program with every loop cut after `lf`
iterations (`Sea.loop lf`): its run from the entry block. The program
is safe when it is safe at every `lf` (as `Sea.LoopSafe`). -/
def Prog.denoteAt (p : Prog) (lf : Nat) : Sea Unit := p.denoteBlocks lf p.blocks.size .top 0 p.env0

/-- The denotation of a loop-free program. The loop fuel does not matter
there (`Prog.denoteAt_loopFree`); in a program with loops this is the
denotation that cuts every loop before its first iteration, and
`Prog.denoteAt` is the one to use. -/
def Prog.denote (p : Prog) : Sea Unit := p.denoteAt 0

/-! ## The evaluator -/

/-- Run one op: read its operands, compute its value, store it. -/
def Instr.exec (i : Instr) (env : Env) (o : Oracle) (t : ObjTable) :
    Except Outcome (Env × ObjTable) :=
  match i with
  | .pure dst op args _ _ =>
    match op.eval (env.gets args) with
    | .ok v => .ok (env.set! dst v, t)
    | .error e => .error e
  | .eff dst op args _ _ =>
    match op.eval (env.gets args) o t with
    | .ok (v, t') => .ok (env.setDst dst v, t')
    | .error e => .error e

/-- Run the ops of a block in order. -/
def runBody : List Instr → Env → Oracle → ObjTable → Except Outcome (Env × ObjTable)
  | [], env, _, t => .ok (env, t)
  | i :: is, env, o, t =>
    match i.exec env o t with
    | .ok (env', t') => runBody is env' o t'
    | .error e => .error e

/-- Go on with `k` after a loop's run `r`. -/
@[inline] def afterLoop {E β : Type} (r : Except Outcome (E × ObjTable))
    (k : E → ObjTable → Except Outcome (β × ObjTable)) : Except Outcome (β × ObjTable) :=
  match r with
  | .ok (e, t') => k e t'
  | .error e => .error e

/-- Go on with `k` after a loop's traced run `r`. -/
@[inline] def afterLoopTr {E β : Type} (r : Except Outcome (E × ObjTable) × TraceLog)
    (k : E → ObjTable → TraceLog → Except Outcome (β × ObjTable) × TraceLog) :
    Except Outcome (β × ObjTable) × TraceLog :=
  match r with
  | (.ok (e, t'), l') => k e t' l'
  | (.error e, l') => (.error e, l')

/-- `BoxBody.denote` run with the oracle and the table as arguments. -/
def BoxBody.run (bb : BoxBody) (env : Env) (ks : List (BitVec 64)) (o : Oracle) (t : ObjTable) :
    Except Outcome (Bool × ObjTable) :=
  match runBody bb.ops (bb.bind env ks) o t with
  | .ok (env', t') =>
    match env'[bb.yield]!.getBool with
    | .ok b => .ok (b, t')
    | .error e => .error e
  | .error e => .error e

/-- Run from block `b` in frame `fr`, at most `fuel` blocks, every loop at
most `lf` iterations. A loop iterates by `Sea.loopFromTR`, a tail call
per iteration. -/
def Prog.runBlocks (p : Prog) (lf : Nat) :
    (fuel : Nat) → (fr : Frame) → (b : Nat) → Env → Oracle → ObjTable →
      Except Outcome (fr.R × ObjTable)
  | 0, _, _, _, _, _ => .error .stuck
  | fuel + 1, fr, b, env, o, t =>
    match p.blocks[b]? with
    | none => .error .stuck
    | some blk =>
      match runBody blk.body env o t with
      | .error e => .error e
      | .ok (env, t) =>
        match blk.term with
        | .halt _ => fr.halt o t
        | .unreachable _ => fr.unreachable o t
        | .br d args => p.runBlocks lf fuel fr d (p.enter d args env) o t
        | .condBr c tb ta fb fa =>
          match env[c]! with
          | .bool b =>
            if b then p.runBlocks lf fuel fr tb (p.enter tb ta env) o t
            else p.runBlocks lf fuel fr fb (p.enter fb fa env) o t
          | _ => .error .stuck
        | .loop it ins ss xs es head exits _ _ =>
          match Kinds.ofVals xs (env.gets ins), Kinds.ofVals ss (env.gets it) with
          | .ok x, .ok s0 =>
            afterLoop (Sea.loopFromTR (fun x s o t => p.runBlocks lf fuel (.loop ss es) head
                (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0) o t)
                x lf 0 s0 o t) fun e t' =>
              Exits.elim es (fun j vs =>
                match exits[j]? with
                | some d => p.runBlocks lf fuel fr d (p.enterVals d vs env) o t'
                | none => .error .stuck) e
          | .error e, _ => .error e
          | .ok _, .error e => .error e
        | .next args _ _ => fr.next (env.gets args) o t
        | .exit j args _ => fr.exit j (env.gets args) o t
        | .box dst dims bb _ next =>
          let base := bb.base env
          afterLoop (boxAllOf lf dims env (fun ks o t => bb.run base ks o t) o t) fun v t' =>
            p.runBlocks lf fuel fr next (env.set! dst (.bool v)) o t'

/-- The evaluator with every loop cut after `lf` iterations. -/
def Prog.runAt (p : Prog) (lf : Nat) (o : Oracle) (t : ObjTable) :
    Except Outcome (Unit × ObjTable) :=
  p.runBlocks lf p.blocks.size .top 0 p.env0 o t

/-- The evaluator of a loop-free program (`Prog.denote`). -/
def Prog.run (p : Prog) (o : Oracle) (t : ObjTable) : Except Outcome (Unit × ObjTable) :=
  p.runAt 0 o t

/-! ## The evaluator computes the denotation -/

/-- `k` after `x`, as `Sea`'s bind runs it. -/
@[reducible] def andThen (x : Except Outcome (α × ObjTable)) (k : α → Sea β) (o : Oracle) :
    Except Outcome (β × ObjTable) :=
  match x with
  | .ok (a, t') => k a o t'
  | .error e => .error e

/-- `Sea`'s bind, applied. -/
theorem sea_bind_apply (x : Sea α) (f : α → Sea β) (o : Oracle) (t : ObjTable) :
    (x >>= f) o t = andThen (x o t) f o := by
  rcases h : x o t with e | ⟨a, t'⟩ <;>
    simp [h, andThen, bind, ReaderT.bind, StateT.bind, Except.bind]

theorem Instr.denote_eq {β : Type} (i : Instr) (env : Env) (k : Env → Sea β) (o : Oracle)
    (t : ObjTable) : i.denote env k o t = andThen (i.exec env o t) k o := by
  cases i with
  | pure dst op args _ _ =>
    simp only [Instr.denote, Instr.exec]
    cases op.eval (env.gets args) <;> rfl
  | eff dst op args _ _ =>
    simp only [Instr.denote, Instr.exec, EffOp.denote_eq_bind, sea_bind_apply]
    cases op.eval (env.gets args) o t <;> rfl

/-- The evaluator of a body runs as its denotation. It relates two
interpretations of a body, so it does its own induction on the
instructions. -/
theorem denoteBody_eq {β : Type} (is : List Instr) (env : Env) (k : Env → Sea β) (o : Oracle)
    (t : ObjTable) : denoteBody is env k o t = andThen (runBody is env o t) k o := by
  induction is generalizing env t with
  | nil => rfl
  | cons i is ih =>
    simp only [denoteBody, runBody, Instr.denote_eq]
    split <;> simp_all [andThen]

/-- A function of the continuation passes into `Exits.elim`. -/
theorem Exits.elim_apply {β γ : Type} (f : β → γ) :
    ∀ (es : List (List Kind)) (k : Nat → List Val → β) (e : Exits.T es),
      f (Exits.elim es k e) = Exits.elim es (fun j vs => f (k j vs)) e
  | [], _, e => nomatch e
  | [_], _, _ => rfl
  | _ :: ks' :: es, k, e => by
    cases e with
    | inl a => rfl
    | inr b => exact Exits.elim_apply f (ks' :: es) _ b

theorem Exits.elim_run {β : Type} (es : List (List Kind)) (k : Nat → List Val → Sea β)
    (e : Exits.T es) (o : Oracle) (t : ObjTable) :
    Exits.elim es k e o t = Exits.elim es (fun j vs => k j vs o t) e :=
  Exits.elim_apply (fun m => m o t) es k e

theorem Exits.elim_fst {β : Type} (es : List (List Kind))
    (k : Nat → List Val → Except Outcome (β × ObjTable) × TraceLog) (e : Exits.T es) :
    (Exits.elim es k e).1 = Exits.elim es (fun j vs => (k j vs).1) e :=
  Exits.elim_apply (fun m => m.1) es k e

theorem Exits.elim_congr {β : Type} {k k' : Nat → List Val → β}
    (h : ∀ j vs, k j vs = k' j vs) (es : List (List Kind)) (e : Exits.T es) :
    Exits.elim es k e = Exits.elim es k' e := by
  have : k = k' := funext fun j => funext fun vs => h j vs
  rw [this]

/-- A run that goes on with `R` after `r` is `andThen r D` when `R` is
`D` applied. -/
theorem match_andThen {α β : Type} (r : Except Outcome (α × ObjTable))
    (R : α → ObjTable → Except Outcome (β × ObjTable)) (D : α → Sea β) (o : Oracle)
    (h : ∀ a t, R a t = D a o t) :
    afterLoop r R = andThen r D o := by
  cases r with
  | error e => rfl
  | ok r => obtain ⟨a, t'⟩ := r; exact h a t'

theorem BoxBody.run_eq (bb : BoxBody) (env : Env) :
    (fun ks o t => bb.run env ks o t) = bb.denote env := by
  funext ks o t
  simp only [BoxBody.run, BoxBody.denote, denoteBody_eq, andThen]
  cases runBody bb.ops (bb.bind env ks) o t with
  | error e => rfl
  | ok r =>
    obtain ⟨env', t'⟩ := r
    simp only
    cases env'[bb.yield]!.getBool <;> rfl

/-- The evaluator of the blocks runs as their denotation. It relates two
interpretations of the blocks, so it does its own induction on the
fuel. -/
theorem Prog.runBlocks_eq_denoteBlocks (p : Prog) (lf fuel : Nat) :
    ∀ (fr : Frame) (b : Nat) (env : Env) (o : Oracle) (t : ObjTable),
      p.runBlocks lf fuel fr b env o t = p.denoteBlocks lf fuel fr b env o t := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro fr b env o t
    simp only [runBlocks, denoteBlocks]
    cases p.blocks[b]? with
    | none => rfl
    | some blk =>
      simp only [denoteBody_eq, andThen]
      cases runBody blk.body env o t with
      | error e => rfl
      | ok r =>
        obtain ⟨env', t'⟩ := r
        simp only
        cases blk.term with
        | halt => rfl
        | unreachable => rfl
        | br d args => exact ih ..
        | condBr c tb ta fb fa =>
          simp only
          cases env'[c]! with
          | bool b => cases b <;> simp [ih]
          | _ => rfl
        | loop it ins ss xs es head exits obs =>
          simp only
          cases Kinds.ofVals xs (env'.gets ins) with
          | error e => rfl
          | ok x =>
            cases Kinds.ofVals ss (env'.gets it) with
            | error e => rfl
            | ok s0 =>
              simp only [sea_bind_apply, Sea.loop]
              have hb : (fun x s o t => p.runBlocks lf fuel (.loop ss es) head
                  (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0) o t) =
                  (fun x s => p.denoteBlocks lf fuel (.loop ss es) head
                  (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0)) := by
                funext x s o t; exact ih ..
              rw [hb]
              erw [Sea.loopFromTR_eq]
              apply match_andThen
              intro e t''
              rw [Exits.elim_run]
              apply Exits.elim_congr
              intro j vs
              cases exits[j]? with
              | none => rfl
              | some d => exact ih ..
        | next args _ _ => rfl
        | exit j args _ => rfl
        | box dst dims bb loc next =>
          simp only
          rw [BoxBody.run_eq, sea_bind_apply]
          apply match_andThen
          intro v t''
          exact ih ..

/-- The evaluator computes the denotation, at every loop fuel. -/
theorem Prog.runAt_eq_denoteAt (p : Prog) (lf : Nat) : p.runAt lf = p.denoteAt lf := by
  funext o t
  exact p.runBlocks_eq_denoteBlocks _ _ _ _ _ o t

/-- The evaluator computes the denotation. -/
theorem Prog.run_eq_denote (p : Prog) : p.run = p.denote := by
  funext o t
  exact p.runBlocks_eq_denoteBlocks _ _ _ _ _ o t

/-! ## Loop-free programs -/

/-- A block that does not end in `sea.loop` or `sea.box.all`: the two
terminators whose run depends on the loop fuel. -/
def CBlock.loopFree (b : CBlock) : Bool :=
  match b.term with
  | .loop .. | .box .. => false
  | _ => true

/-- A program without `sea.loop` and `sea.box.all`. -/
def Prog.LoopFree (p : Prog) : Prop := ∀ blk ∈ p.blocks, blk.loopFree = true

/-- A program without loops and boxes does not depend on the loop fuel. It
relates the runs at two loop fuels, so it does its own induction on the
block fuel. -/
theorem Prog.denoteBlocks_loopFree {p : Prog} (h : p.LoopFree) (lf lf' fuel : Nat) :
    ∀ (fr : Frame) (b : Nat) (env : Env),
      p.denoteBlocks lf fuel fr b env = p.denoteBlocks lf' fuel fr b env := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro fr b env
    simp only [denoteBlocks]
    cases hb : p.blocks[b]? with
    | none => rfl
    | some blk =>
      have hlf : blk.loopFree = true := h blk (Array.mem_of_getElem? hb)
      simp only
      congr 1
      funext env'
      cases ht : blk.term with
      | loop => simp [CBlock.loopFree, ht] at hlf
      | box => simp [CBlock.loopFree, ht] at hlf
      | br d args => exact ih ..
      | condBr c tb ta fb fa =>
        simp only
        cases env'[c]! with
        | bool v => cases v <;> simp [ih]
        | _ => rfl
      | _ => rfl

/-- The loop fuel does not change the denotation of a loop-free
program. -/
theorem Prog.denoteAt_loopFree {p : Prog} (h : p.LoopFree) (lf : Nat) :
    p.denoteAt lf = p.denote :=
  p.denoteBlocks_loopFree h lf 0 _ _ _ _

/-! ## The traced evaluator -/

/-- Log the value `v` at `loc`. -/
@[inline] def logValue (l : TraceLog) (t : ObjTable) (loc : String) (v : Val) : TraceLog :=
  { l with values := l.values.push s!"{loc} = {v.render t}" }

/-- The log of a `sea.box.set` body at index `t`, as sea-run's trace
prints it (`execBoxSet` binds the index, then each body op defines its
integer result): the index, then the value of each op. The body is run
on the outer values `caps`; an op that fails (a wrong kind, which a
checked program never has) ends the log. -/
def SetBody.log (b : SetBody) (caps : List Val) (tbl : ObjTable) (t : BitVec 64)
    (l : TraceLog) : TraceLog :=
  let rec go : List SetOp → Array Val → TraceLog → TraceLog
    | [], _, l => l
    | o :: os, env, l =>
      match o.op.eval (o.args.map fun a => env[a]!) with
      | .ok v => go os (env.set! o.dst v) (logValue l tbl o.loc v)
      | .error _ => l
  go b.ops (b.bind caps t) (logValue l tbl b.idxLoc (.bv 64 t))

/-- The log of the body of a `sea.box.set` that has run: its log at each
written cell `t = 0 … cells - 1` (`Sea.boxSetCells`), in order. Every
other op logs nothing here. -/
def EffOp.bodyLog (op : EffOp) (args : List Val) (tbl : ObjTable) (l : TraceLog) : TraceLog :=
  let cells (b : SetBody) (caps : List Val) (n : Val) (a : Nat) : TraceLog :=
    match n.getBv 64 with
    | .ok n => Nat.fold (Sea.boxSetCells n a) (fun t _ l => b.log caps tbl (BitVec.ofNat 64 t) l) l
    | .error _ => l
  match op, args with
  | .boxSet b _, _ :: _ :: n :: caps => cells b caps n 0
  | .kboxSet _ a b, _ :: _ :: n :: caps => cells b caps n a
  | _, _ => l

/-- `Instr.exec` with the trace of `sea-bed-gen --trace` (a `sea.box.set`
logs its body's values at each written cell first, `EffOp.bodyLog`): a
pure op logs its value (unless it is a memory), or is the `at:` location
if it ends the run; an op with an effect is recorded as
the op about to run (`Sea.atOp`) and then logs its value (unless it has
none or it is a memory). -/
def Instr.execTr (i : Instr) (env : Env) (o : Oracle) (t : ObjTable) (l : TraceLog) :
    Except Outcome (Env × ObjTable) × TraceLog :=
  match i with
  | .pure dst op args tr loc =>
    match op.eval (env.gets args) with
    | .ok v => (.ok (env.set! dst v, t), if tr then logValue l t loc v else l)
    -- a pure op that ends the run (`sea.shadow.key`'s refusals) is its `at:`
    | .error e => (.error e, { l with last := loc })
  | .eff dst op args tr loc =>
    let l := { l with last := loc }
    match op.eval (env.gets args) o t with
    | .ok (v, t') =>
      let l := op.bodyLog (env.gets args) t' l
      (.ok (env.setDst dst v, t'), if tr then logValue l t' loc v else l)
    | .error e => (.error e, l)

def runBodyTr : List Instr → Env → Oracle → ObjTable → TraceLog →
    Except Outcome (Env × ObjTable) × TraceLog
  | [], env, _, t, l => (.ok (env, t), l)
  | i :: is, env, o, t, l =>
    match i.execTr env o t l with
    | (.ok (env', t'), l') => runBodyTr is env' o t' l'
    | (.error e, l') => (.error e, l')

/-- Log the arguments of a block on entry, or the values a loop binds to
its head's arguments. -/
def logArgs (env : Env) (t : ObjTable) : List (Nat × String) → TraceLog → TraceLog
  | [], l => l
  | (s, loc) :: rest, l => logArgs env t rest (logValue l t loc env[s]!)

/-- `BoxBody.run` with the trace: the index values are logged (`obs`),
then the body's values. -/
def BoxBody.runTr (bb : BoxBody) (env : Env) (ks : List (BitVec 64)) : SeaTr Bool :=
  fun o t l =>
    let env := bb.bind env ks
    match runBodyTr bb.ops env o t (logArgs env t bb.obs l) with
    | (.ok (env', t'), l') =>
      (match env'[bb.yield]!.getBool with
        | .ok b => .ok (b, t')
        | .error e => .error e, l')
    | (.error e, l') => (.error e, l')

/-- `boxAllOf` with the trace (`SeaTr.boxAll1`, `SeaTr.boxAll2`). -/
def boxAllOfTr (lf : Nat) (dims : List BoxDim) (env : Env) (f : List (BitVec 64) → SeaTr Bool) :
    SeaTr Bool :=
  match dims with
  | [d] =>
    match env[d.ub]!.getBv 64 with
    | .ok ub => SeaTr.boxAll1 lf d.lo d.step ub fun i => f [i]
    | .error e => fun _ _ l => (.error e, l)
  | [d1, d2] =>
    match env[d1.ub]!.getBv 64, env[d2.ub]!.getBv 64 with
    | .ok u1, .ok u2 => SeaTr.boxAll2 lf d1.lo d1.step u1 d2.lo d2.step u2 fun i j => f [i, j]
    | .error e, _ => fun _ _ l => (.error e, l)
    | .ok _, .error e => fun _ _ l => (.error e, l)
  | _ => fun _ _ l => (.error .stuck, l)

/-- `Prog.runBlocks` with the trace. A loop logs the values it binds to
its head's arguments on entry (`Term.loop`'s `obs`) and at each
`sea.loop.next` (`Term.next`'s `obs`, after which the `sea.loop.next` is
the op about to run: a run cut there ends `at:` it). -/
def Prog.runBlocksTr (p : Prog) (lf : Nat) : (fuel : Nat) → (fr : Frame) → (b : Nat) → Env →
    Oracle → ObjTable → TraceLog → Except Outcome (fr.R × ObjTable) × TraceLog
  | 0, _, _, _, _, _, l => (.error .stuck, l)
  | fuel + 1, fr, b, env, o, t, l =>
    match p.blocks[b]? with
    | none => (.error .stuck, l)
    | some blk =>
      match runBodyTr blk.body env o t (logArgs env t blk.observe l) with
      | (.error e, l) => (.error e, l)
      | (.ok (env, t), l) =>
        match blk.term with
        | .halt loc => (fr.halt o t, { l with last := loc })
        | .unreachable loc => (fr.unreachable o t, { l with last := loc })
        | .br d args => p.runBlocksTr lf fuel fr d (p.enter d args env) o t l
        | .condBr c tb ta fb fa =>
          match env[c]! with
          | .bool b =>
            if b then p.runBlocksTr lf fuel fr tb (p.enter tb ta env) o t l
            else p.runBlocksTr lf fuel fr fb (p.enter fb fa env) o t l
          | _ => (.error .stuck, l)
        | .loop it ins ss xs es head exits obs _ =>
          let l := logArgs env t obs l
          match Kinds.ofVals xs (env.gets ins), Kinds.ofVals ss (env.gets it) with
          | .ok x, .ok s0 =>
            afterLoopTr (SeaTr.loopFromTR (fun x s o t l => p.runBlocksTr lf fuel (.loop ss es)
                head (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0) o t l)
                x lf 0 s0 o t l) fun e t' l' =>
              Exits.elim es (fun j vs =>
                match exits[j]? with
                | some d => p.runBlocksTr lf fuel fr d (p.enterVals d vs env) o t' l'
                | none => (.error .stuck, l')) e
          | .error e, _ => (.error e, l)
          | .ok _, .error e => (.error e, l)
        | .next args obs loc =>
          (fr.next (env.gets args) o t, { logArgs env t obs l with last := loc })
        | .exit j args _ => (fr.exit j (env.gets args) o t, l)
        | .box dst dims bb loc next =>
          afterLoopTr (boxAllOfTr lf dims env (bb.runTr (bb.base env)) o t { l with last := loc })
            fun v t' l' =>
              p.runBlocksTr lf fuel fr next (env.set! dst (.bool v)) o t'
                (logValue l' t' loc (.bool v))

/-- The traced run of a program with every loop cut after `lf`
iterations, in the trace monad. -/
def Prog.runTrAt (p : Prog) (lf : Nat) : SeaTr Unit := fun o t l =>
  p.runBlocksTr lf p.blocks.size .top 0 p.env0 o t l

/-- The traced run of a loop-free program. -/
def Prog.runTr (p : Prog) : SeaTr Unit := p.runTrAt 0

/-! ## The trace does not change the run -/

theorem Instr.execTr_fst (i : Instr) (env : Env) (o : Oracle) (t : ObjTable) (l : TraceLog) :
    (i.execTr env o t l).1 = i.exec env o t := by
  cases i <;> simp only [Instr.execTr, Instr.exec] <;> split <;> simp_all

/-- The trace does not change the run of a body. It relates the traced and
the plain run, so it does its own induction on the instructions. -/
theorem runBodyTr_fst (is : List Instr) (env : Env) (o : Oracle) (t : ObjTable)
    (l : TraceLog) : (runBodyTr is env o t l).1 = runBody is env o t := by
  induction is generalizing env t l with
  | nil => rfl
  | cons i is ih =>
    simp only [runBodyTr, runBody]
    have h := i.execTr_fst env o t l
    revert h
    cases i.execTr env o t l with
    | mk r l' =>
      intro h
      simp only at h
      subst h
      cases i.exec env o t with
      | ok r => obtain ⟨env', t'⟩ := r; exact ih ..
      | error e => rfl

theorem afterLoopTr_fst {E β : Type} (r : Except Outcome (E × ObjTable) × TraceLog)
    (r' : Except Outcome (E × ObjTable))
    (k : E → ObjTable → TraceLog → Except Outcome (β × ObjTable) × TraceLog)
    (k' : E → ObjTable → Except Outcome (β × ObjTable)) (hr : r.1 = r')
    (hk : ∀ e t l, (k e t l).1 = k' e t) : (afterLoopTr r k).1 = afterLoop r' k' := by
  obtain ⟨r, l⟩ := r
  simp only at hr
  subst hr
  cases r with
  | error e => rfl
  | ok r => obtain ⟨e, t⟩ := r; exact hk e t l

theorem BoxBody.runTr_fst (bb : BoxBody) (env : Env) (ks : List (BitVec 64)) (o : Oracle)
    (t : ObjTable) (l : TraceLog) : (bb.runTr env ks o t l).1 = bb.run env ks o t := by
  simp only [BoxBody.runTr, BoxBody.run]
  have h := runBodyTr_fst bb.ops (bb.bind env ks) o t (logArgs (bb.bind env ks) t bb.obs l)
  revert h
  cases runBodyTr bb.ops (bb.bind env ks) o t (logArgs (bb.bind env ks) t bb.obs l) with
  | mk r l' =>
    intro h
    simp only at h
    subst h
    cases runBody bb.ops (bb.bind env ks) o t with
    | error e => rfl
    | ok r => obtain ⟨env', t'⟩ := r; rfl

theorem boxAllOfTr_fst (lf : Nat) (dims : List BoxDim) (env : Env)
    (f : List (BitVec 64) → SeaTr Bool) (g : List (BitVec 64) → Sea Bool)
    (h : ∀ ks o t l, (f ks o t l).1 = g ks o t) (o : Oracle) (t : ObjTable) (l : TraceLog) :
    (boxAllOfTr lf dims env f o t l).1 = boxAllOf lf dims env g o t := by
  match dims with
  | [d] =>
    show ((match env[d.ub]!.getBv 64 with
      | .ok ub => SeaTr.boxAll1 lf d.lo d.step ub fun i => f [i]
      | .error e => fun _ _ l => (.error e, l)) o t l).1 = (match env[d.ub]!.getBv 64 with
      | .ok ub => Sea.boxAll1 lf d.lo d.step ub fun i => g [i]
      | .error e => fun _ _ => .error e) o t
    cases env[d.ub]!.getBv 64 with
    | error e => rfl
    | ok ub =>
      simp only [SeaTr.boxAll1, Sea.boxAll1, ← Sea.boxFromTR_eq]
      exact SeaTr.boxFromTR_fst _ _ (fun k => h _) _ _ _ _ _ _ _
  | [d1, d2] =>
    show ((match env[d1.ub]!.getBv 64, env[d2.ub]!.getBv 64 with
      | .ok u1, .ok u2 => SeaTr.boxAll2 lf d1.lo d1.step u1 d2.lo d2.step u2 fun i j => f [i, j]
      | .error e, _ => fun _ _ l => (.error e, l)
      | .ok _, .error e => fun _ _ l => (.error e, l)) o t l).1 =
      (match env[d1.ub]!.getBv 64, env[d2.ub]!.getBv 64 with
      | .ok u1, .ok u2 => Sea.boxAll2 lf d1.lo d1.step u1 d2.lo d2.step u2 fun i j => g [i, j]
      | .error e, _ => fun _ _ => .error e
      | .ok _, .error e => fun _ _ => .error e) o t
    cases env[d1.ub]!.getBv 64 with
    | error e => rfl
    | ok u1 =>
      cases env[d2.ub]!.getBv 64 with
      | error e => rfl
      | ok u2 =>
        simp only [SeaTr.boxAll2, Sea.boxAll2, ← Sea.boxFromTR_eq]
        exact SeaTr.boxFromTR_fst _ _ (fun k => h _) _ _ _ _ _ _ _
  | [] => rfl
  | _ :: _ :: _ :: _ => rfl

/-- The trace does not change the run of the blocks. It relates the traced
and the plain run, so it does its own induction on the fuel. -/
theorem Prog.runBlocksTr_fst (p : Prog) (lf fuel : Nat) :
    ∀ (fr : Frame) (b : Nat) (env : Env) (o : Oracle) (t : ObjTable) (l : TraceLog),
      (p.runBlocksTr lf fuel fr b env o t l).1 = p.runBlocks lf fuel fr b env o t := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro fr b env o t l
    simp only [runBlocksTr, runBlocks]
    cases p.blocks[b]? with
    | none => rfl
    | some blk =>
      simp only
      have h := runBodyTr_fst blk.body env o t (logArgs env t blk.observe l)
      revert h
      cases runBodyTr blk.body env o t (logArgs env t blk.observe l) with
      | mk r l' =>
        intro h
        simp only at h
        subst h
        cases runBody blk.body env o t with
        | error e => rfl
        | ok r =>
          obtain ⟨env', t'⟩ := r
          simp only
          cases blk.term with
          | halt => rfl
          | unreachable => rfl
          | br d args => exact ih ..
          | condBr c tb ta fb fa =>
            simp only
            cases env'[c]! with
            | bool b => cases b <;> simp [ih]
            | _ => rfl
          | loop it ins ss xs es head exits obs =>
            simp only
            cases Kinds.ofVals xs (env'.gets ins) with
            | error e => rfl
            | ok x =>
              cases Kinds.ofVals ss (env'.gets it) with
              | error e => rfl
              | ok s0 =>
                simp only
                have hl := SeaTr.loopFromTR_fst
                  (fun x s o t l => p.runBlocksTr lf fuel (.loop ss es) head
                    (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0) o t l)
                  (fun x s o t => p.runBlocks lf fuel (.loop ss es) head
                    (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0) o t)
                  (fun x s o t l => ih ..) x lf 0 s0 o t' (logArgs env' t' obs l')
                apply afterLoopTr_fst _ _ _ _ hl
                intro e t'' l''
                rw [Exits.elim_fst]
                apply Exits.elim_congr
                intro j vs
                cases exits[j]? with
                | none => rfl
                | some d => exact ih ..
          | next args _ _ => rfl
          | exit j args _ => rfl
          | box dst dims bb loc next =>
            simp only
            apply afterLoopTr_fst _ _ _ _
              (boxAllOfTr_fst lf dims env' _ (fun ks o t => bb.run (bb.base env') ks o t)
                (fun ks o t l => bb.runTr_fst (bb.base env') ks o t l) o t' _)
            intro v t'' l''
            exact ih ..

/-- The traced run has the outcome of the denotation, at every loop
fuel: the trace only observes. -/
theorem Prog.runTrAt_fst (p : Prog) (lf : Nat) (o : Oracle) (t : ObjTable) (l : TraceLog) :
    (p.runTrAt lf o t l).1 = p.denoteAt lf o t := by
  rw [← p.runAt_eq_denoteAt]
  exact p.runBlocksTr_fst _ _ _ _ _ o t l

/-- The traced run has the outcome of the denotation: the trace only
observes. -/
theorem Prog.runTr_fst (p : Prog) (o : Oracle) (t : ObjTable) (l : TraceLog) :
    (p.runTr o t l).1 = p.denote o t :=
  p.runTrAt_fst 0 o t l

end SeaBed.Deep
