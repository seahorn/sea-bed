-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Core

/-!
# The denotation of a resolved program, and its evaluator

`Prog.denote p : Sea Unit` is the meaning of a program in the shallow
embedding. It is defined by desugaring: every op is the shallow op the
generator writes for it (`PureOp.eval`, `EffOp.denote`), the environment
of SSA values is an array of slots, a block runs its ops in order, and
its terminator continues with a successor. Written in continuation
style, the denotation of a program unfolds to the generated program's
own terms, so that `p.denote = bb0` holds by `rfl` for a generated
`bb0` (`SeaBed.Examples.Deep`).

`Prog.run` is the evaluator: the same run written as loops, with the
oracle and the object table as explicit arguments and the monad's bind
unfolded by hand, so that every recursive call is a tail call and the
compiled code does not grow the stack with the length of a run.
`Prog.run_eq_denote` proves that the two are the same function, for
every program. `Prog.runTr` is the evaluator with a value trace in the
format of `sea-bed-gen --trace`; `Prog.runTr_fst` proves that the trace
does not change the run.

## Blocks

Programs have no loops (the checker rejects a cycle), so a run visits at
most as many blocks as the program has. The block functions recurse on
that count as fuel: each branch uses one unit, and running out is
`stuck`, which a checked program never reaches; so is a branch to a
block index the program does not have. The recursion is
structural, so the kernel can unfold a denotation, and the values a
block uses from the blocks that dominate it are simply in the
environment, where the generator passes them as parameters.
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

/-- The empty environment of a program. -/
def Prog.env0 (p : Prog) : Env := Array.replicate p.slots default

/-! ## The denotation -/

/-- One op, then the continuation `k` with the environment it leaves. -/
def Instr.denote (i : Instr) (env : Env) (k : Env → Sea Unit) : Sea Unit :=
  match i with
  | .pure dst op args _ _ =>
    match op.eval (env.gets args) with
    | .ok v => k (env.set! dst v)
    | .error e => fun _ _ => .error e
  | .eff dst op args _ _ => op.denote (env.gets args) fun v => k (env.setDst dst v)

/-- The ops of a block in order, then `k`. -/
def denoteBody : List Instr → Env → (Env → Sea Unit) → Sea Unit
  | [], env, k => k env
  | i :: is, env, k => i.denote env fun env => denoteBody is env k

/-- From block `b`, at most `fuel` blocks. -/
def Prog.denoteBlocks (p : Prog) : (fuel : Nat) → (b : Nat) → Env → Sea Unit
  | 0, _, _ => fun _ _ => .error .stuck
  | fuel + 1, b, env =>
    match p.blocks[b]? with
    | none => fun _ _ => .error .stuck
    | some blk =>
      denoteBody blk.body env fun env =>
        match blk.term with
        | .halt _ => pure ()
        | .unreachable _ => Sea.unreachable
        | .br d args => p.denoteBlocks fuel d (p.enter d args env)
        | .condBr c tb ta fb fa =>
          match env[c]! with
          | .bool b =>
            if b then p.denoteBlocks fuel tb (p.enter tb ta env)
            else p.denoteBlocks fuel fb (p.enter fb fa env)
          | _ => fun _ _ => .error .stuck

/-- The denotation of a program: its run from the entry block. -/
def Prog.denote (p : Prog) : Sea Unit := p.denoteBlocks p.blocks.size 0 p.env0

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

/-- Run from block `b`, at most `fuel` blocks. -/
def Prog.runBlocks (p : Prog) :
    (fuel : Nat) → (b : Nat) → Env → Oracle → ObjTable → Except Outcome (Unit × ObjTable)
  | 0, _, _, _, _ => .error .stuck
  | fuel + 1, b, env, o, t =>
    match p.blocks[b]? with
    | none => .error .stuck
    | some blk =>
      match runBody blk.body env o t with
      | .error e => .error e
      | .ok (env, t) =>
        match blk.term with
        | .halt _ => .ok ((), t)
        | .unreachable _ => Sea.unreachable o t
        | .br d args => p.runBlocks fuel d (p.enter d args env) o t
        | .condBr c tb ta fb fa =>
          match env[c]! with
          | .bool b =>
            if b then p.runBlocks fuel tb (p.enter tb ta env) o t
            else p.runBlocks fuel fb (p.enter fb fa env) o t
          | _ => .error .stuck

/-- The evaluator: the run of a program from the entry block. -/
def Prog.run (p : Prog) (o : Oracle) (t : ObjTable) : Except Outcome (Unit × ObjTable) :=
  p.runBlocks p.blocks.size 0 p.env0 o t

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

theorem Instr.denote_eq (i : Instr) (env : Env) (k : Env → Sea Unit) (o : Oracle)
    (t : ObjTable) : i.denote env k o t = andThen (i.exec env o t) k o := by
  cases i with
  | pure dst op args _ _ =>
    simp only [Instr.denote, Instr.exec]
    cases op.eval (env.gets args) <;> rfl
  | eff dst op args _ _ =>
    simp only [Instr.denote, Instr.exec, EffOp.denote_eq_bind, sea_bind_apply]
    cases op.eval (env.gets args) o t <;> rfl

theorem denoteBody_eq (is : List Instr) (env : Env) (k : Env → Sea Unit) (o : Oracle)
    (t : ObjTable) : denoteBody is env k o t = andThen (runBody is env o t) k o := by
  induction is generalizing env t with
  | nil => rfl
  | cons i is ih =>
    simp only [denoteBody, runBody, Instr.denote_eq]
    split <;> simp_all [andThen]

theorem Prog.runBlocks_eq_denoteBlocks (p : Prog) (fuel b : Nat) (env : Env) (o : Oracle)
    (t : ObjTable) : p.runBlocks fuel b env o t = p.denoteBlocks fuel b env o t := by
  induction fuel generalizing b env t with
  | zero => rfl
  | succ fuel ih =>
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

/-- The evaluator computes the denotation. -/
theorem Prog.run_eq_denote (p : Prog) : p.run = p.denote := by
  funext o t
  exact p.runBlocks_eq_denoteBlocks _ _ _ o t

/-! ## The traced evaluator -/

/-- Log the value `v` at `loc`. -/
@[inline] def logValue (l : TraceLog) (t : ObjTable) (loc : String) (v : Val) : TraceLog :=
  { l with values := l.values.push s!"{loc} = {v.render t}" }

/-- `Instr.exec` with the trace of `sea-bed-gen --trace`: a pure op logs
its value (unless it is a memory); an op with an effect is recorded as
the op about to run (`Sea.atOp`) and then logs its value (unless it has
none or it is a memory). -/
def Instr.execTr (i : Instr) (env : Env) (o : Oracle) (t : ObjTable) (l : TraceLog) :
    Except Outcome (Env × ObjTable) × TraceLog :=
  match i with
  | .pure dst op args tr loc =>
    match op.eval (env.gets args) with
    | .ok v => (.ok (env.set! dst v, t), if tr then logValue l t loc v else l)
    | .error e => (.error e, l)
  | .eff dst op args tr loc =>
    let l := { l with last := loc }
    match op.eval (env.gets args) o t with
    | .ok (v, t') => (.ok (env.setDst dst v, t'), if tr then logValue l t' loc v else l)
    | .error e => (.error e, l)

def runBodyTr : List Instr → Env → Oracle → ObjTable → TraceLog →
    Except Outcome (Env × ObjTable) × TraceLog
  | [], env, _, t, l => (.ok (env, t), l)
  | i :: is, env, o, t, l =>
    match i.execTr env o t l with
    | (.ok (env', t'), l') => runBodyTr is env' o t' l'
    | (.error e, l') => (.error e, l')

/-- Log the arguments of a block on entry. -/
def logArgs (env : Env) (t : ObjTable) : List (Nat × String) → TraceLog → TraceLog
  | [], l => l
  | (s, loc) :: rest, l => logArgs env t rest (logValue l t loc env[s]!)

def Prog.runBlocksTr (p : Prog) : (fuel : Nat) → (b : Nat) → Env → Oracle → ObjTable →
    TraceLog → Except Outcome (Unit × ObjTable) × TraceLog
  | 0, _, _, _, _, l => (.error .stuck, l)
  | fuel + 1, b, env, o, t, l =>
    match p.blocks[b]? with
    | none => (.error .stuck, l)
    | some blk =>
      match runBodyTr blk.body env o t (logArgs env t blk.observe l) with
      | (.error e, l) => (.error e, l)
      | (.ok (env, t), l) =>
        match blk.term with
        | .halt loc => (.ok ((), t), { l with last := loc })
        | .unreachable loc => (Sea.unreachable o t, { l with last := loc })
        | .br d args => p.runBlocksTr fuel d (p.enter d args env) o t l
        | .condBr c tb ta fb fa =>
          match env[c]! with
          | .bool b =>
            if b then p.runBlocksTr fuel tb (p.enter tb ta env) o t l
            else p.runBlocksTr fuel fb (p.enter fb fa env) o t l
          | _ => (.error .stuck, l)

/-- The traced run of a program, in the trace monad. -/
def Prog.runTr (p : Prog) : SeaTr Unit := fun o t l =>
  p.runBlocksTr p.blocks.size 0 p.env0 o t l

/-! ## The trace does not change the run -/

theorem Instr.execTr_fst (i : Instr) (env : Env) (o : Oracle) (t : ObjTable) (l : TraceLog) :
    (i.execTr env o t l).1 = i.exec env o t := by
  cases i <;> simp only [Instr.execTr, Instr.exec] <;> split <;> simp_all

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

theorem Prog.runBlocksTr_fst (p : Prog) (fuel b : Nat) (env : Env) (o : Oracle)
    (t : ObjTable) (l : TraceLog) :
    (p.runBlocksTr fuel b env o t l).1 = p.runBlocks fuel b env o t := by
  induction fuel generalizing b env t l with
  | zero => rfl
  | succ fuel ih =>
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
          split
          · rfl
          · rfl
          · exact ih ..
          · split
            · split <;> exact ih ..
            · rfl

/-- The traced run has the outcome of the denotation: the trace only
observes. -/
theorem Prog.runTr_fst (p : Prog) (o : Oracle) (t : ObjTable) (l : TraceLog) :
    (p.runTr o t l).1 = p.denote o t := by
  rw [← p.run_eq_denote]
  exact p.runBlocksTr_fst _ _ _ o t l

end SeaBed.Deep
