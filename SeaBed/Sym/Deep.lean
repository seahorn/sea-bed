-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Denote
import SeaBed.Sym.Passive

/-!
# Direct deep-embedding symbolic execution rules

Defines `SafePost`, `SafeAt`, `SafeBody`, `Rd`, `EnvSize`, `FrameExcept`,
instruction/terminator step lemmas for `Prog.denoteBlocks` / `denoteBody`,
and the inductive loop rule `SafePost.loop_bind`.
-/

namespace SeaBed.Sym.Deep

open SeaBed SeaBed.Deep

/-- Postcondition safety of a shallow computation `x : Sea α` starting at `(o, t)`:
any normal return satisfies `Q a t'`, and any error is `.blocked`. The
instance of `Sea.Holds` whose outcome condition is `e = .blocked`
(`safePost_iff_holds`). A definition, not an abbreviation: the tactics of
`SeaBed.Sym.DeepTactic` stop at it when they unfold a goal. -/
def SafePost {α : Type} (x : Sea α) (Q : α → ObjTable → Prop) (o : Oracle) (t : ObjTable) :
    Prop :=
  Sea.Holds x Q (fun e => e = .blocked) o t

/-- `SafePost` is `Sea.Holds` with the outcome condition "is blocked". -/
theorem safePost_iff_holds {α : Type} {x : Sea α} {Q : α → ObjTable → Prop} {o : Oracle}
    {t : ObjTable} : SafePost x Q o t ↔ Sea.Holds x Q (fun e => e = .blocked) o t := Iff.rfl

/-- `SafePost` specialized to `p.denoteBlocks lf fuel fr b env`. -/
abbrev SafeAt (p : Prog) (lf fuel : Nat) (fr : Frame) (b : Nat) (env : Env)
    (Q : fr.R → ObjTable → Prop) (o : Oracle) (t : ObjTable) : Prop :=
  SafePost (p.denoteBlocks lf fuel fr b env) Q o t

/-- `SafePost` specialized to `denoteBody is env k`. -/
abbrev SafeBody {β : Type} (is : List Instr) (env : Env) (k : Env → Sea β)
    (Q : β → ObjTable → Prop) (o : Oracle) (t : ObjTable) : Prop :=
  SafePost (denoteBody is env k) Q o t

/-- Slot `i` in `env` holds `v`. -/
def Rd (env : Env) (i : Nat) (v : Val) : Prop := env[i]! = v

theorem Rd.eq {env : Env} {i : Nat} {v : Val} (h : Rd env i v) : env[i]! = v := h

/-- Environment length invariant `env.size = n`. -/
def EnvSize (env : Env) (n : Nat) : Prop := env.size = n

/-- Environment `env'` agrees with `env` everywhere except possibly slot `dst`. -/
def FrameExcept (dst : Nat) (env' env : Env) : Prop :=
  env'.size = env.size ∧ ∀ i, i ≠ dst → env'[i]! = env[i]!

theorem safe_of_safeAt_entry (p : Prog) (lf : Nat)
    (h : ∀ o t, SafeAt p lf p.blocks.size .top 0 p.env0 (fun _ _ => True) o t) :
    Sea.Safe (p.denoteAt lf) := by
  rw [Sea.safe_iff_run]
  intro o t e he
  have he' : (p.denoteBlocks lf p.blocks.size .top 0 p.env0).run' o t = .error e := he
  exact (h o t).error he'

theorem safe_denote_of_entry (p : Prog)
    (h : ∀ o t, SafeAt p 0 p.blocks.size .top 0 p.env0 (fun _ _ => True) o t) :
    Sea.Safe p.denote :=
  safe_of_safeAt_entry p 0 h

theorem env0_size (p : Prog) : EnvSize p.env0 p.slots := by
  simp [EnvSize, Prog.env0]

theorem env0_size_eq (p : Prog) {S : Nat} (h : p.slots = S) : EnvSize p.env0 S := by
  rw [← h]
  exact env0_size p

theorem Rd.frame_ne {dst : Nat} {env' env : Env} {a : Nat} {v : Val}
    (hfr : FrameExcept dst env' env) (hne : (a == dst) = false) (hrd : Rd env a v) :
    Rd env' a v := by
  have ha : a ≠ dst := by simp_all
  rw [Rd, hfr.2 a ha]
  exact hrd

theorem Rd.unique {env : Env} {i : Nat} {v₁ v₂ : Val}
    (h₁ : Rd env i v₁) (h₂ : Rd env i v₂) : v₁ = v₂ :=
  h₁.eq.symm.trans h₂.eq

theorem Rd.of_eq_source {env env' : Env} {a q : Nat} {v₁ v₂ : Val}
    (h₁ : Rd env a v₁) (h₂ : Rd env a v₂) (hq : Rd env' q v₁) :
    Rd env' q v₂ :=
  (Rd.unique h₁ h₂) ▸ hq

theorem SafePost.rw_prog {α : Type} {x y : Sea α} (h : x = y) {Q : α → ObjTable → Prop}
    {o : Oracle} {t : ObjTable} (hy : SafePost y Q o t) :
    SafePost x Q o t :=
  h ▸ hy

theorem SafePost.pure_intro {α : Type} (a : α) (Q : α → ObjTable → Prop) (o : Oracle)
    (t : ObjTable) (h : Q a t) :
    SafePost (pure a) Q o t :=
  h

theorem SafePost.bind_eq {α β : Type} (x : Sea α) (k : α → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) :
    SafePost (x >>= k) Q o t ↔
      match x.run' o t with
      | .ok (a, t') => SafePost (k a) Q o t'
      | .error e => e = .blocked := by
  rw [SafePost, Sea.holds_bind]
  unfold Sea.Holds
  cases x.run' o t with
  | error e => rfl
  | ok p => rfl

theorem SafeAt.rw_fuel {p : Prog} {lf fuel₁ fuel₂ : Nat} {fr : Frame} {b : Nat} {env : Env}
    {Q : fr.R → ObjTable → Prop} {o : Oracle} {t : ObjTable}
    (hf : fuel₁ = fuel₂)
    (h : SafeAt p lf fuel₂ fr b env Q o t) :
    SafeAt p lf fuel₁ fr b env Q o t :=
  hf ▸ h

theorem SafeAt.rw_env {p : Prog} {lf fuel : Nat} {fr : Frame} {b : Nat} {env₁ env₂ : Env}
    {Q : fr.R → ObjTable → Prop} {o : Oracle} {t : ObjTable}
    (he : env₁ = env₂)
    (h : SafeAt p lf fuel fr b env₂ Q o t) :
    SafeAt p lf fuel fr b env₁ Q o t :=
  he ▸ h

private theorem blt_lt {a S : Nat} (h : Nat.blt a S = true) : a < S := by
  simpa using h

theorem SafeAt.step_succ (p : Prog) (lf fuel : Nat) (fr : Frame) (b : Nat) (blk : CBlock)
    (env : Env) (Q : fr.R → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hb : p.blocks[b]? = some blk)
    (h : SafeBody blk.body env (fun env' =>
      match blk.term with
      | .halt _ => fr.halt
      | .unreachable _ => fr.unreachable
      | .br d args => p.denoteBlocks lf fuel fr d (p.enter d args env')
      | .condBr c tb ta fb fa =>
        match env'[c]! with
        | .bool condB =>
          if condB then p.denoteBlocks lf fuel fr tb (p.enter tb ta env')
          else p.denoteBlocks lf fuel fr fb (p.enter fb fa env')
        | _ => fun _ _ => .error .stuck
      | .loop it ins ss xs es head exits _ _ =>
        match Kinds.ofVals xs (env'.gets ins), Kinds.ofVals ss (env'.gets it) with
        | .ok x, .ok s0 => do
          let e ← Sea.loop lf (fun x s => p.denoteBlocks lf fuel (.loop ss es) head
            (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0)) x s0
          Exits.elim es (fun j vs =>
            match exits[j]? with
            | some d => p.denoteBlocks lf fuel fr d (p.enterVals d vs env')
            | none => fun _ _ => .error .stuck) e
        | .error e, _ => fun _ _ => .error e
        | .ok _, .error e => fun _ _ => .error e
      | .next args _ _ => fr.next (env'.gets args)
      | .exit j args _ => fr.exit j (env'.gets args)
      | .box dst dims bb _ next =>
        boxAllOf lf dims env' (bb.denote (bb.base env')) >>= fun v =>
          p.denoteBlocks lf fuel fr next (env'.set! dst (.bool v))) Q o t) :
    SafeAt p lf (fuel + 1) fr b env Q o t := by
  simp only [SafeAt, SafeBody, Prog.denoteBlocks, hb] at h ⊢
  exact h

theorem SafeAt.step_pos (p : Prog) (lf fuel : Nat) (fr : Frame) (b : Nat)
    (env : Env) (Q : fr.R → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hf : 0 < fuel)
    (h : SafeAt p lf ((fuel - 1) + 1) fr b env Q o t) :
    SafeAt p lf fuel fr b env Q o t := by
  have heq : (fuel - 1) + 1 = fuel := Nat.succ_pred_eq_of_pos hf
  rwa [heq] at h

@[inline] def condBrCont (p : Prog) (lf fuel : Nat) (fr : Frame)
    (c tb : Nat) (ta : List Nat) (fb : Nat) (fa : List Nat) (env : Env) : Sea fr.R :=
  match env[c]! with
  | .bool condB =>
    if condB then p.denoteBlocks lf fuel fr tb (p.enter tb ta env)
    else p.denoteBlocks lf fuel fr fb (p.enter fb fa env)
  | _ => fun _ _ => .error .stuck

@[inline] def loopCont (p : Prog) (lf fuel : Nat) (fr : Frame)
    (it ins : List Nat) (ss xs : List Kind) (es : List (List Kind))
    (head : Nat) (exits : List Nat) (env : Env) : Sea fr.R :=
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

theorem SafeAt.step_blk_halt (p : Prog) (lf fuel : Nat) (fr : Frame) (b : Nat) (blk : CBlock)
    (is : List Instr) (loc : String) (env : Env) (Q : fr.R → ObjTable → Prop)
    (o : Oracle) (t : ObjTable)
    (hb : p.blocks[b]? = some blk) (his : blk.body = is) (hterm : blk.term = .halt loc)
    (h : SafeBody is env (fun _ => fr.halt) Q o t) :
    SafeAt p lf (fuel + 1) fr b env Q o t := by
  simp only [SafeAt, SafeBody, Prog.denoteBlocks, hb, his, hterm] at h ⊢
  exact h

theorem SafeAt.step_blk_unreachable (p : Prog) (lf fuel : Nat) (fr : Frame) (b : Nat) (blk : CBlock)
    (is : List Instr) (loc : String) (env : Env) (Q : fr.R → ObjTable → Prop)
    (o : Oracle) (t : ObjTable)
    (hb : p.blocks[b]? = some blk) (his : blk.body = is) (hterm : blk.term = .unreachable loc)
    (h : SafeBody is env (fun _ => fr.unreachable) Q o t) :
    SafeAt p lf (fuel + 1) fr b env Q o t := by
  simp only [SafeAt, SafeBody, Prog.denoteBlocks, hb, his, hterm] at h ⊢
  exact h

theorem SafeAt.step_blk_br (p : Prog) (lf fuel : Nat) (fr : Frame) (b : Nat) (blk : CBlock)
    (is : List Instr) (d : Nat) (args : List Nat) (env : Env) (Q : fr.R → ObjTable → Prop)
    (o : Oracle) (t : ObjTable)
    (hb : p.blocks[b]? = some blk) (his : blk.body = is) (hterm : blk.term = .br d args)
    (h : SafeBody is env (fun env' => p.denoteBlocks lf fuel fr d (p.enter d args env')) Q o t) :
    SafeAt p lf (fuel + 1) fr b env Q o t := by
  simp only [SafeAt, SafeBody, Prog.denoteBlocks, hb, his, hterm] at h ⊢
  exact h

theorem SafeAt.step_blk_condBr (p : Prog) (lf fuel : Nat) (fr : Frame) (b : Nat) (blk : CBlock)
    (is : List Instr) (c tb : Nat) (ta : List Nat) (fb : Nat) (fa : List Nat)
    (env : Env) (Q : fr.R → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hb : p.blocks[b]? = some blk) (his : blk.body = is)
    (hterm : blk.term = .condBr c tb ta fb fa)
    (h : SafeBody is env (fun env' => condBrCont p lf fuel fr c tb ta fb fa env') Q o t) :
    SafeAt p lf (fuel + 1) fr b env Q o t := by
  simp only [SafeAt, SafeBody, Prog.denoteBlocks, hb, his, hterm, condBrCont] at h ⊢
  exact h

theorem SafeAt.step_blk_loop (p : Prog) (lf fuel : Nat) (fr : Frame) (b : Nat) (blk : CBlock)
    (is : List Instr) (it ins : List Nat) (ss xs : List Kind) (es : List (List Kind))
    (head : Nat) (exits : List Nat) (obs : List (Nat × String)) (summary : Option LoopSum)
    (env : Env) (Q : fr.R → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hb : p.blocks[b]? = some blk) (his : blk.body = is)
    (hterm : blk.term = .loop it ins ss xs es head exits obs summary)
    (h : SafeBody is env (fun env' => loopCont p lf fuel fr it ins ss xs es head exits env') Q o t) :
    SafeAt p lf (fuel + 1) fr b env Q o t := by
  simp only [SafeAt, SafeBody, Prog.denoteBlocks, hb, his, hterm, loopCont] at h ⊢
  exact h

theorem SafeAt.step_blk_next (p : Prog) (lf fuel : Nat) (fr : Frame) (b : Nat) (blk : CBlock)
    (is : List Instr) (args : List Nat) (obs : List (Nat × String)) (loc : String)
    (env : Env) (Q : fr.R → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hb : p.blocks[b]? = some blk) (his : blk.body = is) (hterm : blk.term = .next args obs loc)
    (h : SafeBody is env (fun env' => fr.next (env'.gets args)) Q o t) :
    SafeAt p lf (fuel + 1) fr b env Q o t := by
  simp only [SafeAt, SafeBody, Prog.denoteBlocks, hb, his, hterm] at h ⊢
  exact h

theorem SafeAt.step_blk_exit (p : Prog) (lf fuel : Nat) (fr : Frame) (b : Nat) (blk : CBlock)
    (is : List Instr) (j : Nat) (args : List Nat) (loc : String)
    (env : Env) (Q : fr.R → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hb : p.blocks[b]? = some blk) (his : blk.body = is) (hterm : blk.term = .exit j args loc)
    (h : SafeBody is env (fun env' => fr.exit j (env'.gets args)) Q o t) :
    SafeAt p lf (fuel + 1) fr b env Q o t := by
  simp only [SafeAt, SafeBody, Prog.denoteBlocks, hb, his, hterm] at h ⊢
  exact h

theorem SafeAt.step_succ_of_le (p : Prog) (lf fuel : Nat) (fr : Frame) (b : Nat)
    (env : Env) (Q : fr.R → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hf : 1 ≤ fuel)
    (h : ∀ fuel', fuel' + 1 = fuel → SafeAt p lf (fuel' + 1) fr b env Q o t) :
    SafeAt p lf fuel fr b env Q o t := by
  have h' := h (fuel - 1) (Nat.sub_add_cancel hf)
  rwa [Nat.sub_add_cancel hf] at h'

theorem SafeBody.nil {β : Type} (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (h : SafePost (k env) Q o t) :
    SafeBody [] env k Q o t :=
  h

theorem envSet_step {dst S : Nat} {v : Val} {env : Env}
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true) :
    EnvSize (env.set! dst v) S ∧ Rd (env.set! dst v) dst v ∧ FrameExcept dst (env.set! dst v) env := by
  have hd : dst < env.size := by rw [hsz]; exact blt_lt hlt
  refine ⟨by simp only [EnvSize, Array.set!, Array.size_setIfInBounds]; exact hsz,
          by simp [Rd, Array.set!, Array.getElem_setIfInBounds_self, hd],
          ⟨by simp [Array.set!, Array.size_setIfInBounds], ?_⟩⟩
  intro i hi
  simp only [Array.set!, Array.setIfInBounds, hd, ↓reduceDIte, Array.getElem!_eq_getD,
    Array.getD, Array.size_set]
  split
  · simp [Array.getElem_set, Ne.symm hi]
  · rfl

private theorem SafeBody.bind_dst {β : Type} (dst S : Nat) (v : Val) (env : Env)
    (is : List Instr) (k : Env → Sea β) (Q : β → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ env', EnvSize env' S → Rd env' dst v → FrameExcept dst env' env →
      SafeBody is env' k Q o t) :
    SafeBody is (env.set! dst v) k Q o t := by
  obtain ⟨hsz', hrd', hfr'⟩ := envSet_step hsz hlt
  exact hcont (env.set! dst v) hsz' hrd' hfr'

/-! ## Pure instruction step lemmas -/

section PureSteps

theorem SafeBody.pure_val {β T : Type} (wrap : T → Val) (dst S : Nat)
    (op : PureOp) (args : List Nat) (tr : Bool) (loc : String) (is : List Instr)
    (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (res : T) (heval : op.eval (env.gets args) = .ok (wrap res))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ (v : T), v = res → ∀ env', EnvSize env' S → Rd env' dst (wrap v) →
      FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst op args tr loc :: is) env k Q o t := by
  simp only [SafeBody, denoteBody, Instr.denote, heval]
  exact SafeBody.bind_dst dst S (wrap res) env is k Q o t hsz hlt
    (fun env' hsz' hrd' hfr' => hcont res rfl env' hsz' hrd' hfr')

theorem step_const_bv {β : Type} (dst S w : Nat) (x : BitVec w) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec w, v = x → ∀ env', EnvSize env' S → Rd env' dst (.bv w v) →
      FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.const (.bv w x)) [] tr loc :: is) env k Q o t :=
  SafeBody.pure_val (Val.bv w) dst S (.const (.bv w x)) [] tr loc is env k Q o t x rfl hsz hlt hcont

theorem step_const_bool {β : Type} (dst S : Nat) (b : Bool) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Bool, v = b → ∀ env', EnvSize env' S → Rd env' dst (.bool v) →
      FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.const (.bool b)) [] tr loc :: is) env k Q o t :=
  SafeBody.pure_val Val.bool dst S (.const (.bool b)) [] tr loc is env k Q o t b rfl hsz hlt hcont

theorem step_bin {β : Type} (dst S : Nat) (kk : BinK) (w a b : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x y z : BitVec w) (hz : kk.eval x y = z)
    (ha : Rd env a (.bv w x)) (hb : Rd env b (.bv w y))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec w, v = z → ∀ env', EnvSize env' S → Rd env' dst (.bv w v) →
      FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.bin kk w) [a, b] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val (Val.bv w) dst S (.bin kk w) [a, b] tr loc is env k Q o t z
  · simp [PureOp.eval, Env.gets, ha.eq, hb.eq, Val.getBv]; rw [← hz]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_boolBin {β : Type} (dst S : Nat) (kk : BoolK) (a b : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x y z : Bool) (hz : kk.eval x y = z)
    (ha : Rd env a (.bool x)) (hb : Rd env b (.bool y))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Bool, v = z → ∀ env', EnvSize env' S → Rd env' dst (.bool v) →
      FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.boolBin kk) [a, b] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val Val.bool dst S (.boolBin kk) [a, b] tr loc is env k Q o t z
  · simp [PureOp.eval, Env.gets, ha.eq, hb.eq, Val.getBool]; rw [← hz]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_ovf {β : Type} (dst S : Nat) (kk : OvfK) (w a b : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x y : BitVec w) (z : Bool) (hz : kk.eval x y = z)
    (ha : Rd env a (.bv w x)) (hb : Rd env b (.bv w y))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Bool, v = z → ∀ env', EnvSize env' S → Rd env' dst (.bool v) →
      FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.ovf kk w) [a, b] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val Val.bool dst S (.ovf kk w) [a, b] tr loc is env k Q o t z
  · simp [PureOp.eval, Env.gets, ha.eq, hb.eq, Val.getBv]; rw [← hz]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_icmp_bv {β : Type} (dst S : Nat) (p : Sea.Pred) (w a b : Nat) (tr : Bool)
    (loc : String) (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x y : BitVec w) (z : Bool) (hz : p.eval x y = z)
    (ha : Rd env a (.bv w x)) (hb : Rd env b (.bv w y))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Bool, v = z → ∀ env', EnvSize env' S → Rd env' dst (.bool v) →
      FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.icmp p w) [a, b] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val Val.bool dst S (.icmp p w) [a, b] tr loc is env k Q o t z
  · simp [PureOp.eval, Env.gets, ha.eq, hb.eq, Val.getBv]; rw [← hz]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_icmp_bool {β : Type} (dst S : Nat) (p : Sea.Pred) (a b : Nat) (tr : Bool)
    (loc : String) (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x y : Bool) (z : Bool)
    (hz : p.eval (Bv.ofBool x) (Bv.ofBool y) = z)
    (ha : Rd env a (.bool x)) (hb : Rd env b (.bool y))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Bool, v = z → ∀ env', EnvSize env' S → Rd env' dst (.bool v) →
      FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.icmp p 1) [a, b] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val Val.bool dst S (.icmp p 1) [a, b] tr loc is env k Q o t z
  · simp [PureOp.eval, Env.gets, ha.eq, hb.eq, Val.getBv]; rw [← hz]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_boolCmp {β : Type} (dst S : Nat) (ne : Bool) (a b : Nat) (tr : Bool)
    (loc : String) (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x y : Bool)
    (ha : Rd env a (.bool x)) (hb : Rd env b (.bool y))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Bool, v = (if ne then x != y else x == y) → ∀ env', EnvSize env' S →
      Rd env' dst (.bool v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.boolCmp ne) [a, b] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val Val.bool dst S (.boolCmp ne) [a, b] tr loc is env k Q o t
    (if ne then x != y else x == y)
  · simp [PureOp.eval, Env.gets, ha.eq, hb.eq, Val.getBool]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_select_bool {β : Type} (dst S c a b : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (xc xa xb : Bool)
    (hc : Rd env c (.bool xc)) (ha : Rd env a (.bool xa)) (hb : Rd env b (.bool xb))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Bool, v = (if xc then xa else xb) → ∀ env', EnvSize env' S →
      Rd env' dst (.bool v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.select .bool) [c, a, b] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val Val.bool dst S (.select .bool) [c, a, b] tr loc is env k Q o t
    (if xc then xa else xb)
  · simp [PureOp.eval, Env.gets, hc.eq, ha.eq, hb.eq, Val.getBool]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_select_bv {β : Type} (dst S w c a b : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (xc : Bool) (xa xb : BitVec w)
    (hc : Rd env c (.bool xc)) (ha : Rd env a (.bv w xa)) (hb : Rd env b (.bv w xb))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec w, v = (if xc then xa else xb) → ∀ env', EnvSize env' S →
      Rd env' dst (.bv w v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.select (.bv w)) [c, a, b] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val (Val.bv w) dst S (.select (.bv w)) [c, a, b] tr loc is env k Q o t
    (if xc then xa else xb)
  · simp [PureOp.eval, Env.gets, hc.eq, ha.eq, hb.eq, Val.getBool, Val.getBv]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_select_ptr {β : Type} (dst S c a b : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (xc : Bool) (xa xb : Ptr)
    (hc : Rd env c (.bool xc)) (ha : Rd env a (.ptr xa)) (hb : Rd env b (.ptr xb))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Ptr, v = (if xc then xa else xb) → ∀ env', EnvSize env' S →
      Rd env' dst (.ptr v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.select .ptr) [c, a, b] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val Val.ptr dst S (.select .ptr) [c, a, b] tr loc is env k Q o t
    (if xc then xa else xb)
  · simp [PureOp.eval, Env.gets, hc.eq, ha.eq, hb.eq, Val.getBool, Val.getPtr]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_select_mem {β : Type} (dst S c a b : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (xc : Bool) (xa xb : Mem)
    (hc : Rd env c (.bool xc)) (ha : Rd env a (.mem xa)) (hb : Rd env b (.mem xb))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Mem, v = (if xc then xa else xb) → ∀ env', EnvSize env' S →
      Rd env' dst (.mem v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.select .mem) [c, a, b] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val Val.mem dst S (.select .mem) [c, a, b] tr loc is env k Q o t
    (if xc then xa else xb)
  · simp [PureOp.eval, Env.gets, hc.eq, ha.eq, hb.eq, Val.getBool, Val.getMem]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_zext_bv {β : Type} (dst S src w a : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x : BitVec src)
    (ha : Rd env a (.bv src x))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec w, v = x.setWidth w → ∀ env', EnvSize env' S →
      Rd env' dst (.bv w v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.zext src w) [a] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val (Val.bv w) dst S (.zext src w) [a] tr loc is env k Q o t (x.setWidth w)
  · simp [PureOp.eval, Env.gets, ha.eq, Val.getBv]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_zext_bool {β : Type} (dst S w a : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x : Bool)
    (ha : Rd env a (.bool x))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec w, v = (Bv.ofBool x).setWidth w → ∀ env', EnvSize env' S →
      Rd env' dst (.bv w v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.zext 1 w) [a] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val (Val.bv w) dst S (.zext 1 w) [a] tr loc is env k Q o t
    ((Bv.ofBool x).setWidth w)
  · simp [PureOp.eval, Env.gets, ha.eq, Val.getBv]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_sext_bv {β : Type} (dst S src w a : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x : BitVec src)
    (ha : Rd env a (.bv src x))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec w, v = x.signExtend w → ∀ env', EnvSize env' S →
      Rd env' dst (.bv w v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.sext src w) [a] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val (Val.bv w) dst S (.sext src w) [a] tr loc is env k Q o t
    (x.signExtend w)
  · simp [PureOp.eval, Env.gets, ha.eq, Val.getBv]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_sext_bool {β : Type} (dst S w a : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x : Bool)
    (ha : Rd env a (.bool x))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec w, v = (Bv.ofBool x).signExtend w → ∀ env', EnvSize env' S →
      Rd env' dst (.bv w v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.sext 1 w) [a] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val (Val.bv w) dst S (.sext 1 w) [a] tr loc is env k Q o t
    ((Bv.ofBool x).signExtend w)
  · simp [PureOp.eval, Env.gets, ha.eq, Val.getBv]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_trunc {β : Type} (dst S src w a : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x : BitVec src)
    (ha : Rd env a (.bv src x))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec w, v = x.setWidth w → ∀ env', EnvSize env' S →
      Rd env' dst (.bv w v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.trunc src w) [a] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val (Val.bv w) dst S (.trunc src w) [a] tr loc is env k Q o t (x.setWidth w)
  · simp [PureOp.eval, Env.gets, ha.eq, Val.getBv]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_truncBool {β : Type} (dst S src a : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x : BitVec src)
    (ha : Rd env a (.bv src x))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Bool, v = x.getLsbD 0 → ∀ env', EnvSize env' S →
      Rd env' dst (.bool v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.truncBool src) [a] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val Val.bool dst S (.truncBool src) [a] tr loc is env k Q o t
    (x.getLsbD 0)
  · simp [PureOp.eval, Env.gets, ha.eq, Val.getBv]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_concat {β : Type} (dst S w₁ w₂ a b : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x : BitVec w₁) (y : BitVec w₂)
    (ha : Rd env a (.bv w₁ x)) (hb : Rd env b (.bv w₂ y))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec (w₁ + w₂), v = x ++ y → ∀ env', EnvSize env' S →
      Rd env' dst (.bv (w₁ + w₂) v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.concat w₁ w₂) [a, b] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val (Val.bv (w₁ + w₂)) dst S (.concat w₁ w₂) [a, b] tr loc is env k Q o t
    (x ++ y)
  · simp [PureOp.eval, Env.gets, ha.eq, hb.eq, Val.getBv]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_bswap {β : Type} (dst S w a : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x : BitVec w) (ha : Rd env a (.bv w x))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec w, v = Bv.bswap x → ∀ env', EnvSize env' S →
      Rd env' dst (.bv w v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.bswap w) [a] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val (Val.bv w) dst S (.bswap w) [a] tr loc is env k Q o t (Bv.bswap x)
  · simp [PureOp.eval, Env.gets, ha.eq, Val.getBv]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

/-- `sea.bitcast` between a float and the integer of its width: floats are
bits, so the value is the argument's. -/
theorem step_bitcast {β : Type} (dst S w a : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x : BitVec w) (ha : Rd env a (.bv w x))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec w, v = x → ∀ env', EnvSize env' S →
      Rd env' dst (.bv w v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.bitcast w) [a] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val (Val.bv w) dst S (.bitcast w) [a] tr loc is env k Q o t x
  · simp [PureOp.eval, Env.gets, ha.eq, Val.getBv]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_fshl {β : Type} (dst S w a b c : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x y z : BitVec w)
    (ha : Rd env a (.bv w x)) (hb : Rd env b (.bv w y)) (hc : Rd env c (.bv w z))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec w, v = Bv.fshl x y z → ∀ env', EnvSize env' S →
      Rd env' dst (.bv w v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.fshl w) [a, b, c] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val (Val.bv w) dst S (.fshl w) [a, b, c] tr loc is env k Q o t
    (Bv.fshl x y z)
  · simp [PureOp.eval, Env.gets, ha.eq, hb.eq, hc.eq, Val.getBv]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_fshr {β : Type} (dst S w a b c : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x y z : BitVec w)
    (ha : Rd env a (.bv w x)) (hb : Rd env b (.bv w y)) (hc : Rd env c (.bv w z))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec w, v = Bv.fshr x y z → ∀ env', EnvSize env' S →
      Rd env' dst (.bv w v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.fshr w) [a, b, c] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val (Val.bv w) dst S (.fshr w) [a, b, c] tr loc is env k Q o t
    (Bv.fshr x y z)
  · simp [PureOp.eval, Env.gets, ha.eq, hb.eq, hc.eq, Val.getBv]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_extract {β : Type} (dst S src low w a : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x : BitVec src) (ha : Rd env a (.bv src x))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec w, v = x.extractLsb' low w → ∀ env', EnvSize env' S →
      Rd env' dst (.bv w v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.extract src low w) [a] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val (Val.bv w) dst S (.extract src low w) [a] tr loc is env k Q o t
    (x.extractLsb' low w)
  · simp [PureOp.eval, Env.gets, ha.eq, Val.getBv]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_extractBool {β : Type} (dst S src low a : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x : BitVec src) (ha : Rd env a (.bv src x))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Bool, v = x.getLsbD low → ∀ env', EnvSize env' S →
      Rd env' dst (.bool v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst (.extractBool src low) [a] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val Val.bool dst S (.extractBool src low) [a] tr loc is env k Q o t
    (x.getLsbD low)
  · simp [PureOp.eval, Env.gets, ha.eq, Val.getBv]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_ptrNull {β : Type} (dst S : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Ptr, v = Ptr.null → ∀ env', EnvSize env' S →
      Rd env' dst (.ptr v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst .ptrNull [] tr loc :: is) env k Q o t :=
  SafeBody.pure_val Val.ptr dst S .ptrNull [] tr loc is env k Q o t Ptr.null rfl hsz hlt hcont

theorem step_ptrBase {β : Type} (dst S a : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (p : Ptr) (ha : Rd env a (.ptr p))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Ptr, v = Ptr.mk p.obj 0 → ∀ env', EnvSize env' S →
      Rd env' dst (.ptr v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst .ptrBase [a] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val Val.ptr dst S .ptrBase [a] tr loc is env k Q o t (Ptr.mk p.obj 0)
  · simp [PureOp.eval, Env.gets, ha.eq, Val.getPtr]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_ptrEq {β : Type} (dst S a b : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x y : Ptr) (ha : Rd env a (.ptr x)) (hb : Rd env b (.ptr y))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Bool, v = (x == y) → ∀ env', EnvSize env' S →
      Rd env' dst (.bool v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst .ptrEq [a, b] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val Val.bool dst S .ptrEq [a, b] tr loc is env k Q o t (x == y)
  · simp [PureOp.eval, Env.gets, ha.eq, hb.eq, Val.getPtr]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

theorem step_ptrNe {β : Type} (dst S a b : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (x y : Ptr) (ha : Rd env a (.ptr x)) (hb : Rd env b (.ptr y))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Bool, v = (x != y) → ∀ env', EnvSize env' S →
      Rd env' dst (.bool v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.pure dst .ptrNe [a, b] tr loc :: is) env k Q o t := by
  apply SafeBody.pure_val Val.bool dst S .ptrNe [a, b] tr loc is env k Q o t (x != y)
  · simp [PureOp.eval, Env.gets, ha.eq, hb.eq, Val.getPtr]; rfl
  · exact hsz
  · exact hlt
  · exact hcont

end PureSteps

/-! ## Effectful instruction step lemmas -/

section EffSteps

theorem step_nondet {β : Type} (dst S w site : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : BitVec w, v = o.scalar site w → ∀ env', EnvSize env' S →
      Rd env' dst (.bv w v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.eff (some dst) (.nondet w site) [] tr loc :: is) env k Q o t := by
  simp only [SafeBody, denoteBody, Instr.denote, Env.gets, List.map, EffOp.denote,
    Env.setDst]
  rw [SafePost.bind_eq, Sea.run'_nondet]
  exact SafeBody.bind_dst dst S (.bv w (o.scalar site w)) env is k Q o t hsz hlt
    (fun env' hsz' hrd' hfr' => hcont (o.scalar site w) rfl env' hsz' hrd' hfr')

theorem step_nondetBool {β : Type} (dst S site : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Bool, v = (o.scalar site 1 == 1#1) → ∀ env', EnvSize env' S →
      Rd env' dst (.bool v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.eff (some dst) (.nondetBool site) [] tr loc :: is) env k Q o t := by
  simp only [SafeBody, denoteBody, Instr.denote, Env.gets, List.map, EffOp.denote,
    Env.setDst, Sea.nondetBool]
  rw [SafePost.bind_eq]
  simp only [Sea.run'_bind, Sea.run'_nondet, Sea.run'_pure]
  exact SafeBody.bind_dst dst S (.bool (o.scalar site 1 == 1#1)) env is k Q o t hsz hlt
    (fun env' hsz' hrd' hfr' => hcont (o.scalar site 1 == 1#1) rfl env' hsz' hrd' hfr')

private theorem run'_liftE_ok {α : Type} (a : α) (o : Oracle) (t : ObjTable) :
    (liftE (.ok a) : Sea α).run' o t = .ok (a, t) := rfl

theorem step_assume {β : Type} (c : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (b : Bool) (hc : Rd env c (.bool b))
    (hcont : b = true → SafeBody is env k Q o t) :
    SafeBody (.eff none .assume [c] tr loc :: is) env k Q o t := by
  simp only [SafeBody, denoteBody, Instr.denote, Env.gets, List.map, hc.eq,
    EffOp.denote, Val.getBool, Env.setDst]
  rw [SafePost.bind_eq, run'_liftE_ok]
  dsimp only
  rw [SafePost.bind_eq]
  cases b
  · rfl
  · exact hcont rfl

theorem step_check {β : Type} (site c : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (b : Bool) (hc : Rd env c (.bool b))
    (hvc : b = true) (hcont : b = true → SafeBody is env k Q o t) :
    SafeBody (.eff none (.check site) [c] tr loc :: is) env k Q o t := by
  subst hvc
  simp only [SafeBody, denoteBody, Instr.denote, Env.gets, List.map, hc.eq,
    EffOp.denote, Val.getBool, Env.setDst]
  rw [SafePost.bind_eq, run'_liftE_ok]
  dsimp only
  rw [SafePost.bind_eq]
  exact hcont rfl

theorem step_memNondet {β : Type} (dst S site : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ v : Mem, v = { byte := o.cell site } → ∀ env', EnvSize env' S →
      Rd env' dst (.mem v) → FrameExcept dst env' env → SafeBody is env' k Q o t) :
    SafeBody (.eff (some dst) (.memNondet site) [] tr loc :: is) env k Q o t := by
  simp only [SafeBody, denoteBody, Instr.denote, Env.gets, List.map, EffOp.denote, Env.setDst]
  rw [SafePost.bind_eq]
  have hmn : (Sea.memNondet site).run' o t = .ok ({ byte := o.cell site }, t) := rfl
  rw [hmn]
  exact SafeBody.bind_dst dst S (.mem { byte := o.cell site }) env is k Q o t hsz hlt
    (fun env' hsz' hrd' hfr' => hcont { byte := o.cell site } rfl env' hsz' hrd' hfr')

theorem step_alloca {β : Type} (dst S site a : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (sz : BitVec 64) (ha : Rd env a (.bv 64 sz))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ (p : Ptr) (t' : ObjTable),
      (p, t') = t.alloc .stack sz site →
      ∀ env', EnvSize env' S → Rd env' dst (.ptr p) → FrameExcept dst env' env →
      SafeBody is env' k Q o t') :
    SafeBody (.eff (some dst) (.alloca site) [a] tr loc :: is) env k Q o t := by
  have hsz64 : Val.getU64 (.bv 64 sz) = .ok sz := by simp [Val.getU64]
  simp only [SafeBody, denoteBody, Instr.denote, Env.gets, List.map, ha.eq,
    EffOp.denote, hsz64, Env.setDst]
  rw [SafePost.bind_eq, run'_liftE_ok]
  dsimp only
  rw [SafePost.bind_eq]
  have haeq : (Sea.alloca sz site).run' o t = .ok (t.alloc .stack sz site) := rfl
  rw [haeq]
  exact SafeBody.bind_dst dst S (.ptr (t.alloc .stack sz site).1) env is k Q o
    (t.alloc .stack sz site).2 hsz hlt
    (fun env' hsz' hrd' hfr' => hcont _ _ rfl env' hsz' hrd' hfr')

theorem step_alloca_bv {β : Type} (dst S site a w : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (sz : BitVec w) (ha : Rd env a (.bv w sz))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ (p : Ptr) (t' : ObjTable),
      (p, t') = t.alloc .stack (sz.setWidth 64) site →
      ∀ env', EnvSize env' S → Rd env' dst (.ptr p) → FrameExcept dst env' env →
      SafeBody is env' k Q o t') :
    SafeBody (.eff (some dst) (.alloca site) [a] tr loc :: is) env k Q o t := by
  have hsz64 : Val.getU64 (.bv w sz) = .ok (sz.setWidth 64) := by
    simp only [Val.getU64]
    split
    · next h => subst h; rw [BitVec.setWidth_eq]
    · rfl
  simp only [SafeBody, denoteBody, Instr.denote, Env.gets, List.map, ha.eq,
    EffOp.denote, hsz64, Env.setDst]
  rw [SafePost.bind_eq, run'_liftE_ok]
  dsimp only
  rw [SafePost.bind_eq]
  have haeq : (Sea.alloca (sz.setWidth 64) site).run' o t =
      .ok (t.alloc .stack (sz.setWidth 64) site) := rfl
  rw [haeq]
  exact SafeBody.bind_dst dst S (.ptr (t.alloc .stack (sz.setWidth 64) site).1) env is k Q o
    (t.alloc .stack (sz.setWidth 64) site).2 hsz hlt
    (fun env' hsz' hrd' hfr' => hcont _ _ rfl env' hsz' hrd' hfr')

theorem step_alloca_bool {β : Type} (dst S site a : Nat) (tr : Bool) (loc : String)
    (is : List Instr) (env : Env) (k : Env → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable) (b : Bool) (ha : Rd env a (.bool b))
    (hsz : EnvSize env S) (hlt : Nat.blt dst S = true)
    (hcont : ∀ (p : Ptr) (t' : ObjTable),
      (p, t') = t.alloc .stack ((Bv.ofBool b).setWidth 64) site →
      ∀ env', EnvSize env' S → Rd env' dst (.ptr p) → FrameExcept dst env' env →
      SafeBody is env' k Q o t') :
    SafeBody (.eff (some dst) (.alloca site) [a] tr loc :: is) env k Q o t := by
  have hsz64 : Val.getU64 (.bool b) = .ok ((Bv.ofBool b).setWidth 64) := rfl
  simp only [SafeBody, denoteBody, Instr.denote, Env.gets, List.map, ha.eq,
    EffOp.denote, hsz64, Env.setDst]
  rw [SafePost.bind_eq, run'_liftE_ok]
  dsimp only
  rw [SafePost.bind_eq]
  have haeq : (Sea.alloca ((Bv.ofBool b).setWidth 64) site).run' o t =
      .ok (t.alloc .stack ((Bv.ofBool b).setWidth 64) site) := rfl
  rw [haeq]
  exact SafeBody.bind_dst dst S (.ptr (t.alloc .stack ((Bv.ofBool b).setWidth 64) site).1)
    env is k Q o (t.alloc .stack ((Bv.ofBool b).setWidth 64) site).2 hsz hlt
    (fun env' hsz' hrd' hfr' => hcont _ _ rfl env' hsz' hrd' hfr')

end EffSteps

/-! ## Terminators, parameter passing, and inductive loops -/

theorem envGets_nil (env : Env) : env.gets [] = [] := rfl

theorem envGets_cons (env : Env) (a : Nat) (as : List Nat) (v : Val) (vs : List Val)
    (ha : Rd env a v) (has : env.gets as = vs) :
    env.gets (a :: as) = v :: vs := by
  simp [Env.gets] at has ⊢
  exact ⟨ha.eq, has⟩

theorem SafeAt.bind_nil (p : Prog) (lf fuel : Nat) (fr : Frame) (b : Nat)
    (vs : List Val) (env : Env) (Q : fr.R → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (h : SafeAt p lf fuel fr b env Q o t) :
    SafeAt p lf fuel fr b (bindParams [] vs env) Q o t :=
  h

theorem SafeAt.bind_cons (p : Prog) (lf fuel : Nat) (fr : Frame) (b : Nat)
    (q S : Nat) (ps : List Nat) (v : Val) (vs : List Val) (env : Env)
    (Q : fr.R → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hsz : EnvSize env S) (hlt : Nat.blt q S = true)
    (h : ∀ env', EnvSize env' S → Rd env' q v → FrameExcept q env' env →
      SafeAt p lf fuel fr b (bindParams ps vs env') Q o t) :
    SafeAt p lf fuel fr b (bindParams (q :: ps) (v :: vs) env) Q o t := by
  obtain ⟨hsz', hrd', hfr'⟩ := envSet_step hsz hlt
  exact h (env.set! q v) hsz' hrd' hfr'

theorem term_halt (_env : Env) (Q : Unit → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (h : Q () t) :
    SafePost (Frame.halt .top) Q o t :=
  h

theorem term_halt_true (_env : Env) (o : Oracle) (t : ObjTable) :
    SafePost (Frame.halt .top) (fun _ _ => True) o t :=
  trivial

theorem term_unreachable (Q : Unit → ObjTable → Prop) (o : Oracle) (t : ObjTable) :
    SafePost (Frame.unreachable .top) Q o t :=
  rfl

theorem term_br (p : Prog) (lf fuel : Nat) (fr : Frame) (d : Nat) (args : List Nat)
    (dblk : CBlock) (env : Env) (vs : List Val)
    (Q : fr.R → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hd : p.blocks[d]? = some dblk) (hvs : env.gets args = vs)
    (h : SafeAt p lf fuel fr d (bindParams dblk.params vs env) Q o t) :
    SafePost (p.denoteBlocks lf fuel fr d (p.enter d args env)) Q o t := by
  simp only [Prog.enter, hd, hvs]
  exact h

theorem term_condBr (p : Prog) (lf fuel : Nat) (fr : Frame) (c tb : Nat) (ta : List Nat)
    (fb : Nat) (fa : List Nat) (env : Env) (Q : fr.R → ObjTable → Prop) (o : Oracle)
    (t : ObjTable) (b : Bool) (hc : Rd env c (.bool b))
    (ht : b = true → SafePost (p.denoteBlocks lf fuel fr tb (p.enter tb ta env)) Q o t)
    (hf : b = false → SafePost (p.denoteBlocks lf fuel fr fb (p.enter fb fa env)) Q o t) :
    SafePost (condBrCont p lf fuel fr c tb ta fb fa env) Q o t := by
  simp only [condBrCont, hc.eq]
  cases b
  · exact hf rfl
  · exact ht rfl

theorem Kinds.ofVals_nil : Kinds.ofVals [] [] = .ok () := rfl
theorem Kinds.ofVals_single (k : Kind) (v : Val) (a : k.T) (ha : k.ofVal v = .ok a) :
    Kinds.ofVals [k] [v] = .ok a :=
  ha
theorem Kinds.ofVals_cons (k k' : Kind) (ks : List Kind) (v : Val) (vs : List Val)
    (a : k.T) (b : Kinds.T (k' :: ks)) (ha : k.ofVal v = Except.ok a)
    (hb : Kinds.ofVals (k' :: ks) vs = Except.ok b) :
    Kinds.ofVals (k :: k' :: ks) (v :: vs) = Except.ok (a, b) := by
  change (match k.ofVal v, Kinds.ofVals (k' :: ks) vs with
    | Except.ok a, Except.ok b => Except.ok (a, b)
    | Except.error e, _ => Except.error e
    | Except.ok _, Except.error e => Except.error e) = Except.ok (a, b)
  rw [ha, hb]

theorem Kind.ofVal_bool (b : Bool) : Kind.ofVal .bool (.bool b) = .ok b := rfl
theorem Kind.ofVal_bv (w : Nat) (x : BitVec w) : Kind.ofVal (.bv w) (.bv w x) = .ok x := by
  unfold Kind.ofVal Val.getBv
  simp
  rfl
theorem Kind.ofVal_ptr (p : Ptr) : Kind.ofVal .ptr (.ptr p) = .ok p := rfl
theorem Kind.ofVal_mem (m : Mem) : Kind.ofVal .mem (.mem m) = .ok m := rfl

theorem Exits.ofVals_single (ks : List Kind) (vs : List Val) (a : Kinds.T ks)
    (h : Kinds.ofVals ks vs = .ok a) : Exits.ofVals [ks] 0 vs = .ok a := h

theorem Exits.ofVals_cons_zero (ks ks' : List Kind) (es : List (List Kind)) (vs : List Val)
    (a : Kinds.T ks) (h : Kinds.ofVals ks vs = Except.ok a) :
    Exits.ofVals (ks :: ks' :: es) 0 vs = Except.ok (Sum.inl a) := by
  change (match Kinds.ofVals ks vs with
    | Except.ok a => Except.ok (Sum.inl a)
    | Except.error e => Except.error e) = Except.ok (Sum.inl a)
  rw [h]

theorem Exits.ofVals_cons_succ (ks ks' : List Kind) (es : List (List Kind)) (j : Nat)
    (vs : List Val) (b : Exits.T (ks' :: es)) (h : Exits.ofVals (ks' :: es) j vs = Except.ok b) :
    Exits.ofVals (ks :: ks' :: es) (j + 1) vs = Except.ok (Sum.inr b) := by
  change (match Exits.ofVals (ks' :: es) j vs with
    | Except.ok b => Except.ok (Sum.inr b)
    | Except.error e => Except.error e) = Except.ok (Sum.inr b)
  rw [h]

theorem SafePost.exits_elim_cons {β : Type} (ks ks' : List Kind) (es : List (List Kind))
    (k : Nat → List Val → Sea β) (e : Exits.T (ks :: ks' :: es))
    (Q : β → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hl : ∀ a, SafePost (k 0 (Kinds.toVals ks a)) Q o t)
    (hr : ∀ b, SafePost (Exits.elim (ks' :: es) (fun j => k (j + 1)) b) Q o t) :
    SafePost (Exits.elim (ks :: ks' :: es) k e) Q o t := by
  cases e with
  | inl a => exact hl a
  | inr b => exact hr b

theorem SafePost.exits_elim_cons_eq {β : Type} (ks ks' : List Kind) (es : List (List Kind))
    (k : Nat → List Val → Sea β) (e : Exits.T (ks :: ks' :: es))
    (Q : β → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hl : ∀ a, e = Sum.inl a → SafePost (k 0 (Kinds.toVals ks a)) Q o t)
    (hr : ∀ b, e = Sum.inr b → SafePost (Exits.elim (ks' :: es) (fun j => k (j + 1)) b) Q o t) :
    SafePost (Exits.elim (ks :: ks' :: es) k e) Q o t := by
  cases e with
  | inl a => exact hl a rfl
  | inr b => exact hr b rfl

theorem term_next {es : List (List Kind)} (s0 : List Kind) (args : List Nat) (env : Env)
    (vs : List Val) (s : Kinds.T s0) (Q : LoopStep (Kinds.T s0) (Exits.T es) → ObjTable → Prop)
    (o : Oracle) (t : ObjTable)
    (hvs : env.gets args = vs)
    (hs : Kinds.ofVals s0 vs = .ok s)
    (hq : Q (.next s) t) :
    SafePost (Frame.next (.loop s0 es) (env.gets args)) Q o t := by
  simp only [Frame.next, hvs, hs]
  exact hq

theorem term_exit {s0 : List Kind} {es : List (List Kind)} (j : Nat) (args : List Nat) (env : Env)
    (vs : List Val) (e : Exits.T es) (Q : LoopStep (Kinds.T s0) (Exits.T es) → ObjTable → Prop)
    (o : Oracle) (t : ObjTable)
    (hvs : env.gets args = vs)
    (he : Exits.ofVals es j vs = .ok e)
    (hq : Q (.exit e) t) :
    SafePost (Frame.exit (.loop s0 es) j (env.gets args)) Q o t := by
  simp only [Frame.exit, hvs, he]
  exact hq

@[inline] def exitCont (p : Prog) (lf fuel : Nat) (fr : Frame) (exits : List Nat) (env : Env)
    (j : Nat) (vals : List Val) : Sea fr.R :=
  match exits[j]? with
  | some d => p.denoteBlocks lf fuel fr d (p.enterVals d vals env)
  | none => fun _ _ => .error .stuck

theorem term_loop (p : Prog) (lf fuel : Nat) (fr : Frame)
    (it ins : List Nat) (ss xs : List Kind) (es : List (List Kind))
    (head : Nat) (exits : List Nat) (env : Env)
    (x : Kinds.T xs) (s0 : Kinds.T ss) (vx vs : List Val)
    (Q : fr.R → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hvx : env.gets ins = vx) (hx : Kinds.ofVals xs vx = .ok x)
    (hvs : env.gets it = vs) (hs : Kinds.ofVals ss vs = .ok s0)
    (h : SafePost (Sea.loop lf (fun x s => p.denoteBlocks lf fuel (.loop ss es) head
        (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0)) x s0 >>=
      Exits.elim es (exitCont p lf fuel fr exits env)) Q o t) :
    SafePost (loopCont p lf fuel fr it ins ss xs es head exits env) Q o t := by
  simp only [loopCont, hvx, hx, hvs, hs]
  exact h

/-- The loop rule `Sea.Holds.loopFrom` for `SafePost`, followed by a
continuation: the fuel cut is `blocked`, which `SafePost` allows. -/
theorem SafePost.loopFrom_bind {X S E β : Type}
    (body : X → S → Sea (LoopStep S E)) (x : X)
    (cont : E → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle)
    (inv : Nat → S → ObjTable → Prop)
    (post : E → ObjTable → Prop)
    (hstep : ∀ (n : Nat) (s : S) (t' : ObjTable),
      inv n s t' →
      SafePost (body x s)
        (fun st t'' => match st with
          | .next s' => inv (n + 1) s' t''
          | .exit e => post e t'')
        (o.shift [.iter n]) t')
    (hexit : ∀ (e : E) (t' : ObjTable), post e t' → SafePost (cont e) Q o t') :
    ∀ (lf n : Nat) (s : S) (t : ObjTable), inv n s t →
      SafePost (Sea.loopFrom body x lf n s >>= cont) Q o t :=
  fun lf n s t h => Sea.Holds.bind
    ((Sea.Holds.loopFrom (Q := post)
      (fun n s t h => (hstep n s t h).mono (fun st _ hp => by cases st <;> exact hp)
        fun _ he => he) rfl lf n s t h).mono hexit fun _ he => he)

/-- Inductive invariant + postcondition rule for `Sea.loop lf body x s0 >>= cont`,
passing the exact shifted oracle `o.shift [.iter n]` to each iteration. -/
theorem SafePost.loop_bind {X S E β : Type} (lf : Nat)
    (body : X → S → Sea (LoopStep S E)) (x : X) (s0 : S)
    (cont : E → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable)
    (inv : Nat → S → ObjTable → Prop)
    (post : E → ObjTable → Prop)
    (hinit : inv 0 s0 t)
    (hstep : ∀ (n : Nat) (s : S) (t' : ObjTable),
      inv n s t' →
      SafePost (body x s)
        (fun st t'' => match st with
          | .next s' => inv (n + 1) s' t''
          | .exit e => post e t'')
        (o.shift [.iter n]) t')
    (hexit : ∀ (e : E) (t' : ObjTable), post e t' → SafePost (cont e) Q o t') :
    SafePost (Sea.loop lf body x s0 >>= cont) Q o t :=
  SafePost.loopFrom_bind body x cont Q o inv post hstep hexit lf 0 s0 t hinit

/-- Convenience variant of `SafePost.loop_bind` quantifying over an arbitrary body oracle. -/
theorem SafePost.loop_bind_anyOracle {X S E β : Type} (lf : Nat)
    (body : X → S → Sea (LoopStep S E)) (x : X) (s0 : S)
    (cont : E → Sea β) (Q : β → ObjTable → Prop)
    (o : Oracle) (t : ObjTable)
    (inv : Nat → S → ObjTable → Prop)
    (post : E → ObjTable → Prop)
    (hinit : inv 0 s0 t)
    (hstep : ∀ (n : Nat) (s : S) (o' : Oracle) (t' : ObjTable),
      inv n s t' →
      SafePost (body x s)
        (fun st t'' => match st with
          | .next s' => inv (n + 1) s' t''
          | .exit e => post e t'')
        o' t')
    (hexit : ∀ (e : E) (t' : ObjTable), post e t' → SafePost (cont e) Q o t') :
    SafePost (Sea.loop lf body x s0 >>= cont) Q o t :=
  SafePost.loop_bind lf body x s0 cont Q o t inv post hinit
    (fun n s t' h => hstep n s (o.shift [.iter n]) t' h) hexit

theorem enter_vals_step (p : Prog) (lf fuel : Nat) (fr : Frame) (b : Nat) (blk : CBlock)
    (vals : List Val) (env : Env) (Q : fr.R → ObjTable → Prop) (o : Oracle) (t : ObjTable)
    (hb : p.blocks[b]? = some blk)
    (h : SafeAt p lf fuel fr b (bindParams blk.params vals env) Q o t) :
    SafePost (p.denoteBlocks lf fuel fr b (p.enterVals b vals env)) Q o t := by
  simp only [Prog.enterVals, hb]
  exact h

end SeaBed.Sym.Deep
