-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Sym.Deep
import SeaBed.Deep.CertMulti

/-!
# Proved-exact typed VC core for a loop-free fragment

Provides a self-contained, secondary typed VC generator for loop-free programs in
`Prog` that operates over typed SSA states (`TState`) instead of untyped
`Env`/`Rd`/`FrameExcept` chains:

* `VC` and `VC.eval` — an explicit verification-condition AST (constants,
  `guard`, `assert`, `both`, `post`) free of `SafeAt`, `SafeBody`, `Rd`, and `Env`.
* `ProgWF` — source-constructor well-formedness on instructions, operands,
  checked kinds, SSA uniqueness, and DAG block ranking.
* `block_coverage` — total progress: every `ProgWF` program produces `some vc` in `VC`.
* `block_exact` / `safe_iff_vc` — semantic exactness (`↔`) directly against
  `Prog.denoteBlocks` / `SafeAt`.
* `reads_agree`, `parameter_read_iff`, `apply_positional_eq` — boundary lemmas
  turning duplicate caller `Rd` facts and relational specs into ordinary
  equalities.
-/

namespace SeaBed.Sym.Exact

open SeaBed SeaBed.Deep SeaBed.Sym.Deep

/-! ## Boundary & relational adapter lemmas -/

/-- Two `Rd` witnesses at the same slot denote equal values. -/
theorem reads_agree {env : Env} {i : Nat} {x y : Val}
    (hx : Rd env i x) (hy : Rd env i y) : x = y :=
  hx.eq.symm.trans hy.eq

/-- A bound block parameter agrees with its source argument for every value. -/
theorem parameter_read_iff {src dst : Env} {arg param : Nat}
    {args params : List Nat} (h : Cert.ParSat src dst (param :: params) (arg :: args))
    (v : Val) : Rd dst param v ↔ Rd src arg v := by
  change dst[param]! = v ↔ src[arg]! = v
  rw [h.1]

/-- Generalize a diagonal block specification (`P b b`) to positional arguments
under an explicit equality precondition. -/
theorem apply_positional_eq {α : Type} (R : α → α → Prop)
    (summary : ∀ x, R x x) (x y : α) (hxy : x = y) : R x y := by
  subst hxy
  exact summary x

/-! ## Explicit VC AST -/

/-- Explicit verification-condition grammar free of `SafeAt`, `SafeBody`, `Rd`, and `Env`. -/
inductive VC : Type 1 where
  | tt : VC
  | ff : VC
  | post (Q : Unit → ObjTable → Prop) (t : ObjTable) : VC
  | guard (cond : Prop) (k : VC) : VC
  | assert (cond : Prop) (k : VC) : VC
  | both (a b : VC) : VC

/-- Prop semantics of a generated `VC`. -/
def VC.eval : VC → Prop
  | .tt => True
  | .ff => False
  | .post Q t => Q () t
  | .guard c k => c → k.eval
  | .assert c k => c ∧ k.eval
  | .both a b => a.eval ∧ b.eval

/-! ## Typed SSA state & environment realization -/

/-- Typed slot storage indexed by a kind assignment `kmap`. -/
def SlotVal (kmap : Nat → Option Kind) (x : Nat) : Type :=
  match kmap x with
  | some k => k.T
  | none => Unit

/-- Total typed state assigning a typed value to every mapped slot. -/
abbrev TState (kmap : Nat → Option Kind) := (x : Nat) → SlotVal kmap x

/-- Read slot `x` at its checked kind `k`. -/
def TState.get {kmap : Nat → Option Kind} (σ : TState kmap) (x : Nat) (k : Kind)
    (hk : kmap x = some k) : k.T :=
  cast (by unfold SlotVal; rw [hk]) (σ x)

/-- Update slot `dst` at its checked kind `k`. -/
def TState.set {kmap : Nat → Option Kind} (σ : TState kmap) (dst : Nat) {k : Kind}
    (hk : kmap dst = some k) (v : k.T) : TState kmap :=
  fun x => if h : x = dst then cast (by subst h; unfold SlotVal; rw [hk]) v else σ x

theorem TState.get_set_self {kmap : Nat → Option Kind} (σ : TState kmap) (dst : Nat) {k : Kind}
    (hk : kmap dst = some k) (v : k.T) :
    (σ.set dst hk v).get dst k hk = v := by
  simp only [TState.get, TState.set, ↓reduceDIte, cast_cast, cast_eq]

theorem TState.get_set_ne {kmap : Nat → Option Kind} (σ : TState kmap) {dst x : Nat}
    {kd kx : Kind} (hkd : kmap dst = some kd) (hkx : kmap x = some kx)
    (v : kd.T) (hne : x ≠ dst) :
    (σ.set dst hkd v).get x kx hkx = σ.get x kx hkx := by
  simp only [TState.get, TState.set]
  split
  · next h => exact absurd h hne
  · rfl

private def defaultKindVal : (k : Kind) → k.T
  | .bool => false
  | .bv w => BitVec.zero w
  | .ptr => Ptr.null
  | .mem => { byte := fun _ _ => 0#8 }
  | .kmem f => KMem.const (BitVec.zero f.cell)
  | .key => Key.ofPtr Ptr.null (0#65)

/-- Default inhabitant of `TState kmap` (used at entry where `defined x = False`). -/
def TState.zero (kmap : Nat → Option Kind) : TState kmap := fun x =>
  match h : kmap x with
  | none => cast (by unfold SlotVal; rw [h]) ()
  | some k => cast (by unfold SlotVal; rw [h]) (defaultKindVal k)

/-- Checked Boolean read returning `Option` without proof obligations. -/
def TState.getBool? {kmap : Nat → Option Kind} (σ : TState kmap) (x : Nat) : Option Bool :=
  match h : kmap x with
  | some .bool => some (σ.get x .bool h)
  | _ => none

/-- Checked bit-vector read returning `Option` without proof obligations. -/
def TState.getBv? {kmap : Nat → Option Kind} (σ : TState kmap) (x w : Nat) : Option (BitVec w) :=
  match h : kmap x with
  | some (.bv w') => if hw : w' = w then some (BitVec.cast hw (σ.get x (.bv w') h)) else none
  | _ => none

/-- Checked Boolean write returning `Option` without proof obligations. -/
def TState.setBool? {kmap : Nat → Option Kind} (σ : TState kmap) (dst : Nat) (b : Bool) :
    Option (TState kmap) :=
  match h : kmap dst with
  | some .bool => some (σ.set dst h b)
  | _ => none

/-- Checked bit-vector write returning `Option` without proof obligations. -/
def TState.setBv? {kmap : Nat → Option Kind} (σ : TState kmap) (dst w : Nat) (x : BitVec w) :
    Option (TState kmap) :=
  match h : kmap dst with
  | some (.bv w') => if hw : w' = w then some (σ.set dst h (BitVec.cast hw.symm x)) else none
  | _ => none

theorem TState.getBool?_eq {kmap : Nat → Option Kind} (σ : TState kmap) (x : Nat)
    (hk : kmap x = some .bool) :
    σ.getBool? x = some (σ.get x .bool hk) := by
  simp only [TState.getBool?]
  split
  · rfl
  · simp_all

theorem TState.getBv?_eq {kmap : Nat → Option Kind} (σ : TState kmap) (x w : Nat)
    (hk : kmap x = some (.bv w)) :
    σ.getBv? x w = some (σ.get x (.bv w) hk) := by
  simp only [TState.getBv?]
  split
  · next w' h =>
    have hw : w' = w := by cases hk.symm.trans h; rfl
    subst hw
    simp only [↓reduceDIte]
    rfl
  · simp_all

theorem TState.setBool?_eq {kmap : Nat → Option Kind} (σ : TState kmap) (dst : Nat)
    (hk : kmap dst = some .bool) (b : Bool) :
    σ.setBool? dst b = some (σ.set dst hk b) := by
  simp only [TState.setBool?]
  split <;> simp_all

theorem TState.setBv?_eq {kmap : Nat → Option Kind} (σ : TState kmap) (dst w : Nat)
    (hk : kmap dst = some (.bv w)) (x : BitVec w) :
    σ.setBv? dst w x = some (σ.set dst hk x) := by
  simp only [TState.setBv?]
  split
  · next w' h =>
    have hw : w' = w := by cases hk.symm.trans h; rfl
    subst hw
    simp
  · simp_all

/-- Concrete `Env` agrees with typed state `σ` on all defined slots under `kmap`. -/
def Realizes (slots : Nat) (kmap : Nat → Option Kind) (defd : Nat → Prop)
    (env : Env) (σ : TState kmap) : Prop :=
  env.size = slots ∧
  ∀ x k, defd x → (hk : kmap x = some k) → Rd env x (k.toVal (σ.get x k hk))

/-- Realization is preserved when weakening the defined-slot predicate. -/
theorem Realizes.mono {slots : Nat} {kmap : Nat → Option Kind} {d₁ d₂ : Nat → Prop}
    {env : Env} {σ : TState kmap}
    (h : Realizes slots kmap d₂ env σ) (hsub : ∀ x, d₁ x → d₂ x) :
    Realizes slots kmap d₁ env σ :=
  ⟨h.1, fun x k hx hk => h.2 x k (hsub x hx) hk⟩

/-- At program entry `p.env0`, no slot needs to be defined yet. -/
theorem realizes_env0 (p : Prog) (kmap : Nat → Option Kind) (σ : TState kmap) :
    Realizes p.slots kmap (fun _ => False) p.env0 σ :=
  ⟨env0_size p, fun _ _ hf _ => False.elim hf⟩

/-! ## Supported source-constructor fragment (`ProgWF`) -/

/-- Well-formed pure op in the typed VC fragment. -/
inductive PureWF (kmap : Nat → Option Kind) (defd : Nat → Prop) (dst : Nat) :
    PureOp → List Nat → Prop where
  | constBool (b : Bool) (hk : kmap dst = some .bool) :
      PureWF kmap defd dst (.const (.bool b)) []
  | constBv (w : Nat) (x : BitVec w) (hk : kmap dst = some (.bv w)) :
      PureWF kmap defd dst (.const (.bv w x)) []
  | concat (w₁ w₂ w a b : Nat) (hw : w = w₁ + w₂)
      (haD : defd a) (hbD : defd b)
      (ha : kmap a = some (.bv w₁)) (hb : kmap b = some (.bv w₂))
      (hd : kmap dst = some (.bv w)) :
      PureWF kmap defd dst (.concat w₁ w₂) [a, b]
  | icmpBv (pred : Sea.Pred) (w a b : Nat)
      (haD : defd a) (hbD : defd b)
      (ha : kmap a = some (.bv w)) (hb : kmap b = some (.bv w))
      (hd : kmap dst = some .bool) :
      PureWF kmap defd dst (.icmp pred w) [a, b]
  | icmpBool (pred : Sea.Pred) (a b : Nat)
      (haD : defd a) (hbD : defd b)
      (ha : kmap a = some .bool) (hb : kmap b = some .bool)
      (hd : kmap dst = some .bool) :
      PureWF kmap defd dst (.icmp pred 1) [a, b]
  | boolCmp (ne : Bool) (a b : Nat)
      (haD : defd a) (hbD : defd b)
      (ha : kmap a = some .bool) (hb : kmap b = some .bool)
      (hd : kmap dst = some .bool) :
      PureWF kmap defd dst (.boolCmp ne) [a, b]
  | bin (kk : BinK) (w a b : Nat)
      (haD : defd a) (hbD : defd b)
      (ha : kmap a = some (.bv w)) (hb : kmap b = some (.bv w))
      (hd : kmap dst = some (.bv w)) :
      PureWF kmap defd dst (.bin kk w) [a, b]
  | boolBin (kk : BoolK) (a b : Nat)
      (haD : defd a) (hbD : defd b)
      (ha : kmap a = some .bool) (hb : kmap b = some .bool)
      (hd : kmap dst = some .bool) :
      PureWF kmap defd dst (.boolBin kk) [a, b]

/-- Well-formed effectful op in the typed VC fragment. -/
inductive EffWF (kmap : Nat → Option Kind) (defd : Nat → Prop) :
    Option Nat → EffOp → List Nat → (Nat → Prop) → Prop where
  | nondet (dst w site : Nat) (hk : kmap dst = some (.bv w)) :
      EffWF kmap defd (some dst) (.nondet w site) [] (fun x => x = dst ∨ defd x)
  | nondetBool (dst site : Nat) (hk : kmap dst = some .bool) :
      EffWF kmap defd (some dst) (.nondetBool site) [] (fun x => x = dst ∨ defd x)
  | assume (c : Nat) (hcD : defd c) (hc : kmap c = some .bool) :
      EffWF kmap defd none .assume [c] defd
  | check (site c : Nat) (hcD : defd c) (hc : kmap c = some .bool) :
      EffWF kmap defd none (.check site) [c] defd

/-- Well-formed instruction sequence threading defined slots. -/
inductive BodyWF (slots : Nat) (kmap : Nat → Option Kind) :
    (Nat → Prop) → List Instr → (Nat → Prop) → Prop where
  | nil {defd : Nat → Prop} : BodyWF slots kmap defd [] defd
  | pure {defd defd' : Nat → Prop} (dst : Nat) (op : PureOp) (args : List Nat)
      (tr : Bool) (loc : String) (is : List Instr)
      (hdst : dst < slots)
      (hop : PureWF kmap defd dst op args)
      (hrest : BodyWF slots kmap (fun x => x = dst ∨ defd x) is defd') :
      BodyWF slots kmap defd (.pure dst op args tr loc :: is) defd'
  | eff {defd defd1 defd' : Nat → Prop} (dst? : Option Nat) (op : EffOp) (args : List Nat)
      (tr : Bool) (loc : String) (is : List Instr)
      (hdst : ∀ d, dst? = some d → d < slots)
      (hop : EffWF kmap defd dst? op args defd1)
      (hrest : BodyWF slots kmap defd1 is defd') :
      BodyWF slots kmap defd (.eff dst? op args tr loc :: is) defd'

/-- Type and liveness side conditions for a control-flow edge `(params, args)`. -/
structure EdgeWF (slots : Nat) (kmap : Nat → Option Kind)
    (defdSrc defdDst : Nat → Prop) (params args : List Nat) : Prop where
  nodup : params.Nodup
  lenEq : params.length = args.length
  pairs : ∀ q a, (q, a) ∈ params.zip args →
    q < slots ∧ defdSrc a ∧ ∃ k, kmap q = some k ∧ kmap a = some k ∧
      (k = .bool ∨ ∃ w, k = .bv w)
  live : ∀ x, defdDst x → x ∈ params ∨ defdSrc x

/-- Well-formed terminator in the typed VC fragment. -/
inductive TermWF (p : Prog) (kmap : Nat → Option Kind) (rank : Nat → Nat)
    (defdAt : Nat → Nat → Prop) (b : Nat) (defd : Nat → Prop) : Term → Prop where
  | halt (loc : String) :
      TermWF p kmap rank defdAt b defd (.halt loc)
  | unreachable (loc : String) :
      TermWF p kmap rank defdAt b defd (.unreachable loc)
  | br (d : Nat) (args : List Nat)
      (hd : d < p.blocks.size)
      (hr : rank d < rank b)
      (hedge : ∀ blkD, p.blocks[d]? = some blkD →
        EdgeWF p.slots kmap defd (defdAt d) blkD.params args) :
      TermWF p kmap rank defdAt b defd (.br d args)
  | condBr (c tb : Nat) (ta : List Nat) (fb : Nat) (fa : List Nat)
      (hcD : defd c) (hc : kmap c = some .bool)
      (htb : tb < p.blocks.size) (hfb : fb < p.blocks.size)
      (hrt : rank tb < rank b) (hrf : rank fb < rank b)
      (hedget : ∀ blkT, p.blocks[tb]? = some blkT →
        EdgeWF p.slots kmap defd (defdAt tb) blkT.params ta)
      (hedgef : ∀ blkF, p.blocks[fb]? = some blkF →
        EdgeWF p.slots kmap defd (defdAt fb) blkF.params fa) :
      TermWF p kmap rank defdAt b defd (.condBr c tb ta fb fa)

/-- Program-level well-formedness in the typed VC fragment. -/
structure ProgWF (p : Prog) (kmap : Nat → Option Kind) (rank : Nat → Nat)
    (defdAt : Nat → Nat → Prop) : Prop where
  nonempty : 0 < p.blocks.size
  entryDef : ∀ x, ¬ defdAt 0 x
  blocks : ∀ b blk, p.blocks[b]? = some blk →
    1 ≤ rank b ∧
    ∃ defdEnd, BodyWF p.slots kmap (defdAt b) blk.body defdEnd ∧
      TermWF p kmap rank defdAt b defdEnd blk.term

/-! ## Total computable typed VC generator -/

/-- Evaluate a supported `PureOp` directly over typed state `σ`. -/
def evalPureTyped? (kmap : Nat → Option Kind) (dst : Nat) (op : PureOp) (args : List Nat)
    (σ : TState kmap) : Option (TState kmap) :=
  match op, args with
  | .const (.bool b), [] => σ.setBool? dst b
  | .const (.bv w x), [] => σ.setBv? dst w x
  | .concat w₁ w₂, [a, b] =>
    match σ.getBv? a w₁, σ.getBv? b w₂ with
    | some xa, some yb => σ.setBv? dst (w₁ + w₂) (xa ++ yb)
    | _, _ => none
  | .icmp pred w, [a, b] =>
    match σ.getBv? a w, σ.getBv? b w with
    | some xa, some yb => σ.setBool? dst (pred.eval xa yb)
    | _, _ =>
      if w = 1 then
        match σ.getBool? a, σ.getBool? b with
        | some xa, some yb => σ.setBool? dst (pred.eval (Bv.ofBool xa) (Bv.ofBool yb))
        | _, _ => none
      else none
  | .boolCmp ne, [a, b] =>
    match σ.getBool? a, σ.getBool? b with
    | some xa, some yb => σ.setBool? dst (if ne then xa != yb else xa == yb)
    | _, _ => none
  | .bin kk w, [a, b] =>
    match σ.getBv? a w, σ.getBv? b w with
    | some xa, some yb => σ.setBv? dst w (kk.eval xa yb)
    | _, _ => none
  | .boolBin kk, [a, b] =>
    match σ.getBool? a, σ.getBool? b with
    | some xa, some yb => σ.setBool? dst (kk.eval xa yb)
    | _, _ => none
  | _, _ => none

/-- Generate a `VC` for an instruction sequence given continuation `cont`. -/
def genBodyVC? (kmap : Nat → Option Kind) : List Instr → TState kmap → Oracle →
    (TState kmap → Option VC) → Option VC
  | [], σ, _, cont => cont σ
  | .pure dst op args _ _ :: is, σ, o, cont =>
    match evalPureTyped? kmap dst op args σ with
    | some σ' => genBodyVC? kmap is σ' o cont
    | none => none
  | .eff (some dst) (.nondet w site) [] _ _ :: is, σ, o, cont =>
    match σ.setBv? dst w (o.scalar site w) with
    | some σ' => genBodyVC? kmap is σ' o cont
    | none => none
  | .eff (some dst) (.nondetBool site) [] _ _ :: is, σ, o, cont =>
    match σ.setBool? dst (o.scalar site 1 == 1#1) with
    | some σ' => genBodyVC? kmap is σ' o cont
    | none => none
  | .eff none .assume [c] _ _ :: is, σ, o, cont =>
    match σ.getBool? c with
    | some b =>
      match genBodyVC? kmap is σ o cont with
      | some vc => some (.guard (b = true) vc)
      | none => none
    | none => none
  | .eff none (.check _) [c] _ _ :: is, σ, o, cont =>
    match σ.getBool? c with
    | some b =>
      match genBodyVC? kmap is σ o cont with
      | some vc => some (.assert (b = true) vc)
      | none => none
    | none => none
  | .eff .. :: _, _, _, _ => none

/-- Simultaneously copy argument slots `args` from `σSrc` into parameter slots `params`
on top of `σAcc`. -/
def bindArgsVC? (kmap : Nat → Option Kind) : List Nat → List Nat → TState kmap → TState kmap →
    Option (TState kmap)
  | [], [], _, σAcc => some σAcc
  | q :: ps, a :: as, σSrc, σAcc =>
    match kmap q, kmap a with
    | some .bool, some .bool =>
      match σSrc.getBool? a with
      | some v =>
        match σAcc.setBool? q v with
        | some σAcc' => bindArgsVC? kmap ps as σSrc σAcc'
        | none => none
      | none => none
    | some (.bv wq), some (.bv wa) =>
      if _ : wq = wa then
        match σSrc.getBv? a wa with
        | some v =>
          match σAcc.setBv? q wa v with
          | some σAcc' => bindArgsVC? kmap ps as σSrc σAcc'
          | none => none
        | none => none
      else none
    | _, _ => none
  | _, _, _, _ => none

/-- Generate the `VC` for a block terminator. -/
def genTermVC? (p : Prog) (kmap : Nat → Option Kind) (tm : Term)
    (σ' : TState kmap) (t : ObjTable) (Q : Unit → ObjTable → Prop)
    (recBlock : Nat → TState kmap → Option VC) : Option VC :=
  match tm with
  | .halt _ => some (.post Q t)
  | .unreachable _ => some .tt
  | .br d args =>
    match p.blocks[d]? with
    | none => none
    | some blkD =>
      match bindArgsVC? kmap blkD.params args σ' σ' with
      | some σ'' => recBlock d σ''
      | none => none
  | .condBr c tb ta fb fa =>
    match σ'.getBool? c, p.blocks[tb]?, p.blocks[fb]? with
    | some condB, some blkT, some blkF =>
      match bindArgsVC? kmap blkT.params ta σ' σ',
            bindArgsVC? kmap blkF.params fa σ' σ' with
      | some σT, some σF =>
        match recBlock tb σT, recBlock fb σF with
        | some vcT, some vcF =>
          some (.both (.guard (condB = true) vcT) (.guard (condB = false) vcF))
        | _, _ => none
      | _, _ => none
    | _, _, _ => none
  | _ => none

/-- Generate a `VC` for block `b` of `p` with block fuel `fuel`. -/
def genBlockVC? (p : Prog) (kmap : Nat → Option Kind) :
    Nat → Nat → TState kmap → Oracle → ObjTable → (Unit → ObjTable → Prop) → Option VC
  | 0, _, _, _, _, _ => none
  | fuel + 1, b, σ, o, t, Q =>
    match p.blocks[b]? with
    | none => none
    | some blk =>
      genBodyVC? kmap blk.body σ o fun σ' =>
        genTermVC? p kmap blk.term σ' t Q fun d σ'' =>
          genBlockVC? p kmap fuel d σ'' o t Q

/-- Generate the whole-program `VC` from block 0 at entry `p.env0`. -/
def genProgVC? (p : Prog) (kmap : Nat → Option Kind) (o : Oracle) (t : ObjTable) : Option VC :=
  genBlockVC? p kmap p.blocks.size 0 (TState.zero kmap) o t (fun _ _ => True)

/-! ## Step correspondence lemmas -/

private theorem rd_of_realizes {slots : Nat} {kmap : Nat → Option Kind} {defd : Nat → Prop}
    {env : Env} {σ : TState kmap} (h : Realizes slots kmap defd env σ)
    {x : Nat} {k : Kind} (hx : defd x) (hk : kmap x = some k) :
    env[x]! = k.toVal (σ.get x k hk) :=
  h.2 x k hx hk

private theorem run'_eff_assume (b : Bool) (k : Val → Sea Unit) (o : Oracle) (t : ObjTable) :
    (EffOp.assume.denote [Val.bool b] k).run' o t =
      if b then (k (.bool true)).run' o t else .error .blocked := by
  cases b <;> rfl

private theorem run'_eff_check (site : Nat) (b : Bool) (k : Val → Sea Unit)
    (o : Oracle) (t : ObjTable) :
    ((EffOp.check site).denote [Val.bool b] k).run' o t =
      if b then (k (.bool true)).run' o t else .error (.failed site) := by
  cases b <;> rfl

private theorem realizes_set {slots : Nat} {kmap : Nat → Option Kind} {defd : Nat → Prop}
    {env : Env} {σ : TState kmap}
    (hreal : Realizes slots kmap defd env σ)
    (dst : Nat) (hdst : dst < slots) {k : Kind} (hk : kmap dst = some k) (v : k.T) :
    Realizes slots kmap (fun x => x = dst ∨ defd x) (env.set! dst (k.toVal v)) (σ.set dst hk v) := by
  have hlt : Nat.blt dst slots = true := by
    change decide (dst < slots) = true
    exact decide_eq_true hdst
  obtain ⟨hsz', hrd', hfr'⟩ := envSet_step hreal.1 hlt
  refine ⟨hsz', fun x kx hx hkx => ?_⟩
  by_cases heq : x = dst
  · subst heq
    have hkeq : kx = k := Option.some.inj (hkx.symm.trans hk)
    subst hkeq
    rw [TState.get_set_self]
    exact hrd'
  · have hxOrig : defd x := hx.elim (fun h => absurd h heq) id
    rw [TState.get_set_ne σ hk hkx v heq]
    exact (hfr'.2 x heq).trans (hreal.2 x kx hxOrig hkx)

private theorem evalPureTyped_sound {slots : Nat} {kmap : Nat → Option Kind} {defd : Nat → Prop}
    {dst : Nat} {op : PureOp} {args : List Nat}
    {env : Env} {σ : TState kmap}
    (hdst : dst < slots)
    (hreal : Realizes slots kmap defd env σ)
    (hop : PureWF kmap defd dst op args) :
    ∃ (σ' : TState kmap) (k : Kind) (hk : kmap dst = some k) (v : k.T),
      evalPureTyped? kmap dst op args σ = some σ' ∧
      σ' = σ.set dst hk v ∧
      op.eval (env.gets args) = .ok (k.toVal v) ∧
      Realizes slots kmap (fun x => x = dst ∨ defd x) (env.set! dst (k.toVal v)) σ' := by
  cases hop with
  | constBool b hk =>
    refine ⟨σ.set dst hk b, .bool, hk, b, ?_, rfl, rfl, realizes_set hreal dst hdst hk b⟩
    simp [evalPureTyped?, TState.setBool?_eq σ dst hk]
  | constBv w x hk =>
    refine ⟨σ.set dst hk x, .bv w, hk, x, ?_, rfl, rfl, realizes_set hreal dst hdst hk x⟩
    simp [evalPureTyped?, TState.setBv?_eq σ dst w hk]
  | concat w₁ w₂ w a b hw haD hbD ha hb hd =>
    have heva := rd_of_realizes hreal haD ha
    have hevb := rd_of_realizes hreal hbD hb
    have hdst' : kmap dst = some (.bv (w₁ + w₂)) := hw ▸ hd
    let xa : BitVec w₁ := σ.get a (.bv w₁) ha
    let yb : BitVec w₂ := σ.get b (.bv w₂) hb
    let res : BitVec (w₁ + w₂) := xa ++ yb
    refine ⟨σ.set dst hdst' res, .bv (w₁ + w₂), hdst', res, ?_, rfl, ?_,
      realizes_set hreal dst hdst hdst' res⟩
    · simp [evalPureTyped?, σ.getBv?_eq a w₁ ha, σ.getBv?_eq b w₂ hb,
        TState.setBv?_eq σ dst (w₁ + w₂) hdst', xa, yb, res]
    · simp only [PureOp.eval, Env.gets, List.map, heva, hevb, Kind.toVal, Val.getBv,
        Except.bind, bind]; rfl
  | icmpBv pred w a b haD hbD ha hb hd =>
    have heva := rd_of_realizes hreal haD ha
    have hevb := rd_of_realizes hreal hbD hb
    let xa : BitVec w := σ.get a (.bv w) ha
    let yb : BitVec w := σ.get b (.bv w) hb
    let res : Bool := pred.eval xa yb
    refine ⟨σ.set dst hd res, .bool, hd, res, ?_, rfl, ?_, realizes_set hreal dst hdst hd res⟩
    · simp [evalPureTyped?, σ.getBv?_eq a w ha, σ.getBv?_eq b w hb,
        TState.setBool?_eq σ dst hd, xa, yb, res]
    · simp [PureOp.eval, Env.gets, heva, hevb, Kind.toVal, Val.getBv, xa, yb, res]; rfl
  | icmpBool pred a b haD hbD ha hb hd =>
    have heva := rd_of_realizes hreal haD ha
    have hevb := rd_of_realizes hreal hbD hb
    let xa : Bool := σ.get a .bool ha
    let yb : Bool := σ.get b .bool hb
    let res : Bool := pred.eval (Bv.ofBool xa) (Bv.ofBool yb)
    have hna : σ.getBv? a 1 = none := by simp [TState.getBv?, ha]
    refine ⟨σ.set dst hd res, .bool, hd, res, ?_, rfl, ?_, realizes_set hreal dst hdst hd res⟩
    · simp [evalPureTyped?, hna, σ.getBool?_eq a ha, σ.getBool?_eq b hb,
        TState.setBool?_eq σ dst hd, xa, yb, res]
    · simp [PureOp.eval, Env.gets, heva, hevb, Kind.toVal, Val.getBv, xa, yb, res]; rfl
  | boolCmp ne a b haD hbD ha hb hd =>
    have heva := rd_of_realizes hreal haD ha
    have hevb := rd_of_realizes hreal hbD hb
    let xa : Bool := σ.get a .bool ha
    let yb : Bool := σ.get b .bool hb
    let res : Bool := if ne then xa != yb else xa == yb
    refine ⟨σ.set dst hd res, .bool, hd, res, ?_, rfl, ?_, realizes_set hreal dst hdst hd res⟩
    · simp [evalPureTyped?, σ.getBool?_eq a ha, σ.getBool?_eq b hb,
        TState.setBool?_eq σ dst hd, xa, yb, res]
    · simp [PureOp.eval, Env.gets, heva, hevb, Kind.toVal, Val.getBool, xa, yb, res]; rfl
  | bin kk w a b haD hbD ha hb hd =>
    have heva := rd_of_realizes hreal haD ha
    have hevb := rd_of_realizes hreal hbD hb
    let xa : BitVec w := σ.get a (.bv w) ha
    let yb : BitVec w := σ.get b (.bv w) hb
    let res : BitVec w := kk.eval xa yb
    refine ⟨σ.set dst hd res, .bv w, hd, res, ?_, rfl, ?_, realizes_set hreal dst hdst hd res⟩
    · simp [evalPureTyped?, σ.getBv?_eq a w ha, σ.getBv?_eq b w hb,
        TState.setBv?_eq σ dst w hd, xa, yb, res]
    · simp [PureOp.eval, Env.gets, heva, hevb, Kind.toVal, Val.getBv, xa, yb, res]; rfl
  | boolBin kk a b haD hbD ha hb hd =>
    have heva := rd_of_realizes hreal haD ha
    have hevb := rd_of_realizes hreal hbD hb
    let xa : Bool := σ.get a .bool ha
    let yb : Bool := σ.get b .bool hb
    let res : Bool := kk.eval xa yb
    refine ⟨σ.set dst hd res, .bool, hd, res, ?_, rfl, ?_, realizes_set hreal dst hdst hd res⟩
    · simp [evalPureTyped?, σ.getBool?_eq a ha, σ.getBool?_eq b hb,
        TState.setBool?_eq σ dst hd, xa, yb, res]
    · simp [PureOp.eval, Env.gets, heva, hevb, Kind.toVal, Val.getBool, xa, yb, res]; rfl

/-- A body's verification condition is exact for its run. It relates the
run of a body to its verification condition, so it does its own induction
on the body. -/
private theorem genBodyVC_spec {slots : Nat} {kmap : Nat → Option Kind}
    {defd defdEnd : Nat → Prop} {is : List Instr}
    {env : Env} {σ : TState kmap} {k : Env → Sea Unit} {Q : Unit → ObjTable → Prop}
    {o : Oracle} {t : ObjTable}
    (hbody : BodyWF slots kmap defd is defdEnd)
    (hreal : Realizes slots kmap defd env σ)
    (cont : TState kmap → Option VC)
    (hcont : ∀ env' σ', Realizes slots kmap defdEnd env' σ' →
      ∃ vc, cont σ' = some vc ∧ (SafePost (k env') Q o t ↔ vc.eval)) :
    ∃ vc, genBodyVC? kmap is σ o cont = some vc ∧
      (SafeBody is env k Q o t ↔ vc.eval) := by
  induction hbody generalizing env σ with
  | nil =>
    simpa [SafeBody, denoteBody, genBodyVC?] using hcont env σ hreal
  | pure dst op args tr loc rest hdst hop _ ih =>
    obtain ⟨σ', kd, hk, v, hevalT, _, hevalC, hreal'⟩ :=
      evalPureTyped_sound hdst hreal hop
    obtain ⟨vc, hvc, hiff⟩ := ih hreal' hcont
    refine ⟨vc, ?_, ?_⟩
    · simp only [genBodyVC?, hevalT, hvc]
    · simpa [SafeBody, denoteBody, Instr.denote, hevalC] using hiff
  | eff dst? op args tr loc rest hdst hop _ ih =>
    cases hop with
    | nondet dst w site hk =>
      have hdst' : dst < slots := hdst dst rfl
      let v : BitVec w := o.scalar site w
      let σ' := σ.set dst hk v
      have hreal' := realizes_set hreal dst hdst' hk v
      obtain ⟨vc, hvc, hiff⟩ := ih hreal' hcont
      refine ⟨vc, ?_, ?_⟩
      · simp only [genBodyVC?, TState.setBv?_eq σ dst w hk]
        exact hvc
      · simpa [SafeBody, denoteBody, Instr.denote, Env.gets, List.map, EffOp.denote,
          Env.setDst, SafePost.bind_eq, Sea.run'_nondet, Kind.toVal, v, σ'] using hiff
    | nondetBool dst site hk =>
      have hdst' : dst < slots := hdst dst rfl
      let v : Bool := o.scalar site 1 == 1#1
      let σ' := σ.set dst hk v
      have hreal' := realizes_set hreal dst hdst' hk v
      obtain ⟨vc, hvc, hiff⟩ := ih hreal' hcont
      refine ⟨vc, ?_, ?_⟩
      · simp only [genBodyVC?, TState.setBool?_eq σ dst hk]
        exact hvc
      · simpa [SafeBody, denoteBody, Instr.denote, Env.gets, List.map, EffOp.denote,
          Env.setDst, Sea.nondetBool, SafePost.bind_eq, Sea.run'_bind, Sea.run'_nondet,
          Sea.run'_pure, Kind.toVal, v, σ'] using hiff
    | assume c hcD hc =>
      have hevc := rd_of_realizes hreal hcD hc
      obtain ⟨vc, hvc, hiff⟩ := ih hreal hcont
      refine ⟨.guard ((σ.get c .bool hc : Bool) = true) vc, ?_, ?_⟩
      · simp only [genBodyVC?, TState.getBool?_eq σ c hc, hvc]; rfl
      · simp only [SafeBody, denoteBody, Instr.denote, Env.gets, List.map, hevc, Kind.toVal,
          VC.eval, SafePost]
        cases hcond : (σ.get c .bool hc : Bool)
        · simp [Sea.Holds, run'_eff_assume]
        · refine ⟨fun h => fun _ => hiff.mp (by simpa [SafePost, Sea.Holds, run'_eff_assume, Env.setDst] using h),
                  fun h => by simpa [SafePost, Sea.Holds, run'_eff_assume, Env.setDst] using hiff.mpr (h rfl)⟩
    | check site c hcD hc =>
      have hevc := rd_of_realizes hreal hcD hc
      obtain ⟨vc, hvc, hiff⟩ := ih hreal hcont
      refine ⟨.assert ((σ.get c .bool hc : Bool) = true) vc, ?_, ?_⟩
      · simp only [genBodyVC?, TState.getBool?_eq σ c hc, hvc]; rfl
      · simp only [SafeBody, denoteBody, Instr.denote, Env.gets, List.map, hevc, Kind.toVal,
          VC.eval, SafePost]
        cases hcond : (σ.get c .bool hc : Bool)
        · simp [Sea.Holds, run'_eff_check]
        · refine ⟨fun h => ⟨rfl, hiff.mp (by simpa [SafePost, Sea.Holds, run'_eff_check, Env.setDst] using h)⟩,
                  fun h => by simpa [SafePost, Sea.Holds, run'_eff_check, Env.setDst] using hiff.mpr h.2⟩

private theorem bindParams_vals_realizes {slots : Nat} {kmap : Nat → Option Kind}
    {ps as : List Nat} {defdSrc defdAcc : Nat → Prop}
    {envSrc envAcc : Env} {σSrc σAcc : TState kmap}
    (hsrc : Realizes slots kmap defdSrc envSrc σSrc)
    (hacc : Realizes slots kmap defdAcc envAcc σAcc)
    (hnodup : ps.Nodup) (hlen : ps.length = as.length)
    (hpairs : ∀ q a, (q, a) ∈ ps.zip as →
      q < slots ∧ defdSrc a ∧ ∃ k, kmap q = some k ∧ kmap a = some k ∧
        (k = .bool ∨ ∃ w, k = .bv w)) :
    ∃ σ', bindArgsVC? kmap ps as σSrc σAcc = some σ' ∧
      Realizes slots kmap (fun x => x ∈ ps ∨ defdAcc x)
        (bindParams ps (envSrc.gets as) envAcc) σ' := by
  induction ps generalizing as envAcc σAcc defdAcc with
  | nil =>
    cases as with
    | nil =>
      refine ⟨σAcc, rfl, hacc.mono (fun x hx => ?_)⟩
      exact hx.elim (fun hm => absurd hm (by simp)) id
    | cons => simp at hlen
  | cons q ps ih =>
    cases as with
    | nil => simp at hlen
    | cons a as =>
      have hpsnodup : ps.Nodup := (List.nodup_cons.mp hnodup).2
      have hlen' : ps.length = as.length := Nat.succ.inj hlen
      obtain ⟨hqlt, haD, k, hkq, hka, hkb⟩ := hpairs q a (by simp)
      have haRead := rd_of_realizes hsrc haD hka
      let v : k.T := σSrc.get a k hka
      let σAcc' : TState kmap := σAcc.set q hkq v
      let envAcc' : Env := envAcc.set! q (k.toVal v)
      have hacc' : Realizes slots kmap (fun x => x = q ∨ defdAcc x) envAcc' σAcc' :=
        realizes_set hacc q hqlt hkq v
      have hpairs' : ∀ q' a', (q', a') ∈ ps.zip as →
          q' < slots ∧ defdSrc a' ∧ ∃ k', kmap q' = some k' ∧ kmap a' = some k' ∧
            (k' = .bool ∨ ∃ w', k' = .bv w') :=
        fun q' a' hm => hpairs q' a' (by simp [hm])
      obtain ⟨σOut, hvcOut, hrealOut⟩ := ih hacc' hpsnodup hlen' hpairs'
      refine ⟨σOut, ?_, ?_⟩
      · rcases hkb with rfl | ⟨w, rfl⟩
        · have hset : σAcc.setBool? q (σSrc.get a .bool hka) =
              some (σAcc.set q hkq (σSrc.get a .bool hka)) :=
            TState.setBool?_eq σAcc q hkq _
          simp only [bindArgsVC?, hkq, hka, TState.getBool?_eq σSrc a hka, hset]
          exact hvcOut
        · have hset : σAcc.setBv? q w (σSrc.get a (.bv w) hka) =
              some (σAcc.set q hkq (σSrc.get a (.bv w) hka)) :=
            TState.setBv?_eq σAcc q w hkq _
          simp only [bindArgsVC?, hkq, hka, ↓reduceDIte, TState.getBv?_eq σSrc a w hka, hset]
          exact hvcOut
      · have heqEnv : bindParams (q :: ps) (envSrc.gets (a :: as)) envAcc =
            bindParams ps (envSrc.gets as) envAcc' := by
          simp [Env.gets, List.map, bindParams, haRead, Kind.toVal, envAcc', v]
        rw [heqEnv]
        exact hrealOut.mono (fun x hx => by
          rcases hx with hm | haccx
          · cases List.mem_cons.mp hm with
            | inl h => exact Or.inr (Or.inl h)
            | inr h => exact Or.inl h
          · exact Or.inr (Or.inr haccx))

private theorem enter_realizes {p : Prog} {kmap : Nat → Option Kind}
    {d : Nat} {blkD : CBlock} {args : List Nat}
    {defdSrc defdDst : Nat → Prop} {env : Env} {σ : TState kmap}
    (hd : p.blocks[d]? = some blkD)
    (hreal : Realizes p.slots kmap defdSrc env σ)
    (hedge : EdgeWF p.slots kmap defdSrc defdDst blkD.params args) :
    ∃ σ', bindArgsVC? kmap blkD.params args σ σ = some σ' ∧
      Realizes p.slots kmap defdDst (p.enter d args env) σ' := by
  obtain ⟨σ', hvc, hreal'⟩ :=
    bindParams_vals_realizes hreal hreal hedge.nodup hedge.lenEq hedge.pairs
  refine ⟨σ', hvc, ?_⟩
  simp only [Prog.enter, hd]
  exact hreal'.mono (fun x hx => hedge.live x hx)

/-! ## Main theorems: coverage & semantic exactness -/

/-- The blocks' verification condition is exact for their run. It relates
the run of the blocks to their verification condition, so it does its own
induction on the fuel. -/
private theorem genBlockVC_spec {p : Prog} {kmap : Nat → Option Kind} {rank : Nat → Nat}
    {defdAt : Nat → Nat → Prop}
    (hwf : ProgWF p kmap rank defdAt)
    {lf fuel b : Nat} {env : Env} {σ : TState kmap}
    {o : Oracle} {t : ObjTable} {Q : Unit → ObjTable → Prop}
    (hfuel : rank b ≤ fuel) (hb : b < p.blocks.size)
    (hreal : Realizes p.slots kmap (defdAt b) env σ) :
    ∃ vc, genBlockVC? p kmap fuel b σ o t Q = some vc ∧
      (SafeAt p lf fuel .top b env Q o t ↔ vc.eval) := by
  induction fuel generalizing b env σ with
  | zero =>
    have hblkSome : p.blocks[b]? = some p.blocks[b] := by simp [hb]
    obtain ⟨hrankPos, _⟩ := hwf.blocks b p.blocks[b] hblkSome
    omega
  | succ fuel ih =>
    have hblkSome : p.blocks[b]? = some p.blocks[b] := by simp [hb]
    obtain ⟨_, defdEnd, hbody, hterm⟩ := hwf.blocks b p.blocks[b] hblkSome
    let blk := p.blocks[b]
    let tailK : Env → Sea Unit := fun env' =>
      match blk.term with
      | .halt _ => Frame.halt .top
      | .unreachable _ => Frame.unreachable .top
      | .br d args => p.denoteBlocks lf fuel .top d (p.enter d args env')
      | .condBr c tb ta fb fa =>
        match env'[c]! with
        | .bool bval =>
          if bval then p.denoteBlocks lf fuel .top tb (p.enter tb ta env')
          else p.denoteBlocks lf fuel .top fb (p.enter fb fa env')
        | _ => fun _ _ => .error .stuck
      | .loop it ins ss xs es head exits _ _ =>
        match Kinds.ofVals xs (env'.gets ins), Kinds.ofVals ss (env'.gets it) with
        | .ok x, .ok s0 => do
          let e ← Sea.loop lf (fun x s => p.denoteBlocks lf fuel (.loop ss es) head
            (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0)) x s0
          Exits.elim es (fun j vs =>
            match exits[j]? with
            | some d => p.denoteBlocks lf fuel .top d (p.enterVals d vs env')
            | none => fun _ _ => .error .stuck) e
        | .error e, _ => fun _ _ => .error e
        | .ok _, .error e => fun _ _ => .error e
      | .next args _ _ => Frame.next .top (env'.gets args)
      | .exit j args _ => Frame.exit .top j (env'.gets args)
      | .box dst dims bb _ next =>
        boxAllOf lf dims env' (bb.denote (bb.base env')) >>= fun v =>
          p.denoteBlocks lf fuel .top next (env'.set! dst (.bool v))
    have hbodyRes := genBodyVC_spec hbody hreal (o := o) (t := t) (Q := Q) (k := tailK)
      (cont := fun σ' => genTermVC? p kmap blk.term σ' t Q fun d σ'' =>
        genBlockVC? p kmap fuel d σ'' o t Q)
      (fun env' σ' hreal' => by
        generalize htm : blk.term = tm at hterm ⊢
        cases hterm with
        | halt loc =>
          refine ⟨.post Q t, ?_, ?_⟩
          · simp [genTermVC?]
          · simp only [tailK, htm, VC.eval]
            rfl
        | unreachable loc =>
          refine ⟨.tt, ?_, ?_⟩
          · simp [genTermVC?]
          · simp [tailK, htm, SafePost, Sea.Holds, Frame.unreachable, Sea.unreachable, VC.eval]
        | br d args hd hrank hedge =>
          have hdSome : p.blocks[d]? = some p.blocks[d] := by simp [hd]
          obtain ⟨σ'', hbind, hreal''⟩ := enter_realizes hdSome hreal' (hedge _ hdSome)
          obtain ⟨vcD, hgenD, ihD⟩ := ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hrank hfuel)) hd hreal''
          refine ⟨vcD, ?_, ?_⟩
          · simp [genTermVC?, hdSome, hbind, hgenD]
          · simp only [tailK, htm]
            exact ihD
        | condBr c tb ta fb fa hcD hc htb hfb hrt hrf hedget hedgef =>
          have htbSome : p.blocks[tb]? = some p.blocks[tb] := by simp [htb]
          have hfbSome : p.blocks[fb]? = some p.blocks[fb] := by simp [hfb]
          obtain ⟨σT, hbindT, hrealT⟩ := enter_realizes htbSome hreal' (hedget _ htbSome)
          obtain ⟨σF, hbindF, hrealF⟩ := enter_realizes hfbSome hreal' (hedgef _ hfbSome)
          obtain ⟨vcT, hgenT, ihT⟩ := ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hrt hfuel)) htb hrealT
          obtain ⟨vcF, hgenF, ihF⟩ := ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hrf hfuel)) hfb hrealF
          have hevc := rd_of_realizes hreal' hcD hc
          refine ⟨.both (.guard ((σ'.get c .bool hc : Bool) = true) vcT)
                        (.guard ((σ'.get c .bool hc : Bool) = false) vcF), ?_, ?_⟩
          · simp only [genTermVC?, TState.getBool?_eq σ' c hc, htbSome, hfbSome,
              hbindT, hbindF, hgenT, hgenF]; rfl
          · simp only [tailK, htm, hevc, Kind.toVal, VC.eval]
            cases hcond : (σ'.get c .bool hc : Bool)
            · dsimp only [SafeAt, Frame.R] at ihF ⊢
              refine ⟨fun h => ⟨fun hc => Bool.noConfusion hc, fun _ => ihF.mp (by simpa using h)⟩,
                      fun h => by simpa using ihF.mpr (h.2 rfl)⟩
            · dsimp only [SafeAt, Frame.R] at ihT ⊢
              refine ⟨fun h => ⟨fun _ => ihT.mp (by simpa using h), fun hc => Bool.noConfusion hc⟩,
                      fun h => by simpa using ihT.mpr (h.1 rfl)⟩)
    obtain ⟨vc, hvc, hiff⟩ := hbodyRes
    refine ⟨vc, ?_, ?_⟩
    · simpa [genBlockVC?, hblkSome, blk] using hvc
    · change SafeBody blk.body env tailK Q o t ↔ vc.eval at hiff
      simp only [SafeAt, Prog.denoteBlocks, hblkSome]
      exact hiff

/-- **Theorem 1 (Block coverage / progress):** every well-formed block with
sufficient rank produces a typed `VC` in `VC` without stalling. -/
theorem block_coverage {p : Prog} {kmap : Nat → Option Kind} {rank : Nat → Nat}
    {defdAt : Nat → Nat → Prop}
    (hwf : ProgWF p kmap rank defdAt)
    {lf fuel b : Nat} {env : Env} {σ : TState kmap}
    {o : Oracle} {t : ObjTable} {Q : Unit → ObjTable → Prop}
    (hfuel : rank b ≤ fuel) (hb : b < p.blocks.size)
    (hreal : Realizes p.slots kmap (defdAt b) env σ) :
    ∃ vc, genBlockVC? p kmap fuel b σ o t Q = some vc :=
  let ⟨vc, hvc, _⟩ := genBlockVC_spec (lf := lf) hwf hfuel hb hreal
  ⟨vc, hvc⟩

/-- **Theorem 2 (Semantic exactness):** whenever `env` realizes `σ` on block
`b`'s defined slots and `fuel ≥ rank b`, `SafeAt` is logically equivalent (`↔`) to
the generated VC `vc.eval`. -/
theorem block_exact {p : Prog} {kmap : Nat → Option Kind} {rank : Nat → Nat}
    {defdAt : Nat → Nat → Prop}
    (hwf : ProgWF p kmap rank defdAt)
    {lf fuel b : Nat} {env : Env} {σ : TState kmap}
    {o : Oracle} {t : ObjTable} {Q : Unit → ObjTable → Prop} {vc : VC}
    (hfuel : rank b ≤ fuel) (hb : b < p.blocks.size)
    (hreal : Realizes p.slots kmap (defdAt b) env σ)
    (hgen : genBlockVC? p kmap fuel b σ o t Q = some vc) :
    SafeAt p lf fuel .top b env Q o t ↔ vc.eval := by
  obtain ⟨vc', hvc', hiff⟩ := genBlockVC_spec (lf := lf) hwf hfuel hb hreal
  rw [hgen] at hvc'
  cases hvc'
  exact hiff

/-- Entry-level coverage & exactness equivalence: `Prog.denoteAt` holds if and
only if the generated typed VC holds for every `(o, t)` (and `genProgVC?`
always produces `some`). -/
theorem safe_iff_vc {p : Prog} {kmap : Nat → Option Kind} {rank : Nat → Nat}
    {defdAt : Nat → Nat → Prop}
    (hwf : ProgWF p kmap rank defdAt) (hsz : rank 0 ≤ p.blocks.size) (lf : Nat) :
    Sea.Safe (p.denoteAt lf) ↔
      ∀ o t, ∃ vc, genProgVC? p kmap o t = some vc ∧ vc.eval := by
  have hreal0 : Realizes p.slots kmap (defdAt 0) p.env0 (TState.zero kmap) :=
    (realizes_env0 p kmap (TState.zero kmap)).mono (fun x hx => absurd hx (hwf.entryDef x))
  rw [Sea.safe_iff_run]
  constructor
  · intro hsafe o t
    obtain ⟨vc, hvc, hiff⟩ := genBlockVC_spec (lf := lf) hwf hsz hwf.nonempty hreal0
    refine ⟨vc, hvc, ?_⟩
    exact hiff.mp (Sea.Holds.intro (fun _ _ _ => trivial) (hsafe o t))
  · intro hvc o t e he
    obtain ⟨vc, hgen, heval⟩ := hvc o t
    have hex := block_exact (lf := lf) hwf hsz hwf.nonempty hreal0 hgen
    have hsat := hex.mpr heval
    exact hsat.error he

end SeaBed.Sym.Exact
