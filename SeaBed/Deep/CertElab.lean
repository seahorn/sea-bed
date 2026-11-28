import Lean
import SeaBed.Deep.Cert
import SeaBed.Deep.Check
import SeaBed.Deep.Parse
import SeaBed.Deep.PassivePrint

/-!
# A proof-producing compiler for one-block programs (spike)

`sea_cert_chain <ns> <n>` (a synthetic chain of `n` adds) and
`sea_cert_file <ns> "<prog.generic.mlir>"` (a checked sea program) take
a core program `p : Prog` with one block that ends in `halt` and add

* `<ns>.body : List Instr`, the block's ops in chunks,
  `c₁ ++ (c₂ ++ … ++ [])`, and `<ns>.A : Prog`, the program;
* `<ns>.wf`, the proof that the block writes increasing slots
  (`Cert.WF`);
* `<ns>.bb0 (o : Oracle) (t : ObjTable) : Except Outcome Unit`, the
  shallow term: a `have` per value and per check, as
  `SeaBed.Deep.PassiveElab` builds it;
* `<ns>.cert_tel : ∀ o t, let v₁ := e₁; …; let k_N := …;
  (A.denote o t).map (·.1) = chk k_N (.ok ())`, the certificate, with
  the lets of `bb0` that the checks use in front of the equation;
* `<ns>.cert : ∀ o t, (A.denote o t).map (·.1) = bb0 o t`, from
  `cert_tel` by unfolding `bb0` and its lets (option `sea_cert.bridge`).

Every declaration is built as an `Expr` and checked by the kernel
(`addDecl`). The proof of `cert_tel` is one flat telescope: after the
lets of an op, a `have` for `Cert.Rd ρ dst v` (the op's slot holds its
value in the final environment `ρ`) and a `have` for the next
`Cert.St` (the equations and checks of the remaining ops), each one
application of a lemma of `SeaBed.Deep.Cert` to the op, the rest of the
block and the `Rd` facts of the operands. See `SeaBed.Deep.Cert` for
why this is linear for the kernel.

Only the ops of the test programs are covered (`pureStep`, `effStep`).
-/

namespace SeaBed.Deep.Cert.Elab

open Lean Meta Elab Command
open SeaBed.Deep.PassivePrint (binKName boolKName predName)

abbrev Ty := SeaBed.Deep.PassivePrint.Ty
def l0 : Level := .zero
def l1 : Level := .succ .zero

register_option sea_cert.chunk : Nat := {
  defValue := 1000
  descr := "sea_cert: the number of ops in a chunk of the body"
}
register_option sea_cert.bridge : Bool := {
  defValue := true
  descr := "sea_cert: also add <ns>.cert (unfolds the lets of bb0)"
}

instance : Inhabited Instr := ⟨.eff none .assume [] false ""⟩

/-! ## Terms -/

def natT : Expr := mkConst ``Nat
def instrT : Expr := mkConst ``SeaBed.Deep.Instr
def excT : Expr := mkApp2 (mkConst ``Except [l0, l0]) (mkConst ``SeaBed.Outcome)
  (mkConst ``Unit)

def mkList (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun a acc => mkApp3 (mkConst ``List.cons [l0]) ty a acc)
    (mkApp (mkConst ``List.nil [l0]) ty)

def listNat (xs : List Nat) : Expr := mkList natT (xs.map mkNatLit)

def boolE (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)

def optNat : Option Nat → Expr
  | some d => mkApp2 (mkConst ``Option.some [l0]) natT (mkNatLit d)
  | none => mkApp (mkConst ``Option.none [l0]) natT

def tyExpr : Ty → Expr
  | .bool => mkConst ``Bool
  | .bv w => mkApp (mkConst ``BitVec) (mkNatLit w)
  | .ptr => mkConst ``SeaBed.Ptr
  | .mem => mkConst ``SeaBed.Mem

/-- The `Val` of a typed value. -/
def wrap : Ty → Expr → Expr
  | .bool, e => mkApp (mkConst ``Val.bool) e
  | .bv w, e => mkApp2 (mkConst ``Val.bv) (mkNatLit w) e
  | .ptr, e => mkApp (mkConst ``Val.ptr) e
  | .mem, e => mkApp (mkConst ``Val.mem) e

def tableT : Expr := mkConst ``SeaBed.ObjTable
def pairT : Expr := mkApp2 (mkConst ``Prod [l0, l0]) (mkConst ``SeaBed.Ptr) tableT

/-! ## The builder -/

/-- A `let` or `have` of a telescope, over the fvars of earlier ones. -/
structure Decl where
  fv : FVarId
  name : Name
  type : Expr
  value : Expr
  isVal : Bool
  deriving Inhabited

/-- What is known of a slot: its typed value, and the proof that the
final environment holds it. -/
structure SlotInfo where
  val : Expr
  ty : Ty
  rd : Expr

structure S where
  next : Nat := 0
  decls : Array Decl := #[]
  slots : Std.HashMap Nat SlotInfo := {}
  lems : Std.HashMap Name (Array Name) := {}
  o : Expr := default
  t0 : Expr := default
  ρ : Expr := default
  X : Expr := default
  okU : Expr := default
  tcur : Expr := default
  kcur : Expr := default
  st : Expr := default
  kn : Nat := 0
  tn : Nat := 0
  an : Nat := 0

abbrev B := StateT S MetaM

def fresh : B Expr := do
  let s ← get
  set { s with next := s.next + 1 }
  return mkFVar ⟨Name.mkNum `_cert s.next⟩

def addDeclB (name : Name) (type value : Expr) (isVal : Bool) : B Expr := do
  let fv ← fresh
  modify fun (s : S) => { s with decls := s.decls.push { fv := fv.fvarId!, name, type, value, isVal } }
  return fv

def addVal (name : Name) (type value : Expr) : B Expr := addDeclB name type value true
def addPrf (type value : Expr) : B Expr := addDeclB `h type value false

/-- A lemma applied to its arguments, given by binder name. -/
def app (n : Name) (args : List (Name × Expr)) : B Expr := do
  let bs ← match (← get).lems[n]? with
    | some bs => pure bs
    | none =>
      let mut ty := (← getConstInfo n).type
      let mut bs := #[]
      while ty.isForall do
        bs := bs.push ty.bindingName!
        ty := ty.bindingBody!
      modify fun (s : S) => { s with lems := s.lems.insert n bs }
      pure bs
  let mut r := mkConst n
  for b in bs do
    match args.lookup b with
    | some e => r := mkApp r e
    | none => throwError "sea_cert: lemma {n}: no argument for {b}"
  return r

def operand (x : Nat) : B SlotInfo := do
  match (← get).slots[x]? with
  | some s => return s
  | none => throwError "sea_cert: slot {x} is read before it is written"

def expect (x : Nat) (ty : Ty) : B SlotInfo := do
  let s ← operand x
  unless s.ty == ty do throwError "sea_cert: slot {x} : {s.ty.text} where {ty.text} is expected"
  return s

def appendE (xs ys : Expr) : Expr :=
  let l := mkApp (mkConst ``List [l0]) instrT
  mkApp6 (mkConst ``HAppend.hAppend [l0, l0, l0]) l l l
    (mkApp2 (mkConst ``instHAppendOfAppend [l0]) l
      (mkApp (mkConst ``List.instAppend [l0]) instrT)) xs ys

def stT (L : Expr) : B Expr := do
  let s ← get
  return mkAppN (mkConst ``St) #[s.o, s.ρ, s.X, L, s.tcur, s.kcur]

def rdT (d : Nat) (w : Expr) : B Expr := do
  return mkApp3 (mkConst ``Rd) (← get).ρ (mkNatLit d) w

def chkE (k g : Expr) : Expr := mkApp2 (mkConst ``SeaBed.Passive.chk) k g

/-- The arguments every step lemma takes. -/
def base (d : Option Nat) (opE argsE trE locE isE RE : Expr) : B (List (Name × Expr)) := do
  let s ← get
  return [(`o, s.o), (`ρ, s.ρ), (`X, s.X), (`is, isE), (`R, RE), (`t, s.tcur), (`k, s.kcur),
    (`d, mkNatLit (d.getD 0)), (`dst, optNat d), (`tr, trE), (`loc, locE), (`args, argsE),
    (`op, opE), (`st, s.st)]

/-- A pure op: its term, its value, the type of its value, and the
lemma of its step with the lemma's own arguments. -/
def pureStep (op : PureOp) (args : List Nat) :
    B (Expr × Expr × Ty × Name × List (Name × Expr)) := do
  match op, args with
  | .const (.bv w x), [] =>
    let v := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit x.toNat)
    return (mkApp (mkConst ``PureOp.const) (wrap (.bv w) v), v, .bv w, ``S.const,
      [(`x, wrap (.bv w) v)])
  | .const (.bool b), [] =>
    let v := boolE b
    return (mkApp (mkConst ``PureOp.const) (wrap .bool v), v, .bool, ``S.const,
      [(`x, wrap .bool v)])
  | .bin k w, [a, b] =>
    let sa ← expect a (.bv w); let sb ← expect b (.bv w)
    let kE := mkConst (Name.str ``BinK (PassivePrint.binKName k))
    return (mkApp2 (mkConst ``PureOp.bin) kE (mkNatLit w),
      mkApp4 (mkConst ``BinK.eval) (mkNatLit w) kE sa.val sb.val, .bv w, ``S.bin,
      [(`a, mkNatLit a), (`b, mkNatLit b), (`kk, kE), (`w, mkNatLit w),
       (`x, sa.val), (`y, sb.val), (`ha, sa.rd), (`hb, sb.rd)])
  | .boolBin k, [a, b] =>
    let sa ← expect a .bool; let sb ← expect b .bool
    let kE := mkConst (Name.str ``BoolK (PassivePrint.boolKName k))
    return (mkApp (mkConst ``PureOp.boolBin) kE,
      mkApp3 (mkConst ``BoolK.eval) kE sa.val sb.val, .bool, ``S.boolBin,
      [(`a, mkNatLit a), (`b, mkNatLit b), (`kk, kE),
       (`x, sa.val), (`y, sb.val), (`ha, sa.rd), (`hb, sb.rd)])
  | .icmp p w, [a, b] =>
    let sa ← expect a (.bv w); let sb ← expect b (.bv w)
    let pE := mkConst (Name.str ``SeaBed.Sea.Pred (PassivePrint.predName p))
    return (mkApp2 (mkConst ``PureOp.icmp) pE (mkNatLit w),
      mkApp4 (mkConst ``SeaBed.Sea.Pred.eval) (mkNatLit w) pE sa.val sb.val, .bool, ``S.icmp,
      [(`a, mkNatLit a), (`b, mkNatLit b), (`p, pE), (`w, mkNatLit w),
       (`x, sa.val), (`y, sb.val), (`ha, sa.rd), (`hb, sb.rd)])
  | .sext src w, [a] =>
    let sa ← expect a (.bv src)
    return (mkApp2 (mkConst ``PureOp.sext) (mkNatLit src) (mkNatLit w),
      mkApp3 (mkConst ``BitVec.signExtend) (mkNatLit src) (mkNatLit w) sa.val, .bv w, ``S.sext,
      [(`a, mkNatLit a), (`src, mkNatLit src), (`w, mkNatLit w), (`x, sa.val), (`ha, sa.rd)])
  | .ptrAdd, [a, b] =>
    let sa ← expect a .ptr; let sb ← expect b (.bv 64)
    return (mkConst ``PureOp.ptrAdd, mkApp2 (mkConst ``SeaBed.Ptr.add) sa.val sb.val, .ptr,
      ``S.ptrAdd,
      [(`a, mkNatLit a), (`b, mkNatLit b), (`p, sa.val), (`x, sb.val),
       (`ha, sa.rd), (`hb, sb.rd)])
  | _, _ => throwError "sea_cert: the spike does not cover {reprStr op} with {args.length} operands"

/-- What an op with an effect gives: its term, the lets of its value
(the `Val` it writes and its slot's value and type, if it has one), the
table after it, its check (`none`: it passes), and the lemma of its
step with the lemma's own arguments. -/
structure EffRes where
  opE : Expr
  W : Expr
  slot : Option (Expr × Ty)
  t' : Expr
  guard : Option Expr
  lem : Name
  xs : List (Name × Expr)

def effStep (dst : Option Nat) (op : EffOp) (args : List Nat) : B EffRes := do
  let s ← get
  let o := s.o; let t := s.tcur
  let vname := Name.mkSimple s!"v{dst.getD 0}"
  match op, args with
  | .nondet w site, [] =>
    let v ← addVal vname (tyExpr (.bv w))
      (mkApp3 (mkConst ``SeaBed.Oracle.scalar) o (mkNatLit site) (mkNatLit w))
    return { opE := mkApp2 (mkConst ``EffOp.nondet) (mkNatLit w) (mkNatLit site),
             W := wrap (.bv w) v, slot := some (v, .bv w), t' := t, guard := none,
             lem := ``S.nondet, xs := [(`site, mkNatLit site), (`w, mkNatLit w)] }
  | .memNondet site, [] =>
    let v ← addVal vname (tyExpr .mem) (mkApp2 (mkConst ``SeaBed.Passive.memNondet) o (mkNatLit site))
    return { opE := mkApp (mkConst ``EffOp.memNondet) (mkNatLit site),
             W := wrap .mem v, slot := some (v, .mem), t' := t, guard := none,
             lem := ``S.memNondet, xs := [(`site, mkNatLit site)] }
  | .alloca site, [a] =>
    let sa ← expect a (.bv 64)
    let tn := s.tn + 1
    modify fun (s : S) => { s with tn }
    let r ← addVal (Name.mkSimple s!"r{tn}") pairT
      (mkApp4 (mkConst ``SeaBed.ObjTable.alloc) t (mkConst ``SeaBed.ObjKind.stack) sa.val
        (mkNatLit site))
    let t' ← addVal (Name.mkSimple s!"t{tn}") tableT
      (mkApp3 (mkConst ``Prod.snd [l0, l0]) (mkConst ``SeaBed.Ptr) tableT r)
    let v ← addVal vname (tyExpr .ptr)
      (mkApp3 (mkConst ``Prod.fst [l0, l0]) (mkConst ``SeaBed.Ptr) tableT r)
    return { opE := mkApp (mkConst ``EffOp.alloca) (mkNatLit site),
             W := wrap .ptr v, slot := some (v, .ptr), t', guard := none, lem := ``S.alloca,
             xs := [(`site, mkNatLit site), (`a, mkNatLit a), (`x, sa.val), (`ha, sa.rd)] }
  | .load n, [a, b] =>
    let sa ← expect a .mem; let sb ← expect b .ptr
    let v ← addVal vname (tyExpr (.bv (8 * n)))
      (mkApp3 (mkConst ``SeaBed.Mem.readBytes) sa.val sb.val (mkNatLit n))
    return { opE := mkApp (mkConst ``EffOp.load) (mkNatLit n),
             W := wrap (.bv (8 * n)) v, slot := some (v, .bv (8 * n)), t' := t,
             guard := some (mkApp4 (mkConst ``SeaBed.Guard.load) t sa.val sb.val (mkNatLit n)),
             lem := ``S.load,
             xs := [(`n, mkNatLit n), (`a, mkNatLit a), (`b, mkNatLit b),
               (`m, sa.val), (`p, sb.val), (`ha, sa.rd), (`hb, sb.rd)] }
  | .memmove tracked, [a, b, c, e, f] =>
    let sa ← expect a .mem; let sb ← expect b .ptr; let sc ← expect c .mem
    let se ← expect e .ptr; let sf ← expect f (.bv 64)
    let v ← addVal vname (tyExpr .mem)
      (mkApp6 (mkConst ``SeaBed.Total.memmove) sa.val sb.val sc.val se.val sf.val (boolE tracked))
    return { opE := mkApp (mkConst ``EffOp.memmove) (boolE tracked),
             W := wrap .mem v, slot := some (v, .mem), t' := t,
             guard := some (mkApp4 (mkConst ``SeaBed.Guard.memmove) t sb.val se.val sf.val),
             lem := ``S.memmove,
             xs := [(`tracked, boolE tracked), (`a, mkNatLit a),
               (`b, mkNatLit b), (`c, mkNatLit c), (`e, mkNatLit e), (`f, mkNatLit f),
               (`m, sa.val), (`p, sb.val), (`src, sc.val), (`q, se.val), (`x, sf.val),
               (`ha, sa.rd), (`hb, sb.rd), (`hc, sc.rd), (`he, se.rd), (`hf, sf.rd)] }
  | .check n, [a] =>
    let sa ← expect a .bool
    return { opE := mkApp (mkConst ``EffOp.check) (mkNatLit n),
             W := wrap .bool (boolE true), slot := none, t' := t,
             guard := some (mkApp2 (mkConst ``SeaBed.Guard.check) (mkNatLit n) sa.val),
             lem := ``S.check,
             xs := [(`n, mkNatLit n), (`a, mkNatLit a), (`x, sa.val), (`ha, sa.rd)] }
  | _, _ => throwError "sea_cert: the spike does not cover {reprStr op} with {args.length} operands"

/-- The term of an op (no proof): used for the program and for `wf`. -/
def instrE (i : Instr) (opE : Expr) : Expr :=
  match i with
  | .pure d _ args tr loc =>
    mkAppN (mkConst ``Instr.pure) #[mkNatLit d, opE, listNat args, boolE tr, mkStrLit loc]
  | .eff d _ args tr loc =>
    mkAppN (mkConst ``Instr.eff) #[optNat d, opE, listNat args, boolE tr, mkStrLit loc]

def stpT (d : Nat) (W L : Expr) : B Expr := do
  let s ← get
  return mkAppN (mkConst ``Stp) #[s.o, s.ρ, s.X, mkNatLit d, W, L, s.tcur, s.kcur]

def stpRd (p : Expr) : Expr := .proj ``Stp 0 p
def stpSt (p : Expr) : Expr := .proj ``Stp 1 p

/-- The lets and the have of one op, at the ops `i :: is ++ R`. -/
def step (i : Instr) (isE RE : Expr) : B Unit := do
  let L := appendE isE RE
  match i with
  | .pure d op args tr loc =>
    let (opE, value, ty, lem, xs) ← pureStep op args
    let bs ← base (some d) opE (listNat args) (boolE tr) (mkStrLit loc) isE RE
    let v ← addVal (Name.mkSimple s!"v{d}") (tyExpr ty) value
    let W := wrap ty v
    let p ← addPrf (← stpT d W L) (← app lem (bs ++ xs))
    modify fun (s : S) => { s with st := stpSt p,
                                   slots := s.slots.insert d { val := v, ty := ty, rd := stpRd p } }
  | .eff dst op args tr loc =>
    let r ← effStep dst op args
    let bs ← base dst r.opE (listNat args) (boolE tr) (mkStrLit loc) isE RE
    let s ← get
    let mut prf ← app r.lem (bs ++ r.xs)
    modify fun (s : S) => { s with tcur := r.t' }
    if let some g := r.guard then
      let first := s.kn == 0
      let kn := s.kn + 1
      let k ← addVal (Name.mkSimple s!"k{kn}") excT (if first then g else chkE s.kcur g)
      if first then
        let fs := [(`o, s.o), (`ρ, s.ρ), (`X, s.X), (`is, L), (`t, r.t'), (`g, g),
          (`d, mkNatLit (dst.getD 0)), (`w, r.W), (`st, prf), (`s, prf)]
        prf ← app (if dst.isSome then ``Stp.first else ``St.first) fs
      modify fun (s : S) => { s with kcur := k, kn }
    match dst, r.slot with
    | some d, some (v, ty) =>
      let p ← addPrf (← stpT d r.W L) prf
      modify fun (s : S) => { s with st := stpSt p,
                                     slots := s.slots.insert d { val := v, ty := ty, rd := stpRd p } }
    | _, _ =>
      let st ← addPrf (← stT L) prf
      modify fun (s : S) => { s with st }

/-! ## Telescopes -/

/-- Replace the fvars of `e` by the bound variables of a telescope:
`lvl` is the position of each fvar's binder, `depth` the number of
binders around `e`. -/
partial def toB (lvl : Std.HashMap FVarId Nat) (depth : Nat) (e : Expr) : Expr :=
  go e 0
where
  go (x : Expr) (off : Nat) : Expr :=
    if !x.hasFVar then x
    else match x with
      | .fvar f => .bvar (depth + off - 1 - lvl[f]!)
      | .app f a => .app (go f off) (go a off)
      | .lam n t b bi => .lam n (go t off) (go b (off + 1)) bi
      | .forallE n t b bi => .forallE n (go t off) (go b (off + 1)) bi
      | .letE n t v b nd => .letE n (go t off) (go v off) (go b (off + 1)) nd
      | .mdata m b => .mdata m (go b off)
      | .proj s i b => .proj s i (go b off)
      | _ => x

/-- `let d₁; …; let dₙ; body`, after `start` binders. -/
def mkTele (lvl : Std.HashMap FVarId Nat) (start : Nat) (decls : Array Decl) (body : Expr)
    (nondep : Bool) : Expr := Id.run do
  let mut lvl := lvl
  for h : i in [0:decls.size] do lvl := lvl.insert decls[i].fv (start + i)
  let mut acc := toB lvl (start + decls.size) body
  for j in [0:decls.size] do
    let i := decls.size - 1 - j
    let d := decls[i]!
    acc := .letE d.name (toB lvl (start + i) d.type) (toB lvl (start + i) d.value) acc nondep
  return acc

/-- The fvars of a small term. -/
def fvarsOf (e : Expr) (acc : Std.HashSet FVarId) : Std.HashSet FVarId :=
  (e.foldConsts acc fun _ a => a) |> fun acc =>
    Id.run do
      let mut acc := acc
      let mut stack := #[e]
      while !stack.isEmpty do
        let x := stack.back!
        stack := stack.pop
        if !x.hasFVar then continue
        match x with
        | .fvar f => acc := acc.insert f
        | .app f a => stack := (stack.push f).push a
        | _ => pure ()
      return acc

/-! ## The program and the certificate -/

structure Stats where
  ops : Nat
  vals : Nat
  haves : Nat
  checks : Nat
  buildMs : Nat
  aMs : Nat
  wfMs : Nat
  bbMs : Nat
  certMs : Nat
  bridgeMs : Nat

def timeDecl (decl : Declaration) : CoreM Nat := do
  let t0 ← IO.monoMsNow
  addDecl decl
  return (← IO.monoMsNow) - t0

def certify (ns : Name) (p : Prog) : CommandElabM Unit := do
  let some blk := p.blocks[0]? | throwError "sea_cert: no block"
  unless p.blocks.size == 1 do throwError "sea_cert: the spike takes one block"
  let .halt loc := blk.term | throwError "sea_cert: the spike takes a block that ends in halt"
  let chunk := max 1 (sea_cert.chunk.get (← getOptions))
  let bridge := sea_cert.bridge.get (← getOptions)
  let stats ← liftTermElabM do
    let t0 ← IO.monoMsNow
    let body := blk.body.toArray
    let n := body.size
    let (res, s) ← ((do
      let o ← fresh; let t0 ← fresh; let ρ ← fresh; let h ← fresh; let hr ← fresh
      modify fun (s : S) => { s with o := o, t0 := t0, ρ := ρ, tcur := t0 }
      -- the ops' terms need the ops' steps (the typed operands): build
      -- the steps with placeholders for the rest of the block first
      -- pass 1: the terms of the ops, by a dry run of the steps
      let saved ← get
      let mut ops : Array Expr := #[]
      for i in body do
        match i with
        | .pure d op args _ _ =>
          let (opE, value, ty, _, _) ← pureStep op args
          let v ← addVal `v (tyExpr ty) value
          modify fun (s : S) => { s with slots := s.slots.insert d { val := v, ty := ty, rd := v } }
          ops := ops.push (instrE i opE)
        | .eff dst op args _ _ =>
          let r ← effStep dst op args
          if let (some d, some (v, ty)) := (dst, r.slot) then
            modify fun (s : S) => { s with slots := s.slots.insert d { val := v, ty := ty, rd := v } }
          modify fun (s : S) => { s with tcur := r.t' }
          ops := ops.push (instrE i r.opE)
      set { saved with lems := (← get).lems }
      -- the body in chunks, and the rest of the block at every op
      let nil := mkApp (mkConst ``List.nil [l0]) instrT
      let nchunks := (n + chunk - 1) / chunk
      let mut rests : Array Expr := Array.replicate (nchunks + 1) nil  -- R after chunk c
      let mut tails : Array Expr := Array.replicate (n + 1) nil       -- `is` after op i
      let mut fulls : Array Expr := Array.replicate (n + 1) nil       -- `i :: is` at op i
      let mut R := nil
      for cj in [0:nchunks] do
        let c := nchunks - 1 - cj
        rests := rests.set! (c + 1) R
        let lo := c * chunk
        let hi := min n (lo + chunk)
        let mut tl := nil
        for j in [0:hi - lo] do
          let i := hi - 1 - j
          tails := tails.set! i tl
          tl := mkApp3 (mkConst ``List.cons [l0]) instrT ops[i]! tl
          fulls := fulls.set! i tl
        R := appendE tl R
      let bodyE := R
      -- the program
      let slotsE := mkNatLit p.slots
      let paramsE := listNat blk.params
      let obsE := mkList (mkApp2 (mkConst ``Prod [l0, l0]) natT (mkConst ``String))
        (blk.observe.map fun (x, l) =>
          mkApp4 (mkConst ``Prod.mk [l0, l0]) natT (mkConst ``String) (mkNatLit x)
            (mkStrLit l))
      let locE := mkStrLit loc
      -- wf, from the end
      let hiE := slotsE
      let mut bounds : Array Nat := #[0]
      for i in body do
        let b := bounds.back!
        bounds := bounds.push (match i with
          | .pure d .. => d + 1
          | .eff (some d) .. => d + 1
          | .eff none .. => b)
      let rflTrue := mkApp2 (mkConst ``Eq.refl [l1]) (mkConst ``Bool) (mkConst ``Bool.true)
      let wfT (L : Expr) (b : Nat) := mkApp3 (mkConst ``WF) hiE L (mkNatLit b)
      let mut wdecls : Array Decl := #[]
      let wadd (wdecls : Array Decl) (type value : Expr) : Array Decl × Expr :=
        let fv : FVarId := ⟨Name.mkNum `_wf wdecls.size⟩
        (wdecls.push { fv, name := `w, type, value, isVal := false }, mkFVar fv)
      let (wd, w0) := wadd wdecls (wfT nil bounds[n]!)
        (mkApp2 (mkConst ``WF.nil) hiE (mkNatLit bounds[n]!))
      wdecls := wd
      let mut w := w0
      for cj in [0:nchunks] do
        let c := nchunks - 1 - cj
        let RE := rests[c + 1]!
        let lo := c * chunk
        let hi := min n (lo + chunk)
        let (wd, w') := wadd wdecls (wfT (appendE nil RE) bounds[hi]!)
          (mkApp4 (mkConst ``WF.next) RE hiE (mkNatLit bounds[hi]!) w)
        wdecls := wd; w := w'
        for j in [0:hi - lo] do
          let i := hi - 1 - j
          let isE := tails[i]!
          let iE := ops[i]!
          let L := appendE fulls[i]! RE
          let bE := mkNatLit bounds[i]!
          let argSlots : List Nat := match body[i]! with
            | .pure _ _ args .. => args
            | .eff _ _ args .. => args
          -- `ArgsOk b hi args`, one operand at a time, from the last
          let mut haE := mkApp2 (mkConst ``ArgsOk.nil) bE hiE
          let mut asE := mkApp (mkConst ``List.nil [l0]) natT
          for a in argSlots.reverse.toArray do
            haE := mkApp6 (mkConst ``ArgsOk.cons) bE hiE (mkNatLit a) asE rflTrue haE
            asE := mkApp3 (mkConst ``List.cons [l0]) natT (mkNatLit a) asE
          let xs : List (Name × Expr) := [(`hi, hiE), (`b, bE),
            (`b', mkNatLit bounds[i + 1]!), (`is, isE), (`R, RE), (`hc, rflTrue), (`h, w),
            (`ha, haE),
            (`op, iE.getArg! 1), (`args, iE.getArg! 2), (`tr, iE.getArg! 3), (`loc, iE.getArg! 4)]
          let prf ← match body[i]! with
            | .pure d .. => app ``WF.pure ((`d, mkNatLit d) :: xs)
            | .eff (some d) .. => app ``WF.effSome ((`d, mkNatLit d) :: xs)
            | .eff none .. => app ``WF.effNone xs
          let (wd, w') := wadd wdecls (wfT L bounds[i]!) prf
          wdecls := wd; w := w'
      let bodyC := mkConst (ns ++ `body)
      let wfType := wfT bodyC 0
      let wfValue := mkTele {} 0 wdecls w true
      -- single_sat and single_halt, at the environment `ρ`
      let o := (← get).o; let t0 := (← get).t0; let ρ := (← get).ρ
      let wfC := mkConst (ns ++ `wf)
      let shArgs := #[slotsE, hiE, paramsE, obsE, bodyC, locE, wfC, rflTrue, o, t0]
      let satArgs := #[slotsE, hiE, bodyC, wfC, rflTrue, o, t0]
      let envE := mkApp4 (mkConst ``envOf) o slotsE bodyC t0
      let absρ (e : Expr) : Expr := e.replace fun x => if x == envE then some ρ else none
      let eqP := absρ (← instantiateForall (← getConstInfo ``single_halt).type shArgs)
      let satP := absρ (← instantiateForall (← getConstInfo ``single_sat).type satArgs)
      let envT := mkConst ``SeaBed.Deep.Env
      let rhs0 := eqP.appArg!
      let lhs' := eqP.appFn!.appArg!
      let resT := eqP.appFn!.appFn!.appArg!
      let okU := rhs0.appArg!
      let X := rhs0.appFn!.appArg!.appArg!
      let progE := lhs'.appArg!.appFn!.appFn!.appArg!
      let aC := mkConst (ns ++ `A)
      let lhsA := mkApp lhs'.appFn! (mkApp3 (mkConst ``Prog.denote) aC o t0)
      modify fun (s : S) => { s with X, okU, kcur := okU }
      -- the steps
      let st0 ← addPrf (← stT bodyE)
        (← app ``St.init [(`o, o), (`ρ, ρ), (`is, bodyC), (`t, t0), (`h, h)])
      modify fun (s : S) => { s with st := st0 }
      for c in [0:nchunks] do
        let RE := rests[c + 1]!
        let lo := c * chunk
        let hi := min n (lo + chunk)
        for i in [lo:hi] do
          step body[i]! tails[i]! RE
        let s ← get
        let st ← addPrf (← stT RE)
          (← app ``St.next [(`o, o), (`ρ, ρ), (`X, X), (`R, RE), (`t, s.tcur), (`k, s.kcur),
            (`st, s.st)])
        modify fun (s : S) => { s with st }
      let s ← get
      let rhsK := chkE s.kcur okU
      let done ← app ``St.done [(`o, o), (`ρ, ρ), (`X, X), (`t, s.tcur), (`k, s.kcur), (`st, s.st)]
      let finalEq := mkApp6 (mkConst ``Eq.trans [l1]) resT lhs' rhs0 rhsK hr done
      let goalA := mkApp3 (mkConst ``Eq [l1]) resT lhsA rhsK
      let final := mkApp2 (mkConst ``id [l0]) goalA finalEq
      -- the lets the goal uses, as the kernel keeps them in the type
      let mut used : Std.HashSet FVarId := fvarsOf rhsK {}
      for j in [0:s.decls.size] do
        let d := s.decls[s.decls.size - 1 - j]!
        if d.isVal && used.contains d.fv then used := fvarsOf d.value used
      let usedDecls := s.decls.filter fun d => d.isVal && used.contains d.fv
      let valDecls := s.decls.filter (·.isVal)
      let lvl2 : Std.HashMap FVarId Nat := ({} : Std.HashMap FVarId Nat) |>.insert o.fvarId! 0
        |>.insert t0.fvarId! 1
      let lvl5 := lvl2.insert ρ.fvarId! 2 |>.insert h.fvarId! 3 |>.insert hr.fvarId! 4
      let oracleT := mkConst ``SeaBed.Oracle
      let closeOT (e : Expr) (lam : Bool) : Expr :=
        if lam then .lam `o oracleT (.lam `t tableT e .default) .default
        else .forallE `o oracleT (.forallE `t tableT e .default) .default
      -- C: the statement under `o t`
      let C := mkTele lvl2 2 usedDecls goalA false
      let inner := mkTele lvl5 5 s.decls final true
      let lam3 := Expr.lam `ρ envT (.lam `hs (toB lvl5 3 satP) (.lam `hr (toB lvl5 4 eqP) inner
        .default) .default) .default
      let prf := mkApp3 lam3 (toB lvl2 2 envE) (toB lvl2 2 (mkAppN (mkConst ``single_sat) satArgs))
        (toB lvl2 2 (mkAppN (mkConst ``single_halt) shArgs))
      let certType := closeOT C false
      let certValue := closeOT prf true
      let bbValue := closeOT (mkTele lvl2 2 valDecls rhsK true) true
      let bbType := closeOT excT false
      let bridgeType := closeOT (toB lvl2 2
        (mkApp3 (mkConst ``Eq [l1]) resT lhsA (mkApp2 (mkConst (ns ++ `bb0)) o t0))) false
      pure (bodyE, progE, wfType, wfValue, bbType, bbValue, certType, certValue, bridgeType,
        valDecls.size, s.decls.size - valDecls.size, s.kn)) : B _).run {}
    let _ := s
    let (bodyE, progE, wfType, wfValue, bbType, bbValue, certType, certValue, bridgeType, vals, haves,
      checks) := res
    let t1 ← IO.monoMsNow
    let env ← getEnv
    let mkDef (name : Name) (type value : Expr) : Declaration :=
      .defnDecl { name := name, levelParams := [], type := type, value := value,
                  hints := .regular (getMaxHeight env value + 1), safety := .safe }
    let mkThm (name : Name) (type value : Expr) : Declaration :=
      .thmDecl { name := name, levelParams := [], type := type, value := value }
    let listT := mkApp (mkConst ``List [l0]) instrT
    let bodyName := ns ++ `body
    let bodyDecl : Declaration :=
      .defnDecl { name := bodyName, levelParams := [], type := listT, value := bodyE,
                  hints := .abbrev, safety := .safe }
    let bodyMs ← timeDecl bodyDecl
    let aMs ← timeDecl (mkDef (ns ++ `A) (mkConst ``Prog) progE)
    let aMs := aMs + bodyMs
    let wfMs ← timeDecl (mkThm (ns ++ `wf) wfType wfValue)
    let bbMs ← timeDecl (mkDef (ns ++ `bb0) bbType bbValue)
    let certMs ← timeDecl (mkThm (ns ++ `cert_tel) certType certValue)
    let bridgeMs ← if bridge then
        timeDecl (mkThm (ns ++ `cert) bridgeType (mkConst (ns ++ `cert_tel)))
      else pure 0
    pure ({ ops := n, vals, haves, checks, buildMs := t1 - t0, aMs, wfMs, bbMs, certMs,
            bridgeMs } : Stats)
  logInfo m!"sea_cert {ns}: {stats.ops} ops, {stats.vals} lets ({stats.checks} checks), {stats.haves} proof steps; build {stats.buildMs} ms; kernel: A {stats.aMs} ms, wf {stats.wfMs} ms, bb0 {stats.bbMs} ms, cert_tel {stats.certMs} ms, cert (bridge) {stats.bridgeMs} ms"

/-! ## Commands -/

/-- A chain of `n` adds on 64 bits, from a nondet and a constant, then
an assert on the last two. -/
def chainProg (n : Nat) : Prog :=
  let adds := (List.range n).map fun i =>
    Instr.pure (i + 2) (.bin .add 64) [i + 1, i] false s!"{i + 3}:1"
  { slots := n + 3
    blocks := #[{
      params := []
      observe := []
      body := [.eff (some 0) (.nondet 64 0) [] false "1:1",
               .pure 1 (.const (.bv 64 1)) [] false "2:1"] ++ adds ++
              [.pure (n + 2) (.icmp .ult 64) [n, n + 1] false "0:1",
               .eff none (.check 0) [n + 2] false "0:2"]
      term := .halt "0:3" }] }

syntax (name := seaCertChain) "sea_cert_chain " ident num : command
syntax (name := seaCertFile) "sea_cert_file " ident str : command

@[command_elab seaCertChain] def elabChain : CommandElab := fun stx => do
  certify stx[1].getId (chainProg stx[2].toNat)

@[command_elab seaCertFile] def elabFile : CommandElab := fun stx => do
  let some path := stx[2].isStrLit? | throwUnsupportedSyntax
  let text ← IO.FS.readFile path
  match parsePrograms text with
  | .error e => throwError "sea_cert: parse error {e}"
  | .ok ps =>
    let some prog := ps[0]? | throwError "sea_cert: no sea.program"
    let r := checkProgram prog
    let some core := r.prog | throwError "sea_cert: unsupported {r.problems.toList.eraseDups}"
    certify stx[1].getId core

end SeaBed.Deep.Cert.Elab
