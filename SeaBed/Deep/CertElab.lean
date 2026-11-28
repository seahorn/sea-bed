import Lean
import SeaBed.Deep.Cert
import SeaBed.Deep.Check
import SeaBed.Deep.Parse
import SeaBed.Deep.PassivePrint

/-!
# A proof-producing compiler for one-block programs (spike)

`sea_cert_chain <ns> <n>` (a synthetic chain of `n` adds),
`sea_cert_file <ns> "<prog.generic.mlir>"` (a checked sea program) and
`sea_cert_prog <ns> <term>` (a term of type `Prog`) take
a core program `p : Prog` with one block that ends in `halt`, cut its
ops into chunks of `sea_cert.chunk` ops (250), and add, each as an
`Expr` that the kernel checks (`addDecl`):

* for each chunk `c`:
  * `<ns>.Rc : List Instr`, the ops from the chunk on,
    `[i, …] ++ <ns>.R(c+1)`;
  * `<ns>.wfc : Cert.WF slots <ns>.Rc b`: the ops write increasing
    slots;
  * `<ns>.cc (o : Oracle) (t : ObjTable) (k : Except Outcome Unit)
    (v… : the values it takes from earlier chunks) : Except Outcome
    Unit`, the shallow term of the chunk: a `have` per value and per
    check (`k' := chk k g`), then the next chunk with the table, the
    checks and the values it takes (the last one: `chk k (.ok ())`);
  * `<ns>.sc : ∀ o ρ X t k v…, Rd ρ a (.bv 64 v) → … → St o ρ X
    <ns>.Rc t k → chk X.2 (.ok ()) = <ns>.cc o t k v…`: the chunk's
    term is the checks of its ops, on any environment `ρ` that holds
    the values it takes. A constant of an earlier chunk is not an
    argument: the chunk writes it out where it is used, and takes only
    its fact `Rd ρ a (.bv 64 c)` (a hypothesis that mentions no
    argument costs the kernel nothing to pass; an argument costs it the
    binders after it);
* `<ns>.A : Prog`, the program, with body `<ns>.R0`;
* `<ns>.bb0 o t := <ns>.c0 o t (.ok ())`;
* `<ns>.cert : ∀ o t, (A.denote o t).map (·.1) = bb0 o t`, from
  `Cert.single_halt`, `Cert.single_sat` and `<ns>.s0`.

The proof of `<ns>.sc` is one flat telescope under its binders: after
the lets of an op, one `have` for a `Cert.Stp` (the op's slot holds its
value in `ρ`, and the state at the remaining ops), which is one
application of a lemma `Cert.S.*` to the op, the rest of the chunk and
the `Rd` facts of the operands; it ends with `<ns>.s(c+1)` on the
values the next chunk takes.

## Why chunks

The kernel checks a `let` telescope in linear time when the type of its
body does not mention the lets, and not otherwise: at every `have` that
the type does not use it rebuilds the part of the type that mentions an
earlier let (`local_ctx::mk_binding`), and unfolding the lets of a
definition (to compare `chk k_N …` with `bb0 o t`) substitutes them one
at a time. Both cost the sum, over the values, of the distance from a
value's let to its last use. In a chunk that distance is at most the
chunk; between chunks a value is an argument. With one telescope for
the whole block, the nki gather N64 program (8,922 ops) takes 35 s for
the certificate and the last step fails on the kernel's recursion
depth; in chunks it takes 3 s in all.

A theorem's type must also stay small: the kernel checks the type as it
is given and the proof after sharing common subterms
(`sharecommon_persistent_fn` in `environment::add_theorem`), so a term
that occurs in both is two terms to the type checker's caches, which
compare them structurally on every lookup. Hence `<ns>.Rc` are
constants.

Only the ops of the test programs are covered (`pureStep`, `effStep`).
-/

namespace SeaBed.Deep.Cert.Elab

open Lean Meta Elab Command
open SeaBed.Deep.PassivePrint (binKName boolKName predName)

abbrev Ty := SeaBed.Deep.PassivePrint.Ty
def l0 : Level := .zero
def l1 : Level := .succ .zero

register_option sea_cert.chunk : Nat := {
  defValue := 250
  descr := "sea_cert: the number of ops in a chunk of the body"
}
register_option sea_cert.stats : Bool := {
  defValue := false
  descr := "sea_cert: log the counts and the times (kernel times need Elab.async false)"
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
    let prf ← app r.lem (bs ++ r.xs)
    modify fun (s : S) => { s with tcur := r.t' }
    if let some g := r.guard then
      let kn := s.kn + 1
      let k ← addVal (Name.mkSimple s!"k{kn}") excT (chkE s.kcur g)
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

/-- Close `decls; body` under binders `(name, type, fvar)`, as lambdas
or as a Pi. -/
def mkClosed (bs : Array (Name × Expr × Expr)) (decls : Array Decl) (body : Expr) (lam : Bool) :
    Expr := Id.run do
  let mut lvl : Std.HashMap FVarId Nat := {}
  for h : i in [0:bs.size] do lvl := lvl.insert bs[i].2.2.fvarId! i
  let mut acc := mkTele lvl bs.size decls body true
  for j in [0:bs.size] do
    let i := bs.size - 1 - j
    let (n, ty, _) := bs[i]!
    acc := if lam then .lam n (toB lvl i ty) acc .default else .forallE n (toB lvl i ty) acc .default
  return acc

/-! ## The program and the certificate -/

structure Stats where
  ops : Nat := 0
  chunks : Nat := 0
  vals : Nat := 0
  haves : Nat := 0
  checks : Nat := 0
  maxLive : Nat := 0
  maxFacts : Nat := 0
  buildMs : Nat := 0
  listMs : Nat := 0
  wfMs : Nat := 0
  defMs : Nat := 0
  thmMs : Nat := 0
  topMs : Nat := 0

def timeDecl (decl : Declaration) : CoreM Nat := do
  let t0 ← IO.monoMsNow
  addDecl decl
  return (← IO.monoMsNow) - t0

def mkThm (name : Name) (type value : Expr) : Declaration :=
  .thmDecl { name := name, levelParams := [], type := type, value := value }

def mkDef (env : Environment) (name : Name) (type value : Expr) (isAbbrev := false) : Declaration :=
  .defnDecl { name := name, levelParams := [], type := type, value := value,
              hints := if isAbbrev then .abbrev else .regular (getMaxHeight env value + 1),
              safety := .safe }

def argsOf : Instr → List Nat
  | .pure _ _ args .. => args
  | .eff _ _ args .. => args

def dstOf : Instr → Option Nat
  | .pure d .. => some d
  | .eff d .. => d

/-- The value of a constant op: a later chunk writes it out again
instead of taking it as an argument. -/
def constVal : Instr → Option Expr
  | .pure _ (.const (.bv w x)) [] .. => some (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w)
      (mkNatLit x.toNat))
  | .pure _ (.const (.bool b)) [] .. => some (boolE b)
  | _ => none

def certify (ns : Name) (p : Prog) : CommandElabM Unit := do
  let some blk := p.blocks[0]? | throwError "sea_cert: no block"
  unless p.blocks.size == 1 do throwError "sea_cert: the spike takes one block"
  let .halt loc := blk.term | throwError "sea_cert: the spike takes a block that ends in halt"
  let K := max 1 (sea_cert.chunk.get (← getOptions))
  let stats ← liftTermElabM do
    let tStart ← IO.monoMsNow
    let body := blk.body.toArray
    let n := body.size
    if n == 0 then throwError "sea_cert: the spike takes a block with ops"
    let m := (n + K - 1) / K
    let mut stats : Stats := { ops := n, chunks := m }
    -- pass 1: the terms of the ops and the types of the slots, by a dry
    -- run of the steps
    let ((ops, slotTy), s1) ← ((do
      let o ← fresh; let t0 ← fresh; let ρ ← fresh
      modify fun (s : S) => { s with o := o, t0 := t0, ρ := ρ, tcur := t0 }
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
      let tys := (← get).slots.fold (init := ({} : Std.HashMap Nat Ty)) fun acc d si =>
        acc.insert d si.ty
      return (ops, tys)) : B _).run {}
    let mut lems := s1.lems
    -- the values a chunk takes from the chunks before it
    let mut defChunk : Std.HashMap Nat Nat := {}
    let mut constOf : Std.HashMap Nat Expr := {}
    for h : i in [0:n] do
      if let some d := dstOf body[i] then
        defChunk := defChunk.insert d (i / K)
        if let some v := constVal body[i] then constOf := constOf.insert d v
    let mut liveIn : Array (Array Nat) := Array.replicate (m + 1) #[]
    for cj in [0:m] do
      let c := m - 1 - cj
      let mut need : Std.HashSet Nat := {}
      for a in liveIn[c + 1]! do
        if defChunk.getD a 0 < c then need := need.insert a
      for i in [c * K : min n (c * K + K)] do
        for a in argsOf body[i]! do
          if defChunk.getD a 0 < c then need := need.insert a
      liveIn := liveIn.set! c (need.toArray.qsort (· < ·))
      let nvals := (need.toArray.filter fun a => !constOf.contains a).size
      stats := { stats with maxLive := max stats.maxLive nvals,
                            maxFacts := max stats.maxFacts need.size }
    unless liveIn[0]!.isEmpty do throwError "sea_cert: a slot is read before it is written"
    -- shared terms
    let nil := mkApp (mkConst ``List.nil [l0]) instrT
    let listT := mkApp (mkConst ``List [l0]) instrT
    let rName (c : Nat) := ns ++ Name.mkSimple s!"R{c}"
    let wName (c : Nat) := ns ++ Name.mkSimple s!"wf{c}"
    let cName (c : Nat) := ns ++ Name.mkSimple s!"c{c}"
    let sName (c : Nat) := ns ++ Name.mkSimple s!"s{c}"
    let RC (c : Nat) : Expr := if c < m then mkConst (rName c) else nil
    let slotsE := mkNatLit p.slots
    let hiE := slotsE
    let rflTrue := mkApp2 (mkConst ``Eq.refl [l1]) (mkConst ``Bool) (mkConst ``Bool.true)
    let oracleT := mkConst ``SeaBed.Oracle
    let envT := mkConst ``SeaBed.Deep.Env
    let xT := mkApp2 (mkConst ``Prod [l0, l0]) tableT excT
    -- `chk X.2 (.ok ())` as `St.done` writes it
    let mut doneT := (← getConstInfo ``St.done).type
    while doneT.isForall do doneT := doneT.bindingBody!
    let okU := doneT.appArg!.appArg!
    let sndFn := doneT.appFn!.appArg!.appFn!.appArg!.appFn!
    let mut bounds : Array Nat := #[0]
    for i in body do
      let b := bounds.back!
      bounds := bounds.push (match dstOf i with
        | some d => d + 1
        | none => b)
    stats := { stats with buildMs := (← IO.monoMsNow) - tStart }
    for cj in [0:m] do
      let c := m - 1 - cj
      let tB ← IO.monoMsNow
      let lo := c * K
      let hi := min n (lo + K)
      let RE := RC (c + 1)
      -- the ops of the chunk: `is` after each op, and `i :: is` at each op
      let mut tails : Array Expr := Array.replicate (hi - lo) nil
      let mut fulls : Array Expr := Array.replicate (hi - lo) nil
      let mut tl := nil
      for j in [0:hi - lo] do
        let i := hi - 1 - j
        tails := tails.set! (i - lo) tl
        tl := mkApp3 (mkConst ``List.cons [l0]) instrT ops[i]! tl
        fulls := fulls.set! (i - lo) tl
      let rValue := appendE tl RE
      -- wf, from the end of the chunk
      let wfT (L : Expr) (b : Nat) := mkApp3 (mkConst ``WF) hiE L (mkNatLit b)
      let mut wdecls : Array Decl := #[]
      let wadd (wdecls : Array Decl) (type value : Expr) : Array Decl × Expr :=
        let fv : FVarId := ⟨Name.mkNum `_wf wdecls.size⟩
        (wdecls.push { fv, name := `w, type, value, isVal := false }, mkFVar fv)
      let wNext := if c + 1 < m then mkConst (wName (c + 1))
        else mkApp2 (mkConst ``WF.nil) hiE (mkNatLit bounds[n]!)
      let (wd, w0) := wadd wdecls (wfT (appendE nil RE) bounds[hi]!)
        (mkApp4 (mkConst ``WF.next) RE hiE (mkNatLit bounds[hi]!) wNext)
      wdecls := wd
      let mut w := w0
      for j in [0:hi - lo] do
        let i := hi - 1 - j
        let isE := tails[i - lo]!
        let iE := ops[i]!
        let bE := mkNatLit bounds[i]!
        -- `ArgsOk b hi args`, one operand at a time, from the last
        let mut haE := mkApp2 (mkConst ``ArgsOk.nil) bE hiE
        let mut asE := mkApp (mkConst ``List.nil [l0]) natT
        for a in (argsOf body[i]!).reverse.toArray do
          haE := mkApp6 (mkConst ``ArgsOk.cons) bE hiE (mkNatLit a) asE rflTrue haE
          asE := mkApp3 (mkConst ``List.cons [l0]) natT (mkNatLit a) asE
        let xs : List (Name × Expr) := [(`hi, hiE), (`b, bE),
          (`b', mkNatLit bounds[i + 1]!), (`is, isE), (`R, RE), (`hc, rflTrue), (`h, w),
          (`ha, haE),
          (`op, iE.getArg! 1), (`args, iE.getArg! 2), (`tr, iE.getArg! 3), (`loc, iE.getArg! 4)]
        let (prf, s') ← ((match body[i]! with
          | .pure d .. => app ``WF.pure ((`d, mkNatLit d) :: xs)
          | .eff (some d) .. => app ``WF.effSome ((`d, mkNatLit d) :: xs)
          | .eff none .. => app ``WF.effNone xs) : B _).run { lems }
        lems := s'.lems
        let (wd, w') := wadd wdecls (wfT (appendE fulls[i - lo]! RE) bounds[i]!) prf
        wdecls := wd; w := w'
      let wfType := wfT (RC c) bounds[lo]!
      let wfValue := mkTele {} 0 wdecls w true
      -- the chunk's def and its theorem
      let live := liveIn[c]!
      let nextLive := liveIn[c + 1]!
      let ((defType, defValue, thmType, thmValue, nvals, nhaves, nchecks), s') ← ((do
        let o ← fresh; let ρ ← fresh; let X ← fresh; let t ← fresh; let k ← fresh
        -- a value from an earlier chunk is an argument, a constant is
        -- written out again; each comes with its `Rd` fact
        let mut xs : Array Expr := #[]
        let mut hs : Array Expr := #[]
        for a in live do
          match constOf[a]? with
          | some v => xs := xs.push v
          | none => xs := xs.push (← fresh)
        for _ in live do hs := hs.push (← fresh)
        let st ← fresh
        modify fun (s : S) => { s with o := o, t0 := t, ρ := ρ, X := X, okU := okU, tcur := t,
                                       kcur := k, st := st }
        let mut defBs : Array (Name × Expr × Expr) := #[(`o, oracleT, o), (`t, tableT, t),
          (`k, excT, k)]
        let mut thmBs : Array (Name × Expr × Expr) := #[(`o, oracleT, o), (`ρ, envT, ρ),
          (`X, xT, X), (`t, tableT, t), (`k, excT, k)]
        let mut hBs : Array (Name × Expr × Expr) := #[]
        for h : j in [0:live.size] do
          let a := live[j]
          let some ty := slotTy[a]? | throwError "sea_cert: slot {a} has no type"
          let nm := Name.mkSimple s!"v{a}"
          unless constOf.contains a do
            defBs := defBs.push (nm, tyExpr ty, xs[j]!)
            thmBs := thmBs.push (nm, tyExpr ty, xs[j]!)
          hBs := hBs.push (`h, ← rdT a (wrap ty xs[j]!), hs[j]!)
          modify fun (s : S) =>
            { s with slots := s.slots.insert a { val := xs[j]!, ty := ty, rd := hs[j]! } }
        thmBs := thmBs ++ hBs
        thmBs := thmBs.push (`st, ← stT (RC c), st)
        -- the state at the first op: `R c` unfolded
        let st0 ← addPrf (← stT rValue) st
        modify fun (s : S) => { s with st := st0 }
        for i in [lo:hi] do
          step body[i]! tails[i - lo]! RE
        let s ← get
        let stN ← addPrf (← stT RE)
          (← app ``St.next [(`o, o), (`ρ, ρ), (`X, X), (`R, RE), (`t, s.tcur), (`k, s.kcur),
            (`st, s.st)])
        let lhsE := chkE (mkApp sndFn X) okU
        let goal := mkApp3 (mkConst ``Eq [l1]) excT lhsE
          (mkAppN (mkConst (cName c)) (#[o, t, k] ++ xs.filter (·.isFVar)))
        let mut final := default
        let mut defBody := default
        if c + 1 < m then
          let mut vals : Array Expr := #[]
          let mut rds : Array Expr := #[]
          for a in nextLive do
            let si ← operand a
            unless constOf.contains a do vals := vals.push si.val
            rds := rds.push si.rd
          final := mkAppN (mkConst (sName (c + 1)))
            (#[o, ρ, X, s.tcur, s.kcur] ++ vals ++ rds ++ #[stN])
          defBody := mkAppN (mkConst (cName (c + 1))) (#[o, s.tcur, s.kcur] ++ vals)
        else
          final ← app ``St.done [(`o, o), (`ρ, ρ), (`X, X), (`t, s.tcur), (`k, s.kcur),
            (`st, stN)]
          defBody := chkE s.kcur okU
        let prf := mkApp2 (mkConst ``id [l0]) goal final
        let s ← get
        let valDecls := s.decls.filter (·.isVal)
        return (mkClosed defBs #[] excT false, mkClosed defBs valDecls defBody true,
          mkClosed thmBs #[] goal false, mkClosed thmBs s.decls prf true,
          valDecls.size, s.decls.size - valDecls.size, s.kn)) : B _).run { lems }
      lems := s'.lems
      let tK ← IO.monoMsNow
      let env ← getEnv
      let listMs ← timeDecl (mkDef env (rName c) listT rValue (isAbbrev := true))
      let wfMs ← timeDecl (mkThm (wName c) wfType wfValue)
      let defMs ← timeDecl (mkDef (← getEnv) (cName c) defType defValue)
      let thmMs ← timeDecl (mkThm (sName c) thmType thmValue)
      stats := { stats with
        vals := stats.vals + nvals, haves := stats.haves + nhaves + wdecls.size,
        checks := stats.checks + nchecks, buildMs := stats.buildMs + (tK - tB),
        listMs := stats.listMs + listMs, wfMs := stats.wfMs + wfMs,
        defMs := stats.defMs + defMs, thmMs := stats.thmMs + thmMs }
    -- the program, `bb0` and the theorem
    let tB ← IO.monoMsNow
    let o := mkFVar ⟨`_cert_o⟩
    let t := mkFVar ⟨`_cert_t⟩
    let paramsE := listNat blk.params
    let obsE := mkList (mkApp2 (mkConst ``Prod [l0, l0]) natT (mkConst ``String))
      (blk.observe.map fun (x, l) =>
        mkApp4 (mkConst ``Prod.mk [l0, l0]) natT (mkConst ``String) (mkNatLit x) (mkStrLit l))
    let bodyC := RC 0
    let wfC := mkConst (wName 0)
    let shArgs := #[slotsE, hiE, paramsE, obsE, bodyC, mkStrLit loc, wfC, rflTrue, o, t]
    let satArgs := #[slotsE, hiE, bodyC, wfC, rflTrue, o, t]
    let envE := mkApp4 (mkConst ``envOf) o slotsE bodyC t
    let eqT ← instantiateForall (← getConstInfo ``single_halt).type shArgs
    let rhs0 := eqT.appArg!
    let lhs' := eqT.appFn!.appArg!
    let resT := eqT.appFn!.appFn!.appArg!
    let xE := rhs0.appFn!.appArg!.appArg!
    let progE := lhs'.appArg!.appFn!.appFn!.appArg!
    let aC := mkConst (ns ++ `A)
    let lhsA := mkApp lhs'.appFn! (mkApp3 (mkConst ``Prog.denote) aC o t)
    let (stInit, _) ← ((app ``St.init [(`o, o), (`ρ, envE), (`is, bodyC), (`t, t),
      (`h, mkAppN (mkConst ``single_sat) satArgs)]) : B _).run { lems }
    let c0 := mkApp3 (mkConst (cName 0)) o t okU
    let s0 := mkAppN (mkConst (sName 0)) #[o, envE, xE, t, okU, stInit]
    let bbC := mkApp2 (mkConst (ns ++ `bb0)) o t
    let goalA := mkApp3 (mkConst ``Eq [l1]) resT lhsA bbC
    let prf := mkApp2 (mkConst ``id [l0]) goalA
      (mkApp6 (mkConst ``Eq.trans [l1]) resT lhs' rhs0 c0 (mkAppN (mkConst ``single_halt) shArgs) s0)
    let bs : Array (Name × Expr × Expr) := #[(`o, oracleT, o), (`t, tableT, t)]
    let tK ← IO.monoMsNow
    let aMs ← timeDecl (mkDef (← getEnv) (ns ++ `A) (mkConst ``Prog) progE)
    let bbMs ← timeDecl (mkDef (← getEnv) (ns ++ `bb0) (mkClosed bs #[] excT false)
      (mkClosed bs #[] c0 true))
    let certMs ← timeDecl (mkThm (ns ++ `cert) (mkClosed bs #[] goalA false)
      (mkClosed bs #[] prf true))
    pure { stats with buildMs := stats.buildMs + (tK - tB), topMs := aMs + bbMs + certMs }
  if sea_cert.stats.get (← getOptions) then
    logInfo m!"sea_cert {ns}: {stats.ops} ops in {stats.chunks} chunks, {stats.vals} lets ({stats.checks} checks), {stats.haves} proof steps, at most {stats.maxLive} values and {stats.maxFacts} facts into a chunk; build {stats.buildMs} ms; kernel: lists {stats.listMs} ms, wf {stats.wfMs} ms, defs {stats.defMs} ms, theorems {stats.thmMs} ms, top {stats.topMs} ms"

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
syntax (name := seaCertProg) "sea_cert_prog " ident term : command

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

/-- `sea_cert_prog <ns> <p>`: the program is the value of the term `p :
Prog` (evaluated by the compiler; the theorem is about `<ns>.A`). -/
@[command_elab seaCertProg] unsafe def elabProg : CommandElab := fun stx => do
  let p ← liftTermElabM do
    let e ← Term.elabTermEnsuringType stx[2] (mkConst ``Prog)
    Term.synthesizeSyntheticMVarsNoPostponing
    evalExpr Prog (mkConst ``Prog) (← instantiateMVars e)
  certify stx[1].getId p

end SeaBed.Deep.Cert.Elab
