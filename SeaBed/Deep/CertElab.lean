import Lean
import SeaBed.Deep.CertOps
import SeaBed.Deep.Check
import SeaBed.Deep.Parse
import SeaBed.Deep.PassivePrint

/-!
# A proof-producing compiler for one-block programs

`sea_cert_chain <ns> <n>` (a synthetic chain of `n` adds),
`sea_cert_file <ns> "<prog.generic.mlir>"` (a checked sea program) and
`sea_cert_prog <ns> <term>` (a term of type `Prog`) take
a core program `p : Prog` with one block that ends in `halt`, cut its
ops into chunks of `sea_cert.chunk` ops (250), and add, each as an
`Expr` that the kernel checks (`addDecl`):

* for each chunk `c`:
  * `<ns>.Rc : List Instr`, the ops from the chunk on,
    `i :: … :: <ns>.R(c+1)`;
  * `<ns>.wfc : Cert.WF hi <ns>.Rc b`: the ops write increasing slots
    and read none they write (one `Cert.WF.*` per op, nested); with
    `sea_cert.native`, only `<ns>.wf0`, from `Cert.wfB_sound` and one
    evaluation of `Cert.wfB` by compiled code (`Lean.Meta.nativeEqTrue`,
    the mechanism of `native_decide`: it adds an axiom);
  * `<ns>.cc (o : Oracle) (t : ObjTable) (k : Except Outcome Unit)
    (v… : the values it takes from earlier chunks) : Except Outcome
    Unit`, the shallow term of the chunk: a `have` per value and per
    check (`k' := chk k g`), then the next chunk with the table, the
    checks and the values it takes (the last one: the terminator's
    term, `chk k (.ok ())` for `halt`);
  * `<ns>.sc : ∀ o ρ X t k v…, Rd ρ a (.bv 64 v) → … → (extra
    hypotheses) → St o ρ X <ns>.Rc t k → G o ρ X (<ns>.cc o t k v…)`:
    the chunk's term is the outcome of its ops (`G`, the conclusion, is
    a parameter of the builder: `chk X.2 (.ok ()) = ·` for a block that
    ends in `halt`), on any environment `ρ` that holds the values it
    takes. A constant of an earlier chunk is not an argument: the chunk
    writes it out where it is used, and takes only its fact `Rd ρ a
    (.bv 64 c)`;
* `<ns>.A : Prog`, the program, with body `<ns>.R0`;
* `<ns>.bb0 o t := <ns>.c0 o t (.ok ())`;
* `<ns>.cert : ∀ o t, (P.denote o t).map (·.1) = bb0 o t`, from
  `Cert.single_halt`, `<ns>.wf0` and `<ns>.s0`, where `P` is the user's
  term for `sea_cert_prog` (the kernel checks that `<ns>.A` unfolds to
  it) and `<ns>.A` for the other two commands.

What is trusted: for `sea_cert_prog`, nothing beyond the kernel and
`Prog.denote` (a re-encoding bug in the builder makes the kernel reject
the theorem). For `sea_cert_file`, the parser and the checker that
produce the core program, and a check of the elaborator after `<ns>.A`
is added: `<ns>.A`, compiled and evaluated, equals (`BEq`) that core
program, else an error. For `sea_cert_chain`, the same check against
`chainProg n`.

The proof of `<ns>.sc` is one flat telescope under its binders: after
the lets of an op, one `have` of `Rd ρ d w ∧ St o ρ X L t' k'` (the op's
slot holds its value in `ρ`, and the state at the remaining ops), which
is one application of a step lemma `Cert.S.*` (its interface is in
`SeaBed.Deep.Cert`); it ends with `<ns>.s(c+1)` on the values the next
chunk takes, or with the terminator's proof in the last chunk.

## Why chunks

The kernel checks a `let` telescope in linear time when the type of its
body does not mention the lets, and not otherwise: at every `have` that
the type does not use it rebuilds the part of the type that mentions an
earlier let (`local_ctx::mk_binding`), and unfolding the lets of a
definition (to compare the end of the telescope with `cc o t k v…`)
substitutes them one at a time. Both cost the sum, over the values, of
the distance from a value's let to its last use. In a chunk that
distance is at most the chunk; between chunks a value is an argument.

A theorem's type must also stay small: the kernel checks the type as it
is given and the proof after sharing common subterms
(`sharecommon_persistent_fn` in `environment::add_theorem`), so a term
that occurs in both is two terms to the type checker's caches, which
compare them structurally on every lookup. Hence `<ns>.Rc` are
constants.

## Costs

The kernel's work per op is the step's application and the op's
`WF.*` application; each argument that differs from the previous ops'
costs it about 5-10 µs (it instantiates the rest of the lemma's type
and caches the prefix), so the lemmas take few such arguments (the
interface of the step lemmas is in `SeaBed.Deep.Cert`). Nat literals
are raw literals (`mkRawNatLit`), not `OfNat.ofNat` terms: the kernel
compares raw literals at once and decides `Nat.ble` on them by GMP,
where an `OfNat.ofNat` term is unfolded first. Proving `WF` by compiled
code (`sea_cert.native`) is slower than the kernel proof: the compiler
must compile the lists of ops first.

## For other terminators and blocks

`certifyBlock` takes the chunk conclusion `G`, the terminator's proof
at the end of the last chunk (from the state `St o ρ X [] t k` and the
facts of the slots it reads), extra hypotheses of every chunk theorem
that are passed on unchanged (such as `ρ.size = N`), extra slots
that the terminator reads (they are live to the end of the body), and
the slots the block reads from before it, with their types (the
arguments of the first chunk); `SeaBed.Deep.CertMultiElab` uses them
for programs with several blocks.

Ops: every constructor of `PureOp` and `EffOp` (`pureStep`, `effStep`;
the step lemmas are in `SeaBed.Deep.Cert` and `SeaBed.Deep.CertOps`).
An operand that the op converts is first made a converted fact: a size,
length or offset narrower than 64 bits or an `i1` (`Cert.U64`), an
index of `sea.ptr.index` (`Cert.I64`); an `i1` operand of `sea.icmp`,
`sea.zext` or `sea.sext` has its own lemma. Not covered, with a
message: `sea.concat` and `sea.extract` of an `i1`, and `sea.ptr.index`
with more than two indices.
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
register_option sea_cert.native : Bool := {
  defValue := false
  descr := "sea_cert: prove well-formedness by compiled code (an axiom per block, as native_decide adds) instead of in the kernel"
}

local instance : Inhabited Instr := ⟨.eff none .assume [] false ""⟩

/-! ## Terms -/

def natT : Expr := mkConst ``Nat
def instrT : Expr := mkConst ``SeaBed.Deep.Instr
def excT : Expr := mkApp2 (mkConst ``Except [l0, l0]) (mkConst ``SeaBed.Outcome)
  (mkConst ``Unit)

def mkList (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun a acc => mkApp3 (mkConst ``List.cons [l0]) ty a acc)
    (mkApp (mkConst ``List.nil [l0]) ty)

def listNat (xs : List Nat) : Expr := mkList natT (xs.map mkRawNatLit)

def boolE (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)

def optNat : Option Nat → Expr
  | some d => mkApp2 (mkConst ``Option.some [l0]) natT (mkRawNatLit d)
  | none => mkApp (mkConst ``Option.none [l0]) natT

def tyExpr : Ty → Expr
  | .bool => mkConst ``Bool
  | .bv w => mkApp (mkConst ``BitVec) (mkRawNatLit w)
  | .ptr => mkConst ``SeaBed.Ptr
  | .mem => mkConst ``SeaBed.Mem

/-- The `Val` of a typed value. -/
def wrap : Ty → Expr → Expr
  | .bool, e => mkApp (mkConst ``Val.bool) e
  | .bv w, e => mkApp2 (mkConst ``Val.bv) (mkRawNatLit w) e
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
  ρ : Expr := default
  X : Expr := default
  tcur : Expr := default
  kcur : Expr := default
  st : Expr := default
  kn : Nat := 0
  tn : Nat := 0
  /-- The extra hypotheses of the chunk theorem (`Spec.extras`). -/
  es : Array Expr := #[]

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

/-- A lemma applied to its arguments, given by binder name (names the
lemma does not bind are ignored). -/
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

def stT (L : Expr) : B Expr := do
  let s ← get
  return mkAppN (mkConst ``St) #[s.o, s.ρ, s.X, L, s.tcur, s.kcur]

def rdT (d : Nat) (w : Expr) : B Expr := do
  return mkApp3 (mkConst ``Rd) (← get).ρ (mkRawNatLit d) w

def andT (a b : Expr) : Expr := mkApp2 (mkConst ``And) a b

def chkE (k g : Expr) : Expr := mkApp2 (mkConst ``SeaBed.Passive.chk) k g

/-! ## The ops -/

def intE (i : Int) : Expr :=
  if i ≥ 0 then mkApp (mkConst ``Int.ofNat) (mkRawNatLit i.toNat)
  else mkApp (mkConst ``Int.negSucc) (mkRawNatLit (-i - 1).toNat)

def rflFalse : Expr := mkApp2 (mkConst ``Eq.refl [l1]) (mkConst ``Bool) (mkConst ``Bool.false)

def ofBoolE (x : Expr) : Expr := mkApp (mkConst ``SeaBed.Bv.ofBool) x
def setWidthE (w v : Nat) (x : Expr) : Expr :=
  mkApp3 (mkConst ``BitVec.setWidth) (mkRawNatLit w) (mkRawNatLit v) x
def signExtendE (w v : Nat) (x : Expr) : Expr :=
  mkApp3 (mkConst ``BitVec.signExtend) (mkRawNatLit w) (mkRawNatLit v) x

/-- Slot `a` as a size, length or offset (`Val.getU64`, `Cert.U64`):
its value zero-extended to 64 bits and the fact, converted from its
`Rd` fact. -/
def u64Of (a : Nat) : B (Expr × Expr) := do
  let s ← operand a
  let ρ := (← get).ρ
  let base := [(`ρ, ρ), (`a, mkRawNatLit a), (`x, s.val), (`h, s.rd)]
  match s.ty with
  | .bv 64 => return (s.val, ← app ``U64.bv64 base)
  | .bv w =>
    if w > 64 then throwError "sea_cert: slot {a} : {s.ty.text} where an integer of at most 64 bits is expected"
    return (setWidthE w 64 s.val, ← app ``U64.bv ((`w, mkRawNatLit w) :: (`hw, rflFalse) :: base))
  | .bool => return (setWidthE 1 64 (ofBoolE s.val), ← app ``U64.bool base)
  | ty => throwError "sea_cert: slot {a} : {ty.text} where an integer is expected"

/-- Slot `a` as an index of `sea.ptr.index` (`Val.getI64`, `Cert.I64`). -/
def i64Of (a : Nat) : B (Expr × Expr) := do
  let s ← operand a
  let ρ := (← get).ρ
  let base := [(`ρ, ρ), (`a, mkRawNatLit a), (`x, s.val), (`h, s.rd)]
  match s.ty with
  | .bv 64 => return (s.val, ← app ``I64.bv64 base)
  | .bv w =>
    if w > 64 then throwError "sea_cert: slot {a} : {s.ty.text} where an integer of at most 64 bits is expected"
    return (signExtendE w 64 s.val, ← app ``I64.bv ((`w, mkRawNatLit w) :: (`hw, rflFalse) :: base))
  | .bool => return (signExtendE 1 64 (ofBoolE s.val), ← app ``I64.bool base)
  | ty => throwError "sea_cert: slot {a} : {ty.text} where an integer is expected"

/-- The pure ops of `SeaBed.Deep.CertOps` (see `pureStep`). -/
def pureStep2 (op : PureOp) (args : List Nat) :
    B (Expr × Expr × Ty × Name × List (Name × Expr)) := do
  let n := mkRawNatLit
  let P (c : Name) : Expr := mkConst (`SeaBed.Passive ++ c)
  match op, args with
  | .ptrNull, [] => return (mkConst ``PureOp.ptrNull, mkConst ``SeaBed.Ptr.null, .ptr, ``S.ptrNull, [])
  | .ovf kk w, [a, b] =>
    let sa ← expect a (.bv w); let sb ← expect b (.bv w)
    let kE := mkConst (Name.str ``OvfK (PassivePrint.ovfKName kk))
    return (mkApp2 (mkConst ``PureOp.ovf) kE (n w),
      mkApp4 (mkConst ``OvfK.eval) (n w) kE sa.val sb.val, .bool, ``S.ovf,
      [(`a, n a), (`b, n b), (`kk, kE), (`w, n w), (`x, sa.val), (`y, sb.val),
       (`ha, sa.rd), (`hb, sb.rd)])
  | .boolCmp ne, [a, b] =>
    let sa ← expect a .bool; let sb ← expect b .bool
    return (mkApp (mkConst ``PureOp.boolCmp) (boolE ne),
      mkApp3 (P `boolCmp) (boolE ne) sa.val sb.val, .bool, ``S.boolCmp,
      [(`a, n a), (`b, n b), (`ne, boolE ne), (`x, sa.val), (`y, sb.val), (`ha, sa.rd), (`hb, sb.rd)])
  | .select kd, [a, b, c] =>
    let sa ← expect a .bool
    let (ty, kE, f, lem) : Ty × Expr × Expr × Name := match kd with
      | .bool => (.bool, mkConst ``Kind.bool, P `selectBool, ``S.selectBool)
      | .bv w => (.bv w, mkApp (mkConst ``Kind.bv) (n w), mkApp (P `selectBv) (n w), ``S.selectBv)
      | .ptr => (.ptr, mkConst ``Kind.ptr, P `selectPtr, ``S.selectPtr)
      | .mem => (.mem, mkConst ``Kind.mem, P `selectMem, ``S.selectMem)
    if ty == .bv 1 then throwError "sea_cert: not covered: select of i1 as a bit vector"
    let sb ← expect b ty; let sc ← expect c ty
    let w := match ty with | .bv w => w | _ => 0
    return (mkApp (mkConst ``PureOp.select) kE, mkApp3 f sa.val sb.val sc.val, ty, lem,
      [(`a, n a), (`b, n b), (`c, n c), (`w, n w), (`x, sa.val), (`y, sb.val), (`z, sc.val),
       (`ha, sa.rd), (`hb, sb.rd), (`hc, sc.rd)])
  | .zext src w, [a] =>
    let opE := mkApp2 (mkConst ``PureOp.zext) (n src) (n w)
    let s ← operand a
    if src == 1 && s.ty == .bool then
      return (opE, setWidthE 1 w (ofBoolE s.val), .bv w, ``S.zextB,
        [(`a, n a), (`w, n w), (`x, s.val), (`ha, s.rd)])
    let sa ← expect a (.bv src)
    return (opE, setWidthE src w sa.val, .bv w, ``S.zext,
      [(`a, n a), (`src, n src), (`w, n w), (`x, sa.val), (`ha, sa.rd)])
  | .sext 1 w, [a] =>
    let sa ← expect a .bool
    return (mkApp2 (mkConst ``PureOp.sext) (n 1) (n w), signExtendE 1 w (ofBoolE sa.val), .bv w,
      ``S.sextB, [(`a, n a), (`w, n w), (`x, sa.val), (`ha, sa.rd)])
  | .icmp p 1, [a, b] =>
    let sa ← expect a .bool; let sb ← expect b .bool
    let pE := mkConst (Name.str ``SeaBed.Sea.Pred (PassivePrint.predName p))
    return (mkApp2 (mkConst ``PureOp.icmp) pE (n 1),
      mkApp4 (mkConst ``SeaBed.Sea.Pred.eval) (n 1) pE (ofBoolE sa.val) (ofBoolE sb.val), .bool,
      ``S.icmpB,
      [(`a, n a), (`b, n b), (`p, pE), (`x, sa.val), (`y, sb.val), (`ha, sa.rd), (`hb, sb.rd)])
  | .truncBool src, [a] =>
    let sa ← expect a (.bv src)
    return (mkApp (mkConst ``PureOp.truncBool) (n src),
      mkApp3 (mkConst ``BitVec.getLsbD) (n src) sa.val (n 0), .bool, ``S.truncBool,
      [(`a, n a), (`src, n src), (`x, sa.val), (`ha, sa.rd)])
  | .trunc src w, [a] =>
    let sa ← expect a (.bv src)
    return (mkApp2 (mkConst ``PureOp.trunc) (n src) (n w), setWidthE src w sa.val, .bv w, ``S.trunc,
      [(`a, n a), (`src, n src), (`w, n w), (`x, sa.val), (`ha, sa.rd)])
  | .bswap w, [a] =>
    let sa ← expect a (.bv w)
    return (mkApp (mkConst ``PureOp.bswap) (n w), mkApp2 (mkConst ``SeaBed.Bv.bswap) (n w) sa.val,
      .bv w, ``S.bswap, [(`a, n a), (`w, n w), (`x, sa.val), (`ha, sa.rd)])
  | .fshl w, [a, b, c] | .fshr w, [a, b, c] =>
    let sa ← expect a (.bv w); let sb ← expect b (.bv w); let sc ← expect c (.bv w)
    let (opC, f, lem) := match op with
      | .fshl _ => (``PureOp.fshl, ``SeaBed.Bv.fshl, ``S.fshl)
      | _ => (``PureOp.fshr, ``SeaBed.Bv.fshr, ``S.fshr)
    return (mkApp (mkConst opC) (n w), mkApp4 (mkConst f) (n w) sa.val sb.val sc.val, .bv w, lem,
      [(`a, n a), (`b, n b), (`c, n c), (`w, n w), (`x, sa.val), (`y, sb.val), (`z, sc.val),
       (`ha, sa.rd), (`hb, sb.rd), (`hc, sc.rd)])
  | .ctpopBool, [a] =>
    let sa ← expect a .bool
    return (mkConst ``PureOp.ctpopBool, sa.val, .bool, ``S.ctpopBool,
      [(`a, n a), (`x, sa.val), (`ha, sa.rd)])
  | .ctpop w, [a] =>
    let sa ← expect a (.bv w)
    return (mkApp (mkConst ``PureOp.ctpop) (n w), mkApp2 (mkConst ``BitVec.cpop) (n w) sa.val,
      .bv w, ``S.ctpop, [(`a, n a), (`w, n w), (`x, sa.val), (`ha, sa.rd)])
  | .concat w1 w2, [a, b] =>
    if w1 == 1 || w2 == 1 then throwError "sea_cert: not covered: concat of an i1"
    let sa ← expect a (.bv w1); let sb ← expect b (.bv w2)
    return (mkApp2 (mkConst ``PureOp.concat) (n w1) (n w2),
      mkApp4 (P `concat) (n w1) (n w2) sa.val sb.val, .bv (w1 + w2), ``S.concat,
      [(`a, n a), (`b, n b), (`w1, n w1), (`w2, n w2), (`x, sa.val), (`y, sb.val),
       (`ha, sa.rd), (`hb, sb.rd)])
  | .extractBool src low, [a] =>
    if src == 1 then throwError "sea_cert: not covered: extract of an i1"
    let sa ← expect a (.bv src)
    return (mkApp2 (mkConst ``PureOp.extractBool) (n src) (n low),
      mkApp3 (mkConst ``BitVec.getLsbD) (n src) sa.val (n low), .bool, ``S.extractBool,
      [(`a, n a), (`src, n src), (`low, n low), (`x, sa.val), (`ha, sa.rd)])
  | .extract src low w, [a] =>
    let sa ← expect a (.bv src)
    return (mkApp3 (mkConst ``PureOp.extract) (n src) (n low) (n w),
      mkApp4 (mkConst ``BitVec.extractLsb') (n src) (n low) (n w) sa.val, .bv w, ``S.extract,
      [(`a, n a), (`src, n src), (`low, n low), (`w, n w), (`x, sa.val), (`ha, sa.rd)])
  | .ptrAdd, [a, b] =>
    let sa ← expect a .ptr
    let (x, hb) ← u64Of b
    return (mkConst ``PureOp.ptrAdd, mkApp2 (mkConst ``SeaBed.Ptr.add) sa.val x, .ptr, ``S.ptrAddU,
      [(`a, n a), (`b, n b), (`p, sa.val), (`x, x), (`ha, sa.rd), (`hb, hb)])
  | .ptrBase, [a] =>
    let sa ← expect a .ptr
    return (mkConst ``PureOp.ptrBase, mkApp (P `ptrBase) sa.val, .ptr, ``S.ptrBase,
      [(`a, n a), (`p, sa.val), (`ha, sa.rd)])
  | .ptrEq, [a, b] | .ptrNe, [a, b] =>
    let sa ← expect a .ptr; let sb ← expect b .ptr
    let (opC, f, lem) := match op with
      | .ptrEq => (``PureOp.ptrEq, P `ptrEq, ``S.ptrEq)
      | _ => (``PureOp.ptrNe, P `ptrNe, ``S.ptrNe)
    return (mkConst opC, mkApp2 f sa.val sb.val, .bool, lem,
      [(`a, n a), (`b, n b), (`p, sa.val), (`q, sb.val), (`ha, sa.rd), (`hb, sb.rd)])
  | .isModified, [a, b] =>
    let sa ← expect a .mem; let sb ← expect b .ptr
    return (mkConst ``PureOp.isModified, mkApp2 (mkConst ``SeaBed.Mem.isModified) sa.val sb.val,
      .bool, ``S.isModified, [(`a, n a), (`b, n b), (`m, sa.val), (`p, sb.val), (`ha, sa.rd), (`hb, sb.rd)])
  | .resetModified, [a, b] =>
    let sa ← expect a .mem; let sb ← expect b .ptr
    return (mkConst ``PureOp.resetModified, mkApp2 (mkConst ``SeaBed.Mem.resetModified) sa.val sb.val,
      .mem, ``S.resetModified, [(`a, n a), (`b, n b), (`m, sa.val), (`p, sb.val), (`ha, sa.rd), (`hb, sb.rd)])
  | .ptrIndex strides cc, a :: idx =>
    let sa ← expect a .ptr
    let intT := mkConst ``Int
    let opE := mkApp2 (mkConst ``PureOp.ptrIndex) (mkList intT (strides.map intE)) (intE cc)
    unless idx.length == strides.length do
      throwError "sea_cert: ptr.index with {idx.length} indices and {strides.length} strides"
    let add (x y : Expr) := mkApp6 (mkConst ``HAdd.hAdd [l0, l0, l0]) (mkApp (mkConst ``BitVec) (n 64))
      (mkApp (mkConst ``BitVec) (n 64)) (mkApp (mkConst ``BitVec) (n 64))
      (mkApp2 (mkConst ``instHAdd [l0]) (mkApp (mkConst ``BitVec) (n 64))
        (mkApp (mkConst ``BitVec.instAdd) (n 64))) x y
    let term (x : Expr) (s : Int) := mkApp2 (mkConst ``SeaBed.Deep.indexTerm) x (intE s)
    let cE := mkApp2 (mkConst ``BitVec.ofInt) (n 64) (intE cc)
    let hc := if cc ≥ 0 then mkApp (mkConst ``ne0pos) (n (cc.toNat - 1))
      else mkApp (mkConst ``ne0neg) (n (-cc - 1).toNat)
    let mut xs : List (Name × Expr) := [(`a, n a), (`p, sa.val), (`ha, sa.rd), (`cc, intE cc), (`hc, hc)]
    let mut terms : Array Expr := #[]
    let names := #[(`b, `x, `s, `hb), (`c, `y, `s', `hc')]
    if idx.length > 2 then throwError "sea_cert: not covered: ptr.index with {idx.length} indices"
    for j in [0:idx.length] do
      let (x, hx) ← i64Of idx[j]!
      let (nb, nx, ns, nh) := names[j]!
      xs := xs ++ [(nb, n idx[j]!), (nx, x), (ns, intE strides[j]!), (nh, hx)]
      terms := terms.push (term x strides[j]!)
    if cc != 0 then terms := terms.push cE
    let lem := Name.str `SeaBed.Deep.Cert.S s!"ptrIndex{idx.length}{if cc == 0 then "Z" else ""}"
    if terms.isEmpty then return (opE, sa.val, .ptr, lem, xs)
    let sum := terms.extract 1 terms.size |>.foldl add terms[0]!
    return (opE, mkApp2 (mkConst ``SeaBed.Ptr.add) sa.val sum, .ptr, lem, xs)
  | _, _ => throwError "sea_cert: not covered: {reprStr op} with {args.length} operands"

/-- A pure op: its term, its value, the type of its value, and the
lemma of its step with the lemma's own arguments. -/
def pureStep (op : PureOp) (args : List Nat) :
    B (Expr × Expr × Ty × Name × List (Name × Expr)) := do
  match op, args with
  | .const (.bv w x), [] =>
    let v := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit x.toNat)
    return (mkApp (mkConst ``PureOp.const) (wrap (.bv w) v), v, .bv w, ``S.const,
      [(`x, wrap (.bv w) v)])
  | .const (.bool b), [] =>
    let v := boolE b
    return (mkApp (mkConst ``PureOp.const) (wrap .bool v), v, .bool, ``S.const,
      [(`x, wrap .bool v)])
  | .bin k w, [a, b] =>
    let sa ← expect a (.bv w); let sb ← expect b (.bv w)
    let kE := mkConst (Name.str ``BinK (PassivePrint.binKName k))
    return (mkApp2 (mkConst ``PureOp.bin) kE (mkRawNatLit w),
      mkApp4 (mkConst ``BinK.eval) (mkRawNatLit w) kE sa.val sb.val, .bv w, ``S.bin,
      [(`a, mkRawNatLit a), (`b, mkRawNatLit b), (`kk, kE), (`w, mkRawNatLit w),
       (`x, sa.val), (`y, sb.val), (`ha, sa.rd), (`hb, sb.rd)])
  | .boolBin k, [a, b] =>
    let sa ← expect a .bool; let sb ← expect b .bool
    let kE := mkConst (Name.str ``BoolK (PassivePrint.boolKName k))
    return (mkApp (mkConst ``PureOp.boolBin) kE,
      mkApp3 (mkConst ``BoolK.eval) kE sa.val sb.val, .bool, ``S.boolBin,
      [(`a, mkRawNatLit a), (`b, mkRawNatLit b), (`kk, kE),
       (`x, sa.val), (`y, sb.val), (`ha, sa.rd), (`hb, sb.rd)])
  | .icmp p w, [a, b] =>
    if w == 1 then return ← pureStep2 op args
    let sa ← expect a (.bv w); let sb ← expect b (.bv w)
    let pE := mkConst (Name.str ``SeaBed.Sea.Pred (PassivePrint.predName p))
    return (mkApp2 (mkConst ``PureOp.icmp) pE (mkRawNatLit w),
      mkApp4 (mkConst ``SeaBed.Sea.Pred.eval) (mkRawNatLit w) pE sa.val sb.val, .bool, ``S.icmp,
      [(`a, mkRawNatLit a), (`b, mkRawNatLit b), (`p, pE), (`w, mkRawNatLit w),
       (`x, sa.val), (`y, sb.val), (`ha, sa.rd), (`hb, sb.rd)])
  | .sext src w, [a] =>
    if src == 1 then return ← pureStep2 op args
    let sa ← expect a (.bv src)
    return (mkApp2 (mkConst ``PureOp.sext) (mkRawNatLit src) (mkRawNatLit w),
      mkApp3 (mkConst ``BitVec.signExtend) (mkRawNatLit src) (mkRawNatLit w) sa.val, .bv w, ``S.sext,
      [(`a, mkRawNatLit a), (`src, mkRawNatLit src), (`w, mkRawNatLit w), (`x, sa.val), (`ha, sa.rd)])
  | .ptrAdd, [a, b] =>
    unless (← operand b).ty == .bv 64 do return ← pureStep2 op args
    let sa ← expect a .ptr; let sb ← expect b (.bv 64)
    return (mkConst ``PureOp.ptrAdd, mkApp2 (mkConst ``SeaBed.Ptr.add) sa.val sb.val, .ptr,
      ``S.ptrAdd,
      [(`a, mkRawNatLit a), (`b, mkRawNatLit b), (`p, sa.val), (`x, sb.val),
       (`ha, sa.rd), (`hb, sb.rd)])
  | _, _ => pureStep2 op args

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

/-- The ops with an effect of `SeaBed.Deep.CertOps` (see `effStep`). -/
def effStep2 (dst : Option Nat) (op : EffOp) (args : List Nat) : B EffRes := do
  let s ← get
  let o := s.o; let t := s.tcur
  let n := mkRawNatLit
  let P (c : Name) : Expr := mkConst (`SeaBed.Passive ++ c)
  let vname := Name.mkSimple s!"v{dst.getD 0}"
  -- an op that adds an object: the pair, the table after it, the pointer
  let alloc (pair : Expr) : B (Expr × Expr) := do
    let tn := (← get).tn + 1
    modify fun (s : S) => { s with tn }
    let r ← addVal (Name.mkSimple s!"r{tn}") pairT pair
    let t' ← addVal (Name.mkSimple s!"t{tn}") tableT
      (mkApp3 (mkConst ``Prod.snd [l0, l0]) (mkConst ``SeaBed.Ptr) tableT r)
    let v ← addVal vname (tyExpr .ptr)
      (mkApp3 (mkConst ``Prod.fst [l0, l0]) (mkConst ``SeaBed.Ptr) tableT r)
    return (t', v)
  match op, args with
  | .nondetBool site, [] =>
    let v ← addVal vname (tyExpr .bool) (mkApp2 (P `nondetBool) o (n site))
    return { opE := mkApp (mkConst ``EffOp.nondetBool) (n site), W := wrap .bool v,
             slot := some (v, .bool), t' := t, guard := none, lem := ``S.nondetBool,
             xs := [(`site, n site)] }
  | .assume, [a] =>
    let sa ← expect a .bool
    return { opE := mkConst ``EffOp.assume, W := wrap .bool (boolE true), slot := none, t' := t,
             guard := some (mkApp (mkConst ``SeaBed.Guard.assume) sa.val), lem := ``S.assume,
             xs := [(`a, n a), (`x, sa.val), (`ha, sa.rd)] }
  | .ptrCmp pr, [a, b] =>
    let sa ← expect a .ptr; let sb ← expect b .ptr
    let pE := mkConst (Name.str ``SeaBed.Sea.Pred (PassivePrint.predName pr))
    let v ← addVal vname (tyExpr .bool) (mkApp3 (mkConst ``SeaBed.Total.ptrCmp) pE sa.val sb.val)
    return { opE := mkApp (mkConst ``EffOp.ptrCmp) pE, W := wrap .bool v, slot := some (v, .bool),
             t' := t, guard := some (mkApp2 (mkConst ``SeaBed.Guard.ptrCmp) sa.val sb.val),
             lem := ``S.ptrCmp,
             xs := [(`pr, pE), (`a, n a), (`b, n b), (`p, sa.val), (`q, sb.val), (`ha, sa.rd), (`hb, sb.rd)] }
  | .ptrDeref, [a, b] =>
    let sa ← expect a .ptr
    let (x, hb) ← u64Of b
    let v ← addVal vname (tyExpr .bool) (mkApp3 (mkConst ``SeaBed.Total.ptrDeref) t sa.val x)
    return { opE := mkConst ``EffOp.ptrDeref, W := wrap .bool v, slot := some (v, .bool), t' := t,
             guard := some (mkApp2 (mkConst ``SeaBed.Guard.ptrDeref) t sa.val), lem := ``S.ptrDeref,
             xs := [(`a, n a), (`b, n b), (`p, sa.val), (`x, x), (`ha, sa.rd), (`hb, hb)] }
  | .ptrNondet site, [] =>
    let (t', v) ← alloc (mkApp2 (P `ptrNondet) t (n site))
    return { opE := mkApp (mkConst ``EffOp.ptrNondet) (n site), W := wrap .ptr v,
             slot := some (v, .ptr), t', guard := none, lem := ``S.ptrNondet, xs := [(`site, n site)] }
  | .ptrToInt, [a] =>
    let sa ← expect a .ptr
    let v ← addVal vname (tyExpr (.bv 64)) (mkApp2 (mkConst ``BitVec.ofNat) (n 64) (n 0))
    return { opE := mkConst ``EffOp.ptrToInt, W := wrap (.bv 64) v, slot := some (v, .bv 64),
             t' := t, guard := some (mkApp (mkConst ``SeaBed.Guard.ptrToInt) sa.val),
             lem := ``S.ptrToInt, xs := [(`a, n a), (`p, sa.val), (`ha, sa.rd)] }
  | .ptrFromInt, [a] =>
    let sa ← expect a (.bv 64)
    let v ← addVal vname (tyExpr .ptr) (mkConst ``SeaBed.Ptr.null)
    return { opE := mkConst ``EffOp.ptrFromInt, W := wrap .ptr v, slot := some (v, .ptr),
             t' := t, guard := some (mkApp (mkConst ``SeaBed.Guard.ptrFromInt) sa.val),
             lem := ``S.ptrFromInt, xs := [(`a, n a), (`x, sa.val), (`ha, sa.rd)] }
  | .global name size, [] =>
    let sizeE := mkApp2 (mkConst ``BitVec.ofNat) (n 64) (n size.toNat)
    let (t', v) ← alloc (mkApp3 (P `global) t (mkStrLit name) sizeE)
    return { opE := mkApp2 (mkConst ``EffOp.global) (mkStrLit name) sizeE, W := wrap .ptr v,
             slot := some (v, .ptr), t', guard := none, lem := ``S.global,
             xs := [(`name, mkStrLit name), (`size, sizeE)] }
  | .funcAddr name, [] =>
    let (t', v) ← alloc (mkApp2 (P `funcAddr) t (mkStrLit name))
    return { opE := mkApp (mkConst ``EffOp.funcAddr) (mkStrLit name), W := wrap .ptr v,
             slot := some (v, .ptr), t', guard := none, lem := ``S.funcAddr,
             xs := [(`name, mkStrLit name)] }
  | .alloca site, [a] | .malloc site, [a] =>
    let (x, ha) ← u64Of a
    let (opC, kind, lem) := match op with
      | .alloca _ => (``EffOp.alloca, ``SeaBed.ObjKind.stack, ``S.allocaU)
      | _ => (``EffOp.malloc, ``SeaBed.ObjKind.heap, ``S.malloc)
    let (t', v) ← alloc (mkApp4 (mkConst ``SeaBed.ObjTable.alloc) t (mkConst kind) x (n site))
    return { opE := mkApp (mkConst opC) (n site), W := wrap .ptr v, slot := some (v, .ptr), t',
             guard := none, lem, xs := [(`site, n site), (`a, n a), (`x, x), (`ha, ha)] }
  | .loadPtr, [a, b] =>
    let sa ← expect a .mem; let sb ← expect b .ptr
    let v ← addVal vname (tyExpr .ptr) (mkApp2 (mkConst ``SeaBed.Total.loadPtr) sa.val sb.val)
    return { opE := mkConst ``EffOp.loadPtr, W := wrap .ptr v, slot := some (v, .ptr), t' := t,
             guard := some (mkApp3 (mkConst ``SeaBed.Guard.loadPtr) t sa.val sb.val),
             lem := ``S.loadPtr,
             xs := [(`a, n a), (`b, n b), (`m, sa.val), (`p, sb.val), (`ha, sa.rd), (`hb, sb.rd)] }
  | .store k tracked, [a, b, c] =>
    let sa ← expect a .mem; let sb ← expect b .ptr; let sc ← expect c (.bv (8 * k))
    let wr := mkApp4 (mkConst ``SeaBed.Mem.writeBytes) sa.val sb.val (n k) sc.val
    let val := if tracked then mkApp2 (mkConst ``SeaBed.Mem.track) wr sb.val else wr
    let v ← addVal vname (tyExpr .mem) val
    return { opE := mkApp2 (mkConst ``EffOp.store) (n k) (boolE tracked), W := wrap .mem v,
             slot := some (v, .mem), t' := t,
             guard := some (mkApp3 (mkConst ``SeaBed.Guard.store) t sb.val (n k)),
             lem := if tracked then ``S.storeTr else ``S.store,
             xs := [(`n, n k), (`a, n a), (`b, n b), (`c, n c), (`m, sa.val), (`p, sb.val),
               (`v, sc.val), (`ha, sa.rd), (`hb, sb.rd), (`hc, sc.rd)] }
  | .storePtr tracked, [a, b, c] =>
    let sa ← expect a .mem; let sb ← expect b .ptr; let sc ← expect c .ptr
    let wr := mkApp3 (mkConst ``SeaBed.Mem.writePtr) sa.val sb.val sc.val
    let val := if tracked then mkApp2 (mkConst ``SeaBed.Mem.track) wr sb.val else wr
    let v ← addVal vname (tyExpr .mem) val
    return { opE := mkApp (mkConst ``EffOp.storePtr) (boolE tracked), W := wrap .mem v,
             slot := some (v, .mem), t' := t,
             guard := some (mkApp3 (mkConst ``SeaBed.Guard.store) t sb.val (n 8)),
             lem := if tracked then ``S.storePtrTr else ``S.storePtr,
             xs := [(`a, n a), (`b, n b), (`c, n c), (`m, sa.val), (`p, sb.val),
               (`q, sc.val), (`ha, sa.rd), (`hb, sb.rd), (`hc, sc.rd)] }
  | .memset tracked, [a, b, c, e] =>
    let sa ← expect a .mem; let sb ← expect b .ptr; let sc ← expect c (.bv 8)
    let (x, he) ← u64Of e
    let v ← addVal vname (tyExpr .mem)
      (mkApp5 (mkConst ``SeaBed.Total.memset) sa.val sb.val sc.val x (boolE tracked))
    return { opE := mkApp (mkConst ``EffOp.memset) (boolE tracked), W := wrap .mem v,
             slot := some (v, .mem), t' := t,
             guard := some (mkApp3 (mkConst ``SeaBed.Guard.memset) t sb.val x), lem := ``S.memset,
             xs := [(`tracked, boolE tracked), (`a, n a), (`b, n b), (`c, n c), (`e, n e),
               (`m, sa.val), (`p, sb.val), (`v, sc.val), (`x, x),
               (`ha, sa.rd), (`hb, sb.rd), (`hc, sc.rd), (`he, he)] }
  | .memmove tracked, [a, b, c, e, f] =>
    let sa ← expect a .mem; let sb ← expect b .ptr; let sc ← expect c .mem
    let se ← expect e .ptr
    let (x, hf) ← u64Of f
    let v ← addVal vname (tyExpr .mem)
      (mkApp6 (mkConst ``SeaBed.Total.memmove) sa.val sb.val sc.val se.val x (boolE tracked))
    return { opE := mkApp (mkConst ``EffOp.memmove) (boolE tracked),
             W := wrap .mem v, slot := some (v, .mem), t' := t,
             guard := some (mkApp4 (mkConst ``SeaBed.Guard.memmove) t sb.val se.val x),
             lem := ``S.memmoveU,
             xs := [(`tracked, boolE tracked), (`a, n a),
               (`b, n b), (`c, n c), (`e, n e), (`f, n f),
               (`m, sa.val), (`p, sb.val), (`src, sc.val), (`q, se.val), (`x, x),
               (`ha, sa.rd), (`hb, sb.rd), (`hc, sc.rd), (`he, se.rd), (`hf, hf)] }
  | .memhavoc site tracked, [a, b, c] =>
    let sa ← expect a .mem; let sb ← expect b .ptr
    let (x, hc) ← u64Of c
    let v ← addVal vname (tyExpr .mem)
      (mkAppN (P `memhavoc) #[o, n site, sa.val, sb.val, x, boolE tracked])
    return { opE := mkApp2 (mkConst ``EffOp.memhavoc) (n site) (boolE tracked), W := wrap .mem v,
             slot := some (v, .mem), t' := t,
             guard := some (mkApp3 (mkConst ``SeaBed.Guard.memhavoc) t sb.val x), lem := ``S.memhavoc,
             xs := [(`site, n site), (`tracked, boolE tracked), (`a, n a), (`b, n b), (`c, n c),
               (`m, sa.val), (`p, sb.val), (`x, x), (`ha, sa.rd), (`hb, sb.rd), (`hc, hc)] }
  | _, _ => throwError "sea_cert: not covered: {reprStr op} with {args.length} operands"

def effStep (dst : Option Nat) (op : EffOp) (args : List Nat) : B EffRes := do
  let s ← get
  let o := s.o; let t := s.tcur
  let vname := Name.mkSimple s!"v{dst.getD 0}"
  match op, args with
  | .nondet w site, [] =>
    let v ← addVal vname (tyExpr (.bv w))
      (mkApp3 (mkConst ``SeaBed.Oracle.scalar) o (mkRawNatLit site) (mkRawNatLit w))
    return { opE := mkApp2 (mkConst ``EffOp.nondet) (mkRawNatLit w) (mkRawNatLit site),
             W := wrap (.bv w) v, slot := some (v, .bv w), t' := t, guard := none,
             lem := ``S.nondet, xs := [(`site, mkRawNatLit site), (`w, mkRawNatLit w)] }
  | .memNondet site, [] =>
    let v ← addVal vname (tyExpr .mem) (mkApp2 (mkConst ``SeaBed.Passive.memNondet) o (mkRawNatLit site))
    return { opE := mkApp (mkConst ``EffOp.memNondet) (mkRawNatLit site),
             W := wrap .mem v, slot := some (v, .mem), t' := t, guard := none,
             lem := ``S.memNondet, xs := [(`site, mkRawNatLit site)] }
  | .alloca site, [a] =>
    unless (← operand a).ty == .bv 64 do return ← effStep2 dst op args
    let sa ← expect a (.bv 64)
    let tn := s.tn + 1
    modify fun (s : S) => { s with tn }
    let r ← addVal (Name.mkSimple s!"r{tn}") pairT
      (mkApp4 (mkConst ``SeaBed.ObjTable.alloc) t (mkConst ``SeaBed.ObjKind.stack) sa.val
        (mkRawNatLit site))
    let t' ← addVal (Name.mkSimple s!"t{tn}") tableT
      (mkApp3 (mkConst ``Prod.snd [l0, l0]) (mkConst ``SeaBed.Ptr) tableT r)
    let v ← addVal vname (tyExpr .ptr)
      (mkApp3 (mkConst ``Prod.fst [l0, l0]) (mkConst ``SeaBed.Ptr) tableT r)
    return { opE := mkApp (mkConst ``EffOp.alloca) (mkRawNatLit site),
             W := wrap .ptr v, slot := some (v, .ptr), t', guard := none, lem := ``S.alloca,
             xs := [(`site, mkRawNatLit site), (`a, mkRawNatLit a), (`x, sa.val), (`ha, sa.rd)] }
  | .load n, [a, b] =>
    let sa ← expect a .mem; let sb ← expect b .ptr
    let v ← addVal vname (tyExpr (.bv (8 * n)))
      (mkApp3 (mkConst ``SeaBed.Mem.readBytes) sa.val sb.val (mkRawNatLit n))
    return { opE := mkApp (mkConst ``EffOp.load) (mkRawNatLit n),
             W := wrap (.bv (8 * n)) v, slot := some (v, .bv (8 * n)), t' := t,
             guard := some (mkApp4 (mkConst ``SeaBed.Guard.load) t sa.val sb.val (mkRawNatLit n)),
             lem := ``S.load,
             xs := [(`n, mkRawNatLit n), (`a, mkRawNatLit a), (`b, mkRawNatLit b),
               (`m, sa.val), (`p, sb.val), (`ha, sa.rd), (`hb, sb.rd)] }
  | .memmove tracked, [a, b, c, e, f] =>
    unless (← operand f).ty == .bv 64 do return ← effStep2 dst op args
    let sa ← expect a .mem; let sb ← expect b .ptr; let sc ← expect c .mem
    let se ← expect e .ptr; let sf ← expect f (.bv 64)
    let v ← addVal vname (tyExpr .mem)
      (mkApp6 (mkConst ``SeaBed.Total.memmove) sa.val sb.val sc.val se.val sf.val (boolE tracked))
    return { opE := mkApp (mkConst ``EffOp.memmove) (boolE tracked),
             W := wrap .mem v, slot := some (v, .mem), t' := t,
             guard := some (mkApp4 (mkConst ``SeaBed.Guard.memmove) t sb.val se.val sf.val),
             lem := ``S.memmove,
             xs := [(`tracked, boolE tracked), (`a, mkRawNatLit a),
               (`b, mkRawNatLit b), (`c, mkRawNatLit c), (`e, mkRawNatLit e), (`f, mkRawNatLit f),
               (`m, sa.val), (`p, sb.val), (`src, sc.val), (`q, se.val), (`x, sf.val),
               (`ha, sa.rd), (`hb, sb.rd), (`hc, sc.rd), (`he, se.rd), (`hf, sf.rd)] }
  | .check n, [a] =>
    let sa ← expect a .bool
    return { opE := mkApp (mkConst ``EffOp.check) (mkRawNatLit n),
             W := wrap .bool (boolE true), slot := none, t' := t,
             guard := some (mkApp2 (mkConst ``SeaBed.Guard.check) (mkRawNatLit n) sa.val),
             lem := ``S.check,
             xs := [(`n, mkRawNatLit n), (`a, mkRawNatLit a), (`x, sa.val), (`ha, sa.rd)] }
  | _, _ => effStep2 dst op args


/-- The term of an op (no proof). -/
def instrE (i : Instr) (opE : Expr) : Expr :=
  match i with
  | .pure d _ args tr loc =>
    mkAppN (mkConst ``Instr.pure) #[mkRawNatLit d, opE, listNat args, boolE tr, mkStrLit loc]
  | .eff d _ args tr loc =>
    mkAppN (mkConst ``Instr.eff) #[optNat d, opE, listNat args, boolE tr, mkStrLit loc]

/-- The arguments every step lemma takes: the context, the state, the
op's `tr loc d` and the ops after it. -/
def base (d : Option Nat) (iE LE : Expr) : B (List (Name × Expr)) := do
  let s ← get
  return [(`o, s.o), (`ρ, s.ρ), (`X, s.X), (`t, s.tcur), (`k, s.kcur),
    (`tr, iE.getArg! 3), (`loc, iE.getArg! 4), (`d, mkRawNatLit (d.getD 0)), (`L, LE), (`st, s.st)]

/-- The have of a step with a result slot `d`: its fact and its state. -/
def slotStep (d : Nat) (v : Expr) (ty : Ty) (L prf : Expr) : B Unit := do
  let p ← addPrf (andT (← rdT d (wrap ty v)) (← stT L)) prf
  modify fun (s : S) => { s with st := .proj ``And 1 p,
                                 slots := s.slots.insert d { val := v, ty, rd := .proj ``And 0 p } }

/-- The lets and the have of op `i` (its term `iE`), with ops `L` after it. -/
def step (i : Instr) (iE L : Expr) : B Unit := do
  match i with
  | .pure d op args _ _ =>
    let (_, value, ty, lem, xs) ← pureStep op args
    let bs ← base (some d) iE L
    let v ← addVal (Name.mkSimple s!"v{d}") (tyExpr ty) value
    slotStep d v ty L (← app lem (bs ++ xs))
  | .eff dst op args _ _ =>
    let r ← effStep dst op args
    let bs ← base dst iE L
    let s ← get
    let prf ← app r.lem (bs ++ r.xs)
    modify fun (s : S) => { s with tcur := r.t' }
    if let some g := r.guard then
      let kn := s.kn + 1
      let k ← addVal (Name.mkSimple s!"k{kn}") excT (chkE s.kcur g)
      modify fun (s : S) => { s with kcur := k, kn }
    match dst, r.slot with
    | some d, some (v, ty) => slotStep d v ty L prf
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


/-! ## The chunks of a block -/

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
  | .pure _ (.const (.bv w x)) [] .. => some (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w)
      (mkRawNatLit x.toNat))
  | .pure _ (.const (.bool b)) [] .. => some (boolE b)
  | _ => none

/-- What follows the body of a block. -/
structure Spec where
  /-- `G o ρ X rhs`: the conclusion of every chunk theorem, for the
  chunk's term `rhs`. -/
  goal : Expr → Expr → Expr → Expr → Expr
  /-- The terminator, at the end of the last chunk (the builder's state
  holds the state `St o ρ X [] t k`, the table, the checks, the facts of
  the slots and the extra hypotheses): its proof of `G o ρ X rhs` and
  its term `rhs`. -/
  finish : B (Expr × Expr)
  /-- Extra hypotheses of every chunk theorem, as types over `o ρ X`,
  passed on unchanged. -/
  extras : Array (Name × (Expr → Expr → Expr → Expr)) := #[]
  /-- Slots that the terminator reads (live to the end of the body). -/
  endUses : Array Nat := #[]
  /-- The slots the block reads from before it (its arguments and the
  values of earlier blocks), with their types: the arguments of the
  first chunk, in this order, each with its fact on `ρ`. -/
  liveIn : Array (Nat × Ty) := #[]

/-- The constants of a certified block body. -/
structure BlockCert where
  /-- `R0`, the body. -/
  body : Expr
  /-- A proof of `WF hi R0 lo`. -/
  wf : Expr
  /-- `c0 : Oracle → ObjTable → Except Outcome Unit → Except Outcome Unit`. -/
  c0 : Name
  /-- `s0 : ∀ o ρ X t k, (extras) → St o ρ X R0 t k → G o ρ X (c0 o t k)`. -/
  s0 : Name

/-- The elements of a list term. -/
partial def listElems (e : Expr) : Array Expr :=
  if e.isAppOfArity ``List.cons 3 then #[e.getArg! 1] ++ listElems (e.getArg! 2) else #[]

/-- The step of `WF` at op `i` (its term `iE`, the ops `L` after it, the
bound `lo` at it), from the proof `h` of `WF` of `L`. -/
def wfStep (i : Instr) (iE L hiE loE h rflTrue : Expr) : B Expr := do
  -- an op that writes the slot `lo` itself needs no comparison for it
  let dense := match dstOf i, loE.rawNatLit? with
    | some d, some lo => d == lo
    | _, _ => false
  let kind := match i with
    | .pure .. => if dense then "pureD" else "pure"
    | .eff (some _) .. => if dense then "effSomeD" else "effSome"
    | .eff none .. => "effNone"
  let argsE := iE.getArg! 2
  let as := listElems argsE
  let mut xs : List (Name × Expr) := [(`hi, hiE), (`op, iE.getArg! 1), (`tr, iE.getArg! 3),
    (`loc, iE.getArg! 4), (`args, argsE), (`L, L), (`lo, loE), (`hd, rflTrue), (`h, h)]
  if let some d := dstOf i then xs := (`d, mkRawNatLit d) :: xs
  if as.size ≤ 5 then
    for h : j in [0:as.size] do
      xs := (Name.mkSimple s!"a{j}", as[j]) :: (Name.mkSimple s!"c{j}", rflTrue) :: xs
    app (Name.mkStr ``WF s!"{kind}{as.size}") xs
  else
    -- `ArgsOk lo hi args`, one operand at a time, from the last
    let natT := mkConst ``Nat
    let mut ha := mkApp2 (mkConst ``ArgsOk.nil) loE hiE
    let mut tl := mkApp (mkConst ``List.nil [l0]) natT
    for a in as.reverse do
      ha := mkApp6 (mkConst ``ArgsOk.cons) loE hiE a tl rflTrue ha
      tl := mkApp3 (mkConst ``List.cons [l0]) natT a tl
    let generic := match i with
      | .pure .. => "pure"
      | .eff (some _) .. => "effSome"
      | .eff none .. => "effNone"
    app (Name.mkStr ``WF generic) ((`ha, ha) :: xs)

/-- Pass 1 of `certifyBlock`: the terms of the ops and the types of the
slots (those of `ext`, written before the body, and those the body
writes), by a dry run of the steps. -/
def bodyOps (body : Array Instr) (ext : Array (Nat × Ty)) :
    MetaM (Array Expr × Std.HashMap Nat Ty × Std.HashMap Name (Array Name)) := do
  let ((ops, slotTy), s1) ← ((do
    let o ← fresh; let t0 ← fresh; let ρ ← fresh
    modify fun (s : S) => { s with o := o, ρ := ρ, tcur := t0 }
    for (a, ty) in ext do
      let v ← fresh
      modify fun (s : S) => { s with slots := s.slots.insert a { val := v, ty := ty, rd := v } }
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
  return (ops, slotTy, s1.lems)

/-- Certify the body `body` of a block that writes the slots in
`[lo, hi)`, followed by `spec`: add its chunks' lists, well-formedness,
terms and theorems under `ns`. -/
def certifyBlock (ns : Name) (body : Array Instr) (lo hi : Nat) (spec : Spec) (K : Nat)
    (native : Bool) (stats : Stats) (listsAdded : Bool := false)
    (pre : Option (Array Expr × Std.HashMap Nat Ty) := none) :
    TermElabM (BlockCert × Stats) := do
  let tStart ← IO.monoMsNow
  let n := body.size
  let m := max 1 ((n + K - 1) / K)
  let mut stats := { stats with ops := stats.ops + n, chunks := stats.chunks + m }
  -- pass 1, unless the caller has run it (`pre`, from `bodyOps body spec.liveIn`)
  let (ops, slotTy, lems0) ← match pre with
    | some (ops, tys) => pure (ops, tys, {})
    | none => bodyOps body spec.liveIn
  let mut lems := lems0
  -- the values a chunk takes from the chunks before it
  let mut defChunk : Std.HashMap Nat Nat := {}
  let mut constOf : Std.HashMap Nat Expr := {}
  for h : i in [0:n] do
    if let some d := dstOf body[i] then
      defChunk := defChunk.insert d (i / K)
      if let some v := constVal body[i] then constOf := constOf.insert d v
  -- a slot written before the block (`spec.liveIn`) is written before
  -- every chunk
  let ext : Std.HashSet Nat := spec.liveIn.foldl (fun acc (a, _) => acc.insert a) {}
  let earlier (a c : Nat) : Bool := match defChunk[a]? with
    | some dc => dc < c
    | none => true
  let mut liveIn : Array (Array Nat) := Array.replicate (m + 1) #[]
  for a in spec.endUses do
    unless defChunk.contains a || ext.contains a do
      throwError "sea_cert: the terminator reads slot {a}, which is not written before it"
  liveIn := liveIn.set! m spec.endUses
  for cj in [0:m] do
    let c := m - 1 - cj
    let mut need : Std.HashSet Nat := {}
    for a in liveIn[c + 1]! do
      if earlier a c then need := need.insert a
    for i in [c * K : min n (c * K + K)] do
      for a in argsOf body[i]! do
        if earlier a c then need := need.insert a
    if c == 0 then
      for a in need do
        unless ext.contains a do throwError "sea_cert: slot {a} is read before it is written"
      need := ext
      liveIn := liveIn.set! 0 (spec.liveIn.map (·.1))
    else
      liveIn := liveIn.set! c (need.toArray.qsort (· < ·))
    let nvals := (need.toArray.filter fun a => !constOf.contains a).size
    stats := { stats with maxLive := max stats.maxLive nvals,
                          maxFacts := max stats.maxFacts need.size }
  -- shared terms
  let instrT := mkConst ``SeaBed.Deep.Instr
  let nil := mkApp (mkConst ``List.nil [l0]) instrT
  let listT := mkApp (mkConst ``List [l0]) instrT
  let rName (c : Nat) := ns ++ Name.mkSimple s!"R{c}"
  let wName (c : Nat) := ns ++ Name.mkSimple s!"wf{c}"
  let cName (c : Nat) := ns ++ Name.mkSimple s!"c{c}"
  let sName (c : Nat) := ns ++ Name.mkSimple s!"s{c}"
  let RC (c : Nat) : Expr := if c < m then mkConst (rName c) else nil
  let hiE := mkRawNatLit hi
  let rflTrue := mkApp2 (mkConst ``Eq.refl [l1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let oracleT := mkConst ``SeaBed.Oracle
  let envT := mkConst ``SeaBed.Deep.Env
  let xT := mkApp2 (mkConst ``Prod [l0, l0]) tableT excT
  let mut bounds : Array Nat := #[lo]
  for i in body do
    let b := bounds.back!
    bounds := bounds.push (match dstOf i with
      | some d => d + 1
      | none => b)
  stats := { stats with buildMs := stats.buildMs + ((← IO.monoMsNow) - tStart) }
  for cj in [0:m] do
    let c := m - 1 - cj
    let tB ← IO.monoMsNow
    let i0 := c * K
    let hiOp := min n (i0 + K)
    let RE := RC (c + 1)
    -- the ops of the chunk: the ops after each op
    let mut tails : Array Expr := Array.replicate (hiOp - i0) nil
    let mut tl := RE
    for j in [0:hiOp - i0] do
      let i := hiOp - 1 - j
      tails := tails.set! (i - i0) tl
      tl := mkApp3 (mkConst ``List.cons [l0]) instrT ops[i]! tl
    let rValue := tl
    -- wf, nested from the end of the chunk
    let mut wfValue := if c + 1 < m then mkConst (wName (c + 1))
      else mkApp3 (mkConst ``WF.nil) hiE (mkRawNatLit bounds[n]!) rflTrue
    unless native do
      for j in [0:hiOp - i0] do
        let i := hiOp - 1 - j
        let (prf, s') ← (wfStep body[i]! ops[i]! tails[i - i0]! hiE (mkRawNatLit bounds[i]!) wfValue
          rflTrue : B _).run { lems }
        lems := s'.lems
        wfValue := prf
    let wfType := mkApp3 (mkConst ``WF) hiE (RC c) (mkRawNatLit bounds[i0]!)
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
      let mut es : Array Expr := #[]
      for _ in spec.extras do es := es.push (← fresh)
      let st ← fresh
      modify fun (s : S) =>
        { s with o := o, ρ := ρ, X := X, tcur := t, kcur := k, st := st, es := es }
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
      for h : j in [0:spec.extras.size] do
        let (nm, f) := spec.extras[j]
        thmBs := thmBs.push (nm, f o ρ X, es[j]!)
      thmBs := thmBs.push (`st, ← stT (RC c), st)
      -- the state at the first op: `R c` unfolded
      let st0 ← addPrf (← stT rValue) st
      modify fun (s : S) => { s with st := st0 }
      for i in [i0:hiOp] do
        step body[i]! ops[i]! tails[i - i0]!
      let s ← get
      let goal := spec.goal o ρ X (mkAppN (mkConst (cName c)) (#[o, t, k] ++ xs.filter (·.isFVar)))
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
          (#[o, ρ, X, s.tcur, s.kcur] ++ vals ++ rds ++ es ++ #[s.st])
        defBody := mkAppN (mkConst (cName (c + 1))) (#[o, s.tcur, s.kcur] ++ vals)
      else
        let (p, rhs) ← spec.finish
        final := p
        defBody := rhs
      let prf := mkApp2 (mkConst ``id [l0]) goal final
      let s ← get
      let valDecls := s.decls.filter (·.isVal)
      return (mkClosed defBs #[] excT false, mkClosed defBs valDecls defBody true,
        mkClosed thmBs #[] goal false, mkClosed thmBs s.decls prf true,
        valDecls.size, s.decls.size - valDecls.size, s.kn)) : B _).run { lems }
    lems := s'.lems
    let tK ← IO.monoMsNow
    let env ← getEnv
    let listMs ← if listsAdded then pure 0 else
      timeDecl (mkDef env (rName c) listT rValue (isAbbrev := true))
    let wfMs ← if native then pure 0 else timeDecl (mkThm (wName c) wfType wfValue)
    let defMs ← timeDecl (mkDef (← getEnv) (cName c) defType defValue)
    let thmMs ← timeDecl (mkThm (sName c) thmType thmValue)
    stats := { stats with
      vals := stats.vals + nvals, haves := stats.haves + nhaves,
      checks := stats.checks + nchecks, buildMs := stats.buildMs + (tK - tB),
      listMs := stats.listMs + listMs, wfMs := stats.wfMs + wfMs,
      defMs := stats.defMs + defMs, thmMs := stats.thmMs + thmMs }
  -- well-formedness by compiled code: one evaluation of `wfB` on the body
  let mut wf := mkConst (wName 0)
  if native then
    let t0 ← IO.monoMsNow
    withOptions (fun o => o.setBool `compiler.extract_closed false) do
      for c in [0:m] do
        compileDecls #[rName (m - 1 - c)]
    let t1 ← IO.monoMsNow
    if sea_cert.stats.get (← getOptions) then logInfo m!"sea_cert: compiled the lists in {t1 - t0} ms"
    let e := mkApp3 (mkConst ``wfB) hiE (RC 0) (mkRawNatLit lo)
    let .success ax ← Meta.nativeEqTrue `sea_cert e
      | throwError "sea_cert: the body is not well formed (wfB is false)"
    wf := mkApp4 (mkConst ``wfB_sound) hiE (RC 0) (mkRawNatLit lo) ax
    stats := { stats with wfMs := stats.wfMs + ((← IO.monoMsNow) - t0) }
  return ({ body := RC 0, wf, c0 := cName 0, s0 := sName 0 }, stats)

/-! ## One block ending in `halt` -/

def certify (ns : Name) (p : Prog) (userTerm : Option Expr := none) : CommandElabM Unit := do
  let some blk := p.blocks[0]? | throwError "sea_cert: no block"
  unless p.blocks.size == 1 do throwError "sea_cert: one block only (multi-block is not covered)"
  let .halt loc := blk.term | throwError "sea_cert: a block that ends in halt only"
  let K := max 1 (sea_cert.chunk.get (← getOptions))
  let native := sea_cert.native.get (← getOptions)
  if native then
    logInfo m!"sea_cert {ns}: sea_cert.native is set, so {ns}.cert depends on a native_decide axiom (well-formedness by compiled code)"
  -- the builder's work grows with the program: no heartbeat limit
  let stats ← liftTermElabM <| withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) do
    let body := blk.body.toArray
    -- the block writes `[0, hi)`: one past its largest result slot
    let hi := body.foldl (fun acc i => match dstOf i with
      | some d => max acc (d + 1)
      | none => acc) 0
    unless hi ≤ p.slots do throwError "sea_cert: a result slot is out of the program's {p.slots} slots"
    -- `chk X.2 (.ok ())` as `St.done` writes it
    let mut doneT := (← getConstInfo ``St.done).type
    while doneT.isForall do doneT := doneT.bindingBody!
    let okU := doneT.appArg!.appArg!
    let sndFn := doneT.appFn!.appArg!.appFn!.appArg!.appFn!
    let spec : Spec := {
      goal := fun _ _ X rhs => mkApp3 (mkConst ``Eq [l1]) excT (chkE (mkApp sndFn X) okU) rhs
      finish := do
        let s ← get
        let p ← app ``St.done [(`o, s.o), (`ρ, s.ρ), (`X, s.X), (`t, s.tcur), (`k, s.kcur),
          (`st, s.st)]
        return (p, chkE s.kcur okU) }
    let (bc, stats) ← certifyBlock ns body 0 hi spec K native {}
    -- the program, `bb0` and the theorem
    let tB ← IO.monoMsNow
    let slotsE := mkRawNatLit p.slots
    let hiE := mkRawNatLit hi
    let paramsE := listNat blk.params
    let obsE := mkList (mkApp2 (mkConst ``Prod [l0, l0]) natT (mkConst ``String))
      (blk.observe.map fun (x, l) =>
        mkApp4 (mkConst ``Prod.mk [l0, l0]) natT (mkConst ``String) (mkRawNatLit x) (mkStrLit l))
    let rflTrue := mkApp2 (mkConst ``Eq.refl [l1]) (mkConst ``Bool) (mkConst ``Bool.true)
    let bbC := mkConst (ns ++ `bb0)
    let shArgs := #[slotsE, hiE, paramsE, obsE, bc.body, mkStrLit loc, bbC, bc.wf, rflTrue]
    let shT ← instantiateForall (← getConstInfo ``single_halt).type shArgs
    -- `h : ∀ o t ρ X, St o ρ X body t (.ok ()) → chk X.2 (.ok ()) = bb0 o t`
    let hT := shT.bindingDomain!
    let hE ← forallTelescope hT fun xs _ => do
      let #[o, t, ρ, X, st] := xs | throwError "sea_cert: unexpected type of single_halt"
      mkLambdaFVars xs (mkAppN (mkConst bc.s0) #[o, ρ, X, t, okU, st])
    let eqT ← instantiateForall shT #[hE]
    let progE ← forallTelescope eqT fun _ e => do
      -- `(Prog.mk … |>.denote o t).map (·.1) = bb0 o t`
      let lhs := e.appFn!.appArg!
      return lhs.appArg!.appFn!.appFn!.appArg!
    let aC := mkConst (ns ++ `A)
    let oracleT := mkConst ``SeaBed.Oracle
    let tK ← IO.monoMsNow
    let aMs ← timeDecl (mkDef (← getEnv) (ns ++ `A) (mkConst ``Prog) progE)
    let bbT := mkForall `o .default oracleT (mkForall `t .default tableT excT)
    let bbV := mkLambda `o .default oracleT (mkLambda `t .default tableT
      (mkApp3 (mkConst bc.c0) (.bvar 1) (.bvar 0) okU))
    let bbMs ← timeDecl (mkDef (← getEnv) (ns ++ `bb0) bbT bbV)
    -- the statement, about the user's term when there is one (the kernel
    -- then checks that `A` unfolds to it), else about `A`
    let aC := userTerm.getD aC
    let certT ← forallTelescope eqT fun xs e => do
      let lhs := e.appFn!.appArg!
      let lhsA := mkApp lhs.appFn! (mkApp3 (mkConst ``Prog.denote) aC xs[0]! xs[1]!)
      mkForallFVars xs (mkApp3 e.appFn!.appFn!.appFn! e.appFn!.appFn!.appArg! lhsA e.appArg!)
    let certV := mkApp2 (mkConst ``id [l0]) certT (mkAppN (mkConst ``single_halt) (shArgs.push hE))
    let certMs ← timeDecl (mkThm (ns ++ `cert) certT certV)
    pure { stats with buildMs := stats.buildMs + (tK - tB), topMs := aMs + bbMs + certMs }
  if sea_cert.stats.get (← getOptions) then
    logInfo m!"sea_cert {ns}: {stats.ops} ops in {stats.chunks} chunks, {stats.vals} lets ({stats.checks} checks), {stats.haves} proof steps, at most {stats.maxLive} values and {stats.maxFacts} facts into a chunk; build {stats.buildMs} ms; kernel: lists {stats.listMs} ms, wf {stats.wfMs} ms{if native then " (native)" else ""}, defs {stats.defMs} ms, theorems {stats.thmMs} ms, top {stats.topMs} ms"

/-- Run without a heartbeat limit: the compilation of the program's
constants grows with the program, and the heartbeats of a command count
from its start, the builder's included. -/
def noLimit (x : CoreM α) : CoreM α :=
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) x

/-- Fail closed: the constant `<ns>.A` that the builder added, evaluated
by the compiler, is the checked program `core`. -/
unsafe def checkBuilt (ns : Name) (core : Prog) : CommandElabM Unit := do
  liftCoreM <| noLimit <| withOptions (fun o => o.setBool `compiler.extract_closed false) do
    -- the lists `Rc` (compiled already with `sea_cert.native`), last first
    let env ← getEnv
    let mut m := 0
    while env.contains (ns ++ Name.mkSimple s!"R{m}") do m := m + 1
    for j in [0:m] do
      let r := ns ++ Name.mkSimple s!"R{m - 1 - j}"
      unless (IR.findEnvDecl (← getEnv) r).isSome do
        compileDecls #[r]
    compileDecls #[ns ++ `A]
  let built ← liftCoreM <| evalConst Prog (ns ++ `A)
  unless built == core do
    throwError "sea_cert: {ns}.A, the program the builder encoded, differs from the checked program"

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

@[command_elab seaCertChain] unsafe def elabChain : CommandElab := fun stx => do
  let core := chainProg stx[2].toNat
  certify stx[1].getId core
  checkBuilt stx[1].getId core

@[command_elab seaCertFile] unsafe def elabFile : CommandElab := fun stx => do
  let some path := stx[2].isStrLit? | throwUnsupportedSyntax
  let text ← IO.FS.readFile path
  match parsePrograms text with
  | .error e => throwError "sea_cert: parse error {e}"
  | .ok ps =>
    let some prog := ps[0]? | throwError "sea_cert: no sea.program"
    let r := checkProgram prog
    let some core := r.prog | throwError "sea_cert: unsupported {r.problems.toList.eraseDups}"
    certify stx[1].getId core
    checkBuilt stx[1].getId core

/-- `sea_cert_prog <ns> <p>`: the program is the term `p : Prog`; it is
evaluated by the compiler to drive the builder, and the theorem
`<ns>.cert` is stated about `p` itself:
`∀ o t, (p.denote o t).map (·.1) = <ns>.bb0 o t`. The kernel checks that
the builder's program `<ns>.A` unfolds to `p`, so nothing beyond the
kernel and `Prog.denote` is trusted. -/
@[command_elab seaCertProg] unsafe def elabProg : CommandElab := fun stx => do
  let (e, p) ← liftTermElabM do
    let e ← Term.elabTermEnsuringType stx[2] (mkConst ``Prog)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    return (e, ← evalExpr Prog (mkConst ``Prog) e)
  certify stx[1].getId p (some e)

end SeaBed.Deep.Cert.Elab
