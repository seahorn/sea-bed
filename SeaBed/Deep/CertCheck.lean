-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Lean
import SeaBed.Deep.Core

/-!
# The final check of the file commands, without the compiler

`sea_cert_file`, `sea_cert_chain` and `sea_cert_multi_file` state their
theorem about the builder's constant `<ns>.A : Prog`, and the program
they were given is the core program that the parser and the checker
produce (or `chainProg n`). `checkBuilt ns core` links the two: it fails,
with an error, unless the value of `<ns>.A` is the term `progExpr core`
after unfolding definitions whose names are under `ns` (the builder's
lists, blocks and block lists: `R<c>`, `b<k>.R<c>`, `B<k>`, `L<k>`).
Unfolding a definition is a step of definitional equality, so on
success `<ns>.A` and `progExpr core` are equal by `rfl`, and a theorem
about `<ns>.A` is a theorem about the term `progExpr core`.

What is trusted on the file path is then the parser and the checker,
this encoder (`progExpr` is the term of the given program), and the
comparison below; not Lean's compiler.

## The encoder

`progExpr` writes the term of a `Prog` constructor by constructor. It
is written apart from the builder (`SeaBed.Deep.Cert.Elab.instrE`,
`pureStep`, `effStep`, `termE`, …), from the definitions of the types
in `SeaBed.Deep.Core`, so that a mistake in the builder's encoding is
not repeated here. It emits these forms (the builder emits the same, as
the kernel prefers them; the comparison does not normalise, so another
form fails the check, closed):

* a `Nat` is a raw literal (`Expr.lit (.natVal n)`), not
  `OfNat.ofNat`;
* a `BitVec w` value `x` is `BitVec.ofNat w x.toNat`, an `Int` is
  `Int.ofNat n` or `Int.negSucc n`, a `String` a string literal;
* a `List α` is `List.cons`/`List.nil` at universe `0`, an `Option` is
  `Option.some`/`Option.none`, a pair `Prod.mk`, an `Array` (the
  blocks) `List.toArray` of a list.

A constant of `PureOp.const` is a `Bool` or a bit vector; a pointer,
memory or poison constant has no term here, and the check fails with a
message.

## The comparison

`unfoldsTo` walks the two terms together with an explicit stack (the
lists of ops are as long as the program, too deep for recursion),
compares constants and literals, and unfolds a constant under `ns` of
the builder's side where it meets it. It visits each node of
`progExpr core` once and unfolds each such constant at most once per
term it is compared with, so it is linear in the size of the program.
-/

namespace SeaBed.Deep.Cert.Check

open Lean Meta Elab Command

private def u0 : Level := .zero
private def nat (n : Nat) : Expr := mkRawNatLit n
private def natT : Expr := mkConst ``Nat

private def listE (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun a acc => mkApp3 (mkConst ``List.cons [u0]) ty a acc)
    (mkApp (mkConst ``List.nil [u0]) ty)

private def listNatE (xs : List Nat) : Expr := listE natT (xs.toArray.map nat)

/-- The term of a context: its entries, `CtxEntry.iter n` or
`CtxEntry.summary`. -/
private def ctxE (c : SeaBed.Ctx) : Expr :=
  listE (mkConst ``SeaBed.CtxEntry) (c.toArray.map fun
    | .iter n => mkApp (mkConst ``SeaBed.CtxEntry.iter) (nat n)
    | .summary => mkConst ``SeaBed.CtxEntry.summary)

private def boolE : Bool → Expr
  | true => mkConst ``Bool.true
  | false => mkConst ``Bool.false

private def intE : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (nat n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (nat n)

private def bvE (w : Nat) (x : BitVec w) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (nat w) (nat x.toNat)

private def binKE : BinK → Expr
  | .add => mkConst ``BinK.add | .sub => mkConst ``BinK.sub | .mul => mkConst ``BinK.mul
  | .and => mkConst ``BinK.and | .or => mkConst ``BinK.or | .xor => mkConst ``BinK.xor
  | .shl => mkConst ``BinK.shl | .lshr => mkConst ``BinK.lshr | .urem => mkConst ``BinK.urem
  | .udiv => mkConst ``BinK.udiv | .sdiv => mkConst ``BinK.sdiv | .srem => mkConst ``BinK.srem
  | .ashr => mkConst ``BinK.ashr | .umin => mkConst ``BinK.umin | .umax => mkConst ``BinK.umax
  | .smin => mkConst ``BinK.smin | .smax => mkConst ``BinK.smax

private def boolKE : BoolK → Expr
  | .xor => mkConst ``BoolK.xor | .and => mkConst ``BoolK.and | .or => mkConst ``BoolK.or

private def ovfKE : OvfK → Expr
  | .uadd => mkConst ``OvfK.uadd | .sadd => mkConst ``OvfK.sadd
  | .usub => mkConst ``OvfK.usub | .ssub => mkConst ``OvfK.ssub
  | .umul => mkConst ``OvfK.umul | .smul => mkConst ``OvfK.smul

private def predE : Sea.Pred → Expr
  | .eq => mkConst ``Sea.Pred.eq | .ne => mkConst ``Sea.Pred.ne
  | .slt => mkConst ``Sea.Pred.slt | .sle => mkConst ``Sea.Pred.sle
  | .sgt => mkConst ``Sea.Pred.sgt | .sge => mkConst ``Sea.Pred.sge
  | .ult => mkConst ``Sea.Pred.ult | .ule => mkConst ``Sea.Pred.ule
  | .ugt => mkConst ``Sea.Pred.ugt | .uge => mkConst ``Sea.Pred.uge

/-- Certificates cover the data byte memory only: keyed, shadow and
key-indexed memories and keys have no term here. -/
private def kindE : Kind → Except String Expr
  | .bool => .ok (mkConst ``Kind.bool)
  | .bv w => .ok (mkApp (mkConst ``Kind.bv) (nat w))
  | .ptr => .ok (mkConst ``Kind.ptr)
  | .mem => .ok (mkConst ``Kind.mem)
  | .kmem _ => .error "a keyed, shadow or key-indexed memory"
  | .key => .error "a shadow key"

/-- The term of a constant: a `Bool` or a bit vector. -/
def valE : Val → Except String Expr
  | .bool b => .ok (mkApp (mkConst ``Val.bool) (boolE b))
  | .bv w x => .ok (mkApp2 (mkConst ``Val.bv) (nat w) (bvE w x))
  | .ptr _ => .error "a pointer constant"
  | .mem _ => .error "a memory constant"
  | .poison => .error "a poison constant"
  | .kmem .. => .error "a memory constant"
  | .key _ => .error "a key constant"

def pureOpE : PureOp → Except String Expr
  | .const v => return mkApp (mkConst ``PureOp.const) (← valE v)
  | .bin k w => return mkApp2 (mkConst ``PureOp.bin) (binKE k) (nat w)
  | .boolBin k => return mkApp (mkConst ``PureOp.boolBin) (boolKE k)
  | .ovf k w => return mkApp2 (mkConst ``PureOp.ovf) (ovfKE k) (nat w)
  | .icmp p w => return mkApp2 (mkConst ``PureOp.icmp) (predE p) (nat w)
  | .boolCmp ne => return mkApp (mkConst ``PureOp.boolCmp) (boolE ne)
  | .select k => return mkApp (mkConst ``PureOp.select) (← kindE k)
  | .zext src w => return mkApp2 (mkConst ``PureOp.zext) (nat src) (nat w)
  | .sext src w => return mkApp2 (mkConst ``PureOp.sext) (nat src) (nat w)
  | .truncBool src => return mkApp (mkConst ``PureOp.truncBool) (nat src)
  | .trunc src w => return mkApp2 (mkConst ``PureOp.trunc) (nat src) (nat w)
  | .bswap w => return mkApp (mkConst ``PureOp.bswap) (nat w)
  | .fshl w => return mkApp (mkConst ``PureOp.fshl) (nat w)
  | .fshr w => return mkApp (mkConst ``PureOp.fshr) (nat w)
  | .ctpopBool => return mkConst ``PureOp.ctpopBool
  | .ctpop w => return mkApp (mkConst ``PureOp.ctpop) (nat w)
  | .concat w1 w2 => return mkApp2 (mkConst ``PureOp.concat) (nat w1) (nat w2)
  | .extractBool src low => return mkApp2 (mkConst ``PureOp.extractBool) (nat src) (nat low)
  | .extract src low w => return mkApp3 (mkConst ``PureOp.extract) (nat src) (nat low) (nat w)
  | .ptrNull => return mkConst ``PureOp.ptrNull
  | .ptrAdd => return mkConst ``PureOp.ptrAdd
  | .ptrBase => return mkConst ``PureOp.ptrBase
  | .ptrIndex strides c =>
    return mkApp2 (mkConst ``PureOp.ptrIndex) (listE (mkConst ``Int) (strides.toArray.map intE))
      (intE c)
  | .ptrEq => return mkConst ``PureOp.ptrEq
  | .ptrNe => return mkConst ``PureOp.ptrNe
  | .isModified => return mkConst ``PureOp.isModified
  | .resetModified => return mkConst ``PureOp.resetModified
  | .memConst | .kmemConst _ | .shadowKey =>
    throw "sea.mem.const or sea.shadow.key (not covered by certificates)"
  | .bitcast w => return mkApp (mkConst ``PureOp.bitcast) (nat w)

def effOpE : EffOp → Except String Expr
  | .kmemNondet .. | .kload .. | .kstore .. | .kmemset _ | .kmemmove _ | .kmemhavoc .. =>
    throw "an access to a keyed, shadow or key-indexed memory (not covered by certificates)"
  | .memFill .. | .kmemFill .. | .fillOver .. => throw "sea.mem.fill (not covered by certificates)"
  | .boxSet .. | .kboxSet .. => throw "sea.box.set (not covered by certificates)"
  | .fp _ op => throw s!"{op.name}: the sea.fp ops are uninterpreted (the oracle's FP \
    interpretation); certificates and sea_deep have no rule for them"
  | op => .ok (effOpE' op)
where effOpE' : EffOp → Expr
  | .nondet w site => mkApp2 (mkConst ``EffOp.nondet) (nat w) (nat site)
  | .nondetBool site => mkApp (mkConst ``EffOp.nondetBool) (nat site)
  | .assume => mkConst ``EffOp.assume
  | .check k => mkApp (mkConst ``EffOp.check) (nat k)
  | .ptrCmp p => mkApp (mkConst ``EffOp.ptrCmp) (predE p)
  | .ptrDeref => mkConst ``EffOp.ptrDeref
  | .ptrNondet site => mkApp (mkConst ``EffOp.ptrNondet) (nat site)
  | .ptrToInt => mkConst ``EffOp.ptrToInt
  | .ptrFromInt => mkConst ``EffOp.ptrFromInt
  | .global name size => mkApp2 (mkConst ``EffOp.global) (mkStrLit name) (bvE 64 size)
  | .funcAddr name => mkApp (mkConst ``EffOp.funcAddr) (mkStrLit name)
  | .alloca site => mkApp (mkConst ``EffOp.alloca) (nat site)
  | .malloc site => mkApp (mkConst ``EffOp.malloc) (nat site)
  | .memNondet site => mkApp (mkConst ``EffOp.memNondet) (nat site)
  | .load n => mkApp (mkConst ``EffOp.load) (nat n)
  | .loadPtr => mkConst ``EffOp.loadPtr
  | .store n tracked => mkApp2 (mkConst ``EffOp.store) (nat n) (boolE tracked)
  | .storePtr tracked => mkApp (mkConst ``EffOp.storePtr) (boolE tracked)
  | .memset tracked => mkApp (mkConst ``EffOp.memset) (boolE tracked)
  | .memmove tracked => mkApp (mkConst ``EffOp.memmove) (boolE tracked)
  | .memhavoc site tracked => mkApp2 (mkConst ``EffOp.memhavoc) (nat site) (boolE tracked)
  | .nondetAt c w site => mkApp3 (mkConst ``EffOp.nondetAt) (ctxE c) (nat w) (nat site)
  | .nondetBoolAt c site => mkApp2 (mkConst ``EffOp.nondetBoolAt) (ctxE c) (nat site)
  | .memNondetAt c site => mkApp2 (mkConst ``EffOp.memNondetAt) (ctxE c) (nat site)
  | .memhavocAt c site tracked =>
    mkApp3 (mkConst ``EffOp.memhavocAt) (ctxE c) (nat site) (boolE tracked)
  -- not reached: `effOpE` refuses the `KMem` ops and fills first (a term of another
  -- op would only make the comparison fail)
  | _ => mkConst ``EffOp.assume

def optNatE : Option Nat → Expr
  | some d => mkApp2 (mkConst ``Option.some [u0]) natT (nat d)
  | none => mkApp (mkConst ``Option.none [u0]) natT

def instrE' : Instr → Except String Expr
  | .pure d op args tr loc => do
    let opE ← pureOpE op
    return mkApp5 (mkConst ``Instr.pure) (nat d) opE (listNatE args) (boolE tr) (mkStrLit loc)
  | .eff d op args tr loc =>
    return mkApp5 (mkConst ``Instr.eff) (optNatE d) (← effOpE op) (listNatE args) (boolE tr)
      (mkStrLit loc)

/-- The term of a terminator; a loop terminator and `sea.box.all` have
none (certificates cover loop-free programs without boxes). -/
def termE' : SeaBed.Deep.Term → Except String Expr
  | .br d as => return mkApp2 (mkConst ``Term.br) (nat d) (listNatE as)
  | .condBr c t ta f fa =>
    return mkApp5 (mkConst ``Term.condBr) (nat c) (nat t) (listNatE ta) (nat f) (listNatE fa)
  | .halt loc => return mkApp (mkConst ``Term.halt) (mkStrLit loc)
  | .unreachable loc => return mkApp (mkConst ``Term.unreachable) (mkStrLit loc)
  | .loop .. | .next .. | .exit .. => throw "a sea.loop"
  | .box .. => throw "a sea.box.all"

def blockE (b : CBlock) : Except String Expr := do
  let pairT := mkApp2 (mkConst ``Prod [u0, u0]) natT (mkConst ``String)
  let obs := b.observe.toArray.map fun (x, l) =>
    mkApp4 (mkConst ``Prod.mk [u0, u0]) natT (mkConst ``String) (nat x) (mkStrLit l)
  let body ← b.body.toArray.mapM instrE'
  return mkApp4 (mkConst ``CBlock.mk) (listNatE b.params) (listE pairT obs)
    (listE (mkConst ``Instr) body) (← termE' b.term)

/-- The term of a program, written apart from the builder. -/
def progExpr (p : Prog) : Except String Expr := do
  let bs ← p.blocks.mapM blockE
  let cblockT := mkConst ``CBlock
  return mkApp2 (mkConst ``Prog.mk) (nat p.slots)
    (mkApp2 (mkConst ``List.toArray [u0]) cblockT (listE cblockT bs))

/-- `a` unfolds to `e`: the two are equal as terms (`==` on leaves)
after unfolding, on `a`'s side, constants under `ns` that are
definitions without universe parameters. -/
def unfoldsTo (env : Environment) (ns : Name) (e a : Expr) : Bool := Id.run do
  let mut stack : Array (Expr × Expr) := #[(e, a)]
  -- the constants unfolded, with the term each was compared with
  let mut seen : Std.HashSet (Name × Expr) := {}
  while h : stack.size > 0 do
    let (e, a) := stack[stack.size - 1]
    stack := stack.pop
    -- unfold a builder constant
    if let .const c [] := a then
      if ns.isPrefixOf c && !(e matches .const ..) then
        let some (.defnInfo v) := env.find? c | return false
        if seen.contains (c, e) then continue
        seen := seen.insert (c, e)
        stack := stack.push (e, v.value)
        continue
    match e, a with
    | .app f x, .app g y =>
      -- the argument after the function: a list's head before its tail
      stack := stack.push (x, y) |>.push (f, g)
    | .app .., _ | _, .app .. => return false
    | _, _ => unless e == a do return false
  return true

/-- Fail closed: the constant `<ns>.A` that the builder added is, after
unfolding the builder's constants under `ns`, the term of the checked
program `core` (`progExpr`). -/
def checkBuilt (ns : Name) (core : Prog) : CommandElabM Unit := do
  let aName := ns ++ `A
  let some (.defnInfo v) := (← getEnv).find? aName
    | throwError "sea_cert: {aName}, the program the builder encoded, is not a definition"
  let e ← match progExpr core with
    | .ok e => pure e
    | .error what => throwError "sea_cert: the checked program has {what}, which has no term to compare {aName} with"
  unless v.type == mkConst ``Prog && v.levelParams.isEmpty && unfoldsTo (← getEnv) ns e v.value do
    throwError "sea_cert: {aName}, the program the builder encoded, differs from the checked program"

/-- Resolve a fixture path for file-loading commands (`sea_cert_multi_file`,
`sea_deep_file`). The base directory is chosen strictly from the literal
spelling so Lake's cache never depends on whether another file exists:
- absolute paths stay unchanged;
- `./` and `../` paths resolve relative to the declaring Lean source file;
- bare relative paths resolve relative to the working directory. -/
def resolveFixturePath (path : String) : CommandElabM System.FilePath := do
  let p : System.FilePath := path
  if p.isAbsolute then
    return p
  if path.startsWith "./" || path.startsWith "../" then
    let srcFile : System.FilePath := ← getFileName
    if let some dir := srcFile.parent then
      return dir / p
  return p

end SeaBed.Deep.Cert.Check
