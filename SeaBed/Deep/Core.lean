-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Ops
import SeaBed.Shallow.MemOps
import SeaBed.Shallow.Loop
import SeaBed.Shallow.KMem
import SeaBed.Shallow.MemFill
import SeaBed.Shallow.Box
import SeaBed.Shallow.BoxSet
import SeaBed.Deep.Syntax
import SeaBed.Deep.Trace

/-!
# The core of the deep embedding: resolved programs and their ops

`SeaBed.Deep.Syntax` keeps a program as MLIR prints it: values and blocks
by name, ops by name with their attributes. This module gives the form
that the denotation (`SeaBed.Deep.Denote`) runs: each SSA value is a slot
number, each block an index, and each op is decoded once into a
constructor of `PureOp` or `EffOp` with its widths, sites and predicate.
`SeaBed.Deep.Check` builds it from the syntax and rejects what the
shallow embedding does not cover.

## Values are dynamically typed

A run keeps its SSA values in an environment, an array of `Val` indexed
by slot. `Val` is a sum of the shallow types: `Bool` for `i1`,
`BitVec w` for `iN`, `Ptr`, `Mem`, and `poison`, the value of a slot
that nothing has written. The checker (`SeaBed.Deep.Check`) checks what
makes these tests pass for a program it accepts: every operand of an op
has the type the op expects (kind and width), every branch passes as
many values as its target has arguments, of their types, the condition
of a `sea.cond_br` is an `i1`, every successor is a block of the
program, and every use of a value comes after its definition in the
same block or in a block that dominates it. The denotation still tests
the kind of each operand, and a value of the wrong kind, a `poison`
(a slot read before it is written), or a branch to a block the program
does not have ends the run as `stuck` (an outcome sea-run cannot reach,
which a comparison with sea-run reports). These are the run-time traces
of a checker bug, not outcomes of a checked program. An intrinsically
typed core (typed SSA contexts) would make those tests disappear, but
the contexts would have to be built and indexed at run time, for
programs with hundreds of thousands of values.

## The meaning of each op

`PureOp.eval` and `EffOp.denote` give each op the shallow function the
generator (`SeaBed.Deep.Gen`, `opStmt`) writes for it, applied the same
way, so that the denotation of a program and the generated program
unfold to the same terms (`SeaBed.Deep.Denote`). Integer operands that
are `i1` (`Bool`) are converted with `Bv.ofBool` where the generator
converts them, and sizes and lengths are zero-extended to 64 bits where
the generator does it.
-/

namespace SeaBed.Deep

/-- A run-time value: the shallow type of an SSA value. -/
inductive Val where
  /-- An `i1`. -/
  | bool (b : Bool)
  /-- An `iN`, `N ≠ 1`. -/
  | bv (w : Nat) (x : BitVec w)
  /-- A `!sea.ptr<64>`. -/
  | ptr (p : Ptr)
  /-- A `!sea.mem<!sea.ptr<64>, i8>`. -/
  | mem (m : Mem)
  /-- No value: a slot that nothing has written. Every operand test
  fails on it, so reading it ends the run as `stuck`. -/
  | poison
  /-- A memory of `c`-bit cells other than the data byte memory: a
  keyed, shadow or key-indexed memory (`SeaBed.Shallow.KMem`). -/
  | kmem (c : Nat) (m : KMem c)
  /-- A `!sea.key<64>`. -/
  | key (k : Key)

/-- The default value is `poison`, so that a read of a slot that was
never written, or of a slot out of range (`env[i]!`), is `stuck` and not
a value of some type. -/
instance : Inhabited Val := ⟨.poison⟩

instance : Repr Val where
  reprPrec v n := Repr.addAppParen (match v with
    | .bool b => s!"Val.bool {b}"
    | .bv w x => s!"Val.bv {w} {x.toNat}#{w}"
    | .ptr p => s!"Val.ptr {reprArg p}"
    | .mem _ => "Val.mem _"
    | .poison => "Val.poison"
    | .kmem c _ => s!"Val.kmem {c} _"
    | .key k => s!"Val.key {reprArg k}") n

/-- Equality of values that a program can hold as a constant (memories
are never equal). -/
instance : BEq Val where
  beq
    | .bool a, .bool b => a == b
    | .bv w x, .bv w' y => w == w' && x.toNat == y.toNat
    | .ptr p, .ptr q => p == q
    | .key k, .key k' => k == k'
    | _, _ => false

/-- An environment: the value of each slot. -/
abbrev Env := Array Val

namespace Val

/-- The value as a `Bool`. -/
@[inline] def getBool : Val → Except Outcome Bool
  | .bool b => .ok b
  | _ => .error .stuck

/-- The value as a `w`-bit vector. An `i1` is converted with `Bv.ofBool`
when `w = 1`, as the generator does where an `i1` meets a bit-vector op
(`asBv`). -/
@[inline] def getBv (w : Nat) : Val → Except Outcome (BitVec w)
  | .bv w' x => if h : w' = w then .ok (h ▸ x) else .error .stuck
  | .bool b => if h : 1 = w then .ok (h ▸ Bv.ofBool b) else .error .stuck
  | _ => .error .stuck

/-- An integer operand as 64 bits, zero-extended: the generator's `asU64`
(sizes, lengths, the offset of `sea.ptr.add`). -/
@[inline] def getU64 : Val → Except Outcome (BitVec 64)
  | .bv w x => if h : w = 64 then .ok (h ▸ x) else .ok (x.setWidth 64)
  | .bool b => .ok ((Bv.ofBool b).setWidth 64)
  | _ => .error .stuck

/-- An index of `sea.ptr.index` as 64 bits, sign-extended. -/
@[inline] def getI64 : Val → Except Outcome (BitVec 64)
  | .bv w x => if h : w = 64 then .ok (h ▸ x) else .ok (x.signExtend 64)
  | .bool b => .ok ((Bv.ofBool b).signExtend 64)
  | _ => .error .stuck

@[inline] def getPtr : Val → Except Outcome Ptr
  | .ptr p => .ok p
  | _ => .error .stuck

@[inline] def getMem : Val → Except Outcome Mem
  | .mem m => .ok m
  | _ => .error .stuck

/-- The value as a memory of `c`-bit cells. -/
@[inline] def getKMem (c : Nat) : Val → Except Outcome (KMem c)
  | .kmem c' m => if h : c' = c then .ok (h ▸ m) else .error .stuck
  | _ => .error .stuck

@[inline] def getKey : Val → Except Outcome Key
  | .key k => .ok k
  | _ => .error .stuck

/-- A `w`-bit result as a value: an `i1` is a `Bool` (bit 0). -/
def ofBv (w : Nat) (x : BitVec w) : Val :=
  if w = 1 then .bool (x.getLsbD 0) else .bv w x

/-- An integer constant of width `w` as a value: `i1` is a `Bool`, and
the literal is written as the generator writes it (`bvLit`). -/
def ofInt (w : Nat) (v : Int) : Val :=
  if w = 1 then .bool (if v == 0 then false else true)
  else .bv w (if v ≥ 0 then BitVec.ofNat w v.toNat else BitVec.ofInt w v)

/-- The text a trace prints for the value (`SeaBed.Deep.Trace`). A
memory is never printed. -/
def render (t : ObjTable) : Val → String
  | .bool b => TraceValue.render t b
  | .bv _ x => TraceValue.render t x
  | .ptr p => TraceValue.render t p
  | .mem _ => "<mem>"
  | .poison => "<poison>"
  | .kmem .. => "<mem>"
  | .key k => TraceValue.render t k

end Val

/-! ## Pure ops -/

/-- The bit-vector ops with two operands and a result of their width. -/
inductive BinK where
  | add | sub | mul | and | or | xor | shl | lshr | urem
  | udiv | sdiv | srem | ashr | umin | umax | smin | smax
  deriving Repr, BEq, DecidableEq

/-- The function of a `BinK` on `w`-bit vectors, as the generator writes
it (`binOp`, `binFun`). -/
def BinK.eval {w : Nat} : BinK → BitVec w → BitVec w → BitVec w
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .shl, x, y => x <<< y
  | .lshr, x, y => x >>> y
  | .urem, x, y => x % y
  | .udiv, x, y => BitVec.smtUDiv x y
  | .sdiv, x, y => BitVec.smtSDiv x y
  | .srem, x, y => BitVec.srem x y
  | .ashr, x, y => BitVec.sshiftRight' x y
  | .umin, x, y => Bv.umin x y
  | .umax, x, y => Bv.umax x y
  | .smin, x, y => Bv.smin x y
  | .smax, x, y => Bv.smax x y

/-- The connectives of the ops that have an `i1` form: `sea.add`,
`sea.sub` and `sea.xor` are `^^`, `sea.mul` and `sea.and` are `&&`,
`sea.or` is `||`. -/
inductive BoolK where
  | xor | and | or
  deriving Repr, BEq, DecidableEq

def BoolK.eval : BoolK → Bool → Bool → Bool
  | .xor, a, b => a ^^ b
  | .and, a, b => a && b
  | .or, a, b => a || b

/-- The overflow tests (`sea.uaddo` ...), with an `i1` result. -/
inductive OvfK where
  | uadd | sadd | usub | ssub | umul | smul
  deriving Repr, BEq, DecidableEq

def OvfK.eval {w : Nat} : OvfK → BitVec w → BitVec w → Bool
  | .uadd, x, y => BitVec.uaddOverflow x y
  | .sadd, x, y => BitVec.saddOverflow x y
  | .usub, x, y => BitVec.usubOverflow x y
  | .ssub, x, y => BitVec.ssubOverflow x y
  | .umul, x, y => BitVec.umulOverflow x y
  | .smul, x, y => BitVec.smulOverflow x y

/-- The kind of a value, for `sea.select`. -/
inductive Kind where
  | bool | bv (w : Nat) | ptr | mem
  /-- A memory of the form `f` (`Val.kmem f.cell`). -/
  | kmem (f : MemForm)
  | key
  deriving Repr, BEq

/-- An op without an effect: its result is a function of its operands.
Widths are those of the operands, unless said otherwise. -/
inductive PureOp where
  /-- `sea.const`. -/
  | const (v : Val)
  | bin (k : BinK) (w : Nat)
  | boolBin (k : BoolK)
  | ovf (k : OvfK) (w : Nat)
  /-- `sea.icmp` on `w`-bit operands (`i1` operands converted, `w = 1`). -/
  | icmp (p : Sea.Pred) (w : Nat)
  /-- `sea.icmp eq` or `ne` on `i1`: equality of `Bool`s. -/
  | boolCmp (ne : Bool)
  /-- `sea.select` on values of the given kind. -/
  | select (k : Kind)
  /-- `sea.bitcast` between a float type and the integer type of the same
  width `w`: a float is its bits, so the op is the identity. -/
  | bitcast (w : Nat)
  /-- `sea.zext` and `sea.sext` from `src` bits to `w` bits. -/
  | zext (src w : Nat)
  | sext (src w : Nat)
  /-- `sea.trunc` to `i1`: bit 0. -/
  | truncBool (src : Nat)
  | trunc (src w : Nat)
  | bswap (w : Nat)
  | fshl (w : Nat)
  | fshr (w : Nat)
  /-- `sea.ctpop` on `i1` is the identity. -/
  | ctpopBool
  | ctpop (w : Nat)
  | concat (w1 w2 : Nat)
  /-- `sea.extract` of one bit, as an `i1`. -/
  | extractBool (src low : Nat)
  | extract (src low w : Nat)
  | ptrNull
  | ptrAdd
  | ptrBase
  /-- `sea.ptr.index %p, %i...`: the stride of each index, then the
  constant offset. The offset is added as `BitVec.ofInt 64 c` (the
  generator's `c#64` for `c ≥ 0`: the same value, not the same term). -/
  | ptrIndex (strides : List Int) (c : Int)
  | ptrEq
  | ptrNe
  | isModified
  | resetModified
  /-- `sea.mem.const %v` of a data byte memory (`Mem.const`). -/
  | memConst
  /-- `sea.mem.const %v [shadow]` of a memory of the form `f`
  (`KMem.const`). -/
  | kmemConst (f : MemForm)
  /-- `sea.shadow.key %b, %o` (`Sea.shadowKey`): `limit` unless `%b` is
  an object start. -/
  | shadowKey
  deriving Repr, BEq

/-- A term `x * stride` of `sea.ptr.index`, `x` alone for stride 1, as
the generator writes it. The stride is the constant `BitVec.ofInt 64 s`;
the generator writes `s#64` for a non-negative stride, a different term
with the same value (the kernel unfolds both to the same literal). -/
def indexTerm (x : BitVec 64) (s : Int) : BitVec 64 :=
  if s == 1 then x else x * BitVec.ofInt 64 s

/-- The sum of the terms of `sea.ptr.index`, left to right; `none` when
there are none. -/
def sumTerms : List (BitVec 64) → Option (BitVec 64)
  | [] => none
  | x :: xs => some (xs.foldl (· + ·) x)

open Except in
/-- The value of a pure op on its operands, or `stuck` for operands of
the wrong kind or number (which a checked program never has). -/
def PureOp.eval (op : PureOp) (args : List Val) : Except Outcome Val :=
  match op, args with
  | .const v, [] => pure v
  | .bin k w, [a, b] => do return .bv w (k.eval (← a.getBv w) (← b.getBv w))
  | .boolBin k, [a, b] => do return .bool (k.eval (← a.getBool) (← b.getBool))
  | .ovf k w, [a, b] => do return .bool (k.eval (← a.getBv w) (← b.getBv w))
  | .icmp p w, [a, b] => do return .bool (p.eval (← a.getBv w) (← b.getBv w))
  | .boolCmp ne, [a, b] => do
    let x ← a.getBool
    let y ← b.getBool
    return .bool (if ne then x != y else x == y)
  | .select .bool, [c, a, b] => do
    let x ← a.getBool
    let y ← b.getBool
    return .bool (if (← c.getBool) then x else y)
  | .select (.bv w), [c, a, b] => do
    let x ← a.getBv w
    let y ← b.getBv w
    return .bv w (if (← c.getBool) then x else y)
  | .select .ptr, [c, a, b] => do
    let x ← a.getPtr
    let y ← b.getPtr
    return .ptr (if (← c.getBool) then x else y)
  | .select .mem, [c, a, b] => do
    let x ← a.getMem
    let y ← b.getMem
    return .mem (if (← c.getBool) then x else y)
  | .select (.kmem f), [c, a, b] => do
    let x ← a.getKMem f.cell
    let y ← b.getKMem f.cell
    return .kmem f.cell (if (← c.getBool) then x else y)
  | .select .key, [c, a, b] => do
    let x ← a.getKey
    let y ← b.getKey
    return .key (if (← c.getBool) then x else y)
  | .bitcast w, [a] => do return .bv w (← a.getBv w)
  | .zext src w, [a] => do return .bv w ((← a.getBv src).setWidth w)
  | .sext src w, [a] => do return .bv w ((← a.getBv src).signExtend w)
  | .truncBool src, [a] => do return .bool ((← a.getBv src).getLsbD 0)
  | .trunc src w, [a] => do return .bv w ((← a.getBv src).setWidth w)
  | .bswap w, [a] => do return .bv w (Bv.bswap (← a.getBv w))
  | .fshl w, [a, b, c] => do return .bv w (Bv.fshl (← a.getBv w) (← b.getBv w) (← c.getBv w))
  | .fshr w, [a, b, c] => do return .bv w (Bv.fshr (← a.getBv w) (← b.getBv w) (← c.getBv w))
  | .ctpopBool, [a] => do return .bool (← a.getBool)
  | .ctpop w, [a] => do return .bv w (← a.getBv w).cpop
  | .concat w1 w2, [a, b] => do return .bv (w1 + w2) ((← a.getBv w1) ++ (← b.getBv w2))
  | .extractBool src low, [a] => do return .bool ((← a.getBv src).getLsbD low)
  | .extract src low w, [a] => do return .bv w ((← a.getBv src).extractLsb' low w)
  | .ptrNull, [] => pure (.ptr Ptr.null)
  | .ptrAdd, [p, k] => do return .ptr ((← p.getPtr).add (← k.getU64))
  | .ptrBase, [p] => do return .ptr (Ptr.mk (← p.getPtr).obj 0)
  | .ptrIndex strides c, p :: idx => do
    let p ← p.getPtr
    if idx.length != strides.length then throw .stuck
    let mut terms : Array (BitVec 64) := #[]
    for (i, s) in idx.zip strides do
      terms := terms.push (indexTerm (← i.getI64) s)
    if c != 0 then terms := terms.push (BitVec.ofInt 64 c)
    return .ptr (match sumTerms terms.toList with
      | none => p
      | some k => p.add k)
  | .ptrEq, [a, b] => do return .bool ((← a.getPtr) == (← b.getPtr))
  | .ptrNe, [a, b] => do return .bool ((← a.getPtr) != (← b.getPtr))
  | .isModified, [m, p] => do return .bool ((← m.getMem).isModified (← p.getPtr))
  | .resetModified, [m, p] => do return .mem ((← m.getMem).resetModified (← p.getPtr))
  | .memConst, [v] => do return .mem (Mem.const (← v.getBv 8))
  | .kmemConst f, [v] => do return .kmem f.cell (KMem.const (← v.getBv f.cell))
  | .shadowKey, [b, o] => do
    let p ← b.getPtr
    -- a base that is not an object start is a `limit` (`Sea.shadowKey`)
    if p.off != 0 then throw .limit
    return .key (Key.ofPtr p (← o.getBv 65))
  | _, _ => throw .stuck

/-! ## The body of a `sea.box.set` -/

/-- One op of a `sea.box.set` body: a pure op, its result slot, its
operand slots and its location (for the trace). -/
structure SetOp where
  dst : Nat
  op : PureOp
  args : List Nat
  loc : String
  deriving Repr, BEq

/-- The body of a `sea.box.set` (`SeaBed.Shallow.BoxSet`), resolved: one
block of pure integer ops over slots of its own (`slots` of them), as a
summary region's (`SumRegion`). Slots `0 … ncaps - 1` hold the values of
the enclosing blocks that the body reads, which the op takes as operands
after its memory, address and count; `idx` is the slot of the index
argument `%t` (`idxLoc` its location), `ops` the body's ops and `yield`
the slot `sea.yield` reads. -/
structure SetBody where
  slots : Nat
  ncaps : Nat
  idx : Nat
  idxLoc : String
  ops : List SetOp
  yield : Nat
  deriving Repr, BEq

/-- The environment of a set body at index `t`: the outer values `caps`
in slots `0 … ncaps - 1`, `t` in the index slot. -/
def SetBody.bind (b : SetBody) (caps : List Val) (t : BitVec 64) : Array Val :=
  let env := (caps.zip (List.range caps.length)).foldl (fun e (v, i) => e.set! i v)
    (Array.replicate b.slots (default : Val))
  env.set! b.idx (.bv 64 t)

/-- The body's ops from the environment `env`, in order. -/
def SetBody.runOps : List SetOp → Array Val → Except Outcome (Array Val)
  | [], env => .ok env
  | o :: os, env =>
    match o.op.eval (o.args.map fun a => env[a]!) with
    | .ok v => SetBody.runOps os (env.set! o.dst v)
    | .error e => .error e

/-- The cell a set body yields at index `t`, of `c` bits, or `stuck` for
outer values of the wrong number or kind, which a checked program never
passes. -/
def SetBody.eval (b : SetBody) (c : Nat) (caps : List Val) (t : BitVec 64) :
    Except Outcome (BitVec c) :=
  if caps.length != b.ncaps then .error .stuck
  else match SetBody.runOps b.ops (b.bind caps t) with
    | .ok env => env[b.yield]!.getBv c
    | .error e => .error e

/-- The body as the function of `sea.box.set` (`Sea.boxSet`,
`Sea.kboxSet`): the cell at every index. sea-mlir's verifier admits only
pure integer ops, which are total, so on outer values of the right kinds
the body yields a cell at every index; the body is run once at index 0
to find a wrong kind, which ends the run `stuck` (a checker bug) as an
operand test does, before the set. -/
def SetBody.fn (b : SetBody) (c : Nat) (caps : List Val) :
    Except Outcome (BitVec 64 → BitVec c) :=
  match b.eval c caps 0 with
  | .error e => .error e
  | .ok _ => .ok fun t =>
    match b.eval c caps t with
    | .ok v => v
    | .error _ => 0

/-! ## The `sea.fp` ops -/

/-- The value of a `sea.fp` op on its operands under the interpretation
`I` and the environment `e` (`SeaBed.Shallow.Float`), or `stuck` for
operands of the wrong kind or number (which a checked program never
has). A float operand is the bit-vector of its format's width; an `i1`
operand or result of a conversion is a `Bool`, as everywhere. -/
def _root_.SeaBed.FpOp.eval (op : FpOp) (I : FPInterp) (e : FpEnv) (args : List Val) : Except Outcome Val :=
  match op, args with
  | .bin k rm f, [a, b] => do
    return .bv f.width (I.bin e k rm f (← a.getBv f.width) (← b.getBv f.width))
  | .fma rm f, [a, b, c] => do
    return .bv f.width (I.fma e rm f (← a.getBv f.width) (← b.getBv f.width) (← c.getBv f.width))
  | .convert rm src dst, [a] => do return .bv dst.width (I.convert e rm src dst (← a.getBv src.width))
  | .fromInt sg rm w f, [a] => do return .bv f.width (I.fromInt e sg rm w f (← a.getBv w))
  | .toInt sg rm f w _, [a] => do return Val.ofBv w (I.toInt e sg rm f w (← a.getBv f.width))
  | .cmp p f, [a, b] => do return .bool (I.cmp e p f (← a.getBv f.width) (← b.getBv f.width))
  | .classify m f, [a] => do return .bool (I.classify e m f (← a.getBv f.width))
  | _, _ => throw .stuck

/-- The kind of a `sea.fp` op's result. -/
def _root_.SeaBed.FpOp.resultKind : FpOp → Kind
  | .bin _ _ f | .fma _ f | .convert _ _ f | .fromInt _ _ _ f => .bv f.width
  | .toInt _ _ _ w _ => if w = 1 then .bool else .bv w
  | .cmp .. | .classify .. => .bool

/-- Whether a `sea.fp` op's operands have the right kinds and number
does not depend on the interpretation or the environment. -/
theorem _root_.SeaBed.FpOp.eval_ok_iff (op : FpOp) (I I' : FPInterp) (e e' : FpEnv) (args : List Val) :
    (op.eval I e args).map (fun _ => ()) = (op.eval I' e' args).map (fun _ => ()) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> cases op <;>
    simp only [FpOp.eval, bind, Except.bind, pure, Except.pure] <;> (try rfl)
  case cons.nil.convert _ src _ => cases a.getBv src.width <;> rfl
  case cons.nil.fromInt _ _ w _ => cases a.getBv w <;> rfl
  case cons.nil.toInt _ _ f _ _ => cases a.getBv f.width <;> rfl
  case cons.nil.classify _ f => cases a.getBv f.width <;> rfl
  case cons.cons.nil.bin _ _ f => cases a.getBv f.width <;> cases b.getBv f.width <;> rfl
  case cons.cons.nil.cmp _ f => cases a.getBv f.width <;> cases b.getBv f.width <;> rfl
  case cons.cons.cons.nil.fma _ f =>
    cases a.getBv f.width <;> cases b.getBv f.width <;> cases c.getBv f.width <;> rfl

/-- A `sea.fp` op makes a `Bool` or a bit-vector, never a pointer or a
memory. -/
theorem _root_.SeaBed.FpOp.eval_scalar {op : FpOp} {I : FPInterp} {e : FpEnv} {args : List Val}
    {v : Val} (h : op.eval I e args = .ok v) : (∃ b, v = .bool b) ∨ (∃ w x, v = .bv w x) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> cases op <;>
    simp only [FpOp.eval, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, reduceCtorEq] at h
  all_goals
    repeat' split at h
  all_goals
    simp only [reduceCtorEq, Except.ok.injEq] at h
  all_goals
    subst h
    try simp only [Val.ofBv]
    try split
  all_goals simp

/-! ## Ops with an effect -/

/-- An op that reads the oracle, reads or extends the object table, or
can end the run. -/
inductive EffOp where
  | nondet (w site : Nat)
  | nondetBool (site : Nat)
  | assume
  /-- `sea.assert`, with the number the generator gives it (asserts are
  numbered in program order). -/
  | check (k : Nat)
  | ptrCmp (p : Sea.Pred)
  | ptrDeref
  | ptrNondet (site : Nat)
  | ptrToInt
  | ptrFromInt
  | global (name : String) (size : BitVec 64)
  | funcAddr (name : String)
  | alloca (site : Nat)
  | malloc (site : Nat)
  | memNondet (site : Nat)
  /-- `sea.load` of `n` bytes as an integer. -/
  | load (n : Nat)
  | loadPtr
  /-- `sea.store` of `n` bytes of an integer. -/
  | store (n : Nat) (tracked : Bool)
  | storePtr (tracked : Bool)
  | memset (tracked : Bool)
  | memmove (tracked : Bool)
  | memhavoc (site : Nat) (tracked : Bool)
  /-- A site with a context of its own (an op's `ctx` attribute, which
  sea-unroll and sea-summarize-loops give their copies): `sea.nondet`,
  `sea.mem.nondet` or `sea.memhavoc` read at the context `c`, outermost
  first, instead of at the run's context. An entry is an iteration index
  or the summary entry `*` (`CtxEntry.summary`, sea-mlir's
  `kSummaryCtxEntry`). The checker takes it only outside a `sea.loop`
  body, where the run's context is `[]`. -/
  | nondetAt (c : Ctx) (w site : Nat)
  /-- `sea.nondet` of an `i1` read at the context `c`. -/
  | nondetBoolAt (c : Ctx) (site : Nat)
  /-- `sea.mem.nondet` read at the context `c`. -/
  | memNondetAt (c : Ctx) (site : Nat)
  /-- `sea.memhavoc` read at the context `c`. -/
  | memhavocAt (c : Ctx) (site : Nat) (tracked : Bool)
  /-- `sea.mem.nondet` of a memory of the form `f`, at its own context
  if it has one. -/
  | kmemNondet (f : MemForm) (site : Nat) (c : Option Ctx)
  /-- `sea.load` of `n` cells of a memory of the form `f`, as an integer. -/
  | kload (f : MemForm) (n : Nat)
  /-- `sea.store` of `n` cells of an integer. -/
  | kstore (f : MemForm) (n : Nat)
  | kmemset (f : MemForm)
  | kmemmove (f : MemForm)
  | kmemhavoc (f : MemForm) (site : Nat) (c : Option Ctx)
  /-- `sea.mem.fill` of the data byte memory: its cells, each below
  `2^8` (`cellsOf 8`), and `tracked`. -/
  | memFill (data : Array Nat) (tracked : Bool)
  /-- `sea.mem.fill` of a memory of the form `f`: its cells, each below
  `2^f.cell`. -/
  | kmemFill (f : MemForm) (data : Array Nat)
  /-- `sea.mem.fill` of `n > maxDenseElems` cells, whose data sea-bed
  does not read, of the data byte memory (`none`) or of a memory of the
  form `f`: `limit` (`Sea.fillOver`). -/
  | fillOver (f : Option MemForm) (n : Nat)
  /-- `sea.box.set` of the data byte memory, stride 1
  (`Sea.boxSet`): its body and `tracked`. Its operands are the memory,
  the address, the count and then the outer values the body reads. -/
  | boxSet (body : SetBody) (tracked : Bool)
  /-- `sea.box.set` of a memory of the form `f` of stride `2^a`
  (`Sea.kboxSet`); operands as `boxSet`. -/
  | kboxSet (f : MemForm) (a : Nat) (body : SetBody)
  /-- A `sea.fp` op in the module's FP environment `e`. It is pure and
  total in sea-mlir; its value is the oracle's interpretation of the op
  (`Oracle.fp`, `Sea.fp`), which makes every theorem about runs hold for
  every interpretation. -/
  | fp (e : FpEnv) (op : FpOp)
  deriving Repr, BEq

/-- Whether the op is a site with a context of its own (`nondetAt`, ...). -/
def EffOp.ownCtx : EffOp → Bool
  | .nondetAt .. | .nondetBoolAt .. | .memNondetAt .. | .memhavocAt .. => true
  | .kmemNondet _ _ c | .kmemhavoc _ _ c => c.isSome
  | _ => false

namespace MemForm

/-- The address of an access: a key for a key-indexed memory, else a
pointer, `shadow` or `data` as the role says. -/
@[inline] def addr (f : MemForm) (v : Val) : Except Outcome KAddr :=
  if f.keyIdx then KAddr.key <$> v.getKey
  else if f.shadow then KAddr.shadow <$> v.getPtr
  else KAddr.data <$> v.getPtr

/-- The length of a range op as a number: an index-width integer, 64
bits for a pointer index (`Val.getU64`), 129 for a key. -/
@[inline] def len (f : MemForm) (v : Val) : Except Outcome Nat :=
  if f.keyIdx then BitVec.toNat <$> v.getBv 129 else BitVec.toNat <$> v.getU64

/-- The cell a memset writes from its value: a keyed memory repeats the
byte across the cell (`APInt::getSplat`, I:1924-1930 at sea-mlir
067e18ac), the exact layout's value is the cell. -/
@[inline] def memsetCell (f : MemForm) (v : Val) : Except Outcome (BitVec f.cell) :=
  if f.keyed then (fun b => (BitVec.replicate (f.cell / 8) b).setWidth f.cell) <$> v.getBv 8
  else v.getBv f.cell

/-- Run `x` at the op's own context `c`, if it has one. -/
@[inline] def atCtx? (c : Option Ctx) (x : Sea α) : Sea α :=
  match c with
  | some c => Sea.atCtx c x
  | none => x

end MemForm

/-- Lift a result of an operand test into `Sea`. -/
@[inline] def liftE (x : Except Outcome α) : Sea α := fun _ t =>
  match x with
  | .ok a => .ok (a, t)
  | .error e => .error e

/-- The run of an op with an effect on its operands, in continuation
style: the op's shallow computation, bound to `k` of its result. An op
without a result (an assume, an assert) passes `.bool true`, which is
dropped.

Each case binds the shallow op itself to the continuation, as a `do`
block of the generated program does, and not a computation of a `Val`
that is bound afterwards: a bind of a bind is the same program only up
to the monad laws, while this form unfolds to the generated program's
own terms (`SeaBed.Examples.Deep`). `EffOp.eval` is the op with the
trivial continuation. -/
def EffOp.denote (op : EffOp) (args : List Val) (k : Val → Sea β) : Sea β :=
  match op, args with
  | .nondet w site, [] => do let x ← Sea.nondet w site; k (.bv w x)
  | .nondetBool site, [] => do let x ← Sea.nondetBool site; k (.bool x)
  | .assume, [c] => do Sea.assume (← liftE c.getBool); k (.bool true)
  | .check n, [c] => do Sea.check n (← liftE c.getBool); k (.bool true)
  | .ptrCmp p, [a, b] => do
    let x ← Sea.ptrCmp p (← liftE a.getPtr) (← liftE b.getPtr); k (.bool x)
  | .ptrDeref, [p, n] => do
    let x ← Sea.ptrDeref (← liftE p.getPtr) (← liftE n.getU64); k (.bool x)
  | .ptrNondet site, [] => do let x ← Sea.ptrNondet site; k (.ptr x)
  | .ptrToInt, [p] => do let x ← Sea.ptrToInt (← liftE p.getPtr); k (.bv 64 x)
  | .ptrFromInt, [v] => do let x ← Sea.ptrFromInt (← liftE (v.getBv 64)); k (.ptr x)
  | .global name size, [] => do let x ← Sea.global name size; k (.ptr x)
  | .funcAddr name, [] => do let x ← Sea.funcAddr name; k (.ptr x)
  | .alloca site, [n] => do let x ← Sea.alloca (← liftE n.getU64) site; k (.ptr x)
  | .malloc site, [n] => do let x ← Sea.malloc (← liftE n.getU64) site; k (.ptr x)
  | .memNondet site, [] => do let x ← Sea.memNondet site; k (.mem x)
  | .load n, [m, p] => do
    let x ← Sea.load n (← liftE m.getMem) (← liftE p.getPtr); k (.bv (8 * n) x)
  | .loadPtr, [m, p] => do
    let x ← Sea.loadPtr (← liftE m.getMem) (← liftE p.getPtr); k (.ptr x)
  | .store n tracked, [m, p, v] => do
    let m ← liftE m.getMem
    let p ← liftE p.getPtr
    let v ← liftE (v.getBv (8 * n))
    if tracked then do let x ← (Mem.track · p) <$> Sea.store n m p v; k (.mem x)
    else do let x ← Sea.store n m p v; k (.mem x)
  | .storePtr tracked, [m, p, q] => do
    let m ← liftE m.getMem
    let p ← liftE p.getPtr
    let q ← liftE q.getPtr
    if tracked then do let x ← (Mem.track · p) <$> Sea.storePtr m p q; k (.mem x)
    else do let x ← Sea.storePtr m p q; k (.mem x)
  | .memset tracked, [m, p, v, n] => do
    let x ← Sea.memset (← liftE m.getMem) (← liftE p.getPtr) (← liftE (v.getBv 8))
      (← liftE n.getU64) tracked
    k (.mem x)
  | .memmove tracked, [m, p, src, q, n] => do
    let x ← Sea.memmove (← liftE m.getMem) (← liftE p.getPtr) (← liftE src.getMem)
      (← liftE q.getPtr) (← liftE n.getU64) tracked
    k (.mem x)
  | .memhavoc site tracked, [m, p, n] => do
    let x ← Sea.memhavoc site (← liftE m.getMem) (← liftE p.getPtr) (← liftE n.getU64) tracked
    k (.mem x)
  | .nondetAt c w site, [] => do let x ← Sea.atCtx c (Sea.nondet w site); k (.bv w x)
  | .nondetBoolAt c site, [] => do
    let x ← Sea.atCtx c (Sea.nondetBool site); k (.bool x)
  | .memNondetAt c site, [] => do
    let x ← Sea.atCtx c (Sea.memNondet site); k (.mem x)
  | .memhavocAt c site tracked, [m, p, n] => do
    let x ← Sea.atCtx c
      (Sea.memhavoc site (← liftE m.getMem) (← liftE p.getPtr) (← liftE n.getU64) tracked)
    k (.mem x)
  | .kmemNondet f site c, [] => do
    let x ← MemForm.atCtx? c (Sea.kmemNondet f.cell site); k (.kmem f.cell x)
  | .kload f n, [m, p] => do
    let x ← Sea.kload n (← liftE (m.getKMem f.cell)) (← liftE (f.addr p))
    k (.bv (f.cell * n) x)
  | .kstore f n, [m, p, v] => do
    let m ← liftE (m.getKMem f.cell)
    let a ← liftE (f.addr p)
    let x ← Sea.kstore n m a (← liftE (v.getBv (f.cell * n)))
    k (.kmem f.cell x)
  | .kmemset f, [m, p, v, n] => do
    let m ← liftE (m.getKMem f.cell)
    let a ← liftE (f.addr p)
    let v ← liftE (f.memsetCell v)
    let x ← Sea.kmemset m a v (← liftE (f.len n))
    k (.kmem f.cell x)
  | .kmemmove f, [m, p, src, q, n] => do
    let m ← liftE (m.getKMem f.cell)
    let a ← liftE (f.addr p)
    let src ← liftE (src.getKMem f.cell)
    let b ← liftE (f.addr q)
    let x ← Sea.kmemmove m a src b (← liftE (f.len n))
    k (.kmem f.cell x)
  | .kmemhavoc f site c, [m, p, n] => do
    let m ← liftE (m.getKMem f.cell)
    let a ← liftE (f.addr p)
    let x ← MemForm.atCtx? c (Sea.kmemhavoc site m a (← liftE (f.len n)))
    k (.kmem f.cell x)
  | .memFill data tracked, [m, p] => do
    let x ← Sea.memFill (← liftE m.getMem) (← liftE p.getPtr) (cellsOf 8 data) tracked
    k (.mem x)
  | .kmemFill f data, [m, p] => do
    let m ← liftE (m.getKMem f.cell)
    let a ← liftE (f.addr p)
    let x ← Sea.kmemFill m a (cellsOf f.cell data)
    k (.kmem f.cell x)
  | .fillOver none n, [m, p] => do
    let m ← liftE m.getMem
    let _ ← liftE p.getPtr
    let x ← Sea.fillOver m n
    k (.mem x)
  | .fillOver (some f) n, [m, p] => do
    let m ← liftE (m.getKMem f.cell)
    let _ ← liftE (f.addr p)
    let x ← Sea.fillOver m n
    k (.kmem f.cell x)
  | .boxSet b tracked, m :: p :: n :: caps => do
    let m ← liftE m.getMem
    let p ← liftE p.getPtr
    let n ← liftE (n.getBv 64)
    let x ← Sea.boxSet m p n tracked (← liftE (b.fn 8 caps))
    k (.mem x)
  | .kboxSet f lg b, m :: p :: n :: caps => do
    let m ← liftE (m.getKMem f.cell)
    let a ← liftE (f.addr p)
    let n ← liftE (n.getBv 64)
    let x ← Sea.kboxSet m a n lg (← liftE (b.fn f.cell caps))
    k (.kmem f.cell x)
  | .fp e op, args => do
    let r ← Sea.fp (op.eval · e args)
    let x ← liftE r
    k x
  | _, _ => throw .stuck

/-- The op's computation of its result. -/
@[inline] def EffOp.eval (op : EffOp) (args : List Val) : Sea Val := op.denote args pure

/-- The continuation form is the computation bound to the continuation
(the monad laws, case by case). -/
theorem EffOp.denote_eq_bind (op : EffOp) (args : List Val) (k : Val → Sea β) :
    op.denote args k = op.eval args >>= k := by
  unfold EffOp.eval EffOp.denote
  split
  all_goals first
    | (simp only [bind_assoc, pure_bind]; done)
    | (simp only [bind_assoc]; congr 1; funext; congr 1; funext; congr 1; funext
       split <;> simp only [bind_assoc, pure_bind, map_eq_pure_bind])
    | rfl

/-- A `sea.fp` op's run: its value under the oracle's interpretation, the
table unchanged. -/
theorem EffOp.eval_fp (e : FpEnv) (op : FpOp) (args : List Val) (o : Oracle) (t : ObjTable) :
    (EffOp.fp e op).eval args o t = (op.eval o.fp e args).map (·, t) := by
  have h : (EffOp.fp e op).eval args =
      (do let r ← Sea.fp (op.eval · e args); liftE r) := by
    unfold EffOp.eval
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨f, rest⟩⟩⟩⟩⟩ <;>
      simp only [EffOp.denote, bind_pure]
  rw [h]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, liftE, Sea.fp, Except.map]
  cases op.eval o.fp e args <;> rfl

/-! ## Loop states

A loop's state, its inputs and the values of each exit are tuples of
typed values, as the generated program writes them: `Kinds.T [k₁, k₂, k₃]`
is `k₁.T × k₂.T × k₃.T`, one kind alone is its type, and no kind is
`Unit`. The exits of a loop are a sum, `Exits.T [e₀, e₁, e₂]` is
`e₀.T ⊕ e₁.T ⊕ e₂.T`, one exit alone is its tuple, and none is `Empty`.
The conversions to and from `Val` test the kinds, as the operand tests
of the ops do, so that the denotation of a loop unfolds to the generated
program's terms. -/

/-- The shallow type of a kind. -/
def Kind.T : Kind → Type
  | .bool => Bool
  | .bv w => BitVec w
  | .ptr => Ptr
  | .mem => Mem
  | .kmem f => KMem f.cell
  | .key => Key

/-- A tuple of the kinds `ks`, right-nested. -/
def Kinds.T : List Kind → Type
  | [] => Unit
  | [k] => k.T
  | k :: k' :: ks => k.T × Kinds.T (k' :: ks)

/-- The exits of a loop: a sum of their tuples, right-nested. -/
def Exits.T : List (List Kind) → Type
  | [] => Empty
  | [ks] => Kinds.T ks
  | ks :: ks' :: es => Kinds.T ks ⊕ Exits.T (ks' :: es)

def Kind.toVal : (k : Kind) → k.T → Val
  | .bool, b => .bool b
  | .bv w, x => .bv w x
  | .ptr, p => .ptr p
  | .mem, m => .mem m
  | .kmem f, m => .kmem f.cell m
  | .key, k => .key k

/-- A value of kind `k`, or `stuck`. -/
def Kind.ofVal : (k : Kind) → Val → Except Outcome k.T
  | .bool, v => v.getBool
  | .bv w, v => v.getBv w
  | .ptr, v => v.getPtr
  | .mem, v => v.getMem
  | .kmem f, v => v.getKMem f.cell
  | .key, v => v.getKey

def Kinds.toVals : (ks : List Kind) → Kinds.T ks → List Val
  | [], _ => []
  | [k], v => [k.toVal v]
  | k :: k' :: ks, v => k.toVal v.1 :: Kinds.toVals (k' :: ks) v.2

/-- A tuple of the kinds `ks` from values, or `stuck` for a value of
another kind or another number of values. -/
def Kinds.ofVals : (ks : List Kind) → List Val → Except Outcome (Kinds.T ks)
  | [], [] => .ok ()
  | [k], [v] => k.ofVal v
  | k :: k' :: ks, v :: vs =>
    match k.ofVal v, Kinds.ofVals (k' :: ks) vs with
    | .ok a, .ok b => .ok (a, b)
    | .error e, _ => .error e
    | .ok _, .error e => .error e
  | _, _ => .error .stuck

/-- Exit `j` with the values `vs`, or `stuck`. -/
def Exits.ofVals : (es : List (List Kind)) → Nat → List Val → Except Outcome (Exits.T es)
  | [ks], 0, vs => Kinds.ofVals ks vs
  | ks :: _ :: _, 0, vs =>
    match Kinds.ofVals ks vs with
    | .ok a => .ok (.inl a)
    | .error e => .error e
  | _ :: ks' :: es, j + 1, vs =>
    match Exits.ofVals (ks' :: es) j vs with
    | .ok b => .ok (.inr b)
    | .error e => .error e
  | _, _, _ => .error .stuck

/-- Continue after an exit: `k j vs` for exit `j` with the values `vs`. -/
def Exits.elim {β : Type} : (es : List (List Kind)) → (Nat → List Val → β) → Exits.T es → β
  | [], _, e => nomatch e
  | [ks], k, e => k 0 (Kinds.toVals ks e)
  | ks :: ks' :: es, k, e =>
    match e with
    | .inl a => k 0 (Kinds.toVals ks a)
    | .inr b => Exits.elim (ks' :: es) (fun j => k (j + 1)) b

/-- Where a block runs: in the program's region, where it ends with
`sea.halt` and computes `Unit`, or in the body of a loop with this state
and these exits, where an iteration computes a `LoopStep`. -/
inductive Frame where
  | top
  | loop (state : List Kind) (exits : List (List Kind))

/-- What a block computes in a frame. -/
def Frame.R : Frame → Type
  | .top => Unit
  | .loop ss es => LoopStep (Kinds.T ss) (Exits.T es)

/-! ## Programs -/

/-- One op of a block. `args` are the operand slots; `loc` is the op's
location as a trace prints it (`"<line>:<col>"`); `traced` says whether
a trace logs the result (a result that is not a memory). -/
inductive Instr where
  /-- A pure op: its result goes to slot `dst`. -/
  | pure (dst : Nat) (op : PureOp) (args : List Nat) (traced : Bool) (loc : String)
  /-- An op with an effect, with a result slot or none. -/
  | eff (dst : Option Nat) (op : EffOp) (args : List Nat) (traced : Bool) (loc : String)
  deriving Repr, BEq

/-- A summary region of a `sea.loop` (`inv` or `post j`, PureLoops.md,
"Formal semantics and summaries"), resolved: one block of pure integer
ops ending in `sea.yield` of an `i1`. Its values have slots of their
own, numbered from 0 in the region (`slots` of them): the block's
arguments are `params`, the ops write their results in order, and
`result` is the slot `sea.yield` reads. Every op is an `Instr.pure`
(the checker refuses any other, as sea-mlir's verifier does). -/
structure SumRegion where
  slots : Nat
  params : List Nat
  body : List Instr
  result : Nat
  deriving Repr, BEq, Inhabited

/-- The summary of a `sea.loop`: Inv over (state..., ins...), and per
exit `j` Post_j over (ins..., s0..., v_j...), or none for an exit
without one. -/
structure LoopSum where
  inv : SumRegion
  posts : List (Option SumRegion)
  deriving Repr, BEq, Inhabited

/-- The value of a summary region on its arguments: the region's pure
ops in order, from an environment of `poison` with the arguments bound,
and the `i1` that `sea.yield` reads. `stuck` for arguments of the wrong
number or kind, which a checked program never passes. sea-mlir requires
the ops to be total (no op that can fail), so on arguments of the right
kinds the value is always a `Bool`. -/
def SumRegion.eval (r : SumRegion) (args : List Val) : Except Outcome Bool := do
  if args.length != r.params.length then throw .stuck
  let mut env : Env := Array.replicate r.slots default
  for (x, v) in r.params.zip args do env := env.set! x v
  for i in r.body do
    match i with
    | .pure dst op as _ _ => env := env.set! dst (← op.eval (as.map fun a => env[a]!))
    | .eff .. => throw .stuck
  env[r.result]!.getBool

/-- A dimension of a `sea.box.all`: its constant lower bound and step,
and the slot of its `i64` upper bound. -/
structure BoxDim where
  lo : BitVec 64
  step : BitVec 64
  ub : Nat
  deriving Repr, BEq, Inhabited

/-- The body of a `sea.box.all`, resolved: one block of ops over slots of
its own, numbered from 0 in the body (`slots` of them), as a summary
region's (`SumRegion`). The values of the enclosing blocks that the body
reads are copied in once, when the box starts: `caps` are their slots in
the program, and slot `i < caps.length` of the body holds `caps[i]`.
`idx` are the slots of the index arguments, `obs` those a trace logs at
every index (slot and location: every index, in order, as sea-run binds
them), `ops` the body's ops and `yield` the slot `sea.yield` reads. With
slots of its own, an index runs on an environment of the body's size,
not of the program's. -/
structure BoxBody where
  slots : Nat
  caps : List Nat
  idx : List Nat
  obs : List (Nat × String)
  ops : List Instr
  yield : Nat
  deriving Repr, BEq, Inhabited

/-- The terminator of a block. Successors are block indices; the
operands passed are slots.

The three loop terminators are those of sea-mlir's `sea.loop`
(PureLoops.md, section 1). A block of a loop body is a block of the
program like any other; the body's blocks are those reachable from its
head without passing a nested `loop`.

* `loop iter ins state inK exitK head exits obs summary`: `sea.loop` with the
  initial state in the slots `iter` (of the kinds `state`) and the
  inputs in the slots `ins` (kinds `inK`); the body's entry block is
  `head`, whose arguments are the state and then the inputs; the exit
  successors are the blocks `exits`, and exit `j` passes values of the
  kinds `exitK[j]`. `obs` are the values a trace logs on entry (slot and
  location), as sea-run binds the head's arguments: the integers of
  the state, its pointers, then the integer and pointer inputs in order.
* `next args obs loc`: `sea.loop.next`; `obs` are the values a trace logs,
  as sea-run binds the state again.
* `exit j args loc`: `sea.loop.exit j`.

* `box dst dims body loc next`: `sea.box.all` (`SeaBed.Shallow.Box`) with
  the dimensions `dims` and the body `body`, at `loc`; its `i1` result
  goes to slot `dst`, and the run continues at block `next` (no
  arguments). The checker ends a block at each box op and continues the
  ops after it in a block of their own, so that the box is cut by the
  loop fuel, which the denotation has at its terminators.

`loop`'s last field is the loop's summary (`inv` and `post j` regions),
if it has one. The denotation ignores it, as sea-run does: a summary
is a contract for the verifier (`sea-summarize-loops`), not part of
the run (`SeaBed.Deep.Denote`). It is kept so that a summarized loop
can be related to the shallow summary (`SeaBed.Shallow.Loop`). -/
inductive Term where
  | br (dest : Nat) (args : List Nat)
  | condBr (c : Nat) (t : Nat) (targs : List Nat) (f : Nat) (fargs : List Nat)
  | halt (loc : String)
  | unreachable (loc : String)
  | loop (iter ins : List Nat) (state inK : List Kind) (exitK : List (List Kind)) (head : Nat)
      (exits : List Nat) (obs : List (Nat × String)) (summary : Option LoopSum)
  | next (args : List Nat) (obs : List (Nat × String)) (loc : String)
  | exit (j : Nat) (args : List Nat) (loc : String)
  | box (dst : Nat) (dims : List BoxDim) (body : BoxBody) (loc : String) (next : Nat)
  deriving Repr, BEq, Inhabited

/-- A block: the slots of its arguments, the arguments a trace logs on
entry (slot and location, integers first and then pointers, as sea-run
binds them), its ops, and its terminator. -/
structure CBlock where
  params : List Nat
  observe : List (Nat × String)
  body : List Instr
  term : Term
  deriving Repr, BEq, Inhabited

/-- A resolved program: the number of slots and the blocks; block 0 is
the entry. -/
structure Prog where
  slots : Nat
  blocks : Array CBlock
  deriving Repr, BEq

/-- The names of the `sea.fp` ops of a program (its blocks and its box
bodies), each once. Their values are the oracle's interpretation, which
an executable run does not have (`FPInterp.zero` is a placeholder):
`sea-bed-run` refuses a program with one. -/
def Prog.fpOpNames (p : Prog) : List String :=
  let ofInstrs (is : List Instr) : List String :=
    is.filterMap fun
      | .eff _ (.fp _ op) _ _ _ => some op.name
      | _ => none
  (p.blocks.toList.flatMap fun b =>
    ofInstrs b.body ++ match b.term with
      | .box _ _ bb _ _ => ofInstrs bb.ops
      | _ => []).eraseDups

end SeaBed.Deep
