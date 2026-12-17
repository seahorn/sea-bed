-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Std.Data.HashMap
import SeaBed.Shallow.Guards
import SeaBed.Deep.Denote

/-!
# The passive form of a resolved program

A program in passive form computes, in each block, all its values first
and then decides how the block ends:

* the **lets**: every op of the block as a total function, in program
  order: a pure op, or an op with an effect as its value
  (`SeaBed.Shallow.Guards`), on the oracle, the object table and the
  operands. The object table is a value like the others: the block
  starts with its entry table as table 0, and each op that adds an
  object (`sea.alloca`, `sea.malloc`, `sea.ptr.nondet`, `sea.global`,
  `sea.func_addr`) makes the next table from the one before;
* the **checks**: one for each op that can end the run, in program
  order, each an `Except Outcome Unit` of the table at that op and the
  op's operands: the operands' kinds first (a wrong kind or a `poison`
  operand is `stuck`, as in the denotation), then the op's guard with the
  op's own failures in the op's own order (`Guard.load`, ...).
  `sea.assume` is the check `blocked`, `sea.assert` the check `failed k`;
* the **terminator**, as in the core.

`PassiveProg.outcome o t` runs it: in each block it evaluates the lets,
then the first failing check ends the run with its outcome; if none
fails, the terminator goes on, with the block's last table, to the next
block, on fuel as `Prog.denoteBlocks`.

`passivize : Prog → PassiveProg` builds the passive form of a core
program. It satisfies, for every loop-free program, oracle and table,

    (passivize p).outcome o t = (p.denote o t).map (·.1)

(the generic theorem, `passivize_sound` in `SeaBed.Deep.PassiveSound`).
For that it does not rely on the checker: values are renamed so that a
check reads the value its op read, whatever order the program writes its
slots in (below), and the `stuck` cases of the denotation are checks too.

## The parts of an op

`EffOp.guard` and `EffOp.value` are the check and the let of an op with
an effect, `PureOp.guard` and `PureOp.value` those of a pure op. Each op
is its check followed by its value (`EffOp.eval_eq_guard`,
`PureOp.eval_eq_guard`): where the check passes, the let computes what
the op computes, and where it fails, the op fails with the check's
outcome. A let whose operands have the wrong kind is `poison`, and leaves
the table as it was.

## Renaming

In the core, a run writes a slot when the op runs; in the passive form
all lets run before the first check. A check must read the values its
op read, so every let writes a fresh slot, and a use reads the fresh
slot of the last write before it in the block (or the slot itself, as
the block found it). At the end of the block the last write of each
slot is copied back to it (`PBlock.exits`), so that the terminator and
the following blocks read the slots as the core does. On a program the
checker accepts (each value defined once, before its uses) this only
renames; on any other it keeps the core's meaning: a read before the
write in the same block, or after a second write, reads what the core
reads.

A slot out of the program's range reads `poison` in the core, and a
write to it is lost. The passive form keeps one slot that nothing
writes, `p.slots`, for those reads, and one that nothing reads,
`p.slots + 1`, for block arguments out of range; fresh slots start
after them.

## Modes

`Mode` says what a guard's memory-safety error means: `check` keeps it
(sea-run's semantics); `assume` turns it into `blocked`, the run of a
program whose accesses are assumed in bounds. `limit`, `stuck`, assume
and assert outcomes are the same in both. `PassiveProg.outcome` is the
`check` mode.
-/

namespace SeaBed.Deep

/-! ## The parts of each op -/

/-- The value of a pure op, `poison` where its operands have the wrong
kind (where `PureOp.guard` fails). -/
@[inline] def PureOp.value (op : PureOp) (args : List Val) : Val :=
  match op.eval args with
  | .ok v => v
  | .error _ => .poison

/-- The check of a pure op: its operands have the right kind and number
(else `stuck`). -/
@[inline] def PureOp.guard (op : PureOp) (args : List Val) : Except Outcome Unit :=
  (op.eval args).map fun _ => ()

theorem PureOp.eval_eq_guard (op : PureOp) (args : List Val) :
    op.eval args = (op.guard args).map fun _ => op.value args := by
  unfold PureOp.guard PureOp.value
  cases op.eval args <;> rfl

/-- The result of a decoding of operands, or `poison` and the table as it
was when an operand has the wrong kind. -/
@[inline] def orPoison (t : ObjTable) : Except Outcome (Val × ObjTable) → Val × ObjTable
  | .ok r => r
  | .error _ => (.poison, t)

/-- The oracle an op with its own context `c` reads (`MemForm.atCtx?`). -/
@[inline] def oracleAt? (c : Option Ctx) (o : Oracle) : Oracle :=
  match c with
  | some c => o.shift c
  | none => o

/-- The value of an op with an effect: its result and the table after
it, as a total function (`SeaBed.Shallow.Guards`). The operands are
decoded as `EffOp.denote` decodes them; where one has the wrong kind,
the result is `poison` and the table is unchanged. `sea.assume` and
`sea.assert` have no result (`.bool true`, as in `EffOp.denote`). -/
def EffOp.value (op : EffOp) (o : Oracle) (t : ObjTable) (args : List Val) : Val × ObjTable :=
  orPoison t <| match op, args with
  | .nondet w site, [] => pure (.bv w (o.scalar site w), t)
  | .nondetBool site, [] => pure (.bool (o.scalar site 1 == 1#1), t)
  | .assume, [c] => do let _ ← c.getBool; return (.bool true, t)
  | .check _, [c] => do let _ ← c.getBool; return (.bool true, t)
  | .ptrCmp pred, [a, b] => do
    return (.bool (Total.ptrCmp pred (← a.getPtr) (← b.getPtr)), t)
  | .ptrDeref, [p, n] => do return (.bool (Total.ptrDeref t (← p.getPtr) (← n.getU64)), t)
  | .ptrNondet site, [] => pure ((t.alloc .nondet 0 site).map .ptr id)
  | .ptrToInt, [p] => do let _ ← p.getPtr; return (.bv 64 0, t)
  | .ptrFromInt, [v] => do let _ ← v.getBv 64; return (.ptr Ptr.null, t)
  | .global name size, [] => pure ((t.named (.global name) size).map .ptr id)
  | .funcAddr name, [] => pure ((t.named (.func name) 0).map .ptr id)
  | .alloca site, [n] => do return (t.alloc .stack (← n.getU64) site).map .ptr id
  | .malloc site, [n] => do return (t.alloc .heap (← n.getU64) site).map .ptr id
  | .memNondet site, [] => pure (.mem { byte := o.cell site }, t)
  | .load n, [m, p] => do return (.bv (8 * n) ((← m.getMem).readBytes (← p.getPtr) n), t)
  | .loadPtr, [m, p] => do return (.ptr (Total.loadPtr (← m.getMem) (← p.getPtr)), t)
  | .store n tracked, [m, p, v] => do
    let m ← m.getMem
    let p ← p.getPtr
    let v ← v.getBv (8 * n)
    let x := m.writeBytes p n v
    return (.mem (if tracked then x.track p else x), t)
  | .storePtr tracked, [m, p, q] => do
    let m ← m.getMem
    let p ← p.getPtr
    let q ← q.getPtr
    let x := m.writePtr p q
    return (.mem (if tracked then x.track p else x), t)
  | .memset tracked, [m, p, v, n] => do
    return (.mem (Total.memset (← m.getMem) (← p.getPtr) (← v.getBv 8) (← n.getU64) tracked), t)
  | .memmove tracked, [m, p, src, q, n] => do
    return (.mem (Total.memmove (← m.getMem) (← p.getPtr) (← src.getMem) (← q.getPtr)
      (← n.getU64) tracked), t)
  | .memhavoc site tracked, [m, p, n] => do
    return (.mem (Total.memhavoc (o.cell site) (← m.getMem) (← p.getPtr) (← n.getU64) tracked),
      t)
  | .nondetAt c w site, [] => pure (.bv w ((o.shift c).scalar site w), t)
  | .nondetBoolAt c site, [] => pure (.bool ((o.shift c).scalar site 1 == 1#1), t)
  | .memNondetAt c site, [] => pure (.mem { byte := (o.shift c).cell site }, t)
  | .memhavocAt c site tracked, [m, p, n] => do
    return (.mem (Total.memhavoc ((o.shift c).cell site) (← m.getMem) (← p.getPtr)
      (← n.getU64) tracked), t)
  | .kmemNondet f site c, [] => pure (.kmem f.cell ⟨(oracleAt? c o).wcell site f.cell⟩, t)
  | .kload f n, [m, p] => do
    let m ← m.getKMem f.cell
    let a ← f.addr p
    return (.bv (f.cell * n) (m.read a.obj a.off n), t)
  | .kstore f n, [m, p, v] => do
    let m ← m.getKMem f.cell
    let a ← f.addr p
    let v ← v.getBv (f.cell * n)
    return (.kmem f.cell (m.write a.obj a.off n v), t)
  | .kmemset f, [m, p, v, n] => do
    let m ← m.getKMem f.cell
    let a ← f.addr p
    let v ← f.memsetCell v
    return (.kmem f.cell (KTotal.memset m a v (← f.len n)), t)
  | .kmemmove f, [m, p, src, q, n] => do
    let m ← m.getKMem f.cell
    let a ← f.addr p
    let src ← src.getKMem f.cell
    let b ← f.addr q
    return (.kmem f.cell (KTotal.memmove m a src b (← f.len n)), t)
  | .kmemhavoc f site c, [m, p, n] => do
    let m ← m.getKMem f.cell
    let a ← f.addr p
    return (.kmem f.cell
      (KTotal.memhavoc ((oracleAt? c o).wcell site f.cell) m a (← f.len n)), t)
  | .memFill data tracked, [m, p] => do
    return (.mem (Total.memFill (← m.getMem) (← p.getPtr) (cellsOf 8 data) tracked), t)
  | .kmemFill f data, [m, p] => do
    let m ← m.getKMem f.cell
    let a ← f.addr p
    return (.kmem f.cell (KTotal.fill m a (cellsOf f.cell data)), t)
  | .fillOver none _, [m, p] => do
    let m ← m.getMem
    let _ ← p.getPtr
    return (.mem m, t)
  | .fillOver (some f) _, [m, p] => do
    let m ← m.getKMem f.cell
    let _ ← f.addr p
    return (.kmem f.cell m, t)
  | .boxSet b tracked, m :: p :: n :: caps => do
    let m ← m.getMem
    let p ← p.getPtr
    let n ← n.getBv 64
    return (.mem (Total.boxSet m p n tracked (← b.fn 8 caps)), t)
  | .kboxSet f lg b, m :: p :: n :: caps => do
    let m ← m.getKMem f.cell
    let a ← f.addr p
    let n ← n.getBv 64
    return (.kmem f.cell (KTotal.boxSet m a n lg (← b.fn f.cell caps)), t)
  | .fp e op, args => do return (← op.eval o.fp e args, t)
  | _, _ => throw .stuck

/-- The check of an op with an effect, on the table at the op: the
operands' kinds in the order `EffOp.denote` decodes them (`stuck`), then
the op's guard (`SeaBed.Shallow.Guards`). -/
def EffOp.guard (op : EffOp) (t : ObjTable) (args : List Val) : Except Outcome Unit :=
  match op, args with
  | .nondet _ _, [] | .nondetBool _, [] | .ptrNondet _, [] | .global _ _, []
  | .funcAddr _, [] | .memNondet _, [] | .nondetAt _ _ _, [] | .nondetBoolAt _ _, []
  | .memNondetAt _ _, [] | .kmemNondet _ _ _, [] => pure ()
  | .assume, [c] => do Guard.assume (← c.getBool)
  | .check k, [c] => do Guard.check k (← c.getBool)
  | .ptrCmp _, [a, b] => do Guard.ptrCmp (← a.getPtr) (← b.getPtr)
  | .ptrDeref, [p, n] => do
    let p ← p.getPtr
    let _ ← n.getU64
    Guard.ptrDeref t p
  | .ptrToInt, [p] => do Guard.ptrToInt (← p.getPtr)
  | .ptrFromInt, [v] => do Guard.ptrFromInt (← v.getBv 64)
  | .alloca _, [n] | .malloc _, [n] => do let _ ← n.getU64; pure ()
  | .load n, [m, p] => do Guard.load t (← m.getMem) (← p.getPtr) n
  | .loadPtr, [m, p] => do Guard.loadPtr t (← m.getMem) (← p.getPtr)
  | .store n _, [m, p, v] => do
    let _ ← m.getMem
    let p ← p.getPtr
    let _ ← v.getBv (8 * n)
    Guard.store t p n
  | .storePtr _, [m, p, q] => do
    let _ ← m.getMem
    let p ← p.getPtr
    let _ ← q.getPtr
    Guard.store t p 8
  | .memset _, [m, p, v, n] => do
    let _ ← m.getMem
    let p ← p.getPtr
    let _ ← v.getBv 8
    Guard.memset t p (← n.getU64)
  | .memmove _, [m, p, src, q, n] => do
    let _ ← m.getMem
    let p ← p.getPtr
    let _ ← src.getMem
    let q ← q.getPtr
    Guard.memmove t p q (← n.getU64)
  | .memhavoc _ _, [m, p, n] | .memhavocAt _ _ _, [m, p, n] => do
    let _ ← m.getMem
    let p ← p.getPtr
    Guard.memhavoc t p (← n.getU64)
  | .kload f n, [m, p] => do
    let _ ← m.getKMem f.cell
    KGuard.access t (← f.addr p) n
  | .kstore f n, [m, p, v] => do
    let _ ← m.getKMem f.cell
    let a ← f.addr p
    let _ ← v.getBv (f.cell * n)
    KGuard.access t a n
  | .kmemset f, [m, p, v, n] => do
    let _ ← m.getKMem f.cell
    let a ← f.addr p
    let _ ← f.memsetCell v
    KGuard.memset t a (← f.len n)
  | .kmemmove f, [m, p, src, q, n] => do
    let _ ← m.getKMem f.cell
    let a ← f.addr p
    let _ ← src.getKMem f.cell
    let b ← f.addr q
    KGuard.memmove t a b (← f.len n)
  | .kmemhavoc f _ _, [m, p, n] => do
    let _ ← m.getKMem f.cell
    let a ← f.addr p
    KGuard.memhavoc t a (← f.len n)
  | .memFill data _, [m, p] => do
    let _ ← m.getMem
    Guard.memFill t (← p.getPtr) (cellsOf 8 data).size
  | .kmemFill f data, [m, p] => do
    let _ ← m.getKMem f.cell
    KGuard.fill t (← f.addr p) (cellsOf f.cell data).size
  | .fillOver none _, [m, p] => do
    let _ ← m.getMem
    let _ ← p.getPtr
    .error .limit
  | .fillOver (some f) _, [m, p] => do
    let _ ← m.getKMem f.cell
    let _ ← f.addr p
    .error .limit
  | .boxSet b _, m :: p :: n :: caps => do
    let _ ← m.getMem
    let p ← p.getPtr
    let n ← n.getBv 64
    let _ ← b.fn 8 caps
    Guard.boxSet t p n
  | .kboxSet f lg b, m :: p :: n :: caps => do
    let _ ← m.getKMem f.cell
    let a ← f.addr p
    let n ← n.getBv 64
    let _ ← b.fn f.cell caps
    KGuard.boxSet t a n lg
  -- the operands' kinds, which do not depend on the interpretation
  -- (`FpOp.eval_ok_iff`)
  | .fp e op, args => (op.eval .zero e args).map fun _ => ()
  | _, _ => throw .stuck

/-- Close a case of `EffOp.eval_eq_guard` once its operands are decoded. -/
local macro "passive_fin" : tactic => `(tactic| first
  | rfl
  | (dsimp only
     split <;> (rename_i heq; split at heq <;> simp_all <;> grind))
  | (dsimp only
     split <;>
       simp only [ReaderT.bind, StateT.bind, StateT.map, ReaderT.pure, StateT.pure, bind, pure,
         Except.bind, Except.pure, Sea.store_eq_guard, Sea.storePtr_eq_guard, Except.map] <;>
       split <;> (rename_i heq; split at heq <;> simp_all <;> grind)))

/-- Close a case of `EffOp.eval_eq_guard` of a `KMem` op once its
operands are decoded: the op is its guard and value by definition
(`SeaBed.Shallow.KMem`). -/
local macro "kpassive_fin" : tactic => `(tactic| first
  | rfl
  | (simp only [Sea.kload, Sea.kstore, Sea.kmemset, Sea.kmemmove, Sea.kmemhavoc, Sea.kmemFill,
       MemForm.atCtx?, Sea.atCtx, oracleAt?, Except.map]
     split <;> (rename_i heq; split at heq <;> simp_all <;> (subst_vars; simp))))

/-- `sea.box.set` of the data byte memory is its check followed by its
value. -/
theorem EffOp.eval_eq_guard_boxSet (b : SetBody) (tr : Bool) (args : List Val) (o : Oracle)
    (t : ObjTable) : (EffOp.boxSet b tr).eval args o t =
      ((EffOp.boxSet b tr).guard t args).map fun _ => (EffOp.boxSet b tr).value o t args := by
  unfold EffOp.eval EffOp.denote EffOp.guard EffOp.value
  match args with
  | [] | [_] | [_, _] => rfl
  | m :: p :: n :: caps =>
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, liftE, pure, ReaderT.pure,
      StateT.pure, Except.pure, orPoison, Except.map, Sea.boxSet_eq_guard]
    cases m.getMem <;> cases p.getPtr <;> cases n.getBv 64 <;> cases b.fn 8 caps <;> try rfl
    dsimp only
    split <;> rename_i heq <;> split at heq <;> simp_all <;> (subst_vars; simp)

/-- `sea.box.set` of a `KMem` is its check followed by its value. -/
theorem EffOp.eval_eq_guard_kboxSet (f : MemForm) (lg : Nat) (b : SetBody) (args : List Val)
    (o : Oracle) (t : ObjTable) : (EffOp.kboxSet f lg b).eval args o t =
      ((EffOp.kboxSet f lg b).guard t args).map fun _ =>
        (EffOp.kboxSet f lg b).value o t args := by
  unfold EffOp.eval EffOp.denote EffOp.guard EffOp.value
  match args with
  | [] | [_] | [_, _] => rfl
  | m :: p :: n :: caps =>
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, liftE, pure, ReaderT.pure,
      StateT.pure, Except.pure, orPoison, Except.map, Sea.kboxSet]
    cases m.getKMem f.cell <;> cases f.addr p <;> cases n.getBv 64 <;> cases b.fn f.cell caps <;>
      try rfl
    dsimp only
    split <;> rename_i heq <;> split at heq <;> simp_all <;> (subst_vars; simp)

/-- A `sea.mem.fill` whose data sea-bed does not read is its check, the
limit, followed by its value. -/
theorem EffOp.eval_eq_guard_fillOver (f : Option MemForm) (n : Nat) (args : List Val)
    (o : Oracle) (t : ObjTable) : (EffOp.fillOver f n).eval args o t =
      ((EffOp.fillOver f n).guard t args).map fun _ => (EffOp.fillOver f n).value o t args := by
  unfold EffOp.eval EffOp.denote EffOp.guard EffOp.value
  rcases f with _ | f <;> rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> try rfl
  · simp only [bind, ReaderT.bind, StateT.bind, Except.bind, liftE, pure, Except.pure,
      Except.map, Sea.fillOver]
    cases a.getMem <;> cases b.getPtr <;> rfl
  · simp only [bind, ReaderT.bind, StateT.bind, Except.bind, liftE, pure, Except.pure,
      Except.map, Sea.fillOver]
    cases a.getKMem f.cell <;> cases f.addr b <;> rfl

/-- A `sea.fp` op is its check, the kinds of its operands, followed by its
value. -/
theorem EffOp.eval_eq_guard_fp (e : FpEnv) (op : FpOp) (args : List Val) (o : Oracle)
    (t : ObjTable) : (EffOp.fp e op).eval args o t =
      ((EffOp.fp e op).guard t args).map fun _ => (EffOp.fp e op).value o t args := by
  have hg : (EffOp.fp e op).guard t args = (op.eval .zero e args).map fun _ => () := by
    unfold EffOp.guard
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨f, rest⟩⟩⟩⟩⟩ <;> rfl
  have hv : (EffOp.fp e op).value o t args =
      orPoison t (do return (← op.eval o.fp e args, t)) := by
    unfold EffOp.value
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨f, rest⟩⟩⟩⟩⟩ <;> rfl
  rw [EffOp.eval_fp, hg, hv, FpOp.eval_ok_iff op .zero o.fp e e args]
  simp only [bind, Except.bind, pure, Except.pure, orPoison, Except.map]
  cases op.eval o.fp e args <;> rfl

/-- An op with an effect is its check followed by its value: where the
check passes, the op computes the let's value and table; where it fails,
the op fails with the check's outcome. -/
theorem EffOp.eval_eq_guard (op : EffOp) (args : List Val) (o : Oracle) (t : ObjTable) :
    op.eval args o t = (op.guard t args).map fun _ => op.value o t args := by
  cases op
  case boxSet b tr => exact EffOp.eval_eq_guard_boxSet b tr args o t
  case kboxSet f lg b => exact EffOp.eval_eq_guard_kboxSet f lg b args o t
  case fillOver f n => exact EffOp.eval_eq_guard_fillOver f n args o t
  case fp e op => exact EffOp.eval_eq_guard_fp e op args o t
  all_goals unfold EffOp.eval EffOp.denote EffOp.guard EffOp.value
  all_goals rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩
  all_goals
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, liftE, pure, ReaderT.pure,
      StateT.pure, Except.pure, orPoison, Except.map, throw, throwThe, MonadExceptOf.throw,
      Functor.map,
      Sea.nondet_eq, Sea.nondetBool_eq, Sea.memNondet_eq, Sea.alloca_eq, Sea.malloc_eq,
      Sea.ptrNondet_eq, Sea.global_eq, Sea.funcAddr_eq, Sea.assume_eq_guard, Sea.check_eq_guard,
      Sea.ptrCmp_eq_guard, Sea.ptrDeref_eq_guard, Sea.ptrToInt_eq_guard, Sea.ptrFromInt_eq_guard,
      Sea.load_eq_guard, Sea.loadPtr_eq_guard,
      Sea.memset_eq_guard, Sea.memmove_eq_guard, Sea.memhavoc_eq_guard, Sea.memFill_eq_guard,
      Sea.atCtx]
  all_goals (try rfl)
  case assume.cons.nil => cases a.getBool <;> passive_fin
  case check.cons.nil => cases a.getBool <;> passive_fin
  case ptrCmp.cons.cons.nil =>
    cases a.getPtr <;> cases b.getPtr <;> passive_fin
  case ptrDeref.cons.cons.nil => cases a.getPtr <;> cases b.getU64 <;> passive_fin
  case ptrToInt.cons.nil => cases a.getPtr <;> passive_fin
  case ptrFromInt.cons.nil => cases a.getBv 64 <;> passive_fin
  case alloca.cons.nil => cases a.getU64 <;> passive_fin
  case malloc.cons.nil => cases a.getU64 <;> passive_fin
  case load.cons.cons.nil => cases a.getMem <;> cases b.getPtr <;> passive_fin
  case loadPtr.cons.cons.nil => cases a.getMem <;> cases b.getPtr <;> passive_fin
  case store.cons.cons.cons.nil =>
    rename_i n tr
    cases a.getMem <;> cases b.getPtr <;> cases c.getBv (8 * n) <;> passive_fin
  case storePtr.cons.cons.cons.nil =>
    cases a.getMem <;> cases b.getPtr <;> cases c.getPtr <;> passive_fin
  case memset.cons.cons.cons.cons.nil =>
    cases a.getMem <;> cases b.getPtr <;> cases c.getBv 8 <;> cases d.getU64 <;> passive_fin
  case memmove.cons.cons.cons.cons.cons.nil =>
    cases a.getMem <;> cases b.getPtr <;> cases c.getMem <;> cases d.getPtr <;> cases e.getU64 <;>
      passive_fin
  case memhavoc.cons.cons.cons.nil =>
    cases a.getMem <;> cases b.getPtr <;> cases c.getU64 <;> passive_fin
  case memhavocAt.cons.cons.cons.nil =>
    cases a.getMem <;> cases b.getPtr <;> cases c.getU64 <;> passive_fin
  case kmemNondet.nil => rename_i c; cases c <;> rfl
  case kload.cons.cons.nil =>
    rename_i f n
    cases a.getKMem f.cell <;> cases f.addr b <;> kpassive_fin
  case kstore.cons.cons.cons.nil =>
    rename_i f n
    cases a.getKMem f.cell <;> cases f.addr b <;> cases c.getBv (f.cell * n) <;> kpassive_fin
  case kmemset.cons.cons.cons.cons.nil =>
    rename_i f
    cases a.getKMem f.cell <;> cases f.addr b <;> cases f.memsetCell c <;> cases f.len d <;>
      kpassive_fin
  case kmemmove.cons.cons.cons.cons.cons.nil =>
    rename_i f
    cases a.getKMem f.cell <;> cases f.addr b <;> cases c.getKMem f.cell <;> cases f.addr d <;>
      cases f.len e <;> kpassive_fin
  case kmemhavoc.cons.cons.cons.nil =>
    rename_i f _ cx
    cases a.getKMem f.cell <;> cases f.addr b <;> cases f.len c <;> cases cx <;> kpassive_fin
  case memFill.cons.cons.nil => cases a.getMem <;> cases b.getPtr <;> passive_fin
  case kmemFill.cons.cons.nil =>
    rename_i f _
    cases a.getKMem f.cell <;> cases f.addr b <;> kpassive_fin

/-- Whether the op extends the object table. -/
def EffOp.allocates : EffOp → Bool
  | .ptrNondet _ | .global _ _ | .funcAddr _ | .alloca _ | .malloc _ => true
  | _ => false

/-- Whether the op's check can fail with these many operands: every op
can fail with operands of the wrong kind, except the ops without
operands that never fail. -/
def EffOp.canFail (op : EffOp) (nargs : Nat) : Bool :=
  match op with
  | .nondet _ _ | .nondetBool _ | .ptrNondet _ | .global _ _ | .funcAddr _ | .memNondet _
  | .nondetAt _ _ _ | .nondetBoolAt _ _ | .memNondetAt _ _ | .kmemNondet _ _ _ => nargs != 0
  | _ => true

/-- Whether a pure op's check can fail with these many operands: only
`sea.const` and `sea.ptr.null` without operands never fail. -/
def PureOp.canFail (op : PureOp) (nargs : Nat) : Bool :=
  match op with
  | .const _ | .ptrNull => nargs != 0
  | _ => true

/-- An op whose check cannot fail passes it (`passivize` leaves such
checks out). -/
theorem PureOp.guard_of_canFail (op : PureOp) (args : List Val)
    (h : op.canFail args.length = false) : op.guard args = .ok () := by
  cases op <;> cases args <;> simp_all [PureOp.canFail] <;> rfl

theorem EffOp.guard_of_canFail (op : EffOp) (t : ObjTable) (args : List Val)
    (h : op.canFail args.length = false) : op.guard t args = .ok () := by
  cases op <;> cases args <;> simp_all [EffOp.canFail] <;> rfl

/-! ## Passive programs -/

/-- A let of a passive block. Operands are slots; `tin` is the table the
op reads and `tout` the table slot it writes, for an op that extends the
table. -/
inductive PLet where
  | pure (dst : Nat) (op : PureOp) (args : List Nat)
  | eff (dst : Option Nat) (op : EffOp) (args : List Nat) (tin : Nat) (tout : Option Nat)
  deriving Repr, BEq

/-- A check of a passive block: the check of a pure op (its operands'
kinds), or of an op with an effect on table `tab`. -/
inductive PCheck where
  | pure (op : PureOp) (args : List Nat)
  | eff (op : EffOp) (args : List Nat) (tab : Nat)
  deriving Repr, BEq

/-- A passive block: the slots of its arguments, the number of its
tables (table 0 is the table on entry), its lets, its checks, the slots
copied back at its end (`(slot, fresh slot)`), the table it passes on,
and its terminator. -/
structure PBlock where
  params : List Nat
  tables : Nat
  lets : List PLet
  checks : List PCheck
  exits : List (Nat × Nat)
  tableOut : Nat
  term : Term
  deriving Repr, BEq, Inhabited

/-- A passive program: the number of slots and the blocks; block 0 is
the entry. -/
structure PassiveProg where
  slots : Nat
  blocks : Array PBlock
  deriving Repr, BEq

/-- What a guard's memory-safety error means (see the module
docstring). `drop` (no guard at all) is not defined yet. -/
inductive Mode where
  | check
  | assume
  deriving Repr, BEq, DecidableEq

/-- The outcome of a guard in a mode: in `assume` mode a memory-safety
error is `blocked`. -/
def Mode.apply : Mode → Except Outcome Unit → Except Outcome Unit
  | .assume, .error (.memError _) => .error .blocked
  | _, r => r

theorem Mode.apply_check (r : Except Outcome Unit) : Mode.check.apply r = r := rfl

/-! ## The run of a passive program -/

/-- The tables of a block, by table slot. -/
abbrev Tables := Array ObjTable

/-- Run the lets of a block in order, from the environment and the
tables on entry. (The environment and the tables are separate arguments,
not a pair, so that each is updated in place when compiled.) -/
def evalLets (o : Oracle) : List PLet → Env → Tables → Env × Tables
  | [], env, ts => (env, ts)
  | .pure dst op args :: ls, env, ts =>
    let v := op.value (env.gets args)
    evalLets o ls (env.set! dst v) ts
  | .eff dst op args tin tout :: ls, env, ts =>
    let (v, t') := op.value o (ts.getD tin .empty) (env.gets args)
    let ts := match tout with
      | some k => ts.set! k t'
      | none => ts
    evalLets o ls (env.setDst dst v) ts

/-- The outcome of one check, in a mode. -/
def PCheck.eval (mode : Mode) (env : Env) (ts : Tables) : PCheck → Except Outcome Unit
  | .pure op args => op.guard (env.gets args)
  | .eff op args tab => mode.apply (op.guard (ts.getD tab .empty) (env.gets args))

/-- The checks of a block in order: the first that fails decides. -/
def runChecks (mode : Mode) (env : Env) (ts : Tables) : List PCheck → Except Outcome Unit
  | [] => .ok ()
  | c :: cs =>
    match c.eval mode env ts with
    | .ok () => runChecks mode env ts cs
    | .error e => .error e

/-- Copy the last write of each slot back to it. -/
def copyExits (env : Env) : List (Nat × Nat) → Env
  | [] => env
  | (d, f) :: rest => copyExits (env.set! d env[f]!) rest

/-- Enter block `b` with the values of the slots `args` as its
arguments, as `Prog.enter`. -/
@[inline] def PassiveProg.enter (p : PassiveProg) (b : Nat) (args : List Nat) (env : Env) : Env :=
  match p.blocks[b]? with
  | some blk => bindParams blk.params (env.gets args) env
  | none => env

/-- From block `b` with table `t`, at most `fuel` blocks. -/
def PassiveProg.runBlocks (p : PassiveProg) (mode : Mode) (o : Oracle) :
    (fuel : Nat) → (b : Nat) → Env → ObjTable → Except Outcome Unit
  | 0, _, _, _ => .error .stuck
  | fuel + 1, b, env, t =>
    match p.blocks[b]? with
    | none => .error .stuck
    | some blk =>
      let (env, ts) := evalLets o blk.lets env (Array.replicate blk.tables t)
      match runChecks mode env ts blk.checks with
      | .error e => .error e
      | .ok () =>
        let env := copyExits env blk.exits
        let t := ts.getD blk.tableOut t
        match blk.term with
        | .halt _ => .ok ()
        | .unreachable _ => .error .blocked
        | .br d args => p.runBlocks mode o fuel d (p.enter d args env) t
        | .condBr c tb ta fb fa =>
          match env[c]! with
          | .bool b =>
            if b then p.runBlocks mode o fuel tb (p.enter tb ta env) t
            else p.runBlocks mode o fuel fb (p.enter fb fa env) t
          | _ => .error .stuck
        -- the passive form covers loop-free programs (`passivize_sound`),
        -- without `sea.box.all`, whose run depends on the loop fuel
        | .loop .. | .next .. | .exit .. | .box .. => .error .stuck

/-- The outcome of a run from the entry block with table `t`, in a mode. -/
def PassiveProg.outcomeIn (p : PassiveProg) (mode : Mode) (o : Oracle) (t : ObjTable) :
    Except Outcome Unit :=
  p.runBlocks mode o p.blocks.size 0 (Array.replicate p.slots default) t

/-- The outcome of a run from the entry block with table `t`: sea-run's
semantics (`Mode.check`). -/
def PassiveProg.outcome (p : PassiveProg) (o : Oracle) (t : ObjTable) : Except Outcome Unit :=
  p.outcomeIn .check o t

/-! ## Passivize -/

/-- The state of `passivize` in a block. -/
structure PState where
  /-- The next fresh slot. -/
  next : Nat
  /-- The fresh slot of the last write of each slot in this block. -/
  cur : Std.HashMap Nat Nat := {}
  /-- The current table slot, and the number of tables. -/
  table : Nat := 0
  lets : Array PLet := #[]
  checks : Array PCheck := #[]

/-- The passive form of one block (see the module docstring); `slots` is
the core program's number of slots, `next` the first free fresh slot.
Returns the block and the next free slot. -/
def passivizeBlock (slots : Nat) (next : Nat) (blk : CBlock) : PBlock × Nat :=
  -- reads out of range go to the slot nothing writes
  let rd (s : PState) (x : Nat) : Nat := if x < slots then s.cur.getD x x else slots
  let rd0 (x : Nat) : Nat := if x < slots then x else slots
  -- a write: a fresh slot, or nothing out of range
  let wr (s : PState) (d : Nat) : Option Nat × PState :=
    if d < slots then
      (some s.next, { s with
        next := s.next + 1
        cur := s.cur.insert d s.next })
    else (none, s)
  let step (s : PState) (i : Instr) : PState :=
    match i with
    | .pure dst op args _ _ =>
      let args := args.map (rd s)
      let s := if op.canFail args.length then { s with checks := s.checks.push (.pure op args) }
        else s
      match wr s dst with
      | (some f, s) => { s with lets := s.lets.push (.pure f op args) }
      | (none, s) => s
    | .eff dst op args _ _ =>
      let args := args.map (rd s)
      let tin := s.table
      let s := if op.canFail args.length then
          { s with checks := s.checks.push (.eff op args tin) } else s
      let (tout, s) := if op.allocates then (some (tin + 1), { s with table := tin + 1 })
        else (none, s)
      let (f, s) := match dst with
        | some d => wr s d
        | none => (none, s)
      if f.isSome || tout.isSome then { s with lets := s.lets.push (.eff f op args tin tout) }
      else s
  let s := blk.body.foldl step { next }
  let term := match blk.term with
    | .br d args => .br d (args.map rd0)
    | .condBr c t ta f fa => .condBr (rd0 c) t (ta.map rd0) f (fa.map rd0)
    | t => t
  ({ params := blk.params.map fun x => if x < slots then x else slots + 1
     tables := s.table + 1
     lets := s.lets.toList
     checks := s.checks.toList
     exits := s.cur.toList
     tableOut := s.table
     term }, s.next)

/-- The passive form of a program. Slot `p.slots` is never written and
slot `p.slots + 1` never read; the fresh slots follow. -/
def passivize (p : Prog) : PassiveProg :=
  let (blocks, next) := p.blocks.foldl (init := (#[], p.slots + 2)) fun (bs, next) blk =>
    let (b, next) := passivizeBlock p.slots next blk
    (bs.push b, next)
  { slots := next, blocks }

end SeaBed.Deep
