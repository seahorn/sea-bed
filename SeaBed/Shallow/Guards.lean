-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Ops
import SeaBed.Shallow.MemOps

/-!
# Every op as a guard and a total value

Each op of the shallow embedding that can end a run is split in two:

* its **guard**, an `Except Outcome Unit` that depends only on the object
  table at the op and on the op's operands, and fails with the op's own
  outcomes in the op's own order (a load: the cells' checks, then the
  pointer pieces; a range op: nothing for length 0, then the cell limit,
  then the ranges, the source before the destination);
* its **value**, a total function of the oracle, the table and the
  operands: the result and the table after the op. Values are built from
  the shallow definitions (`Mem.readBytes`, `Mem.writeBytes`,
  `Mem.writePtr`, `Mem.ptrAt`, `Mem.fill`, `Mem.move`, `Mem.havoc`,
  `ObjTable.push`); where the op fails, the value is whatever these give,
  and nothing reads it.

The factoring lemma of each op (`Sea.load_eq_guard`, ...) says that the
op is its guard followed by its value:

    Sea.load n m p o t = (Guard.load t m p n).map fun _ => (m.readBytes p n, t)

The ops that never fail (`nondet`, `alloca`, `global`, ...) have a value
only (`Sea.alloca_eq`, ...). These are the parts of the passive form
(`SeaBed.Deep.Passive`), where a block computes all its values first and
then runs its guards in program order.
-/

namespace SeaBed

/-! ## Total parts that the table gives -/

namespace ObjTable

/-- The pointer and the table of `Sea.alloc`. -/
def alloc (t : ObjTable) (kind : ObjKind) (size : BitVec 64) (site : Nat) : Ptr × ObjTable :=
  let id := ObjId.mk kind site (t.allocCount kind site + 1)
  (⟨id, 0⟩, t.push ⟨id, size⟩)

/-- The pointer and the table of `Sea.named`. -/
def named (t : ObjTable) (id : ObjId) (size : BitVec 64) : Ptr × ObjTable :=
  match t.lookup id with
  | some _ => (⟨id, 0⟩, t)
  | none => (⟨id, 0⟩, t.push ⟨id, size⟩)

end ObjTable

/-! ## Guards -/

namespace Guard

/-- `sea.assume`: `blocked` unless the condition holds. -/
def assume (c : Bool) : Except Outcome Unit := if c then .ok () else .error .blocked

/-- `sea.assert`: `failed k` unless the condition holds. -/
def check (k : Nat) (c : Bool) : Except Outcome Unit := if c then .ok () else .error (.failed k)

/-- An ordered `sea.ptr.cmp`: `limit` across objects. -/
def ptrCmp (a b : Ptr) : Except Outcome Unit := if a.obj = b.obj then .ok () else .error .limit

/-- `sea.ptr.dereferenceable`: `stuck` for an object that is not in the
table (null is not looked up). -/
def ptrDeref (t : ObjTable) (p : Ptr) : Except Outcome Unit :=
  match p.obj with
  | .null => .ok ()
  | _ => match t.lookup p.obj with
    | some _ => .ok ()
    | none => .error .stuck

/-- `sea.ptr.to_int`: `limit` unless null. -/
def ptrToInt (p : Ptr) : Except Outcome Unit := if p = Ptr.null then .ok () else .error .limit

/-- `sea.ptr.from_int`: `limit` unless 0. -/
def ptrFromInt (v : BitVec 64) : Except Outcome Unit := if v = 0 then .ok () else .error .limit

/-- `sea.load` of `n` bytes as an integer: the cells' checks, then
`limit` for a cell that holds a piece of a pointer other than null. -/
def load (t : ObjTable) (m : Mem) (p : Ptr) (n : Nat) : Except Outcome Unit :=
  match checkCells t p n with
  | .ok () => if m.bitsOnly p n then .ok () else .error .limit
  | .error e => .error e

/-- `sea.load` of a pointer: the 8 cells' checks, then `limit` unless they
hold one whole pointer or zero bits. -/
def loadPtr (t : ObjTable) (m : Mem) (p : Ptr) : Except Outcome Unit :=
  match checkCells t p 8 with
  | .ok () => match m.ptrAt p with
    | some _ => .ok ()
    | none => .error .limit
  | .error e => .error e

/-- `sea.store` of `n` bytes (of an integer, or of a pointer with
`n = 8`): the cells' checks. -/
def store (t : ObjTable) (p : Ptr) (n : Nat) : Except Outcome Unit := checkCells t p n

/-- `sea.memset`: nothing for length 0; `limit` above `maxMemOpCells`;
then the range. -/
def memset (t : ObjTable) (p : Ptr) (len : BitVec 64) : Except Outcome Unit :=
  if len.toNat = 0 then .ok ()
  else if len.toNat > maxMemOpCells then .error .limit
  else checkRange t p len.toNat

/-- `sea.memmove`: nothing for length 0; `limit` above `maxMemOpCells`;
then the source range, then the destination range. -/
def memmove (t : ObjTable) (p q : Ptr) (len : BitVec 64) : Except Outcome Unit :=
  if len.toNat = 0 then .ok ()
  else if len.toNat > maxMemOpCells then .error .limit
  else match checkRange t q len.toNat with
    | .ok () => checkRange t p len.toNat
    | .error e => .error e

/-- `sea.memhavoc`: nothing for length 0 or the null pointer itself;
`limit` above `maxMemOpCells`; then the first cell, then the last. -/
def memhavoc (t : ObjTable) (p : Ptr) (len : BitVec 64) : Except Outcome Unit :=
  if len.toNat = 0 then .ok ()
  else if p = Ptr.null then .ok ()
  else if len.toNat > maxMemOpCells then .error .limit
  else match checkCell t p with
    | .ok () => checkCell t (p.add (len - 1))
    | .error e => .error e

end Guard

/-! ## Total values -/

namespace Total

/-- The value of an ordered `sea.ptr.cmp`, as within one object. -/
def ptrCmp (pred : Sea.Pred) (a b : Ptr) : Bool :=
  pred.eval ((1 <<< 62 : BitVec 64) + a.off) ((1 <<< 62 : BitVec 64) + b.off)

/-- The value of `sea.ptr.dereferenceable`; `false` for an object that is
not in the table (where the guard fails). -/
def ptrDeref (t : ObjTable) (p : Ptr) (len : BitVec 64) : Bool :=
  match p.obj with
  | .null => false
  | _ => match t.lookup p.obj with
    | some i => p.off.ule i.size && len.ule (i.size - p.off)
    | none => false

/-- The value of a pointer load; null where the cells hold no pointer
(where the guard fails). -/
def loadPtr (m : Mem) (p : Ptr) : Ptr := (m.ptrAt p).getD Ptr.null

/-- The value of `sea.memset`. -/
def memset (m : Mem) (p : Ptr) (v : BitVec 8) (len : BitVec 64) (tracked : Bool) : Mem :=
  if len.toNat = 0 then m
  else
    let m' := m.fill p len.toNat v
    if tracked then m'.track p else m'

/-- The value of `sea.memmove`. -/
def memmove (m : Mem) (p : Ptr) (src : Mem) (q : Ptr) (len : BitVec 64) (tracked : Bool) :
    Mem :=
  if len.toNat = 0 then m
  else
    let m' := m.move p src q len.toNat
    if tracked then m'.track p else m'

/-- The value of `sea.memhavoc` with the oracle's cells `cell` of its
site. -/
def memhavoc (cell : ObjId → BitVec 64 → BitVec 8) (m : Mem) (p : Ptr) (len : BitVec 64)
    (tracked : Bool) : Mem :=
  if len.toNat = 0 then m
  else if p = Ptr.null then m
  else
    let m' := m.havoc p len.toNat cell
    if tracked then m'.track p else m'

end Total

/-! ## Factoring lemmas: each op is its guard, then its value -/

namespace Sea

variable (o : Oracle) (t : ObjTable)

theorem nondet_eq (w site : Nat) : Sea.nondet w site o t = .ok (o.scalar site w, t) := rfl

theorem nondetBool_eq (site : Nat) :
    Sea.nondetBool site o t = .ok (o.scalar site 1 == 1#1, t) := rfl

theorem memNondet_eq (site : Nat) : Sea.memNondet site o t = .ok ({ byte := o.cell site }, t) :=
  rfl

theorem alloc_eq (kind : ObjKind) (size : BitVec 64) (site : Nat) :
    Sea.alloc kind size site o t = .ok (t.alloc kind size site) := rfl

theorem alloca_eq (size : BitVec 64) (site : Nat) :
    Sea.alloca size site o t = .ok (t.alloc .stack size site) := rfl

theorem malloc_eq (size : BitVec 64) (site : Nat) :
    Sea.malloc size site o t = .ok (t.alloc .heap size site) := rfl

theorem ptrNondet_eq (site : Nat) : Sea.ptrNondet site o t = .ok (t.alloc .nondet 0 site) := rfl

theorem named_eq (id : ObjId) (size : BitVec 64) :
    Sea.named id size o t = .ok (t.named id size) := by
  unfold Sea.named ObjTable.named; cases t.lookup id <;> rfl

theorem global_eq (name : String) (size : BitVec 64) :
    Sea.global name size o t = .ok (t.named (.global name) size) := named_eq ..

theorem funcAddr_eq (name : String) : Sea.funcAddr name o t = .ok (t.named (.func name) 0) :=
  named_eq ..

theorem assume_eq_guard (c : Bool) :
    Sea.assume c o t = (Guard.assume c).map fun _ => ((), t) := by
  cases c <;> rfl

theorem check_eq_guard (k : Nat) (c : Bool) :
    Sea.check k c o t = (Guard.check k c).map fun _ => ((), t) := by
  cases c <;> rfl

theorem unreachable_eq : Sea.unreachable o t = .error .blocked := rfl

theorem ptrCmp_eq_guard (pred : Pred) (a b : Ptr) :
    Sea.ptrCmp pred a b o t = (Guard.ptrCmp a b).map fun _ => (Total.ptrCmp pred a b, t) := by
  unfold Sea.ptrCmp Guard.ptrCmp; split <;> rfl

theorem ptrDeref_eq_guard (p : Ptr) (len : BitVec 64) :
    Sea.ptrDeref p len o t =
      (Guard.ptrDeref t p).map fun _ => (Total.ptrDeref t p len, t) := by
  unfold Sea.ptrDeref Guard.ptrDeref Total.ptrDeref
  cases hp : p.obj with
  | null => rfl
  | _ =>
    simp only [bind, ReaderT.bind, StateT.bind, Sea.objInfo, hp]
    cases t.lookup _ <;> rfl

theorem ptrToInt_eq_guard (p : Ptr) :
    Sea.ptrToInt p o t = (Guard.ptrToInt p).map fun _ => (0, t) := by
  unfold Sea.ptrToInt Guard.ptrToInt; split <;> rfl

theorem ptrFromInt_eq_guard (v : BitVec 64) :
    Sea.ptrFromInt v o t = (Guard.ptrFromInt v).map fun _ => (Ptr.null, t) := by
  unfold Sea.ptrFromInt Guard.ptrFromInt; split <;> rfl

theorem load_eq_guard (n : Nat) (m : Mem) (p : Ptr) :
    Sea.load n m p o t = (Guard.load t m p n).map fun _ => (m.readBytes p n, t) := by
  unfold Sea.load Guard.load
  cases checkCells t p n with
  | ok u => cases u; cases m.bitsOnly p n <;> rfl
  | error => rfl

theorem loadPtr_eq_guard (m : Mem) (p : Ptr) :
    Sea.loadPtr m p o t = (Guard.loadPtr t m p).map fun _ => (Total.loadPtr m p, t) := by
  unfold Sea.loadPtr Guard.loadPtr Total.loadPtr
  cases checkCells t p 8 with
  | ok u => cases u; cases m.ptrAt p <;> rfl
  | error => rfl

theorem store_eq_guard (n : Nat) (m : Mem) (p : Ptr) (v : BitVec (8 * n)) :
    Sea.store n m p v o t = (Guard.store t p n).map fun _ => (m.writeBytes p n v, t) := by
  unfold Sea.store Guard.store
  cases checkCells t p n with
  | ok u => cases u; rfl
  | error => rfl

theorem storePtr_eq_guard (m : Mem) (p q : Ptr) :
    Sea.storePtr m p q o t = (Guard.store t p 8).map fun _ => (m.writePtr p q, t) := by
  unfold Sea.storePtr Guard.store
  cases checkCells t p 8 with
  | ok u => cases u; rfl
  | error => rfl

theorem memset_eq_guard (m : Mem) (p : Ptr) (v : BitVec 8) (len : BitVec 64) (tracked : Bool) :
    Sea.memset m p v len tracked o t =
      (Guard.memset t p len).map fun _ => (Total.memset m p v len tracked, t) := by
  unfold Sea.memset Guard.memset Total.memset
  by_cases h0 : len.toNat = 0
  · simp [h0, pure, ReaderT.pure, StateT.pure, Except.map]; rfl
  · by_cases hl : len.toNat > maxMemOpCells
    · simp [h0, hl, bind, ReaderT.bind, StateT.bind, Except.map]; rfl
    · simp only [h0, hl, ite_false]
      simp only [bind, ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get,
        liftM, monadLift, MonadLift.monadLift, StateT.get, Sea.liftCheck,
        pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure, Except.map]
      cases checkRange t p len.toNat with
      | ok u => cases u; rfl
      | error => rfl

theorem memmove_eq_guard (m : Mem) (p : Ptr) (src : Mem) (q : Ptr) (len : BitVec 64)
    (tracked : Bool) :
    Sea.memmove m p src q len tracked o t =
      (Guard.memmove t p q len).map fun _ => (Total.memmove m p src q len tracked, t) := by
  unfold Sea.memmove Guard.memmove Total.memmove
  by_cases h0 : len.toNat = 0
  · simp [h0, pure, ReaderT.pure, StateT.pure, Except.map]; rfl
  · by_cases hl : len.toNat > maxMemOpCells
    · simp [h0, hl, bind, ReaderT.bind, StateT.bind, Except.map]; rfl
    · simp only [h0, hl, ite_false]
      simp only [bind, ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get,
        liftM, monadLift, MonadLift.monadLift, StateT.get, Sea.liftCheck,
        pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure, Except.map]
      cases checkRange t q len.toNat with
      | error => rfl
      | ok u =>
        cases u
        dsimp only
        cases checkRange t p len.toNat with
        | ok u => cases u; rfl
        | error => rfl

theorem memhavoc_eq_guard (site : Nat) (m : Mem) (p : Ptr) (len : BitVec 64) (tracked : Bool) :
    Sea.memhavoc site m p len tracked o t =
      (Guard.memhavoc t p len).map fun _ =>
        (Total.memhavoc (o.cell site) m p len tracked, t) := by
  unfold Sea.memhavoc Guard.memhavoc Total.memhavoc
  by_cases h0 : len.toNat = 0
  · simp [h0, pure, ReaderT.pure, StateT.pure, Except.map]; rfl
  · by_cases hn : p = Ptr.null
    · simp [h0, hn, pure, ReaderT.pure, StateT.pure,
        Except.map]; rfl
    · by_cases hl : len.toNat > maxMemOpCells
      · simp [h0, hn, hl, bind, ReaderT.bind, StateT.bind, Except.map]; rfl
      · simp only [h0, hn, hl, ite_false]
        simp only [bind, ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get,
          read, readThe, MonadReaderOf.read, ReaderT.read, liftM, monadLift,
          MonadLift.monadLift, StateT.get, Sea.liftCheck,
          pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure, Except.map]
        cases checkCell t p with
        | error => rfl
        | ok u =>
          cases u
          dsimp only
          cases checkCell t (p.add (len - 1)) with
          | ok u => cases u; rfl
          | error => rfl

end Sea

end SeaBed
