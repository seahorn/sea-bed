-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Monad

/-!
# Abstract memory: pointers, allocation, load and store

The golden definition of sea's abstract memory for this slice: exact byte
memories `!sea.mem<!sea.ptr<64>, i8>`, accessed through pointers that are
(object, offset) pairs. It follows sea-run's abstract mode at sea-mlir
e15adaa (citations as in `SeaBed.Shallow.Monad`; `I:` is
lib/Interp/Interpreter.cpp, `O:` include/sea/Dialect/Sea/SeaOps.td).

The definitions are deliberately naive: a memory is a function from
(object, offset) to a byte, a load concatenates bytes and a store writes
them one at a time. They are meant to be obviously right, not fast or
convenient. The proof interface is the set of lemmas at the end of the
file (read over write: inside the written range, another object, a
disjoint range of the same object) and the `vcgen` specs of the ops.

## Memory is a version-indexed value

In the sea dialect a memory is an SSA value (`!sea.mem`), and every update
(store, ...) returns a new version. The embedding follows this
version-indexed semantics, as the verification conditions of sea-vc do: a
`Mem` is an ordinary Lean value, and a load reads exactly the version it is
given.

sea-run runs memory in place: all versions of one chain share one buffer,
so a load of an earlier version reads the *current* contents (it warns
`interp.load-earlier-version`; I:1457-1464). That is an implementation
shortcut, correct under the no-clobber claim of optimized Mem-SSA. sea-run
therefore agrees with this embedding on programs where no earlier version
is read after a clobber; it warns on such reads. The embedding does not
mirror the shortcut. It also does not model sea-run's `inplace` and
"version consumed twice" limit errors, which only guard the in-place
implementation: `inplace` only promises that the old version is dead, so
an update without it is the same function of the old version, and a
later read of the old version reads it as it was.

## Pointers and objects

A pointer is (object, offset) with a 64-bit offset (`!sea.ptr<64>`; sea-run
`Ptr{obj, off}`, I:442-446). It has no address bits. Object 0 is null.
`sea.ptr.add` adds to the offset modulo 2^64 and never checks anything
(I:1832-1837). Objects come from `sea.alloca` and `sea.malloc`, which add
an entry to the object table (the monad's state) and return offset 0.

## Accesses

A `w`-byte access at `p` touches the cells at offsets `p.off + i`
(computed modulo 2^64, as sea-run's `APInt` does) for `i = 0 .. w-1`, in
order. For each cell sea-run checks (`cellKey`/`key`, I:1082-1110):
null pointer, then liveness, then `off <u size`. The first failing cell
stops the run. A load concatenates the cells little-endian (the cell at
`p` holds the low bits; I:1514-1529, O:653-656); a store splits its value
the same way (`cellOf`, I:910-921). A failing store stops the run, so the
cells it wrote before the bad one are not observable and are not modelled.
-/

namespace SeaBed

/-- An abstract pointer `!sea.ptr<64>`: an object and a byte offset. -/
structure Ptr where
  obj : ObjId
  off : BitVec 64
  deriving DecidableEq, Repr

namespace Ptr

/-- `sea.ptr.null` (I:1909-1911): object 0, offset 0. -/
def null : Ptr := ⟨.null, 0⟩

/-- `sea.ptr.add` (O:907; I:1832-1837): the same object, the offset plus
`k` modulo 2^64. No check, also for null. -/
def add (p : Ptr) (k : BitVec 64) : Ptr := ⟨p.obj, p.off + k⟩

@[simp] theorem add_obj (p : Ptr) (k : BitVec 64) : (p.add k).obj = p.obj := rfl
@[simp] theorem add_off (p : Ptr) (k : BitVec 64) : (p.add k).off = p.off + k := rfl

end Ptr

/-- An exact byte memory `!sea.mem<!sea.ptr<64>, i8>`: one byte per
(object, offset). sea-run keys a cell by `(obj << 64) | off`
(I:1108-1109), so two objects never share a cell; here the key is the
pair itself.

A cell holds its bits and, when a pointer was stored there, which piece
of which pointer it holds: sea-run's `CellValue` (I:491-497), where a
stored pointer `q` of 8 bytes becomes 8 cells, cell `i` holding
`(q, i)` and zero bits (I:910-921). `byte` is the bits and `piece` the
pointer piece, `none` for a cell of plain bits. Keeping them as two
fields leaves the byte-level lemmas below as they are.

`modified` is the set of objects that a tracked update has written
(sea-run's `Buffer::modified`, I:533, I:1664-1685; see
`SeaBed.Shallow.MemOps`). In sea-run the set belongs to the in-place
buffer, shared by every version of the chain; here it belongs to the
version, as the rest of the memory does. -/
structure Mem where
  byte : ObjId → BitVec 64 → BitVec 8
  piece : ObjId → BitVec 64 → Option (Ptr × Nat) := fun _ _ => none
  modified : ObjId → Bool := fun _ => false

namespace Mem

/-- The `n` bytes from `p` on, little-endian: the byte at `p` is the low
byte. Written from the low end, so the width `8 * n + 8` is `8 * (n + 1)`
by definition and no cast is needed. -/
def readBytes (m : Mem) (p : Ptr) : (n : Nat) → BitVec (8 * n)
  | 0 => 0#0
  | n + 1 => m.readBytes (p.add 1) n ++ m.byte p.obj p.off

/-- Write one byte of plain bits; the cell no longer holds a pointer
piece. -/
def writeByte (m : Mem) (p : Ptr) (b : BitVec 8) : Mem :=
  { m with
    byte := fun o x => if o = p.obj ∧ x = p.off then b else m.byte o x
    piece := fun o x => if o = p.obj ∧ x = p.off then none else m.piece o x }

/-- Write the `n` bytes of `v` from `p` on, little-endian: byte `i` of `v`
(bits `8i .. 8i+7`) goes to `p + i`. The low byte is written first, as in
sea-run's store loop (I:1687-1696). -/
def writeBytes (m : Mem) (p : Ptr) : (n : Nat) → BitVec (8 * n) → Mem
  | 0, _ => m
  | n + 1, v => (m.writeByte p (v.extractLsb' 0 8)).writeBytes (p.add 1) n (v.extractLsb' 8 (8 * n))

/-- Write the 8 cells of the pointer `q` from `p` on: cell `i` holds
piece `i` of `q` and zero bits (sea-run's `cellOf`, I:910-921). -/
def writePtr (m : Mem) (p : Ptr) (q : Ptr) : Mem :=
  { m with
    byte := fun o x => if o = p.obj ∧ (x - p.off).toNat < 8 then 0 else m.byte o x
    piece := fun o x =>
      if o = p.obj ∧ (x - p.off).toNat < 8 then some (q, (x - p.off).toNat) else m.piece o x }

/-- The pointer held by the 8 cells from `p` on, as sea-run's pointer load
reads it (I:1494-1513): if no cell holds a piece and all bits are 0, the
null pointer (the default `--addr0-is-null`); if cell `i` holds piece
`i` of one pointer `q` for every `i`, then `q`; otherwise `none`, which
the load reports as a `limit` error. -/
def ptrAt (m : Mem) (p : Ptr) : Option Ptr :=
  let cells := (List.range 8).map fun i => p.add (BitVec.ofNat 64 i)
  if cells.all (fun c => m.piece c.obj c.off == none && m.byte c.obj c.off == 0) then
    some Ptr.null
  else match m.piece p.obj p.off with
    | some (q, 0) =>
      if (List.range 8).all (fun i =>
          let c := p.add (BitVec.ofNat 64 i)
          m.piece c.obj c.off == some (q, i)) then some q else none
    | _ => none

/-- A cell can be read as an integer: it holds plain bits, or a piece of
the null pointer, whose bits are 0 under sea-run's default
`--addr0-is-null` (I:1517-1523). -/
def bitsCell (m : Mem) (p : Ptr) : Bool :=
  match m.piece p.obj p.off with
  | none => true
  | some (q, _) => q == Ptr.null

/-- The `n` cells from `p` on can be read as an integer. -/
def bitsOnly (m : Mem) (p : Ptr) : Nat → Bool
  | 0 => true
  | n + 1 => m.bitsCell p && m.bitsOnly (p.add 1) n

/-- No cell holds a pointer piece: the memory of `sea.mem.nondet`, and
any memory written with integers only. -/
def NoPtr (m : Mem) : Prop := ∀ o x, m.piece o x = none

end Mem

/-! ## Access checks -/

/-- The check of one cell (`Interpreter::key` with span 1, I:1082-1110):
null pointer first, then the object, then `off <u size`. sea-run also
checks liveness between the two; nothing dies in this slice. A pointer to
an object that is not in the table cannot arise in sea-run; here it is
`stuck`. -/
def checkCell (t : ObjTable) (p : Ptr) : Except Outcome Unit :=
  match p.obj with
  | .null => .error (.memError .null)
  | id => match t.lookup id with
    | none => .error .stuck
    | some info => if p.off < info.size then .ok () else .error (.memError .oob)

/-- Check the `n` cells from `p` on, in order: the first failing cell
decides the outcome. -/
def checkCells (t : ObjTable) (p : Ptr) : Nat → Except Outcome Unit
  | 0 => .ok ()
  | n + 1 => do checkCell t p; checkCells t (p.add 1) n

/-! ## The memory ops -/

namespace Sea

/-- Allocate an object of `size` bytes: the `n`-th object of this op is
`kind.site#n` (I:1762-1773), and the result points at its offset 0.
Allocation never fails and never returns null (I:1786-1793). The object's
contents are not set here: they come from the memory value. sea-run's size
operand may have any width and is compared zero-extended or truncated to
the pointer width; this slice takes a 64-bit size. The alignment operand
only matters for word layouts and placement, so it is not taken. -/
def alloc (kind : ObjKind) (size : BitVec 64) (site : Nat) : Sea Ptr :=
  fun _ t =>
    let id := ObjId.mk kind site (t.allocCount kind site + 1)
    .ok (⟨id, 0⟩, t.push ⟨id, size⟩)

/-- `sea.alloca %size align A [site]` (O:845-868; I:1786-1789). A stack
object never dies: sea has no scope end. -/
def alloca (size : BitVec 64) (site : Nat) : Sea Ptr := alloc .stack size site

/-- `sea.malloc %size align A [site]` (O:869; I:1790-1793). -/
def malloc (size : BitVec 64) (site : Nat) : Sea Ptr := alloc .heap size site

/-- `sea.mem.nondet [site]` (O:633-648; I:1439-1452): a memory whose cells
are the oracle's values for this site. -/
def memNondet (site : Nat) : Sea Mem :=
  fun o t => .ok ({ byte := o.cell site }, t)

/-- `sea.load %m[%p] : !sea.mem<!sea.ptr<64>, i8> -> i(8n)` (O:650-676;
I:1453-1541): check the `n` cells, then read them little-endian from the
version `m`. A cell that holds a piece of a pointer other than null has
no bits before placement: the load stops with a `limit` error
(I:1514-1528). sea-run checks and reads every cell before it looks at
the pieces, so a bounds error comes first. -/
def load (n : Nat) (m : Mem) (p : Ptr) : Sea (BitVec (8 * n)) :=
  fun _ t => match checkCells t p n with
    | .ok () => if m.bitsOnly p n then .ok (m.readBytes p n, t) else .error .limit
    | .error e => .error e

/-- `sea.store %m[%p], %v : !sea.mem<!sea.ptr<64>, i8>, i(8n)` (O:684-702;
I:1687-1696): check the `n` cells, then return the new version with `v`
written little-endian. -/
def store (n : Nat) (m : Mem) (p : Ptr) (v : BitVec (8 * n)) : Sea Mem :=
  fun _ t => match checkCells t p n with
    | .ok () => .ok (m.writeBytes p n v, t)
    | .error e => .error e

/-- `sea.store %m[%p], %q : !sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>`
(O:684-702; I:1687-1696): check the 8 cells, then write the pointer's
pieces (`Mem.writePtr`). -/
def storePtr (m : Mem) (p : Ptr) (q : Ptr) : Sea Mem :=
  fun _ t => match checkCells t p 8 with
    | .ok () => .ok (m.writePtr p q, t)
    | .error e => .error e

/-- `sea.load %m[%p] : !sea.mem<!sea.ptr<64>, i8> -> !sea.ptr<64>`
(O:650-676; I:1453-1513): check the 8 cells, then read the pointer they
hold (`Mem.ptrAt`); cells that do not hold one whole pointer, and are
not all zero bits, are a `limit` error. -/
def loadPtr (m : Mem) (p : Ptr) : Sea Ptr :=
  fun _ t => match checkCells t p 8 with
    | .ok () => match m.ptrAt p with
      | some q => .ok (q, t)
      | none => .error .limit
    | .error e => .error e

end Sea

/-! ## Proof interface: the memory lemmas -/

/-- Moving one cell on: `(x + 1) + i = x + (i + 1)` on 64-bit offsets. -/
theorem off_add_one_add (x : BitVec 64) (i : Nat) :
    x + 1 + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

namespace Mem

theorem byte_writeByte (m : Mem) (p : Ptr) (b : BitVec 8) (o : ObjId) (x : BitVec 64) :
    (m.writeByte p b).byte o x = if o = p.obj ∧ x = p.off then b else m.byte o x := rfl

/-- A write leaves every cell outside its range unchanged. -/
theorem byte_writeBytes_of_not_mem (m : Mem) (p : Ptr) (n : Nat) (v : BitVec (8 * n))
    (o : ObjId) (x : BitVec 64)
    (h : o ≠ p.obj ∨ ∀ i < n, x ≠ p.off + BitVec.ofNat 64 i) :
    (m.writeBytes p n v).byte o x = m.byte o x := by
  induction n generalizing m p with
  | zero => rfl
  | succ n ih =>
    simp only [writeBytes]
    rw [ih]
    · rw [byte_writeByte, ite_eq_right_iff.mpr (fun h' => absurd h' ?_)]
      rintro ⟨rfl, rfl⟩
      rcases h with h | h
      · exact h rfl
      · exact h 0 (by omega) (by simp)
    · rcases h with h | h
      · exact .inl h
      · refine .inr fun i hi => ?_
        have := h (i + 1) (by omega)
        simpa only [Ptr.add_obj, Ptr.add_off, off_add_one_add] using this

/-- Byte `i` of a write of `n` bytes, for `i < n ≤ 2^64` (so the range
does not wrap onto itself): bits `8i .. 8i+7` of the value. -/
theorem byte_writeBytes_of_lt (m : Mem) (p : Ptr) (n : Nat) (v : BitVec (8 * n))
    (i : Nat) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    (m.writeBytes p n v).byte p.obj (p.off + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  induction n generalizing m p i with
  | zero => omega
  | succ n ih =>
    simp only [writeBytes]
    cases i with
    | zero =>
      rw [byte_writeBytes_of_not_mem]
      · simp [byte_writeByte]
      · refine .inr fun j hj => ?_
        simp only [Ptr.add_off, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
        intro heq
        have : (BitVec.ofNat 64 (j + 1)) = 0#64 := by
          rw [BitVec.ofNat_add]; bv_omega
        have := congrArg BitVec.toNat this
        simp [BitVec.toNat_ofNat] at this
        omega
    | succ i =>
      have := ih (m.writeByte p (v.extractLsb' 0 8)) (p.add 1) (v.extractLsb' 8 (8 * n)) i
        (by omega) (by omega)
      simp only [Ptr.add_obj, Ptr.add_off] at this
      rw [← off_add_one_add, this]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_extractLsb']
      by_cases hj8 : j < 8
      · simp [hj8]
        by_cases h : 8 + (8 * i + j) < 8 * (n + 1) <;> grind
      · simp [hj8]

/-- Reading is determined by the bytes read. -/
theorem readBytes_congr (m m' : Mem) (q : Ptr) (k : Nat)
    (h : ∀ j < k, m'.byte q.obj (q.off + BitVec.ofNat 64 j) = m.byte q.obj (q.off + BitVec.ofNat 64 j)) :
    m'.readBytes q k = m.readBytes q k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    simp only [readBytes]
    congr 1
    · apply ih
      intro j hj
      have := h (j + 1) (by omega)
      simpa only [Ptr.add_obj, Ptr.add_off, off_add_one_add] using this
    · simpa using h 0 (by omega)

/-- Reading `k` bytes is reading byte `j` for each `j < k`, little-endian. -/
theorem getLsbD_readBytes (m : Mem) (q : Ptr) (k j : Nat) (hj : j < 8 * k) :
    (m.readBytes q k).getLsbD j = (m.byte q.obj (q.off + BitVec.ofNat 64 (j / 8))).getLsbD (j % 8) := by
  induction k generalizing q j with
  | zero => omega
  | succ k ih =>
    simp only [readBytes, BitVec.getLsbD_append]
    by_cases h8 : j < 8
    · simp [h8, Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8]
    · simp only [h8, ite_false]
      rw [ih _ _ (by omega)]
      have hd : (j - 8) / 8 + 1 = j / 8 := by omega
      have hm : (j - 8) % 8 = j % 8 := by omega
      rw [hm, Ptr.add_obj, Ptr.add_off, ← hd, off_add_one_add]

/-! ### The three read-over-write rules -/

/-- **Read inside a write.** Reading `k` bytes at `p + a` from a write of
`n` bytes at `p`, with `a + k ≤ n ≤ 2^64`, gives bits `8a .. 8(a+k)-1` of
the written value. This is the mixed-width rule: `a = 0, k = n` is the
same-width read over write (`readBytes_writeBytes_self`). -/
theorem readBytes_writeBytes_inside (m : Mem) (p q : Ptr) (n : Nat) (v : BitVec (8 * n))
    (a k : Nat) (hobj : q.obj = p.obj) (hoff : q.off = p.off + BitVec.ofNat 64 a)
    (hk : a + k ≤ n) (hn : n ≤ 2 ^ 64) :
    (m.writeBytes p n v).readBytes q k = v.extractLsb' (8 * a) (8 * k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_readBytes _ _ _ _ hj, hobj, hoff, BitVec.add_assoc,
    ← BitVec.ofNat_add, byte_writeBytes_of_lt _ _ _ _ _ (by omega) hn]
  simp only [BitVec.getLsbD_extractLsb']
  have h8 : j % 8 < 8 := Nat.mod_lt _ (by omega)
  simp only [h8, decide_true, Bool.true_and, hj]
  congr 1
  omega

/-- `readBytes_writeBytes_inside` for a pointer written `p.add k`, the form
`sea.ptr.add` produces. With constant `k`, `len` and `n` the side
conditions are closed by `decide`. -/
theorem readBytes_writeBytes_add (m : Mem) (p : Ptr) (n : Nat) (v : BitVec (8 * n))
    (k : BitVec 64) (len : Nat) (hk : k.toNat + len ≤ n) (hn : n ≤ 2 ^ 64) :
    (m.writeBytes p n v).readBytes (p.add k) len = v.extractLsb' (8 * k.toNat) (8 * len) :=
  readBytes_writeBytes_inside m p _ n v k.toNat len rfl (by simp) hk hn

/-- **Same object, same offset, same width:** the stored value. -/
theorem readBytes_writeBytes_self (m : Mem) (p : Ptr) (n : Nat) (v : BitVec (8 * n))
    (hn : n ≤ 2 ^ 64) : (m.writeBytes p n v).readBytes p n = v := by
  rw [readBytes_writeBytes_inside m p p n v 0 n rfl (by simp) (by omega) hn]
  simp [BitVec.extractLsb'_eq_self]

/-- **Different objects:** the old contents. -/
theorem readBytes_writeBytes_of_obj_ne (m : Mem) (p q : Ptr) (n k : Nat) (v : BitVec (8 * n))
    (h : q.obj ≠ p.obj) : (m.writeBytes p n v).readBytes q k = m.readBytes q k :=
  readBytes_congr _ _ _ _ fun _ _ => byte_writeBytes_of_not_mem _ _ _ _ _ _ (.inl h)

/-- The byte ranges `[p, p+n)` and `[q, q+k)` share no cell (offsets
modulo 2^64, as accesses compute them). -/
def Disjoint (p : Ptr) (n : Nat) (q : Ptr) (k : Nat) : Prop :=
  ∀ i < n, ∀ j < k, p.off + BitVec.ofNat 64 i ≠ q.off + BitVec.ofNat 64 j

/-- **Same object, disjoint byte ranges:** the old contents. -/
theorem readBytes_writeBytes_of_disjoint (m : Mem) (p q : Ptr) (n k : Nat) (v : BitVec (8 * n))
    (h : Disjoint p n q k) : (m.writeBytes p n v).readBytes q k = m.readBytes q k :=
  readBytes_congr _ _ _ _ fun j hj =>
    byte_writeBytes_of_not_mem _ _ _ _ _ _ (.inr fun i hi heq => h i hi j hj heq.symm)

/-- Disjointness from offsets as numbers: one range ends before the other
starts, and neither wraps past 2^64. -/
theorem disjoint_of_toNat (p q : Ptr) (n k : Nat)
    (hp : p.off.toNat + n ≤ 2 ^ 64) (hq : q.off.toNat + k ≤ 2 ^ 64)
    (h : p.off.toNat + n ≤ q.off.toNat ∨ q.off.toNat + k ≤ p.off.toNat) :
    Disjoint p n q k := by
  intro i hi j hj heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := j) (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega


/-! ### Pointer pieces -/

/-- The memory of `sea.mem.nondet` holds no pointer piece. -/
@[simp] theorem noPtr_ofByte (b : ObjId → BitVec 64 → BitVec 8) : NoPtr { byte := b } :=
  fun _ _ => rfl

/-- An integer write adds no pointer piece. -/
theorem noPtr_writeBytes (m : Mem) (p : Ptr) (n : Nat) (v : BitVec (8 * n)) (h : NoPtr m) :
    NoPtr (m.writeBytes p n v) := by
  induction n generalizing m p with
  | zero => exact h
  | succ n ih =>
    apply ih
    intro o x
    simp only [writeByte]
    split <;> simp_all [NoPtr]

/-- A memory without pointer pieces is read as bits everywhere. -/
theorem bitsOnly_of_noPtr (m : Mem) (p : Ptr) (n : Nat) (h : NoPtr m) : m.bitsOnly p n = true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [bitsOnly, bitsCell, h p.obj p.off, ih]

end Mem

/-! ## Access checks: when they pass -/

/-- The `n` cells from `p` are in bounds of a known object. -/
def InBounds (t : ObjTable) (p : Ptr) (n : Nat) : Prop :=
  p.obj ≠ .null ∧ ∃ info, t.lookup p.obj = some info ∧
    ∀ i < n, p.off + BitVec.ofNat 64 i < info.size

theorem checkCells_of_inBounds (t : ObjTable) (p : Ptr) (n : Nat) (h : InBounds t p n) :
    checkCells t p n = .ok () := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hnull, info, hlook, hlt⟩ := h
    have hc : checkCell t p = .ok () := by
      unfold checkCell
      split
      · contradiction
      · rw [hlook]; simp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hlt 0 (by omega)))]
    simp only [checkCells, hc]
    apply ih
    refine ⟨hnull, info, hlook, fun i hi => ?_⟩
    have := hlt (i + 1) (by omega)
    simpa only [Ptr.add_obj, Ptr.add_off, off_add_one_add] using this

/-- The object a fresh allocation returns is found in the new table. -/
@[simp] theorem ObjTable.lookup_push_self (t : ObjTable) (info : ObjInfo) :
    (t.push info).lookup info.id = some info := by
  simp [ObjTable.lookup, ObjTable.push]

/-- In-bounds accesses of a just-allocated object of a known size: the
side condition of every load and store in a straight-line program, by
`decide`-able arithmetic on the offsets. -/
theorem inBounds_fresh (t : ObjTable) (kind : ObjKind) (site c : Nat) (size off : BitVec 64)
    (n : Nat) (h : ∀ i < n, off + BitVec.ofNat 64 i < size) :
    InBounds (t.push ⟨.mk kind site c, size⟩) ⟨.mk kind site c, off⟩ n :=
  ⟨by simp, _, ObjTable.lookup_push_self t ⟨_, size⟩, h⟩

/-- The checks of an access to a just-allocated object pass when every
cell offset is below the size. Stated on the table and pointer exactly as
`Sea.alloc_spec` leaves them, so `simp` can use it on the verification
conditions; the side condition is closed by `decide` for constant
offsets. -/
theorem checkCells_push_self (t : ObjTable) (kind : ObjKind) (site c : Nat)
    (size off : BitVec 64) (n : Nat) (h : ∀ i < n, off + BitVec.ofNat 64 i < size) :
    checkCells (t.push ⟨.mk kind site c, size⟩) ⟨.mk kind site c, off⟩ n = .ok () :=
  checkCells_of_inBounds _ _ _ (inBounds_fresh t kind site c size off n h)

/-! ## Specifications for `vcgen` -/

open Std.WP Lean.Order

section Specs
variable {epost : Outcome → Prop}

@[spec] theorem Sea.alloc_spec (kind : ObjKind) (size : BitVec 64) (site : Nat)
    {post : Ptr → Oracle → ObjTable → Prop} :
    Triple (Sea.alloc kind size site)
      (fun o t => post ⟨.mk kind site (t.allocCount kind site + 1), 0⟩ o
        (t.push ⟨.mk kind site (t.allocCount kind site + 1), size⟩)) post epost :=
  ⟨fun _ _ h => h⟩

@[spec] theorem Sea.malloc_spec (size : BitVec 64) (site : Nat)
    {post : Ptr → Oracle → ObjTable → Prop} :
    Triple (Sea.malloc size site)
      (fun o t => post ⟨.mk .heap site (t.allocCount .heap site + 1), 0⟩ o
        (⟨.mk .heap site (t.allocCount .heap site + 1), size⟩ |> t.push)) post epost :=
  ⟨fun _ _ h => h⟩

@[spec] theorem Sea.alloca_spec (size : BitVec 64) (site : Nat)
    {post : Ptr → Oracle → ObjTable → Prop} :
    Triple (Sea.alloca size site)
      (fun o t => post ⟨.mk .stack site (t.allocCount .stack site + 1), 0⟩ o
        (⟨.mk .stack site (t.allocCount .stack site + 1), size⟩ |> t.push)) post epost :=
  ⟨fun _ _ h => h⟩

@[spec] theorem Sea.memNondet_spec (site : Nat) {post : Mem → Oracle → ObjTable → Prop} :
    Triple (Sea.memNondet site) (fun o t => post { byte := o.cell site } o t) post epost :=
  ⟨fun _ _ h => h⟩

/-- The load spec. The first conjunct is the normal case, with the value
read from version `m`; the second is the failing case, where every error
the checks can give must satisfy the exception postcondition; the third
is a cell that holds a pointer piece. -/
@[spec] theorem Sea.load_spec (n : Nat) (m : Mem) (p : Ptr)
    {post : BitVec (8 * n) → Oracle → ObjTable → Prop} :
    Triple (Sea.load n m p)
      ((fun o t => checkCells t p n = .ok () → m.bitsOnly p n = true →
          post (m.readBytes p n) o t) ⊓
       (fun _ t => ∀ e, checkCells t p n = .error e → epost e) ⊓
       (fun _ t => checkCells t p n = .ok () → m.bitsOnly p n = false → epost .limit))
      post epost :=
  ⟨fun o t h => by
    simp only [meet_apply, meet_prop_eq_and] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [Sea.load, wp, WP.wpTrans, ReaderT.run, StateT.run, pushExcept, PredTrans.pushArg]
    cases hc : checkCells t p n with
    | ok u =>
      cases u
      cases hb : m.bitsOnly p n
      · exact h3 hc hb
      · exact h1 hc hb
    | error e => exact h2 e hc⟩

/-- The store spec, in the same shape as `Sea.load_spec`. -/
@[spec] theorem Sea.store_spec (n : Nat) (m : Mem) (p : Ptr) (v : BitVec (8 * n))
    {post : Mem → Oracle → ObjTable → Prop} :
    Triple (Sea.store n m p v)
      ((fun o t => checkCells t p n = .ok () → post (m.writeBytes p n v) o t) ⊓
       (fun _ t => ∀ e, checkCells t p n = .error e → epost e)) post epost :=
  ⟨fun o t h => by
    simp only [meet_apply, meet_prop_eq_and] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Sea.store, wp, WP.wpTrans, ReaderT.run, StateT.run, pushExcept, PredTrans.pushArg]
    cases hc : checkCells t p n with
    | ok u => cases u; exact h1 hc
    | error e => exact h2 e hc⟩

end Specs

end SeaBed

namespace SeaBed

/-- Prove that a memory built by integer writes over `sea.mem.nondet`
holds no pointer piece. -/
macro "sea_noptr" : tactic =>
  `(tactic| repeat (first | exact Mem.noPtr_ofByte _ | apply Mem.noPtr_writeBytes))

/-- Close the verification conditions that say an access to a
just-allocated object failed its checks: rewrite the checks to `.ok ()`
with `checkCells_push_self` (its offset condition by `decide`), and the
hypothesis `.ok () = .error e` becomes `False`. The condition of a load
that the cells hold no pointer piece is closed the same way, for memories
written with integers only (`sea_noptr`). -/
macro "sea_access" : tactic =>
  `(tactic| simp (disch := first | decide | sea_noptr) [Ptr.add, checkCells_push_self,
    Mem.bitsOnly_of_noPtr] at *)

end SeaBed
