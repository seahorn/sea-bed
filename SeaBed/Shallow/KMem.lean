-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.MemOps

/-!
# Keyed memories, shadow memories and pair keys

`SeaBed.Shallow.Memory` defines the data byte memory
`!sea.mem<!sea.ptr<64>, i8>`, a `Mem`. This module defines the other
memories of sea-mlir's abstract level that sea-bed reads, as one value
type `KMem c` of `c`-bit cells, and the accesses to them. It follows
sea-run at sea-mlir 067e18ac (`I:` lib/Interp/Interpreter.cpp, `T:`
include/sea/Dialect/Sea/SeaTypes.td, `V:` lib/Dialect/Sea/SeaDialect.cpp,
`D:` docs/design/ShadowMemories.md):

* **keyed memories**, `!sea.mem<!sea.ptr<64>, iC, keyed>`: a `C`-bit
  cell at every byte offset, independent of its neighbours: a store at
  `p + 1` leaves the cell at `p` as it was (T:111-119). An access is one
  whole cell; memset repeats its byte across the cell; a range op of `n`
  bytes acts on the `n` cells from its start.
* **shadow memories**: a memory whose Mem-SSA chain starts at
  `sea.mem.const %v shadow` (D section 1). Its accesses are no program
  accesses: no null, bounds or liveness check (`shadowKey`,
  I:1194-1242). Its cells are keyed by (object, offset) with offsets
  that do not wrap: cell `j` of an access at `p` is offset
  `p.off + j` of `p.obj` computed in 65 bits, a cell of its own past
  offset 2^64 - 1 (I:1215-1232). sea-run refuses a step that carries
  out of the 65 bits (a `limit` error); no access reaches it, as the
  offset is below 2^64 and an access has fewer than 2^64 cells (sea-bed
  reads no other pointer width). A shadow memory may have byte cells
  (`!sea.mem<!sea.ptr<64>, i8>` with a shadow root) or keyed cells.
* **key-indexed memories**, `!sea.mem<!sea.key<64>, iC[, keyed]>`, the
  pair-keyed shadow memories that sea-lower-shadow makes (D section
  3.1). Their index is a `Key`, the value of `sea.shadow.key %b, %o`:
  in sea-run the (2 * 64 + 1)-bit integer `(obj << 65) | o`
  (`execShadowKey`, I:2348-2376), here the pair (object of `b`, `o`).
  Cell `j` from a key is offset `o + j` of its object, and an access
  that reaches offset 2^65 is a `limit` error (`keyRoom`), as in sea-run,
  which refuses a key step that carries out of the 65 offset bits into
  the object number (I:1196-1213). No sea-lower-shadow key reaches it
  (its offsets are zero extensions of 64-bit offsets).

The exact layout of a pointer-indexed data memory is the `Mem` of
`SeaBed.Shallow.Memory`, unchanged. Word layouts (`aligned`,
`unaligned`) are not modelled: the deep embedding refuses them.

## One value type, three kinds of address

The cells of every such memory are keyed by (object, offset), the
offset a natural number: below 2^64 for a data access (the checks pass
only for in-bounds cells, which never wrap), below 2^65 for a shadow
access and from a key. What tells the forms apart is the access, not
the value: `KAddr` is the address of an access with its kind, `data`
(a pointer, checked as `Sea.load` checks it), `shadow` (a pointer, not
checked) or `key`. The deep embedding knows the kind of each access
statically from the memory's type and role (sea-mlir's `MemoryRoles`).

A `KMem` holds integer cells only. Pointer cells (a pointer stored in a
keyed `i64` memory) are not modelled: the deep embedding refuses them,
as sea-mlir refuses them in a shadow memory (`shadow.pointer-cell`).
Modification tracking (`tracked`, `is_modified`) of these memories is
not modelled either.

## Ops in guard-and-value form

Each op is written as its guard (`KGuard`), an `Except Outcome Unit` of
the table and the operands, followed by its total value, so that the
passive form (`SeaBed.Deep.Passive`) splits it by definition. The
checks of a data access are those of `SeaBed.Shallow.Memory` and
`SeaBed.Shallow.MemOps` (`checkCells`, `checkRange`, the first and last
cell of a memhavoc), in sea-run's order.
-/

namespace SeaBed

/-- A key of a key-indexed shadow memory, `!sea.key<64>`: the object of
the base pointer and a 65-bit offset (sea-run's `(obj << 65) | off`,
I:2372-2374). -/
structure Key where
  obj : ObjId
  off : BitVec 65
  deriving DecidableEq, Repr

/-- `sea.shadow.key %b, %o : !sea.ptr<64>, i65 -> !sea.key<64>`
(I:2348-2376): the object of `b` and the offset `o`. The offset of `b`
is not part of the key: `Sea.shadowKey`, the op, refuses a `b` that is
not an object start, as sea-run does. -/
def Key.ofPtr (b : Ptr) (o : BitVec 65) : Key := ⟨b.obj, o⟩

/-- A memory of `c`-bit cells keyed by (object, offset): a keyed, shadow
or key-indexed memory (see the module docstring). -/
structure KMem (c : Nat) where
  cell : ObjId → Nat → BitVec c

namespace KMem

/-- `sea.mem.const %v`: every cell holds `v` (`Buffer::fill`, I:1618-1621). -/
def const (v : BitVec c) : KMem c := ⟨fun _ _ => v⟩

/-- The `n` cells from offset `x` of object `o`, little-endian: the cell
at `x` holds the low bits (I:1642-1646; `loadCells`, lib/Dialect/Sea/Semantics.cpp:295). -/
def read (m : KMem c) (o : ObjId) (x : Nat) : (n : Nat) → BitVec (c * n)
  | 0 => 0#0
  | n + 1 => m.read o (x + 1) n ++ m.cell o x

/-- Whether offset `y` of object `o'` is one of the `n` cells from offset
`x` of object `o`. -/
def inCells (o : ObjId) (x n : Nat) (o' : ObjId) (y : Nat) : Bool :=
  decide (o' = o) && decide (x ≤ y) && decide (y < x + n)

/-- Write the `n` cells of `v` from offset `x` of object `o`: cell
`x + i` holds bits `c i .. c i + c - 1` of `v` (`cellOf`, I:977-987). -/
def write (m : KMem c) (o : ObjId) (x n : Nat) (v : BitVec (c * n)) : KMem c :=
  ⟨fun o' y => if inCells o x n o' y then v.extractLsb' (c * (y - x)) c else m.cell o' y⟩

/-- The `n` cells from offset `x` of object `o` hold `v`. -/
def fill (m : KMem c) (o : ObjId) (x n : Nat) (v : BitVec c) : KMem c :=
  ⟨fun o' y => if inCells o x n o' y then v else m.cell o' y⟩

/-- Cell `x + k` of `o` holds cell `sx + k` of `so` in `src`, for `k < n`. -/
def move (m : KMem c) (o : ObjId) (x : Nat) (src : KMem c) (so : ObjId) (sx n : Nat) :
    KMem c :=
  ⟨fun o' y => if inCells o x n o' y then src.cell so (sx + (y - x)) else m.cell o' y⟩

/-- The `n` cells from offset `x` of `o` hold the oracle's cells `cell`. -/
def havoc (m : KMem c) (o : ObjId) (x n : Nat) (cell : ObjId → Nat → BitVec c) : KMem c :=
  ⟨fun o' y => if inCells o x n o' y then cell o' y else m.cell o' y⟩

end KMem

/-- The address of an access to a `KMem`, with its kind. -/
inductive KAddr where
  /-- A pointer into a data memory: the access is checked. -/
  | data (p : Ptr)
  /-- A pointer into a shadow memory: no check, offsets do not wrap. -/
  | shadow (p : Ptr)
  /-- A key of a key-indexed memory. -/
  | key (k : Key)
  deriving DecidableEq, Repr

namespace KAddr

/-- The object of the first cell. -/
def obj : KAddr → ObjId
  | .data p | .shadow p => p.obj
  | .key k => k.obj

/-- The offset of the first cell. -/
def off : KAddr → Nat
  | .data p | .shadow p => p.off.toNat
  | .key k => k.off.toNat

end KAddr

/-! ## Guards -/

namespace KGuard

/-- The cells from a key stay below offset 2^65 (see the module
docstring): else `limit`. -/
def keyRoom (k : Key) (n : Nat) : Except Outcome Unit :=
  if k.off.toNat + n ≤ 2 ^ 65 then .ok () else .error .limit

/-- The checks of an access of `n` cells: a data access checks every
cell (`key`, I:1244-1273, via `cellKey`, I:1482-1488); a shadow access checks
nothing (I:1194-1242). -/
def access (t : ObjTable) (a : KAddr) (n : Nat) : Except Outcome Unit :=
  match a with
  | .data p => checkCells t p n
  | .shadow _ => .ok ()
  | .key k => keyRoom k n

/-- The checks of the `n ≥ 1` cells of a range op: a data range in one
comparison (`checkRange`, equal to the cell-by-cell checks for `n ≤
maxMemOpCells`, `SeaBed.Shallow.MemOps`). -/
def range (t : ObjTable) (a : KAddr) (n : Nat) : Except Outcome Unit :=
  match a with
  | .data p => checkRange t p n
  | .shadow _ => .ok ()
  | .key k => keyRoom k n

/-- `sea.memset`: nothing for length 0; `limit` above `maxMemOpCells`
(`rangeCells`, I:1531-1548); then the range. -/
def memset (t : ObjTable) (a : KAddr) (len : Nat) : Except Outcome Unit :=
  if len = 0 then .ok ()
  else if len > maxMemOpCells then .error .limit
  else range t a len

/-- `sea.memmove`: nothing for length 0; `limit` above `maxMemOpCells`;
then the source range, then the destination range (I:1803-1807). -/
def memmove (t : ObjTable) (a b : KAddr) (len : Nat) : Except Outcome Unit :=
  if len = 0 then .ok ()
  else if len > maxMemOpCells then .error .limit
  else match range t b len with
    | .ok () => range t a len
    | .error e => .error e

/-- `sea.memhavoc`: nothing for length 0. A data havoc of the null
pointer itself is a no-op (sea-run's default `--memhavoc-null=noop`,
I:1778-1785); a shadow one is not, null is a key like any other there.
Then `limit` above `maxMemOpCells`, then the first and the last cell of
a data range (I:1948-1976). -/
def memhavoc (t : ObjTable) (a : KAddr) (len : Nat) : Except Outcome Unit :=
  if len = 0 then .ok ()
  else match a with
    | .data p =>
      if p = Ptr.null then .ok ()
      else if len > maxMemOpCells then .error .limit
      else match checkCell t p with
        | .ok () => checkCell t (p.add (BitVec.ofNat 64 (len - 1)))
        | .error e => .error e
    | a => if len > maxMemOpCells then .error .limit else range t a len

end KGuard

/-! ## Total values -/

namespace KTotal

/-- The value of `sea.memset` with the cell `v` (the byte repeated across
the cell for a keyed memory, the cell itself for the exact layout). -/
def memset (m : KMem c) (a : KAddr) (v : BitVec c) (len : Nat) : KMem c :=
  if len = 0 then m else m.fill a.obj a.off len v

/-- The value of `sea.memmove`. -/
def memmove (m : KMem c) (a : KAddr) (src : KMem c) (b : KAddr) (len : Nat) : KMem c :=
  if len = 0 then m else m.move a.obj a.off src b.obj b.off len

/-- The value of `sea.memhavoc` with the oracle's cells `cell` of its
site. -/
def memhavoc (cell : ObjId → Nat → BitVec c) (m : KMem c) (a : KAddr) (len : Nat) : KMem c :=
  if len = 0 then m
  else match a with
    | .data p => if p = Ptr.null then m else m.havoc p.obj p.off.toNat len cell
    | a => m.havoc a.obj a.off len cell

end KTotal

/-! ## The ops -/

namespace Sea

/-- `sea.mem.nondet [site]` of a `c`-bit memory: the cells are the
oracle's values for the site (sea-run's input `<site>@<obj>+<off>`,
`Interpreter::read`, I:1561-1591). -/
def kmemNondet (c site : Nat) : Sea (KMem c) :=
  fun o t => .ok (⟨o.wcell site c⟩, t)

/-- `sea.load` of `n` cells (an `c n`-bit integer): the access's checks,
then the cells little-endian (I:1629-1708). -/
def kload (n : Nat) (m : KMem c) (a : KAddr) : Sea (BitVec (c * n)) :=
  fun _ t => (KGuard.access t a n).map fun _ => (m.read a.obj a.off n, t)

/-- `sea.store` of `n` cells: the access's checks, then the new version
(I:1893-1901). -/
def kstore (n : Nat) (m : KMem c) (a : KAddr) (v : BitVec (c * n)) : Sea (KMem c) :=
  fun _ t => (KGuard.access t a n).map fun _ => (m.write a.obj a.off n v, t)

/-- `sea.memset` of `len` cells to the cell `v` (I:1920-1938). -/
def kmemset (m : KMem c) (a : KAddr) (v : BitVec c) (len : Nat) : Sea (KMem c) :=
  fun _ t => (KGuard.memset t a len).map fun _ => (KTotal.memset m a v len, t)

/-- `sea.memmove` of `len` cells from `b` in `src` to `a` in `m`: the
source cells are read first, so overlapping ranges behave as C's
`memmove` (I:1837-1853, I:1939-1947). The source is the version given. -/
def kmemmove (m : KMem c) (a : KAddr) (src : KMem c) (b : KAddr) (len : Nat) :
    Sea (KMem c) :=
  fun _ t => (KGuard.memmove t a b len).map fun _ => (KTotal.memmove m a src b len, t)

/-- `sea.memhavoc [site]` of `len` cells: the cells get the oracle's
values for the site (I:1948-1976). -/
def kmemhavoc (site : Nat) (m : KMem c) (a : KAddr) (len : Nat) : Sea (KMem c) :=
  fun o t => (KGuard.memhavoc t a len).map fun _ => (KTotal.memhavoc (o.wcell site c) m a len, t)

/-- `sea.shadow.key %b, %o`: the key `Key.ofPtr b o` when `b` is the
start of its object (offset 0), else a `limit` error. sea-mlir's op
contract (SeaOps.td) requires the base to be an object start, since the
key is built from the object alone and the offset of `b` would be lost;
sea-run refuses such a base with a `limit` error at the op, in a box
body as outside one (`execShadowKey`, I:2352-2363). Its other refusal
there, an object number that does not fit the key's base bits, applies
only to keys of fewer than 32 base bits. -/
def shadowKey (b : Ptr) (o : BitVec 65) : Sea Key :=
  fun _ t => if b.off = 0 then .ok (Key.ofPtr b o, t) else .error .limit

end Sea

/-! ## Proof interface -/

namespace KMem

theorem cell_write (m : KMem c) (o : ObjId) (x n : Nat) (v : BitVec (c * n)) (o' : ObjId)
    (y : Nat) : (m.write o x n v).cell o' y =
      if inCells o x n o' y then v.extractLsb' (c * (y - x)) c else m.cell o' y := rfl

/-- A write leaves every cell outside its range unchanged: in a keyed
memory a store at `p + 1` does not touch the cell at `p`. -/
theorem cell_write_of_not_mem (m : KMem c) (o : ObjId) (x n : Nat) (v : BitVec (c * n))
    (o' : ObjId) (y : Nat) (h : o' ≠ o ∨ y < x ∨ x + n ≤ y) :
    (m.write o x n v).cell o' y = m.cell o' y := by
  rw [cell_write]
  split
  · rename_i hin
    simp only [inCells, Bool.and_eq_true, decide_eq_true_eq] at hin
    obtain ⟨⟨ho, h1⟩, h2⟩ := hin
    rcases h with h | h | h
    · exact absurd ho h
    · omega
    · omega
  · rfl

/-- Reading is determined by the cells read. -/
theorem read_congr (m m' : KMem c) (o : ObjId) (x k : Nat)
    (h : ∀ j < k, m'.cell o (x + j) = m.cell o (x + j)) : m'.read o x k = m.read o x k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [read]
    congr 1
    · apply ih
      intro j hj
      have := h (j + 1) (by omega)
      rwa [show x + (j + 1) = x + 1 + j by omega] at this
    · simpa using h 0 (by omega)

/-- Reading `k` cells is reading cell `j / c` for bit `j`, little-endian. -/
theorem getLsbD_read (m : KMem c) (o : ObjId) (x k j : Nat) (hc : 0 < c) (hj : j < c * k) :
    (m.read o x k).getLsbD j = (m.cell o (x + j / c)).getLsbD (j % c) := by
  induction k generalizing x j with
  | zero => simp at hj
  | succ k ih =>
    simp only [read, BitVec.getLsbD_append]
    by_cases hlt : j < c
    · simp [hlt, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ite_false]
      have hk : j - c < c * k := by rw [Nat.mul_succ] at hj; omega
      rw [ih _ _ hk]
      have hd : (j - c) / c + 1 = j / c := (Nat.div_eq_sub_div hc (by omega)).symm
      have hm : (j - c) % c = j % c := (Nat.mod_eq_sub_mod (by omega)).symm
      rw [hm, ← hd, show x + 1 + (j - c) / c = x + ((j - c) / c + 1) by omega]

/-- **Same object, same offset, same width:** a read of the cells a write
wrote gives the written value. -/
theorem read_write_self (m : KMem c) (o : ObjId) (x n : Nat) (v : BitVec (c * n)) :
    (m.write o x n v).read o x n = v := by
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp at hj
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_read _ _ _ _ _ hc hj, cell_write]
  have hjc : j / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]; rwa [Nat.mul_comm] at hj
  have hin : inCells o x n o (x + j / c) = true := by simp [inCells, hjc]
  simp only [hin, ↓reduceIte]
  simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt _ hc, decide_true, Bool.true_and,
    Nat.add_sub_cancel_left]
  congr 1
  have := Nat.div_add_mod j c
  rw [Nat.mul_comm] at this ⊢
  omega

/-- **Disjoint cells:** a read outside a write's cells gives the old
contents. -/
theorem read_write_of_disjoint (m : KMem c) (o o' : ObjId) (x y n k : Nat) (v : BitVec (c * n))
    (h : o' ≠ o ∨ y + k ≤ x ∨ x + n ≤ y) : (m.write o x n v).read o' y k = m.read o' y k :=
  read_congr _ _ _ _ _ fun j hj => cell_write_of_not_mem _ _ _ _ _ _ _ (by
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (by omega)))

end KMem

/-- `sea.mem.const %v : !sea.mem<!sea.ptr<64>, i8>` of a data byte
memory: every byte is `v`, no pointer piece, nothing modified
(`Buffer::fill`, I:1618-1621). -/
def Mem.const (v : BitVec 8) : Mem := { byte := fun _ _ => v }

end SeaBed
