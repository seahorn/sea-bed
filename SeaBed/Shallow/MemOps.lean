-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Memory

/-!
# Range ops on memory and modification tracking

`sea.memset`, `sea.memmove` and `sea.memhavoc` on exact byte memories,
and the modification tracking of `sea.mem.is_modified`,
`sea.mem.reset_modified` and the `tracked` attribute. They follow
sea-run's abstract mode at sea-mlir e15adaa (`I:` lib/Interp/Interpreter.cpp,
`O:` include/sea/Dialect/Sea/SeaOps.td), with memory as a value
(see `SeaBed.Shallow.Memory`): an op returns a new version and leaves
the old one as it was.

## Checks of a range

A range op of `n` bytes from `p` touches the cells `p.off + k` for
`k < n` (modulo 2^64). sea-run first refuses more than 2^20 cells with a
`limit` error (`rangeCells`, `maxMemOpCells`; I:1364-1380), then checks
the cells one by one as a load does, and the first failing cell stops
the run. In one object every cell fails for the same reason: null, or
out of bounds. With `n ≤ 2^20` every cell is in bounds exactly when
`p.off + n ≤ size` as numbers: if the range wraps past 2^64 it contains
offset 2^64 - 1, which is never below a 64-bit size. `checkRange` uses
that closed form, so that a long range costs one comparison.

A length of 0 touches nothing, even at null or one past the end, and
returns the memory unchanged (I:1550-1557, I:1739-1740).

## Values written

The written cells are described by a test on the offset, `(x - p.off) <
n`, instead of one write per byte, so that a range op is one closure
whatever its length. A cell written by memset or memhavoc holds plain
bits: a pointer piece there is gone. memmove copies the source cells as
they are, pointer pieces included.
-/

namespace SeaBed

/-- sea-run's bound on the cells of one range op (`maxMemOpCells`,
H:428). -/
def maxMemOpCells : Nat := 2 ^ 20

/-- The checks of the `n` cells from `p`, `n ≥ 1`, as one comparison (see
the module docstring): null first, then the object, then the bound. -/
def checkRange (t : ObjTable) (p : Ptr) (n : Nat) : Except Outcome Unit :=
  match p.obj with
  | .null => .error (.memError .null)
  | id => match t.lookup id with
    | none => .error .stuck
    | some info =>
      if p.off.toNat + n ≤ info.size.toNat then .ok () else .error (.memError .oob)

/-- Whether offset `x` of object `o` is in the `n` cells from `p`. -/
def inRange (p : Ptr) (n : Nat) (o : ObjId) (x : BitVec 64) : Bool :=
  decide (o = p.obj) && decide ((x - p.off).toNat < n)

namespace Mem

/-- Mark the object of `p` as modified (I:1664-1685). -/
def track (m : Mem) (p : Ptr) : Mem :=
  { m with modified := fun o => decide (o = p.obj) || m.modified o }

/-- `sea.mem.is_modified %m, %p` (O:808-819; I:1563-1573): whether a
tracked update has marked the object of `p` in this version.

Open point: sea-run keeps the set per in-place buffer, so an earlier
version sees the current set (sea-run warns
`interp.is-modified-earlier-version` after e15adaa); here each version
has its own set. -/
def isModified (m : Mem) (p : Ptr) : Bool := m.modified p.obj

/-- `sea.mem.reset_modified %m, %p` (O:821-828; I:1666-1675): the object
of `p` is no longer marked. It cannot fail. -/
def resetModified (m : Mem) (p : Ptr) : Mem :=
  { m with modified := fun o => !decide (o = p.obj) && m.modified o }

/-- Every cell of the `n` cells from `p` holds the byte `v`. -/
def fill (m : Mem) (p : Ptr) (n : Nat) (v : BitVec 8) : Mem :=
  { m with
    byte := fun o x => if inRange p n o x then v else m.byte o x
    piece := fun o x => if inRange p n o x then none else m.piece o x }

/-- Cell `p + k` holds the cell `q + k` of `src`, for `k < n`. -/
def move (m : Mem) (p : Ptr) (src : Mem) (q : Ptr) (n : Nat) : Mem :=
  { m with
    byte := fun o x => if inRange p n o x then src.byte q.obj (q.off + (x - p.off)) else m.byte o x
    piece := fun o x =>
      if inRange p n o x then src.piece q.obj (q.off + (x - p.off)) else m.piece o x }

/-- The `n` cells from `p` hold the oracle's values for the havoc `site`:
the cell at offset `x` of object `o` holds `cell site o x`, sea-run's
input `<site>@<o>+<x>` (I:1393-1421). -/
def havoc (m : Mem) (p : Ptr) (n : Nat) (cell : ObjId → BitVec 64 → BitVec 8) : Mem :=
  { m with
    byte := fun o x => if inRange p n o x then cell o x else m.byte o x
    piece := fun o x => if inRange p n o x then none else m.piece o x }

end Mem

namespace Sea

/-- Lift a check into the monad. -/
def liftCheck (c : Except Outcome Unit) : Sea Unit := fun _ t =>
  match c with
  | .ok () => .ok ((), t)
  | .error e => .error e

/-- `sea.memset %m[%p], %v, %len` on an exact byte memory (O:704-723;
I:1708-1726): `len` cells from `p` hold `v`. Length 0 is a no-op; more
than 2^20 cells is a `limit` error; then the range is checked. With
`tracked`, a non-empty memset marks the object of `p`. -/
def memset (m : Mem) (p : Ptr) (v : BitVec 8) (len : BitVec 64) (tracked : Bool := false) :
    Sea Mem := do
  let n := len.toNat
  if n = 0 then return m
  if n > maxMemOpCells then throw .limit
  liftCheck (checkRange (← get) p n)
  let m' := m.fill p n v
  return if tracked then m'.track p else m'

/-- `sea.memmove %m[%p], %src[%q], %len` on exact byte memories
(O:725-743; I:1612-1647, I:1727-1735): the `len` source cells are read
first, then written from `p`, so overlapping ranges behave as C's
`memmove`. Length 0 is a no-op; more than 2^20 cells is a `limit` error;
the source range is checked before the destination range. The source is
the version `src` given (sea-run reads the current contents of the
chain, and warns `interp.memmove-earlier-version` after e15adaa). With
`tracked`, a non-empty memmove marks the object of `p`. -/
def memmove (m : Mem) (p : Ptr) (src : Mem) (q : Ptr) (len : BitVec 64)
    (tracked : Bool := false) : Sea Mem := do
  let n := len.toNat
  if n = 0 then return m
  if n > maxMemOpCells then throw .limit
  liftCheck (checkRange (← get) q n)
  liftCheck (checkRange (← get) p n)
  let m' := m.move p src q n
  return if tracked then m'.track p else m'

/-- `sea.memhavoc %m[%p], %len [site]` on an exact byte memory
(O:745-760; I:1736-1754, I:1590-1596): the `len` cells from `p` get the
oracle's values for `site`.

* A length of 0 is a no-op.
* The null pointer itself (offset 0) with a non-zero length is a no-op:
  sea-run's default `--memhavoc-null=noop`, which sea-mlir names an open
  semantics decision. null plus an offset is a `null` error.
* More than 2^20 cells is a `limit` error.
* sea-run checks only the first and the last cell (I:1743-1749); so does
  this definition.

With `tracked`, a memhavoc that is not a no-op marks the object of `p`. -/
def memhavoc (site : Nat) (m : Mem) (p : Ptr) (len : BitVec 64) (tracked : Bool := false) :
    Sea Mem := do
  let n := len.toNat
  if n = 0 then return m
  if p = Ptr.null then return m
  if n > maxMemOpCells then throw .limit
  let t ← get
  liftCheck (checkCell t p)
  liftCheck (checkCell t (p.add (len - 1)))
  let o ← read
  let m' := m.havoc p n (o.cell site)
  return if tracked then m'.track p else m'

end Sea

end SeaBed
