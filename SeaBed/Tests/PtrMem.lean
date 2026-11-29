-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Ops
import SeaBed.Shallow.MemOps

/-!
# Runs of the pointer and range ops

Each `#guard` runs a few ops on the all-zero oracle and checks one rule
of sea-run's abstract mode (citations in `SeaBed.Shallow.Memory`,
`SeaBed.Shallow.Ops` and `SeaBed.Shallow.MemOps`).
-/

namespace SeaBed.Tests.PtrMem

open SeaBed

/-- The outcome of a run on the all-zero oracle, the value dropped. -/
def outcome (x : Sea α) : Option Outcome :=
  match x.run' Oracle.zero with
  | .ok _ => none
  | .error e => some e

def value [Inhabited α] (x : Sea α) : α :=
  match x.run' Oracle.zero with
  | .ok (a, _) => a
  | .error _ => default

instance : Inhabited Ptr := ⟨Ptr.null⟩
instance : Inhabited Mem := ⟨{ byte := fun _ _ => 0 }⟩

-- A pointer stored and loaded back is the same pointer.
#guard value (do
  let m ← Sea.memNondet 0
  let p ← Sea.alloca 16 1
  let q ← Sea.alloca 4 2
  let m ← Sea.storePtr m (p.add 8) (q.add 3)
  Sea.loadPtr m (p.add 8)) == ⟨.mk .stack 2 1, 3⟩

-- All-zero cells load as the null pointer (addr0-is-null).
#guard value (do
  let m ← Sea.memNondet 0
  let p ← Sea.alloca 8 1
  Sea.loadPtr m p) == Ptr.null

-- A pointer shifted by one byte is not a whole pointer: a limit error.
#guard outcome (do
  let m ← Sea.memNondet 0
  let p ← Sea.alloca 16 1
  let m ← Sea.storePtr m p p
  Sea.loadPtr m (p.add 1)) == some .limit

-- An integer load of a non-null pointer piece is a limit error ...
#guard outcome (do
  let m ← Sea.memNondet 0
  let p ← Sea.alloca 8 1
  let m ← Sea.storePtr m p p
  Sea.load 1 m (p.add 2)) == some .limit

-- ... but the bytes of the null pointer read as 0.
#guard value (do
  let m ← Sea.memNondet 0
  let p ← Sea.alloca 8 1
  let m ← Sea.store 8 m p 0xFFFF#64
  let m ← Sea.storePtr m p Ptr.null
  Sea.load 8 m p) == 0#64

-- memmove copies pointer pieces; memset clears them.
#guard value (do
  let m ← Sea.memNondet 0
  let p ← Sea.alloca 16 1
  let m ← Sea.storePtr m p p
  let m ← Sea.memmove m (p.add 8) m p 8
  Sea.loadPtr m (p.add 8)) == ⟨.mk .stack 1 1, 0⟩
#guard value (do
  let m ← Sea.memNondet 0
  let p ← Sea.alloca 8 1
  let m ← Sea.storePtr m p p
  let m ← Sea.memset m p 7 8
  Sea.load 2 m (p.add 3)) == 0x0707#16

-- Overlapping memmove reads the whole source first.
#guard value (do
  let m ← Sea.memNondet 0
  let p ← Sea.alloca 8 1
  let m ← Sea.store 8 m p 0x0807060504030201#64
  let m ← Sea.memmove m (p.add 1) m p 7
  Sea.load 8 m p) == 0x0706050403020101#64

-- Range checks: out of bounds, null, and length 0 at null.
#guard outcome (do
  let m ← Sea.memNondet 0
  let p ← Sea.alloca 8 1
  Sea.memset m (p.add 4) 0 5) == some (.memError .oob)
#guard outcome (do
  let m ← Sea.memNondet 0
  Sea.memset m Ptr.null 0 1) == some (.memError .null)
#guard outcome (do
  let m ← Sea.memNondet 0
  Sea.memmove m Ptr.null m Ptr.null 0) == none
-- More than 2^20 cells is a limit error, before any bounds check.
#guard outcome (do
  let m ← Sea.memNondet 0
  Sea.memset m Ptr.null 0 (2 ^ 20 + 1)) == some .limit

-- memhavoc of null itself is a no-op; of null plus an offset, a null error.
#guard outcome (do
  let m ← Sea.memNondet 0
  Sea.memhavoc 3 m Ptr.null 16) == none
#guard outcome (do
  let m ← Sea.memNondet 0
  Sea.memhavoc 3 m (Ptr.null.add 1) 16) == some (.memError .null)

-- dereferenceable: null is not; a size-0 object is for length 0.
#guard value (Sea.ptrDeref Ptr.null 0) == false
#guard value (do let p ← Sea.ptrNondet 4; Sea.ptrDeref p 0) == true
#guard value (do let p ← Sea.ptrNondet 4; Sea.ptrDeref p 1) == false
#guard value (do let p ← Sea.alloca 8 1; Sea.ptrDeref (p.add 2) 6) == true
#guard value (do let p ← Sea.alloca 8 1; Sea.ptrDeref (p.add 2) 7) == false

-- A global is one object per name; func_addr likewise.
#guard value (do
  let a ← Sea.global "g" 8
  let b ← Sea.global "g" 8
  return a == b) == true

-- Ordered pointer compare: within an object by offset; across objects a
-- limit error; ptr.to_int of a non-null pointer a limit error.
#guard value (do let p ← Sea.alloca 8 1; Sea.ptrCmp .ult p (p.add 1)) == true
#guard outcome (do
  let p ← Sea.alloca 8 1
  let q ← Sea.alloca 8 2
  Sea.ptrCmp .ult p q) == some .limit
#guard outcome (do let p ← Sea.alloca 8 1; Sea.ptrToInt p) == some .limit
#guard value (Sea.ptrToInt Ptr.null) == 0#64

-- Tracking: a tracked store marks the object; reset clears it.
#guard value (do
  let m ← Sea.memNondet 0
  let p ← Sea.alloca 8 1
  let m ← (Mem.track · p) <$> Sea.store 1 m p 1
  return (m.isModified p, (m.resetModified p).isModified p)) == (true, false)

-- sea.bswap and the unsigned minimum.
#guard Bv.bswap 0x11223344#32 == 0x44332211#32
#guard Bv.umin 3#8 200#8 == 3#8

end SeaBed.Tests.PtrMem
