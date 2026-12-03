-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Memory
import Std.Tactic.BVDecide

/-!
# Store and load: two programs, run and proved

Two small sea programs in the shallow embedding, each with the sea MLIR it
stands for, a few runs on concrete oracles, and a safety proof by `vcgen`
and the memory lemmas of `SeaBed.Shallow.Memory`.

Two variants with a bug check that the semantics does not block too
eagerly: each has a concrete oracle that reaches a violation, so its
safety triple is false and the proof is of `¬ Sea.Safe`.

The oracles used by `#eval`:

* `oracleA`: every scalar site gives `0x1122334455667788` truncated to its
  width, every nondet memory cell gives `0xAA`.
* `oracleB`: every scalar site gives `0xDEADBEEF` truncated to its width,
  every memory cell gives `0`.
-/

set_option experimental.vcgen true

namespace SeaBed.Examples

open Std.WP Lean.Order

def oracleA : Oracle := .ofFlat (fun _ w => BitVec.ofNat w 0x1122334455667788) (fun _ _ _ => 0xAA)
def oracleB : Oracle := .ofFlat (fun _ w => BitVec.ofNat w 0xDEADBEEF) (fun _ _ _ => 0)

/-! ## (a) Store an i64 and an i32 next to it; load the i64 back

```mlir
sea.program @store_load {
  %m0 = sea.mem.nondet "m" [0] : !sea.mem<!sea.ptr<64>, i8>
  %n = sea.const 16 : i64
  %p = sea.malloc %n align 8 [1] : i64 -> !sea.ptr<64>
  %x = sea.nondet "nondet_u64" [2] : i64
  %y = sea.nondet "nondet_u32" [3] : i32
  %m1 = sea.store %m0[%p], %x inplace : !sea.mem<!sea.ptr<64>, i8>, i64
  %c8 = sea.const 8 : i64
  %q = sea.ptr.add %p, %c8 : !sea.ptr<64>, i64
  %m2 = sea.store %m1[%q], %y inplace : !sea.mem<!sea.ptr<64>, i8>, i32
  %z = sea.load %m2[%p] : !sea.mem<!sea.ptr<64>, i8> -> i64
  %e = sea.icmp eq, %z, %x : i64
  sea.assert %e
  sea.halt
}
```
-/

def storeLoad : Sea Unit := do
  let m0 ← Sea.memNondet 0
  let p ← Sea.malloc 16 1
  let x ← Sea.nondet 64 2
  let y ← Sea.nondet 32 3
  let m1 ← Sea.store 8 m0 p x
  let m2 ← Sea.store 4 m1 (p.add 8) y
  let z ← Sea.load 8 m2 p
  Sea.check 0 (z == x)

/-- info: "halted" -/
#guard_msgs in #eval storeLoad.status oracleA
/-- info: "halted" -/
#guard_msgs in #eval storeLoad.status oracleB

/-- Proof. `vcgen` leaves the assert (`vc1`), one goal per access whose
checks fail, and one for the load reading a pointer piece. The assert goal is closed by two
memory lemmas: the i32 store at offset 8 does not touch bytes 0..7
(`readBytes_writeBytes_of_disjoint`, its side condition by `decide` on
the constant offsets), and the i64 load reads the i64 store
(`readBytes_writeBytes_self`). The other goals are closed by
`sea_access`. -/
theorem storeLoad_safe : Sea.Safe storeLoad := by
  vcgen [storeLoad]
  case vc1 h =>
    rw [Mem.readBytes_writeBytes_of_disjoint _ _ _ _ _ _
          (by simp only [Mem.Disjoint, Ptr.add]; decide),
        Mem.readBytes_writeBytes_self _ _ _ _ (by decide)] at h
    simp at h
  all_goals sea_access

/-- The same theorem without the memory lemmas: unfold the naive
definitions and let `simp` decide every offset comparison. This works
because all offsets are constants; it is shown for comparison. What is
left is a nest of `extractLsb'` and `++` on `x`, which `bv_decide` closes
in its normalisation pass. -/
theorem storeLoad_safe' : Sea.Safe storeLoad := by
  vcgen [storeLoad]
  case vc1 h =>
    simp [Mem.readBytes, Mem.writeBytes, Mem.writeByte, Ptr.add] at h
    bv_decide
  all_goals sea_access

/-! ### Variant (a'): load the i64 from offset 4

It reads the high half of `%x` and the low half of `%y`, so the assert
fails unless they happen to agree. -/

def storeLoadOff4 : Sea Unit := do
  let m0 ← Sea.memNondet 0
  let p ← Sea.malloc 16 1
  let x ← Sea.nondet 64 2
  let y ← Sea.nondet 32 3
  let m1 ← Sea.store 8 m0 p x
  let m2 ← Sea.store 4 m1 (p.add 8) y
  let z ← Sea.load 8 m2 (p.add 4)
  Sea.check 0 (z == x)

/-- info: "SeaBed.Outcome.failed 0" -/
#guard_msgs in #eval storeLoadOff4.status oracleA

theorem storeLoadOff4_unsafe : ¬ Sea.Safe storeLoadOff4 := fun h =>
  Sea.no_failed_of_safe h oracleA .empty 0 rfl

/-! ### Variant (a''): the i32 store at offset 14 of the 16-byte object

Bytes 16 and 17 are out of bounds. -/

def storeOob : Sea Unit := do
  let m0 ← Sea.memNondet 0
  let p ← Sea.malloc 16 1
  let y ← Sea.nondet 32 3
  let _ ← Sea.store 4 m0 (p.add 14) y

/-- info: "SeaBed.Outcome.memError (SeaBed.MemErrorKind.oob)" -/
#guard_msgs in #eval storeOob.status oracleA

theorem storeOob_unsafe : ¬ Sea.Safe storeOob := fun h =>
  Sea.no_memError_of_safe h oracleA .empty .oob rfl

/-! ### Variant (a'''): the i32 store at offset 13

Bytes 13..16: only cell 16 is out of bounds. It pins the strict
`off < size` test: a `≤` test would let it through. -/

def storeOobEdge : Sea Unit := do
  let m0 ← Sea.memNondet 0
  let p ← Sea.malloc 16 1
  let y ← Sea.nondet 32 3
  let _ ← Sea.store 4 m0 (p.add 13) y

/-- info: "SeaBed.Outcome.memError (SeaBed.MemErrorKind.oob)" -/
#guard_msgs in #eval storeOobEdge.status oracleA

theorem storeOobEdge_unsafe : ¬ Sea.Safe storeOobEdge := fun h =>
  Sea.no_memError_of_safe h oracleA .empty .oob rfl

/-- A load through `sea.ptr.null` is a null error, not an out-of-bounds
one: the null check comes first (I:1086-1090). -/
def loadNull : Sea Unit := do
  let m0 ← Sea.memNondet 0
  let _ ← Sea.load 1 m0 Ptr.null

/-- info: "SeaBed.Outcome.memError (SeaBed.MemErrorKind.null)" -/
#guard_msgs in #eval loadNull.status oracleA

theorem loadNull_unsafe : ¬ Sea.Safe loadNull := fun h =>
  Sea.no_memError_of_safe h oracleA .empty .null rfl

/-! ## (b) Mixed widths: store an i32, load one byte from inside it

```mlir
sea.program @mixed {
  %m0 = sea.mem.nondet "m" [0] : !sea.mem<!sea.ptr<64>, i8>
  %n = sea.const 4 : i64
  %p = sea.malloc %n align 4 [1] : i64 -> !sea.ptr<64>
  %x = sea.nondet "nondet_u32" [2] : i32
  %m1 = sea.store %m0[%p], %x inplace : !sea.mem<!sea.ptr<64>, i8>, i32
  %c1 = sea.const 1 : i64
  %q = sea.ptr.add %p, %c1 : !sea.ptr<64>, i64
  %b = sea.load %m1[%q] : !sea.mem<!sea.ptr<64>, i8> -> i8
  %c8 = sea.const 8 : i32
  %s = sea.lshr %x, %c8 : i32
  %t = sea.trunc %s : i32 to i8
  %e = sea.icmp eq, %b, %t : i8
  sea.assert %e
  sea.halt
}
```
-/

def mixed : Sea Unit := do
  let m0 ← Sea.memNondet 0
  let p ← Sea.malloc 4 1
  let x ← Sea.nondet 32 2
  let m1 ← Sea.store 4 m0 p x
  let b ← Sea.load 1 m1 (p.add 1)
  Sea.check 0 (b == (x >>> 8).truncate 8)

/-- info: "halted" -/
#guard_msgs in #eval mixed.status oracleA
/-- info: "halted" -/
#guard_msgs in #eval mixed.status oracleB

/-- A direct check of the byte: with `0xDEADBEEF` stored, byte 1 is `0xBE`
(sea-run: store i32 0x11223344, load i8 at +1 gives 0x33). -/
def mixedByte : Sea (BitVec 8) := do
  let m0 ← Sea.memNondet 0
  let p ← Sea.malloc 4 1
  let x ← Sea.nondet 32 2
  let m1 ← Sea.store 4 m0 p x
  Sea.load 1 m1 (p.add 1)

/-- info: Except.ok 0xbe#8 -/
#guard_msgs in #eval (mixedByte.run' oracleB).map (·.1)

/-- An oracle whose memory cell depends on its key: at site 0 the cell of
heap object `heap.1#1` at offset `off` is `off + 1`, every other cell is
`0xEE`; every scalar is `0x11223344`. -/
def oracleC : Oracle :=
  .ofFlat (fun _ w => BitVec.ofNat w 0x11223344)
    (fun s o off => if s = 0 ∧ o = .mk .heap 1 1 then BitVec.ofNat 8 (off.toNat + 1) else 0xEE)

/-- Store the i32 `x` at the start of an 8-byte object, load an i64: the low
half is `x`, the high half is the four unwritten nondet cells at offsets
4..7, which the oracle gives as 5, 6, 7, 8. The matching sea-run inputs are
`--input=2=0x11223344 --input=0@heap.1+i=i+1`. It pins the oracle cell key
(site, object, offset) and the reading of unwritten nondet bytes. -/
def unwrittenHigh : Sea (BitVec 64) := do
  let m0 ← Sea.memNondet 0
  let p ← Sea.malloc 8 1
  let x ← Sea.nondet 32 2
  let m1 ← Sea.store 4 m0 p x
  Sea.load 8 m1 p

/-- info: Except.ok 0x0807060511223344#64 -/
#guard_msgs in #eval (unwrittenHigh.run' oracleC).map (·.1)

/-- Proof. The assert goal says the byte read at `p + 1` from the i32
store is not bits 8..15 of `%x`. The mixed-width lemma
`readBytes_writeBytes_add` (a read inside a write is a slice of the
written value; side conditions by `decide`) turns the load into
`x.extractLsb' 8 8`, and `grind` shows it equals `(x >>> 8).setWidth 8`
(so does `bv_decide`, at the cost of a native-code axiom; plain `simp`
does not). -/
theorem mixed_safe : Sea.Safe mixed := by
  vcgen [mixed]
  case vc1 h =>
    rw [Mem.readBytes_writeBytes_add _ _ _ _ _ _ (by decide) (by decide)] at h
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    exact h (by grind)
  all_goals sea_access

/-- The same theorem by unfolding the naive definitions: `simp` decides
the offsets and leaves a pure bit-vector goal for `bv_decide`. -/
theorem mixed_safe' : Sea.Safe mixed := by
  vcgen [mixed]
  case vc1 h =>
    simp [Mem.readBytes, Mem.writeBytes, Mem.writeByte, Ptr.add] at h
    bv_decide
  all_goals sea_access

/-! ## Axioms

All proofs here use only the standard three axioms. `bv_decide` adds an
axiom of its own (`<proof>._native.bv_decide.ax_…`, a certificate
checked by compiled code) when it has to call the SAT solver: closing
`mixed_safe` with `bv_decide` instead of `grind` did. In the two unfolded
proofs, `bv_decide`'s normalisation pass closes the goal before the SAT
call, so they add none. -/

/-- info: 'SeaBed.Examples.storeLoad_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms storeLoad_safe

/-- info: 'SeaBed.Examples.storeLoad_safe'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms storeLoad_safe'

/-- info: 'SeaBed.Examples.mixed_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mixed_safe

/-- info: 'SeaBed.Examples.mixed_safe'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mixed_safe'

/-- info: 'SeaBed.Examples.storeLoadOff4_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms storeLoadOff4_unsafe

/-- info: 'SeaBed.Examples.storeOob_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms storeOob_unsafe

end SeaBed.Examples
