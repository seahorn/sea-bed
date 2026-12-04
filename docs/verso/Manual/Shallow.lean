-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import SeaBed.Shallow.Monad
import SeaBed.Shallow.Memory
import SeaBed.Shallow.Blocks
import SeaBed.Shallow.Ops
import SeaBed.Shallow.MemOps
import SeaBed.Shallow.Loop
import SeaBed.Examples.StoreLoad
import SeaBed.Examples.Join
import SeaBed.Examples.Diamonds

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open SeaBed

set_option verso.code.warnLineLength 90
set_option verso.docstring.allowMissing true
set_option experimental.vcgen true

#doc (Manual) "The shallow embedding" =>

In the shallow embedding a sea program is a Lean program. This chapter
describes the monad in which such a program runs, the ways a run can end,
the memory model, and how a program is proved safe. The definitions here are
the meaning of every sea op; the deep embedding of the next chapter refers
back to them.

Sources:
[`SeaBed/Shallow/Monad.lean`](source/SeaBed/Shallow/Monad.lean.html),
[`Memory.lean`](source/SeaBed/Shallow/Memory.lean.html),
[`Ops.lean`](source/SeaBed/Shallow/Ops.lean.html),
[`MemOps.lean`](source/SeaBed/Shallow/MemOps.lean.html),
[`Blocks.lean`](source/SeaBed/Shallow/Blocks.lean.html),
[`Loop.lean`](source/SeaBed/Shallow/Loop.lean.html).

# A first program

The sea program below takes a nondeterministic 64-bit value, allocates eight
bytes on the stack, stores the value there, loads it back, and asserts that
the loaded value is the stored one.

```
sea.program @round_trip {
  %x  = sea.nondet "nd_u64" [0] : i64
  %n  = sea.const 8 : i64
  %p  = sea.alloca %n align 8 [1] : i64 -> !sea.ptr<64>
  %m0 = sea.mem.nondet "m" [2] : !sea.mem<!sea.ptr<64>, i8>
  %m1 = sea.store %m0[%p], %x inplace : !sea.mem<!sea.ptr<64>, i8>, i64
  %y  = sea.load %m1[%p] : !sea.mem<!sea.ptr<64>, i8> -> i64
  %e  = sea.icmp eq, %y, %x : i64
  sea.assert %e
  sea.halt
}
```

The numbers in brackets are _sites_. A site identifies an op that reads an
input or creates an object, so that an input file can say which value goes
where. The memory `%m0` is itself an input: its bytes are unknown. The store
does not change `%m0`; it returns a new memory `%m1`.

In the shallow embedding the same program is a `do` block. Each line of the
sea program is one line of Lean.

```lean
def Demo.roundTrip : Sea Unit := do
  let x ← Sea.nondet 64 0
  let p ← Sea.alloca 8 1
  let m0 ← Sea.memNondet 2
  let m1 ← Sea.store 8 m0 p x
  let y ← Sea.load 8 m1 p
  Sea.check 0 (y == x)
```

`Sea.store 8` writes eight bytes and `Sea.load 8` reads eight. The op
`sea.assert` is called `Sea.check`, because `assert` is a keyword inside
`do`. Its first argument numbers the assertion, so that a failed run can say
which one failed.

# The monad

A sea program has three effects, and the monad has one layer for each.

```lean
example : Sea α = ReaderT Oracle (StateT ObjTable (Except Outcome)) α := rfl
```

*`Except Outcome`.* A run can end before the program's last op: an
assumption is false, an assertion fails, an access is out of bounds. Each
way of ending is a constructor of `Outcome`, and a run that ends early
returns it as the error.

*`ReaderT Oracle`.* Once its inputs are fixed, a sea program is
deterministic. The oracle is those inputs. It gives a value to each
`sea.nondet` site and a byte to each cell of each `sea.mem.nondet` memory. A
program reads the oracle and never changes it, so a reader suffices. A
property of the program quantifies over all oracles.

*`StateT ObjTable`.* Allocation creates objects during the run, and every
access checks its bounds against the size of the object it touches. The
object table records the objects allocated so far. It is the only state.

Memory is absent from the state on purpose. A sea memory is an SSA value,
so in Lean it is an ordinary value of type `Mem` that the program passes
from op to op, as `m0` and `m1` are passed above.

Unfolded, a computation `Sea α` is a function
`Oracle → ObjTable → Except Outcome (α × ObjTable)`. The definitions of the
ops are written in this form. For example, `sea.assume` continues with the
table unchanged when its condition holds, and ends the run otherwise:

```lean
example (c : Bool) (o : Oracle) (t : ObjTable) :
    Sea.assume c o t = if c then .ok ((), t) else .error .blocked := rfl
```

The boxes in this manual show declarations as Lean has them: the signature,
then the documentation comment from the source. Those comments cite the
reference implementation by file and line, with a one-letter abbreviation of
the file (`I:` is the interpreter, `O:` the definition of the ops). The
module documentation of
[`Monad.lean`](source/SeaBed/Shallow/Monad.lean.html) lists the
abbreviations and the sea-mlir revision they refer to.

## Outcomes

{docstring SeaBed.Outcome}

A normal halt is the `ok` side of `Except`; the constructors of `Outcome`
are the other ends. Two of them deserve a remark.

A run is `blocked` when an assumption is false. The inputs of that run are
ones the program excludes, so the run is neither a bug nor evidence of
safety. Verification asks that no run ends in anything worse.

A run is `stuck` when it reaches a state that `sea-run` cannot reach, such
as an access through a pointer to an object that was never allocated. A
well-formed program has no such run. sea-bed keeps `stuck` apart from the
other outcomes, and counts it as a violation, so that a proof cannot pass
through a malformed state unnoticed.

## The oracle

{docstring SeaBed.Oracle}

The oracle is total, and at context `[]` its keys are those of `sea-run`'s
input files; loop iterations read under their context (`Oracle.shift`). A
run of sea-bed and a run of `sea-run` on the same input file therefore read
the same values, which is what makes the two comparable.

## Running a program

`Sea.run'` applies a program to an oracle and an initial object table, and
`Sea.status` reports the result. On the oracle that answers zero everywhere,
the first program halts:

```lean (name := statusZero)
#eval Demo.roundTrip.status Oracle.zero
```
```leanOutput statusZero
"halted"
```

A variant that loads from offset 4 reads four bytes past the end of the
eight-byte object, and the run ends with a memory error:

```lean (name := statusOob)
def Demo.roundTripOob : Sea Unit := do
  let x ← Sea.nondet 64 0
  let p ← Sea.alloca 8 1
  let m0 ← Sea.memNondet 2
  let m1 ← Sea.store 8 m0 p x
  let _ ← Sea.load 8 m1 (p.add 4)

#eval Demo.roundTripOob.status Oracle.zero
```
```leanOutput statusOob
"SeaBed.Outcome.memError (SeaBed.MemErrorKind.oob)"
```

# Memory

## Pointers and objects

{docstring SeaBed.Ptr}

A pointer has no address. It names an object and an offset into it, and
pointer arithmetic changes only the offset. Two pointers into different
objects can never alias, and an offset past the end of an object is an error
at the access, not a pointer into a neighbouring object. This is the
abstract mode of `sea-run`; sea-bed does not place objects at addresses.

An object is identified as `sea-run` names it: by the kind and site of the
op that allocated it and a count of that op's earlier allocations
(`ObjId`). Using the same names makes the oracle's memory keys the keys of a
`sea-run` input file.

{docstring SeaBed.ObjTable}

## Memories are values

{docstring SeaBed.Mem}

The `byte` field is the memory proper: a function from object and offset to
a byte. The definition is naive on purpose. A store builds a new function
that tests each read against the written cells; a load of `n` bytes reads
`n` cells and concatenates them, low byte first.

{docstring SeaBed.Mem.readBytes}

{docstring SeaBed.Mem.writeBytes}

The other two fields support features of `sea-run`. A cell that holds part
of a stored pointer records which piece of which pointer it holds (`piece`),
because an abstract pointer has no bits to store. The `modified` set serves
the ops that track which objects a program has written.

## Load and store

An access first checks its cells against the object table, then reads or
writes the memory value.

{docstring SeaBed.Sea.load}

{docstring SeaBed.Sea.store}

The check, `checkCells`, visits the cells in order and stops at the first
that fails: a null pointer, an object missing from the table (`stuck`), or
an offset that is not below the object's size. Note what the load reads:
the memory `m` passed to it, whatever stores happened since `m` was made.
This is the version-indexed reading of the overview.

## Reasoning about memory

Proofs do not unfold `readBytes` and `writeBytes`. They use three
read-over-write rules, each a theorem about the pure functions.

A read of the bytes just written returns the written value:

{docstring SeaBed.Mem.readBytes_writeBytes_self}

A read from another object, or from a disjoint range of the same object,
returns the old contents:

{docstring SeaBed.Mem.readBytes_writeBytes_of_obj_ne}

{docstring SeaBed.Mem.readBytes_writeBytes_of_disjoint}

A fourth rule, `Mem.readBytes_writeBytes_inside`, covers a narrow read
inside a wider write and returns the corresponding bits of the written
value.

## Other ops

[`Ops.lean`](source/SeaBed/Shallow/Ops.lean.html) and
[`MemOps.lean`](source/SeaBed/Shallow/MemOps.lean.html) define the remaining
ops in the same style: pointer comparison and conversion, globals and
function addresses, nondeterministic pointers, `memset`, `memmove` and
`memhavoc`, and the tracking of modified objects. Some of them end a run
with the outcome `limit`. It marks a step that has no meaning before objects
are placed at addresses, such as converting a non-null pointer to an
integer.

# Safety

A program is _safe_ when every run halts or is blocked.

{docstring SeaBed.Sea.Safe}

`Sea.Safe` is a Hoare triple of Lean's standard library (`Std.WP`): from any
oracle and object table, the program either returns, or raises an outcome that
is `Benign`, and only `blocked` is benign. The next theorem says that the
triple means what it should about runs.

{docstring SeaBed.Sea.benign_of_safe}

Because safety is a Hoare triple, Lean's `vcgen` tactic can prove it. `vcgen`
is experimental in Lean 4.35; a file that uses it sets `set_option
experimental.vcgen true`. Each shallow op has a specification lemma marked
`@[spec]`; `vcgen` applies them along the program and leaves verification
conditions: one for the assertion, and one for each way an access can fail.
For the first program the assertion's condition follows from the
read-over-write rule, and the tactic `sea_access` closes the others by showing
that the accesses stay inside the object just allocated.

```lean
open Std.WP Lean.Order in
theorem Demo.roundTrip_safe : Sea.Safe Demo.roundTrip := by
  vcgen [Demo.roundTrip]
  case vc1 h =>
    rw [Mem.readBytes_writeBytes_self _ _ _ _ (by decide)] at h
    simp at h
  all_goals sea_access
```

The variant that reads out of bounds is not safe, and the proof is one
run:

```lean
theorem Demo.roundTripOob_unsafe : ¬ Sea.Safe Demo.roundTripOob :=
  fun h => Sea.no_memError_of_safe h Oracle.zero .empty .oob rfl
```

[`SeaBed/Examples/StoreLoad.lean`](source/SeaBed/Examples/StoreLoad.lean.html)
has larger examples of both kinds.

# Programs with branches

A sea program with several blocks becomes one Lean function per block. The
function's parameters are the block's arguments, followed by the values it
uses from blocks that dominate it. A branch is a tail call, and
`sea.cond_br` is an `if`. The generated programs have no cycle of blocks: a
`sea.loop` is a call of `Sea.loop` whose body calls the functions of the
body's blocks, so the functions are not recursive.

If `vcgen` unfolded every call, it would verify a block once for each path
that reaches it, and a chain of `k` diamonds has `2^k` paths. sea-bed avoids
this with a contract for each _join_, a block with several predecessors.

{docstring SeaBed.Sea.SafeFrom}

The contract of a join states a precondition on the join's arguments under
which the join and everything after it is safe. It is proved once. A proof
that reaches the join uses the contract in place of the join's definition,
and is left with one obligation: the arguments it passes satisfy the
precondition. The number of verification conditions then grows with the
number of blocks, not the number of paths.

By default the precondition of a join is the condition its own leading
assertions and assumptions put on its arguments. This default needs no
invariant from a person, and it suffices when the program asserts what it
relies on.
[`Join.lean`](source/SeaBed/Examples/Join.lean.html) works through one join
with the default contract and with a stronger one;
[`Diamonds.lean`](source/SeaBed/Examples/Diamonds.lean.html) proves chains
of 4 to 16 diamonds with `3k` conditions each. The module documentation of
[`Blocks.lean`](source/SeaBed/Shallow/Blocks.lean.html) gives the exact
pattern.

# Loops and their summaries

A `sea.loop` is `Sea.loop`: its body maps the read-only inputs `x` and the
state to the next state or an exit, and iteration `n` runs under the
context `[.iter n]`. The loop is cut after a fuel of iterations, as
`blocked`, and it is safe when it is safe at every fuel. sea-mlir's
summary contract replaces the loop by one iteration with an invariant and,
per exit, an optional postcondition `Post_j` over the inputs, the initial
state `s0` and the exit values.

{docstring SeaBed.Sea.summaryPost}

{docstring SeaBed.Sea.summaryExit}

The asserts are what make the summary sound without the obligations of
the contract as hypotheses: an invariant that is not inductive, or a
postcondition that does not hold at an exit, fails an assert of the
summary, and a violation covers every outcome of the loop. The asserts
of Init, Step and Exit carry labels of their own, as sea-mlir's
`sea.summary.init`, `.step` and `.exit` do, so a failure says which
obligation failed. Assuming a
postcondition without asserting it would let a wrong one through. The
remaining hypotheses are about the havocs: they can produce every state
with the invariant and every exit with its postcondition, at keys under
`[.summary]` that the body does not read.

{docstring SeaBed.Sea.summaryPost_refines}

A refinement transfers safety from the summary to the loop, and composes
with the program around the loop, with other summarized loops and with an
enclosing loop. `Sea.summary` is the summary without postconditions.
[`CountLoop.lean`](source/SeaBed/Examples/CountLoop.lean.html) proves a
counting loop safe through both: with an exit postcondition, the assert
after the loop follows from the postcondition alone.
