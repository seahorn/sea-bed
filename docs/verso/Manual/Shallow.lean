-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import SeaBed.Shallow.Monad
import SeaBed.Shallow.Memory
import SeaBed.Shallow.Blocks
import SeaBed.Shallow.Ops
import SeaBed.Shallow.MemOps
import SeaBed.Shallow.Loop
import SeaBed.Shallow.LoopWrite
import SeaBed.Shallow.LoopWriteMulti
import SeaBed.Shallow.LoopWriteShadow
import SeaBed.Shallow.LoopWriteMask
import SeaBed.Shallow.AMem
import SeaBed.Shallow.WitnessMerge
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
[`Loop.lean`](source/SeaBed/Shallow/Loop.lean.html),
[`LoopWrite.lean`](source/SeaBed/Shallow/LoopWrite.lean.html).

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

# Loops that write memory

A loop that stores to memory changes the memory once per iteration. A proof
would like to say what the loop does in one step, without unrolling it. The
theorems of this section do that. The idea of a per-cell invariant and a
small set of representative cells comes from the local bundles of Wesley,
Christakis, Navas, Trefler, Wüstholz and Gurfinkel, "Compositional
Verification of Smart Contracts Through Communication Abstraction", SAS 2021
([arXiv 2107.08583](https://arxiv.org/abs/2107.08583)). Here the indices are
arithmetic, there is one loop, and an iteration may write several cells.

Source:
[`SeaBed/Shallow/LoopWrite.lean`](source/SeaBed/Shallow/LoopWrite.lean.html).
Its checks are in
[`SeaBed/Tests/LoopWrite.lean`](source/SeaBed/Tests/LoopWrite.lean.html).

## The counted loop

`Sea.loop` gives its body no iteration index. Iteration `n` runs under the
context `[.iter n]`, which only the oracle sees. To speak of what iteration
`i` writes, the theorems use the counted form.

{docstring SeaBed.LoopWrite.counted}

The state is the index and the memory. A loop is the counted loop when its
body, on each reachable state, does what `counted` does: the other parts of
the state (the counter, the induction pointers, the exit test) are functions
of `i`. `loopFrom_sim`
takes a `sea.loop` to its counted form on that condition, and
`storeLoop_eq_counted`
does it for a loop of stores with a 64-bit counter.

## Memory as cells

The theorems are about a view of the memory as cells. For the byte memory
the view is `memView`: a byte cell holds its bits and
its pointer piece, and each object has a mark cell for modification
tracking. A store writes the mark cell of its object too. Two memories with
the same view are equal.

{docstring SeaBed.LoopWrite.memView_ext}

## Two forms of the effect

There are two ways to say that a writing loop is one write. They need
different premises, and neither is stronger than the other.

The _disjointness form_ says: the loop ends with the memory that each
iteration would write if it ran on the initial memory. It needs the
iterations not to interfere. The _tiling form_ says: the loop ends with a
`sea.box.set` of a declared value. It needs the iterations to fill adjacent
tiles with that value.

Use disjointness when the iterations write unrelated cells, for example
`a[f(i)] := e(i)` with `f` injective, and `e` may read memory that the loop
does not write. Use tiling when the loop fills one contiguous range with a
value that depends on the offset only, and you do not want to argue about
what the body reads.

## The disjointness form

{docstring SeaBed.LoopWrite.loop_effect}

The premises:

 * `Footprint`: iteration `i` writes only the cells
   `W i`. Without it the effect has no cells to put together.
 * `Pair`: the footprints of two distinct iterations
   are disjoint. Without it a later iteration overwrites an earlier one, and
   the last write is not the write of any run on the initial memory.
 * `NoReadEarlier`: iteration `i` has the same
   outcome, and the same values on its footprint, from any memory that
   agrees with the initial one off the footprints of the iterations
   before it. Only a read after a write matters. Reading a cell that a later
   iteration writes is fine, and so is reading the iteration's own footprint.
   The outcome is included, so an assert or an access check may not depend on
   an earlier write either.
 * `KeepsTable`: the body creates no object, so every
   iteration sees the table the loop started with.
 * Fuel above the number of iterations: with less, the loop is cut and ends
   as `blocked`.

The oracle is not restricted. The result has two parts. If some iteration
fails when run on the initial memory, the loop fails with the outcome of the
first such iteration. Otherwise the loop ends with the initial table and a
memory described by `Summary`: on the footprint of
iteration `j`, what `j` writes from the initial memory, and the initial
memory elsewhere. That memory is the only one with this description
(`summary_unique`).

The read premise is needed. Take a loop that copies byte `i` to byte
`i + 1`. Each iteration writes one cell, and no two write the same one, so
`Footprint` and `Pair` hold. But iteration `1` reads the cell that iteration
`0` wrote.

```lean
def Demo.copyStep (p : Ptr) (i : Nat) (m : Mem) : Sea Mem := do
  let v ← Sea.load 1 m (p.add (BitVec.ofNat 64 i))
  Sea.store 1 m (p.add (BitVec.ofNat 64 (i + 1))) v
```

Run as a loop on a memory whose byte at offset `x` is `x`, it copies byte
`0` to the right: the first five bytes end as `0, 0, 0, 0, 0`. Run on the
initial memory, iteration `1` would write `1` at offset `2`, where the loop
has `0`. So the loop is not its effect from the initial memory. The tests
check both runs, so `NoReadEarlier` cannot be dropped.

## The tiling form

{docstring SeaBed.LoopWrite.tile_effect}

The loop declares a `value` of each offset. Each continuing iteration changes
only its tile (`Tile`), keeps every other cell
(`Frame`), and leaves the tile holding `value`. The
next tile starts where this one ends, without wrap. The exit passes the
memory unchanged. Then the exit memory is the initial memory with the cells
from the start of the first tile set to `value`.

There is no premise on what the body reads. The value is checked on the
memory the iteration ends with, so a copy loop does not break the theorem: it
simply does not satisfy `hvalue`, because its value is not a function of the
offset. There is no `Pair`, because adjacent tiles without wrap are disjoint,
and no `KeepsTable`. What tiling costs is generality: the value depends on
the offset alone, and the tiles form one ascending run. The tile each step
writes must hold no pointer piece, because the value check reads bytes only
and a set writes plain bits. Pointer pieces elsewhere are allowed.

{docstring SeaBed.LoopWrite.tile_effect_noPtr}

A client often knows more: no cell of the memory holds a pointer piece at
all, because the program stores no pointer. Then the premise is about the
whole memory at the end of the iteration, and the writes need not cover the
tile: a tile cell the iteration leaves alone keeps its bits, which the value
check reads, and holds no piece. Integer stores of any width and memsets of
any length keep a memory without pieces.

{docstring SeaBed.LoopWrite.noPtr_run'_store}

{docstring SeaBed.LoopWrite.noPtr_run'_memset}

## A store loop is a `sea.box.set`

{docstring SeaBed.LoopWrite.storeLoop_eq_boxSet}

The loop `for (i = 0; i <u n; ++i) p[i] := g(i)` of byte stores runs as one
`sea.box.set` of `g`. The cells must be in bounds of a known object, and
there must be at most `maxMemOpCells` of them: sea-run refuses a larger
`sea.box.set` with a `limit` error, so a longer loop has no such effect. The
value `g` is a function of the index alone, because the body of a
`sea.box.set` is pure integer code. An effect whose values read memory or the
oracle is still described by `loop_effect`, but not by a `sea.box.set`.

## A `sea.box.all` at chosen cells

A `sea.box.all` assumption says that every cell of a region satisfies a
property of its own value. A proof rarely needs all of them. It can use the
assumption at a few cells, the representatives, and the loop theorems above
say which cells those are.

{docstring SeaBed.LoopWrite.AllCells}

{docstring SeaBed.LoopWrite.Instances}

`boxAll1_pure` shows that a one-dimension `sea.box.all`
with a pure body is `AllCells`: it holds exactly when the body holds at every
index of the box.

Instantiation is always sound.

{docstring SeaBed.LoopWrite.allCells_sound}

An obligation proved under the instances holds under the whole assumption.
This is the direction a proof needs. A proof that fails, though, has not
shown a real counterexample. The converse is the next theorem.

{docstring SeaBed.LoopWrite.allCells_complete}

A countermodel under the instances is a real countermodel when three things
hold:

 * Coverage: every cell the obligation reads in the region is an instance.
 * Satisfiability off the instances: the property is satisfiable at every
   other cell of the region, so the real memory can be filled in.
 * Free memory: the memory model can set cells independently, which
   `mem_byte_free` shows for the bytes of a `Mem`.

The first two conditions cannot be dropped, and the library shows it with small
counterexamples. `complete_needs_sat`: with an
unsatisfiable property at a cell that is not an instance, the instances have
a countermodel, but no memory satisfies the assumption.
`complete_needs_cover`: if the obligation reads a cell
of the region that is not an instance, a memory with a bad value there is a
countermodel under the instances, and there is none under the assumption.

The property is a predicate of one cell. A property that relates different
cells is not of this form, and instantiation at a few cells cannot stand for
it. For example, "all cells are pairwise distinct" over more cells than a
cell has values is unsatisfiable by the pigeonhole principle, while
every instance at fewer cells is satisfiable. Completeness fails for such a
property, so it is excluded.

## Several loops, and distinct writes

Source:
[`SeaBed/Shallow/LoopWriteMulti.lean`](source/SeaBed/Shallow/LoopWriteMulti.lean.html).
Its checks are in
[`SeaBed/Tests/LoopWriteMulti.lean`](source/SeaBed/Tests/LoopWriteMulti.lean.html).

Two loops can fill one range together, each writing half of every tile. Neither
loop alone is a `sea.box.set`, because its tiles leave gaps. Take two loops in
sequence with the same trip count and one base, where iteration `r` of each
loop changes only its own tile and leaves it holding one value function of the
offset, and the tiles are adjacent in the order `L1(r)`, `L2(r)`, `L1(r + 1)`.
Then the memory after the second loop is the memory of one untracked
`sea.box.set` over the whole range.

{docstring SeaBed.LoopWrite.two_loop_effect}

No disjointness is assumed. The proof tracks the set of cells written so far
(`Painted`), not a written prefix. A cell written twice holds the value either
way, because the value is one function of the cell, so the set after a loop is
the union of its tiles, overlaps or not. Adjacency is used only at the end, to
show that the union of the tiles is one range.

A tile must hold its value with no pointer piece (a premise of the theorem). The loops
write bits, so the cells they paint have no piece, and the `sea.box.set` they
are compared with writes none. If a tile could keep a piece, the two memories
would differ there.

Both loops must be based at one pointer. A base of the same object that
differs by an offset is the first with that offset added to the tiles
(`tile_rebase`), which reduces it to the common base. The adjacency premise
then holds only if the shifted tiles still interleave.

The trip count need not be one number fixed before the loops. A program can
check at each loop's exit that the iteration number equals a count computed
from the exit values, and after the second loop that the two counts are
equal. `two_loop_effect_count` takes the counts as functions of the exits
(`count₁`, `count₂`) and is stated for any exit `e₁` at which the first loop
of the run stops, so a consumer applies it to its own split run. It concludes
the effect under the adjacency of the tiles below `count₁ e₁` and the
equality of the counts of this pair of exits, the check after the second loop.
Counts are numbers; a 64-bit count `trips` is `(trips e).toNat`, and the
equality of the 64-bit counts gives that of the numbers.
`two_loop_effect` is its case of one fixed count, and `painted_loop` that of
`painted_loop_count`. The adjacency is a premise on the exit actually taken;
`loop_exit_post` derives such a property of the exit from an inductive
invariant.

{docstring SeaBed.LoopWrite.two_loop_effect_count}

Inside one iteration, a ghost check can show that its updates write distinct
cells. `distinctGhost` runs, before each update, a `sea.box.all` asserting
that a shadow memory is unmarked over the update's cells, and then marks them.

{docstring SeaBed.LoopWrite.distinct_of_ghost}

The check has two premises on the updates, and each is needed. No update's
range may wrap past offset 2^64: the shadow memory keys cells by offsets that
do not wrap, while the check reads `ptr.add`, which does. The fuel must be at
least each update's length: a box cut short by its fuel ends the run
`blocked`, which is not a violation, so a safe program would prove nothing
about such a run.

To use `allCells_complete` the memory needs a view whose cells can be set
freely. `kmem_cell_free` does it for the cells of a keyed memory, and
`kmem_entry_free` for its entries of `w` cells at stride `w`. For a byte
memory, `mem_entry_free` does it for the `N` entries of `w` bytes at stride
`w`, when `w N ≤ 2^64`, so the entries do not overlap; `entries_of_guard` gets
that bound from a guard `N ≤ (2^64 - 1) / w` on 64-bit values.

A byte view is faithful only without pointer pieces. A load of a cell that
holds a piece of a non-null pointer stops with `limit`, whatever the cell's
byte is. `loadView` is the view of a load itself, its bytes or none, and
`load_loadView` relates a load to it. It equals the bytes when the memory has
no pointer pieces (`loadView_of_noPtr`). Where pieces may exist, the byte view
of `mem_byte_free` is not what the loads read.

Address-indexed memories, `!sea.mem<!sea.addr<64>, iC, keyed>` and the exact
byte memory `!sea.mem<!sea.addr<64>, i8>`, have a model of their own, `AMem c`
in
[`SeaBed/Shallow/AMem.lean`](source/SeaBed/Shallow/AMem.lean.html): a
`c`-bit cell at every 64-bit address, with loads and stores that check
nothing and addresses that wrap modulo 2^64, as in sea-run. The deep
embedding does not read `!sea.addr` yet, so the model is not checked against
sea-run. The cell view is what a keyed load or a one-byte load reads, and
`amem_cell_free` sets it freely at any width. For `w`-byte loads at stride
`w`, the entries may wrap past the last address; `w N ≤ 2^64` is all that keeps
them apart.

{docstring SeaBed.LoopWrite.amem_entry_free}

## Loops that write a shadow memory

Source:
[`SeaBed/Shallow/LoopWriteShadow.lean`](source/SeaBed/Shallow/LoopWriteShadow.lean.html).
Its checks are in
[`SeaBed/Tests/LoopWriteShadow.lean`](source/SeaBed/Tests/LoopWriteShadow.lean.html).

A shadow memory indexed by pointers is a `KMem c` accessed through `.shadow`
addresses, with byte cells (`c = 8`) or keyed cells. Its accesses check
nothing, and cell `j` of an access at `p` is offset `p.off.toNat + j`, a
number that does not wrap. It holds no pointer pieces and no modification
marks. The effect theorems carry over with fewer premises. The tile of an
iteration is `ShadowTile b lo len`, the `len` cells from offset
`(b.off + lo).toNat` of `b`'s object. `KFrame` keeps the cells outside it.
The value premise reads the tile in the shadow's own numbering. There is no
`hclean` and no in-bounds condition.

{docstring SeaBed.LoopWrite.tile_effect_shadow}

One premise does not go away, and it becomes absolute. The next tile starts
at `b.off + lo + len`, a 64-bit sum that wraps, while the cells of a shadow
access do not. A shadow memory has no object bound to keep `b.off + lo` low,
so the tiles form one run only if `(b.off + lo).toNat + len.toNat < 2^64` at
each step. A bound on `lo + len` alone, as for the data memory, is not
enough. Under the absolute bound, a load at `b.add (lo + k)` reads the cell of
the value premise (`shadow_off_add`). The tests show a store loop from offset
`2^64 - 2`: its third store goes to offset `0`, while the set writes cell
`2^64`.

{docstring SeaBed.LoopWrite.two_loop_effect_count_shadow}

`two_loop_effect_shadow` is its case of one fixed count. The proof tracks the
written set (`KPainted`) with `kpainted_loop_count`, the shadow form of
`painted_loop_count`. The adjacency premise asks for the absolute bound at
every tile of both loops.

The ghost check of `distinct` is the same program for shadow updates; only
the cells it speaks of change.

{docstring SeaBed.LoopWrite.distinct_of_ghost_shadow}

Here the no-wrap premise of `distinct_of_ghost` is not needed. Two shadow
ranges that share a cell share the larger of their starts, a cell below
`2^64` that the later check reads at its own offset. The check is sound but
not complete for an update that passes offset `2^64`. It reads that update's
cells with `ptr.add`, at wrapped offsets, which may hold an earlier update's
marks. The premises of `loop_effect` are stated over any view of the memory.
For a `KMem` the view is its cells, and `kmem_ext` is the `hext` of
`summary_unique` for that view.

# Merging witness nondets

Source:
[`SeaBed/Shallow/WitnessMerge.lean`](source/SeaBed/Shallow/WitnessMerge.lean.html).
Its checks are in
[`SeaBed/Tests/WitnessMerge.lean`](source/SeaBed/Tests/WitnessMerge.lean.html).

A _witness_ is a nondet whose value is used only in assert conditions. It
reaches no store, branch, assume, call, other nondet or checked memory
access. Instantiating several `sea.box.all`s at chosen cells makes one witness
per box. Witnesses of one width may be merged: one nondet `c` replaces them,
and witness `k` becomes `f k c` for an onto `f k`, such as `c - off_k`. The
merged program fails an assert exactly when the original does.

The theorem is about a model of the programs with witnesses, a list of steps
over a state of the caller's choice.

{docstring SeaBed.WitnessMerge.Step}

An act is any computation of the monad, but it sees only the state, never the
witnesses. A witness's value enters only through the condition of a
`wassert`, a pure function that returns a `Bool`. A load in a witness's cone
is therefore a load of an unchecked memory, such as a shadow memory, inside
that condition. A checked load in the cone is outside the model, so a witness
never causes a memory-safety error. A memory check that a client writes as an
explicit assert before an access is an assert like any other. An assert under
a branch whose condition reads no witness is a `wassert` whose condition
includes the branch condition. The original program `prog` reads witness `k`
from its own site. The merged program `merged` draws `c` before every step.
Where a nondet is drawn does not change a run (`Sea.nondet_comm`), and
reading a site twice is one draw (`Sea.nondet_dup`).

Merged runs are original runs. The oracle that shows it sets each witness site
to `f k c`.

{docstring SeaBed.WitnessMerge.prog_run_merged}

The other direction keeps the failure, not the exact run. The oracle for the
merged program sets `c` to `g k v`, where `k` is the witness of the original
run's first failing assert, `v` its value and `g k` a right inverse of `f k`.
The witnesses do not change the state, so the merged run reaches that assert
unless an earlier assert fails first.

{docstring SeaBed.WitnessMerge.merged_run_prog}

{docstring SeaBed.WitnessMerge.failsAt_merged_iff}

`safe_merged_iff` gives the same for `Sea.Safe`. `refines_merged_prog` and
`refines_prog_merged` state the two directions as `Sea.Refines`. Every
violation counts there. An original run that ends in `memError`, `limit` or
`stuck` in an act is matched by a merged run with the same outcome or a failed
assert.

The one-witness condition `OneWitness` is a hypothesis, and the tests show
why it cannot be dropped. Take `assert (x_0 == x_1)` with `f k = id`: the
original fails at `x_0 = 0, x_1 = 1`, and the merged program, where both are
`c`, never fails. A witness that reaches an assume is not a witness. Take
`assume (x_0 != 0); assert (x_1 != 0)`: the original fails at `x_0 = 1, x_1 =
0`, and the merged program never fails. In the model, that assume is an act
that reads a witness site, which `ActIgnores` rules out; the tests also
prove this counterexample in the model, with the assume as a step that
reads the witness site (`assumeAct_counterexample`).

Nondets on mutually exclusive paths may share one nondet, whatever their uses.
The rule is exact in both directions.

{docstring SeaBed.WitnessMerge.oneNondet_run_twoNondets}

`twoNondets_run_oneNondet` is the converse, and `failsAt_oneNondet_iff` and
`safe_oneNondet_iff` are the corollaries. Witnesses in loops, witnesses of
different widths, and an assert that reads two merged witnesses are not
covered.

## Tiles with gaps

A loop over a pitched two-dimensional block writes rows of width `w` at a
pitch `P > w`. The hull of the rows an iteration writes, `[lo, lo + len)`,
has gaps that no iteration writes, so `hvalue` of `tile_effect` cannot hold
there. The masked form takes a `mask` of the offset from `b`: the iteration
changes only the masked cells of its tile (`MaskTile`) and leaves them
holding `value`. The gaps keep the initial memory.

{docstring SeaBed.LoopWrite.masked_tile_effect}

A `sea.box.set` body is pure integer code and cannot read the initial memory
at the gaps. The client states what they hold, a function `gap` of the
offset, and the conclusion holds under the gap condition of the exit taken:
the unmasked cells of the hull `[lo s0, count e)` hold `gap` in the initial
memory. The condition is about the initial memory only, so a client checks it
once after the loop, not in each iteration. The set then writes
`maskedValue mask value gap`: `value` on masked offsets, `gap` elsewhere.
With the mask that selects every offset this is `tile_effect`.

{docstring SeaBed.LoopWrite.masked_tile_effect_noPtr}

{docstring SeaBed.LoopWrite.masked_tile_effect_shadow}

The tests apply the shadow form to a loop that stores every second cell
(rows of width 1 at pitch 2), with every premise discharged, and run it from
a memory whose gaps do not hold the gap value: the loop keeps them, the set
overwrites them, so the gap condition cannot be dropped.
