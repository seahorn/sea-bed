-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import SeaBed.Shallow.Monad
import SeaBed.Shallow.Memory
import SeaBed.Shallow.Ops
import SeaBed.Shallow.MemOps
import SeaBed.Deep.Core
import SeaBed.Deep.Parse
import SeaBed.Deep.Check
import SeaBed.Examples.Deep

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open SeaBed SeaBed.Deep

set_option verso.code.warnLineLength 90
set_option verso.docstring.allowMissing true

#doc (Manual) "The sea dialect in Lean" =>
%%%
tag := "sea-dialect"
%%%

This chapter is for readers of [sea-mlir](https://seahorn.github.io/sea-mlir/).
It reads sea-bed as a semantics of the `sea` dialect: for each op, a short
Lean definition that says what the op computes and how it can end a run.

sea-mlir describes its ops in two ways. The
[dialect reference](https://seahorn.github.io/sea-mlir/reference/dialect/)
explains each op in prose. The interpreter `sea-run` implements them in C++.
The prose is precise but leaves some cases to the code, and the code serves
many purposes besides the meaning of an op: speed, diagnostics, options,
placed programs. sea-bed states the meaning alone, as definitions a reader
can check, run and prove theorems about. They follow `sea-run` closely, and
their agreement with it is tested.

The chapter places sea-bed in the sea-mlir pipeline, states which part of
the dialect it covers, maps every covered op to its definition, and explains
the points where the meaning is subtle: undefined behavior, flags, and the
ways a run can end. It then compares, on one op, what a reader learns from
the Lean and from the C++, and ends with how the agreement is checked.

# Where sea-bed fits
%%%
tag := "sea-dialect-scope"
%%%

A sea program is a control-flow graph of blocks in SSA form. A front end, or
an agent, writes it at the _abstract_ level: a pointer is an object and an
offset, objects come from allocation ops, and a memory is an SSA value that
maps (object, offset) cells to bytes. sea-mlir's tools then take different
routes.

```
sea program, abstract level (!sea.ptr, !sea.mem, allocation ops)
   │
   ├─ sea-opt        transformations from sea to sea
   ├─ sea-run        the interpreter: runs, fuzzes, replays counterexamples
   ├─ sea-vc         lowers the program (placement of objects at addresses,
   │                 memory widening, intrinsics, ...) and encodes it in SMT
   │
   └─ sea-bed        sea-opt --sea-apply-tracking --mlir-print-op-generic,
                     then a Lean term: the meaning of the program
```

sea-bed reads the program at the abstract level, before any lowering, in
MLIR's generic form. The one pass it asks for, `--sea-apply-tracking`,
replaces the markers `sea.tracking_on` and `sea.tracking_off` by a `tracked`
flag on the memory updates between them. `sea-run` stops on the markers too,
so the comparisons below give both tools the same file.

The reference is `sea-run` in its abstract mode, with its default options.
Each definition cites the code of sea-mlir at revision `e15adaa`, the code of
release v0.6.0, by file and line; the citation key is in the module
documentation of [`Monad.lean`](source/SeaBed/Shallow/Monad.lean.html) and
[`Ops.lean`](source/SeaBed/Shallow/Ops.lean.html). The
changes to `sea-run` in release v0.6.1 add warnings and concern keyed
memories, which sea-bed does not cover; they change no value and no outcome
of the fragment below.

## What is covered

The checker of the deep embedding, `checkProgram` in
[`Check.lean`](source/SeaBed/Deep/Check.lean.html#L368), decides what sea-bed
covers. It accepts a program only if every value has one of these types:

* `iN` for any `N ≥ 1`; `i1` is a Lean `Bool`, and `iN` for `N ≠ 1` is
  `BitVec N`;
* `f32`, `f16` and `bf16`, the bits of the float: `BitVec 32`,
  `BitVec 16` and `BitVec 16` (below, "Floats");
* `!sea.ptr<64>`, an abstract pointer;
* `!sea.mem<!sea.ptr<64>, i8>`, an exact byte memory: one byte per cell,
  without a layout;
* `!sea.mem<!sea.ptr<64>, iC, keyed>` for `C` a multiple of 8, a keyed
  memory: a `C`-bit cell at every byte address;
* `!sea.key<64>`, the key of a shadow cell, and `!sea.mem<!sea.key<64>,
  iC>` and `!sea.mem<!sea.key<64>, iC, keyed>`, the memories it indexes
  (`C` is at least 2: a memory of `i1` cells is refused).

A memory whose chain of versions starts at `sea.mem.const %v shadow` is a
shadow memory, of either index (below, "Memory"). Every op is one of the
following 84, besides the container `sea.program`:

:::table +header
*
  * Family
  * Ops
*
  * Control
  * `sea.br`, `sea.cond_br`, `sea.halt`, `sea.unreachable`
*
  * Loops
  * `sea.loop`, `sea.loop.next`, `sea.loop.exit`
*
  * Boxes
  * `sea.box.all`, `sea.box.set`, `sea.yield`
*
  * Checks and inputs
  * `sea.assume`, `sea.assert`, `sea.nondet`
*
  * Bit-vector arithmetic
  * `sea.const`, `sea.add`, `sea.sub`, `sea.mul`, `sea.udiv`, `sea.sdiv`, `sea.urem`, `sea.srem`, `sea.and`, `sea.or`, `sea.xor`, `sea.shl`, `sea.lshr`, `sea.ashr`, `sea.umin`, `sea.umax`, `sea.smin`, `sea.smax`
*
  * Comparison and selection
  * `sea.icmp`, `sea.select`
*
  * Casts and bit fields
  * `sea.zext`, `sea.sext`, `sea.trunc`, `sea.concat`, `sea.extract`
*
  * Intrinsics
  * `sea.bswap`, `sea.ctpop`, `sea.fshl`, `sea.fshr`
*
  * Overflow tests
  * `sea.uaddo`, `sea.saddo`, `sea.usubo`, `sea.ssubo`, `sea.umulo`, `sea.smulo`
*
  * Floats
  * `sea.bitcast`, and, uninterpreted, `sea.fp.add`, `sea.fp.sub`, `sea.fp.mul`, `sea.fp.fma`, `sea.fp.convert`, `sea.fp.from_si`, `sea.fp.from_ui`, `sea.fp.to_si`, `sea.fp.to_ui`, `sea.fp.cmp`, `sea.fp.class`
*
  * Pointers
  * `sea.ptr.null`, `sea.ptr.add`, `sea.ptr.index`, `sea.ptr.base`, `sea.ptr.cmp`, `sea.ptr.dereferenceable`, `sea.ptr.nondet`, `sea.ptr.to_int`, `sea.ptr.from_int`
*
  * Objects
  * `sea.alloca`, `sea.malloc`, `sea.global`, `sea.func_addr`
*
  * Memory
  * `sea.mem.nondet`, `sea.mem.const`, `sea.load`, `sea.store`, `sea.memset`, `sea.memmove`, `sea.memhavoc`, `sea.mem.fill`, `sea.mem.is_modified`, `sea.mem.reset_modified`, `sea.shadow.key`
:::

The checker also requires what the definitions rely on: no cycle of blocks
(a CFG loop; a `sea.loop` is not one), loop bodies that create no object
(`sea.alloca`, `sea.malloc`, `sea.ptr.nondet`, `sea.global`, `sea.segment`)
and do not end the run (`sea.halt`, `sea.unreachable`), boxes and box
bodies as `sea-mlir`'s verifier allows them (below), loop ops whose
values have the types of the loop's state and exits, loop summaries as
`sea-mlir`'s verifier allows them (below), no `ctx` attribute on a
site in a loop body or on an `alloca`, `malloc` or `ptr.nondet` (elsewhere a
`ctx` makes a site read at that context, as in `sea-run`), one site op per
site and context, an entry block without
arguments, loads and stores of whole bytes (of
whole cells, and of one cell in a keyed memory), integer cells only in the
memories other than the byte data memory, no modification tracking there,
shadow memories as `sea-mlir`'s verifier allows them (below), sizes,
lengths and indices of at most 64 bits, and operands and branch arguments of
the types each op expects.

## What is left out

The 19 ops of the dialect that sea-bed does not cover are:

:::table +header
*
  * Family
  * Ops
  * Why
*
  * Placed programs
  * `sea.addr.add`, `sea.addr.diff`, `sea.addr.cmp`, `sea.addr.to_int`, `sea.addr.from_int`, `sea.addr.to_bits`, `sea.addr.from_bits`, `sea.segment`
  * the deep embedding has no `!sea.addr` (a shallow model only: `AMem`) and does not place objects at addresses
*
  * Structs
  * `sea.struct.create`, `sea.struct.nondet`, `sea.struct.extract`, `sea.struct.insert`
  * no `!sea.struct`
*
  * Lifetime
  * `sea.free`
  * objects never die; there is no use after free
*
  * Arithmetic and pointers
  * `sea.abs`, `sea.sdivo`, `sea.nego`, `sea.ptr.diff`
  * not yet modelled
*
  * Tracking markers
  * `sea.tracking_on`, `sea.tracking_off`
  * removed by `--sea-apply-tracking` before sea-bed reads the program
:::

The print ops (`sea.print`, `sea.print.mem`, `sea.print.scope`,
`sea.print.end`) are accepted as no-ops: `sea-mlir` runs them without
effect on the state, the status, the nondet inputs or the run's location,
so the checker drops them once their operands are known values. Their
output is not compared with `sea-run`'s (a known gap in the conformance
harness, not semantics). Inside a `sea.loop` summary region they are
refused, as `sea-mlir` refuses them there. The attribute-level print
verifier rules of `sea-mlir` (a non-empty tag, weak versus strong
exclusivity, value names need types, format names, struct-leaf operands,
the operand shape of `sea.print.mem` and the match of its address and
memory, a hexdump needs `i8`, the operand type classes) are not checked
by sea-bed: `sea-mlir` rejects such files before any run, and sea-bed
drops the op.

Types are left out with them: `!sea.addr` (in the deep embedding), pointers and keys of other
widths, memories with a word layout (`aligned`, `unaligned`) or with other
indices, pointer-indexed exact memories of cells wider than a byte (which
`sea-mlir` does not admit either), and structs. The
`seaimp` dialect, which is lowered to `sea`, is not covered either.

Nothing outside the fragment is approximated. The checker reports every op
and type it does not cover, and the program then has no core form:

```lean
def Dialect.absText : String := r#""builtin.module"() ({
  "sea.program"() <{sym_name = "abs"}> ({
    %0 = "sea.nondet"() <{callee = "nd", site = 0 : i64}> : () -> i8
    %1 = "sea.abs"(%0) : (i8) -> i8
    "sea.halt"() : () -> ()
  }) : () -> ()
}) : () -> ()
"#
```
```lean (name := absProblems)
#eval match parsePrograms Dialect.absText with
  | .ok #[p] => (checkProgram p).problems
  | _ => #[]
```
```leanOutput absProblems
#["unsupported op sea.abs"]
```

Within the covered ops, sea-bed fixes the options of `sea-run` at their
defaults: memory errors stop the run (no `--defer-memory-errors`), address 0
is null (`--addr0-is-null`), and `sea.memhavoc` of the null pointer does
nothing (`--memhavoc-null=noop`, which sea-mlir names an open decision of
the semantics). It has no step limit: `sea-run` stops a run after
`--max-steps` steps with `status: step-limit`, a cut-off and not a verdict,
while sea-bed cuts each `sea.loop` after a loop fuel of iterations per entry,
and each `sea.box.all` after a loop fuel of indices (`sea-bed-run
--loop-fuel`, default 1,000,000, `sea-run`'s default step limit), as
`blocked`. An iteration or an index takes `sea-run` at least one step, so a
run that `sea-run` completes is not cut by sea-bed. A `sea.box.set` is not
cut: it writes at most 2^20 cells, `sea-run`'s limit.

# How to read a definition
%%%
tag := "sea-dialect-reading"
%%%

The meaning of a sea op is a function in the monad `Sea`, defined in
[`SeaBed/Shallow`](source/SeaBed/Shallow/Monad.lean.html). The chapter on
the shallow embedding describes the monad; three facts suffice here.

* A run reads an _oracle_, the values of its nondeterministic inputs, keyed
  as `sea-run`'s input files key them: by site, and for a memory by site,
  object and offset.
* A run keeps a table of the objects allocated so far, with their sizes.
  Memory is not part of this state: a `!sea.mem` is an ordinary Lean value,
  of type `Mem` (or `KMem c`, below), passed from op to op as the SSA value
  it is.
* A run that does not halt ends with an `Outcome`: `blocked`, `failed`,
  `memError`, `limit` or `stuck`.

An op that cannot fail and reads neither the oracle nor the table is a plain
Lean function: a bit-vector op is a `BitVec` function, a pointer op a
function on `Ptr`. The others are `Sea` computations.

The deep embedding decodes each op once into a constructor of `PureOp` (no
effect) or `EffOp` (an effect), and `PureOp.eval` and `EffOp.denote` apply
the function. The tables below name both: the constructor, which is what
the checker produces from the op's name and attributes, and the function,
which is the meaning.

Each definition's documentation cites the lines of `sea-run` it follows, as
`I:` (the interpreter, `lib/Interp/Interpreter.cpp`), `S:` (the pure-op
semantics, `lib/Dialect/Sea/Semantics.cpp`) or `O:` (the op definitions,
`include/sea/Dialect/Sea/SeaOps.td`), with the line numbers of revision
`e15adaa`.

# The ops, one family at a time
%%%
tag := "sea-dialect-map"
%%%

## Control flow

A block of a sea program is a function of its arguments. A branch passes
values to the target's arguments and continues there; there is no return.

:::table +header
*
  * sea op
  * Lean
  * Meaning
*
  * `sea.br`
  * [`Term.br`](source/SeaBed/Deep/Core.lean.html#L443), [`Prog.denoteBlocks`](source/SeaBed/Deep/Denote.lean.html#L80)
  * bind the target's arguments, continue with the target
*
  * `sea.cond_br`
  * [`Term.condBr`](source/SeaBed/Deep/Core.lean.html#L443)
  * as `br`, to one of two targets by an `i1`
*
  * `sea.halt`
  * [`Term.halt`](source/SeaBed/Deep/Core.lean.html#L443)
  * the run halts normally
*
  * `sea.unreachable`
  * [`Sea.unreachable`](source/SeaBed/Shallow/Ops.lean.html#L82)
  * `Sea.assume false`: the run is `blocked`, as `sea-run` reports it
:::

In the shallow embedding a branch is a tail call and `sea.cond_br` an `if`.
The deep embedding runs the blocks from block 0 with a fuel of one unit per
block, which a program without a cycle of blocks never exhausts.

A `sea.loop` ends its block: it runs its body, a region of blocks, from the
head with the state (the `iter` operands) and the inputs (the `ins`
operands) as the head's arguments, once per iteration. A body block ends in
`sea.loop.next`, the next state, or in `sea.loop.exit j`, which leaves the
loop to its exit successor `j` with values. Iteration `n` reads its nondet
sites and memory cells at the context `[n]` after the loop's own, so a site
in a nest of loops reads at `[i, j]`, as `sea-run` keys its inputs.

A loop may carry a summary after its body: an `inv` region, the invariant
over the state and the inputs, and for some exits `j` a `post j` region,
over the inputs, the initial state and the exit's values. Each is one block
of pure integer ops (no effect, no memory, pointer or struct value, no `nsw`
or `nuw`) that ends in `sea.yield` of an `i1`, and a `post` needs an `inv`.
The checker refuses any other summary, as `sea-mlir`'s verifier does, and
keeps an accepted one in the core (`LoopSum` in `Term.loop`). A run ignores
it, as `sea-run` does: the summary is a contract for the verifier's
`sea-summarize-loops`, which replaces the loop by it.

The summarized program reads at the summary entry `*` of a context, which no
iteration produces: a site op with `ctx [3, *]` reads at
[`[.iter 3, .summary]`](source/SeaBed/Shallow/Monad.lean.html), and an input
`9@[3,*]=5` gives it a value. Outside a loop such a site reads there like any
site with a `ctx`.

:::table +header
*
  * sea op
  * Lean
  * Meaning
*
  * `sea.loop`
  * [`Term.loop`](source/SeaBed/Deep/Core.lean.html), [`Sea.loop`](source/SeaBed/Shallow/Loop.lean.html)
  * run the body per iteration under `Sea.atCtx [.iter n]`, at most a loop fuel of iterations, then `blocked`; continue at the exit it takes
*
  * `sea.loop.next`
  * [`Term.next`](source/SeaBed/Deep/Core.lean.html), `LoopStep.next`
  * the next iteration, with these values as the state
*
  * `sea.loop.exit j`
  * [`Term.exit`](source/SeaBed/Deep/Core.lean.html), `LoopStep.exit`
  * leave the loop by exit `j`, with these values as its successor's arguments
:::

A `sea.box.all` is the conjunction of its body over a box of one or two
`i64` indices: dimension `d` ranges over `lo + step * t` for `t` below the
trip count, `0` if `ub ≤ lo` and `(ub - lo - 1) / step + 1` otherwise
(unsigned, the upper bound exclusive), and an empty box is `true`. As in
`sea-run`, the body runs at every index, row-major (the last dimension
fastest), with no short cut at a false index, so an error of the body at
any index ends the run. The checker refuses what `sea-mlir`'s verifier
refuses: other than one or two dimensions, a lower bound outside
`[0, 2^63)`, a step outside `[1, 2^63)`, body arguments other than one
`i64` per dimension, a body that does not end in `sea.yield` of an `i1`, and
in the body an op with a region, an op with effects (a site, an
assumption, an assertion, a store), an op that names an object, an op with
a memory result, and a load of a memory defined in the body. The body may
read the values and memories of the block around it. A box ends its block in
the core (`Term.box`), so that the run can cut it: the box runs at most a
loop fuel of indices, and a box that needs more ends the run `blocked` at the
first index beyond the fuel, after the indices before it.

:::table +header
*
  * sea op
  * Lean
  * Meaning
*
  * `sea.box.all`
  * [`Term.box`](source/SeaBed/Deep/Core.lean.html), [`Sea.boxAll1`, `Sea.boxAll2`](source/SeaBed/Shallow/Box.lean.html)
  * the conjunction of the body over the box, at most a loop fuel of indices, then `blocked`
*
  * `sea.yield %c`
  * `BoxBody.yield`, `SetBody.yield`
  * the body's value at an index or a cell
:::

A `sea.box.set` writes a body's values into a memory: from the address `p`,
every `2^a`-th cell (the stride, an attribute, 1 by default) up to `n` cells
(an `i64`, at most `2^(64-a)`) takes the body's value at its cell number, and
the other cells keep theirs. The body has one `i64` argument, may read the
values of the block around it, and holds only pure integer ops without
`nsw` or `nuw`; it yields a value of the memory's cell type. As in
`sea-run`, zero cells do nothing; a data memory checks the range of the
written cells (null, liveness, bounds); more than 2^20 cells, or offsets
beyond 2^63, end the run with a limit; a written cell holds no pointer. A
shadow memory gets no range check, and its keys do not wrap. The checker
also refuses, as `sea-mlir`'s verifier does, a word layout, a key-indexed
memory, a stride that is not a power of two, and a stride above 1 on an
exact data memory. The body is a Lean function of the cell number, which
the memory evaluates where it is read.

:::table +header
*
  * sea op
  * Lean
  * Meaning
*
  * `sea.box.set`
  * [`EffOp.boxSet`, `EffOp.kboxSet`](source/SeaBed/Deep/Core.lean.html), [`Sea.boxSet`, `Sea.kboxSet`](source/SeaBed/Shallow/BoxSet.lean.html)
  * the memory with the body's value at each written cell
:::

## Assumptions, assertions and inputs

:::table +header
*
  * sea op
  * Lean
  * Meaning
*
  * `sea.assume %c`
  * [`Sea.assume`](source/SeaBed/Shallow/Monad.lean.html#L264)
  * continue if `c`, else `blocked`
*
  * `sea.assert %c`
  * [`Sea.check`](source/SeaBed/Shallow/Monad.lean.html#L269)
  * continue if `c`, else `failed k`, `k` the number of the assertion
*
  * `sea.nondet [s] : iN`
  * [`Sea.nondet`](source/SeaBed/Shallow/Monad.lean.html#L259), [`Sea.nondetBool`](source/SeaBed/Shallow/Ops.lean.html#L77)
  * the oracle's value for site `s`
:::

{docstring SeaBed.Sea.assume}

{docstring SeaBed.Sea.check}

{docstring SeaBed.Sea.nondet}

`sea.assert` has no site in sea; sea-bed numbers the assertions of a program
in order, so that a failed run says which one failed. An assumption that
fails is not an error. The inputs of that run are inputs the program
excludes, and a proof of safety allows the run to end there.

## Bit-vector arithmetic

The arithmetic ops are Lean's own `BitVec` functions where Lean has one with
the meaning of sea, and short definitions in
[`Ops.lean`](source/SeaBed/Shallow/Ops.lean.html) where it does not. The
checker decodes the ops with two operands to `PureOp.bin k w`, where `k` is
a constructor of `BinK`, and the overflow tests to `PureOp.ovf k w`. Each
line below is checked by Lean when the manual is built: it states, by
definitional equality, which function the constructor denotes.

```lean
section
variable {w : Nat} (x y z : BitVec w)

-- sea.add, sea.sub, sea.mul: modulo 2^w
example : BinK.eval .add x y = x + y := rfl
example : BinK.eval .sub x y = x - y := rfl
example : BinK.eval .mul x y = x * y := rfl
-- sea.udiv, sea.sdiv, sea.urem, sea.srem: SMT-LIB's bvudiv, bvsdiv,
-- bvurem, bvsrem
example : BinK.eval .udiv x y = x.smtUDiv y := rfl
example : BinK.eval .sdiv x y = x.smtSDiv y := rfl
example : BinK.eval .urem x y = x % y := rfl
example : BinK.eval .srem x y = x.srem y := rfl
-- sea.and, sea.or, sea.xor
example : BinK.eval .and x y = x &&& y := rfl
example : BinK.eval .or x y = x ||| y := rfl
example : BinK.eval .xor x y = x ^^^ y := rfl
-- sea.shl, sea.lshr, sea.ashr: the amount is the second operand
example : BinK.eval .shl x y = x <<< y := rfl
example : BinK.eval .lshr x y = x >>> y := rfl
example : BinK.eval .ashr x y = x.sshiftRight' y := rfl
-- sea.umin, sea.umax, sea.smin, sea.smax
example : BinK.eval .umin x y = Bv.umin x y := rfl
example : BinK.eval .smax x y = Bv.smax x y := rfl
-- sea.uaddo, ..., sea.smulo: an i1, 1 iff the operation overflows
example : OvfK.eval .uadd x y = x.uaddOverflow y := rfl
example : OvfK.eval .ssub x y = x.ssubOverflow y := rfl
example : OvfK.eval .smul x y = x.smulOverflow y := rfl
-- sea.icmp: Pred.eval of the predicate
example : Sea.Pred.eval .ult x y = x.ult y := rfl
example : Sea.Pred.eval .sgt x y = y.slt x := rfl
-- sea.fshl, sea.fshr: the funnel shifts of LLVM
example : Bv.fshl x y z = ((x ++ y) <<< (z.toNat % w)).extractLsb' w w := rfl
end
```

Every one of these functions is total. sea, like SMT-LIB, gives division by
zero and over-long shifts a value, and Lean's `BitVec` gives the same one:

```lean
example : (7#8).smtUDiv 0#8 = 255#8 := by decide      -- x / 0 = all ones
example : (-7#8).smtSDiv 0#8 = 1#8 := by decide       -- negative x / 0 = 1
example : (7#8) % 0#8 = 7#8 := by decide              -- x % 0 = x
example : (-7#8).srem 0#8 = -7#8 := by decide         -- also signed
example : (1#8) <<< (8#8) = 0#8 := by decide          -- shift by ≥ w: 0
example : (128#8).sshiftRight' 9#8 = 255#8 := by decide  -- or the sign fill
example : (200#8) + 100#8 = 44#8 := by decide         -- wraps
example : Bv.fshl 0x12#8 0x34#8 4#8 = 0x23#8 := by decide
```

The other pure ops on integers:

:::table +header
*
  * sea op
  * Lean
  * Meaning
*
  * `sea.const v : iN`
  * `PureOp.const`
  * `v` as a `BitVec N`, or a `Bool` for `i1`
*
  * `sea.icmp pred`
  * `PureOp.icmp`, [`Sea.Pred.eval`](source/SeaBed/Shallow/Ops.lean.html#L113)
  * the predicate on the two operands, as an `i1`
*
  * `sea.select`
  * `PureOp.select`
  * `if c then a else b`, for integers, pointers and memories
*
  * `sea.zext`, `sea.sext`, `sea.trunc`
  * `BitVec.setWidth`, `BitVec.signExtend`, `BitVec.setWidth`
  * widen with zeros or with the sign; keep the low bits
*
  * `sea.concat %hi, %lo`
  * `hi ++ lo`
  * `hi` above `lo`
*
  * `sea.extract %x[low]`
  * `BitVec.extractLsb'`
  * the result's width of bits from bit `low`
*
  * `sea.bswap`, `sea.ctpop`
  * [`Bv.bswap`](source/SeaBed/Shallow/Ops.lean.html#L47), `BitVec.cpop`
  * bytes reversed; the number of 1 bits
*
  * `sea.fshl`, `sea.fshr`
  * [`Bv.fshl`](source/SeaBed/Shallow/Ops.lean.html#L54), [`Bv.fshr`](source/SeaBed/Shallow/Ops.lean.html#L61)
  * funnel shifts, the amount modulo the width
:::

An `i1` is a `Bool` in sea-bed, so the ops that sea allows on `i1` have a
Boolean form. The checker decodes `sea.add`, `sea.sub` and `sea.xor` on `i1`
to exclusive or, `sea.mul` and `sea.and` to conjunction, and `sea.or` to
disjunction, which is what the bit-vector ops compute on one bit:

{docstring SeaBed.Deep.BoolK}

These are reported as unsupported on `i1`: the shifts, divisions, minima and
maxima, the overflow tests, `sea.bswap`, `sea.fshl`, `sea.fshr`, and the
extensions `sea.zext` and `sea.sext` to it.

## Pointers

A pointer is an object and a 64-bit offset. It has no address, so pointer
arithmetic changes the offset and nothing else, and two pointers into
different objects never alias.

:::table +header
*
  * sea op
  * Lean
  * Meaning
*
  * `sea.ptr.null`
  * [`Ptr.null`](source/SeaBed/Shallow/Memory.lean.html#L68)
  * object `null`, offset 0
*
  * `sea.ptr.add %p, %k`
  * [`Ptr.add`](source/SeaBed/Shallow/Memory.lean.html#L72)
  * the offset plus `k`, modulo 2^64; never fails
*
  * `sea.ptr.index`
  * `PureOp.ptrIndex`, [`PureOp.eval`](source/SeaBed/Deep/Core.lean.html#L260)
  * `p + Σ sext(iₖ)·sₖ + c`, modulo 2^64; never fails
*
  * `sea.ptr.base`
  * `PureOp.ptrBase`
  * the same object at offset 0
*
  * `sea.ptr.cmp eq`, `ne`
  * `PureOp.ptrEq`, `PureOp.ptrNe`
  * equality of object and offset
*
  * `sea.ptr.cmp` ordered
  * [`Sea.ptrCmp`](source/SeaBed/Shallow/Ops.lean.html#L127)
  * offsets compared within one object; `limit` across objects
*
  * `sea.ptr.dereferenceable %p, %n`
  * [`Sea.ptrDeref`](source/SeaBed/Shallow/Ops.lean.html#L99)
  * `p` not null, and `n` bytes from `p` fit in its object
*
  * `sea.ptr.to_int`
  * [`Sea.ptrToInt`](source/SeaBed/Shallow/Ops.lean.html#L156)
  * 0 for null; `limit` for any other pointer
*
  * `sea.ptr.from_int`
  * [`Sea.ptrFromInt`](source/SeaBed/Shallow/Ops.lean.html#L161)
  * null for 0; `limit` for any other value
:::

{docstring SeaBed.Sea.ptrCmp}

{docstring SeaBed.Sea.ptrDeref}

The outcome `limit` marks a step that has no meaning before objects are
placed at addresses. An ordered comparison across objects, or the address of
a pointer, depends on where the objects are, and the abstract level does not
say. `sea-run` stops there with its `error` status, and sea-bed ends the run
with `limit`. A proof of safety must rule it out, as it rules out a memory
error.

## Objects

:::table +header
*
  * sea op
  * Lean
  * Meaning
*
  * `sea.alloca %n [s]`, `sea.malloc %n [s]`
  * [`Sea.alloca`](source/SeaBed/Shallow/Memory.lean.html#L205), [`Sea.malloc`](source/SeaBed/Shallow/Memory.lean.html#L208)
  * a new object of `n` bytes, the `k`-th of the site; offset 0; never fails, never null
*
  * `sea.global @g`
  * [`Sea.global`](source/SeaBed/Shallow/Ops.lean.html#L143)
  * the object `global.g`, made at the first execution, the same afterwards
*
  * `sea.func_addr @f`
  * [`Sea.funcAddr`](source/SeaBed/Shallow/Ops.lean.html#L147)
  * the object `func.f`, of size 0, one per name
*
  * `sea.ptr.nondet [s]`
  * [`Sea.ptrNondet`](source/SeaBed/Shallow/Ops.lean.html#L151)
  * a fresh object of size 0 at each execution; reads no input
:::

An object is named as `sea-run` names it, by kind, site and count
([`ObjId`](source/SeaBed/Shallow/Monad.lean.html#L80)), so that the keys of
the oracle are the keys of `sea-run`'s input files. The contents of an
object are not part of the allocation: they are whatever the memory value
holds at its cells.

## Memory

A memory is a value. Each update returns a new version and leaves the old
one as it was, and each read reads the version it is given.

:::table +header
*
  * sea op
  * Lean
  * Meaning
*
  * `sea.mem.nondet [s]`
  * [`Sea.memNondet`](source/SeaBed/Shallow/Memory.lean.html#L212)
  * a memory whose cells are the oracle's bytes for site `s`
*
  * `sea.load` of an integer
  * [`Sea.load`](source/SeaBed/Shallow/Memory.lean.html#L221)
  * check the cells, then read them, little-endian
*
  * `sea.load` of a pointer
  * [`Sea.loadPtr`](source/SeaBed/Shallow/Memory.lean.html#L246)
  * check 8 cells; they must hold one whole pointer, or zero bits for null
*
  * `sea.store` of an integer
  * [`Sea.store`](source/SeaBed/Shallow/Memory.lean.html#L229)
  * check the cells, then write them, little-endian
*
  * `sea.store` of a pointer
  * [`Sea.storePtr`](source/SeaBed/Shallow/Memory.lean.html#L237)
  * check 8 cells, then write the pointer's 8 pieces
*
  * `sea.memset`
  * [`Sea.memset`](source/SeaBed/Shallow/MemOps.lean.html#L113)
  * `len` cells hold the byte; length 0 does nothing
*
  * `sea.memmove`
  * [`Sea.memmove`](source/SeaBed/Shallow/MemOps.lean.html#L130)
  * copy `len` cells of the source version; overlap is harmless
*
  * `sea.memhavoc [s]`
  * [`Sea.memhavoc`](source/SeaBed/Shallow/MemOps.lean.html#L153)
  * `len` cells get the oracle's bytes for site `s`
*
  * `sea.mem.fill %m[%p], data`
  * [`Sea.memFill`](source/SeaBed/Shallow/MemFill.lean.html#L108)
  * cell `k` of the constant data at `p + k`, plain bits; the cells are checked as one range; more than 2^20 cells is `limit`
*
  * `sea.mem.is_modified`
  * [`Mem.isModified`](source/SeaBed/Shallow/MemOps.lean.html#L71)
  * whether a `tracked` update wrote the object, in this version
*
  * `sea.mem.reset_modified`
  * [`Mem.resetModified`](source/SeaBed/Shallow/MemOps.lean.html#L75)
  * forget that the object was written; never fails
:::

A `tracked` store, memset, memmove, memhavoc or fill also marks the object it
writes ([`Mem.track`](source/SeaBed/Shallow/MemOps.lean.html#L61)).

A pointer stored in memory has no bits, so a cell records which piece of
which pointer it holds. A pointer load succeeds when its 8 cells hold the 8
pieces of one pointer in order, or zero bits (the null pointer); anything
else is `limit`. An integer load of a cell that holds a piece of a non-null
pointer is `limit` as well.

`sea.mem.fill` writes data that the program text holds, a 1-D dense
integer attribute of the memory's cell type, as `sea-opt` prints it
(`dense<[1, 2, -1]> : tensor<3xi8>`, the splat `dense<0> :
tensor<4096xi8>`, and beyond 100 elements the hex form of the raw
little-endian storage, `dense<"0x0102FF"> : tensor<3xi8>`). It is a
memcpy from constant data, the form of an LLVM global initializer.
A fill of more than `2^20` cells is `limit` before any cell is checked,
as in `sea-run`, whose limit on the cells of the range ops applies to it.
`sea-run` checks its cells one by one, in order, and the first failing
cell stops the run; the definition checks them as one range, which
gives the same outcome for any number of cells below `2^64`
([`checkCells_eq_checkRange`](source/SeaBed/Shallow/MemFill.lean.html#L246)).

The range ops have the most cases, and the definitions list them in the
order `sea-run` meets them. Here is `sea.memhavoc`, unfolded; the equation is
checked by Lean:

```lean
example (site : Nat) (m : Mem) (p : Ptr) (len : BitVec 64) (tracked : Bool) :
    Sea.memhavoc site m p len tracked = (do
      let n := len.toNat
      if n = 0 then return m                -- length 0: nothing
      if p = Ptr.null then return m         -- null itself: nothing (an open point)
      if n > maxMemOpCells then throw .limit  -- more than 2^20 cells
      let t ← get
      Sea.liftCheck (checkCell t p)                   -- the first cell
      Sea.liftCheck (checkCell t (p.add (len - 1)))   -- the last cell
      let o ← read
      let m' := m.havoc p n (o.cell site)   -- the oracle's bytes for the site
      return if tracked then m'.track p else m') := rfl
```

Null plus a nonzero offset fails at the first cell with `memError null`.
`sea-run` checks only the first and the last cell of a havoc, and so does
the definition.

## Keyed, shadow and key-indexed memories

Every memory other than the byte data memory is a value of type
[`KMem c`](source/SeaBed/Shallow/KMem.lean.html#L91), with `c`-bit cells
keyed by object and offset, and its ops are those of
[`KMem.lean`](source/SeaBed/Shallow/KMem.lean.html#L239), after `sea-run`:

* *Keyed* (`!sea.mem<!sea.ptr<64>, iC, keyed>`): a cell at every byte
  address, independent of its neighbours, so a store at `p + 1` leaves the
  cell at `p` as it was. A load or store is one whole cell, `sea.memset`
  repeats its byte across each cell, and a range op of `n` bytes acts on
  the `n` cells from its start. The checks are those of the byte memory.
* *Shadow* (a chain from `sea.mem.const %v shadow`): no null, bounds or
  liveness check, and offsets that do not wrap: cell `j` of an access at
  `p` is offset `p.off + j` of `p`'s object in 65 bits. A shadow memory has
  the type of a data memory; sea-bed computes the role of each memory value
  as `sea-mlir` does (`markShadow` in
  [`Roles.lean`](source/SeaBed/Deep/Roles.lean.html#L1)) and refuses, with
  `sea-mlir`'s kinds, a chain that is shadow on one path and data on another
  (`shadow.mixed-chain`), a memmove between the two (`shadow.memmove-mixed`)
  and a pointer in a shadow cell (`shadow.pointer-cell`).
* *Key-indexed* (`!sea.mem<!sea.key<64>, iC>`): indexed by
  [`Key`](source/SeaBed/Shallow/KMem.lean.html#L80), the value of
  `sea.shadow.key %b, %o`, the pair of `b`'s object and the 65-bit offset
  `o`; `sea-run` prints it as `n * 2^65 + o`, `n` its number of the object.
  An offset that reaches `2^65` is `limit`. Inputs of such memories
  (`sea.mem.nondet`, `sea.memhavoc`) are refused: `sea-run` keys them by its
  object numbers. The base `b` must be the start of its object: a
  `sea.shadow.key` of a pointer with a non-zero offset is `limit` (sea-mlir's
  op contract), as in `sea-run`. A `sea.select` of a key or
  of a keyed, shadow or key-indexed memory is refused: it is not valid MLIR.

`sea.mem.fill` of these memories
([`Sea.kmemFill`](source/SeaBed/Shallow/MemFill.lean.html#L155)) writes
cell `k` of its data at cell `k` from its address, with the checks of the
memory's other accesses: those of the byte memory for a keyed data memory,
none for a shadow memory (whose cells past offset `2^64 - 1` do not wrap),
and the offset limit for a key.

The cells of a keyed data memory from `sea.mem.nondet`, and the cells
`sea.memhavoc` gives any memory other than a key-indexed one, are
the oracle's `wcellAt`, which an input file fills from the same lines as the
bytes of a byte memory. A shadow memory may hold cells of the null
object, which an input file names `null` (`2@null+0=5`), as `sea-run` does.

The one place where sea-bed and `sea-run` differ by design is a read of an
earlier version. `sea-run` executes each chain of memory versions in one
buffer, in place, so a load, a memmove source or an `is_modified` of an
earlier version sees the current contents; it warns when that happens (for a memmove source or an `is_modified` since
v0.6.1).
sea-bed reads the version it is given, as the verification conditions of
`sea-vc` do. The two agree unless the program reads a version after a later
store has overwritten the cells it reads. For the same reason sea-bed
accepts a memory update without the `inplace` attribute, which only
promises that the old memory is dead: the update makes a new memory from
the old one either way, and a later read of the old memory reads it as it
was. `sea-run` executes memory in place only and refuses such an update.

## Floats

sea-bed does not reason about floating-point values. A value of a float
type is the bits of its IEEE encoding, a bit-vector of the format's width,
and the format is erased when the program is read (the `sea.fp` ops keep
it). Moves are moves of bits: a float `sea.const` is the bits of its
literal (a decimal rounded to nearest, ties to even, as MLIR does, or a hex
pattern, NaN payloads included), and `sea.nondet`, `sea.select`, block
arguments and loop states carry the bits unchanged. `sea.bitcast` between a
float and the integer of its width is the identity on bits; memory holds a
float only through such a cast, as in `sea-mlir`.

The `sea.fp` ops are not given a meaning. Their values are an
*interpretation*,
[`FPInterp`](source/SeaBed/Shallow/Float.lean.html#L182): one total
function per op shape, indexed by the format, the rounding mode, the
predicate or class mask, and the module's FP environment. The
interpretation is a field of the oracle,
[`Oracle.fp`](source/SeaBed/Shallow/Monad.lean.html#L259), and an op reads
it as an input is read
([`FpOp.eval`](source/SeaBed/Deep/Core.lean.html#L454)). sea-bed's
theorems about runs quantify over every oracle, so each holds for every
interpretation, IEEE's among them; none assumes a property of
floating-point arithmetic, and there is no Lean `axiom` about it. A
relation between two programs (refinement, and the agreement of oracles
it is built on) keeps the interpretation: it relates their runs under the
same one. Statements that only say that some oracle makes a program fail,
or that none does (`Sea.FailsAt`, `Sea.Safe`), let the interpretation
vary; their per-interpretation forms are `Sea.FailsAtUnder` and
`Sea.SafeUnder`.

A theorem that needs such a property states it as a hypothesis: a
predicate on `o.fp`, for instance that a small integer converts to a float
and back exactly. A later axiomatization is a set of such predicates,
assumed where they are used, so that every theorem says which facts about
floating point it rests on.

The `sea.fp` ops are pure in `sea-mlir`; in sea-bed they are effect ops,
like the inputs, because their value comes from the oracle. They need the
module's `sea.fp_env`, and sea-bed supports the one environment
`sea-mlir` does (`nan = "canonical"`, `denormal = "ieee"`,
`fp_to_int = "saturate"`). A `sea.fp` op in a module without it is
refused (`fp.env-missing`), as `sea-mlir`'s verifier refuses it:

```lean
def Dialect.fpText (env : String) : String :=
  "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"fp\"}> ({
    %0 = \"sea.const\"() <{value = 1.500000e+00 : f32}> : () -> f32
    %1 = \"sea.fp.add\"(%0, %0) <{roundingmode = 0 : i32}> : (f32, f32) -> f32
    \"sea.halt\"() : () -> ()
  }) : () -> ()
})" ++ env ++ " : () -> ()
"

def Dialect.fpEnv : String :=
  " {sea.fp_env = {denormal = \"ieee\", fp_to_int = \"saturate\"," ++
  " nan = \"canonical\"}}"
```
```lean (name := fpProblems)
#eval match parsePrograms (Dialect.fpText "") with
  | .ok #[p] => (checkProgram p).problems
  | _ => #[]
```
```leanOutput fpProblems
#["sea.fp.add in a module without a valid sea.fp_env (fp.env-missing)"]
```

With the environment, the checker accepts the program, and the runner's
scan finds its `sea.fp` op:

```lean (name := fpOps)
#eval match parsePrograms (Dialect.fpText Dialect.fpEnv) with
  | .ok #[p] => (checkProgram p).prog.map Prog.fpOpNames
  | _ => none
```
```leanOutput fpOps
some ["sea.fp.add"]
```

`sea-bed-run` runs programs that only move float bits, and refuses one
with a `sea.fp` op (`run: unsupported`): it would have to pick an
interpretation, and its values would not be `sea-run`'s. The deep VC
generator `sea_deep_vcgen` steps `sea.bitcast`, and `sea_deep_file`
refuses a program with a `sea.fp` op, as do the certificates and
`sea-bed-gen`.

Current limitations:

* The formats are `f32`, `f16` and `bf16`. A program with `f64` or any
  other float type is refused by the checker, as any unsupported type is.
* There are no facts about floating point yet. Nothing about the value
  of a `sea.fp` op can be proved, only what holds for every
  interpretation. A theorem that needs a fact must assume it about
  `o.fp`.
* The symbolic VC generator has no rules for the `sea.fp` ops, not even
  opaque ones, so a program with one gets no symbolic proof
  (`sea_deep_file`). Proofs about such a program go through the theorems
  about runs, such as the deep loop invariants.
* A `sea.loop` summary and a `sea.box.set` body may not contain a
  `sea.fp` op, because sea-bed reads their ops as pure. A `sea.box.all`
  body may.
* `sea-bed-run`, the certificates and `sea-bed-gen` (also `--passive`)
  refuse a program with a `sea.fp` op.
* Only one `sea.fp_env` is supported: `nan = "canonical"`,
  `denormal = "ieee"`, `fp_to_int = "saturate"`.

# Undefined behavior, flags and guards
%%%
tag := "sea-dialect-ub"
%%%

LLVM, from which many sea programs come, has undefined behavior and poison
values. sea has neither: every op is total, as the dialect reference says.
What LLVM leaves undefined reaches sea in one of three forms, and sea-bed
treats each as sea does.

*A value.* Division by zero and over-long shifts have the SMT-LIB values
shown above. There is nothing to check and nothing to guard.

*A promise.* The flags `nsw` and `nuw` of `sea.add`, `sea.sub`, `sea.mul`
and `sea.shl`, the flags `inbounds`, `nusw` and `nuw` of `sea.ptr.index`,
and the `align` of an access are promises of the front end. No value depends
on them: `sea-run` computes the wrapped value and warns when a broken
promise matters, and passes can turn the promises into explicit checks:
`sea-wrap-flags` for `nsw` and `nuw`, `sea-check-ptr-index` for the flags of
`sea.ptr.index`, `sea-check-align` for `align`. sea-bed drops the flags when
it decodes an op. The checker produces the same core program with or without them:

```lean
def Dialect.addText (flags : String) : String :=
  "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"wrap\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"nd\", site = 0 : i64}> : () -> i8
    %1 = \"sea.add\"(%0, %0)" ++ flags ++ " : (i8, i8) -> i8
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()
"

#guard (Examples.Deep.checked (Dialect.addText "")).isSome
#guard Examples.Deep.checked (Dialect.addText "") ==
  Examples.Deep.checked (Dialect.addText " <{nsw, nuw}>")
```

*A check.* What would be undefined at an access, such as a load out of
bounds or through null, is a check that is part of the op. sea-bed does not
assume the check passes. It makes the failure an outcome of the run, and a
proof of safety must show that no oracle reaches it.

The outcomes, and the ops that produce them:

:::table +header
*
  * Outcome
  * `sea-run` status
  * Produced by
*
  * `blocked`
  * `assume-blocked`
  * `sea.assume` of 0, `sea.unreachable`
*
  * `failed k`
  * `assert-failed`
  * `sea.assert` of 0
*
  * `memError null`
  * `error`, memory safety
  * an access through null or null plus an offset: load, store, `mem.fill`, `memset` and `memmove` of nonzero length, `memhavoc` at null plus a nonzero offset
*
  * `memError oob`
  * `error`, memory safety
  * an access with a cell outside `[0, size)` of its object, by the same ops
*
  * `limit`
  * `error`, limit
  * ordered `sea.ptr.cmp` across objects, `sea.ptr.to_int` of a non-null pointer, `sea.ptr.from_int` of a nonzero value, a load of a pointer cell as an integer or of cells that are not one pointer, a range op of more than 2^20 cells
*
  * `stuck`
  * none
  * nothing in a checked program; see below
:::

A short run of each kind of op that ends early:

```lean (name := ends)
def Dialect.toInt : Sea (BitVec 64) := do
  let p ← Sea.alloca 8 1
  Sea.ptrToInt p

def Dialect.across : Sea Bool := do
  let p ← Sea.alloca 8 1
  let q ← Sea.alloca 8 2
  Sea.ptrCmp .ult p q

def Dialect.nullStore : Sea Mem := do
  let m ← Sea.memNondet 0
  Sea.store 1 m Ptr.null 0

#eval [Dialect.toInt.status Oracle.zero, Dialect.across.status Oracle.zero,
  Dialect.nullStore.status Oracle.zero]
```
```leanOutput ends
["SeaBed.Outcome.limit", "SeaBed.Outcome.limit", "SeaBed.Outcome.memError (SeaBed.MemErrorKind.null)"]
```

Two words in sea-bed sound like LLVM's and mean something else.

*`poison`* is a constructor of `Val`, the value of an SSA slot that nothing
has written. The deep embedding reads it only if the checker let through a
program that uses a value before its definition, and the run is then
`stuck`. `stuck` is an outcome that `sea-run` cannot reach. It exists so
that a bug of the checker shows up as a visible outcome, not as a value of
some type, and it counts as a violation.

*Guards* are the checks of the previous paragraphs, taken apart from the
values. The chapter on the passive form splits each op that can fail into
its guard, an `Except Outcome Unit` that fails exactly when the op fails,
and a total value. For a reader of sea the split is a second view of the
same definitions: the guard of an op is the list of its failure cases, in
the order `sea-run` checks them, written as one definition per op in
[`Guards.lean`](source/SeaBed/Shallow/Guards.lean.html).

# One op, two readings
%%%
tag := "sea-dialect-contrast"
%%%

How does a reader learn what `sea.load` returns and when it fails?

In `sea-run` the answer is the load case of `Interpreter::execMem`, about 90
lines (lines 1453 to 1541 of `lib/Interp/Interpreter.cpp`), with the access
check in `Interpreter::key`. The case does several things in turn. It checks
the `align` promise and the promises of the `sea.ptr.index` that made the
address. It looks up the in-place buffer of the memory and warns if the load
reads an earlier version. It computes one key per cell, which checks for
null, liveness and bounds, and on failure either stops or, under
`--defer-memory-errors`, defines a substitute value and continues. It reads
the cells, carries the marks of broken promises from the cells to the
result, and then decodes the cells: as a pointer, with the rule for zero
bits under `--addr0-is-null`, or as an integer, with the cell width of the
memory's layout and the provenance of the bits. All of this is needed by an
interpreter that fuzzes, replays counterexamples, reports warnings and runs
placed programs. The meaning of a load is in there, but a reader has to
separate it from the rest.

In sea-bed the answer is one definition. The equation below is checked by
Lean; it is the definition, unfolded:

```lean
example (n : Nat) (m : Mem) (p : Ptr) :
    Sea.load n m p = fun _ t =>
      match checkCells t p n with
      | .ok () => if m.bitsOnly p n then .ok (m.readBytes p n, t) else .error .limit
      | .error e => .error e := rfl
```

Check the `n` cells against the object table, then refuse cells that hold
pointer pieces, then read the bytes. The Lean side is short: besides
`Sea.load` it is `checkCells`, `Mem.bitsOnly` and `Mem.readBytes`, a few dozen
lines of `Memory.lean`, and the rest is arguments and cases. Several things
are easier to see here.

* The memory is an argument. That a load reads the version it is given is
  in the signature, not in a warning.
* The failure cases and their order are explicit: `checkCells` visits the
  cells in order and stops at the first that is null, unknown or out of
  bounds; the pointer pieces are looked at only after all cells pass, as in
  `sea-run`.
* Options are absent, because sea-bed fixes them, and so are warnings,
  because they change no outcome.
* The definition is a term that proofs use. The read-over-write rules of the
  chapter on the shallow embedding are theorems about `Mem.readBytes` and
  `Mem.writeBytes`, and they are what a proof about a load relies on.

The ordered `sea.ptr.cmp` is a smaller case. The dialect reference says that
before placement the interpreter orders pointers into one object by offset,
read as signed. The Lean says exactly how, in one line: both offsets are
added to a notional base of 2^62 and compared by the predicate, so that
signed and unsigned predicates agree for offsets in `[-2^62, 2^62)`.

```lean
example (pred : Sea.Pred) (a b : Ptr) :
    Sea.ptrCmp pred a b = fun _ t =>
      let base : BitVec 64 := 1 <<< 62
      if a.obj = b.obj then .ok (pred.eval (base + a.off) (base + b.off), t)
      else .error .limit := rfl
```

The comparison is not all in favor of the Lean. For the pure bit-vector ops,
sea-mlir's `Semantics.cpp` is already a short, direct definition (`bvUDiv`
is four lines), shared by the interpreter and the constant folder; the Lean
adds a form that proofs can use, not clarity. The Lean definitions were
written by reading `sea-run`, so they are a second statement of its meaning,
not an independent one; where the two could differ, the tests below decide.
And sea-bed covers less: `sea-run` also runs placed programs, word and keyed
layouts, structs and `sea.free`.

# How far to trust the map
%%%
tag := "sea-dialect-conformance"
%%%

No proof connects sea-bed to `sea-run`; the connection is tested, in two
ways.

*Every decoded op, against recorded traces.*
[`SeaBed/Tests/DeepOps.lean`](source/SeaBed/Tests/DeepOps.lean.html) has
five small programs that together use every op the checker decodes, in each
of its forms, and every way a run ends. For each program, the value trace of
sea-bed's evaluator on the all-zero oracle and on an input file must equal
the trace that `sea-run --trace` printed on the same text and inputs: every
integer and pointer value, the place where the run ended, and its status.
The traces are copied into the file, so `lake build` checks them without
sea-mlir. The module documentation lists the few cases the programs do not
exercise.

*Benchmark programs, against `sea-run` itself.* The script
[`bench/conform/run.py`](source/bench/conform/run.py.html) runs whole
benchmark families through both. For each program it runs `sea-run` and
sea-bed on the all-zero oracle and on the inputs of a `sea-run` fuzzing
corpus. With `--reach` it adds inputs that `sea-vc` and a solver find for
the checks the fuzzer missed, kept only when `sea-run` confirms that they
reach their check. With `--values` it compares value traces, not only final
statuses. Runs in which `sea-run` warns of a read of an earlier memory
version are counted apart, since the two semantics may differ there by
design. The chapter on the deep embedding describes the script in more
detail.

So the map is as good as the runs behind it. An op's meaning is confirmed on
the values those runs gave it, and a case that no run reached, such as an
unusual width or a rare failure order, rests on a reading of the code. The
documentation of each definition cites the lines it was read from, so a
reader can check it the same way.

The sea-mlir documentation is at
[seahorn.github.io/sea-mlir](https://seahorn.github.io/sea-mlir/); the
dialect reference, with every op's syntax, attributes and verifier rules, is
[reference/dialect](https://seahorn.github.io/sea-mlir/reference/dialect/),
and the interpreter's options are in the
[command-line reference](https://seahorn.github.io/sea-mlir/reference/cli/).
