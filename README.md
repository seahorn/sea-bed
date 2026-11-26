# sea-bed

Lean semantics for the `sea` MLIR dialect of
[sea-mlir](https://github.com/seahorn/sea-mlir).

- **Shallow embedding** (`SeaBed/Shallow`): each sea program is readable
  `do` code in a small monad (nondeterminism, `assume`, `assert`, memory).
  It runs, so it can be compared with the reference interpreter `sea-run`,
  and Lean's `vcgen` tactic generates its verification conditions.
- **Deep embedding** (`SeaBed/Deep`): an AST of imported sea programs and a
  denotation into the shallow embedding.

The reference semantics is that of `sea-run`, with one exception: memory is
version-indexed (a load reads the version it is given, as in sea-vc); sea-run
reads the current contents and agrees when no earlier version is read after a
clobber. Programs are abstract:
pointers are (object, offset) pairs, and memory-safety violations are
outcomes, not assumptions.

Status: experimental.

## What exists so far

- `SeaBed/Shallow/Monad.lean`: the monad
  `Sea := ReaderT Oracle (StateT ObjTable (Except Outcome))`.
  Outcomes are `blocked`, `failed site` (an assert), `memError kind` (`null`,
  `oob` so far) and `stuck`. The oracle gives the value of each nondet site
  and each cell of a `sea.mem.nondet` memory, keyed as sea-run's `--input`.
  The ops `nondet`, `assume` and `check` (`sea.assert`) come with `@[spec]`
  triples for `vcgen`. `Sea.Safe p` is the safety triple, and
  `Sea.benign_of_safe` shows that a safe program never ends in anything but
  a halt or `blocked`.
- `SeaBed/Shallow/Memory.lean`: abstract pointers (object, offset); `alloca`,
  `malloc`, `ptr.add`, `ptr.null`; exact byte memories
  `!sea.mem<!sea.ptr<64>, i8>` as values, read at the version given; `load`
  and `store` of `n` bytes, little-endian, with sea-run's null and bounds
  checks. Read-over-write lemmas: a read inside a write (any widths), a read
  of another object, a read of a disjoint range. `@[spec]` triples for every
  monadic op.
- `SeaBed/Shallow/Blocks.lean`: programs with branches. Each block is a
  function and a branch is a tail call. Every join block (a block with
  several predecessors) gets a contract, `Sea.SafeFrom pre (join args)`,
  proved once and used by `vcgen` at every branch into the join, so the
  verification conditions grow linearly in the number of blocks instead of
  in the number of paths. The default precondition is the join's own
  leading asserts and assumes, so a generator can emit contracts without
  invariants; a stronger precondition can replace it. The module docstring
  gives the exact pattern a generator emits.
- `SeaBed/Examples/StoreLoad.lean`: two programs (an i64 and i32 store with an
  i64 load back; an i32 store with an i8 load from inside it), each run with
  `#eval` and proved safe with `vcgen`, plus buggy variants proved unsafe.
- `SeaBed/Examples/Join.lean`: a join reached from two blocks with different
  arguments, with the default contract, with the weakest precondition as
  the contract, and a variant that needs a stronger contract.
- `SeaBed/Examples/Diamonds.lean`: chains of `k` = 4, 8, 12 and 16
  diamonds, proved with `3k` verification conditions; inlining every block
  gives `2^(k+1) - 2`.
- `SeaBed/Bench/Arith` and `bench/arith`: 21 benchmark programs on wide
  multiplication and division, each as sea MLIR and as a shallow Lean
  program, with ground truth, counterexamples for the false ones, and a
  baseline script (sea-vc, z3 intblast, `bv_decide`); see
  `bench/arith/README.md`.

Not yet: `sea.free`, the other memory ops, loops, pointers stored in memory,
word layouts, placement, the parser and the deep embedding.

## Build

```sh
lake build
```

Lean 4.35, no dependencies.
