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

- `SeaBed/Shallow/Memory.lean` also stores pointers: a cell holds its bits
  and, for a stored pointer, which piece of which pointer
  (`Sea.storePtr`, `Sea.loadPtr`), with sea-run's rules for loading
  pointers and integers from such cells.
- `SeaBed/Shallow/Ops.lean` and `SeaBed/Shallow/MemOps.lean`: the other
  ops the vcc, stellar and firedancer benchmarks use:
  `ptr.dereferenceable`, ordered `ptr.cmp`, `global`, `func_addr`,
  `ptr.nondet`, `ptr.to_int`, `ptr.from_int`, `umin`/`umax`, `bswap`,
  the funnel shifts `fshl`/`fshr`; `memset`, `memmove`, `memhavoc`, and
  modification tracking (`tracked`, `mem.is_modified`,
  `mem.reset_modified`).
- `SeaBed/Deep`: a parser of MLIR's generic form into a small generic AST
  (`Syntax.lean`, `Parse.lean`), and the generator `sea-bed-gen`
  (`Gen.lean`, `SeaBedGen.lean`), which writes a sea program as a shallow
  Lean file in the style of the examples: one `def` per block, the
  contract of each join stated with its default precondition (not
  proved), and an `#eval` on the all-zero oracle.
- `SeaBed/Deep/Trace.lean`: value traces in the format of `sea-run
  --trace`. `sea-bed-gen --trace` writes the program in the trace monad
  `SeaTr` (`Sea` with a log that survives an early end), logs every
  integer and pointer value where it is defined, with the location
  sea-run gives it, and prints the trace, the status and the end
  location of each run. `Sea` and its proofs are unchanged; files
  generated without `--trace` are as before.
- `bench/conform/run.py`: generates, elaborates and runs every program of
  a benchmark family and compares the outcome with sea-run's, on the
  all-zero oracle and on the inputs of a sea-run fuzzing corpus. By
  default the comparison is by end status only, which is not evidence
  that computed values agree: most fuzz runs end assume-blocked. With
  `--values` it compares the value traces of the two runs, then the end
  location and the status, and reports the first divergence. A value
  mismatch makes the program `mismatch`; the exit code is 1 when any
  unflagged program or run mismatches. Flagged runs (memory versions,
  where the two may differ by design) are counted but do not fail it.
  The exit code is 3 when a program fails to parse or elaborate or a tool
  errors; unsupported programs and elaboration timeouts are reported
  only. The default `--timeout` is 2400 s: the largest programs need
  about 25 minutes and 30 GB each, so run them with `--jobs 1`.

Not yet: `sea.free`, loops, word layouts, placement, structs, proofs of
generated programs, and the denotation of the deep AST.

## Build

```sh
lake build
lake build sea-bed-gen
```

## Generating and checking programs

```sh
sea-opt --sea-apply-tracking --mlir-print-op-generic prog.mlir -o prog.generic.mlir
.lake/build/bin/sea-bed-gen prog.generic.mlir Prog.lean
lake env lean Prog.lean        # prints `status: ...` on the all-zero oracle

SEA_BIN=<dir with sea-opt and sea-run> bench/conform/run.py <family-dir> --fuzz 3000
SEA_BIN=<dir with sea-opt and sea-run> bench/conform/run.py <family-dir> --fuzz 3000 --values
```

`sea-bed-gen --trace prog.generic.mlir Prog.lean` writes the traced
program; `lake env lean Prog.lean` then prints `value: <line>:<col> =
<value>` lines, `status:` and `at:` for each run, comparable with
`sea-run --trace --missing=zero prog.generic.mlir`.

`sea-bed-gen --split N` writes a block of more than `N` statements as a
chain of defs of at most `N` statements each. Lean's time on one long
`do` block grows faster than its length: a block of 10000 ops takes
minutes and gigabytes, the same block in parts of 250 well under a
minute. The default is no split; `run.py` passes `--split 250`.

`sea-bed-gen --tail-closure` makes each def that ends in a branch (or in
the call of its next part) build that call first, as a closure
`let k := Sea.cont fun <values> => <branch>`, and end with `k <values>`.
`Sea.cont` is the identity, so the program is the same. It is for Lean's
compiler, which turns each statement of a `do` block into a closure of
the values still needed after it: a block that passes hundreds of values
on to its successor (the unrolled array loops of a benchmark family)
captured all of them at every statement, and compiling cost minutes.
With the call built first, they are captured once, by `k`. The
default is off; `run.py` passes it (`--no-tail-closure` to leave it
out).

Lean 4.35, no dependencies.
