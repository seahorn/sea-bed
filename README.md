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

- `SeaBed/Deep/Core.lean`, `Check.lean`, `Denote.lean`: the denotation
  of an imported program in the shallow embedding, and the compiled
  evaluator `sea-bed-run` (`SeaBedRun.lean`), which `bench/conform/run.py
  --engine deep` uses instead of generating and elaborating Lean. See
  "The deep embedding" below.
- `SeaBed/Examples/Deep.lean`: two imported programs whose denotation is
  proved equal to the generated shallow program, and to the hand-written
  example, and so proved safe.
- `SeaBed/Shallow/Guards.lean`, `SeaBed/Deep/Passive.lean`,
  `SeaBed/Deep/PassiveSound.lean`: the passive form of a core program
  (`passivize`), its run, and the proof that it has the program's outcome
  (`passivize_sound`); see "The passive form" below.
- `SeaBed/Tests/DeepOps.lean`: five small programs that use every op the
  checker decodes; for each, the denotation is proved equal to the
  generated program, and the evaluator's value traces are checked
  against `sea-run --trace`.

Not yet: `sea.free`, loops, word layouts, placement, structs, and proofs
of generated programs beyond the examples.

## The deep embedding

A program goes from text to meaning in three steps:

1. `SeaBed.Deep.Parse` reads MLIR's generic form into the syntax
   (`Syntax.lean`): values and blocks by name, ops by name with their
   attributes.
2. `SeaBed.Deep.Check` resolves it into the core (`Core.lean`): every SSA
   value gets a slot number, every block an index, and every op is
   decoded once into a constructor of `PureOp` or `EffOp` with its
   widths, sites and predicate. It reports the problems the generator
   reports, and checks the types of operands, results and branch
   arguments, which the Lean elaborator checks on the generated file.
3. `Prog.denote : Prog → Sea Unit` (`Denote.lean`) is the meaning:
   every op is the shallow op the generator writes for it, applied the
   same way, and `Program.denote` composes the three steps.

The choices, and why:

- **Values are dynamically typed.** The environment is an array of
  `Val`, a sum of the shallow types (`Bool` for `i1`, `BitVec w`, `Ptr`,
  `Mem`) and `poison`, the value of a slot nothing has written. The
  checker checks the types the denotation relies on: the kind and width
  of every operand and result of an op, the number and types of the
  values a branch passes, the `i1` condition of `sea.cond_br`, that
  every successor is a block, and that every use of a value follows its
  definition in its block or is dominated by it. The denotation still
  tests the kind of each operand; a wrong kind, a `poison` operand or a
  branch to a block that does not exist ends the run as `stuck`, which
  sea-run cannot reach and a comparison reports. For a checked program
  that is a checker bug. An intrinsically typed core would make those
  tests disappear, but its typed contexts would have to be built and
  indexed at run time, for programs with hundreds of thousands of
  values.
- **Blocks recurse on fuel.** The checker rejects loops, so a run visits
  at most as many blocks as the program has; the block function
  recurses structurally on that number, and running out is `stuck`. The
  values a block uses from blocks that dominate it are in the
  environment, where the generator passes them as parameters.
- **The denotation unfolds to the generated program.** It is written in
  continuation style: each op with an effect is bound directly to the
  rest of the program (`EffOp.denote`), each branch is an `if` on the
  condition, and each constant has the value of the literal the
  generator writes. A bind of a bind, or a `match` on a computed `Val`,
  would be the same program only up to the monad laws; in this form the
  equation `core.denote = bb0`, with `bb0` the generated program, holds
  by definition. The kernel checks it (`kernel_rfl`,
  `SeaBed/Deep/KernelRfl.lean`); the elaborator's `rfl` runs out of time
  on the same goal.
- **The evaluator is a second definition, proved equal.** Compiled, the
  continuation-style denotation nests one closure call per op and grows
  the stack with the length of a run. `Prog.run` is the same run written
  as loops (oracle and object table as arguments, bind unfolded by hand,
  every recursive call a tail call), and `Prog.run_eq_denote` proves
  `p.run = p.denote` for every program. `Prog.runTr : SeaTr Unit` is the
  run with the value trace of `sea-bed-gen --trace`, and
  `Prog.runTr_fst` proves that its outcome is the denotation's. That
  its log equals the log of the generated trace program is tested
  (below), not proved.
- **Memory stays golden.** The evaluator runs the shallow `Mem`, a chain
  of closures in which a load walks the stores before it. On the
  largest program of the benchmarks (270,000 ops) `sea-bed-run --trace`
  takes 8.5 s and 260 MB (2.2 s of it parsing); `sea-run --trace` takes
  4.0 s and 240 MB, and the generated path took 1401 s and 30 GB to
  elaborate and 45 s to run.
  A faster memory is not needed now. If it is, it would be a second
  implementation `FastMem` with an abstraction `toMem : FastMem → Mem`
  and one lemma per op saying that the op commutes with `toMem`, and an
  evaluator over `FastMem` proved equal to `Prog.run` through `toMem`;
  `Mem` and the shallow ops stay the definition.

Proofs about a program are about its core, written as a Lean literal:
the parser is a `partial def`, and so is the generator's `postorder`,
which the checker calls, so the kernel unfolds neither, and
`Program.denote` (parse, check, denote) cannot be unfolded in a proof.
The link from the text to the core is the compiled parser and checker,
run by a `#guard` (`SeaBed/Examples/Deep.lean`,
`SeaBed/Tests/DeepOps.lean`).

`core.denote = bb0 := by kernel_rfl` is for small programs. The kernel
unfolds the whole program, and its cost grows faster than the program:
straight-line programs of 100, 400 and 1,600 ops took 2.9 s and 1.6 GB,
25.7 s and 4.6 GB, and more than 140 s and 23 GB (stopped). The kernel
can also fail on a small program: one of 24 ops in nine blocks whose
last op was an ordered `sea.ptr.cmp` of a pointer with itself ran into
the kernel's deterministic timeout after two minutes (without that op
the check takes about a second; why is not known), and that op is left
out of `SeaBed/Tests/DeepOps.lean`. The equation is about what the two
programs do: a value that nothing uses is dropped on both sides, so it
says nothing about the op that computes it (the programs of
`SeaBed/Tests/DeepOps.lean` use every value for that reason). How to
prove `core.denote = bb0`, or the safety of the denotation, for the
large benchmark programs is open.

### The passive form

`SeaBed/Deep/Passive.lean` gives a second form of a core program, meant
as the input of a fast elaborator: in each block, every op is first a
total **let** (in program order), then the block's **checks** decide how
it ends (the first that fails, in program order), then the terminator.

- **Guards and values** (`SeaBed/Shallow/Guards.lean`). Each shallow op
  that can fail is a guard, an `Except Outcome Unit` of the object table
  at the op and its operands, with the op's failures in the op's order
  (a load: the cells' checks, then pointer pieces; a memset, memmove or
  memhavoc: nothing for length 0, `limit` before the ranges, the source
  before the destination), and a total value built from the shallow
  functions (`Mem.readBytes`, `Mem.writeBytes`, `Mem.fill`, ...). One
  lemma per op says that the op is its guard followed by its value,
  e.g. `Sea.load n m p o t = (Guard.load t m p n).map fun _ =>
  (m.readBytes p n, t)`; `EffOp.eval_eq_guard` says the same of every
  op of the core at once, operand decoding included.
- **The table is a value.** A block starts with its entry table; each
  op that adds an object (`alloca`, `malloc`, `ptr.nondet`, `global`,
  `func_addr`) makes the next one, and each check reads the table at
  its op.
- **`stuck` is a check.** An operand of the wrong kind, a `poison`
  operand, and an object that is not in the table are part of the op's
  check, in program order, so the passive form needs no typing
  hypothesis.
- **Renaming.** Every let writes a fresh slot, and the last write of a
  slot is copied back at the block's end, so that a check reads the
  value its op read even in a program the checker rejects (a read
  before the write, a slot written twice).
- **Modes.** `PassiveProg.outcome` is sea-run's semantics;
  `outcomeIn .assume` turns a guard's memory-safety error into
  `blocked` (`limit` and `stuck` stay).

`passivize : Prog → PassiveProg` is total. `passivize_sound`
(`SeaBed/Deep/PassiveSound.lean`) proves
`∀ p o t, (passivize p).outcome o t = (p.denote o t).map (·.1)` for every
program, with no typing or SSA hypothesis, using only the standard
axioms. It is also tested: `sea-bed-run --passive` runs both on every
oracle and reports each run where they differ, and

```sh
SEA_BIN=<dir with sea-opt and sea-run> bench/conform/run.py <family-dir> --fuzz 3000 --engine passive
```

fails on any such run. `SeaBed/Tests/Passive.lean` has crafted programs
for the order of failures.

## Build

```sh
lake build
lake build sea-bed-gen sea-bed-run
```

## Generating and checking programs

```sh
sea-opt --sea-apply-tracking --mlir-print-op-generic prog.mlir -o prog.generic.mlir
.lake/build/bin/sea-bed-gen prog.generic.mlir Prog.lean
lake env lean Prog.lean        # prints `status: ...` on the all-zero oracle

SEA_BIN=<dir with sea-opt and sea-run> bench/conform/run.py <family-dir> --fuzz 3000
SEA_BIN=<dir with sea-opt and sea-run> bench/conform/run.py <family-dir> --fuzz 3000 --values
SEA_BIN=<dir with sea-opt and sea-run> bench/conform/run.py <family-dir> --fuzz 3000 --values --engine deep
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

`sea-bed-run [--trace] prog.generic.mlir` runs the program's
denotation, compiled, on the all-zero oracle and on the input files named
by `$SEA_BED_INPUTS`, and prints what `lake env lean Prog.lean` prints for
the generated file. `run.py --engine deep` uses it instead of generating
and elaborating; the default engine is `gen`. `sea-bed-run --check`
only resolves and checks the program.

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

### Inputs that reach the checks

The programs of the vcc, stellar, firedancer and crafted families end in
`assume(not property); assert(false); halt`: no run halts, and a run that
is blocked at that last assume has computed the whole program. Random
fuzz inputs mostly stop earlier, at the harness's assumes: bounds on
sizes, relations between lengths and capacities, conditions on values
loaded from memory. `run.py` counts, for each program, the checks
(`sea.assume`, `sea.assert`) that some compared run reaches (sea-run
`--reach-targets`).

`run.py --reach` adds inputs that reach the checks the fuzz corpus does
not (`bench/conform/reach.py`): sea-run's fuzzer writes the input of the
first trial that reached each check, and `sea-vc --lower --reach=checks
--reach-failures` finds a model for each check (and each assert failure)
still missing. sea-vc writes the model's inputs for the lowered program,
whose objects are placed at addresses; `reach.py` maps them back to sites
and `<object>+<offset>` cells, using the placement (`--place-out`) and
the cells sea-run reads, and keeps an input only if sea-run confirms that
it reaches its check. `reach.tsv` lists the checks the fuzzer missed with
the solver's answer. The zero oracle does not count as reaching a check.

```sh
SEA_BIN=<dir with sea-opt, sea-run, sea-vc> bench/conform/run.py <family-dir> --fuzz 3000 --values --reach
```

Lean 4.35, no dependencies.
