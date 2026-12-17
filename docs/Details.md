# sea-bed in detail

This file lists what is in the repository, module by module, and how to
run the tools and scripts. For the ideas behind them, read the
[manual](https://seahorn.github.io/sea-bed/); for a short introduction,
the [README](../README.md).

sea-bed follows sea-run with one exception: memory is version-indexed (a
load reads the version it is given, as in sea-vc); sea-run reads the
current contents and agrees when no earlier version is read after a
clobber. For the same reason a memory update without `inplace` (which
only promises that the old memory is dead) is accepted and makes a new
memory from the old one; sea-run, which runs memory in place only,
refuses it. Programs are abstract: pointers are (object, offset) pairs, and
memory-safety violations are outcomes, not assumptions.

## Modules

- `SeaBed/Shallow/Monad.lean`: the monad
  `Sea := ReaderT Oracle (StateT ObjTable (Except Outcome))`.
  Outcomes are `blocked`, `failed site` (an assert), `memError kind` (`null`,
  `oob` so far) and `stuck`. The oracle gives the value of each nondet site
  and each cell of a `sea.mem.nondet` memory, keyed as sea-run's `--input`
  and by a loop context (`Ctx`, a list of `CtxEntry`: `iter n` or
  `summary`); the ops read at context `[]` (`Oracle.scalar`,
  `Oracle.cell`, and `Oracle.wcell` for the `w`-bit cells of the other
  memories, below), and an input file gives the keys at `[]`. The ops
  `nondet`, `assume` and `check` (`sea.assert`) come with `@[spec]`
  triples for `vcgen`. `Sea.Safe p` is the safety triple, and
  `Sea.benign_of_safe` shows that a safe program never ends in anything but
  a halt or `blocked`. The oracle also holds `fp : FPInterp`, the
  interpretation of the `sea.fp` ops (`Sea.fp` reads it; below).
- `SeaBed/Shallow/Float.lean`: floats as bits. `FpFormat` (`f32`, `f16`,
  `bf16`), the rounding modes, compare predicates and the FP environment
  of `sea.fp_env`; `FpOp`, a `sea.fp` op with its static parameters; and
  `FPInterp`, one function per op shape over the bits of the format.
  `FPInterp.zero` (every value 0, every test false) is the placeholder
  the executables use. `FpFormat.ofDecimal?` gives the bits of a decimal
  literal, rounded to nearest, ties to even.
- `SeaBed/Shallow/Holds.lean`: the program logic of runs. `Sea.Holds x Q
  Qe o t`: the run of `x` on oracle `o` from table `t` ends normally with
  `Q`, or in an outcome with `Qe`. Rules for `pure`, bind, consequence,
  conjunction, `nondet`, `assume` and `check`; a `Std.WP` triple is
  `Holds` at every start that satisfies its precondition
  (`Sea.triple_iff_holds`, `Sea.safe_iff_holds`), and `Sea.holds_iff_run`
  reads `Holds` on run equations. `SafePost` of `SeaBed/Sym/Deep.lean` is
  the instance whose outcome condition is `e = .blocked`.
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
- `SeaBed/Shallow/Loop.lean`: the `sea.loop` op (sea-mlir's
  PureLoops.md): a structured loop whose body maps a state and read-only
  inputs to the next state or an exit (`LoopStep`). Iteration `n` runs
  under `Sea.atCtx [.iter n]`, on the oracle shifted by that context, so a
  body reads only keys under its own context, by construction; nested
  loops extend the context. `Sea.loop fuel` runs at most `fuel` iterations
  and is cut as `blocked`; the loop is safe when it is safe at every fuel
  (partial correctness). The loop rule `Sea.Holds.loopFrom` is the one
  fuel induction for unary facts about a loop: an invariant indexed by the
  head (iteration number, state, table), an obligation on one iteration
  stated as `Sea.Holds`, and the fuel cut as `Qe .blocked`; `Sea.Reach`,
  the heads the loop reaches, is its strongest invariant
  (`Sea.Reach.loopFrom`, `Sea.Reach.head`). `Sea.loopSafe_of_inductive`
  proves a loop safe from an inductive invariant, without a havoc, as an
  instance of the rule; so are `LoopWrite.loop_exit_post`,
  `LoopWrite.painted_loop_count` (through `LoopWrite.Painting.loop_count`), `LoopWrite.tile_effect` and
  `Sym.Deep.SafePost.loopFrom_bind`. `Sea.summaryPost` replaces
  the loop by an invariant and optional exit postconditions (sea-mlir's
  `Post_j`): assert the invariant, havoc the state under `[.summary]`,
  assume it, run one iteration there, assert it after `next` and block;
  at an exit with a postcondition, assert it of the exit (over the inputs,
  the initial state and the exit values), havoc a fresh exit at the same
  exit, assume the postcondition of it and continue with it. An exit
  without one continues with the exit the iteration computes. The three
  asserts (Init, Step, Exit) carry labels of their own, as sea-mlir's
  `sea.summary.init`, `.step` and `.exit`. `Sea.summary` is the summary
  without postconditions, with one label for its asserts.
  `Sea.Refines D p q` (every exit or violation of `p` is covered by `q` on
  an oracle that differs only on the keys `D`) transfers safety and is
  preserved by bind, `atCtx` and the loop; `Sea.summaryPost_refines` (and
  `Sea.summary_refines` without postconditions) makes the summary an
  instance, with the keys the havocs and the body read under
  `[.summary]`. The Step and Exit obligations are not hypotheses: where
  one fails, an assert of the summary fails. Hypotheses: the body creates
  no objects (`Sea.KeepsTable`), the havoc reaches every state with the
  invariant and the exit havoc every exit with the postcondition, without
  changing what the body reads (`Sea.HavocsFromPost`, from footprints by
  `Sea.havocsFromPost_of_footprints`; `Sea.HavocsFrom` without
  postconditions). Loops in sequence and nested loops compose when their
  summaries use sites of their own. A
  carried memory is havocked whole by `sea.mem.nondet`, so the invariant
  must say it has no pointer pieces and no tracked marks (`Clean` in the
  memset example). This is the decided limit of the first slice
  (PureLoops.md, decision D8), which sea-mlir enforces by a check. The
  planned extension is a havoc limited to the body's write footprint that
  keeps the other cells, pieces and marks from the initial state. The
  deep embedding reads, checks, denotes and generates `sea.loop` with
  this meaning (below, "Loops").
- `SeaBed/Examples/CountLoop.lean`: a counting loop whose body reads a
  nondet bit per iteration, proved safe at every fuel through its summary
  with the invariant `i ≤ n`, and again through a summary whose exit
  postcondition `s0 ≤ i ∧ i = n` gives the assert after the loop; two
  such loops in sequence; and the loop nested in an outer loop,
  summarized inside the outer body.
- `SeaBed/Examples/MemsetLoop.lean`: a loop with a memory in its state,
  zeroing 16 bytes of a fresh object, proved safe through its summary; the
  invariant keeps the memory of plain bytes, which `sea.mem.nondet` can
  havoc.
- `SeaBed/Tests/Holds.lean`: the loop rule on a counting loop with an
  invariant indexed by the head, the invariant at every reached head, the
  exit from the strongest invariant, safety and a triple read as `Holds`,
  a loop with a wrong assert that the rule's conclusion rules out, and the
  axioms of the rule (none).
- `SeaBed/Tests/Loop.lean`: the contexts each iteration reads, the fuel
  cut, a buggy loop that fails in the original and in its summary, a
  wrong exit postcondition and a non-inductive invariant, each failing
  the summary's assert of its own label, and the axioms of the main
  theorems.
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
  `mem.reset_modified`). The print ops (`print`, `print.mem`,
  `print.scope`, `print.end`) are accepted as no-ops, as sea-run runs them
  (no effect on the state, status, inputs or run location); the generator
  and the checker drop them after checking that their operands are
  defined, and the conformance harness does not compare their output (a
  known gap, not semantics). sea-run counts each print as a step, so
  `--max-steps` can cut a run with prints sooner (not a semantic outcome).
- `SeaBed/Shallow/Box.lean`: the `sea.box.all` op (sea-mlir's
  BoxAll.md), the conjunction of a body over a box of one or two `i64`
  indices, row-major, cut by a fuel of indices (`Sea.boxAll1`,
  `Sea.boxAll2`, `Sea.boxFrom`); see "Boxes" below. The box rule
  `Sea.Holds.boxFrom` (an invariant over the trip, the conjunction so far
  and the table) and `Sea.BoxReach`, the trips a box reaches, with
  `Sea.BoxReach.head`.
- `SeaBed/Shallow/BoxSet.lean`: the `sea.box.set` op (sea-mlir's
  BoxSet.md), a memory update that writes a pure body's value at every
  stride-th cell of a range, for the byte memory (`Sea.boxSet`) and the
  keyed and shadow memories (`Sea.kboxSet`), with read lemmas; see "Box
  sets" below.
- `SeaBed/Shallow/LoopWrite.lean`: loops that write memory. A counted
  loop whose iterations write disjoint footprints and read no cell an
  earlier iteration writes is its effect from the initial memory
  (`LoopWrite.loop_effect`), a `sea.box.set` for a loop of byte stores
  (`LoopWrite.storeLoop_eq_boxSet`); a loop whose iterations fill
  adjacent tiles with a declared value, and leave no pointer piece in
  their tile, ends with the memory a `sea.box.set` of that value writes
  (`Total.boxSet`, without its guard; `LoopWrite.tile_effect`, and
  `LoopWrite.tile_effect_noPtr` when no cell holds a pointer piece,
  which integer stores and memsets of any length keep:
  `LoopWrite.noPtr_run'_store`, `LoopWrite.noPtr_run'_memset`; both
  stated in `LoopWriteMask.lean`); a `sea.box.all` assumption
  instantiated at some cells is sound, and complete when the instances
  cover the cells read and the body is satisfiable elsewhere
  (`LoopWrite.allCells_sound`, `LoopWrite.allCells_complete`).
- `SeaBed/Shallow/LoopWriteMulti.lean`: loops whose tiles interleave.
  A loop adds its tiles to the set of cells a memory is painted on,
  without a disjointness premise (`LoopWrite.painted_loop`); two loops
  in sequence with the same trip count and one base, whose tiles are
  adjacent in turn, end with the memory of one untracked `sea.box.set`
  over the whole range (`LoopWrite.two_loop_effect`); with trip counts
  read at the exits, the same holds when the counts of the two exits a
  run takes are equal (`LoopWrite.two_loop_effect_count`).
  A ghost check inside one iteration shows that its updates write
  distinct cells (`LoopWrite.distinct_of_ghost`; for the cells of shadow
  updates, without the no-wrap premise,
  `LoopWrite.distinct_of_ghost_shadow`). Views whose cells can
  be set freely, for completeness of instantiation: `KMem` cells and
  entries, and the `w`-byte loads of non-overlapping entries of a byte
  memory (`LoopWrite.mem_entry_free`).
- `SeaBed/Shallow/LoopWriteShadow.lean`: loops that write a shadow
  memory indexed by pointers (a `KMem c` accessed through `.shadow`
  addresses, byte or keyed cells). The tile is a run of shadow cells
  (`LoopWrite.ShadowTile`), with no pointer-piece premise and no bounds;
  the no-wrap premise is on the offset `b.off + lo + len` itself. A loop
  whose iterations fill adjacent tiles ends with the memory of a shadow
  `sea.box.set` of stride 1 (`KTotal.boxSet`, without its guard;
  `LoopWrite.tile_effect_shadow`, stated in `LoopWriteMask.lean`), and
  so do two loops with interleaved tiles
  (`LoopWrite.two_loop_effect_count_shadow`,
  `LoopWrite.two_loop_effect_shadow`). Two `KMem`s with the same cells
  are equal (`LoopWrite.kmem_ext`).
- `SeaBed/Shallow/LoopWriteMask.lean`: loops whose iterations write a
  masked part of their tile, rows of a pitched block with gaps between
  them. The iteration changes only the cells of its tile whose offset a
  `mask` selects (`LoopWrite.MaskTile`, `LoopWrite.MaskShadowTile`); the
  gaps keep the initial memory. When the unmasked cells of the hull hold
  a declared `gap` in the initial memory (a condition on the exit taken),
  the exit memory is the `sea.box.set` of `value` on masked offsets and
  `gap` elsewhere (`LoopWrite.maskedValue`): `LoopWrite.masked_tile_effect`,
  `LoopWrite.masked_tile_effect_noPtr` and, for a shadow memory,
  `LoopWrite.masked_tile_effect_shadow`. With the mask that selects every
  offset they are `LoopWrite.tile_effect`, `LoopWrite.tile_effect_noPtr`
  and `LoopWrite.tile_effect_shadow`, which are stated and proved here.
- `SeaBed/Shallow/AMem.lean`: address-indexed memories
  (`!sea.mem<!sea.addr<64>, iC, keyed>` and the exact byte memory
  `!sea.mem<!sea.addr<64>, i8>`) as `AMem c`, a `c`-bit cell at every
  64-bit address, with their loads and stores after sea-run: no check,
  addresses wrap modulo 2^64, an exact load of `n` bytes reads the `n`
  bytes from its address. Their cells and their non-overlapping entries
  can be set freely (`LoopWrite.amem_cell_free`,
  `LoopWrite.amem_entry_free`). Not read by the deep embedding, so not
  checked against sea-run; no range ops and no `sea.mem.nondet`.
- `SeaBed/Shallow/WitnessMerge.lean`: merging witness nondets, nondets
  used only in assert conditions. A program is a list of steps
  (`WitnessMerge.Step`): acts, which do not see the witnesses, and
  asserts `wassert k site φ` whose condition is a pure function of the
  state and the witness values. The merged program draws one nondet `c`
  and gives witness `k` the value `f k c`. Merged runs are original runs
  (`WitnessMerge.prog_run_merged`, on `replayOracle`); an original run is
  a merged run or the merged run fails an assert
  (`WitnessMerge.merged_run_prog`, on `mergeOracle`). So the two fail an
  assert from the same tables (`WitnessMerge.failsAt_merged_iff`, with
  `Sea.FailsAt`) and are safe together (`WitnessMerge.safe_merged_iff`).
  Conditions: distinct witness sites, acts that read neither the witness
  sites nor the site of `c`, each assert reading at most one witness
  (`Step.OneWitness`), and each `f k` onto. Nondets on exclusive paths
  may share one nondet, exactly and with any uses
  (`WitnessMerge.oneNondet_run_twoNondets`,
  `WitnessMerge.twoNondets_run_oneNondet`). Where a nondet is drawn does
  not change a run (`Sea.nondet_comm`), and reading a site twice is one
  draw (`Sea.nondet_dup`).
- `SeaBed/Shallow/KMem.lean`: the memories other than the byte data
  memory, as one value type `KMem c` of `c`-bit cells keyed by object
  and offset, and their accesses, after sea-run at sea-mlir 067e18ac:
  keyed memories (`!sea.mem<!sea.ptr<64>, iC, keyed>`, a cell at every
  byte address, independent of its neighbours; an access is one whole
  cell, memset repeats its byte across the cell); shadow memories (a
  memory whose Mem-SSA chain starts at `sea.mem.const %v shadow`: no
  null, bounds or liveness check, and offsets that do not wrap, cell `j`
  of an access at `p` is offset `p.off + j` in 65 bits); and
  key-indexed memories (`!sea.mem<!sea.key<64>, iC>`), whose index is a
  `Key`, the value of `sea.shadow.key %b, %o`: the pair (object of `b`,
  `o`), which sea-run prints as `obj * 2^65 + o`. The addresses of an
  access are `KAddr` (`data`, `shadow` or `key`), the checks are guards
  (`KGuard`) and the values total functions (`KTotal`), as in the
  passive form; read-over-write lemmas as for `Mem`. Cells hold
  integers only. A key whose offset reaches 2^65 is a `limit` error, as
  in sea-run, which refuses a key step that carries out of the 65 offset
  bits (no key of sea-lower-shadow reaches it).
- `SeaBed/Shallow/MemFill.lean`: `sea.mem.fill %m[%p], data`, constant
  data written from an address (cell `k` at `p + k`), after sea-run at
  sea-mlir 067e18ac: `Sea.memFill` on the byte data memory (plain bits, the
  pointer pieces of the cells cleared, `tracked` marks the object of `p`)
  and `Sea.kmemFill` on a `KMem` (a keyed data memory checked as the byte
  memory, a shadow memory not checked and not wrapping, a key with the
  offset limit of the other key ops). A fill of more than 2^20 cells is a
  `limit` error before any cell is checked, as in sea-run (the cell limit
  of the other range ops), and `Sea.fillOver` is such a fill whose data
  sea-bed does not read. sea-run checks the cells one by one;
  `checkCells_eq_checkRange` proves
  that the one-comparison range check gives the same outcome for any
  `0 < n ≤ 2^64` cells. Guards and total values per op, read-over-write
  lemmas (`readBytes_fillCells_inside`, `_of_obj_ne`, `_of_disjoint`,
  `read_writeCells_inside`, `_of_disjoint`; `cellsLE` is the data read
  back, little-endian).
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
- `SeaBed/Deep/Invariant.lean`: an invariant of the values of a run,
  parametric in a property `P : Val → Prop`. If every op of a set of
  blocks closed under successors (`Prog.KeepsOn`), on operands with `P`,
  gives values with `P` (`Instr.Keeps`, as `Sea.Holds` for an op with an
  effect; failures need nothing), and the values a run makes itself have
  it (`GlueVals`: `poison`, a box's indices and result, and a 1-bit vector
  read from an `i1`), then
  every environment a run of the evaluator reaches has `P` (`Prog.Reaches`,
  `Prog.reaches_all`: after every op, through every terminator, in every
  loop body at every reached head, in every box body at every reached
  trip), and what a run computes has it (`Prog.runBlocks_all`; for the
  denotation `Prog.denoteBlocks_all`): a loop's state at every head it
  reaches (`Prog.loop_head_all`) and its exits (`Prog.loop_all`). Loops
  go through the loop rule and `Sea.Reach`.
- `SeaBed/Deep/NoPtr.lean`: the first instance, `MemNoPtr`, no pointer
  piece in a data byte memory. A program without `sea.store` of a pointer
  (`Prog.noPtrOps`) keeps every memory a run reaches pointer-free
  (`Prog.reaches_noPtr`); a loop whose body blocks have none
  (`Prog.noPtrOpsOn`) keeps the memories of its state pointer-free at every
  head and exit (`Prog.loop_head_noPtr`, `Prog.loop_exit_noPtr`,
  `Prog.loopBody_reaches_noPtr`), whatever the rest of the program does.
  The per-op obligations use the existing lemmas (`Mem.noPtr_writeBytes`,
  `LoopWrite.noPtr_memset`, `Mem.noPtr_fillCells`, `Mem.noPtr_setRun`) and
  new ones for `sea.memmove` and `sea.memhavoc`.
- `SeaBed/Tests/DeepInvariant.lean`: the instance on hand-written programs:
  a straight-line program with memset and stores, a loop that memsets its
  state followed by a pointer store (pointer-free at every head and exit
  of the loop), and a pointer store that does reach a memory with a
  piece; the box rule; the axioms of the theorems.
- `SeaBed/Examples/Deep.lean`: two imported programs whose denotation is
  proved equal to the generated shallow program, and to the hand-written
  example, and so proved safe.
- `SeaBed/Shallow/Guards.lean`, `SeaBed/Deep/Passive.lean`,
  `SeaBed/Deep/PassiveSound.lean`: the passive form of a core program
  (`passivize`), its run, and the proof that it has the program's outcome
  (`passivize_sound`); see "The passive form" below.
- `SeaBed/Deep/PassivePrint.lean`, `PassiveOps.lean`, `PassiveElab.lean`,
  `SeaBedElab.lean`: the passive form printed as typed shallow Lean
  (`sea-bed-gen --passive`), and its elaboration by Lean's elaborator or
  by a manual elaborator checked against it (`sea-bed-elab`); see
  "Printing and elaborating the passive form" below.
- `SeaBed/Deep/Cert.lean`, `CertOps.lean`, `CertMulti.lean`, `CertCheck.lean`,
  `CertElab.lean`, `CertMultiElab.lean`: certificates. The commands
  `sea_cert_prog`, `sea_cert_file` and `sea_cert_multi_file` build a shallow
  term and a kernel-checked proof that it is the program's outcome, in time
  close to linear in the program; `CertCheck.lean` is the final check that
  links the builder's constant to the parsed program without Lean's compiler.
  See "Certificates" below.
- `SeaBed/Tests/Cert.lean`, `CertMulti.lean`, `CertOps.lean`: tests of the
  certificate commands on one-block and multi-block programs and on every op
  they cover.
- `SeaBed/Tests/DeepOps.lean`: five small programs that use every op the
  checker decodes; for each, the denotation is proved equal to the
  generated program, and the evaluator's value traces are checked
  against `sea-run --trace`.
- `SeaBed/Tests/DeepLoops.lean`: the same for seven programs with
  `sea.loop` (one loop, a nest, several exits, memory in the state and in
  the inputs, an assert failing in iteration 2, a loop that does not
  exit), on inputs keyed by context; the checker's refusals in a loop
  body; and the context rules of input files.
- `SeaBed/Tests/BoxAll.lean`: three programs with `sea.box.all` (one
  dimension over a byte memory, two boxes in a block with two
  dimensions, a box in a `sea.loop` over a keyed memory), each with its
  denotation proved equal to the generated program and its traces
  checked against `sea-run --trace`; the cut of a box by the loop fuel;
  `sea.shadow.key` in a body, keyed by its object and refused at a base
  that is not an object start, as outside a box; the
  refusals of sea-mlir's box verifier, of the passive printer and of the
  certificates; and the lemmas of `SeaBed/Shallow/Box.lean` on small
  boxes.
- `SeaBed/Tests/BoxSet.lean`: two programs with `sea.box.set` (a ramp
  over the byte memory, tracked, with a symbolic count over a stored
  pointer; a keyed shadow memory of `i16` with stride 4 and a body that
  reads an outer value), each with its denotation proved equal to the
  generated program and its traces checked against `sea-run --trace`;
  the outcomes at the range check and the two limits; the passive form;
  the refusals of sea-mlir's verifier in both the checker and the
  generator, of the passive printer and of the certificates; a guard
  that the generated sources import every module they use; and the
  lemmas of `SeaBed/Shallow/BoxSet.lean`.
- `SeaBed/Tests/LoopWrite.lean`: a store loop and its `sea.box.set` on
  a run; a copy loop whose iterations read an earlier write, which meets
  every other premise of `LoopWrite.loop_effect` and is not its effect
  from the initial memory; the store loop as an instance of
  `LoopWrite.tile_effect`, and a small instance of
  `LoopWrite.allCells_complete`, with every premise discharged; and the
  axioms of the theorems of `SeaBed/Shallow/LoopWrite.lean`.
- `SeaBed/Tests/LoopWriteMulti.lean`: two loops of `sea.memset`s that
  write the two halves of each tile, with every premise of
  `LoopWrite.two_loop_effect` discharged, so every byte of the range is
  1; the same with trip counts read at the exits
  (`LoopWrite.two_loop_effect_count`); their runs, also with the second
  loop based elsewhere or with unequal counts; a pointer
  piece under a load; the ghost check of distinct writes on disjoint
  and on overlapping updates; and the axioms.
- `SeaBed/Tests/LoopWriteShadow.lean`: a loop of shadow stores and two
  loops of shadow memsets that write the halves of each tile, with every
  premise of `LoopWrite.tile_effect_shadow` and
  `LoopWrite.two_loop_effect_count_shadow` discharged; their runs, also
  from a base near offset 2^64, where the pointer offsets wrap and the
  shadow cells do not; the ghost check on shadow updates that pass offset
  2^64, disjoint by `LoopWrite.distinct_of_ghost_shadow` but not as data
  updates; and the axioms.
- `SeaBed/Tests/LoopWriteMask.lean`: a pitched loop of shadow stores
  (every second cell) with every premise of
  `LoopWrite.masked_tile_effect_shadow` discharged; its runs, also from a
  memory whose gaps do not hold the gap value, where the loop and the set
  differ; `tile_effect` as the masked form with every offset selected;
  and the axioms.
- `SeaBed/Tests/AMem.lean`: runs of the loads and stores of address
  memories, a store that wraps past the last address, the free lemmas
  as the `hfree` of `LoopWrite.allCells_complete` for cells, bytes and
  wrapping entries, and the axioms.
- `SeaBed/Tests/WitnessMerge.lean`: two box checks on a pure shadow
  memory, each reading one witness, merged with `t_k = c - off_k`, with
  every hypothesis of `WitnessMerge.failsAt_merged_iff` discharged and
  runs on the oracles of both directions; counterexamples for an assert
  that reads two merged witnesses and for a witness that reaches an
  assume; one nondet shared by the two sides of a branch; and the axioms.
- `SeaBed/Tests/KeyedMem.lean`: four programs on keyed, shadow and
  key-indexed memories (a keyed memory with inputs, a shadow memory with
  range ops past the end of an object and through a branch, a
  key-indexed memory, the no-wrap rule), each with its denotation proved
  equal to the generated program and its traces checked against
  `sea-run --trace`; a shadow memory in a `sea.loop`; the refusals of
  sea-mlir's shadow-memory verifier and of the forms sea-bed does not
  model; regression programs checked against sea-run (among them the
  `limit` errors of a key step past offset 2^65 and of a
  `sea.shadow.key` base that is not an object start); and the refusals
  of the certificate builder and the passive printer.
- `SeaBed/Tests/MemFill.lean`: seven programs with `sea.mem.fill` (the
  byte memory, tracked, over a stored pointer, out of bounds, through
  null; a keyed memory; shadow memories past the end, at null and across
  offset 2^64; a key-indexed memory; data in the hex and splat forms; a
  shadow memory read at null from an input file that names the null
  object), each with its core, generated defs, `kernel_rfl` and sea-run
  traces; the cell limit (fills of 2^20 and 2^20 + 1 cells, and of more
  cells than sea-bed reads the data of); the refusals of the checker,
  the passive printer and the certificate builder; uses of the lemmas.
- `SeaBed/Tests/DeepLoopSummary.lean`: a loop with summary regions (an
  `inv` and a `post`) and sites read at `[*]` and `[2, *]`: the summary
  is kept in the core and evaluates, the denotation and the generator
  ignore it, the traced run is sea-run's; and the checker's and the
  generator's refusals of what sea-mlir's verifier refuses
  (`loop-summary-invalid.mlir`).

Not yet: `sea.free`, CFG loops (a cycle of blocks) in the deep
embedding, word layouts (`aligned`, `unaligned`), memories indexed by
`!sea.ptr<w>` with `w` other than 64 or by `!sea.addr` (in the deep embedding; `AMem` is a shallow model), pointers in the
cells of a keyed or shadow memory, the inputs of key-indexed memories,
placement, structs, and proofs of generated programs beyond the
examples.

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
3. `Prog.denoteAt : Prog → Nat → Sea Unit` (`Denote.lean`) is the
   meaning, every loop cut after the given number of iterations (below,
   "Loops"): every op is the shallow op the generator writes for it,
   applied the same way, and `Program.denote` composes the three steps.
   `Prog.denote` is its form for loop-free programs.

The choices, and why:

- **Values are dynamically typed.** The environment is an array of
  `Val`, a sum of the shallow types (`Bool` for `i1`, `BitVec w`, `Ptr`,
  `Mem`, `KMem c`, `Key`) and `poison`, the value of a slot nothing has written. The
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
- **Blocks recurse on fuel.** The checker rejects a cycle of blocks, so
  one run of a region (the program, or one iteration of a loop body)
  visits at most as many blocks as the program has; the block function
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
`SeaBed/Tests/DeepOps.lean` use every value for that reason). The Certificates section
below gives that equation for large programs; how to prove the safety of
the resulting term for the large benchmark programs is open.

### Floats

A value of type `f32`, `f16` or `bf16` is the bits of its encoding: the
parser reads the type as a float (`Ty.float`) and erases it to the integer
of its width (`Ty.bits`) for every value, recording the formats of an op
in `Op.formats`; the `sea.fp` ops get theirs from there. A float
`sea.const` is the bits of its literal, a decimal rounded to nearest with
ties to even (MLIR's printer writes enough digits for the value to round
back exactly) or a hex pattern of at most the format's width.
`sea.bitcast` (`PureOp.bitcast w`) is the identity on a `BitVec w`, and
the checker accepts it only between a float and the integer of the same
width.

The `sea.fp` ops are `EffOp.fp env op`: their value is
`op.eval o.fp env args`, read from the oracle's interpretation. No
theorem rests on a fact about floating point it does not state. What a
theorem says about interpretations depends on its form:

- A statement about every run, for each oracle (a triple, `Holds`, the
  invariant theorems of the deep embedding), holds for every
  interpretation, one at a time.
- A relation between runs keeps the interpretation: `AgreeOff` requires
  the two oracles to have the same one, so `Refines`, `Ignores` and
  `HavocsFrom` relate runs under one interpretation, and
  `Refines.safeUnder` carries safety under any set of interpretations
  `A` (`Sea.SafeUnder A`).
- `Sea.FailsAt` and `Sea.Safe` range over all interpretations at once:
  `FailsAt p ↔ FailsAt q` can hold although `p` and `q` differ under
  every single interpretation (a program with `sea.fp.add` and the same
  with `sea.fp.mul`, `SeaBed/Tests/Float.lean`). A statement for one
  interpretation, or under an assumed property of floating point, uses
  `Sea.FailsAtUnder A` and `Sea.SafeUnder A`; the witness-merging
  theorems have such forms (`failsAtUnder_merged_iff`,
  `safeUnder_merged_iff`, `failsAtUnder_oneNondet_iff`,
  `safeUnder_oneNondet_iff`).

The ops are effect ops only because of that read; they change nothing.
Making the interpretation a field of the oracle rather than a parameter
of the semantics keeps the statements of the deep embedding and the term
builders of the tactics as they were. What changed with it: `AgreeOff`
also requires the two oracles to have the same interpretation (an
iteration of a loop reads the interpretation it is run with); `HavocsFrom`
and `HavocsFromPost` take the premise `w.fp = base.fp`, that the body's
view `w` and the base view interpret the ops alike (two views of one
oracle do), and the view they give has the base's interpretation through
`AgreeOff`; and the surjectivity hypotheses of `havocsFrom_of_footprints`
and `havocsFromPost_of_footprints` give a witness with a prescribed
interpretation.

A `sea.fp` op needs the `sea.fp_env` of the nearest module around it
(`Program.fpEnv`; an inner module without one hides an outer one's, and
the attribute on any other op is `fp.env-key`), which the checker
decodes (`FpEnv.ofAttr`): sea-mlir's one environment (`nan =
"canonical"`, `denormal = "ieee"`, `fp_to_int = "saturate"`) is accepted, another value is `fp.env-unsupported`, and an op without it is
`fp.env-missing`. `saturating` of `sea.fp.to_si` and `to_ui` is decoded
(`FpOp.toInt`); under that environment it changes no value.

The tools that compute refuse the `sea.fp` ops, each with a message that
names the op: `sea-bed-run` (after the check, `run: unsupported`, since
its values would be those of `FPInterp.zero` and not sea-run's),
`sea-bed-gen` (also `--passive`, which prints `sea.bitcast` as the
identity), `sea_deep_file` and the certificates, loop summaries and
`sea.box.set` bodies (whose ops must be pure; `sea.box.all` bodies take
them).
`sea-bed-run` runs programs that only move float bits, and
`sea_deep_vcgen` steps `sea.bitcast` (`step_bitcast`).
`SeaBed/Tests/Float.lean` tests all of it, and applies a loop theorem
(`Prog.loop_exit_noPtr`) to a loop with `sea.fp` ops.

### Keyed, shadow and key-indexed memories

The byte data memory `!sea.mem<!sea.ptr<64>, i8>` is a `Mem`, as
before; every other memory sea-bed reads is a `KMem c`
(`SeaBed/Shallow/KMem.lean`), and the ops on it are their own
constructors of the core (`EffOp.kload`, `kstore`, `kmemset`,
`kmemmove`, `kmemhavoc`, `kmemNondet`; `PureOp.kmemConst`,
`shadowKey`). Each carries the memory's static form (`MemForm`: index,
cell width, keyed, shadow), so a `KMem` value does not carry it.

- **The shadow role is computed, then written into the type.** A
  shadow memory has the MLIR type of a data memory; the role belongs to
  the value. `SeaBed/Deep/Roles.lean` (`markShadow`) computes it as
  sea-mlir's `MemoryRoles` does: classes of memory values linked by
  updates, branches, `sea.loop` operands, `next` and `exit`, and summary
  arguments; a class is shadow when its roots are shadow
  `sea.mem.const`s. It refuses, with sea-mlir's kinds,
  `shadow.mixed-chain`, `shadow.memmove-mixed` and
  `shadow.pointer-cell`, and then marks the type of every shadow value
  with `shadow` after its layout, so that the checker and the generator,
  which work from types, need nothing else. It also links the operands
  and the result of a `sea.select` of memories, which sea-mlir's
  verifier does not admit, so a select of a shadow and a data memory is
  refused too. A program without a shadow `sea.mem.const` is left as it
  is.
- **Which forms.** `Ty.memForm` admits keyed memories of whole-byte
  cells and exact memories (byte cells for a pointer index, any cell for
  a key index), as sea-mlir's type verifier does, with a 64-bit pointer
  or key index; a cell is at least 2 bits wide (`i1` cells are not
  modelled: a load would give a bit vector where `i1` is a Boolean). Word layouts are refused: `aligned` needs the alignment
  of objects, which the object table does not hold, and `unaligned`
  depends on which cells sea-run's in-place buffer holds, including
  cells it cached from reads.
- **What is refused besides.** Pointers in the cells of a `KMem` (the
  cells hold integers; sea-mlir refuses them in shadow memories);
  `tracked`, `sea.mem.is_modified` and `sea.mem.reset_modified` on a
  `KMem`; and `sea.mem.nondet` and `sea.memhavoc` of a key-indexed
  memory, whose inputs sea-run keys by the 129-bit key, that is by its
  object number, where sea-bed's oracle is keyed by object names.
- **`sea.shadow.key`.** The base must be an object start (offset 0);
  any other base is a `limit` error at the op (`Sea.shadowKey`), as in
  sea-run. sea-mlir's op contract does not allow it, since the offset of
  the base is not part of the key.
- **`sea.select`.** A select of a key or of a keyed, shadow or
  key-indexed memory is refused: sea-mlir's `SelectOp` takes only bit
  vectors, addresses, pointers and structs. (`PureOp.select` still has
  the kinds, which no checked program reaches.) The layout `shadow`
  in an input type is refused too: it is sea-bed's own mark.
- **Inputs.** The cells of a keyed data memory from `sea.mem.nondet`, and the
  cells `sea.memhavoc` gives any `KMem` other than a key-indexed one,
  are the oracle's `wcellAt`, which an input file fills
  from the same `<site>@<obj>+<off>` lines as byte cells.
- **Traces.** A key prints as sea-run prints it, `n * 2^65 + off`, with
  `n` sea-run's number of the object (`ObjTable.seaRunIndex`).
- **`sea.mem.fill`.** The data is a dense integer attribute
  (`Attr.dense`), read in the three forms sea-opt prints: a list
  (`dense<[1, 2, -1]> : tensor<3xi8>`), a splat (`dense<0> :
  tensor<4096xi8>`, expanded) and, beyond 100 elements, the hex form of
  the raw little-endian storage (`dense<"0x0102FF"> : tensor<3xi8>`,
  `⌈w/8⌉` bytes per element). Of an attribute of more than 2^24
  elements only the shape and the element type are kept
  (`Attr.denseLarge`), and its fill is `EffOp.fillOver`, the `limit` of a
  fill of more than 2^20 cells, whatever the data. An attribute whose
  list does not have the tensor's shape or whose element is out of
  range for `iN` (`-2^(N-1)` to `2^N - 1`, as MLIR reads it) is kept as
  text and refused. The checker and the generator refuse what
  sea-mlir's verifier refuses (`fillData`: a rank other than 1, cells of
  another type, no cell, cells that do not fit the index space), and a
  tracked fill of a `KMem`. The core holds the
  cells as natural numbers below `2^c` (`EffOp.memFill`,
  `EffOp.kmemFill`); the generator writes them as `(cellsOf 8 #[1, 2,
  255])`, or `(cellsOf 8 (Array.replicate 128 5))` for a constant array. The passive form covers both; the passive printer and the
  certificate builder refuse them with a message.
- **The passive form covers them**: each new op has its guard and value
  and its case of `EffOp.eval_eq_guard`, and `passivize_sound` is
  unchanged. The passive printer and the certificate builder do not
  cover them yet, and refuse a program with any of them with a message.

### Loops

sea-mlir's `sea.loop` (PureLoops.md) is a terminator with a region, the
loop body; its successors are the exits. The deep embedding reads it
with the meaning of `SeaBed/Shallow/Loop.lean`:

- **Regions are blocks of the program.** `flatten`
  (`SeaBed/Deep/Regions.lean`) lists the regions: the program's, then
  the body of each loop, breadth first. The blocks of loop `k`'s body
  are renamed `loop<k>_<label>` (the generic form restarts the labels in
  every region) and become blocks of the core after the program's own.
  The checker checks each region as the program's (acyclic; a nested
  `sea.loop` is a terminator, not a cycle), that a body reads nothing
  from outside (its head has no free values), the loop ops' arities and
  types, and that a body makes no object (`alloca`, `malloc`,
  `ptr.nondet`, `global`, `segment`) and does not end the run (`halt`,
  `unreachable`), as sea-mlir's verifier. Since sea-mlir fa8f224 the
  generic form prints a loop's `inv` region after the body, empty
  without a summary; the earlier form, the body alone, is refused, as
  sea-opt does.
- **Summaries are checked, kept and not run.** A loop may carry summary
  regions (sea-mlir fa8f224; PureLoops.md, "Formal semantics and
  summaries"): `inv`, Inv over (state..., ins...), and per exit `j` an
  optional `post j`, Post_j over (ins..., s0..., v_j...). The checker
  and the generator refuse what sea-mlir's verifier refuses
  (`checkSummary` in `SeaBed/Deep/Gen.lean`, `flatten` for the shape):
  more than one block in a region, a `post` without an `inv`, with an
  `inv` not one post region per exit, arguments of other types, a block
  that does not end in `sea.yield` of an `i1`, and any op that is not a
  pure integer op (an op of another dialect, control flow or a region,
  an op with an effect, a non-integer operand or result, `nsw` /
  `nuw`); `sea.loop.next` and `sea.loop.exit` outside the body, and
  `sea.yield` in it. A region sees only its own values. The core keeps
  the summary in `Term.loop` (`LoopSum`, each region a `SumRegion` of
  pure ops with slots of its own, `SumRegion.eval`), for a later
  connection with `Sea.summary`. The denotation, the evaluator and the
  generated program ignore it, as sea-run does: the summary is a
  contract for `sea-summarize-loops`, not part of a run. The generator
  writes Lean, not `sea.loop` source, so it checks the summary and
  emits nothing for it. As sea-mlir's program verifier, the checker and
  the generator also refuse a second site op with the same site and
  `ctx` (`duplicate nondet site 1 ctx [*]`).
- **Typed state, so the kernel still unfolds.** A loop's state and
  inputs are tuples of the shallow types (`Kinds.T`: `BitVec w`, `Bool`,
  `Ptr`, `Mem`, nested pairs), its exits a nested sum of such tuples
  (`Exits.T`), the types the generator writes. The block functions are
  indexed by a `Frame`, whose result type is `Unit` for the program and
  `LoopStep (Kinds.T state) (Exits.T exits)` for a body, so that
  `core.denoteAt = bb0` holds by `kernel_rfl` for loop programs too.
- **Two fuels.** The block fuel above is structural and never exhausted
  by a checked program. The loop fuel `lf` of `Prog.denoteAt p lf` bounds
  the iterations of each loop entry (`Sea.loop lf`); a loop that needs
  more ends the run `blocked`, the cut of an unrolled program. The
  program is safe when it is safe at every `lf`. `Prog.denote` is
  `denoteAt 0`, the denotation of a loop-free program, where the loop
  fuel does not matter (`Prog.denoteAt_loopFree`); the passive form and
  the certificates use it and refuse loops. `Prog.runAt_eq_denoteAt` and
  `Prog.runTrAt_fst` hold at every loop fuel; the evaluator runs a loop
  by the tail-recursive `Sea.loopFromTR`.
- **Contexts.** Iteration `n` of a loop runs its body at the context
  `[.iter n]` relative to the loop's, so a site in a nest reads at
  `[i, j]`, outermost first, as sea-run's `runCtx`. Input files key a
  value by context (`7@[3,0]=5`, `2@[1]@stack.1+0=5`); a key without a
  context holds in every context, and one with the context read wins
  (`SeaBed/Deep/Inputs.lean`). The cells of the null object, which a
  shadow memory may hold, are keyed `null` (`2@null+0=5`), as sea-run
  names it. The summary entry `*` of a context
  (`.summary`, sea-mlir fa8f224, PureLoops.md D6) is written `*` in
  keys and records, `9@[2,*]=5` and `ctx=[2,*]`, and holds at
  `[.iter 2, .summary]`. A site op with a `ctx` attribute (sea-unroll's
  and sea-summarize-loops' copies: `sea.nondet`, `sea.mem.nondet`,
  `sea.memhavoc`; `ctx [3, *]` is `ctx = [3, -1]` in the generic form,
  the stored i64 of `*`) reads at that context,
  as sea-run does, under `Sea.atCtx` (`EffOp.nondetAt` and its kin);
  the checker refuses one in a loop body, as sea-mlir's verifier does,
  and an `alloca`, `malloc` or `ptr.nondet` with a `ctx`, whose object
  sea-run names by site and context (`stack.1.3`). The passive form
  (`passivize`, `sea-bed-run --passive`) covers these sites;
  `sea-bed-gen --passive` and the certificates refuse them.
- **Step limit against loop fuel.** sea-run stops a run after
  `--max-steps` steps (default 1,000,000; every op is a step, terminators
  included) with `status: step-limit`, a cut-off and not a verdict.
  sea-bed's runs have no step count; `sea-bed-run --loop-fuel` and
  `sea-bed-gen --loop-fuel` default to 1,000,000, and since an iteration
  takes sea-run at least one step, a run that sea-run completes is not
  cut by the loop fuel. A nest multiplies the fuels: a nest of two loops
  that never exit runs up to 10^12 iterations before it is cut, so a
  comparison with such programs passes a small `--max-steps` to
  `bench/conform/run.py`, which gives it to both sides. run.py counts a
  run that sea-run cuts as `cut` when Lean's run ends blocked by its loop
  fuel or, with `--values`, when Lean's trace is longer; with `--values`
  sea-run's trace must be a prefix of Lean's. A cut run that Lean ends
  otherwise with no more values is `unknown`, listed apart.
- **Version-indexed memory.** sea-run executes memory in place and stops
  with `interp.loop-input-version` when a memory input of a loop is not
  the current version of its chain; the Lean semantics reads the version
  it is given. run.py flags such runs. sea-run also stops at a memory
  update without `inplace` and at a second update of one version (it
  executes memory in place only; `inplace` only licenses reusing the
  storage, and a broken promise does not change the meaning); run.py
  counts such a run as `cut`, with `--values` when sea-run's trace is a
  prefix of Lean's.

Costs. The evaluator runs 400,000 iterations of a three-op loop with its
trace in 0.55 s. The generated trace program, run by `#eval` in the
interpreter, grows faster than its trace (2,000 iterations in 0.75 s,
20,000 in 23 s), so long loops are compared with `--engine deep` or a
small `--max-steps`; without `--trace` a generated program runs 1,000,000
iterations in 2.7 s. `kernel_rfl` checks each loop program of
`SeaBed/Tests/DeepLoops.lean` in about a second, but grows unevenly: a
body with a load from a memory input and a havoc of its state memory
took 29 s, and dropping the input's load brought it to 2 s; why is not
known.

### Boxes

sea-mlir's `sea.box.all` (BoxAll.md at 067e18ac) is an `i1` op with one
region, the conjunction of its body over a box of one or two `i64`
indices; `SeaBed/Shallow/Box.lean` gives its meaning:

- **Meaning.** Dimension `d` ranges over `lo + step * t` for `t` below
  the trip count `Sea.boxTrips` (0 if `ub <=u lo`, else
  `(ub - lo - 1) /u step + 1`; `lo` in `[0, 2^63)` and `step` in
  `[1, 2^63)` are attributes, `ub` an `i64` value); the box is their
  product, row-major (the last dimension fastest). `Sea.boxFrom` runs
  the body at every index with no short cut at a false one, as sea-run's
  `execBoxAll`: an error of the body at any index ends the run, also
  after a false index. An empty box is `true` (`Sea.boxAll1_empty`,
  `Sea.boxAll2_empty`).
- **Cut by the loop fuel.** A nondet upper bound gives up to `2^64`
  indices (`2^128` in two dimensions). `Sea.boxAll1 fuel` and
  `Sea.boxAll2 fuel` run at most `fuel` indices, and a box that needs
  more ends the run `blocked` when it reaches the first index beyond
  the fuel, not before, so the errors of the indices before it are the
  run's, as in sea-run. The deep embedding passes the loop fuel `lf`;
  since an index takes sea-run at least one step, a box that sea-run
  completes is not cut, and a box sea-run stops at its step limit is
  `cut` in run.py. Once the fuel covers the box it does not matter
  (`Sea.boxFrom_fuel_enough`).
- **A terminator in the core.** The checker splits a block at each
  `sea.box.all`: the box becomes the block's terminator (`Term.box`,
  with the dimensions, the body and the next block), and the ops after
  it a new block of the core, after the program's blocks and the loop
  bodies. The body (`BoxBody`) has slots of its own: the outer values it
  reads (`caps`, copied once per box), the index arguments and its
  results. Being a terminator gives the denotation the loop fuel, and
  keeps `Prog.runAt_eq_denoteAt`, `Prog.runTrAt_fst` and
  `core.denoteAt = bb0` by `kernel_rfl` as they are. `CBlock.loopFree`
  is false for a box, so the passive form and the certificates refuse
  it, as they refuse a loop.
- **Checked as sea-mlir's verifier.** The checker and the generator
  refuse (`checkBoxAll` in `SeaBed/Deep/Gen.lean`, after
  `BoxAllOp::verifyRegions` and `boxBodyRefusal` in sea-mlir's
  SeaOps.cpp): other than 1 or 2 dimensions, a lower bound or step out of
  range, body arguments other than one `i64` per dimension, a body that
  does not end in `sea.yield` of an `i1`, and in the body a `sea.yield`
  before the end, an op with a region, control flow, an op of another
  dialect, an op that names an object (`global`, `func_addr`,
  `segment`), a memory result, an op with effects (sites, `assume`,
  `assert`, stores and the other memory updates, object creation), and
  a load of a memory defined in the box. A body op sea-bed does not
  cover elsewhere is refused as there, and so is a `sea.box.set` (an op
  with a region).
- **Traces.** As sea-run, the traced run logs a body's index arguments
  at each index and its integer results; the pointer results of a body
  op are not logged (sea-run's `execBodyOp` does not log them), and the
  box's value is logged at the box after the last index.
- **`sea.shadow.key` in a body** has the key it has outside a box,
  `obj * 2^65 + off`, and the same refusals, in sea-bed and in sea-run
  067e18ac (sea-run ad732ed dropped the pointer's object there).
  `SeaBed/Tests/BoxAll.lean` checks such a program against sea-run.

### Box sets

sea-mlir's `sea.box.set` (BoxSet.md at 067e18ac) takes a memory `M`, an
address `p`, an `i64` count `n`, a stride `2^a` (attribute, a power of
two in `[1, 2^62]`, default 1) and a body of one `i64` argument that
yields an `iC`; it gives the memory
`M'[j] = (aligned(k) and (k >>u a) <u n) ? f(k >>u a) : M[j]` with
`k = j - p`. `SeaBed/Shallow/BoxSet.lean` gives its meaning:

- **Cells.** A set writes `Sea.boxSetCells n a = min n 2^(64-a)` cells.
  It runs as sea-run's `execBoxSet`: zero cells do nothing (no check);
  a data memory checks the range from `p` to the last cell written
  (null, liveness, bounds; `Guard.boxSet`, `KGuard.boxSet`); then more
  than `2^20` cells, or more than one cell with `a + ceil(log2 cells)`
  above 63, end the run with a limit outcome (`Sea.boxSetLimit`, sea-run's
  "exceeds the interpreter limit" and "offsets beyond 2^63"); then a
  tracked set marks `p`'s object. A written cell holds plain bits (its
  pointer piece is cleared). A shadow memory gets no range check, and
  its keys `(obj, off + t * 2^a)` do not wrap, as the interpreter's
  (BoxSet.md leaves the wrap of pair keys open).
- **A lazy body.** The body's ops are pure and total in sea-bed, so it
  is a Lean function from the cell number to `BitVec c`, and the memory
  `Mem.setRun` / `KMem.setRun` evaluates it where it is read. Since a
  set writes at most `2^20` cells it is not cut by the loop fuel, and it
  is one instruction of the core (`EffOp.boxSet`, `EffOp.kboxSet`), not
  a terminator: its operands are the memory, the address, the count and
  then the outer values the body reads; the body (`SetBody`) has slots
  of its own. The denotation evaluates the body once at cell 0 so that
  an ill-kinded body ends the run `stuck`.
- **Checked as sea-mlir's verifier.** The checker and the generator
  refuse the same programs (`checkBoxSet` in `SeaBed/Deep/Gen.lean`,
  after sea-mlir's `boxSetBodyRefusal` and `verifyShadowMemories`): a
  body op that is not a pure integer sea op, `nsw`/`nuw`, a body that
  does not yield one `iC` of the memory's cell width, a word layout, a
  key-indexed memory, a stride that is not a power of two, and a stride
  above 1 on an exact-layout data memory (`box-set.stride-layout`). The
  passive form covers a set (`EffOp.eval_eq_guard`); the passive
  printer and the certificates refuse it with a message.
- **Traces.** As sea-run, the traced run logs at each written cell the
  body's argument and each body op's value, then the set as an op with
  an effect. The generated program writes `Sea.boxSetTraced`.
- **Lemmas.** A read of a set memory at a written cell is the body's
  value (`byte_setRun_of_lt`, `cell_setRun_hit`, `read_setRun_hit`); a
  read outside the range or at a cell not aligned to the stride is the
  old memory's (`byte_setRun_of_not_mem`, `cell_setRun_of_outside`,
  `cell_setRun_of_unaligned`, `read_setRun_of_disjoint`).
- **A limit nobody reaches.** The clamp `2^(64-a)` is not observable in
  sea-run at width 64: when it applies with more than one cell, the
  offset limit fires first. sea-bed models it as BoxSet.md states it.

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
loop-free program (`p.LoopFree`), with no typing or SSA hypothesis,
using only the standard axioms. A program with `sea.loop` has no passive
form: `sea-bed-run --passive` and `sea-bed-gen --passive` refuse it. It
is also tested: `sea-bed-run --passive` runs both on every oracle and
reports each run where they differ, and

```sh
SEA_BIN=<dir with sea-opt and sea-run> bench/conform/run.py <family-dir> --fuzz 3000 --engine passive
```

fails on any such run. `SeaBed/Tests/Passive.lean` has crafted programs
for the order of failures.

### Printing and elaborating the passive form

`SeaBed/Deep/PassivePrint.lean` prints a passive program as typed
shallow Lean, and `SeaBed/Deep/PassiveElab.lean` elaborates that text,
either by Lean's own elaborator or by a faster manual elaborator that is
checked against it.

**The text.** `sea-bed-gen --passive prog.generic.mlir Prog.lean` writes
one `sea_passive SeaBed.Gen.<name>` command, one item per line with a
leading keyword (`sea_block`, `sea_let`, `sea_check`, `sea_br`,
`sea_cond`, `sea_halt`, `sea_unreachable`). Each block is one def,
`bbI (o : Oracle) (t : ObjTable) <args> <live-ins> : Except Outcome Unit`,
successors first, a branch a call, the values from dominating blocks
passed as parameters. Every right-hand side is in an explicit fragment:
a name, or `@f a₁ … aₙ` with `f` fully qualified and each argument a
name, a literal or a constant; explicit widths, no notation that needs
instance search, no pattern `let`, no proofs. The functions are those of
`PureOp.eval`, `EffOp.value` and `EffOp.guard` (`BinK.eval`,
`Mem.readBytes`, `ObjTable.alloc`, `Guard.load`, ...), or names that
`SeaBed/Deep/PassiveOps.lean` gives to the core's own expressions where
it writes notation or an `if`. Names are a reserved class (`o`, `t`,
`tK`, `rK`, `kI`, `aN`, `vN`, `vN_b`/`_u`/`_i`); `kI` is only for the
check binders, never a parameter or a let. The checks are a `have`
chain `k1 := g1`, `kI := chk k(I-1) gI`, and the block ends in `chk kN
<terminator>`.

The printer leaves out the operand-kind checks (the typed text cannot
express them) and instead types every value: an operand of a type the
op does not accept is an error, so the text exists only where those
checks pass. It requires global single assignment (each slot written in
one place, as a block argument or by the lets of one block, which the
checker's SSA programs satisfy), names a use of a slot in a later block
by the binder of that one write, and reports a slot written in two
places, read before its write, read but never written, or not available
on some path from the entry; also loops, a branch with the wrong number
of values, and constants it cannot write (pointers other than null).
The guards are those of the `check` mode.

**Two elaborators for one `Syntax`.** `set_option sea_passive.mode
"lean"` expands the items by a macro into ordinary `def`s for Lean's
elaborator. The default, `manual`, builds each def directly: each
right-hand side is an instance of a template keyed on its head, its
arguments (which operand, static literals such as widths, constants,
and value literals such as sites), its operand types and its let type;
each template is elaborated once by Lean (`elabTermEnsuringType` in a
context of its operands only) and instantiated by substitution. The
glue (`have` nodes, the check chain, the calls) is built directly; the
def has no level parameters, hints `regular (h + 1)` with `h` the
greatest height of the template, type and glue constants, and is added
by `addDecl` (the kernel checks it), `noncomputable`, with
`enableRealizationsForConst`. Text outside the fragment is an error, and
so is text whose meaning could depend on the context, which Lean's
elaborator sees and the manual one does not: a parameter or let `kI`, a
type that names a binder (any identifier of the reserved class, or with
such a root, `v1.foo`) or is a class, a constant with such a root
(`t.foo`, a field access in Lean), and a template other than the text
as written (`f` applied to the text's arguments, each operand and value
literal its own variable: no coercion).

**What it trusts.** The printed text is a second semantics of the
passive form (the definition stays `Prog.denote`); that the defs mean
`(passivize p).outcome` rests on the printer, which is one line per op
of the core, and on tests. The manual elaborator is checked against
Lean's elaborator on the same text. In every run, on every program
(also those too large for Lean's elaborator):

- **the templates, against Lean:** each template key is elaborated by
  Lean as a one-item `def` (its first item, operands as parameters), and
  its value and type must be `Expr.equal` to the template's instance;
  each template must be the text as written (above), so it means the
  same at every item of its key;
- **the glue, by reading the names back:** each def is walked from its
  `Expr` and the text alone (not from the manual elaborator's own scope
  or levels): its parameters must be the block's binders by name and
  elaborated type, its `have`s the lets by name and elaborated type in
  item order and then `k1 … kN`, and every bound variable at an
  operand, in the check chain and in the terminator's call must be the
  innermost binder whose name is the name in the text, the rule by
  which Lean resolves it; the callee must be `<ns>.bbJ` of the text,
  and each value literal (a site, a check number) the text's literal.
  This is linear in the size of the def;
- **the kernel** checks every def (the `have`s' values against their
  types, the calls against the callees).

Checked only by the differential mode, on programs small enough for
Lean's elaborator: that the def as a whole is `Expr.equal` to Lean's
(`set_option sea_passive.mode "diff"` runs both paths on the same
`Syntax` and compares types, values, hints, level parameters and
safety; it needs `maxRecDepth` and `maxHeartbeats` raised beyond a few
hundred lets; the nki gather N64 program, 10,852 items, passes in 187 s,
nearly all of it Lean's elaborator). What the per-run checks leave to
it: the reducibility hints (computed from the constants' heights), the
glue's fixed terms (`chk`, `cond`, halt and unreachable, elaborated once
by Lean from the macro path's text).
`SeaBed/Tests/PassiveElab.lean` runs the differential check on every op
(the five programs of `SeaBed/Tests/DeepOps.lean`), runs the manual
defs, compiled, against `(passivize p).outcome` on a dozen oracles, and
shows that faults injected into the manual elaborator are caught
(`sea_passive.mutate`, only in mode `diff` or with
`sea_passive.testing`): swapped operands, a wrong table version, a
wrong site and a let `kI` shadowed by a check binder by the glue check
in the default mode; the first two also by the differential check alone; a wrong width
by the glue check and, with it off, by the kernel; a template with
swapped operands by the key check.

**Running it.** Lean runs a command defined in an imported module in
its interpreter, which makes the manual elaborator about seven times
slower per item. `sea-bed-elab` is Lean's frontend with the elaborator
compiled in:

```sh
.lake/build/bin/sea-bed-gen --passive prog.generic.mlir Prog.lean
lake env .lake/build/bin/sea-bed-elab Prog.lean   # or: lake env lean Prog.lean
```

`bench/passive/scale.sh` times both on given programs. On the nki
gather programs (one block each; Lean 4.35.0, `LEAN_NUM_THREADS=8`,
`Elab.async false`):

| program | items | sea-bed-elab: wall, peak RSS | build | key check | addDecl + kernel | manual elaborator in `lean` (interpreter): wall |
|---|---|---|---|---|---|---|
| N64 | 10,852 | 2.5 s, 1.7 GB | 0.11 s | 0.03 s | 0.09 s | 3.1 s |
| N256 | 160,108 | 18.0 s, 2.7 GB | 1.5 s | 0.02 s | 1.5 s | 26.7 s |
| N512 | 320,202 | 34.4 s, 3.9 GB | 3.1 s | 0.03 s | 3.0 s | 52.2 s |

The last column is the same manual elaborator run by `lean`, in Lean's
interpreter (`bench/passive/scale.sh`), not Lean's own elaborator. An item
is one line of the passive text: a let, a check, a block header, a branch
or a halt, so N512's 320,202 items come from about 270,000 ops.

The glue check is not in these rows: at N512 it takes 1.2 s of the
build (wall 33.7 s and 34.4 s in two runs, against 32.6 s without it;
peak RSS unchanged at 3.9 GB). 22 template keys cover all three. From N256 to
N512 (twice the items) the wall time grows 1.9 times; the rest is Lean's parser (about 27 s
at N512) and the 1.3 s it takes to start and import. Generating the same
programs as `do` code and elaborating that took 1401 s and 30 GB at
N512.

## Certificates

`SeaBed.Deep.CertElab` adds, for a one-block program that ends in `halt`,
a shallow term of the block and a theorem, checked by the kernel, that
the term is the program's outcome. Three commands:

```lean
sea_cert_prog <ns> <p>        -- p : Prog, a Lean term
sea_cert_file <ns> "<prog.generic.mlir>"  -- a sea program, parsed and checked
sea_cert_chain <ns> <n>       -- a synthetic chain of n adds, for measurements
```

Scope: one block, ending in `halt`; every op of the core (`PureOp`,
`EffOp`), with a step lemma per op shape (`SeaBed/Deep/Cert.lean`,
`SeaBed/Deep/CertOps.lean`). Operands the op converts are covered: sizes,
lengths and offsets narrower than 64 bits or `i1`, indices of
`sea.ptr.index`, `i1` operands of `sea.icmp`, `sea.zext` and `sea.sext`.
Not covered, with a message: `sea.concat` and `sea.extract` of an `i1`,
`sea.ptr.index` with more than two indices, the keyed, shadow and
key-indexed memories (`KMem`) with `sea.shadow.key`, and `sea.mem.fill`. `SeaBed/Tests/CertOps.lean`
certifies two programs that together use every op and checks that every constructor of
`PureOp` and `EffOp` and every step lemma occurs in a test certificate.

The theorem has the form
`<ns>.cert : ∀ o t, (P.denote o t).map (·.1) = <ns>.bb0 o t`, where `bb0`
is the shallow term and `P` is the term `p` itself for `sea_cert_prog`
(the kernel checks that the builder's encoding `<ns>.A` unfolds to `p`),
and `<ns>.A` for the other two.

Trusted, per command: `sea_cert_prog`, the kernel and `Prog.denote`
only. `sea_cert_file`, also the parser and the checker that produce the
core program, and a check after `<ns>.A` is added
(`SeaBed/Deep/CertCheck.lean`): the value of `A`, with the builder's
list constants unfolded, must be, as a term, the term of that core
program, else an error. The term is written by an encoder kept apart
from the builder (`progExpr`), with raw `Nat` literals as the builder
writes them; the encoder and the comparison are trusted, Lean's
compiler is not. `sea_cert_chain`, the same check against the
generated chain.

The theorems use the standard axioms only. Options: `sea_cert.chunk`
(ops per chunk, default 250), `sea_cert.stats` (counts and times;
kernel times need `Elab.async false`). The builder runs with no
heartbeat limit, as its work grows with the program; the final check is
linear in the program and is not subject to the heartbeat limit.

Cost (Lean 4.35, `Elab.async false`, `sea_cert.chunk` 250): the nki
gather N512 program takes 51 s of kernel time, 72 s wall, 2.9 GB peak
(the final check, which compares `<ns>.A` with the term of the program,
takes 1.3 s and 0.2 GB of it; compiling and evaluating `<ns>.A`, as the
check did before, took 84 s and 1.4 GB); the final check of a crafted
program of 308 blocks and 42,428 ops takes 0.2 s; an
add chain of 102,400 ops takes 16 s of kernel time. For `sea_cert_prog`
the kernel also unfolds `<ns>.A` against `p`; when `p` is a computed term
(not a literal) this costs more than the proof itself, and grows faster than
linearly (an add chain built by `List.range`: 3 s at 1,000 ops, 22 s at 5,000, and a
kernel deep-recursion error at 102,400).

`SeaBed.Deep.CertMultiElab` does the same for programs with several
blocks and any terminators (`br`, `condBr`, `halt`, `unreachable`), as
long as the blocks form a DAG from the entry (the deep embedding has no
loops yet):

```lean
sea_cert_multi_prog <ns> <p>
sea_cert_multi_file <ns> "<prog.generic.mlir>"
```

The shallow side has one def per block, successors first,
`<ns>.bb<k> o t v…` over the block's live-ins (its arguments and the
values of dominating blocks it or its successors read), and a branch is
a call of the target's def. The proof has one theorem per block,
`<ns>.run<k>`: from any environment that holds the live-ins, every fuel
of at least the block's rank (the number of blocks on its longest path to an end) gives the
block's def. The statement and what is trusted are as for the one-block
commands. The builder refuses, with a message, what the proof does not
cover: a loop, an unreachable block, an entry block with arguments, a
slot written twice or out of range, results or arguments that do not
increase, a live-in inside a block's result or argument range, a
missing branch target, a read not written on every path, wrong arity or
argument types, a condition that is not `i1` (`Bool`). Cost: per block and edge about 3 ms of kernel time with 8
live-ins, plus a term quadratic in the live-ins of a block (about
0.8 µs times their square, per edge).

`bench/passive/cert.sh <out-dir> <prog.mlir | chain:N>...` times the
certificate of programs and chains (see the script for `SEA_BIN`, `MULTI`, `CHUNK`,
`ASYNC`); run `lake build sea-bed-elab` first.

## Build

```sh
lake build
lake build sea-bed-gen sea-bed-run sea-bed-elab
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
only resolves and checks the program. A program with a `sea.fp` op passes
the check and is then refused (Floats, above).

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
