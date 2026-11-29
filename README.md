<p align="center">
  <img src="docs/assets/banner.svg" alt="sea-bed: the sea dialect in Lean" width="640">
</p>

<p align="center">
  <b>A formal, readable semantics of sea-mlir's <code>sea</code> dialect, in Lean.</b><br>
  Shallow and deep embeddings · passive form · certifying compiler · conformance with sea-run
</p>

<p align="center">
  <a href="https://seahorn.github.io/sea-bed/"><img src="https://img.shields.io/badge/docs-seahorn.github.io%2Fsea--bed-blue" alt="Documentation"></a>
  <a href="https://github.com/seahorn/sea-bed/actions/workflows/ci.yml"><img src="https://github.com/seahorn/sea-bed/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache--2.0%20WITH%20LLVM--exception-green" alt="License: Apache-2.0 WITH LLVM-exception"></a>
  <a href="https://github.com/seahorn/sea-mlir"><img src="https://img.shields.io/badge/semantics%20of-sea--mlir-lightgrey" alt="sea-mlir"></a>
</p>

---

sea-bed gives the `sea` MLIR dialect of
[sea-mlir](https://github.com/seahorn/sea-mlir) a semantics in Lean. It
explains what a sea program means in a way that is fully formal, yet not
tangled in the C++ of sea-mlir's interpreter `sea-run`: the meaning of most
ops is a few lines of Lean, with its undefined behavior and its outcomes
(a failed assert, a memory error, a blocked path) written out. The manual
chapter [The sea dialect in Lean](https://seahorn.github.io/sea-bed/#sea-dialect)
walks through the ops for readers of sea-mlir.

sea-run remains the reference semantics; sea-bed is checked against it by
running both on a corpus of programs and comparing the outcomes. On top of
the semantics, sea-bed has:

- **a shallow embedding** (`SeaBed/Shallow`): each sea program is readable
  `do` code in a small monad (nondeterminism, `assume`, `assert`, memory).
  It runs, so it can be compared with `sea-run`, and Lean's `vcgen` tactic
  generates its verification conditions;
- **a deep embedding** (`SeaBed/Deep`): an AST of imported sea programs and
  a denotation into the shallow embedding;
- **a passive form** and **a certifying compiler**: for a loop-free
  program, the compiler produces a shallow term with a kernel-checked
  proof that the term has the program's outcome.

sea-bed follows sea-run with one exception: memory is version-indexed (a
load reads the version it is given, as in sea-vc); sea-run reads the
current contents and agrees when no earlier version is read after a
clobber. Programs are abstract: pointers are (object, offset) pairs, and
memory-safety violations are outcomes, not assumptions.

Status: experimental.

The manual, at <https://seahorn.github.io/sea-bed/>, explains the design:
the two embeddings, the passive form, certificates and what each path
trusts. Its source is in `docs/verso`; build it with
`python3 docs/verso/build.py` (see `docs/verso/README.md`). The release
notes are in [docs/Release.md](docs/Release.md).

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
`SeaBed/Tests/DeepOps.lean` use every value for that reason). The Certificates section
below gives that equation for large programs; how to prove the safety of
the resulting term for the large benchmark programs is open.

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
`sea.ptr.index` with more than two indices. `SeaBed/Tests/CertOps.lean`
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
long as the blocks form a DAG from the entry (the semantics has no loops
yet):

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

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md): the build and checks, Conventional
Commits, and how changes are published and reviewed.

## License

sea-bed is licensed under the Apache License v2.0 with LLVM Exceptions
(`Apache-2.0 WITH LLVM-exception`); see [LICENSE](LICENSE).
