-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import SeaBed.Deep.Syntax
import SeaBed.Deep.Parse
import SeaBed.Deep.Check
import SeaBed.Deep.Core
import SeaBed.Deep.Denote
import SeaBed.Deep.KernelRfl
import SeaBed.Examples.Deep
import Manual.Shallow

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open SeaBed SeaBed.Deep

set_option verso.code.warnLineLength 90
set_option verso.docstring.allowMissing true

#doc (Manual) "The deep embedding" =>

In the deep embedding a sea program is a value of type `Prog`, and its
meaning is the `Sea` computation `Prog.denote` assigns to it. This chapter
describes the data types, the denotation, the path from an MLIR file to a
`Prog`, and how sea-bed tests the result against `sea-run`.

Sources:
[`SeaBed/Deep/Syntax.lean`](source/SeaBed/Deep/Syntax.lean.html),
[`Parse.lean`](source/SeaBed/Deep/Parse.lean.html),
[`Check.lean`](source/SeaBed/Deep/Check.lean.html),
[`Core.lean`](source/SeaBed/Deep/Core.lean.html),
[`Denote.lean`](source/SeaBed/Deep/Denote.lean.html),
[`SeaBed/Examples/Deep.lean`](source/SeaBed/Examples/Deep.lean.html).

# From text to a core program

sea-bed reads programs in MLIR's _generic form_, which `sea-opt` prints with
`--mlir-print-op-generic`. In this form every op is written the same way: a
quoted name, operands, attributes and a type. Here is the first program of
the previous chapter in generic form. The long type signatures are wrapped
to fit the page.

```lean
def Demo.text : String := r#""builtin.module"() ({
  "sea.program"() <{sym_name = "round_trip"}> ({
    %0 = "sea.nondet"() <{callee = "nd_u64", site = 0 : i64}> : () -> i64
    %1 = "sea.const"() <{value = 8 : i64}> : () -> i64
    %2 = "sea.alloca"(%1) <{align = 8 : i64, site = 1 : i64}>
      : (i64) -> !sea.ptr<64>
    %3 = "sea.mem.nondet"() <{name = "m", site = 2 : i64}>
      : () -> !sea.mem<!sea.ptr<64>, i8>
    %4 = "sea.store"(%3, %2, %0) <{inplace}>
      : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i64)
        -> !sea.mem<!sea.ptr<64>, i8>
    %5 = "sea.load"(%4, %2)
      : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i64
    %6 = "sea.icmp"(%5, %0) <{predicate = 0 : i64}> : (i64, i64) -> i1
    "sea.assert"(%6) : (i1) -> ()
    "sea.halt"() : () -> ()
  }) : () -> ()
}) : () -> ()
"#
```

Two steps turn this text into a `Prog`.

The parser, `parsePrograms`, reads the text into a small generic syntax tree
(`Program`): values and blocks are still names, and an op is a name with
attributes. The parser knows the sea types but no sea op.

The checker, `checkProgram`, resolves the tree into the _core_. It gives
every SSA value a slot number and every block an index, and decodes each op
once into a constructor that carries the op's widths, sites and predicate.
It rejects what the semantics does not cover: an unsupported op or type, a
cycle of blocks (a CFG loop), a branch to a missing block. A `sea.loop` is
not a cycle: the blocks of its body become blocks of the core, after the
program's own, and the loop ends the block it is in. Its summary regions,
`inv` and `post j`, are checked as `sea-mlir`'s verifier checks them and kept
in the loop's terminator, each a block of pure ops with slots of its own; the
denotation does not run them, as `sea-run` does not. A `sea.box.all` also
ends its block, and the ops after it form a new block of the core, after the
others; its body is kept in the terminator (`Term.box`) with slots of its own,
into which the run copies the outer values the body reads. A `sea.box.set`
does not end its block: it is one op with an effect (`EffOp.boxSet`,
`EffOp.kboxSet`) whose operands include the outer values its body reads.
It also checks types:
the kind and width of every operand and result, the arguments of every
branch, and that every use of a value is dominated by its definition.

For the text above the two steps produce the following core program. The
`#guard` line runs the compiled parser and checker and compares their result
with the literal.

```lean
def Demo.core : Prog :=
  { slots := 7
    blocks := #[{
      params := []
      observe := []
      body := [
        .eff (some 0) (.nondet 64 0) [] true "3:10",
        .pure 1 (.const (.bv 64 8#64)) [] true "4:10",
        .eff (some 2) (.alloca 1) [1] true "5:10",
        .eff (some 3) (.memNondet 2) [] false "7:10",
        .eff (some 4) (.store 8 false) [3, 2, 0] false "9:10",
        .eff (some 5) (.load 8) [4, 2] true "12:10",
        .pure 6 (.icmp .eq 64) [5, 0] true "14:10",
        .eff none (.check 0) [6] false "15:5"]
      term := .halt "16:5" }] }

#guard Examples.Deep.checked Demo.text == some Demo.core
```

Read one line: `.eff (some 4) (.store 8 false) [3, 2, 0] false "9:10"` is an
op with an effect, whose result goes to slot 4. The op is a store of eight
bytes, not tracked. Its operands are slots 3, 2 and 0: the memory, the pointer
and the value. `observe` lists the block arguments a trace logs, with their
locations. The last two fields serve value traces, described below: whether a
trace logs the result, and the op's line and column in the file.

# The core

A program is an array of blocks and a number of slots.

{docstring SeaBed.Deep.Prog}

{docstring SeaBed.Deep.CBlock}

{docstring SeaBed.Deep.Term}

{docstring SeaBed.Deep.Instr}

Ops come in two classes. A _pure op_ computes its result from its operands
and nothing else. An _op with an effect_ reads the oracle, reads or extends
the object table, or can end the run.

{docstring SeaBed.Deep.PureOp}

{docstring SeaBed.Deep.EffOp}

## Values are dynamically typed

A run keeps its SSA values in an environment, an array of `Val` indexed by
slot.

{docstring SeaBed.Deep.Val}

`Val` is a sum of the types the shallow embedding uses, plus `poison`, the
content of a slot that nothing has written. Each op tests the kind of its
operands when it runs. If an operand has the wrong kind, or is `poison`, the
run ends as `stuck`.

The checker rules these cases out, so in a checked program the tests always
pass. The denotation keeps them anyway. A checker bug then shows up as a
`stuck` run, which a comparison with `sea-run` reports, and not as a value
of some arbitrary type. The alternative is an intrinsically typed core, in
which ill-typed programs cannot be written. Its typed contexts would have to
be built and indexed at run time, for programs with hundreds of thousands of
values, so sea-bed checks types once and tests kinds dynamically.

# The denotation

`Prog.denoteAt` is the specification of the deep embedding, and
`Prog.denote`, its form for loop-free programs, the one that most of this
manual uses. Everything else in this manual is defined or proved against
them.

{docstring SeaBed.Deep.Prog.denoteAt}

{docstring SeaBed.Deep.Prog.denote}

It runs the program from block 0 in an environment of `poison` slots, in the
frame of the program (`.top`; a loop body runs in the frame of its loop):

```lean
example (p : Prog) (lf : Nat) :
    p.denoteAt lf = p.denoteBlocks lf p.blocks.size .top 0 p.env0 := rfl
```

Three small functions do the work. `PureOp.eval` computes a pure op on a
list of values, and `EffOp.denote` runs an op with an effect. Each of their
cases decodes the operands and applies the shallow function for the op. For
a load:

```lean
example (n : Nat) (m p : Val) (k : Val → Sea Unit) :
    (EffOp.load n).denote [m, p] k = (do
      let x ← Sea.load n (← liftE m.getMem) (← liftE p.getPtr)
      k (.bv (8 * n) x)) := rfl
```

`denoteBody` runs the ops of a block in order, each writing its result slot:

```lean
example (i : Instr) (is : List Instr) (env : Env) (k : Env → Sea Unit) :
    denoteBody (i :: is) env k =
      i.denote env fun env => denoteBody is env k := rfl
```

`Prog.denoteBlocks` runs a block's body and then its terminator. A branch
binds the target's arguments (`Prog.enter`) and continues with the target
block.

Two design choices shape these definitions.

*Blocks recurse on fuel.* The checker rejects cycles of blocks, so a run of
the program, or of one iteration of a loop body, visits at most as many
blocks as the program has. `denoteBlocks` takes that number as fuel
and recurses on it; each branch uses one unit, and a run that exhausts the
fuel is `stuck`. The recursion is structural, so Lean's kernel can unfold a
denotation. A value that a block uses from a dominating block needs no
special treatment: it is still in the environment.

*The denotation is written in continuation style.* `EffOp.denote` takes the
rest of the program as an argument `k` and binds the shallow op directly to
it, as a `do` block does. It could instead return a `Val` for the caller to
bind. That version would be the same program only up to the monad laws. In
continuation style the denotation of a program unfolds, by computation
alone, to the term that the generator writes for it.

## The denotation unfolds to the shallow program

The generator `sea-bed-gen` writes a core program as shallow Lean, one `def`
per block. For the example it writes the following definition; it differs
from the hand-written `Demo.roundTrip` of the previous chapter only in its
names, its type annotations and the final `pure ()`.

```lean
def Demo.bb0 : Sea Unit := do
  let v0 : BitVec 64 ← Sea.nondet 64 0
  let v1 : BitVec 64 := 8#64
  let v2 : Ptr ← Sea.alloca v1 1
  let v3 : Mem ← Sea.memNondet 2
  let v4 : Mem ← Sea.store 8 v3 v2 v0
  let v5 : BitVec 64 ← Sea.load 8 v4 v2
  let v6 : Bool := v5 == v0
  Sea.check 0 v6
  pure ()
```

The denotation of the core program equals this definition, and the proof is
definitional equality. The tactic `kernel_rfl` hands the equation to Lean's
kernel without asking the elaborator first; the elaborator's own check
unfolds definitions with heuristics tuned for small terms and takes minutes
on a denotation.

```lean
theorem Demo.core_denote_gen : Demo.core.denote = Demo.bb0 := by
  kernel_rfl
```

From here the safety proof of the shallow program transfers to the deep one.

```lean
theorem Demo.core_denote : Demo.core.denote = Demo.roundTrip := by
  rw [Demo.core_denote_gen]
  simp [Demo.bb0, Demo.roundTrip]

theorem Demo.core_safe : Sea.Safe Demo.core.denote :=
  Demo.core_denote ▸ Demo.roundTrip_safe
```

This route works for small programs only. The kernel unfolds the whole
denotation, and its cost grows faster than the program: 2.9 s for a
straight-line program of 100 ops, 25.7 s for 400, and more than 140 s for
1,600. The chapter on certificates proves the outcome of the program equal to
a shallow term instead, with a proof whose kernel time grew about linearly in
the measurements.

The theorems above are about the literal `Demo.core`, not about the text. The
parser and the checker call `partial def`s, which the kernel cannot unfold, so
no proof can compute what a file parses to. The link from the text to the
literal is the `#guard` shown earlier: a run of the compiled parser and
checker.

# The evaluator

The denotation is a good specification and a poor program. Compiled, it
nests one closure per op and grows the stack with the length of the run.
`Prog.run` is the same run written as loops: the oracle and the object table
are explicit arguments, and every recursive call is a tail call.

{docstring SeaBed.Deep.Prog.run}

{docstring SeaBed.Deep.Prog.run_eq_denote}

The theorem holds for every program, so the compiled evaluator can stand in
for the denotation in tests.

```lean (name := runZero)
#eval (Demo.core.run Oracle.zero .empty).toBool
```
```leanOutput runZero
true
```

The executable `sea-bed-run` wraps the parser, the checker and `Prog.run`.
It runs a file on the all-zero oracle and on each input file it is given,
and prints the status of each run in `sea-run`'s words. With `--trace` it
uses `Prog.runTr`, which also logs every integer and pointer value (in a `sea.box.all` body only the
integers, as `sea-run`) as it is
computed, with the op's location. `Prog.runTr_fst` proves that tracing does
not change the outcome.

With a `sea.loop` or a `sea.box.all`, the evaluator is `Prog.runAt lf` and
the traced one `Prog.runTrAt lf`, with every loop cut after `lf` iterations
per entry and every box after `lf` indices;
`sea-bed-run --loop-fuel` sets `lf` (default 1,000,000).

{docstring SeaBed.Deep.Prog.runAt_eq_denoteAt}

The evaluator runs the shallow `Mem` unchanged: a memory is a chain of
closures, and a load walks the stores before it. This is fast enough. On the
largest benchmark program, with 270,000 ops, `sea-bed-run --trace` takes
8.5 s, of which 2.2 s is parsing; `sea-run --trace` takes 4.0 s.

# Conformance with sea-run

The semantics is only as good as its agreement with the reference. The
script
[`bench/conform/run.py`](source/bench/conform/run.py.html) checks that
agreement on a family of benchmark programs. For each program it runs
`sea-run` and sea-bed on the same inputs and compares the results.

The inputs are the all-zero oracle and a corpus that `sea-run`'s fuzzer
writes. Most benchmark programs end by assuming the negation of their
property, so random inputs tend to stop at an early assumption, having
computed little. The option `--reach` adds inputs that reach the checks the
fuzzer missed: it asks `sea-vc` and a solver for a model of each such check,
maps the model back to sea-bed's input keys, and keeps it if `sea-run`
confirms that it reaches the check.

The comparison has two strengths. By default the script compares only the
final status of each run, which says little when most runs are blocked. With
`--values` it compares the value traces of the two runs: every integer and
pointer value, in order, with its location, then the place where the run
ended, then the status. It reports the first divergence.

One class of runs is set apart. When `sea-run` warns that a load, a `memmove`
or an `is_modified` read an earlier memory version, the two semantics may
differ by design, as the overview explains. The script counts such runs
separately and does not fail on them.

The script can drive sea-bed in three ways (`--engine`). The engine `gen`
generates shallow Lean with `sea-bed-gen` and elaborates it. The engine `deep`
calls `sea-bed-run`. The engine `passive` also runs the passive form of the
next chapter and fails on any run where it differs from the evaluator
`Prog.run`.
