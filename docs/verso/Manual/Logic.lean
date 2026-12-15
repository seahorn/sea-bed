-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import SeaBed.Shallow.Holds
import SeaBed.Shallow.Loop
import SeaBed.Shallow.LoopWriteMulti
import SeaBed.Sym.Deep
import SeaBed.Deep.NoPtr

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open SeaBed

set_option verso.code.warnLineLength 90
set_option verso.docstring.allowMissing true

#doc (Manual) "A program logic for runs" =>

This chapter describes `Sea.Holds`, one small program logic for facts about
a single run of a shallow program, and its loop rule. It is the common
ground of three ways the library used to state such facts, and the one
place where a unary fact about a loop does its induction on the fuel.

Sources:
[`SeaBed/Shallow/Holds.lean`](source/SeaBed/Shallow/Holds.lean.html),
[`Loop.lean`](source/SeaBed/Shallow/Loop.lean.html) (section "The loop
rule"), with checks in
[`SeaBed/Tests/Holds.lean`](source/SeaBed/Tests/Holds.lean.html).

# The problem

The library proves _unary_ facts about runs: a property of how one run
ends, as opposed to a relation between two runs. It states them in
three dialects.

- *Hoare triples* of `Std.WP`, written `⦃P⦄ x ⦃Q; Qe⦄`, with a `@[spec]`
  lemma for each op, so that `vcgen` can prove them. `Sea.Safe` is one.
- *Run equations*: "if `(body x s).run' v t = .ok (.next s', t')` then
  …", quantified over the oracle view `v`, the tables `t` and `t'`, and the
  states. The theorems about loops that write memory take five or six such
  premises.
- *`SafePost`* of the symbolic rules (`SeaBed.Sym.Deep`): the run of `x`
  ends with `Q` or is blocked.

They say the same kind of thing, and each loop theorem proved its fact by
its own induction on the fuel of `Sea.loopFrom`: `loopSafe_of_inductive`,
`loop_exit_post`, `painted_loop_count`, `tile_effect` and
`SafePost.loopFrom_bind` each had one, about fifteen lines, each a copy of
the same case split on how an iteration ends. Further facts (program-wide
facts about memories, write sets) would add more.

# What `Holds` means

`Holds x Q Qe o t` says how the run of `x` on oracle `o` from object table
`t` ends: normally with a value and table that satisfy `Q`, or in an
outcome that satisfies `Qe`.

{docstring SeaBed.Sea.Holds}

A run of `Sea` is deterministic once the oracle and the table are fixed, so
`Holds` is a predicate on one end of one run; there is nothing to
quantify over. The outcome condition `Qe` sees every way a run can stop
early:

:::table +header
*
  * The run ends with
  * `Holds x Q Qe o t` asks
*
  * `.ok (a, t')`, a normal end
  * `Q a t'`
*
  * `.error .blocked`: an assume of false, `sea.unreachable`, or the fuel cut of a loop
  * `Qe .blocked`
*
  * `.error (.failed site)`: an assert of false
  * `Qe (.failed site)`
*
  * `.error (.memError k)`: a null or out-of-bounds access
  * `Qe (.memError k)`
*
  * `.error .limit`: a step with no abstract meaning
  * `Qe .limit`
*
  * `.error .stuck`: a state sea-run cannot reach
  * `Qe .stuck`
:::

The postcondition `Q` sees the value and the table at the end, not the
oracle: the oracle is fixed for the run and a reader cannot change it, so a
fact about the oracle is a fact about `o`, which `Q` can name.

# The three dialects as instances

Each of the old forms is `Holds` with a particular `Qe`, or `Holds` read in a
particular way.

:::table +header
*
  * Form
  * As `Holds`
  * Theorem
*
  * triple `⦃P⦄ x ⦃Q; Qe⦄`
  * `∀ o t, P o t → Holds x (fun a => Q a o) Qe o t`
  * `Sea.triple_iff_holds`
*
  * `Sea.Safe x`
  * `∀ o t, Holds x (fun _ _ => True) Outcome.Benign o t`
  * `Sea.safe_iff_holds`
*
  * run equations
  * `Holds x Q Qe o t`, read as: every normal end satisfies `Q`, every outcome `Qe`
  * `Sea.holds_iff_run`
*
  * `SafePost x Q o t`
  * `Holds x Q (fun e => e = .blocked) o t`
  * `SafePost` is defined so
:::

{docstring SeaBed.Sea.triple_iff_holds}

`SafePost` is a definition, not an abbreviation: the tactics of
`SeaBed.Sym.DeepTactic` recognize goals by their head symbol, and they unfold
reducible definitions as they go, so an abbreviation would let `SafePost`
disappear under them. It is equal to the `Holds` instance by definition
(`safePost_iff_holds` is `Iff.rfl`).

A fact on run equations with `Qe` true is exactly the old premise style;
the helpers `Holds.intro`, `Holds.ok` and `Holds.error` go between the two
at a single run.

# The rules

The rules are those of straight-line code. Each is a short lemma; the
sequence rule is an equivalence.

- *Return*, `Holds.pure`: `Q a t` gives `Holds (pure a) Q Qe o t`.
- *Sequence*, `holds_bind`: `Holds (x >>= k) Q Qe o t` is
  `Holds x (fun a t' => Holds (k a) Q Qe o t') Qe o t`.
- *Consequence*, `Holds.mono`: weaken `Q` and `Qe`.
- *Conjunction*, `Holds.and`: two facts about the same run hold together.
  This needs no frame argument because the run is deterministic.
- *Effects*: `Holds.nondet` (the value is the oracle's), `Holds.assume` (a
  false condition must be allowed by `Qe .blocked`), `Holds.check` (a false
  condition must be allowed by `Qe (.failed site)`).
- *Context*, `holds_atCtx`: running under a context is running on the
  shifted oracle.

# The loop rule

A loop `Sea.loopFrom body x fuel n s` runs iteration `n` from state `s`,
iteration `n + 1` from the state it continues with, and so on, at most
`fuel` times. Iteration `i` runs the body on the oracle shifted by
`[.iter i]`. The loop rule names each point between two iterations a
_head_, numbered by the iteration that starts there:

![The loop rule: the heads with the invariant, one iteration and its three ends, the fuel cut](loop-rule.svg)

_The heads of a loop and one iteration from head `n`. Every head the loop
reaches is in `Reach`; the fuel can run out at any of them._

The invariant `inv : Nat → S → ObjTable → Prop` is a predicate on heads:
the head index, the state and the table. The obligation is one `Holds` of
the body, at the view of that iteration, with the postcondition
`StepPost inv Q n`: a `next s'` must satisfy `inv (n + 1) s'` at the
table it ends with, an `exit e` must satisfy `Q`. Outcomes of the body must
satisfy `Qe`, and the fuel cut is the outcome `blocked`, so the rule asks
for `Qe .blocked`: partial correctness, as for safety.

{docstring SeaBed.Sea.StepPost}

{docstring SeaBed.Sea.Holds.loopFrom}

`Holds.loop` is the rule for `Sea.loop`, the loop from head 0, and
`Holds.loopFrom_anyOracle` asks for the obligation on every oracle view,
which is what a proof that does not look at the oracle gives.

The head index is what lets an invariant relate the state to the number
of iterations run so far ("the counter is `n`", "the first `n` tiles are
written") without a counter in the state. There is no separate ghost
accumulator: a fact that grows over the iterations, such as the set of
cells written so far, is part of the invariant, stated in terms of the
head index or of the state.

## Reachable heads

`Sea.Reach body x o n0 s0 t0` is the set of heads the loop reaches from
head `n0` in state `s0` with table `t0`, on oracle `o`: the start, and the
`next` state and table of an iteration from a reached head. It does not
depend on the fuel.

{docstring SeaBed.Sea.Reach}

It is the strongest invariant, in two senses. Every end of the loop comes
from a reached head: a normal end is an exit of an iteration from one, an
outcome is the fuel cut or an outcome of an iteration from one
(`Reach.loopFrom`, an instance of the loop rule with `inv := Reach`).
And every invariant whose obligation holds contains it: the invariant holds
at every head the loop reaches (`Reach.head`, by induction on `Reach`, not on
the fuel). The second is the form a later theorem needs when it asks what
holds at the start of each iteration, regardless of how the loop ends.

{docstring SeaBed.Sea.Reach.head}

The rule and `Reach` use no axioms:

```lean (name := axLoop)
#print axioms Sea.Holds.loopFrom
```
```leanOutput axLoop
'SeaBed.Sea.Holds.loopFrom' does not depend on any axioms
```

# A worked example: the written set of a loop

![The written set of a loop: each iteration paints its cells, the exit memory is painted on their union](painted-loop.svg)

_What `Painting.loop_count` verifies: a memory painted on `U`, iteration
`r` painting the cells `W r`; at the exit `e`, the memory is painted on
`U` and every `W r`, `r < count e`, and is the start memory elsewhere._

`painted_loop_count` says that a loop whose iteration `r` paints the cells
`W r` adds the cells `W r`, `r < count e`, to the set a memory is painted
on, for the exit `e` the run takes. Its statement is in the run-equation
dialect and is unchanged:

{docstring SeaBed.LoopWrite.painted_loop_count}

Before, its proof stated a stronger lemma over `loopFrom` from every
head, and proved that by induction on the fuel:

```
have key : ∀ fuel n s o t e t', inv s →
    Painted paint m0 (fun o k => U o k ∨ ∃ r < rank s, W r o k) (mem s) →
    (loopFrom body x fuel n s).run' o t = .ok (e, t') →
    Painted paint m0 (fun o k => U o k ∨ ∃ r < count e, W r o k) (emem e) := by
  intro fuel
  induction fuel with
  | zero => intro n s o t e t' _ _ h; cases h
  | succ fuel ih =>
    intro n s o t e t' hs hp h
    rw [run'_loopFrom_succ] at h
    cases hb : (body x s).run' (o.shift [.iter n]) t with
    | error e' => rw [hb] at h; cases h
    | ok p =>
      obtain ⟨a, t₁⟩ := p
      rw [hb] at h
      cases a with
      | next s' => refine ih (n + 1) s' o t₁ e t' (hind _ _ _ _ _ hs hb) ?_ h
                   -- the painted set grows by W (rank s)
      | exit e' => -- the exit memory is the painted memory
```

Now the proof lives in `Painting.loop_count`, over any `Painting`, and
`painted_loop_count` is its instance for `Painted.painting`. It names the
invariant and the exit condition, and the case split on how an iteration
ends is the rule's:

```
refine loop_exit_post body x
  (fun s => inv s ∧ P.painted (fun o k => U o k ∨ ∃ r < rank s, W r o k) (mem s))
  (fun e => P.painted (fun o k => U o k ∨ ∃ r < count e, W r o k) (emem e))
  ?_ ?_ fuel s0 o t e t' ⟨hs, P.congr hp ?_⟩ h
· -- a continuing iteration: the painted set grows by W (rank s)
· -- an exit: the exit memory is the painted memory
· -- the start: nothing is painted below rank 0
```

`loop_exit_post` is the loop rule read on run equations, with an
invariant that ignores the head index and the table, `Q e _ := post e`, and
`Qe` true:

{docstring SeaBed.LoopWrite.loop_exit_post}

`tile_effect` is proved with `Holds.loopFrom` directly; its invariant says
that the memory at a head is the initial memory set on the prefix of the
tiles written so far. `loopSafe_of_inductive` is the rule with `Q` true and
`Qe = Outcome.Benign`, and `SafePost.loopFrom_bind` is the rule with
`Qe e := e = .blocked` followed by the sequence rule. The shadow and masked
forms of the tiling theorems already went through `loop_exit_post`.

A smaller example, with the head index in the invariant: a loop that
counts to `k` and asserts `i ≤ k` in each iteration ends with `k`, or is
cut. Its invariant at head `n` is `i = n ∧ i ≤ k`.

```lean
namespace Logic.Demo
open Sea

def countBody (k : Nat) (_ : Unit) (i : Nat) :
    Sea (LoopStep Nat Nat) := do
  Sea.check 1 (decide (i ≤ k))
  if i < k then pure (.next (i + 1)) else pure (.exit i)

theorem count_holds (k fuel : Nat) (o : Oracle) (t : ObjTable) :
    Holds (loop fuel (countBody k) () 0) (fun e _ => e = k)
      (fun e => e = .blocked) o t := by
  refine Holds.loop (inv := fun n i _ => i = n ∧ i ≤ k)
    (fun n i t h => ?_) rfl ⟨rfl, Nat.zero_le k⟩
  refine Holds.bind (Holds.check (fun _ => ?_)
    (fun hf => by simp [h.2] at hf))
  by_cases hlt : i < k
  · simp only [hlt, ↓reduceIte]
    exact ⟨by omega, by omega⟩
  · simp only [hlt, ↓reduceIte]
    show i = k
    omega

end Logic.Demo
```

# An invariant of the deep semantics

The loop rule is about one loop of a shallow program. A deep program
(`SeaBed.Deep.Prog`, a program read from MLIR) is run by one interpreter,
so a fact about every value of every run can be proved once over that
interpreter and reused for each property. In one sentence:

_If every op, given operands with property `P`, can only produce values
with `P`, then every value a run ever holds has `P`._

Sources:
[`SeaBed/Deep/Invariant.lean`](source/SeaBed/Deep/Invariant.lean.html),
[`SeaBed/Deep/NoPtr.lean`](source/SeaBed/Deep/NoPtr.lean.html), with checks
in [`SeaBed/Tests/DeepInvariant.lean`](source/SeaBed/Tests/DeepInvariant.lean.html).

## What is asked of a property

A property is a predicate `P : Val → Prop` on run-time values. A run keeps
its values in an environment, one value per SSA slot, so "every value a
run holds" means every slot of every environment it reaches.

The obligation is per op, and it is local: on operands that satisfy `P`,
the value the op computes satisfies `P`, at every oracle and table. An op
that fails needs nothing: the run stops there and holds no new value. For
an op with an effect the obligation is a `Holds`, with `Q` "the value has
`P`" and `Qe` true:

{docstring SeaBed.Deep.EffOp.Keeps}

A property that is about one kind of value is `True` on every other kind.
An op whose result is of another kind then has nothing to prove: an
integer add, a comparison, a pointer offset, a load. For "no memory holds a
pointer", only the ops that make a memory carry content: the memory
nondet, store, memset, memmove, memhavoc, fill, box set, select of two
memories, reset of the modified marks. That is why a memory-only property
is cheap: of the sixty-odd ops, about a dozen make a data byte memory, and
one case split disposes of the rest.

Besides the ops, a run makes a few values itself: the empty slot
(`poison`) that a loop body and a box body start from, the index values of
a box and its `i1` result, and a 1-bit vector that a loop's state reads
from an `i1`. `GlueVals P` asks that these have `P`; for a property of
memories they are all `True`.

The ops in question are those of a set of blocks `B` that is closed under
the terminators' successors. `B` is every block for a fact about a whole
program, or the blocks of one loop body: a loop body is a region of its
own, entered only at its head, so a fact about the body needs nothing of
the code around the loop.

## What the theorem gives

`Prog.Reaches` names every environment a run of the evaluator reaches:
after every prefix of a block's ops, through each terminator, in every
loop body at every iteration from a head the loop reaches (`Sea.Reach`),
and in every box body at every trip the box reaches (`Sea.BoxReach`). The
theorem says all of them have `P`:

{docstring SeaBed.Deep.Prog.reaches_all}

What a run computes has `P` too: in a loop body, the next state or the
exit. For a loop of the program, the state at every head it reaches and its
exits have `P` (`Prog.loop_head_all`, `Prog.loop_all`). The proof is one
induction over the evaluator's blocks; a loop is the loop rule above with
the invariant "the state has `P`", whose obligation is the induction
hypothesis for the body. A box needs no invariant over its trips: each
trip starts again from the box's environment and its indices. Boxes have
their own small rule, `Sea.Holds.boxFrom`, with `Sea.BoxReach` its
strongest invariant, as `Sea.Reach` is the loop rule's.

The theorem is stated over the evaluator (`Prog.runBlocks`), which has the
oracle and the table as arguments, and carried to the denotation by the
theorem that the two agree (`Prog.denoteBlocks_all`).

## Example: no pointer in memory

`MemNoPtr` holds of a value unless it is a data byte memory in which some
cell holds a piece of a stored pointer. Only `sea.store` of a pointer can
put one there, so a program without one keeps every memory free of
pointer pieces, wherever a run goes:

{docstring SeaBed.Deep.Prog.reaches_noPtr}

The same theorem applied to a loop body gives the per-loop fact that the
loop-write theorems need, whatever the program does outside the loop:

{docstring SeaBed.Deep.Prog.loop_head_noPtr}

For instance, a loop that memsets the memory in its state, in a program
that stores a pointer after the loop, keeps the state pointer-free at every
head (`loopy_head` in the tests; `Prog.noPtrOpsOn` checks the body's
blocks, by `decide`). The obligations of the memory ops are the existing
lemmas (`Mem.noPtr_writeBytes`, `LoopWrite.noPtr_memset`,
`Mem.noPtr_fillCells`, `Mem.noPtr_setRun`) and two new ones, for
memmove and memhavoc.

Two limits of the shape. `GlueVals` makes `P` true of every `i64` and
every bool a run makes, so a property of the integers' range (a bound on
an index, say) does not fit, and `P` is a property of one value, so it
cannot see the object table.

A property whose obligation depends on more than the kinds of the operands
does not fit as directly. "No null pointer is ever stored" would ask of
`sea.store` of a pointer that its operand is not null, and the obligation
is stated for every operand with `P`; `P` would then have to say of every
pointer that it is not null, which `sea.ptr.null`, and a pointer load of a
zeroed cell, do not keep. That needs a property of pointers that the
program keeps, or a relational argument.

# What the logic does not cover yet

The logic is for unary facts. Two kinds of reasoning stay with their own
proofs for now:

- *Two runs in lockstep.* That a loop ignores some oracle keys
  (`loopFrom_ignores`), that a loop runs as a counted loop
  (`loopFrom_sim`), and that the tail-recursive evaluator agrees with the
  definition (`loopFromTR_eq`) relate two loops iteration by iteration. One
  simulation rule over two loops would serve them all. Refinement
  (`Refines.loopFrom`, already compositional) and fuel monotonicity
  (`loopFrom_fuel_mono`) are of a different shape and stay as they are.
  The soundness of the summary (`summaryIterPost_covers`) is relational too:
  it can be phrased with the loop rule, but only with an invariant that
  carries "or the summary already fails", which makes the proof longer, so
  it keeps its own induction.
- *Write sets.* The cells a run writes, declared per instruction as a
  footprint, with a frame theorem for the cells outside it.

Until then, a theorem that does its own induction on the fuel, on a body
or on blocks says in its docstring why the loop rule does not apply: that
it relates two runs, or that it is about the deep semantics. A
new one follows the same rule (the contributing guide, `CONTRIBUTING.md`).
