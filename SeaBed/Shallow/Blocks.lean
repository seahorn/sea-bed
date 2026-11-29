-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Monad

/-!
# Blocks and join contracts

A sea program is a control-flow graph of blocks. In the shallow embedding
each block is a Lean function from its arguments to `Sea Unit`, written as
ordinary `do` code, and a branch is a tail call to the target block. This
module fixes how such programs are proved safe with `vcgen` so that the
work grows linearly with the number of blocks, for programs without loops.

## The problem

`vcgen` unfolds every function it is told to unfold, at every call. A
block with several predecessors (a *join*) is therefore verified once per
path that reaches it. A chain of `k` diamonds (branch, two arms, join)
has `2^k` paths, and the naive proof generates that many verification
conditions (VCs).

## The pattern: cut at joins

Each join block gets a *contract*: a precondition on its arguments under
which the block, and everything after it, is safe. The contract is stated
as `Sea.SafeFrom pre (join args)` and proved once. Every proof that reaches
the join passes the contract to `vcgen` instead of the join's definition,
so `vcgen` stops at the call and leaves one VC: the predecessor must
establish `pre` for the arguments it passes.

The blocks of a program split into *regions*: a region starts at the
entry or at a join and contains every block reachable from there without
entering another join. Blocks other than joins and the entry have a single predecessor,
so each belongs to exactly one region, and the paths inside a region are
at most as many as its blocks. A region's proof generates one VC per
assert, assume and memory access in the region and one VC per edge into a join.
Each block is in one region, so the total is linear in the program.

## What a generator emits

For a program without loops, in an order where every block comes after
the blocks it branches to (a reverse topological order):

The generated file starts with `set_option experimental.vcgen true` and
`open Std.WP Lean.Order`.

1. Every block as a `def` returning `Sea Unit`. Its parameters are the
   block's arguments, then the values it uses from blocks that dominate
   it. A branch is a tail call; `sea.cond_br` is an `if`.
   The contract's postcondition is `True`, so it says nothing about what
   follows the call: a join called in non-tail position, or a block that
   returns a value its caller uses, makes the proof fail (it cannot make it
   unsound).
2. For every join block `J`, right after `J` itself, its contract:

   ```
   theorem J_spec (args) : Sea.SafeFrom ⌜pre⌝ (J args) := by
     vcgen [J, <the other blocks of J's region>, <the contracts of the joins J's region reaches>]
     all_goals grind
   ```

3. For the program, `Sea.Safe entry`, proved the same way from the entry's
   region.

The proofs refer only to the blocks of one region and the contracts of the
joins at its edges, so the generator can write them from the CFG alone.

## The default contract

The default precondition `pre` of a join `J` needs no invariant from a
person. It is the condition that `J`'s own leading checks put on its
arguments: read `J` from the top while each op is a pure computation that cannot fail or block, a
`sea.assume` or a `sea.assert`, and stop at the first other op (a nondet,
a memory op, the terminator). The precondition is the weakest
precondition of that prefix for the postcondition `True`:

* `sea.assert c` then `P` gives `c ∧ P`;
* `sea.assume c` then `P` gives `c → P`;
* a pure `let x := e` then `P` gives `P` with `e` for `x`;
* nothing gives `True`.

Every run that enters `J` and does not fail in `J`'s first ops satisfies
this precondition, so on a safe program the default never asks a
predecessor for a fact that some run reaching `J` lacks. It can still be
too weak to be proved: a region knows about its own arguments only what
its join's precondition says, so a fact that holds on every run, but that
no join on the way asserts, is lost at the cut. The default works when
the program asserts what it relies on: then the assert at one join is the
invariant that the next join needs.

## Stronger contracts

When the default is too weak, the contract's precondition is replaced by
a stronger one, chosen by a person or a tool. Nothing else changes: the
region proofs that reach the join then have to establish the stronger
precondition. The precondition is any `Oracle → ObjTable → Prop`, so it
may also speak of the object table, for example to say that a pointer
argument is in bounds.

## The alternative that does not scale

A contract can also be the join's weakest precondition itself,
`Sea.wpSafe (J args)`: then `Sea.safeFrom_wpSafe` proves it for free, and
the region proofs still generate linearly many VCs. But the VCs now ask
for `Sea.wpSafe (J args)` at concrete arguments, and the only way to prove
that is to unfold the join, which is the path-by-path inlining again: on
the diamond chain the VCs double at each unfolded join. It is kept as an
explicit way to inline a single join on purpose.
-/

namespace SeaBed

open Std.WP Lean.Order

/-- `Sea.SafeFrom pre x`: every run of `x` that starts from an oracle and
an object table satisfying `pre` halts or is blocked. It is the contract
of a block; `Sea.Safe x` is the case `pre = True`. It is an `abbrev` so
that `vcgen` sees the Hoare triple and can use a contract as a spec. -/
abbrev Sea.SafeFrom (pre : Oracle → ObjTable → Prop) (x : Sea α) : Prop :=
  ⦃pre⦄ x ⦃fun _ _ _ => True; Outcome.Benign⦄

/-- The weakest safe precondition of `x`: the oracles and object tables
from which every run of `x` halts or is blocked. -/
def Sea.wpSafe (x : Sea α) : Oracle → ObjTable → Prop :=
  wp x (fun _ _ _ => True) Outcome.Benign

/-- Every program is safe from its weakest safe precondition. As a
contract this costs no proof, but whoever uses it must prove
`Sea.wpSafe x` itself; see the module docstring. -/
theorem Sea.safeFrom_wpSafe (x : Sea α) : Sea.SafeFrom (Sea.wpSafe x) x :=
  ⟨PartialOrder.rel_refl⟩

/-- A contract's precondition is a precondition of safety exactly when it
implies the weakest safe precondition. -/
theorem Sea.safeFrom_iff_wpSafe (pre : Oracle → ObjTable → Prop) (x : Sea α) :
    Sea.SafeFrom pre x ↔ ∀ o t, pre o t → Sea.wpSafe x o t :=
  ⟨fun h o t hp => h.le_wp o t hp, fun h => ⟨fun o t hp => h o t hp⟩⟩

/-- The identity, kept opaque to the compiler. A generated block may
build its terminator first, as a function of the values the block
defines (`let k := Sea.cont fun x y => bbN x y a b`), and end with
`k x y`: the same program, by `Sea.cont_eq`. It exists for the compiler,
which turns each statement of a `do` block into a closure that captures
every value still needed after it; a value the block only passes on to
its successor is needed until the end, so a block that passes on `m`
values with `n` statements costs about `n * m` captures. Built first
into `k`, such values are captured once. Without `@[noinline]` the
compiler inlines `k` back into the tail, and the captures with it. See
`SeaBed.Deep.genProgram`, `tailClosure`. -/
@[noinline] def Sea.cont {α : Sort u} (x : α) : α := x

@[simp] theorem Sea.cont_eq {α : Sort u} (x : α) : Sea.cont x = x := rfl

end SeaBed
