-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import SeaBed.Sym
import SeaBed.Deep.CertMultiElab
import Manual.Cert

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open SeaBed SeaBed.Deep

set_option verso.code.warnLineLength 100
set_option verso.docstring.allowMissing true

#doc (Manual) "Symbolic execution and verification conditions" =>

Certificates equate a deep program with a shallow term, but they do not prove the
program safe. The `SeaBed.Sym` modules close that gap: they turn programs into
verification conditions and discharge them with Lean's `Sym` symbolic engine and `grind`.

Three symbolic routes live side by side for study and comparison:

- `sea_passive_vcgen` runs on passive multi-block certificates.
- `sea_deep_vcgen` and `sea_deep_loop` run directly on loaded `Prog` values, including
  structured loops.
- `SeaBed.Sym.Exact` is a secondary reflective core for a loop-free scalar slice, with
  kernel proofs of coverage and semantic exactness.

Sources:
[`SeaBed/Sym/Passive.lean`](source/SeaBed/Sym/Passive.lean.html),
[`PassiveTactic.lean`](source/SeaBed/Sym/PassiveTactic.lean.html),
[`DeepLoad.lean`](source/SeaBed/Sym/DeepLoad.lean.html),
[`Deep.lean`](source/SeaBed/Sym/Deep.lean.html),
[`DeepTactic.lean`](source/SeaBed/Sym/DeepTactic.lean.html),
[`Exact.lean`](source/SeaBed/Sym/Exact.lean.html).

# From a program to verification conditions

Proving safety on a multi-block control-flow graph faces two bottlenecks: unfolding
every block inlines diamonds exponentially, and evaluating arithmetic ops in the kernel
stalls on symbolic inputs.

Both `sea_passive_vcgen` and `sea_deep_vcgen` avoid those bottlenecks in the same way.
They step one block at a time inside `Lean.Meta.Sym`, bind each op result as a local
equation, and split at branches. When a user-supplied join lemma matches at a block
boundary, the driver applies it and shares that proof across paths; otherwise it inlines
the join. Closed arithmetic and Boolean goals go to `grind`. What remains open depends
on where the driver stopped: cleaned arithmetic assertions call for a proof, whereas a
remaining `SafeBody` or `SafePost (denoteBody …)` goal shows an instruction or read
witness the driver could not step.

To run either worked example below standalone in a fresh file, start with:

```
import SeaBed.Sym
import SeaBed.Deep.CertMultiElab
open SeaBed SeaBed.Deep
```

# Passive certificates: `sea_passive_vcgen`

`sea_passive_vcgen` executes over the typed functions produced by `sea_cert_multi`. This
is the cleanest setting for symbolic execution because the certificate compiler already
erased the environment array, slot numbers, and operand-kind checks. What remains for
each block is a straight chain of typed `let`s and `Passive.chk` guards returning
`Except Outcome Unit`.

{docstring SeaBed.Sym.SafeOutcome}

{docstring SeaBed.Sym.safe_of_cert}

To prove a diamond program safe, prove each join block once and pass its theorem to the
entry block proof. Below, block `bb3` receives the maximum `m` of `v0` and `v1` and
asserts `v0 ≤ m`:

```lean
namespace Demo.SymPassive

def maxProg : Prog :=
  { slots := 7
    blocks := #[
      ⟨[], [],
        [.eff (some 0) (.nondet 64 0) [] true "1:1",
         .eff (some 1) (.nondet 64 1) [] true "2:1",
         .pure 2 (.icmp .ult 64) [0, 1] true "3:1"],
        .condBr 2 1 [1] 2 [0]⟩,
      ⟨[3], [], [], .br 3 [3]⟩,
      ⟨[4], [], [], .br 3 [4]⟩,
      ⟨[5], [],
        [.pure 6 (.icmp .ule 64) [0, 5] true "4:1",
         .eff none (.check 0) [6] false "5:1"],
        .halt "6:1"⟩] }

sea_cert_multi_prog Demo.SymPassive.Cert maxProg

theorem bb3_safe (o : Oracle) (t : ObjTable) (v0 m : BitVec 64)
    (h : v0.ule m = true) :
    Sym.SafeOutcome (Cert.bb3 o t v0 m) := by
  sea_passive_vcgen

theorem bb0_safe (o : Oracle) (t : ObjTable) :
    Sym.SafeOutcome (Cert.bb0 o t) := by
  sea_passive_vcgen [bb3_safe]
  · simp_all [BitVec.ult, BitVec.ule]
    omega
  · simp [BitVec.ule]

theorem safe : Sea.Safe maxProg.denote :=
  Sym.safe_of_cert maxProg Cert.bb0 Cert.cert bb0_safe

end Demo.SymPassive
```

The entry theorem closes without expanding `bb3`, and `safe_of_cert` lifts the result
to `Sea.Safe maxProg.denote` using only Lean's standard axioms.

```lean (name := passiveAx)
#print axioms Demo.SymPassive.safe
```
```leanOutput passiveAx
'Demo.SymPassive.safe' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The limit of this route is inherited from `sea_cert_multi`: every program must first pass
certificate construction, which excludes `sea.loop` and `sea.box.all`.

# Direct deep execution: `sea_deep_vcgen`

`sea_deep_vcgen` skips certificate generation and steps directly over `Prog.denoteBlocks`.
Instead of building passive terms upfront, `sea_deep_file` or `sea_deep_text` parses and
type-checks the MLIR program and emits only the block array, `O(1)` lookup theorems,
and live-in adapters for eligible joins.

{docstring SeaBed.Sym.Deep.SafePost}

{docstring SeaBed.Sym.Deep.SafeAt}

Two additions keep direct deep proofs manageable:

- *Live-in adapters.* Stepping `Prog.denoteBlocks` directly threads an untyped `Env`
  array, so raw block contracts must carry `EnvSize` and `Rd` hypotheses for every live
  slot. For reachable non-entry top-level joins with supported live-in kinds, the loader
  generates a reducible adapter `<ns>.At<b>` that takes ordinary typed Lean arguments
  (`BitVec 64`, `Bool`, `Ptr`, `Mem`) and hides the environment plumbing. Automatic
  adapters skip joins with unsupported kinds; an explicit `adapters [...]` entry reports
  an error on an unsupported block.
- *Structured loops.* Because the loader accepts `sea.loop`, direct execution covers
  structured loops. At zero loop fuel (`P.A.denote`), execution blocks when it reaches
  a loop. Safety at that bound still checks the prefix and paths that bypass the loop;
  quantifying over loop fuel (`∀ lf : Nat, Sea.Safe (P.A.denoteAt lf)`) also checks
  executions that enter the body. Introduce `lf`, run `sea_deep_vcgen` to reach the
  loop, then apply `sea_deep_loop inv, post`, which opens three obligations: establish
  the initial invariant, show that each iteration preserves the invariant on continuation
  or establishes the exit condition, and use the exit condition to verify the rest of
  the program. See [`SymDeep.lean`](source/SeaBed/Tests/SymDeep.lean.html#L484) and the
  loop rule [`Deep.lean`](source/SeaBed/Sym/Deep.lean.html#L1035).

Here is the same `max_join` diamond loaded directly with `sea_deep_text`. Notice that
no passive certificate runs and `bb3`'s contract uses the generated `At3` adapter:

```lean
namespace Demo.SymDeep

sea_deep_text Demo.SymDeep.P "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"max_join\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"nd0\", site = 0 : i64}> : () -> i64
    %1 = \"sea.nondet\"() <{callee = \"nd1\", site = 1 : i64}> : () -> i64
    %2 = \"sea.icmp\"(%0, %1) <{predicate = 6 : i64}> : (i64, i64) -> i1
    \"sea.cond_br\"(%2, %1, %0)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 1, 1>}> :
      (i1, i64, i64) -> ()
  ^bb1(%3: i64):
    \"sea.br\"(%3)[^bb3] : (i64) -> ()
  ^bb2(%4: i64):
    \"sea.br\"(%4)[^bb3] : (i64) -> ()
  ^bb3(%5: i64):
    %6 = \"sea.icmp\"(%0, %5) <{predicate = 7 : i64}> : (i64, i64) -> i1
    \"sea.assert\"(%6) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

theorem bb3_safe (o : Oracle) (t : ObjTable) (v0 m : BitVec 64)
    (h : v0.ule m = true) :
    P.At3 o t v0 m := by
  sea_deep_vcgen

theorem safe : Sea.Safe P.A.denote := by
  sea_deep_vcgen [bb3_safe]
  · simp_all [BitVec.ult, BitVec.ule]
    omega
  · simp [BitVec.ule]

end Demo.SymDeep
```

```lean (name := deepAx)
#print axioms Demo.SymDeep.safe
```
```leanOutput deepAx
'Demo.SymDeep.safe' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For external files, write `sea_deep_file P "./case.mlir"` and declare the MLIR file in
`lakefile.toml` so Lake tracks edits to it:

```
[[input_file]]
name = "case_mlir"
path = "case.mlir"
text = true

[[lean_lib]]
name = "Proofs"
needs = ["case_mlir"]
```

A leading `./` resolves relative to the declaring Lean file, whereas a bare relative
path resolves from the working directory. Lake resolves `path` from the package root: if
the command is in `Proofs/Case.lean` and the MLIR is beside it, keep
`sea_deep_file P "./case.mlir"` and set `path = "Proofs/case.mlir"`. Without declaring the
file as an `[[input_file]]` in `needs`, Lake caches the compiled proof across edits to the
MLIR file alone.

The tradeoff lies in what the tactic manages behind the scenes. Each op updates an
untyped `Env`, so the proof context accumulates read (`Rd`) and frame-preservation
(`FrameExcept`) facts. Both `sea_passive_vcgen` and `sea_deep_vcgen` are sound—Lean's
kernel checks every proof—but the `MetaM` driver itself is heuristic and can stall if it
misses a read witness or matches the wrong hypothesis first.

# A proved-exact core: `SeaBed.Sym.Exact`

`SeaBed.Sym.Exact` explores the complementary point in the design space: replacing the
heuristic `MetaM` stepper with an ordinary total Lean function proved complete in the kernel.

On a loop-free Boolean and bit-vector fragment (`ProgWF`), the generator maintains a
typed state (`TState`) instead of an untyped `Env`, and compiles each block into an explicit
`VC` AST free of `SafeAt`, `Rd`, and `Env`. Two theorems tie it to `Prog.denoteBlocks`:

1. `block_coverage` proves that every well-formed block with enough fuel produces a `VC`
   without stalling on lookup failures.
2. `block_exact` proves that when the concrete environment and the typed state agree on
   the block's defined slots (`Realizes`), and enough block fuel remains, `SafeAt` holds at
   a given oracle, table, and arbitrary postcondition if and only if the generated VC
   holds; `safe_iff_vc` lifts that equivalence to entry safety across every oracle and
   table.

{docstring SeaBed.Sym.Exact.block_coverage}

{docstring SeaBed.Sym.Exact.block_exact}

{docstring SeaBed.Sym.Exact.safe_iff_vc}

On the same `max_join` program (`Demo.SymDeep.P.A`), `genProgVC?` returns a two-branch
VC tree with one guarded assertion per path—showing directly how duplicating a join
grows the formula while preserving its meaning:

```lean
namespace Demo.SymExact

open SeaBed.Sym.Exact

def maxKinds : Nat → Option Kind
  | 2 | 6 => some .bool
  | 0 | 1 | 3 | 4 | 5 => some (.bv 64)
  | _ => none

theorem max_join_vc (o : Oracle) (t : ObjTable) :
    let x := o.scalar 0 64
    let y := o.scalar 1 64
    let c := x.ult y
    let done := VC.post (fun _ _ => True) t
    genProgVC? Demo.SymDeep.P.A maxKinds o t = some
      (.both (.guard (c = true) (.assert (x.ule y = true) done))
             (.guard (c = false) (.assert (x.ule x = true) done))) :=
  rfl

end Demo.SymExact
```

The caller supplies the `ProgWF` certificate, and the public tactic still runs its own
driver. Because `block_exact` proves exact VC generation within this fragment,
discharging any resulting obligations (such as `max_join` or an arbitrary postcondition)
is a separate step. Two limitations keep `Exact` as a secondary module rather than the
default tactic: its supported fragment covers only loop-free Boolean and bit-vector ops,
and branching expands both arms into a tree VC that grows exponentially across sequential
diamonds without join sharing.

# Choosing between the three

:::table +header
*
  * Route
  * Input
  * Loops
  * Modular joins
  * Completeness story
*
  * `sea_passive_vcgen`
  * `sea_cert_multi` blocks
  * no
  * typed join lemmas
  * soundness by kernel; heuristic `MetaM` stepper
*
  * `sea_deep_vcgen` / `sea_deep_loop`
  * `sea_deep_file` / `sea_deep_text`
  * structured `sea.loop` (`denoteAt lf`)
  * `At<b>` live-in adapters
  * soundness by kernel; heuristic `MetaM` stepper
*
  * `SeaBed.Sym.Exact`
  * `Prog` with `ProgWF`
  * no
  * inlined tree VCs
  * proved coverage and `↔` exactness in Lean
:::
