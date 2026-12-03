-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Monad

/-!
# Arithmetic benchmarks: shared definitions

The programs under `SeaBed/Bench/Arith` are the shallow forms of the sea
MLIR files in `bench/arith`. They use only `Sea.nondet`, `Sea.assume` and
`Sea.check`; every other op is pure and is written as the Lean `BitVec`
function with the same SMT-LIB meaning:

| sea op                | Lean                         | note                       |
|-----------------------|------------------------------|----------------------------|
| `add`, `sub`, `mul`   | `+`, `-`, `*`                | wrap mod `2^w`             |
| `udiv`                | `BitVec.smtUDiv`             | `x / 0 = 2^w - 1`          |
| `urem`                | `BitVec.umod` (`%`)          | `x % 0 = x`                |
| `sdiv`                | `BitVec.smtSDiv`             | SMT-LIB `bvsdiv`           |
| `srem`                | `BitVec.srem`                | SMT-LIB `bvsrem`           |
| `and`, `xor`          | `&&&`, `^^^` (`&&`, `!` on `i1`) |                        |
| `lshr`                | `>>>`                        |                            |
| `zext`, `trunc`       | `BitVec.setWidth`            |                            |
| `icmp ult/ule/slt/sle`| `BitVec.ult/ule/slt/sle`     | `ugt/uge`: arguments swapped |
| `umulo`               | `BitVec.umulOverflow`        |                            |

Lean's own `/` on `BitVec` is *not* `sea.udiv`: it gives `x / 0 = 0`.
The two agree when the divisor is non-zero, which every program here
assumes before it divides, but the programs use `smtUDiv` so that the
semantics is sea-run's for every input, not only the assumed ones.

An `i1` value is a `Bool`; `sea.zext` of an `i1` is `BitVec.ofBool`.

The assert site of every program is `0` (each has a single `sea.assert`).
-/

namespace SeaBed.Bench.Arith

/-- The oracle that gives site `s` the value `v` when `(s, v)` is in the
list (the first match), and `0` otherwise; every memory cell is `0`. `v`
is an integer read modulo `2^w`, so `-1` is all ones; sea-run's
`--input=s=v` gives the same value for `0 ≤ v < 2^w`. -/
def oracleOf (xs : List (Nat × Int)) : Oracle :=
  .ofFlat (fun s w => BitVec.ofInt w ((xs.lookup s).getD 0)) (fun _ _ _ => 0)

/-- After `vcgen` on one of these programs: close the goals whose outcome
is `blocked` (an assume that fails), and turn the lifted hypotheses
`⌜p⌝ o t` into `p`. What is left is one goal per `Sea.check`, `False`
under the path's assumptions and the negated assert, over the atoms
`o.scalar site w`. -/
macro "sea_norm" : tactic =>
  `(tactic| simp only [SeaBed.Outcome.benign_blocked, SeaBed.Outcome.benign_failed,
      Lean.Order.CompleteLattice.ofProp_apply, Lean.Order.ofProp_prop_eq] at *)

end SeaBed.Bench.Arith
