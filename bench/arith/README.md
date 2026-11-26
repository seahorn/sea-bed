# Arithmetic benchmarks: wide multiplication and division

Sea programs whose single assertion is a property of 64-bit (and, through
`zext`, 128- and 256-bit) multiplication, division and remainder. They are
for comparing provers on non-linear bit-vector arithmetic: a solver that
reduces to SAT (bit-blasting), a solver that reduces to integer arithmetic
(z3's intblast), and Lean.

Each benchmark has two forms that mean the same program:

- `bench/arith/<name>.mlir`: the sea MLIR program, for `sea-vc` and `sea-run`;
- `SeaBed/Bench/Arith/<Name>.lean`: the shallow Lean program in the `Sea`
  monad, written by hand, for `vcgen` and Lean proofs.

The header of each (the MLIR comment and the Lean module docstring) states
the property in mathematics, its ground truth, why it holds or fails, and
for a false property a counterexample input with its `sea-run` command.
The `// Lean:` line of the MLIR header names the Lean file.

In Lean, each module defines the program and `<name>_spec : Prop`, its
safety triple `Sea.Safe`. A false property also has `<name>_cex` (the
counterexample oracle), an `#eval` that shows the run ends in
`failed 0`, and the theorem `<name>_unsafe : ¬ Sea.Safe <name>`. The true
properties are left open: proving them is the experiment. Two are proved
in `SeaBed/Bench/Arith/Reference.lean` to show the shape of a proof, one
easy (`diff_squares`, a ring identity, by `grind`) and one hard
(`muldiv_monotone`, by moving to `Nat`). The sea ops map to Lean
`BitVec` functions with the SMT-LIB meaning (`sea.udiv` is
`BitVec.smtUDiv`, so `x / 0 = 2^w - 1`, not Lean's `x / 0 = 0`); the
table is in `SeaBed/Bench/Arith/Common.lean`.

## Ground truth

| program | truth | class | property (inputs u64 unless noted) | counterexample (sea-run inputs) |
|---|---|---|---|---|
| `mul_div_cancel` | TRUE | no-overflow; control | `a, b < 2^32, b ≠ 0 ⟹ (a*b)/b = a` | |
| `diff_squares` | TRUE | ring identity mod 2^64; control | `x*x - y*y = (x+y)*(x-y)` | |
| `sdiv_srem_recompose` | TRUE | signed div/rem; control | `b ≠ 0 ⟹ (a sdiv b)*b + a srem b = a` | |
| `sdiv_udiv_nonneg` | TRUE | mixed signed/unsigned | `0 ≤s a, 0 <s b ⟹ sdiv = udiv ∧ srem = urem` | |
| `sdiv_neg` | FALSE | signed div | `b ≠ 0 ⟹ (-a) sdiv b = -(a sdiv b)` | `0=2^63 1=2` |
| `ceil_div` | TRUE | ceiling division | `b ≠ 0, a+b-1 no wrap ⟹ (a+b-1)/b = a/b + [a%b ≠ 0]` | |
| `ceil_div_unguarded` | FALSE | ceiling division | the same without the no-wrap assumption | `0=2^64-1 1=2` |
| `div_div_assoc` | TRUE | chained division | `b, c ≠ 0, b*c no wrap ⟹ (a/b)/c = a/(b*c)` | |
| `div_div_assoc_unguarded` | FALSE | chained division | the same without the no-wrap assumption | `0=0 1=2^32 2=2^32` |
| `cube_monotone` | TRUE | degree 3 | `a ≤ b < 2^21 ⟹ a^3 ≤ b^3` | |
| `muldiv_monotone` | TRUE | mul-div monotone, 128-bit | `sa ≤ sb, q ≠ 0 ⟹ ⌊sa*p/q⌋ ≤ ⌊sb*p/q⌋` | |
| `muldiv_monotone_wrap` | FALSE | mul-div monotone, 64-bit | the same computed in 64 bits | `0=1 1=2^63 2=2 3=1` |
| `muldiv_superadd` | TRUE | mul-div rounding, 128-bit | `⌊x*p/q⌋ + ⌊y*p/q⌋ ≤ ⌊(x+y)*p/q⌋` | |
| `muldiv_subadd` | FALSE | mul-div rounding, 128-bit | the reverse inequality | `0=1 1=1 2=1 3=2` |
| `muldiv_up_down` | TRUE | mulDivDown/mulDivUp, 128-bit | `down ≤ up ≤ down + 1` | |
| `muldiv_roundtrip` | TRUE | chain of 2 mul-divs, 128-bit | `⌈⌊a*b/c⌋*c/b⌉ ≤ a` | |
| `fee_chain3` | TRUE | chain of 3 mul-divs, 256-bit | `v3 ≤ v0 ≤ v3 + ⌊v0*(r1+r2+r3)/S⌋` | |
| `fee_chain3_exact` | FALSE | chain of 3 mul-divs, 256-bit | `v3 + ⌊v0*(r1+r2+r3)/S⌋ ≤ v0` | `0=1 1=2 2=1 3=1 4=1` |
| `toassets_additivity` | TRUE | nested mul-divs, 256-bit | `conv(x) + conv'(y) ≤ conv(x+y)` (ERC4626) | |
| `mulhi_limbs` | TRUE | 128-bit product vs 32-bit limbs | schoolbook high word = `(a*b) >> 64` | |
| `mulhi_limbs_nocarry` | FALSE | 128-bit product vs 32-bit limbs | the same without the middle carry | `0=2^64-1 1=2^64-1` |

14 true, 7 false. The counterexample column abbreviates the `--input=<site>=<value>`
arguments; the exact command is in each header.

## Results

`results.md` is the table of the last `run.py` run (`results.json` the raw
data). In it, seven true properties are solved by none of the four solver
columns at 60 s: `ceil_div`, `div_div_assoc`, `fee_chain3`,
`muldiv_superadd`, `muldiv_up_down`, `mulhi_limbs`,
`toassets_additivity`. No column gave a wrong answer.

## Running

```sh
export SEA_BIN=<sea-mlir build>/bin        # sea-vc and sea-run
export Z3=<the z3 binary sea-vc links>      # required (intblast needs z3 >= 4.13)
lake build                                  # the Lean programs
bench/arith/run.py                          # all programs, all columns
bench/arith/run.py --only ceil_div,sdiv_neg --columns sea-vc,intblast-smt
```

`run.py` writes `results.json` and `results.md` next to itself. It runs at
most `--jobs` (default 4) solver processes at once; `--timeout` (default 60)
is the solver timeout in seconds. Each process also gets a wall-clock cap
of the timeout plus 30 s (VC generation, Lean elaboration), after which
its process group is killed.

Single runs by hand:

```sh
$SEA_BIN/sea-vc --timeout=60 bench/arith/ceil_div.mlir
$SEA_BIN/sea-run bench/arith/sdiv_neg.mlir --input=0=9223372036854775808 --input=1=2
$SEA_BIN/sea-vc --smt2 bench/arith/ceil_div.mlir | sed -n '/^; sea.smt2-dialect/,$p' > q.smt2
$Z3 -T:60 -st q.smt2 sat.smt=true smt.bv.solver=2 tactic.default_tactic=smt
lake env lean SeaBed/Bench/Arith/BvDecide/CeilDiv.lean
```

## Columns

- **sea-vc**: `sea-vc --timeout=60 <file>`, sea-vc's own query and its
  default solver, z3 in-process (its default strategy bit-blasts these
  queries).
  `result: unsat` is a proof, `sat` a counterexample (sea-vc replays it on
  the program; a replay other than `assert-failed` is flagged in the cell).
- **intblast-smt**: the query that `sea-vc --smt2` prints, solved by the z3
  binary with `sat.smt=true smt.bv.solver=2 tactic.default_tactic=smt`.
- **intblast-sat**: the same with `tactic.default_tactic=sat`.
- **bv_decide**: `lake env lean SeaBed/Bench/Arith/BvDecide/<Name>.lean`:
  `vcgen` on the shallow program, `sea_norm`, then `bv_decide` with a SAT
  timeout of 60 s (set in the file). These files are outside the default
  build target. A proof is `proved`; bv_decide's counterexample is `cex`.
- **sea-run**: for a false property, `sea-run` on the header's
  counterexample input; `assert-failed` confirms it.

A solver cell reads `solved`, `WRONG` (a proof of a false property or a
counterexample to a true one), `timeout`, `unknown` (the solver gave up
before the timeout) or `error`, with the wall-clock time of the process
(for the z3 columns, the z3 process only; `sea-vc --smt2` is not timed).
`[no intblast]` would mark an intblast cell with no evidence that the
int-blasting solver ran (see below).

## How intblast is enabled

z3's parameter documentation (`z3 -pm:smt`) lists
`bv.solver (unsigned int) bit-vector solver engine: 0 - bit-blasting,
1 - polysat, 2 - intblast, requires sat.smt=true`. Setting
`smt.bv.solver=2 sat.smt=true` alone does not change how these queries
are solved: z3's default solver for a quantifier-free bit-vector query is
the QF_BV tactic, which bit-blasts before the SMT core is reached. The
int-blasting solver runs only when the bit-vector terms reach the
`sat.smt` core, which `tactic.default_tactic=smt` (or `=sat`) does.

Evidence, with the z3 binary that sea-vc links (5.3.3), on a hand-written
SMT-LIB query: 64-bit `(bvudiv (bvmul a b) b) ≠ a` with `b ≠ 0` and
`a, b <u 2^32 - 1`, 30 s timeout:

- default parameters: timeout;
- `smt.bv.solver=2 sat.smt=true`: timeout, with the same statistics as the
  default, and no int-blasted terms in the `-v:10` trace;
- `smt.bv.solver=2 sat.smt=true tactic.default_tactic=smt`: `unsat` in
  0.2 s, with `:arith-nla-lemmas`, `:nlsat-conflicts` and other arithmetic
  counters in `-st`, and `ubv_to_int` terms in the `-v:10` trace;
  `tactic.default_tactic=sat` instead: `unsat` in 0.05 s, the same kind of
  counters;
- `smt.bv.solver=0 sat.smt=true tactic.default_tactic=smt`: timeout.

`run.py` checks every intblast run the same way: it records that the
int-blasting solver ran when the statistics have arithmetic counters, or,
for a run that ends before printing them, when a 3-second `-v:10` run of
the same query shows `ubv_to_int` terms.

sea-vc can pass the same parameters to its in-process z3:
`sea-vc --z3-param=sat.smt=true,smt.bv.solver=2 --z3-tactic=smt` (or
`--z3-tactic=sat`). On `sdiv_srem_recompose` that answers `unsat` in
0.05 s, where `sea-vc` with its defaults times out. `run.py` uses the z3
binary instead, so that the statistics are visible.
