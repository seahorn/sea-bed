-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual

open Verso.Genre Manual

set_option verso.code.warnLineLength 100

#doc (Manual) "Costs, limits and commands" =>

# Measured costs

The numbers below come from the repository's `docs/Details.md`, with Lean 4.35.0.
The elaboration rows used `LEAN_NUM_THREADS=8` and `Elab.async false`; the
certificate rows used `Elab.async false`. The "nki gather" programs are one
block each; N512 is the largest program of the benchmarks, with about 270,000
ops.

## Elaborating a program

:::table +header
*
  * Route
  * Program
  * Wall time
  * Peak memory
*
  * `do` code, Lean's elaborator
  * N512 (about 270,000 ops)
  * 1401 s
  * 30 GB
*
  * passive text, Lean's elaborator and the manual one (mode `diff`)
  * N64 (10,852 items)
  * 187 s
  * not recorded
*
  * passive text, manual elaborator interpreted (`lake env lean`)
  * N512 (320,202 items)
  * 52.2 s
  * not recorded
*
  * passive text, `sea-bed-elab`
  * N64 (10,852 items)
  * 2.5 s
  * 1.7 GB
*
  * passive text, `sea-bed-elab`
  * N256 (160,108 items)
  * 18.0 s
  * 2.7 GB
*
  * passive text, `sea-bed-elab`
  * N512 (320,202 items)
  * 34.4 s
  * 3.9 GB
:::

An item is one line of the passive text. Nearly all of the 187 s in the second
row is Lean's elaborator. Of the 34.4 s at N512, Lean's parser takes about 27
s. The manual elaborator builds the definitions in 3.1 s, and the kernel
checks them in 3.0 s. These rows predate the glue check, which adds about 1.2
s to the build at N512. From N256 to N512 the input doubles and the time grows
1.9 times.

## Certificates

:::table +header
*
  * Program
  * Kernel time
  * Wall time
  * Peak memory
*
  * N512, `sea_cert_file`, chunks of 250
  * 51 s
  * 72 s
  * 2.9 GB
*
  * add chain of 102,400 ops, `sea_cert_chain`
  * 16 s
  * not recorded
  * not recorded
:::

The final check takes 1.3 s and 0.2 GB of the N512 run. For a program of 308
blocks and 42,428 ops it takes 0.2 s. A program with several blocks costs
about 3 ms of kernel time per block and edge with 8 live-ins, plus a term
that grows with the square of a block's live-ins.

`sea_cert_prog` on a term that is computed, not written as a literal, pays
for the kernel's unfolding of the term: an add chain built with `List.range`
takes 3 s at 1,000 ops and 22 s at 5,000, and fails at 102,400.

## Unfolding the denotation

`kernel_rfl` on `core.denote = bb0` took 2.9 s and 1.6 GB for a
straight-line program of 100 ops, 25.7 s and 4.6 GB for 400, and was stopped
after 140 s and 23 GB for 1,600.

## Running a program

On N512, `sea-bed-run --trace` takes 8.5 s and 260 MB, of which 2.2 s is
parsing. `sea-run --trace` takes 4.0 s and 240 MB.

# Limits

sea-bed is experimental, and its coverage of sea is partial.

The deep embedding and the generated programs have no CFG loops: the checker
rejects a cyclic control-flow graph. They have sea-mlir's structured
`sea.loop`, with the meaning of `SeaBed/Shallow/Loop.lean`, each loop cut
after a loop fuel of iterations, and `sea.box.all`, cut after a loop fuel
of indices; the passive form and the certificates refuse both, and the
loop summaries are proved for shallow programs only. It has no
`sea.free`, so objects never die. It has no word layouts, no structs, and no
placement of objects at addresses; steps that need an address end the run as
`limit`. Pointers are 64 bits wide and memories hold bytes.

The certificate commands cover every op of the core with three exceptions,
each reported with a message: `sea.concat` and `sea.extract` on an `i1`, and
`sea.ptr.index` with more than two indices. The printer of the passive text
cannot write a pointer constant other than null, and the final check none; the
checker never produces one (it decodes `sea.ptr.null` as an op).

A certificate equates a deep program with a shallow term. It does not prove
the program safe. `SeaBed.Sym` proves safety for small multi-block and loop
examples (such as 64-bit arithmetic specs); sea-bed has no safety proofs yet for
a benchmark-size program.

# Commands

Build the library and the three executables from the repository root:

```
lake build
lake build sea-bed-gen sea-bed-run sea-bed-elab
```

Put a program in generic form with `sea-opt` from sea-mlir. The flag
`--sea-apply-tracking` rewrites tracking markers, which sea-bed expects.

```
sea-opt --sea-apply-tracking --mlir-print-op-generic prog.mlir -o prog.generic.mlir
```

Run it with the compiled evaluator. The output is a `status:` line for the
all-zero oracle and for each input file named in `SEA_BED_INPUTS`; add
`--trace` for the values.

```
.lake/build/bin/sea-bed-run prog.generic.mlir
```

Generate shallow `do` code and let Lean elaborate and run it:

```
.lake/build/bin/sea-bed-gen prog.generic.mlir Prog.lean
lake env lean Prog.lean
```

Generate the passive text and elaborate it with the manual elaborator:

```
.lake/build/bin/sea-bed-gen --passive prog.generic.mlir Prog.lean
lake env .lake/build/bin/sea-bed-elab Prog.lean
```

Build a certificate. Write a file with these two lines and elaborate it with
`sea-bed-elab`, or with `lake env lean` for a small program. For a program of
one block that ends in `halt`, `sea_cert_file` can replace
`sea_cert_multi_file`. `sea-bed-elab` compiles `CertElab` but not
`CertMultiElab`, so `sea_cert_multi_file` runs in the interpreter even under
`sea-bed-elab`.

```
import SeaBed.Deep.CertMultiElab
sea_cert_multi_file MyProg "prog.generic.mlir"
```

Compare with `sea-run` on a family of benchmark programs, by value traces,
with the compiled evaluator:

```
SEA_BIN=<dir with sea-opt and sea-run> bench/conform/run.py <family-dir> \
    --fuzz 3000 --values --engine deep
```

Time the passive elaborator or the certificate builder on given programs
with `bench/passive/scale.sh` and `bench/passive/cert.sh`; each script
documents its arguments in its header.
