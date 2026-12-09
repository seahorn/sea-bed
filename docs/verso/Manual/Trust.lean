-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import Manual.Cert

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open SeaBed SeaBed.Deep

set_option verso.code.warnLineLength 100

#doc (Manual) "Trust" =>

Each route from a sea program to a Lean term asks the reader to believe some
parts without proof. A part is _trusted_ when an error in it can make a
theorem say something other than what its reader thinks, and no check in
sea-bed would notice. This chapter lists the trusted parts of each route.

# What every route trusts

*Lean's kernel.* Every theorem in the library, and every definition and
theorem that the commands of the last two chapters add, is checked by the
kernel.

*The shallow definitions.* The ops of
[`SeaBed/Shallow`](source/SeaBed/Shallow/Monad.lean.html) are the
definition of the semantics. No proof can show that `Sea.load` is what
sea-mlir means by a load. A person can read it, since the definitions are
short and written to be obviously right, and the conformance tests compare
it with `sea-run` on benchmark programs. The comparison covers the inputs
that were run, and it excludes by design the runs in which `sea-run` reads
an overwritten memory version.

*`Prog.denote`*, for any statement about a core program. With `PureOp.eval`
and `EffOp.denote` it is about 200 lines, one case per op, and each case
applies the shallow op directly.

# What each route adds

:::table +header
*
  * Route
  * The Lean term
  * Trusted in addition
*
  * A shallow program written by hand
  * the `do` code itself
  * that the Lean program matches the sea program it stands for
*
  * `sea-bed-gen`
  * generated `do` code, one definition per block
  * the parser and the generator; for a small program, `kernel_rfl` proves the generated code equal to the denotation, and the generator drops out
*
  * A `Prog` literal with `Prog.denote`
  * the denotation
  * the parser and the checker, if the literal is claimed to be a given file; a `#guard` that compares them also relies on Lean's compiler
*
  * `sea-bed-gen --passive`, then `sea_passive`
  * typed definitions in passive shape
  * the parser, the checker, and the printer of the passive text; no theorem relates the definitions to the denotation
*
  * `sea_cert_prog`, `sea_cert_multi_prog`
  * a shallow term and the theorem `cert`
  * nothing, for a statement about the given term of type `Prog`
*
  * `sea_cert_file`, `sea_cert_multi_file`
  * a shallow term and the theorem `cert`
  * the parser, the checker, and the final check (its encoder and its comparison), all run as compiled code
*
  * `sea_passive_vcgen`
  * proof of `Sea.Safe` via `safe_of_cert`
  * nothing beyond the passive certificate route; the kernel checks the symbolic proof
*
  * `sea_deep_file`, `sea_deep_vcgen` / `loop`
  * `A : Prog` and proof of `Sea.Safe`
  * on file inputs, the parser, the checker, and the deep structure check; the tactic itself is untrusted
*
  * `SeaBed.Sym.Exact`
  * typed `VC` and `SafeAt ↔ vc.eval`
  * nothing beyond `Prog` and `ProgWF`; kernel checks coverage and exactness
:::

Three remarks on the table.

The passive route has a proved step and an unproved one. `passivize_sound`
proves that the passive program has the outcome of the denotation. The
printer then writes that program as text, and nothing proves that the text
means the same; the printer is one line per op, and tests compare the two.
The manual elaborator is not in the table, because each run checks its
templates against Lean's elaborator and reads its output back against the
text. Two things escape those per-run checks: the reducibility hints of the
definitions, and a few fixed terms of the glue. The differential mode
compares them with Lean's elaborator on small programs.

The certificate routes do not trust the certifying compiler. The builder is
about 1,800 lines of metaprogramming, and none of it needs to be right: it
produces a term and a proof, and the kernel accepts the pair only if the proof
proves that the term is the outcome of the program.

On the file routes the parser and the checker are trusted because nothing
in Lean's logic describes the MLIR text. They decide which `Prog` a file
is: the checker decodes each op name and its attributes into a constructor,
and a wrong decoding would go unnoticed by any proof. The conformance tests are the evidence for the decoding. For incremental builds where only the MLIR file changes, the file commands (`sea_cert_file`,
`sea_cert_multi_file`, `sea_deep_file`) re-run only when that MLIR path is declared as a
Lake `[[input_file]]` in the consuming library's `needs`; otherwise Lake may reuse a cached
proof built from an older version of the file. Clean builds and edits to the Lean file
still re-run the command.
The checker's type checks need less trust. A program that passes them by mistake still
has a denotation, in which the ill-typed op is `stuck`.

# Axioms

The theorems of the library's default target, and the certificates, depend on
Lean's three standard axioms and nothing else. In particular they do not use
`native_decide`, which would add Lean's compiler to the trusted base. The
`bv_decide` baselines in `SeaBed/Bench/Arith/BvDecide`, outside that target,
may add `bv_decide`'s own axiom.

```lean (name := axSound)
#print axioms passivize_sound
```
```leanOutput axSound
'SeaBed.Deep.passivize_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean (name := axRun)
#print axioms Prog.run_eq_denote
```
```leanOutput axRun
'SeaBed.Deep.Prog.run_eq_denote' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean (name := axCert)
#print axioms Demo.J.cert
```
```leanOutput axCert
'Demo.J.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
```

# What is tested, not proved

Some links rest on tests alone. Each is named here so that it is not
mistaken for a theorem.

The agreement of the shallow ops with `sea-run` is tested by
`bench/conform/run.py`, by status or by value traces.

The traced evaluator `Prog.runTr` is proved to have the outcome of the
denotation. That its log equals the log of the generated trace program is
tested.

The printed passive text is tested against `(passivize p).outcome` on a
dozen oracles for a set of programs that covers every op.

The executables `sea-bed-run` and `sea-bed-elab` are compiled Lean.
`sea-bed-run` serves testing only. In `sea-bed-elab` the kernel checks every
definition and theorem it adds; the parser, the checker and the final check of
`sea_cert_file`, and the parts of the manual elaborator that its per-run
checks leave out, are trusted as compiled code.
