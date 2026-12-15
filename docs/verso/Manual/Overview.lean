-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual

open Verso.Genre Manual

set_option verso.code.warnLineLength 90

#doc (Manual) "Overview" =>

# The problem

[sea-mlir](https://github.com/seahorn/sea-mlir) verifies programs written in
`sea`, a dialect of MLIR. A sea program is a control-flow graph of blocks in
SSA form. Besides arithmetic it has nondeterministic values (`sea.nondet`),
assumptions (`sea.assume`), assertions (`sea.assert`) and memory. Two tools of
sea-mlir give such a program a meaning. The interpreter `sea-run` executes it
on given inputs. The generator `sea-vc` turns it into verification conditions
for a solver.

Both tools are C++ programs, and neither is a definition one can reason
about. To prove a property of a sea program in a proof assistant, or to check
that a tool treats an op correctly, we need the meaning of a program as a
mathematical object. sea-bed supplies that object in Lean 4.

sea-mlir's documentation is at
[seahorn.github.io/sea-mlir](https://seahorn.github.io/sea-mlir/), and its
[dialect reference](https://seahorn.github.io/sea-mlir/reference/dialect/)
describes every op in prose. A reader who comes from there and wants the
meaning of an op can go straight to
{ref "sea-dialect"}[The sea dialect in Lean], which maps each op that sea-bed
covers to its Lean definition.

# Two embeddings

sea-bed gives the semantics twice, and connects the two by theorems.

The *shallow embedding* writes each sea program as a Lean program. A block
becomes a function in a small monad, `Sea`; an op becomes a call such as
`Sea.load` or `Sea.assume`; a branch becomes a tail call. The result reads
like the sea program, runs under `#eval`, and is the input of Lean's `vcgen`
tactic. The shallow ops are the definition of what each sea op does.

The *deep embedding* represents a sea program as data. A value of type
`Prog` holds the blocks, ops and operands of one program, and the function
`Prog.denote` maps it to a `Sea` computation by applying the shallow ops.
Because the program is data, sea-bed can parse it from a file, check it,
run it with a compiled evaluator, transform it, and prove facts about every
program at once.

The reference for both embeddings is `sea-run` in its abstract mode: pointers
are pairs of an object and an offset, and a memory-safety violation is an
outcome of the run, not an assumption. sea-bed departs from `sea-run` in one
place. A sea memory is an SSA value, and each store returns a new version. In
sea-bed a load reads the version it is given, as the verification conditions
of `sea-vc` do. `sea-run` keeps one buffer per chain of versions and reads the
current contents; the two agree unless a program reads an earlier version
after a later one has overwritten it.

# From a file to a theorem

The picture below follows a program from MLIR text to Lean terms. Each arrow
names the module that implements it.

```
prog.mlir
   │  sea-opt --sea-apply-tracking                (sea-mlir)
   │          --mlir-print-op-generic
   ▼
generic MLIR text
   │  parsePrograms                            SeaBed/Deep/Parse.lean
   ▼
Program: values and blocks by name             SeaBed/Deep/Syntax.lean
   │  checkProgram                             SeaBed/Deep/Check.lean
   ▼
Prog: slots, block indices, decoded ops        SeaBed/Deep/Core.lean
   │
   ├─ Prog.denote : Sea Unit                   the specification
   │
   ├─ Prog.run = Prog.denote (proved)          sea-bed-run; compared with sea-run
   │
   ├─ sea-bed-gen                              one `do` block per sea block,
   │                                           elaborated by Lean
   │
   ├─ passivize (proved sound)                 passive form, printed and
   │                                           elaborated by sea-bed-elab
   │
   ├─ sea_cert_file                            a shallow term bb0 and a theorem
   │                                           (P.denote o t).map (·.1) = bb0 o t
   │
   ├─ sea_passive_vcgen                        proves Sea.Safe from sea_cert_multi
   │
   └─ sea_deep_file + sea_deep_vcgen / loop    proves Sea.Safe on denote / denoteAt lf
                                               directly on Prog
```

The parser and the checker are ordinary compiled Lean functions. `Prog.denote`
is defined in Lean's logic and is the meaning of the program; the branches below
it are uses of that meaning.

The evaluator runs a program on concrete inputs, so that sea-bed can be tested
against `sea-run` on benchmark programs. The generator writes a program as
readable shallow Lean, for proofs by `vcgen`. The passive form and the
_certifying compiler_ (`sea_cert_file` in the picture) exist because the first
two do not scale: Lean needs minutes and gigabytes to elaborate a generated
block of ten thousand ops, and benchmark programs have hundreds of thousands.
The passive form makes elaboration fast; the certifying compiler also produces
a theorem, checked by Lean's kernel, that the shallow term it builds is the
outcome of the deep program. `sea_passive_vcgen` and `sea_deep_vcgen` then prove
`Sea.Safe` properties via symbolic execution over passive certificates or
directly over `Prog`.

# How to read this manual

The chapters follow the picture. The first three describe the semantics and
how facts about it are stated: the monad, the outcomes and the memory model
of the shallow embedding, the program logic in which facts about its runs are
stated (with its loop rule), then the data types and the denotation of the
deep one. The fourth reads the semantics from the side of sea-mlir: which part
of the dialect sea-bed covers, the definition of each op, and how the
definitions are tested against `sea-run`.
The next three describe how sea-bed handles large programs and proves them safe:
the passive form, certificates, and symbolic execution (`SeaBed.Sym`). A
chapter on trust lists, for each path through the picture, what a reader must
believe. The last chapter gives measured costs, limits and the commands to try.

The manual explains ideas and shows statements. It does not walk through
proofs. Signatures, constructor lists and theorem statements in boxes are
rendered by Verso from the compiled library, and the examples are elaborated
by Lean when the manual is built. Each chapter names the source files it
describes; the links open a copy of the file bundled with the manual.

:::table +header
*
  * Chapter
  * Main modules
*
  * The shallow embedding
  * `SeaBed/Shallow`, `SeaBed/Examples`
*
  * The deep embedding
  * `SeaBed/Deep/Syntax`, `Parse`, `Check`, `Core`, `Denote`; `bench/conform`
*
  * The sea dialect in Lean
  * `SeaBed/Shallow/Ops`, `MemOps`, `SeaBed/Deep/Check`; `SeaBed/Tests/DeepOps`
*
  * Large programs
  * `SeaBed/Shallow/Guards`, `SeaBed/Deep/Passive`, `PassiveSound`, `PassivePrint`, `PassiveElab`
*
  * Certificates
  * `SeaBed/Deep/Cert`, `CertOps`, `CertElab`, `CertMulti`, `CertMultiElab`, `CertCheck`
*
  * Symbolic execution and verification conditions
  * `SeaBed/Sym/Passive`, `PassiveTactic`, `DeepLoad`, `Deep`, `DeepTactic`, `Exact`
:::

sea-bed is experimental. Its deep embedding and the programs it generates
have sea-mlir's structured `sea.loop` and `sea.box.all` but no CFG loops; the shallow
embedding also has loop summaries (`SeaBed/Shallow/Loop.lean`). It has no `sea.free`, no word
layouts and no placement of objects at addresses; the last chapter lists
the limits.
