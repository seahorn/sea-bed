-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Float
import SeaBed.Shallow.Monad
import SeaBed.Shallow.Holds
import SeaBed.Shallow.Memory
import SeaBed.Shallow.Blocks
import SeaBed.Shallow.Ops
import SeaBed.Shallow.MemOps
import SeaBed.Shallow.Guards
import SeaBed.Shallow.Loop
import SeaBed.Shallow.KMem
import SeaBed.Shallow.MemFill
import SeaBed.Shallow.Box
import SeaBed.Shallow.BoxSet
import SeaBed.Shallow.LoopWrite
import SeaBed.Shallow.LoopWriteMulti
import SeaBed.Shallow.LoopWriteShadow
import SeaBed.Shallow.LoopWriteMask
import SeaBed.Shallow.AMem
import SeaBed.Shallow.WitnessMerge
import SeaBed.Deep.Syntax
import SeaBed.Deep.Parse
import SeaBed.Deep.Regions
import SeaBed.Deep.Roles
import SeaBed.Deep.Gen
import SeaBed.Deep.Inputs
import SeaBed.Deep.Trace
import SeaBed.Deep.Core
import SeaBed.Deep.Denote
import SeaBed.Deep.Invariant
import SeaBed.Deep.NoPtr
import SeaBed.Deep.Check
import SeaBed.Deep.Passive
import SeaBed.Deep.PassiveSound
import SeaBed.Deep.PassiveOps
import SeaBed.Deep.PassivePrint
import SeaBed.Deep.PassiveElab
import SeaBed.Deep.KernelRfl
import SeaBed.Deep.GenGuard
import SeaBed.Tests.PtrMem
import SeaBed.Tests.Gen
import SeaBed.Tests.Ops
import SeaBed.Tests.Trace
import SeaBed.Tests.Deep
import SeaBed.Tests.DeepOps
import SeaBed.Tests.DeepLoops
import SeaBed.Tests.DeepLoopSummary
import SeaBed.Tests.KeyedMem
import SeaBed.Tests.MemFill
import SeaBed.Tests.DeepPrint
import SeaBed.Tests.BoxAll
import SeaBed.Tests.BoxSet
import SeaBed.Tests.MemValue
import SeaBed.Tests.Passive
import SeaBed.Tests.PassiveElab
import SeaBed.Tests.Cert
import SeaBed.Tests.CertMulti
import SeaBed.Tests.CertOps
import SeaBed.Tests.Holds
import SeaBed.Tests.DeepInvariant
import SeaBed.Tests.Loop
import SeaBed.Tests.LoopWrite
import SeaBed.Tests.LoopWriteMulti
import SeaBed.Tests.LoopWriteShadow
import SeaBed.Tests.LoopWriteMask
import SeaBed.Tests.AMem
import SeaBed.Tests.WitnessMerge
import SeaBed.Examples.StoreLoad
import SeaBed.Examples.Join
import SeaBed.Examples.Diamonds
import SeaBed.Examples.Deep
import SeaBed.Examples.CountLoop
import SeaBed.Examples.MemsetLoop
import SeaBed.Bench.Arith
import SeaBed.Sym
import SeaBed.Tests.SymPassive
import SeaBed.Tests.SymDeep
import SeaBed.Tests.SymDeepAdapter
import SeaBed.Tests.SymRegressions
import SeaBed.Tests.SymExact
import SeaBed.Tests.Float

/-! # SeaBed

Lean semantics for the `sea` MLIR dialect. The shallow embedding is under
`SeaBed/Shallow`, with the program logic of runs (`Sea.Holds`) in
`SeaBed/Shallow/Holds.lean`, structured loops, their loop rule and
summaries in `SeaBed/Shallow/Loop.lean`, and boxes (`sea.box.all`) in
`SeaBed/Shallow/Box.lean`, worked examples under `SeaBed/Examples`,
benchmark programs under `SeaBed/Bench` (see `bench/arith/README.md`). `SeaBed/Deep` holds the
AST and parser of imported sea programs, the generator of shallow
programs from them (the executable `sea-bed-gen`), and the denotation of
a resolved program with its compiled evaluator (`sea-bed-run`). The passive
form of a program (`passivize`, proved sound) and its printed text, elaborated
by a manual elaborator (`sea-bed-elab`), are in `SeaBed/Deep/Passive*.lean`.
The certificates (`SeaBed/Deep/Cert*.lean`) give a shallow term of a program
and a kernel-checked proof that it is the program's outcome. `SeaBed/Sym` adds
direct `Sym` + `Grind` VCGen tactics for both passive certificates and
deep-embedding programs (with `sea_deep_file`, `sea_deep_text`, and `<ns>.At<b>`
live-in block adapters). -/
