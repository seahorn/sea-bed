import SeaBed.Shallow.Monad
import SeaBed.Shallow.Memory
import SeaBed.Shallow.Blocks
import SeaBed.Shallow.Ops
import SeaBed.Shallow.MemOps
import SeaBed.Deep.Syntax
import SeaBed.Deep.Parse
import SeaBed.Deep.Gen
import SeaBed.Deep.Inputs
import SeaBed.Deep.Trace
import SeaBed.Tests.PtrMem
import SeaBed.Tests.Gen
import SeaBed.Tests.Ops
import SeaBed.Tests.Trace
import SeaBed.Examples.StoreLoad
import SeaBed.Examples.Join
import SeaBed.Examples.Diamonds
import SeaBed.Bench.Arith

/-! # SeaBed

Lean semantics for the `sea` MLIR dialect. The shallow embedding is under
`SeaBed/Shallow`, worked examples under `SeaBed/Examples`, benchmark programs under
`SeaBed/Bench` (see `bench/arith/README.md`). `SeaBed/Deep` holds the
AST and parser of imported sea programs and the generator of shallow
programs from them (the executable `sea-bed-gen`). -/
