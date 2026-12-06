-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import SeaBed.Deep.Cert
import SeaBed.Deep.CertOps
import SeaBed.Deep.CertElab
import SeaBed.Deep.CertMulti
import SeaBed.Deep.CertMultiElab
import SeaBed.Deep.CertCheck
import SeaBed.Examples.Deep
import Manual.Passive

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open SeaBed SeaBed.Deep

set_option verso.code.warnLineLength 100
set_option verso.docstring.allowMissing true

#doc (Manual) "Certificates" =>

A _certificate_ for a core program `P` is a pair: a shallow term `bb0`, built
like the passive text of the previous chapter from total values and guards,
and a theorem that `bb0` is the outcome of `P`.

```
cert : ∀ o t, (P.denote o t).map (·.1) = bb0 o t
```

The commands of this chapter build both from `P`. They form a compiler from
the deep embedding to the shallow one that proves each of its outputs
correct, and Lean's kernel checks every proof. The compiler itself is
therefore not trusted: if it builds a wrong term, the kernel rejects the
theorem.

The hard part is cost. A proof for a program of 270,000 ops is a large
term, and the kernel must check it in time close to linear. Most of this
chapter is about the shape of proof that makes this possible.

Sources:
[`SeaBed/Deep/Cert.lean`](source/SeaBed/Deep/Cert.lean.html),
[`CertOps.lean`](source/SeaBed/Deep/CertOps.lean.html),
[`CertElab.lean`](source/SeaBed/Deep/CertElab.lean.html),
[`CertMulti.lean`](source/SeaBed/Deep/CertMulti.lean.html),
[`CertMultiElab.lean`](source/SeaBed/Deep/CertMultiElab.lean.html),
[`CertCheck.lean`](source/SeaBed/Deep/CertCheck.lean.html).

# A certificate for the example

The command `sea_cert_prog` takes a namespace and a term of type `Prog`. It
handles programs of one block that ends in `halt`.

```lean (name := certCheck)
sea_cert_prog Demo.C Demo.core

#check Demo.C.cert
```
```leanOutput certCheck
Demo.C.cert (o : Oracle) (t : ObjTable) : Except.map (fun x => x.fst) (Demo.core.denote o t) = Demo.C.bb0 o t
```

The theorem is about `Demo.core.denote`, the specification, and depends on
the standard axioms only.

```lean (name := certAxioms)
#print axioms Demo.C.cert
```
```leanOutput certAxioms
'Demo.C.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The shallow term is a chain of `have`s. Each op contributes its value, and
each op that can fail extends the chain of checks `k1`, `k2`, `k3`.

```lean (name := certTerm)
#print Demo.C.c0
```
```leanOutput certTerm
def Demo.C.c0 : Oracle → ObjTable → Except Outcome Unit → Except Outcome Unit :=
fun o t k =>
  have v0 := o.scalar 0 64;
  have v1 := 8#64;
  have r1 := t.alloc ObjKind.stack v1 1;
  have t1 := r1.snd;
  have v2 := r1.fst;
  have v3 := Passive.memNondet o 2;
  have v4 := v3.writeBytes v2 8 v0;
  have k1 := Passive.chk k (Guard.store t1 v2 8);
  have v5 := v4.readBytes v2 8;
  have k2 := Passive.chk k1 (Guard.load t1 v4 v2 8);
  have v6 := Sea.Pred.eq.eval v5 v0;
  have k3 := Passive.chk k2 (Guard.check 0 v6);
  Passive.chk k3 (Except.ok ())
```

`Demo.C.bb0 o t` is `Demo.C.c0 o t (.ok ())`. The term has no `Val`, no
environment and no slot numbers: the values are typed Lean values, and the
operand-kind tests of the denotation are gone, because the proof shows that
they pass.

A property proved of the shallow term transfers to the program by
rewriting with the certificate:

```lean
example (o : Oracle) (t : ObjTable) (h : Demo.C.bb0 o t = .ok ()) :
    (Demo.core.denote o t).map (·.1) = .ok () :=
  (Demo.C.cert o t).trans h
```

# The idea: one final environment

The denotation threads an environment through the block: each op reads
slots from the current environment and produces the next one. A proof that
follows it would speak of a new environment after every op, and each such
environment is a term as large as the block so far.

The certificate avoids intermediate environments. A checked block writes
each slot once, in increasing order, and never reads a slot before writing
it. Under that condition the environment at the _end_ of the block, call it
`ρ`, already holds every value the block ever reads. When the third op
reads slot 1, it reads what `ρ` holds in slot 1.

So the run of a block can be described by facts about the single
environment `ρ`. The predicate `Sat` states one equation per op: the op's
result slot in `ρ` holds the op's value on operands read from `ρ`.

{docstring SeaBed.Deep.Cert.Sat}

The function `evalFix` collects the block's checks and its object table, all
operands again read from `ρ`.

{docstring SeaBed.Deep.Cert.evalFix}

The condition on slots is the predicate `WF`.

{docstring SeaBed.Deep.Cert.WF}

One lemma connects this description to the real run. It is the only place
where `WF` is used and the only lemma about a block that mentions an
intermediate environment.

{docstring SeaBed.Deep.Cert.body_run}

Read the statement as a proof rule. To prove something of the run of a
block, prove it of every environment `ρ` and every pair `X` of table and
checks, assuming only the state `St o ρ X body t (.ok ())`: `ρ` satisfies
the block's equations, and `X` is what `evalFix` computes.

# Step lemmas

A per-program proof starts from that state and walks the block, one op at a
time. Its working fact is `Rd ρ d w`: slot `d` of `ρ` holds the value `w`.

{docstring SeaBed.Deep.Cert.Rd}

Each kind of op has a _step lemma_. It consumes the state at the op and one
`Rd` fact per operand. It returns an `Rd` fact for the result, with the
value written out as a typed shallow expression, and the state at the
remaining ops. Here is the step for a load:

{docstring SeaBed.Deep.Cert.S.load}

The hypotheses say that slot `a` holds a memory `m` and slot `b` a pointer
`p`. The conclusion says that slot `d` holds `m.readBytes p n` as a bit
vector, and that the checks so far, `k`, have grown by the load's guard. The
operand-kind tests of the denotation are discharged inside the lemma, once
for all programs.

An `Rd` fact, once proved, is used unchanged by every later op that reads
the slot. A step therefore costs the same wherever it stands in the block.

The steps for a few ops are in `Cert.lean`; the rest are in
[`CertOps.lean`](source/SeaBed/Deep/CertOps.lean.html). A test checks that
every constructor of `PureOp` and `EffOp`, and every step lemma, occurs in
some certificate.

For a block that ends in `halt`, the last lemma assembles the certificate
from the well-formedness proof and the chain of steps.

{docstring SeaBed.Deep.Cert.single_halt}

# What the kernel's costs forced

A proof built this way is linear in size. Checking it in linear time needed
four further decisions, each a response to how Lean's kernel spends time.

## Chunks

The proof of a block is a chain of `have`s under the binders `o`, `ρ`, `X`:
one `have` per op, whose value is one application of a step lemma. The kernel
checks such a chain in linear time only when later types do not depend on
earlier `have`s. When a later type depends on an earlier `have`, the kernel's
work on that value grows with the distance to its last use. The kernel pays
the same cost when it unfolds the shallow term to compare it with the proof's
conclusion.

The builder therefore cuts a block into _chunks_ of 250 ops (the option
`sea_cert.chunk`). Each chunk gets its own definition `c0`, `c1`, … for the
term and its own theorem `s0`, `s1`, … for the proof. Inside a chunk the
distance is at most the chunk. Between chunks a value is an argument: a
chunk's definition takes the values it needs from earlier chunks as
parameters, and ends by calling the next chunk.

For the example, which fits in one chunk, the chunk theorem reads:

```lean (name := chunkThm)
#check Demo.C.s0
```
```leanOutput chunkThm
Demo.C.s0 (o : Oracle) (ρ : Env) (X : ObjTable × Except Outcome Unit) (t : ObjTable) (k : Except Outcome Unit)
  (st : Cert.St o ρ X Demo.C.R0 t k) : Passive.chk X.snd (Except.ok ()) = Demo.C.c0 o t k
```

## Closed statements about constants

The statement above mentions the ops of the chunk only through the constant
`Demo.C.R0`, a list of instructions. The builder defines one such constant
per chunk, each ending in the next. A theorem's type stays small this way.
Had the type contained the list itself, the list would occur once in the
type and again in the proof, and the kernel's caches would compare the two
copies structurally at every lookup.

More generally, the kernel never evaluates the semantics on the program.
Every per-program theorem is a closed statement about constants, and its
proof only applies generic lemmas, once per op. `Prog.denote` is unfolded in
the generic lemmas, which are checked once when the library is built.

## Raw literals and cheap side conditions

Slot numbers and sites are natural numbers, and a program has hundreds of
thousands of them. The builder writes them as raw literals, not as the
`OfNat.ofNat` terms that Lean's notation produces. The kernel compares raw
literals in one step and decides `Nat.ble` on them with big-number
arithmetic; an `OfNat.ofNat` term must be unfolded first.

Well-formedness is proved the same way: one lemma application per op, whose
side conditions are comparisons of literals that the kernel decides by
computation. A single Boolean function over the whole operand list would be
one proof instead of many, but the kernel takes longer to reduce it than to
decide the comparisons one by one.

## The order of a lemma's arguments

The kernel infers the type of an application one argument at a time, and it
caches the type of every prefix. All step lemmas therefore take their
arguments in one order: first those that stay the same through a chunk,
then those that repeat from op to op, then the slots and values particular
to the op, and the proofs last. For the same reason a step returns a
conjunction and not a structure. Projecting a field of a structure costs the
kernel one instantiation per parameter of the structure.

# Programs with several blocks

The commands `sea_cert_multi_prog` and `sea_cert_multi_file` handle loop-free
programs (they refuse a `sea.loop`, a `sea.box.all`, a site with a `ctx`
attribute, and, as the one-block commands do, the keyed, shadow and key-indexed memories,
`sea.mem.fill` and `sea.box.set`),
within the limits listed at the end of this section. The shallow side has one
definition per block, and a branch is a call of the target's definition, as
in the generated code of the earlier chapters. Here it is applied to the join
example of
[`SeaBed/Examples/Deep.lean`](source/SeaBed/Examples/Deep.lean.html), a
program of six blocks in which block 3 has two predecessors.

```lean (name := multiCheck)
sea_cert_multi_prog Demo.J Examples.Deep.joinCore

#check Demo.J.cert
```
```leanOutput multiCheck
Demo.J.cert (o : Oracle) (t : ObjTable) :
  Except.map (fun x => x.fst) (Examples.Deep.joinCore.denote o t) = Demo.J.bb0 o t
```
```lean (name := multiJoin)
#check Demo.J.bb3
```
```leanOutput multiJoin
Demo.J.bb3 (o : Oracle) (t : ObjTable) (v1 v8 : BitVec 8) : Except Outcome Unit
```

The definition of the join takes its _live-ins_: its argument `v8`, and the
value `v1` that it reads from the entry block.

The proof has one theorem per block. A join is entered from several
predecessors with different environments, so its theorem cannot fix the
environment. It speaks of every environment `σ` that holds the live-ins.

```lean (name := multiRun)
#check Demo.J.run3
```
```leanOutput multiRun
Demo.J.run3 (o : Oracle) (σ : Env) (t : ObjTable) (v1 v8 : BitVec 8) (h1 : Cert.Rd σ 1 (Val.bv 8 v1))
  (h8 : Cert.Rd σ 8 (Val.bv 8 v8)) (hsz : Array.size σ = 16) : Cert.RunsFrom Demo.J.A 2 3 σ o t (Demo.J.bb3 o t v1 v8)
```

The conclusion uses `RunsFrom`.

{docstring SeaBed.Deep.Cert.RunsFrom}

`RunsFrom p H b σ o t r` says that the run from block `b` gives `r` with any
fuel of at least `H`. The bound `H` is the block's _rank_, the number of
blocks on its longest path to an end; for block 3 above it is 2. Stating the
theorem for all sufficient fuel removes the fuel from the argument. A block
that branches to a block of lower rank only weakens the bound, by one
comparison of literals. Since the program has no loops, the builder
processes the blocks successors first and needs no induction.

The lemma for one block combines the body, as before, with the terminator.

{docstring SeaBed.Deep.Cert.block_run}

There is one lemma per terminator (`Blk.halt`, `Blk.unreachable`, `Blk.br`,
`Blk.condBr`). Entering a block binds its arguments and leaves every other
slot unchanged (`enter_spec`), which carries the `Rd` facts of live-ins
across the branch. Block lookup follows the pattern of the literals: the
builder proves `A.blocks[k]? = some B` for each block by one step from the
block before, so the kernel never evaluates an array lookup.

Finally the entry block's theorem gives the certificate.

{docstring SeaBed.Deep.Cert.cert_of_entry}

The builder refuses, with a message, what the proof does not cover: a loop; a
`sea.box.all`; an unreachable block; an entry block that takes arguments; a block whose argument
or result slots do not increase; a slot written twice; a read that is not
written on every path; a branch with the wrong number or types of values. The kernel would
reject the proof in any case. The builder's checks turn a kernel error into a
readable one.

# From a file: the final check

`sea_cert_prog` proves a theorem about the user's own term `P`. The builder
re-encodes the program as a constant `A`, and the kernel checks that `A`
unfolds to `P`. Nothing but the kernel and `Prog.denote` is trusted.

A file offers no term `P` to state the theorem about. The commands
`sea_cert_file` and `sea_cert_multi_file` parse and check a file, build the
certificate, and state it about the builder's constant `A`. This leaves a gap:
is `A` the program that the parser and checker produced? A bug in the
builder's encoding would yield a valid theorem about a different program.

The _final check_ closes the gap without evaluating anything.

{docstring SeaBed.Deep.Cert.Check.checkBuilt}

An encoder, `progExpr`, writes the term of the checked program constructor
by constructor. It is kept apart from the builder and written from the
definitions of the core types, so that a mistake in one is unlikely to be
repeated in the other. A comparison, `unfoldsTo`, then walks that term and
the value of `A` together. It compares constants and literals, and unfolds
the builder's list and block constants where it meets them. Unfolding a
definition is a step of definitional equality, so when the comparison
succeeds the two terms are equal by `rfl`. When it fails, the command
fails.

The comparison is linear in the program. On the largest benchmark program it
takes 1.3 s. An earlier version compiled `A` and evaluated it instead, which
took 84 s and trusted Lean's compiler to evaluate `A`. The parser, the
checker, the encoder and the comparison still run as compiled code and stay
trusted.
