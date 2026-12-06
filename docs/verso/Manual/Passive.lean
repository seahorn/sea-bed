-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import VersoManual
import SeaBed.Shallow.Guards
import SeaBed.Deep.Passive
import SeaBed.Deep.PassiveSound
import SeaBed.Deep.PassiveOps
import SeaBed.Deep.PassivePrint
import SeaBed.Deep.PassiveElab
import Manual.Deep

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open SeaBed SeaBed.Deep

set_option verso.code.warnLineLength 100
set_option verso.docstring.allowMissing true

#doc (Manual) "Large programs: the passive form" =>

The previous chapters give two ways to obtain a Lean term for a sea program:
generate `do` code and let Lean elaborate it, or write the core program as a
literal and unfold its denotation. Neither survives a benchmark program of a
few hundred thousand ops. This chapter explains why, and describes the
_passive form_, a shape of program that Lean can take in at that size.

Sources:
[`SeaBed/Shallow/Guards.lean`](source/SeaBed/Shallow/Guards.lean.html),
[`SeaBed/Deep/Passive.lean`](source/SeaBed/Deep/Passive.lean.html),
[`PassiveSound.lean`](source/SeaBed/Deep/PassiveSound.lean.html),
[`PassivePrint.lean`](source/SeaBed/Deep/PassivePrint.lean.html),
[`PassiveOps.lean`](source/SeaBed/Deep/PassiveOps.lean.html),
[`PassiveElab.lean`](source/SeaBed/Deep/PassiveElab.lean.html).

# Why generated code is slow

A generated block is one long `do` block: a chain of monadic binds, one per
op. Lean's elaborator was built for code that people write, and its time on
such a chain grows faster than the chain. A block of 10,000 ops takes
minutes and gigabytes. Cutting the block into a chain of definitions of 250
ops each, as `sea-bed-gen --split` does, brings the same block well under a
minute. Even so, the largest benchmark program, one block of about 270,000
ops, took 1401 s and 30 GB to elaborate as `do` code.

A `do` block asks a lot of Lean. For every line the elaborator expands
notation, searches for instances and unifies types; each op adds a bind and a
continuation, so the term nests as deep as the block is long; and the compiler
then turns each line into a closure. sea-bed has not profiled which of these
dominates. One fact is known: simpler text is not enough. On the explicit text
introduced below, where each line is one fully annotated application, Lean's
elaborator still needs 187 s for a program of 10,852 lines, and it needs its
recursion and heartbeat limits raised beyond a few hundred lines.

sea-bed therefore does not ask Lean's elaborator to elaborate a large
program at all. It puts the program into a form so regular that a small
special-purpose elaborator can build the term directly, and it checks that
elaborator against Lean's. The passive form is that form. In it a block is a
flat chain of definitions with no binds, an op that can fail no longer sits
in the middle of the chain, and every line is an instance of one of a few
shapes.

# Guards and values

The first step separates what an op computes from whether it fails. Each
shallow op that can end a run is split into two parts.

Its _guard_ is a value of type `Except Outcome Unit`. It depends only on the
object table at the op and on the op's operands, and it fails exactly when
the op fails, with the same outcome.

Its _value_ is a total function of the same arguments. It returns what the
op returns when the guard passes. When the guard fails it returns something
arbitrary, which nothing reads.

One lemma per op says that the op is its guard followed by its value. For a
load:

```lean
example (n : Nat) (m : Mem) (p : Ptr) (o : Oracle) (t : ObjTable) :
    Sea.load n m p o t =
      (Guard.load t m p n).map fun _ => (m.readBytes p n, t) :=
  Sea.load_eq_guard o t n m p
```

{docstring SeaBed.Guard.load}

The deep embedding lifts the split to the constructors of the core, with the
decoding of operands included. A wrong operand kind is part of the guard and
gives `stuck`; the value in that case is `poison`.

{docstring SeaBed.Deep.EffOp.eval_eq_guard}

# The passive form

In passive form a block has three parts, in this order.

The _lets_ come first: every op of the block, in program order, as its total
value. Since no let can fail, the lets are a straight chain of definitions.

The _checks_ follow: the guard of every op that can fail, in program order.
The first check that fails ends the run with its outcome. `sea.assume` and
`sea.assert` are checks like any other.

The _terminator_ comes last, as in the core.

{docstring SeaBed.Deep.PBlock}

Moving the checks behind the lets is sound because the lets are total and
the checks are tried in program order. If the third op of a block fails, the
passive block still computes the values of the fourth and fifth, from
arbitrary inputs, and then stops at the third check without using them.

Two details make this work.

*The object table is a value.* In the core the table is the state of the
monad. A passive block has no state, so the table becomes an SSA value. The
block starts with its entry table; each op that allocates makes the next
table from the previous one; each guard names the table that was current at
its op.

*Every let writes a fresh slot.* In the core a slot is written when its op
runs, but in the passive form all lets run before the first check. A check
must still read the values its op read. So each let gets a slot of its own,
and at the end of the block the last value of each original slot is copied
back. For a checked program, in which each slot is written once, this is a
renaming. Fresh slots are numbered after the program's own slots, from `slots
+ 2` (here 9).

The function `passivize` builds the passive form.

{docstring SeaBed.Deep.passivize}

Here are the checks it produces for the example program. Each names its op,
its operand slots after renaming, and its table.

```lean (name := checks)
#eval (passivize Demo.core).blocks[0]!.checks
```
```leanOutput checks
[SeaBed.Deep.PCheck.eff (SeaBed.Deep.EffOp.alloca 1) [10] 0,
 SeaBed.Deep.PCheck.eff (SeaBed.Deep.EffOp.store 8 false) [12, 11, 9] 1,
 SeaBed.Deep.PCheck.eff (SeaBed.Deep.EffOp.load 8) [13, 11] 1,
 SeaBed.Deep.PCheck.pure (SeaBed.Deep.PureOp.icmp (SeaBed.Sea.Pred.eq) 64) [14, 9],
 SeaBed.Deep.PCheck.eff (SeaBed.Deep.EffOp.check 0) [15] 1]
```

The store and the load are checked against table 1, the table after the
`alloca`. The checks of `alloca` and `icmp` test only operand kinds.

## Soundness

A passive program has its own run function, `PassiveProg.outcome`: evaluate
the lets, run the checks, follow the terminator. The main theorem of this
chapter says that it computes the outcome of the denotation.

{docstring SeaBed.Deep.passivize_sound}

The theorem's only hypothesis is that the program has no `sea.loop` and no
`sea.box.all` (`p.LoopFree`), the terminators whose run depends on the loop
fuel. It holds for every such `Prog`, including programs the checker
would reject, because the `stuck` cases are checks too and the
renaming handles slots written twice or read before they are written. The
right-hand side drops the final object table with `.map (·.1)`, since the
outcome of a run is all that a property speaks about.

The proof is a simulation between the two run functions, block by block; it
is in [`PassiveSound.lean`](source/SeaBed/Deep/PassiveSound.lean.html). It
is also tested: `sea-bed-run --passive` runs both functions on every input
and reports any difference.

## Modes

A passive program can be run in two modes. `PassiveProg.outcome` is the mode
`check`, the semantics of `sea-run`. In the mode `assume`, a guard that
fails with a memory-safety error blocks the run instead, which gives the
meaning of a program whose accesses are assumed to be in bounds.

{docstring SeaBed.Deep.Mode.apply}

# Printing the passive form

The printer `printPassive` writes a passive program as text for Lean: one
`sea_passive` command, one item per line.

```lean (name := printed)
#eval IO.println <|
  match PassivePrint.printPassive (passivize Demo.core) "Demo.P" with
  | .ok text => text
  | .error e => e
```
```leanOutput printed
sea_passive Demo.P
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let v9 : BitVec 64 := @SeaBed.Oracle.scalar o 0 64
sea_let v10 : BitVec 64 := @BitVec.ofNat 64 8
sea_let r1 : SeaBed.Ptr × SeaBed.ObjTable := @SeaBed.ObjTable.alloc t SeaBed.ObjKind.stack v10 1
sea_let t1 : SeaBed.ObjTable := @Prod.snd SeaBed.Ptr SeaBed.ObjTable r1
sea_let v11 : SeaBed.Ptr := @Prod.fst SeaBed.Ptr SeaBed.ObjTable r1
sea_let v12 : SeaBed.Mem := @SeaBed.Passive.memNondet o 2
sea_let v13 : SeaBed.Mem := @SeaBed.Mem.writeBytes v12 v11 8 v9
sea_let v14 : BitVec 64 := @SeaBed.Mem.readBytes v13 v11 8
sea_let v15 : Bool := @SeaBed.Sea.Pred.eval 64 SeaBed.Sea.Pred.eq v14 v9
sea_check @SeaBed.Guard.store t1 v11 8
sea_check @SeaBed.Guard.load t1 v13 v11 8
sea_check @SeaBed.Guard.check 0 v15
sea_halt
```

Each block becomes one definition that takes the oracle and the entry table
and returns `Except Outcome Unit`. A block with successors is printed after
them, and a branch is a call. As in the generated `do` code, values from
dominating blocks are passed as parameters.

The text differs from the passive form in one respect: it is typed. The
passive form holds `Val`s and tests their kinds; the text declares `v9` a
`BitVec 64` and applies `Mem.writeBytes` to it directly. The printer
therefore computes the type of every value and refuses a program in which an
operand has the wrong type. The kind checks disappear from the text, which
is why only three of the five checks above are printed. The printer covers
the byte data memory only: it refuses `sea.mem.const`, `sea.shadow.key` and
the ops of the other memories (`KMem`), and it does not print
`sea.mem.fill` and `sea.box.set` yet; the passive form itself covers all of
them. Like the
passive form, it refuses a `sea.loop` and a `sea.box.all`, whose run depends
on the loop fuel.

Every right-hand side lies in a small explicit fragment: a name, or a fully
qualified function applied with `@` to names, literals and constants. Widths
are explicit. Nothing in the text needs instance search, unification or
notation.

# Two elaborators

The command `sea_passive` has two implementations for the same text.

The first is a macro. It expands the items into ordinary definitions and
leaves them to Lean's elaborator. For the text above it produces this term,
in which the checks form a chain through the combinator `Passive.chk`:

```lean (name := printBb0)
set_option sea_passive.mode "lean" in
sea_passive Demo.P
sea_block bb0 (o : SeaBed.Oracle) (t : SeaBed.ObjTable)
sea_let v9 : BitVec 64 := @SeaBed.Oracle.scalar o 0 64
sea_let v10 : BitVec 64 := @BitVec.ofNat 64 8
sea_let r1 : SeaBed.Ptr × SeaBed.ObjTable := @SeaBed.ObjTable.alloc t SeaBed.ObjKind.stack v10 1
sea_let t1 : SeaBed.ObjTable := @Prod.snd SeaBed.Ptr SeaBed.ObjTable r1
sea_let v11 : SeaBed.Ptr := @Prod.fst SeaBed.Ptr SeaBed.ObjTable r1
sea_let v12 : SeaBed.Mem := @SeaBed.Passive.memNondet o 2
sea_let v13 : SeaBed.Mem := @SeaBed.Mem.writeBytes v12 v11 8 v9
sea_let v14 : BitVec 64 := @SeaBed.Mem.readBytes v13 v11 8
sea_let v15 : Bool := @SeaBed.Sea.Pred.eval 64 SeaBed.Sea.Pred.eq v14 v9
sea_check @SeaBed.Guard.store t1 v11 8
sea_check @SeaBed.Guard.load t1 v13 v11 8
sea_check @SeaBed.Guard.check 0 v15
sea_halt

#print Demo.P.bb0
```
```leanOutput printBb0
def Demo.P.bb0 : Oracle → ObjTable → Except Outcome Unit :=
fun o t =>
  have v9 := o.scalar 0 64;
  have v10 := 8#64;
  have r1 := t.alloc ObjKind.stack v10 1;
  have t1 := r1.snd;
  have v11 := r1.fst;
  have v12 := Passive.memNondet o 2;
  have v13 := v12.writeBytes v11 8 v9;
  have v14 := v13.readBytes v11 8;
  have v15 := Sea.Pred.eq.eval v14 v9;
  have k1 := Guard.store t1 v11 8;
  have k2 := Passive.chk k1 (Guard.load t1 v13 v11 8);
  have k3 := Passive.chk k2 (Guard.check 0 v15);
  Passive.chk k3 (Except.ok ())
```

The second implementation, the default, is the _manual elaborator_. It builds
the same term without running Lean's term elaborator on the program. It rests
on one observation: the right-hand sides of a large program are instances of a
few shapes. All 64-bit additions look alike, and so do all 8-byte loads. The
manual elaborator calls such a shape a _template_. Its key is the function at
the head, the static arguments such as widths, and the types of the operands.
Lean's elaborator elaborates each template once; the manual elaborator then
instantiates it by substitution for every item with that key. It builds the
rest of the definition directly: the chain of `have`s, the chain of checks,
and the calls. The three nki gather programs of the last chapter's table need
22 templates between them.

Lean's kernel checks every definition the manual elaborator adds, so the
result is always a well-typed term. The kernel cannot tell whether it is the
term the text denotes. For that, the manual elaborator checks itself against
Lean's elaborator in three ways.

*Templates.* In every run, each template is compared with what Lean's
elaborator produces for the first item with its key, elaborated as a
one-item definition. The two terms must be identical.

*Glue.* In every run, each finished definition is read back and compared
with the text: its parameters, the names, types and order of its `have`s,
the variable every operand refers to, the callee and arguments of every
call. The comparison resolves a name as Lean does, to the innermost binder
with that name, and it works from the term and the text alone, not from the
manual elaborator's own tables.

*Differential mode.* With `sea_passive.mode "diff"` the command runs both
implementations and requires identical definitions. This is feasible only
for programs small enough for Lean's elaborator; the tests use it on a set
of programs that covers every op.

The manual elaborator rejects any text outside the explicit fragment, and
any text whose meaning could depend on context that Lean's elaborator sees
and the manual one does not. The tests in
[`SeaBed/Tests/PassiveElab.lean`](source/SeaBed/Tests/PassiveElab.lean.html)
also inject faults into it, such as swapped operands or a wrong table, and
confirm that the checks catch each one.

A command defined in an imported module runs in Lean's interpreter. The
executable `sea-bed-elab` is Lean's frontend with the manual elaborator
compiled in, which makes each item about seven times faster. With it, the
largest benchmark program elaborates in 34 s; the last chapter has the
table.

# What the passive form does not give

`passivize_sound` relates the passive program, a data structure, to the
denotation. The printed text is a different object: Lean definitions that
are meant to compute `(passivize p).outcome`. No theorem connects the two.
The link is the printer, which writes one line per op, and tests that run
both on the same inputs.

The next chapter gives a route without this gap: it builds a term of the same
shape together with a proof.
