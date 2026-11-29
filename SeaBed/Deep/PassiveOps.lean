-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Core
import SeaBed.Shallow.Guards

/-!
# The functions the printed passive form calls

The printed passive form (`SeaBed.Deep.PassivePrint`) writes each let
of a block as one application `@f a₁ … aₙ` whose operands are names or
literals, so that the manual elaborator (`SeaBed.Deep.PassiveElab`) can
build it from a template. Most lets call the functions the core itself
applies in `PureOp.eval` and `EffOp.value` (`BinK.eval`, `Pred.eval`,
`Mem.readBytes`, `ObjTable.alloc`, `Total.memmove`, ...). Where the core
writes notation, an `if`, a structure literal or a nested application,
this module gives it a name, with the core's own expression as its
body:

* `boolCmp`, `select*`, `concat`, `ptrBase`, `ptrEq`, `ptrNe`: the
  cases of `PureOp.eval` written with `==`, `if`, `++`, `Ptr.mk`;
* `nondetBool`, `ptrNondet`, `global`, `funcAddr`, `memNondet`,
  `memhavoc`: the cases of `EffOp.value` that apply a function to a
  constant or to the oracle's cells;
* `chk`, the glue of the checks: a guard's error, else the rest.

Nothing here is a new meaning: each body is the expression of the case
it names.
-/

namespace SeaBed.Passive

open SeaBed.Deep

/-- The check combinator of a block: the first error, else the rest. -/
def chk (g r : Except Outcome Unit) : Except Outcome Unit :=
  match g with
  | .ok () => r
  | .error e => .error e

/-- `PureOp.boolCmp ne`. -/
def boolCmp (ne : Bool) (x y : Bool) : Bool := if ne then x != y else x == y

/-- `PureOp.select`, one per kind. -/
def selectBool (c : Bool) (x y : Bool) : Bool := if c then x else y
def selectBv (w : Nat) (c : Bool) (x y : BitVec w) : BitVec w := if c then x else y
def selectPtr (c : Bool) (x y : Ptr) : Ptr := if c then x else y
def selectMem (c : Bool) (x y : Mem) : Mem := if c then x else y

/-- `PureOp.concat w1 w2`. -/
def concat (w1 w2 : Nat) (x : BitVec w1) (y : BitVec w2) : BitVec (w1 + w2) := x ++ y

/-- `PureOp.ptrBase`. -/
def ptrBase (p : Ptr) : Ptr := Ptr.mk p.obj 0

/-- `PureOp.ptrEq` and `PureOp.ptrNe`. -/
def ptrEq (a b : Ptr) : Bool := a == b
def ptrNe (a b : Ptr) : Bool := a != b

/-- The value of `EffOp.nondetBool site`. -/
def nondetBool (o : Oracle) (site : Nat) : Bool := o.scalar site 1 == 1#1

/-- The pointer and table of `EffOp.ptrNondet site`. -/
def ptrNondet (t : ObjTable) (site : Nat) : Ptr × ObjTable := t.alloc .nondet 0 site

/-- The pointer and table of `EffOp.global name size`. -/
def global (t : ObjTable) (name : String) (size : BitVec 64) : Ptr × ObjTable :=
  t.named (.global name) size

/-- The pointer and table of `EffOp.funcAddr name`. -/
def funcAddr (t : ObjTable) (name : String) : Ptr × ObjTable := t.named (.func name) 0

/-- The value of `EffOp.memNondet site`. -/
def memNondet (o : Oracle) (site : Nat) : Mem := { byte := o.cell site }

/-- The value of `EffOp.memhavoc site tracked`. -/
def memhavoc (o : Oracle) (site : Nat) (m : Mem) (p : Ptr) (len : BitVec 64) (tracked : Bool) :
    Mem :=
  Total.memhavoc (o.cell site) m p len tracked

end SeaBed.Passive
