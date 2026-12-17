-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Std.WP
import Std.Tactic.Do
import SeaBed.Shallow.Float

/-!
# The `Sea` monad: outcomes, the oracle, and the run state

This module fixes how a sea program runs in the shallow embedding. A program
is ordinary `do` code in the monad

    Sea := ReaderT Oracle (StateT ObjTable (Except Outcome))

and the module gives the effects that do not touch memory: `nondet`,
`assume` and `check` (the op `sea.assert`; `assert` is a keyword inside
`do`, so the op is called `check`), together with their Hoare triples for
the `vcgen` tactic and the theorem that ties the safety triple to the run.

The reference semantics is the interpreter `sea-run` in abstract mode at
sea-mlir e15adaa, with its default switches. Citations below are file:line
at that commit, abbreviated:
`I:` lib/Interp/Interpreter.cpp, `H:` include/sea/Interp/Interpreter.h,
`O:` include/sea/Dialect/Sea/SeaOps.td, `R:` tools/sea-run/sea-run.cpp,
`F:` lib/Interp/Fuzz.cpp.

## Why this monad stack

* **`Except Outcome`.** A run that does not halt normally ends in one of
  sea-run's other statuses (H:134-163). Each is a distinct constructor of
  `Outcome`, so a postcondition can treat them differently: safety allows
  `blocked` and forbids the rest.
* **`ReaderT Oracle`.** sea-run is deterministic once its inputs are fixed
  (`--input`, keyed by site and loop context; I:32-165). The oracle is
  those inputs. A nondet op reads it and never changes it, so a reader is
  enough. A property of the program quantifies over all oracles.
* **`StateT ObjTable`.** Each execution of `sea.alloca` or `sea.malloc`
  creates a new object whose name depends on how many objects that op has
  made before (I:1762-1773), and loads and stores check bounds against the
  object's runtime size. Both need state that grows during the run, so the
  table of objects is the state. Memory itself is *not* in the state: in
  the sea dialect memory is an SSA value (`!sea.mem`), so it is an ordinary
  Lean value passed between ops (see `SeaBed.Shallow.Memory`).

The state sits under the reader, so a predicate on a run point has the
shape `Oracle → ObjTable → Prop`, and the exception postcondition has the
shape `Outcome → Prop`: the outcome is what a run reports, and the state at
the point of failure is not observable.

Std.WP supports this stack: `ReaderT.instWPMonad`, `StateT.instWPMonad`
and `Except.instWPMonad` compose (Std/WP/Monad/Instances.lean), and the
examples in `SeaBed.Examples.StoreLoad` are proved with `vcgen` over it.
-/

namespace SeaBed

/-! ## Objects -/

/-- The kind of an object made by an op with a site. sea-run names them
`stack.<site>` (`sea.alloca`), `heap.<site>` (`sea.malloc`) and
`nondet.<site>` (`sea.ptr.nondet`) (I:1762-1804). Globals and functions
are named objects instead (`ObjId.global`, `ObjId.func`). -/
inductive ObjKind where
  | stack
  | heap
  | nondet
  deriving DecidableEq, Repr

/-- The identity of an object, as sea-run names it.

`mk kind site n` is the `n`-th object made by the allocation op with that
site; sea-run prints it as `<kind>.<site>` for `n = 1` and
`<kind>.<site>#n` after that (I:1762-1773). Using sea-run's name, rather
than a global counter, makes the oracle's memory keys the same as
sea-run's `--input <site>@<obj>+<off>` keys (section "Oracle" below).

`null` is object 0 of sea-run, the object of `sea.ptr.null` (size 0).

`global g` is the object of `sea.global @g`, and `func f` the object of
`sea.func_addr @f`: sea-run makes one object per name and run, shared by
every execution of every op that names it, and prints it as `global.g` or
`func.f` (I:1774-1784, I:1805-1812). -/
inductive ObjId where
  | null
  | mk (kind : ObjKind) (site : Nat) (n : Nat)
  | global (name : String)
  | func (name : String)
  deriving DecidableEq, Repr

/-- What the run knows about an allocated object (sea-run's `Object`,
H:198-212). Only the size is needed so far. The `alive` flag (for
`sea.free`, use-after-free and double free) and the heap flag are left out
until `sea.free` is modelled; alloca objects never die (I:1786-1789). -/
structure ObjInfo where
  id : ObjId
  /-- The size in bytes. sea-run keeps the size operand's value and
  compares offsets with it zero-extended or truncated to the pointer
  width (I:1095-1100); this slice has 64-bit pointers only. -/
  size : BitVec 64
  deriving Repr

/-- The objects allocated so far, newest first. A plain list: this is the
golden definition, not a fast one. -/
structure ObjTable where
  objs : List ObjInfo := []
  deriving Repr

/-- The table of a run's start: no objects. -/
def ObjTable.empty : ObjTable := {}

/-- Record a new object. -/
def ObjTable.push (t : ObjTable) (info : ObjInfo) : ObjTable := ⟨info :: t.objs⟩

/-- The info of object `id`, if it was allocated. -/
def ObjTable.lookup (t : ObjTable) (id : ObjId) : Option ObjInfo :=
  t.objs.find? (·.id == id)

/-- How many objects of this kind and site exist: the next one is number
`allocCount + 1` (sea-run's `allocCount`, I:1766). sea-run counts per op;
sites of allocation ops are unique (V:41-53), so counting per kind and site
is the same. -/
def ObjTable.allocCount (t : ObjTable) (kind : ObjKind) (site : Nat) : Nat :=
  t.objs.countP fun i => match i.id with
    | .mk k s _ => k == kind && s == site
    | _ => false

/-! ## Outcomes -/

/-- The memory-safety error kinds of sea-run (`RunErrorKind`, H:151-163;
`isMemorySafetyKind`, I:171-185). This slice needs `null` and `oob`.
sea-run also has `use-after-free`, `double-free` and `bad-free`; they are
added with `sea.free`. -/
inductive MemErrorKind where
  /-- An access through `sea.ptr.null` or null plus an offset (I:1086-1090). -/
  | null
  /-- An access with a cell outside `[0, size)` of its object
  (I:1097-1105). -/
  | oob
  deriving DecidableEq, Repr

/-- How a run that does not halt normally ends. A normal halt is the `.ok`
side of `Except`.

* `blocked`: `sea.assume` of 0, or `sea.unreachable`; sea-run's
  `assume-blocked` (I:2207-2208, I:2227-2229). An infeasible run, not a
  bug.
* `failed site`: `sea.assert` of 0; sea-run's `assert-failed`
  (I:2234-2236). `sea.assert` has no site attribute (O:142-152); `site` is
  a label the Lean program chooses, so a proof or a run can tell asserts
  apart. sea-run reports the op's location instead.
* `memError kind`: a memory-safety violation, sea-run's `error` status with
  a memory-safety kind (H:151-163). Without sea-run's `defer-memory-errors`
  option (the default) the run stops at the first one.
* `limit`: a run that sea-run stops with its `error` status and the
  `limit` kind (H:151-163; I:588-590): a step that has no meaning before
  placement, such as `sea.ptr.to_int` of a non-null pointer, a pointer
  cell loaded as an integer, an ordered `sea.ptr.cmp` across objects, or
  a range op of more than 2^20 cells. It is not a memory-safety error, and
  it is not a bug of the program in C terms, but the program has no
  abstract meaning there, so it counts as a violation: a proof must rule
  it out.
* `stuck`: the run reached a state that sea-run cannot reach: an access
  through a pointer whose object is not in the object table. This can only
  come from a Lean program that builds a pointer by hand. In the
  denotation of an imported program (`SeaBed.Deep.Denote`) it is also
  the end of a run that meets an operand of the wrong kind, reads a slot
  that nothing wrote, branches to a block the program does not have, or
  runs out of fuel; the checker (`SeaBed.Deep.Check`) rejects the
  programs that would, so there it is the trace of a checker bug. It is
  kept distinct, and it counts as a violation, so that a proof cannot
  pass through it unnoticed.

sea-run's `step-limit` is an interpreter cut-off, not an outcome: a run
cut off is a prefix of a longer or non-terminating run. A loop of the
shallow embedding (`SeaBed.Shallow.Loop`) that runs out of fuel is cut as
`blocked`, which safety allows (partial correctness). sea-run's `layout`
errors have no constructor yet: this slice has no word layouts. The
`limit` errors that come from the input source (a missing or oversized
input) cannot occur, as the oracle is total. -/
inductive Outcome where
  | blocked
  | failed (site : Nat)
  | memError (kind : MemErrorKind)
  | limit
  | stuck
  deriving DecidableEq, Repr

/-- The outcomes a safe program may reach besides a normal halt: only
`blocked`. An assert failure, a memory-safety error and `stuck` are all
violations. This is the exception postcondition of the safety triple. -/
def Outcome.Benign : Outcome → Prop
  | .blocked => True
  | _ => False

@[simp, grind =] theorem Outcome.benign_blocked : Outcome.Benign .blocked = True := rfl
@[simp, grind =] theorem Outcome.benign_failed : Outcome.Benign (.failed s) = False := rfl
@[simp, grind =] theorem Outcome.benign_memError :
    Outcome.Benign (.memError k) = False := rfl
@[simp, grind =] theorem Outcome.benign_limit : Outcome.Benign .limit = False := rfl
@[simp, grind =] theorem Outcome.benign_stuck : Outcome.Benign .stuck = False := rfl

/-! ## Oracle -/

/-- One entry of a context: the stack of loop positions that names a copy of
a site, outermost first (Unroll.md and PureLoops.md in sea-mlir).

* `iter n` is iteration `n` (from 0) of the loop the entry belongs to.
* `summary` is the one iteration that stands for every iteration in the
  summary of a loop (`SeaBed.Shallow.Loop`). No run of the original
  program produces it, so the keys under it are disjoint from every key a
  real iteration reads, by construction. -/
inductive CtxEntry where
  | iter (n : Nat)
  | summary
  deriving DecidableEq, Repr

/-- A context: a site copy's loop positions, outermost first. A loop-free
program runs at the empty context. -/
abbrev Ctx := List CtxEntry

/-- The values of a run's nondeterministic choices: sea-run's inputs
(the `input` option, R:64-68; key forms in F:47-83). An input is keyed by
a site and a context (`Ctx`); a loop-free program reads at the context
`[]` only.

* `scalarAt c site w` is the value of `sea.nondet [site] : iw` at context
  `c`, sea-run's key `<site>=<v>` for `c = []`. One value per site and
  context: sea-run gives a site the same input every time it executes in
  one context (I:109-130). The width is an argument so that the value has
  the right type without truncation; a site has one width in a well-typed
  program.
* `cellAt c site obj off` is the byte at offset `off` of object `obj` in
  the memory made by `sea.mem.nondet [site]` at context `c`, sea-run's key
  `<site>@<obj>+<off>` for `c = []` (I:1393-1421): the byte memories
  `!sea.mem<!sea.ptr<64>, i8>` (`Mem`).
* `wcellAt c site w obj off` is the `w`-bit cell at offset `off` of
  object `obj` in a memory of `w`-bit cells made by `sea.mem.nondet
  [site]` or havocked by `sea.memhavoc [site]` (`KMem`,
  `SeaBed.Shallow.KMem`), with the same key. The offset is a number: a
  shadow memory has offsets past 2^64 - 1. A site makes one memory, so
  a program reads one of `cellAt` and `wcellAt` for it, and an input
  file gives both from the same key (`Oracle.ofInputs`).
* `fp` is the interpretation of the `sea.fp` ops (`SeaBed.Shallow.Float`).
  It is not an input of sea-run's and has no key: no context shifts it
  and no havoc changes it. It is in the oracle so that a property of a
  program, which quantifies over all oracles, holds for every
  interpretation of floating-point arithmetic.

The ops read through `Oracle.scalar` and `Oracle.cell`, the view at `[]`.
A loop body runs on the oracle shifted by its iteration's context
(`Oracle.shift`, `Sea.atCtx`), so the same ops read at that context
without naming it.

sea-run reads a memory cell lazily, at the first load that needs it, and
a missing input is a `limit` error. The oracle here is total, so reading
eagerly and reading lazily give the same values, and the missing-input
error does not arise. -/
structure Oracle where
  /-- The value of `sea.nondet [site] : iw` at a context. -/
  scalarAt : Ctx → Nat → (w : Nat) → BitVec w
  /-- The byte of a `sea.mem.nondet [site]` memory at a context, object and
  offset. -/
  cellAt : Ctx → Nat → ObjId → BitVec 64 → BitVec 8
  /-- The `w`-bit cell of a `sea.mem.nondet [site]` or `sea.memhavoc
  [site]` memory of `w`-bit cells at a context, object and offset. -/
  wcellAt : Ctx → Nat → (w : Nat) → ObjId → Nat → BitVec w
  /-- The interpretation of the `sea.fp` ops. -/
  fp : FPInterp

/-- The value of scalar site `site` at the current context (`[]` of this
oracle's view). -/
def Oracle.scalar (o : Oracle) (site : Nat) (w : Nat) : BitVec w := o.scalarAt [] site w

/-- The cells of memory site `site` at the current context. -/
def Oracle.cell (o : Oracle) (site : Nat) : ObjId → BitVec 64 → BitVec 8 := o.cellAt [] site

/-- The `w`-bit cells of memory site `site` at the current context. -/
def Oracle.wcell (o : Oracle) (site w : Nat) : ObjId → Nat → BitVec w := o.wcellAt [] site w

/-- An oracle from its view at context `[]`: every context reads the same
values, and every cell of a memory other than the byte data memory
(`wcellAt`) is 0. The `sea.fp` ops read `FPInterp.zero`. Used by
examples, where only `[]` is read. -/
def Oracle.ofFlat (scalar : Nat → (w : Nat) → BitVec w)
    (cell : Nat → ObjId → BitVec 64 → BitVec 8) : Oracle :=
  ⟨fun _ => scalar, fun _ => cell, fun _ _ w _ _ => 0#w, .zero⟩

/-- The oracle seen under context `d`: key `(c, site)` of the result is key
`(d ++ c, site)` of `o`. -/
def Oracle.shift (d : Ctx) (o : Oracle) : Oracle :=
  ⟨fun c => o.scalarAt (d ++ c), fun c => o.cellAt (d ++ c), fun c => o.wcellAt (d ++ c), o.fp⟩

@[simp] theorem Oracle.shift_nil (o : Oracle) : o.shift [] = o := rfl

theorem Oracle.shift_shift (d e : Ctx) (o : Oracle) : (o.shift d).shift e = o.shift (d ++ e) := by
  simp [Oracle.shift, List.append_assoc]

/-- The all-zero oracle: every nondet value and every memory cell is 0, at
every context, as sea-run's `missing=zero` option gives them; the
`sea.fp` ops read `FPInterp.zero`. -/
def Oracle.zero : Oracle :=
  ⟨fun _ _ w => 0#w, fun _ _ _ _ => 0, fun _ _ w _ _ => 0#w, .zero⟩

/-! ## The monad -/

/-- A sea program's computation; see the module docstring for the stack. -/
abbrev Sea := ReaderT Oracle (StateT ObjTable (Except Outcome))

/-- Run `x` on oracle `o` from the object table `t`. -/
def Sea.run' (x : Sea α) (o : Oracle) (t : ObjTable := .empty) : Except Outcome (α × ObjTable) :=
  (x.run o).run t

/-- A short report of a run, in the spirit of sea-run's `status:` line. -/
def Sea.status (x : Sea α) (o : Oracle) : String :=
  match x.run' o with
  | .ok _ => "halted"
  | .error e => reprStr e

/-- The word sea-run prints on its `status:` line for a run that ends in
this outcome (I:222-238). A memory-safety error and a `limit` error are
both sea-run's `error`; `stuck` has no sea-run counterpart. -/
def Outcome.seaRunStatus : Outcome → String
  | .blocked => "assume-blocked"
  | .failed _ => "assert-failed"
  | .memError _ => "error"
  | .limit => "error"
  | .stuck => "stuck"

/-- A one-line report of a run in sea-run's words, `status: <word>`,
followed by the outcome itself. -/
def Sea.report (x : Sea α) (o : Oracle) : String :=
  match x.run' o with
  | .ok _ => "status: halted"
  | .error e => s!"status: {e.seaRunStatus} ({reprStr e})"

namespace Sea

/-- `sea.nondet [site] : iw` (O:154-171; I:2313-2321): the oracle's value
for the site. -/
def nondet (w : Nat) (site : Nat) : Sea (BitVec w) :=
  fun o t => .ok (o.scalar site w, t)

/-- A `sea.fp` op: the value `g` gives under the oracle's interpretation
of the FP ops (`Oracle.fp`), for instance `Sea.fp (·.bin e .add rm .f32
x y)` for `sea.fp.add`. The op is pure and total in sea-mlir; it reads
the oracle because its meaning is a parameter of the semantics
(`SeaBed.Shallow.Float`). -/
def fp (g : FPInterp → α) : Sea α :=
  fun o t => .ok (g o.fp, t)

/-- `sea.assume` (O:130; I:2227-2233): continue if the condition holds,
otherwise end the run as `blocked`. -/
def assume (c : Bool) : Sea Unit :=
  fun _ t => if c then .ok ((), t) else .error .blocked

/-- `sea.assert` (O:142; I:2234-2236): continue if the condition holds,
otherwise end the run as `failed site`. -/
def check (site : Nat) (c : Bool) : Sea Unit :=
  fun _ t => if c then .ok ((), t) else .error (.failed site)

end Sea

/-! ## Specifications for `vcgen`

Preconditions are written as lattice formulas (`⌜·⌝`, `⇨`, `⊓`) where
they have to split on a condition: `vcgen` handles those, and turns each
side into its own verification condition. -/

open Std.WP Lean.Order

section Specs
variable {epost : Outcome → Prop}

@[spec] theorem Sea.nondet_spec (w site : Nat) {post : BitVec w → Oracle → ObjTable → Prop} :
    Triple (Sea.nondet w site) (fun o t => post (o.scalar site w) o t) post epost :=
  ⟨fun _ _ h => h⟩

@[spec] theorem Sea.fp_spec (g : FPInterp → α) {post : α → Oracle → ObjTable → Prop} :
    Triple (Sea.fp g) (fun o t => post (g o.fp) o t) post epost :=
  ⟨fun _ _ h => h⟩

@[spec] theorem Sea.assume_spec (c : Bool) {post : Unit → Oracle → ObjTable → Prop} :
    Triple (Sea.assume c)
      ((⌜c = true⌝ ⇨ post ()) ⊓ ⌜c = false → epost .blocked⌝) post epost :=
  ⟨fun o t h => by
    simp only [meet_apply, himp_apply, CompleteLattice.ofProp_apply, meet_prop_eq_and,
      himp_prop_eq_imp, ofProp_prop_eq] at h
    cases c <;> simp_all [Sea.assume, wp, WP.wpTrans, pushExcept, ReaderT.run, StateT.run]⟩

@[spec] theorem Sea.check_spec (site : Nat) (c : Bool) {post : Unit → Oracle → ObjTable → Prop} :
    Triple (Sea.check site c)
      ((⌜c = true⌝ ⇨ post ()) ⊓ ⌜c = false → epost (.failed site)⌝) post epost :=
  ⟨fun o t h => by
    simp only [meet_apply, himp_apply, CompleteLattice.ofProp_apply, meet_prop_eq_and,
      himp_prop_eq_imp, ofProp_prop_eq] at h
    cases c <;> simp_all [Sea.check, wp, WP.wpTrans, pushExcept, ReaderT.run, StateT.run]⟩

end Specs

/-- The safety triple of a program: from any oracle and any object table,
every run halts or is blocked. It quantifies over every initial object
table, including malformed ones, which only strengthens it; fresh ids
shadow older entries. -/
abbrev Sea.Safe (p : Sea α) : Prop :=
  ⦃fun _ _ => True⦄ p ⦃fun _ _ _ => True; Outcome.Benign⦄

/-- The safety triple means what it should on the run: no oracle drives
the program to an assert failure, a memory-safety error, or `stuck`. The
only way a safe program can stop early is `blocked`. -/
theorem Sea.benign_of_safe {p : Sea α} (h : Sea.Safe p) (o : Oracle) (t : ObjTable)
    {e : Outcome} (he : p.run' o t = .error e) : e = .blocked := by
  have := h.le_wp o t trivial
  simp only [wp, WP.wpTrans, Sea.run', ReaderT.run, StateT.run, pushExcept,
    PredTrans.pushArg] at this he
  rw [he] at this
  cases e <;> simp_all [Outcome.Benign]

/-- No oracle leads to an assert failure. -/
theorem Sea.no_failed_of_safe {p : Sea α} (h : Sea.Safe p) (o : Oracle) (t : ObjTable)
    (site : Nat) : p.run' o t ≠ .error (.failed site) :=
  fun he => by cases Sea.benign_of_safe h o t he

/-- No oracle leads to a memory-safety error. -/
theorem Sea.no_memError_of_safe {p : Sea α} (h : Sea.Safe p) (o : Oracle) (t : ObjTable)
    (k : MemErrorKind) : p.run' o t ≠ .error (.memError k) :=
  fun he => by cases Sea.benign_of_safe h o t he

end SeaBed
