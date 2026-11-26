import Std.WP
import Std.Tactic.Do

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
  (`--input`, keyed by site; I:32-165). The oracle is those inputs. A
  nondet op reads it and never changes it, so a reader is enough. A
  property of the program quantifies over all oracles.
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

/-- The kind of an allocated object. sea-run names objects `stack.<site>`
and `heap.<site>` (I:1762-1793). Room for `global`, `nondet` (from
`sea.ptr.nondet`) and `func` when those ops arrive. -/
inductive ObjKind where
  | stack
  | heap
  deriving DecidableEq, Repr

/-- The identity of an object, as sea-run names it.

`mk kind site n` is the `n`-th object made by the allocation op with that
site; sea-run prints it as `<kind>.<site>` for `n = 1` and
`<kind>.<site>#n` after that (I:1762-1773). Using sea-run's name, rather
than a global counter, makes the oracle's memory keys the same as
sea-run's `--input <site>@<obj>+<off>` keys (section "Oracle" below).

`null` is object 0 of sea-run, the object of `sea.ptr.null` (size 0). -/
inductive ObjId where
  | null
  | mk (kind : ObjKind) (site : Nat) (n : Nat)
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
    | .null => false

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
  a memory-safety kind (H:151-163). Without `--defer-memory-errors` (the
  default) the run stops at the first one.
* `stuck`: the run reached a state that sea-run cannot reach: an access
  through a pointer whose object is not in the object table. This can only
  come from a Lean program that builds a pointer by hand. It is kept
  distinct, and it counts as a violation, so that a proof cannot pass
  through it unnoticed.

sea-run's `step-limit` and its `limit` and `layout` errors have no
constructor yet: this slice has no loops, no word layouts, and an oracle
that is total, so a missing or oversized input cannot occur. -/
inductive Outcome where
  | blocked
  | failed (site : Nat)
  | memError (kind : MemErrorKind)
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
@[simp, grind =] theorem Outcome.benign_stuck : Outcome.Benign .stuck = False := rfl

/-! ## Oracle -/

/-- The values of a run's nondeterministic choices: sea-run's inputs
(`--input`, R:64-68; key forms in F:47-83).

* `scalar site w` is the value of `sea.nondet [site] : iw`, sea-run's key
  `<site>=<v>`. One value per site: sea-run gives a site the same input
  every time it executes (I:109-130). The width is an argument so that the
  value has the right type without truncation; a site has one width in a
  well-typed program.
* `cell site obj off` is the byte at offset `off` of object `obj` in the
  memory made by `sea.mem.nondet [site]`, sea-run's key
  `<site>@<obj>+<off>` (I:1393-1421). This slice has exact `i8` memories
  only, so a cell is a byte.

sea-run reads a memory cell lazily, at the first load that needs it, and
a missing input is a `limit` error. The oracle here is total, so reading
eagerly and reading lazily give the same values, and the missing-input
error does not arise. -/
structure Oracle where
  scalar : Nat → (w : Nat) → BitVec w
  cell : Nat → ObjId → BitVec 64 → BitVec 8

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

namespace Sea

/-- `sea.nondet [site] : iw` (O:154-171; I:2313-2321): the oracle's value
for the site. -/
def nondet (w : Nat) (site : Nat) : Sea (BitVec w) :=
  fun o t => .ok (o.scalar site w, t)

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
