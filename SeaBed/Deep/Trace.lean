-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Memory
import SeaBed.Shallow.Loop
import SeaBed.Shallow.KMem
import SeaBed.Shallow.Box
import SeaBed.Shallow.BoxSet
import SeaBed.Deep.Inputs

/-!
# Value traces in sea-run's format

`sea-run --trace` prints every value a run computes. A program generated
by `sea-bed-gen --trace` prints the same lines from Lean, so that a
conformance driver can compare the two runs value by value, not only by
their final status. This module gives what such a program needs: the
trace monad `SeaTr`, the observation `Sea.observe`, the printer of
values, and the reports.

Citations are file:line at sea-mlir 7883f99, abbreviated:
`T:` tools/sea-run/sea-run.cpp, `I:` lib/Interp/Interpreter.cpp,
`P:` lib/Interp/Print.cpp.

## What sea-run prints

With `--trace`, sea-run prints one line per value, in the order the run
defines them (T:2181-2222):

    value: <op name> <loc> : <type> = <value>
    value: block-arg <loc> : <type> = <value>

* An integer is printed in unsigned decimal, an `i1` as `0` or `1`
  (T:2205, `toString(v, 10, /*Signed=*/false)`).
* An abstract pointer is printed as its token (T:2209-2221;
  `pointerToken`, P:77-92): `null` for the null pointer, `&null[<off>]`
  for null plus an offset, `&func.<f>` for a function at offset 0, and
  `&<object>[<off>]` otherwise, with the offset in signed decimal and the
  suffix ` oob` when the offset is negative or past the object's size, or
  ` end` when it equals a nonzero size. Objects are named as in the
  inputs (`stack.<site>`, `heap.<site>#2`, `global.<g>`, ...; see
  `SeaBed.Deep.Inputs`).
* Memory versions are not printed (`RunOptions::onValue`,
  include/sea/Interp/Interpreter.h:443-445).
* An op's integer result is printed when it is defined (`define`,
  I:793-799). A pointer result is printed at the start of the next step,
  before the next op runs (I:2205-2208, `afterValue` I:2420-2434), so
  also in program order.
* On entry to a block, its integer arguments are printed in order as
  they are bound, and then its pointer arguments in order (I:2054-2081):
  a block `^b(%p: !sea.ptr<64>, %c: i1)` prints `%c` before `%p`.

The location is the op's (for a block argument, the argument's)
location in the file sea-run reads. For the generic form written by
`sea-opt`, which prints no locations, that is the line and column of the
op's quoted name, or of the argument's `%` (`SeaBed.Deep.Syntax`,
`Op.loc`). The end of a run is printed as `status: <word>` and
`at: <loc>`, the location of the op that ended it (`finish`, I:2233-2236
for `sea.halt` and `sea.unreachable`).

## The trace monad

`Sea` stays as it is: the semantics and the proofs do not see traces.
A traced program runs in

    SeaTr := ReaderT Oracle (StateT ObjTable (ExceptT Outcome (StateM TraceLog)))

which is `Sea` with a log *under* the exception, so that the log of a run
that ends early (blocked, failed, an error) is kept. (`SeaTr` is this
stack written out, with a bind the compiler does not inline; see
`SeaTr.bind`.) Every `Sea`
computation lifts into `SeaTr` (`MonadLift`), with the same outcome and
no log entry. Only generated trace files use `SeaTr`.

The log holds the value lines in the order the program computes them,
and the location of the last op that could end the run
(`Sea.atOp`), which becomes the `at:` line. A generated program wraps
each op in one of `Sea.traced` (an op with an effect and a traced
result), `Sea.val` (a pure op) or `Sea.step` (an op without a traced
result), and logs block arguments with `Sea.observe`.
-/

namespace SeaBed

/-! ## Printing values -/

/-- sea-run's name of an object (`Object::name`, I:1786-1840):
`stack.<site>`, `heap.<site>`, `nondet.<site>`, with `#n` for the `n`-th
object of the op when `n > 1`; `global.<g>`; `func.<f>`. The null
object has no name in a token (`ObjId.seaRunName .null` is `null`). -/
def ObjId.seaRunName : ObjId → String
  | .null => "null"
  | .mk k s n =>
    let kind := match k with
      | .stack => "stack" | .heap => "heap" | .nondet => "nondet"
    s!"{kind}.{s}" ++ (if n > 1 then s!"#{n}" else "")
  | .global g => s!"global.{g}"
  | .func f => s!"func.{f}"

/-- The token sea-run prints for an abstract pointer (`pointerToken`,
P:77-92). The table gives the object's size, for the ` oob` and ` end`
suffixes. Nothing in this slice frees an object, so ` freed` does not
arise. A pointer to an object that is not in the table cannot arise in
sea-run (`Outcome.stuck`); it is printed with the suffix ` ?`, which
sea-run never prints, so a comparison shows it. -/
def Ptr.seaRunToken (t : ObjTable) (p : Ptr) : String :=
  let off := p.off.toInt
  match p.obj with
  | .null => if p.off == 0 then "null" else s!"&null[{off}]"
  | id =>
    if (match id with | .func _ => true | _ => false) && p.off == 0 then
      "&" ++ id.seaRunName
    else
      let s := s!"&{id.seaRunName}[{off}]"
      match t.lookup id with
      | none => s ++ " ?"
      | some i =>
        if p.off.msb || i.size < p.off then s ++ " oob"
        else if p.off == i.size && i.size != 0 then s ++ " end"
        else s

/-- A value that a trace can print, in sea-run's format. The object
table is the run's, for pointer tokens. -/
class TraceValue (α : Type) where
  render : ObjTable → α → String

/-- An `i1` is printed as `0` or `1`. -/
instance : TraceValue Bool := ⟨fun _ b => if b then "1" else "0"⟩

/-- An integer is printed in unsigned decimal. -/
instance : TraceValue (BitVec w) := ⟨fun _ v => toString v.toNat⟩

/-- A pointer is printed as its token. -/
instance : TraceValue Ptr := ⟨Ptr.seaRunToken⟩

/-- sea-run's number of an object: its index in sea-run's object list,
0 for null and `i` for the `i`-th object made in the run (`newObject`,
I:1023-1040 at sea-mlir 067e18ac; `sea.shadow.key` reads it into a key,
I:2348-2376). sea-bed's table
lists the objects newest first, in the order sea-run makes them, so the
number is the count of objects up to and including this one. -/
def ObjTable.seaRunIndex (t : ObjTable) (id : ObjId) : Option Nat :=
  match id with
  | .null => some 0
  | _ => (t.objs.findIdx? (·.id == id)).map (t.objs.length - ·)

/-- A key `!sea.key<64>` is printed as sea-run prints it, the unsigned
decimal of `(obj << 65) | off` with sea-run's object number. A key of an
object that is not in the table cannot arise in sea-run; it is printed
with the suffix ` ?`. -/
instance : TraceValue Key := ⟨fun t k =>
  match t.seaRunIndex k.obj with
  | some n => toString (n * 2 ^ 65 + k.off.toNat)
  | none => s!"{k.off.toNat} ?"⟩

/-! ## The trace monad -/

/-- The log of a traced run: one entry `<loc> = <value>` per observed
value, in order, and the location of the last op that could end the
run. -/
structure TraceLog where
  values : Array String := #[]
  last : String := ""

/-- `Sea` with a value log kept across an early end: a run from an
oracle, an object table and a log gives the outcome of `Sea` and the
log. It is `ReaderT Oracle (StateT ObjTable (ExceptT Outcome (StateM
TraceLog)))` written out, with a bind that is never inlined; see the
module docstring. -/
def SeaTr (α : Type) : Type :=
  Oracle → ObjTable → TraceLog → Except Outcome (α × ObjTable) × TraceLog

namespace SeaTr

@[inline] protected def pure (a : α) : SeaTr α := fun _ t l => (.ok (a, t), l)

/-- Sequencing. Not inlined: inlined, each bind of a generated block
copies the code of the outcome split, and the compiler then takes time
quadratic in the length of the block; as a call, the block compiles to
a chain of closures. The choice does not affect correctness; no
compile-time difference was measured on vcc. -/
@[noinline] protected def bind (x : SeaTr α) (f : α → SeaTr β) : SeaTr β := fun o t l =>
  match x o t l with
  | (.ok (a, t'), l') => f a o t' l'
  | (.error e, l') => (.error e, l')

instance : Monad SeaTr where
  pure := SeaTr.pure
  bind := SeaTr.bind

/-- `Sea.loopFromTR` with the trace: iteration `n` runs the body on the
oracle shifted by `[.iter n]`, and the log goes on across iterations. -/
def loopFromTR {X S E : Type} (body : X → S → SeaTr (LoopStep S E)) (x : X) :
    (fuel n : Nat) → S → Oracle → ObjTable → TraceLog → Except Outcome (E × ObjTable) × TraceLog
  | 0, _, _, _, _, l => (.error .blocked, l)
  | fuel + 1, n, s, o, t, l =>
    match body x s (o.shift [.iter n]) t l with
    | (.ok (.next s', t'), l') => loopFromTR body x fuel (n + 1) s' o t' l'
    | (.ok (.exit e, t'), l') => (.ok (e, t'), l')
    | (.error e, l') => (.error e, l')

/-- `Sea.loop` with the trace: at most `fuel` iterations, then `blocked`. -/
def loop {X S E : Type} (fuel : Nat) (body : X → S → SeaTr (LoopStep S E)) (x : X) (s0 : S) :
    SeaTr E :=
  fun o t l => loopFromTR body x fuel 0 s0 o t l

/-- The trace does not change the loop's run, when it does not change
the body's.
It relates the traced and the plain run, so it does its own induction on
the fuel. -/
theorem loopFromTR_fst {X S E : Type} (body : X → S → SeaTr (LoopStep S E))
    (body' : X → S → Sea (LoopStep S E)) (h : ∀ x s o t l, (body x s o t l).1 = body' x s o t)
    (x : X) : ∀ (fuel n : Nat) (s : S) (o : Oracle) (t : ObjTable) (l : TraceLog),
      (loopFromTR body x fuel n s o t l).1 = Sea.loopFromTR body' x fuel n s o t := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro n s o t l
    simp only [loopFromTR, Sea.loopFromTR]
    have hb := h x s (o.shift [.iter n]) t l
    revert hb
    cases body x s (o.shift [.iter n]) t l with
    | mk r l' =>
      intro hb
      simp only at hb
      subst hb
      cases body' x s (o.shift [.iter n]) t with
      | error e => rfl
      | ok r =>
        obtain ⟨a, t'⟩ := r
        cases a with
        | next s' => exact ih ..
        | exit e => rfl

/-- `Sea.boxFromTR` with the trace: the log goes on across the trips of
a `sea.box.all` (`SeaBed.Shallow.Box`). -/
def boxFromTR (body : Nat → SeaTr Bool) (n : Nat) :
    (fuel k : Nat) → Bool → Oracle → ObjTable → TraceLog → Except Outcome (Bool × ObjTable) × TraceLog
  | 0, k, acc, _, t, l => if k < n then (.error .blocked, l) else (.ok (acc, t), l)
  | fuel + 1, k, acc, o, t, l =>
    if k < n then
      match body k o t l with
      | (.ok (b, t'), l') => boxFromTR body n fuel (k + 1) (acc && b) o t' l'
      | (.error e, l') => (.error e, l')
    else (.ok (acc, t), l)

/-- `Sea.boxAll1` with the trace. -/
def boxAll1 (fuel : Nat) (lo step ub : BitVec 64) (f : BitVec 64 → SeaTr Bool) : SeaTr Bool :=
  fun o t l => boxFromTR (fun k => f (Sea.boxIndex lo step k)) (Sea.boxTrips lo step ub) fuel 0
    true o t l

/-- `Sea.boxAll2` with the trace. -/
def boxAll2 (fuel : Nat) (lo1 step1 ub1 lo2 step2 ub2 : BitVec 64)
    (f : BitVec 64 → BitVec 64 → SeaTr Bool) : SeaTr Bool :=
  fun o t l => boxFromTR (fun k => f (Sea.boxIndex lo1 step1 (k / Sea.boxTrips lo2 step2 ub2))
      (Sea.boxIndex lo2 step2 (k % Sea.boxTrips lo2 step2 ub2)))
    (Sea.boxTrips lo1 step1 ub1 * Sea.boxTrips lo2 step2 ub2) fuel 0 true o t l

/-- The trace does not change the box's run, when it does not change the
body's.
It relates the traced and the plain run, so it does its own induction on
the fuel. -/
theorem boxFromTR_fst (body : Nat → SeaTr Bool) (body' : Nat → Sea Bool)
    (h : ∀ k o t l, (body k o t l).1 = body' k o t) (n : Nat) :
    ∀ (fuel k : Nat) (acc : Bool) (o : Oracle) (t : ObjTable) (l : TraceLog),
      (boxFromTR body n fuel k acc o t l).1 = Sea.boxFromTR body' n fuel k acc o t := by
  intro fuel
  induction fuel with
  | zero => intro k acc o t l; by_cases hk : k < n <;> simp [boxFromTR, Sea.boxFromTR, hk]
  | succ fuel ih =>
    intro k acc o t l
    by_cases hk : k < n
    · simp only [boxFromTR, Sea.boxFromTR, hk, ite_true]
      have hb := h k o t l
      revert hb
      cases body k o t l with
      | mk r l' =>
        intro hb
        simp only at hb
        subst hb
        cases body' k o t with
        | error e => rfl
        | ok r => obtain ⟨b, t'⟩ := r; exact ih ..
    · simp [boxFromTR, Sea.boxFromTR, hk]

end SeaTr

/-- A `Sea` computation in `SeaTr`: the same outcome, nothing logged. -/
instance : MonadLift Sea SeaTr where
  monadLift x := fun o t l => (x o t, l)

namespace Sea

/-- Log the value `v` computed at location `loc` (`"<line>:<col>"`). It
changes nothing else. -/
def observe [TraceValue α] (loc : String) (v : α) : SeaTr Unit := fun _ t l =>
  (.ok ((), t), { l with values := l.values.push s!"{loc} = {TraceValue.render t v}" })

/-- Record that the op at `loc` is about to run; if the run ends there,
`loc` is its `at:` location. It changes nothing else. -/
def atOp (loc : String) : SeaTr Unit := fun _ t l =>
  (.ok ((), t), { l with last := loc })

/-- The op at `loc` with a traced result: record `loc` as the op about to
run, run `x`, and log its value. A generated block has one statement
per op, as the plain program does. -/
def traced [TraceValue α] (loc : String) (x : Sea α) : SeaTr α := do
  atOp loc
  let v ← liftM x
  observe loc v
  return v

/-- The pure op at `loc` with value `v`: log it and return it. -/
def val [TraceValue α] (loc : String) (v : α) : SeaTr α := do
  observe loc v
  return v

/-- The op at `loc` without a traced result (an assume, an assert, an
update of memory, a halt): record `loc` as the op about to run, and run
`x`. -/
def step (loc : String) (x : Sea α) : SeaTr α := do
  atOp loc
  liftM x

/-- The `sea.box.all` at `loc`, traced: record `loc` as the op about to
run, run the box `x` (whose body logs its own values, the indices first
at every index, as sea-run binds them), and log the box's value. -/
def boxTraced (loc : String) (x : SeaTr Bool) : SeaTr Bool := do
  atOp loc
  let v ← x
  observe loc v
  return v

/-- `body` at the cells `k, k + 1, …` of a `sea.box.set`, `n` of them,
in order; the first that fails ends the run. A tail call per cell. -/
def boxSetCellsTr (body : BitVec 64 → SeaTr Unit) :
    (n k : Nat) → Oracle → ObjTable → TraceLog → Except Outcome (Unit × ObjTable) × TraceLog
  | 0, _, _, t, l => (.ok ((), t), l)
  | n + 1, k, o, t, l =>
    match body (BitVec.ofNat 64 k) o t l with
    | (.ok (_, t'), l') => boxSetCellsTr body n (k + 1) o t' l'
    | (.error e, l') => (.error e, l')

/-- The `sea.box.set` at `loc`, traced: record `loc` as the op about to
run, run the set `x` (`Sea.boxSet`, `Sea.kboxSet`), and when it has
run, log the body's values at each of its `cells` written cells
(`body`: the index, then each op's value), as sea-run's `execBoxSet`
defines them. The set's memory is not logged. -/
def boxSetTraced (loc : String) (cells : Nat) (body : BitVec 64 → SeaTr Unit) (x : Sea α) :
    SeaTr α := do
  atOp loc
  let v ← liftM x
  (fun o t l => boxSetCellsTr body cells 0 o t l : SeaTr Unit)
  return v

/-- Run a traced program on oracle `o` from the empty object table: the
outcome and the log. -/
def runTrace (x : SeaTr α) (o : Oracle) : Except Outcome (α × ObjTable) × TraceLog :=
  x o .empty {}

/-- The report of a traced run: one line `value: <loc> = <value>` per
logged value, then `status: <word> (<outcome>)` as `Sea.report` prints
it, then `at: <loc>`. -/
def reportTrace (x : SeaTr α) (o : Oracle) : String :=
  let (r, log) := runTrace x o
  let status := match r with
    | .ok _ => "status: halted"
    | .error e => s!"status: {e.seaRunStatus} ({reprStr e})"
  "\n".intercalate (log.values.toList.map ("value: " ++ ·) ++ [status, s!"at: {log.last}"])

/-- Print the traced run on the all-zero oracle, headed `trace: zero`,
and then one traced run per input file named by `SEA_BED_INPUTS` (see
`Sea.reportInputs`), headed `trace: <path>`. -/
def reportTraces (x : SeaTr α) : IO Unit := do
  IO.println "trace: zero"
  IO.println (reportTrace x Oracle.zero)
  let some list ← IO.getEnv "SEA_BED_INPUTS" | return
  for path in list.splitOn "\n" do
    if path.trimAscii.isEmpty then continue
    IO.println s!"trace: {path}"
    let text ← IO.FS.readFile path
    match Inputs.parse text with
    | .error e => IO.println s!"input error: {e}"
    | .ok i => IO.println (reportTrace x (Oracle.ofInputs i))

end Sea

end SeaBed
