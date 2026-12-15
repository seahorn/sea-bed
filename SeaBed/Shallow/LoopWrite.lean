-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Loop
import SeaBed.Shallow.Box
import SeaBed.Shallow.BoxSet

/-!
# Loops that write memory: footprint, pair, effect, and `sea.box.all` instances

This module states and proves, in the shallow embedding, the theorems
behind three rules for a `sea.loop` that writes memory:

* **footprint**: the cells one iteration writes, as a function of the
  iteration index, checked on the body alone;
* **pair**: two distinct iterations write disjoint cells;
* **effect**: given both (and the premises below), the loop is one
  write of its total effect, a `sea.box.set` for a store loop, plus the
  obligations of its iterations;

and the instantiation of a `sea.box.all` assumption at the cells a
proof reads. They follow the local-bundle rule of parameterized
compositional model checking (Wesley, Christakis, Navas, Trefler,
Wüstholz, Gurfinkel, SAS 2021, arXiv 2107.08583): the per-cell `sea.box.all` is the interference
invariant, the footprint is locality, pair is non-interference, and
the instances are the representatives. Unlike there, indices are
arithmetic, there is one loop rather than an unbounded sequence of
transactions, and an iteration may write several cells.

## The iteration index

`Sea.loop` gives a body no iteration index: iteration `n` runs under the
context `[.iter n]`, which only the oracle sees. A footprint "as a
function of the index" therefore needs the index in the loop state.
The theorems are stated for the counted form `counted N step`: the state
is `(i, m)`, iteration `i < N` runs `step i m`, and the loop exits with
`m` at `i = N`. `loopFrom_sim` takes a `sea.loop` to it when its body,
on the encoding `enc (i, m)` of each reachable counted state, runs as
the counted body does: the non-memory part of the state (counter,
induction pointers, the exit test) is a function of `i`, the loop
exits at `i = N` and not before, and the exit value is the memory.
`storeLoop_eq_counted` does this for a loop with a `BitVec 64` counter.

## Memory as cells

The theorems over the counted loop take a memory type `M` with a view
`get : M → C → V` of its cells. `memView` is the view of the byte
memory `Mem`: a byte cell holds its bits and pointer piece, and each
object has a mark cell for modification tracking, so a tracked update
writes the mark cell of its object. Two memories with the same view are
equal (`memView_ext`).

## The effect theorem and its premises

`loop_effect`: with fuel for `N` iterations and the exit, the counted
loop from `m0` fails with the outcome of the first iteration that fails
*when run on `m0`* under its context (`effectFrom`, the obligations), and
otherwise ends with the initial object table and a memory that is, on
the footprint of iteration `j`, what `j` writes when run on `m0`, and
`m0` elsewhere (`Summary`; unique by `summary_unique`). Its premises:

* `Footprint`: iteration `i` writes only `W i`;
* `Pair`: footprints of distinct iterations are disjoint;
* `NoReadEarlier`: iteration `i` has the same outcome, and the same
  values on `W i`, from any memory that agrees with `m0` off the
  footprints of the iterations before `i`. Only earlier writes matter
  (read after write); reading a later iteration's cells (write after
  read) or its own footprint is allowed. The outcome is included: an
  assert, an assume or an access check may not depend on an earlier
  write either;
* `KeepsTable`: the body creates no object, so every iteration sees the
  table the loop started with;
* fuel greater than `N`: with less, the loop is cut (`blocked`).

The oracle is not restricted: iteration `i` reads it under `[.iter i]`
in the loop and in the effect alike. Footprint and the read premise are
stated relative to `m0`; checked for every `m0` they are properties of
the body alone.

## The effect by tiling

`tile_effect` is the other form of the effect rule: no premise on what the
body reads, but a declared `value` of each offset, checked on the
memory each continuing iteration ends with, and tiles that follow one
another: the iteration from `s` changes only `Tile b (lo s) (len s)`
(`Frame`), leaves it holding `value`, and the next tile starts at
`lo s + len s` without wrap. The exit passes the memory unchanged, with
`count e = lo s`. Then the exit memory is `Total.boxSet` of the initial
memory from `b + lo s0`, `count e - lo s0` cells of `value`. The tile
must hold no pointer piece when the iteration continues: the value
check reads bytes only, and a set writes plain bits. Pieces outside the
tile, of the initial memory included, are carried over by `Frame`, as
the set keeps them; so are the marks. The tiling form
needs neither `Pair` (adjacent tiles without wrap are disjoint) nor
`NoReadEarlier` (the value is a postcondition of each iteration), nor
`KeepsTable`; in exchange the value is a function of the offset alone
and the tiles are one ascending contiguous run.

`tile_effect_noPtr` replaces the tile premise on pieces by one on the
whole memory: the memory a continuing iteration ends with holds no
pointer piece (`Mem.NoPtr`). That is what a body of integer stores and
memsets of any length gives from a memory with no piece
(`noPtr_run'_store`, `noPtr_run'_memset`; the client strengthens its
invariant with `(mem s).NoPtr` and argues the composition over the body
and the program-wide no-piece fact itself), with no premise that the
writes cover the tile: a tile cell the iteration does not write keeps
its bits, which the value check reads, and its piece, which is none.

## A store loop is a `sea.box.set`

`storeLoop_eq_boxSet`: the loop `for (i = 0; i <u n; ++i) p[i] := g(i)`
of byte stores runs as the untracked `sea.box.set %m0[%p] (%t) = 0 to
%n { g }`, when the cells are in bounds of a known object and there are
at most `maxMemOpCells` of them. sea-run refuses a larger `sea.box.set`
with a `limit` error, so a loop of more cells has no `sea.box.set`
effect. The value `g` is a function of the index alone: the body of a
`sea.box.set` is pure integer code, so an effect whose values read the
memory or the oracle has no `sea.box.set` form, though `loop_effect`
still describes it.

## A `sea.box.all` assumption at representatives

`AllCells get Region P m` is the assumption that every cell of `Region`
satisfies `P`, a predicate of that cell's value; `boxAll1_pure` shows
that a one-dimension `sea.box.all` with a pure body is this
conjunction. `Instances` is the assumption at the cells `I` only, each
instance guarded by the region. `allCells_sound`: an obligation proved
under the instances holds under the assumption. `allCells_complete`: a
countermodel under the instances is a real one when the obligation
reads only the cells `Rd` (and what the memory model keeps, `Rest`),
every read cell of the region is an instance, `P` is satisfiable at
every region cell that is not one, and the memory model can set cells
freely (`mem_byte_free` for the bytes of a `Mem`).
`complete_needs_sat` and `complete_needs_cover` show that the two middle
conditions cannot be dropped. The proofs use only the standard axioms
(`SeaBed.Tests.LoopWrite`).
-/

namespace SeaBed

namespace LoopWrite

open Sea

variable {M C V : Type}

/-! ## Cells of a memory -/

/-- The results of two runs agree on the cells `W` of the view `get`:
the same error, or both ok with the same table and the same values on
`W`. -/
def SameOn (get : M → C → V) (W : C → Prop) : Except Outcome (M × ObjTable) →
    Except Outcome (M × ObjTable) → Prop
  | .error e₁, .error e₂ => e₁ = e₂
  | .ok (m₁, t₁), .ok (m₂, t₂) => t₁ = t₂ ∧ ∀ c, W c → get m₁ c = get m₂ c
  | _, _ => False

/-! ## The counted loop -/

/-- The counted loop of `N` iterations over a memory: the state is the
iteration index and the memory; iteration `i < N` runs `step i` on the
memory, and the loop exits with the memory at `i = N`. Run by `Sea.loop`
from `(0, m0)`, iteration `i` runs under the context `[.iter i]`. -/
def counted (N : Nat) (step : Nat → M → Sea M) (_ : Unit) (s : Nat × M) :
    Sea (LoopStep (Nat × M) M) :=
  if s.1 < N then do
    let m' ← step s.1 s.2
    pure (.next (s.1 + 1, m'))
  else pure (.exit s.2)

theorem run'_counted (N : Nat) (step : Nat → M → Sea M) (i : Nat) (m : M) (v : Oracle)
    (t : ObjTable) :
    (counted N step () (i, m)).run' v t =
      if i < N then
        match (step i m).run' v t with
        | .ok (m', t') => .ok (.next (i + 1, m'), t')
        | .error e => .error e
      else .ok (.exit m, t) := by
  unfold counted
  split
  · rw [run'_bind]
    cases (step i m).run' v t with
    | error e => rfl
    | ok p => rfl
  · rfl

/-- The iterations from `k`, `r` of them, each run on the initial memory
`m0` under its context, for their outcome only: the obligations of the
effect. -/
def effectFrom (step : Nat → M → Sea M) (m0 : M) : (k r : Nat) → Sea Unit
  | _, 0 => pure ()
  | k, r + 1 => atCtx [.iter k] (step k m0) >>= fun _ => effectFrom step m0 (k + 1) r

/-! ## The premises -/

/-- The memories an iteration `i` can start from, in a loop from `m0`:
those that agree with `m0` off the footprints of the iterations before
`i`. -/
def Reachable (get : M → C → V) (W : Nat → C → Prop) (m0 : M) (i : Nat) (m : M) : Prop :=
  ∀ c, (∀ j < i, ¬ W j c) → get m c = get m0 c

/-- **Footprint.** Iteration `i < N` writes only the cells `W i`: a run
from a memory it can start from (`Reachable`) that ends ok leaves every
other cell of the view as it was. Checked for every memory, it is a
property of the body alone; relative to `m0`, the footprint may depend
on cells that no iteration writes (a scatter `A[B[i]]` through an index
array `B` the loop does not write). -/
def Footprint (get : M → C → V) (W : Nat → C → Prop) (step : Nat → M → Sea M) (N : Nat)
    (m0 : M) : Prop :=
  ∀ i < N, ∀ v t m m' t', Reachable get W m0 i m → (step i m).run' v t = .ok (m', t') →
    ∀ c, ¬ W i c → get m' c = get m c

/-- **Pair.** The footprints of two distinct iterations are disjoint. -/
def Pair (W : Nat → C → Prop) (N : Nat) : Prop :=
  ∀ i < N, ∀ j < N, i ≠ j → ∀ c, W i c → ¬ W j c

/-- **No read of an earlier write.** Iteration `i < N` does not read a
cell that an earlier iteration writes: from a memory it can start from
(`Reachable`), it has the outcome it has from `m0`, and the same values
on its own footprint. This covers the outcome as well as the values: an
assert, an assume or an access check of the iteration may not depend on
an earlier write either. Cells written by later iterations may be read
(they still hold their value in `m0`), and so may the iteration's own
footprint. Checked for every `m0`, it is a property of the body
alone. -/
def NoReadEarlier (get : M → C → V) (W : Nat → C → Prop) (step : Nat → M → Sea M) (N : Nat)
    (m0 : M) : Prop :=
  ∀ i < N, ∀ v t m, Reachable get W m0 i m →
    SameOn get (W i) ((step i m).run' v t) ((step i m0).run' v t)

/-- The final memory of the effect: on the footprint of iteration
`j < N`, the values iteration `j` writes when run on the initial memory
`m0` (under the oracle view of its context, from table `t`); elsewhere,
the initial memory. -/
def Summary (get : M → C → V) (W : Nat → C → Prop) (step : Nat → M → Sea M) (N : Nat)
    (m0 : M) (o : Oracle) (t : ObjTable) (mN : M) : Prop :=
  (∀ j < N, ∀ r t', (step j m0).run' (o.shift [.iter j]) t = .ok (r, t') →
      ∀ c, W j c → get mN c = get r c) ∧
    ∀ c, (∀ j < N, ¬ W j c) → get mN c = get m0 c

/-! ## The effect theorem -/

section Effect

variable {get : M → C → V} {W : Nat → C → Prop} {step : Nat → M → Sea M} {N : Nat}

theorem effect_aux (m0 : M) (hfp : Footprint get W step N m0) (hpair : Pair W N)
    (hread : NoReadEarlier get W step N m0) (hkeep : ∀ i < N, ∀ m, KeepsTable (step i m))
    (o : Oracle) (t : ObjTable) :
    ∀ (r k fuel : Nat) (m : M), k + r = N → r + 1 ≤ fuel →
      (∀ c, (∀ j < k, ¬ W j c) → get m c = get m0 c) →
      (∀ j < k, ∀ r t', (step j m0).run' (o.shift [.iter j]) t = .ok (r, t') →
        ∀ c, W j c → get m c = get r c) →
      (∀ e, (effectFrom step m0 k r).run' o t = .error e →
          (loopFrom (counted N step) () fuel k (k, m)).run' o t = .error e) ∧
      (∀ t', (effectFrom step m0 k r).run' o t = .ok ((), t') →
          t' = t ∧ ∃ mN, (loopFrom (counted N step) () fuel k (k, m)).run' o t = .ok (mN, t) ∧
            Summary get W step N m0 o t mN) := by
  intro r
  induction r with
  | zero =>
    intro k fuel m hk hf hoff hwr
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hrun : (loopFrom (counted N step) () (f + 1) k (k, m)).run' o t = .ok (m, t) := by
      rw [run'_loopFrom_succ, run'_counted]
      simp only [show ¬ k < N from by omega, ↓reduceIte]
    have h0 : (effectFrom step m0 k 0).run' o t = .ok ((), t) := rfl
    refine ⟨fun e he => (by rw [h0] at he; cases he), fun t' he => ?_⟩
    rw [h0] at he
    cases he
    refine ⟨rfl, m, hrun, ?_, ?_⟩
    · intro j hj r t' hr c hc
      exact hwr j (by omega) r t' hr c hc
    · intro c hc
      exact hoff c fun j hj => hc j (by omega)
  | succ r ih =>
    intro k fuel m hk hf hoff hwr
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hkN : k < N := by omega
    have hsame := hread k hkN (o.shift [.iter k]) t m hoff
    have heff : (effectFrom step m0 k (r + 1)).run' o t =
        match (step k m0).run' (o.shift [.iter k]) t with
        | .ok (_, t') => (effectFrom step m0 (k + 1) r).run' o t'
        | .error e => .error e := by
      simp only [effectFrom, run'_bind, run'_atCtx]
      cases (step k m0).run' (o.shift [.iter k]) t with
      | error e => rfl
      | ok p => rfl
    rw [heff, run'_loopFrom_succ, run'_counted]
    simp only [hkN, ↓reduceIte]
    revert hsame
    cases h₁ : (step k m).run' (o.shift [.iter k]) t with
    | error e₁ =>
      cases h₂ : (step k m0).run' (o.shift [.iter k]) t with
      | error e₂ =>
        intro hsame
        cases hsame
        exact ⟨fun e he => by simpa using he, fun t' he => by simp at he⟩
      | ok p => intro hsame; exact hsame.elim
    | ok p₁ =>
      obtain ⟨m', t₁⟩ := p₁
      cases h₂ : (step k m0).run' (o.shift [.iter k]) t with
      | error e₂ => intro hsame; exact hsame.elim
      | ok p₂ =>
        obtain ⟨rk, t₂⟩ := p₂
        intro hsame
        obtain ⟨ht12, hval⟩ := hsame
        have ht2 : t₂ = t := hkeep k hkN m0 _ t rk t₂ h₂
        subst ht2
        subst ht12
        have hframe := hfp k hkN (o.shift [.iter k]) t₁ m m' t₁ hoff h₁
        refine ih (k + 1) f m' (by omega) (by omega) ?_ ?_
        · intro c hc
          rw [hframe c (hc k (by omega))]
          exact hoff c fun j hj => hc j (by omega)
        · intro j hj r' t' hr c hc
          by_cases hjk : j = k
          · subst hjk
            rw [h₂] at hr
            cases hr
            exact hval c hc
          · have hnk : ¬ W k c := hpair j (by omega) k hkN hjk c hc
            rw [hframe c hnk]
            exact hwr j (by omega) r' t' hr c hc

/-- **The effect theorem.** A counted loop of `N` iterations whose
iterations write only their footprints (`Footprint`), with pairwise
disjoint footprints (`Pair`), that read no cell an earlier iteration
writes (`NoReadEarlier`) and create no object (`KeepsTable`), run with
fuel for its `N` iterations and its exit, behaves as its effect:

* if some iteration, run on the *initial* memory `m0` under its
  context, fails, the loop fails with the outcome of the first such
  iteration (`effectFrom`, the obligations);
* otherwise the loop ends with the initial table and a memory `mN`
  whose cells are those of `Summary`: on the footprint of iteration
  `j`, what `j` writes when run on `m0`; elsewhere, `m0`. -/
theorem loop_effect (m0 : M) (hfp : Footprint get W step N m0) (hpair : Pair W N)
    (hread : NoReadEarlier get W step N m0) (hkeep : ∀ i < N, ∀ m, KeepsTable (step i m))
    (o : Oracle) (t : ObjTable) (fuel : Nat) (hfuel : N < fuel) :
    (∀ e, (effectFrom step m0 0 N).run' o t = .error e →
        (loop fuel (counted N step) () (0, m0)).run' o t = .error e) ∧
      (∀ t', (effectFrom step m0 0 N).run' o t = .ok ((), t') →
        t' = t ∧ ∃ mN, (loop fuel (counted N step) () (0, m0)).run' o t = .ok (mN, t) ∧
          Summary get W step N m0 o t mN) :=
  effect_aux m0 hfp hpair hread hkeep o t N 0 fuel m0 (by omega) (by omega)
    (fun _ _ => rfl) (fun _ h => absurd h (Nat.not_lt_zero _))

/-- The summary determines the memory when the view does. -/
theorem summary_unique (hext : ∀ m m' : M, (∀ c, get m c = get m' c) → m = m')
    {m0 : M} {o : Oracle} {t : ObjTable} {m₁ m₂ : M}
    (hall : ∀ j < N, ∃ r t', (step j m0).run' (o.shift [.iter j]) t = .ok (r, t'))
    (h₁ : Summary get W step N m0 o t m₁) (h₂ : Summary get W step N m0 o t m₂) : m₁ = m₂ := by
  apply hext
  intro c
  by_cases hc : ∃ j < N, W j c
  · obtain ⟨j, hj, hw⟩ := hc
    obtain ⟨r, t', hr⟩ := hall j hj
    rw [h₁.1 j hj r t' hr c hw, h₂.1 j hj r t' hr c hw]
  · have : ∀ j < N, ¬ W j c := fun j hj hw => hc ⟨j, hj, hw⟩
    rw [h₁.2 c this, h₂.2 c this]

end Effect

/-! ## From a `sea.loop` to the counted loop -/

section Sim

variable {X X' S S' E E' : Type}

/-- A run's result mapped through `f`. -/
def mapRun (f : α → β) : Except Outcome (α × ObjTable) → Except Outcome (β × ObjTable)
  | .ok (a, t) => .ok (f a, t)
  | .error e => .error e

/-- A loop step mapped through the state and exit encodings. -/
def mapStep (enc : S' → S) (encE : E' → E) : LoopStep S' E' → LoopStep S E
  | .next s => .next (enc s)
  | .exit e => .exit (encE e)

/-- **Simulation.** A loop whose body, on the encoding of every state of
`body'` that satisfies `R`, runs as `body'` does (up to the encodings),
runs as the loop of `body'` from an encoded state with `R`, when `body'`
keeps `R`. This takes a `sea.loop` with a `BitVec` counter, or with
other induction variables, to the counted loop. It relates two loops, so
it does its own induction on the fuel; the loop rule
`Sea.Holds.loopFrom` is for unary facts. -/
theorem loopFrom_sim {body : X → S → Sea (LoopStep S E)} {x : X}
    {body' : X' → S' → Sea (LoopStep S' E')} {x' : X'} (enc : S' → S) (encE : E' → E)
    (R : S' → Prop)
    (hsim : ∀ s', R s' → ∀ v t,
      (body x (enc s')).run' v t = mapRun (mapStep enc encE) ((body' x' s').run' v t))
    (hR : ∀ s', R s' → ∀ v t s'' t', (body' x' s').run' v t = .ok (.next s'', t') → R s'')
    (o : Oracle) :
    ∀ fuel n s' t, R s' →
      (loopFrom body x fuel n (enc s')).run' o t =
        mapRun encE ((loopFrom body' x' fuel n s').run' o t) := by
  intro fuel
  induction fuel with
  | zero => intro n s' t _; rfl
  | succ fuel ih =>
    intro n s' t hs
    rw [run'_loopFrom_succ, run'_loopFrom_succ, hsim s' hs]
    have hR' := hR s' hs (o.shift [.iter n]) t
    revert hR'
    cases (body' x' s').run' (o.shift [.iter n]) t with
    | error e => intro _; rfl
    | ok p =>
      obtain ⟨a, t'⟩ := p
      cases a with
      | next s'' => intro hR'; exact ih (n + 1) s'' t' (hR' s'' t' rfl)
      | exit e => intro _; rfl

end Sim

/-! ## The cells of the byte memory -/

/-- A cell of the data byte memory: a byte cell (bits and pointer piece)
at an object and offset, or the modification mark of an object. A
tracked update writes the mark cell of its object. -/
inductive MemCell where
  | byte (o : ObjId) (x : BitVec 64)
  | mark (o : ObjId)

/-- The value of a `MemCell`. -/
abbrev MemVal := (BitVec 8 × Option (Ptr × Nat)) ⊕ Bool

/-- The cells of a `Mem`. Two memories with the same cells are equal
(`memView_ext`). -/
def memView (m : Mem) : MemCell → MemVal
  | .byte o x => .inl (m.byte o x, m.piece o x)
  | .mark o => .inr (m.modified o)

theorem memView_ext (m m' : Mem) (h : ∀ c, memView m c = memView m' c) : m = m' := by
  obtain ⟨b, p, md⟩ := m
  obtain ⟨b', p', md'⟩ := m'
  have hb : b = b' := funext fun o => funext fun x => by
    have := h (.byte o x); simp only [memView, Sum.inl.injEq, Prod.mk.injEq] at this; exact this.1
  have hp : p = p' := funext fun o => funext fun x => by
    have := h (.byte o x); simp only [memView, Sum.inl.injEq, Prod.mk.injEq] at this; exact this.2
  have hm : md = md' := funext fun o => by
    have := h (.mark o); simpa only [memView, Sum.inr.injEq] using this
  subst hb hp hm; rfl

/-! ## A store loop is a `sea.box.set` -/

/-- The store of the loop body: `p[i] := g(i)`, one byte. -/
def storeAt (p : Ptr) (g : BitVec 64 → BitVec 8) (i : BitVec 64) (m : Mem) : Sea Mem :=
  Sea.store 1 m (p.add i) (g i)

/-- The body of the store loop

    for (i = 0; i <u n; ++i) p[i] := g(i);

as a `sea.loop` body over the state `(i, m)`: the counter is a `BitVec
64`, and the store is `Sea.store` of one byte (`storeAt`). -/
def storeBody (p : Ptr) (n : BitVec 64) (g : BitVec 64 → BitVec 8) (_ : Unit)
    (s : BitVec 64 × Mem) : Sea (LoopStep (BitVec 64 × Mem) Mem) :=
  if s.1 < n then do
    let m' ← storeAt p g s.1 s.2
    pure (.next (s.1 + 1, m'))
  else pure (.exit s.2)

/-- Iteration `i` of the store loop. -/
def storeStep (p : Ptr) (g : BitVec 64 → BitVec 8) (i : Nat) (m : Mem) : Sea Mem :=
  storeAt p g (BitVec.ofNat 64 i) m

/-- The footprint of iteration `i` of the store loop: the byte cell
`p + i`. -/
def storeW (p : Ptr) (i : Nat) (c : MemCell) : Prop :=
  c = .byte p.obj (p.off + BitVec.ofNat 64 i)

theorem run'_storeStep (p : Ptr) (g : BitVec 64 → BitVec 8) (i : Nat) (m : Mem) (v : Oracle)
    (t : ObjTable) :
    (storeStep p g i m).run' v t =
      match checkCells t (p.add (BitVec.ofNat 64 i)) 1 with
      | .ok () => .ok (m.writeByte (p.add (BitVec.ofNat 64 i)) (g (BitVec.ofNat 64 i)), t)
      | .error e => .error e := by
  have hx : (g (BitVec.ofNat 64 i) : BitVec (8 * 1)).extractLsb' 0 8 = g (BitVec.ofNat 64 i) :=
    BitVec.extractLsb'_eq_self
  have hw : ∀ (q : Ptr) (b : BitVec (8 * 1)),
      m.writeBytes q 1 b = m.writeByte q (b.extractLsb' 0 8) :=
    fun _ _ => rfl
  show (match checkCells t (p.add (BitVec.ofNat 64 i)) 1 with
    | .ok () => (Except.ok (m.writeBytes (p.add (BitVec.ofNat 64 i)) 1 (g (BitVec.ofNat 64 i)), t) :
        Except Outcome (Mem × ObjTable))
    | .error e => Except.error e) = _
  rw [hw, hx]

theorem memView_writeByte_of_ne (m : Mem) (q : Ptr) (b : BitVec 8) (c : MemCell)
    (h : c ≠ .byte q.obj q.off) : memView (m.writeByte q b) c = memView m c := by
  cases c with
  | byte o x =>
    have : ¬ (o = q.obj ∧ x = q.off) := fun ⟨h1, h2⟩ => h (by rw [h1, h2])
    simp only [memView, Mem.writeByte, this, ↓reduceIte]
  | mark o => rfl

theorem memView_writeByte_self (m : Mem) (q : Ptr) (b : BitVec 8) :
    memView (m.writeByte q b) (.byte q.obj q.off) = .inl (b, none) := by
  simp [memView, Mem.writeByte]

section Store

variable (p : Ptr) (g : BitVec 64 → BitVec 8)

theorem storeStep_footprint (N : Nat) (m0 : Mem) :
    Footprint memView (storeW p) (storeStep p g) N m0 := by
  intro i _ v t m m' t' _ h c hc
  rw [run'_storeStep] at h
  split at h
  · cases h
    exact memView_writeByte_of_ne _ _ _ _ hc
  · cases h

theorem storeW_pair (N : Nat) (hN : N ≤ 2 ^ 64) : Pair (storeW p) N := by
  intro i hi j hj hij c hci hcj
  rw [storeW] at hci hcj
  rw [hci] at hcj
  simp only [MemCell.byte.injEq, true_and] at hcj
  have := congrArg BitVec.toNat hcj
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have hp := p.off.isLt
  rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := j) (by omega)] at this
  omega

theorem storeStep_noReadEarlier (N : Nat) (m0 : Mem) :
    NoReadEarlier memView (storeW p) (storeStep p g) N m0 := by
  intro i _ v t m₁ _
  rw [run'_storeStep, run'_storeStep]
  split
  · refine ⟨rfl, fun c hc => ?_⟩
    rw [storeW] at hc
    subst hc
    exact (memView_writeByte_self _ _ _).trans (memView_writeByte_self _ _ _).symm
  · rfl

theorem storeStep_keepsTable (i : Nat) (m : Mem) : KeepsTable (storeStep p g i m) := by
  intro v t m' t' h
  rw [run'_storeStep] at h
  split at h
  · cases h; rfl
  · cases h

/-- The store loop, as a `sea.loop` of `storeBody`, runs as the counted
loop of `storeStep` with `N = n.toNat`. -/
theorem storeLoop_eq_counted (n : BitVec 64) (m0 : Mem) (o : Oracle) (t : ObjTable) (fuel : Nat) :
    (loop fuel (storeBody p n g) () (0, m0)).run' o t =
      (loop fuel (counted n.toNat (storeStep p g)) () (0, m0)).run' o t := by
  have hn := n.isLt
  have := loopFrom_sim (body := storeBody p n g) (x := ())
    (body' := counted n.toNat (storeStep p g))
    (x' := ()) (fun s => (BitVec.ofNat 64 s.1, s.2)) id (fun s => s.1 ≤ n.toNat) ?_ ?_ o fuel 0
    (0, m0) t (Nat.zero_le _)
  · have hm : ∀ r : Except Outcome (Mem × ObjTable), mapRun id r = r := by
      intro r; rcases r with e | ⟨a, t⟩ <;> rfl
    rw [hm] at this
    exact this
  · rintro ⟨i, m⟩ hi v t
    simp only at hi
    have hlt : (BitVec.ofNat 64 i < n) ↔ i < n.toNat := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [run'_counted]
    unfold storeBody
    by_cases h : i < n.toNat
    · simp only [hlt.mpr h, ↓reduceIte, h, run'_bind]
      rw [show storeStep p g i m = storeAt p g (BitVec.ofNat 64 i) m from rfl]
      cases (storeAt p g (BitVec.ofNat 64 i) m).run' v t with
      | error e => rfl
      | ok r =>
        obtain ⟨m', t'⟩ := r
        simp only [run'_pure, mapRun, mapStep, BitVec.ofNat_add]
        rfl
    · simp only [show ¬ (BitVec.ofNat 64 i < n) from fun h' => h (hlt.mp h'), ↓reduceIte, h]
      rfl
  · rintro ⟨i, m⟩ hi v t s'' t' h
    simp only at hi
    rw [run'_counted] at h
    by_cases hlt : i < n.toNat
    · simp only [hlt, ↓reduceIte] at h
      split at h
      · cases h; simp only; omega
      · cases h
    · simp only [hlt, ↓reduceIte] at h
      cases h

/-- **A store loop is a `sea.box.set`.** The loop

    for (i = 0; i <u n; ++i) p[i] := g(i);

over a byte memory, with fuel for its `n` iterations and its exit,
runs as `sea.box.set %m0[%p] (%t) = 0 to %n { g }` (untracked), when
the cells are in bounds of a known object and there are at most
`maxMemOpCells` of them. The bound is sea-run's limit of a range op: a
`sea.box.set` of more cells is a `limit` error, while the loop is not.
In bounds is the loop's obligation (every iteration's store passes its
check); this theorem does not say what happens when it fails. -/
theorem storeLoop_eq_boxSet (n : BitVec 64) (m0 : Mem) (o : Oracle) (t : ObjTable) (fuel : Nat)
    (hfuel : n.toNat < fuel) (hcells : n.toNat ≤ maxMemOpCells) (hnull : p.obj ≠ .null)
    (info : ObjInfo) (hl : t.lookup p.obj = some info)
    (hsize : p.off.toNat + n.toNat ≤ info.size.toNat) :
    (loop fuel (storeBody p n g) () (0, m0)).run' o t = (Sea.boxSet m0 p n false g).run' o t := by
  have hn := n.isLt
  have hcells' : n.toNat ≤ 2 ^ 20 := hcells
  -- every iteration's check passes
  have hchk : ∀ i < n.toNat, checkCells t (p.add (BitVec.ofNat 64 i)) 1 = .ok () := by
    intro i hi
    apply checkCells_of_inBounds
    refine ⟨by simpa using hnull, info, by simpa using hl, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    have hs := info.size.isLt
    simp only [Ptr.add_off, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := 0) (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hstep : ∀ i < n.toNat, (storeStep p g i m0).run' (o.shift [.iter i]) t =
      .ok (m0.writeByte (p.add (BitVec.ofNat 64 i)) (g (BitVec.ofNat 64 i)), t) := by
    intro i hi
    rw [run'_storeStep, hchk i hi]
  have heff : (effectFrom (storeStep p g) m0 0 n.toNat).run' o t = .ok ((), t) := by
    have key : ∀ r k, k + r = n.toNat →
        (effectFrom (storeStep p g) m0 k r).run' o t = .ok ((), t) := by
      intro r
      induction r with
      | zero => intro k _; rfl
      | succ r ih =>
        intro k hk
        simp only [effectFrom, run'_bind, run'_atCtx, hstep k (by omega)]
        exact ih (k + 1) (by omega)
    exact key n.toNat 0 (by omega)
  obtain ⟨-, mN, hrun, hsum⟩ := (loop_effect m0 (storeStep_footprint p g n.toNat m0)
    (storeW_pair p n.toNat (by omega)) (storeStep_noReadEarlier p g n.toNat m0)
    (fun i _ m => storeStep_keepsTable p g i m) o t fuel hfuel).2 t heff
  -- the box.set side
  have hguard : Guard.boxSet t p n = .ok () := by
    unfold Guard.boxSet
    rw [Sea.boxSetCells_zero]
    by_cases h0 : n.toNat = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, checkRange_of_ne t p _ hnull, hl, hsize]
      unfold Sea.boxSetLimit
      have : ¬ n.toNat > maxMemOpCells := by omega
      have h2 : ¬ (1 < n.toNat ∧ 2 ^ 63 < n.toNat * 2 ^ 0) := by omega
      simp only [this, h2, ↓reduceIte]
  have hbox : (Sea.boxSet m0 p n false g).run' o t = .ok (m0.setRun p n.toNat g, t) := by
    show (Guard.boxSet t p n).map _ = _
    rw [hguard]
    simp [Total.boxSet, Sea.boxSetCells_zero, Except.map]
  rw [storeLoop_eq_counted, hrun, hbox]
  congr
  apply memView_ext
  intro c
  cases c with
  | mark o' =>
    rw [hsum.2 (.mark o') (fun j _ h => by cases h)]
    rfl
  | byte o' x =>
    by_cases hin : inRange p n.toNat o' x = true
    · simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hin
      obtain ⟨ho, hlt⟩ := hin
      have hx : x = p.off + BitVec.ofNat 64 (x - p.off).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hw : storeW p (x - p.off).toNat (.byte o' x) := by
        rw [storeW, ho, ← hx]
      rw [hsum.1 _ hlt _ _ (hstep _ hlt) _ hw]
      have : MemCell.byte o' x = .byte (p.add (BitVec.ofNat 64 (x - p.off).toNat)).obj
          (p.add (BitVec.ofNat 64 (x - p.off).toNat)).off := by
        simp only [Ptr.add_obj, Ptr.add_off, ← hx, ho]
      rw [this, memView_writeByte_self, ← this]
      have hin' : inRange p n.toNat o' x = true := by
        simp only [inRange, ho, hlt, decide_true, Bool.and_self]
      simp only [memView, Mem.setRun, hin', ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · have hnot : ∀ j < n.toNat, ¬ storeW p j (.byte o' x) := by
        intro j hj hw
        simp only [storeW, MemCell.byte.injEq] at hw
        obtain ⟨ho, hx⟩ := hw
        apply hin
        have : (x - p.off).toNat = j := by
          rw [hx, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [inRange, ho, this, hj, decide_true, Bool.and_self]
      rw [hsum.2 _ hnot]
      simp only [memView, Mem.setRun, hin, Bool.false_eq_true, ↓reduceIte]

end Store

/-! ## The effect by tiling -/

section Tiling

/-- The tile of an iteration: the `len` cells of `b`'s object from
offset `b.off + lo` (modulo 2^64). -/
def Tile (b : Ptr) (lo len : BitVec 64) (o : ObjId) (k : BitVec 64) : Prop :=
  o = b.obj ∧ (k - (b.off + lo)).toNat < len.toNat

/-- `m'` differs from `m` only on the cells of `F`: bytes and pieces
elsewhere, and the marks, are kept. -/
def Frame (F : ObjId → BitVec 64 → Prop) (m m' : Mem) : Prop :=
  m'.modified = m.modified ∧ ∀ o k, ¬ F o k → m'.byte o k = m.byte o k ∧ m'.piece o k = m.piece o k

private theorem tile_sub (k o l0 ls : BitVec 64) : k - (o + ls) = (k - (o + l0)) - (ls - l0) := by
  bv_omega
private theorem tile_add_sub (ls len l0 : BitVec 64) : ls + len - l0 = (ls - l0) + len := by
  bv_omega
private theorem tile_back (k o ls : BitVec 64) : o + ls + (k - (o + ls)) = k := by bv_omega
private theorem tile_val (k o l0 ls : BitVec 64) : k - (o + l0) = ls - l0 + (k - (o + ls)) := by
  bv_omega
private theorem tile_shift (a b c : BitVec 64) : a + c = b + (a - b + c) := by bv_omega
private theorem toNat_sub'
    (x y : BitVec 64) : (x - y).toNat =
      (x.toNat + (2 ^ 64 - y.toNat)) % 2 ^ 64 := by
  rw [BitVec.toNat_sub]; omega
private theorem tile_in (d0 a n ds : Nat) (h0 : d0 < 2 ^ 64) (ha : a + n < 2 ^ 64)
    (hds : ds = (d0 + (2 ^ 64 - a)) % 2 ^ 64) (h : ds < n) : d0 < a + n := by omega
private theorem tile_out (d0 a n ds : Nat) (h0 : d0 < 2 ^ 64) (ha : a + n < 2 ^ 64)
    (hds : ds = (d0 + (2 ^ 64 - a)) % 2 ^ 64) (h : ¬ ds < n) : d0 < a ↔ d0 < a + n := by omega

/-- One tile on top of a prefix: a memory that is `m0` set on the prefix
`[l0, ls)` from `b`, changed only on the tile `[ls, ls + len)`, with the
tile holding `f` and no pointer piece, is `m0` set on `[l0, ls + len)`. -/
theorem setRun_tile_step (m0 m m' : Mem) (b : Ptr) (l0 ls len : BitVec 64)
    (f : BitVec 64 → BitVec 8) (hm : m = m0.setRun (b.add l0) (ls - l0).toNat f)
    (hle : l0.toNat ≤ ls.toNat) (hnw : ls.toNat + len.toNat < 2 ^ 64)
    (hframe : Frame (Tile b ls len) m m')
    (hval : ∀ k < len.toNat, m'.byte b.obj (b.off + ls + BitVec.ofNat 64 k) =
      f (ls - l0 + BitVec.ofNat 64 k))
    (hp' : ∀ o k, Tile b ls len o k → m'.piece o k = none) :
    m' = m0.setRun (b.add l0) (ls + len - l0).toNat f := by
  subst hm
  have hA : (ls - l0).toNat = ls.toNat - l0.toNat :=
    BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hle)
  have hAN : (ls - l0).toNat + len.toNat < 2 ^ 64 := by omega
  have hA' : (ls + len - l0).toNat = (ls - l0).toNat + len.toNat := by
    rw [tile_add_sub, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt hAN
  rw [hA']
  apply memView_ext
  intro c
  cases c with
  | mark o => simp only [memView, hframe.1]; rfl
  | byte o k =>
    have hD0 := (k - (b.off + l0)).isLt
    have hDS : (k - (b.off + ls)).toNat =
        ((k - (b.off + l0)).toNat + (2 ^ 64 - (ls - l0).toNat)) % 2 ^ 64 := by
      rw [tile_sub k b.off l0 ls, toNat_sub']
    have hin : ∀ n, inRange (b.add l0) n o k = (decide (o = b.obj) &&
        decide ((k - (b.off + l0)).toNat < n)) := fun _ => rfl
    simp only [memView, Sum.inl.injEq, Prod.mk.injEq]
    by_cases ht : Tile b ls len o k
    · have hp := hp' o k ht
      obtain ⟨ho, hj⟩ := ht
      subst ho
      have hr : inRange (b.add l0) ((ls - l0).toNat + len.toNat) b.obj k = true := by
        rw [hin]
        simp only [decide_true, Bool.true_and, decide_eq_true_eq]
        exact tile_in _ _ _ _ hD0 hAN hDS hj
      refine ⟨?_, ?_⟩
      · have hv := hval _ hj
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, tile_back] at hv
        rw [hv]
        simp only [Mem.setRun, hr, ↓reduceIte, Ptr.add_off]
        rw [tile_val k b.off l0 ls]
      · rw [hp]
        simp only [Mem.setRun, hr, ↓reduceIte]
    · obtain ⟨hb, hpc⟩ := hframe.2 o k ht
      simp only [Tile, not_and] at ht
      have hr : inRange (b.add l0) (ls - l0).toNat o k =
          inRange (b.add l0) ((ls - l0).toNat + len.toNat) o k := by
        rw [hin, hin]
        by_cases ho : o = b.obj
        · simp only [ho, decide_true, Bool.true_and, decide_eq_decide]
          exact tile_out _ _ _ _ hD0 hAN hDS (ht ho)
        · simp [ho]
      rw [hb, hpc]
      simp only [Mem.setRun, hr]
      exact ⟨trivial, trivial⟩

variable {X S E : Type}

/-- **The memory at the exit, by tiling.** A `sea.loop` whose
continuing iteration, from a state with the invariant `inv`, changes
only its tile `Tile b (lo s) (len s)`, leaves the tile holding `value`
of each offset and no pointer piece, and starts the next tile where this one ends without wrap, and
whose exit passes the memory unchanged with `count e = lo s`, ends with
`Total.boxSet` of the initial memory: cell `b + lo s0 + k` holds
`value (lo s0 + k)` for `k < count e - lo s0`. No premise on what the
body reads, on the oracle, or on the table is needed: `hvalue` is
checked on the memory the iteration ends with. -/
theorem tile_effect (body : X → S → Sea (LoopStep S E)) (x : X) (inv : S → Prop)
    (mem : S → Mem) (emem : E → Mem) (b : Ptr) (lo len : S → BitVec 64)
    (count : E → BitVec 64) (value : BitVec 64 → BitVec 8) (s0 : S)
    (hinit : inv s0)
    (hind : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') → inv s')
    (hclean : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      ∀ o k, Tile b (lo s) (len s) o k → (mem s').piece o k = none)
    (hwithin : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      Frame (Tile b (lo s) (len s)) (mem s) (mem s'))
    (hvalue : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      ∀ k < (len s).toNat,
        (mem s').byte b.obj (b.off + lo s + BitVec.ofNat 64 k) = value (lo s + BitVec.ofNat 64 k))
    (htile : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      lo s' = lo s + len s ∧ (lo s).toNat + (len s).toNat < 2 ^ 64)
    (hexit : ∀ v t s e t', inv s → (body x s).run' v t = .ok (.exit e, t') →
      emem e = mem s ∧ count e = lo s) :
    ∀ fuel o t e t', (Sea.loop fuel body x s0).run' o t = .ok (e, t') →
      emem e = Total.boxSet (mem s0) (b.add (lo s0)) (count e - lo s0) false
        (fun k => value (lo s0 + k)) := by
  intro fuel o t e t' h
  -- The invariant: the memory is the initial one set on the prefix `[lo s0, lo s)`.
  refine (Holds.loopFrom (o := o) (Qe := fun _ => True) (Q := fun e _ =>
      emem e = Total.boxSet (mem s0) (b.add (lo s0)) (count e - lo s0) false
        (fun k => value (lo s0 + k)))
    (inv := fun _ s _ => inv s ∧ (lo s0).toNat ≤ (lo s).toNat ∧
      mem s = (mem s0).setRun (b.add (lo s0)) (lo s - lo s0).toNat (fun k => value (lo s0 + k)))
    ?_ trivial fuel 0 s0 t ⟨hinit, Nat.le_refl _, ?_⟩).ok h
  · rintro n s t₀ ⟨hs, hle, hm⟩
    refine Holds.intro (fun st t₁ hb => ?_) (fun _ _ => trivial)
    cases st with
    | next s' =>
      obtain ⟨hlo, hnw⟩ := htile _ _ _ _ _ hs hb
      refine ⟨hind _ _ _ _ _ hs hb, ?_, ?_⟩
      · rw [hlo, BitVec.toNat_add, Nat.mod_eq_of_lt hnw]; omega
      · rw [hlo]
        apply setRun_tile_step (mem s0) (mem s) (mem s') b (lo s0) (lo s) (len s) _ hm hle hnw
          (hwithin _ _ _ _ _ hs hb) _ (hclean _ _ _ _ _ hs hb)
        intro k hk
        rw [hvalue _ _ _ _ _ hs hb k hk, tile_shift _ (lo s0)]
    | exit e' =>
      obtain ⟨he, hc⟩ := hexit _ _ _ _ _ hs hb
      show emem e' = _
      rw [he, hm, hc]
      simp [Total.boxSet, Sea.boxSetCells_zero]
  · rw [BitVec.sub_self, BitVec.toNat_zero, Mem.setRun_zero]

/-- A memset writes plain bits: it adds no pointer piece, whatever its
length, tracked or not. -/
theorem noPtr_memset (m : Mem) (p : Ptr) (v : BitVec 8) (len : BitVec 64) (tracked : Bool)
    (h : m.NoPtr) : (Total.memset m p v len tracked).NoPtr := by
  intro o x
  unfold Total.memset
  split
  · exact h o x
  · split <;> simp only [Mem.track, Mem.fill] <;> split <;> simp_all [Mem.NoPtr]

/-- An integer `sea.store` that does not fail leaves a memory with no
pointer piece when it starts from one (`Mem.noPtr_writeBytes`). -/
theorem noPtr_run'_store (n : Nat) (m : Mem) (p : Ptr) (v : BitVec (8 * n)) (o : Oracle)
    (t : ObjTable) (m' : Mem) (t' : ObjTable)
    (hr : (Sea.store n m p v).run' o t = .ok (m', t')) (h : m.NoPtr) : m'.NoPtr := by
  have he : (Sea.store n m p v).run' o t = Sea.store n m p v o t := rfl
  rw [he, Sea.store_eq_guard] at hr
  cases hg : Guard.store t p n with
  | error e => rw [hg] at hr; cases hr
  | ok u =>
    rw [hg] at hr
    cases hr
    exact Mem.noPtr_writeBytes m p n v h

/-- A `sea.memset` of any length that does not fail leaves a memory with
no pointer piece when it starts from one. -/
theorem noPtr_run'_memset (m : Mem) (p : Ptr) (v : BitVec 8) (len : BitVec 64) (tracked : Bool)
    (o : Oracle) (t : ObjTable) (m' : Mem) (t' : ObjTable)
    (hr : (Sea.memset m p v len tracked).run' o t = .ok (m', t')) (h : m.NoPtr) : m'.NoPtr := by
  have he : (Sea.memset m p v len tracked).run' o t = Sea.memset m p v len tracked o t := rfl
  rw [he, Sea.memset_eq_guard] at hr
  cases hg : Guard.memset t p len with
  | error e => rw [hg] at hr; cases hr
  | ok u =>
    rw [hg] at hr
    cases hr
    exact noPtr_memset m p v len tracked h

/-- **`tile_effect` with no pointer piece anywhere.** As `tile_effect`,
with `hclean` replaced by `hnoptr`: the memory each continuing iteration
ends with holds no pointer piece. A body whose memory is built from
`mem s` by integer stores and memsets of any length gives it when the
invariant says `(mem s).NoPtr` (`noPtr_run'_store`,
`noPtr_run'_memset`); the writes need not cover the tile. -/
theorem tile_effect_noPtr (body : X → S → Sea (LoopStep S E)) (x : X) (inv : S → Prop)
    (mem : S → Mem) (emem : E → Mem) (b : Ptr) (lo len : S → BitVec 64)
    (count : E → BitVec 64) (value : BitVec 64 → BitVec 8) (s0 : S)
    (hinit : inv s0)
    (hind : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') → inv s')
    (hnoptr : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      (mem s').NoPtr)
    (hwithin : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      Frame (Tile b (lo s) (len s)) (mem s) (mem s'))
    (hvalue : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      ∀ k < (len s).toNat,
        (mem s').byte b.obj (b.off + lo s + BitVec.ofNat 64 k) = value (lo s + BitVec.ofNat 64 k))
    (htile : ∀ v t s s' t', inv s → (body x s).run' v t = .ok (.next s', t') →
      lo s' = lo s + len s ∧ (lo s).toNat + (len s).toNat < 2 ^ 64)
    (hexit : ∀ v t s e t', inv s → (body x s).run' v t = .ok (.exit e, t') →
      emem e = mem s ∧ count e = lo s) :
    ∀ fuel o t e t', (Sea.loop fuel body x s0).run' o t = .ok (e, t') →
      emem e = Total.boxSet (mem s0) (b.add (lo s0)) (count e - lo s0) false
        (fun k => value (lo s0 + k)) :=
  tile_effect body x inv mem emem b lo len count value s0 hinit hind
    (fun v t s s' t' hs hb o k _ => hnoptr v t s s' t' hs hb o k) hwithin hvalue htile hexit

end Tiling

/-! ## A `sea.box.all` assumption, instantiated -/

section Forall

variable {M C V : Type} (get : M → C → V)

/-- The `sea.box.all` assumption over the cells of a region: every cell
`c` of `Region` satisfies `P c` of its value. `P` is a predicate of one
cell's value: the body of the box reads the cell of its index only. -/
def AllCells (Region : C → Prop) (P : C → V → Prop) (m : M) : Prop :=
  ∀ c, Region c → P c (get m c)

/-- The instances of the assumption at the cells `I`: each is guarded by
the region, so a representative's cell need not be shown in the region
for the instance to be sound. -/
def Instances (Region I : C → Prop) (P : C → V → Prop) (m : M) : Prop :=
  ∀ c, I c → Region c → P c (get m c)

theorem instances_of_allCells {Region I : C → Prop} {P : C → V → Prop} {m : M}
    (h : AllCells get Region P m) : Instances get Region I P m :=
  fun c _ hr => h c hr

/-- **Soundness of instantiation.** An obligation proved under the
instances, for every memory, holds under the whole assumption. `I` and
`φ` may depend on the representatives' symbolic values; fix them
first. -/
theorem allCells_sound {Region I : C → Prop} {P : C → V → Prop} {φ : M → Prop}
    (h : ∀ m, Instances get Region I P m → φ m) : ∀ m, AllCells get Region P m → φ m :=
  fun m hm => h m (instances_of_allCells get hm)

/-- **Completeness of instantiation.** A countermodel `m` of the
obligation `φ` under the instances at `I` gives a countermodel under the
whole assumption, when

* `φ` reads only the cells `Rd`, and whatever else of the memory the
  relation `Rest` keeps (`hdep`);
* every cell the obligation reads in the region is an instance
  (`hcov`);
* `P c` is satisfiable at every cell of the region that is not an
  instance (`hsat`);
* the memory model can set any cells while keeping `Rest` (`hfree`).

The real countermodel agrees with `m` on the instances, on the cells
outside the region and on `Rest`, and takes a witness of `P` at the
other cells of the region. -/
theorem allCells_complete {Region I Rd : C → Prop} {P : C → V → Prop} {φ : M → Prop}
    (Rest : M → M → Prop)
    (hfree : ∀ (m : M) (g : C → V), ∃ m', (∀ c, get m' c = g c) ∧ Rest m m')
    (hdep : ∀ m m', Rest m m' → (∀ c, Rd c → get m c = get m' c) → φ m' → φ m)
    (hcov : ∀ c, Rd c → Region c → I c)
    (hsat : ∀ c, Region c → ¬ I c → ∃ v, P c v)
    (m : M) (hinst : Instances get Region I P m) (hφ : ¬ φ m) :
    ∃ m', AllCells get Region P m' ∧ ¬ φ m' := by
  classical
  let g : C → V := fun c =>
    if h : Region c ∧ ¬ I c then Classical.choose (hsat c h.1 h.2) else get m c
  obtain ⟨m', hg, hrest⟩ := hfree m g
  refine ⟨m', fun c hr => ?_, fun hφ' => hφ (hdep m m' hrest (fun c hc => ?_) hφ')⟩
  · rw [hg]
    by_cases hi : I c
    · have : ¬ (Region c ∧ ¬ I c) := fun h => h.2 hi
      simp only [g, this, dite_false]
      exact hinst c hi hr
    · have h : Region c ∧ ¬ I c := ⟨hr, hi⟩
      simp only [g, h, not_false_eq_true, and_self, dite_true]
      exact Classical.choose_spec (hsat c hr hi)
  · rw [hg]
    have : ¬ (Region c ∧ ¬ I c) := fun h => h.2 (hcov c hc h.1)
    simp only [g, this, dite_false]

/-- The byte view of a `Mem` can be set freely, keeping the pointer
pieces and the marks: the `hfree` of `allCells_complete` for a
`sea.box.all` over the bytes of a memory. -/
theorem mem_byte_free (m : Mem) (g : ObjId × BitVec 64 → BitVec 8) :
    ∃ m' : Mem, (∀ c, m'.byte c.1 c.2 = g c) ∧ (m'.piece = m.piece ∧ m'.modified = m.modified) :=
  ⟨{ m with byte := fun o x => g (o, x) }, fun _ => rfl, rfl, rfl⟩

/-! ### The conditions of completeness are needed -/

/-- Without `hsat`: an unsatisfiable body at a cell that is not an
instance. The obligation `False` has a countermodel under no instance,
and none under the assumption, which no memory satisfies. -/
theorem complete_needs_sat :
    (∃ m : Bool → Bool, Instances (fun m c => m c) (fun _ => True) (fun _ => False)
        (fun _ _ => False) m ∧ ¬ False) ∧
      ¬ ∃ m : Bool → Bool, AllCells (fun m c => m c) (fun _ => True) (fun _ _ => False) m ∧
        ¬ False :=
  ⟨⟨fun _ => false, fun _ h _ => h.elim, id⟩, fun ⟨_, h, _⟩ => h true trivial⟩

/-- Without `hcov`: the obligation reads a cell of the region that is
not an instance. Under no instance, a memory with `false` there is a
countermodel; under the assumption (every cell `true`) there is none. -/
theorem complete_needs_cover :
    (∃ m : Bool → Bool, Instances (fun m c => m c) (fun _ => True) (fun _ => False)
        (fun _ v => v = true) m ∧ ¬ m true = true) ∧
      ¬ ∃ m : Bool → Bool, AllCells (fun m c => m c) (fun _ => True) (fun _ v => v = true) m ∧
        ¬ m true = true :=
  ⟨⟨fun _ => false, fun _ h _ => h.elim, by simp⟩, fun ⟨_, h, hn⟩ => hn (h true trivial)⟩

end Forall

/-! ### A `sea.box.all` of a pure body is the conjunction -/

/-- A box whose body is pure, with fuel for its trips, is the conjunction of
the body over the trips. It does its own induction on the fuel: the loop
rule `Sea.Holds.loopFrom` is for `sea.loop`, and a box (`Sea.boxFrom`)
has no rule of its own yet. -/
theorem boxFrom_pure (b : Nat → Bool) (n : Nat) (o : Oracle) (t : ObjTable) :
    ∀ (fuel k : Nat) (acc : Bool), n - k ≤ fuel →
      (Sea.boxFrom (fun j => pure (b j)) n fuel k acc).run' o t =
        .ok (acc && decide (∀ j < n - k, b (k + j) = true), t) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc h
    rw [Sea.boxFrom_done _ (by omega)]
    simp [show n - k = 0 by omega]
  | succ fuel ih =>
    intro k acc h
    by_cases hk : k < n
    · rw [Sea.boxFrom_step _ hk, run'_bind]
      simp only [run'_pure]
      rw [ih (k + 1) _ (by omega)]
      congr 2
      rw [Bool.and_assoc]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hb, h'⟩ j hj
        cases j with
        | zero => simpa using hb
        | succ j =>
          have := h' j (by omega)
          rwa [show k + 1 + j = k + (j + 1) by omega] at this
      · intro h'
        refine ⟨by simpa using h' 0 (by omega), fun j hj => ?_⟩
        have := h' (j + 1) (by omega)
        rwa [show k + (j + 1) = k + 1 + j by omega] at this
    · rw [Sea.boxFrom_done _ (by omega)]
      simp [show n - k = 0 by omega]

/-- **`sea.box.all` of a pure body is the conjunction.** A one-dimension
box over the indices `lo + step * j`, `j < boxTrips lo step ub`, with a
pure body `f`, run with fuel for its trips, yields `true` exactly when
`f` holds at every index of the box. Read with the region of the box's
indices and the identity view, this is `AllCells`; the statement is the
`decide` of the bounded quantifier. A body that reads a memory cell
through a load can also fail, which a pure body cannot; such a body is
the guard of the load followed by a pure body of the loaded value. -/
theorem boxAll1_pure (lo step ub : BitVec 64) (f : BitVec 64 → Bool) (o : Oracle) (t : ObjTable)
    (fuel : Nat) (hfuel : Sea.boxTrips lo step ub ≤ fuel) :
    (Sea.boxAll1 fuel lo step ub (fun k => pure (f k))).run' o t =
      .ok (decide (∀ j < Sea.boxTrips lo step ub, f (Sea.boxIndex lo step j) = true), t) := by
  unfold Sea.boxAll1
  rw [boxFrom_pure (fun j => f (Sea.boxIndex lo step j)) _ o t fuel 0 true (by omega)]
  simp

end LoopWrite

end SeaBed
