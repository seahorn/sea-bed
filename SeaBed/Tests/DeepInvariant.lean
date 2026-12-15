-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.NoPtr

/-!
# The invariant of the deep embedding, and its pointer-free instance

Checks of `SeaBed.Deep.Invariant` and `SeaBed.Deep.NoPtr` on resolved
programs written by hand (`Prog`, as the checker builds them):

* `straight`: a memory from the oracle, a memset and an integer store.
  It has no op that writes a pointer, so every memory of every
  environment a run reaches is pointer-free (`Prog.reaches_noPtr`).
* `loopy`: a loop whose state is a memory, whose body memsets it, and,
  after the loop, a pointer store. The program as a whole stores a
  pointer, but the loop body (its blocks 1, 3 and 4) does not: at every
  head the loop reaches, and at its exit, the state's memory is
  pointer-free (`Prog.loop_head_noPtr`, `Prog.loop_exit_noPtr`).
* `ptrStore`: a pointer store. The condition fails, and a run does reach
  a memory with a pointer piece, so the condition is needed.

Then the box rule on a box whose body is always `true`, `boxy` (a program
with a box, a run of which reaches an environment in the box body), and the
axioms of the theorems (the standard ones).
-/

namespace SeaBed.Tests.DeepInvariant

open SeaBed SeaBed.Sea SeaBed.Deep

/-- `%m = sea.mem.nondet`, `%p = sea.alloca 16`, `%v = 7 : i8`,
`%n = 4 : i64`, `%m1 = sea.memset %m[%p], %v, %n`, `%m2 = sea.store
%m1[%p], %v`, `sea.halt`. -/
def straight : Prog where
  slots := 6
  blocks := #[{
    params := [], observe := []
    body := [
      .eff (some 0) (.memNondet 0) [] false "",
      .pure 3 (.const (.bv 64 16)) [] false "",
      .eff (some 1) (.alloca 1) [3] false "",
      .pure 2 (.const (.bv 8 7)) [] false "",
      .pure 3 (.const (.bv 64 4)) [] false "",
      .eff (some 4) (.memset false) [0, 1, 2, 3] false "",
      .eff (some 5) (.store 1 false) [4, 1, 2] false ""]
    term := .halt "" }]

theorem straight_noPtrOps : straight.noPtrOps = true := by decide

/-- **Every memory a run of `straight` reaches is pointer-free.** -/
theorem straight_noPtr {lf : Nat} {o : Oracle} {t : ObjTable} {env : Env}
    (h : straight.Reaches lf straight.blocks.size .top 0 straight.env0 o t env) :
    ∀ m, .mem m ∈ env → m.NoPtr :=
  Prog.reaches_noPtr straight_noPtrOps h

/-- Block 0: `%m = sea.mem.nondet`, `%p = sea.alloca 16`, then
`sea.loop` with the state `%m` and the input `%p`, head block 1, exit
to block 2. Block 1 (`%s`, `%q`): memset 4 bytes of `%s` at `%q`, then
branch on a nondet to block 3 (`sea.loop.next`) or block 4
(`sea.loop.exit 0`). Block 2 (`%e`): store the null pointer at `%p`. -/
def loopy : Prog where
  slots := 10
  blocks := #[
    { params := [], observe := []
      body := [
        .eff (some 0) (.memNondet 0) [] false "",
        .pure 2 (.const (.bv 64 16)) [] false "",
        .eff (some 1) (.alloca 1) [2] false ""]
      term := .loop [0] [1] [.mem] [.ptr] [[.mem]] 1 [2] [] none },
    { params := [3, 4], observe := []
      body := [
        .pure 5 (.const (.bv 8 0)) [] false "",
        .pure 6 (.const (.bv 64 4)) [] false "",
        .eff (some 7) (.memset false) [3, 4, 5, 6] false "",
        .eff (some 8) (.nondetBool 2) [] false ""]
      term := .condBr 8 3 [7] 4 [7] },
    { params := [3], observe := []
      body := [
        .pure 5 .ptrNull [] false "",
        .eff (some 6) (.storePtr false) [3, 1, 5] false ""]
      term := .halt "" },
    { params := [9], observe := [], body := [], term := .next [9] [] "" },
    { params := [9], observe := [], body := [], term := .exit 0 [9] "" }]

/-- The program stores a pointer. -/
theorem loopy_putsPtr : loopy.noPtrOps = false := by decide

/-- Its loop body, blocks 1, 3 and 4, does not, and continues only among
them. -/
theorem loopy_body : loopy.noPtrOpsOn [1, 3, 4] = true := by decide

/-- A state of one memory has `MemNoPtr` when the memory is pointer-free. -/
theorem kinds_mem (m : Mem) : Kinds.All MemNoPtr [.mem] m ↔ m.NoPtr := by
  simp [Kinds.All, Kinds.toVals, Kind.toVal]

/-- Every input of one pointer has `MemNoPtr`. -/
theorem kinds_ptr (p : Ptr) : Kinds.All MemNoPtr [.ptr] p := by
  intro v hv
  rw [show Kinds.toVals [.ptr] p = [Val.ptr p] from rfl, List.mem_singleton] at hv
  subst hv
  trivial

/-- **At every head of `loopy`'s loop, the state's memory is
pointer-free**, from a pointer-free start, although the program stores
a pointer after the loop. -/
theorem loopy_head {lf fuel : Nat} {p0 : Ptr} {s0 : Mem} (hs0 : s0.NoPtr) {o : Oracle}
    {t0 : ObjTable} {n : Nat} {s : Mem} {t : ObjTable}
    (h : Sea.Reach (loopy.loopBody lf fuel [.mem] [.ptr] [[.mem]] 1) p0 o 0 s0 t0 n s t) :
    s.NoPtr :=
  (kinds_mem s).mp (Prog.loop_head_noPtr (ss := [.mem]) (xs := [.ptr]) (es := [[.mem]])
    (head := 1) loopy_body lf fuel (by decide) (kinds_ptr p0) ((kinds_mem s0).mpr hs0) h)

/-- **The loop exits with a pointer-free memory.** -/
theorem loopy_exit (lf fuel : Nat) (p0 : Ptr) {s0 : Mem} (hs0 : s0.NoPtr) (o : Oracle)
    (t : ObjTable) :
    Holds (Sea.loop lf (loopy.loopBody lf fuel [.mem] [.ptr] [[.mem]] 1) p0 s0)
      (fun e _ => Exits.All MemNoPtr [[.mem]] e) (fun _ => True) o t :=
  Prog.loop_exit_noPtr (ss := [.mem]) (xs := [.ptr]) (es := [[.mem]]) (head := 1) loopy_body lf
    fuel (by decide) (kinds_ptr p0) ((kinds_mem s0).mpr hs0) o t

/-- The loop of `loopy` runs: on the all-zero oracle the nondet is
`false`, and iteration 0 exits. -/
example : ((Sea.loop 3 (loopy.loopBody 3 loopy.blocks.size [.mem] [.ptr] [[.mem]] 1)
    (Ptr.mk (.mk .stack 1 1) 0) (Mem.const 0)).run' Oracle.zero
    (ObjTable.empty.push ⟨.mk .stack 1 1, 16⟩)).isOk = true := by
  decide

/-- The environment `loopy` has after block 0's ops, on the all-zero
oracle: the state and the input of the loop. -/
def loopyEnv : Env :=
  match runBody loopy.blocks[0]!.body loopy.env0 Oracle.zero .empty with
  | .ok (env, _) => env
  | .error _ => #[]

/-- The table after block 0's ops. -/
def loopyTable : ObjTable :=
  match runBody loopy.blocks[0]!.body loopy.env0 Oracle.zero .empty with
  | .ok (_, t) => t
  | .error _ => .empty

/-- A run of `loopy` reaches an environment inside the loop body, at
iteration 0 and after the body's ops (`Reaches.loopBody`), so that the
case of `Prog.reaches_all` about loops is not vacuous. -/
example : ∃ env, loopy.Reaches 3 5 .top 0 loopy.env0 Oracle.zero .empty env := by
  obtain ⟨x, hx⟩ : ∃ x, Kinds.ofVals [.ptr] (loopyEnv.gets [1]) = .ok x := ⟨_, rfl⟩
  obtain ⟨s0, hs⟩ : ∃ s, Kinds.ofVals [.mem] (loopyEnv.gets [0]) = .ok s := ⟨_, rfl⟩
  exact ⟨_, .loopBody (n := 0) rfl rfl rfl hx hs .start (by decide) (.ops 2 rfl rfl)⟩

/-- `%m = sea.mem.nondet`, `%p = sea.alloca 8`, `%q = sea.ptr.null`,
`%m1 = sea.store %m[%p], %q`. -/
def ptrStore : Prog where
  slots := 5
  blocks := #[{
    params := [], observe := []
    body := [
      .eff (some 0) (.memNondet 0) [] false "",
      .pure 4 (.const (.bv 64 8)) [] false "",
      .eff (some 1) (.alloca 1) [4] false "",
      .pure 2 .ptrNull [] false "",
      .eff (some 3) (.storePtr false) [0, 1, 2] false ""]
    term := .halt "" }]

theorem ptrStore_putsPtr : ptrStore.noPtrOps = false := by decide

/-- The environment after `ptrStore`'s ops, on the all-zero oracle. -/
def ptrStoreEnv : Env :=
  match runBody ptrStore.blocks[0]!.body ptrStore.env0 Oracle.zero .empty with
  | .ok (env, _) => env
  | .error _ => #[]

/-- **Without the condition the conclusion fails**: a run of `ptrStore`
reaches an environment with a memory that holds a pointer piece. -/
theorem ptrStore_reaches_ptr :
    ptrStore.Reaches 0 ptrStore.blocks.size .top 0 ptrStore.env0 Oracle.zero .empty
        ptrStoreEnv ∧
      ∃ m, .mem m ∈ ptrStoreEnv ∧ ¬ m.NoPtr := by
  refine ⟨.ops 5 rfl rfl, ?_⟩
  refine ⟨_, Array.getElem_mem (i := 3) (by decide), fun h => ?_⟩
  have := h (.mk .stack 1 1) 0
  revert this
  decide

/-! ## The box rule -/

/-- A box of `n` trips whose body is always `true` ends `true` or is cut,
by the box rule with the invariant "the conjunction is `true`". -/
theorem box_true (n fuel : Nat) (o : Oracle) (t : ObjTable) :
    Holds (Sea.boxFrom (fun _ => pure true) n fuel 0 true) (fun b _ => b = true)
      (fun e => e = .blocked) o t :=
  Holds.boxFrom (o := o) (n := n) (Qe := fun e => e = .blocked)
    (inv := fun _ acc _ => acc = true)
    (fun _ acc _ h _ => by subst h; exact Holds.pure rfl) (fun _ _ _ h _ => h) rfl fuel 0 true t rfl

/-- At every trip the box reaches, the conjunction so far is `true`. -/
theorem box_true_head (n : Nat) (o : Oracle) (t0 : ObjTable) {k : Nat} {acc : Bool}
    {t : ObjTable} (h : Sea.BoxReach (fun _ => pure true) n o 0 true t0 k acc t) : acc = true :=
  BoxReach.head (o := o) (inv := fun _ acc _ => acc = true) (Qe := fun _ => True) rfl
    (fun _ acc _ h _ => by subst h; exact Holds.pure rfl) h

/-! ## A box in a program -/

/-- Block 0: `%0 = 2`, then `sea.box.all` over `i` in `[0, 2)` with the
body `true`, to block 1, which halts. -/
def boxy : Prog where
  slots := 3
  blocks := #[
    { params := [], observe := []
      body := [.pure 0 (.const (.bv 64 2)) [] false ""]
      term := .box 1 [{ lo := 0, step := 1, ub := 0 }]
        { slots := 3, caps := [], idx := [0], obs := []
          ops := [.pure 2 (.const (.bool true)) [] false ""], yield := 2 } "" 1 },
    { params := [], observe := [], body := [], term := .halt "" }]

/-- A run of `boxy` reaches an environment inside the box body, at trip 0
before any op of the body (`Reaches.boxBody`), so that the case of
`Prog.reaches_all` about boxes is not vacuous. -/
example : ∃ env, boxy.Reaches 3 5 .top 0 boxy.env0 Oracle.zero .empty env :=
  ⟨_, .boxBody (n := 2) (ix := fun k => [Sea.boxIndex 0 1 k]) (k := 0) (acc := true) 0 rfl rfl rfl
    rfl .start (by decide) (by decide) rfl⟩

/-! ## Axioms -/

/--
info: 'SeaBed.Deep.Prog.runBlocks_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Prog.runBlocks_all

/--
info: 'SeaBed.Deep.Prog.reaches_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Prog.reaches_all

/--
info: 'SeaBed.Deep.Prog.loop_head_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Prog.loop_head_all

/-- info: 'SeaBed.Sea.Holds.boxFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Holds.boxFrom

/--
info: 'SeaBed.Deep.Prog.reaches_noPtr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Prog.reaches_noPtr

/--
info: 'SeaBed.Deep.Prog.loop_head_noPtr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Prog.loop_head_noPtr

end SeaBed.Tests.DeepInvariant
