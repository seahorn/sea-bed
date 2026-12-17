-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Invariant
import SeaBed.Shallow.LoopWrite
import SeaBed.Shallow.MemFill

/-!
# No pointer piece in memory: an instance of the invariant

The property `MemNoPtr` of a value: if it is a data byte memory, no cell
holds a pointer piece (`Mem.NoPtr`); every other value has it. With it,
the invariant of `SeaBed.Deep.Invariant` says that a program that never
stores a pointer keeps every memory free of pointer pieces, everywhere a
run goes (`Prog.reaches_noPtr`), and that a loop whose body never stores
one keeps the memories of its state free of them at every head
(`Prog.loop_head_noPtr`) and exits with memories free of them
(`Prog.loop_exit_noPtr`), whatever the rest of the program does.

The obligations are one per op. An op whose value is not a data byte
memory has nothing to prove. The ops that make a memory each write plain
bits or copy cells of memories without pieces: `sea.mem.nondet` (cells
of the oracle), `sea.store` of an integer (`Mem.noPtr_writeBytes`),
`sea.memset` (`LoopWrite.noPtr_memset`), `sea.memmove` (cells of the
source), `sea.memhavoc` (cells of the oracle), `sea.mem.fill`
(`Mem.noPtr_fillCells`), `sea.box.set` (`Mem.noPtr_setRun`),
`sea.mem.const`, `sea.select` and `sea.mem.reset_modified`. The tracking
of `tracked` ops marks objects and does not touch cells. `sea.store` of a
pointer is the one op that writes a piece; a memory constant would carry
its own, so `Instr.putsPtr` names both, and a program without them meets
every obligation (`Instr.keeps_memNoPtr`). The obligations of the ops
are proved by one case split over `EffOp.denote`.
-/

namespace SeaBed.Mem

/-- Resetting the modified marks touches no cell. -/
@[simp] theorem noPtr_resetModified (m : Mem) (p : Ptr) :
    (m.resetModified p).NoPtr ↔ m.NoPtr := Iff.rfl

/-- Marking an object modified touches no cell. -/
@[simp] theorem noPtr_track (m : Mem) (p : Ptr) : (m.track p).NoPtr ↔ m.NoPtr := Iff.rfl

/-- A constant memory holds plain bits. -/
@[simp] theorem noPtr_const (v : BitVec 8) : (Mem.const v).NoPtr := fun _ _ => rfl

/-- A move copies cells of a source without pointer pieces into a memory
without them. -/
theorem noPtr_move {m src : Mem} (hm : m.NoPtr) (hs : src.NoPtr) (p q : Ptr) (n : Nat) :
    (m.move p src q n).NoPtr := by
  intro o x
  simp only [Mem.move]
  split
  · exact hs _ _
  · exact hm _ _

/-- A havoc writes plain bits. -/
theorem noPtr_havoc {m : Mem} (hm : m.NoPtr) (p : Ptr) (n : Nat)
    (cell : ObjId → BitVec 64 → BitVec 8) : (m.havoc p n cell).NoPtr := by
  intro o x
  simp only [Mem.havoc]
  split
  · rfl
  · exact hm _ _

end SeaBed.Mem

namespace SeaBed.Deep

open Sea

/-- A value is not a data byte memory with a pointer piece. -/
def MemNoPtr : Val → Prop
  | .mem m => m.NoPtr
  | _ => True

/-- A memory has `MemNoPtr` when it has no pointer piece. -/
@[simp] theorem memNoPtr_mem (m : Mem) : MemNoPtr (.mem m) ↔ m.NoPtr := Iff.rfl

/-- A value read as a data byte memory is one. -/
@[simp] theorem Val.getMem_eq_ok {v : Val} {m : Mem} : v.getMem = .ok m ↔ v = .mem m := by
  cases v <;> simp [Val.getMem]

/-! ### The memory ops add no pointer piece -/

/-- An op's run as its guard then its value: a normal end is the value. -/
private theorem guard_map_ok {β : Type} {g : Except Outcome Unit} {x r : β}
    (h : g.map (fun _ => x) = .ok r) : r = x := by
  cases g with
  | ok u => cases h; rfl
  | error e => cases h

/-- An integer `sea.store` that ends normally adds no pointer piece
(`LoopWrite.noPtr_run'_store`). -/
theorem noPtr_store_ok {n : Nat} {m : Mem} {p : Ptr} {v : BitVec (8 * n)} {o : Oracle}
    {t : ObjTable} {r : Mem × ObjTable} (h : Sea.store n m p v o t = .ok r) (hm : m.NoPtr) :
    r.1.NoPtr :=
  LoopWrite.noPtr_run'_store n m p v o t r.1 r.2 h hm

/-- A tracked integer `sea.store` that ends normally adds no pointer
piece. -/
theorem noPtr_store_track_ok {n : Nat} {m : Mem} {p q : Ptr} {v : BitVec (8 * n)} {o : Oracle}
    {t : ObjTable} {r : Mem × ObjTable}
    (h : StateT.map (fun x => x.track q) (Sea.store n m p v o) t = .ok r) (hm : m.NoPtr) :
    r.1.NoPtr := by
  simp only [StateT.map, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i r' hr'
    cases h
    exact (Mem.noPtr_track _ _).mpr (noPtr_store_ok hr' hm)

/-- A `sea.memset` that ends normally adds no pointer piece
(`LoopWrite.noPtr_run'_memset`). -/
theorem noPtr_memset_ok {m : Mem} {p : Ptr} {v : BitVec 8} {len : BitVec 64} {tr : Bool}
    {o : Oracle} {t : ObjTable} {r : Mem × ObjTable} (h : Sea.memset m p v len tr o t = .ok r)
    (hm : m.NoPtr) : r.1.NoPtr :=
  LoopWrite.noPtr_run'_memset m p v len tr o t r.1 r.2 h hm

/-- A `sea.memmove` that ends normally adds no pointer piece when neither
memory has one. -/
theorem noPtr_memmove_ok {m src : Mem} {p q : Ptr} {len : BitVec 64} {tr : Bool} {o : Oracle}
    {t : ObjTable} {r : Mem × ObjTable} (h : Sea.memmove m p src q len tr o t = .ok r)
    (hm : m.NoPtr) (hs : src.NoPtr) : r.1.NoPtr := by
  rw [Sea.memmove_eq_guard] at h
  rw [guard_map_ok h]
  simp only [Total.memmove]
  split
  · exact hm
  · split
    · exact (Mem.noPtr_track _ _).mpr (Mem.noPtr_move hm hs _ _ _)
    · exact Mem.noPtr_move hm hs _ _ _

/-- A `sea.memhavoc` that ends normally adds no pointer piece. -/
theorem noPtr_memhavoc_ok {site : Nat} {m : Mem} {p : Ptr} {len : BitVec 64} {tr : Bool}
    {o : Oracle} {t : ObjTable} {r : Mem × ObjTable}
    (h : Sea.memhavoc site m p len tr o t = .ok r) (hm : m.NoPtr) : r.1.NoPtr := by
  rw [Sea.memhavoc_eq_guard] at h
  rw [guard_map_ok h]
  simp only [Total.memhavoc]
  split
  · exact hm
  · split
    · exact hm
    · split
      · exact (Mem.noPtr_track _ _).mpr (Mem.noPtr_havoc hm _ _ _)
      · exact Mem.noPtr_havoc hm _ _ _

/-- `sea.mem.nondet` makes a memory without pointer pieces. -/
theorem noPtr_memNondet_ok {site : Nat} {o : Oracle} {t : ObjTable} {r : Mem × ObjTable}
    (h : Sea.memNondet site o t = .ok r) : r.1.NoPtr := by
  rw [Sea.memNondet_eq] at h
  cases h
  exact Mem.noPtr_ofByte _

/-- A `sea.mem.fill` that ends normally adds no pointer piece. -/
theorem noPtr_memFill_ok {m : Mem} {p : Ptr} {data : Array (BitVec 8)} {tr : Bool} {o : Oracle}
    {t : ObjTable} {r : Mem × ObjTable} (h : Sea.memFill m p data tr o t = .ok r)
    (hm : m.NoPtr) : r.1.NoPtr := by
  rw [Sea.memFill_eq_guard] at h
  rw [guard_map_ok h]
  simp only [Total.memFill]
  split
  · exact (Mem.noPtr_track _ _).mpr (Mem.noPtr_fillCells _ _ _ hm)
  · exact Mem.noPtr_fillCells _ _ _ hm

/-- A `sea.box.set` that ends normally adds no pointer piece. -/
theorem noPtr_boxSet_ok {m : Mem} {p : Ptr} {n : BitVec 64} {tr : Bool}
    {f : BitVec 64 → BitVec 8} {o : Oracle} {t : ObjTable} {r : Mem × ObjTable}
    (h : Sea.boxSet m p n tr f o t = .ok r) (hm : m.NoPtr) : r.1.NoPtr := by
  rw [Sea.boxSet_eq_guard] at h
  rw [guard_map_ok h]
  simp only [Total.boxSet]
  split
  · exact (Mem.noPtr_track _ _).mpr (Mem.noPtr_setRun _ _ _ _ hm)
  · exact Mem.noPtr_setRun _ _ _ _ hm

private theorem fillOver_ne_ok {α : Type} {m : α} {n : Nat} {o : Oracle} {t : ObjTable}
    {r : α × ObjTable} (h : Sea.fillOver m n o t = .ok r) : False := by
  cases h

private theorem noPtr_liftE_getMem {v : Val} {o : Oracle} {t : ObjTable} {r : Mem × ObjTable}
    (h : liftE v.getMem o t = .ok r) (hv : MemNoPtr v) : r.1.NoPtr := by
  cases v <;> simp only [liftE, Val.getMem, reduceCtorEq] at h
  cases h
  exact hv

/-- Every pure op keeps `MemNoPtr`, a memory constant aside. -/
theorem PureOp.keeps_memNoPtr (op : PureOp) (hc : ∀ m, op ≠ .const (.mem m)) :
    op.Keeps MemNoPtr := by
  intro args ha v h
  cases v with
  | mem m => ?_
  | _ => trivial
  unfold PureOp.eval at h
  split at h
  all_goals
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  all_goals (repeat' split at h) <;> (try simp only [reduceCtorEq, Except.ok.injEq, Val.mem.injEq] at h)
  all_goals (try subst h) <;> simp_all

/-- Every op with an effect keeps `MemNoPtr`, `sea.store` of a pointer
aside: a memory it makes is the oracle's, or plain bits written into, or
cells copied from, memories with `MemNoPtr`. -/
theorem EffOp.keeps_memNoPtr (op : EffOp) (hs : ∀ tr, op ≠ .storePtr tr) :
    op.Keeps MemNoPtr := by
  intro args ha o t
  unfold Holds
  split
  · rename_i r hr
    obtain ⟨v, t'⟩ := r
    cases v with
    | mem m => ?_
    | _ => trivial
    -- a `sea.fp` op makes no memory
    by_cases hfp : ∃ e fop, op = .fp e fop
    · obtain ⟨e, fop, rfl⟩ := hfp
      change (EffOp.fp e fop).eval args o t = _ at hr
      rw [EffOp.eval_fp] at hr
      cases hv : fop.eval o.fp e args <;> rw [hv] at hr <;> cases hr
      rcases FpOp.eval_scalar hv with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    unfold EffOp.eval EffOp.denote at hr
    split at hr
    all_goals
      simp only [Sea.run', ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
        Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Functor.map,
        throw, throwThe, MonadExceptOf.throw,
        Sea.atCtx, MemForm.atCtx?] at hr
    all_goals (repeat' split at hr)
    all_goals try simp only [bind, pure, ReaderT.bind, StateT.bind, Except.bind, ReaderT.pure,
      StateT.pure, Except.pure] at hr
    all_goals (repeat' split at hr) <;>
      (try simp only [reduceCtorEq, Except.ok.injEq, Prod.mk.injEq, Val.mem.injEq] at hr)
    all_goals first
      | exact absurd ⟨_, _, rfl⟩ hfp
      | exact absurd hr.1 id
      | exact absurd rfl (hs _)
      | exact (fillOver_ne_ok (by assumption)).elim
      | (show m.NoPtr
         rw [← hr.1]
         first
           | exact noPtr_memNondet_ok (by assumption)
           | (apply noPtr_memmove_ok (by assumption)
              · exact noPtr_liftE_getMem (by assumption) (ha _ (by simp))
              · exact noPtr_liftE_getMem (by assumption) (ha _ (by simp)))
           | (first
               | apply noPtr_store_ok (by assumption)
               | apply noPtr_store_track_ok (by assumption)
               | apply noPtr_memset_ok (by assumption)
               | apply noPtr_memhavoc_ok (by assumption)
               | apply noPtr_memFill_ok (by assumption)
               | apply noPtr_boxSet_ok (by assumption)
              exact noPtr_liftE_getMem (by assumption) (ha _ (by simp))))
      | (exfalso; cases hr)

  · trivial

/-! ## Programs that write no pointer -/

/-- An op that can put a pointer piece in a memory: `sea.store` of a
pointer, or a constant that is a memory (which the checker never makes:
its constants are integers). -/
def Instr.putsPtr : Instr → Bool
  | .pure _ (.const (.mem _)) _ _ _ => true
  | .eff _ (.storePtr _) _ _ _ => true
  | _ => false

/-- A block has an op that can put a pointer piece in a memory, among its
own or those of the body of the box that ends it. -/
def CBlock.putsPtr (blk : CBlock) : Bool :=
  blk.body.any Instr.putsPtr || blk.term.boxOps.any Instr.putsPtr

/-- No block of the program has an op that can put a pointer piece in a
memory. -/
def Prog.noPtrOps (p : Prog) : Bool := p.blocks.toList.all fun blk => !blk.putsPtr

/-- The blocks `bs` have no op that can put a pointer piece in a memory,
and every block they continue at is among them: for the blocks of a loop
body, its head, the blocks it reaches and the blocks of the loops it
holds. -/
def Prog.noPtrOpsOn (p : Prog) (bs : List Nat) : Bool :=
  bs.all fun b =>
    match p.blocks[b]? with
    | some blk => !blk.putsPtr && blk.term.succs.all (· ∈ bs)
    | none => true

/-- The values a run makes itself are not data byte memories. -/
theorem GlueVals.memNoPtr : GlueVals MemNoPtr := ⟨trivial, fun _ => trivial, fun _ => trivial,
  fun _ => trivial⟩

/-- An op that cannot put a pointer piece in a memory keeps `MemNoPtr`. -/
theorem Instr.keeps_memNoPtr {i : Instr} (h : i.putsPtr = false) : i.Keeps MemNoPtr := by
  cases i with
  | pure dst op args _ _ =>
    refine PureOp.keeps_memNoPtr op fun m hm => ?_
    subst hm
    simp [Instr.putsPtr] at h
  | eff dst op args _ _ =>
    refine EffOp.keeps_memNoPtr op fun tr hm => ?_
    subst hm
    simp [Instr.putsPtr] at h

/-- A block without such ops keeps `MemNoPtr`. -/
theorem CBlock.keeps_memNoPtr {blk : CBlock} (h : blk.putsPtr = false) :
    blk.Keeps MemNoPtr := by
  simp only [CBlock.putsPtr, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at h
  exact ⟨fun i hi => Instr.keeps_memNoPtr (h.1 i hi), fun i hi => Instr.keeps_memNoPtr (h.2 i hi)⟩

/-- A program without such ops: every block keeps `MemNoPtr`. -/
theorem Prog.keeps_of_noPtrOps {p : Prog} (h : p.noPtrOps = true) :
    ∀ blk ∈ p.blocks, blk.Keeps MemNoPtr := by
  intro blk hb
  simp only [Prog.noPtrOps, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact CBlock.keeps_memNoPtr (h blk (Array.mem_toList_iff.mpr hb))

/-- Blocks without such ops, closed under successors, keep `MemNoPtr`. -/
theorem Prog.keepsOn_of_noPtrOpsOn {p : Prog} {bs : List Nat} (h : p.noPtrOpsOn bs = true) :
    p.KeepsOn MemNoPtr (· ∈ bs) := by
  simp only [Prog.noPtrOpsOn, List.all_eq_true] at h
  refine ⟨fun b blk hb hblk => ?_, fun b blk hb hblk d hd => ?_⟩
  · have := h b hb
    rw [hblk] at this
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact CBlock.keeps_memNoPtr this.1
  · have := h b hb
    rw [hblk] at this
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact this.2 d hd

/-- An environment keeps `MemNoPtr` when every data byte memory in it has
no pointer piece. -/
theorem Env.all_memNoPtr_iff {env : Env} : Env.All MemNoPtr env ↔ ∀ m, .mem m ∈ env → m.NoPtr :=
  ⟨fun h m hm => h _ hm, fun h v hv => by
    cases v with
    | mem m => exact h m hv
    | _ => trivial⟩

/-- **No pointer piece in any memory of a run.** In a program with no op
that can put a pointer piece in a memory (`sea.store` of a pointer), every
data byte memory in every environment a run reaches has no pointer piece:
after every op, in every block, in every loop body at every iteration
and in every box body at every trip. -/
theorem Prog.reaches_noPtr {p : Prog} (h : p.noPtrOps = true) {lf : Nat} {o : Oracle}
    {t : ObjTable} {env : Env} (hr : p.Reaches lf p.blocks.size .top 0 p.env0 o t env) :
    ∀ m, .mem m ∈ env → m.NoPtr :=
  Env.all_memNoPtr_iff.mp (p.runAt_reaches_all GlueVals.memNoPtr (p.keeps_of_noPtrOps h) hr)

/-- **No pointer piece at any head of a loop whose body writes no
pointer.** For a loop whose head is among the blocks `bs`, which have no
op that can put a pointer piece in a memory and continue only among
themselves (the body's blocks), started with no pointer piece in the
memories of its state and inputs: the memories of the state at every
head the loop reaches have none. The rest of the program may store
pointers. -/
theorem Prog.loop_head_noPtr {p : Prog} {bs : List Nat} (h : p.noPtrOpsOn bs = true)
    (lf fuel : Nat) {ss xs : List Kind} {es : List (List Kind)} {head : Nat} (hhead : head ∈ bs)
    {x : Kinds.T xs} {s0 : Kinds.T ss} (hx : Kinds.All MemNoPtr xs x)
    (hs0 : Kinds.All MemNoPtr ss s0) {o : Oracle} {t0 : ObjTable} {n : Nat} {s : Kinds.T ss}
    {t : ObjTable} (hr : Sea.Reach (p.loopBody lf fuel ss xs es head) x o 0 s0 t0 n s t) :
    Kinds.All MemNoPtr ss s :=
  p.loop_head_all GlueVals.memNoPtr (p.keepsOn_of_noPtrOpsOn h) lf fuel hhead hx hs0 hr

/-- The same loop's exits: a normal end of the loop has no pointer piece
in the memories it exits with. -/
theorem Prog.loop_exit_noPtr {p : Prog} {bs : List Nat} (h : p.noPtrOpsOn bs = true)
    (lf fuel : Nat) {ss xs : List Kind} {es : List (List Kind)} {head : Nat} (hhead : head ∈ bs)
    {x : Kinds.T xs} {s0 : Kinds.T ss} (hx : Kinds.All MemNoPtr xs x)
    (hs0 : Kinds.All MemNoPtr ss s0) (o : Oracle) (t : ObjTable) :
    Holds (Sea.loop lf (p.loopBody lf fuel ss xs es head) x s0)
      (fun e _ => Exits.All MemNoPtr es e) (fun _ => True) o t :=
  p.loop_all GlueVals.memNoPtr (p.keepsOn_of_noPtrOpsOn h) lf fuel hhead hx hs0 o t

/-- The same loop's body: every environment an iteration reaches, from a
head with no pointer piece in its memories, has none. -/
theorem Prog.loopBody_reaches_noPtr {p : Prog} {bs : List Nat} (h : p.noPtrOpsOn bs = true)
    {lf fuel : Nat} {ss xs : List Kind} {es : List (List Kind)} {head : Nat} (hhead : head ∈ bs)
    {x : Kinds.T xs} {s : Kinds.T ss} (hx : Kinds.All MemNoPtr xs x)
    (hs : Kinds.All MemNoPtr ss s) {v : Oracle} {t : ObjTable} {env : Env}
    (hr : p.Reaches lf fuel (.loop ss es) head
      (p.enterVals head (Kinds.toVals ss s ++ Kinds.toVals xs x) p.env0) v t env) :
    ∀ m, .mem m ∈ env → m.NoPtr :=
  Env.all_memNoPtr_iff.mp (p.reaches_all GlueVals.memNoPtr (p.keepsOn_of_noPtrOpsOn h) hr hhead
    (p.loopEnv_all GlueVals.memNoPtr hs hx head))

end SeaBed.Deep
