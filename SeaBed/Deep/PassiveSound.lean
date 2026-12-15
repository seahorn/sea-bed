-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Passive

/-!
# The passive form has the meaning of the program

`passivize_sound`: for every loop-free resolved program `p`
(`p.LoopFree`), oracle `o` and table `t` on entry,

    (passivize p).outcome o t = (p.denote o t).map (·.1)

with no typing or SSA hypothesis on `p`. The proof runs
against the evaluator (`Prog.run_eq_denote`).

## The parts

* A block (`body_sim`, `block_sim`). `passivizeBlock` folds a step over
  the ops of the block; the step is named here (`pstep`, with its reads
  `prd` and its writes `pwr`), and equal to the one inside
  `passivizeBlock` by `rfl`. The proof follows the fold: after each op,
  the passive environment after the lets so far holds, at the renamed
  slot `cur.getD x x` of each program slot `x`, the core's value of `x`,
  and the current table slot holds the core's table (`BRel`). The lets
  of the rest of the block write only fresh slots and new tables
  (`SInv.of_fold`, `PLet.Above`), so they keep what the op's check
  reads (`evalLets_frame`): each check evaluated after all the lets is
  the op's guard on the core's operands and table, and by the factoring
  lemmas (`PureOp.eval_eq_guard`, `EffOp.eval_eq_guard`) the core's op
  fails exactly when its check does, with the same outcome; the first
  failing check is the first failing op. An op that does not extend the
  table leaves it as it was (`EffOp.value_table`); a write out of the
  program's range is lost in both.
* The copy-back (`copyExits_spec`): the exits are the renaming map's
  pairs, each slot once, each read from a fresh slot that no copy
  writes; after it, the program's slots hold the core's values
  (`PRel`).
* Blocks (`runBlocks_sim`): induction on the fuel; `passivize` keeps
  the blocks in order (`passivize_blocks`); block arguments out of the
  program's range go to the slot that nothing reads, reads out of range
  to the slot that nothing writes (`PRel.bindParams`, `PRel.read`).
-/

set_option linter.unusedSimpArgs false

namespace SeaBed.Deep

namespace PassiveSound

/-! ## The steps of `passivizeBlock`, named -/

/-- The slot a use of `x` reads in `passivizeBlock` (its `rd`). -/
def prd (slots : Nat) (s : PState) (x : Nat) : Nat := if x < slots then s.cur.getD x x else slots

/-- The slot a use of `x` in a terminator reads (its `rd0`). -/
def prd0 (slots : Nat) (x : Nat) : Nat := if x < slots then x else slots

/-- A write of slot `d` (its `wr`). -/
def pwr (slots : Nat) (s : PState) (d : Nat) : Option Nat × PState :=
  if d < slots then
    (some s.next, { s with
      next := s.next + 1
      cur := s.cur.insert d s.next })
  else (none, s)

/-- The step of `passivizeBlock` over one op. -/
def pstep (slots : Nat) (s : PState) (i : Instr) : PState :=
  match i with
  | .pure dst op args _ _ =>
    let args := args.map (prd slots s)
    let s := if op.canFail args.length then { s with checks := s.checks.push (.pure op args) }
      else s
    match pwr slots s dst with
    | (some f, s) => { s with lets := s.lets.push (.pure f op args) }
    | (none, s) => s
  | .eff dst op args _ _ =>
    let args := args.map (prd slots s)
    let tin := s.table
    let s := if op.canFail args.length then
        { s with checks := s.checks.push (.eff op args tin) } else s
    let (tout, s) := if op.allocates then (some (tin + 1), { s with table := tin + 1 })
      else (none, s)
    let (f, s) := match dst with
      | some d => pwr slots s d
      | none => (none, s)
    if f.isSome || tout.isSome then { s with lets := s.lets.push (.eff f op args tin tout) }
    else s

/-- The state of `passivizeBlock` at the end of a block. -/
def pfinal (slots next : Nat) (blk : CBlock) : PState := blk.body.foldl (pstep slots) { next }

theorem passivizeBlock_lets (slots next : Nat) (blk : CBlock) :
    (passivizeBlock slots next blk).1.lets = (pfinal slots next blk).lets.toList := rfl
theorem passivizeBlock_checks (slots next : Nat) (blk : CBlock) :
    (passivizeBlock slots next blk).1.checks = (pfinal slots next blk).checks.toList := rfl
theorem passivizeBlock_exits (slots next : Nat) (blk : CBlock) :
    (passivizeBlock slots next blk).1.exits = (pfinal slots next blk).cur.toList := rfl
theorem passivizeBlock_tables (slots next : Nat) (blk : CBlock) :
    (passivizeBlock slots next blk).1.tables = (pfinal slots next blk).table + 1 := rfl
theorem passivizeBlock_tableOut (slots next : Nat) (blk : CBlock) :
    (passivizeBlock slots next blk).1.tableOut = (pfinal slots next blk).table := rfl
theorem passivizeBlock_next (slots next : Nat) (blk : CBlock) :
    (passivizeBlock slots next blk).2 = (pfinal slots next blk).next := rfl
theorem passivizeBlock_params (slots next : Nat) (blk : CBlock) :
    (passivizeBlock slots next blk).1.params =
      blk.params.map fun x => if x < slots then x else slots + 1 := rfl
theorem passivizeBlock_term (slots next : Nat) (blk : CBlock) :
    (passivizeBlock slots next blk).1.term = match blk.term with
      | .br d args => .br d (args.map (prd0 slots))
      | .condBr c t ta f fa => .condBr (prd0 slots c) t (ta.map (prd0 slots)) f (fa.map (prd0 slots))
      | t => t := rfl

/-! ## Arrays -/

theorem getElem!_set! {α} [Inhabited α] (a : Array α) (i j : Nat) (v : α) :
    (a.set! i v)[j]! = if i = j ∧ i < a.size then v else a[j]! := by
  simp only [Array.set!, getElem!_def, Array.getElem?_setIfInBounds]
  by_cases h : i = j <;> by_cases h' : i < a.size <;> simp_all
  simp [show ¬ j < a.size by omega]

theorem getD_set! {α} (a : Array α) (i j : Nat) (v d : α) :
    (a.set! i v).getD j d = if i = j ∧ i < a.size then v else a.getD j d := by
  simp only [Array.set!, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = j <;> by_cases h' : i < a.size <;> simp_all
  simp [show ¬ j < a.size by omega]

theorem size_set! {α} (a : Array α) (i : Nat) (v : α) : (a.set! i v).size = a.size := by
  simp [Array.set!]

theorem getElem!_ge {α} [Inhabited α] (a : Array α) (j : Nat) (h : a.size ≤ j) :
    a[j]! = default := by
  simp [getElem!_def, Array.getElem?_eq_none h]


/-! ## The structure of the renaming -/

/-- The invariant of `passivize`'s state in a block: fresh slots are after
the two reserved ones, and the map sends slots of the program to fresh
slots already given out. -/
structure SInv (slots : Nat) (s : PState) : Prop where
  next : slots + 2 ≤ s.next
  cur : ∀ x f, s.cur[x]? = some f → x < slots ∧ slots + 2 ≤ f ∧ f < s.next

/-- A let writes only slots from `a` on and tables after `ta`. -/
def _root_.SeaBed.Deep.PLet.Above (a ta : Nat) : PLet → Prop
  | .pure f _ _ => a ≤ f
  | .eff f _ _ _ tout => (∀ g, f = some g → a ≤ g) ∧ (∀ k, tout = some k → ta < k)

theorem _root_.SeaBed.Deep.PLet.Above.mono {a ta a' ta' : Nat} {l : PLet} (h : l.Above a ta) (ha : a' ≤ a)
    (ht : ta' ≤ ta) : l.Above a' ta' := by
  cases l with
  | pure => simp only [PLet.Above] at *; omega
  | eff f op args tin tout =>
    simp only [PLet.Above] at *
    exact ⟨fun g hg => by have := h.1 g hg; omega, fun k hk => by have := h.2 k hk; omega⟩

theorem SInv.prd_lt {slots : Nat} {s : PState} (h : SInv slots s) (x : Nat) :
    prd slots s x < s.next := by
  unfold prd
  split
  · rw [Std.HashMap.getD_eq_getD_getElem?]
    cases hx : s.cur[x]? with
    | none => simp; have := h.next; omega
    | some f => simp; exact (h.cur x f hx).2.2
  · have := h.next; omega

theorem SInv.of_pwr {slots : Nat} {s : PState} (h : SInv slots s) (d : Nat) :
    SInv slots (pwr slots s d).2 ∧ s.next ≤ (pwr slots s d).2.next := by
  unfold pwr
  split
  · refine ⟨⟨by have := h.next; simp; omega, fun x f hx => ?_⟩, by simp⟩
    simp only [Std.HashMap.getElem?_insert] at hx
    split at hx
    · simp at hx; have := h.next; simp_all
    · have := h.cur x f hx; simp; omega
  · exact ⟨h, Nat.le_refl _⟩

theorem SInv.cur_insert {slots : Nat} {s : PState} (h : SInv slots s) {d : Nat}
    (hd : d < slots) : ∀ x f, (s.cur.insert d s.next)[x]? = some f →
      x < slots ∧ slots + 2 ≤ f ∧ f < s.next + 1 := by
  intro x f hx
  simp only [Std.HashMap.getElem?_insert] at hx
  split at hx
  · simp at hx; have := h.next; simp_all
  · have := h.cur x f hx; omega

set_option hygiene false in
local macro "pstep_fin" : tactic => `(tactic| (try dsimp only) <;> first
  | omega
  | exact h.cur
  | exact h.cur_insert hd
  | (intro x f hx; have := h.cur x f hx; omega)
  | (intro x f hx; have := h.cur_insert hd x f hx; omega)
  | (refine ⟨[_], Array.toList_push, ?_⟩; intro l hl; simp at hl; subst hl
     simp [PLet.Above] <;> omega)
  | exact ⟨[_], Array.toList_push⟩
  | (refine ⟨[], (List.append_nil _).symm, ?_⟩; simp)
  | exact ⟨[], (List.append_nil _).symm⟩)

/-- One step of `passivize`: the invariant holds after it, and it pushes
at most one let, which writes a fresh slot or a new table. -/
theorem SInv.of_pstep {slots : Nat} {s : PState} (h : SInv slots s) (i : Instr) :
    let s' := pstep slots s i
    SInv slots s' ∧ s.next ≤ s'.next ∧ s.table ≤ s'.table ∧
    (∃ M, s'.lets.toList = s.lets.toList ++ M ∧ ∀ l ∈ M, l.Above s.next s.table) ∧
    (∃ K, s'.checks.toList = s.checks.toList ++ K) := by
  have hn := h.next
  cases i with
  | pure dst op args _ _ =>
    by_cases hd : dst < slots <;>
    by_cases hc : op.canFail (args.map (prd slots s)).length = true <;>
    simp only [pstep, pwr, hc, hd, ite_true, ite_false, Bool.false_eq_true] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> pstep_fin
  | eff dst op args _ _ =>
    by_cases hc : op.canFail (args.map (prd slots s)).length = true <;>
    by_cases ha : op.allocates = true <;>
    rcases dst with _ | d
    all_goals first
      | (by_cases hd : d < slots <;>
          simp only [pstep, pwr, hc, ha, hd, ite_true, ite_false, Bool.false_eq_true,
            Option.isSome, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or] <;>
          refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> pstep_fin)
      | (simp only [pstep, pwr, hc, ha, ite_true, ite_false, Bool.false_eq_true,
            Option.isSome, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or] <;>
          refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> pstep_fin)

theorem SInv.of_fold {slots : Nat} (is : List Instr) {s : PState} (h : SInv slots s) :
    let s' := is.foldl (pstep slots) s
    SInv slots s' ∧ s.next ≤ s'.next ∧ s.table ≤ s'.table ∧
    (∃ L, s'.lets.toList = s.lets.toList ++ L ∧ ∀ l ∈ L, l.Above s.next s.table) ∧
    (∃ C, s'.checks.toList = s.checks.toList ++ C) := by
  induction is generalizing s with
  | nil => exact ⟨h, Nat.le_refl _, Nat.le_refl _, ⟨[], by simp, by simp⟩, ⟨[], by simp⟩⟩
  | cons i is ih =>
    obtain ⟨h1, hn1, ht1, ⟨M, hM, hMa⟩, ⟨K, hK⟩⟩ := h.of_pstep i
    obtain ⟨h2, hn2, ht2, ⟨L, hL, hLa⟩, ⟨C, hC⟩⟩ := ih h1
    simp only [List.foldl_cons]
    refine ⟨h2, by omega, by omega, ⟨M ++ L, by rw [hL, hM, List.append_assoc], ?_⟩,
      ⟨K ++ C, by rw [hC, hK, List.append_assoc]⟩⟩
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · exact hMa l hl
    · exact (hLa l hl).mono hn1 ht1

/-! ## Lets and checks -/

theorem evalLets_append (o : Oracle) (L M : List PLet) (env : Env) (ts : Tables) :
    evalLets o (L ++ M) env ts =
      evalLets o M (evalLets o L env ts).1 (evalLets o L env ts).2 := by
  induction L generalizing env ts with
  | nil => rfl
  | cons l L ih =>
    cases l with
    | pure => simp only [List.cons_append, evalLets]; exact ih ..
    | eff => simp only [List.cons_append, evalLets]; exact ih ..

theorem setDst_size (env : Env) (d : Option Nat) (v : Val) : (env.setDst d v).size = env.size := by
  cases d <;> simp [Env.setDst, size_set!]

/-- Lets that write only slots from `a` on and tables after `ta` keep the
slots before `a` and the tables up to `ta`, and the sizes. -/
theorem evalLets_frame (o : Oracle) (L : List PLet) (a ta : Nat)
    (hL : ∀ l ∈ L, l.Above a ta) (env : Env) (ts : Tables) :
    (evalLets o L env ts).1.size = env.size ∧ (evalLets o L env ts).2.size = ts.size ∧
    (∀ j < a, (evalLets o L env ts).1[j]! = env[j]!) ∧
    (∀ k ≤ ta, ∀ d, (evalLets o L env ts).2.getD k d = ts.getD k d) := by
  induction L generalizing env ts with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | cons l L ih =>
    have hl := hL l (List.mem_cons_self ..)
    have ih := ih (fun l h => hL l (List.mem_cons_of_mem _ h))
    cases l with
    | pure f op args =>
      simp only [PLet.Above] at hl
      simp only [evalLets]
      obtain ⟨h1, h2, h3, h4⟩ := ih (env.set! f (op.value (env.gets args))) ts
      refine ⟨by rw [h1, size_set!], h2, fun j hj => ?_, h4⟩
      rw [h3 j hj, getElem!_set!, ite_eq_right (by omega)]
    | eff f op args tin tout =>
      simp only [PLet.Above] at hl
      obtain ⟨hf, ht⟩ := hl
      cases tout <;> cases f <;> simp only [evalLets, Env.setDst] <;>
      obtain ⟨h1, h2, h3, h4⟩ := ih _ _ <;>
      refine ⟨by rw [h1]; try simp [size_set!], by rw [h2]; try simp [size_set!], ?_, ?_⟩
      all_goals first
        | (intro j hj; rw [h3 j hj]
           try (rw [getElem!_set!]; have := hf _ rfl; split <;> first | rfl | omega))
        | (intro k hk d; rw [h4 k hk d]
           try (rw [getD_set!]; have := ht _ rfl; split <;> first | rfl | omega))

theorem runChecks_append (mode : Mode) (env : Env) (ts : Tables) (K C : List PCheck) :
    runChecks mode env ts (K ++ C) = match runChecks mode env ts K with
      | .ok () => runChecks mode env ts C
      | .error e => .error e := by
  induction K with
  | nil => rfl
  | cons c K ih =>
    simp only [List.cons_append, runChecks]
    split <;> simp_all

/-- An op that does not extend the table leaves it as it was. -/
theorem _root_.SeaBed.Deep.EffOp.value_table (op : EffOp) (o : Oracle) (t : ObjTable) (args : List Val)
    (h : op.allocates = false) : (op.value o t args).2 = t := by
  unfold EffOp.value orPoison
  split <;> rename_i heq <;> split at heq <;> simp_all [EffOp.allocates] <;>
    simp only [bind, Except.bind, Functor.map, Except.map, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at heq <;>
    (repeat' split at heq) <;> (try simp_all) <;> (subst heq; rfl)


/-! ## The run of a block against the core's -/

theorem set!_of_le {α} (a : Array α) (i : Nat) (v : α) (h : a.size ≤ i) : a.set! i v = a := by
  simp [Array.set!, Array.setIfInBounds, show ¬ i < a.size by omega]

/-- The passive environment and tables at a point of a block, against the
core's environment and table there: `cur` is the renaming map and `tab`
the current table slot. -/
structure BRel (slots N T : Nat) (cur : Std.HashMap Nat Nat) (tab : Nat) (σ : Env)
    (t : ObjTable) (env : Env) (ts : Tables) : Prop where
  size_σ : σ.size = slots
  size_env : env.size = N
  size_ts : ts.size = T
  get : ∀ x < slots, env[cur.getD x x]! = σ[x]!
  poison : env[slots]! = .poison
  tab : ts.getD tab .empty = t

theorem BRel.read {slots N T cur tab σ t env ts} (h : BRel slots N T cur tab σ t env ts)
    (x : Nat) : env[if x < slots then cur.getD x x else slots]! = σ[x]! := by
  split
  · exact h.get x ‹_›
  · rw [h.poison, getElem!_ge σ x (by have := h.size_σ; omega)]; rfl

theorem BRel.gets {slots N T tab σ t env ts} {s : PState}
    (h : BRel slots N T s.cur tab σ t env ts) (args : List Nat) :
    env.gets (args.map (prd slots s)) = σ.gets args := by
  simp only [Env.gets, List.map_map]
  exact List.map_congr_left fun x _ => h.read x

theorem gets_frame {slots : Nat} {s : PState} (hs : SInv slots s) {E env : Env}
    (hE : ∀ j < s.next, E[j]! = env[j]!) (args : List Nat) :
    E.gets (args.map (prd slots s)) = env.gets (args.map (prd slots s)) := by
  simp only [Env.gets, List.map_map]
  exact List.map_congr_left fun x _ => hE _ (hs.prd_lt x)

theorem BRel.write {slots N T cur tab σ t env ts} (h : BRel slots N T cur tab σ t env ts)
    {n d : Nat} (hcur : ∀ x f : Nat, cur[x]? = some f → f < n) (hn : slots + 2 ≤ n) (hnN : n < N)
    (hd : d < slots) (v : Val) :
    BRel slots N T (cur.insert d n) tab (σ.set! d v) t (env.set! n v) ts := by
  refine ⟨by rw [size_set!, h.size_σ], by rw [size_set!, h.size_env], h.size_ts,
    fun x hx => ?_, ?_, h.tab⟩
  · rw [Std.HashMap.getD_insert, getElem!_set! σ, h.size_σ]
    by_cases hdx : d = x
    · subst hdx; simp only [beq_self_eq_true, ite_true, getElem!_set!, h.size_env]; simp [hnN, hd]
    · have hne : (cur.getD x x) ≠ n := by
        rw [Std.HashMap.getD_eq_getD_getElem?]
        cases hc : cur[x]? with
        | none => simp; omega
        | some f => have := hcur x f hc; simp; omega
      simp only [show (d == x) = false by simp [hdx], Bool.false_eq_true, ite_false,
        getElem!_set!, hdx, false_and]
      rw [ite_eq_right (fun h' => hne h'.1.symm)]
      exact h.get x hx
  · rw [getElem!_set!, ite_eq_right (by omega)]; exact h.poison

theorem BRel.drop {slots N T cur tab σ t env ts} (h : BRel slots N T cur tab σ t env ts)
    {d : Nat} (hd : ¬ d < slots) (v : Val) : BRel slots N T cur tab (σ.set! d v) t env ts := by
  rw [set!_of_le σ d v (by have := h.size_σ; omega)]; exact h

theorem BRel.table {slots N T cur tab σ t env ts} (h : BRel slots N T cur tab σ t env ts)
    (hk : tab + 1 < T) (t' : ObjTable) :
    BRel slots N T cur (tab + 1) σ t' env (ts.set! (tab + 1) t') := by
  refine ⟨h.size_σ, h.size_env, by rw [size_set!, h.size_ts], h.get, h.poison, ?_⟩
  rw [getD_set!, ite_eq_left ⟨rfl, by rw [h.size_ts]; exact hk⟩]

theorem BRel.retab {slots N T cur tab σ t env ts} (h : BRel slots N T cur tab σ t env ts)
    {t' : ObjTable} (ht : t' = t) : BRel slots N T cur tab σ t' env ts := ht ▸ h

/-- What one op of a block gives: the core's op fails as the new checks
do, or the checks pass and the states correspond after it. -/
def StepOK (slots N T : Nat) (cur : Std.HashMap Nat Nat) (tab : Nat) (K : List PCheck)
    (E : Env) (TS : Tables) (r : Env × Tables) : Except Outcome (Env × ObjTable) → Prop
  | .error e => runChecks .check E TS K = .error e
  | .ok (σ1, t1) => runChecks .check E TS K = .ok () ∧ BRel slots N T cur tab σ1 t1 r.1 r.2

theorem step_sim (o : Oracle) {slots N T : Nat} (i : Instr) {s : PState} {σ env : Env}
    {t : ObjTable} {ts : Tables} (hs : SInv slots s) (h : BRel slots N T s.cur s.table σ t env ts)
    (hN : (pstep slots s i).next ≤ N) (hT : (pstep slots s i).table < T)
    {M : List PLet} {K : List PCheck}
    (hM : (pstep slots s i).lets.toList = s.lets.toList ++ M)
    (hK : (pstep slots s i).checks.toList = s.checks.toList ++ K)
    (E : Env) (TS : Tables) (hE : ∀ j < s.next, E[j]! = env[j]!)
    (hTS : TS.getD s.table .empty = t) :
    StepOK slots N T (pstep slots s i).cur (pstep slots s i).table K E TS (evalLets o M env ts)
      (i.exec σ o t) := by
  have hn := hs.next
  have hcur : ∀ x f, s.cur[x]? = some f → f < s.next := fun x f hx => (hs.cur x f hx).2.2
  cases i with
  | pure dst op args _ _ =>
    have hg := (gets_frame hs hE args).trans (h.gets args)
    have hg' := h.gets args
    have hlen : (args.map (prd slots s)).length = (σ.gets args).length := by simp [Env.gets]
    simp only [Instr.exec, PureOp.eval_eq_guard]
    by_cases hd : dst < slots <;> by_cases hc : op.canFail (args.map (prd slots s)).length = true <;>
      simp only [pstep, pwr, hc, hd, ite_true, ite_false, Bool.false_eq_true] at hN hT hM hK ⊢ <;>
      simp at hM hK <;> subst hM hK
    all_goals
      have hok : op.canFail (args.map (prd slots s)).length = false →
          op.guard (σ.gets args) = .ok () := fun hf =>
        PureOp.guard_of_canFail _ _ (by rw [← hlen]; exact hf)
      cases hgd : op.guard (σ.gets args) with
      | error e =>
        first
          | (have := hok (by simpa using hc); simp_all)
          | simp [StepOK, runChecks, PCheck.eval, Except.map, hg, hgd]
      | ok u =>
        simp only [Except.map, StepOK, runChecks, PCheck.eval, hg, hgd, evalLets, hg', true_and]
        first
          | exact h.write hcur (by omega) (by omega) hd _
          | exact h.drop hd _
  | eff dst op args _ _ =>
    have hg := (gets_frame hs hE args).trans (h.gets args)
    have hg' := h.gets args
    have hlen : (args.map (prd slots s)).length = (σ.gets args).length := by simp [Env.gets]
    have hok : op.canFail (args.map (prd slots s)).length = false →
        op.guard t (σ.gets args) = .ok () := fun hf =>
      EffOp.guard_of_canFail _ _ _ (by rw [← hlen]; exact hf)
    have hvt : op.allocates = false → (op.value o t (σ.gets args)).2 = t :=
      EffOp.value_table op o t (σ.gets args)
    have htab := h.tab
    simp only [Instr.exec, EffOp.eval_eq_guard]
    by_cases hc : op.canFail (args.map (prd slots s)).length = true <;>
    by_cases ha : op.allocates = true <;>
    rcases dst with _ | d
    all_goals first
      | (by_cases hd : d < slots <;>
          simp only [pstep, pwr, hc, ha, hd, ite_true, ite_false, Bool.false_eq_true,
            Option.isSome, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or]
            at hN hT hM hK ⊢)
      | (simp only [pstep, pwr, hc, ha, ite_true, ite_false, Bool.false_eq_true,
            Option.isSome, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or]
            at hN hT hM hK ⊢)
    all_goals
      simp at hM hK
      subst hM hK
      cases hgd : op.guard t (σ.gets args) with
      | error e =>
        first
          | (have := hok (by simpa using hc); simp_all)
          | simp [StepOK, runChecks, PCheck.eval, Except.map, hg, hgd, hTS, htab, Mode.apply_check]
      | ok u =>
        simp only [Except.map, StepOK, runChecks, PCheck.eval, hg, hgd, evalLets, hg', true_and,
          hTS, htab, Mode.apply_check, Env.setDst]
        first
          | exact (h.table hT _).write hcur (by omega) (by omega) hd _
          | exact (h.table hT _).drop hd _
          | exact h.table hT _
          | exact (h.retab (hvt (by simpa using ha))).write hcur (by omega) (by omega) hd _
          | exact (h.retab (hvt (by simpa using ha))).drop hd _
          | exact h.retab (hvt (by simpa using ha))

/-- The ops of a block from state `s` on: the core's run of them fails
as the checks they add do, or the checks pass and the states correspond
at the end.
It relates the core's run to the passive form's, so it does its own
induction on the instructions. -/
theorem body_sim (o : Oracle) {slots N T : Nat} (is : List Instr) {s : PState} {σ env : Env}
    {t : ObjTable} {ts : Tables} (hs : SInv slots s) (h : BRel slots N T s.cur s.table σ t env ts)
    (hN : (is.foldl (pstep slots) s).next ≤ N) (hT : (is.foldl (pstep slots) s).table < T)
    {L : List PLet} {C : List PCheck}
    (hL : (is.foldl (pstep slots) s).lets.toList = s.lets.toList ++ L)
    (hC : (is.foldl (pstep slots) s).checks.toList = s.checks.toList ++ C) :
    StepOK slots N T (is.foldl (pstep slots) s).cur (is.foldl (pstep slots) s).table C
      (evalLets o L env ts).1 (evalLets o L env ts).2 (evalLets o L env ts)
      (runBody is σ o t) := by
  induction is generalizing s σ t env ts L C with
  | nil =>
    simp only [List.foldl_nil] at hL hC ⊢
    have hL' : L = [] := by simpa using hL
    have hC' : C = [] := by simpa using hC
    subst hL' hC'
    exact ⟨rfl, h⟩
  | cons i is ih =>
    simp only [List.foldl_cons] at hN hT hL hC ⊢
    obtain ⟨h1, hn1, ht1, ⟨M, hM, hMa⟩, ⟨K, hK⟩⟩ := hs.of_pstep i
    obtain ⟨-, hn2, ht2, ⟨L1, hL1, hL1a⟩, ⟨C1, hC1⟩⟩ := SInv.of_fold is h1
    have hL' : L = M ++ L1 := by
      rw [hL1, hM, List.append_assoc] at hL; exact (List.append_cancel_left hL).symm
    have hC' : C = K ++ C1 := by
      rw [hC1, hK, List.append_assoc] at hC; exact (List.append_cancel_left hC).symm
    subst hL' hC'
    rw [evalLets_append]
    obtain ⟨-, -, fM, gM⟩ := evalLets_frame o M s.next s.table hMa env ts
    obtain ⟨-, -, fL, gL⟩ := evalLets_frame o L1 _ _ hL1a (evalLets o M env ts).1
      (evalLets o M env ts).2
    have hstep := step_sim o i hs h (by omega) (by omega) hM hK
      (evalLets o L1 (evalLets o M env ts).1 (evalLets o M env ts).2).1
      (evalLets o L1 (evalLets o M env ts).1 (evalLets o M env ts).2).2
      (fun j hj => by rw [fL j (by omega), fM j hj])
      (by rw [gL _ ht1, gM _ (Nat.le_refl _), h.tab])
    simp only [runBody]
    revert hstep
    cases i.exec σ o t with
    | error e => intro hstep; simp only [StepOK, runChecks_append] at hstep ⊢; rw [hstep]
    | ok r =>
      obtain ⟨σ1, t1⟩ := r
      intro hstep
      simp only [StepOK] at hstep
      have := ih h1 hstep.2 hN hT hL1 hC1
      simp only [StepOK, runChecks_append, hstep.1] at this ⊢
      exact this

/-! ## A block -/

/-- The copy-back at the end of a block: each slot `d` of a pair `(d, f)`
gets the value of `f`, read before any copy since no `f` is a `d`. -/
theorem copyExits_spec (ps : List (Nat × Nat)) (b : Nat) (E : Env)
    (hd : ∀ d f, (d, f) ∈ ps → d < b ∧ b ≤ f ∧ d < E.size)
    (hfun : ∀ d f f', (d, f) ∈ ps → (d, f') ∈ ps → f = f') :
    (copyExits E ps).size = E.size ∧ (∀ d f, (d, f) ∈ ps → (copyExits E ps)[d]! = E[f]!) ∧
    (∀ j, (∀ f, (j, f) ∉ ps) → (copyExits E ps)[j]! = E[j]!) := by
  induction ps generalizing E with
  | nil => exact ⟨rfl, by simp, fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨d0, f0⟩ := p
    have h0 := hd d0 f0 (List.mem_cons_self ..)
    have ih := ih (E.set! d0 E[f0]!)
      (fun d f h => by
        have := hd d f (List.mem_cons_of_mem _ h); rw [size_set!]; exact this)
      (fun d f f' h h' => hfun d f f' (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ h'))
    obtain ⟨ih1, ih2, ih3⟩ := ih
    simp only [copyExits]
    have hE1 : ∀ f, b ≤ f → (E.set! d0 E[f0]!)[f]! = E[f]! := fun f hf => by
      rw [getElem!_set!, ite_eq_right (by omega)]
    refine ⟨by rw [ih1, size_set!], fun d f hm => ?_, fun j hj => ?_⟩
    · have hf := (hd d f hm).2.1
      by_cases hr : ∃ f', (d, f') ∈ ps
      · obtain ⟨f', hf'⟩ := hr
        have := hfun d f f' hm (List.mem_cons_of_mem _ hf')
        subst this
        rw [ih2 d f hf', hE1 f hf]
      · have hnot : ∀ f', (d, f') ∉ ps := fun f' h => hr ⟨f', h⟩
        rw [ih3 d hnot]
        rcases List.mem_cons.1 hm with he | he
        · cases he; rw [getElem!_set!, ite_eq_left ⟨rfl, h0.2.2⟩]
        · exact absurd he (hnot f)
    · rw [ih3 j (fun f h => hj f (List.mem_cons_of_mem _ h)), getElem!_set!]
      have : d0 ≠ j := fun h => hj f0 (h ▸ List.mem_cons_self ..)
      rw [ite_eq_right (fun h => this h.1)]

/-- The environment of the passive form against the core's, between
blocks: the slots of the program hold their values, the reserved slot
`slots` holds `poison`. -/
structure PRel (slots N : Nat) (σ env : Env) : Prop where
  size_σ : σ.size = slots
  size_env : env.size = N
  get : ∀ x < slots, env[x]! = σ[x]!
  poison : env[slots]! = .poison

theorem getD_of_lt {α} (a : Array α) (i : Nat) (d d' : α) (h : i < a.size) :
    a.getD i d = a.getD i d' := by
  simp [Array.getD, h]

/-- The outcome of a block: the core's run of its ops fails as the
passive checks do, or the checks pass, and after the copy-back the
environments and tables correspond. -/
def BlockOK (slots N : Nat) (pb : PBlock) (E : Env) (TS : Tables) (t : ObjTable) :
    Except Outcome (Env × ObjTable) → Prop
  | .error e => runChecks .check E TS pb.checks = .error e
  | .ok (σ', t') => runChecks .check E TS pb.checks = .ok () ∧
      PRel slots N σ' (copyExits E pb.exits) ∧ TS.getD pb.tableOut t = t'

theorem block_sim (o : Oracle) {slots N : Nat} (blk : CBlock) (next : Nat)
    (hnext : slots + 2 ≤ next) (hN : (passivizeBlock slots next blk).2 ≤ N) {σ env : Env}
    {t : ObjTable} (h : PRel slots N σ env) :
    BlockOK slots N (passivizeBlock slots next blk).1
      (evalLets o (passivizeBlock slots next blk).1.lets env
        (Array.replicate (passivizeBlock slots next blk).1.tables t)).1
      (evalLets o (passivizeBlock slots next blk).1.lets env
        (Array.replicate (passivizeBlock slots next blk).1.tables t)).2 t
      (runBody blk.body σ o t) := by
  rw [passivizeBlock_next] at hN
  have hs0 : SInv slots ({ next } : PState) := ⟨hnext, fun x f hx => by simp at hx⟩
  obtain ⟨hsf, -, -, -, -⟩ := SInv.of_fold blk.body hs0
  have hb : BRel slots N ((pfinal slots next blk).table + 1) ({ next } : PState).cur
      ({ next } : PState).table σ t env
      (Array.replicate ((pfinal slots next blk).table + 1) t) := by
    refine ⟨h.size_σ, h.size_env, by simp, fun x hx => ?_, h.poison, ?_⟩
    · simp only [Std.HashMap.getD_empty]; exact h.get x hx
    · simp [Array.getD]
  have hsim := body_sim o blk.body hs0 hb hN (Nat.lt_succ_self _)
    (L := (pfinal slots next blk).lets.toList) (C := (pfinal slots next blk).checks.toList)
    (by simp [pfinal]) (by simp [pfinal])
  rw [passivizeBlock_lets, passivizeBlock_tables]
  have hpf : List.foldl (pstep slots) { next } blk.body = pfinal slots next blk := rfl
  rw [hpf] at hsim hsf
  revert hsim
  cases runBody blk.body σ o t with
  | error e => simp only [StepOK, BlockOK, passivizeBlock_checks]; exact id
  | ok r =>
    obtain ⟨σ', t'⟩ := r
    simp only [StepOK, BlockOK, passivizeBlock_checks]
    intro ⟨hc, hr⟩
    refine ⟨hc, ?_, ?_⟩
    · rw [passivizeBlock_exits]
      have hmem : ∀ d f, (d, f) ∈ (pfinal slots next blk).cur.toList ↔
          (pfinal slots next blk).cur[d]? = some f :=
        fun d f => Std.HashMap.mem_toList_iff_getElem?_eq_some
      obtain ⟨c1, c2, c3⟩ := copyExits_spec (pfinal slots next blk).cur.toList (slots + 2) _
        (fun d f hm => by
          have := hsf.cur d f ((hmem d f).1 hm); rw [hr.size_env]; omega)
        (fun d f f' hm hm' => by
          have := ((hmem d f).1 hm).symm.trans ((hmem d f').1 hm'); simpa using this)
      refine ⟨hr.size_σ, by rw [c1, hr.size_env], fun x hx => ?_, ?_⟩
      · rw [← hr.get x hx, Std.HashMap.getD_eq_getD_getElem?]
        cases hc : (pfinal slots next blk).cur[x]? with
        | some f => rw [c2 x f ((hmem x f).2 hc)]; rfl
        | none =>
          rw [c3 x (fun f hm => by rw [(hmem x f).1 hm] at hc; cases hc)]; rfl
      · rw [c3 slots (fun f hm => by have := hsf.cur _ _ ((hmem slots f).1 hm); omega)]
        exact hr.poison
    · rw [passivizeBlock_tableOut, getD_of_lt _ _ _ .empty (by rw [hr.size_ts]; omega)]
      exact hr.tab

/-! ## Blocks of the program -/

theorem PRel.read {slots N σ env} (h : PRel slots N σ env) (x : Nat) :
    env[prd0 slots x]! = σ[x]! := by
  unfold prd0
  split
  · exact h.get x ‹_›
  · rw [h.poison, getElem!_ge σ x (by have := h.size_σ; omega)]; rfl

theorem PRel.gets {slots N σ env} (h : PRel slots N σ env) (args : List Nat) :
    env.gets (args.map (prd0 slots)) = σ.gets args := by
  simp only [Env.gets, List.map_map]
  exact List.map_congr_left fun x _ => h.read x

theorem PRel.bindParams {slots N : Nat} (hN : slots + 2 ≤ N) (ps : List Nat) (vs : List Val)
    {σ env : Env} (h : PRel slots N σ env) :
    PRel slots N (SeaBed.Deep.bindParams ps vs σ)
      (SeaBed.Deep.bindParams (ps.map fun x => if x < slots then x else slots + 1) vs env) := by
  induction ps generalizing vs σ env with
  | nil => cases vs <;> simpa [SeaBed.Deep.bindParams] using h
  | cons q ps ih =>
    cases vs with
    | nil => simpa [SeaBed.Deep.bindParams] using h
    | cons v vs =>
      simp only [List.map_cons, SeaBed.Deep.bindParams]
      apply ih
      have hs := h.size_σ
      have he := h.size_env
      by_cases hq : q < slots
      · simp only [hq, ite_true]
        refine ⟨by rw [size_set!, hs], by rw [size_set!, he], fun x hx => ?_, ?_⟩
        · rw [getElem!_set!, getElem!_set!, h.get x hx, hs, he]
          by_cases hqx : q = x
          · simp [hqx, hx]; omega
          · simp [hqx]
        · rw [getElem!_set!, ite_eq_right (by omega)]; exact h.poison
      · simp only [hq, ite_false]
        rw [set!_of_le σ q v (by omega)]
        refine ⟨hs, by rw [size_set!, he], fun x hx => ?_, ?_⟩
        · rw [getElem!_set!, ite_eq_right (by omega)]; exact h.get x hx
        · rw [getElem!_set!, ite_eq_right (by omega)]; exact h.poison

/-- `passivize`'s step over the blocks, named. -/
def pblocksStep (slots : Nat) : Array PBlock × Nat → CBlock → Array PBlock × Nat :=
  fun (bs, next) blk =>
    let (b, next) := passivizeBlock slots next blk
    (bs.push b, next)

theorem passivize_eq (p : Prog) :
    passivize p = { slots := (p.blocks.foldl (pblocksStep p.slots) (#[], p.slots + 2)).2,
                    blocks := (p.blocks.foldl (pblocksStep p.slots) (#[], p.slots + 2)).1 } := rfl

theorem passivizeBlock_next_ge (slots n : Nat) (blk : CBlock) (hn : slots + 2 ≤ n) :
    n ≤ (passivizeBlock slots n blk).2 := by
  rw [passivizeBlock_next]
  exact (SInv.of_fold (s := ({ next := n } : PState)) blk.body
    ⟨hn, fun x f hx => by simp at hx⟩).2.1

theorem fold_blocks (slots : Nat) (l : List CBlock) (bs : Array PBlock) (n : Nat)
    (hn : slots + 2 ≤ n) :
    n ≤ (l.foldl (pblocksStep slots) (bs, n)).2 ∧
    (l.foldl (pblocksStep slots) (bs, n)).1.size = bs.size + l.length ∧
    (∀ i < bs.size, (l.foldl (pblocksStep slots) (bs, n)).1[i]? = bs[i]?) ∧
    ∀ j (hj : j < l.length), ∃ m, slots + 2 ≤ m ∧
      (passivizeBlock slots m l[j]).2 ≤ (l.foldl (pblocksStep slots) (bs, n)).2 ∧
      (l.foldl (pblocksStep slots) (bs, n)).1[bs.size + j]? =
        some (passivizeBlock slots m l[j]).1 := by
  induction l generalizing bs n with
  | nil => exact ⟨Nat.le_refl _, rfl, fun _ _ => rfl, fun j hj => absurd hj (by simp)⟩
  | cons blk l ih =>
    simp only [List.foldl_cons]
    have hge := passivizeBlock_next_ge slots n blk hn
    obtain ⟨i1, i2, i3, i4⟩ := ih (bs.push (passivizeBlock slots n blk).1)
      (passivizeBlock slots n blk).2 (by omega)
    simp only [pblocksStep] at i1 i2 i3 i4 ⊢
    refine ⟨by omega, by rw [i2]; simp; omega, fun i hi => ?_, fun j hj => ?_⟩
    · rw [i3 i (by simp; omega)]; simp [Array.getElem?_push, show i ≠ bs.size by omega]
    · cases j with
      | zero =>
        refine ⟨n, hn, i1, ?_⟩
        rw [Nat.add_zero, i3 bs.size (by simp)]; simp
      | succ j =>
        obtain ⟨m, hm1, hm2, hm3⟩ := i4 j (by simpa using hj)
        refine ⟨m, hm1, hm2, ?_⟩
        simp only [List.getElem_cons_succ]
        rw [← hm3]; simp; congr 1; omega

theorem passivize_blocks (p : Prog) :
    p.slots + 2 ≤ (passivize p).slots ∧ (passivize p).blocks.size = p.blocks.size ∧
    ∀ i (hi : i < p.blocks.size), ∃ n, p.slots + 2 ≤ n ∧
      (passivizeBlock p.slots n p.blocks[i]).2 ≤ (passivize p).slots ∧
      (passivize p).blocks[i]? = some (passivizeBlock p.slots n p.blocks[i]).1 := by
  rw [passivize_eq, ← Array.foldl_toList]
  obtain ⟨i1, i2, -, i4⟩ := fold_blocks p.slots p.blocks.toList #[] (p.slots + 2) (Nat.le_refl _)
  refine ⟨i1, by simpa using i2, fun i hi => ?_⟩
  obtain ⟨m, hm1, hm2, hm3⟩ := i4 i (by simpa using hi)
  refine ⟨m, hm1, ?_, ?_⟩
  · simpa using hm2
  · simpa using hm3

/-! ## The theorem -/

theorem enter_rel (p : Prog) (d : Nat) (args : List Nat) {σ env : Env}
    (h : PRel p.slots (passivize p).slots σ env) :
    PRel p.slots (passivize p).slots (p.enter d args σ)
      ((passivize p).enter d (args.map (prd0 p.slots)) env) := by
  obtain ⟨hN, hsz, hb⟩ := passivize_blocks p
  unfold Prog.enter PassiveProg.enter
  by_cases hd : d < p.blocks.size
  · obtain ⟨n, -, -, hpb⟩ := hb d hd
    rw [hpb, Array.getElem?_eq_getElem hd]
    simp only [passivizeBlock_params, h.gets]
    exact PRel.bindParams hN _ _ h
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
    exact h

/-- The passive form of a loop-free program, in check mode, runs as the
program from related environments. It relates the core's run to the
passive form's, so it does its own induction on the fuel. -/
theorem runBlocks_sim (p : Prog) (hlf : p.LoopFree) (o : Oracle) (lf fuel : Nat) :
    ∀ (b : Nat) {σ env : Env} (t : ObjTable), PRel p.slots (passivize p).slots σ env →
      (passivize p).runBlocks .check o fuel b env t =
        (p.runBlocks lf fuel .top b σ o t).map (·.1) := by
  obtain ⟨hN, hsz, hb⟩ := passivize_blocks p
  induction fuel with
  | zero => intro b σ env t h; rfl
  | succ fuel ih =>
    intro b σ env t h
    by_cases hd : b < p.blocks.size
    · obtain ⟨n, hn, hnN, hpb⟩ := hb b hd
      simp only [PassiveProg.runBlocks, Prog.runBlocks, hpb, Array.getElem?_eq_getElem hd]
      have hblk := block_sim o p.blocks[b] n hn hnN h (t := t)
      revert hblk
      generalize evalLets o (passivizeBlock p.slots n p.blocks[b]).1.lets env
        (Array.replicate (passivizeBlock p.slots n p.blocks[b]).1.tables t) = r
      obtain ⟨E, TS⟩ := r
      cases runBody p.blocks[b].body σ o t with
      | error e => intro hblk; simp only [BlockOK] at hblk; simp [hblk, Except.map]; rfl
      | ok r =>
        obtain ⟨σ', t'⟩ := r
        intro hblk
        simp only [BlockOK] at hblk
        obtain ⟨hc, hr, ht⟩ := hblk
        simp only [hc, ht, passivizeBlock_term]
        cases hterm : p.blocks[b].term with
        | halt => rfl
        | unreachable => rfl
        | br d args => exact ih d t' (enter_rel p d args hr)
        | loop =>
          have := hlf _ (Array.getElem_mem hd)
          simp [CBlock.loopFree, hterm] at this
        | box =>
          have := hlf _ (Array.getElem_mem hd)
          simp [CBlock.loopFree, hterm] at this
        | next => rfl
        | exit => rfl
        | condBr c tb ta fb fa =>
          simp only [hr.read c]
          cases σ'[c]! with
          | bool v =>
            cases v
            · exact ih fb t' (enter_rel p fb fa hr)
            · exact ih tb t' (enter_rel p tb ta hr)
          | _ => rfl
    · simp only [PassiveProg.runBlocks, Prog.runBlocks,
        Array.getElem?_eq_none (show p.blocks.size ≤ b by omega),
        Array.getElem?_eq_none (show (passivize p).blocks.size ≤ b by omega)]
      rfl

end PassiveSound

open PassiveSound in
/-- The passive form of every loop-free program has the outcome of the
program, for every oracle and every table on entry. -/
theorem passivize_sound (p : Prog) (hlf : p.LoopFree) (o : Oracle) (t : ObjTable) :
    (passivize p).outcome o t = (p.denote o t).map (·.1) := by
  obtain ⟨hN, hsz, -⟩ := passivize_blocks p
  rw [← p.run_eq_denote]
  unfold PassiveProg.outcome PassiveProg.outcomeIn Prog.run
  rw [hsz]
  apply runBlocks_sim p hlf
  refine ⟨by simp [Prog.env0], by simp, fun x hx => ?_, ?_⟩
  · simp [Prog.env0, getElem!_def, hx, show x < (passivize p).slots by omega]
  · simp [getElem!_def, show p.slots < (passivize p).slots by omega]; rfl

end SeaBed.Deep
