-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.CertElab
import SeaBed.Deep.CertMulti

/-!
# A proof-producing compiler for loop-free programs

`sea_cert_multi_prog <ns> <term>` (a term of type `Prog`) and
`sea_cert_multi_file <ns> "<prog.generic.mlir>"` (a checked sea program)
take a program whose blocks form a DAG from the entry, with any
terminators, and add, each checked by the kernel:

* for each block `k`, under `<ns>.b<k>`, the chunks of its body as
  `SeaBed.Deep.Cert.Elab.certifyBlock` adds them (`R<c>`, `wf<c>`,
  `c<c>`, `s<c>`); the conclusion of a chunk theorem is
  `BlockIs A H tm o ρ X rhs` (the terminator after the body gives
  `rhs`), its extra hypothesis `ρ.size = slots`, and the arguments of
  its first chunk are the block's live-ins;
* `<ns>.B<k> : CBlock`, `<ns>.L<k>` (the blocks from `k` on),
  `<ns>.A : Prog`, and the lookups `<ns>.D<k> : L0.drop k = B<k> :: …`
  and `<ns>.at<k> : A.blocks[k]? = some B<k>`, one step each;
* `<ns>.bb<k> (o : Oracle) (t : ObjTable) (v… : the block's live-ins) :
  Except Outcome Unit`, the shallow term of the block: its body's
  chunks, then its terminator, where a branch is a call of the target's
  `bb`: `chk k (bb<d> o t v…)` for `br`, `chk k (cond x (bb<d₁> …)
  (bb<d₂> …))` for `condBr`, `chk k (.ok ())` for `halt` and
  `chk k (.error .blocked)` for `unreachable`;
* `<ns>.run<k> : ∀ o σ t v…, Rd σ a (…v…) → … → σ.size = slots →
  RunsFrom A H k σ o t (bb<k> o t v…)`, with `H` the block's rank (the
  number of blocks on its longest path to an end), from
  `Cert.block_run`;
* `<ns>.cert : ∀ o t, (P.denote o t).map (·.1) = bb0 o t`, from
  `Cert.cert_of_entry` and `run0`, where `P` is the user's term for
  `sea_cert_multi_prog` (the kernel checks that `<ns>.A` unfolds to it)
  and `<ns>.A` for `sea_cert_multi_file`, whose `<ns>.A`, its lists and
  blocks unfolded, must be the term of the checked program
  (`SeaBed.Deep.Cert.Check.checkBuilt`, as for `sea_cert_file`), else an
  error.

The blocks are added successors first; the terms of a block take only
its live-ins: the slots its body and terminator read and the live-ins
of its successors that are not their arguments, minus the slots it
writes. A block's arguments are among its live-ins, read from `σ`.

## What the builder checks (and fails on, with a message)

The program must be what a checker accepts and the proof needs: every
block reachable from the entry and no loop; each slot written once in
the program (an argument or a result) and within `slots`; the entry
has no arguments and no live-ins (every slot read is written on every
path before it); each block's results are increasing slots `[lo, hi)`
and its live-ins are outside them; its arguments are increasing slots,
the live-ins of the block that are not arguments are outside their
range; every branch passes as many values as its target has arguments,
each of the argument's type; a `condBr` condition is a `Bool`. The
kernel checks the proof in any case: these checks turn a failure into a
message instead of a kernel error.

Ops: those of `certifyBlock`.
-/

namespace SeaBed.Deep.Cert.Elab

open Lean Meta Elab Command

/-- The successors of a terminator, with the slots passed. -/
def termSuccs : SeaBed.Deep.Term → List (Nat × List Nat)
  | .br d as => [(d, as)]
  | .condBr _ tb ta fb fa => [(tb, ta), (fb, fa)]
  | _ => []

/-- The slots a terminator reads itself. -/
def termReads : SeaBed.Deep.Term → List Nat
  | .br _ as => as
  | .condBr c _ ta _ fa => c :: ta ++ fa
  | _ => []

def obsE (obs : List (Nat × String)) : Expr :=
  mkList (mkApp2 (mkConst ``Prod [l0, l0]) natT (mkConst ``String))
    (obs.map fun (x, l) =>
      mkApp4 (mkConst ``Prod.mk [l0, l0]) natT (mkConst ``String) (mkRawNatLit x) (mkStrLit l))

def kindE : SeaBed.Deep.Kind → Expr
  | .bool => mkConst ``SeaBed.Deep.Kind.bool
  | .bv w => mkApp (mkConst ``SeaBed.Deep.Kind.bv) (mkRawNatLit w)
  | .ptr => mkConst ``SeaBed.Deep.Kind.ptr
  | .mem => mkConst ``SeaBed.Deep.Kind.mem
  -- not reached: the state kinds of a loop, and programs with loops or
  -- `KMem` ops are refused before (`certifyProg`, `effOpE`)
  | .kmem _ | .key => mkConst ``SeaBed.Deep.Kind.mem

def kindsE (ks : List SeaBed.Deep.Kind) : Expr := mkList (mkConst ``SeaBed.Deep.Kind) (ks.map kindE)

/-- The term of a terminator. A `sea.loop` has none (its summary has
no encoding here), nor has a `sea.box.all`: a program with either is
refused before (`certifyProg`), and `termE!` fails on one. `sea.loop.next` and
`sea.loop.exit` are written. -/
def termE : SeaBed.Deep.Term → Except String Expr
  | .br d as => .ok <| mkApp2 (mkConst ``SeaBed.Deep.Term.br) (mkRawNatLit d) (listNat as)
  | .condBr c tb ta fb fa => .ok <| mkApp5 (mkConst ``SeaBed.Deep.Term.condBr) (mkRawNatLit c)
      (mkRawNatLit tb) (listNat ta) (mkRawNatLit fb) (listNat fa)
  | .halt loc => .ok <| mkApp (mkConst ``SeaBed.Deep.Term.halt) (mkStrLit loc)
  | .unreachable loc => .ok <| mkApp (mkConst ``SeaBed.Deep.Term.unreachable) (mkStrLit loc)
  | .loop .. => .error "sea_cert: a sea.loop (certificates cover loop-free programs)"
  | .box .. => .error "sea_cert: a sea.box.all (certificates cover loop-free programs without boxes)"
  | .next as obs loc => .ok <| mkApp3 (mkConst ``SeaBed.Deep.Term.next) (listNat as) (obsE obs)
      (mkStrLit loc)
  | .exit j as loc => .ok <| mkApp3 (mkConst ``SeaBed.Deep.Term.exit) (mkRawNatLit j)
      (listNat as) (mkStrLit loc)

/-- `termE`, failing with its message. -/
def termE! (tm : SeaBed.Deep.Term) : MetaM Expr :=
  match termE tm with
  | .ok e => pure e
  | .error m => throwError m

/-- What the builder knows of a block before it certifies it. -/
structure Plan where
  /-- The slots the body writes are in `[lo, hi)`. -/
  lo : Nat := 0
  hi : Nat := 0
  /-- The arguments are in `[plo, phi)`. -/
  plo : Nat := 0
  phi : Nat := 0
  /-- The live-ins, increasing, with their types. -/
  live : Array (Nat × Ty) := #[]
  /-- The slots the terminator reads, with those it passes on. -/
  endUses : Array Nat := #[]
  rank : Nat := 0
  /-- The terms of the ops and the types of the slots the block reads
and writes (`bodyOps`). -/
  ops : Array Expr := #[]
  tys : Std.HashMap Nat Ty := {}
  deriving Inhabited

def okU : Expr :=
  mkApp3 (mkConst ``Except.ok [l0, l0]) (mkConst ``SeaBed.Outcome) (mkConst ``Unit)
    (mkConst ``Unit.unit)

def errBlocked : Expr :=
  mkApp3 (mkConst ``Except.error [l0, l0]) (mkConst ``SeaBed.Outcome) (mkConst ``Unit)
    (mkConst ``SeaBed.Outcome.blocked)

def rflTrueE : Expr := mkApp2 (mkConst ``Eq.refl [l1]) (mkConst ``Bool) (mkConst ``Bool.true)

def eqNat (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [l1]) natT a b

def sizeE (ρ : Expr) : Expr :=
  mkApp2 (mkConst ``Array.size [l0]) (mkConst ``SeaBed.Deep.Val) ρ

/-- `∀ o t, (prog.denote o t).map (·.1) = bb o t`, the statement of the
certificate for the program term `prog`. -/
def certStmt (prog bb : Expr) : MetaM Expr := do
  withLocalDeclD `o (mkConst ``SeaBed.Oracle) fun o => withLocalDeclD `t tableT fun t => do
    let pT := mkApp2 (mkConst ``Prod [l0, l0]) (mkConst ``Unit) tableT
    let f := mkLambda `x .default pT (mkApp3 (mkConst ``Prod.fst [l0, l0]) (mkConst ``Unit) tableT (.bvar 0))
    let lhs ← mkAppM ``Except.map #[f, mkApp3 (mkConst ``Prog.denote) prog o t]
    mkForallFVars #[o, t] (← mkEq lhs (mkApp2 bb o t))

/-- The analysis of a program: the order of its blocks and their plans. -/
def planProg (p : Prog) : MetaM (Array Nat × Array Plan × Std.HashMap Nat Ty) := do
  let nb := p.blocks.size
  if nb == 0 then throwError "sea_cert: a program without blocks"
  let blk (b : Nat) : CBlock := p.blocks[b]!
  for b in [0:nb] do
    for (d, _) in termSuccs (blk b).term do
      unless d < nb do throwError "sea_cert: block {b} branches to block {d}, which does not exist"
  -- depth-first from the entry: postorder, and no loop
  let mut color : Array Nat := Array.replicate nb 0
  let mut post : Array Nat := #[]
  let mut stack : Array (Nat × List Nat) := #[(0, (termSuccs (blk 0).term).map (·.1))]
  color := color.set! 0 1
  while h : stack.size > 0 do
    let (b, ss) := stack[stack.size - 1]
    match ss with
    | [] =>
      stack := stack.pop
      color := color.set! b 2
      post := post.push b
    | d :: ss =>
      stack := stack.set! (stack.size - 1) (b, ss)
      if color[d]! == 1 then throwError "sea_cert: a loop through block {d} (only loop-free programs are covered)"
      if color[d]! == 0 then
        color := color.set! d 1
        stack := stack.push (d, (termSuccs (blk d).term).map (·.1))
  for b in [0:nb] do
    unless color[b]! == 2 do throwError "sea_cert: block {b} is not reachable from the entry"
  let topo := post.reverse
  unless (blk 0).params.isEmpty do throwError "sea_cert: the entry block has arguments"
  -- each slot written once, within the program's slots
  let mut owner : Std.HashMap Nat Nat := {}
  for b in [0:nb] do
    for q in (blk b).params ++ (blk b).body.filterMap dstOf do
      unless q < p.slots do throwError "sea_cert: block {b} writes slot {q}, out of the program's {p.slots} slots"
      if let some b' := owner[q]? then
        if b' == b then throwError "sea_cert: slot {q} is written twice by block {b}"
        throwError "sea_cert: slot {q} is written by block {b'} and by block {b}"
      owner := owner.insert q b
  -- types, predecessors first
  let mut ty : Std.HashMap Nat Ty := {}
  let mut plans : Array Plan := Array.replicate nb {}
  for b in topo do
    let B := blk b
    let body := B.body.toArray
    let dsts : Std.HashSet Nat := Std.HashSet.ofList (B.body.filterMap dstOf)
    let mut ext : Std.HashMap Nat Ty := {}
    for i in body do
      for a in argsOf i do
        unless dsts.contains a do
          match ty[a]? with
          | some t => ext := ext.insert a t
          | none => throwError "sea_cert: block {b} reads slot {a}, which no block before it writes"
    let (ops, tys, _) ← bodyOps body ext.toArray
    for d in dsts do
      if let some t := tys[d]? then ty := ty.insert d t
    plans := plans.set! b { plans[b]! with ops, tys }
    let tyOf (a : Nat) : MetaM Ty := do
      match ty[a]? with
      | some t => pure t
      | none => throwError "sea_cert: the terminator of block {b} reads slot {a}, which is not written before it"
    if let .condBr c .. := B.term then
      let t ← tyOf c
      unless t == .bool do
        throwError "sea_cert: block {b} branches on slot {c} : {t.text}, where Bool is expected"
    for (d, as) in termSuccs B.term do
      let ps := (blk d).params
      unless ps.length == as.length do
        throwError "sea_cert: block {b} passes {as.length} values to block {d}, which has {ps.length} arguments"
      for (q, a) in ps.zip as do
        let t ← tyOf a
        match ty[q]? with
        | some t' =>
          unless t == t' do
            throwError "sea_cert: block {b} passes slot {a} : {t.text} to argument {q} of block {d} : {t'.text}"
        | none => ty := ty.insert q t
  -- live-ins and ranks, successors first
  for b in post do
    let B := blk b
    let dsts : Std.HashSet Nat := Std.HashSet.ofList (B.body.filterMap dstOf)
    let mut ends : Std.HashSet Nat := Std.HashSet.ofList (termReads B.term)
    let mut rank := 0
    for (d, _) in termSuccs B.term do
      let pd := plans[d]!
      rank := max rank pd.rank
      let ps := (blk d).params
      for (a, _) in pd.live do
        unless ps.contains a do ends := ends.insert a
    let mut live : Std.HashSet Nat := {}
    for a in ends do
      unless dsts.contains a do live := live.insert a
    for i in B.body do
      for a in argsOf i do
        unless dsts.contains a do live := live.insert a
    let liveA := live.toArray.qsort (· < ·)
    let mut liveT : Array (Nat × Ty) := #[]
    for a in liveA do
      let some t := ty[a]? | throwError "sea_cert: block {b} reads slot {a}, which is not written before it"
      liveT := liveT.push (a, t)
    plans := plans.set! b { plans[b]! with live := liveT, endUses := ends.toArray.qsort (· < ·),
                                           rank := rank + 1 }
  unless plans[0]!.live.isEmpty do
    throwError "sea_cert: slots {plans[0]!.live.map (·.1)} are read but not written on every path from the entry"
  -- slot ranges
  for b in [0:nb] do
    let B := blk b
    let ds := B.body.filterMap dstOf
    let mut prev : Option Nat := none
    for d in ds do
      if let some x := prev then
        unless x < d do throwError "sea_cert: block {b} writes slot {d} after slot {x} (results must be increasing)"
      prev := some d
    let (lo, hi) := match ds.head?, ds.getLast? with
      | some l, some h => (l, h + 1)
      | _, _ => (0, 0)
    for (a, _) in plans[b]!.live do
      unless a < lo || hi ≤ a do
        throwError "sea_cert: block {b} reads slot {a} from before it, inside the slots [{lo}, {hi}) it writes"
    let ps := B.params
    let mut prevp : Option Nat := none
    for q in ps do
      if let some x := prevp then
        unless x < q do throwError "sea_cert: block {b} has argument {q} after {x} (arguments must be increasing)"
      prevp := some q
    let (plo, phi) := match ps.head?, ps.getLast? with
      | some l, some h => (l, h + 1)
      | _, _ => (0, 0)
    for (a, _) in plans[b]!.live do
      unless ps.contains a || a < plo || phi ≤ a do
        throwError "sea_cert: block {b} reads slot {a} from before it, inside the range [{plo}, {phi}) of its arguments"
    plans := plans.set! b { plans[b]! with lo, hi, plo, phi }
  return (topo, plans, ty)

/-- What the per-block constructions share. -/
structure Ctx where
  ns : Name
  prog : Prog
  plans : Array Plan
  A : Expr
  slotsE : Expr

namespace Ctx
def blk (cx : Ctx) (b : Nat) : CBlock := cx.prog.blocks[b]!
def bns (cx : Ctx) (b : Nat) : Name := cx.ns ++ Name.mkSimple s!"b{b}"
def nameB (cx : Ctx) (b : Nat) : Name := cx.ns ++ Name.mkSimple s!"B{b}"
def nameL (cx : Ctx) (b : Nat) : Name := cx.ns ++ Name.mkSimple s!"L{b}"
def nameD (cx : Ctx) (b : Nat) : Name := cx.ns ++ Name.mkSimple s!"D{b}"
def nameAt (cx : Ctx) (b : Nat) : Name := cx.ns ++ Name.mkSimple s!"at{b}"
def nameBB (cx : Ctx) (b : Nat) : Name := cx.ns ++ Name.mkSimple s!"bb{b}"
def nameRun (cx : Ctx) (b : Nat) : Name := cx.ns ++ Name.mkSimple s!"run{b}"
def R0 (cx : Ctx) (b : Nat) : Expr := mkConst (cx.bns b ++ `R0)
def bbE (cx : Ctx) (d : Nat) (o t : Expr) (vs : Array Expr) : Expr :=
  mkAppN (mkConst (cx.nameBB d)) (#[o, t] ++ vs)
end Ctx

/-- One edge of a terminator at the end of a block of fuel bound `H`,
to block `d` with the values of the slots `as`: the target's theorem on
the entered environment, and its term. -/
def edgeProof (cx : Ctx) (H d : Nat) (as : List Nat) : B (Expr × Expr) := do
  let s ← get
  let pd := cx.plans[d]!
  let D := cx.blk d
  let ps := D.params
  let hρ := s.es[0]!
  let A := cx.A
  let σ' := mkApp4 (mkConst ``Prog.enter) A (mkRawNatLit d) (listNat as) s.ρ
  let psA := ps.toArray; let asA := as.toArray
  -- the suffixes of the arguments and of the values passed
  let mut psT : Array Expr := #[listNat []]
  let mut asT : Array Expr := #[listNat []]
  for j in [0:psA.size] do
    let i := psA.size - 1 - j
    psT := psT.push (mkApp3 (mkConst ``List.cons [l0]) natT (mkRawNatLit psA[i]!) psT.back!)
    asT := asT.push (mkApp3 (mkConst ``List.cons [l0]) natT (mkRawNatLit asA[i]!) asT.back!)
  psT := psT.reverse; asT := asT.reverse
  -- `ParWF phi ps as plo`, from the last argument
  let phiE := mkRawNatLit pd.phi
  let mut bnd : Array Nat := #[pd.plo]
  for q in psA do bnd := bnd.push (q + 1)
  let mut hw ← app ``ParWF.nil [(`hi, phiE), (`b, mkRawNatLit bnd[psA.size]!)]
  for j in [0:psA.size] do
    let i := psA.size - 1 - j
    hw ← app ``ParWF.cons [(`hi, phiE), (`b, mkRawNatLit bnd[i]!), (`q, mkRawNatLit psA[i]!),
      (`a, mkRawNatLit asA[i]!), (`ps, psT[i + 1]!), (`as, asT[i + 1]!), (`h1, rflTrueE),
      (`h2, rflTrueE), (`h, hw)]
  let enterP ← app ``enter_spec [(`p, A), (`d, mkRawNatLit d), (`lo, mkRawNatLit pd.plo),
    (`hi, phiE), (`s, cx.slotsE), (`ps, psT[0]!), (`obs, obsE D.observe), (`body, cx.R0 d),
    (`tm, ← termE! D.term), (`as, asT[0]!), (`ρ, s.ρ), (`hd, mkConst (cx.nameAt d)), (`hwf, hw),
    (`hhi, rflTrueE), (`hsz, hρ)]
  let e ← addPrf (mkAppN (mkConst ``Entered) #[mkRawNatLit pd.plo, phiE, s.ρ, σ', psT[0]!, asT[0]!])
    enterP
  let hfr := Expr.proj ``Entered 0 e
  let hsz' := mkApp6 (mkConst ``Eq.trans [l1]) natT (sizeE σ') (sizeE s.ρ) cx.slotsE
    (.proj ``Entered 2 e) hρ
  -- the facts of the arguments, one `ParSat` step each
  let mut parFact : Std.HashMap Nat (Expr × Expr) := {}
  let mut hs := Expr.proj ``Entered 1 e
  let liveD : Std.HashSet Nat := pd.live.foldl (fun acc (a, _) => acc.insert a) {}
  for i in [0:psA.size] do
    let si ← operand asA[i]!
    let q := psA[i]!
    if liveD.contains q then
      let rd ← app ``ParSat.rd [(`ρ, s.ρ), (`σ', σ'), (`q, mkRawNatLit q), (`a, mkRawNatLit asA[i]!),
        (`ps, psT[i + 1]!), (`as, asT[i + 1]!), (`w, wrap si.ty si.val), (`h, hs), (`ha, si.rd)]
      parFact := parFact.insert q (si.val, rd)
    if i + 1 < psA.size then
      -- a `have` per step: each fact is then O(1) terms, not a chain
      hs ← addPrf (mkAppN (mkConst ``ParSat) #[s.ρ, σ', psT[i + 1]!, asT[i + 1]!])
        (← app ``ParSat.tail [(`ρ, s.ρ), (`σ', σ'), (`q, mkRawNatLit q), (`a, mkRawNatLit asA[i]!),
          (`ps, psT[i + 1]!), (`as, asT[i + 1]!), (`h, hs)])
  let mut vals : Array Expr := #[]
  let mut rds : Array Expr := #[]
  for (a, ty) in pd.live do
    match parFact[a]? with
    | some (v, rd) => vals := vals.push v; rds := rds.push rd
    | none =>
      let si ← operand a
      unless si.ty == ty do throwError "sea_cert: slot {a} : {si.ty.text} where {ty.text} is expected"
      vals := vals.push si.val
      rds := rds.push (← app ``Rd.frame [(`lo, mkRawNatLit pd.plo), (`hi, phiE), (`ρ, σ'),
        (`σ, s.ρ), (`hfr, hfr), (`a, mkRawNatLit a), (`w, wrap ty si.val), (`hx, rflTrueE),
        (`h, si.rd)])
  let rhs := cx.bbE d s.o s.tcur vals
  let mut r := mkAppN (mkConst (cx.nameRun d)) (#[s.o, σ', s.tcur] ++ vals ++ rds ++ #[hsz'])
  if pd.rank < H then
    r ← app ``RunsFrom.mono [(`p, A), (`H, mkRawNatLit pd.rank), (`H', mkRawNatLit H),
      (`b, mkRawNatLit d), (`σ, σ'), (`o, s.o), (`t, s.tcur), (`r, rhs), (`hle, rflTrueE), (`h, r)]
  return (r, rhs)

/-- The terminator of block `b`, at the end of its last chunk. -/
def finishBlock (cx : Ctx) (b : Nat) : B (Expr × Expr) := do
  let s ← get
  let H := cx.plans[b]!.rank - 1
  let base := [(`p, cx.A), (`H, mkRawNatLit H), (`o, s.o), (`ρ, s.ρ), (`X, s.X), (`t, s.tcur),
    (`k, s.kcur), (`st, s.st)]
  match (cx.blk b).term with
  | .halt loc =>
    return (← app ``Blk.halt (base ++ [(`loc, mkStrLit loc)]), chkE s.kcur okU)
  | .unreachable loc =>
    return (← app ``Blk.unreachable (base ++ [(`loc, mkStrLit loc)]), chkE s.kcur errBlocked)
  | .br d as =>
    let (r, rhs) ← edgeProof cx H d as
    return (← app ``Blk.br (base ++ [(`d, mkRawNatLit d), (`args, listNat as), (`r, rhs),
      (`hd, r)]), chkE s.kcur rhs)
  | .condBr c tb ta fb fa =>
    let sc ← expect c .bool
    let (r₁, e₁) ← edgeProof cx H tb ta
    let (r₂, e₂) ← edgeProof cx H fb fa
    let p ← app ``Blk.condBr (base ++ [(`c, mkRawNatLit c), (`tb, mkRawNatLit tb),
      (`fb, mkRawNatLit fb), (`ta, listNat ta), (`fa, listNat fa), (`x, sc.val),
      (`r₁, e₁), (`r₂, e₂), (`hc, sc.rd), (`ht, r₁), (`hf, r₂)])
    return (p, chkE s.kcur (mkApp4 (mkConst ``cond [l1]) excT sc.val e₁ e₂))
  | .loop .. | .next .. | .exit .. =>
    throwError "sea_cert: a sea.loop (certificates cover loop-free programs)"
  | .box .. =>
    throwError "sea_cert: a sea.box.all (certificates cover loop-free programs without boxes)"

/-- The spec of block `b` for `certifyBlock`. -/
def blockSpec (cx : Ctx) (b : Nat) : MetaM Spec := do
  let pl := cx.plans[b]!
  let HE := mkRawNatLit (pl.rank - 1)
  let tmE ← termE! (cx.blk b).term
  return {
    goal := fun o ρ X rhs => mkAppN (mkConst ``BlockIs) #[cx.A, HE, tmE, o, ρ, X, rhs]
    extras := #[(`hs, fun _ ρ _ => eqNat (sizeE ρ) cx.slotsE)]
    endUses := pl.endUses
    liveIn := pl.live
    finish := finishBlock cx b }

/-- `bb<b>` (type and value) and `run<b>` (statement and proof), from
the block's chunks `bc`. -/
def blockTop (cx : Ctx) (b : Nat) (bc : BlockCert) : MetaM (Expr × Expr × Expr × Expr) := do
  let pl := cx.plans[b]!
  let Bk := cx.blk b
  let oracleT := mkConst ``SeaBed.Oracle
  let envT := mkConst ``SeaBed.Deep.Env
  let xT := mkApp2 (mkConst ``Prod [l0, l0]) tableT excT
  let liveBs : Array (Name × (Array Expr → MetaM Expr)) :=
    pl.live.map fun x => (Name.mkSimple s!"v{x.1}", fun _ => pure (tyExpr x.2))
  let (bbT, bbV) ← withLocalDeclsD (#[(`o, fun _ => pure oracleT), (`t, fun _ => pure tableT)] ++ liveBs)
    fun xs => do
      let body := mkAppN (mkConst bc.c0) (#[xs[0]!, xs[1]!, okU] ++ xs.extract 2 xs.size)
      return (← mkForallFVars xs excT, ← mkLambdaFVars xs body)
  withLocalDeclD `o oracleT fun o => withLocalDeclD `σ envT fun σ => withLocalDeclD `t tableT fun t =>
  withLocalDeclsD liveBs fun vs => do
    let hBs : Array (Name × (Array Expr → MetaM Expr)) := (pl.live.zip vs).map fun x =>
      (Name.mkSimple s!"h{x.1.1}", fun _ => pure (mkApp3 (mkConst ``Rd) σ (mkRawNatLit x.1.1) (wrap x.1.2 x.2)))
    withLocalDeclsD hBs fun hs => withLocalDeclD `hsz (eqNat (sizeE σ) cx.slotsE) fun hsz => do
      let r := cx.bbE b o t vs
      let ty := mkAppN (mkConst ``RunsFrom) #[cx.A, mkRawNatLit pl.rank, mkRawNatLit b, σ, o, t, r]
      let loE := mkRawNatLit pl.lo; let hiE := mkRawNatLit pl.hi
      let inner ← withLocalDeclD `ρ envT fun ρ => withLocalDeclD `X xT fun X =>
        withLocalDeclD `hfr (mkApp4 (mkConst ``Frame) loE hiE ρ σ) fun hfr =>
        withLocalDeclD `hρ (eqNat (sizeE ρ) cx.slotsE) fun hρ =>
        withLocalDeclD `st (mkAppN (mkConst ``St) #[o, ρ, X, bc.body, t, okU]) fun st => do
          let facts ← ((pl.live.zip (vs.zip hs)).mapM fun ((a, ty), (v, h)) =>
            app ``Rd.frame [(`lo, loE), (`hi, hiE), (`ρ, ρ), (`σ, σ), (`hfr, hfr),
              (`a, mkRawNatLit a), (`w, wrap ty v), (`hx, rflTrueE), (`h, h)] : B _).run' {}
          mkLambdaFVars #[ρ, X, hfr, hρ, st]
            (mkAppN (mkConst bc.s0) (#[o, ρ, X, t, okU] ++ vs ++ facts ++ #[hρ, st]))
      let v ← (app ``block_run [(`p, cx.A), (`b, mkRawNatLit b), (`lo, loE), (`hi, hiE),
        (`H, mkRawNatLit (pl.rank - 1)), (`s, cx.slotsE), (`ps, listNat Bk.params),
        (`obs, obsE Bk.observe), (`body, bc.body), (`tm, ← termE! Bk.term), (`σ, σ), (`o, o),
        (`t, t), (`r, r), (`hb, mkConst (cx.nameAt b)), (`hwf, bc.wf), (`hhi, rflTrueE),
        (`hsz, hsz), (`h, inner)] : B _).run' {}
      let all := #[o, σ, t] ++ vs ++ hs ++ #[hsz]
      return (bbT, bbV, ← mkForallFVars all ty, ← mkLambdaFVars all v)

/-- Certify a loop-free program. The statement is about `userTerm`
when there is one (the kernel then checks that `<ns>.A` unfolds to it),
else about `<ns>.A`. -/
def certifyProg (ns : Name) (p : Prog) (userTerm : Option Expr := none) : CommandElabM Unit := do
  if p.blocks.any (·.term matches .loop ..) then
    throwError "sea_cert: the program has a sea.loop; certificates cover loop-free programs"
  if p.blocks.any (!·.loopFree) then
    throwError "sea_cert: the program has a sea.box.all; certificates cover programs whose run does not depend on the loop fuel"
  if p.blocks.any (·.body.any fun | .eff _ op _ _ _ => op.ownCtx | _ => false) then
    throwError "sea_cert: the program has a site with a ctx attribute; certificates cover sites read at the run's context"
  let K := max 1 (sea_cert.chunk.get (← getOptions))
  let stats ← liftTermElabM <| withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) do
    let tStart ← IO.monoMsNow
    let (topo, plans, _) ← planProg p
    let nb := p.blocks.size
    let A := mkConst (ns ++ `A)
    let cx : Ctx := { ns, prog := p, plans, A, slotsE := mkRawNatLit p.slots }
    let instrT := mkConst ``SeaBed.Deep.Instr
    let listT := mkApp (mkConst ``List [l0]) instrT
    let cblockT := mkConst ``SeaBed.Deep.CBlock
    let listBT := mkApp (mkConst ``List [l0]) cblockT
    let mut topMs := 0
    -- the lists of the bodies, named as `certifyBlock` names them
    for b in [0:nb] do
      let ops := plans[b]!.ops
      let n := ops.size
      let m := max 1 ((n + K - 1) / K)
      for cj in [0:m] do
        let c := m - 1 - cj
        let mut tl := if c + 1 < m then mkConst (cx.bns b ++ Name.mkSimple s!"R{c + 1}")
          else mkApp (mkConst ``List.nil [l0]) instrT
        let hiOp := min n (c * K + K)
        for j in [0:hiOp - c * K] do
          tl := mkApp3 (mkConst ``List.cons [l0]) instrT ops[hiOp - 1 - j]! tl
        topMs := topMs + (← timeDecl (mkDef (← getEnv) (cx.bns b ++ Name.mkSimple s!"R{c}") listT tl
          (isAbbrev := true)))
    -- the blocks, the program, the lookups
    for b in [0:nb] do
      let Bk := cx.blk b
      let v := mkApp4 (mkConst ``SeaBed.Deep.CBlock.mk) (listNat Bk.params) (obsE Bk.observe)
        (cx.R0 b) (← termE! Bk.term)
      topMs := topMs + (← timeDecl (mkDef (← getEnv) (cx.nameB b) cblockT v (isAbbrev := true)))
    let Lc (b : Nat) : Expr :=
      if b < nb then mkConst (cx.nameL b) else mkApp (mkConst ``List.nil [l0]) cblockT
    for bj in [0:nb] do
      let b := nb - 1 - bj
      let v := mkApp3 (mkConst ``List.cons [l0]) cblockT (mkConst (cx.nameB b)) (Lc (b + 1))
      topMs := topMs + (← timeDecl (mkDef (← getEnv) (cx.nameL b) listBT v (isAbbrev := true)))
    let progV := mkApp2 (mkConst ``SeaBed.Deep.Prog.mk) cx.slotsE
      (mkApp2 (mkConst ``List.toArray [l0]) cblockT (Lc 0))
    topMs := topMs + (← timeDecl (mkDef (← getEnv) (ns ++ `A) (mkConst ``Prog) progV))
    for b in [0:nb] do
      let dropT := mkApp3 (mkConst ``Eq [l1]) listBT
        (mkApp3 (mkConst ``List.drop [l0]) cblockT (mkRawNatLit b) (Lc 0))
        (mkApp3 (mkConst ``List.cons [l0]) cblockT (mkConst (cx.nameB b)) (Lc (b + 1)))
      let v := if b == 0 then mkApp2 (mkConst ``Eq.refl [l1]) listBT (Lc 0)
        else mkAppN (mkConst ``drop_next [l0]) #[cblockT, Lc 0, Lc b, mkConst (cx.nameB (b - 1)),
          mkRawNatLit (b - 1), mkConst (cx.nameD (b - 1))]
      topMs := topMs + (← timeDecl (mkThm (cx.nameD b) dropT v))
      let atV := mkAppN (mkConst ``get_of_drop) #[cx.slotsE, Lc 0, Lc (b + 1), mkConst (cx.nameB b),
        mkRawNatLit b, mkConst (cx.nameD b)]
      -- stated about `A`
      let atT := (← inferType atV).replace fun e => if e == progV then some A else none
      topMs := topMs + (← timeDecl (mkThm (cx.nameAt b) atT atV))
    let mut stats : Stats := { buildMs := (← IO.monoMsNow) - tStart - topMs }
    -- the blocks, successors first
    for b in topo.reverse do
      let pl := plans[b]!
      let (bc, st') ← certifyBlock (cx.bns b) (cx.blk b).body.toArray pl.lo pl.hi (← blockSpec cx b)
        K stats (listsAdded := true)
        (pre := some (pl.ops, pl.live.foldl (fun m (a, t) => m.insert a t) pl.tys))
      let tB ← IO.monoMsNow
      let (bbT, bbV, runT, runV) ← blockTop cx b bc
      let tK ← IO.monoMsNow
      let bbMs ← timeDecl (mkDef (← getEnv) (cx.nameBB b) bbT bbV)
      let runMs ← timeDecl (mkThm (cx.nameRun b) runT runV)
      stats := { st' with buildMs := st'.buildMs + (tK - tB) }
      topMs := topMs + bbMs + runMs
    -- the program's theorem
    let tB ← IO.monoMsNow
    let bb0 := mkConst (cx.nameBB 0)
    let certT ← certStmt (userTerm.getD A) bb0
    let certV ← withLocalDeclD `o (mkConst ``SeaBed.Oracle) fun o => withLocalDeclD `t tableT fun t => do
      let env0 := mkApp (mkConst ``Prog.env0) A
      let h := mkAppN (mkConst (cx.nameRun 0)) #[o, env0, t, mkApp (mkConst ``env0_size) A]
      let v ← (app ``cert_of_entry [(`p, A), (`H, mkRawNatLit plans[0]!.rank), (`o, o), (`t, t),
        (`r, mkApp2 bb0 o t), (`hH, rflTrueE), (`h, h)] : B _).run' {}
      mkLambdaFVars #[o, t] v
    let tK ← IO.monoMsNow
    let certMs ← timeDecl (mkThm (ns ++ `cert) certT (mkApp2 (mkConst ``id [l0]) certT certV))
    pure { stats with buildMs := stats.buildMs + (tK - tB), topMs := stats.topMs + topMs + certMs }
  if sea_cert.stats.get (← getOptions) then
    logInfo m!"sea_cert {ns}: {p.blocks.size} blocks, {stats.ops} ops in {stats.chunks} chunks, {stats.vals} lets ({stats.checks} checks), {stats.haves} proof steps, at most {stats.maxLive} values and {stats.maxFacts} facts into a chunk; build {stats.buildMs} ms; kernel: lists {stats.listMs} ms, wf {stats.wfMs} ms, defs {stats.defMs} ms, theorems {stats.thmMs} ms, blocks and top {stats.topMs} ms"

/-! ## Commands -/

syntax (name := seaCertMultiFile) "sea_cert_multi_file " ident str : command
syntax (name := seaCertMultiProg) "sea_cert_multi_prog " ident term : command

@[command_elab seaCertMultiFile] def elabMultiFile : CommandElab := fun stx => do
  let some path := stx[2].isStrLit? | throwUnsupportedSyntax
  let resolved ← Check.resolveFixturePath path
  let text ← IO.FS.readFile resolved
  match parsePrograms text with
  | .error e => throwError "sea_cert: parse error {e}"
  | .ok ps =>
    let some prog := ps[0]? | throwError "sea_cert: no sea.program"
    let r := checkProgram prog
    let some core := r.prog | throwError "sea_cert: unsupported {r.problems.toList.eraseDups}"
    certifyProg stx[1].getId core
    Check.checkBuilt stx[1].getId core

/-- `sea_cert_multi_prog <ns> <p>`: the program is the term `p : Prog`;
it is evaluated by the compiler to drive the builder, and `<ns>.cert` is
stated about `p` itself; the kernel checks that `<ns>.A` unfolds to it. -/
@[command_elab seaCertMultiProg] unsafe def elabMultiProg : CommandElab := fun stx => do
  let (e, p) ← liftTermElabM do
    let e ← Term.elabTermEnsuringType stx[2] (mkConst ``Prog)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    return (e, ← evalExpr Prog (mkConst ``Prog) e)
  certifyProg stx[1].getId p (some e)

end SeaBed.Deep.Cert.Elab
