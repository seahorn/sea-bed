-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Lean
import SeaBed.Deep.Parse
import SeaBed.Deep.Check
import SeaBed.Deep.CertCheck
import SeaBed.Deep.CertMulti
import SeaBed.Sym.Deep

/-!
# `sea_deep_file` and `sea_deep_text`: fast loader for deep-embedding programs

Parses and type-checks a `.generic.mlir` program (including `sea.loop` regions)
without emitting passive certificates or compiling definitions, and generates:

* `<ns>.B<b> : CBlock` for each block `b`
* `<ns>.L<b> : List CBlock` suffix chain
* `<ns>.A : Prog`
* `<ns>.D<b> : L0.drop b = B<b> :: L<b+1>` (linear theorem chain via `Cert.drop_next`)
* `<ns>.at<b> : (<ns>.A).blocks[b]? = some (<ns>.B<b>)` (O(1) proof via `Cert.get_of_drop`)
* `<ns>.blocks_size : (<ns>.A).blocks.size = N`
* `<ns>.slots_eq : (<ns>.A).slots = S`
* `<ns>.At<b> : (<o> : Oracle) (t : ObjTable) (<live-ins>) (Q := ...) : Prop` — reducible
  live-in block adapter (emitted for reachable non-entry join blocks and any explicitly
  requested `adapters [b1, ...]` cutpoints) hiding loop/block fuel, `EnvSize`, and `Rd` witnesses.

And checks `<ns>.A` against the checked core `Prog` using `Cert.Check.checkBuilt` on the
loop-free certificate subset plus `checkDeepBuilt` on the full deep-embedding fragment.

**Note on incremental builds (`sea_deep_file`):** Lean/Lake only tracks external `.mlir`
files for incremental rebuilds when declared as `[[input_file]]` targets in `lakefile.toml`
with `needs = [...]` on the consuming library target (or when using inline `sea_deep_text`).
-/

namespace SeaBed.Sym.DeepLoad

open Lean Meta Elab Command
open SeaBed.Deep

private def u0 : Level := .zero
private def natT : Expr := mkConst ``Nat
private def nat (n : Nat) : Expr := mkRawNatLit n

private def boolE : Bool → Expr
  | true => mkConst ``Bool.true
  | false => mkConst ``Bool.false

private def listE (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun a acc => mkApp3 (mkConst ``List.cons [u0]) ty a acc)
    (mkApp (mkConst ``List.nil [u0]) ty)

private def listNatE (xs : List Nat) : Expr := listE natT (xs.toArray.map nat)

private def kindE : Kind → Except String Expr
  | .bool => .ok (mkConst ``Kind.bool)
  | .bv w => .ok (mkApp (mkConst ``Kind.bv) (nat w))
  | .ptr => .ok (mkConst ``Kind.ptr)
  | .mem => .ok (mkConst ``Kind.mem)
  | .kmem f =>
    let fE := mkApp4 (mkConst ``MemForm.mk) (boolE f.keyIdx) (nat f.cell)
      (boolE f.keyed) (boolE f.shadow)
    .ok (mkApp (mkConst ``Kind.kmem) fE)
  | .key => .ok (mkConst ``Kind.key)

private def obsListE (obs : List (Nat × String)) : Expr :=
  let pairT := mkApp2 (mkConst ``Prod [u0, u0]) natT (mkConst ``String)
  let es := obs.toArray.map fun (x, l) =>
    mkApp4 (mkConst ``Prod.mk [u0, u0]) natT (mkConst ``String) (nat x) (mkStrLit l)
  listE pairT es

private def sumRegionE (r : SumRegion) : Except String Expr := do
  let body ← r.body.toArray.mapM Cert.Check.instrE'
  return mkApp4 (mkConst ``SumRegion.mk) (nat r.slots) (listNatE r.params)
    (listE (mkConst ``Instr) body) (nat r.result)

private def loopSumE (s : LoopSum) : Except String Expr := do
  let inv ← sumRegionE s.inv
  let srT := mkConst ``SumRegion
  let optT := mkApp (mkConst ``Option [u0]) srT
  let posts ← s.posts.toArray.mapM fun
    | none => pure (mkApp (mkConst ``Option.none [u0]) srT)
    | some r => return mkApp2 (mkConst ``Option.some [u0]) srT (← sumRegionE r)
  return mkApp2 (mkConst ``LoopSum.mk) inv (listE optT posts)

private def termE : SeaBed.Deep.Term → Except String Expr
  | .br d as => return mkApp2 (mkConst ``Term.br) (nat d) (listNatE as)
  | .condBr c t ta f fa =>
    return mkApp5 (mkConst ``Term.condBr) (nat c) (nat t) (listNatE ta) (nat f) (listNatE fa)
  | .halt loc => return mkApp (mkConst ``Term.halt) (mkStrLit loc)
  | .unreachable loc => return mkApp (mkConst ``Term.unreachable) (mkStrLit loc)
  | .loop iter ins state inK exitK head exits obs summary => do
    let kindT := mkConst ``Kind
    let listKindT := mkApp (mkConst ``List [u0]) kindT
    let stateE := listE kindT (← state.toArray.mapM kindE)
    let inKE := listE kindT (← inK.toArray.mapM kindE)
    let exitKE := listE listKindT (← exitK.toArray.mapM fun ks =>
      return listE kindT (← ks.toArray.mapM kindE))
    let lsT := mkConst ``LoopSum
    let sumE ← match summary with
      | none => pure (mkApp (mkConst ``Option.none [u0]) lsT)
      | some s => return mkApp2 (mkConst ``Option.some [u0]) lsT (← loopSumE s)
    return mkAppN (mkConst ``Term.loop) #[
      listNatE iter, listNatE ins, stateE, inKE, exitKE,
      nat head, listNatE exits, obsListE obs, sumE]
  | .next args obs loc =>
    return mkApp3 (mkConst ``Term.next) (listNatE args) (obsListE obs) (mkStrLit loc)
  | .exit j args loc =>
    return mkApp3 (mkConst ``Term.exit) (nat j) (listNatE args) (mkStrLit loc)
  | .box .. => throw "sea_deep: sea.box.all is not supported yet"

private def blockE (b : CBlock) : Except String Expr := do
  let body ← b.body.toArray.mapM Cert.Check.instrE'
  return mkApp4 (mkConst ``CBlock.mk) (listNatE b.params) (obsListE b.observe)
    (listE (mkConst ``Instr) body) (← termE b.term)

private def addDef (env : Environment) (name : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl {
    name, levelParams := [], type, value,
    hints := .regular (getMaxHeight env value + 1), safety := .safe }

private def addThm (name : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type, value }

def loadProg (ns : Name) (p : Prog) (extraAdapters : List Nat := []) : CommandElabM Unit := do
  let cblockT := mkConst ``CBlock
  let listCBlockT := mkApp (mkConst ``List [u0]) cblockT
  let nb := p.blocks.size
  -- 1. Emit B<b> : CBlock
  for b in [0:nb] do
    let blk ← match blockE p.blocks[b]! with
      | .ok e => pure e
      | .error msg => throwError "sea_deep: block {b}: {msg}"
    addDef (← getEnv) (ns ++ Name.mkSimple s!"B{b}") cblockT blk
  -- 2. Emit L<b> : List CBlock suffix chain
  addDef (← getEnv) (ns ++ Name.mkSimple s!"L{nb}") listCBlockT
    (mkApp (mkConst ``List.nil [u0]) cblockT)
  for k in [0:nb] do
    let b := nb - 1 - k
    let bC := mkConst (ns ++ Name.mkSimple s!"B{b}")
    let tailC := mkConst (ns ++ Name.mkSimple s!"L{b + 1}")
    let cons := mkApp3 (mkConst ``List.cons [u0]) cblockT bC tailC
    addDef (← getEnv) (ns ++ Name.mkSimple s!"L{b}") listCBlockT cons
  -- 3. Emit A : Prog
  let L0 := mkConst (ns ++ Name.mkSimple "L0")
  let progV := mkApp2 (mkConst ``Prog.mk) (nat p.slots)
    (mkApp2 (mkConst ``List.toArray [u0]) cblockT L0)
  let AName := ns ++ `A
  addDef (← getEnv) AName (mkConst ``Prog) progV
  let A := mkConst AName
  -- 4. Emit D<b> and at<b> : A.blocks[b]? = some B<b> via linear drop_next + get_of_drop
  let blocksE := mkApp (mkConst ``Prog.blocks) A
  if nb > 0 then
    let l1 : Level := .succ .zero
    for b in [0:nb] do
      let Bb := mkConst (ns ++ Name.mkSimple s!"B{b}")
      let Lb1 := mkConst (ns ++ Name.mkSimple s!"L{b + 1}")
      let dropT := mkApp3 (mkConst ``Eq [l1]) listCBlockT
        (mkApp3 (mkConst ``List.drop [u0]) cblockT (nat b) L0)
        (mkApp3 (mkConst ``List.cons [u0]) cblockT Bb Lb1)
      let dVal :=
        if b == 0 then
          mkApp2 (mkConst ``Eq.refl [l1]) listCBlockT L0
        else
          mkAppN (mkConst ``SeaBed.Deep.Cert.drop_next [u0])
            #[cblockT, L0, mkConst (ns ++ Name.mkSimple s!"L{b}"),
              mkConst (ns ++ Name.mkSimple s!"B{b - 1}"), nat (b - 1),
              mkConst (ns ++ Name.mkSimple s!"D{b - 1}")]
      let dName := ns ++ Name.mkSimple s!"D{b}"
      addThm dName dropT dVal
      let atType ← liftTermElabM do
        let bLit := nat b
        let idx ← mkAppM ``getElem? #[blocksE, bLit]
        let rhs := mkApp2 (mkConst ``Option.some [u0]) cblockT Bb
        mkEq idx rhs
      let atVal := mkAppN (mkConst ``SeaBed.Deep.Cert.get_of_drop)
        #[nat p.slots, L0, Lb1, Bb, nat b, mkConst dName]
      addThm (ns ++ Name.mkSimple s!"at{b}") atType atVal
  -- 5. Emit blocks_size : A.blocks.size = nb and slots_eq : A.slots = p.slots
  let blocksSizeT ← liftTermElabM do
    mkEq (mkApp2 (mkConst ``Array.size [u0]) cblockT blocksE) (nat nb)
  addThm (ns ++ `blocks_size) blocksSizeT (← liftTermElabM <| mkEqRefl (nat nb))
  let slotsEqT ← liftTermElabM do
    mkEq (mkApp (mkConst ``Prog.slots) A) (nat p.slots)
  addThm (ns ++ `slots_eq) slotsEqT (← liftTermElabM <| mkEqRefl (nat p.slots))
  -- 6. Kernel-independent structure check of <ns>.A against checked core `Prog`
  checkDeepBuilt ns p
  -- 7. Emit reducible live-in block adapters `<ns>.At<b>` for join / requested top-level blocks
  emitBlockAdapters ns p extraAdapters

where
  pureDstKind : PureOp → Option Kind
    | .const v => match v with
      | .bool _ => some .bool
      | .bv w _ => some (.bv w)
      | .ptr _ => some .ptr
      | .mem _ => some .mem
      | .kmem _ _ => none
      | .key _ => some .key
      | .poison => none
    | .bin _ w | .zext _ w | .sext _ w | .trunc _ w | .bswap w
    | .fshl w | .fshr w | .ctpop w | .extract _ _ w => some (.bv w)
    | .concat w1 w2 => some (.bv (w1 + w2))
    | .boolBin _ | .ovf .. | .icmp .. | .boolCmp _ | .truncBool _
    | .ctpopBool | .extractBool .. | .ptrEq | .ptrNe | .isModified => some .bool
    | .select k => some k
    | .ptrNull | .ptrAdd | .ptrBase | .ptrIndex .. => some .ptr
    | .resetModified | .memConst => some .mem
    | .kmemConst f => some (.kmem f)
    | .shadowKey => some .key
    | .bitcast w => some (.bv w)

  effDstKind : EffOp → Option Kind
    | .nondet w _ | .nondetAt _ w _ => some (.bv w)
    | .nondetBool _ | .nondetBoolAt .. | .ptrCmp _ | .ptrDeref => some .bool
    | .ptrNondet _ | .alloca _ | .malloc _ | .global .. | .funcAddr _
    | .loadPtr | .ptrFromInt => some .ptr
    | .ptrToInt => some (.bv 64)
    | .memNondet _ | .memNondetAt .. | .store .. | .storePtr _
    | .memset _ | .memmove _ | .memhavoc .. | .memhavocAt ..
    | .memFill .. | .boxSet .. => some .mem
    | .load n => some (.bv (8 * n))
    | .kmemNondet f .. | .kstore f _ | .kmemset f | .kmemmove f
    | .kmemhavoc f .. | .kmemFill f _ | .kboxSet f .. => some (.kmem f)
    | .kload f n => some (.bv (n * f.cell))
    | .fillOver none _ => some .mem
    | .fillOver (some f) _ => some (.kmem f)
    | .assume | .check _ => none
    | .fp _ op => some op.resultKind

  inferSlotKinds (p : Prog) : Std.HashMap Nat Kind := Id.run do
    let mut kinds : Std.HashMap Nat Kind := {}
    let mut changed := true
    while changed do
      changed := false
      let setK (ks : Std.HashMap Nat Kind) (s : Nat) (k : Kind) :=
        if ks.contains s then (ks, false) else (ks.insert s k, true)
      for blk in p.blocks do
        for instr in blk.body do
          match instr with
          | .pure dst op _ _ _ =>
            if let some k := pureDstKind op then
              let (ks', c) := setK kinds dst k
              kinds := ks'; if c then changed := true
          | .eff (some dst) op _ _ _ =>
            if let some k := effDstKind op then
              let (ks', c) := setK kinds dst k
              kinds := ks'; if c then changed := true
          | _ => pure ()
        let propEdge (ks : Std.HashMap Nat Kind) (d : Nat) (as : List Nat) :
            Std.HashMap Nat Kind × Bool := Id.run do
          let mut cur := ks
          let mut ch := false
          if h : d < p.blocks.size then
            for (q, a) in (p.blocks[d]).params.zip as do
              if !cur.contains q then
                if let some k := cur[a]? then
                  cur := cur.insert q k
                  ch := true
          return (cur, ch)
        match blk.term with
        | .br d as =>
          let (ks', c) := propEdge kinds d as
          kinds := ks'; if c then changed := true
        | .condBr _ tb ta fb fa =>
          let (ks1, c1) := propEdge kinds tb ta
          let (ks2, c2) := propEdge ks1 fb fa
          kinds := ks2; if c1 || c2 then changed := true
        | .loop _ _ state inK exitK head exits _ _ =>
          if h : head < p.blocks.size then
            for (q, k) in (p.blocks[head]).params.zip (state ++ inK) do
              let (ks', c) := setK kinds q k
              kinds := ks'; if c then changed := true
          for (d, ks) in exits.zip exitK do
            if h : d < p.blocks.size then
              for (q, k) in (p.blocks[d]).params.zip ks do
                let (ks', c) := setK kinds q k
                kinds := ks'; if c then changed := true
        | _ => pure ()
    return kinds

  topSuccs (t : SeaBed.Deep.Term) : List Nat :=
    match t with
    | .br d _ => [d]
    | .condBr _ t _ f _ => [t, f]
    | .loop _ _ _ _ _ _ exits _ _ => exits
    | _ => []

  allSuccs (t : SeaBed.Deep.Term) : List Nat :=
    match t with
    | .br d _ => [d]
    | .condBr _ t _ f _ => [t, f]
    | .loop _ _ _ _ _ head exits _ _ => head :: exits
    | _ => []

  kindLeanMeta? : Kind → Option (Expr × (Expr → Expr))
    | .bool => some (mkConst ``Bool, mkApp (mkConst ``Val.bool))
    | .bv w =>
      let wE := mkNatLit w
      some (mkApp (mkConst ``BitVec) wE, fun v => mkApp2 (mkConst ``Val.bv) wE v)
    | .ptr => some (mkConst ``Ptr, mkApp (mkConst ``Val.ptr))
    | .mem => some (mkConst ``Mem, mkApp (mkConst ``Val.mem))
    | _ => none

  emitBlockAdapters (ns : Name) (p : Prog) (extraAdapters : List Nat := []) :
      CommandElabM Unit := do
    let nb := p.blocks.size
    if nb == 0 then return ()
    -- 1. Collect top-level blocks reachable from entry block 0 (excluding loop internals)
    let mut visited : Std.HashSet Nat := {}
    let mut order : Array Nat := #[]
    let mut queue : List Nat := [0]
    while !queue.isEmpty do
      let b := queue.head!
      queue := queue.tail!
      if visited.contains b || b >= nb then continue
      visited := visited.insert b
      order := order.push b
      for s in topSuccs p.blocks[b]!.term do
        unless visited.contains s do
          queue := queue ++ [s]
    -- 1b. Compute top-level in-degrees and validate explicit `adapters [...]` cutpoints
    let mut inDeg : Std.HashMap Nat Nat := {}
    for b in order do
      for s in topSuccs p.blocks[b]!.term do
        inDeg := inDeg.insert s (inDeg.getD s 0 + 1)
    let mut extraSet : Std.HashSet Nat := {}
    for req in extraAdapters do
      if req == 0 || !visited.contains req then
        throwError "sea_deep: adapter block {req} is not a reachable non-entry top-level block"
      extraSet := extraSet.insert req
    -- 2. Compute per-block rank across ALL blocks (including loop bodies)
    let mut rank : Std.HashMap Nat Nat := {}
    for b in [0:nb] do
      rank := rank.insert b 1
    let mut rankChanged := true
    while rankChanged do
      rankChanged := false
      for k in [0:nb] do
        let b := nb - 1 - k
        let succs := allSuccs p.blocks[b]!.term
        let targetRank := match succs with
          | [] => 1
          | _ => min nb (1 + succs.foldl (fun acc d => max acc (rank.getD d 1)) 0)
        if rank.getD b 1 != targetRank then
          rank := rank.insert b targetRank
          rankChanged := true
    -- 3. Compute body defs, local uses, and backward-dataflow live-ins
    let mut bodyDefs : Std.HashMap Nat (Std.HashSet Nat) := {}
    let mut localUses : Std.HashMap Nat (Std.HashSet Nat) := {}
    for b in order do
      let blk := p.blocks[b]!
      let mut defsHere : Std.HashSet Nat := {}
      let mut usesHere : Std.HashSet Nat := {}
      for q in blk.params do
        defsHere := defsHere.insert q
      for instr in blk.body do
        let (dst?, args) := match instr with
          | .pure d _ as _ _ => (some d, as)
          | .eff d? _ as _ _ => (d?, as)
        for a in args do
          unless defsHere.contains a do
            usesHere := usesHere.insert a
        if let some d := dst? then
          defsHere := defsHere.insert d
      let termArgs : List Nat := match blk.term with
        | .br _ as => as
        | .condBr c _ ta _ fa => c :: ta ++ fa
        | .loop it ins .. => it ++ ins
        | .next as .. => as
        | .exit _ as _ => as
        | _ => []
      for a in termArgs do
        unless defsHere.contains a do
          usesHere := usesHere.insert a
      -- Remove params from localUses (params are added unconditionally as live-ins below)
      let mut bodyOnlyDefs : Std.HashSet Nat := {}
      for instr in blk.body do
        match instr with
        | .pure d .. | .eff (some d) .. => bodyOnlyDefs := bodyOnlyDefs.insert d
        | _ => pure ()
      bodyDefs := bodyDefs.insert b bodyOnlyDefs
      localUses := localUses.insert b usesHere
    let mut liveMap : Std.HashMap Nat (Std.HashSet Nat) := {}
    for b in order do
      let blk := p.blocks[b]!
      let mut s := localUses.getD b {}
      for q in blk.params do s := s.insert q
      liveMap := liveMap.insert b s
    let mut liveChanged := true
    while liveChanged do
      liveChanged := false
      for b in order.reverse do
        let blk := p.blocks[b]!
        let mut s := liveMap.getD b {}
        let bDefs := bodyDefs.getD b {}
        for d in topSuccs blk.term do
          let dParams : Std.HashSet Nat :=
            if h : d < p.blocks.size then (p.blocks[d]).params.foldl (·.insert ·) {} else {}
          for x in liveMap.getD d {} do
            if !dParams.contains x && !bDefs.contains x && !s.contains x then
              s := s.insert x
              liveChanged := true
        liveMap := liveMap.insert b s
    -- 4. Emit `@[reducible] def <ns>.At<b>` for join blocks (`inDeg ≥ 2`) and requested adapters
    let kinds := inferSlotKinds p
    let A := mkConst (ns ++ `A)
    for b in order do
      if b == 0 then continue
      let isJoin := inDeg.getD b 0 >= 2
      let isRequested := extraSet.contains b
      unless isJoin || isRequested do continue
      let liveSlots := (liveMap.getD b {}).toList.mergeSort (· ≤ ·)
      let some liveTyped := liveSlots.mapM (fun s => do
          let k ← kinds[s]?
          let (ty, wrap) ← kindLeanMeta? k
          return (s, ty, wrap))
        | if isRequested then
            throwError "sea_deep: cannot emit adapter At{b}: unsupported live-in slot kind"
          else
            continue
      let rNat := rank.getD b 1
      let adapterName := ns ++ Name.mkSimple s!"At{b}"
      let (adapterType, adapterVal) ← liftTermElabM do
        let qDef := Expr.lam `_ (mkConst ``Unit)
          (Expr.lam `_ (mkConst ``ObjTable) (mkConst ``True) .default) .default
        let qRawTy := mkForall `_ .default (mkConst ``Unit)
          (mkForall `_ .default (mkConst ``ObjTable) (mkSort .zero))
        let qOptTy ← Meta.mkAppOptM ``optParam #[some qRawTy, some qDef]
        withLocalDeclD `o (mkConst ``Oracle) fun oVar =>
          withLocalDeclD `t (mkConst ``ObjTable) fun tVar =>
            let rec go (xs : List (Nat × Expr × (Expr → Expr)))
                (accFVars : Array Expr) (rds : Array (Nat × Expr)) :
                TermElabM (Expr × Expr) := do
              match xs with
              | (s, ty, wrap) :: rest =>
                withLocalDeclD (Name.mkSimple s!"v{s}") ty fun vVar =>
                  go rest (accFVars.push vVar) (rds.push (s, wrap vVar))
              | [] =>
                withLocalDeclD `Q qOptTy fun qVar => do
                  let allBinders := #[oVar, tVar] ++ accFVars ++ #[qVar]
                  let bodyType ← withLocalDeclD `lf (mkConst ``Nat) fun lfVar =>
                    withLocalDeclD `fuel (mkConst ``Nat) fun fuelVar => do
                      let hfuelTy ← Meta.mkAppM ``LE.le #[mkNatLit rNat, fuelVar]
                      withLocalDeclD `hfuel hfuelTy fun hfuelVar =>
                        withLocalDeclD `env (mkConst ``SeaBed.Deep.Env) fun envVar => do
                          let hszTy := mkApp2 (mkConst ``SeaBed.Sym.Deep.EnvSize) envVar
                            (mkApp (mkConst ``Prog.slots) A)
                          withLocalDeclD `hsz hszTy fun hszVar =>
                            let rec addRd (i : Nat) (rdVars : Array Expr) : TermElabM Expr := do
                              if h : i < rds.size then
                                let (slotNum, wv) := rds[i]
                                let rdTy := mkApp3 (mkConst ``SeaBed.Sym.Deep.Rd)
                                  envVar (mkNatLit slotNum) wv
                                withLocalDeclD (Name.mkSimple s!"h{slotNum}") rdTy fun rdVar =>
                                  addRd (i + 1) (rdVars.push rdVar)
                              else
                                let sat := mkAppN (mkConst ``SeaBed.Sym.Deep.SafeAt)
                                  #[A, lfVar, fuelVar, mkConst ``SeaBed.Deep.Frame.top,
                                    mkNatLit b, envVar, qVar, oVar, tVar]
                                mkForallFVars (#[lfVar, fuelVar, hfuelVar, envVar, hszVar] ++ rdVars) sat
                            addRd 0 #[]
                  let fullTy ← mkForallFVars allBinders (mkSort .zero)
                  let fullVal ← mkLambdaFVars allBinders bodyType
                  return (fullTy, fullVal)
            go liveTyped #[] #[]
      liftCoreM <| addDecl <| .defnDecl {
        name := adapterName
        levelParams := []
        type := adapterType
        value := adapterVal
        hints := .abbrev
        safety := .safe
      }
      liftCoreM <| setReducibleAttribute adapterName

  checkKindExpr : Kind → Except String Expr
    | .bool => .ok (mkConst ``Kind.bool)
    | .bv w => .ok (mkApp (mkConst ``Kind.bv) (nat w))
    | .ptr => .ok (mkConst ``Kind.ptr)
    | .mem => .ok (mkConst ``Kind.mem)
    | .kmem f =>
      .ok (mkApp (mkConst ``Kind.kmem)
        (mkApp4 (mkConst ``MemForm.mk) (boolE f.keyIdx) (nat f.cell)
          (boolE f.keyed) (boolE f.shadow)))
    | .key => .ok (mkConst ``Kind.key)

  checkTermExpr : SeaBed.Deep.Term → Except String Expr
    | .br d as => .ok (mkApp2 (mkConst ``Term.br) (nat d) (listNatE as))
    | .condBr c t ta f fa =>
      .ok (mkApp5 (mkConst ``Term.condBr) (nat c) (nat t) (listNatE ta) (nat f) (listNatE fa))
    | .halt loc => .ok (mkApp (mkConst ``Term.halt) (mkStrLit loc))
    | .unreachable loc => .ok (mkApp (mkConst ``Term.unreachable) (mkStrLit loc))
    | .next args obs loc =>
      .ok (mkApp3 (mkConst ``Term.next) (listNatE args) (obsListE obs) (mkStrLit loc))
    | .exit j args loc =>
      .ok (mkApp3 (mkConst ``Term.exit) (nat j) (listNatE args) (mkStrLit loc))
    | .loop iter ins state inK exitK head exits obs summary => do
      let kindT := mkConst ``Kind
      let listKindT := mkApp (mkConst ``List [u0]) kindT
      let srT := mkConst ``SumRegion
      let optT := mkApp (mkConst ``Option [u0]) srT
      let lsT := mkConst ``LoopSum
      let encodeSR (r : SumRegion) : Except String Expr := do
        let body ← r.body.toArray.mapM Cert.Check.instrE'
        return mkApp4 (mkConst ``SumRegion.mk) (nat r.slots) (listNatE r.params)
          (listE (mkConst ``Instr) body) (nat r.result)
      let encodeLS (s : LoopSum) : Except String Expr := do
        let inv ← encodeSR s.inv
        let posts ← s.posts.toArray.mapM fun
          | none => pure (mkApp (mkConst ``Option.none [u0]) srT)
          | some r => return mkApp2 (mkConst ``Option.some [u0]) srT (← encodeSR r)
        return mkApp2 (mkConst ``LoopSum.mk) inv (listE optT posts)
      let sumE ← match summary with
        | none => pure (mkApp (mkConst ``Option.none [u0]) lsT)
        | some s => return mkApp2 (mkConst ``Option.some [u0]) lsT (← encodeLS s)
      return mkAppN (mkConst ``Term.loop) #[
        listNatE iter, listNatE ins,
        listE kindT (← state.toArray.mapM checkKindExpr),
        listE kindT (← inK.toArray.mapM checkKindExpr),
        listE listKindT (← exitK.toArray.mapM fun ks =>
          return listE kindT (← ks.toArray.mapM checkKindExpr)),
        nat head, listNatE exits, obsListE obs, sumE]
    | .box .. => .error "sea.box.all"

  checkProgExpr (p : Prog) : Except String Expr := do
    let cblockT := mkConst ``CBlock
    let mut blks : Array Expr := #[]
    for blk in p.blocks do
      let body ← blk.body.toArray.mapM Cert.Check.instrE'
      let tm ← checkTermExpr blk.term
      blks := blks.push (mkApp4 (mkConst ``CBlock.mk)
        (listNatE blk.params) (obsListE blk.observe) (listE (mkConst ``Instr) body) tm)
    return mkApp2 (mkConst ``Prog.mk) (nat p.slots)
      (mkApp2 (mkConst ``List.toArray [u0]) cblockT (listE cblockT blks))

  checkDeepBuilt (ns : Name) (core : Prog) : CommandElabM Unit := do
    -- On loop-free subset, cross-check against `Cert.Check.checkBuilt`.
    if let .ok _ := Cert.Check.progExpr core then
      Cert.Check.checkBuilt ns core
    let aName := ns ++ `A
    let some (.defnInfo v) := (← getEnv).find? aName
      | throwError "sea_deep: {aName} is not a definition"
    let e ← match checkProgExpr core with
      | .ok e => pure e
      | .error what => throwError "sea_deep: checked program has unsupported {what}"
    unless v.type == mkConst ``Prog && v.levelParams.isEmpty &&
        Cert.Check.unfoldsTo (← getEnv) ns e v.value do
      throwError "sea_deep: built {aName} differs from checked core program"

syntax (name := seaDeepFile) "sea_deep_file " ident str (str)? ("adapters" "[" num,* "]")? : command
syntax (name := seaDeepText) "sea_deep_text " ident str (str)? ("adapters" "[" num,* "]")? : command

private def parseOptionalAdapters (optStx : Syntax) : CommandElabM (List Nat) := do
  if optStx.isNone then return []
  optStx[2].getSepArgs.toList.mapM fun n =>
    match n.isNatLit? with
    | some k => pure k
    | none => throwErrorAt n "sea_deep: expected natural number block index"

private def runText (ns : Name) (text : String) (symName? : Option String := none)
    (extraAdapters : List Nat := []) : CommandElabM Unit := do
  match parsePrograms text with
  | .error e => throwError "sea_deep: parse error {e}"
  | .ok ps =>
    if ps.isEmpty then
      throwError "sea_deep: no sea.program"
    let names := ps.toList.map (·.name)
    let prog ← match symName? with
      | none =>
        match ps.toList with
        | [p] => pure p
        | _ => throwError "sea_deep: expected a single sea.program or explicit sym_name, found {names}"
      | some target =>
        match (ps.filter (·.name == target)).toList with
        | [p] => pure p
        | [] => throwError "sea_deep: no sea.program named `{target}`; available programs: {names}"
        | _ => throwError "sea_deep: multiple sea.program entries named `{target}` in {names}"
    let r := checkProgram prog
    let some core := r.prog | throwError "sea_deep: unsupported {r.problems.toList.eraseDups}"
    loadProg ns core extraAdapters

@[command_elab seaDeepFile] def elabSeaDeepFile : CommandElab := fun stx => do
  let ns := stx[1].getId
  let some path := stx[2].isStrLit? | throwUnsupportedSyntax
  let symName? := if stx[3].isNone then none else stx[3][0].isStrLit?
  let extraAdapters ← parseOptionalAdapters stx[4]
  let resolved ← Cert.Check.resolveFixturePath path
  let text ← IO.FS.readFile resolved
  runText ns text symName? extraAdapters

@[command_elab seaDeepText] def elabSeaDeepText : CommandElab := fun stx => do
  let ns := stx[1].getId
  let some text := stx[2].isStrLit? | throwUnsupportedSyntax
  let symName? := if stx[3].isNone then none else stx[3][0].isStrLit?
  let extraAdapters ← parseOptionalAdapters stx[4]
  runText ns text symName? extraAdapters

end SeaBed.Sym.DeepLoad
