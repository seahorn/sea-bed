-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Lean.Meta.Sym.SymM
import Lean.Meta.Sym.Grind
import Lean.Meta.Sym.Apply
import Lean.Meta.Tactic.Grind.Main
import Lean.Elab.Tactic.Basic
import SeaBed.Sym.Passive

/-!
# `sea_passive_vcgen`: symbolic verification condition generator for `sea_cert_multi`

Steps `SafeOutcome` through `sea_cert_multi` block and chunk definitions inside
`Lean.Meta.Sym` + `Lean.Meta.Grind`, lifting `let`s as local equations, unwinding
`Passive.chk` guards in program order, applying user-supplied join lemmas
`[spec₁, spec₂, ...]`, and discharging closed arithmetic/boolean subgoals with
`Sym.Grind` without unfolding downstream blocks.
-/

namespace SeaBed.Sym

open Lean Meta Elab Tactic

private def binEvalThm : Name → Option Name
  | ``SeaBed.Deep.BinK.add => some ``eval_bin_add
  | ``SeaBed.Deep.BinK.sub => some ``eval_bin_sub
  | ``SeaBed.Deep.BinK.mul => some ``eval_bin_mul
  | ``SeaBed.Deep.BinK.and => some ``eval_bin_and
  | ``SeaBed.Deep.BinK.or => some ``eval_bin_or
  | ``SeaBed.Deep.BinK.xor => some ``eval_bin_xor
  | ``SeaBed.Deep.BinK.shl => some ``eval_bin_shl
  | ``SeaBed.Deep.BinK.lshr => some ``eval_bin_lshr
  | ``SeaBed.Deep.BinK.urem => some ``eval_bin_urem
  | ``SeaBed.Deep.BinK.udiv => some ``eval_bin_udiv
  | ``SeaBed.Deep.BinK.sdiv => some ``eval_bin_sdiv
  | ``SeaBed.Deep.BinK.srem => some ``eval_bin_srem
  | ``SeaBed.Deep.BinK.ashr => some ``eval_bin_ashr
  | ``SeaBed.Deep.BinK.umin => some ``eval_bin_umin
  | ``SeaBed.Deep.BinK.umax => some ``eval_bin_umax
  | ``SeaBed.Deep.BinK.smin => some ``eval_bin_smin
  | ``SeaBed.Deep.BinK.smax => some ``eval_bin_smax
  | _ => none

private def boolEvalThm : Name → Option Name
  | ``SeaBed.Deep.BoolK.xor => some ``eval_bool_xor
  | ``SeaBed.Deep.BoolK.and => some ``eval_bool_and
  | ``SeaBed.Deep.BoolK.or => some ``eval_bool_or
  | _ => none

private def ovfEvalThm : Name → Option Name
  | ``SeaBed.Deep.OvfK.uadd => some ``eval_ovf_uadd
  | ``SeaBed.Deep.OvfK.sadd => some ``eval_ovf_sadd
  | ``SeaBed.Deep.OvfK.usub => some ``eval_ovf_usub
  | ``SeaBed.Deep.OvfK.ssub => some ``eval_ovf_ssub
  | ``SeaBed.Deep.OvfK.umul => some ``eval_ovf_umul
  | ``SeaBed.Deep.OvfK.smul => some ``eval_ovf_smul
  | _ => none

private def predEvalThm : Name → Option Name
  | ``SeaBed.Sea.Pred.eq => some ``eval_pred_eq
  | ``SeaBed.Sea.Pred.ne => some ``eval_pred_ne
  | ``SeaBed.Sea.Pred.slt => some ``eval_pred_slt
  | ``SeaBed.Sea.Pred.sle => some ``eval_pred_sle
  | ``SeaBed.Sea.Pred.sgt => some ``eval_pred_sgt
  | ``SeaBed.Sea.Pred.sge => some ``eval_pred_sge
  | ``SeaBed.Sea.Pred.ult => some ``eval_pred_ult
  | ``SeaBed.Sea.Pred.ule => some ``eval_pred_ule
  | ``SeaBed.Sea.Pred.ugt => some ``eval_pred_ugt
  | ``SeaBed.Sea.Pred.uge => some ``eval_pred_uge
  | _ => none

private partial def normRawNats (e : Expr) : Expr :=
  match e with
  | .lit (.natVal n) => mkNatLit n
  | .app (.app (.app (.const ``OfNat.ofNat us) α) n) inst =>
    if α.isConstOf ``Nat && n.isRawNatLit then e
    else mkApp3 (.const ``OfNat.ofNat us) (normRawNats α) n (normRawNats inst)
  | .app (.const ``instOfNatNat us) n =>
    .app (.const ``instOfNatNat us) n
  | .app f a => .app (normRawNats f) (normRawNats a)
  | .lam n t b bi => .lam n (normRawNats t) (normRawNats b) bi
  | .forallE n t b bi => .forallE n (normRawNats t) (normRawNats b) bi
  | .letE n t v b nd => .letE n (normRawNats t) (normRawNats v) (normRawNats b) nd
  | .mdata m b => .mdata m (normRawNats b)
  | .proj s i b => .proj s i (normRawNats b)
  | _ => e

private def evalSimpThm? (val : Expr) : MetaM (Option (Expr × Expr)) := do
  let fn := val.getAppFn
  let args := val.getAppArgs
  let some c := fn.constName? | return none
  let thmName? : Option (Name × Array Expr) :=
    if c == ``SeaBed.Deep.BinK.eval && args.size == 4 then
      match args[1]!.constName? >>= binEvalThm with
      | some thm => some (thm, #[args[0]!, args[2]!, args[3]!])
      | none => none
    else if c == ``SeaBed.Deep.BoolK.eval && args.size == 3 then
      match args[0]!.constName? >>= boolEvalThm with
      | some thm => some (thm, #[args[1]!, args[2]!])
      | none => none
    else if c == ``SeaBed.Deep.OvfK.eval && args.size == 4 then
      match args[1]!.constName? >>= ovfEvalThm with
      | some thm => some (thm, #[args[0]!, args[2]!, args[3]!])
      | none => none
    else if c == ``SeaBed.Sea.Pred.eval && args.size == 4 then
      match args[1]!.constName? >>= predEvalThm with
      | some thm => some (thm, #[args[0]!, args[2]!, args[3]!])
      | none => none
    else if c == ``SeaBed.Passive.boolCmp && args.size == 3 then
      some (``eval_passive_boolCmp, args)
    else if c == ``SeaBed.Passive.selectBool && args.size == 3 then
      some (``eval_passive_selectBool, args)
    else if c == ``SeaBed.Passive.selectBv && args.size == 4 then
      some (``eval_passive_selectBv, args)
    else if c == ``SeaBed.Passive.selectPtr && args.size == 3 then
      some (``eval_passive_selectPtr, args)
    else if c == ``SeaBed.Passive.selectMem && args.size == 3 then
      some (``eval_passive_selectMem, args)
    else if c == ``SeaBed.Passive.concat && args.size == 4 then
      some (``eval_passive_concat, args)
    else if c == ``SeaBed.Passive.ptrBase && args.size == 1 then
      some (``eval_passive_ptrBase, args)
    else if c == ``SeaBed.Passive.ptrEq && args.size == 2 then
      some (``eval_passive_ptrEq, args)
    else if c == ``SeaBed.Passive.ptrNe && args.size == 2 then
      some (``eval_passive_ptrNe, args)
    else none
  let some (thm, thmArgs) := thmName? | return none
  let pf := mkAppN (mkConst thm) (thmArgs.map normRawNats)
  let eqTy ← inferType pf
  let some (_, _, rhs) := eqTy.eq? | return none
  return some (normRawNats rhs, pf)

private def normalizeEval (val : Expr) : Sym.SymM (Expr × Expr) := do
  if let some (rhs, pf) ← evalSimpThm? val then
    let rhs ← Sym.shareCommon (normRawNats rhs)
    return (rhs, pf)
  let val' ← Sym.shareCommon (normRawNats val)
  return (val', ← mkEqRefl val')

private def unwrapSafeOutcome (type : Expr) : Option Expr :=
  let t := type.consumeMData
  if t.isAppOfArity ``SafeOutcome 1 then some (t.getArg! 0) else none

private def canUnfoldDef (c : Name) : MetaM Bool := do
  if c == ``SeaBed.Passive.chk || c == ``Except.ok || c == ``Except.error ||
     c == ``cond || c == ``ite || c == ``dite ||
     c == ``SeaBed.Guard.assume || c == ``SeaBed.Guard.check ||
     c == ``SeaBed.Guard.ptrCmp || c == ``SeaBed.Guard.ptrDeref ||
     c == ``SeaBed.Guard.ptrToInt || c == ``SeaBed.Guard.ptrFromInt ||
     c == ``SeaBed.Guard.load || c == ``SeaBed.Guard.loadPtr ||
     c == ``SeaBed.Guard.store || c == ``SeaBed.Guard.memset ||
     c == ``SeaBed.Guard.memmove || c == ``SeaBed.Guard.memhavoc then
    return false
  let env ← getEnv
  let some info := env.find? c | return false
  return info.isDefinition

private structure Rules where
  ok : Sym.BackwardRule
  errorBlocked : Sym.BackwardRule
  errorIntro : Sym.BackwardRule
  condSplit : Sym.BackwardRule
  chkAssoc : Sym.BackwardRule
  chkOk : Sym.BackwardRule
  chkBlocked : Sym.BackwardRule
  chkAssume : Sym.BackwardRule
  chkCheck : Sym.BackwardRule
  chkPtrCmp : Sym.BackwardRule
  chkPtrToInt : Sym.BackwardRule
  chkPtrFromInt : Sym.BackwardRule
  chkSplit : Sym.BackwardRule

private def mkRules : MetaM Rules := do
  return {
    ok := ← Sym.mkBackwardRuleFromDecl ``SafeOutcome.ok
    errorBlocked := ← Sym.mkBackwardRuleFromDecl ``SafeOutcome.error_blocked
    errorIntro := ← Sym.mkBackwardRuleFromDecl ``SafeOutcome.error_intro
    condSplit := ← Sym.mkBackwardRuleFromDecl ``SafeOutcome.cond_split
    chkAssoc := ← Sym.mkBackwardRuleFromDecl ``SafeOutcome.chk_assoc
    chkOk := ← Sym.mkBackwardRuleFromDecl ``SafeOutcome.chk_ok
    chkBlocked := ← Sym.mkBackwardRuleFromDecl ``SafeOutcome.chk_error_blocked
    chkAssume := ← Sym.mkBackwardRuleFromDecl ``SafeOutcome.chk_assume
    chkCheck := ← Sym.mkBackwardRuleFromDecl ``SafeOutcome.chk_check
    chkPtrCmp := ← Sym.mkBackwardRuleFromDecl ``SafeOutcome.chk_ptrCmp
    chkPtrToInt := ← Sym.mkBackwardRuleFromDecl ``SafeOutcome.chk_ptrToInt
    chkPtrFromInt := ← Sym.mkBackwardRuleFromDecl ``SafeOutcome.chk_ptrFromInt
    chkSplit := ← Sym.mkBackwardRuleFromDecl ``SafeOutcome.chk_split
  }

private structure WorkItem where
  mvarId : MVarId
  chkMap : Std.HashMap FVarId (FVarId × Expr) := {}
  canUseSpecs : Bool := true
  triedSpecs : Array (Name × Expr) := #[]

private def mkSubgoal (mvarId : MVarId) (newTarget : Expr) : Sym.SymM (Expr × MVarId) := do
  let newTarget ← Sym.shareCommon newTarget
  mvarId.withContext do
    let mvar ← mkFreshExprSyntheticOpaqueMVar newTarget
    return (mvar, mvar.mvarId!)

private partial def stepLoop (rules : Rules) (userSpecs : Array (Name × Sym.BackwardRule))
    (queue : List WorkItem) (vcGoals : Array MVarId) :
    Sym.SymM (Array MVarId) := do
  match queue with
  | [] => return vcGoals
  | item :: rest =>
    let mvarId := item.mvarId
    let (nextQueue, nextVcs) ← mvarId.withContext do
      let type ← instantiateMVars (← mvarId.getType)
      let some arg := unwrapSafeOutcome type
        | return (rest, vcGoals.push mvarId)
      let arg := arg.consumeMData
      -- 1. Try `ok ()` / `error .blocked` / `error _`
      if arg.isAppOfArity ``Except.ok 3 then
        if let .goals [] ← rules.ok.apply mvarId then
          return (rest, vcGoals)
      if arg.isAppOfArity ``Except.error 3 then
        let err := arg.getArg! 2
        if err.isConstOf ``SeaBed.Outcome.blocked then
          if let .goals [] ← rules.errorBlocked.apply mvarId then
            return (rest, vcGoals)
        if let .goals [sg] ← rules.errorIntro.apply mvarId then
          return (rest, vcGoals.push sg)
        return (rest, vcGoals.push mvarId)
      -- 2. Try user-supplied join lemmas (with per-path cycle guard)
      if item.canUseSpecs && arg.getAppFn.isConst then
        let mut applied : Option (List WorkItem × Array MVarId) := none
        for (specName, spec) in userSpecs do
          let alreadyTried ← item.triedSpecs.anyM fun (nm, prevTy) => do
            if nm == specName then isDefEq prevTy type else pure false
          if alreadyTried then continue
          if let .goals subgoals ← spec.apply mvarId then
            let nextTried := item.triedSpecs.push (specName, type)
            let mut newWork : List WorkItem := []
            let mut newVcs := vcGoals
            for sg in subgoals do
              let sgType ← instantiateMVars (← sg.getType)
              if (unwrapSafeOutcome sgType).isSome then
                newWork := newWork ++ [{ mvarId := sg, chkMap := item.chkMap, canUseSpecs := true, triedSpecs := nextTried }]
              else
                newVcs := newVcs.push sg
            applied := some (newWork, newVcs)
            break
        if let some (newWork, newVcs) := applied then
          return (newWork ++ rest, newVcs)
      -- 3. Lift `.letE` into context (`x : ty`, `hx : x = val'`)
      if let .letE n ty val body _ := arg then
        let (val', hvPf) ← normalizeEval val
        let ty' := normRawNats ty
        let u ← getLevel ty'
        let safeConst := mkConst ``SafeOutcome
        let bodyLifted := body.liftLooseBVars 0 1
        let valLifted := val'.liftLooseBVars 0 1
        let tyLifted := ty'.liftLooseBVars 0 1
        let eqProp := mkApp3 (mkConst ``Eq [u]) tyLifted (.bvar 0) valLifted
        let hName := Name.mkSimple s!"h_{n}"
        let subTarget := Expr.forallE n ty'
          (Expr.forallE hName eqProp (mkApp safeConst bodyLifted) .default)
          .default
        let (mvar, sg) ← mkSubgoal mvarId subTarget
        let lam := Expr.lam n ty body .default
        let pf := mkApp6 (mkConst ``SafeOutcome.let_intro_eq) ty val val' hvPf lam mvar
        mvarId.assign pf
        let .goal xs sg' ← Sym.introN sg 2 (hygienic := false)
          | throwError "sea_passive_vcgen: internal introN failure"
        let mut chkMap := item.chkMap
        if ty.isAppOfArity ``Except 2 then
          chkMap := chkMap.insert xs[0]! (xs[1]!, val')
        return ({ mvarId := sg', chkMap, canUseSpecs := true } :: rest, vcGoals)
      -- 4. Branch `cond c tbranch fbranch`
      if arg.isAppOfArity ``cond 4 then
        if let .goals [gt, gf] ← rules.condSplit.apply mvarId then
          let .goal _ gt' ← Sym.introN gt 1 (hygienic := false) | throwError "sea_passive_vcgen: cond intro fail"
          let .goal _ gf' ← Sym.introN gf 1 (hygienic := false) | throwError "sea_passive_vcgen: cond intro fail"
          return ({ mvarId := gt', chkMap := item.chkMap, canUseSpecs := true } ::
                  { mvarId := gf', chkMap := item.chkMap, canUseSpecs := true } :: rest, vcGoals)
      -- 5. Unwind `Passive.chk a r`
      if arg.isAppOfArity ``SeaBed.Passive.chk 2 then
        let a := (arg.getArg! 0).consumeMData
        let r := arg.getArg! 1
        if let .fvar fv := a then
          if let some (hfv, rhs) := item.chkMap[fv]? then
            let subTarget := mkApp (mkConst ``SafeOutcome) (mkApp2 (mkConst ``SeaBed.Passive.chk) rhs r)
            let (mvar, sg) ← mkSubgoal mvarId subTarget
            let pf := mkApp5 (mkConst ``SafeOutcome.chk_eq_left) a rhs r (.fvar hfv) mvar
            mvarId.assign pf
            return ({ mvarId := sg, chkMap := item.chkMap, canUseSpecs := true } :: rest, vcGoals)
        if a.isAppOfArity ``SeaBed.Passive.chk 2 then
          if let .goals [sg] ← rules.chkAssoc.apply mvarId then
            return ({ mvarId := sg, chkMap := item.chkMap, canUseSpecs := true } :: rest, vcGoals)
        if a.isAppOfArity ``Except.ok 3 then
          if let .goals [sg] ← rules.chkOk.apply mvarId then
            return ({ mvarId := sg, chkMap := item.chkMap, canUseSpecs := true } :: rest, vcGoals)
        if a.isAppOfArity ``Except.error 3 then
          let err := a.getArg! 2
          if err.isConstOf ``SeaBed.Outcome.blocked then
            if let .goals [] ← rules.chkBlocked.apply mvarId then
              return (rest, vcGoals)
        if a.isAppOfArity ``SeaBed.Guard.assume 1 then
          if let .goals [sg] ← rules.chkAssume.apply mvarId then
            let .goal _ sg' ← Sym.introN sg 1 (hygienic := false) | throwError "sea_passive_vcgen: assume intro fail"
            return ({ mvarId := sg', chkMap := item.chkMap, canUseSpecs := true } :: rest, vcGoals)
        if a.isAppOfArity ``SeaBed.Guard.check 2 then
          if let .goals [gvc, gcont] ← rules.chkCheck.apply mvarId then
            let .goal _ gcont' ← Sym.introN gcont 1 (hygienic := false) | throwError "sea_passive_vcgen: check intro fail"
            return ({ mvarId := gcont', chkMap := item.chkMap, canUseSpecs := true } :: rest, vcGoals.push gvc)
        if a.isAppOfArity ``SeaBed.Guard.ptrCmp 2 then
          if let .goals [gvc, gcont] ← rules.chkPtrCmp.apply mvarId then
            let .goal _ gcont' ← Sym.introN gcont 1 (hygienic := false) | throwError "sea_passive_vcgen: ptrCmp intro fail"
            return ({ mvarId := gcont', chkMap := item.chkMap, canUseSpecs := true } :: rest, vcGoals.push gvc)
        if a.isAppOfArity ``SeaBed.Guard.ptrToInt 1 then
          if let .goals [gvc, gcont] ← rules.chkPtrToInt.apply mvarId then
            let .goal _ gcont' ← Sym.introN gcont 1 (hygienic := false) | throwError "sea_passive_vcgen: ptrToInt intro fail"
            return ({ mvarId := gcont', chkMap := item.chkMap, canUseSpecs := true } :: rest, vcGoals.push gvc)
        if a.isAppOfArity ``SeaBed.Guard.ptrFromInt 1 then
          if let .goals [gvc, gcont] ← rules.chkPtrFromInt.apply mvarId then
            let .goal _ gcont' ← Sym.introN gcont 1 (hygienic := false) | throwError "sea_passive_vcgen: ptrFromInt intro fail"
            return ({ mvarId := gcont', chkMap := item.chkMap, canUseSpecs := true } :: rest, vcGoals.push gvc)
        if let .goals [gcont, gerr] ← rules.chkSplit.apply mvarId then
          let .goal _ gcont' ← Sym.introN gcont 1 (hygienic := false) | throwError "sea_passive_vcgen: split intro fail"
          let .goal _ gerr' ← Sym.introN gerr 2 (hygienic := false) | throwError "sea_passive_vcgen: split err intro fail"
          return ({ mvarId := gcont', chkMap := item.chkMap, canUseSpecs := true } :: rest, vcGoals.push gerr')
      -- 6. Single-step delta unfold of a block / chunk constant
      if let .const c us := arg.getAppFn then
        if ← canUnfoldDef c then
          let some info := (← getEnv).find? c | throwError "sea_passive_vcgen: missing {c}"
          if let some val := info.value? then
            let body := normRawNats ((val.instantiateLevelParams info.levelParams us).beta arg.getAppArgs)
            let subTarget := mkApp (mkConst ``SafeOutcome) body
            let (mvar, sg) ← mkSubgoal mvarId subTarget
            let pf := mkApp4 (mkConst ``SafeOutcome.of_eq) arg body (← mkEqRefl body) mvar
            mvarId.assign pf
            return ({ mvarId := sg, chkMap := item.chkMap, canUseSpecs := true } :: rest, vcGoals)
      -- 7. Leaf not handled above -> send to Grind
      return (rest, vcGoals.push mvarId)
    stepLoop rules userSpecs nextQueue nextVcs

syntax (name := seaPassiveVcgen) "sea_passive_vcgen" (" [" ident,* "]")? : tactic

@[tactic seaPassiveVcgen]
def evalSeaPassiveVcgen : Tactic := fun stx => do
  let specIdents : Array Ident :=
    if stx[1].isNone then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
  let specNames ← specIdents.mapM fun id => Elab.realizeGlobalConstNoOverloadWithInfo id
  let rules ← mkRules
  let userSpecs ← specNames.mapM fun name => do
    return (name, ← Sym.mkBackwardRuleFromDecl name)
  let mvarId ← getMainGoal
  let params ← Grind.mkDefaultParams {}
  let residual : List MVarId ← Sym.SymM.run do
    let mvarId ← Sym.preprocessMVar mvarId
    -- Introduce leading `∀` / `let` binders if the goal is quantified (`∀ o t ..., SafeOutcome ...`).
    let mvarId ← match ← Sym.intros mvarId #[] (hygienic := false) with
      | .goal _ mvarId' => pure mvarId'
      | .failed => pure mvarId
    let vcGoals ← stepLoop rules userSpecs [{ mvarId, canUseSpecs := true }] #[]
    let mut out : Array MVarId := #[]
    for vc in vcGoals do
      let closed ← vc.withContext do
        let vcType ← instantiateMVars (← vc.getType)
        let mut quickHit : Option Expr := none
        for ldecl in ← getLCtx do
          if ldecl.isImplementationDetail then continue
          if ← isDefEq ldecl.type vcType then
            quickHit := some ldecl.toExpr
            break
        if let some pf := quickHit then
          vc.assign pf
          return true
        let probe ← mkFreshExprSyntheticOpaqueMVar vcType
        Grind.GrindM.run (params := params) do
          let probeGoal ← Grind.mkGoal probe.mvarId!
          let probeGoal ← probeGoal.internalizeAll
          match ← probeGoal.grind with
          | .closed =>
            vc.assign probe
            return true
          | .failed _ =>
            return false
      unless closed do
        out := out.push vc
    return out.toList
  replaceMainGoal residual

end SeaBed.Sym
