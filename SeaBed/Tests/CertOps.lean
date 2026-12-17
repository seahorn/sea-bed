-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Tests.Cert

/-!
# The certificate covers every op of the core

Two one-block programs that together use every constructor of `PureOp`
and `EffOp`, in every operand form the builder has a step lemma for:
`i1` operands of the ops on bit vectors (`sea.icmp`, `sea.zext`,
`sea.sext` on `i1`), sizes, lengths and offsets narrower than 64 bits
and of `i1` (`Val.getU64`), indices of `sea.ptr.index` of each kind
(`Val.getI64`) with and without an offset, and `tracked` stores and
range ops. Each is certified by `sea_cert_prog`, whose theorem is
checked by the kernel against `Prog.denote`.

Two checks keep the coverage from eroding: every constructor of
`PureOp` and `EffOp` occurs in the programs, and every step and
conversion lemma (`Cert.S.*`, `Cert.U64.*`, `Cert.I64.*`) occurs in the
proofs of their certificates.
-/

namespace SeaBed.Tests.CertOps

open SeaBed.Deep

/-- The pure ops, with the conversions of their operands. -/
def pureProg : Prog :=
  { slots := 47
    blocks := #[{
      params := []
      observe := []
      body := [
        .eff (some 0) (.nondet 8 0) [] true "1:1",
        .eff (some 1) (.nondet 8 1) [] true "2:1",
        .eff (some 2) (.nondetBool 2) [] true "3:1",
        .eff (some 3) (.nondetBool 3) [] true "4:1",
        .pure 4 (.const (.bv 8 3)) [] true "5:1",
        .pure 5 (.bin .add 8) [0, 1] true "6:1",
        .pure 6 (.ovf .uadd 8) [0, 1] true "7:1",
        .pure 7 (.icmp .ult 8) [0, 1] true "8:1",
        .pure 8 (.icmp .ult 1) [2, 3] true "9:1",
        .pure 9 (.boolCmp true) [2, 3] true "10:1",
        .pure 10 (.boolBin .xor) [2, 3] true "11:1",
        .pure 11 (.select .bool) [2, 3, 9] true "12:1",
        .pure 12 (.select (.bv 8)) [2, 0, 1] true "13:1",
        .pure 13 (.zext 8 16) [0] true "14:1",
        .pure 14 (.zext 1 8) [2] true "15:1",
        .pure 15 (.sext 8 16) [0] true "16:1",
        .pure 16 (.sext 1 8) [2] true "17:1",
        .pure 17 (.truncBool 8) [0] true "18:1",
        .pure 18 (.trunc 16 8) [13] true "19:1",
        .pure 19 (.bswap 16) [13] true "20:1",
        .pure 20 (.fshl 8) [0, 1, 4] true "21:1",
        .pure 21 (.fshr 8) [0, 1, 4] true "22:1",
        .pure 22 .ctpopBool [2] true "23:1",
        .pure 23 (.ctpop 8) [0] true "24:1",
        .pure 24 (.concat 8 8) [0, 1] true "25:1",
        .pure 25 (.extractBool 8 3) [0] true "26:1",
        .pure 26 (.extract 16 4 8) [13] true "27:1",
        .pure 27 .ptrNull [] true "28:1",
        .pure 28 (.const (.bv 64 16)) [] true "29:1",
        .eff (some 29) (.alloca 0) [28] true "30:1",
        .pure 30 .ptrAdd [29, 0] true "31:1",
        .pure 31 .ptrAdd [29, 2] true "32:1",
        .pure 32 .ptrBase [30] true "33:1",
        .pure 33 (.ptrIndex [4] 2) [29, 0] true "34:1",
        .pure 34 (.ptrIndex [] 8) [29] true "35:1",
        .pure 35 (.ptrIndex [1, -3] 0) [29, 28, 2] true "36:1",
        .pure 36 (.ptrIndex [2] 0) [29, 28] true "37:1",
        .pure 37 (.ptrIndex [2, 4] (-5)) [29, 0, 1] true "38:1",
        .pure 38 .ptrEq [29, 30] true "39:1",
        .pure 39 .ptrNe [29, 27] true "40:1",
        .eff (some 40) (.memNondet 4) [] false "41:1",
        .pure 41 .isModified [40, 29] true "42:1",
        .pure 42 .resetModified [40, 29] false "43:1",
        .pure 43 (.select .ptr) [2, 29, 30] true "44:1",
        .pure 44 (.select .mem) [2, 40, 42] false "45:1",
        .pure 45 (.ptrIndex [] 0) [29] true "46:1",
        .eff none (.check 0) [7] false "47:1"]
      term := .halt "48:1" }] }

set_option sea_cert.chunk 10 in
sea_cert_prog SeaBed.Tests.CertOps.Pure pureProg

/--
info: SeaBed.Tests.CertOps.Pure.cert (o : Oracle) (t : ObjTable) :
  Except.map (fun x => x.fst) (pureProg.denote o t) = Pure.bb0 o t
-/
#guard_msgs in
#check Pure.cert

example : Pure.A = pureProg := rfl

/-- info: 'SeaBed.Tests.CertOps.Pure.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pure.cert

/-- The ops with an effect, with narrow and `i1` sizes and lengths, and
`tracked` writes. -/
def effProg : Prog :=
  { slots := 31
    blocks := #[{
      params := []
      observe := []
      body := [
        .eff (some 0) (.memNondet 0) [] false "1:1",
        .pure 1 (.const (.bv 64 16)) [] true "2:1",
        .eff (some 2) (.alloca 1) [1] true "3:1",
        .eff (some 3) (.nondet 32 2) [] true "4:1",
        .eff (some 4) (.alloca 3) [3] true "5:1",
        .eff (some 5) (.malloc 4) [1] true "6:1",
        .eff (some 6) (.nondetBool 5) [] true "7:1",
        .eff (some 7) (.malloc 6) [6] true "8:1",
        .eff (some 8) (.ptrNondet 7) [] true "9:1",
        .eff (some 9) (.global "g" 16) [] true "10:1",
        .eff (some 10) (.funcAddr "f") [] true "11:1",
        .eff none .assume [6] false "12:1",
        .eff (some 12) (.ptrCmp .ult) [2, 4] true "13:1",
        .eff (some 13) .ptrDeref [2, 1] true "14:1",
        .eff (some 14) .ptrDeref [2, 3] true "15:1",
        .eff (some 15) .ptrToInt [2] true "16:1",
        .eff (some 16) .ptrFromInt [15] true "17:1",
        .eff (some 17) (.load 4) [0, 2] true "18:1",
        .eff (some 18) .loadPtr [0, 2] true "19:1",
        .eff (some 19) (.store 4 false) [0, 2, 17] false "20:1",
        .eff (some 20) (.store 4 true) [19, 2, 3] false "21:1",
        .eff (some 21) (.storePtr false) [20, 2, 18] false "22:1",
        .eff (some 22) (.storePtr true) [21, 2, 9] false "23:1",
        .pure 23 (.const (.bv 8 7)) [] true "24:1",
        .eff (some 24) (.memset false) [22, 2, 23, 1] false "25:1",
        .eff (some 25) (.memset true) [24, 2, 23, 3] false "26:1",
        .eff (some 26) (.memmove false) [25, 2, 0, 4, 1] false "27:1",
        .eff (some 27) (.memmove true) [26, 2, 0, 4, 3] false "28:1",
        .eff (some 28) (.memhavoc 8 false) [27, 2, 1] false "29:1",
        .eff (some 29) (.memhavoc 9 true) [28, 2, 6] false "30:1",
        .eff none (.check 0) [12] false "31:1"]
      term := .halt "32:1" }] }

set_option sea_cert.chunk 10 in
sea_cert_prog SeaBed.Tests.CertOps.Eff effProg

/--
info: SeaBed.Tests.CertOps.Eff.cert (o : Oracle) (t : ObjTable) :
  Except.map (fun x => x.fst) (effProg.denote o t) = Eff.bb0 o t
-/
#guard_msgs in
#check Eff.cert

example : Eff.A = effProg := rfl

/-- info: 'SeaBed.Tests.CertOps.Eff.cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Eff.cert

-- Every constructor of `PureOp` and `EffOp` occurs in a certified test
-- program (here or in `SeaBed.Tests.Cert`), except the sites with a
-- context of their own, which the certificate commands refuse
-- (`SeaBed.Tests.DeepLoops`), and every step and conversion
-- lemma (`Cert.S.*`, `Cert.U64.*`, `Cert.I64.*`) in the proof of a test
-- certificate.
/-- The constructors of the ops of `SeaBed.Shallow.KMem` and their
values, which certificates do not cover. -/
def kmemOps : List Lean.Name :=
  [``PureOp.memConst, ``PureOp.kmemConst, ``PureOp.shadowKey, ``EffOp.kmemNondet,
   ``EffOp.kload, ``EffOp.kstore, ``EffOp.kmemset, ``EffOp.kmemmove, ``EffOp.kmemhavoc]

/-- The constructors of `sea.mem.fill`, which certificates do not cover
yet (`SeaBed.Tests.MemFill`). -/
def fillOps : List Lean.Name := [``EffOp.memFill, ``EffOp.kmemFill, ``EffOp.fillOver]

/-- The constructors of `sea.box.set`, which certificates do not cover
yet (`SeaBed.Tests.BoxSet`). -/
def boxSetOps : List Lean.Name := [``EffOp.boxSet, ``EffOp.kboxSet]

/-- The float ops, `sea.bitcast` and the `sea.fp` ops, which certificates
do not cover yet (`SeaBed.Tests.Float`). -/
def floatOps : List Lean.Name := [``PureOp.bitcast, ``EffOp.fp]

open Lean Meta in
run_meta do
  let env ← getEnv
  let used (n : Name) : MetaM NameSet := do
    let v ← match ← getConstInfo n with
      | .thmInfo v => pure v.value
      | .defnInfo v => pure v.value
      | _ => throwError "{n} has no value"
    return v.getUsedConstants.foldl (·.insert ·) {}
  -- the constructors in the programs
  let mut ops : NameSet := {}
  for p in [``pureProg, ``effProg, ``SeaBed.Tests.Cert.memProg] do
    for c in (← used p) do ops := ops.insert c
  for ind in [``PureOp, ``EffOp] do
    let .inductInfo iv ← getConstInfo ind | throwError "{ind} is not an inductive"
    for c in iv.ctors do
      -- skip the constructors `EffOp.ownCtx` holds of
      let own ← forallTelescope (← getConstInfo c).type fun xs _ => do
        if ind != ``EffOp then return false
        let r ← whnfD (mkApp (.const ``EffOp.ownCtx []) (mkAppN (.const c []) xs))
        return r.isConstOf ``Bool.true
      if own then continue
      -- the ops of keyed, shadow and key-indexed memories, which the
      -- certificate commands refuse (`SeaBed.Tests.KeyedMem`)
      if kmemOps.contains c then continue
      -- `sea.mem.fill`, which the certificate commands refuse
      if fillOps.contains c then continue
      -- `sea.box.set`, which the certificate commands refuse
      if boxSetOps.contains c then continue
      -- the float ops, which the certificate commands refuse
      if floatOps.contains c then continue
      unless ops.contains c do throwError "the test programs do not use {c}"
  -- the step lemmas in the proofs: the chunk theorems `s<c>`
  let mut lems : NameSet := {}
  for ns in [`SeaBed.Tests.CertOps.Pure, `SeaBed.Tests.CertOps.Eff, `SeaBed.Tests.Cert.Mem] do
    let mut c := 0
    while env.contains (ns ++ Name.mkSimple s!"s{c}") do
      for x in (← used (ns ++ Name.mkSimple s!"s{c}")) do lems := lems.insert x
      c := c + 1
  let steps := env.constants.fold (init := #[]) fun acc n _ =>
    let pre := n.getPrefix
    if (pre == `SeaBed.Deep.Cert.S || pre == `SeaBed.Deep.Cert.U64 ||
        pre == `SeaBed.Deep.Cert.I64) && !n.isInternal then acc.push n else acc
  if steps.size < 40 then throwError "only {steps.size} step lemmas found"
  for s in steps do
    unless lems.contains s do throwError "no test certificate uses the step lemma {s}"

end SeaBed.Tests.CertOps
