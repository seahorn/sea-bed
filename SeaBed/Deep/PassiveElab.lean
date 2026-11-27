import Lean
import SeaBed.Deep.PassiveOps

/-!
# Elaborating the printed passive form

The command `sea_passive <ns>` reads the item sequence that
`SeaBed.Deep.PassivePrint` writes (one item per line, a leading keyword
each) and adds one def per block, `<ns>.bbI (o : Oracle) (t : ObjTable)
<params> : Except Outcome Unit`. It has two elaborators for the same
`Syntax`:

* **the macro path** (`expandPassive`): an ordinary macro that turns the
  items into `def`s, which Lean's own elaborator elaborates. The body of
  a block is

      have v12 : BitVec 64 := <rhs>          -- each sea_let, in order
      ...
      have k1 : Except SeaBed.Outcome Unit := <g1>
      have k2 : Except SeaBed.Outcome Unit := SeaBed.Passive.chk k1 <g2>
      ...
      SeaBed.Passive.chk kN <terminator>

  (the checks as a `have` chain: a right-nested `chk g1 (chk g2 …)`
  makes the kernel's recursion depth grow with the number of checks),
  and the terminator is a call `<ns>.bbJ o t … `, `@cond (Except
  SeaBed.Outcome Unit) c (call) (call)`, `@Except.ok … Unit.unit`
  (halt) or `@Except.error … SeaBed.Outcome.blocked` (unreachable).
* **the manual elaborator** (`elabManual`): builds the same terms
  without Lean's term elaborator for the program. Each right-hand side
  is an instance of a **template**, keyed on its head constant, its
  arguments (which operand, by first occurrence; a static literal; a
  constant; a value literal), the types of its operands and the type of
  its let. A template is elaborated once by Lean
  (`elabTermEnsuringType`, in a local context holding only the
  operands and one variable per value literal) and abstracted over
  them; an item is the template instantiated with its operands (de
  Bruijn indices) and its literals. The glue (the `have` nodes, the
  check chain, the calls) is built directly. The def gets no level
  parameters, the hints `regular (h + 1)` with `h` the greatest height
  of the constants of its templates, types and glue (what
  `getMaxHeight` gives on the value, without traversing it), is added
  with `addDecl` (the kernel checks it), `noncomputable` (or compiled
  with `sea_passive.compile`), and `enableRealizationsForConst`.

A value literal is a natural number or string literal at an argument
position of the head whose type is `Nat` or `String` and on which no
later type depends (a site, a constant's value, a check number); every
other literal is static and part of the key (a width, a byte count).
The literal's term is `OfNat.ofNat Nat n (instOfNatNat n)` or the string
literal itself.

## What the manual elaborator trusts, and how it is checked

* **Every run:** each template key used is checked against Lean's
  elaborator: the key's first item is elaborated by Lean as a one-item
  `def` (its operands as parameters, its let type as the type), and its
  value and type must be `Expr.equal` to the template instantiated with
  that item's operands and literals. A difference stops the command.
* **Differential** (`set_option sea_passive.mode "diff"`): the macro
  path elaborates the same `Syntax` into `<ns>.ref`, the manual path
  into `<ns>`, and each pair of defs must have `Expr.equal` types and
  values (the references to `<ns>.ref.bbJ` renamed), equal hints,
  level parameters, safety and `all`. For programs small enough for
  Lean's elaborator.
* The kernel checks every def.

It fails closed: a right-hand side outside the fragment (a name of the
reserved class bound earlier in the block, a fully qualified constant,
or `@f` applied to such names, constants and literals), a name used
before it is bound or bound twice, a template whose elaboration fails
or leaves metavariables, level parameters or `sorry`, a head or
constant argument that Lean resolves to another constant, a let whose
type is not the operand's type, a call to a block not defined earlier
in the command or with arguments of other types: each is an error at
the item.

Names of the reserved class: `o`, `t`, `tN`, `rN`, `kN`, `aN`, `vN`,
`vN_b`, `vN_u`, `vN_i`.

## Options

* `sea_passive.mode`: `manual` (default), `lean` (the macro path only),
  `diff` (both, compared).
* `sea_passive.compile`: compile the manual defs (for `#eval`).
* `sea_passive.stats`: log the item and key counts and the times.
* `sea_passive.mutate`: a fault injected into the manual elaborator,
  for the tests of the checks above: `swap` (the first item with two
  operands of one type gets them swapped), `table` (the first check
  that reads table `tK`, `K ≥ 1`, reads the table before it),
  `width` (the `have` node of the first let of type `BitVec n` says
  `BitVec (2 * n)`), `tmplswap` (templates with two operands of one
  type are abstracted with them swapped).
-/

namespace SeaBed.Passive.Elab

open Lean Elab Command Term Meta

register_option sea_passive.mode : String := {
  defValue := "manual"
  descr := "sea_passive: manual | lean | diff"
}
register_option sea_passive.compile : Bool := {
  defValue := false
  descr := "sea_passive: compile the defs of the manual elaborator"
}
register_option sea_passive.stats : Bool := {
  defValue := false
  descr := "sea_passive: log counts and times"
}
register_option sea_passive.mutate : String := {
  defValue := ""
  descr := "sea_passive: inject a fault into the manual elaborator (tests only)"
}

/-! ## Syntax -/

declare_syntax_cat sea_item
syntax seaBinder := "(" ident " : " term ")"
syntax seaCall := "(" ident (ppSpace ident)* ")"
syntax (name := seaBlockItem) "sea_block " ident (ppSpace seaBinder)* : sea_item
syntax (name := seaLetItem) "sea_let " ident " : " term " := " term : sea_item
syntax (name := seaCheckItem) "sea_check " term : sea_item
syntax (name := seaBrItem) "sea_br " ident (ppSpace ident)* : sea_item
syntax (name := seaCondItem) "sea_cond " ident ppSpace seaCall ppSpace seaCall : sea_item
syntax (name := seaHaltItem) "sea_halt" : sea_item
syntax (name := seaUnreachableItem) "sea_unreachable" : sea_item
syntax (name := seaPassive) "sea_passive " ident (ppLine sea_item)* : command

/-! ## Blocks of items -/

/-- A terminator. -/
inductive TermS where
  | br (callee : Ident) (args : Array Ident)
  | cond (c : Ident) (a : Ident × Array Ident) (b : Ident × Array Ident)
  | halt
  | unreachable
  deriving Inhabited

/-- A let: the item, the name, the type, the right-hand side. -/
structure LetS where
  ref : Syntax
  name : Ident
  ty : Term
  rhs : Term

/-- A block of items. -/
structure BlockS where
  ref : Syntax
  name : Ident
  binders : Array (Ident × Term)
  lets : Array LetS := #[]
  checks : Array (Syntax × Term) := #[]
  term : TermS := .halt
  termRef : Syntax := .missing

/-- The name of the `i`-th check binder (from 1). -/
def checkName (i : Nat) : Name := Name.mkSimple s!"k{i}"

private def allDigits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- Names of the reserved class. -/
def isReservedStr (s : String) : Bool :=
  if s == "o" || s == "t" then true
  else match s.toList with
    | c :: rest =>
      let r := String.ofList rest
      if c == 't' || c == 'r' || c == 'k' || c == 'a' then allDigits r
      else if c == 'v' then
        match r.splitOn "_" with
        | [n] => allDigits n
        | [n, sfx] => allDigits n && (sfx == "b" || sfx == "u" || sfx == "i")
        | _ => false
      else false
    | [] => false

def isReserved : Name → Bool
  | .str .anonymous s => isReservedStr s
  | _ => false

private def callOf (stx : Syntax) : Ident × Array Ident :=
  (⟨stx[1]⟩, stx[2].getArgs.map (⟨·⟩))

/-- Group the items into blocks; fails on an item out of place. -/
def parseBlocks (items : Array Syntax) : Except (Syntax × String) (Array BlockS) := do
  let mut blocks : Array BlockS := #[]
  let mut cur : Option BlockS := none
  for it in items do
    let k := it.getKind
    if k == ``seaBlockItem then
      if cur.isSome then throw (it, "sea_block before the terminator of the block before it")
      let bs := it[2].getArgs.map fun b => ((⟨b[1]⟩ : Ident), (⟨b[3]⟩ : Term))
      cur := some { ref := it, name := ⟨it[1]⟩, binders := bs }
    else
      let some b := cur | throw (it, "item outside a sea_block")
      if k == ``seaLetItem then
        if !b.checks.isEmpty then throw (it, "sea_let after a sea_check")
        cur := some { b with lets := b.lets.push { ref := it, name := ⟨it[1]⟩, ty := ⟨it[3]⟩, rhs := ⟨it[5]⟩ } }
      else if k == ``seaCheckItem then
        cur := some { b with checks := b.checks.push (it, ⟨it[1]⟩) }
      else
        let t ← if k == ``seaBrItem then pure (TermS.br ⟨it[1]⟩ (it[2].getArgs.map (⟨·⟩)))
          else if k == ``seaCondItem then pure (TermS.cond ⟨it[1]⟩ (callOf it[2]) (callOf it[3]))
          else if k == ``seaHaltItem then pure TermS.halt
          else if k == ``seaUnreachableItem then pure TermS.unreachable
          else throw (it, s!"unknown item {k}")
        blocks := blocks.push { b with term := t, termRef := it }
        cur := none
  if let some b := cur then throw (b.ref, "a block without a terminator")
  return blocks

/-! ## The macro path -/

/-- The call of block `f` in namespace `ns`. -/
def callStx (ns : Name) (c : Ident × Array Ident) : Term :=
  Syntax.mkApp (mkIdent (`_root_ ++ ns ++ c.1.getId)) (c.2.map fun i => ⟨i.raw⟩)

def termStx (ns : Name) : TermS → MacroM Term
  | .br f args => pure (callStx ns (f, args))
  | .cond c a b => `(@cond (Except SeaBed.Outcome Unit) $c $(callStx ns a) $(callStx ns b))
  | .halt => `(@Except.ok SeaBed.Outcome Unit Unit.unit)
  | .unreachable => `(@Except.error SeaBed.Outcome Unit SeaBed.Outcome.blocked)

/-- The `def` of a block (`computable` unless `nc`). -/
def blockDef (ns : Name) (b : BlockS) (nc : Bool := false) : MacroM Command := do
  let mut body ← termStx ns b.term
  let n := b.checks.size
  if n > 0 then body ← `(SeaBed.Passive.chk $(mkIdent (checkName n)) $body)
  for j in [0:n] do
    let i := n - j
    let g : Term := ⟨b.checks[i - 1]!.2⟩
    let rhs ← if i == 1 then pure g else `(SeaBed.Passive.chk $(mkIdent (checkName (i - 1))) $g)
    body ← `(have $(mkIdent (checkName i)) : Except SeaBed.Outcome Unit := $rhs; $body)
  for l in b.lets.reverse do
    body ← `(have $(l.name) : $(l.ty) := $(l.rhs); $body)
  let bs ← b.binders.mapM fun (x, ty) => `(bracketedBinder| ($x : $ty))
  let id := mkIdent (`_root_ ++ ns ++ b.name.getId)
  if nc then `(noncomputable def $id $bs* : Except SeaBed.Outcome Unit := $body)
  else `(def $id $bs* : Except SeaBed.Outcome Unit := $body)

/-- The macro: the items of a `sea_passive` command as `def`s, one per
block, in namespace `ns`. -/
def expandPassive (ns : Name) (items : Array Syntax) : MacroM (Array Command) := do
  let blocks ← match parseBlocks items with
    | .ok bs => pure bs
    | .error (ref, msg) => Macro.throwErrorAt ref msg
  blocks.mapM (blockDef ns)

/-! ## The manual elaborator -/

/-- One argument of a right-hand side, as the template key sees it. -/
inductive ArgK where
  /-- Operand `j` (by first occurrence). -/
  | op (j : Nat)
  /-- A static literal, by its text. -/
  | stat (s : String)
  /-- A constant. -/
  | cnst (n : Name)
  /-- A value literal of type `Nat`, or `String`. -/
  | natv
  | strv
  deriving BEq, Hashable

/-- A template key. `head` is anonymous for a right-hand side that is a
single name. -/
structure Key where
  head : Name
  args : Array ArgK
  opTys : Array Expr
  letTy : Expr
  deriving BEq, Hashable

/-- A template: its body over the operands and then the value literals
(loose bound variables, the last one `#0`), and the height of its
constants. -/
structure Tmpl where
  body : Expr
  height : UInt32

/-- A binder in scope in the block: its de Bruijn level, type and type
syntax. -/
structure Bnd where
  level : Nat
  ty : Expr
  tyStx : Term
  deriving Inhabited

/-- The first item of a key, kept for the check against Lean. -/
structure KeyItem where
  ref : Syntax
  rhs : Term
  letTyStx : Term
  /-- The operands: name and type syntax. -/
  ops : Array (Ident × Term)
  /-- The template instantiated with this item, closed over its
  operands (named as in the item), and its type. -/
  value : Expr
  type : Expr

/-- The position info of a head constant: per explicit argument, whether
a later type depends on it, and its type when it is a constant. -/
abbrev HeadInfo := Array (Bool × Option Name)

structure BuildState where
  tmpls : Std.HashMap Key Tmpl := {}
  keyItems : Array KeyItem := #[]
  types : Std.HashMap String (Expr × UInt32) := {}
  heads : Std.HashMap Name HeadInfo := {}
  nats : Std.HashMap Nat Expr := {}
  /-- Callees: block name ↦ (const, parameter types, height). -/
  blocks : Std.HashMap Name (Name × Array Expr × UInt32) := {}
  items : Nat := 0
  mutate : String := ""
  mutated : Bool := false
  tmplMs : Nat := 0

abbrev BuildM := StateRefT BuildState TermElabM

/-- A key for a syntax tree that ignores positions. -/
partial def stxKey (stx : Syntax) : String :=
  match stx with
  | .atom _ v => v
  | .ident _ _ n _ => n.toString
  | .node _ k args => "(" ++ k.toString ++ " " ++ " ".intercalate (args.map stxKey).toList ++ ")"
  | .missing => "?"

/-- Elaborate a closed term with Lean's elaborator, no errors turned into
`sorry`, no metavariables left. -/
def elabClosed (stx : Syntax) (ty? : Option Expr) (asType := true) : TermElabM Expr :=
  withCurrHeartbeats <| Term.withoutErrToSorry do
    let e ← match ty? with
      | some ty => elabTermEnsuringType stx ty
      | none => if asType then elabType stx else elabTerm stx none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasLevelParam || e.hasSorry || e.hasFVar then
      throwErrorAt stx "sea_passive: not closed (metavariables, level parameters, sorry or free variables): {e}"
    return e

/-- A type of the program, elaborated once per text. -/
def typeOf (stx : Term) : BuildM (Expr × UInt32) := do
  let k := stxKey stx
  if let some r := (← get).types[k]? then return r
  let e ← elabClosed stx none
  let r := (e, getMaxHeight (← getEnv) e)
  modify fun s => { s with types := s.types.insert k r }
  return r

def natLit (n : Nat) : BuildM Expr := do
  if let some e := (← get).nats[n]? then return e
  let l := mkRawNatLit n
  let e := mkApp3 (Lean.mkConst ``OfNat.ofNat [Level.zero]) (Lean.mkConst ``Nat) l (mkApp (Lean.mkConst ``instOfNatNat) l)
  modify fun s => { s with nats := s.nats.insert n e }
  return e

def headInfo (n : Name) : BuildM HeadInfo := do
  if let some h := (← get).heads[n]? then return h
  let some ci := (← getEnv).find? n | throwError "sea_passive: unknown constant {n}"
  let mut ty := ci.type
  let mut out := #[]
  repeat
    match ty with
    | .forallE _ d b _ =>
      let dom := match d with
        | .const c [] => some c
        | _ => none
      out := out.push (b.hasLooseBVar 0, dom)
      ty := b
    | _ => break
  modify fun s => { s with heads := s.heads.insert n out }
  return out

/-- The analysis of a right-hand side: key arguments, operands (name,
level), value literals (as terms), and the syntax for the template
(value literals replaced by names `litJ`). -/
structure Rhs where
  head : Name
  args : Array ArgK := #[]
  ops : Array (Ident × Bnd) := #[]
  lits : Array Expr := #[]
  litTys : Array Name := #[]
  tmplStx : Syntax
  cnstPos : Array (Nat × Name) := #[]

def constIdent (env : Environment) (id : Syntax) : Option Name :=
  let n := id.getId
  if n.hasMacroScopes || !env.contains n then none else some n

/-- Analyse a right-hand side against the scope. -/
def analyze (scope : Std.HashMap Name Bnd) (rhs : Syntax) : BuildM Rhs := do
  let env ← getEnv
  let operand (r : Rhs) (id : Syntax) : BuildM (Rhs × Nat) := do
    let n := id.getId
    let some b := scope[n]? | throwErrorAt id "sea_passive: {n} is not bound before this item"
    match r.ops.findIdx? (·.1.getId == n) with
    | some j => return (r, j)
    | none => return ({ r with ops := r.ops.push (⟨id⟩, b) }, r.ops.size)
  if rhs.isIdent then
    let n := rhs.getId
    if isReserved n then
      let (r, j) ← operand { head := .anonymous, tmplStx := rhs } rhs
      return { r with args := #[.op j] }
    match constIdent env rhs with
    | some c => return { head := c, tmplStx := rhs }
    | none => throwErrorAt rhs "sea_passive: {n} is neither a name bound in the block nor a fully qualified constant"
  unless rhs.isOfKind ``Lean.Parser.Term.app do
    throwErrorAt rhs "sea_passive: a right-hand side is a name or `@f a₁ … aₙ`"
  let fn := rhs[0]
  unless fn.isOfKind ``Lean.Parser.Term.explicit && fn[1].isIdent do
    throwErrorAt fn "sea_passive: the function is `@` and a fully qualified constant"
  let some head := constIdent env fn[1]
    | throwErrorAt fn "sea_passive: {fn[1].getId} is not a fully qualified constant"
  let info ← headInfo head
  let argStx := rhs[1].getArgs
  if argStx.size > info.size then
    throwErrorAt rhs "sea_passive: {head} applied to more arguments than its type shows"
  let mut r : Rhs := { head, tmplStx := rhs }
  let mut newArgs := argStx
  for h : i in [0:argStx.size] do
    let a := argStx[i]
    let (dep, dom) := info[i]!
    if a.isIdent then
      if isReserved a.getId then
        let (r', j) ← operand r a
        r := { r' with args := r'.args.push (.op j) }
      else match constIdent env a with
        | some c => r := { r with args := r.args.push (.cnst c), cnstPos := r.cnstPos.push (i, c) }
        | none => throwErrorAt a "sea_passive: {a.getId} is neither a name bound in the block nor a fully qualified constant"
    else if let some n := a.isNatLit? then
      if !dep && dom == some ``Nat then
        newArgs := newArgs.set! i (mkIdent (Name.mkSimple s!"lit{r.lits.size}"))
        r := { r with args := r.args.push .natv, lits := r.lits.push (← natLit n),
                      litTys := r.litTys.push ``Nat }
      else r := { r with args := r.args.push (.stat (toString n)) }
    else if let some s := a.isStrLit? then
      if !dep && dom == some ``String then
        newArgs := newArgs.set! i (mkIdent (Name.mkSimple s!"lit{r.lits.size}"))
        r := { r with args := r.args.push .strv, lits := r.lits.push (mkStrLit s),
                      litTys := r.litTys.push ``String }
      else r := { r with args := r.args.push (.stat s.quote) }
    else throwErrorAt a "sea_passive: an argument is a name, a constant or a literal"
  return { r with tmplStx := rhs.setArg 1 (mkNullNode newArgs) }

/-- Elaborate the template of a key from its first item. -/
def mkTmpl (ref : Syntax) (r : Rhs) (letTy : Expr) : BuildM Tmpl := do
  let t0 ← IO.monoMsNow
  let opDecls := r.ops.map fun (id, b) => (id.getId, fun (_ : Array Expr) => pure b.ty)
  let litDecls := r.litTys.mapIdx fun j c =>
    (Name.mkSimple s!"lit{j}", fun (_ : Array Expr) => pure (Lean.mkConst c))
  let mutate := (← get).mutate
  let body ← withRef ref <| withLCtx {} {} <| withLocalDeclsD (opDecls ++ litDecls) fun xs => do
    let v ← elabTmpl r.tmplStx letTy xs
    -- the head and the constant arguments must be the constants named
    if !r.head.isAnonymous then
      unless v.getAppFn.isConstOf r.head do
        throwErrorAt ref "sea_passive: {r.head} elaborates to {v.getAppFn}"
      let args := v.getAppArgs
      for (i, c) in r.cnstPos do
        unless (args[i]?.map (·.isConstOf c)).getD false do
          throwErrorAt ref "sea_passive: argument {i} is not the constant {c}"
    let mut xs := xs
    if mutate == "tmplswap" then
      if let some j := (List.range r.ops.size).find? fun j =>
          j + 1 < r.ops.size && r.ops[j]!.2.ty == r.ops[j + 1]!.2.ty then
        xs := (xs.set! j xs[j + 1]!).set! (j + 1) xs[j]!
    pure (v.abstract xs)
  let t1 ← IO.monoMsNow
  modify fun s => { s with tmplMs := s.tmplMs + (t1 - t0) }
  return { body, height := getMaxHeight (← getEnv) body }
where
  /-- `elabClosed` in a context of operands. -/
  elabTmpl (stx : Syntax) (ty : Expr) (xs : Array Expr) : TermElabM Expr :=
    withCurrHeartbeats <| Term.withoutErrToSorry do
      let e ← elabTermEnsuringType stx ty
      synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar || e.hasLevelParam || e.hasSorry then
        throwErrorAt stx "sea_passive: the template is not closed (metavariables, level parameters or sorry): {e}"
      let fvs := xs.map (·.fvarId!)
      if (e.find? fun x => x.isFVar && !fvs.contains x.fvarId!).isSome then
        throwErrorAt stx "sea_passive: the template has a free variable other than its operands"
      return e

/-- Build one right-hand side at de Bruijn depth `depth`. Returns the
value and the template's height. -/
def buildRhs (scope : Std.HashMap Name Bnd) (depth : Nat) (ref : Syntax) (rhs : Term)
    (letTyStx : Term) (letTy : Expr) (isCheck : Bool) : BuildM (Expr × UInt32) := do
  let r ← analyze scope rhs
  let mutate := (← get).mutate
  -- mutation `table`: the first check reading `tK` (K ≥ 1) reads the table before it
  let mut r := r
  if mutate == "table" && isCheck && !(← get).mutated then
    for j in [0:r.ops.size] do
      let (id, _) := r.ops[j]!
      if let .str .anonymous s := id.getId then
        if s.startsWith "t" && s.length > 1 then
          let k := (s.drop 1).toString.toNat!
          let prev := if k == 1 then `t else Name.mkSimple s!"t{k - 1}"
          if let some b := scope[prev]? then
            r := { r with ops := r.ops.set! j (id, b) }
            modify fun s => { s with mutated := true }
            break
  let opTys := r.ops.map (·.2.ty)
  let key : Key := { head := r.head, args := r.args, opTys, letTy }
  let tmpl ← match (← get).tmpls[key]? with
    | some t => pure t
    | none =>
      let t ← mkTmpl ref r letTy
      modify fun s => { s with tmpls := s.tmpls.insert key t }
      -- keep the first item for the check against Lean
      let n := r.ops.size
      let lam := (List.range n).toArray.map fun j => mkBVar (n - 1 - j)
      let mut v := t.body.instantiateRev (lam ++ r.lits)
      let mut ty := letTy
      for j in [0:n] do
        let (id, b) := r.ops[n - 1 - j]!
        v := .lam id.getId b.ty v .default
        ty := .forallE id.getId b.ty ty .default
      let ki : KeyItem := { ref, rhs, letTyStx, ops := r.ops.map (fun (id, b) => (id, b.tyStx)),
                            value := v, type := ty }
      modify fun s => { s with keyItems := s.keyItems.push ki }
      pure t
  let mut opArgs := r.ops.map fun (_, b) => mkBVar (depth - 1 - b.level)
  -- mutation `swap`: the first item with two operands of one type
  if mutate == "swap" && !(← get).mutated then
    if let some j := (List.range r.ops.size).find? fun j =>
        j + 1 < r.ops.size && opTys[j]! == opTys[j + 1]! && r.ops[j]!.1.getId != r.ops[j + 1]!.1.getId then
      opArgs := (opArgs.set! j opArgs[j + 1]!).set! (j + 1) opArgs[j]!
      modify fun s => { s with mutated := true }
  -- a right-hand side that is an operand must have the let's type
  if r.head.isAnonymous && !(opTys[0]! == letTy) then
    throwErrorAt ref "sea_passive: the operand's type is not the let's type"
  modify fun s => { s with items := s.items + 1 }
  return (tmpl.body.instantiateRev (opArgs ++ r.lits), tmpl.height)

/-- The glue terms, elaborated once by Lean from the macro path's text. -/
structure Glue where
  exc : Expr
  excStx : Term
  halt : Expr
  unreachable : Expr
  condPre : Expr
  chk : Expr
  heightExc : UInt32
  heightHalt : UInt32
  heightUnr : UInt32
  heightCond : UInt32
  heightChk : UInt32

def mkGlue : TermElabM Glue := do
  let excStx ← `(Except SeaBed.Outcome Unit)
  let exc ← elabClosed excStx none
  let halt ← elabClosed (← `(@Except.ok SeaBed.Outcome Unit Unit.unit)) (some exc)
  let unreachable ← elabClosed (← `(@Except.error SeaBed.Outcome Unit SeaBed.Outcome.blocked)) (some exc)
  let condPre ← elabClosed (← `(@cond (Except SeaBed.Outcome Unit))) none (asType := false)
  let chk := Lean.mkConst ``SeaBed.Passive.chk
  let env ← getEnv
  return { exc, excStx, halt, unreachable, condPre, chk,
           heightExc := getMaxHeight env exc, heightHalt := getMaxHeight env halt,
           heightUnr := getMaxHeight env unreachable, heightCond := getMaxHeight env condPre,
           heightChk := getMaxHeight env chk }

/-- Build the def of one block: its name, type, value and hints height. -/
def buildBlock (ns : Name) (g : Glue) (b : BlockS) : BuildM (Name × Expr × Expr × UInt32) := do
  let mut scope : Std.HashMap Name Bnd := {}
  let mut h : UInt32 := g.heightExc
  let mut names : Array Name := #[]
  let mut tys : Array Expr := #[]
  let mut vals : Array Expr := #[]
  let bind (scope : Std.HashMap Name Bnd) (id : Ident) (b : Bnd) : BuildM (Std.HashMap Name Bnd) := do
    let n := id.getId
    unless isReserved n do throwErrorAt id "sea_passive: {n} is not a name of the reserved class"
    if scope.contains n then throwErrorAt id "sea_passive: {n} is bound twice"
    return scope.insert n b
  for (x, tyStx) in b.binders do
    let (ty, th) ← typeOf tyStx
    h := max h th
    scope ← bind scope x { level := names.size, ty, tyStx }
    names := names.push x.getId
    tys := tys.push ty
  let nParams := names.size
  for l in b.lets do
    let (ty, th) ← typeOf l.ty
    let (v, vh) ← buildRhs scope names.size l.ref l.rhs l.ty ty false
    -- mutation `width`: the first `BitVec n` let gets the type `BitVec (2 * n)` in its
    -- `have` node (its uses still see `BitVec n`)
    let mut tyNode := ty
    if (← get).mutate == "width" && !(← get).mutated && ty.isAppOfArity ``BitVec 1 then
      if let some n := ty.appArg!.nat? then
        tyNode := mkApp (Lean.mkConst ``BitVec) (← natLit (2 * n))
        modify fun s => { s with mutated := true }
    h := max h (max th vh)
    scope ← bind scope l.name { level := names.size, ty, tyStx := l.ty }
    names := names.push l.name.getId
    tys := tys.push tyNode
    vals := vals.push v
  -- the checks: `k1 := g1`, `kI := chk k(I-1) gI`
  for h' : i in [0:b.checks.size] do
    let (ref, gStx) := b.checks[i]
    let (gv, gh) ← buildRhs scope names.size ref ⟨gStx⟩ g.excStx g.exc true
    h := max h gh
    let v := if i == 0 then gv else
      mkApp2 g.chk (mkBVar 0) gv
    if i > 0 then h := max h g.heightChk
    names := names.push (checkName (i + 1))
    tys := tys.push g.exc
    vals := vals.push v
  let depth := names.size
  let arg (id : Ident) : BuildM (Expr × Expr) := do
    let some bd := scope[id.getId]? | throwErrorAt id "sea_passive: {id.getId} is not bound in the block"
    return (mkBVar (depth - 1 - bd.level), bd.ty)
  let call (c : Ident × Array Ident) : BuildM (Expr × UInt32) := do
    let some (cn, ptys, ch) := (← get).blocks[c.1.getId]?
      | throwErrorAt c.1 "sea_passive: {c.1.getId} is not a block defined before this one"
    if ptys.size != c.2.size then
      throwErrorAt c.1 "sea_passive: {c.1.getId} takes {ptys.size} arguments, not {c.2.size}"
    let mut as := #[]
    for h : j in [0:c.2.size] do
      let (e, ty) ← arg c.2[j]
      unless ty == ptys[j]! do throwErrorAt c.2[j] "sea_passive: argument {j} of {c.1.getId} has another type"
      as := as.push e
    return (mkAppN (Lean.mkConst cn) as, ch)
  let (tm, th) ← match b.term with
    | .halt => pure (g.halt, g.heightHalt)
    | .unreachable => pure (g.unreachable, g.heightUnr)
    | .br f args => call (f, args)
    | .cond c x y =>
      let (ce, cty) ← arg c
      unless cty.isConstOf ``Bool do throwErrorAt c "sea_passive: the condition is not a Bool"
      let (xe, xh) ← call x
      let (ye, yh) ← call y
      pure (mkApp3 g.condPre ce xe ye, max g.heightCond (max xh yh))
  h := max h th
  let mut e := if b.checks.isEmpty then tm else mkApp2 g.chk (mkBVar 0) tm
  if !b.checks.isEmpty then h := max h g.heightChk
  for j in [0:vals.size] do
    let i := names.size - 1 - j
    e := .letE names[i]! tys[i]! vals[i - nParams]! e true
  let mut ty := g.exc
  for j in [0:nParams] do
    let i := nParams - 1 - j
    e := .lam names[i]! tys[i]! e .default
    ty := .forallE names[i]! tys[i]! ty .default
  let cn := ns ++ b.name.getId
  if (← get).blocks.contains b.name.getId then
    throwErrorAt b.name "sea_passive: block {b.name.getId} is defined twice"
  modify fun s => { s with blocks := s.blocks.insert b.name.getId (cn, tys.extract 0 nParams, h + 1) }
  return (cn, ty, e, h + 1)

/-- Check each template key against Lean's elaborator on its first
item, as a one-item `def`. -/
def checkKeys (items : Array KeyItem) : CommandElabM Unit := do
  let name := `SeaBed.Passive.Elab.keyCheck
  for it in items do
    let bs ← it.ops.mapM fun (x, ty) => `(bracketedBinder| ($x : $ty))
    let cmd ← `(noncomputable def $(mkIdent (`_root_ ++ name)) $bs* : $(it.letTyStx) := $(it.rhs))
    let (ok, msg) ← withoutModifyingEnv do
      let saved := (← get).messages
      modify fun s => { s with messages := {} }
      withScope (fun sc => { sc with opts := (Lean.Elab.async.set sc.opts false) }) do
        withRef it.ref (elabCommand cmd)
      let fresh := (← get).messages
      modify fun s => { s with messages := saved ++ fresh }
      if fresh.hasErrors then
        return (false, m!"Lean's elaborator rejects the item")
      let some (.defnInfo d) := (← getEnv).find? name
        | return (false, m!"no definition from Lean's elaborator")
      if !d.value.equal it.value then
        return (false, m!"value differs:{indentExpr d.value}\nmanual:{indentExpr it.value}")
      if !d.type.equal it.type then
        return (false, m!"type differs:{indentExpr d.type}\nmanual:{indentExpr it.type}")
      return (true, m!"")
    unless ok do throwErrorAt it.ref "sea_passive: the template of this item differs from Lean's elaboration: {msg}"

/-- The manual elaborator: build, check the keys, add the defs. -/
def elabManual (ns : Name) (items : Array Syntax) : CommandElabM Unit := do
  let opts ← getOptions
  let blocks ← match parseBlocks items with
    | .ok bs => pure bs
    | .error (ref, msg) => throwErrorAt ref "sea_passive: {msg}"
  let t0 ← IO.monoMsNow
  let (decls, st) ← liftTermElabM do
    let g ← mkGlue
    let run : BuildM (Array (Name × Expr × Expr × UInt32)) := blocks.mapM (buildBlock ns g)
    run.run { mutate := sea_passive.mutate.get opts }
  let t1 ← IO.monoMsNow
  checkKeys st.keyItems
  let t2 ← IO.monoMsNow
  let compile := sea_passive.compile.get opts
  for (name, type, value, hgt) in decls do
    liftCoreM <| withCurrHeartbeats do
      let decl := Declaration.defnDecl
        (mkDefinitionValEx name [] type value (.regular hgt) .safe [name])
      addDecl decl
      if compile then compileDecl decl
      else modifyEnv (addNoncomputable · name)
      enableRealizationsForConst name
  let t3 ← IO.monoMsNow
  if sea_passive.stats.get opts then
    logInfo m!"sea_passive {ns}: {blocks.size} blocks, {st.items} items, {st.tmpls.size} keys; build {t1 - t0} ms (templates {st.tmplMs} ms), key check {t2 - t1} ms, addDecl {t3 - t2} ms"

/-- Rename the constants `ref ++ b` to `ns ++ b`. -/
def renameRefs (ref ns : Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => match n.replacePrefix ref ns with
      | n' => if n' == n then none else some (.const n' ls)
    | _ => none

/-- Compare the defs of the two paths. -/
def compareDefs (ref ns : Name) (names : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut bad : Array MessageData := #[]
  for b in names do
    let (some (.defnInfo r), some (.defnInfo m)) := (env.find? (ref ++ b), env.find? (ns ++ b))
      | bad := bad.push m!"{b}: missing"; continue
    let hints := match r.hints, m.hints with
      | .regular x, .regular y => x == y
      | .opaque, .opaque | .abbrev, .abbrev => true
      | _, _ => false
    let rv := renameRefs ref ns r.value
    let rt := renameRefs ref ns r.type
    let all := r.all.map fun n => n.replacePrefix ref ns
    unless rv.equal m.value && rt.equal m.type && hints && r.levelParams == m.levelParams &&
        r.safety == m.safety && all == m.all do
      bad := bad.push m!"{b}: value {rv.equal m.value}, type {rt.equal m.type}, hints {hints}, \
        levels {r.levelParams == m.levelParams}, safety {r.safety == m.safety}, all {all == m.all}"
  unless bad.isEmpty do
    throwError "sea_passive: the macro path and the manual elaborator differ:{indentD (MessageData.joinSep bad.toList Format.line)}"
  logInfo m!"sea_passive {ns}: {names.size} blocks, macro path and manual elaborator equal"

/-- Options without the unused-variable linter (the macro path binds `o`
and `t` in every block, used or not). -/
def noLint (o : Options) : Options := Linter.linter.unusedVariables.set o false

@[command_elab seaPassive] def elabSeaPassive : CommandElab := fun stx => do
  let ns := stx[1].getId
  let items := stx[2].getArgs
  match sea_passive.mode.get (← getOptions) with
  | "manual" => elabManual ns items
  | "lean" =>
    withScope (fun sc => { sc with opts := noLint sc.opts }) do
      for d in ← liftMacroM (expandPassive ns items) do elabCommand d
  | "diff" =>
    let ref := ns ++ `ref
    withScope (fun sc => { sc with opts := noLint (Lean.Elab.async.set sc.opts false) }) do
      for d in ← liftMacroM (expandPassive ref items) do elabCommand d
      elabManual ns items
    let names := match parseBlocks items with
      | .ok bs => bs.map (·.name.getId)
      | .error _ => #[]
    compareDefs ref ns names
  | m => throwError "sea_passive: unknown sea_passive.mode {m}"

end SeaBed.Passive.Elab
