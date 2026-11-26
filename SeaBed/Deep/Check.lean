import SeaBed.Deep.Gen
import SeaBed.Deep.Denote

/-!
# From the syntax to the core: resolve and check

`checkProgram` turns a parsed `sea.program` into a `Prog`: every SSA
value gets a slot, every block an index (the entry is 0), and every op
is decoded into a `PureOp` or an `EffOp`. It accepts what the generator
(`SeaBed.Deep.Gen`) accepts and reports the same problems: unsupported
types and ops, an update without `inplace`, a loop, a value used where
it is not defined. Asserts are numbered as the generator numbers them,
so a denotation and a generated program fail with the same
`Outcome.failed k`.

Only the reachable blocks are decoded (with a loop, every block, so that
all problems are reported at once), as in the generator; the types of all
values are checked.
-/

namespace SeaBed.Deep

/-- The pure op or op with an effect of a non-terminator op, with its
operands. -/
inductive Decoded where
  | pure (op : PureOp)
  | eff (op : EffOp)
  | none

/-- The `BinK` of a sea op name and its `i1` form, if any. -/
def binK : String → Option (BinK × Option BoolK)
  | "sea.add" => some (.add, some .xor)
  | "sea.sub" => some (.sub, some .xor)
  | "sea.mul" => some (.mul, some .and)
  | "sea.and" => some (.and, some .and)
  | "sea.or" => some (.or, some .or)
  | "sea.xor" => some (.xor, some .xor)
  | "sea.shl" => some (.shl, none)
  | "sea.lshr" => some (.lshr, none)
  | "sea.urem" => some (.urem, none)
  | "sea.udiv" => some (.udiv, none)
  | "sea.sdiv" => some (.sdiv, none)
  | "sea.srem" => some (.srem, none)
  | "sea.ashr" => some (.ashr, none)
  | "sea.umin" => some (.umin, none)
  | "sea.umax" => some (.umax, none)
  | "sea.smin" => some (.smin, none)
  | "sea.smax" => some (.smax, none)
  | _ => none

def ovfK : String → Option OvfK
  | "sea.uaddo" => some .uadd
  | "sea.saddo" => some .sadd
  | "sea.usubo" => some .usub
  | "sea.ssubo" => some .ssub
  | "sea.umulo" => some .umul
  | "sea.smulo" => some .smul
  | _ => none

def predOf : String → Sea.Pred
  | "eq" => .eq | "ne" => .ne | "slt" => .slt | "sle" => .sle | "sgt" => .sgt
  | "sge" => .sge | "ult" => .ult | "ule" => .ule | "ugt" => .ugt | _ => .uge

/-- The width of an integer operand, an `i1` counting as 1. -/
def opndWidth (v : String) : GenM Nat := do
  match ← tyOf v with
  | .int w => return w
  | t => problem s!"an operand of type {t} where an integer is needed"; return 0

/-- A size or length operand (`asU64` of the generator). -/
def checkU64 (v : String) : GenM Unit := do
  match ← tyOf v with
  | .int w => if w > 64 then problem s!"a {w}-bit size operand"
  | t => problem s!"an operand of type {t} where an integer is needed"

/-- Decode one non-terminator op; the cases and problems are those of the
generator's `opStmt`. -/
def decodeOp (op : Op) : GenM Decoded := do
  let o (i : Nat) : String := op.operands[i]?.getD "?"
  let rty := op.resultTypes[0]?.getD (.other "()")
  let isBool := rty == .int 1
  let name := op.name
  if let some (k, bk) := binK name then
    if (← tyOf (o 0)) == .int 1 then
      match bk with
      | some b => return .pure (.boolBin b)
      | none => problem s!"{name} on i1"; return .none
    return .pure (.bin k (← intWidth rty name))
  if let some k := ovfK name then
    if (← tyOf (o 0)) == .int 1 then problem s!"{name} on i1"
    return .pure (.ovf k (← opndWidth (o 0)))
  match name with
  | "sea.const" =>
    match op.attr? "value", rty with
    | some (.int v _), .int w => return .pure (.const (Val.ofInt w v))
    | _, _ => problem s!"sea.const of {rty}"; return .none
  | "sea.icmp" =>
    let some p := (op.intAttr? "predicate").bind predName
      | problem "sea.icmp without a known predicate"; return .none
    if (← tyOf (o 0)) == .int 1 && (p == "eq" || p == "ne") then
      return .pure (.boolCmp (p == "ne"))
    return .pure (.icmp (predOf p) (← opndWidth (o 0)))
  | "sea.select" =>
    match rty with
    | .int 1 => return .pure (.select .bool)
    | .int w => return .pure (.select (.bv w))
    | .ptr _ => return .pure (.select .ptr)
    | .mem .. => return .pure (.select .mem)
    | t => problem s!"sea.select of {t}"; return .none
  | "sea.zext" | "sea.sext" =>
    let w ← intWidth rty name
    if w == 1 then problem s!"{name} to i1"
    let s ← opndWidth (o 0)
    return .pure (if name == "sea.zext" then .zext s w else .sext s w)
  | "sea.trunc" =>
    let w ← intWidth rty name
    let s ← opndWidth (o 0)
    if w == 1 then return .pure (.truncBool s)
    return .pure (.trunc s w)
  | "sea.bswap" =>
    if isBool then problem s!"{name} on i1"
    return .pure (.bswap (← intWidth rty name))
  | "sea.fshl" | "sea.fshr" =>
    if isBool then problem s!"{name} on i1"
    let w ← intWidth rty name
    return .pure (if name == "sea.fshl" then .fshl w else .fshr w)
  | "sea.ctpop" =>
    if isBool then return .pure .ctpopBool
    return .pure (.ctpop (← intWidth rty name))
  | "sea.concat" => return .pure (.concat (← opndWidth (o 0)) (← opndWidth (o 1)))
  | "sea.extract" =>
    let w ← intWidth rty name
    let some low := op.intAttr? "low"
      | problem "sea.extract without an integer low"; return .none
    let s ← opndWidth (o 0)
    if w == 1 then return .pure (.extractBool s low.toNat)
    return .pure (.extract s low.toNat w)
  | "sea.nondet" =>
    let s ← siteOf op
    if isBool then return .eff (.nondetBool s)
    return .eff (.nondet (← intWidth rty name) s)
  | "sea.assume" => return .eff .assume
  | "sea.assert" =>
    let k := (← get).asserts
    modify fun s => { s with asserts := k + 1 }
    return .eff (.check k)
  | "sea.ptr.null" => return .pure .ptrNull
  | "sea.ptr.add" => checkU64 (o 1); return .pure .ptrAdd
  | "sea.ptr.base" => return .pure .ptrBase
  | "sea.ptr.index" =>
    let some c := op.intAttr? "offset"
      | problem "sea.ptr.index without an integer offset"; return .none
    let strides := match op.attr? "strides" with
      | some (.array _ vs) => vs
      | _ => #[]
    if strides.size + 1 != op.operands.size then
      problem "sea.ptr.index: strides do not match the indices"
    for i in [1:op.operands.size] do
      match ← tyOf (o i) with
      | .int w => if w > 64 then problem "sea.ptr.index: an index wider than 64 bits"
      | t => problem s!"sea.ptr.index: an index of type {t}"
    return .pure (.ptrIndex strides.toList c)
  | "sea.ptr.cmp" =>
    let some p := (op.intAttr? "predicate").bind predName
      | problem "sea.ptr.cmp without a known predicate"; return .none
    if p == "eq" then return .pure .ptrEq
    if p == "ne" then return .pure .ptrNe
    return .eff (.ptrCmp (predOf p))
  | "sea.ptr.dereferenceable" => checkU64 (o 1); return .eff .ptrDeref
  | "sea.ptr.nondet" => return .eff (.ptrNondet (← siteOf op))
  | "sea.ptr.to_int" =>
    if rty != .int 64 then problem s!"sea.ptr.to_int to {rty}"
    return .eff .ptrToInt
  | "sea.ptr.from_int" =>
    if (← tyOf (o 0)) != .int 64 then problem "sea.ptr.from_int of a non-i64"
    return .eff .ptrFromInt
  | "sea.global" =>
    let some (.sym n) := op.attr? "name"
      | problem "sea.global without a symbol name"; return .none
    let some size := op.intAttr? "size"
      | problem "sea.global without an integer size"; return .none
    return .eff (.global n (BitVec.ofInt 64 size))
  | "sea.func_addr" =>
    let some (.sym n) := op.attr? "name"
      | problem "sea.func_addr without a symbol name"; return .none
    return .eff (.funcAddr n)
  | "sea.alloca" => checkU64 (o 0); return .eff (.alloca (← siteOf op))
  | "sea.malloc" => checkU64 (o 0); return .eff (.malloc (← siteOf op))
  | "sea.mem.nondet" => return .eff (.memNondet (← siteOf op))
  | "sea.load" =>
    match rty with
    | .ptr 64 => return .eff .loadPtr
    | .int w =>
      if w % 8 != 0 || w == 0 then problem s!"sea.load of i{w}"
      return .eff (.load (w / 8))
    | t => problem s!"sea.load of {t}"; return .none
  | "sea.store" =>
    needInplace op
    let tr := op.hasAttr "tracked"
    match ← tyOf (o 2) with
    | .ptr 64 => return .eff (.storePtr tr)
    | .int w =>
      if w % 8 != 0 then problem s!"sea.store of i{w}"
      return .eff (.store (w / 8) tr)
    | t => problem s!"sea.store of {t}"; return .none
  | "sea.memset" =>
    needInplace op
    if (← tyOf (o 2)) != .int 8 then problem "sea.memset of a non-i8 value"
    checkU64 (o 3)
    return .eff (.memset (op.hasAttr "tracked"))
  | "sea.memmove" =>
    needInplace op
    checkU64 (o 4)
    return .eff (.memmove (op.hasAttr "tracked"))
  | "sea.memhavoc" =>
    needInplace op
    checkU64 (o 2)
    return .eff (.memhavoc (← siteOf op) (op.hasAttr "tracked"))
  | "sea.mem.is_modified" => return .pure .isModified
  | "sea.mem.reset_modified" =>
    needInplace op
    return .pure .resetModified
  | _ =>
    problem s!"unsupported op {name}"
    return .none

/-- The result of checking a program. -/
structure CheckResult where
  prog : Option Prog
  problems : Array String
  blocks : Nat

/-- Resolve and check a program (see the module docstring). -/
def checkProgram (p : Program) : CheckResult := Id.run do
  let act : GenM (Option Prog × Nat) := do
    let mut infos : Std.HashMap String BlockInfo := {}
    for b in p.blocks do
      infos := infos.insert b.label (← blockInfo b)
    let some entry := p.blocks[0]? | problem "a program without blocks"; return (none, 0)
    if !entry.args.isEmpty then problem "the entry block has arguments"
    for (v, t) in (← get).types.toList do
      if (leanTy t).isNone then problem s!"value %{v} of unsupported type {t}"
    let order ← match postorder infos entry.label with
      | .ok o => pure o
      | .error l => do problem s!"a loop through block {l}"; pure #[]
    -- free values (as in the generator): a use not defined on every path
    let mut free : Std.HashMap String (Array String) := {}
    for l in order do
      let bi := infos.get! l
      let mut fs : Std.HashSet String := {}
      for v in bi.uses do
        if !bi.defs.contains v then fs := fs.insert v
      for (s, _) in bi.succs do
        for v in free.getD s #[] do
          if !bi.defs.contains v then fs := fs.insert v
      free := free.insert l fs.toArray
    if !(free.getD entry.label #[]).isEmpty then
      problem s!"the entry block uses undefined values {sortNames (free.getD entry.label #[])}"
    let reach : Std.HashSet String :=
      Std.HashSet.ofArray (if order.isEmpty then p.blocks.map (·.label) else order)
    -- block indices: the reachable blocks in file order, the entry first
    let labels := p.blocks.filter (reach.contains ·.label) |>.map (·.label)
    let mut index : Std.HashMap String Nat := {}
    for l in labels do index := index.insert l index.size
    -- slots: block arguments and op results of the reachable blocks
    let mut slot : Std.HashMap String Nat := {}
    for b in p.blocks do
      if !reach.contains b.label then continue
      for (n, _) in b.args do slot := slot.insert n slot.size
      for op in b.ops do
        for r in op.results do slot := slot.insert r slot.size
    let sl (v : String) : Nat := slot.getD v 0
    let mut blocks : Array CBlock := #[]
    for b in p.blocks do
      if !reach.contains b.label then continue
      let mut body : Array Instr := #[]
      for op in b.ops.pop do
        let d ← decodeOp op
        let loc := locText op.loc
        let args := op.operands.toList.map sl
        let res := op.results[0]?
        let traced := match op.resultTypes[0]? with
          | some (.mem ..) | none => false
          | _ => true
        match d with
        | .pure pop =>
          match res with
          | some r => body := body.push (.pure (sl r) pop args traced loc)
          | none => problem s!"{op.name} without a result"
        | .eff eop => body := body.push (.eff (res.map sl) eop args traced loc)
        | .none => pure ()
      let args := b.args.zip (b.argLocs.map locText)
      let obs := (args.filter (fun ((_, t), _) => t matches .int _) ++
          args.filter (fun ((_, t), _) => t matches .ptr _)).map fun ((n, _), l) => (sl n, l)
      let term := b.ops.back?.getD default
      let bi := infos.get! b.label
      let idx (l : String) : Nat := index.getD l 0
      let t : Term := match term.name, bi.succs with
        | "sea.br", #[(s, as)] => .br (idx s) (as.toList.map sl)
        | "sea.cond_br", #[(s, as), (f, bs)] =>
          .condBr (sl (term.operands[0]?.getD "?")) (idx s) (as.toList.map sl) (idx f)
            (bs.toList.map sl)
        | "sea.unreachable", _ => .unreachable (locText term.loc)
        | _, _ => .halt (locText term.loc)
      blocks := blocks.push
        { params := b.args.toList.map (sl ·.1), observe := obs.toList, body := body.toList,
          term := t }
    if !(← get).errors.isEmpty then return (none, order.size)
    return (some { slots := slot.size, blocks }, order.size)
  let ((prog, nb), st) := act.run {}
  return { prog, problems := st.errors, blocks := nb }

/-- The denotation of a parsed program, or the problems that keep it
from having one in this slice. -/
def Program.denote (p : Program) : Except (Array String) (Sea Unit) :=
  let r := checkProgram p
  match r.prog with
  | some c => .ok c.denote
  | none => .error r.problems

end SeaBed.Deep
