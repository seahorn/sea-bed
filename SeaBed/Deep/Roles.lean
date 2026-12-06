-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Regions
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Which memory values are shadow memories

A shadow memory is a memory version whose Mem-SSA chain starts at
`sea.mem.const %v shadow` (sea-mlir 067e18ac, docs/design/ShadowMemories.md
section 1). Its accesses are no program accesses: no null, bounds or
liveness check, and offsets that do not wrap (`SeaBed.Shallow.KMem`). A
shadow memory has the same MLIR type as a data memory, so the role is a
property of the value, not of its type; sea-mlir computes it statically
(`MemoryRoles`, lib/Dialect/Sea/ShadowMemory.cpp), and sea-run refuses
before a run what that analysis refuses (`verifyShadowMemories`).

`markShadow` computes the same classes: the memory values linked by an
update (its memory operand and result), by a branch (an operand and the
block argument it goes to), and by `sea.loop` (an `iter` or `ins`
operand and the head argument, a `sea.loop.next` operand and the head
argument, a `sea.loop.exit` operand and the exit block's argument, the
arguments of the summary regions and the values they stand for). A
memmove's source is not linked to its destination. A class is shadow
when every root in it (`sea.mem.const`, `sea.mem.nondet`) is a shadow
`sea.mem.const`, data when none is (or it has no root), and mixed
otherwise. It refuses, with sea-mlir's kinds:

* `shadow.mixed-chain`: a class with a shadow root and a data root;
* `shadow.memmove-mixed`: a memmove between a shadow and a data memory;
* `shadow.pointer-cell`: a pointer-valued load or store of a shadow
  memory.

It also links the operands and the result of a `sea.select` of
memories, which sea-mlir's verifier does not admit (a select's operands
are register values), so that sea-bed never gives a select of a shadow
and a data memory a meaning.

The role is then written into the type: the type of every value of a
shadow class, wherever it appears (block arguments, results, operand
types), becomes `!sea.mem<..., shadow>` (`Ty.mem` with `shadow` after
the layout), so that the checker and the generator, which work from
types, give the value its own Lean type (`KMem`) and its accesses their
shadow meaning.
-/

namespace SeaBed.Deep

/-- Union-find over value names, union by size (no path compression:
the depth stays logarithmic). -/
structure UF where
  parent : Std.HashMap String String := {}
  size : Std.HashMap String Nat := {}

partial def UF.find (u : UF) (x : String) : String :=
  match u.parent.get? x with
  | some p => if p == x then x else u.find p
  | none => x

def UF.union (u : UF) (a b : String) : UF :=
  let ra := u.find a
  let rb := u.find b
  if ra == rb then u else
  let sa := u.size.getD ra 1
  let sb := u.size.getD rb 1
  if sa < sb then { parent := u.parent.insert ra rb, size := u.size.insert rb (sa + sb) }
  else { parent := u.parent.insert rb ra, size := u.size.insert ra (sa + sb) }

/-- Whether a type is a memory type. -/
def Ty.isMem : Ty → Bool
  | .mem .. => true
  | _ => false

/-- The layout text of a shadow memory's type (`Ty.mem`). -/
def shadowLayout (l : String) : String := if l.isEmpty then "shadow" else l ++ ", shadow"

/-- Whether a memory type carries the shadow mark, and its layout
without the mark. -/
def splitShadow (l : String) : Bool × String :=
  if l == "shadow" then (true, "")
  else if l.endsWith ", shadow" then (true, (l.dropEnd 8).toString)
  else (false, l)

/-- The operands of a branch-like terminator passed to each successor,
by position. -/
def branchArgs (op : Op) : Array (String × Array String) :=
  match op.name with
  | "sea.br" => #[(op.successors[0]?.getD "?", op.operands)]
  | "sea.cond_br" =>
    let nt := match op.attr? "operandSegmentSizes" with
      | some (.array _ vs) => ((vs[1]?).getD 0).toNat
      | _ => 0
    #[(op.successors[0]?.getD "?", op.operands.extract 1 (1 + nt)),
      (op.successors[1]?.getD "?", op.operands.extract (1 + nt) op.operands.size)]
  | _ => #[]

/-- The facts the classes are built from. -/
structure RoleScan where
  uf : UF := {}
  types : Std.HashMap String Ty := {}
  shadowRoots : Array String := #[]
  dataRoots : Array String := #[]

/-- Link two values when both are memories. -/
def RoleScan.link (s : RoleScan) (a b : String) : RoleScan :=
  match s.types.get? a, s.types.get? b with
  | some ta, some tb => if ta.isMem && tb.isMem then { s with uf := s.uf.union a b } else s
  | _, _ => s

/-- Record the types of a region's values, at every depth. -/
partial def scanTypes (bs : Array Block) (s : RoleScan) : RoleScan := Id.run do
  let mut s := s
  for b in bs do
    for (n, t) in b.args do s := { s with types := s.types.insert n t }
    for op in b.ops do
      for (r, t) in op.results.zip op.resultTypes do s := { s with types := s.types.insert r t }
      for r in op.regions do s := scanTypes r s
  return s

/-- The update ops: their memory operand and their result are one chain. -/
def updateOps : List String :=
  ["sea.store", "sea.memset", "sea.memmove", "sea.memhavoc", "sea.mem.fill", "sea.box.set",
   "sea.mem.reset_modified"]

/-- Link the values of a region (`bs`), with the head arguments and exit
blocks of the loop whose body it is, if any. -/
partial def scanLinks (bs : Array Block) (loopHead : Option (Array String))
    (loopExits : Array (Array String)) (s : RoleScan) : RoleScan := Id.run do
  let mut s := s
  let argsOf : Std.HashMap String (Array String) :=
    bs.foldl (init := {}) fun m b => m.insert b.label (b.args.map (·.1))
  let linkAll (s : RoleScan) (vs ws : Array String) : RoleScan :=
    (vs.zip ws).foldl (init := s) fun s (v, w) => s.link v w
  for b in bs do
    for op in b.ops do
      if op.name == "sea.mem.const" then
        if let some r := op.results[0]? then
          s := if op.hasAttr "shadow" then { s with shadowRoots := s.shadowRoots.push r }
            else { s with dataRoots := s.dataRoots.push r }
      else if op.name == "sea.mem.nondet" then
        if let some r := op.results[0]? then s := { s with dataRoots := s.dataRoots.push r }
      else if updateOps.contains op.name then
        if let (some a, some r) := (op.operands[0]?, op.results[0]?) then s := s.link a r
      else if op.name == "sea.select" then
        if let some r := op.results[0]? then
          for v in op.operands.extract 1 op.operands.size do s := s.link v r
      else if op.name == "sea.loop.next" then
        if let some h := loopHead then s := linkAll s op.operands h
      else if op.name == "sea.loop.exit" then
        if let some j := op.intAttr? "exit" then
          s := linkAll s op.operands ((loopExits[j.toNat]?).getD #[])
      else if op.name == "sea.loop" then
        let body := (op.regions[0]?).getD #[]
        let head := ((body[0]?).map (·.args.map (·.1))).getD #[]
        let exits := op.successors.map fun l => (argsOf.get? l).getD #[]
        s := linkAll s op.operands head
        -- the summary regions: Inv over (state, ins), Post_j over
        -- (ins, s0, v_j)
        if let some inv := (op.regions[1]?).bind (·[0]?) then
          s := linkAll s (inv.args.map (·.1)) head
        let nIter := (loopIterCount op).getD op.operands.size
        let ins := op.operands.extract nIter op.operands.size
        let st := op.operands.extract 0 nIter
        for (r, j) in (op.regions.extract 2 op.regions.size).zipIdx do
          if let some pb := r[0]? then
            s := linkAll s (pb.args.map (·.1)) (ins ++ st ++ (exits[j]?).getD #[])
        s := scanLinks body (some head) exits s
      else
        for (l, vs) in branchArgs op do
          s := linkAll s vs ((argsOf.get? l).getD #[])
  return s

/-- Rewrite the memory types of the values in `shadow`, at every depth. -/
partial def markTypes (shadow : Std.HashSet String) (bs : Array Block) : Array Block :=
  let mark (v : String) (t : Ty) : Ty :=
    match t with
    | .mem i c l => if shadow.contains v then .mem i c (shadowLayout l) else t
    | t => t
  bs.map fun b =>
    { b with
      args := b.args.map fun (n, t) => (n, mark n t)
      ops := b.ops.map fun op =>
        { op with
          resultTypes := (op.results.zip op.resultTypes).map fun (r, t) => mark r t
          operandTypes :=
            if op.operandTypes.size == op.operands.size then
              (op.operands.zip op.operandTypes).map fun (v, t) => mark v t
            else op.operandTypes
          regions := op.regions.map (markTypes shadow) } }

/-- Every op of a region, at every depth. -/
partial def allOps (bs : Array Block) : Array Op :=
  bs.foldl (init := #[]) fun acc b =>
    b.ops.foldl (init := acc) fun acc op => (acc.push op) ++ op.regions.foldl (· ++ allOps ·) #[]

/-- The program with the types of its shadow memory values marked, and
the refusals of sea-mlir's `verifyShadowMemories` (see the module
docstring). A program without `sea.mem.const ... shadow` is returned as
it is. -/
def markShadow (p : Program) : Program × Array String := Id.run do
  let ops := allOps p.blocks
  -- the layout `shadow` is this module's own mark: an input type that
  -- carries it would be taken for a marked memory
  if (scanTypes p.blocks {}).types.toList.any fun (_, t) =>
      match t with | .mem _ _ l => (splitShadow l).1 | _ => false then
    return (p, #["the layout `shadow` is sea-bed's mark, not an MLIR layout"])
  if !ops.any (fun op => op.name == "sea.mem.const" && op.hasAttr "shadow") then
    return (p, #[])
  let s := scanLinks p.blocks none #[] (scanTypes p.blocks {})
  let mut shadowCls : Std.HashSet String := {}
  for r in s.shadowRoots do shadowCls := shadowCls.insert (s.uf.find r)
  let mut dataCls : Std.HashSet String := {}
  for r in s.dataRoots do dataCls := dataCls.insert (s.uf.find r)
  let mut problems : Array String := #[]
  for r in s.shadowRoots do
    let c := s.uf.find r
    if dataCls.contains c then
      problems := problems.push s!"shadow.mixed-chain: memory value %{r} starts a shadow memory (sea.mem.const ... shadow) that is a data memory on another path; sea-mlir refuses it"
      dataCls := dataCls.erase c
  let roleShadow (v : String) : Bool :=
    let c := s.uf.find v
    shadowCls.contains c && !dataCls.contains c
  let notData (v : String) : Bool := shadowCls.contains (s.uf.find v)
  for op in ops do
    match op.name with
    | "sea.memmove" =>
      if let (some d, some src) := (op.operands[0]?, op.operands[2]?) then
        if roleShadow d != roleShadow src then
          problems := problems.push s!"shadow.memmove-mixed: sea.memmove between a shadow memory and a data memory (%{d}, %{src}); sea-mlir refuses it"
    | "sea.load" | "sea.store" =>
      let m := op.operands[0]?.getD "?"
      let cell := if op.name == "sea.load" then op.resultTypes[0]? else
        (op.operands[2]?).bind fun v => s.types.get? v
      if notData m && (cell matches some (.ptr _)) then
        problems := problems.push s!"shadow.pointer-cell: {op.name} of a pointer in the shadow memory %{m}; sea-mlir refuses it (shadow cells hold integers)"
    | _ => pure ()
  let mut shadow : Std.HashSet String := {}
  for (v, t) in s.types.toList do
    if t.isMem && roleShadow v then shadow := shadow.insert v
  return ({ p with blocks := markTypes shadow p.blocks }, problems)

end SeaBed.Deep
