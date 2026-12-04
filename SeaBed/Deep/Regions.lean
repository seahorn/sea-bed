-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Syntax

/-!
# The regions of a program with loops

sea-mlir's `sea.loop` (PureLoops.md, section 1) is a terminator with a
region: the loop body, a CFG whose entry block is the loop head. The
generic form prints the region inside the op, and its blocks are
labelled in the region's own name space: the body of every loop has its
`^bb0`. Values are named in one name space for the whole module.

`flatten` lists the regions of a program as the checker
(`SeaBed.Deep.Check`) and the generator (`SeaBed.Deep.Gen`) read them:
region 0 is the program's body, and region `k + 1` is the body of loop
`k`, the loops numbered breadth first from the program's region. The
blocks of region `k + 1` are renamed `loop<k>_<label>` (`loopPrefix`),
and every successor with them, so that labels are unique in the program
and name the generated definitions. A `sea.loop` op stays in its block
with its regions removed; `LoopInfo` keeps what the body was.

## Summary regions

Since sea-mlir fa8f224 a `sea.loop` has, after its body, an `inv` region
and one `post j` region per exit (PureLoops.md, "Formal semantics and
summaries"). Without a summary the generic form prints the body and an
empty `inv` region, `({body}, {})`; with one, the body, the `inv` block
and one region per exit, empty for an exit without `Post_j`. A loop with
the body alone, the form of earlier sea-mlir revisions, is refused, as
sea-opt does ("expected 2 or more regions"). The summary regions are not regions of the CFG: `flatten`
keeps their blocks in `LoopInfo.inv` and `LoopInfo.posts`, with their
labels as written, and checks the shape that sea-mlir's op definition
and verifier give them: at most one block each, no `post` without an
`inv`, and with an `inv` exactly one post region per exit. What a
summary block may contain is checked by `checkSummary`
(`SeaBed.Deep.Gen`).
-/

namespace SeaBed.Deep

/-- The prefix of the block labels of the body of loop `k`. -/
def loopPrefix (k : Nat) : String := s!"loop{k}_"

/-- A `sea.loop` of a program. -/
structure LoopInfo where
  /-- The op, without its region. -/
  op : Op
  /-- The region the op is in. -/
  parent : Nat
  /-- The label of the block it ends. -/
  block : String
  /-- The label of the head: the entry block of its region. -/
  head : String
  /-- The labels of its exit successors, blocks of `parent`. -/
  exits : Array String
  /-- How many of its operands are `iter` operands (the state); the
  others are `ins` operands. -/
  nIter : Nat
  /-- The block of its `inv` region, Inv over (state..., ins...); none
  without a summary. -/
  inv : Option Block := none
  /-- With a summary, one entry per exit: the block of `post j`, Post_j
  over (ins..., s0..., v_j...), or none for an exit without one. Empty
  without a summary. -/
  posts : Array (Option Block) := #[]
  deriving Inhabited

/-- A region: the loop whose body it is (none for the program's region),
and its blocks, the entry first. -/
structure Region where
  loop : Option Nat
  blocks : Array Block
  deriving Inhabited

/-- The regions and loops of a program. -/
structure Flat where
  regions : Array Region
  loops : Array LoopInfo
  /-- Problems found on the way: a `sea.loop` whose shape is not that
  of the op. -/
  problems : Array String

/-- The `iter` operands' count of a `sea.loop`, from its
`operandSegmentSizes`. -/
def loopIterCount (op : Op) : Option Nat :=
  match op.attr? "operandSegmentSizes" with
  | some (.array _ #[a, b]) =>
    if a ≥ 0 && b ≥ 0 && (a + b).toNat == op.operands.size then some a.toNat else none
  | _ => none

/-- The regions of a program (see the module docstring). -/
def flatten (p : Program) : Flat := Id.run do
  let mut regions : Array Region := #[]
  let mut loops : Array LoopInfo := #[]
  let mut problems : Array String := #[]
  -- the work list: the regions to rename, with the loop they are the body of
  let mut work : Array (Option Nat × Array Block) := #[(none, p.blocks)]
  let mut i := 0
  while h : i < work.size do
    let (owner, blocks) := work[i]
    let rid := i
    i := i + 1
    let pre := match owner with
      | some k => loopPrefix k
      | none => ""
    let mut out : Array Block := #[]
    for b in blocks do
      let label := pre ++ b.label
      let mut ops : Array Op := #[]
      for op in b.ops do
        let op := { op with successors := op.successors.map (pre ++ ·) }
        if op.name == "sea.loop" then
          let k := loops.size
          let body := (op.regions[0]?).getD #[]
          let nIter ← match loopIterCount op with
            | some n => pure n
            | none => do
              problems := problems.push
                "sea.loop: operandSegmentSizes is not an array of 2 that counts the operands"
              pure op.operands.size
          if body.isEmpty then
            problems := problems.push "sea.loop without a non-empty body region"
          if op.regions.size < 2 then
            problems := problems.push "sea.loop: expected 2 or more regions"
          -- the summary regions: `inv`, then one `post` region per exit
          let one (r : Array Block) (what : String) : Option Block × Array String :=
            if r.size > 1 then
              (r[0]?, #[s!"sea.loop: the {what} region has {r.size} blocks (sea-mlir allows at most 1)"])
            else (r[0]?, #[])
          let (inv, ps) := one ((op.regions[1]?).getD #[]) "inv"
          problems := problems ++ ps
          let postRs := op.regions.extract 2 op.regions.size
          let mut posts : Array (Option Block) := #[]
          for (r, j) in postRs.zipIdx do
            let (b, ps) := one r s!"post {j}"
            problems := problems ++ ps
            posts := posts.push b
          if inv.isNone && !postRs.isEmpty then
            problems := problems.push "sea.loop has post regions but no inv region (sea-mlir: a `post` region needs an `inv`)"
          if inv.isSome && postRs.size != op.successors.size then
            problems := problems.push s!"sea.loop with a summary needs one post region (possibly empty) per exit: {postRs.size} for {op.successors.size} exits"
          let head := match body[0]? with
            | some hb => loopPrefix k ++ hb.label
            | none => ""
          loops := loops.push { op := { op with regions := #[] }, parent := rid, block := label,
                                head, exits := op.successors, nIter, inv,
                                posts := if inv.isSome then posts else #[] }
          work := work.push (some k, body)
          ops := ops.push { op with regions := #[] }
        else
          ops := ops.push op
      out := out.push { b with label, ops }
    regions := regions.push { loop := owner, blocks := out }
  return { regions, loops, problems }

/-- Whether a program has a `sea.loop`, at any depth. -/
partial def Program.hasLoop (p : Program) : Bool :=
  let rec inBlocks (bs : Array Block) : Bool :=
    bs.any fun b => b.ops.any fun op =>
      op.name == "sea.loop" || op.regions.any inBlocks
  inBlocks p.blocks

end SeaBed.Deep
