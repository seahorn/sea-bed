-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Tests.DeepLoops

/-!
# Loop summaries and the summary context entry in the deep embedding

sea-mlir fa8f224 gives `sea.loop` optional summary regions, an `inv`
region and `post j` regions (PureLoops.md, "Formal semantics and
summaries"), and contexts the summary entry `*` (`ctx [3, *]`, the i64
`-1` in the generic form; inputs `9@[3,*]=v`). The generic form of a
loop now always has its `inv` region, empty without a summary.

The tests: a program with a summary (an `inv`, no `post 0`, a `post 1`)
and sites read at `[*]` and `[2, *]`, in the generic form `sea-opt
--mlir-print-op-generic` prints at fa8f224:

1. it is checked, and its loop keeps its summary (`Term.loop`'s last
   field, `LoopSum`), whose regions evaluate (`SumRegion.eval`);
2. its core is that of the same text with empty summary regions, but
   for the summary: the denotation and the generator ignore summaries,
   as sea-run does;
3. its traced run on an input with `[*]` keys is sea-run's
   (`sea-run --missing=zero --trace --input-file`, values copied);
4. the checker and the generator refuse what sea-mlir's verifier refuses
   (`test/Dialect/Sea/loop-summary-invalid.mlir`, in generic form; the
   cases its custom parser refuses are written as the generic regions
   they would be, and `ctx [-1]`, which is now `*`, as `ctx [-2]`).
-/

namespace SeaBed.Tests.DeepLoopSummary

open SeaBed SeaBed.Deep SeaBed.Tests.DeepLoops

def sumText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"sum\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"n\", site = 1 : i64}> : () -> i32
    %1 = \"sea.const\"() <{value = 0 : i32}> : () -> i32
    \"sea.loop\"(%1, %0)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 1>}> ({
    ^bb0(%arg5: i32, %arg6: i32):
      %12 = \"sea.icmp\"(%arg5, %arg6) <{predicate = 6 : i64}> : (i32, i32) -> i1
      \"sea.cond_br\"(%12)[^bb1, ^bb4] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb1:  // pred: ^bb0
      %13 = \"sea.nondet\"() <{callee = \"x\", site = 2 : i64}> : () -> i8
      %14 = \"sea.trunc\"(%13) : (i8) -> i1
      \"sea.cond_br\"(%14)[^bb2, ^bb3] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb2:  // pred: ^bb1
      \"sea.loop.exit\"(%arg5) <{exit = 1 : i64}> : (i32) -> ()
    ^bb3:  // pred: ^bb1
      %15 = \"sea.const\"() <{value = 1 : i32}> : () -> i32
      %16 = \"sea.add\"(%arg5, %15) : (i32, i32) -> i32
      \"sea.loop.next\"(%16) : (i32) -> ()
    ^bb4:  // pred: ^bb0
      \"sea.loop.exit\"(%arg5) <{exit = 0 : i64}> : (i32) -> ()
    }, {
    ^bb0(%arg3: i32, %arg4: i32):
      %11 = \"sea.icmp\"(%arg3, %arg4) <{predicate = 7 : i64}> : (i32, i32) -> i1
      \"sea.yield\"(%11) : (i1) -> ()
    }, {
    }, {
    ^bb0(%arg0: i32, %arg1: i32, %arg2: i32):
      %10 = \"sea.icmp\"(%arg2, %arg0) <{predicate = 6 : i64}> : (i32, i32) -> i1
      \"sea.yield\"(%10) : (i1) -> ()
    }) : (i32, i32) -> ()
  ^bb1(%2: i32):  // pred: ^bb0
    %3 = \"sea.nondet\"() <{callee = \"y\", ctx = [-1], site = 9 : i64}> : () -> i32
    %4 = \"sea.nondet\"() <{callee = \"z\", ctx = [2, -1], site = 9 : i64}> : () -> i32
    %5 = \"sea.add\"(%2, %3) : (i32, i32) -> i32
    %6 = \"sea.add\"(%5, %4) : (i32, i32) -> i32
    %7 = \"sea.const\"() <{value = 10 : i32}> : () -> i32
    %8 = \"sea.icmp\"(%6, %7) <{predicate = 1 : i64}> : (i32, i32) -> i1
    \"sea.assert\"(%8) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  ^bb2(%9: i32):  // pred: ^bb0
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-- `sumText` with its summary regions empty, the lines kept (so that
the locations are the same). -/
def plainText : String :=
  let ls := sumText.splitOn "\n"
  "\n".intercalate (ls.zipIdx.map fun (l, i) => if 21 ≤ i && i ≤ 28 then "" else l)

/-- The summaries of a program's loops. -/
def sums (p : Prog) : List (Option LoopSum) :=
  p.blocks.toList.filterMap fun b => match b.term with
    | .loop _ _ _ _ _ _ _ _ s => some s
    | _ => none

/-- The program without its summaries. -/
def dropSums (p : Prog) : Prog :=
  { p with blocks := p.blocks.map fun b => match b.term with
    | .loop a c d e f g h k _ => { b with term := .loop a c d e f g h k none }
    | _ => b }

def sumCore : Prog := (checked sumText).getD { slots := 0, blocks := #[] }

/-! ## 1. Checked, with the summary kept -/

#guard (checked sumText).isSome
#guard (checked plainText).isSome
#guard (sums sumCore).map (·.isSome) == [true]
#guard (sums ((checked plainText).getD sumCore)).map (·.isSome) == [false]
-- one post entry per exit, none for exit 0
#guard ((sums sumCore).head?.join.map fun s => s.posts.map (·.isSome)) == some [false, true]

/-- Inv or Post_1 of the program's loop on integer arguments. -/
def evalSum (post : Bool) (args : List Nat) : Option Bool :=
  match (sums sumCore).head?.join with
  | some s =>
    let r := if post then (s.posts[1]?).join else some s.inv
    r.bind fun r => (r.eval (args.map fun a => .bv 32 (BitVec.ofNat 32 a))).toOption
  | none => none

-- Inv(i, n) is i ≤ n (unsigned); Post_1(n, i0, v) is v < n
#guard evalSum false [3, 5] == some true
#guard evalSum false [5, 5] == some true
#guard evalSum false [6, 5] == some false
#guard evalSum true [5, 0, 4] == some true
#guard evalSum true [5, 0, 5] == some false
-- the wrong number of arguments is `stuck`, not a value
#guard evalSum false [3] == none

-- the sites at `[*]` and `[2, *]` read at those contexts
/-- The ops of a program with an effect. -/
def effOps (p : Prog) : List EffOp :=
  p.blocks.toList.flatMap fun b => b.body.filterMap fun | .eff _ op _ _ _ => some op | _ => none

#guard (effOps sumCore).contains (.nondetAt [.summary] 32 9)
#guard (effOps sumCore).contains (.nondetAt [.iter 2, .summary] 32 9)

/-! ## 2. The denotation and the generator ignore the summary -/

#guard dropSums sumCore == (checked plainText).getD sumCore

/-- The Lean source `sea-bed-gen` writes for a program text. -/
def genOf (text : String) : Option String :=
  match parsePrograms text with
  | .ok #[p] => (genProgram p "X").source
  | _ => none

#guard (genOf sumText).isSome
#guard genOf sumText == genOf plainText

/-! ## 3. The run, as sea-run's

`sea-run --missing=zero --trace --input-file` with `1=3`, `9@[*]=4` and
`9@[2,*]=3`: three iterations, exit 0 with 3, and 3 + 4 + 3 = 10 fails the
assert. -/

#guard traceAt sumCore (oracleOf "1=3\n9@[*]=4\n9@[2,*]=3\n") ==
  (#["3:10 = 3", "4:10 = 0", "6:10 = 0", "6:22 = 3", "7:13 = 1", "10:13 = 0", "11:13 = 0",
     "16:13 = 1", "17:13 = 1", "6:10 = 1", "7:13 = 1", "10:13 = 0", "11:13 = 0", "16:13 = 1",
     "17:13 = 2", "6:10 = 2", "7:13 = 1", "10:13 = 0", "11:13 = 0", "16:13 = 1", "17:13 = 3",
     "6:10 = 3", "7:13 = 0", "31:8 = 3", "32:10 = 4", "33:10 = 3", "34:10 = 7", "35:10 = 10",
     "36:10 = 10", "37:10 = 0"], "38:5", "assert-failed")

/-! ## 4. What sea-mlir's verifier refuses -/

/-- A program with one loop (state `i32`, no inputs, one exit with an
`i32`) whose regions after the body are `summary`, and `pre` before it. -/
def loopWith (summary : String) (pre : String := "") (body : String := "") : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"t\"}> ({
    %0 = \"sea.const\"() <{value = 0 : i32}> : () -> i32
" ++ pre ++ "    \"sea.loop\"(%0)[^bb1] <{operandSegmentSizes = array<i32: 1, 0>}> ({
    ^bb0(%arg9: i32):
" ++ body ++ "      \"sea.loop.exit\"(%arg9) <{exit = 0 : i64}> : (i32) -> ()
    }" ++ summary ++ ") : (i32) -> ()
  ^bb1(%1: i32):
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-- A summary region of one block with arguments `args` and the ops
`ops`, which end in `sea.yield`. -/
def region (args : String) (ops : String) : String :=
  ", {\n    ^bb0(" ++ args ++ "):\n" ++ ops ++ "\n    }"

def yieldTrue (v : String) : String :=
  "      %" ++ v ++ " = \"sea.const\"() <{value = true}> : () -> i1\n      \"sea.yield\"(%" ++ v ++
  ") : (i1) -> ()"

/-- Refused by the checker and the generator, with a problem that starts
with `msg`. -/
def refused (text msg : String) : Bool :=
  (problems text).any (·.startsWith msg) && (genOf text).isNone

-- the one-region form (4bac58c's) is refused, as sea-opt does; the valid
-- forms: no summary (fa8f224's empty `inv`), an `inv` alone, an `inv`
-- and `post 0`
#guard refused (loopWith "") "sea.loop: expected 2 or more regions"
#guard (checked (loopWith ", {\n    }")).isSome
#guard (checked (loopWith (region "%a0: i32" (yieldTrue "s0") ++ ", {\n    }"))).isSome
#guard (checked (loopWith (region "%a0: i32" (yieldTrue "s0") ++
  region "%a1: i32, %a2: i32" (yieldTrue "s1")))).isSome
#guard (genOf (loopWith (region "%a0: i32" (yieldTrue "s0") ++
  region "%a1: i32, %a2: i32" (yieldTrue "s1")))).isSome

-- inv_args, post_args
#guard refused (loopWith (region "" (yieldTrue "s0") ++ ", {\n    }"))
  "sea.loop 0: inv region arguments must be the iter types followed by the ins types"
#guard refused (loopWith (region "%a0: i32" (yieldTrue "s0") ++ region "%a1: i32" (yieldTrue "s1")))
  "sea.loop 0: post 0 region arguments must be the ins types, the iter types (the initial state) and the exit's argument types"

-- inv_nondet, inv_assert, inv_nsw
#guard refused (loopWith (region "%a0: i32" "      %s0 = \"sea.nondet\"() <{callee = \"t\", site = 2 : i64}> : () -> i1
      \"sea.yield\"(%s0) : (i1) -> ()" ++ ", {\n    }"))
  "sea.nondet not allowed in a sea.loop summary (inv) of loop 0: an op with effects"
#guard refused (loopWith (region "%a0: i32" "      %s0 = \"sea.const\"() <{value = true}> : () -> i1
      \"sea.assert\"(%s0) : (i1) -> ()
      \"sea.yield\"(%s0) : (i1) -> ()" ++ ", {\n    }"))
  "sea.assert not allowed in a sea.loop summary (inv) of loop 0: an op with effects"
-- a print op, weak or strong, is an op with effects too
#guard refused (loopWith (region "%a0: i32" "      \"sea.print.mem\"() <{addr = \"p\", mem = \"m\", tag = \"w\", type = i8}> : () -> ()
      %s0 = \"sea.const\"() <{value = true}> : () -> i1
      \"sea.yield\"(%s0) : (i1) -> ()" ++ ", {\n    }"))
  "sea.print.mem not allowed in a sea.loop summary (inv) of loop 0: an op with effects"
#guard refused (loopWith (region "%a0: i32" "      \"sea.print\"() <{tag = \"w\"}> : () -> ()
      %s0 = \"sea.const\"() <{value = true}> : () -> i1
      \"sea.yield\"(%s0) : (i1) -> ()" ++ ", {\n    }"))
  "sea.print not allowed in a sea.loop summary (inv) of loop 0: an op with effects"
#guard refused (loopWith (region "%a0: i32" "      %s0 = \"sea.add\"(%a0, %a0) <{nsw}> : (i32, i32) -> i32
      %s1 = \"sea.icmp\"(%a0, %s0) <{predicate = 7 : i64}> : (i32, i32) -> i1
      \"sea.yield\"(%s1) : (i1) -> ()" ++ ", {\n    }"))
  "sea.add not allowed in a sea.loop summary (inv) of loop 0: a no-wrap promise"

-- inv_load, as a pointer op: a non-integer result
#guard refused (loopWith (region "%a0: i32" "      %s0 = \"sea.ptr.null\"() : () -> !sea.ptr<64>
      %s1 = \"sea.ptr.cmp\"(%s0, %s0) <{predicate = 0 : i64}> : (!sea.ptr<64>, !sea.ptr<64>) -> i1
      \"sea.yield\"(%s1) : (i1) -> ()" ++ ", {\n    }"))
  "sea.ptr.null not allowed in a sea.loop summary (inv) of loop 0: a non-integer operand or result"

-- next_in_inv
#guard refused (loopWith (region "%a0: i32" "      \"sea.loop.next\"(%a0) : (i32) -> ()" ++ ", {\n    }"))
  "sea.loop.next in the inv region of loop 0: only in the body of its sea.loop"

-- yield_in_body
#guard (problems "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"t\"}> ({
    %0 = \"sea.const\"() <{value = 0 : i32}> : () -> i32
    \"sea.loop\"(%0)[^bb1] <{operandSegmentSizes = array<i32: 1, 0>}> ({
    ^bb0(%arg9: i32):
      %2 = \"sea.const\"() <{value = true}> : () -> i1
      \"sea.yield\"(%2) : (i1) -> ()
    }, {
    }) : (i32) -> ()
  ^bb1:
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()").contains yieldInBody

-- post_no_inv: post regions after an empty `inv`
#guard refused (loopWith (", {\n    }" ++ region "%a1: i32, %a2: i32" (yieldTrue "s1")))
  "sea.loop has post regions but no inv region"

-- post_range: with an `inv`, one post region per exit
#guard refused (loopWith (region "%a0: i32" (yieldTrue "s0")))
  "sea.loop with a summary needs one post region (possibly empty) per exit"
#guard refused (loopWith (region "%a0: i32" (yieldTrue "s0") ++ ", {\n    }, {\n    }"))
  "sea.loop with a summary needs one post region (possibly empty) per exit"

-- ctx_negative: `-1` is the summary entry, `-2` is refused
#guard (problems (topLevel "    %0 = \"sea.nondet\"() <{callee = \"v\", ctx = [-1], site = 7 : i64}> : () -> i8")).isEmpty
#guard (problems (topLevel "    %0 = \"sea.nondet\"() <{callee = \"v\", ctx = [3 : i64, -1 : i64], site = 7 : i64}> : () -> i8")).isEmpty
#guard refused (topLevel "    %0 = \"sea.nondet\"() <{callee = \"v\", ctx = [-2], site = 7 : i64}> : () -> i8")
  "sea.nondet: context entries must be non-negative i64 iteration indices or the summary entry"

-- ctx_star_duplicate, and duplicates sea-mlir's verifier refuses
-- elsewhere: (site, context) is unique in a program
#guard refused (topLevel "    %0 = \"sea.nondet\"() <{callee = \"x\", ctx = [-1], site = 1 : i64}> : () -> i32
    %1 = \"sea.nondet\"() <{callee = \"y\", ctx = [-1], site = 1 : i64}> : () -> i32")
  "duplicate nondet site 1 ctx [*]"
#guard refused (topLevel "    %0 = \"sea.nondet\"() <{callee = \"x\", site = 1 : i64}> : () -> i32
    %1 = \"sea.nondet\"() <{callee = \"y\", site = 1 : i64}> : () -> i32")
  "duplicate nondet site 1"
#guard (problems (topLevel "    %0 = \"sea.nondet\"() <{callee = \"x\", ctx = [-1], site = 1 : i64}> : () -> i32
    %1 = \"sea.nondet\"() <{callee = \"y\", ctx = [0], site = 1 : i64}> : () -> i32
    %2 = \"sea.nondet\"() <{callee = \"y\", site = 1 : i64}> : () -> i32")).isEmpty
-- the same site without a context, in a loop body and outside it
def nondet1 (v ind : String) : String :=
  ind ++ "%" ++ v ++ " = \"sea.nondet\"() <{callee = \"x\", site = 1 : i64}> : () -> i32\n"

#guard refused (loopWith ", {\n    }" (pre := nondet1 "p" "    ") (body := nondet1 "b" "      "))
  "duplicate nondet site 1"
#guard (problems (loopWith ", {\n    }" (body := nondet1 "b" "      "))).isEmpty

/-! What the op definitions, MLIR's region rules and sea.yield's own
verifier refuse: a summary region of two blocks, a use of a value from
outside the region, a `sea.yield` of a non-`i1` or before the end, an
op of another dialect, an op with a region, a block that does not end
in `sea.yield`. -/

#guard refused (loopWith (", {\n    ^bb0(%a0: i32):\n" ++ yieldTrue "s0" ++
  "\n    ^bb1:\n" ++ yieldTrue "s2" ++ "\n    }, {\n    }"))
  "sea.loop: the inv region has 2 blocks"
#guard refused (loopWith (region "%a0: i32" "      %s1 = \"sea.icmp\"(%a0, %0) <{predicate = 7 : i64}> : (i32, i32) -> i1
      \"sea.yield\"(%s1) : (i1) -> ()" ++ ", {\n    }"))
  "sea.loop 0: inv region uses %0, not defined before it in the region"
#guard refused (loopWith (region "%a0: i32" "      \"sea.yield\"(%a0) : (i32) -> ()" ++ ", {\n    }"))
  "sea.loop 0: inv region: sea.yield must yield one i1 value"
#guard refused (loopWith (region "%a0: i32" ("      %s0 = \"sea.const\"() <{value = true}> : () -> i1
      \"sea.yield\"(%s0) : (i1) -> ()\n" ++ yieldTrue "s3") ++ ", {\n    }"))
  "sea.yield not allowed in a sea.loop summary (inv) of loop 0: a sea.yield before the end"
#guard refused (loopWith (region "%a0: i32" "      %s0 = \"arith.constant\"() <{value = true}> : () -> i1
      \"sea.yield\"(%s0) : (i1) -> ()" ++ ", {\n    }"))
  "arith.constant not allowed in a sea.loop summary (inv) of loop 0: an op of another dialect"
#guard refused (loopWith (region "%a0: i32" "      %s0 = \"sea.const\"() <{value = true}> : () -> i1
      \"sea.halt\"() : () -> ()" ++ ", {\n    }"))
  "sea.loop 0: inv region must end with sea.yield"
-- an op sea-mlir allows that sea-bed does not support: unsupported
#guard refused (loopWith (region "%a0: i32" "      %s0 = \"sea.abs\"(%a0) : (i32) -> i32
      %s1 = \"sea.icmp\"(%s0, %a0) <{predicate = 0 : i64}> : (i32, i32) -> i1
      \"sea.yield\"(%s1) : (i1) -> ()" ++ ", {\n    }"))
  "unsupported op sea.abs"

end SeaBed.Tests.DeepLoopSummary
