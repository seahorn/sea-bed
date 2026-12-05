-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Parse
import SeaBed.Deep.Check
import SeaBed.Deep.Inputs
import SeaBed.Deep.Denote

/-!
# The print ops are no-ops

`sea.print`, `sea.print.mem`, `sea.print.scope` and `sea.print.end` write
to sea-mlir's print resource and nothing else: a program with prints
runs as the program without them (sea-mlir ad732ed; `sea-run --trace`
prints the same values, status and nondet inputs for both, the prints
only add lines, and a print never ends a run). The program here has
every form: a tag line, weak and strong `sea.print` (a weak one of a
name that is no value), `sea.print.scope` and `.end` (and an unmatched
`.end`), weak `sea.print.mem` of a name that is no memory, a strong one
of an address outside its object, and a strong hexdump. The plain
program is the same text without the print lines.

The statuses and values below are those of `sea-run --missing=zero
--trace` on the printed text, with and without `--input-file` `0=5`;
a print of an undefined operand is refused.
-/

namespace SeaBed.Tests.DeepPrint

open SeaBed SeaBed.Deep

def printedText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"main\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"nondet_u8\", site = 0 : i64}> : () -> i8
    %1 = \"sea.const\"() <{value = 8 : i64}> : () -> i64
    %2 = \"sea.const\"() <{value = 100 : i64}> : () -> i64
    %3 = \"sea.alloca\"(%1) <{align = 8 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %4 = \"sea.ptr.add\"(%3, %2) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
    %5 = \"sea.mem.nondet\"() <{name = \"mem\", site = 2 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %6 = \"sea.store\"(%5, %3, %0) <{inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i8) -> !sea.mem<!sea.ptr<64>, i8>
    \"sea.print\"() <{tag = \"tag\"}> : () -> ()
    \"sea.print\"() <{ref = \"x\", tag = \"weak\", type = i8}> : () -> ()
    \"sea.print\"() <{ref = \"no_such_name\", tag = \"unknown\", type = i8}> : () -> ()
    \"sea.print\"(%0) <{tag = \"strong\"}> : (i8) -> ()
    \"sea.print\"(%3) <{tag = \"ptr\"}> : (!sea.ptr<64>) -> ()
    \"sea.print.scope\"() <{tag = \"s\"}> : () -> ()
    \"sea.print.mem\"() <{addr = \"p\", mem = \"m0\", tag = \"weakmem\", type = i8}> : () -> ()
    \"sea.print.mem\"() <{addr = \"p\", mem = \"no_such_mem\", tag = \"nomem\", type = i8}> : () -> ()
    \"sea.print.mem\"(%6, %4) <{tag = \"oob\", type = i8}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> ()
    \"sea.print.mem\"(%6, %3) <{count = 4 : i64, fmt = \"hexdump\", tag = \"ok\", type = i8}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> ()
    \"sea.print.end\"() <{tag = \"s\"}> : () -> ()
    \"sea.print.end\"() <{tag = \"never\"}> : () -> ()
    %7 = \"sea.load\"(%6, %3) : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i8
    %8 = \"sea.icmp\"(%0, %7) <{predicate = 0 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%8) : (i1) -> ()
    %9 = \"sea.const\"() <{value = 0 : i8}> : () -> i8
    %10 = \"sea.icmp\"(%0, %9) <{predicate = 1 : i64}> : (i8, i8) -> i1
    \"sea.assert\"(%10) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()"

/-- The same program without its print lines. -/
def plainText : String :=
  "\n".intercalate ((printedText.splitOn "\n").filter fun l => (l.splitOn "\"sea.print").length ≤ 1)

def checked (text : String) : Option Prog :=
  match parsePrograms text with
  | .ok #[p] => (checkProgram p).prog
  | _ => none

/-- The value lines without their locations (the programs differ in
line numbers), and the status word, of a run. -/
def runOf (text : String) (o : Oracle) : Option (Array String × String) :=
  (checked text).map fun p =>
    let (r, l) := p.runTr o .empty {}
    (l.values.map fun s => " = ".intercalate ((s.splitOn " = ").drop 1),
     match r with | .ok _ => "halted" | .error e => e.seaRunStatus)

def five : Oracle :=
  match Inputs.parse "0=5\n" with
  | .ok i => Oracle.ofInputs i
  | .error _ => Oracle.zero

#guard (checked printedText).isSome
#guard (checked plainText).isSome

-- no print is a statement: the blocks have the same bodies
#guard (checked printedText).map (fun p => p.blocks.map (·.body.length)) ==
  (checked plainText).map (fun p => p.blocks.map (·.body.length))

-- sea-run: assert-failed (the second assert), the values below
#guard runOf printedText Oracle.zero ==
  some (#["0", "8", "100", "&stack.1[0]", "&stack.1[100] oob", "0", "1", "0", "0"],
    "assert-failed")
#guard runOf printedText Oracle.zero == runOf plainText Oracle.zero

-- sea-run: halted
#guard runOf printedText five ==
  some (#["5", "8", "100", "&stack.1[0]", "&stack.1[100] oob", "5", "1", "0", "1"],
    "halted")
#guard runOf printedText five == runOf plainText five

/-- A strong print of a value that is not defined. -/
def undefinedText : String :=
  printedText.replace "\"sea.print\"(%0)" "\"sea.print\"(%77)"

#guard (checked undefinedText).isNone

end SeaBed.Tests.DeepPrint
