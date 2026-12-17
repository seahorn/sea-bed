-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Deep.Parse
import SeaBed.Deep.Check
import SeaBed.Deep.Inputs
import SeaBed.Deep.NoPtr
import SeaBed.Sym
import SeaBed.Deep.PassivePrint
import SeaBed.Shallow.WitnessMerge

/-!
# Floats as bits, and the `sea.fp` ops as a parameter

Checks of the float support of the deep embedding
(`SeaBed.Shallow.Float`), on programs in MLIR's generic form, as
`sea-opt --mlir-print-op-generic` prints them:

* `moves`: `f32`, `f16` and `bf16` constants (decimal and hex), a float
  nondet, `sea.select`, `sea.bitcast` both ways, a store and a load of
  the bits, and a float block argument. Its asserts compare the bits
  with integer constants. The run halts on the all-zero oracle and on an
  input file, and its value lines are sea-run's
  (`sea-run --missing=zero --trace`).
* `arith`: every `sea.fp` op. The checker accepts it, and the runner's
  scan (`Prog.fpOpNames`) names each op, so `sea-bed-run` refuses it.
  Without `sea.fp_env` the checker rejects it (`fp.env-missing`), and
  with an environment sea-bed does not support as well
  (`fp.env-unsupported`).
* `param`: `1 + 2 == 3` on bits through `sea.fp.add`. Whether its assert
  holds depends on the interpretation: the run halts under one that adds
  the bits, and fails under `FPInterp.zero`.
* `fploop`: a `sea.loop` whose body stores the bits of
  `sea.fp.add(from_si(i), from_si(i))` at `p + 4 i`. The loop theorem of
  `SeaBed.Deep.NoPtr` (its exit memory has no pointer piece) holds for
  every oracle, so for every interpretation of the `sea.fp` ops.
* `sea_deep_vcgen` proves a bit-level program (`sea.bitcast` is a step
  rule), and `sea_deep_text` refuses a program with a `sea.fp` op, with
  a message that names it. The passive printer prints `sea.bitcast` as
  the identity and refuses a `sea.fp` op.
* The decimal literals: the bits of `FpFormat.ofDecimal?` at the edges of
  each format (overflow, subnormals, ties), as sea-run reads them.
* `sea.fp_env` is read from the nearest module only, and refused on any
  other op.
* A refinement relates runs under one interpretation: a program with
  `sea.fp.mul` does not refine the same with `sea.fp.add`, although each
  fails an assert under some interpretation (`FailsAt`); under one
  interpretation (`FailsAtUnder`) they differ.

Then the axioms of the new theorems (the standard ones).
-/

namespace SeaBed.Tests.Float

open SeaBed SeaBed.Sea SeaBed.Deep

/-- The program of a module text, resolved and checked. -/
def checked (text : String) : Option Prog :=
  match parsePrograms text with
  | .ok #[p] => (checkProgram p).prog
  | _ => none

/-- The parser's or the checker's problems for a module text. -/
def problems (text : String) : Array String :=
  match parsePrograms text with
  | .ok #[p] => (checkProgram p).problems
  | .ok _ => #["not one program"]
  | .error e => #[e]

/-- The value lines and the sea-run status word of a traced run. -/
def traceOf (p : Prog) (o : Oracle) : Array String × String :=
  let (r, l) := p.runTr o .empty {}
  (l.values, match r with | .ok _ => "halted" | .error e => e.seaRunStatus)

/-- The oracle of a sea-run input file. -/
def oracleOf (text : String) : Oracle :=
  match Inputs.parse text with
  | .ok i => Oracle.ofInputs i
  | .error _ => Oracle.zero

/-! ## Moves of float bits -/

def movesText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"moves\"}> ({
    %0 = \"sea.const\"() <{value = 1.500000e+00 : f32}> : () -> f32
    %1 = \"sea.const\"() <{value = 0x7FC00001 : f32}> : () -> f32
    %2 = \"sea.const\"() <{value = -0.000000e+00 : f16}> : () -> f16
    %3 = \"sea.const\"() <{value = 0x7FC1 : bf16}> : () -> bf16
    %4 = \"sea.nondet\"() <{callee = \"nondet_float\", site = 0 : i64}> : () -> f32
    %5 = \"sea.nondet\"() <{callee = \"c\", site = 1 : i64}> : () -> i1
    %6 = \"sea.select\"(%5, %4, %0) : (i1, f32, f32) -> f32
    %7 = \"sea.bitcast\"(%6) : (f32) -> i32
    %8 = \"sea.mem.nondet\"() <{name = \"m\", site = 2 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %9 = \"sea.const\"() <{value = 16 : i64}> : () -> i64
    %10 = \"sea.alloca\"(%9) <{align = 4 : i64, site = 3 : i64}> : (i64) -> !sea.ptr<64>
    %11 = \"sea.store\"(%8, %10, %7) <{align = 4 : i64, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i32) -> !sea.mem<!sea.ptr<64>, i8>
    %12 = \"sea.load\"(%11, %10) <{align = 4 : i64}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> i32
    %13 = \"sea.bitcast\"(%12) : (i32) -> f32
    %14 = \"sea.bitcast\"(%13) : (f32) -> i32
    %15 = \"sea.bitcast\"(%0) : (f32) -> i32
    %16 = \"sea.const\"() <{value = 1069547520 : i32}> : () -> i32
    %17 = \"sea.icmp\"(%15, %16) <{predicate = 0 : i64}> : (i32, i32) -> i1
    \"sea.assert\"(%17) : (i1) -> ()
    %18 = \"sea.icmp\"(%14, %7) <{predicate = 0 : i64}> : (i32, i32) -> i1
    \"sea.assert\"(%18) : (i1) -> ()
    %19 = \"sea.bitcast\"(%1) : (f32) -> i32
    %20 = \"sea.const\"() <{value = 2143289345 : i32}> : () -> i32
    %21 = \"sea.icmp\"(%19, %20) <{predicate = 0 : i64}> : (i32, i32) -> i1
    \"sea.assert\"(%21) : (i1) -> ()
    %22 = \"sea.bitcast\"(%2) : (f16) -> i16
    %23 = \"sea.const\"() <{value = -32768 : i16}> : () -> i16
    %24 = \"sea.icmp\"(%22, %23) <{predicate = 0 : i64}> : (i16, i16) -> i1
    \"sea.assert\"(%24) : (i1) -> ()
    %25 = \"sea.bitcast\"(%3) : (bf16) -> i16
    %26 = \"sea.bitcast\"(%25) : (i16) -> f16
    \"sea.br\"(%26)[^bb1] : (f16) -> ()
  ^bb1(%27: f16):  // pred: ^bb0
    %28 = \"sea.bitcast\"(%27) : (f16) -> i16
    %29 = \"sea.const\"() <{value = 32705 : i16}> : () -> i16
    %30 = \"sea.icmp\"(%28, %29) <{predicate = 0 : i64}> : (i16, i16) -> i1
    \"sea.assert\"(%30) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) {sea.fp_env = {denormal = \"ieee\", fp_to_int = \"saturate\", nan = \"canonical\"}} : () -> ()

"

/- The constants are their bits: `1.5 : f32`, the NaN `0x7FC00001 : f32`,
`-0.0 : f16`, `0x7FC1 : bf16`. A float value is a `bv` of its format's
width. -/
#guard (checked movesText).map (fun p => p.blocks[0]!.body.take 4) ==
  some [.pure 0 (.const (.bv 32 0x3FC00000)) [] true "3:10",
    .pure 1 (.const (.bv 32 0x7FC00001)) [] true "4:10",
    .pure 2 (.const (.bv 16 0x8000)) [] true "5:10",
    .pure 3 (.const (.bv 16 0x7FC1)) [] true "6:10"]

/- `sea.bitcast` is `PureOp.bitcast`. -/
#guard (checked movesText).map (fun p => p.blocks[0]!.body[7]?) ==
  some (some <| .pure 7 (.bitcast 32) [6] true "10:10")

/- A bit-level program has no `sea.fp` op, so `sea-bed-run` runs it. -/
#guard (checked movesText).map Prog.fpOpNames == some []

/- On the all-zero oracle every assert holds (sea-run: `status: halted`).
The value lines are those of `sea-run --missing=zero --trace` on the
same text. -/
#guard (checked movesText).map (fun p => traceOf p Oracle.zero) == some (#[
  "3:10 = 1069547520", "4:10 = 2143289345", "5:10 = 32768", "6:10 = 32705",
  "7:10 = 0", "8:10 = 0", "9:10 = 1069547520", "10:10 = 1069547520",
  "12:10 = 16", "13:11 = &stack.3[0]", "15:11 = 1069547520",
  "16:11 = 1069547520", "17:11 = 1069547520", "18:11 = 1069547520",
  "19:11 = 1069547520", "20:11 = 1", "22:11 = 1", "24:11 = 2143289345",
  "25:11 = 2143289345", "26:11 = 1", "28:11 = 32768", "29:11 = 32768",
  "30:11 = 1", "32:11 = 32705", "33:11 = 32705", "35:8 = 32705",
  "36:11 = 32705", "37:11 = 32705", "38:11 = 1"], "halted")

/- With the NaN of payload 1 as the float nondet, and the select taking
it, the bits pass the store, the load and the casts unchanged. -/
#guard (checked movesText).map (fun p => (traceOf p (oracleOf "0=0x7FC00001\n1=1\n")).2) ==
  some "halted"

/- A hex constant wider than its float format is rejected. -/
#guard (checked "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"w\"}> ({
    %0 = \"sea.const\"() <{value = 0x1FFFF : f16}> : () -> f16
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()
").isNone

/-! ## Decimal literals -/

/- The bits of decimal literals, as sea-run reads them: overflow to an
infinity, the subnormal range and its ties, the largest finite values,
integers past the significand, a long `π`, and malformed text. -/
#guard [("1.0E+38", 0x7E967699), ("3.4028235e38", 0x7F7FFFFF), ("3.4028236e38", 0x7F800000),
    ("1e39", 0x7F800000), ("1.401298464324817e-45", 0x1), ("7.006492321624085e-46", 0x0),
    ("7.006492321624086e-46", 0x1), ("1.1754942e-38", 0x7FFFFF), ("1.17549435e-38", 0x800000),
    ("0.1", 0x3DCCCCCD), ("16777217", 0x4B800000), ("16777219", 0x4B800002),
    ("-1e-50", 0x80000000),
    ("3.14159265358979323846264338327950288419716939937510582097494459", 0x40490FDB)].all
  fun (t, b) => FpFormat.f32.ofDecimal? t == some b
#guard [("65504", 0x7BFF), ("65520", 0x7C00), ("2.98023223876953125e-8", 0x0),
    ("6.0975551605224609375e-05", 0x3FF)].all fun (t, b) => FpFormat.f16.ofDecimal? t == some b
#guard [("3.0e38", 0x7F62), ("1e-40", 0x1)].all fun (t, b) => FpFormat.bf16.ofDecimal? t == some b
#guard ["e5", "1e", "1.5x", "-", "", "."].all fun t => FpFormat.f32.ofDecimal? t == none

/- An exponent far outside the range is an infinity or a signed zero,
without computing its power of ten. -/
#guard FpFormat.f32.ofDecimal? "1e1000000000000" == some 0x7F800000
#guard FpFormat.f16.ofDecimal? "-1e-1000000000000" == some 0x8000
#guard FpFormat.f32.ofDecimal? "0e1000000000000" == some 0

/-! ## The `sea.fp` ops -/

def arithText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"arith\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"nd\", site = 0 : i64}> : () -> f32
    %1 = \"sea.nondet\"() <{callee = \"nd\", site = 1 : i64}> : () -> f32
    %2 = \"sea.nondet\"() <{callee = \"nd\", site = 2 : i64}> : () -> bf16
    %3 = \"sea.nondet\"() <{callee = \"nd\", site = 3 : i64}> : () -> f16
    %4 = \"sea.fp.add\"(%0, %1) <{roundingmode = 0 : i32}> : (f32, f32) -> f32
    %5 = \"sea.fp.sub\"(%2, %2) <{roundingmode = 3 : i32}> : (bf16, bf16) -> bf16
    %6 = \"sea.fp.mul\"(%3, %3) <{roundingmode = 2 : i32}> : (f16, f16) -> f16
    %7 = \"sea.fp.fma\"(%0, %1, %4) <{roundingmode = 4 : i32}> : (f32, f32, f32) -> f32
    %8 = \"sea.fp.convert\"(%0) <{roundingmode = 0 : i32}> : (f32) -> f16
    %9 = \"sea.fp.convert\"(%3) <{roundingmode = 2 : i32}> : (f16) -> f32
    %10 = \"sea.nondet\"() <{callee = \"k\", site = 4 : i64}> : () -> i64
    %11 = \"sea.fp.from_si\"(%10) <{roundingmode = 0 : i32}> : (i64) -> f32
    %12 = \"sea.fp.from_ui\"(%10) <{roundingmode = 1 : i32}> : (i64) -> bf16
    %13 = \"sea.fp.to_si\"(%0) <{roundingmode = 3 : i32}> : (f32) -> i32
    %14 = \"sea.fp.to_ui\"(%0) <{roundingmode = 3 : i32, saturating}> : (f32) -> i1
    %15 = \"sea.fp.cmp\"(%0, %1) <{predicate = 4 : i64}> : (f32, f32) -> i1
    %16 = \"sea.fp.class\"(%3) <{mask = 519 : i32}> : (f16) -> i1
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) {sea.fp_env = {denormal = \"ieee\", fp_to_int = \"saturate\", nan = \"canonical\"}} : () -> ()

"

def noEnvText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"arith\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"nd\", site = 0 : i64}> : () -> f32
    %1 = \"sea.nondet\"() <{callee = \"nd\", site = 1 : i64}> : () -> f32
    %2 = \"sea.nondet\"() <{callee = \"nd\", site = 2 : i64}> : () -> bf16
    %3 = \"sea.nondet\"() <{callee = \"nd\", site = 3 : i64}> : () -> f16
    %4 = \"sea.fp.add\"(%0, %1) <{roundingmode = 0 : i32}> : (f32, f32) -> f32
    %5 = \"sea.fp.sub\"(%2, %2) <{roundingmode = 3 : i32}> : (bf16, bf16) -> bf16
    %6 = \"sea.fp.mul\"(%3, %3) <{roundingmode = 2 : i32}> : (f16, f16) -> f16
    %7 = \"sea.fp.fma\"(%0, %1, %4) <{roundingmode = 4 : i32}> : (f32, f32, f32) -> f32
    %8 = \"sea.fp.convert\"(%0) <{roundingmode = 0 : i32}> : (f32) -> f16
    %9 = \"sea.fp.convert\"(%3) <{roundingmode = 2 : i32}> : (f16) -> f32
    %10 = \"sea.nondet\"() <{callee = \"k\", site = 4 : i64}> : () -> i64
    %11 = \"sea.fp.from_si\"(%10) <{roundingmode = 0 : i32}> : (i64) -> f32
    %12 = \"sea.fp.from_ui\"(%10) <{roundingmode = 1 : i32}> : (i64) -> bf16
    %13 = \"sea.fp.to_si\"(%0) <{roundingmode = 3 : i32}> : (f32) -> i32
    %14 = \"sea.fp.to_ui\"(%0) <{roundingmode = 3 : i32, saturating}> : (f32) -> i1
    %15 = \"sea.fp.cmp\"(%0, %1) <{predicate = 4 : i64}> : (f32, f32) -> i1
    %16 = \"sea.fp.class\"(%3) <{mask = 519 : i32}> : (f16) -> i1
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()

"

/-- An environment sea-bed does not support: NaN payloads preserved. -/
def badEnvText : String :=
  arithText.replace "nan = \"canonical\"" "nan = \"preserve\""

/- The checker accepts every `sea.fp` op under `sea.fp_env`. -/
#guard (checked arithText).isSome

/- `sea-bed-run` refuses the program: its scan names every `sea.fp` op. -/
#guard (checked arithText).map Prog.fpOpNames == some ["sea.fp.add", "sea.fp.sub",
  "sea.fp.mul", "sea.fp.fma", "sea.fp.convert", "sea.fp.from_si", "sea.fp.from_ui",
  "sea.fp.to_si", "sea.fp.to_ui", "sea.fp.cmp", "sea.fp.class"]

/- The ops keep their formats, rounding modes, predicate and mask. -/
#guard (checked arithText).map (fun p => (p.blocks[0]!.body.filterMap fun
    | .eff _ (.fp _ op) _ _ _ => some op
    | _ => none)) == some [.bin .add .toNearestEven .f32, .bin .sub .towardZero .bf16,
  .bin .mul .upward .f16, .fma .toNearestAway .f32, .convert .toNearestEven .f32 .f16,
  .convert .upward .f16 .f32, .fromInt true .toNearestEven 64 .f32,
  .fromInt false .downward 64 .bf16, .toInt true .towardZero .f32 32 false,
  .toInt false .towardZero .f32 1 true, .cmp .olt .f32, .classify 519 .f16]

/- Without `sea.fp_env`, every `sea.fp` op is rejected. -/
#guard (checked noEnvText).isNone
#guard (problems noEnvText).all (·.endsWith "(fp.env-missing)")

/- An environment other than sea-bed's is rejected. -/
#guard (checked badEnvText).isNone
#guard (problems badEnvText).any (·.endsWith "(fp.env-unsupported)")

/-! ## Where `sea.fp_env` is read -/

/-- A module around a module around the program, the environment on the
outer one or on the program op. -/
def nestedText (outer prog : String) : String :=
  "\"builtin.module\"() ({
  \"builtin.module\"() ({
    \"sea.program\"() <{sym_name = \"n\"}> ({
      %0 = \"sea.nondet\"() <{callee = \"a\", site = 0 : i64}> : () -> f32
      %1 = \"sea.fp.add\"(%0, %0) <{roundingmode = 0 : i32}> : (f32, f32) -> f32
      \"sea.halt\"() : () -> ()
    }) " ++ prog ++ " : () -> ()
  }) : () -> ()
}) " ++ outer ++ " : () -> ()
"

/-- sea-mlir's environment, as an attribute dictionary. -/
def envAttr : String :=
  "{sea.fp_env = {denormal = \"ieee\", fp_to_int = \"saturate\", nan = \"canonical\"}}"

/- The inner module has no environment, and hides the outer one's. -/
#guard (problems (nestedText envAttr "")).any (·.endsWith "(fp.env-missing)")
/- An environment on the program op is refused. -/
#guard (problems (nestedText "" envAttr)).any
  (· == "sea.fp_env on sea.program: only a builtin.module carries it (fp.env-key)")

/-! ## The semantics is parametric in the interpretation -/

def paramText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"param\"}> ({
    %0 = \"sea.const\"() <{value = 1 : i32}> : () -> i32
    %1 = \"sea.const\"() <{value = 2 : i32}> : () -> i32
    %2 = \"sea.bitcast\"(%0) : (i32) -> f32
    %3 = \"sea.bitcast\"(%1) : (i32) -> f32
    %4 = \"sea.fp.add\"(%2, %3) <{roundingmode = 0 : i32}> : (f32, f32) -> f32
    %5 = \"sea.bitcast\"(%4) : (f32) -> i32
    %6 = \"sea.const\"() <{value = 3 : i32}> : () -> i32
    %7 = \"sea.icmp\"(%5, %6) <{predicate = 0 : i64}> : (i32, i32) -> i1
    \"sea.assert\"(%7) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) {sea.fp_env = {denormal = \"ieee\", fp_to_int = \"saturate\", nan = \"canonical\"}} : () -> ()

"

/-- An interpretation whose `sea.fp.add` adds the bits. -/
def addBits : FPInterp :=
  { FPInterp.zero with bin := fun _ k _ _ a b => if k == .add then a + b else 0 }

/- Under `addBits`, `1 + 2 == 3` on bits holds. Under the all-zero
interpretation the assert fails. -/
#guard (checked paramText).map (fun p => (traceOf p { Oracle.zero with fp := addBits }).2) ==
  some "halted"
#guard (checked paramText).map (fun p => (traceOf p Oracle.zero).2) == some "assert-failed"

/-! ## A loop theorem on a program with `sea.fp` ops -/

def fploopText : String := "\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"fploop\"}> ({
    %0 = \"sea.mem.nondet\"() <{name = \"m\", site = 0 : i64}> : () -> !sea.mem<!sea.ptr<64>, i8>
    %1 = \"sea.const\"() <{value = 64 : i64}> : () -> i64
    %2 = \"sea.alloca\"(%1) <{align = 4 : i64, site = 1 : i64}> : (i64) -> !sea.ptr<64>
    %3 = \"sea.const\"() <{value = 0 : i64}> : () -> i64
    \"sea.loop\"(%3, %0, %2)[^bb1] <{operandSegmentSizes = array<i32: 2, 1>}> ({
    ^bb0(%arg0: i64, %arg1: !sea.mem<!sea.ptr<64>, i8>, %arg2: !sea.ptr<64>):
      %5 = \"sea.const\"() <{value = 16 : i64}> : () -> i64
      %6 = \"sea.icmp\"(%arg0, %5) <{predicate = 6 : i64}> : (i64, i64) -> i1
      \"sea.cond_br\"(%6)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
    ^bb1:  // pred: ^bb0
      %7 = \"sea.fp.from_si\"(%arg0) <{roundingmode = 0 : i32}> : (i64) -> f32
      %8 = \"sea.fp.add\"(%7, %7) <{roundingmode = 0 : i32}> : (f32, f32) -> f32
      %9 = \"sea.bitcast\"(%8) : (f32) -> i32
      %10 = \"sea.const\"() <{value = 4 : i64}> : () -> i64
      %11 = \"sea.mul\"(%arg0, %10) : (i64, i64) -> i64
      %12 = \"sea.ptr.add\"(%arg2, %11) : (!sea.ptr<64>, i64) -> !sea.ptr<64>
      %13 = \"sea.store\"(%arg1, %12, %9) <{align = 4 : i64, inplace}> : (!sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>, i32) -> !sea.mem<!sea.ptr<64>, i8>
      %14 = \"sea.const\"() <{value = 1 : i64}> : () -> i64
      %15 = \"sea.add\"(%arg0, %14) : (i64, i64) -> i64
      \"sea.loop.next\"(%15, %13) : (i64, !sea.mem<!sea.ptr<64>, i8>) -> ()
    ^bb2:  // pred: ^bb0
      \"sea.loop.exit\"(%arg1) <{exit = 0 : i64}> : (!sea.mem<!sea.ptr<64>, i8>) -> ()
    }, {
    }) : (i64, !sea.mem<!sea.ptr<64>, i8>, !sea.ptr<64>) -> ()
  ^bb1(%4: !sea.mem<!sea.ptr<64>, i8>):  // pred: ^bb0
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) {sea.fp_env = {denormal = \"ieee\", fp_to_int = \"saturate\", nan = \"canonical\"}} : () -> ()

"

/-- The core of `fploop`. Block 2 is the loop's head, block 3 its body
(`sea.fp.from_si`, `sea.fp.add`, `sea.bitcast`, the store), block 4 its
exit. -/
def fploop : Prog where
  slots := 19
  blocks := #[
    { params := [], observe := []
      body := [
        .eff (some 0) (.memNondet 0) [] false "3:10",
        .pure 1 (.const (.bv 64 64)) [] true "4:10",
        .eff (some 2) (.alloca 1) [1] true "5:10",
        .pure 3 (.const (.bv 64 0)) [] true "6:10"]
      term := .loop [3, 0] [2] [.bv 64, .mem] [.ptr] [[.mem]] 2 [1]
        [(3, "8:10"), (2, "8:57")] none },
    { params := [4], observe := [], body := [], term := .halt "28:5" },
    { params := [5, 6, 7], observe := []
      body := [
        .pure 8 (.const (.bv 64 16)) [] true "9:12",
        .pure 9 (.icmp .ult 64) [5, 8] true "10:12"]
      term := .condBr 9 3 [] 4 [] },
    { params := [], observe := []
      body := [
        .eff (some 10) (.fp {} (.fromInt true .toNearestEven 64 .f32)) [5] true "13:12",
        .eff (some 11) (.fp {} (.bin .add .toNearestEven .f32)) [10, 10] true "14:12",
        .pure 12 (.bitcast 32) [11] true "15:12",
        .pure 13 (.const (.bv 64 4)) [] true "16:13",
        .pure 14 (.bin .mul 64) [5, 13] true "17:13",
        .pure 15 .ptrAdd [7, 14] true "18:13",
        .eff (some 16) (.store 4 false) [6, 15, 12] false "19:13",
        .pure 17 (.const (.bv 64 1)) [] true "20:13",
        .pure 18 (.bin .add 64) [5, 17] true "21:13"]
      term := .next [18, 16] [(18, "8:10")] "22:7" },
    { params := [], observe := [], body := [], term := .exit 0 [6] "24:7" }]

/- It is what the parser and the checker give. -/
#guard checked fploopText == some fploop

#guard fploop.fpOpNames == ["sea.fp.from_si", "sea.fp.add"]

/-- The loop body, blocks 2, 3 and 4, stores no pointer: the bits of a
`sea.fp` value are an integer. -/
theorem fploop_body : fploop.noPtrOpsOn [2, 3, 4] = true := by decide

/-- A state of a counter and a pointer-free memory has `MemNoPtr`. -/
theorem kinds_state (i : BitVec 64) {m : Mem} (hm : m.NoPtr) :
    Kinds.All MemNoPtr [.bv 64, .mem] (i, m) := by
  intro v hv
  rw [show Kinds.toVals [.bv 64, .mem] (i, m) = [Val.bv 64 i, Val.mem m] from rfl] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · trivial
  · exact hm

/-- Every input of one pointer has `MemNoPtr`. -/
theorem kinds_ptr (p : Ptr) : Kinds.All MemNoPtr [.ptr] p := by
  intro v hv
  rw [show Kinds.toVals [.ptr] p = [Val.ptr p] from rfl, List.mem_singleton] at hv
  subst hv
  trivial

/-- **The loop exits with a pointer-free memory, under every
interpretation of the `sea.fp` ops.** `Prog.loop_exit_noPtr` applied to
a loop with `sea.fp.from_si` and `sea.fp.add`: it holds for every oracle
`o`, whatever its interpretation `o.fp`, with no hypothesis on it. -/
theorem fploop_exit (lf fuel : Nat) (p0 : Ptr) (i0 : BitVec 64) {m0 : Mem} (hm0 : m0.NoPtr)
    (o : Oracle) (t : ObjTable) :
    Holds (Sea.loop lf (fploop.loopBody lf fuel [.bv 64, .mem] [.ptr] [[.mem]] 2) p0 (i0, m0))
      (fun e _ => Exits.All MemNoPtr [[.mem]] e) (fun _ => True) o t :=
  Prog.loop_exit_noPtr (ss := [.bv 64, .mem]) (xs := [.ptr]) (es := [[.mem]]) (head := 2)
    fploop_body lf fuel (by decide) (kinds_ptr p0) (kinds_state i0 hm0) o t

/-- The same, with the interpretation named: for every `I`, on the oracle
`o` with its interpretation replaced by `I`. -/
example (I : FPInterp) (lf fuel : Nat) (p0 : Ptr) (i0 : BitVec 64) {m0 : Mem}
    (hm0 : m0.NoPtr) (o : Oracle) (t : ObjTable) :
    Holds (Sea.loop lf (fploop.loopBody lf fuel [.bv 64, .mem] [.ptr] [[.mem]] 2) p0 (i0, m0))
      (fun e _ => Exits.All MemNoPtr [[.mem]] e) (fun _ => True) { o with fp := I } t :=
  fploop_exit lf fuel p0 i0 hm0 _ t

/-! ## The deep VC generator -/

namespace Bits

sea_deep_text SeaBed.Tests.Float.Bits "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"bits\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"a\", site = 0 : i64}> : () -> f32
    %1 = \"sea.bitcast\"(%0) : (f32) -> i32
    %2 = \"sea.bitcast\"(%1) : (i32) -> f32
    %3 = \"sea.bitcast\"(%2) : (f32) -> i32
    %4 = \"sea.icmp\"(%1, %3) <{predicate = 0 : i64}> : (i32, i32) -> i1
    \"sea.assert\"(%4) : (i1) -> ()
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) : () -> ()
"

/-- A float's bits survive a round trip through `sea.bitcast`. -/
theorem safe : Sea.Safe Bits.A.denote := by
  sea_deep_vcgen

/--
info: 'SeaBed.Tests.Float.Bits.safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms safe

end Bits

/--
error: sea_deep: block 0: sea.fp.add: the sea.fp ops are uninterpreted (the oracle's FP interpretation); certificates and sea_deep have no rule for them
-/
#guard_msgs in
sea_deep_text SeaBed.Tests.Float.Arith "
\"builtin.module\"() ({
  \"sea.program\"() <{sym_name = \"arith\"}> ({
    %0 = \"sea.nondet\"() <{callee = \"a\", site = 0 : i64}> : () -> f32
    %1 = \"sea.fp.add\"(%0, %0) <{roundingmode = 0 : i32}> : (f32, f32) -> f32
    \"sea.halt\"() : () -> ()
  }) : () -> ()
}) {sea.fp_env = {denormal = \"ieee\", fp_to_int = \"saturate\", nan = \"canonical\"}} : () -> ()
"

/-! ## The passive printer -/

/-- The passive file of a checked program, or the printer's refusal. -/
def passiveOf (text : String) : Except String String :=
  match checked text with
  | some p => PassivePrint.passiveFile (passivize p) "X"
  | none => .error "not checked"

#guard (passiveOf movesText).isOk
#guard match passiveOf paramText with
  | .error m => m.startsWith "block 0: sea.fp.add: the sea.fp ops are uninterpreted"
  | .ok _ => false

/-! ## A refinement keeps the interpretation -/

/-- `y := fp.add x x` (or `fp.mul`); `assert y == 0`. -/
def progK (k : FpBin) : Sea Unit := do
  let x ← Sea.nondet 32 0
  let y ← Sea.fp (fun I => I.bin {} k .toNearestEven .f32 x x)
  Sea.check 7 (y == 0)

/-- Every result is 1. -/
def oneI : FPInterp := { FPInterp.zero with bin := fun _ _ _ f _ _ => 1#f.width }

/-- `fp.add` gives 1, `fp.mul` gives 0. -/
def splitI : FPInterp :=
  { FPInterp.zero with bin := fun _ k _ f _ _ => if k == .add then 1#f.width else 0#f.width }

/-- With the interpretation free, both programs fail an assert: `FailsAt`
does not tell `fp.add` from `fp.mul`. -/
theorem failsAt_progK (k : FpBin) : FailsAt (progK k) .empty :=
  ⟨{ Oracle.zero with fp := oneI }, 7, by cases k <;> rfl⟩

/-- Under `splitI` alone, the `fp.add` program fails an assert and the
`fp.mul` program does not. -/
theorem failsAtUnder_progK :
    FailsAtUnder (· = splitI) (progK .add) .empty ∧
      ¬ FailsAtUnder (· = splitI) (progK .mul) .empty := by
  refine ⟨⟨{ Oracle.zero with fp := splitI }, 7, rfl, rfl⟩, ?_⟩
  rintro ⟨o, site, hI, h⟩
  have e : ∀ x : BitVec 32, splitI.bin {} .mul .toNearestEven .f32 x x = 0 := fun _ => rfl
  have : (progK .mul).run' o .empty = .ok ((), .empty) := by
    simp only [progK, run'_bind, run'_nondet]
    show (if (o.fp.bin {} .mul .toNearestEven .f32 _ _ == 0) = true then _ else _) = _
    rw [hI, e]; rfl
  rw [this] at h
  cases h

/-- **A refinement cannot change the interpretation**: even with every
key a witness, the `fp.mul` program does not refine the `fp.add`
program. Under `splitI`, `fp.add` fails; a witness oracle keeps `splitI`,
under which `fp.mul` halts. -/
theorem not_refines_progK : ¬ Refines (fun _ _ => True) (progK .add) (progK .mul) := by
  intro h
  obtain ⟨o', ha, hc⟩ := h { Oracle.zero with fp := splitI } .empty _ rfl (by
    show (Except.error (Outcome.failed 7) : Except Outcome (Unit × ObjTable)) ≠ _; simp)
  have hfp : o'.fp = splitI := ha.1
  have : (progK .mul).run' o' .empty = .ok ((), .empty) := by
    have e : ∀ x : BitVec 32, splitI.bin {} .mul .toNearestEven .f32 x x = 0 := fun _ => rfl
    simp only [progK, run'_bind, run'_nondet]
    show (if (o'.fp.bin {} .mul .toNearestEven .f32 _ _ == 0) = true then _ else _) = _
    rw [hfp, e]; rfl
  rw [this] at hc
  rcases hc with h | ⟨e, h, _⟩ <;> cases h

/-! ## Axioms -/

/--
info: 'SeaBed.Tests.Float.fploop_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms fploop_exit

/--
info: 'SeaBed.Deep.EffOp.eval_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms EffOp.eval_fp

/-- info: 'SeaBed.FpOp.eval_ok_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms FpOp.eval_ok_iff

/--
info: 'SeaBed.Sea.fp_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Sea.fp_spec

/--
info: 'SeaBed.Tests.Float.not_refines_progK' depends on axioms: [propext]
-/
#guard_msgs in #print axioms not_refines_progK

/--
info: 'SeaBed.Sea.Refines.safeUnder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Refines.safeUnder

/--
info: 'SeaBed.WitnessMerge.failsAtUnder_merged_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms WitnessMerge.failsAtUnder_merged_iff

/--
info: 'SeaBed.WitnessMerge.safeUnder_oneNondet_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms WitnessMerge.safeUnder_oneNondet_iff

end SeaBed.Tests.Float
