-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-!
# Floating-point values as bits, and the interpretation of the `sea.fp` ops

sea-mlir's floats (`f32`, `f16`, `bf16`) are the IEEE encodings of their
format, and sea-bed keeps them as exactly that: a value of a float type is
a bit-vector of the format's width. Moves (`sea.const`, `sea.select`,
block arguments, `sea.bitcast` to and from the integer of the same width,
loads and stores through a bitcast) are moves of bits, and need nothing
from this module.

The arithmetic, comparison and conversion ops of the `sea.fp` family are
not given a meaning here. Their meaning is an *interpretation*,
`FPInterp`: one total, deterministic function per op shape, indexed by
the format, the rounding mode, the compare predicate or class mask, and
the module's FP environment. sea-bed's semantics takes the interpretation
as a parameter (it is a field of the oracle, `Oracle.fp`), so a theorem
about runs holds for every interpretation, IEEE's among them, and no
theorem rests on a property of floating-point arithmetic it does not
state.

A later axiomatization is a predicate on interpretations, assumed as a
hypothesis of the theorems that need it, for instance that converting a
small integer to a float and back is the identity:

    def SmallIntsExact (I : FPInterp) (e : FpEnv) (f : FpFormat) (n : Nat) : Prop :=
      ∀ x : BitVec 32, x.toInt.natAbs ≤ n →
        I.toInt e true .towardZero f 32 (I.fromInt e true .toNearestEven 32 f x) = x

No such predicate is defined yet; `FPInterp.zero` is the interpretation
the executable runs use, and they refuse the programs it would be
observed in.
-/

namespace SeaBed

/-- A floating-point format of sea-mlir: IEEE binary32, binary16 and
bfloat16. -/
inductive FpFormat where
  | f32 | f16 | bf16
  deriving Repr, BEq, DecidableEq, Inhabited, Hashable

namespace FpFormat

/-- The width of the encoding. -/
def width : FpFormat → Nat
  | .f32 => 32
  | .f16 => 16
  | .bf16 => 16

/-- The bits of the exponent field. -/
def expBits : FpFormat → Nat
  | .f32 => 8
  | .f16 => 5
  | .bf16 => 8

/-- The bits of the trailing significand field. -/
def manBits : FpFormat → Nat
  | .f32 => 23
  | .f16 => 10
  | .bf16 => 7

/-- The MLIR name of the type. -/
def name : FpFormat → String
  | .f32 => "f32"
  | .f16 => "f16"
  | .bf16 => "bf16"

/-- The format of an MLIR type name. -/
def ofName? : String → Option FpFormat
  | "f32" => some .f32
  | "f16" => some .f16
  | "bf16" => some .bf16
  | _ => none

instance : ToString FpFormat := ⟨name⟩

end FpFormat

/-- A rounding mode, with the names and the order of the MLIR arith
dialect (the generic form stores the number). -/
inductive RoundingMode where
  | toNearestEven | downward | upward | towardZero | toNearestAway
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The rounding mode of its number in the generic form. -/
def RoundingMode.ofNat? : Nat → Option RoundingMode
  | 0 => some .toNearestEven
  | 1 => some .downward
  | 2 => some .upward
  | 3 => some .towardZero
  | 4 => some .toNearestAway
  | _ => none

/-- The 16 predicates of `arith.cmpf`, in its order: `false`, `oeq`,
`ogt`, `oge`, `olt`, `ole`, `one`, `ord`, `ueq`, `ugt`, `uge`, `ult`,
`ule`, `une`, `uno`, `true`. -/
inductive FCmpPred where
  | alwaysFalse | oeq | ogt | oge | olt | ole | one | ord
  | ueq | ugt | uge | ult | ule | une | uno | alwaysTrue
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The predicate of its number in the generic form. -/
def FCmpPred.ofNat? (n : Nat) : Option FCmpPred :=
  [FCmpPred.alwaysFalse, .oeq, .ogt, .oge, .olt, .ole, .one, .ord,
   .ueq, .ugt, .uge, .ult, .ule, .une, .uno, .alwaysTrue][n]?

/-- What an FP op makes of a NaN result: `canonical`, the one quiet NaN
of each format, is the only value sea-mlir supports. -/
inductive FpNan where
  | canonical
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Subnormal inputs and results: `ieee`, as IEEE 754, is the only value
sea-mlir supports. -/
inductive FpDenormal where
  | ieee
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A float-to-integer conversion out of range or of a NaN: `saturate`
(NaN gives 0) is the only value sea-mlir supports. -/
inductive FpToIntRule where
  | saturate
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The FP environment of a module, its `sea.fp_env` attribute: the
engine-specific choices the ops' values depend on. -/
structure FpEnv where
  nan : FpNan := .canonical
  denormal : FpDenormal := .ieee
  fpToInt : FpToIntRule := .saturate
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The binary arithmetic ops. -/
inductive FpBin where
  | add | sub | mul
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A `sea.fp` op with its static parameters: the formats, the rounding
mode, the integer width of a conversion, the predicate or the class
mask. `toInt`'s `saturating` changes no value (sea-mlir: it only marks a
source that saturates by definition), so the interpretation does not see
it. -/
inductive FpOp where
  /-- `sea.fp.add`, `sub`, `mul`. -/
  | bin (k : FpBin) (rm : RoundingMode) (f : FpFormat)
  /-- `sea.fp.fma`: `a * b + c`, rounded once. -/
  | fma (rm : RoundingMode) (f : FpFormat)
  /-- `sea.fp.convert` from `src` to `dst`. -/
  | convert (rm : RoundingMode) (src dst : FpFormat)
  /-- `sea.fp.from_si` (`signed`) and `from_ui` of a `w`-bit integer. -/
  | fromInt (signed : Bool) (rm : RoundingMode) (w : Nat) (f : FpFormat)
  /-- `sea.fp.to_si` (`signed`) and `to_ui` to a `w`-bit integer. -/
  | toInt (signed : Bool) (rm : RoundingMode) (f : FpFormat) (w : Nat) (saturating : Bool)
  /-- `sea.fp.cmp`. -/
  | cmp (p : FCmpPred) (f : FpFormat)
  /-- `sea.fp.class`: the 10-bit class mask of `llvm.is.fpclass`. -/
  | classify (mask : Nat) (f : FpFormat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The MLIR name of the op. -/
def FpOp.name : FpOp → String
  | .bin .add .. => "sea.fp.add"
  | .bin .sub .. => "sea.fp.sub"
  | .bin .mul .. => "sea.fp.mul"
  | .fma .. => "sea.fp.fma"
  | .convert .. => "sea.fp.convert"
  | .fromInt true .. => "sea.fp.from_si"
  | .fromInt false .. => "sea.fp.from_ui"
  | .toInt true .. => "sea.fp.to_si"
  | .toInt false .. => "sea.fp.to_ui"
  | .cmp .. => "sea.fp.cmp"
  | .classify .. => "sea.fp.class"

/-- An interpretation of the `sea.fp` ops: a total, deterministic
function for each op shape, on the bits of the operands. Nothing is
assumed about the functions; sea-bed's theorems hold for every
interpretation (module docstring). The environment is an argument of
each, so that a property of an interpretation can depend on it. -/
structure FPInterp where
  /-- `sea.fp.add`, `sub`, `mul`. -/
  bin : FpEnv → FpBin → RoundingMode → (f : FpFormat) →
    BitVec f.width → BitVec f.width → BitVec f.width
  /-- `sea.fp.fma`. -/
  fma : FpEnv → RoundingMode → (f : FpFormat) →
    BitVec f.width → BitVec f.width → BitVec f.width → BitVec f.width
  /-- `sea.fp.convert`. -/
  convert : FpEnv → RoundingMode → (src dst : FpFormat) → BitVec src.width → BitVec dst.width
  /-- `sea.fp.from_si` (`true`) and `from_ui` of a `w`-bit integer. -/
  fromInt : FpEnv → (signed : Bool) → RoundingMode → (w : Nat) → (f : FpFormat) →
    BitVec w → BitVec f.width
  /-- `sea.fp.to_si` (`true`) and `to_ui` to a `w`-bit integer. -/
  toInt : FpEnv → (signed : Bool) → RoundingMode → (f : FpFormat) → (w : Nat) →
    BitVec f.width → BitVec w
  /-- `sea.fp.cmp`. -/
  cmp : FpEnv → FCmpPred → (f : FpFormat) → BitVec f.width → BitVec f.width → Bool
  /-- `sea.fp.class` with a class mask. -/
  classify : FpEnv → Nat → (f : FpFormat) → BitVec f.width → Bool

/-- The interpretation the executable runs use: every value 0, every test
false. It is a placeholder, not a model of IEEE arithmetic: `sea-bed-run`
refuses a program with a `sea.fp` op, so its values are never reported. -/
def FPInterp.zero : FPInterp where
  bin _ _ _ f _ _ := 0#f.width
  fma _ _ f _ _ _ := 0#f.width
  convert _ _ _ dst _ := 0#dst.width
  fromInt _ _ _ _ f _ := 0#f.width
  toInt _ _ _ _ w _ := 0#w
  cmp _ _ _ _ _ := false
  classify _ _ _ _ := false

instance : Inhabited FPInterp := ⟨FPInterp.zero⟩

/-! ## Float literals

MLIR prints a float attribute in decimal (`1.500000e+00`) when the text
reads back to the same value, and as its bits in hex (`0x7FC00001`)
otherwise. The decimal form is read here into the bits, rounded to
nearest, ties to even, as MLIR's parser rounds it. -/

/-- `num / (den * 2^k)` rounded to the nearest integer, ties to even. -/
def roundDivPow2 (num den : Nat) (k : Int) : Nat :=
  let n := if k < 0 then num * 2 ^ (-k).toNat else num
  let d := if k < 0 then den else den * 2 ^ k.toNat
  let q := n / d
  let r := n % d
  if 2 * r > d || (2 * r == d && q % 2 == 1) then q + 1 else q

/-- Whether `num / den ≥ 2^e`. -/
def geqPow2 (num den : Nat) (e : Int) : Bool :=
  if e ≥ 0 then num ≥ den * 2 ^ e.toNat else num * 2 ^ (-e).toNat ≥ den

/-- The bits of `(-1)^neg * num / den` in format `f`, rounded to nearest,
ties to even; an overflow is an infinity. `den > 0`. -/
def FpFormat.encode (f : FpFormat) (neg : Bool) (num den : Nat) : Nat :=
  let sign := if neg then 2 ^ (f.width - 1) else 0
  if num == 0 then sign else
  let bias : Int := 2 ^ (f.expBits - 1) - 1
  let emin : Int := 1 - bias
  -- the binary exponent: `2^e ≤ num / den < 2^(e + 1)`
  let e0 : Int := (Nat.log2 num : Int) - (Nat.log2 den : Int)
  let e := if geqPow2 num den e0 then
      (if geqPow2 num den (e0 + 1) then e0 + 1 else e0)
    else e0 - 1
  let inf := sign + (2 ^ f.expBits - 1) * 2 ^ f.manBits
  if e < emin then
    -- subnormal; a significand of `2^manBits` is the least normal number,
    -- whose encoding is the same sum
    sign + roundDivPow2 num den (emin - f.manBits)
  else
    let s := roundDivPow2 num den (e - f.manBits)
    let (e, s) := if s == 2 ^ (f.manBits + 1) then (e + 1, s / 2) else (e, s)
    if e > bias then inf
    else sign + (e + bias).toNat * 2 ^ f.manBits + (s - 2 ^ f.manBits)

/-- The bits of a decimal float literal, `[-]d*[.d*][(e|E)[+-]d+]`, in
format `f`, or `none` if the text is not one. -/
def FpFormat.ofDecimal? (f : FpFormat) (s : String) : Option Nat := do
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let (ip, cs) := (cs.takeWhile Char.isDigit, cs.dropWhile Char.isDigit)
  let (fp, cs) := match cs with
    | '.' :: r => (r.takeWhile Char.isDigit, r.dropWhile Char.isDigit)
    | r => ([], r)
  if ip.isEmpty && fp.isEmpty then none
  let ex : Int ← match cs with
    | [] => some 0
    | c :: r =>
      if c != 'e' && c != 'E' then none
      else
        let (eneg, r) := match r with
          | '-' :: r => (true, r)
          | '+' :: r => (false, r)
          | r => (false, r)
        if r.isEmpty || !r.all Char.isDigit then none
        let v := (String.ofList r).toNat!
        some (if eneg then -(v : Int) else v)
  let digits := (String.ofList (ip ++ fp)).toNat!
  let e10 := ex - fp.length
  -- `10^(mag - 1) ≤ digits * 10^e10 < 10^mag`: far outside every format's
  -- range the value is an infinity or a zero, without computing `10^e10`
  let mag : Int := e10 + (toString digits).length
  let sign := if neg then 2 ^ (f.width - 1) else 0
  if digits == 0 || mag < -400 then return sign
  if mag > 400 then return sign + (2 ^ f.expBits - 1) * 2 ^ f.manBits
  let (num, den) := if e10 ≥ 0 then (digits * 10 ^ e10.toNat, 1) else (digits, 10 ^ (-e10).toNat)
  some (f.encode neg num den)

end SeaBed
