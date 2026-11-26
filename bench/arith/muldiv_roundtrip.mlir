// muldiv_roundtrip: a floor mul-div then a ceiling mul-div back never gains.
// Property: a, b, c : u64, b != 0, c != 0, in 128 bits:
//   q = floor(a * b / c), r = floor((q * c + b - 1) / b) = ceil(q * c / b)
//   ==>  r <= a.
// Ground truth: TRUE. q * c <= a * b, so ceil(q*c / b) <= ceil(a*b / b) = a.
//   No wrap: q*c <= a*b <= (2^64-1)^2, and adding b - 1 < 2^64 stays
//   below 2^128.
// Class: mul-div round trip (shares to assets and back), chain of two
//   mul-divs, 128-bit via zext.
// Lean: SeaBed/Bench/Arith/MulDivRoundtrip.lean
sea.program @muldiv_roundtrip {
^entry:
  %a = sea.nondet "nondet_u64" [0] : i64
  %b = sea.nondet "nondet_u64" [1] : i64
  %c = sea.nondet "nondet_u64" [2] : i64
  %zero = sea.const 0 : i64
  %one = sea.const 1 : i128
  %bnz = sea.icmp ne, %b, %zero : i64
  sea.assume %bnz
  %cnz = sea.icmp ne, %c, %zero : i64
  sea.assume %cnz
  %wa = sea.zext %a : i64 to i128
  %wb = sea.zext %b : i64 to i128
  %wc = sea.zext %c : i64 to i128
  %ab = sea.mul %wa, %wb : i128
  %q = sea.udiv %ab, %wc : i128
  %qc = sea.mul %q, %wc : i128
  %bm1 = sea.sub %wb, %one : i128
  %num = sea.add %qc, %bm1 : i128
  %r = sea.udiv %num, %wb : i128
  %e = sea.icmp ule, %r, %wa : i128
  sea.assert %e
  sea.halt
}
