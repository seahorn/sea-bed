// muldiv_monotone: floor mul-div is monotone in the numerator.
// Property: sa, sb, p, q : u64, sa <= sb, q != 0  ==>
//   floor(sa * p / q) <= floor(sb * p / q), products and quotients in 128 bits.
// Ground truth: TRUE. The operands are zero-extended to 128 bits, so
//   sa * p, sb * p < 2^128 do not wrap; sa*p <= sb*p, and floor division by
//   q >= 1 is monotone.
// Class: mul-div monotonicity (the share/asset conversion core), 128-bit
//   via zext.
// Lean: SeaBed/Bench/Arith/MulDivMonotone.lean
sea.program @muldiv_monotone {
^entry:
  %sa = sea.nondet "nondet_u64" [0] : i64
  %sb = sea.nondet "nondet_u64" [1] : i64
  %p = sea.nondet "nondet_u64" [2] : i64
  %q = sea.nondet "nondet_u64" [3] : i64
  %zero = sea.const 0 : i64
  %le = sea.icmp ule, %sa, %sb : i64
  sea.assume %le
  %qnz = sea.icmp ne, %q, %zero : i64
  sea.assume %qnz
  %wa = sea.zext %sa : i64 to i128
  %wb = sea.zext %sb : i64 to i128
  %wp = sea.zext %p : i64 to i128
  %wq = sea.zext %q : i64 to i128
  %na = sea.mul %wa, %wp : i128
  %nb = sea.mul %wb, %wp : i128
  %fa = sea.udiv %na, %wq : i128
  %fb = sea.udiv %nb, %wq : i128
  %e = sea.icmp ule, %fa, %fb : i128
  sea.assert %e
  sea.halt
}
