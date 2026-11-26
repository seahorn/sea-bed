// toassets_additivity: ERC4626-style share-to-asset conversion is additive
// from below, with the totals adjusted after the first conversion.
// Property: x, y, TA, TS : u64, TS != 0; in 256 bits, with
//   conv(s, A, S) = floor(s * A / S):
//   ax = conv(x, TA, TS), ay = conv(y, TA + ax, TS + x),
//   axy = conv(x + y, TA, TS)  ==>  ax + ay <= axy.
// Ground truth: TRUE. ax <= x*TA/TS, so (TA + ax) / (TS + x)
//   <= (TA + x*TA/TS) / (TS + x) = TA/TS, hence ay <= y*TA/TS. Then
//   ax + ay <= ax + y*TA/TS <= (x + y)*TA/TS, and ax + ay is an integer,
//   so it is <= axy. No wrap: every operand is < 2^130, every product
//   < 2^194.
// Class: nested mul-divs, the second denominator depends on the first
//   result (chain of three), 256-bit via zext.
// Lean: SeaBed/Bench/Arith/ToAssetsAdditivity.lean
sea.program @toassets_additivity {
^entry:
  %x = sea.nondet "nondet_u64" [0] : i64
  %y = sea.nondet "nondet_u64" [1] : i64
  %ta = sea.nondet "nondet_u64" [2] : i64
  %ts = sea.nondet "nondet_u64" [3] : i64
  %zero = sea.const 0 : i64
  %tsnz = sea.icmp ne, %ts, %zero : i64
  sea.assume %tsnz
  %wx = sea.zext %x : i64 to i256
  %wy = sea.zext %y : i64 to i256
  %wta = sea.zext %ta : i64 to i256
  %wts = sea.zext %ts : i64 to i256
  %nx = sea.mul %wx, %wta : i256
  %ax = sea.udiv %nx, %wts : i256
  %ta2 = sea.add %wta, %ax : i256
  %ts2 = sea.add %wts, %wx : i256
  %ny = sea.mul %wy, %ta2 : i256
  %ay = sea.udiv %ny, %ts2 : i256
  %sxy = sea.add %wx, %wy : i256
  %nxy = sea.mul %sxy, %wta : i256
  %axy = sea.udiv %nxy, %wts : i256
  %lhs = sea.add %ax, %ay : i256
  %e = sea.icmp ule, %lhs, %axy : i256
  sea.assert %e
  sea.halt
}
