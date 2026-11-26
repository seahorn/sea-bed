// muldiv_up_down: rounding-up and rounding-down mul-div differ by at most one.
// Property: x, y, d : u64, d != 0, n = x * y in 128 bits  ==>
//   down = floor(n / d), up = floor((n + d - 1) / d):
//   down <= up and up - down <= 1.
// Ground truth: TRUE. n <= (2^64-1)^2, so n + d - 1 < 2^128 does not wrap;
//   up is the ceiling of n / d, and floor <= ceil <= floor + 1.
// Class: DeFi fixed-point mulDiv rounding (mulDivDown / mulDivUp),
//   128-bit via zext.
// Lean: SeaBed/Bench/Arith/MulDivUpDown.lean
sea.program @muldiv_up_down {
^entry:
  %x = sea.nondet "nondet_u64" [0] : i64
  %y = sea.nondet "nondet_u64" [1] : i64
  %d = sea.nondet "nondet_u64" [2] : i64
  %zero = sea.const 0 : i64
  %one = sea.const 1 : i128
  %dnz = sea.icmp ne, %d, %zero : i64
  sea.assume %dnz
  %wx = sea.zext %x : i64 to i128
  %wy = sea.zext %y : i64 to i128
  %wd = sea.zext %d : i64 to i128
  %n = sea.mul %wx, %wy : i128
  %down = sea.udiv %n, %wd : i128
  %dm1 = sea.sub %wd, %one : i128
  %nu = sea.add %n, %dm1 : i128
  %up = sea.udiv %nu, %wd : i128
  %ge = sea.icmp ule, %down, %up : i128
  %diff = sea.sub %up, %down : i128
  %close = sea.icmp ule, %diff, %one : i128
  %e = sea.and %ge, %close : i1
  sea.assert %e
  sea.halt
}
