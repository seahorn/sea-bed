// muldiv_superadd: same-denominator floor mul-div is superadditive.
// Property: x, y, p, q : u64, x + y does not wrap, q != 0  ==>
//   floor(x*p/q) + floor(y*p/q) <= floor((x+y)*p/q), in 128 bits.
// Ground truth: TRUE. With s = x + y < 2^64 every product is < 2^128.
//   floor(u) + floor(v) <= floor(u + v) for reals u, v >= 0, with
//   u = x*p/q, v = y*p/q. The left sum is at most the right side, which is
//   < 2^128, so it does not wrap either.
// Class: mul-div rounding, 128-bit via zext.
// Lean: SeaBed/Bench/Arith/MulDivSuperadd.lean
sea.program @muldiv_superadd {
^entry:
  %x = sea.nondet "nondet_u64" [0] : i64
  %y = sea.nondet "nondet_u64" [1] : i64
  %p = sea.nondet "nondet_u64" [2] : i64
  %q = sea.nondet "nondet_u64" [3] : i64
  %zero = sea.const 0 : i64
  %qnz = sea.icmp ne, %q, %zero : i64
  sea.assume %qnz
  %s = sea.add %x, %y : i64
  %nowrap = sea.icmp uge, %s, %x : i64
  sea.assume %nowrap
  %wx = sea.zext %x : i64 to i128
  %wy = sea.zext %y : i64 to i128
  %ws = sea.zext %s : i64 to i128
  %wp = sea.zext %p : i64 to i128
  %wq = sea.zext %q : i64 to i128
  %nx = sea.mul %wx, %wp : i128
  %ny = sea.mul %wy, %wp : i128
  %ns = sea.mul %ws, %wp : i128
  %fx = sea.udiv %nx, %wq : i128
  %fy = sea.udiv %ny, %wq : i128
  %fs = sea.udiv %ns, %wq : i128
  %lhs = sea.add %fx, %fy : i128
  %e = sea.icmp ule, %lhs, %fs : i128
  sea.assert %e
  sea.halt
}
