// cube_monotone: the cube is monotone below the overflow bound.
// Property: a, b : u64, a <= b, b < 2^21  ==>  a*a*a <= b*b*b.
// Ground truth: TRUE. b^3 < 2^63, so neither cube wraps, and x -> x^3 is
//   monotone on the naturals.
// Class: high degree (3) under a no-overflow assumption.
// Lean: SeaBed/Bench/Arith/CubeMonotone.lean
sea.program @cube_monotone {
^entry:
  %a = sea.nondet "nondet_u64" [0] : i64
  %b = sea.nondet "nondet_u64" [1] : i64
  %lim = sea.const 2097152 : i64
  %le = sea.icmp ule, %a, %b : i64
  sea.assume %le
  %bs = sea.icmp ult, %b, %lim : i64
  sea.assume %bs
  %a2 = sea.mul %a, %a : i64
  %a3 = sea.mul %a2, %a : i64
  %b2 = sea.mul %b, %b : i64
  %b3 = sea.mul %b2, %b : i64
  %e = sea.icmp ule, %a3, %b3 : i64
  sea.assert %e
  sea.halt
}
