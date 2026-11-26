// ceil_div: the (a + b - 1) / b idiom is floor division plus a remainder bit.
// Property: a, b : u64, b != 0, a + (b - 1) does not wrap  ==>
//   (a + b - 1) udiv b = a udiv b + (a urem b != 0 ? 1 : 0).
// Ground truth: TRUE. Write a = q*b + r with 0 <= r < b. Then
//   a + b - 1 = q*b + (r + b - 1); if r = 0 the second term is in [0, b),
//   so the quotient is q; if r >= 1 it is in [b, 2b - 1), so it is q + 1.
// Class: ceiling division under a no-overflow assumption.
// Lean: SeaBed/Bench/Arith/CeilDiv.lean
sea.program @ceil_div {
^entry:
  %a = sea.nondet "nondet_u64" [0] : i64
  %b = sea.nondet "nondet_u64" [1] : i64
  %zero = sea.const 0 : i64
  %one = sea.const 1 : i64
  %bnz = sea.icmp ne, %b, %zero : i64
  sea.assume %bnz
  %bm1 = sea.sub %b, %one : i64
  %t = sea.add %a, %bm1 : i64
  %nowrap = sea.icmp uge, %t, %a : i64
  sea.assume %nowrap
  %l = sea.udiv %t, %b : i64
  %q = sea.udiv %a, %b : i64
  %r = sea.urem %a, %b : i64
  %rnz = sea.icmp ne, %r, %zero : i64
  %bit = sea.zext %rnz : i1 to i64
  %rhs = sea.add %q, %bit : i64
  %e = sea.icmp eq, %l, %rhs : i64
  sea.assert %e
  sea.halt
}
