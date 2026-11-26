// ceil_div_unguarded: ceil_div without the no-overflow assumption.
// Property: a, b : u64, b != 0  ==>
//   (a + b - 1) udiv b = a udiv b + (a urem b != 0 ? 1 : 0).
// Ground truth: FALSE. a + b - 1 can wrap.
// Counterexample: a = 2^64 - 1, b = 2: a + 1 wraps to 0, so the left side is
//   0; the right side is (2^63 - 1) + 1 = 2^63.
//   sea-run --input=0=18446744073709551615 --input=1=2  ->  assert-failed
// Class: ceiling division; false (overflow at the top of the range).
// Lean: SeaBed/Bench/Arith/CeilDivUnguarded.lean
sea.program @ceil_div_unguarded {
^entry:
  %a = sea.nondet "nondet_u64" [0] : i64
  %b = sea.nondet "nondet_u64" [1] : i64
  %zero = sea.const 0 : i64
  %one = sea.const 1 : i64
  %bnz = sea.icmp ne, %b, %zero : i64
  sea.assume %bnz
  %bm1 = sea.sub %b, %one : i64
  %t = sea.add %a, %bm1 : i64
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
