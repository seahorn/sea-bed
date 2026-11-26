// muldiv_monotone_wrap: muldiv_monotone computed in 64 bits.
// Property: sa, sb, p, q : u64, sa <= sb, q != 0  ==>
//   (sa * p) udiv q <= (sb * p) udiv q, all in 64 bits.
// Ground truth: FALSE. sb * p can wrap below sa * p.
// Counterexample: sa = 1, sb = 2^63, p = 2, q = 1: sa*p = 2, sb*p wraps to 0.
//   sea-run --input=0=1 --input=1=9223372036854775808 --input=2=2 --input=3=1  ->  assert-failed
// Class: mul-div monotonicity; false (missing widening).
// Lean: SeaBed/Bench/Arith/MulDivMonotoneWrap.lean
sea.program @muldiv_monotone_wrap {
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
  %na = sea.mul %sa, %p : i64
  %nb = sea.mul %sb, %p : i64
  %fa = sea.udiv %na, %q : i64
  %fb = sea.udiv %nb, %q : i64
  %e = sea.icmp ule, %fa, %fb : i64
  sea.assert %e
  sea.halt
}
