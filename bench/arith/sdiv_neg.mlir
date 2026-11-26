// sdiv_neg: negating the dividend negates the signed quotient.
// Property: a, b : s64, b != 0  ==>  (-a) sdiv b = -(a sdiv b).
// Ground truth: FALSE. Truncating division is odd in the dividend over the
//   integers, but -a wraps at a = -2^63: -(-2^63) = -2^63 in s64.
// Counterexample: a = -2^63 (0x8000000000000000), b = 2:
//   (-a) sdiv 2 = -2^62, -(a sdiv 2) = 2^62.
//   sea-run --input=0=9223372036854775808 --input=1=2  ->  assert-failed
// Class: signed division; false (one corner input).
// Lean: SeaBed/Bench/Arith/SdivNeg.lean
sea.program @sdiv_neg {
^entry:
  %a = sea.nondet "nondet_s64" [0] : i64
  %b = sea.nondet "nondet_s64" [1] : i64
  %zero = sea.const 0 : i64
  %bnz = sea.icmp ne, %b, %zero : i64
  sea.assume %bnz
  %na = sea.sub %zero, %a : i64
  %l = sea.sdiv %na, %b : i64
  %q = sea.sdiv %a, %b : i64
  %r = sea.sub %zero, %q : i64
  %e = sea.icmp eq, %l, %r : i64
  sea.assert %e
  sea.halt
}
