// div_div_assoc_unguarded: div_div_assoc without the no-overflow assumption.
// Property: a, b, c : u64, b != 0, c != 0  ==>
//   (a udiv b) udiv c = a udiv (b * c).
// Ground truth: FALSE. b * c can wrap, to 0 among other values, and
//   x udiv 0 = 2^64 - 1 (SMT-LIB).
// Counterexample: a = 0, b = c = 2^32: b * c wraps to 0, the right side is
//   2^64 - 1, the left side is 0.
//   sea-run --input=0=0 --input=1=4294967296 --input=2=4294967296  ->  assert-failed
// Class: chained division; false (wrap of the divisor).
// Lean: SeaBed/Bench/Arith/DivDivAssocUnguarded.lean
sea.program @div_div_assoc_unguarded {
^entry:
  %a = sea.nondet "nondet_u64" [0] : i64
  %b = sea.nondet "nondet_u64" [1] : i64
  %c = sea.nondet "nondet_u64" [2] : i64
  %zero = sea.const 0 : i64
  %bnz = sea.icmp ne, %b, %zero : i64
  sea.assume %bnz
  %cnz = sea.icmp ne, %c, %zero : i64
  sea.assume %cnz
  %q1 = sea.udiv %a, %b : i64
  %l = sea.udiv %q1, %c : i64
  %bc = sea.mul %b, %c : i64
  %r = sea.udiv %a, %bc : i64
  %e = sea.icmp eq, %l, %r : i64
  sea.assert %e
  sea.halt
}
