// sdiv_srem_recompose: signed quotient and remainder recompose the dividend.
// Property: a, b : s64, b != 0  ==>  (a sdiv b) * b + (a srem b) = a  (mod 2^64).
// Ground truth: TRUE. For b != 0, SMT-LIB bvsdiv truncates toward zero and
//   bvsrem takes the sign of the dividend, so a = q*b + r over the integers,
//   except a = -2^63, b = -1, where q wraps to -2^63 and r = 0; there
//   q*b = -2^63 * -1 wraps to -2^63 = a.
// Class: signed division and remainder identity; control.
// Lean: SeaBed/Bench/Arith/SdivSremRecompose.lean
sea.program @sdiv_srem_recompose {
^entry:
  %a = sea.nondet "nondet_s64" [0] : i64
  %b = sea.nondet "nondet_s64" [1] : i64
  %zero = sea.const 0 : i64
  %bnz = sea.icmp ne, %b, %zero : i64
  sea.assume %bnz
  %q = sea.sdiv %a, %b : i64
  %r = sea.srem %a, %b : i64
  %m = sea.mul %q, %b : i64
  %s = sea.add %m, %r : i64
  %e = sea.icmp eq, %s, %a : i64
  sea.assert %e
  sea.halt
}
