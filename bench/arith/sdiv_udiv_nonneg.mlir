// sdiv_udiv_nonneg: on non-negative operands, signed and unsigned division agree.
// Property: a, b : bv64, 0 <=s a, 0 <s b  ==>
//   a sdiv b = a udiv b  and  a srem b = a urem b.
// Ground truth: TRUE. Both operands have sign bit 0, so their signed and
//   unsigned readings are the same natural numbers, and SMT-LIB defines
//   bvsdiv / bvsrem on two non-negative operands as bvudiv / bvurem.
// Class: mixed signed and unsigned division and remainder.
// Lean: SeaBed/Bench/Arith/SdivUdivNonneg.lean
sea.program @sdiv_udiv_nonneg {
^entry:
  %a = sea.nondet "nondet_s64" [0] : i64
  %b = sea.nondet "nondet_s64" [1] : i64
  %zero = sea.const 0 : i64
  %anon = sea.icmp sge, %a, %zero : i64
  sea.assume %anon
  %bpos = sea.icmp sgt, %b, %zero : i64
  sea.assume %bpos
  %sq = sea.sdiv %a, %b : i64
  %uq = sea.udiv %a, %b : i64
  %sr = sea.srem %a, %b : i64
  %ur = sea.urem %a, %b : i64
  %eq = sea.icmp eq, %sq, %uq : i64
  %er = sea.icmp eq, %sr, %ur : i64
  %e = sea.and %eq, %er : i1
  sea.assert %e
  sea.halt
}
