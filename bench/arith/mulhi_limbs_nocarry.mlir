// mulhi_limbs_nocarry: mulhi_limbs without the carry out of the middle word.
// Property: as mulhi_limbs, with hi = hh + (lh >> 32) + (hl >> 32).
// Ground truth: FALSE. mid can reach 2^32, and its carry is dropped.
// Counterexample: a = b = 2^64 - 1: mid = (2^32 - 2) + 1 + 1 = 2^32, so the
//   carry is 1; the high word is 2^64 - 2, the sum without carry 2^64 - 3.
//   sea-run --input=0=18446744073709551615 --input=1=18446744073709551615  ->  assert-failed
// Class: 128-bit product via zext; false (a dropped carry, only near the
//   top of the range).
// Lean: SeaBed/Bench/Arith/MulhiLimbsNocarry.lean
sea.program @mulhi_limbs_nocarry {
^entry:
  %a = sea.nondet "nondet_u64" [0] : i64
  %b = sea.nondet "nondet_u64" [1] : i64
  %c32 = sea.const 32 : i64
  %mask = sea.const 4294967295 : i64
  %c64 = sea.const 64 : i128
  %alo = sea.and %a, %mask : i64
  %ahi = sea.lshr %a, %c32 : i64
  %blo = sea.and %b, %mask : i64
  %bhi = sea.lshr %b, %c32 : i64
  %lh = sea.mul %alo, %bhi : i64
  %hl = sea.mul %ahi, %blo : i64
  %hh = sea.mul %ahi, %bhi : i64
  %lhh = sea.lshr %lh, %c32 : i64
  %hlh = sea.lshr %hl, %c32 : i64
  %h1 = sea.add %hh, %lhh : i64
  %h2 = sea.add %h1, %hlh : i64
  %wa = sea.zext %a : i64 to i128
  %wb = sea.zext %b : i64 to i128
  %p = sea.mul %wa, %wb : i128
  %ph = sea.lshr %p, %c64 : i128
  %ref = sea.trunc %ph : i128 to i64
  %e = sea.icmp eq, %h2, %ref : i64
  sea.assert %e
  sea.halt
}
