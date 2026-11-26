// mulhi_limbs: the high word of a 64x64-bit product from 32-bit limbs.
// Property: a, b : u64; with a = ahi*2^32 + alo, b = bhi*2^32 + blo,
//   ll = alo*blo, lh = alo*bhi, hl = ahi*blo, hh = ahi*bhi (64-bit),
//   mid = (ll >> 32) + (lh & M) + (hl & M), M = 2^32 - 1,
//   hi = hh + (lh >> 32) + (hl >> 32) + (mid >> 32)
//   ==>  hi = trunc64((zext128(a) * zext128(b)) >> 64).
// Ground truth: TRUE (schoolbook multiplication, Hacker's Delight mulhu).
//   Each limb product is < 2^64; mid < 3 * 2^32; a*b = hh*2^64
//   + (lh + hl)*2^32 + ll, and collecting the bits above 2^64 gives hi,
//   which is < 2^64, so no 64-bit sum wraps.
// Class: 128-bit product via zext against its limb decomposition (mixes
//   mul with shifts and masks).
// Lean: SeaBed/Bench/Arith/MulhiLimbs.lean
sea.program @mulhi_limbs {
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
  %ll = sea.mul %alo, %blo : i64
  %lh = sea.mul %alo, %bhi : i64
  %hl = sea.mul %ahi, %blo : i64
  %hh = sea.mul %ahi, %bhi : i64
  %llh = sea.lshr %ll, %c32 : i64
  %lhl = sea.and %lh, %mask : i64
  %hll = sea.and %hl, %mask : i64
  %m1 = sea.add %llh, %lhl : i64
  %mid = sea.add %m1, %hll : i64
  %lhh = sea.lshr %lh, %c32 : i64
  %hlh = sea.lshr %hl, %c32 : i64
  %h1 = sea.add %hh, %lhh : i64
  %h2 = sea.add %h1, %hlh : i64
  %carry = sea.lshr %mid, %c32 : i64
  %hi = sea.add %h2, %carry : i64
  %wa = sea.zext %a : i64 to i128
  %wb = sea.zext %b : i64 to i128
  %p = sea.mul %wa, %wb : i128
  %ph = sea.lshr %p, %c64 : i128
  %ref = sea.trunc %ph : i128 to i64
  %e = sea.icmp eq, %hi, %ref : i64
  sea.assert %e
  sea.halt
}
