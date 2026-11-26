// fee_chain3_exact: fee_chain3 claiming the chained fees are at least the
// fee on the summed rate.
// Property: as fee_chain3, but  ==>  v3 + g <= v0.
// Ground truth: FALSE. Each stage rounds its fee down, so the three fees
//   together can be smaller than the single fee g.
// Counterexample: v0 = 1, S = 2, r1 = r2 = r3 = 1: every f_i = 0, v3 = 1,
//   g = floor(3/2) = 1, and 1 + 1 > 1.
//   sea-run --input=0=1 --input=1=2 --input=2=1 --input=3=1 --input=4=1  ->  assert-failed
// Class: chain of three mul-divs, 256-bit via zext; false (rounding).
// Lean: SeaBed/Bench/Arith/FeeChain3Exact.lean
sea.program @fee_chain3_exact {
^entry:
  %v = sea.nondet "nondet_u64" [0] : i64
  %s = sea.nondet "nondet_u64" [1] : i64
  %r1 = sea.nondet "nondet_u64" [2] : i64
  %r2 = sea.nondet "nondet_u64" [3] : i64
  %r3 = sea.nondet "nondet_u64" [4] : i64
  %zero = sea.const 0 : i64
  %snz = sea.icmp ne, %s, %zero : i64
  sea.assume %snz
  %c1 = sea.icmp ule, %r1, %s : i64
  sea.assume %c1
  %c2 = sea.icmp ule, %r2, %s : i64
  sea.assume %c2
  %c3 = sea.icmp ule, %r3, %s : i64
  sea.assume %c3
  %v0 = sea.zext %v : i64 to i256
  %ws = sea.zext %s : i64 to i256
  %w1 = sea.zext %r1 : i64 to i256
  %w2 = sea.zext %r2 : i64 to i256
  %w3 = sea.zext %r3 : i64 to i256
  %n1 = sea.mul %v0, %w1 : i256
  %f1 = sea.udiv %n1, %ws : i256
  %v1 = sea.sub %v0, %f1 : i256
  %n2 = sea.mul %v1, %w2 : i256
  %f2 = sea.udiv %n2, %ws : i256
  %v2 = sea.sub %v1, %f2 : i256
  %n3 = sea.mul %v2, %w3 : i256
  %f3 = sea.udiv %n3, %ws : i256
  %v3 = sea.sub %v2, %f3 : i256
  %r12 = sea.add %w1, %w2 : i256
  %rr = sea.add %r12, %w3 : i256
  %ng = sea.mul %v0, %rr : i256
  %g = sea.udiv %ng, %ws : i256
  %vg = sea.add %v3, %g : i256
  %e = sea.icmp ule, %vg, %v0 : i256
  sea.assert %e
  sea.halt
}
