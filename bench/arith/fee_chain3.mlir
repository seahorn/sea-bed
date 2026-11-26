// fee_chain3: three proportional fees, each rounded down, taken in a row.
// Property: v0, S, r1, r2, r3 : u64, S != 0, r1, r2, r3 <= S; in 256 bits
//   f_i = floor(v_{i-1} * r_i / S), v_i = v_{i-1} - f_i, and
//   g = floor(v0 * (r1 + r2 + r3) / S)
//   ==>  v3 <= v0  and  v0 <= v3 + g.
// Ground truth: TRUE. r_i <= S gives f_i <= v_{i-1}, so no subtraction
//   wraps and v3 <= v2 <= v1 <= v0. Each f_i <= v_{i-1} * r_i / S
//   <= v0 * r_i / S, so f1 + f2 + f3 <= v0 * (r1+r2+r3) / S; the left side
//   is an integer, so it is <= g, and v3 = v0 - (f1+f2+f3) >= v0 - g.
//   No wrap: every product is < 3 * 2^128 < 2^256.
// Class: chain of three mul-divs (fee waterfall), 256-bit via zext.
// Lean: SeaBed/Bench/Arith/FeeChain3.lean
sea.program @fee_chain3 {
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
  %ok1 = sea.icmp ule, %v3, %v0 : i256
  %ok2 = sea.icmp ule, %v0, %vg : i256
  %e = sea.and %ok1, %ok2 : i1
  sea.assert %e
  sea.halt
}
