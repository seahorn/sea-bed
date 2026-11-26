// mul_div_cancel: multiplication then division by the same factor.
// Property: a, b : u64, 0 < b, a < 2^32, b < 2^32  ==>  (a * b) udiv b = a.
// Ground truth: TRUE. a * b < 2^64, so the product does not wrap and
//   floor(a * b / b) = a.
// Class: no-overflow assumption; control (one mul, one div, 64-bit).
// Lean: SeaBed/Bench/Arith/MulDivCancel.lean
sea.program @mul_div_cancel {
^entry:
  %a = sea.nondet "nondet_u64" [0] : i64
  %b = sea.nondet "nondet_u64" [1] : i64
  %zero = sea.const 0 : i64
  %lim = sea.const 4294967296 : i64
  %bnz = sea.icmp ne, %b, %zero : i64
  sea.assume %bnz
  %as = sea.icmp ult, %a, %lim : i64
  sea.assume %as
  %bs = sea.icmp ult, %b, %lim : i64
  sea.assume %bs
  %p = sea.mul %a, %b : i64
  %q = sea.udiv %p, %b : i64
  %e = sea.icmp eq, %q, %a : i64
  sea.assert %e
  sea.halt
}
