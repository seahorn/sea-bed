// div_div_assoc: two floor divisions equal one division by the product.
// Property: a, b, c : u64, b != 0, c != 0, b * c does not wrap  ==>
//   (a udiv b) udiv c = a udiv (b * c).
// Ground truth: TRUE. floor(floor(a / b) / c) = floor(a / (b*c)) for
//   naturals with b, c >= 1 (write a = q*b + r, q = s*c + t; then
//   a = s*(b*c) + (t*b + r) with 0 <= t*b + r <= (c-1)*b + b - 1 < b*c).
// Class: chained division under a no-overflow assumption.
// Lean: SeaBed/Bench/Arith/DivDivAssoc.lean
sea.program @div_div_assoc {
^entry:
  %a = sea.nondet "nondet_u64" [0] : i64
  %b = sea.nondet "nondet_u64" [1] : i64
  %c = sea.nondet "nondet_u64" [2] : i64
  %zero = sea.const 0 : i64
  %true = sea.const 1 : i1
  %bnz = sea.icmp ne, %b, %zero : i64
  sea.assume %bnz
  %cnz = sea.icmp ne, %c, %zero : i64
  sea.assume %cnz
  %ov = sea.umulo %b, %c : i64
  %nov = sea.xor %ov, %true : i1
  sea.assume %nov
  %q1 = sea.udiv %a, %b : i64
  %l = sea.udiv %q1, %c : i64
  %bc = sea.mul %b, %c : i64
  %r = sea.udiv %a, %bc : i64
  %e = sea.icmp eq, %l, %r : i64
  sea.assert %e
  sea.halt
}
