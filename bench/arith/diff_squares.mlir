// diff_squares: difference of squares in wrapping arithmetic.
// Property: x, y : bv64  ==>  x*x - y*y = (x + y) * (x - y)  (mod 2^64).
// Ground truth: TRUE. Both sides are the same polynomial and bv64 with
//   +, -, * is the commutative ring Z/2^64.
// Class: ring identity under wrap-around; control (easy by ring
//   normalisation, three 64-bit multipliers for bit-blasting).
// Lean: SeaBed/Bench/Arith/DiffSquares.lean
sea.program @diff_squares {
^entry:
  %x = sea.nondet "nondet_u64" [0] : i64
  %y = sea.nondet "nondet_u64" [1] : i64
  %xx = sea.mul %x, %x : i64
  %yy = sea.mul %y, %y : i64
  %l = sea.sub %xx, %yy : i64
  %s = sea.add %x, %y : i64
  %d = sea.sub %x, %y : i64
  %r = sea.mul %s, %d : i64
  %e = sea.icmp eq, %l, %r : i64
  sea.assert %e
  sea.halt
}
