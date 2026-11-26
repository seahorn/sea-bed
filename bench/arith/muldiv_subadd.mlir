// muldiv_subadd: muldiv_superadd with the inequality reversed.
// Property: x, y, p, q : u64, x + y does not wrap, q != 0  ==>
//   floor((x+y)*p/q) <= floor(x*p/q) + floor(y*p/q), in 128 bits.
// Ground truth: FALSE. The two roundings can each lose a fraction that
//   together make a whole unit.
// Counterexample: x = y = p = 1, q = 2: floor(2/2) = 1, floor(1/2) * 2 = 0.
//   sea-run --input=0=1 --input=1=1 --input=2=1 --input=3=2  ->  assert-failed
// Class: mul-div rounding, 128-bit via zext; false (rounding direction).
// Lean: SeaBed/Bench/Arith/MulDivSubadd.lean
sea.program @muldiv_subadd {
^entry:
  %x = sea.nondet "nondet_u64" [0] : i64
  %y = sea.nondet "nondet_u64" [1] : i64
  %p = sea.nondet "nondet_u64" [2] : i64
  %q = sea.nondet "nondet_u64" [3] : i64
  %zero = sea.const 0 : i64
  %qnz = sea.icmp ne, %q, %zero : i64
  sea.assume %qnz
  %s = sea.add %x, %y : i64
  %nowrap = sea.icmp uge, %s, %x : i64
  sea.assume %nowrap
  %wx = sea.zext %x : i64 to i128
  %wy = sea.zext %y : i64 to i128
  %ws = sea.zext %s : i64 to i128
  %wp = sea.zext %p : i64 to i128
  %wq = sea.zext %q : i64 to i128
  %nx = sea.mul %wx, %wp : i128
  %ny = sea.mul %wy, %wp : i128
  %ns = sea.mul %ws, %wp : i128
  %fx = sea.udiv %nx, %wq : i128
  %fy = sea.udiv %ny, %wq : i128
  %fs = sea.udiv %ns, %wq : i128
  %rhs = sea.add %fx, %fy : i128
  %e = sea.icmp ule, %fs, %rhs : i128
  sea.assert %e
  sea.halt
}
