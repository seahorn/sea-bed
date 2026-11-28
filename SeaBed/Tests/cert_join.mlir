"builtin.module"() ({
  "sea.program"() <{sym_name = "main"}> ({
    %0 = "sea.nondet"() <{callee = "nd_int", site = 0 : i64}> : () -> i32
    %1 = "sea.const"() <{value = 10 : i32}> : () -> i32
    %2 = "sea.icmp"(%0, %1) <{predicate = 2 : i64}> : (i32, i32) -> i1
    "sea.cond_br"(%2, %0, %1)[^bb1, ^bb2] <{operandSegmentSizes = array<i32: 1, 1, 1>}> : (i1, i32, i32) -> ()
  ^bb1(%3: i32):
    %4 = "sea.add"(%3, %1) : (i32, i32) -> i32
    "sea.br"(%4)[^bb3] : (i32) -> ()
  ^bb2(%5: i32):
    "sea.br"(%5)[^bb3] : (i32) -> ()
  ^bb3(%6: i32):
    %7 = "sea.icmp"(%6, %0) <{predicate = 0 : i64}> : (i32, i32) -> i1
    "sea.assert"(%7) : (i1) -> ()
    "sea.halt"() : () -> ()
  }) : () -> ()
}) : () -> ()
