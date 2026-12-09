"builtin.module"() ({
"sea.program"() <{sym_name = "main"}> ({
%0 = "sea.nondet"() <{callee = "byte", site = 0 : i64}> : () -> i8
%1 = "sea.concat"(%0, %0) : (i8, i8) -> i16
%2 = "sea.icmp"(%1, %1) <{predicate = 0 : i64}> : (i16, i16) -> i1
"sea.assert"(%2) : (i1) -> ()
"sea.halt"() : () -> ()
}) : () -> ()
}) : () -> ()
