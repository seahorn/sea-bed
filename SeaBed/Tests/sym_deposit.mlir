"builtin.module"() ({
  "sea.program"() <{sym_name = "main"}> ({
    %0 = "sea.nondet"() <{callee = "nd_u64", site = 0 : i64}> : () -> i64
    %1 = "sea.nondet"() <{callee = "nd_u64", site = 1 : i64}> : () -> i64
    %2 = "sea.nondet"() <{callee = "nd_u64", site = 2 : i64}> : () -> i64
    %3 = "sea.nondet"() <{callee = "nd_u64", site = 3 : i64}> : () -> i64
    %4 = "sea.nondet"() <{callee = "nd_u64", site = 4 : i64}> : () -> i64
    %5 = "sea.nondet"() <{callee = "nd_u64", site = 5 : i64}> : () -> i64
    %6 = "sea.const"() <{value = 10001 : i64}> : () -> i64
    %7 = "sea.icmp"(%2, %6) <{predicate = 6 : i64}> : (i64, i64) -> i1
    "sea.assume"(%7) : (i1) -> ()
    %8 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %9 = "sea.icmp"(%2, %8) <{predicate = 0 : i64}> : (i64, i64) -> i1
    "sea.assume"(%9) : (i1) -> ()
    %10 = "sea.icmp"(%1, %0) <{predicate = 7 : i64}> : (i64, i64) -> i1
    "sea.assume"(%10) : (i1) -> ()
    %11 = "sea.icmp"(%0, %3) <{predicate = 7 : i64}> : (i64, i64) -> i1
    %12 = "sea.icmp"(%1, %4) <{predicate = 0 : i64}> : (i64, i64) -> i1
    %13 = "sea.const"() <{value = false}> : () -> i1
    %14 = "sea.select"(%11, %12, %13) : (i1, i1, i1) -> i1
    "sea.assume"(%14) : (i1) -> ()
    %15 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %16 = "sea.icmp"(%0, %15) <{predicate = 1 : i64}> : (i64, i64) -> i1
    %17 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %18 = "sea.icmp"(%1, %17) <{predicate = 1 : i64}> : (i64, i64) -> i1
    %19 = "sea.const"() <{value = false}> : () -> i1
    %20 = "sea.select"(%16, %18, %19) : (i1, i1, i1) -> i1
    "sea.assume"(%20) : (i1) -> ()
    %21 = "sea.nondet"() <{callee = "nd_u64", site = 6 : i64}> : () -> i64
    %22 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %23 = "sea.icmp"(%21, %22) <{predicate = 1 : i64}> : (i64, i64) -> i1
    %24 = "sea.const"() <{value = false}> : () -> i1
    %25 = "sea.select"(%9, %23, %24) : (i1, i1, i1) -> i1
    %26 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%25, %1, %0, %26)[^bb1, ^bb9] <{operandSegmentSizes = array<i32: 1, 0, 3>}> : (i1, i64, i64, i1) -> ()
  ^bb1:  // pred: ^bb0
    %27 = "sea.icmp"(%1, %0) <{predicate = 0 : i64}> : (i64, i64) -> i1
    "sea.cond_br"(%27, %21)[^bb4, ^bb2] <{operandSegmentSizes = array<i32: 1, 1, 0>}> : (i1, i64) -> ()
  ^bb2:  // pred: ^bb1
    %28 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %29 = "sea.icmp"(%0, %28) <{predicate = 0 : i64}> : (i64, i64) -> i1
    %30 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %31 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%29, %1, %30, %31)[^bb9, ^bb3] <{operandSegmentSizes = array<i32: 1, 3, 0>}> : (i1, i64, i64, i1) -> ()
  ^bb3:  // pred: ^bb2
    %32 = "sea.zext"(%21) : (i64) -> i128
    %33 = "sea.zext"(%1) : (i64) -> i128
    %34 = "sea.mul"(%32, %33) <{nuw}> : (i128, i128) -> i128
    %35 = "sea.zext"(%0) : (i64) -> i128
    %36 = "sea.udiv"(%34, %35) : (i128, i128) -> i128
    %37 = "sea.const"() <{value = 18446744073709551615 : i128}> : () -> i128
    %38 = "sea.icmp"(%36, %37) <{predicate = 8 : i64}> : (i128, i128) -> i1
    %39 = "sea.trunc"(%36) : (i128) -> i64
    %40 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %41 = "sea.icmp"(%39, %40) <{predicate = 0 : i64}> : (i64, i64) -> i1
    %42 = "sea.or"(%38, %41) : (i1, i1) -> i1
    %43 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%42, %1, %0, %43, %39)[^bb9, ^bb4] <{operandSegmentSizes = array<i32: 1, 3, 1>}> : (i1, i64, i64, i1, i64) -> ()
  ^bb4(%44: i64):  // 2 preds: ^bb1, ^bb3
    %45 = "sea.add"(%0, %21) : (i64, i64) -> i64
    %46 = "sea.uaddo"(%0, %21) : (i64, i64) -> i1
    %47 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%46, %1, %0, %47)[^bb9, ^bb5] <{operandSegmentSizes = array<i32: 1, 3, 0>}> : (i1, i64, i64, i1) -> ()
  ^bb5:  // pred: ^bb4
    %48 = "sea.add"(%1, %44) : (i64, i64) -> i64
    %49 = "sea.uaddo"(%1, %44) : (i64, i64) -> i1
    %50 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%49, %1, %0, %50)[^bb9, ^bb6] <{operandSegmentSizes = array<i32: 1, 3, 0>}> : (i1, i64, i64, i1) -> ()
  ^bb6:  // pred: ^bb5
    %51 = "sea.add"(%3, %21) : (i64, i64) -> i64
    %52 = "sea.uaddo"(%3, %21) : (i64, i64) -> i1
    "sea.cond_br"(%52)[^bb8, ^bb7] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^bb7:  // pred: ^bb6
    %53 = "sea.add"(%4, %44) : (i64, i64) -> i64
    %54 = "sea.uaddo"(%4, %44) : (i64, i64) -> i1
    %55 = "sea.const"() <{value = true}> : () -> i1
    "sea.cond_br"(%54, %48, %45, %55)[^bb8, ^bb9] <{operandSegmentSizes = array<i32: 1, 0, 3>}> : (i1, i64, i64, i1) -> ()
  ^bb8:  // 2 preds: ^bb6, ^bb7
    %56 = "sea.const"() <{value = false}> : () -> i1
    "sea.br"(%1, %0, %56)[^bb9] : (i64, i64, i1) -> ()
  ^bb9(%57: i64, %58: i64, %59: i1):  // 7 preds: ^bb0, ^bb2, ^bb3, ^bb4, ^bb5, ^bb7, ^bb8
    "sea.assume"(%59) : (i1) -> ()
    %60 = "sea.zext"(%0) : (i64) -> i128
    %61 = "sea.zext"(%57) : (i64) -> i128
    %62 = "sea.mul"(%61, %60) <{nuw}> : (i128, i128) -> i128
    %63 = "sea.zext"(%1) : (i64) -> i128
    %64 = "sea.zext"(%58) : (i64) -> i128
    %65 = "sea.mul"(%64, %63) <{nuw}> : (i128, i128) -> i128
    %66 = "sea.icmp"(%62, %65) <{predicate = 8 : i64}> : (i128, i128) -> i1
    "sea.assume"(%66) : (i1) -> ()
    "sea.br"()[^bb10] : () -> ()
  ^bb10:  // pred: ^bb9
    %67 = "sea.const"() <{value = false}> : () -> i1
    "sea.assert"(%67) : (i1) -> ()
    "sea.halt"() : () -> ()
  }) : () -> ()
}) : () -> ()
