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
    %15 = "sea.nondet"() <{callee = "nd_u64", site = 6 : i64}> : () -> i64
    %16 = "sea.nondet"() <{callee = "nd_u64", site = 7 : i64}> : () -> i64
    %17 = "sea.icmp"(%15, %16) <{predicate = 9 : i64}> : (i64, i64) -> i1
    "sea.assume"(%17) : (i1) -> ()
    %18 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %19 = "sea.icmp"(%16, %18) <{predicate = 1 : i64}> : (i64, i64) -> i1
    %20 = "sea.const"() <{value = false}> : () -> i1
    %21 = "sea.select"(%9, %19, %20) : (i1, i1, i1) -> i1
    %22 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %23 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %24 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%21, %1, %0, %4, %3, %22, %23, %24)[^bb1, ^bb15] <{operandSegmentSizes = array<i32: 1, 0, 7>}> : (i1, i64, i64, i64, i64, i64, i64, i1) -> ()
  ^bb1:  // pred: ^bb0
    %25 = "sea.icmp"(%1, %0) <{predicate = 0 : i64}> : (i64, i64) -> i1
    "sea.cond_br"(%25)[^bb8, ^bb2] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^bb2:  // pred: ^bb1
    %26 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %27 = "sea.icmp"(%0, %26) <{predicate = 0 : i64}> : (i64, i64) -> i1
    %28 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %29 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %30 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %31 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%27, %1, %28, %4, %3, %29, %30, %31)[^bb15, ^bb3] <{operandSegmentSizes = array<i32: 1, 7, 0>}> : (i1, i64, i64, i64, i64, i64, i64, i1) -> ()
  ^bb3:  // pred: ^bb2
    %32 = "sea.zext"(%16) : (i64) -> i128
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
    %43 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %44 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %45 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%42, %1, %0, %4, %3, %43, %44, %45)[^bb15, ^bb4] <{operandSegmentSizes = array<i32: 1, 7, 0>}> : (i1, i64, i64, i64, i64, i64, i64, i1) -> ()
  ^bb4:  // pred: ^bb3
    %46 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %47 = "sea.icmp"(%1, %46) <{predicate = 0 : i64}> : (i64, i64) -> i1
    %48 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %49 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %50 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %51 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%47, %48, %0, %4, %3, %49, %50, %51)[^bb15, ^bb5] <{operandSegmentSizes = array<i32: 1, 7, 0>}> : (i1, i64, i64, i64, i64, i64, i64, i1) -> ()
  ^bb5:  // pred: ^bb4
    %52 = "sea.mul"(%36, %35) <{nuw}> : (i128, i128) -> i128
    %53 = "sea.udiv"(%52, %33) : (i128, i128) -> i128
    %54 = "sea.const"() <{value = 18446744073709551615 : i128}> : () -> i128
    %55 = "sea.icmp"(%53, %54) <{predicate = 8 : i64}> : (i128, i128) -> i1
    %56 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %57 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %58 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%55, %1, %0, %4, %3, %56, %57, %58)[^bb15, ^bb6] <{operandSegmentSizes = array<i32: 1, 7, 0>}> : (i1, i64, i64, i64, i64, i64, i64, i1) -> ()
  ^bb6:  // pred: ^bb5
    %59 = "sea.trunc"(%53) : (i128) -> i64
    %60 = "sea.mul"(%53, %33) <{nuw}> : (i128, i128) -> i128
    %61 = "sea.icmp"(%52, %60) <{predicate = 0 : i64}> : (i128, i128) -> i1
    "sea.cond_br"(%61, %39, %59)[^bb9, ^bb7] <{operandSegmentSizes = array<i32: 1, 2, 0>}> : (i1, i64, i64) -> ()
  ^bb7:  // pred: ^bb6
    %62 = "sea.const"() <{value = 1 : i64}> : () -> i64
    %63 = "sea.add"(%59, %62) : (i64, i64) -> i64
    %64 = "sea.const"() <{value = 1 : i64}> : () -> i64
    %65 = "sea.uaddo"(%59, %64) : (i64, i64) -> i1
    %66 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %67 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %68 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%65, %1, %0, %4, %3, %66, %67, %68, %39, %63)[^bb15, ^bb9] <{operandSegmentSizes = array<i32: 1, 7, 2>}> : (i1, i64, i64, i64, i64, i64, i64, i1, i64, i64) -> ()
  ^bb8:  // pred: ^bb1
    "sea.br"(%16, %16)[^bb9] : (i64, i64) -> ()
  ^bb9(%69: i64, %70: i64):  // 3 preds: ^bb6, ^bb7, ^bb8
    %71 = "sea.const"() <{value = -1 : i64}> : () -> i64
    %72 = "sea.add"(%70, %71) : (i64, i64) -> i64
    %73 = "sea.icmp"(%72, %16) <{predicate = 6 : i64}> : (i64, i64) -> i1
    %74 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %75 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %76 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%73, %1, %0, %4, %3, %74, %75, %76)[^bb10, ^bb15] <{operandSegmentSizes = array<i32: 1, 0, 7>}> : (i1, i64, i64, i64, i64, i64, i64, i1) -> ()
  ^bb10:  // pred: ^bb9
    %77 = "sea.add"(%0, %70) : (i64, i64) -> i64
    %78 = "sea.uaddo"(%0, %70) : (i64, i64) -> i1
    %79 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %80 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %81 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%78, %1, %0, %4, %3, %79, %80, %81)[^bb15, ^bb11] <{operandSegmentSizes = array<i32: 1, 7, 0>}> : (i1, i64, i64, i64, i64, i64, i64, i1) -> ()
  ^bb11:  // pred: ^bb10
    %82 = "sea.add"(%1, %69) : (i64, i64) -> i64
    %83 = "sea.uaddo"(%1, %69) : (i64, i64) -> i1
    %84 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %85 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %86 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%83, %1, %0, %4, %3, %84, %85, %86)[^bb15, ^bb12] <{operandSegmentSizes = array<i32: 1, 7, 0>}> : (i1, i64, i64, i64, i64, i64, i64, i1) -> ()
  ^bb12:  // pred: ^bb11
    %87 = "sea.add"(%3, %70) : (i64, i64) -> i64
    %88 = "sea.uaddo"(%3, %70) : (i64, i64) -> i1
    "sea.cond_br"(%88)[^bb14, ^bb13] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^bb13:  // pred: ^bb12
    %89 = "sea.add"(%4, %69) : (i64, i64) -> i64
    %90 = "sea.uaddo"(%4, %69) : (i64, i64) -> i1
    %91 = "sea.const"() <{value = true}> : () -> i1
    "sea.cond_br"(%90, %82, %77, %89, %87, %69, %70, %91)[^bb14, ^bb15] <{operandSegmentSizes = array<i32: 1, 0, 7>}> : (i1, i64, i64, i64, i64, i64, i64, i1) -> ()
  ^bb14:  // 2 preds: ^bb12, ^bb13
    %92 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %93 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %94 = "sea.const"() <{value = false}> : () -> i1
    "sea.br"(%1, %0, %4, %3, %92, %93, %94)[^bb15] : (i64, i64, i64, i64, i64, i64, i1) -> ()
  ^bb15(%95: i64, %96: i64, %97: i64, %98: i64, %99: i64, %100: i64, %101: i1):  // 11 preds: ^bb0, ^bb2, ^bb3, ^bb4, ^bb5, ^bb7, ^bb9, ^bb10, ^bb11, ^bb13, ^bb14
    "sea.assume"(%101) : (i1) -> ()
    %102 = "sea.sub"(%15, %100) : (i64, i64) -> i64
    %103 = "sea.const"() <{value = -1 : i64}> : () -> i64
    %104 = "sea.add"(%99, %103) : (i64, i64) -> i64
    %105 = "sea.icmp"(%104, %95) <{predicate = 6 : i64}> : (i64, i64) -> i1
    %106 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %107 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%105, %106, %107)[^bb16, ^bb21] <{operandSegmentSizes = array<i32: 1, 0, 2>}> : (i1, i64, i1) -> ()
  ^bb16:  // pred: ^bb15
    %108 = "sea.icmp"(%95, %96) <{predicate = 0 : i64}> : (i64, i64) -> i1
    "sea.cond_br"(%108, %99)[^bb18, ^bb17] <{operandSegmentSizes = array<i32: 1, 1, 0>}> : (i1, i64) -> ()
  ^bb17:  // pred: ^bb16
    %109 = "sea.zext"(%99) : (i64) -> i128
    %110 = "sea.zext"(%96) : (i64) -> i128
    %111 = "sea.mul"(%109, %110) <{nuw}> : (i128, i128) -> i128
    %112 = "sea.zext"(%95) : (i64) -> i128
    %113 = "sea.udiv"(%111, %112) : (i128, i128) -> i128
    %114 = "sea.const"() <{value = 18446744073709551616 : i128}> : () -> i128
    %115 = "sea.icmp"(%113, %114) <{predicate = 6 : i64}> : (i128, i128) -> i1
    %116 = "sea.trunc"(%113) : (i128) -> i64
    %117 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %118 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%115, %116, %117, %118)[^bb18, ^bb21] <{operandSegmentSizes = array<i32: 1, 1, 2>}> : (i1, i64, i64, i1) -> ()
  ^bb18(%119: i64):  // 2 preds: ^bb16, ^bb17
    %120 = "sea.sub"(%95, %99) : (i64, i64) -> i64
    %121 = "sea.usubo"(%95, %99) : (i64, i64) -> i1
    %122 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %123 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%121, %122, %123)[^bb21, ^bb19] <{operandSegmentSizes = array<i32: 1, 2, 0>}> : (i1, i64, i1) -> ()
  ^bb19:  // pred: ^bb18
    %124 = "sea.icmp"(%96, %119) <{predicate = 6 : i64}> : (i64, i64) -> i1
    %125 = "sea.sub"(%96, %119) : (i64, i64) -> i64
    %126 = "sea.usubo"(%96, %119) : (i64, i64) -> i1
    %127 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %128 = "sea.select"(%126, %127, %125) : (i1, i64, i64) -> i64
    %129 = "sea.icmp"(%120, %128) <{predicate = 8 : i64}> : (i64, i64) -> i1
    %130 = "sea.const"() <{value = true}> : () -> i1
    %131 = "sea.select"(%124, %130, %129) : (i1, i1, i1) -> i1
    %132 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %133 = "sea.const"() <{value = false}> : () -> i1
    "sea.cond_br"(%131, %132, %133)[^bb21, ^bb20] <{operandSegmentSizes = array<i32: 1, 2, 0>}> : (i1, i64, i1) -> ()
  ^bb20:  // pred: ^bb19
    %134 = "sea.icmp"(%97, %99) <{predicate = 9 : i64}> : (i64, i64) -> i1
    %135 = "sea.icmp"(%98, %119) <{predicate = 9 : i64}> : (i64, i64) -> i1
    %136 = "sea.const"() <{value = false}> : () -> i1
    %137 = "sea.select"(%134, %135, %136) : (i1, i1, i1) -> i1
    %138 = "sea.const"() <{value = 0 : i64}> : () -> i64
    %139 = "sea.select"(%137, %119, %138) : (i1, i64, i64) -> i64
    "sea.br"(%139, %137)[^bb21] : (i64, i1) -> ()
  ^bb21(%140: i64, %141: i1):  // 5 preds: ^bb15, ^bb17, ^bb18, ^bb19, ^bb20
    "sea.assume"(%141) : (i1) -> ()
    %142 = "sea.add"(%102, %140) : (i64, i64) -> i64
    %143 = "sea.uaddo"(%102, %140) : (i64, i64) -> i1
    %144 = "sea.select"(%143, %102, %142) : (i1, i64, i64) -> i64
    %145 = "sea.const"() <{value = true}> : () -> i1
    %146 = "sea.xor"(%143, %145) : (i1, i1) -> i1
    "sea.assume"(%146) : (i1) -> ()
    %147 = "sea.icmp"(%144, %15) <{predicate = 8 : i64}> : (i64, i64) -> i1
    "sea.cond_br"(%147)[^bb23, ^bb22] <{operandSegmentSizes = array<i32: 1, 0, 0>}> : (i1) -> ()
  ^bb22:  // pred: ^bb21
    %148 = "sea.zext"(%144) : (i64) -> i128
    %149 = "sea.const"() <{value = 1 : i128}> : () -> i128
    %150 = "sea.add"(%148, %149) <{nsw, nuw}> : (i128, i128) -> i128
    %151 = "sea.zext"(%15) : (i64) -> i128
    %152 = "sea.icmp"(%150, %151) <{predicate = 6 : i64}> : (i128, i128) -> i1
    "sea.assume"(%152) : (i1) -> ()
    "sea.br"()[^bb23] : () -> ()
  ^bb23:  // 2 preds: ^bb21, ^bb22
    "sea.br"()[^bb24] : () -> ()
  ^bb24:  // pred: ^bb23
    %153 = "sea.const"() <{value = false}> : () -> i1
    "sea.assert"(%153) : (i1) -> ()
    "sea.halt"() : () -> ()
  }) : () -> ()
}) : () -> ()
