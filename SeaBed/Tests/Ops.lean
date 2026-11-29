-- SPDX-FileCopyrightText: 2026 The sea-bed Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaBed.Shallow.Ops

/-!
# Values of the bit-vector intrinsics

Each `#guard` checks a value against the one `sea-run --trace` prints for
the same op and operands (citations in `SeaBed.Shallow.Ops`).
-/

namespace SeaBed.Tests.Ops

open SeaBed

-- `sea.fshl`: `hi:lo` shifted left, the high half kept.
#guard Bv.fshl 0x1234#16 0xABCD#16 4 == 0x234A#16          -- sea-run: 9034
-- The shift amount is taken modulo the width: 20 is 4 ...
#guard Bv.fshl 0x1234#16 0xABCD#16 20 == 0x234A#16
-- ... and 32 is 0, which gives `hi`.
#guard Bv.fshl 0x1234#16 0xABCD#16 32 == 0x1234#16
-- With `hi = lo` it is a rotate left.
#guard Bv.fshl 81985529216486895#64 81985529216486895#64 13 == 7542668687916785700#64
#guard Bv.fshl 129#8 129#8 203 == 12#8

-- `sea.fshr`: `hi:lo` shifted right, the low half kept.
#guard Bv.fshr 0x1234#16 0xABCD#16 4 == 19132#16
#guard Bv.fshr 0x1234#16 0xABCD#16 20 == 19132#16
-- A shift of 0 modulo the width gives `lo`.
#guard Bv.fshr 0x1234#16 0xABCD#16 32 == 0xABCD#16
#guard Bv.fshr 129#8 129#8 203 == 48#8

end SeaBed.Tests.Ops
