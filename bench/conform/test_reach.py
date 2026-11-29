#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The sea-bed Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Unit tests of the witness translation of reach.py (no sea-mlir tools
needed): python3 bench/conform/test_reach.py"""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import reach  # noqa: E402

WITNESS = """\
# sea-vc --reach: p.mlir:10:5 op=sea.assume at=p.mlir:10:5
nondet: site=5 callee=nd_size_t width=64 value=8
nondet: site=6 callee=nd_bool width=1 value=1
memread: site=2 addr=4096 width=8 value=32
memread: site=2 addr=8192 width=32 value=305419896
memread: site=3 addr=4097 width=8 value=7
memread: site=4 addr=4097 width=8 value=9
"""

PLACE = """\
# sea-place-static placement of @main: one object per line
name=null kind=null base=0x0 size=0 align=1
name=stack.7 kind=stack base=0x1000 size=16 align=8
name=heap.2#2 kind=heap base=0x2000 size=8 align=8
"""


class Translate(unittest.TestCase):
    def setUp(self):
        self.scalars, self.mem = reach._model(WITNESS)
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "place.txt"
            p.write_text(PLACE)
            self.bases = reach._placement(p)

    def test_scalars_keep_site_and_callee(self):
        self.assertEqual(self.scalars, {5: ("nd_size_t", 8), 6: ("nd_bool", 1)})

    def test_cell_is_the_byte_at_base_plus_offset(self):
        self.assertEqual(reach._cell(self.mem, self.bases, 2, "stack.7+0"), 32)

    def test_cell_of_another_site_when_only_one_site_has_it(self):
        # a memhavoc the lowering dropped reads its chain's initial memory
        self.assertEqual(reach._cell(self.mem, self.bases, 8, "stack.7+0"), 32)

    def test_cell_of_the_same_site_first(self):
        self.assertEqual(reach._cell(self.mem, self.bases, 4, "stack.7+1"), 9)

    def test_cell_ambiguous_between_sites_is_not_translated(self):
        self.assertIsNone(reach._cell(self.mem, self.bases, 8, "stack.7+1"))

    def test_word_reads_are_little_endian_bytes(self):
        got = [reach._cell(self.mem, self.bases, 2, f"heap.2#2+{i}") for i in range(4)]
        self.assertEqual(got, [0x78, 0x56, 0x34, 0x12])

    def test_unplaced_object_is_not_translated(self):
        self.assertIsNone(reach._cell(self.mem, self.bases, 2, "global.g+0"))


class Reached(unittest.TestCase):
    def test_reached_and_failed_assert(self):
        out = """\
status: assert-failed
at: loc("/some/dir/p.mlir":20:5)
reach: p.mlir:10:5 reached op=sea.assume by=run at=p.mlir:10:5
reach: p.mlir:12:5 not-reached op=sea.assume at=p.mlir:12:5
reach: p.mlir:20:5 reached op=sea.assert by=run at=p.mlir:20:5
"""
        self.assertEqual(reach.reached(out), {"p.mlir:10:5", "p.mlir:20:5", "p.mlir:20:5.fail"})

    def test_blocked_run_fails_no_assert(self):
        out = 'status: assume-blocked\nat: loc("p.mlir":12:5)\n'
        self.assertEqual(reach.reached(out), set())


if __name__ == "__main__":
    unittest.main()
