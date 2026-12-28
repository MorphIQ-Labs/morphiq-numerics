"""Behavioral checks for the checked-domain tridiagonal campaigns."""

import csv
import io
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bench_tridiagonal_domains import KINDS, ORDERS, REUSE_ORDERS, WIDTHS, pairs
from bench_tridiagonal_pairs import measure_pair


class CampaignTests(unittest.TestCase):
    def test_calibration_and_warmup_are_excluded_from_paired_samples(self):
        recorded = io.StringIO()
        calls = []

        def sample(side, count):
            calls.append((side, count))
            return count * (side + 1) * 1000

        measure_pair(csv.writer(recorded), "sign", 3, 8, ("batch", "solve"), sample)
        group = [(0, 10000), (1, 5000), (1, 5000), (0, 10000)]
        self.assertEqual(calls, [(0, 16), (1, 16)] + group * 22)
        rows = list(csv.reader(io.StringIO(recorded.getvalue())))
        self.assertEqual(len(rows), 84)
        for i, row in enumerate(rows):
            side, count = group[i % 4]
            self.assertEqual(row, ["sign", "3", "8", "batch:solve", ("batch", "solve")[side],
                                   str(i // 4), str(i % 4), str(count), "10000000"])

    def test_each_order_has_a_control_and_the_expected_rhs_population(self):
        for campaign, kinds in KINDS.items():
            for kind in kinds:
                for n in REUSE_ORDERS if campaign == "reuse" else ORDERS:
                    if campaign == "refusal" and not n:
                        continue
                    cells = list(pairs(kind, n))
                    with self.subTest(kind=kind, n=n):
                        self.assertEqual(len(set(cells)), len(cells))
                        self.assertEqual([rhs for _, b, rhs in cells if b == "copy_control"], [1])
                        if campaign == "reuse":
                            self.assertEqual([rhs for a, b, rhs in cells if (a, b) == ("total", "legacy")],
                                             [1, 8, 64, 128, 256])
                        elif campaign == "unpivoted":
                            self.assertIn(("total", "legacy", 1), cells)
                        elif campaign == "refusal":
                            self.assertEqual([rhs for a, _, rhs in cells if a == "range"], list(WIDTHS))
                            self.assertEqual(any(a == "same_sign" for a, _, _ in cells), n >= 2)
                        else:
                            self.assertEqual([rhs for a, b, rhs in cells if (a, b) == ("batch", "solve")],
                                             list(WIDTHS))
                            self.assertEqual([rhs for _, b, rhs in cells if b == "legacy"],
                                             [] if kind == "sign-subnormal" else [1, 8, 64])


if __name__ == "__main__":
    unittest.main()
