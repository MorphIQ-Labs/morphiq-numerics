"""Check paired scoring and fail closed on damaged benchmark logs."""

import csv
import io
import unittest
from itertools import product

from summarize import BANKS, LENGTHS, report


def samples():
    for bank, n, rnd, pos in product(BANKS, LENGTHS, range(1, 12), range(4)):
        count = 4096 // n * n
        yield [bank, n, rnd, pos, count, count * (7, 1, 3, 5)[pos]]


def score(rows):
    output = io.StringIO()
    report(rows, csv.writer(output))
    return list(csv.DictReader(io.StringIO(output.getvalue())))


class PairedResults(unittest.TestCase):
    def test_average_each_arm_before_taking_ratios(self):
        rows = list(samples())
        # One long slice sample changes the mean, while the median is stable.
        rows[1][-1] *= 100
        result = score(rows)
        self.assertEqual(len(result), 171)
        self.assertEqual(float(result[0]["scalar_median"]), 6)
        self.assertEqual(float(result[0]["slice_median"]), 2)
        self.assertEqual(float(result[0]["ratio_median"]), 3)
        self.assertEqual(result[0]["inspect"], "0")

    def test_median_ratio_preserves_round_pairing(self):
        rows = list(samples())
        # Four rounds at 1/1, four at 2/4 and three at 8/8.
        # The median of ratios is 1 while the ratio of medians is 0.5.
        for row in rows[:44]:
            a, b = (1, 1) if row[2] <= 4 else (2, 4) if row[2] <= 8 else (8, 8)
            row[-1] = row[4] * (a if row[3] in (0, 3) else b)
        result = score(rows)[0]
        self.assertEqual(float(result["ratio_median"]), 1)
        self.assertEqual(result["inspect"], "1")

    def test_drift_triggers_inspection(self):
        rows = list(samples())
        for row in rows:
            if row[2] >= 9:
                row[-1] *= 2
        self.assertEqual(score(rows)[0]["inspect"], "1")

    def test_incomplete_duplicate_or_unbalanced_samples_fail(self):
        rows = list(samples())
        for bad in (rows[1:], rows + [rows[0]]):
            with self.assertRaises(ValueError):
                score(bad)
        rows[0][4] *= 2
        with self.assertRaises(ValueError):
            score(rows)


if __name__ == "__main__":
    unittest.main()
