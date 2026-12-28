"""Check the paired square-root timing protocol with deterministic samples."""
import csv
from io import StringIO
from unittest import TestCase, main
from unittest.mock import patch

import compare


class RootComparison(TestCase):
    def test_balanced_order_and_paired_medians(self):
        order = []

        def sample(worker):
            order.append(worker)
            rnd, pos = divmod(len(order) - 1, 4)
            # Each arm varies within a round. Across rounds the median
            # ratio is 1, while the ratio of medians is 1/2.
            a, b = (2, 2) if rnd <= 7 else (4, 8) if rnd <= 14 else (16, 16)
            time = [a - 1, b - 1, b + 1, a + 1][pos]
            return [compare.CALLS * time] * len(compare.BANKS)

        raw, summary = StringIO(), StringIO()
        with patch.object(compare, "sample", sample):
            compare.compare("i", "h", csv.writer(raw), csv.writer(summary))
        self.assertEqual(order, list("ihhi") * 22)
        self.assertEqual(len(raw.getvalue().splitlines()), 1 + 21 * 4 * 24)
        for row in csv.DictReader(StringIO(summary.getvalue())):
            self.assertEqual(float(row["integer_median"]), 4)
            self.assertEqual(float(row["hardware_median"]), 8)
            self.assertEqual(float(row["ratio_median"]), 1)
            self.assertEqual(row["inspect"], "1")

    def test_early_return_compares_two_hardware_builds(self):
        def sample(worker):
            cost = {"hardware": 3, "early-return": 2}[worker]
            return [compare.CALLS * cost] * len(compare.BANKS)

        summary = StringIO()
        with patch.object(compare, "sample", sample):
            compare.compare("hardware", "early-return", csv.writer(StringIO()),
                            csv.writer(summary), early_return=True)
        rows = list(csv.DictReader(StringIO(summary.getvalue())))
        self.assertEqual([row["bank"] for row in rows], compare.BANKS)
        for row in rows:
            self.assertEqual(float(row["release_median"]), 3)
            self.assertEqual(float(row["early_return_median"]), 2)
            self.assertEqual(float(row["ratio_median"]), 1.5)

    def test_reject_incomplete_or_invalid_worker_output(self):
        rows = [f"{name},1" for name in compare.BANKS]
        for sample in (rows[:-1], rows[::-1], [*rows[:-1], "public_sqrt,0"]):
            with patch("subprocess.check_output", return_value="\n".join(sample)):
                with self.assertRaises(ValueError):
                    compare.sample("worker")

    def test_reject_incomplete_matrix(self):
        with self.assertRaises(ValueError):
            list(compare.score([]))


if __name__ == "__main__":
    main()
