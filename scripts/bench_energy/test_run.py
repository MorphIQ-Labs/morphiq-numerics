"""Boundaries of the energy runner's qualification calculation."""
import math
import io
import unittest
from unittest.mock import Mock
from types import SimpleNamespace

from scripts.bench_energy.run import Worker, cell_arguments, upper_ratio


class Decisions(unittest.TestCase):
    def test_batch_and_single_cells_have_explicit_distinct_shapes(self):
        single = SimpleNamespace(operation="complex", layout="typed", length=32,
                                 population="near", mode="chain", rows=1)
        self.assertEqual(cell_arguments(single), ["complex", "typed", "32", "near", "chain"])
        batch = SimpleNamespace(operation="batch-dot", layout="column-major", length=256,
                                population="mixed", mode="throughput", rows=8)
        self.assertEqual(cell_arguments(batch),
                         ["batch-dot", "column-major", "256", "mixed", "throughput", "8"])
        for field, value in (("layout", "split"), ("population", "near")):
            invalid = SimpleNamespace(**(vars(batch) | {field: value}))
            with self.assertRaises(ValueError):
                cell_arguments(invalid)

    def test_constant_ratios(self):
        self.assertAlmostEqual(upper_ratio([(1.0, 2.0)] * 10), 0.5)
        self.assertAlmostEqual(upper_ratio([(2.0, 1.0)] * 10), 2.0)

    def test_missing_process_is_not_qualification(self):
        with self.assertRaises(ValueError):
            upper_ratio([(1.0, 2.0)] * 9)

    def test_invalid_measurements_are_rejected(self):
        for bad in (0.0, -1.0, math.inf, math.nan):
            for pair in ((bad, 1.0), (1.0, bad)):
                with self.subTest(pair=pair), self.assertRaises(ValueError):
                    upper_ratio([pair] + [(1.0, 1.0)] * 9)

    def test_variability_increases_the_upper_bound(self):
        self.assertGreater(upper_ratio([(1.0, 1.0)] * 9 + [(2.0, 1.0)]),
                           math.exp(math.log(2.0) / 10))

    def test_worker_requires_the_requested_iteration_count(self):
        worker = Worker.__new__(Worker)
        worker.process = Mock(stdin=io.BytesIO())
        worker.line = lambda: "ENERGY sample 12 300000000 1234"
        with self.assertRaises(ValueError):
            worker.measure("candidate", 13)

    def test_worker_accepts_only_a_valid_sample(self):
        worker = Worker.__new__(Worker)
        worker.process = Mock(stdin=io.BytesIO())
        worker.line = lambda: "ENERGY sample 12 300000000 1234"
        self.assertEqual(worker.measure("candidate", 12), 300000000)
        self.assertEqual(worker.process.stdin.getvalue(), b"candidate 12\n")


if __name__ == "__main__":
    unittest.main()
