"""Exercise the tridiagonal summary CLI with retained and damaged ABBA samples."""

import csv
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("summarize_tridiagonal_bench.py")
HEADER = "kind n rhs pair method round position calls elapsed_ns".split()


def samples():
    return [
        ["ordinary", 401, 1, "admit:copy_control", method, r, p, 2, ns]
        for r in range(21)
        for p, (method, ns) in enumerate([
            ("admit", 20), ("copy_control", 10), ("copy_control", 10), ("admit", 20)
        ])
    ]


class SummaryTests(unittest.TestCase):
    def summarize(self, rows):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "raw.csv"
            with path.open("w", newline="") as output:
                csv.writer(output).writerows([HEADER, *rows])
            return subprocess.run([sys.executable, "-O", SCRIPT, path],
                                  capture_output=True, text=True)

    def test_paired_ratios_and_control_drift(self):
        rows = samples()
        baseline = self.summarize(rows)
        self.assertEqual(baseline.returncode, 0, baseline.stderr)
        self.assertFalse(json.loads(baseline.stdout)[0]["unstable"])
        for row in rows[-20:]:
            if row[4] == "copy_control":
                row[-1] *= 2
        run = self.summarize(rows)
        self.assertEqual(run.returncode, 0, run.stderr)
        record, = json.loads(run.stdout)
        self.assertEqual(record["ratio_median"], 2)
        self.assertEqual(record["ratio_interval"], [2, 2])
        self.assertEqual(record["methods"]["copy_control"]["last_first_drift"], 1)
        self.assertTrue(record["unstable"])

    def test_rejects_invalid_rounds_without_partial_output(self):
        rows = samples()
        for name, bad in [
            ("empty", []),
            ("truncated", rows[:-1]),
            ("extra", rows + [rows[0]]),
            ("duplicate position", [rows[0], rows[2], *rows[2:]]),
            ("wrong method", [rows[0][:4] + ["other"] + rows[0][5:], *rows[1:]]),
            ("reordered rounds", rows[4:8] + rows[:4] + rows[8:]),
            ("zero calls", [rows[0][:-2] + [0, 1], *rows[1:]]),
            ("zero duration", [rows[0][:-1] + [0], *rows[1:]]),
            ("partial second cell", rows + [["mixed", *rows[0][1:]]]),
        ]:
            with self.subTest(name=name):
                run = self.summarize(bad)
                self.assertNotEqual(run.returncode, 0)
                self.assertEqual(run.stdout, "")
                self.assertTrue(run.stderr)


if __name__ == "__main__":
    unittest.main()
