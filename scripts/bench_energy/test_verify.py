"""Synthetic retained attempts exercise reporting, never native timings."""
import hashlib
import json
import math
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import unittest

from scripts.bench_energy.run import source_files, upper_ratio
from scripts.bench_energy.verify import verify_attempt


class Attempts(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.make_attempt()

    def write(self, name, value):
        (self.root / name).write_text(json.dumps(value))

    def write_samples(self):
        (self.root / "samples.jsonl").write_text(
            "".join(json.dumps(row) + "\n" for row in self.samples))

    def check_cli(self, expected_status):
        completed = subprocess.run(
            [sys.executable, str(Path(__file__).with_name("verify.py")), str(self.root),
             "--expected-head", "a" * 40], capture_output=True, text=True, check=False)
        self.assertEqual(completed.returncode, expected_status, completed.stderr + completed.stdout)
        return json.loads(completed.stdout)

    def make_attempt(self, screening=False, elapsed=300_000_000, reference="scalar"):
        (self.root / "worker").write_bytes(b"synthetic worker identity, not executable")
        source = self.root / "sources/kernel.rs"
        source.parent.mkdir(exist_ok=True)
        source.write_bytes(b"synthetic snapshot")
        self.metadata = dict(
            screening=screening, against=reference, head="a" * 40,
            cell=["complex", "pairs", "32", "ordinary", "throughput"],
            binary_sha256=hashlib.sha256((self.root / "worker").read_bytes()).hexdigest(),
            source_sha256={"kernel.rs": hashlib.sha256(source.read_bytes()).hexdigest()},
        )
        self.write("metadata.json", self.metadata)
        methods = ("candidate", reference)
        processes, rounds = (1, 5) if screening else (10, 2)
        self.samples = []
        for method in methods:
            for kind in ("calibration-warmup", *("calibration-pilot",) * 3,
                         "calibration-confirmation"):
                self.samples.append(dict(process="calibration", method=method, kind=kind,
                                         count=500 if kind == "calibration-warmup" else 1000,
                                         elapsed_ns=600_000_000))
        for process in range(processes):
            for rep in range(rounds):
                for method in (methods if (process + rep) % 2 == 0 else methods[::-1]):
                    for kind in ("warmup", "timed"):
                        self.samples.append(dict(
                            process=process, round=rep, method=method, kind=kind,
                            count=500 if kind == "warmup" else 1000,
                            elapsed_ns=elapsed if method == "candidate" else 600_000_000))
        self.write_samples()
        pairs = [
            tuple(math.exp(statistics.mean([math.log(t / 1000)] * rounds))
                  for t in (elapsed, 600_000_000))
            for _ in range(processes)
        ]
        upper = None if screening else upper_ratio(pairs)
        ratios = [(elapsed / 1000) / (600_000_000 / 1000)] * (processes * rounds)
        self.result = dict(screening=screening, ratios=ratios,
                           median_ratio=statistics.median(ratios),
                           min_ratio=min(ratios), max_ratio=max(ratios),
                           upper_95=upper, qualified=upper is not None and upper <= 1.0)
        self.write("result.json", self.result)

    def test_valid_complete_attempt_recomputes_decision_and_absolute_costs(self):
        report = verify_attempt(self.root, "a" * 40)
        self.assertTrue(report["qualified"])
        self.assertTrue(report["source_hashes_verified"])
        self.assertAlmostEqual(report["candidate_median_ns"], 300_000)
        self.assertAlmostEqual(report["reference_median_ns"], 600_000)
        self.assertTrue(self.check_cli(0)["qualified"])

    def test_screen_never_becomes_qualification(self):
        self.make_attempt(screening=True)
        report = verify_attempt(self.root)
        self.assertFalse(report["qualified"])
        self.assertIsNone(report["upper_95"])
        self.assertFalse(self.check_cli(1)["qualified"])

    def test_composition_reference_is_a_distinct_valid_attempt(self):
        self.make_attempt(reference="composition")
        report = verify_attempt(self.root)
        self.assertTrue(report["qualified"])
        self.assertEqual(report["against"], "composition")

    def test_failed_cost_is_a_consistent_failure_not_an_operational_error(self):
        self.make_attempt(elapsed=600_000_001)
        (self.root / "failure.txt").write_text("SystemExit: 1\n")
        report = verify_attempt(self.root)
        self.assertFalse(report["qualified"])
        self.assertGreater(report["upper_95"], 1.0)
        self.assertFalse(self.check_cli(1)["qualified"])

    def test_missing_duplicate_or_reordered_samples_are_not_evidence(self):
        original = self.samples.copy()
        variants = (original[:-8], original + [original[-1]],
                    original[:10] + list(reversed(original[10:])))
        for samples in variants:
            with self.subTest(length=len(samples)):
                self.samples = samples
                self.write_samples()
                with self.assertRaises(ValueError):
                    verify_attempt(self.root)

    def test_duration_count_and_identity_failures(self):
        index = next(i for i, row in enumerate(self.samples) if row["kind"] == "timed")
        original = self.samples[index].copy()
        for field, value in (("elapsed_ns", 249_999_999), ("elapsed_ns", -1),
                             ("elapsed_ns", 300_000_000.0), ("count", 0),
                             ("count", 999), ("process", True), ("method", "other")):
            with self.subTest(field=field, value=value):
                self.samples[index] = {**original, field: value}
                self.write_samples()
                with self.assertRaises(ValueError):
                    verify_attempt(self.root)

    def test_calibration_confirmation_is_required(self):
        self.samples = [r for r in self.samples if r["kind"] != "calibration-confirmation"]
        self.write_samples()
        with self.assertRaises(ValueError):
            verify_attempt(self.root)

    def test_missing_calibration_pilot_is_rejected(self):
        del self.samples[1]
        self.write_samples()
        with self.assertRaises(ValueError):
            verify_attempt(self.root)

    def test_calibration_count_must_match(self):
        for row in self.samples:
            if row["process"] != "calibration":
                row["count"] = 999 if row["kind"] == "timed" else 499
        self.write_samples()
        with self.assertRaises(ValueError):
            verify_attempt(self.root)

    def test_false_success_and_changed_statistics_are_rejected(self):
        for field, value in (("upper_95", 0.1), ("median_ratio", 0.1),
                             ("qualified", False), ("screening", True)):
            with self.subTest(field=field):
                self.write("result.json", {**self.result, field: value})
                with self.assertRaises(ValueError):
                    verify_attempt(self.root)

    def test_operational_error_cannot_coexist_with_a_pass(self):
        (self.root / "failure.txt").write_text("RuntimeError: native worker exited\n")
        with self.assertRaises(ValueError):
            verify_attempt(self.root)

    def test_wrong_revision_or_worker_is_rejected(self):
        with self.assertRaises(ValueError):
            verify_attempt(self.root, "b" * 40)
        (self.root / "worker").write_bytes(b"different worker")
        with self.assertRaises(ValueError):
            verify_attempt(self.root)

    def test_changed_or_escaping_source_is_rejected(self):
        (self.root / "sources/kernel.rs").write_bytes(b"different source")
        with self.assertRaises(ValueError):
            verify_attempt(self.root)
        self.metadata["source_sha256"] = {"../../outside": "0" * 64}
        self.write("metadata.json", self.metadata)
        with self.assertRaises(ValueError):
            verify_attempt(self.root)

    def test_legacy_source_hash_absence_is_explicit(self):
        del self.metadata["source_sha256"]
        self.write("metadata.json", self.metadata)
        report = verify_attempt(self.root)
        self.assertTrue(report["qualified"])
        self.assertFalse(report["source_hashes_verified"])

    def test_missing_result_is_incomplete(self):
        (self.root / "result.json").unlink()
        with self.assertRaises(FileNotFoundError):
            verify_attempt(self.root)
        self.assertFalse(self.check_cli(2)["evidence_consistent"])

    def test_snapshots_include_new_fast_and_shared_hardware_sources(self):
        paths = ("crates/morphiq-numerics/src/fast/reduce.rs",
                 "crates/morphiq-numerics-arch/src/neon.rs")
        for name in paths:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("synthetic source")
        captured = source_files(self.root)
        for name in paths:
            self.assertIn(self.root / name, captured)


if __name__ == "__main__":
    unittest.main()
