"""Tests of the frozen admission input/replay boundary; no native timing."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / "scripts/bench_energy"


class AdmissionTests(unittest.TestCase):
    def test_generator_reproduces_frozen_encodings_and_refuses_overwrite(self):
        (ROOT / "target").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="admission-input-test-", dir=ROOT / "target") as directory:
            command = [sys.executable, str(SCRIPTS / "admission_generate.py"), "--work-dir", directory]
            first = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual(first.returncode, 0, first.stderr)
            corpus = Path(directory) / "corpus.jsonl"
            before = corpus.read_bytes()
            self.assertEqual(hashlib.sha256(before).hexdigest(),
                             "eb3a3b92cfe1f65959a916aa045461e37ea0ee44dfdf152ee57c842aa468165b")
            rows = [json.loads(line) for line in before.splitlines()]
            self.assertEqual(len(rows), 3162)
            original = [r for r in rows if r["region"] == "frozen-singleton"]
            self.assertEqual(len(original), 256)
            self.assertEqual(original[84]["x"], ["3fe9faec95cab75a"])
            self.assertEqual(original[84]["y"], ["bff191ca01cfb4b4"])
            second = subprocess.run(command, capture_output=True, text=True)
            self.assertNotEqual(second.returncode, 0)
            self.assertEqual(corpus.read_bytes(), before)

    def test_help_needs_no_native_reference(self):
        for name in ["admission_generate.py", "admission_preflight.py", "admission_verify.py"]:
            with self.subTest(script=name):
                result = subprocess.run([sys.executable, str(SCRIPTS / name), "--help"],
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("--work-dir", result.stdout)

    def test_tools_reject_outputs_outside_target(self):
        for name in ["admission_generate.py", "admission_preflight.py", "admission_verify.py"]:
            with self.subTest(script=name):
                result = subprocess.run(
                    [sys.executable, str(SCRIPTS / name), "--work-dir", str(ROOT)],
                    capture_output=True, text=True)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("must be under", result.stderr)


if __name__ == "__main__":
    unittest.main()
