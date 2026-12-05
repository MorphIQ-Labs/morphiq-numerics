import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import f32_banks


class SupplementalBanksTests(unittest.TestCase):
    def test_prefix_preserves_encodings_order_and_case_selection(self):
        records = [
            dict(case=case, region=region, n=4096,
                 x=[f"{case * 8192 + i:016x}" for i in range(4096)],
                 y=[f"{(1 << 63) + case * 8192 + i:016x}" for i in range(4096)])
            for case, region in [(11, "ordinary"), (42, "ordinary"), (73, "near")]
        ]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            corpus = root/"corpus.jsonl"
            corpus.write_text("".join(json.dumps(r)+"\n" for r in records))
            digest = hashlib.sha256(corpus.read_bytes()).hexdigest()
            # Synthetic unit fixture, not an alternate production corpus pin.
            with patch.object(f32_banks, "FROZEN_SHA", digest):
                for population in ("ordinary", "near"):
                    first, second = root/(population+"-a"), root/(population+"-b")
                    f32_banks.prepare(corpus, first, 257, 3, "strided", population)
                    f32_banks.prepare(corpus, second, 257, 3, "strided", population)
                    self.assertEqual((first/"banks.bin").read_bytes(), (second/"banks.bin").read_bytes())
                    self.assertEqual((first/"banks.json").read_bytes(), (second/"banks.json").read_bytes())
                    manifest = json.loads((first/"banks.json").read_text())
                    pool = [r for r in records if r["region"] == population]
                    for bank, rows in enumerate(manifest["banks"]):
                        for row, actual in enumerate(rows):
                            original = pool[(8*row+bank) % len(pool)]
                            self.assertEqual(actual["source_case"], original["case"])
                            self.assertEqual(actual["source_length"], 4096)
                            self.assertEqual(actual["target_length"], 257)
                            self.assertEqual(actual["derivation"], "prefix-v1")
                            self.assertEqual(actual["x"], original["x"][:257])
                            self.assertEqual(actual["y"], original["y"][:257])
                    self.assertEqual(manifest["input_derivation"]["source_corpus_sha256"], digest)
                with self.assertRaisesRegex(ValueError, "declared only"):
                    f32_banks.prepare(corpus, root/"wrong", 257, 1, "pairs", "ordinary")
            self.assertEqual(hashlib.sha256(corpus.read_bytes()).hexdigest(), digest)

    def test_changed_corpus_is_rejected_before_output_creation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            corpus = root/"corpus.jsonl"
            corpus.write_text("{}\n")
            with self.assertRaises(AssertionError):
                f32_banks.prepare(corpus, root/"out", 257, 3, "strided", "ordinary")
            self.assertFalse((root/"out").exists())


if __name__ == "__main__":
    unittest.main()
