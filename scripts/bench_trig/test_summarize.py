import io
import unittest
from contextlib import redirect_stdout

from scripts.bench_trig import summarize as bench


def full_log():
    for fn in bench.FUNCTIONS:
        for bank in bench.BANKS:
            fallback = "sin_accurate" if fn == "sincos" else "accurate"
            label = {"fallback": fallback, "screened": "screen"}.get(bank, "fast")
            yield f"path,{fn},{bank},{label},4096,4096"
            for n in bench.ROUNDS:
                for mode in ("chain", "chain_identity"):
                    yield f"time,{fn},{bank},1,{mode},{n},1,1"
                for size in bench.LENGTHS:
                    for mode, value in (("neon", 1), ("dispatch", 2), ("scalar", 3)):
                        yield f"time,{fn},{bank},{size},{mode},{n},{value},{size * value}"
    yield "test result: ok. 1 passed; 0 failed; 0 ignored;"


class TrigSummary(unittest.TestCase):
    def test_every_bulk_cell_must_separate_strictly(self):
        stats = bench.read(full_log(), ["neon"])
        with redirect_stdout(io.StringIO()):
            output = io.StringIO()
            self.assertTrue(bench.report(stats, output))
            self.assertEqual(output.getvalue().count(",pass"), 24)
            stats["sincos", "turn", 65536, "dispatch"] = [1, 2, 3]
            self.assertFalse(bench.report(stats, io.StringIO()))

    def test_no_partial_logs(self):
        lines = list(full_log())
        for invalid in (lines[:-1], lines[1:], lines[:1] + lines[2:], [lines[2], *lines]):
            with self.assertRaises(ValueError):
                bench.read(invalid, ["neon"])
        with self.assertRaises(ValueError):
            bench.read(lines, ["avx2", "sse2"])

    def test_fast_samples_cannot_fill_a_fallback_pool(self):
        with self.assertRaises(ValueError):
            bench.read((s.replace("fallback,accurate", "fallback,fast") for s in full_log()), ["neon"])
