"""The parallel corpus replay fails closed."""
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "formal_replay.sh"

# A stand-in checker: a line holding "bad" is a mismatch, "crash" kills the
# process before it reports, and "drop" is a line it silently leaves uncounted.
CHECKER = """#!/usr/bin/env sh
cases=0
bad=0
while read -r line; do
  case $line in
    *crash*) exit 3 ;;
    *drop*) continue ;;
    *double*) cases=$((cases + 1)) ;;
    *bad*) bad=$((bad + 1)); echo "mismatch: $line" >&2 ;;
  esac
  cases=$((cases + 1))
done < "$1"
echo "internal crosscheck: $cases cases, $bad mismatches"
[ "$bad" -eq 0 ]
"""


def replay(lines, jobs=3):
    with tempfile.TemporaryDirectory() as work:
        checker = Path(work, "checker")
        checker.write_text(CHECKER)
        checker.chmod(0o755)
        corpus = Path(work, "corpus")
        corpus.write_text("".join(line + "\n" for line in lines))
        return subprocess.run(
            ["sh", str(SCRIPT), str(checker), str(corpus)],
            capture_output=True, text=True,
            env={**os.environ, "FORMAL_REPLAY_JOBS": str(jobs)},
        )


class Replay(unittest.TestCase):
    def test_counts_every_line_but_the_bivariate_ones(self):
        result = replay(["op %d" % i for i in range(10)] + ["bvn_cdf 1"])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "internal crosscheck: 10 cases, 0 mismatches\n")

    def test_more_jobs_than_lines(self):
        result = replay(["op 1", "op 2"], jobs=8)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("2 cases", result.stdout)

    def test_a_mismatch_in_any_part_fails(self):
        for position in range(3):
            lines = ["op 1", "op 2", "op 3"]
            lines[position] = "op bad"
            result = replay(lines)
            self.assertEqual(result.returncode, 1)
            self.assertIn("mismatch: op bad", result.stderr)

    def test_opposite_count_errors_in_two_workers_cannot_cancel(self):
        result = replay(["op drop", "op double", "op 3"])
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("replay count does not match", result.stderr)

    def test_a_dead_process_fails(self):
        result = replay(["op 1", "crash", "op 3"])
        self.assertEqual(result.returncode, 1)
        self.assertIn("no case count", result.stderr)

    def test_an_uncounted_line_fails(self):
        result = replay(["op 1", "drop", "op 3"])
        self.assertEqual(result.returncode, 1)
        self.assertIn("not the corpus's 3", result.stderr)

    def test_an_empty_corpus_fails(self):
        self.assertEqual(replay(["bvn_cdf 1"]).returncode, 1)


if __name__ == "__main__":
    unittest.main()
