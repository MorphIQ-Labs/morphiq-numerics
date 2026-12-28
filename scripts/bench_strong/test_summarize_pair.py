import unittest

from summarize_pair import summarize


def samples():
    for rnd in range(12):
        for index in range(2):
            build = (rnd + index) % 2
            ns = (1000 if rnd == 0 else 10) * (build + 1)
            yield ["bank", "chain", rnd, build, ns, 2, 5]


class PairTests(unittest.TestCase):
    def test_excludes_warmup_and_pairs_by_build(self):
        row, = summarize(samples(), 1)
        self.assertEqual(list(map(float, row[3:])), [1, 2, 2, 2, 2, 0])

    def test_rejects_missing_duplicate_and_reordered_samples(self):
        rows = list(samples())
        for broken in (rows[:-1], rows + rows[:1], rows[::-1], rows[1:], []):
            with self.assertRaises(ValueError):
                list(summarize(broken, 1))

    def test_rejects_changed_work_and_zero_time(self):
        for index in (4, 5, 6):
            rows = list(samples())
            rows[5][index] = 0 if index == 4 else 7
            with self.assertRaises(ValueError):
                list(summarize(rows, 1))
