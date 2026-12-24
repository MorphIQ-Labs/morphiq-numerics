"""Negative controls for the analytic and binary64 quantile certificates."""
from fractions import Fraction
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "generators"))
import norm_inv as quantile  # noqa: E402


class QuantileCertificateTests(unittest.TestCase):
    def setUp(self):
        self.enterContext(quantile.mp.workprec(512))
        self.addCleanup(setattr, quantile.iv, "prec", quantile.iv.prec)
        quantile.iv.prec = 320

    def test_damaged_anchors_and_interior_terms_fail(self):
        cells = list(quantile.cells())
        for index in (0, 22, 23, 158):
            cell = cells[index]
            a = quantile.coefficients(*cell)
            quantile.check_residual(a, *cell)
            for power in (0, 1, 10):
                with self.subTest(index=index, power=power):
                    damaged = a.copy()
                    damaged[power] += Fraction(1, 2**50)
                    with self.assertRaises(AssertionError):
                        quantile.check_residual(damaged, *cell)

    def test_missing_compensation_and_truncated_polynomial_fail(self):
        # The median's leading term is linear. Removing its low word
        # consumes the relative pre-rounding margin even for tiny t.
        cell = list(quantile.cells())[22]
        a = quantile.coefficients(*cell)
        p = quantile.project(a)
        hi = list(map(float, p))
        lo = [float(p[i]-Fraction(hi[i])) for i in range(2)]
        quantile.check_evaluation(a, hi, lo, *cell)
        with self.assertRaises(AssertionError):
            quantile.check_evaluation(a, hi, [0.0, 0.0], *cell)
        with self.assertRaises(AssertionError):
            quantile.check_evaluation(a, hi[:-1] + [0.0], lo, *cell)
