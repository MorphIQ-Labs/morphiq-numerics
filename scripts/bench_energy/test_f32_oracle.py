import math
from fractions import Fraction as Q
import unittest

import f32_oracle as oracle


class BoundPolicyTests(unittest.TestCase):
    def test_singleton_reference_closer_is_review_not_bound_failure(self):
        x = oracle.value("3fe9faec95cab75a")
        y = oracle.value("bff191ca01cfb4b4")
        raw, _, flags, selected, targets, _ = oracle.model([x], [y])
        self.assertEqual(oracle.bits(raw["C"]), "3ffdd6de4bf3d374")
        row = oracle.error_record(selected["C"], targets["C"],
            oracle.allowance(1, "C", targets["C"], flags["C"]),
            oracle.value("3ffdd6de4bf3d373"))
        self.assertTrue(row["bound_pass"])
        self.assertTrue(row["reference_closer"])
        self.assertEqual(row["accuracy_review"], "required")

    def test_a_real_budget_violation_is_still_a_failure(self):
        row = oracle.error_record(1.5, Q(1), Q(1, 100))
        self.assertFalse(row["bound_pass"])

    def test_finite_fallback_does_not_select_fast_budget(self):
        n = 4096
        x = [oracle.value("5ff0000000000000")] + [oracle.value("5e30000000000001")]*(n-1)
        y = [oracle.value("5fefffffffffffff")] + [oracle.value("5e30000000000000")]*(n-1)
        raw, old, flags, selected, targets, _ = oracle.model(x, y)
        self.assertEqual(raw["E"], math.inf)
        self.assertFalse(flags["E"])
        self.assertTrue(flags["D"])
        self.assertEqual(selected["E"], old["E"])
        self.assertNotEqual(oracle.bits(selected["D"]), oracle.bits(old["D"]))
        error = abs(Q(selected["E"])-targets["E"])
        self.assertGreater(error, oracle.allowance(n, "E", targets["E"], True))
        self.assertLessEqual(error, oracle.allowance(n, "E", targets["E"], False))

    def test_target_ulp_does_not_overflow_with_the_display_float(self):
        self.assertEqual(oracle.target_ulp(Q(2)**1024+Q(2)**972), Q(2)**972)
        self.assertEqual(oracle.target_ulp(Q(0)), Q(1, 2**1074))

    def test_gamma_refuses_unproved_hypotheses(self):
        with self.assertRaises(ValueError):
            oracle.gamma(2**53)


if __name__ == "__main__":
    unittest.main()
