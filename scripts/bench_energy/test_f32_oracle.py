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


class ReferenceGraphTests(unittest.TestCase):
    def test_an_unadmitted_backend_gets_no_borrowed_envelope(self):
        with self.assertRaisesRegex(ValueError, "no admitted reference graph"):
            oracle.reference_depths("E", 32, "BULLDOZER")

    def test_arm_depths_are_unchanged_by_the_x86_graphs(self):
        self.assertEqual(oracle.reference_depths("E", 4096), (2*128+4, 0, 4096))
        self.assertEqual(oracle.reference_depths("strided_C", 33, "VORTEXM4"), (34, 0, 66))

    def test_skylakex_depths_follow_the_disassembled_graph(self):
        # Below sixteen only the serial FMA tail; 16..31 one ymm step and the merge.
        self.assertEqual([oracle.skylakex_unit(m) for m in (0, 1, 15, 16, 31, 32, 33, 48, 4096)],
                         [0, 1, 15, 6, 21, 7, 8, 8, 134])
        # The first block's addition onto +0 is exact; below four only the tail.
        self.assertEqual([oracle.skylakex_strided(m) for m in (1, 3, 4, 5, 8, 257)],
                         [1, 3, 3, 4, 4, 67])
        self.assertEqual([oracle.skylakex_conjugate(n) for n in (1, 7, 8, 9, 4096)],
                         [2, 8, 5, 6, 516])
        self.assertEqual(oracle.reference_depths("split_C", 4096, "SKYLAKEX"), (135, 0, 8192))
        self.assertEqual(oracle.reference_depths("D", 32, "SKYLAKEX"), (7, 2, 32))

    def test_zen_uses_the_haswell_unit_graph(self):
        self.assertEqual([oracle.haswell_unit(m) for m in (0, 15, 16, 17, 32, 4096)],
                         [0, 15, 5, 6, 6, 260])
        with self.assertRaisesRegex(ValueError, "no admitted reference graph"):
            oracle.reference_depths("E", 32, "HASWELL")
        for core in ("ZEN",):
            self.assertEqual(oracle.reference_depths("E", 4096, core), (260, 0, 4096))
            self.assertEqual(oracle.reference_depths("strided_C", 257, core),
                             oracle.reference_depths("strided_C", 257, "SKYLAKEX"))


if __name__ == "__main__":
    unittest.main()
