import unittest

import f32_oracle as oracle
import f32_run as runner
from f32_inventory import inventory


class NativeControllerTests(unittest.TestCase):
    def test_fixed_inventory_keeps_sentinels_and_fallback_obligations(self):
        cells = inventory()
        self.assertEqual([c["index"] for c in cells], list(range(1, 31)))
        self.assertEqual(
            [(c["operation"], c["mode"]) for c in cells[:4]],
            [("distance", "throughput"), ("distance", "chain"),
             ("complex", "throughput"), ("complex", "chain")],
        )
        self.assertEqual(
            {c["population"] for c in cells},
            {"ordinary", "nan-heavy", "mixed-fallback", "overflow-entry", "dynamic", "underflow"},
        )

    def test_throughput_visits_are_exact(self):
        self.assertEqual(runner.visits(18, [], "throughput"), [3, 3, 2, 2, 2, 2, 2, 2])

    def test_dependent_visits_match_direct_execution(self):
        obs = [{"selector": int(i == 0)} for i in range(8)]
        for count in [1, 8, 63, 64, 65, 10003]:
            expected, index = [0]*8, 0
            for i in range(count):
                expected[index] += 1
                index = (i+1+obs[index]["selector"]) & 7
            self.assertEqual(runner.visits(count, obs, "chain"), expected)

    def test_preflight_rejects_omitted_energy_output(self):
        row = dict(x=["4008000000000000"], y=["4010000000000000"])
        manifest = dict(banks=[[row]]*8, n=1, rows=1, layout="split")
        candidate = [dict(bits=[oracle.bits(1.0), oracle.bits(16.0)], selector=0)]*8
        reference = [dict(bits=[oracle.bits(1.0)], selector=0)]*8
        with self.assertRaisesRegex(ValueError, "omitted"):
            runner.preflight(manifest, "distance", dict(candidate=candidate, native=reference), "native")

    def test_preflight_rejects_changed_dependent_input_trace(self):
        row = dict(x=["4008000000000000"], y=["4010000000000000"])
        manifest = dict(banks=[[row]]*8, n=1, rows=1, layout="split")
        candidate = [dict(bits=[oracle.bits(1.0), oracle.bits(16.0)], selector=0)]*8
        reference = [dict(bits=[oracle.bits(1.0), oracle.bits(16.0)], selector=1)]*8
        with self.assertRaisesRegex(ValueError, "different logical inputs"):
            runner.preflight(manifest, "distance", dict(candidate=candidate, native=reference), "native")

    def test_reference_closer_is_not_a_preflight_rejection(self):
        row = dict(x=["3fe9faec95cab75a"], y=["bff191ca01cfb4b4"])
        manifest = dict(banks=[[row]]*8, n=1, rows=1, layout="pairs")
        candidate = [dict(bits=["3ffdd6de4bf3d374"], selector=0)]*8
        reference = [dict(bits=["3ffdd6de4bf3d373"], selector=0)]*8
        rows = runner.preflight(manifest, "complex", dict(candidate=candidate, native=reference), "native")
        self.assertEqual(rows[0]["reference_domains"], ["finite-comparable-budget"])

    def test_scalar_pair_product_keeps_all_output_and_selector_checks(self):
        manifest = dict(banks=[[dict(x=["4008000000000000"], y=["4010000000000000"])]]*8,
                        n=1, rows=1, layout="pairs")
        observed = [dict(bits=[oracle.bits(25.0)], selector=0)]*8
        checked = runner.preflight(
            manifest, "complex-vector", dict(candidate=observed, native=observed), "native")
        self.assertEqual(checked[0]["reference_domains"], ["finite-comparable-budget"])
        with self.assertRaisesRegex(ValueError, "omitted"):
            runner.preflight(manifest, "complex-vector",
                dict(candidate=observed, native=[dict(bits=[], selector=0)]*8), "native")


if __name__ == "__main__":
    unittest.main()
