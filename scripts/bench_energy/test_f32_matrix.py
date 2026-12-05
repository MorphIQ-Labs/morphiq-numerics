import hashlib
import json
import unittest

from f32_matrix import MATRIX_SHA256, PRODUCTS, manifest_bytes, per_product
from f32_products import cell_key, schedule, screen_mapping
from f32_product_run import planned_cells


class ProductMatrixTests(unittest.TestCase):
    def test_exact_approved_manifest_and_non_applicable_records(self):
        data = manifest_bytes()
        self.assertEqual(hashlib.sha256(data).hexdigest(), MATRIX_SHA256)
        manifest = json.loads(data)
        self.assertEqual(manifest["counts_per_product"], {
            "required": 184, "empty-batch-diagnostic": 9,
            "not-applicable-outputless-chain": 3, "retained-row-entry-diagnostic": 2,
            "short-diagnostic": 58, "unmatched-overflow-diagnostic": 4,
        })
        self.assertEqual(sum("input_derivation" in c for c in per_product()), 4)

    def test_only_native_pair_vector_screen_entry_changes(self):
        changed = [c["index"] for c in screen_mapping() if c["operation"] != c["old_operation"]]
        self.assertEqual(changed, [5, 6])

    def test_screens_partition_required_cells_without_duplicate_attempts(self):
        cells = [dict(c, product=p) for p in PRODUCTS for c in per_product()]
        by_key = {cell_key(c): c for c in cells}
        initial = [by_key[cell_key(c)] for c in screen_mapping()]
        additional = schedule(cells, initial, "additional")
        required = schedule(cells, initial, "confidence")
        self.assertEqual(len(required), 368)
        self.assertEqual(len(additional), 340)
        self.assertFalse({cell_key(c) for c in initial} & {cell_key(c) for c in additional})
        covered = {cell_key(c) for c in initial + additional if c["classification"] == "required"}
        self.assertEqual(covered, {cell_key(c) for c in required})
        diagnostics = schedule(cells, initial, "diagnostics")
        self.assertEqual(len(diagnostics), 144)  # Two initial unmatched cells already measured.
        self.assertTrue(all(c["classification"] != "not-applicable-outputless-chain" for c in diagnostics))
        inventory = dict(cells=cells, initial_screens=initial)
        planned = planned_cells(inventory, "screen")
        self.assertEqual(len(planned), 514)
        self.assertEqual(len({cell_key(c) for c, _ in planned}), 514)
        self.assertEqual(sum(gate for _, gate in planned), 370)
        self.assertEqual(len(planned_cells(inventory, "preflight")), 260)
        self.assertEqual(len(planned_cells(inventory, "confidence", PRODUCTS[0])), 184)


if __name__ == "__main__":
    unittest.main()
