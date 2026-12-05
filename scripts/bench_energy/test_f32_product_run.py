"""Negative evidence-admission tests; never launch native timing workers."""
import copy
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

from f32_banks import LAYOUTS
from f32_matrix import MATRIX_SHA256, PRODUCTS, per_product
from f32_oracle import FROZEN_SHA
from f32_product_run import (
    ROOT, planned_cells, validate_banks, validate_inventory,
    validate_prerequisite, validate_summary,
)
from f32_products import OPERATIONS, cell_key, screen_mapping


def inventory():
    cells = []
    for product in PRODUCTS:
        for cell in per_product():
            shape = tuple(cell[name] for name in ("layout", "rows", "length", "population"))
            identity = hashlib.sha256(repr(shape).encode()).hexdigest()
            cells.append(dict(cell, product=product, operation=OPERATIONS[cell["entry"]],
                              banks=str(ROOT/"target"/identity), banks_sha256=identity))
    by_key = {cell_key(cell): cell for cell in cells}
    initial = [
        dict(by_key[cell_key(mapped)], original_screen_index=mapped["index"],
             old_operation=mapped["old_operation"], old_measurements_transferred=False)
        for mapped in screen_mapping()
    ]
    return dict(authority_sha256=MATRIX_SHA256, cells=cells, initial_screens=initial)


def summary(cell, stage):
    processes, rounds = {"preflight": (1, 2), "screen": (1, 5), "confidence": (10, 2)}[stage]
    comparable = cell["classification"] != "unmatched-overflow-diagnostic"
    return dict(operation=cell["operation"], mode=cell["mode"], against="native",
                features="default" if cell["product"] == PRODUCTS[0] else "simd,std",
                processes=processes, rounds=rounds, screen=stage == "screen",
                observe_only=stage == "preflight",
                process_pairs=[] if stage == "preflight" else [[1.0, 1.0]]*processes,
                comparable_domain=comparable, median_ratio=None if stage == "preflight" else 1.0,
                upper_95=1.0 if stage == "confidence" else None,
                qualified=stage == "confidence" and comparable,
                screen_supports_continuation=stage == "screen")


class InventoryAdmissionTests(unittest.TestCase):
    def setUp(self):
        self.inventory = inventory()

    def test_complete_approved_inventory_is_admitted(self):
        validate_inventory(self.inventory)

    def test_authority_label_cannot_hide_an_empty_or_missing_inventory(self):
        for cells in ([], self.inventory["cells"][:-1]):
            with self.subTest(count=len(cells)):
                self.inventory["cells"] = cells
                with self.assertRaisesRegex(ValueError, "omits"):
                    validate_inventory(self.inventory)

    def test_duplicate_or_reclassified_cells_are_rejected(self):
        duplicate = copy.deepcopy(self.inventory)
        duplicate["cells"].append(duplicate["cells"][0])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            validate_inventory(duplicate)
        next(c for c in self.inventory["cells"] if c["classification"] == "required")[
            "classification"] = "short-diagnostic"
        with self.assertRaisesRegex(ValueError, "metadata"):
            validate_inventory(self.inventory)

    def test_wrong_entry_operation_and_boolean_dimensions_are_rejected(self):
        changed = copy.deepcopy(self.inventory)
        changed["cells"][0]["operation"] = "ordered"
        with self.assertRaisesRegex(ValueError, "public entry"):
            validate_inventory(changed)
        self.inventory["cells"][0]["rows"] = True
        with self.assertRaisesRegex(ValueError, "integers"):
            validate_inventory(self.inventory)

    def test_initial_order_and_bank_identity_cannot_change(self):
        changed = copy.deepcopy(self.inventory)
        changed["initial_screens"].reverse()
        with self.assertRaisesRegex(ValueError, "initial screen"):
            validate_inventory(changed)
        self.inventory["initial_screens"][0]["banks_sha256"] = "0"*64
        with self.assertRaisesRegex(ValueError, "initial screen"):
            validate_inventory(self.inventory)

    def test_all_products_must_use_the_same_logical_inputs(self):
        self.inventory["cells"][-1]["banks_sha256"] = "0"*64
        with self.assertRaisesRegex(ValueError, "inconsistent product inputs"):
            validate_inventory(self.inventory)


class StageEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.inventory = inventory()
        self.identities = {product: "worker-"+product for product in PRODUCTS[:2]}

    def prior(self, stage):
        return dict(stage=stage, status="completed", qualified=False,
                    worker_sha256=self.identities, inventory_sha256="inventory-pin",
                    results=[dict(cell=cell, exit_code=0, summary=summary(cell, stage))
                             for cell, _ in planned_cells(self.inventory, stage)])

    def check(self, prior, next_stage):
        validate_prerequisite(prior, self.inventory, next_stage,
                              self.identities, "inventory-pin")

    def test_complete_preflight_and_screen_prerequisites_are_admitted(self):
        self.check(self.prior("preflight"), "screen")
        self.check(self.prior("screen"), "confidence")

    def test_completed_label_cannot_hide_missing_or_reordered_results(self):
        for stage, next_stage in (("preflight", "screen"), ("screen", "confidence")):
            for change in ("empty", "missing", "reordered"):
                with self.subTest(stage=stage, change=change):
                    prior = self.prior(stage)
                    if change == "empty":
                        prior["results"] = []
                    elif change == "missing":
                        prior["results"].pop()
                    else:
                        prior["results"].reverse()
                    with self.assertRaises(ValueError):
                        self.check(prior, next_stage)

    def test_failed_or_unmatched_required_prerequisite_cannot_be_completed(self):
        for change in ("exit", "cost", "domain"):
            with self.subTest(change=change):
                prior = self.prior("screen")
                result = prior["results"][0]
                if change == "exit":
                    result["exit_code"] = 1
                elif change == "cost":
                    result["summary"].update(process_pairs=[[2.0, 1.0]],
                                             median_ratio=2.0, screen_supports_continuation=False)
                else:
                    result["summary"]["comparable_domain"] = False
                with self.assertRaises(ValueError):
                    self.check(prior, "confidence")

    def test_confidence_decision_is_recomputed_and_needs_ten_processes(self):
        cell = self.inventory["initial_screens"][0]
        good = summary(cell, "confidence")
        self.assertTrue(validate_summary(good, cell, "confidence"))
        missing = copy.deepcopy(good)
        missing["process_pairs"] = []
        with self.assertRaisesRegex(ValueError, "process coverage"):
            validate_summary(missing, cell, "confidence")
        forged = copy.deepcopy(good)
        forged.update(process_pairs=[[2.0, 1.0]]*10, median_ratio=2.0, upper_95=2.0)
        with self.assertRaisesRegex(ValueError, "decision disagrees"):
            validate_summary(forged, cell, "confidence")

    def test_different_workers_or_inventory_cannot_supply_a_prerequisite(self):
        for field in ("worker_sha256", "inventory_sha256"):
            prior = self.prior("preflight")
            prior[field] = "different"
            with self.assertRaises(ValueError):
                self.check(prior, "screen")

    def test_wrong_product_or_protocol_is_not_evidence(self):
        cell = self.inventory["initial_screens"][0]
        changed = summary(cell, "screen")
        changed["operation"] = "complex"
        with self.assertRaisesRegex(ValueError, "different product"):
            validate_summary(changed, cell, "screen")
        changed = summary(cell, "screen")
        changed["processes"] = True
        with self.assertRaisesRegex(ValueError, "invalid types"):
            validate_summary(changed, cell, "screen")
        x86 = dict(cell, product=PRODUCTS[2])
        with self.assertRaisesRegex(ValueError, "cannot attest"):
            validate_summary(summary(x86, "screen"), x86, "screen")

    def test_cli_cannot_qualify_an_empty_matrix_with_completed_prerequisite(self):
        with tempfile.TemporaryDirectory(dir=ROOT/"target") as directory:
            root = Path(directory)
            inventory_path = root/"inventory.json"
            inventory_path.write_text(json.dumps(dict(
                authority_sha256=MATRIX_SHA256, cells=[], initial_screens=[])))
            builds = []
            identities = {}
            for product in PRODUCTS[:2]:
                build = root/product
                build.mkdir()
                (build/"worker").write_bytes(b"not a native worker")
                builds.append(build)
                identities[product] = hashlib.sha256((build/"worker").read_bytes()).hexdigest()
            prior = root/"screen.json"
            prior.write_text(json.dumps(dict(
                stage="screen", status="completed", qualified=False, results=[],
                worker_sha256=identities,
                inventory_sha256=hashlib.sha256(inventory_path.read_bytes()).hexdigest())))
            out = root/"confidence"
            result = subprocess.run([
                sys.executable, str(ROOT/"scripts/bench_energy/f32_product_run.py"),
                "--inventory", str(inventory_path), "--build-default", str(builds[0]),
                "--build-simd", str(builds[1]), "--out", str(out),
                "--host-notes", str(root/"unused-host-notes.txt"),
                "--stage", "confidence", "--product", PRODUCTS[0],
                "--prerequisite", str(prior),
            ], capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("inventory omits approved matrix cells", result.stderr)
            self.assertFalse((out/"receipt.json").exists())


class FrozenBankTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory(dir=ROOT/"target")
        self.addCleanup(self.directory.cleanup)
        self.path = Path(self.directory.name)

    def bank(self, cell, header_rows=None):
        rows, n = cell["rows"], cell["length"]
        payload = b"F32BANK1"+struct.pack("<QQQ", rows if header_rows is None else header_rows,
                                        n, LAYOUTS[cell["layout"]])+bytes(128*rows*n)
        (self.path/"banks.bin").write_bytes(payload)
        digest = hashlib.sha256(payload).hexdigest()
        cell.update(banks=str(self.path), banks_sha256=digest)
        manifest = dict(rows=rows, n=n, layout=cell["layout"], population=cell["population"],
                        corpus_sha256=FROZEN_SHA, sha256=digest)
        (self.path/"banks.json").write_text(json.dumps(manifest))
        return manifest

    def test_frozen_bytes_and_shape_are_checked_before_measurement(self):
        cell = dict(rows=1, length=2, layout="pairs", population="ordinary")
        manifest = self.bank(cell)
        validate_banks(cell)
        (self.path/"banks.bin").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "bytes differ"):
            validate_banks(cell)
        self.bank(cell)
        manifest["n"] = 1
        (self.path/"banks.json").write_text(json.dumps(manifest))
        with self.assertRaisesRegex(ValueError, "shape/population"):
            validate_banks(cell)

    def test_binary_header_cannot_hide_less_work_even_with_self_consistent_hashes(self):
        cell = dict(rows=1, length=2, layout="pairs", population="ordinary")
        self.bank(cell, header_rows=0)
        with self.assertRaisesRegex(ValueError, "transport dimensions"):
            validate_banks(cell)

    def test_supplemental_provenance_must_match_the_selected_cell(self):
        cell = next(dict(c) for c in per_product() if c["length"] == 257)
        manifest = self.bank(cell)
        with self.assertRaisesRegex(ValueError, "provenance"):
            validate_banks(cell)
        manifest["input_derivation"] = dict(cell["input_derivation"])
        (self.path/"banks.json").write_text(json.dumps(manifest))
        validate_banks(cell)


if __name__ == "__main__":
    unittest.main()
