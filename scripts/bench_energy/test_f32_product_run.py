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
from unittest.mock import patch

import f32_product_run
from f32_native_build import PRODUCT_SPECS
from f32_banks import LAYOUTS
from f32_matrix import MATRIX_SHA256, PRODUCTS, per_product
from f32_oracle import FROZEN_SHA
from f32_product_run import (
    ROOT, planned_cells, validate_banks, validate_inventory,
    validate_prerequisite, validate_summary,
)
from f32_products import OPERATIONS, cell_key, initial_cost_gate, screen_mapping, stopping_policy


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
    return dict(authority_sha256=MATRIX_SHA256, stopping_policy=stopping_policy(),
                cells=cells, initial_screens=initial)


def summary(cell, stage):
    x86 = cell["product"] in PRODUCTS[2:]
    processes, rounds = {"preflight": (1, 2), "screen": (5, 1) if x86 else (1, 5),
                         "confidence": (10, 2)}[stage]
    comparable = cell["classification"] != "unmatched-overflow-diagnostic"
    return dict(operation=cell["operation"], mode=cell["mode"], against="native",
                features=PRODUCT_SPECS[cell["product"]]["features"],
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

    def test_missing_or_changed_stopping_policy_is_rejected(self):
        for policy in (None, dict(stopping_policy(), initial_nonblocking_screen_indices=[1, 19, 20])):
            changed = copy.deepcopy(self.inventory)
            changed["stopping_policy"] = policy
            with self.assertRaisesRegex(ValueError, "stopping policy"):
                validate_inventory(changed)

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
                    stopping_policy=stopping_policy(),
                    worker_sha256=self.identities, inventory_sha256="inventory-pin",
                    results=[dict(cell=cell, exit_code=0, summary=summary(cell, stage))
                             for cell, _ in planned_cells(self.inventory, stage)])

    def check(self, prior, next_stage):
        validate_prerequisite(prior, self.inventory, next_stage,
                              self.identities, "inventory-pin")

    def test_complete_preflight_and_screen_prerequisites_are_admitted(self):
        self.check(self.prior("preflight"), "screen")
        self.check(self.prior("screen"), "confidence")

    def test_only_original_unmatched_overflow_costs_are_nonblocking(self):
        prior = self.prior("screen")
        exempt = [result for result in prior["results"][:30]
                  if not initial_cost_gate(result["cell"])]
        self.assertEqual([r["cell"]["original_screen_index"] for r in exempt], [19, 20])
        for result in exempt:
            result["summary"].update(process_pairs=[[100.0, 1.0]], median_ratio=100.0,
                                     screen_supports_continuation=False)
            self.assertFalse(result["summary"]["qualified"])
            self.assertFalse(result["summary"]["comparable_domain"])
        self.check(prior, "confidence")

    def test_screen_completes_and_retains_slow_original_diagnostic_summaries(self):
        # Driver control-flow test only: no native worker or timing is launched.
        with tempfile.TemporaryDirectory(dir=ROOT/"target") as directory:
            root = Path(directory)
            inventory_path = root/"inventory.json"
            inventory_path.write_text(json.dumps(self.inventory))
            builds = []
            identities = {}
            for product in PRODUCTS[:2]:
                build = root/product
                build.mkdir()
                (build/"worker").write_bytes(b"unit-test worker identity")
                builds.append(build)
                identities[product] = hashlib.sha256((build/"worker").read_bytes()).hexdigest()
            prior = self.prior("preflight")
            prior.update(worker_sha256=identities,
                         inventory_sha256=hashlib.sha256(inventory_path.read_bytes()).hexdigest())
            prerequisite = root/"preflight.json"
            prerequisite.write_text(json.dumps(prior))
            planned = planned_cells(self.inventory, "screen")
            calls = []

            def observe(command, **kwargs):
                cell, _ = planned[len(calls)]
                record = summary(cell, "screen")
                if cell.get("original_screen_index") in (19, 20):
                    record.update(process_pairs=[[100.0, 1.0]], median_ratio=100.0,
                                  screen_supports_continuation=False)
                attempt = Path(command[command.index("--out")+1])
                attempt.mkdir()
                (attempt/"summary.json").write_text(json.dumps(record))
                calls.append(record)
                return subprocess.CompletedProcess(command, 0)

            out = root/"screen"
            argv = ["f32_product_run.py", "--inventory", str(inventory_path),
                    "--build-default", str(builds[0]), "--build-simd", str(builds[1]),
                    "--out", str(out), "--host-notes", str(root/"unused-host.txt"),
                    "--stage", "screen", "--prerequisite", str(prerequisite)]
            with patch.object(sys, "argv", argv), patch.object(f32_product_run, "validate_banks"), \
                    patch.object(f32_product_run.subprocess, "run", side_effect=observe), \
                    patch("builtins.print"):
                f32_product_run.main()
            receipt = json.loads((out/"receipt.json").read_text())
            self.assertEqual(receipt["status"], "completed")
            self.assertFalse(receipt["qualified"])
            self.assertEqual(receipt["stopping_policy"], stopping_policy())
            self.assertEqual(len(receipt["results"]), 514)
            for index in (18, 19):
                self.assertEqual(receipt["results"][index]["summary"], calls[index])
                self.assertEqual(receipt["results"][index]["summary"]["median_ratio"], 100.0)
                self.assertFalse(receipt["results"][index]["summary"]["qualified"])
                self.assertFalse(receipt["results"][index]["summary"]["screen_supports_continuation"])

    def test_nonblocking_diagnostics_still_reject_failed_protocol_or_wrong_results(self):
        for change in ("exit", "operation"):
            prior = self.prior("screen")
            result = prior["results"][18]
            if change == "exit":
                result["exit_code"] = 1
            else:
                result["summary"]["operation"] = "complex-vector"
            with self.assertRaises(ValueError):
                self.check(prior, "confidence")

    def test_matched_fallback_cost_and_required_domains_remain_gates(self):
        for change in ("cost", "domain"):
            prior = self.prior("screen")
            result = prior["results"][16]  # Original mixed-fallback D/E cell17.
            self.assertEqual(result["cell"]["classification"], "required")
            if change == "cost":
                result["summary"].update(process_pairs=[[2.0, 1.0]], median_ratio=2.0,
                                         screen_supports_continuation=False)
            else:
                result["summary"]["comparable_domain"] = False
            with self.assertRaises(ValueError):
                self.check(prior, "confidence")

    def test_old_stopping_policy_receipt_is_not_a_new_prerequisite(self):
        prior = self.prior("screen")
        del prior["stopping_policy"]
        with self.assertRaises(ValueError):
            self.check(prior, "confidence")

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

    def test_x86_screen_and_confidence_cover_exactly_one_product(self):
        x86 = PRODUCTS[2:]
        planned = planned_cells(self.inventory, "preflight", None, x86)
        self.assertEqual(len(planned), 130*len(x86))
        self.assertFalse(any(gate for _, gate in planned))
        for stage in ("screen", "confidence"):
            with self.assertRaisesRegex(ValueError, "exactly one x86 product"):
                planned_cells(self.inventory, stage, None, x86)
            with self.assertRaisesRegex(ValueError, "exactly one x86 product"):
                planned_cells(self.inventory, stage, PRODUCTS[2], x86)

    def test_x86_screen_starts_from_the_original_cells_of_its_build(self):
        for product, count in (("x86-v3-default-avx2", 16), ("x86-v4-default-avx512", 16),
                               ("x86-v3-simd-std-avx512", 14), ("x86-v3-simd-std-avx2", 14)):
            planned = planned_cells(self.inventory, "screen", product, (product,))
            cells = [c for c, _ in planned]
            self.assertEqual({c["product"] for c in cells}, {product})
            initial = [c for c in cells if "original_screen_index" in c]
            self.assertEqual(len(initial), count)
            self.assertEqual(cells[:count], initial)
            indices = [c["original_screen_index"] for c in initial]
            self.assertEqual(indices, sorted(indices))
            exempt = [c["original_screen_index"] for c, gate in planned if
                      "original_screen_index" in c and not gate]
            self.assertEqual(exempt, [19, 20] if count == 16 else [])
            # Every required cell once, every measurable diagnostic once.
            keys = [cell_key(c) for c in cells]
            self.assertEqual(len(keys), len(set(keys)))
            mine = [c for c in self.inventory["cells"] if c["product"] == product]
            self.assertEqual(sorted(keys), sorted(cell_key(c) for c in mine
                             if c["classification"] != "not-applicable-outputless-chain"))
            self.assertEqual(len(cells), 184+73)
            gated = [c for c, gate in planned if gate]
            self.assertTrue(all(c["classification"] == "required" for c in gated))
            self.assertEqual(sum(c["classification"] == "required" for c in gated), 184)
            confidence = planned_cells(self.inventory, "confidence", product, (product,))
            self.assertEqual(len(confidence), 184)
            self.assertTrue(all(gate and c["classification"] == "required" for c, gate in confidence))

    def test_x86_prerequisites_bind_the_product_worker_and_its_screen(self):
        product, x86 = "x86-v4-default-avx512", PRODUCTS[2:]
        workers = {p: "worker-"+p for p in x86}
        preflight = dict(stage="preflight", status="completed", qualified=False, products=list(x86),
                         stopping_policy=stopping_policy(), worker_sha256=workers,
                         inventory_sha256="inventory-pin",
                         results=[dict(cell=c, exit_code=0, summary=summary(c, "preflight"))
                                  for c, _ in planned_cells(self.inventory, "preflight", None, x86)])
        mine = {product: workers[product]}
        validate_prerequisite(preflight, self.inventory, "screen", mine, "inventory-pin", product)
        with self.assertRaisesRegex(ValueError, "other inputs/workers"):
            validate_prerequisite(preflight, self.inventory, "screen", {product: "other"},
                                  "inventory-pin", product)
        screen = dict(stage="screen", status="completed", qualified=False, product=product,
                      products=[product], x86_schedule=f32_product_run.x86_schedule(),
                      stopping_policy=stopping_policy(), worker_sha256=mine,
                      inventory_sha256="inventory-pin",
                      results=[dict(cell=c, exit_code=0, summary=summary(c, "screen"))
                               for c, _ in planned_cells(self.inventory, "screen", product, (product,))])
        validate_prerequisite(screen, self.inventory, "confidence", mine, "inventory-pin", product)
        failed = copy.deepcopy(screen)
        required = next(r for r in failed["results"] if r["cell"]["classification"] == "required")
        required["summary"].update(process_pairs=[[2.0, 1.0]]*5, median_ratio=2.0,
                                   screen_supports_continuation=False)
        with self.assertRaisesRegex(ValueError, "failed cost gate"):
            validate_prerequisite(failed, self.inventory, "confidence", mine, "inventory-pin", product)
        other = dict(screen, product="x86-v3-default-avx2")
        with self.assertRaisesRegex(ValueError, "other inputs/workers"):
            validate_prerequisite(other, self.inventory, "confidence", mine, "inventory-pin", product)
        superseded = dict(screen, x86_schedule=dict(screen["x86_schedule"],
                                                    id="x86-per-product-screen-v1"))
        with self.assertRaisesRegex(ValueError, "other inputs/workers"):
            validate_prerequisite(superseded, self.inventory, "confidence", mine,
                                  "inventory-pin", product)

    def test_x86_screen_decides_on_the_median_of_five_fresh_processes(self):
        product = "x86-v3-default-avx2"
        cell = next(c for c in self.inventory["cells"] if c["product"] == product
                    and c["classification"] == "required" and c["mode"] == "throughput")
        self.assertEqual(f32_product_run.X86_SCREEN, (5, 1))
        schedule = f32_product_run.x86_schedule()
        self.assertEqual(schedule["id"], "x86-per-product-screen-v2")
        self.assertEqual((schedule["screen"]["processes"],
                          schedule["screen"]["rounds_per_process"]), (5, 1))
        # Two slow processes do not reject a cell whose median process is faster.
        pairs = [[102.0, 100.0], [98.0, 100.0], [99.0, 100.0], [101.0, 100.0], [97.0, 100.0]]
        record = dict(summary(cell, "screen"), process_pairs=pairs, median_ratio=0.99)
        self.assertTrue(validate_summary(record, cell, "screen", (product,)))
        slow = [[a + 3.0, b] for a, b in pairs]
        record = dict(summary(cell, "screen"), process_pairs=slow, median_ratio=1.02,
                      screen_supports_continuation=False)
        self.assertFalse(validate_summary(record, cell, "screen", (product,)))
        # The superseded one-process, five-pair shape is not an x86 screen.
        legacy = dict(summary(cell, "screen"), processes=1, rounds=5,
                      process_pairs=[[1.0, 1.0]])
        with self.assertRaisesRegex(ValueError, "different product or protocol"):
            validate_summary(legacy, cell, "screen", (product,))
        # ARM screens keep their approved shape.
        arm = next(c for c in self.inventory["cells"] if c["product"] == PRODUCTS[0]
                   and c["classification"] == "required")
        self.assertEqual(summary(arm, "screen")["processes"], 1)
        self.assertTrue(validate_summary(summary(arm, "screen"), arm, "screen"))

    def test_x86_preflight_summary_uses_the_product_features(self):
        cells = {c["product"]: c for c in self.inventory["cells"]
                 if c["classification"] == "required" and c["mode"] == "throughput"}
        for product, features in (("x86-v4-default-avx512", "default"),
                                  ("x86-v3-simd-std-avx512", "simd,std")):
            cell = cells[product]
            record = dict(summary(cell, "preflight"), features=features)
            self.assertFalse(validate_summary(record, cell, "preflight", PRODUCTS[2:]))
            record["features"] = "simd,std" if features == "default" else "default"
            with self.assertRaisesRegex(ValueError, "different product"):
                validate_summary(record, cell, "preflight", PRODUCTS[2:])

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
