import copy
import hashlib
from pathlib import Path
import tempfile
import unittest

from scripts.formal_results import aggregate, receipt, matrix, check_status, replay_evidence


class FormalResultsTests(unittest.TestCase):
    def setUp(self):
        self.plan = dict(selected=["a", "b"], base_entries=1, inputs=dict(binding="bind", public="pub", internal="int"),
                         families={name: dict(cache_key=name, kernel_entries=[name + ".ok"],
                                              certificates=[], base_audit=False, extractions=[])
                                   for name in ["a", "b", "c"]})
        self.results = [receipt(self.plan, name, 1, 0) for name in ["a", "b"]]

    def test_exact_successful_selected_set_passes(self):
        self.assertEqual(aggregate(self.plan, self.results)["kernel_entries"], 2)

    def test_missing_duplicate_and_extra_results_fail(self):
        for results in [[], self.results[:1], self.results + self.results[:1],
                        self.results + [receipt(self.plan, "c", 1, 0)]]:
            with self.subTest(results=results), self.assertRaises(ValueError):
                aggregate(self.plan, results)

    def test_stale_source_input_or_missing_check_fails(self):
        for field in ["cache_key", "inputs", "kernel_entries", "certificates", "base_audit", "base_entries", "extractions"]:
            results = copy.deepcopy(self.results)
            results[0][field] = "tampered"
            with self.subTest(field=field), self.assertRaises(ValueError):
                aggregate(self.plan, results)

    def test_empty_duplicate_and_unknown_selections_fail(self):
        for selected in [[], ["a", "a"], ["unknown"]]:
            plan = copy.deepcopy(self.plan); plan["selected"] = selected
            with self.subTest(selected=selected), self.assertRaises(ValueError):
                aggregate(plan, self.results)
            with self.subTest(selected=selected), self.assertRaises(ValueError):
                matrix(plan)

    def test_full_selection_runs_one_job_per_family(self):
        self.plan["selected"] = ["c", "b", "a"]
        jobs = matrix(self.plan)["include"]
        self.assertEqual([j["family"] for j in jobs], ["c", "b", "a"])
        self.assertEqual([j["cache"] for j in jobs], ["formal-family-c", "formal-family-b", "formal-family-a"])
        self.assertEqual({j["name"] for j in jobs}, {"a", "b", "c"})
        self.plan["families"]["c"]["cache_key"] = "changed"
        self.assertEqual([j["key"] for j in matrix(self.plan)["include"]], ["changed", "b", "a"])

    def test_proper_subset_runs_only_its_family_gates(self):
        jobs = matrix(self.plan)["include"]
        self.assertEqual([j["family"] for j in jobs], ["a", "b"])
        self.assertEqual([j["cache"] for j in jobs], ["formal-family-a", "formal-family-b"])
        self.assertEqual([j["key"] for j in jobs], ["a", "b"])

    def test_full_selection_requires_every_family_receipt_with_duplicate_entries_kept(self):
        self.plan["selected"] = list(self.plan["families"])
        unit = self.plan["families"]["c"]
        unit.update(kernel_entries=["c.ok", "c.ok"], certificates=["cert"],
                    base_audit=True, extractions=["public", "internal", "bvn"])
        results = [receipt(self.plan, name, len(u["kernel_entries"]), len(u["certificates"]))
                   for name, u in self.plan["families"].items()]
        self.assertEqual(aggregate(self.plan, results),
                         dict(execution="families", families=3, kernel_entries=4, certificates=1,
                              base_entries=1, extractions=3))
        for counts in [(1, 1), (2, 0), (3, 1), (2, 2)]:
            with self.subTest(counts=counts), self.assertRaises(ValueError):
                receipt(self.plan, "c", *counts)
        for results_ in [results[:2], results + results[:1]]:
            with self.subTest(results=len(results_)), self.assertRaises(ValueError):
                aggregate(self.plan, results_)

    def test_report_count_mismatch_refuses_receipt(self):
        with self.assertRaises(ValueError):
            receipt(self.plan, "a", 0, 0)
        with self.assertRaises(ValueError):
            receipt(self.plan, "a", 1, 1)

    def test_split_jobs_share_only_the_family_build_and_require_exact_shard_evidence(self):
        families = self.plan["families"]
        families["normal"] = dict(families["a"], kernel_entries=["a", "b", "a", "c", "d", "e", "a"],
                                  certificates=["cert1", "cert2"])
        families["internal-crosscheck"] = dict(families["b"], kernel_entries=[], extractions=["internal"])
        self.plan["internal_replay"] = [dict(cases=4, sha256="first"), dict(cases=4, sha256="second")]
        self.plan["selected"] = ["normal", "internal-crosscheck"]
        jobs = matrix(self.plan)["include"]
        self.assertEqual(len(jobs), 5)
        self.assertEqual(len({job["name"] for job in jobs}), 5)
        self.assertEqual(len({(job["cache"], job["key"]) for job in jobs}), 2)
        results = [receipt(self.plan, "normal", k, c, i)
                   for i, (k, c) in enumerate([(3, 1), (2, 1), (2, 0)], 1)]
        results.extend(receipt(self.plan, "internal-crosscheck", 0, 0, i, replay)
                       for i, replay in enumerate(self.plan["internal_replay"], 1))
        self.assertEqual(aggregate(self.plan, list(reversed(results))),
                         dict(execution="families", families=2, kernel_entries=7, certificates=2,
                              base_entries=0, extractions=1, internal_cases=8))
        for index in range(len(results)):
            with self.assertRaises(ValueError):
                aggregate(self.plan, results[:index] + results[index + 1:])
            with self.assertRaises(ValueError):
                aggregate(self.plan, results + [results[index]])
        for index, field, value in [(0, "kernel_entries", ["a", "a", "a"]), (1, "certificates", ["cert1"]),
                                    (3, "replay", self.plan["internal_replay"][1]), (4, "inputs", {}),
                                    (4, "shard", 0), (3, "cache_key", "stale")]:
            bad = copy.deepcopy(results)
            bad[index][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                aggregate(self.plan, bad)
        with self.assertRaises(ValueError):
            aggregate(self.plan, [receipt(self.plan, "normal", 7, 2)] + results[3:])
        for shard in (-1, 4):
            with self.assertRaises(ValueError):
                receipt(self.plan, "normal", 2, 0, shard)
        for replay in (None, self.plan["internal_replay"][1], dict(cases=3, sha256="first")):
            with self.assertRaises(ValueError):
                receipt(self.plan, "internal-crosscheck", 0, 0, 1, replay)

    def test_replay_evidence_requires_actual_bytes_and_one_successful_report(self):
        with tempfile.TemporaryDirectory() as directory:
            corpus, log = Path(directory, "corpus"), Path(directory, "log")
            corpus.write_bytes(b"x\ny\n")
            success = "internal crosscheck: 2 cases, 0 mismatches\n"
            log.write_text("compiling\n" + success)
            self.assertEqual(replay_evidence(corpus, log),
                             dict(cases=2, sha256=hashlib.sha256(b"x\ny\n").hexdigest()))
            for invalid in ("", success * 2, success.replace("0 mismatches", "1 mismatches"),
                            success.replace("2 cases", "0 cases")):
                log.write_text(invalid)
                with self.assertRaises(ValueError):
                    replay_evidence(corpus, log)

    def test_failed_cancelled_skipped_or_missing_required_job_fails(self):
        for value in ["failure", "cancelled", "skipped", ""]:
            for field in range(4):
                args = ["success", "success", "true", "success"]
                args[field] = value
                with self.subTest(value=value, field=field), self.assertRaises(ValueError):
                    check_status(*args)

    def test_only_explicit_unaffected_selection_allows_skipped_family_job(self):
        check_status("success", "success", "true", "success")
        check_status("success", "success", "false", "skipped")
        with self.assertRaises(ValueError):
            check_status("success", "skipped", "false", "skipped")


if __name__ == "__main__":
    unittest.main()
