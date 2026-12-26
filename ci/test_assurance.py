"""Run the reuse decision against real Git objects and simulated GitHub responses."""

import contextlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import assurance as ci


REPO = "test/numerics"


class AssuranceTests(unittest.TestCase):
    def setUp(self):
        directory = self.enterContext(tempfile.TemporaryDirectory())
        self.enterContext(contextlib.chdir(directory))
        self.enterContext(patch.dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_EDITOR="true",
                                     GITHUB_REPOSITORY=REPO, GITHUB_SERVER_URL="https://github.com",
                                     GITHUB_OUTPUT="output", GITHUB_STEP_SUMMARY="summary"))
        ci.git("init", "-q", "-b", "main")
        ci.git("config", "user.name", "CI fixture")
        ci.git("config", "user.email", "ci@example.invalid")
        ci.git("config", "commit.gpgsign", "false")
        Path("fuzz").mkdir()
        Path(ci.LIBRARY).parent.mkdir(parents=True)
        self.metadata("0.1.1")
        self.initial = self.commit("previous version")
        Path("lib.rs").write_text("pub fn feature() {}\n")
        self.feature = self.commit("feature")
        self.metadata("0.1.2")
        self.release = self.commit("release")
        self.pull = dict(number=42, merged_at="now", merge_commit_sha=self.feature,
                         base=dict(ref="main", sha=self.initial),
                         head=dict(ref="feature", sha="a" * 40, repo=dict(full_name=REPO)))
        release_pr = dict(number=43, merged_at="now", merge_commit_sha=self.release,
                          base=dict(ref="main", sha=self.feature),
                          head=dict(ref="release-plz-test", sha="b" * 40, repo=dict(full_name=REPO)))
        self.run = dict(id=9, event="pull_request", status="completed", conclusion="success",
                        head_sha="a" * 40, head_branch="feature", head_repository=dict(full_name=REPO),
                        path=".github/workflows/ci.yml", run_attempt=1)
        self.artifact = dict(name=ci.receipt_name(42, 1, self.feature), expired=False, workflow_run=dict(id=9))
        self.jobs = [
            dict(name="formal (coq)", conclusion="success", run_attempt=1,
                 steps=[dict(name="Record the fully audited checkout", conclusion="success")]),
            dict(name="test (macos-15)", conclusion="success", run_attempt=1),
        ]
        self.responses = {
            f"commits/{self.feature}/pulls": [self.pull],
            f"commits/{self.release}/pulls": [release_pr],
            f"actions/workflows/ci.yml/runs?event=pull_request&head_sha={'a' * 40}&per_page=1":
                dict(workflow_runs=[self.run]),
            f"actions/workflows/ci.yml/runs?event=pull_request&head_sha={'b' * 40}&per_page=1":
                dict(workflow_runs=[]),
            f"actions/workflows/ci.yml/runs?event=push&head_sha={self.feature}&per_page=1":
                dict(workflow_runs=[]),
            f"actions/runs/9/artifacts?name={self.artifact['name']}":
                dict(total_count=1, artifacts=[self.artifact]),
            "actions/runs/9/jobs?per_page=100": dict(total_count=2, jobs=self.jobs),
        }
        self.api = self.enterContext(patch.object(ci, "github", side_effect=self.responses.__getitem__))

    def metadata(self, version):
        Path("Cargo.toml").write_text(f'[workspace.package]\nversion = "{version}"\nedition = "2024"\n')
        Path(ci.LIBRARY).write_text('[dependencies]\nmorphiq-numerics-arch = { '
                                    f'path = "../morphiq-numerics-arch", version = "{version}" }}\n')
        for path, names in ci.LOCKS.items():
            Path(path).write_text('[[package]]\nname = "third-party"\nversion = "0.1.1"\n' + "".join(
                f'[[package]]\nname = "{name}"\nversion = "{version}"\n' for name in names
            ))
        section = f"## [{version}](url)\n\n" if version != "0.1.1" else ""
        Path("CHANGELOG.md").write_text(f"## [Unreleased]\n\n{section}## [0.1.1](url)\n")

    def commit(self, subject):
        ci.git("add", "-A")
        ci.git("commit", "-qm", subject)
        return ci.git("rev-parse", "HEAD")

    def test_squash_and_both_release_events_use_original_feature_run(self):
        self.assertEqual(ci.evidence("push", self.initial, self.feature, ""), 9)
        self.assertEqual(ci.evidence("pull_request", self.feature, self.release, "release-plz-test"), 9)
        self.assertEqual(ci.evidence("push", self.feature, self.release, ""), 9)
        self.assertIsNone(ci.evidence("push", self.initial, self.release, ""))
        self.assertIsNone(ci.evidence("pull_request", self.feature, self.release, "feature"))

    def test_only_local_release_pr_into_main_can_reuse_its_base(self):
        env = dict(GITHUB_EVENT_NAME="pull_request", GITHUB_REF="refs/pull/43/merge",
                   CI_BASE=self.feature, GITHUB_SHA=self.release, HEAD_REPO=REPO,
                   GITHUB_HEAD_REF="release-plz-test", GITHUB_BASE_REF="main")
        with patch.object(sys, "argv", ["assurance.py"]), patch.dict(os.environ, env):
            for override in [dict(HEAD_REPO="fork/numerics"), dict(GITHUB_BASE_REF="other"),
                             dict(GITHUB_HEAD_REF="feature")]:
                with patch.dict(os.environ, override):
                    ci.main()
            self.api.assert_not_called()
            ci.main()
            self.assertEqual(Path("output").read_text(), "run=9\n")

    def test_ci_rules_cannot_reuse_even_on_push(self):
        for path in ("ci/policy.py", ".github/workflows/ci.yml"):
            file = Path(path)
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text("new policy\n")
            before = ci.git("rev-parse", "HEAD")
            self.assertIsNone(ci.evidence("push", before, self.commit("change CI"), ""))
        self.api.assert_not_called()

    def test_release_can_use_full_push_if_feature_pr_did_not_run_every_family(self):
        self.responses[f"commits/{self.feature}/pulls"] = []
        self.run.update(event="push", head_sha=self.feature, head_branch="main")
        self.artifact["name"] = ci.receipt_name("main", 1, self.feature)
        self.responses[f"actions/runs/9/artifacts?name={self.artifact['name']}"] = dict(
            total_count=1, artifacts=[self.artifact])
        self.responses[f"actions/workflows/ci.yml/runs?event=push&head_sha={self.feature}&per_page=1"] = dict(
            workflow_runs=[self.run])
        self.assertEqual(ci.evidence("pull_request", self.feature, self.release, "release-plz-test"), 9)

    def test_only_synchronized_version_edits_and_a_new_changelog_section(self):
        def eligible(head):
            return ci.release_only(self.feature, head, ci.changed_paths(self.feature, head))

        self.assertTrue(eligible(self.release))
        for path in [*ci.RELEASE_FILES, "lib.rs", "unknown", "README.md", "rust-toolchain.toml",
                     "formal/binding.sha256", ".github/workflows/ci.yml"]:
            with self.subTest(path=path):
                file = Path(path)
                file.parent.mkdir(parents=True, exist_ok=True)
                original = file.read_bytes() if file.exists() else None
                file.write_bytes((original or b"") + b"\nextra = true\n")
                self.assertFalse(eligible(self.commit("mixed change")))
                if original is None:
                    file.unlink()
                else:
                    file.write_bytes(original)
        Path("Cargo.lock").write_text(Path("Cargo.lock").read_text().replace("0.1.1", "0.1.2"))
        self.assertFalse(eligible(self.commit("dependency changed")))
        self.metadata("0.1.2")
        Path("fuzz/Cargo.lock").write_text(Path("fuzz/Cargo.lock").read_text().replace("0.1.2", "0.1.3"))
        self.assertFalse(eligible(self.commit("inconsistent lock")))
        self.metadata("0.1.0")
        self.assertFalse(eligible(self.commit("downgrade")))
        self.metadata("0.1.2")
        ci.git("mv", "lib.rs", "README.md")
        self.assertFalse(eligible(self.commit("renamed input")))

    def test_wrong_origin_or_incomplete_evidence_does_not_qualify(self):
        for obj, field, value in [
            (self.pull, "merged_at", None), (self.pull, "merge_commit_sha", self.initial),
            (self.pull["base"], "sha", self.release), (self.pull["base"], "ref", "other"),
            (self.pull["head"]["repo"], "full_name", "fork/repo"),
            (self.run, "event", "workflow_dispatch"), (self.run, "head_sha", "c" * 40),
            (self.run, "path", ".github/workflows/other.yml"),
            (self.run["head_repository"], "full_name", "fork/repo"),
            (self.run, "status", "in_progress"), (self.run, "conclusion", "failure"),
            (self.artifact, "expired", True), (self.artifact["workflow_run"], "id", 10),
            (self.artifact, "name", ci.receipt_name(42, 1, self.release)),
            (self.artifact, "name", ci.receipt_name(42, 2, self.feature)),
            (self.jobs[0]["steps"][0], "conclusion", "skipped"),
            (self.jobs[0], "conclusion", "failure"), (self.jobs[1], "conclusion", "skipped"),
            (self.jobs[1], "run_attempt", 2), (self.jobs[1], "conclusion", "cancelled"),
            (self.responses["actions/runs/9/jobs?per_page=100"], "total_count", 101),
        ]:
            with self.subTest(field=field, value=value), patch.dict(obj, {field: value}):
                self.assertIsNone(ci.evidence("push", self.initial, self.feature, ""))

    def test_only_a_full_plan_on_the_checked_out_commit_records_a_receipt(self):
        env = dict(GITHUB_SHA=self.release, CI_ORIGIN="43", GITHUB_RUN_ATTEMPT="1")
        with patch.dict(os.environ, env):
            plan = dict(families={"normal": {}, "exp": {}}, selected=["normal"])
            ci.record(plan)
            self.assertFalse(Path("output").exists())
            plan["selected"].append("exp")
            with patch.dict(os.environ, GITHUB_SHA=self.feature), self.assertRaises(ValueError):
                ci.record(plan)
            ci.record(plan)
            self.assertEqual(Path("output").read_text().strip(),
                             f"receipt={ci.receipt_name(43, 1, self.release)}")

    def test_missing_data_or_api_errors_fall_back_and_operational_runs_never_reuse(self):
        env = dict(GITHUB_EVENT_NAME="push", GITHUB_REF="refs/heads/main",
                   CI_BASE=self.initial, GITHUB_SHA=self.feature)
        with patch.object(sys, "argv", ["assurance.py"]), patch.dict(os.environ, env):
            for event, ref in [("push", "refs/tags/v1"), ("schedule", "refs/heads/main")]:
                with patch.dict(os.environ, GITHUB_EVENT_NAME=event, GITHUB_REF=ref):
                    ci.main()
            self.api.assert_not_called()
            for error in [KeyError(), subprocess.TimeoutExpired("gh", 15), json.JSONDecodeError("bad", "", 0)]:
                self.api.side_effect = error
                ci.main()
                self.assertFalse(Path("output").exists())
            self.api.side_effect = self.responses.__getitem__
            ci.main()
            self.assertEqual(Path("output").read_text(), "run=9\n")
