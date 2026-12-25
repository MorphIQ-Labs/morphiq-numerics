"""Exercise publication selection against real Git history without uploading."""
import contextlib
import io
import os
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from scripts import check_publication as publication


class PublicationTests(unittest.TestCase):
    def setUp(self):
        root = self.enterContext(tempfile.TemporaryDirectory())
        self.enterContext(contextlib.chdir(root))
        self.enterContext(patch.dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_EDITOR="true"))
        git = publication.git
        git("init", "-q", "-b", "main")
        git("config", "user.name", "Release test")
        git("config", "user.email", "release@example.invalid")
        git("config", "commit.gpgsign", "false")
        with open("Cargo.toml", "w") as manifest:
            manifest.write('[workspace.package]\nversion = "1.2.3"\n')
        git("add", "Cargo.toml")
        git("commit", "-qm", "release")
        self.source = git("rev-parse", "HEAD")
        git("tag", "v1.2.3")
        git("commit", "--allow-empty", "-qm", "ordinary change")
        self.push = git("rev-parse", "HEAD")
        self.pull = dict(merged_at="2026-12-01", merge_commit_sha=self.source, base=dict(ref="main"),
                         head=dict(ref="release-plz-test", repo=dict(full_name=publication.REPO)))
        self.enterContext(patch.object(publication, "github", return_value=[self.pull]))
        self.ci = self.enterContext(patch.object(publication, "conclusion", return_value="success"))
        self.registry = self.enterContext(patch.object(publication, "published", return_value=False))

    def test_release_and_later_push_select_only_the_tagged_commit(self):
        for push in (self.source, self.push):
            self.assertEqual(publication.select_release(push, ""), ("v1.2.3", self.source))
        self.assertEqual(publication.select_release("", "1.2.3"), ("v1.2.3", self.source))

    def test_both_main_workflows_must_succeed_in_either_order(self):
        for waiting in ("ci", "release"):
            self.ci.side_effect = lambda workflow, sha: None if workflow == waiting else "success"
            self.assertIsNone(publication.select_release(self.source, ""))
        self.registry.assert_not_called()

    def test_dispatch_rejects_non_sha_inputs_and_version_overrides(self):
        for sha, version in [(self.push[:7], ""), ("HEAD", ""), (self.push + "&event=pull_request", ""),
                             ("--help", ""), (self.push, "1.2.3")]:
            with self.subTest(sha=sha, version=version), self.assertRaises(ValueError):
                publication.select_release(sha, version)
        self.ci.assert_not_called()
        self.registry.assert_not_called()

    def test_later_main_version_cannot_replace_the_dispatched_push_version(self):
        with open("Cargo.toml", "w") as manifest:
            manifest.write('[workspace.package]\nversion = "1.2.4"\n')
        publication.git("commit", "-qam", "next release")
        self.assertEqual(publication.select_release(self.push, ""), ("v1.2.3", self.source))
        self.assertCountEqual([call.args for call in self.ci.call_args_list],
                              [("ci", self.push), ("release", self.push), ("ci", self.source)])

    def test_later_green_push_cannot_qualify_failed_release(self):
        self.ci.side_effect = lambda workflow, sha: "failure" if sha == self.source else "success"
        with self.assertRaisesRegex(ValueError, "post-merge CI"):
            publication.select_release(self.push, "")

    def test_requires_a_merged_release_pr_for_the_exact_commit(self):
        self.pull["merge_commit_sha"] = self.push
        with self.assertRaisesRegex(ValueError, "release-plz"):
            publication.select_release(self.push, "")
        self.pull.update(merge_commit_sha=self.source, merged_at=None)
        with self.assertRaisesRegex(ValueError, "release-plz"):
            publication.select_release(self.source, "")

    def test_already_published_is_noop_partial_upload_stops(self):
        self.registry.return_value = True
        self.assertIsNone(publication.select_release(self.push, ""))
        for state in ((True, False), (False, True)):
            self.registry.side_effect = state
            with self.assertRaisesRegex(ValueError, "Partial publication"):
                publication.select_release(self.push, "")

    def test_rejects_missing_or_unmerged_tags_and_invalid_inputs(self):
        publication.git("tag", "v1.2.4", self.push)
        publication.git("switch", "-q", "--detach", self.source)
        for version in ("1.2.4", "2.0.0"):
            with self.assertRaises(subprocess.CalledProcessError):
                publication.select_release("", version)
        for version in ("0.0.1", "1.2.3^", "1.2.3\nsource=HEAD"):
            with self.assertRaises(ValueError):
                publication.select_release("", version)
        self.registry.assert_not_called()


class RegistryTests(unittest.TestCase):
    def test_yanked_versions_still_exist_and_invalid_index_fails_closed(self):
        crate = "morphiq-numerics"
        index = b'{"name":"morphiq-numerics","vers":"1.2.3","yanked":true}\n'
        with patch.object(publication, "urlopen", return_value=io.BytesIO(index)):
            self.assertTrue(publication.published(crate, "1.2.3"))
        for invalid in (b"", b"invalid", b'{"name":"other","vers":"1.2.3"}'):
            with patch.object(publication, "urlopen", return_value=io.BytesIO(invalid)):
                with self.assertRaises(ValueError):
                    publication.published(crate, "1.2.3")
