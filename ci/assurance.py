"""Reuse a completed full CI run, never a cached build or another reuse decision."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

from prose_ci import changed_paths


LIBRARY = "crates/morphiq-numerics/Cargo.toml"
PUBLISHED = ("morphiq-numerics", "morphiq-numerics-arch")
WORKSPACE = (*PUBLISHED, "morphiq-numerics-digest", "morphiq-numerics-digest-embedded",
             "morphiq-numerics-reference")
LOCKS = {"Cargo.lock": WORKSPACE, "fuzz/Cargo.lock": PUBLISHED}
RELEASE_FILES = {"CHANGELOG.md", "Cargo.toml", LIBRARY, *LOCKS}


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def release_only(base, head, paths):
    """Only release-plz's synchronized version edits, not arbitrary manifest changes."""
    if set(paths) != RELEASE_FILES or git("diff", "--summary", base, head):
        return False

    def read(rev, path):
        return subprocess.check_output(["git", "show", f"{rev}:{path}"])

    before = {p: read(base, p) for p in RELEASE_FILES}
    after = {p: read(head, p) for p in RELEASE_FILES}
    old, new = (tomllib.loads(files["Cargo.toml"].decode())["workspace"]["package"]["version"]
                for files in (before, after))
    if not all(isinstance(v, str) and re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", v) for v in (old, new)):
        return False
    if tuple(map(int, old.split("."))) >= tuple(map(int, new.split("."))):
        return False

    # Reconstruct the only permitted bytes from the verified tree. In particular
    # never replace matching third-party versions, sources, checksums or features.
    edits = {
        "Cargo.toml": ['[workspace.package]\nversion = "{}"\n'],
        LIBRARY: ['morphiq-numerics-arch = {{ path = "../morphiq-numerics-arch", version = "{}" }}\n'],
    }
    for path, packages in LOCKS.items():
        edits[path] = [f'[[package]]\nname = "{name}"\nversion = "{{}}"\n' for name in packages]
    for path, templates in edits.items():
        expected = before[path]
        for template in templates:
            original = template.format(old).encode()
            if expected.count(original) != 1:
                return False
            expected = expected.replace(original, template.format(new).encode())
        if expected != after[path]:
            return False

    prefix, separator, released = before["CHANGELOG.md"].partition(b"## [Unreleased]\n\n")
    changelog = after["CHANGELOG.md"]
    if not (separator and released and changelog.startswith(prefix + separator) and changelog.endswith(released)):
        return False
    addition = changelog[len(prefix + separator):-len(released)]
    return addition.startswith(f"## [{new}](".encode()) and b"\n## " not in addition


def github(path):
    return json.loads(subprocess.check_output(
        ["gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/{path}"], timeout=15
    ))


def merged_pr(commit, parent):
    repo = os.environ["GITHUB_REPOSITORY"]
    matches = [pr for pr in github(f"commits/{commit}/pulls")
               if pr["merged_at"] and pr["merge_commit_sha"] == commit
               and pr["base"]["ref"] == "main" and pr["base"]["sha"] == parent
               and pr["head"]["repo"] and pr["head"]["repo"]["full_name"] == repo]
    return matches[0] if len(matches) == 1 else None


def receipt_name(number, attempt, commit):
    tree = git("rev-parse", f"{commit}^{{tree}}")
    return f"full-ci-{number}-{attempt}-{tree}"


def record(plan):
    """Called only after the aggregate has checked the plan and every receipt."""
    if not plan["families"] or sorted(plan["selected"]) != sorted(plan["families"]):
        return
    if git("rev-parse", "HEAD") != os.environ["GITHUB_SHA"]:
        raise ValueError("Formal checkout does not match the workflow commit")
    name = receipt_name(os.environ["CI_ORIGIN"], os.environ["GITHUB_RUN_ATTEMPT"], "HEAD")
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        print(f"receipt={name}", file=output)


def full_run(commit, pr=None):
    """Check GitHub's run and artifact metadata. Never download or execute PR output."""
    event = "pull_request" if pr else "push"
    sha, branch = (pr["head"]["sha"], pr["head"]["ref"]) if pr else (commit, "main")
    runs = github(f"actions/workflows/ci.yml/runs?event={event}&head_sha={sha}&per_page=1")
    if not runs["workflow_runs"]:
        return None
    run = runs["workflow_runs"][0]
    if (run["status"] != "completed" or run["conclusion"] != "success" or
            run["event"] != event or run["head_sha"] != sha or run["head_branch"] != branch or
            run["path"] != ".github/workflows/ci.yml" or
            run["head_repository"]["full_name"] != os.environ["GITHUB_REPOSITORY"]):
        return None

    # A PR's head_sha is NOT the merge tree tested by actions/checkout. The
    # aggregate records the actual checkout tree only after checking every family.
    name = receipt_name(pr["number"] if pr else "main", run["run_attempt"], commit)
    path = f"actions/runs/{run['id']}"
    evidence = github(f"{path}/artifacts?name={name}")
    if evidence["total_count"] != 1:
        return None
    artifact, = evidence["artifacts"]
    if artifact["expired"] is not False or artifact["name"] != name or artifact["workflow_run"]["id"] != run["id"]:
        return None

    # A successful workflow can contain skipped jobs. The only legitimate
    # skips in a full push are the PR title and secret checks.
    result = github(f"{path}/jobs?per_page=100")
    jobs = result["jobs"]
    if len(jobs) != result["total_count"]:
        return None
    # Require GitHub's record of the producing step too: a similarly named
    # artifact uploaded by another job is not a full aggregate.
    aggregates = [job for job in jobs if job["name"] == "formal (coq)"]
    if len(aggregates) != 1 or not any(
        step["name"] == "Record the fully audited checkout" and step["conclusion"] == "success"
        for step in aggregates[0]["steps"]
    ):
        return None
    for job in jobs:
        if not pr and job["conclusion"] == "skipped" and job["name"] in (
            "check / commit-convention", "check / secret-scan"
        ):
            continue
        if job["conclusion"] != "success" or job["run_attempt"] != run["run_attempt"]:
            return None
    return run["id"]


def evidence(event, base, head, branch):
    """Follow at most one release-only change back to a directly verified tree."""
    paths = changed_paths(base, head)
    if not paths or any(p.startswith(("ci/", ".github/workflows/")) for p in paths):
        return None
    if event == "push":
        if git("show", "-s", "--format=%P", head) != base:
            return None
        pr = merged_pr(head, base)
        if not pr:
            return None
        direct = full_run(head, pr)
        if direct:
            return direct
        branch = pr["head"]["ref"]
    if branch.startswith("release-plz-") and release_only(base, head, paths):
        # release-plz often opens its PR before the base push finishes. That
        # push may itself be reusing the feature PR, so look up the origin.
        pr = merged_pr(base, git("rev-parse", f"{base}^"))
        return (pr and full_run(base, pr)) or full_run(base)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    if args.record:
        record(json.loads(args.record.read_text()))
        return
    event, ref = os.environ["GITHUB_EVENT_NAME"], os.environ["GITHUB_REF"]
    branch = os.getenv("GITHUB_HEAD_REF", "")
    main_push = event == "push" and ref == "refs/heads/main"
    release_pr = (event == "pull_request" and os.getenv("GITHUB_BASE_REF") == "main"
                  and branch.startswith("release-plz-") and os.getenv("HEAD_REPO") == os.environ["GITHUB_REPOSITORY"])
    if not (main_push or release_pr):
        return
    try:
        run = evidence(event, os.environ["CI_BASE"], os.environ["GITHUB_SHA"], branch)
    except (subprocess.SubprocessError, OSError, ValueError, KeyError, TypeError) as error:
        print(f"Cannot establish CI evidence ({type(error).__name__}); running all checks")
        return
    if isinstance(run, int) and run > 0:
        url = f"{os.environ['GITHUB_SERVER_URL']}/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run}"
        print(f"Reusing full numerical assurance: {url}")
        with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
            print(f"run={run}", file=output)
        with Path(os.environ["GITHUB_STEP_SUMMARY"]).open("a") as summary:
            print(f"Numerical evidence: [verified full CI run {run}]({url}).", file=summary)
    else:
        print("No matching full evidence; running all checks")


if __name__ == "__main__":
    main()
