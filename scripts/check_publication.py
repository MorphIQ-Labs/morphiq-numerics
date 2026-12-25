"""Select an unpublished release from a main push or a manual retry. Never upload."""
import json
import os
import re
import subprocess
import tomllib
from urllib.request import Request, urlopen

from scripts.check_packages import CRATES

REPO = "MorphIQ-Labs/morphiq-numerics"


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def github(path):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/{path}"]))


def conclusion(workflow, sha):
    runs = github(f"actions/workflows/{workflow}.yml/runs?branch=main&event=push&head_sha={sha}&per_page=1")
    return runs["workflow_runs"][0]["conclusion"] if runs["workflow_runs"] else None


def published(crate, version):
    # The sparse index includes every version, even those that were yanked.
    request = Request(f"https://index.crates.io/{crate[:2]}/{crate[2:4]}/{crate}",
                      headers={"User-Agent": f"release-check (https://github.com/{REPO})"})
    with urlopen(request, timeout=30) as response:
        entries = [json.loads(line) for line in response]
    if not entries or any(entry["name"] != crate for entry in entries):
        raise ValueError(f"Unexpected crates.io index for {crate}")
    return any(entry["vers"] == version for entry in entries)


def select_release(push_sha, version):
    # Dispatch inputs are untrusted. Never pass a Git expression or a query
    # parameter in place of the original main push's full commit ID.
    if push_sha and (version or not re.fullmatch(r"[0-9a-f]{40}", push_sha)):
        raise ValueError("Expected a full main push SHA without a version override")
    # The dispatch checkout can be newer than the push that passed CI.
    revision = push_sha or "HEAD"
    if push_sha:
        git("merge-base", "--is-ancestor", push_sha, "HEAD")
        for workflow in ("ci", "release"):
            if conclusion(workflow, push_sha) != "success":
                print(f"Waiting for successful {workflow} on {push_sha}")
                return None
    if not version:
        manifest = tomllib.loads(git("show", f"{revision}:Cargo.toml"))
        version = manifest["workspace"]["package"]["version"]
    if not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", version) or version.startswith("0.0."):
        raise ValueError(f"Not a registry release version: {version!r}")

    tag = f"v{version}"
    source = git("rev-parse", "--verify", f"refs/tags/{tag}^{{commit}}")
    git("merge-base", "--is-ancestor", source, revision)
    existing = [crate for crate in CRATES if published(crate, version)]
    if len(existing) == len(CRATES):
        print(f"{tag} already published; nothing to do")
        return None
    if existing:
        raise ValueError(f"Partial publication of {tag}: found {existing}. Inspect crates.io before proceeding.")

    pulls = github(f"commits/{source}/pulls")
    if not any(pr["merged_at"] and pr["merge_commit_sha"] == source and pr["base"]["ref"] == "main"
               and pr["head"]["ref"].startswith("release-plz-") and pr["head"]["repo"]["full_name"] == REPO
               for pr in pulls):
        raise ValueError(f"{tag} is not a merged release-plz pull request on main")
    if source != push_sha and conclusion("ci", source) != "success":
        raise ValueError(f"No successful post-merge CI for {tag} at {source}")
    return tag, source


if __name__ == "__main__":
    release = select_release(os.environ["PUSH_SHA"], os.environ["VERSION"])
    if release:
        tag, source = release
        print(f"Selected {tag} at {source}")
        with open(os.environ["GITHUB_OUTPUT"], "a") as outputs:
            print(f"tag={tag}\nsource={source}", file=outputs)
