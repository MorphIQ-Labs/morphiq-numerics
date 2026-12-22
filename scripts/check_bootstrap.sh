#!/usr/bin/env bash
# Run from the v0.1.0 checkout with full history, tags and read access to Actions.
set -euo pipefail
cd "$(dirname "$0")/.."
source_sha=$(git rev-parse HEAD)
if [[ "$source_sha" != "$(git rev-parse --verify 'refs/tags/v0.1.0^{commit}')" ]]; then
    echo "Expected the release-plz v0.1.0 commit" >&2
    exit 1
fi
GITHUB_REF_TYPE=tag GITHUB_REF_NAME=v0.1.0 ./scripts/check_release_version.sh

# #90 accepted this inventory and its unchanged runtime. Requalify any change.
git diff --exit-code 591bcd5a217be381d3bf0fef3d24e9d80a54c344 HEAD -- \
    crates/morphiq-numerics/src crates/morphiq-numerics-arch/src \
    docs formal rust-toolchain.toml
result=$(gh run list --repo MorphIQ-Labs/morphiq-numerics --workflow ci.yml \
    --commit "$source_sha" --branch main --event push --limit 1 \
    --json conclusion --jq '.[0].conclusion')
if [[ "$result" != success ]]; then
    echo "No successful post-merge CI for $source_sha (result: $result)" >&2
    exit 1
fi
