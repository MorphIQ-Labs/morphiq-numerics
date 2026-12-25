# Contributing to morphiq-numerics

**[`AGENTS.md`](AGENTS.md) is the working contract for this repository**:
- the correct-rounding and target-independence contracts;
- the invariants and their enforcement;
- the assurance gates;
- the pull-request and release rules;
- the definition of done.

It applies to human and agent contributors alike. Read it and the
[provenance policy](docs/PROVENANCE.md) before your first change. Scope and
progress are tracked in the repository's
[milestones](https://github.com/MorphIQ-Labs/morphiq-numerics/milestones) and issues.

## Provenance comes first

Everything here must be distributable under MIT OR Apache-2.0 and live in
this repository. Code from another library is welcome under a compatible
license (MIT, BSD, ISC, Zlib, BSL-1.0; not Apache-2.0 alone): vendor it, keep its
notices, and record it in `THIRD_PARTY_NOTICES.md`. Copyleft (GPL, LGPL, MPL,
APSL) and unlicensed code can't come in.

If you consulted a copyleft or unlicensed implementation while working on a
function, say so in the pull request: which one, which version, and what you
read. See [PROVENANCE.md](docs/PROVENANCE.md).

If a language model assisted your change, its rules are in
[AI-assisted contributions](docs/PROVENANCE.md#ai-assisted-contributions): what
it may be given, and what the pull request discloses.

## Running the gates locally

```sh
cargo fmt --all -- --check
rustup target add aarch64-unknown-linux-gnu thumbv7em-none-eabihf
./scripts/check_clippy.sh
cargo test --workspace --all-features --locked
RUSTDOCFLAGS="-D warnings" cargo doc --workspace --all-features --no-deps --locked
rustup target add thumbv7em-none-eabihf
cargo build -p morphiq-numerics --locked --target thumbv7em-none-eabihf
cargo build -p morphiq-numerics --locked --target thumbv7em-none-eabihf --features simd
cargo install --locked cargo-audit --version "$(cat .cargo/audit-version)"
./scripts/check_advisories.sh
cargo install --locked cargo-deny --version "$(cat .cargo/deny-version)"
cargo deny --locked check licenses
cargo install --locked cargo-mutants --version "$(cat .cargo/mutants-version)"
python3 -m unittest scripts.test_numerical_mutations
python3 scripts/check_numerical_mutations.py target/numerical-mutations
./scripts/check_fuzz_licenses.sh
./scripts/install_fuzz.sh
./scripts/check_fuzz.sh 60
```

The [numerical mutation gate](scripts/mutations/README.md) runs on macOS and
Linux. Use a fresh output directory for each run so earlier receipts survive.

The [MPFR fuzzing guide](fuzz/README.md) describes the strong and fast elementary contracts,
seed corpus, scalar/SIMD campaigns and failure replay. MPFR remains in the
independent unpublished `fuzz/` workspace.

## Pull requests

- **Title:** a [conventional commit](https://www.conventionalcommits.org/),
  for example `feat(elementary): correctly rounded exp` or
  `fix(rng): xoshiro256++ long_jump constants`. It becomes the squash commit
  that release automation reads.
- **Description:** what changed and why, and the numerical impact (which
  results can change, and why the new ones are correct).
- **Numerical decisions:** link the derivation/evidence record using
  [the decision form](docs/numerical-decision-template.md). The PR template
  prompts for the evidence required by [AGENTS.md](AGENTS.md); prose-only
  changes can state that no numerical result or cost changes.
- **Issues:** close the ones it resolves with `Closes #N`.

Every CI job is a required check, and `main` accepts changes only through
squash-merged pull requests.

## Releases

Releases are automated by release-plz. After each merge it keeps a
`chore: release` pull request open with the version bump and the
`CHANGELOG.md` section written from the squash subjects; a maintainer merges
it like any other pull request once its checks pass, and that merge tags
`v{version}` and creates the GitHub release. Never push a tag, bump the
version or edit a released changelog section by hand. A tag always equals
the workspace version at its commit; `scripts/check_release_version.sh`
enforces it.

The independent `fuzz/` workspace has its own lockfile, which release-plz does
not update. After each version bump the release workflow refreshes it on the
release branch (`scripts/sync_release_fuzz_lock.sh`), committing through
GitHub's API so that GitHub signs the commit: `main` admits only verified
signatures. The required license check uses `--locked` and rejects a stale fuzz
lockfile. If the step fails, refresh it by hand with a signed commit, checking
that only the local library and arch package versions changed:

```sh
cargo update --manifest-path fuzz/Cargo.toml --workspace
./scripts/check_fuzz_licenses.sh
```

Releases before 0.1 are git tags only (`v0.0.N`). Starting with 0.1.0,
both crates use the same [registry release](#registry-publication) version.

## License

By contributing, you agree that your contributions are dual licensed under
MIT OR Apache-2.0, as described in the [README](README.md#license).

## Release package verification

From a clean committed checkout, run `python3 scripts/check_packages.py` with
the pinned toolchain. Use `--out target/package-check-2` for a subsequent run;
the output directory must be new. The command keeps its archives, build output
and verification receipt under that directory and never uploads a package.

Cargo packages the clean checkout with `cargo publish --registry crates-io
--locked --workspace --all-features --dry-run`. Only the library and its
architecture dependency may be publishable. Cargo's temporary registry resolves
the pair before the first upload. The check compares each archive's Git revision,
source files, licenses, notices and dependency metadata to the checkout and
checks README links. An external consumer uses only the unpacked archives,
with an offline patch for the packaged architecture dependency. It runs with
default, `std`, `simd` and combined features and builds dependency documentation
with warnings denied. The receipt records the source commit and SHA-256 of
each archive. Numerical and performance qualification remain separate.

### Registry publication

Release-plz owns the shared tag and GitHub release. Configure crates.io
[Trusted Publishing](https://crates.io/docs/trusted-publishing) on **both**
crates for `MorphIQ-Labs/morphiq-numerics`, workflow `publish.yml`, environment
`crates-io`. Restrict that GitHub environment to `main` with no required
deployment reviewers. Revoke the initial publication token and remove its
environment secret; the workflow uses only short-lived OIDC credentials.

1. Review numerical qualification and package checks before merging the
   release PR. **The owner's merge is the only approval.** Each successful `ci`
   or `release` run for a `main` push [dispatches](.github/workflows/dispatch-publication.yml)
   [publish.yml](.github/workflows/publish.yml) on `main` with the push SHA.
   Trusted Publishing accepts `workflow_dispatch`, not `workflow_run`. The
   dispatcher has no checkout or OIDC access. Only the publishing job can
   request an OIDC token.
   The publisher checks both workflows for that SHA before selecting its workspace
   version. If either is pending or both crates already exist at that version,
   it stops. A later push can pick up an unpublished version, but only the
   matching `vX.Y.Z` commit is packaged.
2. Verification requires that tag in the push's history, the merged release-plz
   PR and successful `main` push CI for the tagged commit. The verification
   job records the tagged archive hashes. They differ from the PR's hashes
   because Cargo records the squash commit in the archives.
3. The publishing job automatically reproduces the tagged receipt, obtains
   a temporary token and publishes the architecture dependency before the library.

If interrupted, inspect the registry first: an upload can succeed even when
Cargo times out waiting for the index. A partial publication stops the workflow
for owner investigation. If neither crate was uploaded, retry with
`gh workflow run publish.yml --ref main -f version=X.Y.Z` (omit `-f version=X.Y.Z`
for the current workspace version). The merged release PR, tag, post-merge CI
and package checks are still required.

## Reusing numerical evidence

`ci.yml` still runs for each PR and each push to `main`. Different main commits
do not queue behind one another. [The evidence check](ci/assurance.py) can
reuse numerical results in two cases:

1. A single squash commit on `main` has the **same Git tree** as its merged
   PR's tested checkout. The PR head SHA alone does not establish that.
2. A same-repository `release-plz-*` PR into `main` or its squash commit adds
   a changelog section and changes **only** the workspace version, the library's
   architecture dependency version and the corresponding local package versions
   in both lockfiles. CI checks the complete diff against the base tree. It
   looks for direct evidence from the base's merged PR or its `main` push, so
   release-plz does not need to wait for that push's CI to finish.

Only the formal aggregate for a full selection records a `full-ci-*` artifact
with the verified plan, keyed by PR number (or `main`), attempt and checkout
tree. A consumer checks GitHub's run, job and artifact metadata, not cached
binaries or downloaded PR code. The latest matching `ci.yml` run must have
succeeded, including the aggregate and receipt upload. Prose, partial and
reused runs cannot issue this evidence. Expired or missing evidence, API errors
and changed CI rules fall back to fresh checks.

On reuse, `check / repository-hygiene` links to the original run. Generator,
runtime, mutation, oracle, digest, SIMD, FMA, certificate and formal checks
report that coverage instead of repeating the work. Source bindings, package
verification, formatting, Clippy, minimum-version and no_std builds, dependency
audits and applicable PR and release checks still run. Publication still
requires green `main` CI for the tagged commit and reproduces the tagged
archive checksums. No CI skip directive or branch protection exception is used.

## Formal families

The full local gate remains `scripts/check_formal.sh` with the public corpus,
internal corpus and generated Gappa proof directory as its three arguments.
Run it in the pinned Coq image, with the pinned dependency archive as described
in `AGENTS.md`.

`--plan-only --plan-out target/formal-plan.json` writes the check ownership and
`coqdep` closures without building proofs or claiming a passing gate.
`--family bivariate --build target/formal-bivariate` builds only that family's
closure, audits its owned kernel/certificate entries and runs its extraction.
The complete source-binding and no-admission checks still run. Omit `--family`
to run the full gate. `--build-only` never establishes assurance by itself.

Families follow proof-source ownership. The base audit stays together in
`shared`. The public and internal extraction models remain composite units
(`crosscheck` and `internal-crosscheck`); their dependency closures include the
transcriptions they actually import. Bivariate owns its separate extraction.
The planner requires every kernel entry, certificate and extraction to have
one owner. No proof or axiom allowlist is weakened by selecting a family.

CI prepares identical corpora and generated proofs once. Each selected family
has its own compiled proof cache keyed by dependency content and pinned
controls. All restored builds are checked against the current sources and
toolchain; audits always rerun. Jobs in the same family restore the same
build, but only the first shard saves it.

Most families run in one job. The `normal` family distributes its kernel and
certificate audit entries round-robin across three runners, preserving repeated
entries. Both `internal-crosscheck` runners extract the same checker. Each
replays half the cases of each operation (up to rounding), excluding `bvn_`
lines owned by the bivariate checker. Workers within each runner likewise
divide cases by operation. For a local comparison, `--family NAME` still runs
the complete family. Add `--shard N --receipt FILE` to run one numbered part
(starting at 1); a single part does not establish family success.

Known proof/certificate changes select their owning and dependent families;
shared, toolchain, gate, removed or unclassified paths select all. Main pushes
requiring fresh formal work select all. The required `formal (coq)` aggregate checks prerequisite
outcomes and exactly one receipt per planned job, including source and
corpus identities. It compares the combined audit entries to the unsplit
plan and requires the planned case count and SHA-256 for each replay shard.
Missing, duplicate, stale, failed or skipped work cannot pass. Prose-only
handling retains the repository's narrow allowlist. The `formal-logs-*`
artifacts retain stage, assumption and replay worker timings, failures and
the audit container's peak memory where cgroup accounting exposes it.

For a reproducible cold/warm comparison, run `scripts/bench_formal.sh` in the
same pinned Coq image. Its five arguments are the dependency archive, public
corpus, internal corpus, generated Gappa proof directory and a new output
directory under `target/`. Add `--family NAME` to measure one family; omitting
it measures the full gate. It records the host, source/input hashes, separate
build and audit wall times, exit statuses and raw logs. The cold pass requires
an unused directory; the warm pass reuses its compiled proofs and repeats all
audits and extractions. Keep failed and interrupted attempts through review.
For a parallel CI matrix, report elapsed time from planning through aggregation
separately from the sum of runner times; summing parallel stage times does not
give the feedback latency.
