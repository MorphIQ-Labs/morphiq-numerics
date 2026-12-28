# Native obstacle row comparison

Compare the same checked unpivoted factor before and after inlining the row
predicate. Measure sequential calls on a fixed right hand side with preallocated
output and workspace. Allocation, factorization, differential observations and
exact arithmetic run outside the timed interval. This measures a public solve,
without attempting to predict application throughput.

## Reproduce

Use Linux with CPU 2 reserved for the benchmark, GNU binutils, patch, taskset,
Python 3.11 or later and Rust 1.101.0 via rustup. Use a stable fixed clock
and offline SMT sibling on the i9-10920X. Verify the effective clock under
load. On Axion use a dedicated C4A standard 4 guest running Debian 12.
Keep the host snapshots, including unavailable sensors, clock and thermal
observations and any contention. The build uses release defaults on aarch64
and x86-64-v3 on the i9. Use an empty output directory on each host.

Run from the repository root with Bash. The tools revision pins the shared
pairing and summary scripts. If absent, fetch it with
`git fetch origin refs/pull/487/head`. Only the unpacked inputs under
`$work` are needed on the guest.

```bash
set -euo pipefail
base=2f0c0b3313205c81e172a97d3fc9235115cd0075
tools=875eea891937583bc48735218d90a838cfb95d9b
mkdir -p target
work=$(mktemp -d "$PWD/target/row.XXXXXXXX")
cp scripts/bench_obstacle_rows/{*.rs,*.py,native.sh} "$work/"
for tool in bench_tridiagonal_pairs summarize_tridiagonal_bench; do
    git show "$tools:scripts/$tool.py" > "$work/$tool.py"
done
git archive "$base" Cargo.toml Cargo.lock crates/{morphiq-numerics,morphiq-numerics-arch,digest,digest-embedded,reference/Cargo.toml,reference/src} | gzip -n > "$work/library.tar.gz"
git diff --abbrev=7 "$base" HEAD -- crates/morphiq-numerics/src/linalg/tridiagonal.rs > "$work/inline.patch"
echo "fbb906a0614f64d805842a682fdd47d6aef7ab03b07684081190230b7902a323  $work/inline.patch" | sha256sum -c -
cd "$work"
mkdir results
bash native.sh results
python3 residuals.py results > results/residuals.txt
(cd results && sha256sum -c manifest.sha256)
```

Inspect the disassembly and symbol sizes for the loop, helper and policy.
The old and new binaries must agree on the status, first refusal and all
output bits for the 3,072 deterministic probes and the 24 timing inputs.
Compare every `*.bits` file between hosts. The probe includes orders zero
through 401, extreme scales and nonfinite inputs. Differential agreement
alone does not establish the numerical contract.

The matrix has diagonal 4 and off-diagonals −1. The unit solution has
a free, half-contact or all-contact obstacle pattern. Contact rows reduce
the right hand side by one. A separate leading contact with zero right
hand side forces a refusal at index 1 and takes one policy iteration.
The plain solve is the control. Check the observed residuals using exact
binary rationals. Retain the raw files and every unsuccessful attempt.

## Decision

Require all six workloads at 3, 126, 401 and 1557 rows on both hosts.
Calibrate from 16 calls per side, warm up one ABBA quartet and retain 21
fresh-process quartets per cell. A is inline and B is original. Report the
median of paired time ratios and order statistics 6 and 16 (nominal 97.34%
coverage under independence). A relative interquartile range above 10% on
either side or absolute first-to-last drift above 5% on a plain solve
disqualifies that result. Check the control drift separately in the JSON.

Require an upper ratio below one for gains on each free, mixed and contact
sweep of at least 126 rows. Review any cell whose median increase exceeds
both 3% and 2 ns with a lower limit above one. Include tiny, refusal, policy
and control cells. No repeats to obtain a pass. A control within the screen
does not establish equivalence.
