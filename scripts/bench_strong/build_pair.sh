#!/usr/bin/env bash
# Link the same worker with two committed library trees, using native defaults.
set -euo pipefail
cd "$(dirname "$0")/../.."
base=$(git rev-parse --verify "${1:?supply baseline revision}^{commit}")
candidate=$(git rev-parse --verify HEAD)
[[ "$base" != "$candidate" ]] || { echo "identical revisions" >&2; exit 1; }
mkdir "${2:?supply new output directory}"
out=$(cd "$2" && pwd)
work=$(mktemp -d "$out/src.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
unset CARGO_ENCODED_RUSTFLAGS
export RUSTFLAGS=""
rustc -vV > "$out/compiler.txt"
args=()
for mode in before after; do
    rev=$base
    if [[ "$mode" == after ]]; then rev=$candidate; fi
    echo "$mode $rev" >> "$out/revisions.txt"
    mkdir "$work/$mode"
    git archive "$rev" Cargo.toml Cargo.lock crates | tar -xf - -C "$work/$mode"
    dir="$out/$mode"
    RUSTFLAGS="-C metadata=$mode" cargo build --locked --release \
        -p morphiq-numerics --features simd,std --target-dir "$dir" \
        --manifest-path "$work/$mode/Cargo.toml" --message-format=json > "$dir.jsonl"
    arch=$(python3 - "$dir.jsonl" <<'PY'
import json, sys
from pathlib import Path
with open(sys.argv[1]) as log:
    (path,) = [f for row in map(json.loads, log)
               if row.get("target", {}).get("name") == "morphiq_numerics_arch"
               for f in row["filenames"] if f.endswith(".rlib")]
print(Path(path).parent)
PY
)
    args+=(--extern "$mode=$dir/release/libmorphiq_numerics.rlib" -L "$arch")
done
for driver in elementary erfcx; do
    rustc --edition 2024 -O "${args[@]}" "scripts/bench_strong/paired_$driver.rs" -o "$out/$driver"
done
