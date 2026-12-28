#!/bin/sh
# Pin the library and apply the reference-only worker to both scratch trees.
set -eu
cd "$(dirname "$0")/../.."
case "$(uname -m)/${1:-}" in
    x86_64/v3|x86_64/v4) RUSTFLAGS="-C target-cpu=x86-64-$1" ;;
    aarch64/arm|arm64/arm) RUSTFLAGS="" ;;
    *) echo "choose v3 or v4 on native x86-64, arm on native AArch64" >&2; exit 1 ;;
esac
unset CARGO_ENCODED_RUSTFLAGS
export RUSTFLAGS
mkdir "${2:?supply a new output directory}"
out=$(cd "$2" && pwd)
work=$(mktemp -d "$out/build.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
git archive 05487767081e03c13908ee90ce21b390409085eb Cargo.lock Cargo.toml crates > "$work/src.tar"
tar -xf "$work/src.tar" -C "$work"
cp -R crates/reference/src/bin/bench-batched.rs crates/reference/src/bin/bench-batched \
    "$work/crates/reference/src/bin/"
for mode in hardware nostd integer; do
    features=simd,std
    case "$mode" in
        nostd) features=simd ;;
        integer) patch -F 0 -d "$work" -p1 < scripts/bench_sqrt/integer.patch ;;
    esac
    cargo +1.101.0 build --release --locked --manifest-path "$work/Cargo.toml" \
        --target-dir "$work/target" -p morphiq-numerics-reference --features "$features" \
        --bin bench-batched
    cp "$work/target/release/bench-batched" "$out/$mode"
    "$out/$mode" --roots 0 > "$out/$mode.bits"
    cmp "$out/hardware.bits" "$out/$mode.bits"
done
