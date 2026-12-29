#!/usr/bin/env bash
set -euo pipefail
out=$(realpath "${1:?empty evidence directory}")
candidate=${2:-inline}
features=()
case $candidate in
    inline) ;;
    interior) features=(--features simd,std) ;;
    *) echo "expected inline or interior" >&2; exit 1 ;;
esac
cpu=2
taskset -c "$cpu" true
mkdir lib
tar -xzf library.tar.gz -C lib
{
    uname -a
    lscpu
    cat /etc/os-release
    rustc +1.101.0 -vV
    sha256sum -- library.tar.gz *.rs *.sh *.py
} > "$out/host.txt"

flags=()
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS CARGO_TARGET_DIR CARGO_BUILD_TARGET
case $(uname -m) in
    x86_64)
        flags=(-C target-cpu=x86-64-v3)
        export RUSTFLAGS="${flags[*]}"
        ;;
    aarch64) ;;
    *) echo "Expected x86_64 or aarch64" >&2; exit 1 ;;
esac
export PYTHONDONTWRITEBYTECODE=1
source_file=lib/crates/morphiq-numerics/src/linalg/tridiagonal.rs
for side in original "$candidate"; do
    if [[ $side == "$candidate" ]]; then
        cp tridiagonal.rs "$source_file"
        if [[ $side == interior ]]; then
            cp lanes.rs "${source_file%.rs}/lanes.rs"
        fi
    fi
    (cd lib && cargo +1.101.0 build --locked --release --lib -p morphiq-numerics -j 3 "${features[@]}")
    sha256sum "$source_file" "${source_file%.rs}/lanes.rs" >> "$out/sources.txt"
    arch=$(find lib/target/release/build/morphiq-numerics-arch -name out -type d -print -quit)
    for file in obstacle check; do
        bin="$out/$side"
        if [[ $file == check ]]; then bin="$out/check-$side"; fi
        rustc +1.101.0 --edition 2024 -C opt-level=3 "${flags[@]}" \
            --extern morphiq_numerics=lib/target/release/libmorphiq_numerics.rlib \
            -L "dependency=$arch" "$file.rs" -o "$bin"
    done
    "$out/check-$side" > "$out/$side.bits"
    objdump -Cd --no-show-raw-insn "$out/$side" |
        awk '/^[0-9a-f]+ </{found=($0 ~ /tridiagonal.*(Interior|check_long_sweep|outside_bound|check_row|check_complementarity|solve_obstacle_into)/)} found{print}' \
        > "$out/$side.asm"
    nm -CS "$out/$side" |
        grep -E 'tridiagonal.*(Interior|check_long_sweep|check_row|check_complementarity|outside_bound|solve_obstacle_policy_into|solve_obstacle_into)' \
        > "$out/$side.symbols"
done
if [[ $candidate == interior ]]; then
    case $(uname -m) in
        x86_64) packed='vmulpd.*%(ymm|zmm)'; fused='vf(n?m)(add|sub)' ;;
        aarch64) packed='fmul[[:space:]]+v[0-9]+[.]2d'; fused='f(mla|mls|n?madd|n?msub)' ;;
    esac
    grep -Eq "$packed" "$out/$candidate.asm" || { echo 'missing packed row multiply' >&2; exit 1; }
    if grep -Eq "$fused" "$out/$candidate.asm"; then
        echo 'unexpected fused operation' >&2
        exit 1
    fi
fi
cmp "$out/$candidate.bits" "$out/original.bits"
test "$(wc -l < "$out/$candidate.bits")" -eq 3072

snapshot() {
    date -u
    uptime
    grep "^cpu$cpu " /proc/stat
    ps -eLo psr,comm | awk -v c="$cpu" '$1 == c'
    for f in /sys/devices/system/cpu/cpu"$cpu"/cpufreq/scaling_{cur_freq,governor} \
             /sys/devices/system/cpu/cpu"$cpu"/thermal_throttle/*count /sys/class/thermal/thermal_zone*/temp; do
        if [[ -r $f ]]; then echo "$f $(cat "$f")"; else echo "unavailable $f"; fi
    done
}
snapshot > "$out/before"
taskset -c "$cpu" python3 compare.py "$out" "$candidate" > "$out/raw.csv"
snapshot > "$out/after"
python3 summarize_tridiagonal_bench.py "$out/raw.csv" > "$out/result.json"
(cd "$out" && sha256sum -- "$candidate" original *.bits sources.txt raw.csv result.json > manifest.sha256)
