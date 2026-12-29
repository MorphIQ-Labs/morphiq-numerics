#!/usr/bin/env bash
set -euo pipefail
out=$(realpath "${1:?empty evidence directory}")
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
for side in original inline; do
    if [[ $side == inline ]]; then
        cp tridiagonal.rs "$source_file"
    fi
    (cd lib && cargo +1.101.0 build --locked --release --lib -p morphiq-numerics -j 3)
    sha256sum "$source_file" >> "$out/sources.txt"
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
        awk '/^[0-9a-f]+ </{found=($0 ~ /::(outside_bound|check_complementarity)>:/)} found{print}' \
        > "$out/$side.asm"
    nm -CS "$out/$side" |
        grep -E '::(check_complementarity|outside_bound|solve_obstacle_policy_into|solve_obstacle_into)$' \
        > "$out/$side.symbols"
done
cmp "$out/inline.bits" "$out/original.bits"
test "$(wc -l < "$out/inline.bits")" -eq 3072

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
taskset -c "$cpu" python3 compare.py "$out" > "$out/raw.csv"
snapshot > "$out/after"
python3 summarize_tridiagonal_bench.py "$out/raw.csv" > "$out/result.json"
(cd "$out" && sha256sum -- inline original *.bits sources.txt raw.csv result.json > manifest.sha256)
