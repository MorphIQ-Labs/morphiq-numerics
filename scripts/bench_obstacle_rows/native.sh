#!/usr/bin/env bash
set -euo pipefail
out=$(realpath "$1")
mkdir lib
tar -xzf library.tar.gz -C lib
cpu=2
{ uname -a; lscpu; cat /etc/os-release; rustc +1.101.0 -vV; sha256sum -- library.tar.gz *.rs *.sh *.py inline.patch; } > "$out/host.txt"
flags=()
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS CARGO_TARGET_DIR CARGO_BUILD_TARGET
if [[ $(uname -m) == x86_64 ]]; then flags=(-C target-cpu=x86-64-v3); export RUSTFLAGS="-C target-cpu=x86-64-v3"; fi
export PYTHONDONTWRITEBYTECODE=1
for s in original inline; do
 if [[ $s == inline ]]; then (cd lib && patch -p1 < ../inline.patch); fi
 (cd lib && cargo +1.101.0 build --locked --release --lib -p morphiq-numerics -j 3)
 sha256sum lib/crates/morphiq-numerics/src/linalg/tridiagonal.rs >> "$out/sources.txt"
 arch=$(find lib/target/release/build/morphiq-numerics-arch -name out -type d -print -quit)
 for file in obstacle check; do
  bin="$out/$s"
  if [[ $file == check ]]; then bin="$out/check-$s"; fi
  rustc +1.101.0 --edition 2024 -C opt-level=3 "${flags[@]}" --extern morphiq_numerics=lib/target/release/libmorphiq_numerics.rlib -L "dependency=$arch" "$file.rs" -o "$bin"
 done
 "$out/check-$s" > "$out/$s.bits"
 objdump -Cd --no-show-raw-insn "$out/$s" |awk '/^[0-9a-f]+ </{found=($0 ~ /::(outside_bound|check_complementarity)>:/)} found{print}' > "$out/$s.asm"
 nm -CS "$out/$s" |grep -E '::(check_complementarity|outside_bound|solve_obstacle_policy_into|solve_obstacle_into)$' > "$out/$s.symbols"
done
cmp "$out/inline.bits" "$out/original.bits"
snapshot() {
 date -u
 uptime
 grep "^cpu$cpu " /proc/stat
 ps -eLo psr,comm | awk -v c="$cpu" '$1 == c'
 for f in /sys/devices/system/cpu/cpu2/cpufreq/scaling_{cur_freq,governor} /sys/devices/system/cpu/cpu2/thermal_throttle/*count /sys/class/thermal/thermal_zone*/temp; do
  if [[ -r $f ]]; then echo "$f $(cat "$f")"; else echo "unavailable $f"; fi
 done
}
snapshot > "$out/before"
taskset -c "$cpu" python3 compare.py "$out" > "$out/raw.csv"
snapshot > "$out/after"
python3 summarize_tridiagonal_bench.py "$out/raw.csv" > "$out/result.json"
(cd "$out" && sha256sum -- inline original *.bits > manifest.sha256)
