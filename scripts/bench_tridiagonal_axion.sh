#!/usr/bin/env bash
# One native Debian ARM64 workload for the shared benchmark launcher.
# The launcher supplies a fresh VM, a source archive and an evidence directory.
set -euo pipefail
out=$(realpath "${1:?evidence directory}")
test "$(uname -m)" = aarch64
cpu=2
taskset -c "$cpu" true
work=$(mktemp -d "$HOME/tri.XXXXXXXX")
cd "$work"
sha256sum "${MORPHIQ_SOURCE_ARCHIVE:?}" > "$out/archive.sha256"
tar -xzf "$MORPHIQ_SOURCE_ARCHIVE"
sha256sum Cargo.lock crates/reference/src/bin/bench-tridiagonal.rs scripts/*tridiagonal* > "$out/sources.sha256"
sudo apt-get update -qq
sudo env DEBIAN_FRONTEND=noninteractive apt-get install -y -qq --no-install-recommends \
    build-essential curl ca-certificates python3 gfortran gdb valgrind linux-perf | tee "$out/apt.log" > /dev/null
curl --fail --silent --show-error --retry 3 https://sh.rustup.rs -o rustup.sh
sh rustup.sh -y --no-modify-path --profile minimal --default-toolchain 1.97.1
export PATH="$HOME/.cargo/bin:$PATH" PYTHONDONTWRITEBYTECODE=1
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
rustc +1.97.1 -vV | tee "$out/rustc.txt"
grep -qx 'host: aarch64-unknown-linux-gnu' "$out/rustc.txt"
python3 -m unittest discover -s scripts -p 'test_*tridiagonal*.py'
opts=(--release --locked -p morphiq-numerics-reference --bin bench-tridiagonal)
cargo +1.97.1 build "${opts[@]}"
cp target/release/bench-tridiagonal "$out/scalar"
cargo +1.97.1 build "${opts[@]}" --features simd,std
cp target/release/bench-tridiagonal "$out/native"
cargo +1.97.1 test "${opts[@]}" --features simd,std
sh scripts/build_tridiagonal_lapack.sh "$work/lapack"
cp lapack/{bench-lapack*,build.txt} "$out/"
(cd "$out" && sha256sum scalar native bench-lapack* > binaries.sha256)
objdump -Cd --no-show-raw-insn "$out/native" > "$out/native.asm"
grep -Ei 'fdiv[[:space:]]+v[0-9]+\.2d' "$out/native.asm" > "$out/packed-divides.txt"
snapshot() {
    date -u
    uptime
    grep "^cpu$cpu " /proc/stat
    ps -eLo psr,comm | awk -v cpu="$cpu" '$1 == cpu'
    for path in /sys/devices/system/cpu/cpu"$cpu"/cpufreq/scaling_{governor,cur_freq,min_freq,max_freq} \
        /sys/class/thermal/thermal_zone*/temp /sys/devices/system/cpu/cpu"$cpu"/thermal_throttle/*count; do
        if [[ -r "$path" ]]; then echo "$path $(cat "$path")"; else echo "$path unavailable"; fi
    done
}
{ uname -a; lscpu; cat /etc/os-release; taskset -c "$cpu" sh -c 'taskset -pc $$'; snapshot; } > "$out/host.txt"
timed() {
    local name=$1
    shift
    snapshot > "$out/$name.before"
    echo "$(date -u) $name"
    taskset -c "$cpu" "$@" > "$out/$name.csv" 2> "$out/$name.stderr"
    snapshot > "$out/$name.after"
    python3 scripts/summarize_tridiagonal_bench.py "$out/$name.csv" > "$out/$name.json"
}
unstable() {
    python3 - "$out/$1.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    rows = json.load(f)
for kind, order in sorted({(r["kind"], r["n"]) for r in rows if r["unstable"]}):
    print(kind, order)
PY
}
# Check guest contention between attempts. Keep the entire first pass.
check_host() {
    local name=$1
    snapshot > "$out/$name.check"
    sleep 5
    snapshot >> "$out/$name.check"
    awk -v cpu="cpu$cpu" '$1 == cpu {if (seen && $9 > stolen) exit 1; seen=1; stolen=$9}' "$out/$name.check"
}
matrix() {
    local name=$1
    shift
    timed "$name" "$@"
    unstable "$name" > "$out/$name.flagged"
    if [[ -s "$out/$name.flagged" ]] && check_host "$name"; then
        timed "$name-repeat" "$@"
    fi
}
sleep 10
for campaign in unpivoted reuse refusal sign; do
    cmd=(python3 scripts/bench_tridiagonal_domains.py "$out/native" "$campaign")
    timed "$campaign" "${cmd[@]}"
    unstable "$campaign" > "$out/$campaign.flagged"
    while read -r kind n; do
        if check_host "$kind-$n"; then
            timed "$kind-$n-repeat" "${cmd[@]}" --kind "$kind" --order "$n"
        fi
    done < "$out/$campaign.flagged"
done
matrix scalar "$out/scalar"
matrix batches "$out/native" --batches
matrix compositions "$out/scalar" --compositions
matrix lapack python3 scripts/bench_tridiagonal_lapack.py "$out/scalar" "$work/lapack/bench-lapack"
matrix interfaces python3 scripts/bench_tridiagonal_interfaces.py "$work/lapack"

# Instrumentation runs only after the uninstrumented matrix.
cd "$out"
# Each 3-row batch is solved twice (preflight and one measured invocation).
# Count the actual packed divisions in the release executable, outside timing.
python3 - <<'PY' > neon.log
from pathlib import Path
import re
import subprocess

asm = Path("native.asm").read_text()
# With a dynamic executable, starti can stop at the loader’s _start.
# Anchor both the file offsets and live addresses to the executable’s main.
start = int(re.search(r"^([a-f0-9]+) <main>:", asm, re.M)[1], 16)
pcs = re.findall(r"^\s*([a-f0-9]+):\s+fdiv\s+v\d+\.2d,", asm, re.M)
if not pcs:
    raise SystemExit("No NEON divides in disassembly")
for width in (1, 2, 3, 4, 7, 8, 9, 17, 64):
    commands = ["set pagination off", "set confirm off", "set debuginfod enabled off",
                "set disable-randomization off", f"start --sign-one 3 sign batch 1 {width}",
                "set $start = (unsigned long)&main", "set $hits = 0"]
    for pc in pcs:
        commands.extend([f"break *($start+{int(pc,16)-start})", "commands", "silent",
                         "set $hits = $hits + 1", "continue", "end"])
    commands.extend(["continue", 'printf "packed %d\\n", $hits', "quit"])
    script = Path(f"neon-{width}.gdb")
    script.write_text("\n".join(commands) + "\n")
    result = subprocess.run(["gdb", "-nx", "-batch", "-x", str(script), "./native"],
                            capture_output=True, text=True)
    script.with_suffix(".log").write_text(result.stdout + result.stderr)
    result.check_returncode()
    if "exited normally" not in result.stdout:
        raise SystemExit(f"probe did not exit normally at width {width}")
    hits = int(re.search(r"^packed (\d+)$", result.stdout, re.M)[1])
    print(width, hits, flush=True)
    if hits != 6 * (width // 2):
        raise SystemExit(f"unexpected packed divide count at width {width}")
PY
for calls in 1 1000; do
    for method in total solve; do
        valgrind --error-exitcode=4 --log-file="mem-$method-$calls.log" ./native \
            --unpivoted-one 401 unpivoted "$method" "$calls" 1
    done
done
for count in 1 8; do
    if sudo perf record -q -e cpu-clock:u -F 997 -o "profile-$count.data" -- \
        taskset -c "$cpu" ./native --unpivoted-one 4096 unpivoted total 15000 "$count"; then
        sudo perf report -i "profile-$count.data" --stdio --no-children | tee "profile-$count.txt" > /dev/null
        sudo rm "profile-$count.data"
    else
        echo "CPU-clock sampling unavailable for $count RHS" >> profile-unavailable.txt
    fi
done
sha256sum --check binaries.sha256
