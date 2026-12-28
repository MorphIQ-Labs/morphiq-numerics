#!/bin/sh
# From the output directory after all four --inverse-bits dumps.
set -eu
for mode in sse2 avx2 avx512 dispatch; do
    bin="$mode/release/bench-batched"
    set -- $(nm "$bin" | awk '/morphiq_numerics(4asin|5asinh|5atan2).*8accurate$/ {print $3}')
    test "$#" -eq 3
    {
        echo 'set pagination off'
        for symbol in "$@"; do
            echo "break $symbol"
            printf 'commands\nsilent\necho accurate\\n\ncontinue\nend\n'
        done
        echo 'run --inverse-bits'
    } > "$mode.gdb"
    DEBUGINFOD_URLS= gdb -nx -q -batch -x "$mode.gdb" "$bin" > "$mode.trace" 2>&1
    grep -q "exited normally" "$mode.trace"
    grep -E '^bank,|^[0-9a-f]{16},' "$mode.trace" | cmp - "$mode.bits"
    awk '/^bank,/{if (bank) print bank,count;bank=$0;count=0} /^accurate$/{count++} END{print bank,count}' "$mode.trace" > "$mode.paths"
    awk 'NR % 2 { count=$2; next } count != $2 { exit 1 } END { if (NR != 18) exit 1 }' "$mode.paths"
    cmp sse2.paths "$mode.paths"
done
