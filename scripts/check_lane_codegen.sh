#!/usr/bin/env sh
# Fails when a lane kernel calls an AVX2 or AVX-512F operation out of line
# (docs/lanes.md §7). Each backend operation is a `#[target_feature]` helper
# that inlines only into code compiled with the backend's features, inside
# `Simd::vectorize`. Code outside that wrapper, such as an `#[inline(never)]`
# cold path, still returns the scalar bits, so no test sees it, but every lane
# operation becomes a call: before this check, `ln`'s and `ln_1p`'s fallbacks
# made about 200 such calls per chunk and ran 4-7x slower than SSE2 there.
#
#   scripts/check_lane_codegen.sh [BINARY]
#
# Without BINARY, builds the release library tests (every kernel on every x86
# backend) and disassembles them; test functions are not checked. The only
# calls allowed are the store and load at `lanes::cold` and the scalar-only
# prefix `ln::lanes::finish_ln_1p`, to enter and leave the vector wrapper.
# Fast CDF's AVX-512 completion is a frequent far-tail path: its boundary must
# not call those helpers, including in runtime-dispatched baseline-ISA builds.
# Require packed division for tridiagonal batches and packed multiplication
# for obstacle rows at both widths, without fused operations. Scalar-only
# dispatch would satisfy the numerical tests.
# Bounded exp's AVX-512 kernels must contain a hardware gather, which the
# backend selects on Intel processors without the GDS microcode mitigation:
# assembling scalar loads occupied the 512-bit arithmetic ports and made them
# 1.4-1.8x slower on Granite Rapids. They keep scalar-load forms for mitigated
# Intel models and AMD, where the gather is slower (docs/arch.md). The fast
# AVX-512 CDF and log-CDF lanes inline that lookup, so they may gather too. No
# other function may: the compiler merges ordinary per-lane table reads into
# gathers nobody chose, which `read_lane` prevents. A build for x86-64-v4 forms
# them where the baseline build does not, so without BINARY that build is
# checked too, for gathers only. `fast::random::bulk_pairs` is exempt: it is a
# scalar loop the compiler vectorizes itself, not a lane kernel. Test-only code
# (`tests`, `internal_crosscheck`) is exempt.
# Exit 1 on a violation, 2 when the check cannot run or the
# binary has no AVX2 or AVX-512F kernels to check. x86-64 only; needs objdump.
set -eu
cd "$(dirname "$0")/.."
command -v objdump >/dev/null || { echo "objdump is required" >&2; exit 2; }
test_binary() {
    cargo test --locked --release -p morphiq-numerics --features simd,std --lib --no-run \
        --message-format=json 2>/dev/null | python3 -I -c '
import json, sys
for line in sys.stdin:
    m = json.loads(line)
    if m.get("reason") == "compiler-artifact" and m.get("executable") and m["target"]["name"] == "morphiq_numerics":
        print(m["executable"])'
}
# Prints each hardware gather outside the kernels allowed one; fails on any.
check_gathers() {
    objdump -d --no-show-raw-insn --demangle=rust "$1" | awk '
        /^[0-9a-f]+ <.*>:$/ {
            fn = $0; sub(/^[0-9a-f]+ </, "", fn); sub(/>:$/, "", fn)
            if (fn ~ /morphiq_numerics/) functions++
            next
        }
        /v(p)?gather/ {
            if (fn !~ /morphiq_numerics/ || fn ~ /::tests::|::internal_crosscheck::|fast::random::bulk_pairs/) next
            # The chosen gather is always the 512-bit one: in its owner, or in
            # a kernel that inlines it.
            if (/vgatherqpd/ && /%zmm/ && fn ~ /(helpers::avx512::gather_wrapped|exp::bounded::|fast::(lanes|normal|elementary)::)/) next
            bad[fn]++
        }
        END {
            if (!functions) { print "no library functions in the binary" > "/dev/stderr"; exit 2 }
            for (f in bad) { printf "%5d unrequested hardware gathers in %s\n", bad[f], f; n++ }
            if (n) exit 1
        }'
}
if [ $# -ge 1 ]; then
    binary=$1
else
    binary=$(test_binary)
fi
[ -f "$binary" ] || { echo "no test binary: '$binary'" >&2; exit 2; }
check_gathers "$binary"
if [ $# -eq 0 ]; then
    v4=$(RUSTFLAGS="-C target-cpu=x86-64-v4" CARGO_TARGET_DIR=target/lane-codegen-v4 test_binary)
    [ -f "$v4" ] || { echo "no x86-64-v4 test binary" >&2; exit 2; }
    check_gathers "$v4"
fi
objdump -d --no-show-raw-insn --demangle=rust "$binary" | awk '
    /^[0-9a-f]+ <.*>:$/ {
        fn = $0; sub(/^[0-9a-f]+ </, "", fn); sub(/>:$/, "", fn)
        if (fn ~ /^morphiq_numerics_arch::x86_64::avx2_run(::)?</) avx2++
        if (fn ~ /^morphiq_numerics_arch::x86_64::avx512_run(::)?</) avx512++
        if (fn ~ /exp::bounded::/ && fn ~ /avx2_run/) exp_avx2++
        if (fn ~ /exp::bounded::/ && fn ~ /avx512_run/) exp_avx512++
        next
    }
    /vdivpd/ && fn ~ /tridiagonal::lanes::Batch/ {
        if (fn ~ /avx2_run/ && /%ymm/) tri_avx2++
        if (fn ~ /avx512_run/ && /%zmm/) tri_avx512++
    }
    /vmulpd/ && fn ~ /tridiagonal::lanes::Interior/ {
        if (fn ~ /avx2_run/ && /%ymm/) rows_avx2++
        if (fn ~ /avx512_run/ && /%zmm/) rows_avx512++
    }
    /vf(m|nm)(add|sub)/ && fn ~ /tridiagonal::lanes::(Batch|Interior)/ {
        printf "fused operation in %s\n", fn > "/dev/stderr"
        fused++
    }
    /v(p)?gather/ && fn ~ /exp::bounded::/ && fn ~ /avx512_run/ { exp_avx512_gather++; next }
    /call.*helpers::(avx2|avx512)::/ {
        if (fn ~ /::tests::/) next
        if (fn ~ /^morphiq_numerics::lanes::cold(::)?</ && fn ~ /fast::lanes::FinishCdf/ && /helpers::avx512::(load|store)>/) {
            printf "out-of-line AVX-512 conversion in frequent CDF boundary: %s\n", fn > "/dev/stderr"
            bad[fn]++
            next
        }
        if (fn ~ /^morphiq_numerics::(lanes::cold|ln::lanes::finish_ln_1p)(::)?</ && /helpers::(avx2|avx512)::(load|store)>/) next
        bad[fn]++
    }
    END {
        if (!avx2 || !avx512) { print "no AVX2 or AVX-512F kernels in the binary" > "/dev/stderr"; exit 2 }
        if (!exp_avx2 || !exp_avx512 || !exp_avx512_gather) {
            print "bounded exp requires an AVX-512 hardware gather" > "/dev/stderr"
            exit 1
        }
        if (!rows_avx2 || !rows_avx512) {
            print "obstacle rows require AVX2/AVX-512 packed multiplication" > "/dev/stderr"
            exit 1
        }
        if (!tri_avx2 || !tri_avx512 || fused) {
            print "tridiagonal lanes require AVX2/AVX-512 packed division without FMA" > "/dev/stderr"
            exit 1
        }
        n = 0
        for (f in bad) { printf "%5d out-of-line lane operations in %s\n", bad[f], f; n++ }
        if (n) exit 1
        printf "lane codegen: %d AVX2 and %d AVX-512F kernels, no out-of-line lane operations\n", avx2, avx512
    }'
