# `morphiq-numerics-arch`: safe SIMD lanes

`crates/morphiq-numerics-arch` gives `morphiq-numerics` binary64 SIMD lanes
behind a safe API. It is the workspace's only crate with `unsafe` code: the
`core::arch` intrinsics are `unsafe` to call unless the caller proves the CPU
has the instructions, and this crate is where that proof is made, once per
backend. `morphiq-numerics` keeps `forbid(unsafe_code)` and depends on this
crate in every build. Its opt-in `simd` feature still selects vectorization of
the existing ordered APIs ([lanes.md](lanes.md)); fixed-group fast reductions
use safe lane dispatch independently of that selector.

The crate is `no_std`, has no dependencies and allocates nothing. Its `std`
feature turns on runtime CPU detection.

## API

A **backend** is a zero-sized token type implementing the sealed trait `Simd`.

| Backend | Target | Lanes | Fused multiply-add | Available when |
|---|---|---|---|---|
| `Scalar` | every target | 1 | no | always |
| `Neon` | aarch64 | 2 | yes (`FMLA`) | the target enables `neon` (every aarch64 target with an FPU) |
| `Sse2` | x86-64 | 2 | only where the build targets `fma` (`VFMADD`; `x86-64-v3` and later) | the target enables `sse2` (every hosted x86-64 target) |
| `Avx2` | x86-64 | 4 | yes (`VFMADD`, the FMA extension) | AVX2 and FMA are detected |
| `Avx512` | x86-64 | 8 | yes (`VFMADD`) | AVX-512F is detected |

**Detection.** With the `std` feature, `Avx2::try_new` and `Avx512::try_new`
ask `std::arch::is_x86_feature_detected!`, which checks the CPU's CPUID bits
and that the operating system saves the wider registers (`XGETBV`). Without
it, they return a token only when the target enables the features at compile
time (`-C target-feature`, `-C target-cpu`). Each caches its answer on the
first call, so later calls cost one relaxed load; concurrent first calls
compute the same answer. `Avx2::cached` and `Avx512::cached` return the token
only when an earlier `try_new` has found the features, and never detect, so a
short-call dispatcher can test them without a call on its path. `Neon` and
`Sse2` exist only on targets that enable them, so they need no detection. `dispatch` picks the
widest available backend: AVX-512F, AVX2, SSE2 on x86-64; NEON on aarch64;
`Scalar` elsewhere.

**Operations.** Each takes the token by value and acts on every lane as the
scalar operation it names: `add`, `sub`, `mul`, `div` (IEEE 754 binary64,
round-to-nearest-even), `abs` and `neg` (the sign bit), the ordered
comparisons `lt` and `le` (false on NaN), the lane masks' `and_m`, `or_m`,
`not_m`, `mask_bits`, `mask_from_bits` and `select`, the reinterpretations `to_bits` and
`to_float`, the 64-bit word operations `and_u`, `or_u`, `add_u` and `sub_u`
(wrapping), `shl_u` and `shr_u` (zero for a count of 64 or more), and `eq_u`, `splat` and `splat_bits`, and `load`, `load_bits` and `store` on
`[f64; LANES]` and `[u64; LANES]` arrays. `mul_add(a, b, c)` returns `a·b + c`
rounded once on a backend with a hardware fused multiply-add (`Simd::FMA`),
and `None` on one without; it is never emulated.

`pairwise_add(a,b)` returns the rounded adjacent sums of `a`, then those of
`b`; width one returns `a+b`. `horizontal_adjacent(v)` returns the balanced
adjacent tree, not a left fold or implementation-defined horizontal reduction.
Width one returns its lane unchanged. Arithmetic NaN payloads are unspecified;
numerical owners restore original payloads when their contracts require it.
NEON uses FADDP. SSE2 uses unpack and ADD (never SSE3 HADD); AVX2 reorders its
HADD pairs; AVX-512F uses even/odd permutations and ADD without requiring DQ.
All rounding edges are separate; these operations never fuse a multiply.

**Table and prefix memory operations.** `gather_wrapped(table, index)` requires
a nonempty power-of-two array and masks each lane's index inside the owner,
returning the selected `u64` word reinterpreted as binary64. Arbitrary input
indices, including all-ones words, are valid. SSE2 and AVX2 perform bounded
scalar loads and assemble the result into lanes. AVX-512 has three forms, which
return the same words, so the choice changes speed, never a result:
one hardware gather (`vgatherqpd`); eight loads whose indices are extracted
from the vector lanes; and eight loads whose indices are reloaded from four
16-byte stores. Extraction and assembly cost about twenty shuffle and extract
operations per vector on the ports that also execute 512-bit arithmetic: the
gather made bounded exp 1.4-1.8x faster on Granite Rapids, and Intel
processors take it. The exceptions are the AVX-512F models among the Linux
kernel's Gather Data Sampling entries (Skylake-SP/X and Cascade Lake, Ice
Lake, Tiger Lake, Rocket Lake), whose mitigation microcode made the gather
about 30% slower than loads for bounded exp on Cascade Lake; AMD, where the
gather costs about 5-15% on Turin; and other vendors. `Avx512::try_new`
chooses per process from CPUID. Where it chooses loads, a token extracts
indices, which has the lowest latency for one vector, and `batched()` turns it
into one that reloads them. Reloading moves the index transfer from the
shuffle port to the store and load ports: on Cascade Lake, bounded exp ran
about 16% faster than with extraction at four and eight vectors per call and
about 24% faster in bulk, but a single vector waits on the store-to-load round
trip, and its time varied by up to 1.8x with the process's stack position. `batched()` is the identity on
every other backend and on a gathering token. The code-generation gate
(`scripts/check_lane_codegen.sh`) requires the AVX-512 gather in bounded exp and
rejects one in any function that does not contain that lookup, in the default and
`x86-64-v4` builds.

`read_lane(&word)` reads one lane's table word. A kernel that fills a lane array
from ordinary table reads leaves the compiler free to merge them into a hardware
gather, whatever this crate chose for the processor. Every per-lane table read
outside `gather_wrapped`'s gather form therefore goes through `read_lane`, which
returns the same word through a volatile load on x86-64 and a plain one elsewhere.

`gather_pair_wrapped(table, index)` requires a power-of-two table of at least
two words. It masks each index by `N-2` and loads that even word and its
successor into separate vectors, preserving every bit. AVX-512 loads each pair
with one unaligned 128-bit load and transposes the pairs; other backends use
bounded scalar loads. For tables fitting 32-bit indices, AVX-512 narrows only
after masking, so no significant index bit is lost. On little-endian x86,
two adjacent 32-bit indices share each 64-bit transfer to scalar registers;
masking and shifting recover their original order. No hardware gather is used.

`load_partial` accepts at most `LANES` values and fills unused lanes with positive
zero. `store_partial` writes only the supplied output prefix. Both reject longer
slices before any intrinsic access. AVX2 and AVX-512 use masked memory
instructions (`VMASKMOVPD`, masked `VMOVUPD`), whose disabled lanes neither
read nor write memory; a full-width slice is a plain vector move. SSE2, NEON
and the scalar backend copy through fixed-size lane arrays. Empty prefixes are
valid.

**Running a kernel.** A generic kernel implements `WithSimd` and runs through
`Simd::vectorize` or `dispatch`. `vectorize` calls it inside a function
compiled with the backend's target features (`#[target_feature]`), so with the
kernel and the lane operations marked `#[inline(always)]`, each operation
inlines to one instruction or a short fixed sequence (SSE2's 64-bit
`eq_u` and `select`, which it lacks as single instructions).

## Safety argument

The crate has three kinds of `unsafe` operation. Each `unsafe` block holds
exactly one and states its justification in a `SAFETY:` comment; Clippy's
`undocumented_unsafe_blocks` and `multiple_unsafe_ops_per_block` deny any
other, and `unsafe_op_in_unsafe_fn` is denied. No public function is
`unsafe`.

1. **Calling a `#[target_feature]` function** from code compiled without
   those features: an instruction helper, or `vectorize`'s wrapper. The only
   precondition is that the CPU has the features. The proof is the token the
   calling method receives:
   - the token types have a private field, so outside the crate a token comes
     only from its constructor;
   - `Avx2::try_new` and `Avx512::try_new` return one only after detection
     (above), or when the target enables the features, which the target
     specification guarantees of every CPU that runs the binary; their caches
     record presence only from that detection, and `cached` returns a token
     only when the cache records presence;
   - `Neon::new` and `Sse2::new` exist only where the target enables the
     feature (`cfg(target_feature)`), which is the same guarantee;
   - `Simd` is sealed, so no other type can claim a backend's features.

   Each backend method calls one helper of the same name. The helpers
   (`neon.rs` `helpers`, `x86_64.rs` `helpers::{sse2, avx2, avx512}`) are
   compiled with the backend's features, so the intrinsics inside them are
   safe calls since Rust 1.87. A macro, `forward!`, writes the methods, so the
   argument is stated once per backend and cannot drift between methods.
2. **Unaligned loads and stores** (`vld1q_f64`, `_mm256_loadu_pd`, …): the
   pointer comes from an `[f64; LANES]` or `[u64; LANES]` array owned by the
   function, which is exactly the bytes the instruction reads or writes; the
   unaligned forms need only the element's alignment. For AVX-512 prefix
   operations the checked slice length determines the mask, so only elements
   belonging to the slice are accessed, including no accesses for an empty slice.
Single-word table gathers mask by `N-1` after checking the shape; the scalar
backends then use safe array indexing, and the AVX-512 gather's eight addresses,
scaled by eight bytes from the array base, are exactly elements of the live
array. Paired gathers similarly mask by `N-2`. The AVX-512 pair
load's pointer comes from a checked two-word slice, which supplies exactly the
16 bytes read; its temporary index store writes exactly eight `u32` words.
The backend token supplies the instruction-set precondition for both accesses.

There are no raw-pointer slices, transmutes or `static mut`.

**Masks.** Each backend's mask type (`NeonMask`, `Sse2Mask`, `Avx2Mask`,
`Avx512Mask`) is a newtype with a private field, constructed only by the
comparisons and mask operations. So every NEON, SSE2 and AVX2 mask lane is all
ones or all zeros, which `select` (bitwise on SSE2 and NEON, the sign bit on
AVX2) relies on for its meaning. That is a correctness property, not a safety
one: any bit pattern is a valid vector. `mask_from_bits` ignores bits above
the lane count. It constructs canonical vector lanes by comparison on NEON,
SSE2 and AVX2; AVX-512F uses the low eight bits directly as its native mask.

**The floating-point environment.** Every lane operation rounds to nearest,
ties to even, with subnormals kept: the default MXCSR on x86-64 and FPCR on
aarch64, which Rust assumes for scalar `f64` too and which this crate never
changes. A lane operation is then the scalar operation, bit for bit.

## What the proofs assume

The lane kernels are generic over the backend trait, and the Coq model of a
kernel (`formal/binary64/LaneModel.v`, one `formal/*/Lane*.v` per kernel) takes
the trait's operations lane by lane: `add` is `fadd` on each lane, `lt` is
the ordered comparison of each, and so on. That is true of the hardware by
the vendors' instruction semantics, which the proofs assume and do not check.
What they rely on, per operation and backend:

| Operation | SSE2 / AVX2 / AVX-512F | NEON |
| --- | --- | --- |
| `add`, `sub`, `mul`, `div` | `ADDPD`, `SUBPD`, `MULPD`, `DIVPD` (`VADDPD`…): binary64, round to nearest even under `MXCSR` default (RC = 00, DAZ = FTZ = 0) | `FADD`, `FSUB`, `FMUL`, `FDIV` under `FPCR` default (RMode = RN, FZ = 0) |
| `mul_add` | `VFMADD…PD`: one rounding of `a·b + c` | `FMLA` (`vfmaq_f64`): one rounding |
| `lt`, `le` | `CMPLTPD`, `CMPLEPD` / `VCMPPD` with `_CMP_LT_OQ`, `_CMP_LE_OQ`: true only if both operands are non-NaN and the relation holds | `FCMLT`, `FCMLE` (`vcltq_f64`, `vcleq_f64`): false if an operand is NaN |
| `abs`, `neg`, `select`, `and_u`, `or_u`, mask logic | `ANDNPD`/`XORPD`/`ANDPD`/`ORPD`, `PAND`/`POR`, `VBLENDVPD`, mask-register operations: bitwise | `FABS`, `FNEG`, `BSL`, `AND`, `ORR`, `MVN` |
| `add_u`, `sub_u`, `shl_u`, `shr_u` | `PADDQ`, `PSUBQ`, `PSLLQ`, `PSRLQ`: 64-bit modular, logical shifts | `ADD`, `SUB` (2D), `USHL` (a negative count shifts right, logically) |
| `eq_u` | `PCMPEQQ`; on SSE2 `PCMPEQD` with its shuffled partner, `AND` | `CMEQ` |
| `mask_bits` | `MOVMSKPD`, or the mask register | each lane's mask word read and masked to its bit |
| `load`, `store`, `load_partial`, `store_partial` | unaligned vector moves and masked forms: lane `i` is element `i` | `LD1`, `ST1`: lane `i` is element `i` |
| `gather_wrapped`, `gather_pair_wrapped` | indexed loads of the element the lane's masked index names | per-lane loads of the same element |

and that the default rounding mode and flush settings are never changed (the
crate never writes `MXCSR` or `FPCR`; a caller that does leaves the library's
results outside its contract, as for scalar `f64`). A NaN lane's payload is
whatever the instruction returns; no kernel reads it, and the proofs show
that a lane whose result is not decided in lanes is replaced by the scalar
function's result for its argument. The tests below check the same
equalities, instruction by instruction, on the hardware.

The compiler is assumed to preserve each operation as written: Rust does not
contract or reassociate `f64` operations, and the kernels use `mul_add` only
where their derivation specifies a fused operation (ADR 0002).

## Checked by

`crates/morphiq-numerics-arch/src/tests.rs`, on every backend the CPU has:
- every operation on every lane against the scalar operation it names, on the
  special values (signed zeros, subnormals, infinities, NaNs), every pairing of
  them, and 4,000 random encodings; NaN payloads are compared only for the
  bit operations;
- `mul_add(a, b, −RN(a·b))` against the exact product in integer arithmetic,
  on 20,000 operand pairs, wherever the backend has FMA;
- `mul_add` is `None` on `Scalar`, and on `Sse2` in builds without `fma`.

The `test` CI job runs them on x86-64 (SSE2, AVX2) and aarch64 (NEON) hosts,
and the `simd (avx512, sde)` job on AVX-512F under Intel's Software
Development Emulator ([lanes.md](lanes.md) §6).
