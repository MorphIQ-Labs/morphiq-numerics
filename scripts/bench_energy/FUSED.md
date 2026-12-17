# Fused complex vector diagnostics

This procedure compares the opt-in vector with the original fixed tree and
the same native reference on each host. It cannot qualify any product. The
original protocol, matrix and decision thresholds in
[F32-REPLAY.md](F32-REPLAY.md) remain independent. Keep the patched workers
out of the original screen and confidence runs.

## Inputs and selection

Use the pinned Python and Rust toolchains, the F32 frozen corpus, the
`f32_products.py` materialization and an admitted x86 single-thread OpenBLAS
runtime as described in F32-REPLAY. Use the same compiler, CPU affinity,
target flags, native library and host settings for the two builds. Each
product uses its own native backend. The reference is a self-dot of the
original interleaved storage, with original NaN restoration. No packing or
transposition is needed.

For each of the near and ordinary 256-pair banks, check independent throughput
and dependent latency separately. The exploratory criterion is a median
fused/original ratio at most 0.95 and fused/native at most 1.0 in each cell.
These thresholds measure whether the change merits consideration. Five
paired processes do not establish confidence or a consumer speed guarantee.
An independent longer run uses six times the calls per measurement. Keep
every run and evaluate each separately. Do not pool or substitute samples.

## Build isolated workers

Use clean disposable checkouts for the original and fused revisions. Set
`tools` to the absolute path of this directory containing the patches,
`runtime` to the admitted runtime manifest and `product` to the native
product name from `f32_native_build.py`. Run the following in each checkout,
setting `variant` to `original` or `fused`.

```sh
git apply "$tools/f32_fused_sweep.patch"
if test "$variant" = fused; then
    git apply "$tools/f32_fused_vector.patch"
fi
python3.15 scripts/bench_energy/f32_native_build.py \
    --product "$product" --reference-runtime "$runtime" \
    --implementation-revision "$(git rev-parse HEAD)" --out "target/$product"
```

The sweep patch applies the same timing layout to both workers. The vector
patch changes only the scalar vector adapter. Archive each build directory
with its source snapshot, native library hash, link and disassembly logs.
Keep the actual library revision and any additional patch with each result.
Use the patched controller in the fused checkout for the following commands.

## Accuracy and timing

Set `original` and `fused` to the two absolute build directories,
`inputs` to the materialized product input directory, `corpus` to the
frozen JSONL file and `cpu` to the chosen logical processor. Reserve a fresh
output directory for each invocation.

```sh
python3.15 scripts/bench_energy/fused_oracle.py \
    --corpus "$corpus" --build "$fused" --cpu "$cpu" --out target/fused-accuracy
python3.15 scripts/bench_energy/fused_measure.py \
    --original "$original" --fused "$fused" --inputs "$inputs" --cpu "$cpu" \
    --out target/fused-comparison
```

The oracle regenerates the 3,162 inputs and two boundary witnesses, checks
selected binary64 words against exact rational updates, and reports both
absolute errors where the reference and candidate are finite. Its records
separate the chosen graph from the certificate, including ordered fallback.
The worker sees eight vectors per call to observe. Padding a final partial
group repeats its last vector and contributes no extra observations.

Use `--check-only` on the second command to verify worker state and the two
bank hashes without timing. For timing, retain the console output, all logs,
samples and host metadata. Five fresh processes per variant alternate
variant and method order. Each interval uses 2,097,152 calls or 12,582,912
with `--long`. Throughput visits 256 stack positions at 16-byte spacing
with alternating order and whole bank cycles. Each chain stays uninterrupted
and the sign-bit address selector must match on all eight banks. Report the
median and range of process ratios. Timing excludes the oracle and includes
each public call, its dispatch, the output write and any ordered replay.

Use `git apply -R` on the vector patch in the fused checkout and on the
sweep patch in both checkouts after evidence has been saved. Verify the
checkouts are clean before removing them.
