"""Paired 256-pair research measurements. Never produces a qualification receipt."""

import argparse
from contextlib import closing
from hashlib import sha256
import json
from pathlib import Path
from statistics import median
import struct

import f32_oracle as oracle
from f32_run import Worker, require_pinned_python
from fused_oracle import evaluate


BANKS = {
    "033-pairs-1x256-near": "6a0a3661e4ee3972e17907e8a3b2c94bfcbba20464121e54d28cd400e6b4ac8f",
    "034-pairs-1x256-ordinary": "f4dc1a490a4e92c9cce8af14e2bf1d3616d0eaea32591df3f7b3fde8ae67574c",
}


def build(path):
    details = json.loads((path/"build.json").read_text())
    assert sha256((path/"worker").read_bytes()).hexdigest() == details["binary_sha256"]
    return details


def expected(bank, digest, original, fused, backend):
    data = bank.read_bytes()
    assert sha256(data).hexdigest() == digest
    assert struct.unpack_from("<8sQQQ", data) == (b"F32BANK1", 1, 256, 1)
    assert len(data) == 32 + 8*4096
    for i, (base, candidate, native) in enumerate(zip(original[0], fused[0], fused[1], strict=True)):
        words = [f"{v:016x}" for v in struct.unpack_from("<512Q", data, 32+i*4096)]
        row = dict(case=i, n=256, region=bank.parent.name, x=words[::2], y=words[1::2])
        result = evaluate(row, candidate, native, backend)
        assert base["bits"] == [result["original"]]
        assert base["selector"] == candidate["selector"]
        assert original[1][i] == native
        yield result


def paired(args, bank, mode, out, metadata, observations):
    out.mkdir()
    count = 2048 * (6144 if args.long else 1024)
    with (out/"samples.jsonl").open("x") as log:
        for i in range(5):
            sample = dict(process=i, count=count, mode=mode)
            step = -1 if i % 2 else 1
            for label in ["original", "fused"][::step]:
                binary = (getattr(args, label)/"worker").resolve()
                with closing(Worker(binary, "complex-vector", bank, out/f"{i}-{label}.log", args.cpu)) as w:
                    w.send("state")
                    state = w.line()
                    assert state["backend"] == metadata["reference_core"]
                    assert state["lanes"] == metadata["expected_lanes"]
                    assert state["threads"] == 1 and state["control"] == oracle.MXCSR_REQUIRED
                    obs = [w.observe(method) for method in ("candidate", "native")]
                    assert obs == observations[label]
                    methods = ["candidate", "native"][::step]
                    if not args.check_only:
                        sample[label] = (w.sweep(methods, count) if mode == "throughput" else
                                         {m: w.measure(m, count, mode) for m in methods})
            print(json.dumps(sample), file=log, flush=True)
            yield sample


def run(args):
    require_pinned_python()
    if not __debug__ or not hasattr(Worker, "sweep"):
        raise RuntimeError("enable assertions and apply f32_fused_sweep.patch")
    original, fused = build(args.original), build(args.fused)
    for key in ("product", "reference_core", "target_cpu", "features", "expected_lanes", "rustc"):
        assert original[key] == fused[key]
    assert original["reference_runtime"]["sha256"] == fused["reference_runtime"]["sha256"]
    args.out.mkdir(parents=True)
    (args.out/"builds.json").write_text(json.dumps([original, fused]))
    for name, digest in BANKS.items():
        bank = args.inputs/"banks"/name/"banks.bin"
        observations = {}
        for label in ("original", "fused"):
            exe = (getattr(args, label)/"worker").resolve()
            with closing(Worker(exe, "complex-vector", bank, args.out/f"{name}-{label}.log", args.cpu)) as w:
                observations[label] = [w.observe(method) for method in ("candidate", "native")]
        checked = list(expected(bank, digest, observations["original"], observations["fused"],
                                fused["reference_core"]))
        (args.out/f"{name}.json").write_text(json.dumps(checked))
        for mode in ("throughput", "chain"):
            out = args.out/f"{name}-{mode}"
            runs = list(paired(args, bank, mode, out, fused, observations))
            if args.check_only:
                continue
            relative = [s["fused"]["candidate"]/s["original"]["candidate"] for s in runs]
            ratios = [s["fused"]["candidate"]/s["fused"]["native"] for s in runs]
            print(name, mode, "relative", median(relative), "native", median(ratios),
                  "range", min(ratios), max(ratios), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("original", "fused", "inputs", "out"):
        parser.add_argument("--"+flag, type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--long", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    run(parser.parse_args())
