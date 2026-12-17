"""Untimed, exact check of the opt-in vector worker. Never admits a screen."""

import argparse
from collections import Counter, defaultdict
from contextlib import closing
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import struct

import f32_oracle as oracle
from f32_run import Worker


def selected(x, y, base, owner, certificate):
    """Use arbitrary-precision rational squares and one rounding per update."""
    n = len(x)
    if not 64 <= n <= 1024 or n % 32 or any(
        0 < abs(z) <= 2.0**-511 for z in x[:4]+y[:4]
    ):
        return base, certificate, "original"

    # Index the flattened input in component order. A nonfinite input or
    # intermediate forces a nonfinite root in this nonnegative graph.
    terms = [z for pair in zip(x, y, strict=True) for z in pair]
    roots = []
    for i in range(64):
        acc = 0.0
        for value in terms[i::64]:
            if not math.isfinite(value):
                return owner, False, "fused"
            acc = oracle.rounded(Fraction(acc) + Fraction(value)**2)
            if not math.isfinite(acc):
                return owner, False, "fused"
        roots.append(acc)
    while len(roots) > 1:
        roots = [oracle.add(a, b) for a, b in zip(roots[::2], roots[1::2], strict=True)]
    if not math.isfinite(roots[0]):
        return owner, False, "fused"
    return roots[0], True, "fused"


def evaluate(row, actual, native, backend):
    x = [oracle.value(word) for word in row["x"]]
    y = [oracle.value(word) for word in row["y"]]
    n = row["n"]
    assert len(x) == len(y) == n
    _, owners, flags, original, targets, _ = oracle.model(x, y)
    result, certified, graph = selected(x, y, original["C"], owners["C"], flags["C"])
    assert actual["bits"] == [oracle.bits(result)], (row["case"], actual, oracle.bits(result))
    assert actual["selector"] == native["selector"]
    ref = oracle.value(native["bits"][0])
    target = targets["C"]
    record = dict(case=row["case"], n=n, region=row["region"], graph=graph,
                  certified=certified, bits=oracle.bits(result), original=oracle.bits(original["C"]),
                  native=oracle.bits(ref), comparison="outside")
    if target is not None and math.isfinite(result):
        error = abs(Fraction(result)-target)
        budget = oracle.allowance(n, "C", target, certified)
        assert error <= budget, (row["case"], error, budget)
        record.update(error=oracle.encoded(error), budget=oracle.encoded(budget),
                      used=float(error/budget) if budget else 0)
        if math.isfinite(ref):
            ref_error = abs(Fraction(ref)-target)
            assert ref_error <= oracle.reference_budget("flat_C", n, target, backend)
            record.update(reference_error=oracle.encoded(ref_error),
                          comparison="native" if ref_error < error else
                          "candidate" if error < ref_error else "tie")
    elif math.isnan(result):
        assert oracle.bits(ref) == oracle.bits(result)
    return record


def check(corpus, build, out, cpu):
    if not __debug__:
        raise RuntimeError("assertions required")
    assert hashlib.sha256(corpus.read_bytes()).hexdigest() == oracle.FROZEN_SHA
    worker = (build/"worker").resolve()
    receipt = json.loads((build/"build.json").read_text())
    digest = hashlib.sha256(worker.read_bytes()).hexdigest()
    assert digest == receipt["binary_sha256"]
    out.mkdir(parents=True)
    # Include both certificate-boundary witnesses appended by the standard
    # preparation step, even though they exercise the delegated length.
    prepared = out/"inputs"
    oracle.prepare(corpus, prepared)
    groups = defaultdict(list)
    for line in (prepared/"cases.jsonl").read_text().splitlines():
        row = json.loads(line)
        groups[row["n"]].append(row)
    counts = Counter()
    with (out/"checks.jsonl").open("x") as log:
        for n, rows in groups.items():
            for start in range(0, len(rows), 8):
                batch = rows[start:start+8]
                bank = out/f"{n}-{start}.bin"
                with bank.open("xb") as data:
                    data.write(struct.pack("<8sQQQ", b"F32BANK1", 1, n, 1))
                    for row in batch + [batch[-1]]*(8-len(batch)):
                        for a, b in zip(row["x"], row["y"], strict=True):
                            data.write(struct.pack("<QQ", int(a, 16), int(b, 16)))
                with closing(Worker(worker, "complex-vector", bank, bank.with_suffix(".log"), cpu)) as w:
                    w.send("state")
                    state = w.line()
                    assert state["lanes"] == receipt["expected_lanes"]
                    assert state["backend"] == receipt["reference_core"]
                    assert state["threads"] == 1 and state["control"] == oracle.MXCSR_REQUIRED
                    actual = w.observe("candidate")
                    native = w.observe("native")
                for i, row in enumerate(batch):
                    record = evaluate(row, actual[i], native[i], state["backend"])
                    counts[record["comparison"]] += 1
                    print(json.dumps(record), file=log)
    assert sum(counts.values()) == json.loads((prepared/"manifest.json").read_text())["cases"]
    print(json.dumps(dict(worker=digest, counts=counts, qualification=False)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, required=True)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    args = parser.parse_args()
    check(args.corpus, args.build, args.out, args.cpu)
