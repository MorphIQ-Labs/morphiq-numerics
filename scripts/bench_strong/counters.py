"""Collect per-process perf stat counters for the fixed-work scalar test."""
import argparse
import csv
import os
from pathlib import Path
import re
import subprocess

cases = []
for path, parts in [
    ("erfcx/pricing", "identity public sorted"),
    ("erfcx/table", "reduce eval public"),
    ("erfcx/asymptotic", "square eval public"),
    ("erfcx/reflection", "exp eval public"),
    ("ln/common", "reduce stage public"),
    ("ln/ratios", "reduce stage public"),
    ("exp/common", "reduce a b public"),
    ("expm1/common", "reduce stages public"),
]:
    cases.extend(f"{path}/{p}" for p in parts.split())

ports = {"erfcx/table/eval", "erfcx/asymptotic/eval",
         "erfcx/reflection/exp", "erfcx/reflection/eval"}
groups = [
    "cycles instructions branches branch-misses uops_retired.retire_slots",
    "cycles L1-dcache-loads L1-dcache-load-misses uops_executed.thread",
    *["cycles " + " ".join(f"uops_dispatched_port.port_{i}" for i in range(n, n+4))
      for n in (0, 4)],
]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("binary", type=Path)
parser.add_argument("cpu", type=int)
parser.add_argument("output", type=Path)
args = parser.parse_args()
dest = args.output
dest.mkdir()
with (dest / "events.csv").open("x") as f:
    out = csv.writer(f)
    out.writerow(("round", "case", "group", "timed_ns_per_value", "event", "count_per_value"))
    for r in range(5):
        for j in range(len(cases)):
            case = cases[(j + 7*r) % len(cases)]
            for i, group in enumerate(groups):
                if i >= 2 and case not in ports:
                    continue
                events = [e + ":u" for e in group.split()]
                run = subprocess.run([
                    "taskset", "-c", str(args.cpu), "perf", "stat", "--no-big-num", "-x", ";",
                    "-e", ",".join(events), "--", args.binary.resolve(strict=True), "scalar_stage_profile",
                    "--ignored", "--nocapture", "--test-threads=1",
                ], env=dict(os.environ, LC_ALL="C", MORPHIQ_STAGE=case, MORPHIQ_STAGE_PASSES="2048"),
                    text=True, capture_output=True)
                (dest / f"{r}-{case.replace('/', '-')}-{i}.log").write_text(run.stdout + run.stderr)
                run.check_returncode()
                if "test result: ok. 1 passed" not in run.stdout:
                    raise ValueError(run.stdout)
                passes, size, ns = map(int, re.search(
                    rf"stage,{case},(\d+),(\d+),(\d+)", run.stdout).groups())
                counts = {}
                for row in csv.reader(run.stderr.splitlines(), delimiter=";"):
                    if len(row) >= 5 and row[2] in events:
                        if float(row[4]) != 100. or row[2] in counts:
                            raise ValueError(row)
                        counts[row[2]] = int(row[0])
                if set(counts) != set(events):
                    raise ValueError(run.stderr)
                for event, count in counts.items():
                    out.writerow((r, case, i, ns/(size*passes), event, count/(size*(passes+8))))
                f.flush()
        print("round", r, "complete", flush=True)
