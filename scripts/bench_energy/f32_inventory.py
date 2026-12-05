"""Frozen bounded F32 screen inventory; prepare first, never retry a failed cell."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from f32_banks import prepare
from f32_oracle import ROOT
from f32_run import require_pinned_python


def inventory():
    configs = [
        ("default", "distance", "split", 1, 4096, "ordinary"),
        ("default", "complex", "split", 1, 4096, "ordinary"),
        ("default", "complex", "pairs", 1, 32, "ordinary"),
        ("simd", "distance", "split", 1, 4096, "ordinary"),
        ("simd", "complex", "split", 1, 4096, "ordinary"),
        ("simd", "complex", "split", 3, 33, "ordinary"),
        ("default", "complex", "column-major", 8, 32, "ordinary"),
        ("simd", "complex", "split", 1, 32, "nan-heavy"),
        ("default", "distance", "split", 1, 4096, "mixed-fallback"),
        ("default", "distance", "split", 1, 4096, "overflow-entry"),
        ("simd", "complex", "split", 1, 4096, "dynamic"),
        ("simd", "complex", "split", 1, 32, "underflow"),
        ("default", "distance", "split", 1, 1, "ordinary"),
        ("default", "complex", "split", 7, 32, "mixed-fallback"),
        ("simd", "complex", "split", 9, 32, "ordinary"),
    ]
    return [dict(index=2*i+j+1, build=b, operation=op, layout=layout,
                 rows=rows, length=n, population=pop, mode=mode)
            for i, (b, op, layout, rows, n, pop) in enumerate(configs)
            for j, mode in enumerate(["throughput", "chain"])]


def main():
    require_pinned_python()
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("command", choices=["prepare", "run"])
    p.add_argument("--study", type=Path, required=True)
    p.add_argument("--corpus", type=Path)
    p.add_argument("--implementation-revision", required=True)
    a = p.parse_args()
    study = a.study.resolve()
    if not study.is_relative_to(ROOT/"target"):
        p.error("study must be under target/")
    cells = inventory()
    if a.command == "prepare":
        if a.corpus is None:
            p.error("--corpus is required for preparation")
        for cell in cells:
            directory = study/f"banks-{(cell['index']-1)//2+1}"
            if cell["mode"] == "throughput":
                prepare(a.corpus, directory, cell["length"], cell["rows"], cell["layout"], cell["population"])
            cell["banks"] = str(directory)
            cell["banks_sha256"] = hashlib.sha256((directory/"banks.bin").read_bytes()).hexdigest()
        with (study/"screen-inventory.json").open("x") as f:
            json.dump(dict(revision=a.implementation_revision, cells=cells,
                sentinel_count=4, ordered_controls="two existing batch-complex column-major 8x32 throughput cells after candidate screens"), f, indent=2)
        return
    plan = json.loads((study/"screen-inventory.json").read_text())
    assert plan["revision"] == a.implementation_revision
    outcomes = []
    for cell in plan["cells"]:
        assert hashlib.sha256((Path(cell["banks"])/"banks.bin").read_bytes()).hexdigest() == cell["banks_sha256"]
        out = study/f"screen-{cell['index']:02}-{cell['operation']}-{cell['mode']}"
        command = [sys.executable, "scripts/bench_energy/f32_run.py",
            "--build", str(study/("native-"+cell["build"])), "--banks", cell["banks"],
            "--operation", cell["operation"], "--mode", cell["mode"],
            "--out", str(out), "--host-notes", str(study/"native-host.txt"), "--screen"]
        with (study/f"screen-{cell['index']:02}-driver.log").open("x") as log:
            result = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
        row = dict(cell=cell, command=command, exit_code=result.returncode)
        if result.returncode:
            row["decision"] = "stop-protocol-failure"
        else:
            summary = json.loads((out/"summary.json").read_text())
            assert summary["revision"] == a.implementation_revision and not summary["qualified"]
            row["summary"] = summary
            row["decision"] = "continue" if summary["screen_supports_continuation"] else "stop-cost-screen"
        outcomes.append(row)
        (study/"screen-decision.json").write_text(json.dumps(dict(
            revision=a.implementation_revision, outcomes=outcomes, qualified=False,
            remaining_cells="unestablished until reached"), indent=2)+"\n")
        print(cell["index"], cell["operation"], cell["mode"], row["decision"], flush=True)
        if row["decision"] != "continue":
            break


if __name__ == "__main__":
    main()
