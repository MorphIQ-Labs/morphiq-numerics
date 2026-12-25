"""Build a local, pinned AS241 comparison without a distribution dependency."""
import argparse
import csv
import json
from collections import defaultdict
import os
from pathlib import Path
import platform
import shlex
import statistics
import subprocess

ROOT = Path(__file__).resolve().parents[2]
RISK = "0c4339547e5182baef723f5baeeb5095f5d9f23d"


def library(root, name, features):
    if subprocess.check_output(["git", "status", "--porcelain"], cwd=root):
        raise SystemExit(f"dirty checkout: {root}")
    args = ["cargo", "build", "--locked", "--release", "--lib", "-p", name,
            "--message-format=json", *features]
    records = subprocess.check_output(args, cwd=root, text=True)
    # rustc must locate transitive proc-macro dylibs as well as rlibs.
    # Use Cargo's actual artifact directories, not a guessed deps/ path.
    outputs = [Path(p) for r in map(json.loads, records.splitlines())
               if r["reason"] == "compiler-artifact" for p in r["filenames"]]
    crate = name.replace("-", "_")
    lib, = [p for p in outputs if p.name == f"lib{crate}.rlib"]
    return ["--extern", f"{crate}={lib}",
            *sorted({"-Ldependency="+str(p.parent) for p in outputs})]


def summarize(path):
    samples = defaultdict(list)
    with path.open() as file:
        for row in csv.DictReader(file):
            key = row["region"], row["n"], row["mode"], row["tier"]
            samples[key].append(float(row["ns_per_value"]))
    if len(samples) != 5*11*3 or not all(len(v) == 15 for v in samples.values()):
        raise ValueError("incomplete timing matrix")
    for key in samples:
        if key[3] != "fast":
            continue
        medians = {}
        widths = {}
        for tier in ("fast", "risk", "strong"):
            values = samples[key[:3]+(tier,)]
            q1, _, q3 = statistics.quantiles(values)
            medians[tier] = statistics.median(values)
            widths[tier] = (q3-q1)/medians[tier]
        verdict = "inconclusive" if max(widths["risk"], widths["fast"]) > .05 else (
            "miss" if medians["fast"] > medians["risk"] else "within")
        print(*key[:3], verdict, *(f"{k}={v:.3f}ns/{100*widths[k]:.1f}%" for k, v in medians.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("risk", type=Path)
    parser.add_argument("output", type=Path, help="new directory for binary and raw timings")
    args = parser.parse_args()
    output = args.output.resolve()
    if "CARGO_ENCODED_RUSTFLAGS" in os.environ:
        raise SystemExit("use RUSTFLAGS so rustc and Cargo have the same target flags")
    flags = shlex.split(os.environ.get("RUSTFLAGS", ""))
    if platform.machine() == "x86_64" and not any(
            f in ("target-cpu=x86-64-v3", "target-cpu=x86-64-v4") for f in flags):
        raise SystemExit("set RUSTFLAGS='-C target-cpu=x86-64-v3' or v4 on matching hardware")
    output.mkdir(parents=True)
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=args.risk, text=True).strip() != RISK:
        raise SystemExit(f"expected Risk {RISK}")
    build = ["rustc", "-O", "-C", "codegen-units=1", "--edition=2024", *flags,
             *library(ROOT, "morphiq-numerics", ["--all-features"]),
             *library(args.risk, "morphiq-risk", []),
             "-o", str(output/"compare"), "-"]
    runner = r'''
#[allow(dead_code)]
#[path="crates/reference/src/bin/bench-norm-inv.rs"]
mod bench;
use morphiq_numerics::{fast, normal};
use morphiq_risk::numerics::norm_inv;
fn main() {
    bench::measure(&[
        ("risk", norm_inv, |p,y| {
            for (&v, r) in p.iter().zip(y) { *r = norm_inv(v); }
        }),
        ("strong", normal::norm_inv, normal::norm_inv_slice),
        ("fast", fast::normal::norm_inv, fast::normal::norm_inv_slice),
    ]);
}
'''
    metadata = {
        "numerics": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "consumer": RISK,
        "rustc": subprocess.check_output(["rustc", "-Vv"], cwd=ROOT, text=True),
        "rustflags": flags,
        "platform": platform.platform(),
        "load": os.getloadavg(),
    }
    (output/"build.json").write_text(json.dumps(metadata, indent=2)+"\n")
    subprocess.run(build, input=runner, text=True, cwd=ROOT, check=True)
    path = output/"samples.csv"
    with path.open("x") as f:
        subprocess.run([output/"compare"], stdout=f, check=True)
    summarize(path)


if __name__ == "__main__":
    main()
