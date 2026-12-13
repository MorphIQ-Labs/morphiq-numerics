"""Run one frozen product stage; retain failures, never resume/retry it.

ARM products run as the approved pair. Each x86 product runs its own screen
and confidence stages under x86_schedule(): the approved ARM rules applied per
product, starting from the original thirty-cell map's cells of its build.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path
import re
import statistics
import struct
import subprocess
import sys
import time

from f32_banks import LAYOUTS
from f32_matrix import MATRIX_SHA256, PRODUCTS, manifest_bytes, per_product
from f32_native_build import PRODUCT_SPECS
from f32_oracle import FROZEN_SHA
from f32_products import (
    OPERATIONS, cell_key, initial_cost_gate, schedule, screen_mapping, stopping_policy,
)
from f32_run import PROCESSES, ROOT, ROUNDS, require_pinned_python, upper_ratio


# Fresh processes x alternating pairs per x86 screen cell. One process cannot
# resolve a ~1% margin when cost depends on per-process layout, so the screen
# samples layouts and decides on the median of the per-process ratios.
X86_SCREEN = (5, 1)


def x86_schedule():
    """Per-product x86 screening: the approved ARM rules applied per product."""
    processes, rounds = X86_SCREEN
    return dict(
        id="x86-per-product-screen-v2",
        screen=dict(processes=processes, rounds_per_process=rounds,
                    decision="median of per-process candidate/reference ratios <= 1.0"),
        supersedes="x86-per-product-screen-v1 (one process x five pairs), prospectively",
        initial="original thirty-cell map, the product's build only (default or simd), original order",
        then="remaining required cells of the product, then its measurable diagnostics, generated order",
        nonblocking="the product's mapped original cells 19/20 when unmatched-overflow-diagnostic",
        caps_seconds=dict(screen_per_product=7200, confidence_per_product=14400),
        stopping_policy=stopping_policy()["id"],
    )


def x86_initial(cells, product):
    """The original screen cells of the product's build, mapped to it."""
    build = "default" if PRODUCT_SPECS[product]["features"] == "default" else "simd"
    by_key = {cell_key(c): c for c in cells if c["product"] == product}
    return [dict(by_key[(product,)+cell_key(mapped)[1:]], original_screen_index=mapped["index"],
                 old_operation=mapped["old_operation"], old_measurements_transferred=False)
            for mapped in screen_mapping() if mapped["build"] == build]


def x86_cost_gate(cell):
    # The mapped original cells 19/20 keep their approved nonblocking role.
    return not (cell.get("original_screen_index") in (19, 20)
                and cell["classification"] == "unmatched-overflow-diagnostic")


def validate_inventory(inventory):
    """A copied authority label cannot authorize a reduced or altered matrix."""
    if (inventory.get("authority_sha256") != MATRIX_SHA256
            or hashlib.sha256(manifest_bytes()).hexdigest() != MATRIX_SHA256):
        raise ValueError("inventory authority does not match the approved matrix")
    expected = {
        cell_key(dict(cell, product=product)): dict(cell, product=product)
        for product in PRODUCTS for cell in per_product()
    }
    actual = {}
    bank_shapes = {}
    for cell in inventory["cells"]:
        if any(type(cell[name]) is not int for name in ("rows", "length")):
            raise ValueError("cell dimensions must be integers")
        key = cell_key(cell)
        if key in actual or key not in expected:
            raise ValueError("duplicate or unexpected matrix cell")
        if any(cell.get(name) != value for name, value in expected[key].items()):
            raise ValueError("cell metadata differs from the approved matrix")
        if cell.get("operation") != OPERATIONS[cell["entry"]]:
            raise ValueError("cell invokes a different public entry product")
        if (not isinstance(cell.get("banks"), str) or not cell["banks"]
                or not re.fullmatch(r"[0-9a-f]{64}", cell.get("banks_sha256", ""))):
            raise ValueError("cell lacks a frozen bank identity")
        shape = tuple(cell[name] for name in ("layout", "rows", "length", "population"))
        if bank_shapes.setdefault(shape, cell["banks_sha256"]) != cell["banks_sha256"]:
            raise ValueError("one logical bank shape has inconsistent product inputs")
        actual[key] = cell
    if actual.keys() != expected.keys():
        raise ValueError("inventory omits approved matrix cells")
    if inventory.get("stopping_policy") != stopping_policy():
        raise ValueError("inventory stopping policy differs from the approved prospective policy")

    initial = inventory["initial_screens"]
    mapping = screen_mapping()
    if len(initial) != len(mapping):
        raise ValueError("initial screen does not cover the approved old-to-new map")
    for cell, mapped in zip(initial, mapping):
        expected_cell = actual[cell_key(mapped)]
        if (cell != dict(expected_cell, original_screen_index=mapped["index"],
                         old_operation=mapped["old_operation"],
                         old_measurements_transferred=False)):
            raise ValueError("initial screen order, product or input identity changed")


def validate_banks(cell):
    directory = Path(cell["banks"]).resolve(strict=True)
    directory.relative_to((ROOT/"target").resolve())
    binary = directory/"banks.bin"
    with binary.open("rb") as stream:
        header = stream.read(32)
        stream.seek(0)
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    manifest = json.loads((directory/"banks.json").read_text())
    if digest != cell["banks_sha256"] or manifest["sha256"] != digest:
        raise ValueError("selected bank bytes differ from the frozen inventory")
    if (len(header) != 32 or header[:8] != b"F32BANK1"
            or struct.unpack("<QQQ", header[8:]) != (
                cell["rows"], cell["length"], LAYOUTS[cell["layout"]])
            or binary.stat().st_size != 32 + 128*cell["rows"]*cell["length"]):
        raise ValueError("selected bank transport dimensions or extent differ from the cell")
    shape = dict(rows=cell["rows"], n=cell["length"], layout=cell["layout"],
                 population=cell["population"], corpus_sha256=FROZEN_SHA)
    if any(manifest.get(name) != value for name, value in shape.items()):
        raise ValueError("selected bank shape/population differs from the matrix cell")
    if "input_derivation" in cell:
        derivation = manifest.get("input_derivation", {})
        for name in ("method", "source_length", "target_length", "source_corpus_sha256"):
            if derivation.get(name) != cell["input_derivation"][name]:
                raise ValueError("supplemental bank provenance differs from the matrix")


def validate_summary(summary, cell, stage, products=PRODUCTS[:2]):
    """Recompute the existing decision; do not accept a stored qualified flag."""
    if cell["product"] not in products:
        raise ValueError("runner cannot attest a product outside this stage")
    # Observe-only starts one worker but never enters its configured timed rounds.
    x86 = cell["product"] in PRODUCTS[2:]
    processes, rounds = {"preflight": (1, ROUNDS), "screen": X86_SCREEN if x86 else (1, 5),
                         "confidence": (PROCESSES, ROUNDS)}[stage]
    expected = dict(operation=cell["operation"], mode=cell["mode"], against="native",
                    features=PRODUCT_SPECS[cell["product"]]["features"],
                    processes=processes, rounds=rounds,
                    screen=stage == "screen", observe_only=stage == "preflight")
    if any(summary.get(name) != value for name, value in expected.items()):
        raise ValueError("cell summary belongs to a different product or protocol")
    if (any(type(summary[name]) is not int for name in ("processes", "rounds"))
            or any(type(summary[name]) is not bool for name in ("screen", "observe_only"))):
        raise ValueError("summary protocol fields have invalid types")
    if type(summary["comparable_domain"]) is not bool:
        raise ValueError("comparable-domain decision must be a boolean")
    pairs = summary["process_pairs"]
    expected_pairs = 0 if stage == "preflight" else processes
    if not isinstance(pairs, list) or len(pairs) != expected_pairs:
        raise ValueError("cell summary has incomplete process coverage")
    if any(not isinstance(pair, list) or len(pair) != 2
           or any(type(x) not in (int, float) or not math.isfinite(x) or x <= 0 for x in pair)
           for pair in pairs):
        raise ValueError("cell process costs must be finite positive pairs")
    ratio = statistics.median(a/b for a, b in pairs) if pairs else None
    upper = upper_ratio(pairs) if stage == "confidence" else None
    qualified = upper is not None and upper <= 1.0 and summary["comparable_domain"]
    continuation = stage == "screen" and ratio <= 1.0
    if (summary["median_ratio"] != ratio or summary["upper_95"] != upper
            or summary["qualified"] is not qualified
            or summary["screen_supports_continuation"] is not continuation):
        raise ValueError("cell summary decision disagrees with its process pairs")
    return qualified if stage == "confidence" else continuation


def validate_prerequisite(prior, inventory, stage, identities, inventory_sha256, product=None):
    expected_stage = "preflight" if stage == "screen" else "screen"
    x86 = product in PRODUCTS[2:]
    prior_products = tuple(prior.get("products") or PRODUCTS[:2])
    workers = ({p: prior.get("worker_sha256", {}).get(p) for p in identities} if x86
               else prior.get("worker_sha256"))
    if (prior.get("stage") != expected_stage or prior.get("status") != "completed"
            or prior.get("qualified") is not False
            or prior.get("stopping_policy") != stopping_policy()
            or workers != identities
            or prior.get("inventory_sha256") != inventory_sha256
            or (x86 and (product not in prior_products
                         or (expected_stage == "screen" and (prior.get("product") != product
                             or prior.get("x86_schedule") != x86_schedule()))))):
        raise ValueError("preceding stage is incomplete or belongs to other inputs/workers")
    expected = planned_cells(inventory, expected_stage,
                             product if x86 and expected_stage == "screen" else None,
                             prior_products if x86 else PRODUCTS[:2])
    results = prior["results"]
    if not expected or len(results) != len(expected):
        raise ValueError("preceding stage has incomplete cell coverage")
    for result, (cell, cost_gate) in zip(results, expected):
        if (result["cell"] != cell or type(result["exit_code"]) is not int
                or result["exit_code"] != 0):
            raise ValueError("preceding stage contains changed, failed or reordered cells")
        passes = validate_summary(result["summary"], cell, expected_stage, prior_products)
        if cell["classification"] == "required" and not result["summary"]["comparable_domain"]:
            raise ValueError("preceding stage contains an unmatched required cell")
        if expected_stage == "screen" and cost_gate and not passes:
            raise ValueError("preceding screen contains a failed cost gate")


def planned_cells(inventory, stage, product=None, products=PRODUCTS[:2]):
    cells, initial = inventory["cells"], inventory["initial_screens"]
    if stage != "preflight" and set(products) != set(PRODUCTS[:2]):
        if not set(products) <= set(PRODUCTS[2:]) or len(products) != 1 or product not in products:
            raise ValueError("an x86 screen or confidence stage covers exactly one x86 product")
        mine = [c for c in cells if c["product"] == product]
        if stage == "confidence":
            return [(c, True) for c in mine if c["classification"] == "required"]
        first = x86_initial(cells, product)
        seen = {cell_key(c) for c in first}
        return ([(c, x86_cost_gate(c)) for c in first]
                + [(c, True) for c in mine
                   if c["classification"] == "required" and cell_key(c) not in seen]
                + [(c, False) for c in mine
                   if c["classification"] not in ("required", "not-applicable-outputless-chain")
                   and cell_key(c) not in seen])
    if stage == "screen":
        return ([(c, initial_cost_gate(c)) for c in initial]
                + [(c, True) for c in schedule(cells, initial, "additional")]
                + [(c, False) for c in schedule(cells, initial, "diagnostics")])
    if stage == "confidence":
        return [(c, True) for c in schedule(cells, initial, "confidence", product)]
    # Both modes read identical inputs/outputs: one untimed observation per key.
    unique = {}
    for cell in cells:
        if cell["product"] in products and cell["classification"] != "not-applicable-outputless-chain":
            unique.setdefault(cell_key(cell)[:-1], cell)
    return [(c, False) for c in unique.values()]


def main():
    require_pinned_python()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", type=Path, required=True)
    parser.add_argument("--build-default", type=Path)
    parser.add_argument("--build-simd", type=Path)
    parser.add_argument("--product-build", action="append", default=[], metavar="PRODUCT=DIR",
                        help="an x86 product's build directory; repeat per admitted product")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--host-notes", type=Path, required=True)
    parser.add_argument("--stage", choices=("preflight", "screen", "confidence"), required=True)
    parser.add_argument("--product", choices=PRODUCTS)
    parser.add_argument("--cpu", type=int, help="pin each native worker to this CPU (x86 timing)")
    parser.add_argument("--prerequisite", type=Path)
    args = parser.parse_args()
    x86 = bool(args.product_build)
    if args.stage == "confidence" and args.product is None:
        parser.error("confidence requires one declared product")
    if x86 and args.stage != "preflight" and args.product not in PRODUCTS[2:]:
        parser.error("an x86 screen or confidence stage names its one x86 product")
    if not x86 and args.stage != "confidence" and args.product is not None:
        parser.error("preflight/screen cover both ARM products")
    if x86 and args.stage == "preflight" and args.product is not None:
        parser.error("the x86 preflight covers every supplied product")
    out = args.out.resolve()
    if not out.is_relative_to(ROOT/"target"):
        parser.error("new attempts must stay under target/")
    out.mkdir(parents=True, exist_ok=False)
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    inventory = json.loads(args.inventory.read_text())
    validate_inventory(inventory)
    if args.product_build:
        if args.build_default or args.build_simd:
            parser.error("give either the two ARM builds or --product-build entries")
        builds = {}
        for item in args.product_build:
            product, _, directory = item.partition("=")
            if product not in PRODUCTS[2:] or product in builds or not directory:
                parser.error("--product-build needs a distinct x86 product and directory")
            builds[product] = Path(directory).resolve()
            if json.loads((builds[product]/"build.json").read_text()).get("product") != product:
                parser.error(f"{directory} was not built for {product}")
        if args.stage != "preflight" and set(builds) != {args.product}:
            parser.error("an x86 screen or confidence stage takes only its product's build")
    elif args.build_default and args.build_simd:
        builds = dict(zip(PRODUCTS[:2], (args.build_default.resolve(), args.build_simd.resolve())))
    else:
        parser.error("supply both ARM builds or --product-build entries")
    products = tuple(p for p in PRODUCTS if p in builds)
    identities = {p: sha(b/"worker") for p, b in builds.items()}
    if args.stage != "preflight":
        if args.prerequisite is None:
            parser.error("supply the completed preceding-stage receipt")
        prior = json.loads(args.prerequisite.read_text())
        validate_prerequisite(prior, inventory, args.stage, identities, sha(args.inventory),
                              args.product if x86 else None)
    planned = planned_cells(inventory, args.stage, args.product, products)
    if not planned:
        raise ValueError("cannot complete or qualify an empty stage")
    cap = 14400 if args.stage == "confidence" else 7200  # per x86 product, or the ARM pair
    receipt = dict(stage=args.stage, product=args.product, products=list(products),
        x86_schedule=x86_schedule() if x86 else None, cpu=args.cpu,
        status="running", qualified=False,
        stopping_policy=stopping_policy(),
        inventory_sha256=sha(args.inventory), worker_sha256=identities,
        runner_sha256=sha(Path(__file__)), cap_seconds=cap, results=[],
        not_applicable=[c for c in inventory["cells"] if c["product"] in products
                        and c["classification"] == "not-applicable-outputless-chain"])
    started = time.monotonic()
    try:
        for index, (cell, cost_gate) in enumerate(planned):
            if time.monotonic()-started >= cap:
                receipt.update(status="stopped-at-cap", unmeasured=len(planned)-index)
                break
            validate_banks(cell)
            attempt = out/f"{index:04}"
            command = [sys.executable, str(ROOT/"scripts/bench_energy/f32_run.py"),
                "--build", str(builds[cell["product"]]), "--banks", cell["banks"],
                "--operation", cell["operation"], "--mode", cell["mode"],
                "--out", str(attempt), "--host-notes", str(args.host_notes)]
            if args.cpu is not None:
                command += ["--cpu", str(args.cpu)]
            if args.stage == "preflight":
                command.append("--observe-only")
            elif args.stage == "screen":
                command.append("--screen")
                if x86:
                    command += ["--screen-processes", str(X86_SCREEN[0]),
                                "--screen-rounds", str(X86_SCREEN[1])]
            with (out/f"{index:04}-driver.log").open("x") as log:
                code = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT).returncode
            result = dict(cell=cell, command=command, exit_code=code)
            receipt["results"].append(result)
            if code:
                receipt.update(status="stopped-protocol-or-preflight", unmeasured=len(planned)-index-1)
                break
            summary = json.loads((attempt/"summary.json").read_text())
            result["summary"] = summary
            passes = validate_summary(summary, cell, args.stage, products)
            if cell["classification"] == "required" and not summary["comparable_domain"]:
                receipt.update(status="blocked-required-domain", unmeasured=len(planned)-index-1)
                break
            if args.stage != "preflight" and cost_gate and not passes:
                receipt.update(status="rejected-cost", unmeasured=len(planned)-index-1)
                break
            print(index, cell["product"], cell["entry"], cell["layout"],
                  cell["rows"], cell["length"], cell["mode"], summary["median_ratio"], flush=True)
        else:
            receipt["status"] = "completed"
            receipt["qualified"] = args.stage == "confidence"
    except BaseException as error:
        receipt.update(status="interrupted", error=str(error))
        raise
    finally:
        receipt["elapsed_seconds"] = time.monotonic()-started
        (out/"receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")
    if receipt["status"] != "completed":
        raise SystemExit(1)


if __name__ == "__main__":
    main()
