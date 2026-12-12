"""Materialize the approved borrowed-product matrix without running timings."""
import argparse
import hashlib
import json
from pathlib import Path

from f32_banks import prepare
from f32_inventory import inventory
from f32_matrix import MATRIX_SHA256, PRODUCTS, manifest_bytes, per_product
from f32_oracle import ROOT
from f32_run import require_pinned_python

OPERATIONS = {
    "distance_energy": "distance",
    "complex_energy": "complex-vector",
    "complex_energy_rows_into": "complex",
}

INITIAL_NONBLOCKING_OVERFLOW_KEYS = frozenset(
    (PRODUCTS[0], "distance_energy", "split", 1, 4096, "overflow-entry", mode)
    for mode in ("throughput", "chain")
)


def stopping_policy():
    """Prospective owner amendment; matrix shapes and qualification stay fixed."""
    return dict(
        id="fast-borrowed-stopping-v2",
        approval="https://github.com/MorphIQ-Labs/morphiq-numerics/issues/378#issuecomment-7458414103",
        initial_nonblocking_screen_indices=[19, 20],
        initial_nonblocking_keys=[list(key) for key in sorted(INITIAL_NONBLOCKING_OVERFLOW_KEYS)],
        numerical_preflight_protocol_failures="stop",
        unexpected_required_domain_failures="stop",
        required_comparable_cells_per_product=184,
        qualification_upper_95_max=1.0,
    )


def cell_key(cell):
    return tuple(cell[name] for name in ("product", "entry", "layout", "rows", "length", "population", "mode"))


def initial_cost_gate(cell):
    return not (cell_key(cell) in INITIAL_NONBLOCKING_OVERFLOW_KEYS
                and cell.get("classification") == "unmatched-overflow-diagnostic")


def screen_mapping():
    mapped = []
    for old in inventory():
        entry = ("distance_energy" if old["operation"] == "distance" else
                 "complex_energy" if old["layout"] == "pairs" and old["rows"] == 1 else
                 "complex_energy_rows_into")
        mapped.append(dict(old, entry=entry, operation=OPERATIONS[entry],
            product=PRODUCTS[0 if old["build"] == "default" else 1],
            old_operation=old["operation"], old_measurements_transferred=False))
    return mapped


def schedule(cells, initial, stage, product=None):
    """Disjoint screen stages; confidence is deliberately a distinct protocol."""
    if stage == "initial":
        return initial
    selected = [c for c in cells if c["product"] in PRODUCTS[:2]]
    if product is not None:
        selected = [c for c in selected if c["product"] == product]
    seen = {cell_key(c) for c in initial}
    if stage == "additional":
        return [c for c in selected if c["classification"] == "required" and cell_key(c) not in seen]
    if stage == "confidence":
        return [c for c in selected if c["classification"] == "required"]
    if stage == "diagnostics":
        return [c for c in selected if c["classification"] not in
                ("required", "not-applicable-outputless-chain") and cell_key(c) not in seen]
    raise ValueError("unknown stage")


def materialize(corpus, out, prior_inventory):
    out.mkdir(parents=True, exist_ok=False)
    (out/"authority-matrix-v2.json").write_bytes(manifest_bytes())
    prior = json.loads(prior_inventory.read_text())
    old_cells = {c["index"]: c for c in prior["cells"]}
    banks = {}
    shapes = sorted({(c["layout"], c["rows"], c["length"], c["population"]) for c in per_product()})
    for index, shape in enumerate(shapes):
        layout, rows, n, population = shape
        directory = out/"banks"/f"{index:03}-{layout}-{rows}x{n}-{population}"
        prepare(corpus, directory, n, rows, layout, population)
        banks[shape] = dict(banks=str(directory), banks_sha256=hashlib.sha256(
            (directory/"banks.bin").read_bytes()).hexdigest())
    cells = []
    for product in PRODUCTS:
        for index, cell in enumerate(per_product()):
            shape = (cell["layout"], cell["rows"], cell["length"], cell["population"])
            cells.append(dict(cell, product=product, matrix_index=index,
                              operation=OPERATIONS[cell["entry"]], **banks[shape]))
    by_key = {cell_key(c): c for c in cells}
    initial = []
    for mapped in screen_mapping():
        cell = dict(by_key[cell_key(mapped)], original_screen_index=mapped["index"],
                    old_operation=mapped["old_operation"], old_measurements_transferred=False)
        old = old_cells[mapped["index"]]
        for name in ("layout", "rows", "length", "population", "mode", "build"):
            assert old[name] == mapped[name], (mapped["index"], name)
        assert cell["banks_sha256"] == old["banks_sha256"], mapped["index"]
        initial.append(cell)
    record = dict(schema="fast-borrowed-materialized-v2", authority_sha256=MATRIX_SHA256,
        stopping_policy=stopping_policy(),
        corpus_sha256=hashlib.sha256(corpus.read_bytes()).hexdigest(),
        generator_sources={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                           for p in (Path(__file__), Path(__file__).with_name("f32_banks.py"),
                                     Path(__file__).with_name("f32_matrix.py"))},
        products=list(PRODUCTS), cells=cells, initial_screens=initial,
        caps_seconds=dict(arm_screening=7200, x86_screening=7200, confidence_per_product=14400),
        native_x86_status="host/backend/reference admission pending; not runnable ARM substitutions",
        qualified=False, source_and_binaries_frozen=False)
    (out/"inventory.json").write_text(json.dumps(record, indent=2)+"\n")
    print(json.dumps(dict(bank_sets=len(banks), structural_cells=len(cells),
                          initial=len(initial), additional_arm_required=len(schedule(cells, initial, "additional")))))


def main():
    require_pinned_python()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--prior-screen-inventory", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    if not out.is_relative_to(ROOT/"target"):
        parser.error("new artifacts must stay under target/")
    materialize(args.corpus, out, args.prior_screen_inventory)


if __name__ == "__main__":
    main()
