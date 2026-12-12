"""Prospective borrowed-product matrix approved in issue378 comment7426465175."""
import hashlib
import itertools
import json

MATRIX_SHA256 = "43ecfcce0bd03d3d0e4eb454697c18a7f8e1959977976c166d73b9598c891ce1"
MODES = ("throughput", "chain")
PRODUCTS = (
    "arm-default-neon", "arm-simd-std-neon",
    "x86-v3-default-avx2", "x86-v3-simd-std-avx2",
    "x86-v4-default-avx512", "x86-v3-simd-std-avx512",
)


def per_product():
    cells = {}

    def add(entry, layout, rows, length, population, classification="required"):
        for mode in MODES:
            key = (entry, layout, rows, length, population, mode)
            old = cells.get(key)
            if old and old["classification"] == "required":
                continue
            kind = classification
            if classification == "empty-batch-diagnostic" and rows == 0 and mode == "chain":
                kind = "not-applicable-outputless-chain"
            cell = dict(entry=entry, layout=layout, rows=rows, length=length,
                        population=population, mode=mode,
                        classification=kind, against="native")
            if kind == "not-applicable-outputless-chain":
                cell["reason"] = "No numeric outputs exist for a result-dependent address chain."
            if length == 257:
                assert population in ("ordinary", "near")
                cell["input_derivation"] = dict(
                    method="prefix-v1", source_length=4096, target_length=257,
                    source_corpus_sha256="eb3a3b92cfe1f65959a916aa045461e37ea0ee44dfdf152ee57c842aa468165b",
                    selection="original region/order and per-bank/per-row source-case rule; first257 x/y encodings",
                )
            cells[key] = cell

    entries = (("distance_energy", "split"), ("complex_energy", "pairs"),
               ("complex_energy_rows_into", "split"))
    for (entry, layout), n, pop in itertools.product(entries, (8, 32, 256, 4096), ("ordinary", "near")):
        add(entry, layout, 1, n, pop)
    for (entry, layout), n in itertools.product(entries, (31, 33)):
        add(entry, layout, 1, n, "ordinary")
    for (entry, layout), n, pop in itertools.product(
        entries, (32, 4096), ("dynamic", "underflow", "nan-heavy", "mixed-fallback")
    ):
        add(entry, layout, 1, n, pop)
    for layout, rows, n in itertools.product(("split", "pairs", "column-major"), (8, 32), (32, 256, 4096)):
        add("complex_energy_rows_into", layout, rows, n, "ordinary")
    for layout in ("split", "pairs", "column-major"):
        add("complex_energy_rows_into", layout, 8, 32, "mixed-fallback")
    for layout, rows in itertools.product(("split", "pairs", "column-major", "strided"), (3, 7, 9)):
        add("complex_energy_rows_into", layout, rows, 33, "ordinary")
    for pop in ("ordinary", "near"):
        add("complex_energy_rows_into", "strided", 3, 257, pop)
    add("distance_energy", "split", 1, 1, "ordinary")
    add("complex_energy_rows_into", "split", 7, 32, "mixed-fallback")
    add("complex_energy_rows_into", "split", 9, 32, "ordinary")
    add("distance_energy", "split", 1, 4096, "overflow-entry", "unmatched-overflow-diagnostic")
    add("complex_energy", "pairs", 1, 4096, "overflow-entry", "unmatched-overflow-diagnostic")
    add("complex_energy_rows_into", "pairs", 1, 32, "ordinary", "retained-row-entry-diagnostic")
    for (entry, layout), n, pop in itertools.product(entries, (0, 1, 2, 7, 9), ("ordinary", "near")):
        add(entry, layout, 1, n, pop, "short-diagnostic")
    for layout in ("split", "pairs", "column-major"):
        add("complex_energy_rows_into", layout, 0, 32, "ordinary", "empty-batch-diagnostic")
        add("complex_energy_rows_into", layout, 8, 0, "ordinary", "empty-batch-diagnostic")
    return [cells[key] for key in sorted(cells)]


def manifest_bytes():
    cells = per_product()
    counts = {kind: sum(c["classification"] == kind for c in cells)
              for kind in sorted({c["classification"] for c in cells})}
    output = dict(schema="fast-borrowed-products-v2",
        status="prospective; no measurements or qualification", products=list(PRODUCTS),
        counts_per_product=counts, cells_per_product=cells,
        inherited_ordered_matrix="separate; unchanged")
    data = (json.dumps(output, indent=2, sort_keys=True)+"\n").encode()
    assert hashlib.sha256(data).hexdigest() == MATRIX_SHA256
    return data
