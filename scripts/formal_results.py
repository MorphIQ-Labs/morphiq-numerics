#!/usr/bin/env python3
"""Choose formal execution and check its exact source-bound completion evidence."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re


# Split execution, not ownership or the compiled proof cache. A zero shard
# denotes a complete (local or unsharded) family, never one part of a split.
SHARDS = {"normal": 3, "internal-crosscheck": 2}


def validate(plan):
    selected = plan["selected"]
    if not selected or len(selected) != len(set(selected)) or not set(selected) <= plan["families"].keys():
        raise ValueError("invalid or empty formal selection")


def matrix(plan):
    """Expand selected families only after coqdep selection is complete."""
    validate(plan)
    jobs = []
    for family in plan["selected"]:
        shards = range(1, SHARDS[family] + 1) if family in SHARDS else [0]
        for shard in shards:
            name = f"{family}-{shard}" if shard else family
            jobs.append(dict(name=name, family=family, shard=shard,
                             cache="formal-family-" + family, key=plan["families"][family]["cache_key"]))
    return {"include": jobs}


def work_unit(plan, family, shard):
    """Use the same partition for the generated Coq commands and expected receipts."""
    unit = plan["families"][family]
    if not shard:
        return unit
    if not 1 <= shard <= SHARDS.get(family, 0) or unit["base_audit"]:
        raise ValueError(f"invalid formal shard {family}-{shard}")
    if family == "normal":
        if unit["extractions"] or len(unit["kernel_entries"]) < SHARDS[family]:
            raise ValueError("normal audit cannot be split")
        # Deal occurrences, not names: repeated entries must still be reported.
        return dict(unit, kernel_entries=unit["kernel_entries"][shard - 1::SHARDS[family]],
                    certificates=unit["certificates"][shard - 1::SHARDS[family]])
    if unit["kernel_entries"] or unit["certificates"] or len(unit["extractions"]) != 1:
        raise ValueError("internal replay must own only its extraction")
    return unit


def replay_evidence(corpus, log):
    """Bind the actual replayed bytes to the checker's successful case report."""
    reports = re.findall(r"^internal crosscheck: ([0-9]+) cases, ([0-9]+) mismatches$",
                         log.read_text(), re.MULTILINE)
    if len(reports) != 1 or reports[0][1] != "0" or int(reports[0][0]) == 0:
        raise ValueError("missing, duplicate or unsuccessful internal replay report")
    with corpus.open("rb") as source:
        return dict(cases=int(reports[0][0]), sha256=hashlib.file_digest(source, "sha256").hexdigest())


def expected_receipt(plan, family, shard):
    unit = work_unit(plan, family, shard)
    replay = None
    if family == "internal-crosscheck" and shard:
        parts = plan["internal_replay"]
        if len(parts) != SHARDS[family] or not all(part["cases"] > 0 for part in parts):
            raise ValueError("invalid internal replay partition")
        replay = parts[shard - 1]
    return dict(family=family, shard=shard, replay=replay, cache_key=unit["cache_key"], inputs=plan["inputs"],
                kernel_entries=unit["kernel_entries"], certificates=unit["certificates"],
                base_audit=unit["base_audit"], base_entries=plan["base_entries"] if unit["base_audit"] else 0,
                extractions=unit["extractions"])


def receipt(plan, family, kernel_reports, certificate_reports, shard=0, replay=None):
    unit = expected_receipt(plan, family, shard)
    if kernel_reports != len(unit["kernel_entries"]) or certificate_reports != len(unit["certificates"]):
        raise ValueError("actual audit counts differ from the family plan")
    if replay != unit["replay"]:
        raise ValueError("actual internal replay differs from the planned shard")
    return unit


def aggregate(plan, receipts):
    expected = {(j["family"], j["shard"]) for j in matrix(plan)["include"]}
    actual = [(r.get("family"), r.get("shard")) for r in receipts]
    if len(actual) != len(set(actual)) or set(actual) != expected:
        raise ValueError("missing, duplicate or unselected formal job receipt")
    for result in receipts:
        if result != expected_receipt(plan, result["family"], result["shard"]):
            raise ValueError(f"stale or incomplete formal receipt: {result['family']}-{result['shard']}")
    # Compare directly against the unsplit plan too, independent of the partition rule.
    selected = [plan["families"][name] for name in plan["selected"]]
    for field in ("kernel_entries", "certificates"):
        if Counter(x for r in receipts for x in r[field]) != Counter(x for u in selected for x in u[field]):
            raise ValueError(f"formal partition changed {field} coverage")
    # Count the logical extraction once, even though each replay runner must
    # extract and compile the same checker independently.
    summary = dict(execution="families", families=len(selected),
                   kernel_entries=sum(len(r["kernel_entries"]) for r in receipts),
                   base_entries=sum(r["base_entries"] for r in receipts),
                   certificates=sum(len(r["certificates"]) for r in receipts),
                   extractions=sum(len(unit["extractions"]) for unit in selected))
    if "internal-crosscheck" in plan["selected"]:
        summary["internal_cases"] = sum(r["replay"]["cases"] for r in receipts if r["replay"])
    return summary


def check_status(hygiene, planner, affected, execution):
    if hygiene != "success" or planner != "success":
        raise ValueError("formal prerequisites did not succeed")
    expected = {"true": "success", "false": "skipped"}
    if affected not in expected or execution != expected[affected]:
        raise ValueError("formal selection or selected execution did not complete")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    status = sub.add_parser("status")
    for name in ["hygiene", "planner", "affected", "execution"]:
        status.add_argument("--" + name, required=True)
    routing = sub.add_parser("matrix")
    routing.add_argument("--plan", type=Path, required=True)
    one = sub.add_parser("receipt")
    one.add_argument("--plan", type=Path, required=True)
    one.add_argument("--family", required=True)
    one.add_argument("--shard", type=int, default=0)
    one.add_argument("--replay", nargs=2, type=Path, metavar=("CORPUS", "LOG"))
    one.add_argument("--kernel-reports", type=int, required=True)
    one.add_argument("--certificate-reports", type=int, required=True)
    one.add_argument("--out", type=Path, required=True)
    all_checks = sub.add_parser("aggregate")
    all_checks.add_argument("--plan", type=Path, required=True)
    all_checks.add_argument("--receipts", type=Path, required=True)
    args = parser.parse_args()
    if args.command == "status":
        check_status(args.hygiene, args.planner, args.affected, args.execution)
        return
    plan = json.loads(args.plan.read_text())
    if args.command == "matrix":
        print(json.dumps(matrix(plan), sort_keys=True))
        return
    if args.command == "receipt":
        replay = replay_evidence(*args.replay) if args.replay else None
        result = receipt(plan, args.family, args.kernel_reports, args.certificate_reports, args.shard, replay)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        with args.out.open("x") as handle:
            handle.write(json.dumps(result, indent=2) + "\n")
    else:
        results = [json.loads(p.read_text()) for p in sorted(args.receipts.rglob("*.json"))]
        print("formal aggregate: " + json.dumps(aggregate(plan, results), sort_keys=True))


if __name__ == "__main__":
    main()
