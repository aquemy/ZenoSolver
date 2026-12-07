"""Literal coverage controls and a disclosed post-run layout diagnostic."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import random

from factoring_global_batching import partition_intervals, prepare_panel
from factoring_line_peeling import require
from factoring_sparse_layout import choose_layout, normalize_masks
from factoring_symbolic import Panel, lattice_for_residue


def physical_layers(n):
    lattice, layers = lattice_for_residue(n, 2, 1), []
    geometry = Counter()
    for left, right in partition_intervals(n, "dyadic"):
        if left != right:
            _, layer = prepare_panel(Panel(n, left, right, lattice), "width", geometry)
            layers.append(layer)
    return layers


def check_layout(n, layers, counts, mask="discriminant"):
    plan = choose_layout(n, layers, mask)
    require(plan["list_size"] <= plan["dense_list_size"])
    require(plan["baby_count"] == len(set(plan["exponents"])))
    require(len(plan["rows"]) == sum(row[3] > 0 for row in layers))
    giants = 0
    for row in plan["rows"]:
        a, b, c0, count, length, shift = row
        represented = set()
        start = 0
        while start < count+shift:
            giants += 1
            for exponent in plan["exponents"]:
                k = start+exponent-shift
                if exponent < length and 0 <= k < count:
                    represented.add(k)
            start += length
        for k in range(count):
            counts["literal_level_checks"] += 1
            squares = {x*x % 3 for x in range(3)}
            admitted = (((c0+4*k)**2-4*a*b*n) % 3 in squares
                        if mask == "discriminant" else any(
                            (x*y-n) % 3 == 0 and (a*x+b*y-c0-4*k) % 3 == 0
                            for x in range(3) for y in range(3)))
            if admitted:
                require(k in represented, "lost an admissible index")
    require(giants == plan["giant_count"])
    counts["layouts"] += 1
    counts[plan["kind"]+"_layouts"] += 1
    counts["strict_list_savings"] += plan["list_size"] < plan["dense_list_size"]
    return plan


def controls():
    rng, counts, records = random.Random(202612035), Counter(), []
    for _ in range(600):
        n = rng.randrange(3, 257)
        layers = []
        for _ in range(rng.randrange(1, 8)):
            a, b = rng.randrange(-9, 10), rng.randrange(-9, 10)
            if not (a or b):
                b = 1
            layers.append((a, b, rng.randrange(-30, 31), rng.randrange(0, 51)))
        plan = check_layout(n, layers, counts)
        records.append((n, layers, plan))
        full = check_layout(n, layers, counts, "hyperbola")
        records.append((n, layers, full))
        if n % 3:
            normalized = normalize_masks(n, layers, mask="hyperbola")
            require(all(row[4] <= 2 for row in normalized))
            counts["coprime_hyperbola_masks"] += len(normalized)
    # A single proper residue supplies an explicit structural separation.
    # With N=5,A=B=1,C0=0 the discriminant mask admits only k=0 mod3.
    for count in (27, 243, 2187, 19683):
        plan = check_layout(5, [(1, 1, 0, count)], counts)
        require(plan["kind"] == "sparse")
        records.append((5, count, plan))
    malformed = [(2, []), (5, [(True, 1, 0, 3)]), (5, [(0, 0, 0, 3)]),
                 (5, [(1, 1, 0, -1)]), (5, [(1, 1, 0.0, 3)])]
    for n, layers in malformed:
        try:
            choose_layout(n, layers)
        except (ValueError, TypeError):
            counts["malformed_rejections"] += 1
        else:
            raise RuntimeError("malformed layout input accepted")
    for n in range(3, 260, 2):
        plan = check_layout(n, physical_layers(n), counts)
        records.append((n, plan))
    require(counts["sparse_layouts"] and counts["dense_layouts"])
    return dict(schema_version=1, status="passed", seed=202612035,
                counts=dict(counts), evidence_sha256=sha256(json.dumps(records, sort_keys=True).encode()).hexdigest())


def profile(mask="discriminant"):
    # Reuse only fixed identities, not timing outcomes. This diagnostic follows
    # the sieve experiment and is explicitly exploratory, not fresh confirmation.
    source = Path(__file__).with_name("factoring_sieved_timings.json")
    cohort = json.loads(source.read_text())["cohort"]
    records = []
    for item in cohort:
        n = item["n"]
        plan = choose_layout(n, physical_layers(n), mask)
        thresholds = plan["thresholds"]
        shape = ("dense" if thresholds is None or len(set(thresholds)) == 1
                 else "nested_sparse")
        records.append(dict(**item, kind=plan["kind"], effective_shape=shape,
                            thresholds=thresholds, class_levels=plan["class_levels"],
                            babies=plan["baby_count"], giants=plan["giant_count"],
                            list_size=plan["list_size"], dense_list_size=plan["dense_list_size"],
                            work=plan["work"]))
    return dict(schema_version=1, mask=mask, scope="post-run structural diagnostic, no timings or performance inference",
                cohort_source_sha256=sha256(source.read_bytes()).hexdigest(), records=records,
                totals={key: sum(row[key] for row in records)
                        for key in ("babies", "giants", "list_size", "dense_list_size")},
                nested_sparse_queries=sum(row["effective_shape"] == "nested_sparse" for row in records))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--profile", action="store_true")
    parser.add_argument("--mask", choices=("discriminant", "hyperbola"), default="discriminant")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = profile(args.mask) if args.profile else controls()
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps({k: v for k, v in result.items() if k != "records"}, sort_keys=True))
