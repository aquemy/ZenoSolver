"""Independently audit frozen global-search evidence without collecting timings.

Check every raw row and aggregate, then reproduce each of the 132 distinct
method/input results once. Search implementations and their certificate checkers
are reused; the manifest, trial oracle, coverage and aggregation logic are
separate from the timing driver. This verifies recorded evidence consistency,
not the accuracy of the original wall-clock measurements.
"""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from math import isfinite, isqrt
from pathlib import Path
from statistics import median

from factoring_global_search_controls import search, verify

BASE = Path(__file__).resolve().parent
RESEARCH = ("local_bsgs", "global_dyadic_width", "global_fifth_width",
            "global_fifth_coordinate", "width_52", "width_hyperbola")
METHODS = RESEARCH + ("odd_trial", "bounded_fermat_trial", "bounded_rho_trial")
MANIFEST = (
    (10, "close_balanced", 2535931), (10, "separated_balanced", 2799547),
    (10, "prime", 2537237), (10, "unbalanced", 6333751),
    (13, "close_balanced", 76910773), (13, "separated_balanced", 109222349),
    (13, "prime", 76912091), (13, "unbalanced", 117003863),
    (16, "close_balanced", 4372200953), (16, "separated_balanced", 6511282493),
    (16, "prime", 4372202287), (16, "unbalanced", 7029822361),
    (19, "close_balanced", 275504216569), (19, "separated_balanced", 412881448853),
    (19, "prime", 275504217883), (19, "unbalanced", 180657342529),
)


def ensure(condition, message):
    if not condition:
        raise ValueError(message)


def digest(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def trial(n):
    return next((d for d in range(2, isqrt(n) + 1) if n % d == 0), None)


def check_evidence(document, rows):
    """Reject inconsistent evidence before executing any compared search."""
    ensure(document["queries"] == rows and len(rows) == 660, "raw evidence differs or is incomplete")
    ensure(all(type(document[key]) is int for key in ("schema_version", "repetitions", "timeout_seconds")),
           "noninteger frozen metadata")
    ensure(document["schema_version"] == 1 and document["repetitions"] == 5
           and document["timeout_seconds"] == 5, "frozen version or budget changed")
    ensure(document["protocol"] == "doc/theory/factoring-global-protocol.md"
           and document["timeout_scope"] == "search plus final verification", "protocol changed")
    ensure(digest(document["reference_budgets"]) == digest(dict(fermat_steps=4096, rho_steps_per_constant=4096,
                                                              rho_constants=list(range(1, 9)))), "reference budgets changed")
    ensure(tuple(document["methods"]) == METHODS, "method list changed")
    ensure(tuple((r["exponent"], r["family"], r["n"]) for r in document["cohort"]) == MANIFEST,
           "frozen cohort changed")
    labels = {n: (exponent, family) for exponent, family, n in MANIFEST}
    truths = {n: trial(n) for n in labels}
    ensure(all((truths[n] is None) == (family == "prime") for _, family, n in MANIFEST),
           "literal trial oracle disagrees with a label")
    expected = [(repetition, method, n) for repetition in range(5)
                for method in METHODS[repetition:] + METHODS[:repetition]
                for _, family, n in MANIFEST if method in RESEARCH or family != "prime"]
    ensure([(r["repetition"], r["method"], r["n"]) for r in rows] == expected,
           "frozen row order or coverage changed")
    groups = defaultdict(list)
    for row in rows:
        ensure(all(type(row[key]) is int for key in ("n", "exponent", "repetition")), "noninteger row identity")
        n = row["n"]
        ensure((row["exponent"], row["family"]) == labels[n], "row label differs")
        ensure(row["status"] == "completed", "query did not complete")
        for stage in ("search", "verify", "total"):
            value = row[stage + "_seconds"]
            ensure(type(value) is float and isfinite(value) and value >= 0, "invalid duration")
        ensure(row["total_seconds"] == row["search_seconds"] + row["verify_seconds"],
               "query total is incorrect")
        divisor, cofactor = row["factor"], row["cofactor"]
        if truths[n] is None:
            ensure(divisor is None and cofactor is None, "prime received a factor")
        else:
            ensure(type(divisor) is int and type(cofactor) is int
                   and 1 < divisor < n and 1 < cofactor < n and divisor * cofactor == n,
                   "incorrect proper-factor product")
        groups[row["method"], n].append(row)
    for records in groups.values():
        ensure(len(records) == 5 and {r["repetition"] for r in records} == set(range(5)),
               "missing query repetition")
        ensure(len({r["result_sha256"] for r in records}) == 1, "unstable result fingerprint")
    for label, methods, inputs in (
            ("certification", RESEARCH, set(labels)),
            ("composite_practical", METHODS, {n for n in labels if truths[n] is not None})):
        claimed = document[label]
        ensure(tuple(claimed["methods"]) == methods and claimed["inputs"] == len(inputs),
               "summary coverage differs")
        for method in methods:
            for stage in ("search", "verify", "total"):
                totals = [sum(r[stage + "_seconds"] for r in rows if r["method"] == method
                              and r["repetition"] == repetition and r["n"] in inputs)
                          for repetition in range(5)]
                ensure(claimed["raw_seconds"][method][stage] == totals, "repetition total differs")
                ensure(claimed["median_seconds"][method][stage] == median(totals), "median differs")
    return groups


def audit():
    summary_bytes = (BASE / "factoring_global_search_timings.json").read_bytes()
    raw_bytes = (BASE / "factoring_global_search_timings.raw.jsonl").read_bytes()
    document = json.loads(summary_bytes)
    rows = [json.loads(line) for line in raw_bytes.splitlines()]
    groups = check_evidence(document, rows)
    recomputed = []
    for (method, n), records in groups.items():
        outcome = search(n, method)
        ensure(verify(n, outcome, method), f"fresh checker rejected {method}/{n}")
        fingerprint = digest(outcome)
        diagnostic = "stats" if method == "width_52" else "work"
        for row in records:
            ensure(fingerprint == row["result_sha256"], f"fresh result differs for {method}/{n}")
            ensure(all(outcome[key] == row[key] for key in ("factor", "cofactor")),
                   "recomputed factor fields differ")
            ensure(digest(outcome[diagnostic]) == digest(row[diagnostic]), "recomputed diagnostics differ")
        recomputed.append(dict(method=method, n=n, result_sha256=fingerprint))
    medians = document["certification"]["median_seconds"]
    composites = document["composite_practical"]["median_seconds"]
    return dict(schema_version=1, status="passed", raw_rows=len(rows), distinct_queries=len(groups),
                recomputed_queries=len(recomputed), input_bits=[min(n.bit_length() for _, _, n in MANIFEST),
                                                                max(n.bit_length() for _, _, n in MANIFEST)],
                summary_sha256=sha256(summary_bytes).hexdigest(), raw_sha256=sha256(raw_bytes).hexdigest(),
                recomputed_sha256=digest(recomputed),
                ratios=dict(local_over_global_dyadic=medians["local_bsgs"]["total"] / medians["global_dyadic_width"]["total"],
                            fifth_width_over_coordinate=medians["global_fifth_width"]["total"] / medians["global_fifth_coordinate"]["total"],
                            hyperbola_over_width=medians["width_hyperbola"]["total"] / medians["width_52"]["total"],
                            global_dyadic_over_rho_composites=composites["global_dyadic_width"]["total"] / composites["bounded_rho_trial"]["total"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write the deterministic compact audit record")
    arguments = parser.parse_args()
    encoded = json.dumps(audit(), indent=2, sort_keys=True) + "\n"
    if arguments.output:
        arguments.output.write_text(encoded)
    else:
        print(encoded, end="")
