"""Audit frozen inexpensive-policy evidence without collecting new timings.

The manifest, query order, trial oracle, aggregates and failure accounting are
independent of the driver. Completed method/input results are reproduced once
using the measured searches and checkers. This checks evidence consistency and
reproducibility, not the accuracy of the original wall-clock measurements.
"""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from math import isfinite, isqrt
from pathlib import Path
from statistics import median

from factoring_inexpensive_controls import search, verify

BASE = Path(__file__).resolve().parent
RESEARCH = ("local_bsgs", "global_dyadic_width", "progressive_dyadic",
            "width_52", "width_hyperbola", "width_cheap_hyperbola")
METHODS = RESEARCH + ("odd_trial", "bounded_fermat_trial", "bounded_rho_trial")
MANIFEST = (
    (10, "close_balanced", 8929747), (10, "separated_balanced", 8573291),
    (10, "prime", 8932589), (10, "unbalanced", 10352347),
    (13, "close_balanced", 103461497), (13, "separated_balanced", 137357939),
    (13, "prime", 103464323), (13, "unbalanced", 173854771),
    (16, "close_balanced", 4560550853), (16, "separated_balanced", 6716786977),
    (16, "prime", 4560553693), (16, "unbalanced", 8741428133),
    (19, "close_balanced", 276967328629), (19, "separated_balanced", 414486779129),
    (19, "prime", 276967331453), (19, "unbalanced", 211259452309),
)
PROTOCOL = "doc/theory/factoring-inexpensive-protocol.md"
STAGES = ("search", "verify", "total")
FAILURES = {"timeout", "error", "verification_failed", "diagnostic_error", "nondeterministic"}


def ensure(condition, message):
    if not condition:
        raise ValueError(message)


def digest(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def trial(n):
    return next((d for d in range(2, isqrt(n) + 1) if n % d == 0), None)


def valid_seconds(value):
    return type(value) is float and isfinite(value) and value >= 0


def check_evidence(document, rows):
    """Check all frozen records, retaining failures rather than dropping them."""
    ensure(document["queries"] == rows and len(rows) == 660,
           "raw evidence differs or is incomplete")
    ensure(all(type(document[key]) is int for key in ("schema_version", "repetitions", "timeout_seconds")),
           "noninteger frozen metadata")
    ensure(document["schema_version"] == 1 and document["repetitions"] == 5
           and document["timeout_seconds"] == 5, "frozen version or budget changed")
    ensure(document["protocol"] == PROTOCOL
           and document["timeout_scope"] == "search plus final verification", "protocol changed")
    ensure(document["raw_jsonl"] == "factoring_inexpensive_timings.raw.jsonl", "raw filename changed")
    ensure(digest(document["reference_budgets"]) == digest(dict(
        fermat_steps=4096, rho_steps_per_constant=4096, rho_constants=list(range(1, 9)))),
        "reference budgets changed")
    ensure(tuple(document["methods"]) == METHODS, "method list changed")
    ensure(all(type(row["n"]) is int and type(row["exponent"]) is int for row in document["cohort"]),
           "noninteger cohort identity")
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
        ensure(all(type(row[key]) is int for key in ("n", "exponent", "repetition")),
               "noninteger row identity")
        n, status = row["n"], row["status"]
        ensure((row["exponent"], row["family"]) == labels[n], "row label differs")
        ensure(status == "completed" or status in FAILURES, "unknown query status")
        ensure(valid_seconds(row["search_seconds"]) and valid_seconds(row["total_seconds"]),
               "invalid search or total duration")
        verify_seconds = row["verify_seconds"]
        ensure(valid_seconds(verify_seconds) or
               (verify_seconds is None and status in {"timeout", "error"}
                and row.get("failed_phase") == "search"), "invalid verify duration")
        ensure(row["total_seconds"] == row["search_seconds"] + (verify_seconds or 0.0),
               "query total is incorrect")
        if status == "completed":
            divisor, cofactor = row["factor"], row["cofactor"]
            if truths[n] is None:
                ensure(divisor is None and cofactor is None, "prime received a factor")
            else:
                ensure(type(divisor) is int and type(cofactor) is int
                       and 1 < divisor < n and 1 < cofactor < n and divisor * cofactor == n,
                       "incorrect proper-factor product")
            fingerprint = row["result_sha256"]
            ensure(type(fingerprint) is str and len(fingerprint) == 64
                   and all(c in "0123456789abcdef" for c in fingerprint), "invalid fingerprint")
            ensure(type(row["stats" if row["method"] == "width_52" else "work"]) is dict,
                   "missing completed diagnostics")
        else:
            ensure(type(row.get("error")) is str and row["error"], "failure lacks explanation")
            if status != "nondeterministic":
                ensure(row.get("failed_phase") in {"search", "verify", "diagnostics"},
                       "failure lacks a valid phase")
        groups[row["method"], n].append(row)
    ensure(len(groups) == 132, "distinct query count changed")
    for records in groups.values():
        ensure(len(records) == 5 and {r["repetition"] for r in records} == set(range(5)),
               "missing query repetition")
        ensure(len({r["result_sha256"] for r in records if r["status"] == "completed"}) <= 1,
               "unstable completed result fingerprint")
    for label, methods, inputs in (
            ("certification", RESEARCH, set(labels)),
            ("composite_practical", METHODS, {n for n in labels if truths[n] is not None})):
        claimed = document[label]
        ensure(tuple(claimed["methods"]) == methods and type(claimed["inputs"]) is int
               and claimed["inputs"] == len(inputs), "summary coverage differs")
        for method in methods:
            for stage in STAGES:
                totals = []
                for repetition in range(5):
                    selected = [r for r in rows if r["method"] == method
                                and r["repetition"] == repetition and r["n"] in inputs]
                    complete = len(selected) == len(inputs) and all(r["status"] == "completed" for r in selected)
                    totals.append(sum(r[stage + "_seconds"] for r in selected) if complete else None)
                ensure(claimed["raw_seconds"][method][stage] == totals, "repetition total differs")
                expected_median = median(totals) if all(t is not None for t in totals) else None
                ensure(claimed["median_seconds"][method][stage] == expected_median, "median differs")
    return groups


def audit():
    summary_bytes = (BASE / "factoring_inexpensive_timings.json").read_bytes()
    raw_bytes = (BASE / "factoring_inexpensive_timings.raw.jsonl").read_bytes()
    document = json.loads(summary_bytes)
    rows = [json.loads(line) for line in raw_bytes.splitlines()]
    groups = check_evidence(document, rows)
    recomputed = []
    for (method, n), records in groups.items():
        completed = [row for row in records if row["status"] == "completed"]
        if not completed:
            continue  # Do not turn a recorded deadline into an unbounded audit retry.
        outcome = search(n, method)
        ensure(verify(n, outcome, method), f"fresh checker rejected {method}/{n}")
        fingerprint = digest(outcome)
        diagnostic = "stats" if method == "width_52" else "work"
        for row in completed:
            ensure(fingerprint == row["result_sha256"], f"fresh result differs for {method}/{n}")
            ensure(all(outcome[key] == row[key] for key in ("factor", "cofactor")),
                   "recomputed factor fields differ")
            ensure(digest(outcome[diagnostic]) == digest(row[diagnostic]), "recomputed diagnostics differ")
        recomputed.append(dict(method=method, n=n, result_sha256=fingerprint))
    medians = document["certification"]["median_seconds"]
    composites = document["composite_practical"]["median_seconds"]

    def ratio(table, numerator, denominator):
        top, bottom = table[numerator]["total"], table[denominator]["total"]
        return top / bottom if top is not None and bottom is not None and bottom > 0 else None

    failed = [dict(method=r["method"], n=r["n"], repetition=r["repetition"], status=r["status"])
              for r in rows if r["status"] != "completed"]
    return dict(schema_version=1, status="passed" if not failed else "consistent_with_query_failures",
                raw_rows=len(rows), distinct_queries=len(groups), recomputed_queries=len(recomputed),
                failed_queries=failed, input_bits=[min(n.bit_length() for _, _, n in MANIFEST),
                                                   max(n.bit_length() for _, _, n in MANIFEST)],
                summary_sha256=sha256(summary_bytes).hexdigest(), raw_sha256=sha256(raw_bytes).hexdigest(),
                recomputed_sha256=digest(recomputed),
                ratios=dict(local_over_progressive=ratio(medians, "local_bsgs", "progressive_dyadic"),
                            global_over_progressive=ratio(medians, "global_dyadic_width", "progressive_dyadic"),
                            cheap_curve_over_width=ratio(medians, "width_cheap_hyperbola", "width_52"),
                            old_curve_over_cheap_curve=ratio(medians, "width_hyperbola", "width_cheap_hyperbola"),
                            progressive_over_rho_composites=ratio(composites, "progressive_dyadic", "bounded_rho_trial")))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write the deterministic compact audit record")
    arguments = parser.parse_args()
    encoded = json.dumps(audit(), indent=2, sort_keys=True) + "\n"
    if arguments.output:
        arguments.output.write_text(encoded)
    else:
        print(encoded, end="")
