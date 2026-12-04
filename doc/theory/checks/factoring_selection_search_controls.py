"""Frozen direct-selection factorial comparison; labels never enter searches."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
import platform
import signal
from statistics import median
from time import perf_counter

from factoring_peeling_search import factor, verify_result
from factoring_peeling_search_controls import (cohort as previous_cohort, ensure,
                                               nextprime, oracle, nodes,
                                               QueryTimeout, alarm_handler)

METHODS = (("peel_rank", "peel_two", "rank"),
           ("peel_direct", "peel_two", "direct"),
           ("rank_rank", "count_first_rank_four", "rank"),
           ("rank_direct", "count_first_rank_four", "direct"),
           ("width_52", "width_52", "rank"))
REPETITIONS, TIMEOUT_SECONDS = 5, 30


def cohort():
    result = []
    for e in (8, 10, 12, 14, 16):
        p, q = nextprime(2 ** e + 53), nextprime(2 ** e + 211)
        values = (("close_balanced", p * q),
                  ("separated_balanced", p * nextprime(3 * 2 ** (e - 1) + 73)),
                  ("prime", nextprime(p * q + 317)),
                  ("unbalanced", nextprime(2 ** (e // 2) + 47)
                   * nextprime(2 ** (3 * e // 2) + 89)))
        result.extend(dict(exponent=e, family=family, n=n) for family, n in values)
    integers = {row["n"] for row in result}
    ensure(len(integers) == 20, "duplicate fresh inputs")
    ensure(not integers.intersection(row["n"] for row in previous_cohort()),
           "fresh inputs overlap prior cohort")
    return result


def invoke(n, method):
    _, closure, selector = method
    result = factor(n, closure=closure, selector=selector)
    ensure(verify_result(n, result), "factor or complete negative cover rejected")
    return result


def payload(result):
    """Everything the selector must preserve, including ordered certificates."""
    return {key: value for key, value in result.items() if key not in ("stats", "selector")}


def fingerprint(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def run_controls():
    cohort_rows = cohort()
    totals = {name: dict(nodes=0, factor_results=0, negative_covers=0) for name, _, _ in METHODS}
    small, fresh, equivalences, width_dominances = [], [], 0, 0
    for index, row in enumerate([dict(n=n) for n in range(2, 1025)] + cohort_rows):
        n = row["n"]
        outcomes = {method[0]: invoke(n, method) for method in METHODS}
        expected = oracle(n)
        for name, result in outcomes.items():
            ensure((result["factor"] is None) == (expected is None), f"oracle mismatch {n}/{name}")
            totals[name]["nodes"] += result["stats"]["nodes"]
            totals[name]["negative_covers" if expected is None else "factor_results"] += 1
        for closure in ("peel", "rank"):
            first, second = outcomes[closure + "_rank"], outcomes[closure + "_direct"]
            ensure(payload(first) == payload(second), f"certificate/tree difference {n}/{closure}")
            ensure(first["stats"]["nodes"] == second["stats"]["nodes"], "node mismatch")
            equivalences += 1
        ensure(outcomes["width_52"]["stats"]["nodes"] <= outcomes["peel_rank"]["stats"]["nodes"],
               f"width comparator node dominance failed {n}")
        width_dominances += 1
        record = dict(**row, outcomes={name: dict(factor=result["factor"],
                      stats=result["stats"], payload_sha256=fingerprint(payload(result)))
                      for name, result in outcomes.items()})
        (small if index < 1023 else fresh).append(record)
    invalid = 0
    for bad in (None, True, 0, "binary", "", [], {}):
        for closure in ("peel_two", "count_first_rank_four"):
            try:
                factor(17, closure=closure, selector=bad)
            except ValueError:
                invalid += 1
            else:
                raise RuntimeError("invalid selector accepted")
    # The existing independent checker must reject damage after direct generation.
    base = factor(1009, selector="direct")
    damaged = []
    for marker in (True, None, "invented"):
        wrong = deepcopy(base); wrong["selector"] = marker; damaged.append(wrong)
    wrong = deepcopy(base); wrong["roots"].pop(); damaged.append(wrong)
    wrong = deepcopy(base)
    next(node for node in nodes(wrong) if node["kind"] == "cover")["certificate"]["candidate_count"] += 1
    damaged.append(wrong)
    width_base = factor(1009, closure="width_52")
    wrong = deepcopy(width_base)
    next(node for node in nodes(wrong) if node["kind"] == "cover")["certificate"]["degree_budget"] = 2
    damaged.append(wrong)
    for wrong in damaged:
        ensure(not verify_result(1009, wrong), "mutated direct/width cover accepted")
    return dict(schema_version=1, scope="exact selector equivalence and full checked factor search",
                methods=[x[0] for x in METHODS], small_range=[2, 1024],
                checked_searches=(1023 + len(cohort_rows)) * len(METHODS),
                selector_payload_equalities=equivalences, width_node_dominances=width_dominances,
                small_records_sha256=fingerprint(small), aggregate=totals,
                fresh_cohort=fresh, rejected_invalid_selectors=invalid,
                rejected_corruptions=len(damaged))


def run_timings():
    # Production dispatch imports these lazily. Preload outside the measured
    # region so the prespecified comparison excludes imports for every method.
    import factoring_direct_select
    import factoring_width_closure
    inputs = cohort()
    totals = {name: [] for name, _, _ in METHODS}
    rows, signatures = [], {}
    old_handler = signal.signal(signal.SIGALRM, alarm_handler)
    try:
        for repetition in range(REPETITIONS):
            order = METHODS[repetition % len(METHODS):] + METHODS[:repetition % len(METHODS)]
            for method in order:
                name = method[0]
                elapsed_sum, timed_out = 0.0, False
                for row in inputs:
                    signal.setitimer(signal.ITIMER_REAL, TIMEOUT_SECONDS)
                    start = perf_counter()
                    try:
                        result = invoke(row["n"], method)
                        elapsed = perf_counter() - start
                        # Serialization is outside the timed query and must not
                        # turn a completed search into a reported timeout.
                        signal.setitimer(signal.ITIMER_REAL, 0)
                        digest = fingerprint(result)
                        key = name, row["n"]
                        ensure(key not in signatures or signatures[key] == digest, "nondeterministic result")
                        signatures[key] = digest
                        record = dict(**row, method=name, repetition=repetition,
                                      status="completed", seconds=elapsed,
                                      factor=result["factor"], nodes=result["stats"]["nodes"],
                                      work=result["stats"]["work"])
                    except QueryTimeout:
                        elapsed = perf_counter() - start
                        timed_out = True
                        record = dict(**row, method=name, repetition=repetition,
                                      status="timeout", seconds=elapsed)
                    finally:
                        signal.setitimer(signal.ITIMER_REAL, 0)
                    rows.append(record)
                    elapsed_sum += elapsed
                totals[name].append(None if timed_out else elapsed_sum)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old_handler)
    return dict(schema_version=1, scope="frozen fresh complete checked-search comparison",
                protocol="doc/theory/factoring-selection-protocol.md",
                python=platform.python_version(), platform=platform.platform(),
                methods=[x[0] for x in METHODS], cohort=inputs, repetitions=REPETITIONS,
                method_order="cyclic rotation each repetition", timeout_seconds=TIMEOUT_SECONDS,
                includes="panel construction, generation, recovery and final independent cover checking",
                excludes="imports, cohort construction, labels and result serialization",
                raw_total_seconds=totals,
                median_total_seconds={name: median(values) if all(v is not None for v in values) else None
                                      for name, values in totals.items()}, queries=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output")
    parser.add_argument("--timings", action="store_true")
    args = parser.parse_args()
    result = run_timings() if args.timings else run_controls()
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        with open(args.output, "w") as stream:
            stream.write(encoded)
    else:
        print(encoded, end="")
