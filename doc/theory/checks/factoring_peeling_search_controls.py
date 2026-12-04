"""Prospectively specified complete-search controls and bounded local timings.

See factoring-convex-closure-barrier.md section 8 for the frozen construction.
The evaluator alone knows the trial-division labels. Searches receive only n.
"""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from math import isqrt
import platform
import signal
from statistics import median
from time import perf_counter

from factoring_adaptive import factor as legacy_factor, verify_result as legacy_verify
from factoring_peeling_search import factor, verify_result


METHODS = ("legacy_rank", "lazy_rank_four", "peel_two")
FOLLOWUP_METHODS = METHODS + ("count_first_rank_four",)
EXPONENTS = (7, 9, 11, 13, 15)
REPETITIONS = 5
TIMEOUT_SECONDS = 30


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def oracle(n):
    if n > 2 and n % 2 == 0:
        return 2
    return next((d for d in range(3, isqrt(n) + 1, 2) if n % d == 0), None)


def nextprime(anchor):
    n = max(2, anchor)
    while oracle(n) is not None:
        n += 1
    return n


def cohort():
    result = []
    for exponent in EXPONENTS:
        p, q = nextprime(2 ** exponent + 17), nextprime(2 ** exponent + 137)
        balanced = p * q
        low = nextprime(2 ** (exponent // 2) + 29)
        high = nextprime(2 ** (3 * exponent // 2) + 43)
        result.extend((dict(exponent=exponent, family="balanced", n=balanced),
                       dict(exponent=exponent, family="prime", n=nextprime(balanced + 123)),
                       dict(exponent=exponent, family="unbalanced", n=low * high)))
    ensure(len({row["n"] for row in result}) == 15, "cohort integers must be distinct")
    return result


def invoke(n, method):
    if method == "legacy_rank":
        result = legacy_factor(n, policy="interval", closure="rank", trace=True)
        ensure(legacy_verify(n, result), "legacy factor/negative cover rejected")
    else:
        result = factor(n, closure=method)
        ensure(verify_result(n, result), "new factor/negative cover rejected")
    return result


def brief(result):
    stats = {key: value for key, value in result["stats"].items() if key != "seconds"}
    return dict(factor=result["factor"], cofactor=result["cofactor"],
                reason=result["reason"], stats=stats)


def nodes(result):
    pending = list(result["roots"])
    while pending:
        node = pending.pop()
        yield node
        pending.extend(node.get("children", []))


def check_case(n, counts, methods=METHODS):
    expected = oracle(n)
    outcomes = {method: invoke(n, method) for method in methods}
    for method, result in outcomes.items():
        found = result["factor"]
        ensure((found is None) == (expected is None), f"oracle mismatch for {n}: {method}")
        if found is not None:
            ensure(type(found) is int and 1 < found < n and n % found == 0,
                   "returned divisor invalid")
        counts[method]["nodes"] += result["stats"]["nodes"]
        counts[method]["analyses"] += result["stats"]["analyses"]
        counts[method]["factor_results" if found is not None else "negative_covers"] += 1
    for other in (method for method in methods if method != "peel_two"):
        ensure(outcomes["peel_two"]["stats"]["nodes"] <= outcomes[other]["stats"]["nodes"],
               f"node dominance violated for {n} against {other}")
    if "count_first_rank_four" in methods:
        ensure(outcomes["count_first_rank_four"]["stats"]["nodes"]
               == outcomes["lazy_rank_four"]["stats"]["nodes"],
               f"rank-four schedules have different node counts for {n}")
        def skeleton(result):
            return [(node.get("kind"), tuple(sorted(node["cell"].items())))
                    for node in nodes(result)]
        ensure(skeleton(outcomes["count_first_rank_four"])
               == skeleton(outcomes["lazy_rank_four"]),
               f"rank-four schedules have different visited tree structures for {n}")
    return outcomes


def run_controls(methods=METHODS):
    def counters():
        return {method: dict(nodes=0, analyses=0, factor_results=0, negative_covers=0)
                for method in methods}
    small_counts, fresh_counts, small_records = counters(), counters(), []
    for n in range(2, 1025):
        outcomes = check_case(n, small_counts, methods)
        small_records.append(dict(n=n, outcomes={method: brief(result)
                                                 for method, result in outcomes.items()}))
    fresh_records, negative_results = [], []
    for row in cohort():
        outcomes = check_case(row["n"], fresh_counts, methods)
        fresh_records.append(dict(**row, outcomes={method: brief(result)
                                                   for method, result in outcomes.items()}))
        if outcomes["peel_two"]["factor"] is None:
            negative_results.append((row["n"], outcomes["peel_two"]))

    # Mutate a complete negative cover with actual branching. Avoid relying on
    # a particular discovered shape: required control features are explicit.
    n, base = next((n, result) for n, result in negative_results
                   if any(node["kind"] == "branch" for node in nodes(result)))
    bad_results = []
    def mutation(name, action):
        bad = deepcopy(base)
        action(bad)
        bad_results.append((name, n, bad))
    mutation("missing root", lambda r: r["roots"].pop())
    mutation("duplicate root", lambda r: r["roots"].append(deepcopy(r["roots"][0])))
    mutation("wrong n", lambda r: r.update(n=n + 2))
    mutation("boolean n", lambda r: r.update(n=True))
    mutation("boolean schema", lambda r: r.update(schema_version=True))
    mutation("wrong reason", lambda r: r.update(reason="even"))
    mutation("wrong cofactor", lambda r: r.update(cofactor=1))
    mutation("missing child", lambda r: next(x for x in nodes(r) if x["kind"] == "branch")["children"].pop())
    mutation("overlapping children", lambda r: next(x for x in nodes(r) if x["kind"] == "branch")["children"][1]["cell"].update(left=2))
    mutation("reordered roots", lambda r: r["roots"].reverse())
    mutation("reordered children", lambda r: next(x for x in nodes(r) if x["kind"] == "branch")["children"].reverse())
    def alias_child(result):
        branch = next(x for x in nodes(result) if x["kind"] == "branch")
        branch["children"][1] = branch["children"][0]
    def cycle_child(result):
        branch = next(x for x in nodes(result) if x["kind"] == "branch")
        branch["children"][1] = branch
    mutation("aliased children", alias_child)
    mutation("cyclic child", cycle_child)
    mutation("wrong modulus", lambda r: r["roots"][0]["cell"].update(modulus=4))
    mutation("wrong residue", lambda r: r["roots"][0]["cell"].update(residue=0))
    mutation("boolean coordinate", lambda r: r["roots"][0]["cell"].update(left=True))
    mutation("false singleton", lambda r: r["roots"][0].update(kind="abscissa"))
    mutation("wrong cover count", lambda r: next(x for x in nodes(r) if x["kind"] == "cover")["certificate"].update(candidate_count=-1))
    mutation("wrong cover degree", lambda r: next(x for x in nodes(r) if x["kind"] == "cover")["certificate"].update(degree_budget=3))
    mutation("wrong cover identity", lambda r: next(x for x in nodes(r) if x["kind"] == "cover")["certificate"]["panel"].__setitem__(0, n + 2))
    positive = factor(15)
    for name, field, value in (("unit divisor", "factor", 1), ("input divisor", "factor", 15),
                               ("boolean divisor", "factor", True), ("nondivisor", "factor", 4),
                               ("wrong positive cofactor", "cofactor", 7)):
        bad = deepcopy(positive)
        bad[field] = value
        bad_results.append((name, 15, bad))
    # A real composite's partial cover must never masquerade as a prime proof.
    composite = factor(10403)
    composite.update(factor=None, cofactor=None, reason="exhausted_complete_cover")
    bad_results.append(("composite declared negative", 10403, composite))
    for name, number, bad in bad_results:
        ensure(not verify_result(number, bad), "corrupted result accepted: " + name)
        if "count_first_rank_four" in methods:
            bad["closure"] = "count_first_rank_four"
            ensure(not verify_result(number, bad), "count-first corruption accepted: " + name)
    ensure(not verify_result(True, factor(2)), "boolean input accepted")
    rejected_inputs = 0
    for bad_n in (True, 1, 0, -1, 2.0, "17", None):
        try:
            factor(bad_n)
        except ValueError:
            rejected_inputs += 1
        else:
            raise RuntimeError("invalid n accepted")
    for closure in (None, "adaptive", "rank", 2):
        try:
            factor(17, closure)
        except ValueError:
            rejected_inputs += 1
        else:
            raise RuntimeError("invalid closure accepted")
    canonical = json.dumps(small_records, sort_keys=True, separators=(",", ":"))
    return dict(schema_version=1, scope="bounded full-search correctness; no speed claim",
                methods=list(methods), small_range=[2, 1024], small_inputs=1023,
                small_outcomes=small_counts,
                small_records_sha256=sha256(canonical.encode()).hexdigest(),
                fresh_cohort=fresh_records, fresh_outcomes=fresh_counts,
                checked_searches=len(methods) * (1023 + 15),
                node_dominance_checks=(len(methods) - 1) * (1023 + 15),
                rejected_corruptions=len(bad_results) * (2 if "count_first_rank_four" in methods else 1) + 1,
                rejected_invalid_inputs=rejected_inputs,
                **({"rank_four_tree_equalities": 1038} if "count_first_rank_four" in methods else {}))


class QueryTimeout(Exception):
    pass


def alarm_handler(signum, frame):
    raise QueryTimeout("prespecified per-query timeout")


def run_timings(methods=METHODS):
    prepared = cohort()
    rows, totals, signatures = [], {method: [] for method in methods}, {}
    previous = signal.signal(signal.SIGALRM, alarm_handler)
    try:
        for repetition in range(REPETITIONS):
            order = methods[repetition % len(methods):] + methods[:repetition % len(methods)]
            for method in order:
                aggregate, timed_out = 0.0, False
                for row in prepared:
                    signal.setitimer(signal.ITIMER_REAL, TIMEOUT_SECONDS)
                    start = perf_counter()
                    try:
                        result = invoke(row["n"], method)
                        elapsed = perf_counter() - start
                        signature = brief(result)
                        key = method, row["n"]
                        if key in signatures:
                            ensure(signatures[key] == signature, "timing output changed")
                        signatures[key] = signature
                        record = dict(**row, method=method, repetition=repetition,
                                      status="completed", seconds=elapsed,
                                      nodes=result["stats"]["nodes"],
                                      analyses=result["stats"]["analyses"],
                                      factor=result["factor"])
                    except QueryTimeout:
                        elapsed = perf_counter() - start
                        record = dict(**row, method=method, repetition=repetition,
                                      status="timeout", seconds=elapsed)
                        timed_out = True
                    finally:
                        signal.setitimer(signal.ITIMER_REAL, 0)
                    aggregate += elapsed
                    rows.append(record)
                totals[method].append(None if timed_out else aggregate)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)
    medians = {method: median(values) if all(value is not None for value in values) else None
               for method, values in totals.items()}
    return dict(schema_version=1, scope="bounded prospective local complete-search comparison",
                python=platform.python_version(), platform=platform.platform(),
                cohort=prepared, methods=list(methods), repetitions=REPETITIONS,
                method_order="cyclic rotation each repetition", timeout_seconds=TIMEOUT_SECONDS,
                includes="panel construction, generation, recovery and final independent factor/full negative-cover verification",
                excludes="trial-division cohort construction and labels; state-of-the-art factoring comparators",
                median_total_seconds=medians, raw_total_seconds=totals, queries=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output")
    parser.add_argument("--timings", action="store_true")
    parser.add_argument("--count-first-followup", action="store_true")
    args = parser.parse_args()
    methods = FOLLOWUP_METHODS if args.count_first_followup else METHODS
    result = run_timings(methods) if args.timings else run_controls(methods)
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        with open(args.output, "w") as stream:
            stream.write(encoded)
    else:
        print(encoded, end="")
