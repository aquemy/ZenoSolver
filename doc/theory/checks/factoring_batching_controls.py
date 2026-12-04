"""Frozen complete-search controls and full-cost layer-batching comparison."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import platform
import signal
from statistics import median
from time import perf_counter

from factoring_batching_search import factor as batch_factor, verify_result as verify_batch
from factoring_peeling_search import factor as width_factor, verify_result as verify_width
from factoring_confirmation_controls import (REFERENCES, REFERENCE_METHODS, FERMAT_STEPS,
    RHO_STEPS, RHO_CONSTANTS, ensure, valid_n, oracle, nextprime, positive_valid,
    cohort as confirmation_cohort, old_cohort, selection_cohort)

RESEARCH_METHODS = ("layer_bsgs", "width_52")
METHODS = RESEARCH_METHODS + REFERENCE_METHODS
EXPONENTS = (10, 14, 18, 22)
REPETITIONS, TIMEOUT_SECONDS = 5, 30
PROTOCOL = "doc/theory/factoring-batching-protocol.md"
FROZEN_INPUTS = (
    (10, 'close_balanced', 2086163), (10, 'separated_balanced', 2325373),
    (10, 'prime', 2087051), (10, 'unbalanced', 4916851),
    (14, 'close_balanced', 282705809), (14, 'separated_balanced', 413630291),
    (14, 'prime', 282706727), (14, 'unbalanced', 501274537),
    (18, 'close_balanced', 68950318247), (18, 'separated_balanced', 103259517593),
    (18, 'prime', 68950319167), (18, 'unbalanced', 84691540963),
    (22, 'close_balanced', 17596011417199), (22, 'separated_balanced', 26391187895753),
    (22, 'prime', 17596011418099), (22, 'unbalanced', 18562849152503),
)


def cohort():
    rows = []
    for exponent in EXPONENTS:
        p, q = nextprime(2 ** exponent + 233), nextprime(2 ** exponent + 617)
        values = (("close_balanced", p * q),
                  ("separated_balanced", p * nextprime(3 * 2 ** (exponent - 1) + 311)),
                  ("prime", nextprime(p * q + 887)),
                  ("unbalanced", nextprime(2 ** (exponent // 2) + 109)
                   * nextprime(2 ** (3 * exponent // 2) + 227)))
        rows.extend(dict(exponent=exponent, family=family, n=n) for family, n in values)
    ensure(tuple((row["exponent"], row["family"], row["n"]) for row in rows) == FROZEN_INPUTS,
           "cohort differs from frozen manifest")
    integers = {row["n"] for row in rows}
    ensure(len(integers) == 16, "cohort has duplicate inputs")
    for previous in (confirmation_cohort(), old_cohort(), selection_cohort()):
        ensure(not integers.intersection(row["n"] for row in previous), "cohort overlap")
    return rows


def search(n, method):
    valid_n(n)
    if method == "layer_bsgs":
        return batch_factor(n)
    if method == "width_52":
        return width_factor(n, closure="width_52", selector="rank")
    ensure(method in REFERENCES, "unknown comparison method")
    return REFERENCES[method](n)


def verify(n, outcome, method):
    if type(n) is not int or n < 2 or method not in METHODS or type(outcome) is not dict:
        return False
    if outcome.get("factor") is not None:
        return positive_valid(n, outcome)
    if method == "layer_bsgs":
        return verify_batch(n, outcome)
    if method == "width_52":
        return verify_width(n, outcome)
    return (type(outcome.get("n")) is int and outcome["n"] == n
            and outcome.get("cofactor") is None and oracle(n) is None)


def fingerprint(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def diagnostic(outcome, method):
    return dict(stats=outcome["stats"]) if method == "width_52" else dict(work=outcome["work"])


def preload():
    import factoring_width_closure
    import factoring_layer_bsgs


def run_controls():
    preload()
    prepared = cohort()
    totals = {method: dict(searches=0, positives=0, negatives=0) for method in METHODS}
    records, fresh, fallback_inputs, negatives = [], [], [], []
    for small, inputs in ((True, [dict(n=n) for n in range(2, 1025)]), (False, prepared)):
        for row in inputs:
            n, outcomes, expected = row["n"], {}, oracle(row["n"])
            if not small:
                ensure((expected is None) == (row["family"] == "prime"), "invalid frozen label")
            methods = METHODS if small or row["family"] != "prime" else RESEARCH_METHODS
            for method in methods:
                outcome = search(n, method)
                ensure(verify(n, outcome, method), f"checker rejected {n}/{method}")
                ensure((outcome["factor"] is None) == (expected is None), f"oracle mismatch {n}/{method}")
                totals[method]["searches"] += 1
                totals[method]["negatives" if expected is None else "positives"] += 1
                outcomes[method] = dict(factor=outcome["factor"], cofactor=outcome["cofactor"],
                                        result_sha256=fingerprint(outcome), **diagnostic(outcome, method))
                if method == "layer_bsgs":
                    if outcome["work"]["used_width_fallback"]:
                        fallback_inputs.append(n)
                    if expected is None and n > 3 and outcome["reason"] == "complete_prime_exclusion":
                        negatives.append((n, outcome))
            target = records if small else fresh
            target.append(dict(**row, expected_smallest_factor=expected, outcomes=outcomes))
    # Mersenne control has order(2)=31, which is too small on a wide panel.
    # It was selected to exercise the explicit fallback, not for timing.
    fallback_n = 2147483647
    fallback_result = batch_factor(fallback_n)
    ensure(oracle(fallback_n) is None and fallback_result["factor"] is None
           and fallback_result["work"]["used_width_fallback"]
           and verify_batch(fallback_n, fallback_result), "real low-order fallback failed")
    fallback_inputs.append(fallback_n)
    damaged_fallback = deepcopy(fallback_result)
    damaged_fallback["fallback"]["roots"] = []
    ensure(not verify_batch(fallback_n, damaged_fallback), "corrupt fallback proof accepted")
    rejected, corruptions = 0, 0
    for bad in (None, True, False, -1, 0, 1, 2.0, "2", [], {}):
        for method in METHODS:
            try:
                search(bad, method)
            except ValueError:
                rejected += 1
            else:
                raise ValueError("malformed N accepted")
    for n, outcome in negatives[:20]:
        damaged = deepcopy(outcome)
        damaged["panels"] = damaged["panels"][:-1]
        ensure(not verify_batch(n, damaged), "missing interval accepted")
        corruptions += 1
        damaged = deepcopy(outcome)
        damaged["panels"][0]["left"] += 1
        ensure(not verify_batch(n, damaged), "wrong interval accepted")
        corruptions += 1
        damaged = deepcopy(outcome)
        damaged["reason"] = "even"
        ensure(not verify_batch(n, damaged), "wrong negative reason accepted")
        corruptions += 1
    for damaged in (None, {}, dict(n=15, factor=3, cofactor=4), dict(n=15, factor=True, cofactor=15)):
        ensure(not verify_batch(15, damaged), "corrupt complete result accepted")
        corruptions += 1
    for n in (9, 25, 27, 45, 63, 81, 105, 225, 315, 385, 1001):
        outcome = batch_factor(n)
        ensure(positive_valid(n, outcome), "prime-power or composite-cofactor control failed")
    return dict(schema_version=1, protocol=PROTOCOL, methods=list(METHODS),
                scope="complete prime-divisor coverage with checked-order batching and width fallback",
                checked_searches=sum(x["searches"] for x in totals.values()), small_range=[2, 1024],
                aggregate=totals, small_records_sha256=fingerprint(records), cohort=prepared,
                fresh_records=fresh, fallback_inputs=fallback_inputs,
                rejected_invalid_inputs=rejected, rejected_result_corruptions=corruptions + 1,
                additional_fallback_control=dict(n=fallback_n, result_sha256=fingerprint(fallback_result)),
                additional_composite_controls=11, all_algorithms_receive="N alone")


class QueryTimeout(Exception):
    pass


def alarm_handler(signum, frame):
    raise QueryTimeout("prespecified checked-query deadline exceeded")


def timed_query(row, method, repetition):
    outcome, phase = None, "search"
    search_seconds = verify_seconds = None
    start = perf_counter()
    signal.setitimer(signal.ITIMER_REAL, TIMEOUT_SECONDS)
    try:
        outcome = search(row["n"], method)
        search_seconds = perf_counter() - start
        phase = "verify"
        verify_start = perf_counter()
        accepted = verify(row["n"], outcome, method)
        verify_seconds = perf_counter() - verify_start
        # Disarm before fingerprinting, diagnostics, serialization or error text.
        signal.setitimer(signal.ITIMER_REAL, 0)
        status, error = ("completed", None) if accepted else ("verification_failed", "checker rejected result")
    except QueryTimeout:
        signal.setitimer(signal.ITIMER_REAL, 0)
        elapsed = perf_counter() - start
        if phase == "search":
            search_seconds = elapsed
        else:
            verify_seconds = elapsed - search_seconds
        status, error = "timeout", "prespecified checked-query deadline exceeded"
    except Exception as exc:
        signal.setitimer(signal.ITIMER_REAL, 0)
        elapsed = perf_counter() - start
        if phase == "search":
            search_seconds = elapsed
        else:
            verify_seconds = elapsed - search_seconds
        status, error = "error", f"{type(exc).__name__}: {exc}"
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    record = dict(**row, method=method, repetition=repetition, status=status,
                  search_seconds=search_seconds, verify_seconds=verify_seconds,
                  total_seconds=search_seconds + (verify_seconds or 0.0))
    if status != "completed":
        record.update(failed_phase=phase, error=error)
    return attach_result(record, outcome, method)


def attach_result(record, outcome, method):
    """Excluded diagnostics must not discard a failed or malformed query row."""
    if type(outcome) is dict:
        for key in ("factor", "cofactor"):
            value = outcome.get(key)
            if value is None or type(value) is int:
                record[key] = value
    if record["status"] == "completed":
        try:
            record.update(result_sha256=fingerprint(outcome), **diagnostic(outcome, method))
        except Exception as exc:
            record.update(status="diagnostic_error", failed_phase="diagnostics",
                          error=f"{type(exc).__name__}: {exc}")
    return record


def summarize(rows, methods, inputs):
    expected = {row["n"] for row in inputs}
    raw = {method: {stage: [] for stage in ("search", "verify", "total")} for method in methods}
    for method in methods:
        for repetition in range(REPETITIONS):
            selected = [row for row in rows if row["method"] == method
                        and row["repetition"] == repetition and row["n"] in expected]
            complete = (len(selected) == len(expected)
                        and {row["n"] for row in selected} == expected
                        and all(row["status"] == "completed" for row in selected))
            for stage in raw[method]:
                raw[method][stage].append(sum(row[stage + "_seconds"] for row in selected)
                                          if complete else None)
    return dict(inputs=len(inputs), methods=list(methods), raw_seconds=raw,
                median_seconds={method: {stage: median(values) if all(v is not None for v in values)
                                          else None for stage, values in stages.items()}
                                for method, stages in raw.items()})


def run_timings(raw_path):
    preload()
    prepared = cohort()
    composites = [row for row in prepared if row["family"] != "prime"]
    for row in prepared:
        ensure((oracle(row["n"]) is None) == (row["family"] == "prime"), "invalid frozen label")
    rows, signatures = [], {}
    old_handler = signal.signal(signal.SIGALRM, alarm_handler)
    try:
        with open(raw_path, "x") as stream:
            for repetition in range(REPETITIONS):
                order = METHODS[repetition % len(METHODS):] + METHODS[:repetition % len(METHODS)]
                for method in order:
                    for row in prepared if method in RESEARCH_METHODS else composites:
                        record = timed_query(row, method, repetition)
                        if record["status"] == "completed":
                            key, digest = (method, row["n"]), record["result_sha256"]
                            if key in signatures and signatures[key] != digest:
                                record.update(status="nondeterministic", error="deterministic output changed")
                            signatures[key] = digest
                        rows.append(record)
                        stream.write(json.dumps(record, sort_keys=True) + "\n")
                        stream.flush()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old_handler)
    return dict(schema_version=1, protocol=PROTOCOL, python=platform.python_version(), platform=platform.platform(),
                scope="fresh complete-search comparison; references on predetermined composites",
                cohort=prepared, methods=list(METHODS), repetitions=REPETITIONS,
                timeout_seconds=TIMEOUT_SECONDS, timeout_scope="search plus final verification",
                includes="width, order checks, polynomial work, recovery, fallback, final verification",
                excludes="imports, input generation, labels, fingerprints, diagnostics, serialization",
                positive_checker="identical strict proper-factor multiplication check",
                negative_checker="complete prime-exclusion cover or existing complete width cover",
                method_order="cyclic rotation each repetition; frozen order within each method",
                reference_budgets=dict(fermat_steps=FERMAT_STEPS, rho_steps_per_constant=RHO_STEPS,
                                       rho_constants=list(RHO_CONSTANTS)),
                no_claim="novelty, unconditional improved exponent or modern factoring competitiveness",
                certification=summarize(rows, RESEARCH_METHODS, prepared),
                composite_practical=summarize(rows, METHODS, composites),
                raw_jsonl=Path(raw_path).name, queries=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output")
    parser.add_argument("--timings", action="store_true")
    parser.add_argument("--raw-output")
    parser.add_argument("--cohort", action="store_true")
    args = parser.parse_args()
    if args.timings:
        ensure(args.output is not None, "timings require --output")
        ensure(not Path(args.output).exists(), "refusing to overwrite timing artifact")
        output = run_timings(args.raw_output or str(Path(args.output).with_suffix(".raw.jsonl")))
    else:
        ensure(args.raw_output is None, "--raw-output requires --timings")
        output = cohort() if args.cohort else run_controls()
    encoded = json.dumps(output, indent=2, sort_keys=True) + "\n"
    if args.output:
        with open(args.output, "x" if args.timings else "w") as stream:
            stream.write(encoded)
    else:
        print(encoded, end="")
