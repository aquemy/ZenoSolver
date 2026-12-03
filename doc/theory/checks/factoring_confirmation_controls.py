"""Frozen larger confirmation and elementary-reference comparison.

All algorithms receive N alone. Labels, imports, summaries and serialization
are outside timing. Research search retains its internal certificate work.
"""
import argparse
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
import platform
import signal
from statistics import median
from time import perf_counter

from factoring_peeling_search import factor, verify_result
from factoring_peeling_search_controls import cohort as old_cohort
from factoring_selection_search_controls import cohort as selection_cohort

RESEARCH_METHODS = ("width_52", "count_first_rank_four")
REFERENCE_METHODS = ("odd_trial", "bounded_fermat_trial", "bounded_rho_trial")
METHODS = RESEARCH_METHODS + REFERENCE_METHODS
EXPONENTS = (9, 13, 17, 21)
REPETITIONS, TIMEOUT_SECONDS = 5, 30
FERMAT_STEPS, RHO_STEPS, RHO_CONSTANTS = 4096, 4096, tuple(range(1, 9))
PROTOCOL = "doc/theory/factoring-confirmation-protocol.md"
FROZEN_INPUTS = (
    (9, 'close_balanced', 563347),
    (9, 'separated_balanced', 576833),
    (9, 'prime', 563987),
    (9, 'unbalanced', 846077),
    (13, 'close_balanced', 71294921),
    (13, 'separated_balanced', 103438589),
    (13, 'prime', 71295557),
    (13, 'unbalanced', 78150053),
    (17, 'close_balanced', 17250176831),
    (17, 'separated_balanced', 25820619197),
    (17, 'prime', 17250177467),
    (17, 'unbalanced', 11643459733),
    (21, 'close_balanced', 4399120295663),
    (21, 'separated_balanced', 6597767088071),
    (21, 'prime', 4399120296301),
    (21, 'unbalanced', 2381559597413),
)


def ensure(condition, message):
    if not condition:
        raise ValueError(message)


def valid_n(n):
    ensure(type(n) is int and n >= 2, "N must be an integer at least two")


def oracle(n):
    """Independent dense trial oracle; never called by a timed algorithm."""
    valid_n(n)
    return next((d for d in range(2, isqrt(n) + 1) if n % d == 0), None)


def nextprime(anchor):
    """Least prime >= anchor, including the domain below two."""
    ensure(type(anchor) is int, "prime anchor must be an integer")
    candidate = max(2, anchor)
    while oracle(candidate) is not None:
        candidate += 1
    return candidate


def cohort():
    rows = []
    for exponent in EXPONENTS:
        p, q = nextprime(2 ** exponent + 101), nextprime(2 ** exponent + 401)
        values = (("close_balanced", p * q),
                  ("separated_balanced", p * nextprime(3 * 2 ** (exponent - 1) + 173)),
                  ("prime", nextprime(p * q + 631)),
                  ("unbalanced", nextprime(2 ** (exponent // 2) + 83)
                   * nextprime(2 ** (3 * exponent // 2) + 179)))
        rows.extend(dict(exponent=exponent, family=family, n=n) for family, n in values)
    ensure(tuple((row["exponent"], row["family"], row["n"]) for row in rows) == FROZEN_INPUTS,
           "cohort differs from the frozen exact manifest")
    integers = {row["n"] for row in rows}
    ensure(len(integers) == 16, "confirmation inputs are not distinct")
    ensure(not integers.intersection(row["n"] for row in old_cohort()),
           "confirmation overlaps original fifteen inputs")
    ensure(not integers.intersection(row["n"] for row in selection_cohort()),
           "confirmation overlaps selection twenty inputs")
    ensure(sum(row["family"] != "prime" for row in rows) == 12,
           "expected twelve predeclared composites")
    return rows


def result(n, divisor, work):
    return dict(n=n, factor=divisor, cofactor=None if divisor is None else n // divisor,
                work=work)


def trial_divisor(n, work):
    """Exact odd trial division, also used as the declared reference fallback."""
    if n % 2 == 0:
        return 2 if n > 2 else None
    for divisor in range(3, isqrt(n) + 1, 2):
        work["trial_divisions"] += 1
        if n % divisor == 0:
            return divisor
    return None


def odd_trial(n):
    valid_n(n)
    work = dict(trial_divisions=0)
    return result(n, trial_divisor(n, work), work)


def bounded_fermat_trial(n):
    valid_n(n)
    work = dict(fermat_steps=0, trial_divisions=0, used_trial_fallback=False)
    if n % 2 == 0:
        return result(n, 2 if n > 2 else None, work)
    a = isqrt(n)
    a += a * a < n
    for _ in range(FERMAT_STEPS):
        work["fermat_steps"] += 1
        square = a * a - n
        b = isqrt(square)
        if b * b == square:
            divisor = a - b
            if 1 < divisor < n:
                return result(n, divisor, work)
        a += 1
    work["used_trial_fallback"] = True
    return result(n, trial_divisor(n, work), work)


def bounded_rho_trial(n):
    valid_n(n)
    work = dict(rho_iterations=0, rho_constants=0, trial_divisions=0,
                used_trial_fallback=False)
    if n % 2 == 0:
        return result(n, 2 if n > 2 else None, work)
    for constant in RHO_CONSTANTS:
        work["rho_constants"] += 1
        x = y = 2
        for _ in range(RHO_STEPS):
            work["rho_iterations"] += 1
            x = (x * x + constant) % n
            y = (y * y + constant) % n
            y = (y * y + constant) % n
            divisor = gcd(abs(x - y), n)
            if 1 < divisor < n:
                return result(n, divisor, work)
            if divisor == n:
                break
    work["used_trial_fallback"] = True
    return result(n, trial_divisor(n, work), work)


REFERENCES = dict(odd_trial=odd_trial, bounded_fermat_trial=bounded_fermat_trial,
                  bounded_rho_trial=bounded_rho_trial)


def search(n, method):
    valid_n(n)
    if method in RESEARCH_METHODS:
        return factor(n, closure=method, selector="rank")
    ensure(method in REFERENCES, "unknown comparison method")
    return REFERENCES[method](n)


def positive_valid(n, outcome):
    """Identical final multiplication checker for every positive algorithm."""
    if type(n) is not int or n < 2 or type(outcome) is not dict:
        return False
    divisor, cofactor = outcome.get("factor"), outcome.get("cofactor")
    return (type(outcome.get("n")) is int and outcome["n"] == n
            and type(divisor) is int and type(cofactor) is int
            and 1 < divisor < n and 1 < cofactor < n and divisor * cofactor == n)


def verify(n, outcome, method):
    if type(n) is not int or n < 2 or method not in METHODS or type(outcome) is not dict:
        return False
    if outcome.get("factor") is not None:
        return positive_valid(n, outcome)
    if method in RESEARCH_METHODS:
        return verify_result(n, outcome)
    # This branch is used in controls only: reference timings are composite-only.
    return (method in REFERENCES and type(outcome.get("n")) is int
            and outcome["n"] == n and outcome.get("cofactor") is None
            and oracle(n) is None)


def fingerprint(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def diagnostic(outcome, method):
    if method in RESEARCH_METHODS:
        return dict(nodes=outcome["stats"]["nodes"], stats=outcome["stats"])
    return dict(work=outcome["work"])


def preload():
    # Width dispatch imports lazily. Do this before all controls or timing.
    import factoring_width_closure
    import factoring_direct_select


def run_controls():
    preload()
    prepared = cohort()
    totals = {method: dict(searches=0, positives=0, negatives=0, nodes=0)
              for method in METHODS}
    small_records, fresh_records = [], []
    for small, rows in ((True, [dict(n=n) for n in range(2, 1025)]),
                        (False, prepared)):
        for row in rows:
            n, outcomes = row["n"], {}
            expected = oracle(n)
            if not small:
                ensure((expected is None) == (row["family"] == "prime"),
                       "fresh family label does not match independent oracle")
            methods = METHODS if small or row["family"] != "prime" else RESEARCH_METHODS
            for method in methods:
                outcome = search(n, method)
                ensure(verify(n, outcome, method), f"verification failed for {n}/{method}")
                ensure((outcome["factor"] is None) == (expected is None),
                       f"factor/nonfactor oracle mismatch for {n}/{method}")
                totals[method]["searches"] += 1
                totals[method]["negatives" if expected is None else "positives"] += 1
                if method in RESEARCH_METHODS:
                    totals[method]["nodes"] += outcome["stats"]["nodes"]
                outcomes[method] = dict(factor=outcome["factor"], cofactor=outcome["cofactor"],
                                        result_sha256=fingerprint(outcome),
                                        **diagnostic(outcome, method))
            ensure(outcomes["width_52"]["nodes"] <= outcomes["count_first_rank_four"]["nodes"],
                   f"width node domination failed for {n}")
            record = dict(**row, expected_smallest_factor=expected, outcomes=outcomes)
            (small_records if small else fresh_records).append(record)
    invalid = 0
    for bad in (None, True, False, -1, 0, 1, 2.0, "2", [], {}):
        for method in METHODS:
            try:
                search(bad, method)
            except ValueError:
                invalid += 1
            else:
                raise ValueError("invalid N accepted")
    corruption = [None, {}, dict(n=15, factor=1, cofactor=15),
                  dict(n=15, factor=15, cofactor=1), dict(n=15, factor=3, cofactor=4),
                  dict(n=15, factor=True, cofactor=15), dict(n=True, factor=3, cofactor=5),
                  dict(n=21, factor=3, cofactor=5), dict(n=15, factor=3.0, cofactor=5),
                  dict(n=15, factor=3, cofactor=True)]
    for damaged in corruption:
        ensure(not positive_valid(15, damaged), "common checker accepted corrupt positive")
    ensure(positive_valid(15, dict(n=15, factor=3, cofactor=5)), "valid positive rejected")
    for method in REFERENCE_METHODS:
        ensure(not verify(15, dict(n=15, factor=None, cofactor=None), method),
               "reference checker accepted false negative")
    ensure([nextprime(x) for x in (-5, 0, 1, 2, 3, 4)] == [2, 2, 2, 2, 3, 5],
           "nextprime boundary failure")
    failed_rows = 0
    for malformed in (None, {}, [], {"factor": 3, "cofactor": 5, "n": 15}):
        kept = attach_result(dict(status="verification_failed"), malformed, "width_52")
        ensure(kept["status"] == "verification_failed", "failed row was lost")
        json.dumps(kept)
        failed_rows += 1
    kept = attach_result(dict(status="completed"), dict(n=15, factor=3, cofactor=5), "width_52")
    ensure(kept["status"] == "diagnostic_error", "malformed diagnostics were not retained")
    json.dumps(kept)
    return dict(schema_version=1, protocol=PROTOCOL,
                scope="larger certification confirmation and elementary-reference correctness",
                methods=list(METHODS), small_range=[2, 1024],
                checked_searches=sum(x["searches"] for x in totals.values()),
                width_node_dominances=len(small_records) + len(fresh_records),
                small_records_sha256=fingerprint(small_records), aggregate=totals,
                cohort=prepared, fresh_records=fresh_records,
                rejected_invalid_inputs=invalid, rejected_positive_corruptions=len(corruption),
                rejected_reference_false_negatives=len(REFERENCE_METHODS),
                malformed_failure_rows_retained=failed_rows + 1,
                reference_budgets=dict(fermat_steps=FERMAT_STEPS, rho_steps_per_constant=RHO_STEPS,
                                       rho_constants=list(RHO_CONSTANTS)),
                all_algorithms_receive="N alone; no family labels or precomputed factors")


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
    # All labels are constructed and checked before starting any algorithm timer.
    for row in prepared:
        ensure((oracle(row["n"]) is None) == (row["family"] == "prime"), "incorrect frozen label")
    rows, signatures = [], {}
    old_handler = signal.signal(signal.SIGALRM, alarm_handler)
    try:
        # Exclusive creation prevents accidental destruction of a prior raw run.
        with open(raw_path, "x") as raw_stream:
            for repetition in range(REPETITIONS):
                order = METHODS[repetition % len(METHODS):] + METHODS[:repetition % len(METHODS)]
                for method in order:
                    for row in prepared if method in RESEARCH_METHODS else composites:
                        record = timed_query(row, method, repetition)
                        if record["status"] == "completed":
                            key = method, row["n"]
                            digest = record["result_sha256"]
                            if key in signatures and signatures[key] != digest:
                                record.update(status="nondeterministic", error="deterministic output changed")
                            signatures[key] = digest
                        rows.append(record)
                        raw_stream.write(json.dumps(record, sort_keys=True) + "\n")
                        raw_stream.flush()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old_handler)
    return dict(schema_version=1, protocol=PROTOCOL,
                scope="fresh certification confirmation; elementary references on composites only",
                python=platform.python_version(), platform=platform.platform(),
                cohort=prepared, methods=list(METHODS), repetitions=REPETITIONS,
                method_order="cyclic rotation each repetition; fixed cohort order within each method",
                timeout_seconds=TIMEOUT_SECONDS,
                timeout_scope="search plus final verification; fingerprinting and serialization excluded",
                includes="research internal certification retained in search; separately timed final verification",
                excludes="imports, cohort construction, labels, fingerprints, diagnostics and serialization",
                positive_checker="same proper-factor multiplication check for all methods",
                negative_checker="research complete negative cover; references timed only on composites",
                no_claim="modern factoring competitiveness, literature novelty or an improved exponent",
                reference_budgets=dict(fermat_steps=FERMAT_STEPS, rho_steps_per_constant=RHO_STEPS,
                                       rho_constants=list(RHO_CONSTANTS)),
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
        ensure(args.output is not None, "timings require --output to retain complete records")
        ensure(not Path(args.output).exists(), "refusing to overwrite an existing timing result")
        raw_path = args.raw_output or str(Path(args.output).with_suffix(".raw.jsonl"))
        output = run_timings(raw_path)
    else:
        ensure(args.raw_output is None, "--raw-output requires --timings")
        output = cohort() if args.cohort else run_controls()
    encoded = json.dumps(output, indent=2, sort_keys=True) + "\n"
    if args.output:
        with open(args.output, "x" if args.timings else "w") as stream:
            stream.write(encoded)
    else:
        print(encoded, end="")
