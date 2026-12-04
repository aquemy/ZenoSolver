"""Frozen complete-search comparison of sharing, geometry and curve closure."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import platform
import signal
from statistics import median
from time import perf_counter

from factoring_batching_search import factor as local_factor, verify_result as verify_local
from factoring_global_batching import factor as global_factor, verify_result as verify_global
from factoring_hyperbola_search import factor as curve_factor, verify_result as verify_curve
from factoring_peeling_search import factor as width_factor, verify_result as verify_width
from factoring_confirmation_controls import (REFERENCES, REFERENCE_METHODS, FERMAT_STEPS,
    RHO_STEPS, RHO_CONSTANTS, ensure, valid_n, oracle, nextprime, positive_valid,
    cohort as confirmation_cohort, old_cohort, selection_cohort)
from factoring_batching_controls import cohort as batching_cohort

RESEARCH_METHODS = ("local_bsgs", "global_dyadic_width", "global_fifth_width",
                    "global_fifth_coordinate", "width_52", "width_hyperbola")
METHODS = RESEARCH_METHODS + REFERENCE_METHODS
EXPONENTS = (10, 13, 16, 19)
REPETITIONS, TIMEOUT_SECONDS = 5, 5
PROTOCOL = "doc/theory/factoring-global-protocol.md"
FROZEN_INPUTS = ((10, 'close_balanced', 2535931), (10, 'separated_balanced', 2799547), (10, 'prime', 2537237), (10, 'unbalanced', 6333751), (13, 'close_balanced', 76910773), (13, 'separated_balanced', 109222349), (13, 'prime', 76912091), (13, 'unbalanced', 117003863), (16, 'close_balanced', 4372200953), (16, 'separated_balanced', 6511282493), (16, 'prime', 4372202287), (16, 'unbalanced', 7029822361), (19, 'close_balanced', 275504216569), (19, 'separated_balanced', 412881448853), (19, 'prime', 275504217883), (19, 'unbalanced', 180657342529))


def cohort():
    rows = []
    for exponent in EXPONENTS:
        p, q = nextprime(2 ** exponent + 347), nextprime(2 ** exponent + 811)
        values = (("close_balanced", p*q),
                  ("separated_balanced", p*nextprime(3*2**(exponent-1)+503)),
                  ("prime", nextprime(p*q+1297)),
                  ("unbalanced", nextprime(2**(exponent//2)+157)
                   * nextprime(2**(3*exponent//2)+389)))
        rows.extend(dict(exponent=exponent, family=family, n=n) for family,n in values)
    ensure(tuple((r["exponent"],r["family"],r["n"]) for r in rows) == FROZEN_INPUTS,
           "cohort differs from frozen manifest")
    integers = {r["n"] for r in rows}
    ensure(len(integers) == 16, "duplicate input")
    for previous in (confirmation_cohort(), old_cohort(), selection_cohort(), batching_cohort()):
        ensure(not integers.intersection(r["n"] for r in previous), "cohort overlap")
    return rows


def search(n, method):
    valid_n(n)
    if method == "local_bsgs":
        return local_factor(n)
    if method == "global_dyadic_width":
        return global_factor(n, partition="dyadic", direction="width")
    if method == "global_fifth_width":
        return global_factor(n, partition="fifth", direction="width")
    if method == "global_fifth_coordinate":
        return global_factor(n, partition="fifth", direction="coordinate")
    if method == "width_52":
        return width_factor(n, closure="width_52", selector="rank")
    if method == "width_hyperbola":
        return curve_factor(n)
    ensure(method in REFERENCES, "unknown comparison method")
    return REFERENCES[method](n)


def verify(n, outcome, method):
    if type(n) is not int or n<2 or method not in METHODS or type(outcome) is not dict:
        return False
    if outcome.get("factor") is not None:
        return positive_valid(n,outcome)
    if method == "local_bsgs":
        return verify_local(n,outcome)
    if method.startswith("global_"):
        return verify_global(n,outcome)
    if method == "width_52":
        return verify_width(n,outcome)
    if method == "width_hyperbola":
        return verify_curve(n,outcome)
    return (type(outcome.get("n")) is int and outcome["n"]==n
            and outcome.get("cofactor") is None and oracle(n) is None)


def fingerprint(value):
    return sha256(json.dumps(value,sort_keys=True,separators=(",",":")).encode()).hexdigest()


def diagnostic(outcome, method):
    return dict(stats=outcome["stats"]) if method=="width_52" else dict(work=outcome["work"])


def preload():
    import factoring_hyperbola_closure
    import factoring_width_closure
    import factoring_layer_bsgs
    import factoring_global_batching


def run_controls():
    preload()
    prepared = cohort()
    records, negatives, counts = [], [], {method:0 for method in METHODS}
    for n in range(2,257):
        expected = oracle(n)
        outcomes = {}
        for method in METHODS:
            result = search(n,method)
            ensure(verify(n,result,method), f"invalid result {n}/{method}")
            ensure((result["factor"] is None)==(expected is None), f"oracle mismatch {n}/{method}")
            counts[method] += 1
            outcomes[method] = fingerprint(result)
            if expected is None and n>3 and method in RESEARCH_METHODS:
                negatives.append((n,method,result))
        records.append(dict(n=n,outcomes=outcomes))
    additional=[]
    for n in (27,45,81,105,225,315,385,1001,1009*2003,1000003,2000003,10000019):
        expected = oracle(n)
        for method in RESEARCH_METHODS:
            result = search(n,method)
            ensure(verify(n,result,method), "integration verification failed")
            ensure((result["factor"] is None)==(expected is None), "integration oracle mismatch")
            additional.append(dict(n=n,method=method,result_sha256=fingerprint(result),
                                   **diagnostic(result,method)))
            if expected is None:
                negatives.append((n,method,result))
    rejected=corrupted=0
    for bad in (None,True,False,-1,0,1,2.0,"2",[],{}):
        for method in METHODS:
            try:
                search(bad,method)
            except ValueError:
                rejected += 1
            else:
                raise ValueError("malformed N accepted")
    for n,method,result in negatives:
        if n<200 and n not in (5,17):
            continue
        damaged=deepcopy(result)
        damaged["n"]+=2
        ensure(not verify(n,damaged,method), "changed N accepted")
        corrupted+=1
        damaged=deepcopy(result)
        key="panels" if method=="local_bsgs" or method.startswith("global_") else "roots"
        # A fallback is checked by its own full cover instead of the attempted panels.
        if damaged.get("fallback") is not None:
            damaged["fallback"]["roots"]=[]
        else:
            damaged[key]=[]
        ensure(not verify(n,damaged,method), "incomplete negative cover accepted")
        corrupted+=1
    curve_records=[r for r in additional if r["method"]=="width_hyperbola"]
    ensure(any(r["work"]["hyperbola_attempts"] for r in curve_records), "curve integration never attempted")
    # Corrupt an actual accepted nonlinear leaf inside a complete prime proof.
    # A wrapper that skipped the local checker must fail these controls.
    curve_negative = next(result for n,method,result in negatives
                          if n==1000003 and method=="width_hyperbola")
    def nonlinear_leaf(result):
        pending=list(result["roots"])
        while pending:
            node=pending.pop()
            if node["kind"]=="hyperbola":
                return node["certificate"]
            pending.extend(node.get("children",[]))
        raise ValueError("complete prime control has no nonlinear leaf")
    for mutation in ("coefficients", "levels", "panel", "budget"):
        damaged=deepcopy(curve_negative)
        certificate=nonlinear_leaf(damaged)
        if mutation=="coefficients":
            certificate["coefficients"]=[0,0,0,0]
        elif mutation=="levels":
            certificate["levels"]=certificate["levels"]+[10**9]
        elif mutation=="panel":
            certificate["panel"][0]+=2
        else:
            certificate["level_budget"]=51
        ensure(not verify(1000003,damaged,"width_hyperbola"), "corrupt nonlinear leaf accepted")
        corrupted+=1
    return dict(schema_version=1,protocol=PROTOCOL,small_range=[2,256],
                checked_small_searches=sum(counts.values()),per_method=counts,
                small_results_sha256=fingerprint(records),additional_controls=additional,
                rejected_invalid_inputs=rejected,rejected_result_corruptions=corrupted,
                cohort=prepared,all_algorithms_receive="N alone")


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
                includes="partition, width, failed curve attempts, LLL, order checks, polynomial work, recovery, fallback, final verification",
                excludes="imports, input generation, labels, fingerprints, diagnostics, serialization",
                positive_checker="identical strict proper-factor multiplication check",
                negative_checker="complete shared prime exclusion, width cover or independently checked hyperbola cover",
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
