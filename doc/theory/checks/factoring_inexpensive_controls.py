"""Frozen follow-up comparing inexpensive curves and progressive sharing."""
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
from factoring_progressive_batching import factor as progressive_factor, verify_result as verify_progressive
from factoring_hyperbola_search import factor as curve_factor, verify_result as verify_curve
from factoring_cheap_hyperbola_search import factor as cheap_factor, verify_result as verify_cheap
from factoring_peeling_search import factor as width_factor, verify_result as verify_width
from factoring_confirmation_controls import (REFERENCES, REFERENCE_METHODS, FERMAT_STEPS,
    RHO_STEPS, RHO_CONSTANTS, ensure, valid_n, oracle, nextprime, positive_valid,
    cohort as confirmation_cohort, old_cohort, selection_cohort)
from factoring_batching_controls import cohort as batching_cohort
from factoring_global_search_controls import cohort as global_cohort

RESEARCH_METHODS=("local_bsgs","global_dyadic_width","progressive_dyadic",
                  "width_52","width_hyperbola","width_cheap_hyperbola")
METHODS=RESEARCH_METHODS+REFERENCE_METHODS
EXPONENTS=(10,13,16,19)
REPETITIONS,TIMEOUT_SECONDS=5,5
PROTOCOL="doc/theory/factoring-inexpensive-protocol.md"
FROZEN_INPUTS=((10, 'close_balanced', 8929747), (10, 'separated_balanced', 8573291), (10, 'prime', 8932589), (10, 'unbalanced', 10352347), (13, 'close_balanced', 103461497), (13, 'separated_balanced', 137357939), (13, 'prime', 103464323), (13, 'unbalanced', 173854771), (16, 'close_balanced', 4560550853), (16, 'separated_balanced', 6716786977), (16, 'prime', 4560553693), (16, 'unbalanced', 8741428133), (19, 'close_balanced', 276967328629), (19, 'separated_balanced', 414486779129), (19, 'prime', 276967331453), (19, 'unbalanced', 211259452309))


def cohort():
    rows=[]
    for e in EXPONENTS:
        p,q=nextprime(2**e+1597),nextprime(2**e+2371)
        values=(("close_balanced",p*q),("separated_balanced",p*nextprime(3*2**(e-1)+1733)),
                ("prime",nextprime(p*q+2819)),
                ("unbalanced",nextprime(2**(e//2)+263)*nextprime(2**(3*e//2)+947)))
        rows.extend(dict(exponent=e,family=family,n=n) for family,n in values)
    ensure(tuple((r["exponent"],r["family"],r["n"]) for r in rows)==FROZEN_INPUTS,"frozen input differs")
    ns={r["n"] for r in rows}
    ensure(len(ns)==16,"duplicate input")
    for previous in (confirmation_cohort(),old_cohort(),selection_cohort(),batching_cohort(),global_cohort()):
        ensure(not ns.intersection(r["n"] for r in previous),"prior cohort overlap")
    return rows


def search(n,method):
    valid_n(n)
    if method=="local_bsgs": return local_factor(n)
    if method=="global_dyadic_width": return global_factor(n,partition="dyadic",direction="width")
    if method=="progressive_dyadic": return progressive_factor(n)
    if method=="width_52": return width_factor(n,closure="width_52",selector="rank")
    if method=="width_hyperbola": return curve_factor(n)
    if method=="width_cheap_hyperbola": return cheap_factor(n)
    ensure(method in REFERENCES,"unknown method")
    return REFERENCES[method](n)


def verify(n,outcome,method):
    if type(n) is not int or n<2 or method not in METHODS or type(outcome) is not dict: return False
    if outcome.get("factor") is not None: return positive_valid(n,outcome)
    checkers={"local_bsgs":verify_local,"global_dyadic_width":verify_global,
              "progressive_dyadic":verify_progressive,"width_52":verify_width,
              "width_hyperbola":verify_curve,"width_cheap_hyperbola":verify_cheap}
    if method in checkers: return checkers[method](n,outcome)
    return (type(outcome.get("n")) is int and outcome["n"]==n
            and outcome.get("cofactor") is None and oracle(n) is None)


def fingerprint(value):
    return sha256(json.dumps(value,sort_keys=True,separators=(",",":")).encode()).hexdigest()


def diagnostic(outcome,method):
    return dict(stats=outcome["stats"]) if method=="width_52" else dict(work=outcome["work"])


def preload():
    pass  # All compared modules have been imported before the clock starts.


def run_controls():
    prepared=cohort()
    records=[]
    for n in list(range(2,257))+[27,45,81,105,225,315,385,1001,1009*2003,1000003]:
        expected=oracle(n)
        for method in METHODS:
            outcome=search(n,method)
            ensure(verify(n,outcome,method),"complete result rejected")
            ensure((outcome["factor"] is None)==(expected is None),"trial mismatch")
            records.append(dict(n=n,method=method,result_sha256=fingerprint(outcome)))
    rejected=0
    for bad in (None,True,False,-1,0,1,2.0,"2",[],{}):
        for method in METHODS:
            try: search(bad,method)
            except ValueError: rejected+=1
            else: raise ValueError("invalid input accepted")
    return dict(schema_version=1,protocol=PROTOCOL,complete_searches=len(records),
                result_sha256=fingerprint(records),rejected_invalid_inputs=rejected,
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
                includes="panel and chunk preparation, direct candidate screening, failed attempts, LLL for old curve policy, order checks, polynomial work, recovery, fallback, final verification",
                excludes="imports, input generation, labels, fingerprints, diagnostics, serialization",
                positive_checker="identical strict proper-factor multiplication check",
                negative_checker="complete global or chunk exclusions, width covers or independently checked hyperbola covers",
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
