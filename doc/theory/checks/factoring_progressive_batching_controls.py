"""Deterministic exactness, laziness and corruption controls; no timings.

The reused union kernel has its own signed-line, padding and prime-power
controls. Here the independent oracle and corruptions exercise chunk coverage,
complete search, real fallback, accounting, and separation of checking from
panel generation.
"""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

import factoring_progressive_batching as progressive
import factoring_global_batching as shared


EXTRA_INPUTS = (27, 45, 81, 105, 225, 315, 385, 1001, 65537, 131071, 1000003,
                1009 * 1013, 1009 * 1511, 3 ** 11, 5 ** 9, 3 * 1000003)


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def oracle(n):
    return next((d for d in range(2, isqrt(n) + 1) if n % d == 0), None)


def fingerprint(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def check_accounting(result):
    work, chunks = result["work"], result["chunks"]
    records = work["chunk_work"]
    ensure(len(records) == len(chunks) == work["chunks_prepared"] == work["batches_attempted"],
           "chunk attempt count differs")
    merged, totals = {}, Counter()
    for chunk, record in zip(chunks, records):
        rows = chunk["panels"]
        counts = [max(0, row["upper"] - row["lower"] + 1) for row in rows
                  if row["kind"] == "prime_exclusion"]
        total = sum(counts)
        size = isqrt(total - 1) + 1 if total else 0
        giant_bound = sum((count + size - 1) // size for count in counts) if size else 0
        ensure(record["panel_budget"] == chunk["panel_budget"] and record["intervals"] == len(rows),
               "chunk identity differs")
        ensure(record["prepared_panels"] == len(counts)
               and record["singleton_checks"] == len(rows) - len(counts), "panel work differs")
        ensure((record["layer_total"], record["baby_length"], record["giant_bound"])
               == (total, size, giant_bound), "planned chunk work differs")
        ensure(record["kernel"]["layer_total"] == total and record["kernel"]["layer_groups"] == len(counts),
               "kernel received different layers")
        for key, value in record["kernel"].items():
            merged[key] = max(merged.get(key, 0), value) if "max" in key else merged.get(key, 0) + value
        totals.update(prepared_panels=len(counts), singleton_checks=len(rows) - len(counts),
                      layer_total=total, baby_length_total=size, giant_bound_total=giant_bound,
                      chunks_excluded=record["status"] == "no_prime_factor")
    for key in ("prepared_panels", "singleton_checks", "layer_total", "baby_length_total",
                "giant_bound_total", "chunks_excluded"):
        ensure(work[key] == totals[key], "aggregate work differs: " + key)
    ensure(work["kernel"] == merged, "aggregate kernel counters differ")
    ensure(work["maximum_chunk_panels"] == max((len(c["panels"]) for c in chunks), default=0)
           and work["maximum_chunk_layers"] == max((c["layer_total"] for c in records), default=0),
           "maximum chunk work differs")


def run():
    counts, digest, extra_records = Counter(), sha256(), []
    saved_negative = saved_fallback = None
    for n in list(range(2, 1025)) + list(EXTRA_INPUTS):
        expected = oracle(n)
        result = progressive.factor(n)
        ensure(progressive.verify_result(n, result), "checker rejected complete result")
        ensure((result["factor"] is None) == (expected is None), "literal trial oracle disagrees")
        check_accounting(result)
        counts["complete_queries"] += 1
        counts["negative_results" if result["factor"] is None else "positive_results"] += 1
        if result["reason"] == "complete_prime_exclusion":
            intervals = [(row["left"], row["right"]) for chunk in result["chunks"] for row in chunk["panels"]]
            literal = [x for left, right in intervals for x in range(left, right + 1)]
            ensure(literal == list(range(2, isqrt(n) + 1)), "literal negative coverage has a gap")
            counts["literal_negative_covers"] += 1
            if n == 1000003:
                saved_negative = result
        if result["work"]["used_width_fallback"]:
            counts["actual_width_fallbacks"] += 1
            if result["factor"] is None:
                saved_fallback = n, result
        if n in EXTRA_INPUTS:
            extra_records.append(dict(n=n, factor=result["factor"], reason=result["reason"],
                                      chunk_sizes=[len(c["panels"]) for c in result["chunks"]],
                                      work=result["work"], result_sha256=fingerprint(result)))
        digest.update(json.dumps([n, result], sort_keys=True, separators=(",", ":")).encode())
    ensure(saved_negative is not None and saved_fallback is not None, "missing exclusion or real fallback")
    ensure(any(row["n"] == 65537 and row["reason"] == "width_fallback" for row in extra_records),
           "the small real fallback witness was not exercised")

    # A factor in the first interval must not cause any later geometry to run.
    original_prepare = progressive.prepare_panel
    visited = []
    def guard(panel, *args, **kwargs):
        visited.append((panel.left, panel.right))
        ensure(panel.left == 2 and panel.right == 3, "prepared a later panel before the first batch")
        return original_prepare(panel, *args, **kwargs)
    try:
        progressive.prepare_panel = guard
        early = progressive.factor(3 * 1000003)
        ensure(early["factor"] is not None and progressive.verify_result(3 * 1000003, early),
               "first-chunk factor was lost")
        ensure(visited == [(2, 3)] and early["work"]["batches_attempted"] == 1,
               "progressive preparation did not stop after the first chunk")
        counts["early_exit_guards"] += 1
    finally:
        progressive.prepare_panel = original_prepare

    n, good = 1000003, saved_negative
    corruptions = []
    for key, value in (("n", n + 2), ("schema_version", True), ("policy", "bad"),
                       ("factor", True), ("cofactor", 1), ("cofactor", False),
                       ("reason", "even"), ("fallback", {}), ("chunks", ())):
        bad = deepcopy(good)
        bad[key] = value
        corruptions.append(bad)
    for operation in (lambda x: x["chunks"].pop(),
                      lambda x: x["chunks"].pop(0),
                      lambda x: x["chunks"].reverse(),
                      lambda x: x["chunks"][1]["panels"].pop(),
                      lambda x: x["chunks"][1]["panels"].reverse(),
                      lambda x: x["chunks"][1]["panels"].__setitem__(1, x["chunks"][1]["panels"][0]),
                      lambda x: x["chunks"].append(dict(panel_budget=16, panels=[]))):
        bad = deepcopy(good)
        operation(bad)
        corruptions.append(bad)
    for key, value in (("panel_budget", True), ("panel_budget", 3), ("panels", ())):
        bad = deepcopy(good)
        bad["chunks"][0][key] = value
        corruptions.append(bad)
    for key, value in (("left", True), ("left", -1), ("right", -1), ("kind", "bad"),
                       ("normal", [0, 0]), ("normal", [2, 0]), ("normal", [-1, 0]),
                       ("normal", [True, 0]), ("normal", (1, 0)), ("normal", [1]),
                       ("lower", True), ("upper", False)):
        bad = deepcopy(good)
        bad["chunks"][1]["panels"][0][key] = value
        corruptions.append(bad)
    for key in ("lower", "upper"):
        for delta in (-1, 1):
            bad = deepcopy(good)
            bad["chunks"][1]["panels"][0][key] += delta
            corruptions.append(bad)
    for bad in corruptions + [None, {}, [], dict(n=n, factor=True, cofactor=n)]:
        ensure(not progressive.verify_result(n, bad), "corrupt progressive exclusion accepted")
        counts["rejected_result_corruptions"] += 1
    fallback_n, fallback = saved_fallback
    for key, value in (("roots", []), ("n", fallback_n + 2), ("factor", 2), ("closure", "peel_two")):
        bad = deepcopy(fallback)
        bad["fallback"][key] = value
        ensure(not progressive.verify_result(fallback_n, bad), "corrupted width fallback accepted")
        counts["rejected_fallback_corruptions"] += 1
    singleton = progressive.factor(17)
    bad = deepcopy(singleton)
    bad["chunks"][-1]["panels"][-1]["kind"] = "prime_exclusion"
    ensure(not progressive.verify_result(17, bad), "corrupt singleton interval accepted")
    counts["rejected_result_corruptions"] += 1
    for bad in (None, True, False, -1, 0, 1, 2.0, "2", [], {}):
        try:
            progressive.factor(bad)
        except ValueError:
            counts["rejected_malformed_inputs"] += 1
        else:
            raise RuntimeError("malformed factoring input accepted")
        ensure(not progressive.verify_result(bad, good), "checker accepted malformed N")

    def forbidden(*args, **kwargs):
        raise RuntimeError("negative checker invoked generation")
    targets = [(progressive, name) for name in ("factor", "prepare_panel", "batch_layer_union", "Panel", "width_factor")]
    targets += [(shared, name) for name in ("factor", "prepare_panel", "batch_layer_union", "minimum_width")]
    originals = [(module, name, getattr(module, name)) for module, name in targets]
    try:
        for module, name in targets:
            setattr(module, name, forbidden)
        ensure(progressive.verify_result(n, good), "independent negative checking failed")
        ignored = deepcopy(good)
        ignored["work"] = {"untrusted": True}
        ensure(progressive.verify_result(n, ignored), "checker trusts diagnostic counters")
        counts["generator_independence_controls"] += 2
    finally:
        for module, name, function in originals:
            setattr(module, name, function)
    return dict(schema_version=1, policy=progressive.POLICY, small_range=[2, 1024],
                controls=dict(counts), extra_inputs=list(EXTRA_INPUTS), extra_records=extra_records,
                real_fallback_n=fallback_n, early_exit_prepared_intervals=visited,
                deterministic_digest=digest.hexdigest(), timing_claim=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    options = parser.parse_args()
    encoded = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if options.output:
        options.output.write_text(encoded)
    else:
        print(encoded, end="")
