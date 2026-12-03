"""Deterministic bounded controls for shared global factoring batches.

All timing and full-cost comparative protocols belong to the separate harness.
"""
import argparse
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
from random import Random

import factoring_global_batching as global_search
from factoring_symbolic import Panel, lattice_for_residue

SEED = 20261204


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def divisor_oracle(n):
    return next((value for value in range(2, isqrt(n) + 1) if n % value == 0), None)


def prime(n):
    return n >= 2 and divisor_oracle(n) is None


def proper_prime_rows(n, layers, step):
    return [p for p in range(2, n) if n % p == 0 and prime(p)
            and any(0 <= a * p + b * (n // p) - c0 < step * count
                    and (a * p + b * (n // p) - c0) % step == 0
                    for a, b, c0, count in layers)]


def run():
    rng, counts, outcomes, examples = Random(SEED), Counter(), Counter(), {}
    digest = sha256()
    for n in list(range(2001)) + [10 ** exponent + delta for exponent in (10, 20, 50, 100)
                                 for delta in (-1, 0, 1)]:
        value = global_search.ceil_fifth_root(n)
        ensure(value == 0 if n == 0 else (value - 1) ** 5 < n <= value ** 5,
               "integer fifth root failed its defining inequality")
        counts["fifth_root_controls"] += 1
    for n in range(2, 1025):
        for partition in global_search.PARTITIONS:
            intervals = list(global_search.partition_intervals(n, partition))
            literal = [value for left, right in intervals for value in range(left, right + 1)]
            ensure(literal == list(range(2, isqrt(n) + 1)), "partition not an exact integer cover")
            ensure(all(left <= right for left, right in intervals), "empty integer bin")
            if partition == "fifth":
                j = global_search.ceil_fifth_root(n)
                for left, right in intervals:
                    original_left = 1 << (left.bit_length() - 1)
                    ensure(left == right or (right - left) * j <= original_left,
                           "relative panel-width bound failed")
            counts["partition_controls"] += 1
    for index in range(5000):
        n = rng.randrange(3, 512)
        step = rng.choice((1, 4, 16, 64))
        layers = []
        proper_primes = [p for p in range(2, n) if n % p == 0 and prime(p)]
        for row in range(rng.randrange(1, 8)):
            a, b = rng.randrange(-20, 21), rng.randrange(-20, 21)
            if not (a or b):
                a = 1
            count = rng.randrange(0, 70)
            if proper_primes and count and row == 0 and index % 2 == 0:
                p = rng.choice(proper_primes)
                c0 = a * p + b * (n // p) - step * rng.randrange(count)
            else:
                c0 = rng.randrange(-1000, 1001)
            layers.append((a, b, c0, count))
        if index % 5 == 0:
            layers.append(layers[0])
            counts["duplicate_layer_queries"] += 1
        alpha = rng.randrange(n)
        result = global_search.batch_layer_union(n, layers, step, alpha)
        truth = proper_prime_rows(n, layers, step)
        checked = global_search.verify_layer_union_exclusion(n, layers, step, alpha)
        if result["status"] == "factor":
            value = result["factor"]
            ensure(1 < value < n and n % value == 0, "invalid global factor")
        elif result["status"] == "no_prime_factor":
            ensure(not truth and checked, "incorrect or unchecked global prime exclusion")
            counts["checked_union_exclusions"] += 1
        if truth:
            ensure(not checked, "checker accepted a true proper-prime row")
            counts["rejected_true_prime_rows"] += 1
        for event in ("padding_collisions", "collision_localizations", "exact_collisions"):
            if result["work"].get(event):
                examples.setdefault(event, dict(n=n, layers=layers, step=step, alpha=alpha, result=result))
        outcomes[result["status"] + (":" + result["reason"] if result["reason"] else "")] += 1
        counts["generic_union_queries"] += 1
        digest.update(json.dumps([n, layers, step, alpha, result], sort_keys=True).encode())
    for n, layers, step, alpha, status, reason in [
            (17, [(1, 1, 0, 9)], 4, 2, "unresolved", "order"),
            (35, [(1, 1, 0, 9)], 4, 0, "unresolved", "base"),
            (35, [], 4, 0, "no_prime_factor", None),
            (35, [(1, 1, 10, 0)], 4, 2, "no_prime_factor", None)]:
        result = global_search.batch_layer_union(n, layers, step, alpha)
        ensure((result["status"], result["reason"]) == (status, reason), "explicit edge case failed")
        counts["explicit_union_edges"] += 1
    policies = [(partition, direction) for partition in global_search.PARTITIONS
                for direction in global_search.DIRECTIONS]
    extra = [65537, 1000003, 1000000007, 2147483647, 1009 * 1013, 1009 * 1511,
             1000003 * 1000033, 3 ** 9, 5 ** 8, 3 * 5 * 7 * 11]
    complete_records, saved_negative, saved_fallback = [], None, None
    for n in list(range(2, 257)) + extra:
        expected = divisor_oracle(n)
        for partition, direction in policies:
            result = global_search.factor(n, partition, direction)
            ensure(global_search.verify_result(n, result), "complete checker rejected result")
            ensure((result["factor"] is None) == (expected is None), "complete search/oracle disagreement")
            if result["factor"] is None and result["reason"] == "complete_prime_exclusion" and any(
                    row["kind"] == "prime_exclusion" for row in result["panels"]):
                saved_negative = n, result
            if result["work"]["used_width_fallback"]:
                saved_fallback = n, result
                counts["real_fallbacks"] += 1
            row = dict(n=n, partition=partition, direction=direction, factor=result["factor"],
                       cofactor=result["cofactor"], work=result["work"], reason=result["reason"])
            complete_records.append(row)
            digest.update(json.dumps(result, sort_keys=True).encode())
            counts["complete_policy_queries"] += 1
    ensure(saved_negative is not None and saved_fallback is not None, "missing whole-search proof or fallback")
    n, result = saved_negative
    corruptions = []
    for key, value in [("n", n + 2), ("schema_version", True), ("partition", "bad"),
                       ("direction", "bad"), ("reason", "even"), ("cofactor", 1)]:
        bad = deepcopy(result)
        bad[key] = value
        corruptions.append(bad)
    bad = deepcopy(result)
    bad["panels"] = bad["panels"][:-1]
    corruptions.append(bad)
    position = next(i for i, row in enumerate(result["panels"]) if row["kind"] == "prime_exclusion")
    for key, value in [("left", -1), ("right", -1), ("kind", "bad"), ("normal", [0, 0]),
                       ("normal", [2, 2]), ("lower", True), ("upper", False)]:
        bad = deepcopy(result)
        bad["panels"][position][key] = value
        corruptions.append(bad)
    for key in ("lower", "upper"):
        bad = deepcopy(result)
        bad["panels"][position][key] += 1
        corruptions.append(bad)
    for bad in corruptions + [None, {}, [], dict(n=n, factor=True, cofactor=n)]:
        ensure(not global_search.verify_result(n, bad), "corrupt global certificate accepted")
        counts["rejected_corruptions"] += 1
    fnames = ("factor", "partition_intervals", "prepare_panel", "batch_layer_union", "minimum_width", "line_factor")
    saved = {name: getattr(global_search, name) for name in fnames}
    def forbidden(*args, **kwargs):
        raise RuntimeError("checker called the generator")
    try:
        for name in fnames:
            setattr(global_search, name, forbidden)
        ensure(global_search.verify_result(n, result), "independent global checking failed")
        counts["generator_independence_controls"] += 1
    finally:
        for name, function in saved.items():
            setattr(global_search, name, function)
    n, fallback = saved_fallback
    damaged = deepcopy(fallback)
    damaged["fallback"]["roots"] = []
    ensure(not global_search.verify_result(n, damaged), "corrupted width fallback accepted")
    counts["rejected_corruptions"] += 1
    malformed = [(2, [(1, 1, 0, 1)], 4, 1), (35, [(0, 0, 0, 1)], 4, 2),
                 (35, [(1, 1, 0, -1)], 4, 2), (35, [(1, 1, True, 1)], 4, 2),
                 (35, [(1, 1, 0)], 4, 2), (35, None, 4, 2), (35, [], 0, 2),
                 (35, [], True, 2), (35, [], 4, -1), (35, [], 4, 35), (35, [], 4, True)]
    for args in malformed:
        try:
            global_search.batch_layer_union(*args)
        except ValueError:
            counts["rejected_malformed_unions"] += 1
        else:
            raise RuntimeError("malformed union accepted")
        ensure(not global_search.verify_layer_union_exclusion(*args), "checker accepted malformed union")
    for bad in (None, True, False, -1, 0, 1, 2.0, "2", [], {}):
        for partition, direction in policies:
            try:
                global_search.factor(bad, partition, direction)
            except ValueError:
                counts["rejected_malformed_searches"] += 1
            else:
                raise RuntimeError("malformed complete search accepted")
    for partition, direction in (("bad", "width"), ("fifth", "bad")):
        try:
            global_search.factor(101, partition, direction)
        except ValueError:
            counts["rejected_malformed_searches"] += 1
        else:
            raise RuntimeError("unknown policy accepted")
    ensure(all(key in examples for key in ("padding_collisions", "collision_localizations", "exact_collisions")),
           "missing collision branch coverage")
    return dict(schema_version=1, seed=SEED, controls=dict(counts), outcomes=dict(outcomes),
                examples=examples, complete_small_range=[2, 256], policies=policies,
                extra_inputs=extra, complete_records=complete_records,
                deterministic_digest=digest.hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    options = parser.parse_args()
    text = json.dumps(run(), sort_keys=True, indent=2) + "\n"
    if options.output:
        options.output.write_text(text)
    else:
        print(text, end="")
