"""Literal-oracle controls for width-layer baby-step/giant-step exclusion.

Normal and optimized Python produce the same deterministic record. Controls
include prime powers and composite cofactors; no timing claims are made here.
"""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
from random import Random
import sys

import factoring_layer_bsgs as bridge
from factoring_symbolic import Panel, lattice_for_residue

SEED = 20261203


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def prime(value):
    return value >= 2 and all(value % d for d in range(2, isqrt(value) + 1))


def prime_rows(n, a, b, c0, step, count):
    return [p for p in range(2, n) if n % p == 0 and prime(p)
            and 0 <= a * p + b * (n // p) - c0 < step * count
            and (a * p + b * (n // p) - c0) % step == 0]


def run():
    rng, counts, outcomes, examples = Random(SEED), Counter(), Counter(), {}
    digest = sha256()
    # All values collide under Python integer hashing; lookup uses comparisons.
    hash_period = sys.hash_info.modulus
    collision_values = [index * hash_period for index in range(257)]
    ensure(len({hash(value) for value in collision_values}) == 1, "missing genuine hash collisions")
    shuffled_values = collision_values[::2] + collision_values[1::2]
    sorted_pairs = sorted((value, index) for index, value in enumerate(shuffled_values))
    for target in collision_values + [value + 1 for value in collision_values]:
        expected = next((index for index, value in enumerate(shuffled_values) if value == target), None)
        ensure(bridge.sorted_baby_index(sorted_pairs, target) == expected,
               "sorted lookup disagrees with literal scan on hash-collision values")
        counts["hash_collision_lookup_controls"] += 1
    for unused in range(3000):
        n = rng.randrange(3, 1000)
        first = [rng.randrange(n) for i in range(rng.randrange(1, 40))]
        second = [rng.randrange(n) for i in range(rng.randrange(1, 40))]
        got = bridge.polynomial_multiply(first, second, n)
        literal = [sum(first[j] * second[i - j] for j in range(len(first))
                       if 0 <= i - j < len(second)) % n
                   for i in range(len(first) + len(second) - 1)]
        ensure(got == literal, "packed product disagrees with literal convolution")
        counts["polynomial_oracles"] += 1
        beta = rng.randrange(1, n)
        if gcd(beta, n) == 1:
            steps = rng.randrange(1, 40)
            got = bridge.geometric_evaluate(first, beta, steps, n)
            literal = [sum(c * pow(beta, i * j, n) for j, c in enumerate(first)) % n
                       for i in range(steps)]
            ensure(got == literal, "Bluestein values disagree with independent direct evaluation")
            counts["geometric_evaluation_oracles"] += 1
        roots = [rng.randrange(n) for i in range(rng.randrange(0, 20))]
        polynomial = bridge.product_polynomial(roots, n)
        at = rng.randrange(n)
        evaluation = sum(c * pow(at, i, n) for i, c in enumerate(polynomial)) % n
        product = 1
        for root in roots:
            product = product * (at - root) % n
        ensure(evaluation == product, "product tree disagrees with direct product")
        counts["product_tree_oracles"] += 1
    for n in range(3, 512, 2):
        divisors = [p for p in range(2, n) if n % p == 0 and prime(p)]
        for index in range(35):
            a, b = rng.randrange(-20, 21), rng.randrange(-20, 21)
            if not (a or b):
                a = 1
            step, count = rng.choice([1, 4, 16, 64, 256]), rng.randrange(1, 300)
            if divisors and index % 2 == 0:
                p = rng.choice(divisors)
                c0 = a * p + b * (n // p) - step * rng.randrange(count)
            else:
                c0 = rng.randrange(-1000, 1001)
            alpha = rng.choice([0, 1, 2, 3, 5, 7, 11, n - 1]) % n
            args = n, a, b, c0, step, count, alpha
            result = bridge.batch_layers(*args)
            truth = prime_rows(n, a, b, c0, step, count)
            if result["status"] == "factor":
                factor = result["factor"]
                ensure(1 < factor < n and n % factor == 0, "invalid positive factor")
            if result["status"] == "no_prime_factor":
                ensure(not truth, "a true proper prime-divisor row was excluded")
                ensure(bridge.verify_layer_exclusion(*args), "separate checker rejected a correct exclusion")
                counts["checked_layer_exclusions"] += 1
            elif truth:
                ensure(not bridge.verify_layer_exclusion(*args), "checker accepted a true prime row")
                counts["rejected_false_layer_exclusions"] += 1
            counts["true_prime_rows"] += bool(truth)
            counts["signed_negative_exponents"] += a + b * n - c0 < 0
            counts["prime_power_queries"] += bool(divisors) and len(divisors) == 1
            counts["composite_cofactor_queries"] += any(not prime(n // p) for p in divisors)
            outcomes[result["status"] + (":" + result["reason"] if result["reason"] else "")] += 1
            for field in ("padding_collisions", "collision_localizations", "exact_collisions"):
                if result["work"].get(field):
                    examples.setdefault(field, dict(query=list(args), result=result))
            digest.update(json.dumps([args, result], sort_keys=True).encode())
            counts["generic_layer_queries"] += 1
    saved = None
    for n in range(3, 1024, 2):
        top = isqrt(n)
        for left in [2, 4, 8, 16, 32]:
            right = min(top, 2 * left - 1)
            if right <= left:
                continue
            for modulus in [2, 4, 8, 16]:
                for residue in range(1, modulus, 2):
                    panel = Panel(n, left, right, lattice_for_residue(n, modulus, residue))
                    result = bridge.close_panel_bsgs(panel)
                    if result["status"] == "factor":
                        ensure(1 < result["factor"] < n and n % result["factor"] == 0, "invalid panel factor")
                    if result["status"] == "no_prime_factor":
                        ensure(not any(n % p == 0 and prime(p) and p % modulus == residue
                                       for p in range(left, right + 1)), "panel exclusion lost a prime divisor")
                        ensure(bridge.verify_panel_exclusion(panel, result["certificate"]),
                               "physical projection checker rejected a correct certificate")
                        saved = panel, result["certificate"]
                        counts["checked_panel_exclusions"] += 1
                    outcomes["panel:" + result["status"]] += 1
                    digest.update(json.dumps([n, left, right, modulus, residue, result], sort_keys=True).encode())
                    counts["panel_queries"] += 1
    ensure(saved is not None, "missing negative certificate control")
    panel, certificate = saved
    corruptions = []
    for key in ("lower", "upper", "schema_version"):
        bad = deepcopy(certificate)
        bad[key] += 1
        corruptions.append(bad)
    for key in ("lower", "upper", "alpha", "schema_version"):
        bad = deepcopy(certificate)
        bad[key] = True
        corruptions.append(bad)
    for direction in ([0, 0], [True, 1], [2, 2], [1], "bad"):
        bad = deepcopy(certificate)
        bad["direction"] = direction
        corruptions.append(bad)
    bad = deepcopy(certificate)
    bad["panel"][0] += 2
    corruptions.append(bad)
    bad = deepcopy(certificate)
    bad["alpha"] = panel.n
    corruptions.append(bad)
    bad = deepcopy(certificate)
    bad["extra"] = 0
    corruptions.append(bad)
    for bad in corruptions + [None, [], {}]:
        ensure(not bridge.verify_panel_exclusion(panel, bad), "corrupted panel certificate accepted")
        counts["rejected_corruptions"] += 1
    original = bridge.batch_layers, bridge.minimum_width, bridge.line_factor
    def forbidden(*args, **kwargs):
        raise RuntimeError("verifier called generator")
    try:
        bridge.batch_layers = bridge.minimum_width = bridge.line_factor = forbidden
        ensure(bridge.verify_panel_exclusion(panel, certificate), "independent checker failed")
        counts["generator_independence_controls"] += 1
    finally:
        bridge.batch_layers, bridge.minimum_width, bridge.line_factor = original
    valid = [101, 2, -3, -19, 4, 29, 2]
    bad_inputs = []
    for index in range(len(valid)):
        for bad in (True, 1.5, None):
            case = valid.copy()
            case[index] = bad
            bad_inputs.append(case)
    for index, bad in [(0, 2), (4, 0), (4, -4), (5, -1), (6, -1), (6, 101)]:
        case = valid.copy()
        case[index] = bad
        bad_inputs.append(case)
    bad_inputs.append([101, 0, 0, 0, 1, 1, 2])
    for args in bad_inputs:
        try:
            bridge.batch_layers(*args)
        except ValueError:
            counts["rejected_invalid_inputs"] += 1
        else:
            raise RuntimeError("invalid layer input accepted")
        ensure(not bridge.verify_layer_exclusion(*args), "checker accepted malformed inputs")
    for args, expected in [((17, 1, 1, 0, 4, 9, 2), "order"),
                           ((35, 1, 1, 0, 4, 9, 0), "base")]:
        result = bridge.batch_layers(*args)
        ensure(result["status"] == "unresolved" and result["reason"] == expected,
               "low-order or nonunit fallback was suppressed")
        counts["explicit_fallback_controls"] += 1
    ensure(all(key in examples for key in ("padding_collisions", "collision_localizations", "exact_collisions")),
           "missing a collision edge condition")
    return dict(schema_version=1, seed=SEED, controls=dict(counts), outcomes=dict(outcomes),
                examples=examples, deterministic_digest=digest.hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    options = parser.parse_args()
    record = json.dumps(run(), sort_keys=True, indent=2) + "\n"
    if options.output:
        options.output.write_text(record)
    else:
        print(record, end="")
