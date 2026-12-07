"""Exact controls for polynomial-level closure; no timing or novelty claims."""
import argparse
from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from math import isqrt
from random import Random

from factoring_quadratic_closure import (close_panel_quadratic, integer_polynomial_roots,
    polynomial_value, quadratic_range, recover_quadratic_factors, sign_runs,
    verify_quadratic_cover)
from factoring_quadratic_support import QuadraticSupport
from factoring_quadratic_support_controls import literal
from factoring_symbolic import Panel, lattice_for_residue
from factoring_line_peeling import identity, triangle_vertices
from factoring_width_closure import minimum_width


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def rational(value):
    return [value.numerator, value.denominator]


def root_controls():
    checked = 0
    for polynomial in product(range(-3, 4), repeat=4):
        if not any(polynomial):
            continue
        expected = [x for x in range(-15, 16) if polynomial_value(polynomial, x) == 0]
        ensure(integer_polynomial_roots(polynomial, -15, 15) == expected, "exhaustive cubic mismatch")
        checked += 1
    rng = Random(202612031)
    for _ in range(1000):
        polynomial = [rng.randrange(-1000, 1001) for _ in range(4)]
        lo, hi = sorted((rng.randrange(-100, 101), rng.randrange(-100, 101)))
        expected = [x for x in range(lo, hi + 1) if polynomial_value(polynomial, x) == 0]
        ensure(integer_polynomial_roots(polynomial, lo, hi) == expected, "signed cubic mismatch")
        observed = [(x, sign) for first, last, sign in sign_runs(polynomial, lo, hi)
                    for x in range(first, last + 1)]
        ensure(observed == [(x, (polynomial_value(polynomial, x) > 0)
                            - (polynomial_value(polynomial, x) < 0)) for x in range(lo, hi + 1)],
               "sign partition mismatch")
        checked += 1
    large = 0
    for bits in (20, 64, 128, 256, 512):
        a, b, c = 2 ** bits + 3, -2 ** (bits - 1) + 1, 17
        polynomial = (-a * b * c, a * b + a * c + b * c, -a - b - c, 1)
        ensure(integer_polynomial_roots(polynomial, -2 ** (bits + 1), 2 ** (bits + 1))
               == sorted([a, b, c]), "large cubic roots mismatch")
        repeated = (a * a, -2 * a, 1)
        ensure(integer_polynomial_roots(repeated, -2 ** (bits + 1), 2 ** (bits + 1)) == [a],
               "repeated large root mismatch")
        large += 2
    return dict(exhaustive_and_random_polynomials=checked, signed_sign_partitions=1000,
                large_translated_and_repeated_polynomials=large,
                maximum_root_coordinate_bits=514)


def physical_controls():
    cases = set()
    for n in (15, 21, 35, 77, 143, 221, 391, 667, 899, 1763, 10403):
        end = isqrt(n)
        for m in (4, 16, 64, 256):
            residues = {1, 3, m - 1}
            residues.update(x % m for x in range(3, end + 1, 2) if n % x == 0)
            for r in residues:
                for left, right in ((2, min(17, end)), (max(2, end // 2), end)):
                    if left < right:
                        cases.add((n, m, r, left, right))
    closed = nonlinear = points = factors = corrupted = 0
    fingerprint = []
    for n, m, r, left, right in sorted(cases):
        panel = Panel(n, left, right, lattice_for_residue(n, m, r))
        expected = literal(n, left, right, m, r)
        # The generator, checker, and recovery must not call a floor-count oracle.
        panel.count = lambda *args, **kwargs: (_ for _ in ()).throw(RuntimeError("count oracle used"))
        result = close_panel_quadratic(panel)
        if result["status"] == "unresolved":
            fingerprint.append([n, m, r, left, right, "unresolved"])
            continue
        certificate = result["certificate"]
        ensure(verify_quadratic_cover(panel, certificate), "generated certificate rejected")
        closed += 1
        nonlinear += certificate["coefficients"][2] != 0
        a, b, c, d = certificate["coefficients"]
        for x, y in expected:
            u = (x - r) // m
            v = (y - panel.lattice.ybase - m * panel.lattice.slope * u) // (m * m)
            value = a + b * u + c * u * u + d * v
            ensure(value % m == 0 and value // m in certificate["levels"], "uncovered literal point")
            points += 1
        wanted = [x for x in range(left, right + 1) if 1 < x < n and n % x == 0
                  and panel.lattice.contains(x, n // x)]
        actual = recover_quadratic_factors(panel, certificate)
        ensure(actual == wanted, "factor recovery differs from division oracle")
        factors += len(actual)
        fingerprint.append([n, m, r, left, right, certificate, actual])
        mutations = []
        bad = deepcopy(certificate); bad["coefficients"] = [m, 0, 0, 0]; mutations.append(bad)
        bad = deepcopy(certificate); bad["coefficients"][0] += 1; mutations.append(bad)
        bad = deepcopy(certificate); bad["levels"] = certificate["levels"] + [10 ** 20]; mutations.append(bad)
        bad = deepcopy(certificate); bad["panel"][0] += 2; mutations.append(bad)
        bad = deepcopy(certificate); bad["level_budget"] = True; mutations.append(bad)
        if certificate["levels"]:
            bad = deepcopy(certificate); bad["levels"] = certificate["levels"][1:]; mutations.append(bad)
        for bad in mutations:
            ensure(not verify_quadratic_cover(panel, bad), "corrupted certificate accepted")
            corrupted += 1
    from hashlib import sha256
    return dict(panels=len(cases), closed=closed, nonlinear_certificates=nonlinear,
                independently_enumerated_supported_points=points, recovered_factors=factors,
                rejected_corruptions=corrupted,
                outcomes_sha256=sha256(json.dumps(fingerprint, sort_keys=True, separators=(",", ":")).encode()).hexdigest())


def separation_family():
    records = []
    for j in (3, 4, 6, 8, 10, 12, 14, 16):
        m, root = 4 ** j, 2 ** j
        n, center, half = 3 * root * m ** 5 + 1, m * m, m * root // 8
        panel = Panel(n, center - half, center + half, lattice_for_residue(n, m, 1))
        coefficients = [-m * m, 2 * m + 1, -1, 1]
        low, high = quadratic_range(triangle_vertices(panel), coefficients)
        ensure(Fraction(6 * root - 1, 2) * m < low <= high
               < Fraction(6 * root + 1, 2) * m, "explicit one-level bound failed")
        explicit = dict(schema_version=1, panel=identity(panel), level_budget=52,
                        coefficients=coefficients, levels=[3 * root])
        ensure(verify_quadratic_cover(panel, explicit), "explicit family cover rejected")
        generated = close_panel_quadratic(panel)
        ensure(generated["status"] == "closed" and len(generated["certificate"]["levels"]) == 1,
               "LLL family closure failed")
        ensure(verify_quadratic_cover(panel, generated["certificate"]), "LLL family cover rejected")
        found = recover_quadratic_factors(panel, generated["certificate"])
        ensure(found == recover_quadratic_factors(panel, explicit), "family recovery paths disagree")
        direction, bottom, top = minimum_width(triangle_vertices(panel))
        width = top - bottom
        count = None
        if j <= 10:
            support = QuadraticSupport(n, m, 1)
            count = support.count(panel, "columns")
        records.append(dict(j=j, n=n, modulus=m, residue=1, interval=[panel.left, panel.right],
                            minimum_width=rational(width), minimum_direction=list(direction),
                            width_over_sqrt_modulus=rational(width / root),
                            explicit_range_over_modulus=[rational(low / m), rational(high / m)],
                            generated=generated, direct_stronger_count=count, recovered=found))
    ensure(all(Fraction(*row["minimum_width"]) > 52 for row in records if row["j"] >= 10),
           "expected strict straight-width separation missing")
    return records


def positive_separation_family():
    records = []
    for j in (10, 12, 16):
        m, root = 4 ** j, 2 ** j
        planted = m * m + 1
        other = (3 * root + 1) * m ** 3 - m * m + 1
        n, center, half = planted * other, m * m, m * root // 8
        panel = Panel(n, center - half, center + half, lattice_for_residue(n, m, 1))
        explicit = dict(schema_version=1, panel=identity(panel), level_budget=52,
                        coefficients=[-m * m, 2 * m + 1, -1, 1], levels=[3 * root + 1])
        ensure(verify_quadratic_cover(panel, explicit), "positive explicit cover rejected")
        generated = close_panel_quadratic(panel)
        ensure(generated["status"] == "closed" and len(generated["certificate"]["levels"]) == 1,
               "positive LLL cover failed")
        found = recover_quadratic_factors(panel, generated["certificate"])
        ensure(planted in found, "planted factor was missed")
        ensure(found == recover_quadratic_factors(panel, explicit), "positive recovery paths disagree")
        direction, bottom, top = minimum_width(triangle_vertices(panel))
        ensure(top - bottom > 52, "positive strict width separation failed")
        records.append(dict(j=j, n=n, modulus=m, residue=1, interval=[panel.left, panel.right],
                            minimum_width=rational(top - bottom), minimum_direction=list(direction),
                            generated=generated, recovered=found, planted_factor=planted))
    return records


def rejection_controls():
    n = 2 ** 90 + 33
    wide = Panel(n, 2, isqrt(n), lattice_for_residue(n, 4, 1))
    ensure(close_panel_quadratic(wide)["status"] == "unresolved", "wide panel falsely closed")
    panel = Panel(143, 2, 11, lattice_for_residue(143, 4, 1))
    rejected = 0
    for cap in (0, -1, True, 1.5):
        try:
            close_panel_quadratic(panel, cap)
        except ValueError:
            rejected += 1
        else:
            raise RuntimeError("invalid cap accepted")
    for polynomial in ([0], [], [1, 1, 1, 1, 1], [True, 1]):
        try:
            integer_polynomial_roots(polynomial, -10, 10)
        except ValueError:
            rejected += 1
        else:
            raise RuntimeError("invalid root input accepted")
    return dict(rejected_invalid_arguments=rejected, broad_unresolved_panels=1)


def run():
    return dict(schema_version=1, scope="exactness and constructed-family separation; no performance or priority claim",
                root_controls=root_controls(), physical_controls=physical_controls(),
                rejection_controls=rejection_controls(),
                separation_family=separation_family(), positive_separation_family=positive_separation_family())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output")
    args = parser.parse_args()
    result = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if args.output:
        with open(args.output, "w") as handle:
            handle.write(result)
    else:
        print(result, end="")
