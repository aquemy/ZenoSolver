"""Exact hyperbola-only closure controls, without timings or difficulty claims."""
import argparse
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import isqrt
from random import Random

from factoring_hyperbola_closure import (close_panel_hyperbola, hyperbola_range,
    integer_ratio_range, recover_hyperbola_factors, verify_hyperbola_cover)
from factoring_line_peeling import identity, triangle_vertices
from factoring_quadratic_closure import (close_panel_quadratic, polynomial_value,
    quadratic_range)
from factoring_symbolic import Panel, lattice_for_residue
from factoring_width_closure import minimum_width


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def rational(value):
    return [value.numerator, value.denominator]


def range_controls():
    checked = 0
    domains = ((21, 1, -10, 10), (21, -1, -10, 10), (1, 0, -10, 10),
               (1, 2, 0, 20), (10, 3, -3, -3), (1, 1, 0, -1))
    def compare(polynomial, offset, slope, lo, hi):
        values = [Fraction(polynomial_value(polynomial, u), offset + slope * u)
                  for u in range(lo, hi + 1)]
        expected = (min(values), max(values)) if values else None
        ensure(integer_ratio_range(polynomial, offset, slope, lo, hi) == expected,
               "integer rational-function range differs from literal oracle")
    for polynomial in product(range(-2, 3), repeat=4):
        for offset, slope, lo, hi in domains:
            compare(polynomial, offset, slope, lo, hi)
            checked += 1
    rng = Random(202612032)
    for _ in range(1000):
        polynomial = [rng.randrange(-1000, 1001) for _ in range(4)]
        lo, hi = sorted((rng.randrange(-100, 101), rng.randrange(-100, 101)))
        slope = rng.randrange(-20, 21)
        offset = 1 - min(slope * lo, slope * hi) + rng.randrange(100)
        compare(polynomial, offset, slope, lo, hi)
        checked += 1
    large = 0
    for bits in (20, 64, 128, 256, 512):
        center, radius = 2 ** bits + 3, 2 ** (bits + 1)
        lo, hi = center - radius, center + radius + 1
        offset, slope = 1 - 3 * lo, 3
        # P(u)=(offset+3u)*(u-center)^2, with a known exact minimum.
        polynomial = (offset * center * center, 3 * center * center - 2 * offset * center,
                      offset - 6 * center, 3)
        ensure(integer_ratio_range(polynomial, offset, slope, lo, hi)
               == (Fraction(0), Fraction((radius + 1) ** 2)), "large translated range failed")
        large += 1
    return dict(exhaustive_and_random_ranges=checked, large_coordinate_ranges=large,
                maximum_center_bits=513)


def physical_controls():
    cases = set()
    for n in range(3, 301, 2):
        for m in (2, 4, 8, 16):
            for r in range(1, min(m, 8), 2):
                cases.add((n, m, r, 1, max(2, isqrt(n))))
    for n in (15, 77, 143, 391, 899, 10403):
        for m in (2, 4, 8, 16, 64):
            for r in {1, m - 1}:
                for left, right in ((2, 3), (4, 5), (isqrt(n) - 1, isqrt(n) + 2)):
                    cases.add((n, m, r, left, right))
    closed = nonlinear = factors = corrupted = coordinates = empty = singleton = 0
    fingerprint = []
    for n, m, r, left, right in sorted(cases):
        panel = Panel(n, left, right, lattice_for_residue(n, m, r))
        empty += panel.hi < panel.lo
        singleton += panel.hi == panel.lo
        panel.count = lambda *args, **kwargs: (_ for _ in ()).throw(RuntimeError("count oracle used"))
        result = close_panel_hyperbola(panel)
        ensure(result["work"]["coefficient_candidates"] == (1 if panel.hi <= panel.lo else 13),
               "coefficient generation policy changed")
        if result["status"] == "unresolved":
            fingerprint.append([n, m, r, left, right, "unresolved"])
            continue
        certificate = result["certificate"]
        ensure(verify_hyperbola_cover(panel, certificate), "generated cover rejected")
        closed += 1
        nonlinear += certificate["coefficients"][2] != 0
        a, b, c, d = certificate["coefficients"]
        values = []
        for u in range(panel.lo, panel.hi + 1):
            x = r + m * u
            v = (Fraction(n, x) - panel.lattice.ybase - m * panel.lattice.slope * u) / (m * m)
            values.append((a + b * u + c * u * u + d * v) / m)
            coordinates += 1
        bounds = (min(values), max(values)) if values else None
        ensure(hyperbola_range(panel, certificate["coefficients"]) == bounds, "physical range mismatch")
        wanted = [x for x in range(left, right + 1) if 1 < x < n and x % m == r and n % x == 0]
        actual = recover_hyperbola_factors(panel, certificate)
        ensure(actual == wanted, "proper divisor recovery differs from division oracle")
        factors += len(actual)
        fingerprint.append([n, m, r, left, right, certificate, actual])
        mutations = []
        bad = deepcopy(certificate); bad["coefficients"] = [m, 0, 0, 0]; mutations.append(bad)
        bad = deepcopy(certificate); bad["coefficients"][0] += 1; mutations.append(bad)
        bad = deepcopy(certificate); bad["levels"] += [10 ** 20]; mutations.append(bad)
        bad = deepcopy(certificate); bad["panel"][0] += 2; mutations.append(bad)
        bad = deepcopy(certificate); bad["level_budget"] = True; mutations.append(bad)
        bad = deepcopy(certificate); bad["kind"] = "whole-modular-support"; mutations.append(bad)
        bad = deepcopy(certificate); bad["coefficients"][0] = False; mutations.append(bad)
        if certificate["levels"]:
            bad = deepcopy(certificate); bad["levels"] = certificate["levels"][1:]; mutations.append(bad)
        for bad in mutations:
            ensure(not verify_hyperbola_cover(panel, bad), "corrupted certificate accepted")
            corrupted += 1
    return dict(panels=len(cases), closed=closed, nonlinear_certificates=nonlinear,
                empty_integer_domains=empty, singleton_integer_domains=singleton,
                literal_hyperbola_coordinates=coordinates, recovered_proper_divisors=factors,
                rejected_corruptions=corrupted,
                outcomes_sha256=sha256(json.dumps(fingerprint, sort_keys=True, separators=(",", ":")).encode()).hexdigest())


def contract_separation():
    records = []
    for bits in (18, 24, 30, 42, 60):
        p, radius = 2 ** bits + 1, 2 ** (bits // 3) // 4
        n = p * (p * p + 8)
        ensure(p ** 3 < n < (p + 1) ** 3, "cube-root baseline no longer identifies factor")
        panel = Panel(n, p - 2 * radius, p + 2 * radius, lattice_for_residue(n, 2, 1))
        explicit = dict(schema_version=1, kind="hyperbola-only", panel=identity(panel), level_budget=52,
                        coefficients=[-(3 * p * p - 3 * p + 8) // 4, (3 * p - 1) // 2, -1, 1],
                        levels=[0])
        ensure(verify_hyperbola_cover(panel, explicit), "explicit contract-separation cover rejected")
        generated = close_panel_hyperbola(panel)
        ensure(generated["status"] == "closed" and generated["work"]["hyperbola_levels"] == 1,
               "generator missed the curve's one-level cover")
        found = recover_hyperbola_factors(panel, generated["certificate"])
        ensure(found == [p] and found == recover_hyperbola_factors(panel, explicit),
               "curve family recovery failed")
        direction, bottom, top = minimum_width(triangle_vertices(panel))
        ensure(top - bottom == 2 * radius, "diagnostic straight width changed")
        low, high = quadratic_range(triangle_vertices(panel), generated["certificate"]["coefficients"])
        ensure((high - low) / 2 >= 2 * radius, "same-polynomial triangle gap failed")
        # The theorem applies to every admissible nonconstant four-monomial g,
        # not only to the fixed LLL candidate set: at least 2*radius levels.
        gap = Fraction(2 * n * radius * radius, (p - 2 * radius) * (p + 2 * radius) ** 2)
        ensure(gap >= radius * radius and radius >= 4, "vertical-gap proof condition failed")
        matched = Panel(n, panel.left, panel.right, lattice_for_residue(n, 4, 1))
        new, old = close_panel_hyperbola(matched), close_panel_quadratic(matched)
        ensure(new["status"] == "closed" and new["work"]["hyperbola_levels"] == 1,
               "matched modulus-four hyperbola closure failed")
        if bits >= 24:
            ensure(old["status"] == "unresolved", "expected triangle budget separation missing")
        records.append(dict(bits_parameter=bits, n=n, n_bits=n.bit_length(), proper_divisor=p,
                            baseline="floor(cuberoot(N)) equals the proper divisor",
                            interval=[panel.left, panel.right], modulus=2, residue=1, radius_u=radius,
                            minimum_straight_width=rational(top - bottom), direction=list(direction),
                            all_triangle_certificates_minimum_levels=2 * radius,
                            same_polynomial_triangle_range_over_modulus=[rational(low / 2), rational(high / 2)],
                            generated=generated, recovered=found,
                            matched_modulus_four=dict(hyperbola=new, triangle=old)))
    return records


def rejection_controls():
    panel = Panel(143, 2, 11, lattice_for_residue(143, 2, 1))
    rejected = 0
    for cap in (0, -1, True, 1.5):
        try:
            close_panel_hyperbola(panel, cap)
        except ValueError:
            rejected += 1
        else:
            raise RuntimeError("invalid cap accepted")
    for args in (([], 1, 0, 0, 10), ([1] * 5, 1, 0, 0, 10),
                 ([True], 1, 0, 0, 10), ([1], 0, 1, 0, 10), ([1], 2, -1, 0, 10)):
        try:
            integer_ratio_range(*args)
        except ValueError:
            rejected += 1
        else:
            raise RuntimeError("invalid rational range argument accepted")
    for m, r in ((1, 0), (3, 1), (6, 1)):
        bad_panel = Panel(143, 2, 11, lattice_for_residue(143, m, r))
        try:
            close_panel_hyperbola(bad_panel)
        except ValueError:
            rejected += 1
        else:
            raise RuntimeError("unsupported modulus accepted")
    n = 2 ** 90 + 33
    wide = Panel(n, 2, isqrt(n), lattice_for_residue(n, 2, 1))
    ensure(close_panel_hyperbola(wide)["status"] == "unresolved", "wide panel unexpectedly closed")
    return dict(rejected_invalid_arguments=rejected, broad_unresolved_panels=1)


def run():
    return dict(schema_version=1,
                scope="exactness and an easy certificate-contract separation; no timing or factoring difficulty claim",
                range_controls=range_controls(), physical_controls=physical_controls(),
                rejection_controls=rejection_controls(), contract_separation=contract_separation())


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
