"""Independent exact controls for the bounded lattice-width comparator.

The width oracle exhausts a provably sufficient box in ORIGINAL direction
coordinates, independently of Gauss reduction. Large shear controls use exact
unimodular invariance. These are correctness checks, not timing benchmarks.
"""
import argparse
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd
from random import Random

from factoring_line_peeling import (checked_line_count, close_panel, recover_factors,
                                    triangle_vertices, verify_cover)
from factoring_line_peeling_controls import literal, panels
from factoring_symbolic import Panel, lattice_for_residue
from factoring_width_closure import (Work, close_panel_width, minimum_width,
                                     recover_width_factors, verify_width_cover)


SEED = 20261208


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def width(vertices, direction):
    values = [direction[0] * x + direction[1] * y for x, y in vertices]
    return max(values) - min(values)


def original_direction_oracle(vertices, candidate_width):
    """Bound all potential improvements using the inverse rational edge map."""
    x0, y0 = vertices[0]
    a, b = vertices[1][0] - x0, vertices[1][1] - y0
    c, d = vertices[2][0] - x0, vertices[2][1] - y0
    determinant = a * d - b * c
    bound_a = candidate_width * (abs(d) + abs(b)) / abs(determinant)
    bound_b = candidate_width * (abs(c) + abs(a)) / abs(determinant)
    ba = bound_a.numerator // bound_a.denominator
    bb = bound_b.numerator // bound_b.denominator
    tested = 0
    best = None
    for alpha in range(-ba, ba + 1):
        for beta in range(-bb, bb + 1):
            if gcd(alpha, beta) != 1:
                continue
            tested += 1
            value = width(vertices, (alpha, beta))
            best = value if best is None else min(best, value)
    return best, tested


def triangle_cases():
    rng = Random(SEED)
    out = []
    while len(out) < 160:
        vertices = tuple((Fraction(rng.randrange(-5, 6)), Fraction(rng.randrange(-5, 6)))
                         for _ in range(3))
        (x0, y0), (x1, y1), (x2, y2) = vertices
        if (x1-x0) * (y2-y0) != (x2-x0) * (y1-y0):
            out.append(vertices)
    for index in range(40):
        scale = Fraction(1, 1 + index % 7)
        translation = Fraction(-13, 7), Fraction(11, 9)
        vertices = out[index]
        out.append(tuple((translation[0] + scale * x, translation[1] + scale * y)
                         for x, y in vertices))
    return out


def run():
    counts = dict(triangles=0, independent_directions=0, unimodular_controls=0,
                  factoring_panels=0, closed_panels=0, unresolved_panels=0,
                  peel_two_closed=0, peel_two_dominated_at_35=0,
                  physical_points=0, factor_recovery_comparisons=0,
                  rejected_corruptions=0, invalid_inputs=0, cap_boundary_controls=0,
                  specialized_checker_controls=0)
    max_steps, records = 0, []
    for vertices in triangle_cases():
        work = Work()
        direction, low, high = minimum_width(vertices, work)
        expected, tested = original_direction_oracle(vertices, high-low)
        ensure(high-low == expected, "Gauss width differs from complete original-coordinate oracle")
        ensure(gcd(*direction) == 1, "nonprimitive minimum-width direction")
        ensure(high-low == width(vertices, direction), "incorrect support interval")
        counts["triangles"] += 1
        counts["independent_directions"] += tested
        max_steps = max(max_steps, work.width_gauss_steps)
    # Fibonacci unimodular matrices require large direction coefficients and
    # exercise long Euclidean paths. Translation must not change width.
    f0, f1 = 0, 1
    for index in range(2, 123):
        f0, f1 = f1, f0 + f1
        if index % 5:
            continue
        denominator = index % 7 + 1
        offset = (Fraction(-(1 << (index + 20)), 3), Fraction(1 << (index + 23), 7))
        vertices = (offset,
                    (offset[0] + Fraction(f1, denominator), offset[1] + Fraction(f0, denominator)),
                    (offset[0] + Fraction(f0, denominator), offset[1] + Fraction(f1-f0, denominator)))
        work = Work()
        _, low, high = minimum_width(vertices, work)
        ensure(high-low == Fraction(1, denominator), "unimodular invariance failed")
        max_steps = max(max_steps, work.width_gauss_steps)
        counts["unimodular_controls"] += 1
    # Highly anisotropic rational triangles and negative support levels.
    for index in (1, 8, 64, 256, 1024):
        tiny, huge = Fraction(1, 1 << index), Fraction(1 << index)
        vertices = ((-huge, -tiny), (-huge + tiny, -tiny), (-huge, huge - tiny))
        _, low, high = minimum_width(vertices)
        ensure(high-low == tiny, "anisotropic rational width failed")
        counts["unimodular_controls"] += 1

    wide = Panel(1000000007, 2, 10000, lattice_for_residue(1000000007, 1, 0))
    ensure(close_panel_width(wide, 52)["status"] == "unresolved", "wide triangle bypassed cap")
    counts["cap_boundary_controls"] += 1
    certificates = []
    for panel in panels():
        points = literal(panel)
        result = close_panel_width(panel, 52)
        counts["factoring_panels"] += 1
        counts["physical_points"] += len(points)
        layer_count = result["work"]["width_layer_count"]
        if layer_count > 1:
            ensure(close_panel_width(panel, layer_count - 1)["status"] == "unresolved",
                   "layer cap below exact count accepted")
            ensure(close_panel_width(panel, layer_count)["status"] == "closed",
                   "layer cap at exact count rejected")
            counts["cap_boundary_controls"] += 1
        peel = close_panel(panel, 2)
        if peel["status"] == "closed":
            counts["peel_two_closed"] += 1
            ensure(result["status"] == "closed", "width52 failed to dominate peel2")
            ensure(close_panel_width(panel, 35)["status"] == "closed", "degree4 width35 consequence failed")
            counts["peel_two_dominated_at_35"] += 1
        if result["status"] == "closed":
            counts["closed_panels"] += 1
            certificate = result["certificate"]
            ensure(verify_cover(panel, certificate), "independent checker rejected width cover")
            ensure(verify_width_cover(panel, certificate), "parallel-layer checker rejected width cover")
            for u, v in points:
                ensure(sum(a*u + b*v == c for a, b, c in certificate["lines"]) == 1,
                       "literal point does not have exactly one width layer")
            expected = sorted({panel.lattice.point(*point)[0] for point in points
                               if 1 < panel.lattice.point(*point)[0] < panel.n
                               and panel.lattice.point(*point)[0] * panel.lattice.point(*point)[1] == panel.n})
            ensure(recover_factors(panel, certificate) == expected, "generic recovery differs from physical oracle")
            ensure(recover_width_factors(panel, certificate) == expected, "width recovery differs from physical oracle")
            counts["factor_recovery_comparisons"] += 1
            certificates.append((panel, deepcopy(certificate)))
        else:
            counts["unresolved_panels"] += 1
        records.append(dict(panel=result["certificate"]["panel"] if result["certificate"] else None,
                            status=result["status"], points=len(points), work=result["work"]))
    panel, base = next((p, c) for p, c in certificates
                       if any(checked_line_count(p, tuple(line)) for line in c["lines"]))
    bad_cases = []
    for key, value in (("schema_version", True), ("candidate_count", base["candidate_count"] + 1),
                       ("degree_budget", True)):
        bad = deepcopy(base); bad[key] = value; bad_cases.append(bad)
    occupied = next(i for i, line in enumerate(base["lines"]) if checked_line_count(panel, tuple(line)))
    bad = deepcopy(base); del bad["lines"][occupied]; bad_cases.append(bad)
    bad = deepcopy(base); bad["lines"][occupied] = [0, 0, 0]; bad_cases.append(bad)
    bad = deepcopy(base); bad["lines"][occupied] = [2 * value for value in bad["lines"][occupied]]; bad_cases.append(bad)
    bad = deepcopy(base); bad["lines"].append(bad["lines"][occupied]); bad_cases.append(bad)
    for bad in bad_cases:
        ensure(not verify_cover(panel, bad), "corrupted width cover accepted")
        ensure(not verify_width_cover(panel, bad), "parallel-layer checker accepted corrupted cover")
        counts["rejected_corruptions"] += 1
    multi_panel, multi = next((p, c) for p, c in certificates if len(c["lines"]) > 1)
    reversed_cover = deepcopy(multi)
    reversed_cover["lines"].reverse()
    ensure(verify_cover(multi_panel, reversed_cover), "generic checker should permit reordered lines")
    ensure(not verify_width_cover(multi_panel, reversed_cover), "specialized checker accepted noncanonical ordering")
    counts["specialized_checker_controls"] += 1
    for cap in (True, 0, -1, 1.0, "52"):
        try:
            close_panel_width(panel, cap)
        except ValueError:
            counts["invalid_inputs"] += 1
        else:
            raise RuntimeError("invalid cap accepted")
    for vertices in (((0, 0), (1, 1), (2, 2)), ((0, 0), (1, 0)),
                     ((0, 0), (1.0, 0), (0, 1)), ((False, 0), (1, 0), (0, 1))):
        try:
            minimum_width(vertices)
        except ValueError:
            counts["invalid_inputs"] += 1
        else:
            raise RuntimeError("invalid triangle accepted")
    canonical = json.dumps(records, sort_keys=True, separators=(",", ":"))
    return dict(schema_version=1, seed=SEED,
                scope="exact width and cover correctness controls; no timing or novelty claim",
                counts=counts, max_gauss_steps=max_steps,
                cohort_sha256=sha256(canonical.encode()).hexdigest(), examples=records[-5:])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output")
    args = parser.parse_args()
    result = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if args.output:
        with open(args.output, "w") as stream:
            stream.write(result)
    else:
        print(result, end="")
