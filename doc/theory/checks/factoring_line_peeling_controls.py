"""Independent bounded controls for count-only convex-panel closure.

The literal oracle scans a rectangular envelope and tests the original physical
triangle inequalities. Only this control file enumerates candidate sets. Its
integer cohort was fixed for correctness checks, not performance calibration.
"""
import argparse
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, isqrt
from random import Random
from statistics import median
from time import perf_counter
import platform

from factoring_line_peeling import (Remaining, close_panel, verify_cover, recover_factors,
                                    identity, normalize_line, through, checked_line_count)
from factoring_moments import panel_moments
from factoring_symbolic import Panel, lattice_for_residue


SEED = 20261205


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def ceil(value):
    return -((-value.numerator) // value.denominator)


def literal(panel):
    """Enumerate a bounding rectangle and independently test physical inequalities."""
    n, a, b, lat = panel.n, panel.left, panel.right, panel.lattice
    m = lat.modulus
    ulo = -((-(a - lat.a0)) // m)
    uhi = (b - lat.a0) // m
    out = []
    for u in range(ulo, uhi + 1):
        offset = lat.ybase + m * lat.slope * u
        vlo = ceil((Fraction(n, b) - offset) / (m * m))
        bound = (Fraction(n, a) - offset) / (m * m)
        vhi = bound.numerator // bound.denominator
        for v in range(vlo, vhi + 1):
            x, y = lat.a0 + m * u, offset + m * m * v
            if (a <= x <= b and a * b * y <= n * (a + b - x)
                    and a * a * y >= n * (2 * a - x)
                    and b * b * y >= n * (2 * b - x)):
                out.append((u, v))
    return out


def evaluation_rank(points, degree):
    """Exact independent rank of monomial evaluations, with no moment kernel."""
    monomials = [(i, j) for i in range(degree + 1) for j in range(degree + 1 - i)]
    basis = {}
    for u, v in points:
        row = [Fraction(u ** i * v ** j) for i, j in monomials]
        for pivot, previous in sorted(basis.items()):
            if row[pivot]:
                scale = row[pivot]
                row = [x - scale * y for x, y in zip(row, previous)]
        pivot = next((j for j, value in enumerate(row) if value), None)
        if pivot is not None:
            scale = row[pivot]
            basis[pivot] = [value / scale for value in row]
        if len(basis) == len(monomials):
            break
    return len(basis), len(monomials)


def on_line(point, line):
    a, b, c = line
    return a * point[0] + b * point[1] == c


def raw_certificate(panel, points, lines):
    exceptions = [point for point in points if not any(on_line(point, line) for line in lines)]
    d = max(len(lines), isqrt(len(exceptions)), 1)
    if d * d < len(exceptions):
        d += 1
    return dict(schema_version=1, panel=identity(panel), degree_budget=d,
                lines=[list(line) for line in lines],
                exception_points=[list(point) for point in exceptions], candidate_count=len(points))


def panels():
    rng = Random(SEED)
    out = []
    for _ in range(320):
        n = rng.randrange(5, 10000, 2)
        a = rng.randrange(2, max(3, isqrt(n)))
        b = rng.randrange(a + 1, min(2 * a, isqrt(n) + 2) + 1)
        m = 2 ** rng.randrange(0, 6)
        r = 0 if m == 1 else rng.randrange(1, m, 2)
        out.append(Panel(n, a, b, lattice_for_residue(n, m, r)))
    # Fixed reachable examples and panels containing many points on two lines.
    for n, a, b, m, r in ((4623071, 1024, 2047, 64, 11),
                          (347, 8, 15, 2, 1),
                          (4623071, 32, 63, 16, 7),
                          (100160063, 2048, 4095, 64, 3),
                          (4623071, 1024, 2047, 32, 5)):
        out.append(Panel(n, a, b, lattice_for_residue(n, m, r)))
    return out


def run():
    rng = Random(SEED + 1)
    counts = dict(panels=0, literal_points=0, slab_queries=0, rank_selects=0,
                  checked_line_counts=0, arbitrary_union_certificates=0,
                  old_rank_closures=0, degree_two_annihilators=0,
                  degree_three_annihilators=0, generated_closed=0,
                  generated_unresolved=0, factor_recovery_comparisons=0,
                  triple_intersection_controls=0)
    records, certificates = [], []
    for index, panel in enumerate(panels()):
        points = literal(panel)
        counts["panels"] += 1
        counts["literal_points"] += len(points)
        ensure(panel.count() == len(points), "floor count differs from physical oracle")
        moments = panel_moments(panel)
        ensure(moments["count"] == len(points), "old moments differ from physical oracle")
        expected_factors = sorted({panel.lattice.point(*point)[0] for point in points
                                   if 1 < panel.lattice.point(*point)[0] < panel.n
                                   and panel.lattice.point(*point)[0] * panel.lattice.point(*point)[1] == panel.n})
        outcomes = []
        for degree in (1, 2, 3) if index < 80 else (1, 2):
            result = close_panel(panel, degree)
            if result["status"] == "closed":
                counts["generated_closed"] += 1
                cert = result["certificate"]
                ensure(verify_cover(panel, cert), "independent cover checker rejected generation")
                ensure(recover_factors(panel, cert) == expected_factors, "factor recovery omitted a point")
                certificates.append((panel, deepcopy(cert)))
                counts["factor_recovery_comparisons"] += 1
            else:
                counts["generated_unresolved"] += 1
            if degree == 1 and moments["rank"] <= 1:
                counts["old_rank_closures"] += 1
                ensure(result["status"] == "closed", "old rank closure was not included")
            if degree in (2, 3):
                rank, columns = evaluation_rank(points, degree)
                if rank < columns:
                    counts["degree_two_annihilators" if degree == 2 else "degree_three_annihilators"] += 1
                    ensure(result["status"] == "closed", "polynomial closure dominance failed")
            outcomes.append(dict(degree=degree, status=result["status"],
                                 lines=len(result["certificate"]["lines"]) if result["certificate"] else None,
                                 work=result["work"]))
        lines = []
        if len(points) >= 2:
            for _ in range(4):
                line = through(*rng.sample(points, 2))
                if line not in lines:
                    lines.append(line)
        # Vertical and horizontal cuts force orthogonal, parallel and crossing cases.
        if points:
            u, v = points[len(points) // 2]
            for line in ((1, 0, u), (0, 1, v), (1, 1, u + v)):
                if line not in lines:
                    lines.append(line)
            counts["triple_intersection_controls"] += 1
        remaining = Remaining(panel, lines)
        expected = [point for point in points if not any(on_line(point, line) for line in lines)]
        ensure(remaining.count() == len(expected), "line union count mismatch")
        for line in lines:
            counts["checked_line_counts"] += 1
            ensure(checked_line_count(panel, line) == sum(on_line(point, line) for point in points),
                   "rational-edge checker line count mismatch")
        for _ in range(4):
            lo, hi = sorted((rng.randrange(panel.lo - 2, panel.hi + 3),
                             rng.randrange(panel.lo - 2, panel.hi + 3)))
            counts["slab_queries"] += 1
            ensure(remaining.count(lo, hi) == sum(lo <= u <= hi for u, _ in expected),
                   "restricted line union mismatch")
        for rank, point in enumerate(expected, 1):
            counts["rank_selects"] += 1
            ensure(remaining.select(rank) == point, "rank/select differs from physical oracle")
        arbitrary = raw_certificate(panel, points, lines)
        ensure(verify_cover(panel, arbitrary), "valid arbitrary line union rejected")
        counts["arbitrary_union_certificates"] += 1
        records.append(dict(panel=identity(panel), candidate_count=len(points),
                            expected_factors=expected_factors, outcomes=outcomes))

    corruptions = []
    panel, base = next((p, c) for p, c in certificates if c["lines"])
    for key, value in (("schema_version", True), ("candidate_count", base["candidate_count"] + 1),
                       ("degree_budget", True), ("panel", base["panel"] + [0])):
        bad = deepcopy(base); bad[key] = value; corruptions.append((panel, bad))
    bad = deepcopy(base); bad["lines"] = bad["lines"][1:]; corruptions.append((panel, bad))
    bad = deepcopy(base); bad["lines"][0] = [2 * x for x in bad["lines"][0]]; corruptions.append((panel, bad))
    bad = deepcopy(base); bad["lines"][0] = [0, 0, 0]; corruptions.append((panel, bad))
    bad = deepcopy(base); bad["lines"].append(bad["lines"][0]); corruptions.append((panel, bad))
    panel, base = next((p, c) for p, c in certificates if c["exception_points"])
    bad = deepcopy(base); bad["exception_points"] = bad["exception_points"][1:]; corruptions.append((panel, bad))
    bad = deepcopy(base); bad["exception_points"].append(bad["exception_points"][0]); corruptions.append((panel, bad))
    bad = deepcopy(base); bad["exception_points"][0][0] = True; corruptions.append((panel, bad))
    bad = deepcopy(base); bad["exception_points"][0][0] += 10 ** 20; corruptions.append((panel, bad))
    for panel, certificate in corruptions:
        ensure(not verify_cover(panel, certificate), "corrupted cover accepted")
    counts["rejected_corruptions"] = len(corruptions)
    invalid = 0
    for degree in (True, 0, -1, 1.0, "2"):
        try:
            close_panel(panels()[0], degree)
        except ValueError:
            invalid += 1
        else:
            raise RuntimeError("invalid degree accepted")
    counts["rejected_degrees"] = invalid
    canonical = json.dumps(records, sort_keys=True, separators=(",", ":"))
    return dict(schema_version=1, seed=SEED, scope="bounded correctness controls; no speedup claim",
                counts=counts, cohort_sha256=sha256(canonical.encode()).hexdigest(),
                examples=records[-5:])


def rank_certificate(panel, enumerate_small=False):
    """Existing rank closure, optionally extended to enumerate at most four points."""
    moments = panel_moments(panel)
    count, lat = moments["count"], panel.lattice
    lines, points = [], []
    if count == 0:
        pass
    elif count == 1:
        u = (moments["Sx"] - lat.a0) // lat.modulus
        v = (moments["Sy"] - lat.ybase - lat.modulus * lat.slope * u) // lat.modulus ** 2
        points = [(u, v)]
    elif moments["rank"] == 1:
        a, b, c = moments["line"]
        lines = [normalize_line(lat.modulus * (a + b * lat.slope),
                                b * lat.modulus ** 2,
                                c - a * lat.a0 - b * lat.ybase)]
    elif enumerate_small and count <= 4:
        remaining = Remaining(panel)
        points = [remaining.select(i) for i in range(1, count + 1)]
    else:
        return None
    return dict(schema_version=1, panel=identity(panel), degree_budget=2,
                lines=[list(line) for line in lines], exception_points=[list(point) for point in points],
                candidate_count=count)


def run_timings():
    cohort = panels()
    methods = ("rank", "rank_plus_four", "peel_two")
    runs = {name: [] for name in methods}
    summaries = {}
    for repetition in range(7):
        order = methods[repetition % 3:] + methods[:repetition % 3]
        for method in order:
            started = perf_counter()
            closed, found = 0, []
            for panel in cohort:
                certificate = (close_panel(panel, 2)["certificate"] if method == "peel_two"
                               else rank_certificate(panel, method == "rank_plus_four"))
                if certificate is not None:
                    closed += 1
                    found.append((identity(panel), recover_factors(panel, certificate)))
            elapsed = perf_counter() - started
            summary = dict(closed_panels=closed, factor_containing_closed_panels=sum(bool(fs) for _, fs in found))
            if method in summaries:
                ensure(summaries[method] == summary, "timing outcome changed across repetitions")
            summaries[method] = summary
            runs[method].append(elapsed)
    return dict(schema_version=1, scope="exploratory panel costs; coverage differs; no full-search speedup",
                seed=SEED, panels=len(cohort), repetitions=7, python=platform.python_version(),
                platform=platform.platform(), includes="generation, independent cover verification, factor recovery",
                excludes="panel construction shared across methods; complete factoring search",
                median_seconds={name: median(values) for name, values in runs.items()},
                runs_seconds=runs, outcomes=summaries)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output")
    parser.add_argument("--timings", action="store_true")
    args = parser.parse_args()
    result = json.dumps(run_timings() if args.timings else run(), indent=2, sort_keys=True) + "\n"
    if args.output:
        with open(args.output, "w") as stream:
            stream.write(result)
    else:
        print(result, end="")
