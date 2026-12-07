"""Literal physical-oracle controls for distinct-column projection and ranges."""
import argparse
from copy import copy
from fractions import Fraction
from hashlib import sha256
import json

from factoring_projection_support import ProjectionSupport
from factoring_quadratic_support import QuadraticSupport
from factoring_symbolic import Panel, ResidueLattice, lattice_for_residue


def ensure(condition, message):
    if not condition:
        raise ValueError(message)


def ceildiv(a, b):
    return -((-a)//b)


def physical_points(panel, quadratic):
    """Original physical triangle inequalities; no Panel membership or q(u)."""
    n, a, b, lat = panel.n, panel.left, panel.right, panel.lattice
    m, result = lat.modulus, []
    for x in range(a, b+1):
        if (x-lat.a0) % m:
            continue
        u = (x-lat.a0)//m
        low = max(ceildiv(n*(2*a-x), a*a), ceildiv(n*(2*b-x), b*b))
        high = n*(a+b-x)//(a*b)
        for y in range(low, high+1):
            admissible = ((x*y-n) % (m**3) == 0 if quadratic else
                          (y-lat.ybase-m*lat.slope*u) % (m*m) == 0)
            if admissible:
                result.append((u, x, y))
    return result


def curve_value(panel, coefficients, u):
    a, b, c, d = coefficients
    lat = panel.lattice
    m, x = lat.modulus, lat.a0+lat.modulus*u
    v = (Fraction(panel.n, x)-lat.ybase-m*lat.slope*u)/(m*m)
    return (a+b*u+c*u*u+d*v)/m


def run_controls():
    counts = dict(affine_panels=0, quadratic_panels=0, point_oracle_points=0,
                  count_queries=0, prefix_queries=0, neighbor_queries=0,
                  rank_queries=0, range_queries=0, tightened_ranges=0,
                  empty_supports=0, dense_only_queries=0, signed_coordinate_panels=0,
                  equality_endpoint_controls=0, rejected_inputs=0,
                  guarded_dense_queries=0, large_coordinate_controls=0)
    evidence = sha256()
    aggregate_work = {}

    def record(value):
        evidence.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
        evidence.update(b"\n")

    def rejects(call):
        try:
            call()
        except ValueError:
            counts["rejected_inputs"] += 1
        else:
            raise ValueError("malformed projection query accepted")

    def check(panel, quadratic=None, mode="cached"):
        projection = ProjectionSupport(panel, quadratic, mode)
        points = physical_points(panel, quadratic is not None)
        supported = sorted({u for u, _, _ in points})
        counts["quadratic_panels" if quadratic is not None else "affine_panels"] += 1
        counts["point_oracle_points"] += len(points)
        counts["empty_supports"] += not supported
        counts["signed_coordinate_panels"] += panel.lo < 0
        lo, hi = panel.lo, panel.hi
        middle = (lo+hi)//2
        queries = sorted({(lo, hi), (lo-3, hi+3), (lo, middle), (middle+1, hi),
                          (lo, lo), (hi, hi), (hi+1, hi+3), (lo, lo-1)})
        for first, last in queries:
            expected = [u for u in supported if first <= u <= last]
            ensure(projection.count(first, last) == len(expected), "distinct count oracle mismatch")
            counts["count_queries"] += 1
            # Check the subtraction identity independently of the implementation's
            # fast path, using literal point multiplicities and exact real height.
            clipped = range(max(first, lo), min(last, hi)+1)
            dense = []
            for u in clipped:
                x = panel.lattice.a0+panel.lattice.modulus*u
                upper = Fraction(panel.n*(panel.left+panel.right-x), panel.left*panel.right)
                lower = max(Fraction(panel.n*(2*panel.left-x), panel.left**2),
                            Fraction(panel.n*(2*panel.right-x), panel.right**2))
                if upper-lower >= projection.period:
                    dense.append(u)
            reconstructed = (sum(first <= u <= last for u, _, _ in points)
                             -sum(u in dense for u, _, _ in points)+len(dense))
            ensure(reconstructed == len(expected), "distinct projection identity failed")
            ensure(dense == list(range(max(first, lo, projection.dense_lo),
                                       min(last, hi, projection.dense_hi)+1)),
                   "dense-height interval formula failed")
            for rank, u in enumerate(expected, 1):
                ensure(projection.select(rank, first, last) == u, "distinct select oracle mismatch")
                counts["rank_queries"] += 1
        for u in range(lo-2, hi+3):
            ensure(projection.prefix_count(u) == sum(v <= u for v in supported), "prefix oracle mismatch")
            ensure(projection.predecessor(u) == max((v for v in supported if v <= u), default=None),
                   "predecessor oracle mismatch")
            ensure(projection.successor(u) == min((v for v in supported if v >= u), default=None),
                   "successor oracle mismatch")
            counts["prefix_queries"] += 1
            counts["neighbor_queries"] += 2
        coefficients = ((0, 0, 0, 0), (1, 0, 0, 0), (-3, 2, 0, 0),
                        (1, -2, 3, 0), (2, -3, 0, 1), (-5, 7, -2, -3))
        for coefficient in coefficients:
            for first, last in ((lo, hi), (lo, middle), (middle+1, hi), (hi+1, hi+2)):
                actual_values = [curve_value(panel, coefficient, u) for u in supported if first <= u <= last]
                expected = (min(actual_values), max(actual_values)) if actual_values else None
                before = dict(projection.work)
                actual = projection.hyperbola_range(coefficient, first, last)
                ensure(actual == expected, "supported curve range oracle mismatch")
                ensure(projection.work["range_value_evaluations"]-before["range_value_evaluations"] <= 14,
                       "curve range enumerated more than the constant endpoint budget")
                ensure(projection.work["projection_count_queries"]-before["projection_count_queries"]
                       <= 14*((max(0, hi-lo)+1).bit_length()+2), "range query count exceeded logarithmic budget")
                counts["range_queries"] += 1
                if expected is not None:
                    full = [curve_value(panel, coefficient, u)
                            for u in range(max(first, lo), min(last, hi)+1)]
                    counts["tightened_ranges"] += expected != (min(full), max(full))
        for rank in (0, -1, len(supported)+1, True, 1.0):
            rejects(lambda rank=rank: projection.select(rank))
        report = projection.report()
        ensure(report["projection"]["point_count_queries"] <= 2*report["projection"]["projection_count_queries"],
               "projection used more than two counts per query")
        counts["dense_only_queries"] += projection.work["dense_only_queries"]
        for key, value in projection.work.items():
            aggregate_work[key] = aggregate_work.get(key, 0)+value
        record([panel.n, panel.left, panel.right, list(vars(panel.lattice).values()),
                "affine" if quadratic is None else mode, supported, report])
        return projection, points

    # Physical small cases span empty projections, sparse tails, dense centres,
    # and all four quadratic counting engines from cold contexts.
    for n in (3, 17, 33, 65, 101):
        for m in (1, 2, 4, 8, 16):
            for residue in sorted({0} if m == 1 else {1, m-1}):
                for left, right in ((1, 4), (2, 7), (3, 12), (8, 15)):
                    check(Panel(n, left, right, lattice_for_residue(n, m, residue)))
    for n in (17, 65, 143, 289, 729, 4097):
        for m in (4, 16):
            for residue in (1, m-1):
                for left, right in ((1, 6), (2, 11), (3, 27)):
                    for mode in QuadraticSupport.MODES:
                        context = QuadraticSupport(n, m, residue)
                        check(context.panel(left, right), context, mode)

    # Shift the affine coordinate origin without changing the physical lattice.
    # Canonical quadratic residues 0<r<M have no negative physical u at x>0;
    # their negative query bounds were tested through clipping above.
    for n, m, shift in ((65, 2, 20), (289, 4, 30), (729, 8, 40)):
        base = lattice_for_residue(n, m, 1)
        shifted = ResidueLattice(m, base.a0+m*shift, base.ybase+m*base.slope*shift, base.slope, 0)
        check(Panel(n, 2, 27, shifted))

    # Closed height exactly Q can contain two progression endpoints. Such a
    # column belongs to J and contributes one distinct coordinate.
    for n, m, residue, left, right, x in ((16, 1, 0, 2, 4, 3), (729, 4, 3, 3, 27, 19)):
        context = QuadraticSupport(n, m, residue) if m > 1 else None
        panel = context.panel(left, right) if context else Panel(n, left, right, lattice_for_residue(n, m, residue))
        projection, points = check(panel, context)
        u = (x-residue)//m
        column = [y for v, _, y in points if v == u]
        ensure(len(column) == 2 and column[1]-column[0] == projection.period,
               "height-equality witness does not have two endpoints")
        ensure(projection.count(u, u) == 1, "height-equality column was counted twice")
        counts["equality_endpoint_controls"] += 1
        def forbidden(*args, **kwargs):
            raise ValueError("dense centre requested a point count")
        projection._point_count = forbidden
        ensure(projection.count(u, u) == 1, "dense guard failed")
        counts["guarded_dense_queries"] += 1

    # A very wide guaranteed dense subquery exercises logarithmic selection and
    # range acquisition without a literal scan or stored list of its columns.
    n, left, right = 2**100+1, 2**30, 2**31
    panel = Panel(n, left, right, lattice_for_residue(n, 2, 1))
    projection = ProjectionSupport(panel)
    lo, hi = projection.dense_lo, projection.dense_hi
    ensure(hi-lo > 2**20, "large-coordinate dense control is too small")
    ensure(projection.count(lo, hi) == hi-lo+1 and projection.select(hi-lo+1, lo, hi) == hi,
           "large-coordinate dense selection failed")
    ensure(projection.hyperbola_range((0, 2, 0, 0), lo, hi) == (Fraction(lo), Fraction(hi)),
           "large-coordinate supported range failed")
    ensure(projection.work["point_count_queries"] == 0, "dense control acquired unnecessary counts")
    counts["large_coordinate_controls"] += 1
    record(["large-dense", lo, hi, projection.report()])

    panel = Panel(143, 2, 11, lattice_for_residue(143, 4, 1))
    context = QuadraticSupport(143, 4, 1)
    projection = ProjectionSupport(panel, context)
    for bad in (True, 1.5, "3", [], {}):
        for call in (lambda: projection.count(bad, None), lambda: projection.count(None, bad),
                     lambda: projection.prefix_count(bad), lambda: projection.predecessor(bad),
                     lambda: projection.successor(bad)):
            rejects(call)
    for bad in (None, [], [1, 2, 3], [True, 0, 0, 0], [0, 0, 0, 1.5]):
        rejects(lambda bad=bad: projection.hyperbola_range(bad))
    rejects(lambda: ProjectionSupport(panel, QuadraticSupport(145, 4, 1)))
    rejects(lambda: ProjectionSupport(panel, context, "unknown"))
    rejects(lambda: ProjectionSupport(panel, True))
    altered = copy(panel)
    altered.lo = float(altered.lo)
    rejects(lambda: ProjectionSupport(altered))
    for boundary in ("upper", "neg_lower_left", "neg_lower_right"):
        altered = copy(panel)
        setattr(altered, boundary, tuple(float(v) for v in getattr(altered, boundary)))
        rejects(lambda: ProjectionSupport(altered))
    ensure(counts["empty_supports"] and counts["tightened_ranges"] and counts["signed_coordinate_panels"],
           "support controls missed a required nonvacuous case")
    return dict(schema_version=1, status="passed", counts=counts,
                projection_work=aggregate_work, evidence_sha256=evidence.hexdigest(),
                scope="exact projection/range primitive; no factorer or speedup claim")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output")
    args = parser.parse_args()
    encoded = json.dumps(run_controls(), indent=2, sort_keys=True)+"\n"
    if args.output:
        with open(args.output, "w") as stream:
            stream.write(encoded)
    else:
        print(encoded, end="")
