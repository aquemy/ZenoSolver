"""Deterministic exact controls for the explicit-residue acquisition model.

The controls use literal physical triangle points and represented x residues.
They do not call the support counters, projection formula, or range certificate
implementation. They test bounded instances of the geometric identities and
cost inequalities, not a general lower bound or an empirical speed claim.
"""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
from random import Random


def ensure(condition, message):
    if not condition:
        raise ValueError(message)


def ceiling(value):
    return -((-value.numerator)//value.denominator)


def encode(value):
    return [value.numerator, value.denominator]


def boundaries(n, a, b, x):
    # Interpolation through endpoint values and endpoint derivatives.
    left_value, right_value = Fraction(n, a), Fraction(n, b)
    upper = left_value+(right_value-left_value)*(x-a)/(b-a)
    lower = max(left_value-Fraction(n, a*a)*(x-a),
                right_value-Fraction(n, b*b)*(x-b))
    return lower, upper


def fourth_root_bound(left, right_coefficient, n):
    """Exact test of left <= right_coefficient * N^(1/4)."""
    return left <= 0 or left**4 <= right_coefficient**4*n


def run_controls():
    rng = Random(472913)
    counts = dict(partitions=0, panels=0, singleton_panels=0,
                  empty_saturated_intervals=0, singleton_saturated_intervals=0,
                  positive_saturated_intervals=0, short_thin_tails=0,
                  long_thin_tails=0, represented_residue_checks=0,
                  geometry_samples=0, product_extrema_checks=0,
                  physical_columns=0, literal_point_tests=0,
                  retained_columns=0, double_endpoint_columns=0,
                  adaptive_splits=0, aggregate_bound_checks=0,
                  dyadic_exact_factor_controls=0)
    evidence = sha256()
    named = {}

    def record(value):
        evidence.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
        evidence.update(b"\n")

    def check_panel(n, a, b, m):
        ensure(n >= 3 and n % 2 == 1 and 1 <= a <= b, "invalid physical control")
        ensure(m >= 2 and m & (m-1) == 0, "invalid control modulus")
        ensure(b*b <= 16*n, "control escaped b0=4 band bound")
        counts["panels"] += 1
        if a == b:
            counts["singleton_panels"] += 1
            supported = [a] if a % 2 and n % a == 0 else []
            return dict(supported=supported, ell=Fraction(0), w=Fraction(0), visits=0)
        delta, q = b-a, m*m
        left = Fraction(a)+Fraction(q*a*a*b, n*delta)
        right = Fraction(b)-Fraction(q*a*b*b, n*delta)
        saturated = (left, right) if left <= right else None
        ell = right-left if saturated else Fraction(0)
        w = Fraction(delta)-ell
        ensure(w == min(Fraction(delta), Fraction(q*a*b*(a+b), n*delta)),
               "total thin-tail length formula failed")
        if saturated is None:
            counts["empty_saturated_intervals"] += 1
            longer_tail = lambda x: True
        else:
            counts["singleton_saturated_intervals" if left == right else
                   "positive_saturated_intervals"] += 1
            longer_tail = ((lambda x: x < left) if left-a >= b-right else
                           (lambda x: x > right))
        counts["short_thin_tails" if w < 8 else "long_thin_tails"] += 1
        cross = Fraction(2*a*b, a+b)
        middle = Fraction(a+b, 2)
        maximum_height = Fraction(n*delta*delta, a*b*(a+b))
        ensure(boundaries(n, a, b, cross)[1]-boundaries(n, a, b, cross)[0]
               == maximum_height, "height maximum identity failed")
        # Vertices and edge midpoint integration independently give the area.
        area = (cross-a)*maximum_height/2+(b-cross)*maximum_height/2
        ensure(area == Fraction(n*delta**3, 2*a*b*(a+b)), "area identity failed")
        minus, plus = Fraction(n*delta*delta, (a+b)**2), Fraction(n*delta*delta, 4*a*b)
        ensure(cross*boundaries(n, a, b, cross)[0]-n == -minus,
               "negative product-error extremum failed")
        ensure(middle*boundaries(n, a, b, middle)[1]-n == plus,
               "positive product-error extremum failed")
        counts["product_extrema_checks"] += 2
        samples = {Fraction(a), Fraction(b), cross, middle,
                   (Fraction(a)+cross)/2, (Fraction(b)+cross)/2}
        samples.update(x for x in (left, right) if a <= x <= b)
        for x in sorted(samples):
            low, high = boundaries(n, a, b, x)
            height = high-low
            ensure(height == min(Fraction(n*delta, a*a*b)*(x-a),
                                 Fraction(n*delta, a*b*b)*(b-x)), "tent identity failed")
            ensure(-minus <= x*low-n <= x*high-n <= plus,
                   "product discrepancy bound failed")
            ensure((height >= q) == (saturated is not None and left <= x <= right),
                   "closed saturated interval failed")
            counts["geometry_samples"] += 1
        supported, dense, tail_coordinates = [], [], []
        for x in range(a+(a % 2 == 0), b+1, 2):
            counts["physical_columns"] += 1
            low, high = boundaries(n, a, b, Fraction(x))
            ys = range(ceiling(low), high.numerator//high.denominator+1)
            points = [y for y in ys if (x*y-n) % q == 0]
            counts["literal_point_tests"] += len(ys)
            if points:
                supported.append(x)
            if high-low >= q:
                dense.append(x)
                ensure(points, "saturated unit column was empty")
            else:
                ensure(len(points) <= 1, "thin unit column had two points")
            counts["double_endpoint_columns"] += high-low == q and len(points) == 2
            if longer_tail(x):
                tail_coordinates.append(x)
        counts["retained_columns"] += len(supported)
        visits = len({x % m for x in tail_coordinates})
        ensure(visits == min(m//2, len(tail_coordinates)), "represented-residue count failed")
        ensure(len(dense) >= ell/2-1, "saturated odd-coordinate bound failed")
        # Use a rational enlargement C0=32 >= sqrt(2)*4^(3/2), hence c=1/64.
        ensure(fourth_root_bound(w, 32*m, n), "thin-tail length/modulus bound failed")
        if w >= 8:
            ensure(len(tail_coordinates) >= w/8, "longer-tail odd-coordinate bound failed")
            ensure(fourth_root_bound(w, 64*visits, n), "represented-tail acquisition bound failed")
        counts["represented_residue_checks"] += 1
        record([n, a, b, m, supported, encode(ell), encode(w), visits])
        return dict(supported=supported, ell=ell, w=w, visits=visits)

    def check_partition(n, panels, label=None):
        ensure(panels and all(panels[i][1]+1 == panels[i+1][0]
                              for i in range(len(panels)-1)), "partition has a coverage gap")
        outcomes = [check_panel(n, *panel) for panel in panels]
        p, length = len(panels), panels[-1][1]-panels[0][0]+1
        retained = {x for outcome in outcomes for x in outcome["supported"]}
        t = len(retained)
        ell = sum((outcome["ell"] for outcome in outcomes), Fraction(0))
        w = sum((outcome["w"] for outcome in outcomes), Fraction(0))
        visits = sum(outcome["visits"] for outcome in outcomes)
        ensure(length == ell+w+p, "physical partition accounting failed")
        ensure(ell <= 2*t+2*p, "aggregate saturated-column bound failed")
        ensure(fourth_root_bound(w-8*p, 64*visits, n), "aggregate tail bound failed")
        ensure(fourth_root_bound(Fraction(length-2*t-11*p), 64*visits, n),
               "acquisition inequality (12) failed")
        counts["partitions"] += 1
        counts["aggregate_bound_checks"] += 1
        row = dict(n=n, panels=[list(panel) for panel in panels], length=length,
                   retained=t, panel_charge=p, represented_tail_visits=visits,
                   saturated_length=encode(ell), thin_length=encode(w))
        if label:
            named[label] = row
        record(row)

    # J is empty, a point, or a positive interval; equality can retain two y.
    check_partition(15, [(2, 10, 2)], "single_saturated_point")
    check_partition(81, [(3, 9, 2)], "closed_equality_two_points")
    check_partition(729, [(3, 27, 8)], "quadratic_period_equality")
    check_partition(81, [(3, 9, 64)], "empty_saturated_interval")
    check_partition(65, [(2, 2, 2), (3, 7, 16), (8, 12, 2), (13, 13, 64)],
                    "singletons_and_short_tails")
    check_partition(513, [(8, 60, 8)], "long_sparse_tails")

    for case in range(320):
        n = 2*rng.randrange(2, 1001)+1
        root = isqrt(n)
        first, last = max(1, root//2), 3*root+rng.randrange(root+1)
        if case % 2:
            panels, cursor = [], first
            while cursor <= last:
                stop = min(last, cursor+rng.randrange(1, 2*root+2)-1)
                panels.append((cursor, stop, 2**rng.randrange(1, 7)))
                cursor = stop+1
        else:
            panels, pending = [], [(first, last, 0)]
            while pending:
                a, b, depth = pending.pop()
                m = 2**rng.randrange(1, 7)
                # Data-dependent splits use geometry before deciding children.
                dense = a < b and n*(b-a)**2 >= m*m*a*b*(a+b)
                if b-a >= 3 and depth < 4 and (dense or rng.randrange(3) == 0):
                    mid = (a+b)//2
                    pending.extend(((mid+1, b, depth+1), (a, mid, depth+1)))
                    counts["adaptive_splits"] += 1
                else:
                    panels.append((a, b, m))
            panels.sort()
        check_partition(n, panels)

    # Independent literal control of the large-Q oracle reduction on dyadic panels.
    for n in range(3, 201, 2):
        q = 4
        while q <= n:
            q *= 4
        a, limit = 2, isqrt(n)
        while a <= limit:
            b = min(2*a-1, limit)
            if a == b:
                a = b+1
                continue
            support = []
            for x in range(a+(a % 2 == 0), b+1, 2):
                low, high = boundaries(n, a, b, Fraction(x))
                for y in range(ceiling(low), high.numerator//high.denominator+1):
                    if (x*y-n) % q == 0:
                        ensure(x*y == n, "large-Q support contains a false product")
                        support.append((x, y))
            expected = [(x, n//x) for x in range(a, b+1) if n % x == 0]
            ensure(support == expected, "large-Q support missed a true factor")
            counts["dyadic_exact_factor_controls"] += 1
            record(["large-Q", n, a, b, q, support])
            a = b+1

    ensure(counts["singleton_panels"] and counts["empty_saturated_intervals"]
           and counts["singleton_saturated_intervals"] and counts["short_thin_tails"]
           and counts["long_thin_tails"] and counts["double_endpoint_columns"],
           "a required boundary class was not exercised")
    return dict(schema_version=1, status="passed", seed=472913,
                scope="bounded exact algebraic controls, not timings or a general proof",
                constants=dict(b0=4, enlarged_C0=32, inverse_c=64),
                counts=counts, named_controls=named, evidence_sha256=evidence.hexdigest())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = run_controls()
    text = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.output is not None:
        args.output.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
