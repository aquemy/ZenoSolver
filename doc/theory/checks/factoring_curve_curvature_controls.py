"""Exact controls for coefficient-independent discrete curvature obstructions.

These are bounded oracle checks of the stated range-certificate inequalities,
not a proof, a timing experiment, or a factoring lower bound. Coefficients may
have either sign and need not obey the suffix congruences. A literal rational
oracle is independent of the finite-difference range implementation under test.
"""
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb, factorial, prod

from factoring_hyperbola_closure import integer_ratio_range


def ensure(condition, message):
    if not condition:
        raise ValueError(message)


def encoded_fraction(value):
    return [value.numerator, value.denominator]


def level_count(low, high):
    ceiling = -((-low.numerator) // low.denominator)
    return max(0, high.numerator // high.denominator - ceiling + 1)


def value(n, modulus, residue, y0, lam, coefficients, u):
    a, b, c, d = coefficients
    x = residue + modulus*u
    ensure(x > 0, "nonpositive physical coordinate in oracle")
    v = (Fraction(n, x)-y0-modulus*lam*u)/(modulus*modulus)
    return (a+b*u+c*u*u+d*v)/modulus


def kernel_range(n, modulus, residue, y0, lam, coefficients, lo, hi):
    # Independently expand M^3*x*h. No coefficient congruence is required.
    a, b, c, d = coefficients
    m, r = modulus, residue
    polynomial = (m*m*r*a-d*r*y0+d*n,
                  m**3*a+m*m*r*b-d*m*y0-d*m*r*lam,
                  m**3*b+m*m*r*c-d*m*m*lam, m**3*c)
    bounds = integer_ratio_range(polynomial, r, m, lo, hi)
    return tuple(endpoint/(m**3) for endpoint in bounds)


def run_controls():
    counts = dict(literal_ranges=0, large_coefficient_ranges=0,
                  level_interval_checks=0, second_difference_checks=0,
                  cancellation_sign_checks=0, coefficient_minimum_checks=0,
                  third_difference_checks=0, nonlinear_exclusions=0,
                  sharp_bound_controls=0, growing_resonance_controls=0,
                  coefficient_exception_controls=0, higher_degree_checks=0,
                  aggregate_inequality_checks=0, physical_cover_checks=0,
                  irregular_support_checks=0, irregular_interpolation_checks=0,
                  irregular_physical_cover_checks=0)
    evidence = sha256()

    def record(item):
        evidence.update(json.dumps(item, separators=(",", ":"), sort_keys=True).encode())
        evidence.update(b"\n")

    def check(n, modulus, residue, y0, lam, coefficients, lo, hi,
              *, literal=True, expected=None):
        bounds = kernel_range(n, modulus, residue, y0, lam, coefficients, lo, hi)
        if literal:
            samples = [value(n, modulus, residue, y0, lam, coefficients, u)
                       for u in range(lo, hi+1)]
            ensure(bounds == (min(samples), max(samples)), "range kernel disagrees with literal oracle")
            counts["literal_ranges"] += 1
        if expected is not None:
            ensure(bounds == expected, "range kernel disagrees with closed-form extrema")
        low, high = bounds
        width, actual_levels = high-low, level_count(low, high)
        ensure(width < actual_levels+1, "strict integer-interval width bound failed")
        a, b, c, d = coefficients
        if modulus == 2:
            center = (lo+hi)//2
            maximum_radius = min(center-lo, hi-center)
            for radius in sorted({1, maximum_radius}):
                if radius < 1 or radius > maximum_radius:
                    continue
                x = residue+2*center
                beta = Fraction(n, x*(x*x-4*radius*radius))
                second = (value(n, 2, residue, y0, lam, coefficients, center-radius)
                          -2*value(n, 2, residue, y0, lam, coefficients, center)
                          +value(n, 2, residue, y0, lam, coefficients, center+radius))
                ensure(second == radius*radius*(c+d*beta), "second-difference identity failed")
                ensure(abs(second) <= 2*width, "second-difference range inequality failed")
                counts["second_difference_checks"] += 1
                for cap in (actual_levels, actual_levels+1):
                    epsilon = Fraction(2*(cap+1), radius*radius)
                    ensure(abs(c+d*beta) < epsilon, "strict cancellation bound failed")
                    if c and epsilon < abs(c):
                        ensure(c*d < 0, "small range did not force opposite coefficient signs")
                        ensure((abs(c)-epsilon)/beta < abs(d) < (abs(c)+epsilon)/beta,
                               "strict coefficient sandwich failed")
                        counts["cancellation_sign_checks"] += 1
                    if c and radius*radius >= 4*(cap+1):
                        ensure(abs(d) > 1/(2*beta), "nonlinear coefficient minimum failed")
                        counts["coefficient_minimum_checks"] += 1
        # Include four points strictly inside a larger domain when possible.
        first = lo+1 if hi-lo >= 4 else lo
        maximum_step = (hi-first)//3
        for step in sorted({1, maximum_step}):
            if step < 1 or step > maximum_step:
                continue
            coordinates = [first+j*step for j in range(4)]
            physical = [residue+modulus*u for u in coordinates]
            values = [value(n, modulus, residue, y0, lam, coefficients, u)
                      for u in coordinates]
            weights = [-physical[0], 3*physical[1], -3*physical[2], physical[3]]
            xbar = Fraction(physical[0]+physical[3], 2)
            ensure(weights[1]+weights[3] == -weights[0]-weights[2] == 4*xbar,
                   "signed third-difference masses do not balance")
            third = sum(w*h for w, h in zip(weights, values))
            ensure(third == 6*c*step**3, "weighted third-difference identity failed")
            lower_bound = Fraction(3*abs(c)*step**3, 2*xbar)
            ensure(width >= lower_bound, "coefficient-independent range lower bound failed")
            ensure(3*abs(c)*step**3 < 2*(actual_levels+1)*xbar,
                   "strict third-difference level bound failed")
            counts["third_difference_checks"] += 1
            for cap in (0, 1, 2, 4):
                if c and 3*step**3 >= 2*(cap+1)*xbar:
                    ensure(actual_levels > cap, "universal nonlinear exclusion was false")
                    counts["nonlinear_exclusions"] += 1
        record([n, modulus, residue, y0, lam, coefficients, lo, hi,
                [encoded_fraction(x) for x in bounds], actual_levels])
        return bounds, actual_levels

    # Arbitrary signed c,d, independent a,b, both signs of the shear, negative
    # coordinate intervals, and moduli beyond the intended power-of-two policy.
    domains = ((-4, 5, 3, -3, 2), (0, 6, 1, 0, 0), (3, 10, 7, 5, -2))
    for n, modulus, domain, a, b, c, d in product(
            (1, 31, 101), (1, 2, 3, 4, 8), domains,
            (-1, 2), (-3, 0, 4), (-2, -1, 0, 1, 2), (-8, -3, -1, 0, 1, 3, 8)):
        lo, hi, left, y0, lam = domain
        check(n, modulus, left-modulus*lo, y0, lam, (a, b, c, d), lo, hi)

    # Isolate inclusive endpoint rounding, including zero-level intervals.
    for numerator, denominator, width_numerator, width_denominator in product(
            range(-5, 6), range(1, 6), range(13), range(1, 6)):
        low = Fraction(numerator, denominator)
        high = low+Fraction(width_numerator, width_denominator)
        ensure(high-low < level_count(low, high)+1, "integer interval endpoint control failed")
        counts["level_interval_checks"] += 1

    # Large signed coefficients and input bit sizes, with a still-literal oracle.
    for bits, modulus, sign in product((31, 127, 257), (1, 2, 7), (-1, 1)):
        n = 2**bits+17
        coefficients = (sign*(2**(bits+2)+1), -(2**(bits//2)+3),
                        sign*(2**(bits//3)+5), -sign*(2**(bits+1)+7))
        check(n, modulus, 2**bits+modulus*8+1, -13, 7, coefficients, -4, 5)
        counts["large_coefficient_ranges"] += 1

    # Both constants in the range inequalities are attained exactly.
    bounds, _ = check(1, 2, 3, 0, 0, (0, 0, 1, 0), -1, 1)
    ensure(bounds[1]-bounds[0] == Fraction(1, 2), "sharp second-difference witness changed")
    bounds, _ = check(1, 1, 1, 0, 0, (48, -26, 5, -48), 0, 3)
    ensure(bounds == (Fraction(0), Fraction(3)), "sharp third-difference witness changed")
    ensure(Fraction(3*5, 2*Fraction(5, 2)) == 3, "sharp third-difference constant changed")
    bounds, _ = check(945, 2, 1, 1, 1, (476, -188, 24, -4), 1, 4)
    ensure(bounds == (Fraction(0), Fraction(6)), "admissible sharp witness changed")
    counts["sharp_bound_controls"] = 3

    # The c!=0 premise is essential, including a nonconstant reciprocal curve.
    _, k = check(1, 2, 1001, 0, 0, (1, 0, 0, 0), -10, 10)
    ensure(k == 0, "constant zero-level exception changed")
    _, k = check(1, 2, 1001, 0, 0, (0, 0, 0, 1), -10, 10)
    ensure(k == 0, "linear-class reciprocal exception changed")
    counts["coefficient_exception_controls"] = 2

    growing = []
    # A balanced analytic family exercises the coefficient minimum rather than
    # merely checking the implication when its antecedent is false. N=X^2 is
    # deliberately easy to factor. No factorization-performance claim is made.
    for exponent, shift in product((1, 2, 5, 12, 40), (0, 1)):
        radius = 2**exponent
        x = 64*radius**3+1
        n, center = x*x, (x-1)//2
        coefficients = (-x*x-2*x*center-4*center*center+x+shift,
                        4*x+8*center, -4, 4*x)
        expected = (Fraction(shift, 2)-Fraction(4*radius**3, x+2*radius),
                    Fraction(shift, 2)+Fraction(4*radius**3, x-2*radius))
        bounds, k = check(n, 2, 1, 1, 1, coefficients, center-radius, center+radius,
                          literal=radius <= 32, expected=expected)
        ensure(k == 1-shift, "growing family's integer-level count changed")
        if shift == 0:
            constant, linear = (1-n)//4, 1
            a, b, c, d = coefficients
            ensure(all(v % 2 == 0 for v in (a-d*constant, b-d*linear, c-d)),
                   "one-level growing family lost its canonical congruences")
            ensure(value(n, 2, 1, 1, 1, coefficients, center) == 0,
                   "actual square factor did not lie on the integer level")
        growing.append(dict(n_bits=n.bit_length(), radius_bits=radius.bit_length(),
                            d_bits=coefficients[3].bit_length(), levels=k,
                            range=[encoded_fraction(z) for z in bounds],
                            congruence_admissible=(shift == 0)))
        counts["growing_resonance_controls"] += 1

    # Exact degrees 2..6: the production cubic kernel is deliberately not used
    # here. Enumerate all values directly and form signed binomial differences.
    for degree, modulus, step, sign in product(range(2, 7), (1, 2, 3, 8), (1, 2, 3), (-1, 1)):
        lo, first, n, y0, lam = -3, -2, 101, -5, 3
        hi, residue = first+(degree+1)*step+1, 5-modulus*lo
        coefficients = [(-1)**j*(j+2) for j in range(degree)]+[sign*3]
        d = -sign*17
        def higher_value(u):
            v = (Fraction(n, residue+modulus*u)-y0-modulus*lam*u)/(modulus**2)
            return (sum(a*u**j for j, a in enumerate(coefficients))+d*v)/modulus
        values = [higher_value(u) for u in range(lo, hi+1)]
        width, k = max(values)-min(values), level_count(min(values), max(values))
        xs = [residue+modulus*(first+j*step) for j in range(degree+2)]
        weights = [(-1)**(degree+1-j)*comb(degree+1, j)*x for j, x in enumerate(xs)]
        xbar = Fraction(xs[0]+xs[-1], 2)
        ensure(sum(w for w in weights if w > 0) == -sum(w for w in weights if w < 0)
               == 2**degree*xbar, "higher-degree signed mass identity failed")
        difference = sum(w*higher_value(first+j*step) for j, w in enumerate(weights))
        ensure(difference == factorial(degree+1)*coefficients[-1]*step**(degree+1),
               "higher-degree finite-difference identity failed")
        bound = Fraction(factorial(degree+1)*abs(coefficients[-1])*step**(degree+1),
                         2**degree*xbar)
        ensure(bound <= width < k+1, "higher-degree range restriction failed")
        record(["higher-degree", degree, modulus, step, sign, encoded_fraction(bound),
                encoded_fraction(width), k])
        counts["higher_degree_checks"] += 1
    # Degree one is excluded: the shear changes the leading coefficient of xh.
    xs = (1, 3, 5)
    hs = [value(1, 2, 1, 0, 1, (0, 1, 0, 2), u) for u in range(3)]
    ensure(xs[0]*hs[0]-2*xs[1]*hs[1]+xs[2]*hs[2] == 0,
           "degree-one shear exception changed")
    counts["coefficient_exception_controls"] += 1

    def irregular_check(number, modulus, residue, y0, lam, coefficients, d, support, xmax):
        ensure(list(support) == sorted(set(support)) and all(type(u) is int for u in support),
               "irregular control requires distinct sorted integers")
        degree, size = len(coefficients)-1, len(support)
        ensure(degree >= 2 and coefficients[-1] != 0 and size > 0,
               "invalid exact-degree support control")
        xs = [residue+modulus*u for u in support]
        ensure(all(0 < x <= xmax for x in xs), "physical support outside positive bound")
        hs = []
        for u, x in zip(support, xs):
            v = (Fraction(number, x)-y0-modulus*lam*u)/(modulus**2)
            hs.append((sum(a*u**j for j, a in enumerate(coefficients))+d*v)/modulus)
        width, levels = max(hs)-min(hs), level_count(min(hs), max(hs))
        order = degree+1
        cardinality_bound = Fraction(factorial(order)*abs(coefficients[-1])*max(size-order, 0)**order,
                                     2**(order-1)*order**order*xmax)
        ensure(cardinality_bound <= width < levels+1, "irregular cardinality bound failed")
        if size >= order+1:
            step = (size-1)//order
            selected = [support[j*step] for j in range(order+1)]
            ensure(all(abs(u-v) >= abs(j-l)*step for j, u in enumerate(selected)
                       for l, v in enumerate(selected)), "rank spacing inequality failed")
            denominators = [prod(u-v for l, v in enumerate(selected) if l != j)
                            for j, u in enumerate(selected)]
            weights = [Fraction(xs[j*step], denominator) for j, denominator in enumerate(denominators)]
            ensure(all((w > 0) == ((order-j) % 2 == 0) for j, w in enumerate(weights)),
                   "positive physical coordinates did not give alternating weights")
            mass = sum(w for w in weights if w > 0)
            ensure(mass == -sum(w for w in weights if w < 0),
                   "Lagrange weights failed to annihilate affine x")
            maximum_mass = Fraction(2**(order-1)*xmax, factorial(order)*step**order)
            ensure(0 < mass <= maximum_mass, "irregular signed mass bound failed")
            ensure(sum(w*hs[j*step] for j, w in enumerate(weights)) == coefficients[-1],
                   "Lagrange divided difference missed the leading coefficient")
            ensure(width >= abs(coefficients[-1])/maximum_mass,
                   "irregular exact range violates interpolation lower bound")
            counts["irregular_interpolation_checks"] += 1
        record(["irregular", number, modulus, residue, y0, lam, coefficients, d, support,
                xmax, encoded_fraction(width), levels])
        counts["irregular_support_checks"] += 1
        return levels

    # Exhaustive subsets of a deliberately nonuniform integer grid, both signs
    # of the leading and reciprocal coefficients, plus short-support boundaries.
    grid = (-10, -9, -2, 0, 1, 7, 20, 21, 50)
    for degree, modulus, sign in product(range(2, 7), (1, 2), (-1, 1)):
        coefficients = [(-1)**j*(j+2) for j in range(degree)]+[sign*3]
        for size in (1, degree+1, *range(degree+2, len(grid)+1)):
            supports = combinations(grid, size) if size >= degree+2 else (grid[:size],)
            for support in supports:
                residue = 5-modulus*support[0]
                irregular_check(101, modulus, residue, -5, 3, coefficients, -sign*17,
                                support, residue+modulus*support[-1])

    def aggregate_check(sizes, levels, required, xmax, degree):
        p, s = len(sizes), sum(levels)
        ensure(p >= 1 and 1 <= required <= sum(sizes), "invalid positive coverage premise")
        constant = Fraction(factorial(degree+1), 2**degree*(degree+1)**(degree+1))
        rhs = constant*max(required-(degree+1)*p, 0)**(degree+1)/(xmax*p**degree)
        ensure(s+p > rhs, "aggregate convexity bound failed")
        if degree == 2:
            # Compare (P+sqrt(S))^4 to a rational without using floating point.
            target = Fraction(required**3, 288*xmax)
            remainder = target-(p**4+6*p*p*s+s*s)
            fourth_large_enough = remainder <= 0 or (4*p*(p*p+s))**2*s >= remainder**2
            gap = Fraction(required, 6)-p
            first_large_enough = gap <= 0 or s >= gap*gap
            ensure(first_large_enough or fourth_large_enough, "aggregate quarter-exponent constant failed")
        record(["aggregate", degree, sizes, levels, required, xmax])
        counts["aggregate_inequality_checks"] += 1

    # Test rounding/convexity with the smallest integer K allowed by each local
    # bound; include short/zero-level panels and redundant overlapping coverage.
    for degree, p, xmax in product(range(2, 6), (1, 2, 3), (1, 10, 100)):
        constant = Fraction(factorial(degree+1), 2**degree*(degree+1)**(degree+1))
        for sizes in product(range(1, 8), repeat=p):
            local = [constant*max(n-degree-1, 0)**(degree+1)/xmax for n in sizes]
            levels = [q.numerator//q.denominator for q in local]
            for required in sorted({sum(sizes), max(1, sum(sizes)-p)}):
                aggregate_check(sizes, levels, required, xmax, degree)

    # Actual dense physical covers with different moduli, overlaps, clipping,
    # and singleton contexts check that coverage counting uses distinct x.
    candidates, left, right, n = set(range(17, 64, 2)), 17, 64, 4096
    def residue_panels(modulus, first=left, last=right, padding=0):
        panels = []
        for residue in range(1, modulus, 2):
            lo = -((residue-first)//modulus)
            hi = (last-residue)//modulus
            if lo <= hi:
                panels.append((modulus, residue, lo-padding, hi+padding))
        return panels
    plans = [residue_panels(m) for m in (2, 4, 8)]
    plans += [residue_panels(2, padding=3),
              residue_panels(2, 17, 32)+residue_panels(4, 33, 48)+residue_panels(8, 49, 64),
              residue_panels(2)+residue_panels(8),
              [(128, x, 0, 0) for x in sorted(candidates)]]
    for plan in plans:
        covered, sizes, levels = set(), [], []
        for index, (modulus, residue, lo, hi) in enumerate(plan):
            clipped_lo = max(lo, -((residue-left)//modulus))
            clipped_hi = min(hi, (right-residue)//modulus)
            ensure(clipped_lo <= clipped_hi, "empty physical control panel")
            coefficients = (index-2, 3-index, (-1)**index, (-1)**index*(index+1))
            original = [value(n, modulus, residue, 1, 1, coefficients, u) for u in range(lo, hi+1)]
            sizes.append(clipped_hi-clipped_lo+1)
            levels.append(level_count(min(original), max(original)))
            covered.update(residue+modulus*u for u in range(clipped_lo, clipped_hi+1))
        ensure(candidates <= covered, "physical control cover omitted a required candidate")
        aggregate_check(sizes, levels, len(candidates), right, 2)
        counts["physical_cover_checks"] += 1

    # Disconnected domains with mixed moduli still cover the same dense physical
    # candidate set. The second cover overlaps; the third clips extra coordinates
    # while charging the original support's full integer-level range.
    contexts = {}
    for index, x in enumerate(sorted(candidates)):
        modulus = 2**(1+index % 3)
        residue = x % modulus
        contexts.setdefault((modulus, residue), []).append((x-residue)//modulus)
    base = [(m, r, tuple(sorted(us))) for (m, r), us in sorted(contexts.items())]
    irregular_plans = (base, base+base[::2],
                       [(m, r, tuple(sorted({1, *us, (100-r)//m}))) for m, r, us in base])
    for plan in irregular_plans:
        covered, sizes, levels = set(), [], []
        for index, (modulus, residue, original_support) in enumerate(plan):
            support = tuple(u for u in original_support if left <= residue+modulus*u <= right)
            ensure(support, "empty clipped irregular control")
            coefficients, d = (index-2, 3-index, (-1)**index), (-1)**index*(index+1)
            clipped_levels = irregular_check(n, modulus, residue, 1, 1, coefficients, d, support, right)
            original = [value(n, modulus, residue, 1, 1, (*coefficients, d), u)
                        for u in original_support]
            original_levels = level_count(min(original), max(original))
            ensure(original_levels >= clipped_levels, "clipping increased the level range")
            sizes.append(len(support))
            levels.append(original_levels)
            covered.update(residue+modulus*u for u in support)
        ensure(candidates <= covered, "irregular cover omitted a required candidate")
        aggregate_check(sizes, levels, len(candidates), right, 2)
        counts["irregular_physical_cover_checks"] += 1

    ensure(counts["coefficient_minimum_checks"] > 0 and counts["nonlinear_exclusions"] > 0,
           "lower-bound controls were vacuous")
    return dict(schema_version=1, status="passed", counts=counts,
                evidence_sha256=evidence.hexdigest(), growing_family=growing,
                scope="exact range certificates; no factoring or bit-time lower bound")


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
