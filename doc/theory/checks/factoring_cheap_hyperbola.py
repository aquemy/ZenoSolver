"""Four direct candidates screened by exact Taylor and Bernstein enclosures.

Generation is a fixed policy, not a complete search for short polynomials.
It invokes neither lattice reduction nor point/support counting. The accepted
certificate keeps the existing exact hyperbola contract and independent checker.
"""
from fractions import Fraction
from math import comb

from factoring_hyperbola_closure import (_validate, _parameters, _nearest,
    _integer_levels, _quotient_polynomial, hyperbola_range)
from factoring_line_peeling import identity, integer, require

DENOMINATORS = (1, 2, 4, 8)


def bernstein_enclosure(polynomial, offset, slope, lo, hi):
    """Enclose P(u)/(offset+slope*u) on the real interval using four ratios."""
    require(type(polynomial) in (tuple, list) and 1 <= len(polynomial) <= 4
            and all(integer(x) for x in polynomial), "invalid cubic")
    require(all(integer(x) for x in (offset, slope, lo, hi)) and lo <= hi)
    start, step = offset + slope * lo, slope * (hi - lo)
    require(start > 0 and start + step > 0, "nonpositive denominator")
    coefficients = list(polynomial) + [0] * (4 - len(polynomial))
    p = [sum(coefficients[j] * comb(j, i) * lo ** (j-i)
             for j in range(i, 4)) * (hi-lo) ** i for i in range(4)]
    values = (Fraction(p[0], start), Fraction(3*p[0]+p[1], 3*start+step),
              Fraction(3*p[0]+2*p[1]+p[2], 3*start+2*step),
              Fraction(sum(p), start+step))
    return min(values), max(values)


def screened_candidates(panel):
    """Yield each coefficient vector and two independently derived enclosures."""
    _validate(panel)
    require(panel.lo < panel.hi, "candidate screen needs at least two coordinates")
    m, r, lam, y0, constant, linear = _parameters(panel)
    center, radius = Fraction(panel.lo+panel.hi, 2), Fraction(panel.hi-panel.lo, 2)
    x0, xmin = r + m*center, r + m*panel.lo
    v0 = (Fraction(panel.n, x0)-y0-m*lam*center)/(m*m)
    v1 = -Fraction(panel.n, m*x0*x0)-Fraction(lam, m)
    v2 = Fraction(panel.n, x0**3)
    remainder = Fraction(panel.n*m*radius**3, x0**3*xmin)
    inverse = pow(r, -1, m)
    for d in DENOMINATORS:
        c_residue = d*inverse*lam % m
        c = c_residue + m*_nearest((-d*v2-c_residue)/m)
        b_residue = d*inverse*linear % m
        b = b_residue + m*_nearest((-2*center*c-d*v1-b_residue)/m)
        a = d*inverse*constant % m
        a -= m*_nearest((a+b*center+c*center*center+d*v0)/m)
        coefficients = a, b, c, d
        value = a+b*center+c*center*center+d*v0
        first, second = b+2*center*c+d*v1, c+d*v2
        error = abs(first)*radius+abs(d)*remainder
        quadratic = second*radius*radius
        taylor = ((value-error+min(0,quadratic))/m,
                  (value+error+max(0,quadratic))/m)
        bernstein = bernstein_enclosure(_quotient_polynomial(panel, coefficients),
                                       r, m, panel.lo, panel.hi)
        enclosure = max(taylor[0],bernstein[0]), min(taylor[1],bernstein[1])
        require(enclosure[0] <= enclosure[1], "disjoint valid enclosures")
        yield coefficients, enclosure, taylor, bernstein


def close_panel_cheap_hyperbola(panel, cap=52):
    """Run one exact range only if a constant-size enclosure guarantees the cap."""
    _validate(panel)
    require(integer(cap) and cap >= 1, "invalid level cap")
    work = dict(coefficient_candidates=0, enclosure_passes=0, exact_ranges=0,
                hyperbola_levels=0, panel_count_queries=0, lll_size_reductions=0,
                lll_swaps=0)
    if panel.hi <= panel.lo:
        m = panel.lattice.modulus
        coefficients = -m*panel.lo, m, 0, 0
    else:
        best = None
        for coefficients, bounds, _, _ in screened_candidates(panel):
            work["coefficient_candidates"] += 1
            lower, upper = _integer_levels(*bounds)
            count = max(0, upper-lower+1)
            work["enclosure_passes"] += count <= cap
            key = count, bounds[1]-bounds[0], sum(abs(v).bit_length() for v in coefficients), coefficients
            if best is None or key < best[0]:
                best = key, coefficients
        if best[0][0] > cap:
            return dict(status="unresolved", certificate=None, work=work)
        coefficients = best[1]
    work["exact_ranges"] = 1
    bounds = hyperbola_range(panel, coefficients)
    lower, upper = (1, 0) if bounds is None else _integer_levels(*bounds)
    work["hyperbola_levels"] = max(0, upper-lower+1)
    require(work["hyperbola_levels"] <= cap, "screen underestimates exact range")
    certificate = dict(schema_version=1, kind="hyperbola-only", panel=identity(panel),
                       level_budget=cap, coefficients=list(coefficients),
                       levels=list(range(lower,upper+1)))
    return dict(status="closed", certificate=certificate, work=work)
