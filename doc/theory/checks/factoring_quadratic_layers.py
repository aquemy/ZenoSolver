"""Exact quadratic support on primitive integral layers.

A quadratic modulo a power of two has at most two disjoint root progressions,
including singular cases. This gives an exact width-parameterized counting
primitive, not a factoring improvement over direct line/hyperbola recovery.
"""
from dataclasses import asdict, dataclass
from math import gcd

from factoring_line_peeling import triangle_vertices, validate_panel
from factoring_quadratic_support import QuadraticSupport, verify_witness
from factoring_symbolic import Panel
from factoring_width_closure import minimum_width


def require(condition, message="invalid quadratic-layer input"):
    if not condition:
        raise ValueError(message)


def integer(value):
    return type(value) is int


@dataclass
class LayerWork:
    bezout_steps: int = 0
    quadratic_queries: int = 0
    simple_lift_steps: int = 0
    square_lift_steps: int = 0
    modular_inversions: int = 0
    root_progressions: int = 0
    layers: int = 0
    nonempty_integer_layers: int = 0
    nonempty_support_layers: int = 0


def valuation(value, cap):
    """The 2-adic valuation, capped at cap; valuation(0, cap)=cap."""
    return cap if value == 0 else min(cap, (abs(value) & -abs(value)).bit_length()-1)


def quadratic_root_progressions(a, b, c, exponent, work=None):
    """All integer roots as <=2 disjoint canonical (residue, period) pairs.

    Every period is a power of two dividing 2**exponent. A progression may
    represent exponentially many residue roots. Signed coefficients are valid.
    Complexity is O(exponent+1) arithmetic steps after coefficient reduction.
    """
    require(all(integer(x) for x in (a, b, c, exponent)) and exponent >= 0)
    work = work if work is not None else LayerWork()
    work.quadratic_queries += 1

    def done(classes):
        work.root_progressions += len(classes)
        return tuple(classes)

    if exponent == 0:
        return done(((0, 1),))
    common = min(valuation(x, exponent) for x in (a, b, c))
    if common == exponent:
        return done(((0, 1),))
    a, b, c = a >> common, b >> common, c >> common
    exponent -= common
    modulus = 1 << exponent
    a, b, c = a % modulus, b % modulus, c % modulus
    if b & 1:
        classes = []
        for root in (0, 1):
            if (a*root*root+b*root+c) % 2:
                continue
            for bit in range(1, exponent):
                # The derivative is odd; this toggles exactly the error bit.
                root += (((a*root*root+b*root+c) >> bit) & 1) << bit
                work.simple_lift_steps += 1
            classes.append((root, modulus))
        return done(classes)
    if not a & 1:
        # Removing common 2-adic content leaves c odd in this case.
        return done(())
    half_b = b // 2
    discriminant = (half_b*half_b-a*c) % modulus
    inverse = pow(a, -1, modulus)
    work.modular_inversions += 1
    if discriminant == 0:
        period = 1 << ((exponent+1)//2)
        return done((((-inverse*half_b) % period, period),))
    order = valuation(discriminant, exponent)
    if order & 1:
        return done(())
    shift, reduced_exponent = order // 2, exponent-order
    odd_part = discriminant >> order
    if reduced_exponent == 1 or (reduced_exponent == 2 and odd_part % 4 == 1):
        period = 1 << (shift+1)
        return done((((inverse*((1 << shift)-half_b)) % period, period),))
    if reduced_exponent <= 2 or odd_part % 8 != 1:
        return done(())
    root = 1
    for bit in range(3, reduced_exponent):
        # Adding 2**(bit-1) toggles the next square bit for an odd root.
        root += (((odd_part-root*root) >> bit) & 1) << (bit-1)
        work.square_lift_steps += 1
    period = 1 << (exponent-shift-1)
    return done(sorted({((inverse*(sign*(root << shift)-half_b)) % period, period)
                        for sign in (-1, 1)}))


def validate_progressions(classes):
    require(type(classes) in (tuple, list) and len(classes) <= 2)
    for pair in classes:
        require(type(pair) in (tuple, list) and len(pair) == 2
                and all(integer(x) for x in pair))
        residue, period = pair
        require(period > 0 and period & (period-1) == 0 and 0 <= residue < period)
    if len(classes) == 2:
        (first, step), (second, other_step) = classes
        require((first-second) % gcd(step, other_step) != 0, "overlapping progressions")


def progression_count(classes, lower, upper):
    """Exact signed-interval count, without enumerating any progression."""
    validate_progressions(classes)
    require(integer(lower) and integer(upper))
    if lower > upper:
        return 0
    return sum((upper-r)//p-(lower-1-r)//p for r, p in classes)


def progression_first(classes, lower, upper):
    """Smallest interval member, or None; interval endpoints may be negative."""
    validate_progressions(classes)
    require(integer(lower) and integer(upper))
    candidates = [lower+(r-lower) % p for r, p in classes]
    candidates = [x for x in candidates if x <= upper]
    return min(candidates) if candidates else None


def bezout(a, b, work):
    """A primitive direction needs Euclid, not factorization of its entries."""
    old_r, r = a, b
    old_s, s, old_t, t = 1, 0, 0, 1
    while r:
        quotient = old_r // r
        old_r, r = r, old_r-quotient*r
        old_s, s = s, old_s-quotient*s
        old_t, t = t, old_t-quotient*t
        work.bezout_steps += 1
    require(abs(old_r) == 1, "nonprimitive direction")
    return (old_s, old_t) if old_r == 1 else (-old_s, -old_t)


def clip_line(panel, u0, v0, du, dv):
    """Clip with original physical triangle inequalities, without floor sums."""
    x0, y0 = panel.lattice.point(u0, v0)
    x1, y1 = panel.lattice.point(u0+du, v0+dv)
    dx, dy = x1-x0, y1-y0
    n, left, right = panel.n, panel.left, panel.right
    constraints = ((dx, right-x0), (-dx, x0-left),
        (left*right*dy+n*dx, n*(left+right-x0)-left*right*y0),
        (-left*left*dy-n*dx, left*left*y0-n*(2*left-x0)),
        (-right*right*dy-n*dx, right*right*y0-n*(2*right-x0)))
    lower, upper = None, None
    for slope, intercept in constraints:
        if slope == 0:
            if intercept < 0:
                return 1, 0
        elif slope > 0:
            bound = intercept // slope
            upper = bound if upper is None else min(upper, bound)
        else:
            bound = -((-intercept) // slope)
            lower = bound if lower is None else max(lower, bound)
    require(lower is not None and upper is not None, "unbounded layer")
    return lower, upper


class QuadraticLayerContext:
    """One support, panel, and primitive direction; charge preprocessing once."""
    def __init__(self, support, panel, direction, work=None):
        require(isinstance(support, QuadraticSupport) and isinstance(panel, Panel))
        validate_panel(panel)
        require(panel.n == support.n and panel.lattice == support.base,
                "support/panel mismatch")
        require(type(direction) in (tuple, list) and len(direction) == 2
                and all(integer(x) for x in direction) and gcd(*direction) == 1,
                "direction must be primitive")
        self.support, self.panel, self.direction = support, panel, tuple(direction)
        self.work = work if work is not None else LayerWork()
        self.alpha, self.beta = bezout(*direction, self.work)

    def count_layer(self, level):
        require(integer(level))
        self.work.layers += 1
        a, b = self.direction
        u0, v0, du, dv = self.alpha*level, self.beta*level, b, -a
        q2, q1, q0 = self.support.q
        coefficients = (-q2*du*du, dv-2*q2*u0*du-q1*du,
                        v0-q2*u0*u0-q1*u0-q0)
        classes = quadratic_root_progressions(
            *coefficients, self.support.m.bit_length()-1, self.work)
        lower, upper = clip_line(self.panel, u0, v0, du, dv)
        self.work.nonempty_integer_layers += int(lower <= upper)
        total = progression_count(classes, lower, upper)
        parameter = progression_first(classes, lower, upper)
        witness = self.support.base.point(u0+du*parameter, v0+dv*parameter) if parameter is not None else None
        if witness is not None:
            require(verify_witness(self.support.n, self.panel.left, self.panel.right,
                                   self.support.m, self.support.r, witness),
                    "independent physical witness check failed")
            self.work.nonempty_support_layers += 1
        return dict(count=total, witness=witness, progressions=classes,
                    parameter_interval=(lower, upper), parameter_origin=(u0, v0),
                    parameter_direction=(du, dv))


def count_support_layers(support, panel, direction=None):
    """Count all stronger-support points, with one arbitrary checked witness.

    Costs scale with the number of geometric layers. No layer cap, hidden root
    enumeration, or supplied preprocessing is used. The optional exact minimum
    width direction is computed using the existing width implementation.
    """
    require(isinstance(support, QuadraticSupport) and isinstance(panel, Panel))
    validate_panel(panel)
    vertices = triangle_vertices(panel)
    if direction is None:
        direction, low, high = minimum_width(vertices)
    else:
        require(type(direction) in (tuple, list) and len(direction) == 2
                and all(integer(x) for x in direction) and gcd(*direction) == 1)
        projections = [direction[0]*u+direction[1]*v for u, v in vertices]
        low, high = min(projections), max(projections)
    context = QuadraticLayerContext(support, panel, direction)
    first_level = -((-low.numerator) // low.denominator)
    last_level = high.numerator // high.denominator
    total, witness = 0, None
    for level in range(first_level, last_level+1):
        result = context.count_layer(level)
        total += result["count"]
        if result["witness"] is not None:
            witness = result["witness"] if witness is None else min(witness, result["witness"])
    return dict(count=total, witness=witness, direction=tuple(direction),
                first_level=first_level, last_level=last_level, work=asdict(context.work))
