"""Exact finite piecewise-affine verification of MZT price bounds.

Research checker for Proposition 3.8; not the production certificate format.
No certificate generator, factoring reduction, or speedup is claimed here.
Locations are I=0, centres=1..n, G=n+1. All arithmetic is exact Python int.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Piece:
    lo: int
    hi: int
    slope: int
    intercept: int

    def at(self, time):
        return self.slope * time + self.intercept


@dataclass(frozen=True)
class Result:
    numerator: int
    denominator: int
    cost_bound: int | None
    wait_tests: int
    flight_tests: int
    route_tests: int

    def excludes(self, cost):
        """q=0 proves time infeasibility; q>0 proves a strict cost gap."""
        integer(cost, 'cost', 0)
        return self.numerator > self.denominator * cost


def integer(value, name, minimum=None):
    if type(value) is not int or (minimum is not None and value < minimum):
        raise ValueError(f'{name}: invalid integer')


def validate_pieces(pieces, horizon):
    if not pieces:
        raise ValueError('empty potential')
    following = 0
    for piece in pieces:
        if type(piece) is not Piece:
            raise ValueError('expected Piece')
        for field in ('lo', 'hi', 'slope', 'intercept'):
            integer(getattr(piece, field), field)
        if piece.lo != following or piece.hi < piece.lo or piece.hi > horizon:
            raise ValueError('potential pieces must partition 0..H in order')
        following = piece.hi + 1
    if following != horizon + 1:
        raise ValueError('potential does not cover horizon')


def shifted_le(left, right, shift, weight, horizon):
    """Check right(t+shift) <= left(t)+weight by a linear partition merge.

    Returns the number of exact endpoint comparisons, or raises ValueError.
    Assumes validated partitions. The shift may exceed the horizon.
    """
    if shift > horizon:
        return 0
    i = j = tests = 0
    while i < len(left) and j < len(right):
        a, b = left[i], right[j]
        lo = max(0, a.lo, b.lo - shift)
        hi = min(horizon - shift, a.hi, b.hi - shift)
        if lo <= hi:
            for time in (lo,) if lo == hi else (lo, hi):
                tests += 1
                if b.at(time + shift) > a.at(time) + weight:
                    raise ValueError(f'walk inequality fails at departure {time}')
        end_a, end_b = a.hi, b.hi - shift
        if end_a <= end_b:
            i += 1
        if end_b <= end_a:
            j += 1
    return tests


def flights(d, db, dc):
    """Complete MZT flight set, including central self-flights."""
    n = len(d)
    goal = n + 1
    out = []
    for i in range(1, n + 1):
        out.extend(((0, i, d[i-1]), (i, 0, d[i-1]),
                    (goal, i, db[i-1]), (i, goal, db[i-1])))
        out.extend((i, j, dc[i-1][j-1]) for j in range(1, n+1))
    return out


def verify(d, db, costs, dc, passengers, planes, horizon, q, prices, potentials, rho):
    """Validate finite walk/route potentials and return a certified bound.

    Missing prices mean zero. Unknown price edges are rejected. q=0 is allowed
    only as Proposition 3.8(c)'s time-infeasibility mode; it has no cost_bound.
    Raises ValueError for malformed data or a failed inequality.
    """
    integer(horizon, 'horizon', 0)
    integer(q, 'q', 0)
    integer(passengers, 'passengers', 1)
    integer(planes, 'planes', 1)
    if planes > passengers:
        raise ValueError('planes exceed passengers')
    n = len(d)
    if n < 1 or len(db) != n or len(costs) != n or len(dc) != n:
        raise ValueError('network dimensions')
    for values in (d, db, costs):
        for value in values:
            integer(value, 'network value', 0)
    for row in dc:
        if len(row) != n:
            raise ValueError('central table dimensions')
        for value in row:
            integer(value, 'duration', 0)
    if len(potentials) != n+2 or len(rho) != n+2:
        raise ValueError('potential dimensions')
    for pieces in potentials:
        validate_pieces(pieces, horizon)
    for value in rho:
        integer(value, 'route potential')
    fl = flights(d, db, dc)
    edges = {(a, b) for a, b, _ in fl}
    for edge, value in prices.items():
        if (type(edge) is not tuple or len(edge) != 2
                or any(type(v) is not int for v in edge) or edge not in edges):
            raise ValueError('unknown price edge')
        integer(value, 'price', 0)
    if potentials[0][0].at(0) > 0 or rho[0] > 0:
        raise ValueError('initial potential must be nonpositive')
    wait_tests = 0
    for pieces in potentials:
        for index, piece in enumerate(pieces):
            if piece.lo < piece.hi:
                wait_tests += 1
                if piece.slope > 0:
                    raise ValueError('increasing wait potential')
            if index:
                wait_tests += 1
                previous = pieces[index-1]
                if piece.at(piece.lo) > previous.at(previous.hi):
                    raise ValueError('upward wait discontinuity')
    flight_tests = route_tests = 0
    landing = [0, *costs, 0]
    for a, b, duration in fl:
        price = prices.get((a, b), 0)
        route_tests += 1
        if rho[b] > rho[a] + price:
            raise ValueError('route inequality fails')
        flight_tests += shifted_le(potentials[a], potentials[b], duration,
                                   q * landing[b] - price, horizon)
    numerator = planes * potentials[-1][-1].at(horizon) + passengers * rho[-1]
    bound = -((-numerator)//q) if q else None
    return Result(numerator, q, bound, wait_tests, flight_tests, route_tests)
