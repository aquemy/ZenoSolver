"""Independent dense and boundary controls for compact price verification."""
import argparse
from dataclasses import asdict
import json
from pathlib import Path
import random

from factoring_price_certificate import Piece, shifted_le, verify


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def accepted(function, *args):
    try:
        function(*args)
        return True
    except ValueError:
        return False


def value(pieces, time):
    return next(p.slope*time+p.intercept for p in pieces if p.lo <= time <= p.hi)


def random_pieces(rng, horizon):
    starts = [0] + [t for t in range(1, horizon+1) if rng.randrange(3) == 0]
    return tuple(Piece(a, b-1, rng.randint(-3, 3), rng.randint(-9, 9))
                 for a, b in zip(starts, starts[1:]+[horizon+1]))


def dense(d, db, c, dc, t, p, h, q, mu, potentials, rho):
    """Separate direct enumeration of every defining inequality, on valid data."""
    n = len(d)
    goal = n+1
    if value(potentials[0], 0) > 0 or rho[0] > 0:
        return False
    for x in range(n+2):
        for time in range(h):
            if value(potentials[x], time+1) > value(potentials[x], time):
                return False
    # Construct edges independently of the checker, by location cases.
    for a in range(n+2):
        for b in range(n+2):
            if a in (0, goal) and b in (0, goal):
                continue
            if a == 0 or b == 0:
                duration = d[(b if a == 0 else a)-1]
            elif a == goal or b == goal:
                duration = db[(b if a == goal else a)-1]
            else:
                duration = dc[a-1][b-1]
            price = mu.get((a, b), 0)
            if rho[b] > rho[a] + price:
                return False
            w = q*(c[b-1] if 0 < b < goal else 0)-price
            for time in range(h-duration+1):
                if value(potentials[b], time+duration) > value(potentials[a], time)+w:
                    return False
    return True


def dense_generated(rng, n, horizon):
    """Generate valid dense walk/route potentials before singleton encoding."""
    d = [rng.randint(1, 4) for _ in range(n)]
    db = [rng.randint(1, 4) for _ in range(n)]
    c = [rng.randint(1, 9) for _ in range(n)]
    dc = [[0 if a == b else rng.randint(1, 5) for b in range(n)] for a in range(n)]
    goal = n+1
    edges = []
    for a in range(n+2):
        for b in range(n+2):
            if a in (0, goal) and b in (0, goal):
                continue
            duration = (d[(b if a == 0 else a)-1] if 0 in (a, b)
                        else db[(b if a == goal else a)-1] if goal in (a, b)
                        else dc[a-1][b-1])
            edges.append((a, b, duration))
    mu = {(a, b): 0 if a == b else rng.randint(0, 9) for a, b, _ in edges}
    q = rng.randint(1, 4)
    table = []
    for time in range(horizon+1):
        row = table[-1].copy() if time else [0]+[10000]*(n+1)
        for a, b, duration in edges:
            if 0 < duration <= time:
                row[b] = min(row[b], table[time-duration][a]
                             +q*(c[b-1] if 0 < b < goal else 0)-mu[a, b])
        table.append(row)
    rho = [0]+[10000]*(n+1)
    for _ in range(n+2):
        for a, b, _ in edges:
            rho[b] = min(rho[b], rho[a]+mu[a, b])
    potentials = [tuple(Piece(time, time, 0, table[time][x]) for time in range(horizon+1))
                  for x in range(n+2)]
    return [d, db, c, dc, 3, 2, horizon, q, mu, potentials, rho]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    rng = random.Random(20261202)
    trials = 5000
    for _ in range(trials):
        h = rng.randint(0, 20)
        a, b = random_pieces(rng, h), random_pieces(rng, h)
        shift, w = rng.randint(0, h+2), rng.randint(-9, 9)
        expected = all(value(b, time+shift) <= value(a, time)+w
                       for time in range(h-shift+1))
        require(accepted(shifted_le, a, b, shift, w, h) == expected, 'shifted comparison')
    valid = mutated = 0
    for _ in range(250):
        data = dense_generated(rng, rng.randint(1, 4), rng.randint(0, 15))
        require(dense(*data), 'independent potential generator')
        result = verify(*data)
        require(result.numerator == data[5]*value(data[9][-1], data[6])+data[4]*data[10][-1],
                'reported numerator')
        valid += 1
        x, time = rng.randrange(len(data[9])), rng.randrange(data[6]+1)
        changed = list(data[9][x])
        piece = changed[time]
        changed[time] = Piece(time, time, 0, piece.intercept+rng.randint(1, 100))
        data[9][x] = tuple(changed)
        require(accepted(verify, *data) == dense(*data), 'mutated dense comparison')
        mutated += 1
    # Boundary fixtures: interior flight spike, vacuous edges, and singleton slopes.
    flat = (Piece(0, 4, 0, 0),)
    spike = (Piece(0, 1, 0, 0), Piece(2, 2, 0, 1), Piece(3, 4, 0, 0))
    require(not accepted(shifted_le, flat, spike, 1, 0, 4), 'interior spike accepted')
    require(shifted_le(flat, spike, 5, 0, 4) == 0, 'vacuous flight')
    singleton = [(Piece(0, 0, 7, 0),)]*3
    verify([1], [1], [0], [[0]], 1, 1, 0, 1, {}, singleton, [0]*3)
    # Known lower bound 7 for one passenger, with horizon-independent checks.
    huge = []
    for h in (10, 10**100):
        pot = [(Piece(0, h, 0, v),) for v in (0, 7, 7)]
        result = verify([1], [1], [7], [[0]], 1, 1, h, 1, {}, pot, [0]*3)
        require(result.cost_bound == 7 and result.excludes(6) and not result.excludes(7),
                'strict gap check')
        huge.append(dict(horizon_bits=h.bit_length(), **asdict(result)))
    require(huge[0]['flight_tests'] == huge[1]['flight_tests'], 'horizon scan')
    # q=0 mode: no plane can arrive by H=1 when its two legs each last 1.
    pot = [(Piece(0, 1, 0, 0),), (Piece(0, 1, -2, 1),),
           (Piece(0, 1, -2, 2),)]
    result = verify([1], [1], [7], [[0]], 1, 1, 1, 0,
                    {(0, 1): 1, (1, 2): 1}, pot, [0, 1, 2])
    require(result.cost_bound is None and result.excludes(0), 'q=0 infeasibility')
    # Malformed inputs and targeted violations must fail even under python -O.
    def base():
        return [[1], [1], [7], [[0]], 1, 1, 4, 1, {},
                [(Piece(0, 4, 0, v),) for v in (0, 7, 7)], [0]*3]
    bad = []
    class OverriddenPiece(Piece):
        def at(self, time):
            return 0
    def add(index, value):
        data = base(); data[index] = value; bad.append(data)
    add(6, -1); add(6, 1.5); add(7, -1); add(5, 0); add(5, 2)
    add(0, [True]); add(3, [[]]); add(8, {(0, 2): 0}); add(8, {(0, 1): -1})
    add(8, {(1, 1): 8})  # negative weight zero-duration loop
    add(10, [1, 0, 0]); add(10, [0, 0, 1])
    add(9, [(Piece(0, 4, 0, 0),)]*2)
    for pieces in ((), (OverriddenPiece(0, 4, 99, 99),), (Piece(1, 4, 0, 7),), (Piece(0, 3, 0, 7),),
                   (Piece(0, 1, 0, 7), Piece(3, 4, 0, 7)),
                   (Piece(0, 2, 0, 7), Piece(2, 4, 0, 7)),
                   (Piece(0, 1, 0, 7), Piece(2, 4, 0, 8)),
                   (Piece(0, 4, 1, 7),), (Piece(0, 4, 0.5, 7),)):
        data = base(); data[9][1] = pieces; bad.append(data)
    # Route test remains required even if both hub flight durations exceed H.
    data = base(); data[0] = [5]; data[1] = [5]; data[10] = [0, 0, 1]; bad.append(data)
    for data in bad:
        require(not accepted(verify, *data), 'invalid certificate accepted')
    report = dict(seed=20261202, shifted_dense_comparisons=trials,
                  valid_dense_certificates=valid, mutated_dense_comparisons=mutated,
                  rejected_controls=len(bad), huge_horizon_controls=huge,
                  q0_infeasibility=asdict(result), status='all exact controls passed')
    output = json.dumps(report, indent=2, sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(output)
    print(output, end='')


if __name__ == '__main__':
    main()
