"""Writes tests/thread-configs/flow-fronts.list: small instances with t = p + 2 and t = p + 3 and their fronts of all plans.

The fronts come from the time-expanded flow model of doc/theory/checks/flowplan.py (CP-SAT, one worker), through
guarantee_checks.flow_front: F(M) at every makespan M from the work bound ceil((2t - p) min_x (d_x + dbar_x) / p)
of Proposition 3.7 (proved in Lean; the hub triangles hold in every family drawn) up to the level where the cost is
(2t - p) c_min. Every plan of the model is simulated by flowplan.simulate. The model shares no code with the solver.
ut-thread-configs reads the file and compares zeno's achieved points with these fronts.

usage, from the repository root (needs ortools; three processes, about ten minutes):
    (cd experiments && uv run python ../tests/thread-configs/make_fixtures.py) > tests/thread-configs/flow-fronts.list

The families are those of guarantee_checks.py: crossed instances whose central flights satisfy the triangle inequality
(line, l1, metric, tree, chord, map), hub durations up to 5 (map: 10), costs 0 to 9. Seed 20261204. For every draw:
(p, t) = (2, 4) and (3, 5) with 2 to 4 cities, (2, 5) with 2 or 3 cities.
One line per (instance, p, t):
    n p t | d | dbar | c | the n rows of the central table, row by row | cost makespan cost makespan ... (by makespan)
"""

import random
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "doc" / "theory" / "checks"))
import guarantee_checks as G  # noqa: E402

SEED, PER_FAMILY = 20261204, 5
FAMILIES = ("line", "l1", "metric", "tree", "chord", "map")
CELLS = ((2, 4, 4), (3, 5, 4), (2, 5, 3))  # (p, t, most cities)


def one(job):
    fam, i, p, t, nmax = job
    rng = random.Random(f"{SEED}/{fam}/{i}/{nmax}")
    d, db, D = G.draw(fam, rng, 2, nmax, 5)
    n = len(d)
    c = [rng.randint(0, 9) for _ in range(n)]
    lo = -((-(2 * t - p) * G.phi0(d, db)) // p)
    front = G.flow_front(d, db, D, c, t, p, lo)
    flat = lambda xs: " ".join(map(str, xs))  # noqa: E731
    return (f"{n} {p} {t} | {flat(d)} | {flat(db)} | {flat(c)} | {flat(x for row in D for x in row)} | "
            f"{flat(x for point in front for x in point)}")


def main():
    print("# Written by tests/thread-configs/make_fixtures.py (see its docstring). Fronts of all plans, by the flow model.")
    print("# n p t | d | dbar | c | central table, row by row | cost makespan ... by increasing makespan")
    jobs = [(fam, i, p, t, nmax) for fam in FAMILIES for i in range(PER_FAMILY) for (p, t, nmax) in CELLS]
    with ProcessPoolExecutor(3) as pool:
        for line in pool.map(one, jobs):
            print(line, flush=True)


if __name__ == "__main__":
    main()
