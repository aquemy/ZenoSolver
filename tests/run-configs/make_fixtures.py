"""Writes tests/run-configs/flow-fronts.list: small instances with t = p + 1 and their fronts of all plans.

The fronts come from the time-expanded flow model of doc/theory/checks/flowplan.py (CP-SAT, one worker), through
guarantee_checks.flow_front: F(M) at every makespan M from the work bound ceil((2t - p) min_x (d_x + dbar_x) / p)
of Proposition 3.7 (proved in Lean; the hub triangles hold in every family drawn) up to the level where the cost is
(2t - p) c_min. Every plan of the model is simulated by flowplan.simulate. The model shares no code with the solver.
ut-run-configs reads the file and compares zeno's achieved points with these fronts.

usage, from the repository root (needs ortools; about two minutes):
    (cd experiments && uv run python ../tests/run-configs/make_fixtures.py) > tests/run-configs/flow-fronts.list

The families are those of guarantee_checks.py: crossed instances whose central flights satisfy the triangle inequality
(line, l1, metric, tree, chord, map), 2 to 4 cities, hub durations up to 5 (map: 10), costs 0 to 9. Seed 20261203.
One line per (instance, p):
    n p | d | dbar | c | the n rows of the central table, row by row | cost makespan cost makespan ... (by makespan)
"""

import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "doc" / "theory" / "checks"))
import guarantee_checks as G  # noqa: E402

SEED, PER_FAMILY = 20261203, 6
FAMILIES = ("line", "l1", "metric", "tree", "chord", "map")


def main():
    print("# Written by tests/run-configs/make_fixtures.py (see its docstring). Fronts of all plans, by the flow model.")
    print("# n p | d | dbar | c | central table, row by row | cost makespan ... by increasing makespan")
    for fam in FAMILIES:
        for i in range(PER_FAMILY):
            rng = random.Random(f"{SEED}/{fam}/{i}")
            d, db, D = G.draw(fam, rng, 2, 4, 5)
            n = len(d)
            c = [rng.randint(0, 9) for _ in range(n)]
            for p in (2, 3):
                t = p + 1
                lo = -((-(2 * t - p) * G.phi0(d, db)) // p)
                front = G.flow_front(d, db, D, c, t, p, lo)
                flat = lambda xs: " ".join(map(str, xs))  # noqa: E731
                print(f"{n} {p} | {flat(d)} | {flat(db)} | {flat(c)} | {flat(x for row in D for x in row)} | "
                      f"{flat(x for point in front for x in point)}", flush=True)


if __name__ == "__main__":
    main()
