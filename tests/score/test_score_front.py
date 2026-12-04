"""Tests of bench/tools/score_front.py, the scorer of a planner's runs against an exact front.

    python3 -m unittest discover -s tests/score

The fixtures are the homepage example (n = 3, t = 3, p = 2, site/problem/example.dat):
example.pddl is `zeno pddl -n 3 -t 3 -p 2 -d site/problem/example.dat`, plan-20-14.ipc a plan
of cost 20 and makespan 14 that `zeno --plans` prints, written as a PDDL 2.1 planner would, with
epsilon separations, and incomplete.ipc a plan that delivers nobody. With ZENO set to a zeno
binary (CTest sets it), zeno's own front is also scored end to end.
"""

import contextlib
import importlib.util
import io
import json
import math
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
_spec = importlib.util.spec_from_file_location("score_front", ROOT / "bench" / "tools" / "score_front.py")
assert _spec is not None and _spec.loader is not None
sf = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(sf)

EXAMPLE = str(HERE / "example.pddl")
PLAN = str(HERE / "plan-20-14.ipc")
INCOMPLETE = str(HERE / "incomplete.ipc")
FRONT = [(4, 20), (14, 16), (20, 14), (24, 12), (30, 10), (36, 8)]

# Normalized by the ideal (4, 8) and the nadir (36, 20), with r = 1 + 1/(6 - 1) = 1.2, the front
# dominates 0.84625 and its two ends (4, 20) and (36, 8) dominate 0.2 + 0.24 = 0.44.
HV_FRONT = 0.84625
HV_ENDS = 0.44
# Normalized, the front is (0, 1), (5/16, 2/3), (1/2, 1/2), (5/8, 1/3), (13/16, 1/6), (1, 0). From
# the ends, a front point f is 1 - f_M away from (0, 1) and 1 - f_c from (1, 0), so IGD+ is
# (0 + 1/3 + 1/2 + 3/8 + 3/16 + 0) / 6 = 67/288.
IGD_ENDS = 67 / 288


def run_main(*argv):
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        status = sf.main(list(argv))
    return status, out.getvalue(), err.getvalue()


def write(directory, name, text):
    path = os.path.join(directory, name)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    return path


class ReadFront(unittest.TestCase):
    def test_front_from_the_comments_of_a_problem(self):
        self.assertEqual(sf.Problem(EXAMPLE).front, FRONT)

    def test_landing_costs_from_a_problem(self):
        problem = sf.Problem(EXAMPLE)
        self.assertEqual([problem.threat[f"city{i}"] for i in range(5)], [0, 9, 6, 1, 0])

    def test_front_from_cost_makespan_lines(self):
        with tempfile.TemporaryDirectory() as d:
            path = write(d, "f.front", "# cost makespan\n36 8\n4 20\n\n")
            self.assertEqual(sf.Problem(path).front, [(4, 20), (36, 8)])

    def test_problem_without_front_is_an_error(self):
        with open(EXAMPLE, encoding="utf-8") as f:
            text = f.read().split("; Pareto points")[0]
        with tempfile.TemporaryDirectory() as d:
            path = write(d, "p.pddl", text)
            with self.assertRaises(sf.InputError):
                sf.Problem(path)


class Score(unittest.TestCase):
    def test_the_front_scores_one(self):
        s = sf.score(FRONT, FRONT)
        self.assertEqual((s["found"], s["front"], s["impossible"]), (6, 6, []))
        self.assertAlmostEqual(s["hv"], 1.0)
        self.assertAlmostEqual(s["eps"], 0.0)
        self.assertAlmostEqual(s["igd_plus"], 0.0)
        self.assertAlmostEqual(s["ref"], 1.2)

    def test_the_two_ends(self):
        s = sf.score(FRONT, [(4, 20), (36, 8)])
        self.assertEqual(s["found"], 2)
        self.assertAlmostEqual(s["hv"], HV_ENDS / HV_FRONT)
        # (20, 14) is (0.5, 0.5) normalized; either end is 0.5 away from it.
        self.assertAlmostEqual(s["eps"], 0.5)
        self.assertAlmostEqual(s["igd_plus"], IGD_ENDS)

    def test_igd_plus_counts_only_where_the_point_is_worse(self):
        self.assertAlmostEqual(sf.igd_plus([(0, 0)], [(0.3, -0.5)]), 0.3)
        self.assertAlmostEqual(sf.igd_plus([(0, 0)], [(0.3, 0.4)]), 0.5)
        self.assertAlmostEqual(sf.igd_plus([(0, 0), (1, 1)], [(0.3, 0.4), (-1, -1)]), 0.0)

    def test_dominated_points_add_nothing(self):
        alone = sf.score(FRONT, [(20, 14)])
        padded = sf.score(FRONT, [(20, 14), (25, 14), (20, 15), (20, 14)])
        self.assertEqual((padded["points"], padded["found"]), (4, 1))
        self.assertAlmostEqual(padded["hv"], alone["hv"])
        self.assertAlmostEqual(padded["eps"], alone["eps"])
        self.assertAlmostEqual(padded["igd_plus"], alone["igd_plus"])

    def test_impossible_points_are_reported_and_left_out(self):
        s = sf.score(FRONT, [(3, 20), (36, 8)])
        self.assertEqual(s["impossible"], [[3, 20]])
        alone = sf.score(FRONT, [(36, 8)])
        self.assertAlmostEqual(s["hv"], alone["hv"])
        self.assertAlmostEqual(s["igd_plus"], alone["igd_plus"])

    def test_the_reference_point_changes_the_ranking_of_partial_runs(self):
        # The page's runs a and b: b ranks first at the default r = 1.2, a at r = 1.5.
        a = [(20, 14), (4, 20), (36, 8)]
        b = [(6, 20), (20, 14), (24, 12), (40, 8)]
        self.assertGreater(sf.score(FRONT, b)["hv"], sf.score(FRONT, a)["hv"])
        self.assertGreater(sf.score(FRONT, a, ref_coord=1.5)["hv"], sf.score(FRONT, b, ref_coord=1.5)["hv"])

    def test_points_beyond_the_reference_add_nothing(self):
        # (52, 8) is at normalized cost 1.5, beyond r = 1.2.
        self.assertAlmostEqual(sf.score(FRONT, [(52, 8)])["hv"], 0.0)

    def test_reference_point_can_be_set(self):
        s = sf.score(FRONT, [(4, 20), (36, 8)], ref_coord=2.0)
        self.assertAlmostEqual(s["ref"], 2.0)
        self.assertNotAlmostEqual(s["hv"], HV_ENDS / HV_FRONT)

    def test_empty_run(self):
        s = sf.score(FRONT, [])
        self.assertEqual(s["hv"], 0.0)
        self.assertEqual(s["eps"], math.inf)
        self.assertEqual(s["igd_plus"], math.inf)

    def test_front_of_one_point(self):
        s = sf.score([(5, 7)], [(5, 7)])
        self.assertEqual((s["found"], s["scale"]), (1, "relative"))
        self.assertAlmostEqual(s["hv"], 1.0)
        self.assertAlmostEqual(s["eps"], 0.0)

    def test_one_point_front_is_relative_to_the_optimum(self):
        # (66, 51) against the optimum (40, 30): 26/40 = 0.65 dearer, 21/30 = 0.7 slower.
        far = sf.score([(40, 30)], [(66, 51)])
        self.assertAlmostEqual(far["eps"], 0.7)
        self.assertAlmostEqual(far["igd_plus"], (0.65 ** 2 + 0.7 ** 2) ** 0.5)
        # The reference point is twice the optimum: (50, 30) is 0.25 dearer, so it keeps 0.75 of it.
        near = sf.score([(40, 30)], [(50, 30)])
        self.assertAlmostEqual(near["ref"], 1.0)
        self.assertAlmostEqual(near["hv"], 0.75)
        self.assertAlmostEqual(near["eps"], 0.25)
        # Twice the optimum or worse in an objective adds no volume.
        self.assertAlmostEqual(sf.score([(40, 30)], [(80, 30)])["hv"], 0.0)

    def test_one_point_front_with_a_zero_optimum(self):
        # Zero cost has no relative scale: that objective falls back to raw units.
        s = sf.score([(0, 6)], [(2, 6)])
        self.assertAlmostEqual(s["eps"], 2.0)

    def test_several_points_use_the_range(self):
        self.assertEqual(sf.score(FRONT, FRONT)["scale"], "range")


class Plans(unittest.TestCase):
    def test_the_sample_plan_is_valid(self):
        # The page shows this plan, so it must be valid. A small stand-in for VAL: replay it against
        # the domain (board and debark instantaneous, fly durative) and reject two events at the
        # same time stamp that touch the same plane or person, or two landings (both increase
        # total-cost), which PDDL 2.1 forbids.
        def touched(kind, args):
            return {a for a in args if a.startswith(("plane", "person"))} | ({"total-cost"} if kind == "land" else set())

        events = []
        with open(PLAN, encoding="utf-8") as f:
            for m in (sf.PLAN_ACTION.match(line) for line in f):
                if m:
                    name, *args = m.group(2).split()
                    t = float(m.group(1))
                    if name == "fly":
                        end = t + sf.Problem(EXAMPLE).duration[(args[1], args[2])]
                        events += [(t, "takeoff", args), (end, "land", args)]
                    else:
                        events.append((t, name, args))
        events.sort(key=lambda e: e[0])
        for i, (t1, k1, a1) in enumerate(events):
            for t2, k2, a2 in events[i + 1:]:
                if t2 - t1 > 1e-6:
                    break
                self.assertFalse(touched(k1, a1) & touched(k2, a2), f"simultaneous at {t1}: {k1} {a1}, {k2} {a2}")
        at: dict[str, str | None] = {x: "city0" for x in ("plane1", "plane2", "person1", "person2", "person3")}
        load = {}
        for t, kind, args in events:
            if kind == "takeoff":
                self.assertEqual(at[args[0]], args[1], f"{t}: fly {args}")
                at[args[0]] = None
            elif kind == "land":
                at[args[0]] = args[2]
            elif kind == "board":
                person, plane, city = args
                self.assertTrue(at[person] == at[plane] == city and plane not in load, f"{t}: board {args}")
                at[person], load[plane] = None, person
            else:
                person, plane, city = args
                self.assertTrue(load.get(plane) == person and at[plane] == city, f"{t}: debark {args}")
                at[person] = city
                del load[plane]
        self.assertTrue(all(c == "city4" for c in at.values()), at)

    def test_ipc_plan_cost_and_makespan(self):
        problem = sf.Problem(EXAMPLE)
        self.assertEqual(sf.read_run(PLAN, problem), [(20, 14.008)])

    def test_epsilon_separations_need_the_floor(self):
        status, out, _ = run_main(EXAMPLE, PLAN, "--json")
        self.assertEqual((status, json.loads(out)["found"]), (0, 0))
        status, out, _ = run_main(EXAMPLE, PLAN, "--json", "--floor-makespan")
        self.assertEqual((status, json.loads(out)["found"]), (0, 1))

    def test_directory_pools_its_files(self):
        with tempfile.TemporaryDirectory() as d:
            with open(PLAN, encoding="utf-8") as f:
                write(d, "plan.1", f.read())
            write(d, "points.txt", "4 20\n36 8\n")
            status, out, _ = run_main(EXAMPLE, d, "--json", "--floor-makespan")
        row = json.loads(out)
        self.assertEqual((status, row["points"], row["found"]), (0, 3, 3))

    def test_incomplete_plan_is_impossible(self):
        status, out, err = run_main(EXAMPLE, INCOMPLETE, "--json", "--floor-makespan")
        self.assertEqual(status, 1)
        self.assertEqual(json.loads(out)["impossible"], [[2, 5]])
        self.assertIn("no plan achieves cost 2, makespan 5", err)

    def test_plan_needs_a_problem_file(self):
        with tempfile.TemporaryDirectory() as d:
            front = write(d, "f.front", "4 20\n36 8\n")
            status, _, err = run_main(front, PLAN)
        self.assertEqual(status, 2)
        self.assertIn("citythreat", err)

    def test_problem_option_gives_the_costs_of_plans(self):
        # A non-symmetric problem carries no front: the front comes as lines, the costs from --problem.
        with tempfile.TemporaryDirectory() as d:
            front = write(d, "f.front", "\n".join(f"{c} {m}" for c, m in FRONT) + "\n")
            status, out, _ = run_main(front, PLAN, "--problem", EXAMPLE, "--json", "--floor-makespan")
        row = json.loads(out)
        self.assertEqual((status, row["points"], row["found"]), (0, 1, 1))

    def test_problem_option_needs_a_front_of_lines(self):
        status, _, err = run_main(EXAMPLE, PLAN, "--problem", EXAMPLE)
        self.assertEqual(status, 2)
        self.assertIn("--problem is for a FRONT of `cost makespan` lines", err)

    def test_malformed_points_are_an_error(self):
        with tempfile.TemporaryDirectory() as d:
            run = write(d, "run.txt", "4 20 1\n")
            status, _, err = run_main(EXAMPLE, run)
        self.assertEqual(status, 2)
        self.assertIn("expected `cost makespan`", err)


@unittest.skipUnless(os.environ.get("ZENO"), "set ZENO to a zeno binary")
class EndToEnd(unittest.TestCase):
    def test_zeno_front_against_zeno_pddl(self):
        zeno = os.environ["ZENO"]
        args = ["-n", "3", "-t", "3", "-p", "2", "-d", str(ROOT / "site" / "problem" / "example.dat")]
        with tempfile.TemporaryDirectory() as d:
            problem = os.path.join(d, "example.pddl")
            subprocess.run([zeno, "pddl", *args, "-O", problem], check=True, capture_output=True)
            front = subprocess.run([zeno, *args], check=True, capture_output=True, text=True).stdout
            run = write(d, "zeno.txt", front)
            status, out, _ = run_main(problem, run, "--json")
        row = json.loads(out)
        self.assertEqual((status, row["found"], row["front"]), (0, 6, 6))
        self.assertAlmostEqual(row["hv"], 1.0)


if __name__ == "__main__":
    unittest.main()
