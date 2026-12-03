"""Tests of bench/tools/describe_front.py, the descriptors of an exact front and of its instance.

    python3 -m unittest discover -s tests/describe

Hand-made fronts with known answers, a brute-force check of the supported classification on random
small fronts (a grid of rational weights, and the segments between the other points), and, with ZENO
set to a zeno binary (CTest sets it), the tool end to end on the solver's own fronts.
"""

from __future__ import annotations

import contextlib
import importlib.util
import io
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path
from types import ModuleType
from typing import Callable, cast

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TOOLS = ROOT / "bench" / "tools"


def load(name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, TOOLS / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module  # dataclasses look their module up there (Python < 3.14)
    spec.loader.exec_module(module)
    return module


df = load("describe_front")
sf = load("score_front")
ZENO = os.environ.get("ZENO")
EXAMPLE_DATA = ROOT / "site" / "problem" / "example.dat"
EXAMPLE_PDDL = ROOT / "tests" / "score" / "example.pddl"
EXAMPLE_FRONT = [(4, 20), (14, 16), (20, 14), (24, 12), (30, 10), (36, 8)]

Point = tuple[int, int]
Json = dict[str, object]
E, N, U = "extreme", "non_extreme", "unsupported"
TWO = Fraction(2)
InputError = cast(type[Exception], getattr(df, "InputError"))


def describe_front(front: list[Point], gap_factor: Fraction = TWO) -> tuple[Json, Json | None]:
    return cast(Callable[[list[Point], Fraction], tuple[Json, Json | None]], df.describe_front)(front, gap_factor)


def classify(front: list[Point]) -> list[str]:
    return cast(Callable[[list[Point]], list[str]], df.classify)(front)


def instance(d: list[int], dbar: list[int], c: list[int], t: int = 3, p: int = 2) -> object:
    return cast(Callable[..., object], df.Instance)(tuple(d), tuple(dbar), tuple(c), t, p)


def describe_instance(inst: object) -> Json:
    return cast(Callable[[object], Json], df.describe_instance)(inst)


def sub(obj: Json, key: str) -> Json:
    return cast(Json, obj[key])


def run_main(*argv: str) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        status = cast(Callable[[list[str]], int], df.main)(list(argv))
    return status, out.getvalue(), err.getvalue()


def pareto(points: list[Point]) -> list[Point]:
    best: list[Point] = []
    for c, m in sorted(set(points)):
        if not best or m < best[-1][1]:
            best.append((c, m))
    return best


# --- brute force ----------------------------------------------------------------------------------


def by_weights(front: list[Point]) -> list[str]:
    """Each point's class from a grid of rational weights lambda = a / (a + b), a, b = 1 .. W: supported
    iff it minimises a * cost + b * makespan for some (a, b), extreme iff it is the only minimiser for
    some (a, b). W = 2R + 2, R the largest range, is enough: the normal of a hull edge is an integer
    vector with entries at most R, the sum of the normals of the two edges at a vertex (or one normal
    plus a unit vector, at an end) lies strictly inside the vertex's cone, with entries at most 2R."""
    r = max(front[-1][0] - front[0][0], front[0][1] - front[-1][1])
    w = 2 * r + 2
    supported, extreme = set[int](), set[int]()
    for a in range(1, w + 1):
        for b in range(1, w + 1):
            values = [a * c + b * m for c, m in front]
            least = min(values)
            minimisers = [i for i, v in enumerate(values) if v == least]
            supported.update(minimisers)
            if len(minimisers) == 1:
                extreme.add(minimisers[0])
    return [E if i in extreme else N if i in supported else U for i in range(len(front))]


def by_segments(front: list[Point]) -> list[str]:
    """Each point's class from the segments between other points: unsupported iff strictly above the
    segment between some cheaper and some dearer point; else non-extreme iff on such a segment."""
    out: list[str] = []
    for j, (cj, mj) in enumerate(front):
        above = on = False
        for i in range(j):
            for k in range(j + 1, len(front)):
                (ci, mi), (ck, mk) = front[i], front[k]
                # (mj - mi)(ck - ci) against (mk - mi)(cj - ci): the sign of q above the line.
                side = (mj - mi) * (ck - ci) - (mk - mi) * (cj - ci)
                above = above or side > 0
                on = on or side == 0
        out.append(U if above else N if on else E)
    return out


# --- hand-made fronts -----------------------------------------------------------------------------


class HandMadeFronts(unittest.TestCase):
    def test_straight_line(self):
        front = [(0, 10), (1, 8), (2, 6), (3, 4), (5, 0)]
        out, shape = describe_front(front)
        self.assertEqual(out["classes"], [E, N, N, N, E])
        self.assertEqual(sub(out, "supported")["unsupported"], 0)
        self.assertEqual(sub(out, "supported")["supported"], 5)
        assert shape is not None
        self.assertEqual(shape["convexity_index"], "0")
        self.assertEqual(shape["hull_convexity_index"], "0")
        self.assertEqual(shape["knee_strength"], "0")
        self.assertIsNone(shape["knee_point"])
        # The staircase of collinear points, x = 0, .2, .4, .6, 1 and y = 1 - x: .2 (0 + .2 + .4) + .4 * .6,
        # below the 1/2 of the polyline.
        self.assertEqual(shape["hypervolume"], "9/25")

    def test_convex_front(self):
        front = [(0, 10), (1, 4), (3, 2), (6, 1), (10, 0)]
        out, shape = describe_front(front)
        self.assertEqual(out["classes"], [E] * 5)
        assert shape is not None
        # x = c / 10, y = m / 10; A = .03 + .14 + .255 + .38 = .805, the staircase .12 + .24 + .36.
        self.assertEqual(shape["convexity_index"], "61/200")
        self.assertEqual(shape["hull_convexity_index"], "61/200")
        self.assertEqual(shape["hypervolume"], "18/25")
        self.assertEqual(shape["knee_strength"], "1/2")
        self.assertEqual(shape["knee_point"], [1, 4])  # (3, 2) ties at 1/2; the cheaper one is named
        self.assertEqual(shape["largest_gap_squared"], "37/100")
        self.assertEqual(shape["largest_gap_at"], [[0, 10], [1, 4]])
        # Squared gaps .37, .08, .1, .17 against 2 G^2 / (k - 1)^2: 1/2 for G = 2, 1/8 for G = 1.
        self.assertEqual(shape["large_gaps"], 0)
        _, shape1 = describe_front(front, Fraction(1))
        assert shape1 is not None
        self.assertEqual(shape1["large_gaps"], 2)

    def test_unsupported_point(self):
        front = [(0, 4), (3, 3), (4, 0)]
        out, shape = describe_front(front)
        self.assertEqual(out["classes"], [E, U, E])
        self.assertEqual(sub(out, "supported")["unsupported_share"], "1/3")
        assert shape is not None
        # x = c / 4, y = m / 4: A = 3/4 (1 - 7/8) + 1/4 (1 - 3/8) = 1/4, the hull is the chord.
        self.assertEqual(shape["convexity_index"], "-1/4")
        self.assertEqual(shape["hull_convexity_index"], "0")
        self.assertEqual(shape["knee_strength"], "0")

    def test_every_class(self):
        out, _ = describe_front(EXAMPLE_FRONT)
        self.assertEqual(out["classes"], [E, N, U, E, N, E])
        self.assertEqual(out["supported"], {"extreme": 3, "non_extreme": 2, "supported": 5, "unsupported": 1,
                                            "unsupported_share": "1/6", "unsupported_share_float": 1 / 6})

    def test_one_point(self):
        out, shape = describe_front([(5, 7)])
        self.assertEqual(out["cardinality"], 1)
        self.assertEqual(out["ideal"], {"cost": 5, "makespan": 7})
        self.assertEqual(out["nadir"], {"cost": 5, "makespan": 7})
        self.assertEqual(out["range"], {"cost": 0, "makespan": 0})
        self.assertEqual(out["classes"], [E])
        self.assertIsNone(shape)

    def test_two_points(self):
        out, shape = describe_front([(1, 9), (4, 2)])
        self.assertEqual(out["classes"], [E, E])
        assert shape is not None
        self.assertEqual((shape["hypervolume"], shape["convexity_index"], shape["large_gaps"]), ("0", "0", 0))

    def test_equal_costs_or_makespans_are_not_a_front(self):
        for points in ([(3, 5), (3, 7)], [(3, 5), (4, 5)], [(1, 1), (2, 2)]):
            with self.assertRaises(InputError):
                _ = describe_front(points)

    def test_repeated_points_count_once(self):
        out, _ = describe_front([(3, 5), (3, 5), (1, 9)])
        self.assertEqual(out["cardinality"], 2)

    def test_rational_coordinates(self):
        out, shape = describe_front(cast(list[Point], [(Fraction(1, 2), 3), (1, Fraction(5, 2))]))
        self.assertEqual(out["points"], [["1/2", 3], [1, "5/2"]])
        assert shape is not None


class ShapeClasses(unittest.TestCase):
    def test_each_class_on_hand_made_fronts(self):
        fronts: dict[str, list[list[Point]]] = {
            "single": [[(5, 7)]],
            "pair": [[(1, 9), (4, 2)]],
            "linear": [[(0, 10), (1, 8), (2, 6), (3, 4), (5, 0)], [(0, 2), (1, 1), (2, 0)]],
            # every point extreme; a convex front with a non-extreme point (2, 1) on the edge (1, 2)-(3, 0);
            # three points with an extreme middle
            "convex": [[(0, 10), (1, 4), (3, 2), (6, 1), (10, 0)], [(0, 4), (1, 2), (2, 1), (3, 0)], [(0, 4), (1, 1), (4, 0)]],
            # every interior point strictly above the chord, which is the hull
            "concave": [[(0, 4), (3, 3), (4, 0)], [(0, 10), (4, 9), (7, 7), (9, 4), (10, 0)]],
            # [E, N, U, E, N, E]: interior points supported (N, E, N) and unsupported (U)
            "mixed": [EXAMPLE_FRONT, [(0, 10), (1, 5), (6, 4), (8, 0)]],
        }
        for expected, cases in fronts.items():
            for front in cases:
                out, _ = describe_front(front)
                self.assertEqual(out["shape_class"], expected, (front, out["classes"]))
        # (1, 5) is extreme and (6, 4) unsupported in the last mixed front
        self.assertEqual(describe_front([(0, 10), (1, 5), (6, 4), (8, 0)])[0]["classes"], [E, E, U, E])

    def test_gapped(self):
        front = [(0, 10), (1, 4), (3, 2), (6, 1), (10, 0)]  # squared gaps .37, .08, .1, .17
        self.assertFalse(describe_front(front)[0]["gapped"])  # threshold 2 G^2 / (k - 1)^2 = 1/2
        self.assertTrue(describe_front(front, Fraction(1))[0]["gapped"])  # 1/8: two large gaps
        self.assertFalse(describe_front([(5, 7)])[0]["gapped"])  # no two consecutive points
        self.assertFalse(describe_front([(1, 9), (4, 2)])[0]["gapped"])  # one gap, sqrt 2 < 2 sqrt 2
        self.assertTrue(describe_front([(1, 9), (4, 2)], Fraction(1, 2))[0]["gapped"])

    def test_against_brute_force(self):
        """The class from its definition, with an independent test of each part: support by the segments
        between other points (by_segments), collinearity by equal slopes from f_1, on random small fronts
        and on fronts made of collinear runs."""
        rng = random.Random(6)
        seen: set[str] = set()
        fronts = [pareto([(rng.randint(0, 12), rng.randint(0, 12)) for _ in range(rng.randint(1, 9))]) for _ in range(600)]
        for _ in range(300):
            points: list[Point] = []
            for _ in range(rng.randint(1, 3)):
                c0, m0, dc, dm = rng.randint(0, 6), rng.randint(6, 30), rng.randint(1, 3), rng.randint(1, 3)
                points += [(c0 + i * dc, m0 - i * dm) for i in range(rng.randint(1, 6))]
            fronts.append(pareto([q for q in points if q[1] >= 0]))
        for front in fronts:
            k = len(front)
            supported = [cls != U for cls in by_segments(front)]
            slopes = {Fraction(m - front[0][1], c - front[0][0]) for c, m in front[1:]}
            if k == 1:
                expected = "single"
            elif k == 2:
                expected = "pair"
            elif len(slopes) == 1:
                expected = "linear"
            elif all(supported):
                expected = "convex"
            elif not any(supported[1:-1]):
                expected = "concave"
            else:
                expected = "mixed"
                self.assertTrue(any(supported[1:-1]) and not all(supported[1:-1]))
            out, _ = describe_front(front)
            self.assertEqual(out["shape_class"], expected, front)
            seen.add(expected)
        self.assertEqual(seen, set(cast(tuple[str, ...], getattr(df, "SHAPE_CLASSES"))))


class RandomFronts(unittest.TestCase):
    def fronts(self, count: int, size: int, top: int, seed: int) -> list[list[Point]]:
        rng = random.Random(seed)
        out: list[list[Point]] = []
        while len(out) < count:
            front = pareto([(rng.randint(0, top), rng.randint(0, top)) for _ in range(rng.randint(1, size))])
            out.append(front)
        return out

    def test_classes_against_brute_force(self):
        seen: set[str] = set()
        for front in self.fronts(400, 14, 12, seed=1):
            hull = classify(front)
            self.assertEqual(hull, by_weights(front), front)
            self.assertEqual(hull, by_segments(front), front)
            seen.update(hull)
        self.assertEqual(seen, {E, N, U})  # every class occurs

    def test_collinear_runs_against_brute_force(self):
        # Points on a few lines, so that non-extreme points are frequent.
        rng = random.Random(2)
        for _ in range(200):
            points: list[Point] = []
            for _ in range(rng.randint(1, 3)):
                c0, m0, dc, dm = rng.randint(0, 6), rng.randint(6, 30), rng.randint(1, 3), rng.randint(1, 3)
                points += [(c0 + i * dc, m0 - i * dm) for i in range(rng.randint(1, 5))]
            front = pareto([q for q in points if q[1] >= 0])
            self.assertEqual(classify(front), by_weights(front), front)
            self.assertEqual(classify(front), by_segments(front), front)

    def test_hypervolume_against_score_front(self):
        hypervolume = cast(Callable[[list[tuple[float, float]], tuple[float, float]], float], sf.hypervolume)
        for front in self.fronts(200, 20, 50, seed=3):
            _, shape = describe_front(front)
            if shape is None:
                self.assertTrue(len(front) == 1)
                continue
            (c0, m1), (c1, m0) = front[0], front[-1]
            unit = [((c - c0) / (c1 - c0), (m - m0) / (m1 - m0)) for c, m in front]
            self.assertAlmostEqual(cast(float, shape["hypervolume_float"]), hypervolume(unit, (1.0, 1.0)), places=12)

    def test_identities(self):
        for front in self.fronts(200, 20, 50, seed=4):
            out, shape = describe_front(front)
            if shape is None:
                continue
            k = len(front)
            (c0, m1), (c1, m0) = front[0], front[-1]
            unit = [(Fraction(c - c0, c1 - c0), Fraction(m - m0, m1 - m0)) for c, m in front]
            kappa = Fraction(cast(str, shape["convexity_index"]))
            kappa_hull = Fraction(cast(str, shape["hull_convexity_index"]))
            hv = Fraction(cast(str, shape["hypervolume"]))
            # The polyline exceeds the staircase by the triangles between consecutive points.
            triangles = sum((Fraction(b[0] - a[0]) * (a[1] - b[1]) / 2 for a, b in zip(unit, unit[1:])), Fraction(0))
            self.assertEqual(kappa + Fraction(1, 2), hv + triangles)
            self.assertGreaterEqual(kappa_hull, max(kappa, Fraction(0)))
            self.assertEqual(kappa_hull == kappa, sub(out, "supported")["unsupported"] == 0)
            self.assertTrue(Fraction(-1, 2) < kappa < Fraction(1, 2))
            knee = Fraction(cast(str, shape["knee_strength"]))
            self.assertEqual(knee, max(1 - x - y for x, y in unit))
            gaps = [(b[0] - a[0]) ** 2 + (b[1] - a[1]) ** 2 for a, b in zip(unit, unit[1:])]
            self.assertEqual(shape["large_gaps"], sum(1 for g in gaps if g > Fraction(8, (k - 1) ** 2)))


# --- the instance ---------------------------------------------------------------------------------


class InstanceDescriptors(unittest.TestCase):
    def test_kendall_and_spearman_with_ties(self):
        # c = (1, 1, 2, 3), d + dbar = (1, 2, 2, 3): 4 concordant pairs, 1 tied in c, 1 tied in the
        # durations, so tau_b = 4 / sqrt(5 * 5). Ranks (1.5, 1.5, 3, 4) and (1, 2.5, 2.5, 4): rho = 3.75 / 4.5.
        out = describe_instance(instance([1, 2, 2, 3], [0, 0, 0, 0], [1, 1, 2, 3]))
        self.assertEqual(out["kendall"], {"pairs": 6, "concordant": 4, "discordant": 0, "tied_cost": 1,
                                          "tied_duration": 1, "numerator": 4, "denominator_squared": 25})
        self.assertAlmostEqual(cast(float, out["kendall_tau_b"]), 0.8, places=15)
        self.assertAlmostEqual(cast(float, out["spearman_rho"]), 3.75 / 4.5, places=15)

    def test_anti_correlated(self):
        out = describe_instance(instance([2, 3, 5], [2, 3, 5], [9, 6, 1]))
        self.assertEqual(out["kendall_tau_b"], -1.0)
        self.assertEqual(out["spearman_rho"], -1.0)
        self.assertEqual((out["symmetric"], out["s"], out["crossed_pairs"]), (True, 4, 0))

    def test_equal_costs_leave_the_correlation_undefined(self):
        out = describe_instance(instance([1, 2, 3], [1, 2, 3], [4, 4, 4]))
        self.assertIsNone(out["kendall_tau_b"])
        self.assertIsNone(out["spearman_rho"])
        self.assertEqual(sub(out, "kendall")["denominator_squared"], 0)
        self.assertIsNone(describe_instance(instance([1], [1], [1]))["kendall_tau_b"])

    def test_crossed_pairs(self):
        self.assertEqual(describe_instance(instance([1, 2, 3], [3, 2, 1], [1, 1, 1]))["crossed_pairs"], 3)
        # Ties on either side cross nothing: only (c1, c3), with d 1 < 2 and dbar 1 < 2.
        self.assertEqual(describe_instance(instance([1, 1, 2], [2, 1, 1], [1, 1, 1]))["crossed_pairs"], 1)

    def test_dominated_cities(self):
        # (d, dbar, c): city 2 repeats city 1, city 3 is dominated by city 1, city 5 repeats city 4.
        out = describe_instance(instance([1, 1, 2, 3, 3], [1, 1, 2, 3, 3], [5, 5, 6, 1, 1]))
        self.assertEqual((out["dominated_cities"], out["duplicate_cities"]), (3, 2))
        # Non-symmetric: no city is no slower to both hubs and no dearer than another.
        out = describe_instance(instance([1, 2], [2, 1], [3, 3], 3, 2))
        self.assertEqual((out["dominated_cities"], out["duplicate_cities"], out["symmetric"]), (0, 0, False))


# --- the command line -----------------------------------------------------------------------------


class CommandLine(unittest.TestCase):
    def test_data_file_and_front_file(self):
        with tempfile.TemporaryDirectory() as d:
            front = Path(d) / "f.front"
            _ = front.write_text("# cost makespan\n36 8\n4 20\n14 16\n20 14\n24 12\n30 10\n\n")
            status, out, _ = run_main("--front", str(front), "-n", "3", "-t", "3", "-p", "2", "-d", str(EXAMPLE_DATA))
        self.assertEqual(status, 0)
        result = cast(Json, json.loads(out))
        self.assertEqual(sub(result, "front")["points"], [list(q) for q in EXAMPLE_FRONT])
        self.assertEqual(sub(result, "instance")["kendall_tau_b"], -1.0)
        self.assertEqual(sub(result, "source")["verdict"], None)

    def test_front_of_a_problem_file_after_double_dash(self):
        status, out, _ = run_main("--front", str(EXAMPLE_PDDL), "--", "-n", "3", "-t", "3", "-p", "2", "-d", str(EXAMPLE_DATA))
        self.assertEqual(status, 0)
        self.assertEqual(sub(cast(Json, json.loads(out)), "front")["cardinality"], 6)

    def test_errors(self):
        with tempfile.TemporaryDirectory() as d:
            bad = Path(d) / "bad.front"
            _ = bad.write_text("1 5\n2 6\n")
            status, _, err = run_main("--front", str(bad), "-t", "3", "-p", "2", "-d", str(EXAMPLE_DATA))
            self.assertEqual(status, 2)
            self.assertIn("not a front", err)
            status, _, err = run_main("--front", str(EXAMPLE_PDDL), "-n", "3", "-r", "2", "-d", str(EXAMPLE_DATA))
            self.assertEqual(status, 2)
            self.assertIn("without --zeno", err)


@unittest.skipUnless(ZENO, "set ZENO to a zeno binary")
class EndToEnd(unittest.TestCase):
    zeno: str = ZENO or ""

    def test_symmetric_example(self):
        status, out, _ = run_main("--zeno", self.zeno, "-n", "3", "-t", "3", "-p", "2", "-d", str(EXAMPLE_DATA))
        self.assertEqual(status, 0)
        result = cast(Json, json.loads(out))
        self.assertEqual(sub(result, "source")["verdict"], "exact")
        self.assertEqual(sub(result, "front")["points"], [list(q) for q in EXAMPLE_FRONT])

    def test_crossed_instance_is_a_bracket(self):
        # A central flight of 1 that violates the hub triangles: nothing certifies the fastest point.
        data = ROOT / "tests" / "aligned" / "work-shortcut.dat"
        status, out, err = run_main("--zeno", self.zeno, "-n", "2", "-t", "3", "-p", "2", "-d", str(data))
        self.assertEqual(status, 0)
        result = cast(Json, json.loads(out))
        self.assertEqual(sub(result, "source")["verdict"], "bracket")
        self.assertEqual(sub(result, "instance")["crossed_pairs"], 1)
        self.assertIn("warning", err)

    def test_generator_options(self):
        status, out, _ = run_main("--zeno", self.zeno, "-n", "6", "-t", "5", "-p", "2", "-C", "2", "-D", "1", "-r", "10")
        self.assertEqual(status, 0)
        result = cast(Json, json.loads(out))
        self.assertEqual(sub(result, "instance")["n"], 6)
        self.assertLess(cast(float, sub(result, "instance")["kendall_tau_b"]), 0)  # the generator's anti-correlation

    def test_counts_match_zeno(self):
        """crossed_pairs against the `flights:` line, dominated_cities against n minus `cities`."""
        rng = random.Random(5)
        with tempfile.TemporaryDirectory() as d:
            for k in range(40):
                n = rng.randint(1, 6)
                rows = [[rng.randint(1, 6) for _ in range(n)] for _ in range(2)] + [[rng.randint(0, 5) for _ in range(n)]]
                if k % 2:
                    rows = [rows[0], rows[2]]  # symmetric
                data = Path(d) / "i.dat"
                _ = data.write_text("".join(" ".join(map(str, row)) + "\n" for row in rows))
                args = ["-n", str(n), "-t", "3", "-p", "2", "-d", str(data)]
                status, out, _ = run_main("--zeno", self.zeno, *args)
                self.assertEqual(status, 0)
                inst = sub(cast(Json, json.loads(out)), "instance")
                stderr = subprocess.run([self.zeno, *args, "--stats", "--refine-seconds", "1"], capture_output=True,
                                        text=True, check=True).stderr
                cities = re.search(r"cities (\d+)", stderr)
                assert cities is not None
                self.assertEqual(inst["dominated_cities"], n - int(cities.group(1)), rows)
                flights = re.search(r"crossed pairs (\d+)", stderr)
                if flights is not None:  # non-symmetric runs only
                    self.assertEqual(inst["crossed_pairs"], int(flights.group(1)), rows)


if __name__ == "__main__":
    _ = unittest.main()
