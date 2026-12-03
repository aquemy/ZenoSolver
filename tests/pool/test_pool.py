"""Tests of bench/tools/pool.py, the seeded instance pool in five regimes.

    ZENO=build/release/zeno python3 -m unittest discover -s tests/pool

Without ZENO (CTest sets it), only the tests that need no solver run: the spec checks, E12's
construction against E12's own code, the exact rounding of distances, and the symmetric draws.
"""

from __future__ import annotations

import ast
import contextlib
import filecmp
import hashlib
import importlib.util
import io
import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from types import ModuleType
from typing import cast

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TOOLS = ROOT / "bench" / "tools"
EXAMPLE_SPEC = ROOT / "bench" / "pool-example.json"
E12 = ROOT / "experiments" / "E12_aligned_fronts" / "run.py"
ZENO = os.environ.get("ZENO")
LEAN_CHECK = os.environ.get("ZENO_LEAN_CHECK")


def load(name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, TOOLS / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module  # dataclasses look their module up there (Python < 3.14)
    spec.loader.exec_module(module)
    return module


pool = load("pool")
df = cast(ModuleType, getattr(pool, "df"))  # the describe_front that pool imported
Json = dict[str, object]
Table = list[list[int]]
SpecError = cast(type[Exception], getattr(pool, "SpecError"))
MAP_FAMILIES = cast(tuple[str, ...], getattr(pool, "MAP_FAMILIES"))


def fn(name: str) -> Callable[..., object]:
    return cast(Callable[..., object], getattr(pool, name))


def run_main(*argv: str) -> tuple[int, str]:
    err = io.StringIO()
    with contextlib.redirect_stderr(err):
        status = cast(Callable[[list[str]], int], getattr(pool, "main"))(list(argv))
    return status, err.getvalue()


def read_tsv(path: Path) -> list[dict[str, str]]:
    return cast(list[dict[str, str]], fn("read_tsv")(path))


def e12_functions() -> dict[str, Callable[..., object]]:
    """crossed_pairs, central, triangle_ok and a1ns, taken from E12's source as written (E12 itself
    imports numpy and the flow model, which this test does not need)."""
    tree = ast.parse(E12.read_text(encoding="utf-8"))
    wanted = {"crossed_pairs", "central", "triangle_ok", "a1ns"}
    nodes = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name in wanted]
    namespace: dict[str, object] = {}
    exec(compile(ast.Module(body=cast(list[ast.stmt], nodes), type_ignores=[]), str(E12), "exec"), namespace)
    return {name: cast(Callable[..., object], namespace[name]) for name in wanted}


def same_tree(a: Path, b: Path) -> list[str]:
    """The relative paths that differ between two directory trees (missing on one side, or different bytes)."""
    files_a = {p.relative_to(a) for p in a.rglob("*") if p.is_file()}
    files_b = {p.relative_to(b) for p in b.rglob("*") if p.is_file()}
    diff = sorted(str(p) for p in files_a ^ files_b)
    diff += sorted(str(p) for p in files_a & files_b if not filecmp.cmp(a / p, b / p, shallow=False))
    return diff


def spec_file(directory: str, regimes: Json) -> Path:
    path = Path(directory) / "spec.json"
    _ = path.write_text(json.dumps({"regimes": regimes}), encoding="utf-8")
    return path


def check_row(test: unittest.TestCase, directory: Path, row: dict[str, str]) -> None:
    """A drawn instance meets its regime, matches its hash, has the association's sign of Kendall's tau-b,
    and is drawn again identically from (spec, regime, index)."""
    path = directory / row["path"]
    inst = cast(Callable[..., object], getattr(df, "parse_data"))(path.read_text(encoding="utf-8"), int(row["t"]),
                                                                   int(row["p"]), row["path"], int(row["n"]))
    ok, _ = cast(tuple[bool, str], fn("python_check")(row["regime"], inst))
    test.assertTrue(ok, row)
    test.assertEqual(cast(Callable[[Path], str], fn("sha256_file"))(path), row["sha256"])
    parameters = cast(Json, json.loads(row["parameters"]))
    counts = cast(dict[str, int], cast(Callable[..., object], getattr(df, "kendall"))(
        list(cast(tuple[int, ...], getattr(inst, "c"))),
        [a + b for a, b in zip(cast(tuple[int, ...], getattr(inst, "d")), cast(tuple[int, ...], getattr(inst, "dbar")))]))
    if parameters["association"] == "anti":
        test.assertLessEqual(counts["numerator"], 0, row)
    if parameters["association"] == "correlated":
        test.assertGreaterEqual(counts["numerator"], 0, row)
    # Every draw is a function of (spec, regime, index).
    spec = cast(Json, json.loads((directory / "pool.json").read_text(encoding="utf-8")))["spec"]
    regimes = cast(list[object], fn("parse_spec")(spec))
    rs = next(r for r in regimes if getattr(r, "name") == row["regime"])
    again = fn("draw_one")(rs, int(row["index"]), ZENO, 600.0)
    test.assertEqual(getattr(again, "instance"), inst)
    test.assertEqual(getattr(again, "seed"), int(row["seed"]))


SYM_A1: Json = {"seed": 9, "draws": 6, "n": [1, 5], "t": [1, 6], "p": [1, 3], "durations": [1, 30],
                "costs": [0, 40], "associations": ["anti", "independent", "correlated"]}
MIDWAY: Json = {"seed": 21, "draws": 6, "n": [2, 7], "t": [2, 6], "p": [1, 3], "durations": [10, 30],
                "costs": [0, 40], "associations": ["anti", "independent", "correlated"]}
BEYOND: Json = dict(MIDWAY, seed=23, n=[2, 5], durations=[5, 30], hub_distance=12, slope=1)
BETWEEN: Json = dict(MIDWAY, seed=24, n=[2, 5], durations=[5, 30], hub_distance=30, detour=1.25)
OFFCENTRE: Json = dict(MIDWAY, seed=25, n=[2, 6], durations=[5, 30], hub_distance=15, line_x=5)
FAMILIES: Json = {"symmetric-line": MIDWAY, "symmetric-clusters": dict(MIDWAY, seed=22, clusters=[2, 3], cluster_width=2),
                  "asymmetric-beyond-goal": BEYOND, "asymmetric-off-centre-line": OFFCENTRE,
                  "asymmetric-between-hubs": BETWEEN}


class Spec(unittest.TestCase):
    def test_errors(self):
        parse = fn("parse_spec")
        good = dict(SYM_A1)
        bad_specs: list[object] = [
            {},
            {"regimes": {"sym-b": good}},
            {"regimes": {"sym-a1": {k: v for k, v in good.items() if k != "costs"}}},
            {"regimes": {"sym-a1": dict(good, side=4)}},
            {"regimes": {"sym-a1": dict(good, n=[3, 2])}},
            {"regimes": {"sym-a1": dict(good, associations=["anti", "inverse"])}},
            {"regimes": {"sym-a1": dict(good, t=[1, 1], p=[2, 3])}},
            {"regimes": {"ns-aligned": dict(good, n=[1, 3])}},  # a pair is needed to violate (A1-NS)
            {"regimes": {"sym-metric": dict({k: v for k, v in good.items() if k != "durations"}, side=10, n=[1, 3])}},
            {"regimes": {"sym-a1": dict(good, durations=[0, 3])}},
            # map families
            {"regimes": {"symmetric-line": dict(MIDWAY, n=[1, 4])}},  # a pair is needed to violate (A1)
            {"regimes": {"symmetric-line": dict(MIDWAY, durations=[10, 10])}},  # lo < hi
            {"regimes": {"symmetric-line": dict(MIDWAY, durations=[10, 11], n=[2, 10])}},  # 9 places on the line
            {"regimes": {"symmetric-line": dict(MIDWAY, slope=1)}},
            {"regimes": {"symmetric-clusters": dict(MIDWAY, clusters=[2, 3])}},  # no cluster_width
            {"regimes": {"symmetric-clusters": dict(MIDWAY, clusters=[12, 12], cluster_width=2)}},  # 60 > 57 places
            {"regimes": {"symmetric-clusters": dict(MIDWAY, clusters=[1, 1], cluster_width=1, n=[2, 4])}},  # 4 > 3
            {"regimes": {"symmetric-clusters": dict(MIDWAY, clusters=[1, 2], cluster_width=-1)}},
            {"regimes": {"asymmetric-beyond-goal": dict(BEYOND, hub_distance=26)}},  # cities 5..4 from C_G
            {"regimes": {"asymmetric-beyond-goal": dict(BEYOND, slope=-1)}},
            {"regimes": {"asymmetric-beyond-goal": dict(BEYOND, slope="a/b")}},
            {"regimes": {"asymmetric-beyond-goal": {k: v for k, v in BEYOND.items() if k != "slope"}}},
            {"regimes": {"asymmetric-beyond-goal": dict(BEYOND, slope=0, n=[2, 30])}},  # 14 points on the axis
            {"regimes": {"asymmetric-between-hubs": dict(BETWEEN, detour=0.9)}},
            {"regimes": {"asymmetric-between-hubs": dict(BETWEEN, hub_distance=1)}},
            {"regimes": {"asymmetric-between-hubs": dict(BETWEEN, durations=[19, 30])}},  # 19 + 19 > 1.25 * 30: no point
            {"regimes": {"asymmetric-off-centre-line": {k: v for k, v in OFFCENTRE.items() if k != "line_x"}}},
            {"regimes": {"asymmetric-off-centre-line": dict(OFFCENTRE, line_x=7.5)}},
            {"regimes": {"asymmetric-off-centre-line": dict(OFFCENTRE, line_x=4)}},  # nearer C_I than lo
            {"regimes": {"asymmetric-off-centre-line": dict(OFFCENTRE, line_x=11)}},  # nearer C_G than lo
            {"regimes": {"asymmetric-off-centre-line": dict(OFFCENTRE, hub_distance=10)}},  # 2a = G: symmetric
            {"regimes": {"asymmetric-off-centre-line": dict(OFFCENTRE, hub_distance=40, line_x=5)}},  # C_G is 35 from the line > hi
            {"regimes": {"asymmetric-off-centre-line": dict(OFFCENTRE, slope=1)}},
        ]
        for spec in bad_specs:
            with self.assertRaises(SpecError, msg=json.dumps(spec)):
                _ = parse(spec)

    def test_rationals_are_exact(self):
        regimes = cast(list[object], fn("parse_spec")({"regimes": {"asymmetric-beyond-goal": dict(BEYOND, slope=0.35),
                                                                   "asymmetric-between-hubs": dict(BETWEEN, detour="5/4")}}))
        self.assertEqual(getattr(regimes[0], "slope"), Fraction(7, 20))
        self.assertEqual(getattr(regimes[1], "detour"), Fraction(5, 4))

    def test_the_example_spec_parses(self):
        regimes = cast(list[object], fn("parse_spec")(json.loads(EXAMPLE_SPEC.read_text(encoding="utf-8"))))
        self.assertEqual([getattr(r, "name") for r in regimes], list(cast(tuple[str, ...], getattr(pool, "REGIMES"))))


class CheckerVerdicts(unittest.TestCase):
    """A checker that exits non-zero rejects the certificate; one ended by a signal (a memory ceiling's
    SIGKILL) has not judged it, and its verdict says so."""

    def test_accepted_rejected_killed_timeout(self):
        verdict_of = fn("verdict_of")
        py = [sys.executable, "-c"]
        cases = [
            ("print('ok')", "accepted", "ok"),
            ("import sys; print('bad level 3'); sys.exit(1)", "rejected", "bad level 3"),
            ("import os, signal, sys; sys.stderr.write('memwrap: killed\\n'); sys.stderr.flush(); "
             "os.kill(os.getpid(), signal.SIGKILL)", "killed", "memwrap: killed"),
            ("import os, signal; os.kill(os.getpid(), signal.SIGKILL)", "killed", f"killed by signal {9}"),
        ]
        for code, verdict, output in cases:
            self.assertEqual(verdict_of([*py, code], 30), {"verdict": verdict, "output": output}, code)
        self.assertEqual(verdict_of([*py, "import time; time.sleep(5)"], 0.2), {"verdict": "timeout", "output": ""})


class Constructions(unittest.TestCase):
    def test_e12_construction_unchanged(self):
        """pool's copy of E12's construction gives E12's tables and verdicts, from the same random state."""
        e12 = e12_functions()
        rng = random.Random(0)
        checked = 0
        for k in range(3000):
            n = rng.randint(1, 5)
            d = [rng.randint(1, 9) for _ in range(n)]
            db = [rng.randint(1, 9) for _ in range(n)]
            if k % 2:
                d, db = sorted(d), sorted(db)
            tight = rng.random() < 0.5
            self.assertEqual(fn("crossed_pairs")(d, db), e12["crossed_pairs"](d, db))
            ours = cast(Table | None, fn("central")(random.Random(k), d, db, tight))
            theirs = cast(Table | None, e12["central"](random.Random(k), d, db, tight))
            self.assertEqual(ours, theirs)
            if ours is None:
                continue
            checked += 1
            # A perturbed table too, so that both verdicts of each check occur.
            other = [row[:] for row in ours]
            if n >= 2:
                other[0][1] = other[1][0] = max(1, other[0][1] + rng.choice((-3, -1, 1, 3)))
            for table in (ours, other):
                self.assertEqual(fn("triangle_ok")(d, db, table), e12["triangle_ok"](d, db, table))
                self.assertEqual(fn("a1ns")(d, db, table), e12["a1ns"](d, db, table))
        self.assertGreater(checked, 1000)

    def test_rounded_distance_is_exact(self):
        rounded = cast(Callable[[tuple[int, int], tuple[int, int]], int], getattr(pool, "rounded_distance"))
        rng = random.Random(1)
        for _ in range(20000):
            a = (rng.randint(0, 3000), rng.randint(0, 3000))
            b = (rng.randint(0, 3000), rng.randint(0, 3000))
            if a != b:
                self.assertEqual(rounded(a, b), round(math.hypot(a[0] - b[0], a[1] - b[1])))
        self.assertEqual(rounded((0, 0), (0, 0)), 1)

    def test_symmetric_draws(self):
        """Symmetric regimes need no solver: drawn twice, identical; every instance meets its regime;
        the associations give the sign of Kendall's tau-b."""
        regimes: Json = {"sym-a1": SYM_A1,
                         "sym-metric": {"seed": 3, "draws": 6, "n": [2, 6], "t": [1, 6], "p": [1, 3], "side": 40,
                                        "costs": [0, 40], "associations": ["anti", "independent", "correlated"]}}
        with tempfile.TemporaryDirectory() as tmp:
            spec = spec_file(tmp, regimes)
            outs = [Path(tmp) / "a", Path(tmp) / "b"]
            for out in outs:
                status, err = run_main("draw", "--spec", str(spec), "--out", str(out))
                self.assertEqual(status, 0, err)
            self.assertEqual(same_tree(outs[0], outs[1]), [])
            status, err = run_main("draw", "--spec", str(spec), "--out", str(outs[0]))
            self.assertEqual(status, 2)
            self.assertIn("not empty", err)
            rows = read_tsv(outs[0] / "index.tsv")
            self.assertEqual(len(rows), 12)
            self.assertIsNone(cast(Json, json.loads((outs[0] / "pool.json").read_text(encoding="utf-8")))["zeno_sha256"])
            # No map family: no coordinates columns, so that such pools keep their bytes.
            header = (outs[0] / "index.tsv").read_text(encoding="utf-8").splitlines()[0].split("\t")
            self.assertEqual(tuple(header), getattr(pool, "INDEX_COLUMNS"))
            for row in rows:
                check_row(self, outs[0], row)

    def test_map_families_need_zeno(self):
        with tempfile.TemporaryDirectory() as tmp:
            spec = spec_file(tmp, {"symmetric-line": MIDWAY})
            status, err = run_main("draw", "--spec", str(spec), "--out", str(Path(tmp) / "a"))
        self.assertEqual(status, 2)
        self.assertIn("need --zeno", err)


def regime_spec(name: str, body: Json) -> object:
    return cast(list[object], fn("parse_spec")({"regimes": {name: body}}))[0]


def layouts(name: str, body: Json, count: int, seed: int) -> list[tuple[object, Json]]:
    """`count` maps of a family, from map_layout with every n of the spec's range (rejected attempts skipped)."""
    rs = regime_spec(name, body)
    rng = random.Random(seed)
    lo, hi = cast(tuple[int, int], getattr(rs, "n"))
    out: list[tuple[object, Json]] = []
    while len(out) < count:
        made = fn("map_layout")(rs, rng, lo + len(out) % (hi - lo + 1))
        if not isinstance(made, str):
            out.append(cast(tuple[object, Json], made))
    return out


def durations(layout: object) -> tuple[list[int], list[int], Table]:
    return cast(tuple[list[int], list[int], Table], fn("map_durations")(layout))


def cities(layout: object) -> list[tuple[int, int]]:
    return list(cast(tuple[tuple[int, int], ...], getattr(layout, "cities")))


class MapFamilies(unittest.TestCase):
    """The geometry of the map families, without the solver: every drawn map is where its family says, its
    hub durations lie in the spec's range, and the symmetric maps are symmetric by construction."""

    def test_symmetric_maps_are_symmetric_and_violate_a1(self):
        for name in ("symmetric-line", "symmetric-clusters"):
            body = cast(Json, FAMILIES[name])
            lo, hi = cast(list[int], body["durations"])
            reach = math.isqrt(hi * hi - lo * lo)
            for layout, extra in layouts(name, body, 300, seed=1):
                self.assertEqual((getattr(layout, "ci"), getattr(layout, "cg")), ((-lo, 0), (lo, 0)))
                points = cities(layout)
                self.assertEqual(len(set(points)), len(points))
                self.assertTrue(all(x == 0 and -reach <= y <= reach for x, y in points), points)
                d, db, table = durations(layout)
                # The mirror x -> -x swaps the hubs and fixes every city: d = dbar after rounding and closure.
                self.assertEqual(d, db)
                self.assertTrue(all(lo <= v <= hi for v in d), d)
                # Central flights are the distances along the line (the closure changes none of them).
                self.assertEqual(table, [[abs(a[1] - b[1]) for b in points] for a in points])
                inst = cast(Callable[..., object], getattr(df, "Instance"))(
                    tuple(d), tuple(db), tuple(0 for _ in d), 3, 2, tuple(tuple(r) for r in table))
                self.assertIsNone(fn("map_reason")(name, inst), points)
                if name == "symmetric-clusters":
                    self.check_clusters(points, extra, cast(int, body["cluster_width"]), reach)

    def check_clusters(self, points: list[tuple[int, int]], extra: Json, width: int, reach: int) -> None:
        centres = cast(list[int], extra["centres"])
        self.assertEqual(len(centres), extra["clusters"])
        self.assertEqual(centres, sorted(centres))
        self.assertTrue(all(b - a >= 2 * width + 1 for a, b in zip(centres, centres[1:])), centres)  # disjoint
        self.assertTrue(-reach + width <= centres[0] and centres[-1] <= reach - width, centres)
        owner = [[c for c in centres if abs(y - c) <= width] for _, y in points]
        self.assertTrue(all(len(o) == 1 for o in owner), (points, centres))
        self.assertEqual({o[0] for o in owner}, set(centres))  # no empty cluster

    def test_beyond_and_between_regions(self):
        """Region membership against a float computation, and the hub durations of drawn maps in range."""
        for name in ("asymmetric-beyond-goal", "asymmetric-between-hubs"):
            body = cast(Json, FAMILIES[name])
            rs = regime_spec(name, body)
            lo, hi = cast(list[int], body["durations"])
            g = cast(int, body["hub_distance"])
            region = set(cast(tuple[tuple[int, int], ...], fn("map_region")(rs)))
            for x in range(-hi, 2 * hi + g):
                for y in range(-hi - 1, hi + 2):
                    a, b = math.hypot(x, y), math.hypot(x - g, y)
                    if name == "asymmetric-beyond-goal":
                        u = x - g
                        inside = u >= 1 and lo <= b <= hi - g and abs(y) <= float(cast(int, body["slope"])) * u
                    else:
                        inside = 1 <= x <= g - 1 and lo <= a <= hi and lo <= b <= hi and a + b <= 1.25 * g + 1e-12
                    self.assertEqual((x, y) in region, inside, (name, x, y))
            seen = Counter[str]()
            for layout, _ in layouts(name, body, 300, seed=2):
                points = cities(layout)
                self.assertTrue(set(points) <= region)
                self.assertEqual(len(set(points)), len(points))
                d, db, _ = durations(layout)
                self.assertTrue(all(lo <= v <= hi for v in d + db), (d, db))
                if name == "asymmetric-beyond-goal":
                    # Farther from C_I than from C_G: before rounding by (2uG + G^2) / (d + dbar) >= 168 / 60
                    # with G = 12 and d + dbar <= 60, so by at least 2 after rounding, and the closure keeps it.
                    self.assertTrue(all(a >= b + 2 for a, b in zip(d, db)), (d, db))
                inst = cast(Callable[..., object], getattr(df, "Instance"))(
                    tuple(d), tuple(db), tuple(0 for _ in d), 3, 2, tuple(tuple(r) for r in durations(layout)[2]))
                seen[cast(str | None, fn("map_reason")(name, inst)) or "ok"] += 1
            # Both outcomes occur: crossed draws beyond the hubs, aligned ones between them (with n = 2).
            self.assertIn("ok", seen)
            self.assertIn("crossed" if name == "asymmetric-beyond-goal" else "aligned", seen)

    def test_off_centre_line_is_aligned_by_construction(self):
        """The cities lie on x = line_x within reach of both hubs; d and dbar rank them alike, differ, and
        stay in range; central flights are the distances along the line; (A1-NS) fails."""
        name = "asymmetric-off-centre-line"
        body = cast(Json, FAMILIES[name])
        lo, hi = cast(list[int], body["durations"])
        g, a = cast(int, body["hub_distance"]), cast(int, body["line_x"])
        reach = math.isqrt(hi * hi - max(a, g - a) ** 2)
        region = cast(tuple[tuple[int, int], ...], fn("map_region")(regime_spec(name, body)))
        self.assertEqual(region, tuple((a, y) for y in range(-reach, reach + 1)))
        seen = Counter[str]()
        for layout, extra in layouts(name, body, 300, seed=4):
            self.assertEqual((getattr(layout, "ci"), getattr(layout, "cg"), extra["line_x"]), ((0, 0), (g, 0), a))
            points = cities(layout)
            d, db, table = durations(layout)
            self.assertTrue(all(lo <= v <= hi for v in d + db), (d, db))
            self.assertNotEqual(d, db)
            self.assertEqual(table, [[abs(p[1] - q[1]) for q in points] for p in points])
            inst = cast(Callable[..., object], getattr(df, "Instance"))(
                tuple(d), tuple(db), tuple(0 for _ in d), 3, 2, tuple(tuple(r) for r in table))
            seen[cast(str | None, fn("map_reason")(name, inst)) or "ok"] += 1
        # With every city at most 30 from both hubs, no closure crossed a pair in these 300 maps.
        self.assertEqual(seen, Counter({"ok": 300}))

    def test_within_detour_is_exact(self):
        within = cast(Callable[[int, int, Fraction], bool], getattr(pool, "within_detour"))
        rng = random.Random(3)
        for _ in range(20000):
            a, b = rng.randint(0, 400), rng.randint(0, 400)
            bound = Fraction(rng.randint(0, 50), rng.randint(1, 4))
            total = math.sqrt(a) + math.sqrt(b)
            if abs(total - float(bound)) > 1e-9:  # equality only with perfect squares, below
                self.assertEqual(within(a, b, bound), total < float(bound), (a, b, bound))
        for i in range(12):
            for j in range(12):
                self.assertTrue(within(i * i, j * j, Fraction(i + j)))  # on the boundary
                self.assertFalse(within(i * i, j * j, Fraction(10 * (i + j) - 1, 10)))

    def test_coordinates_file_round_trip(self):
        layout = cast(Callable[..., object], getattr(pool, "Layout"))((-10, 0), (10, 0), ((0, -5), (0, 3)))
        text = cast(Callable[[str], str], getattr(layout, "coords_file"))("a title")
        read = cast(Callable[[str, str], Json], fn("read_coords"))(text, "test")
        self.assertEqual(read, {"C_I": [-10, 0], "C_G": [10, 0], "cities": [[0, -5], [0, 3]]})
        for bad in ("CI,0,0\nCG,1,0\n", "CG,1,0\nCI,0,0\nc1,0,2\n", "CI,0,0\nCG,1,0\nc1,0.5,2\n"):
            with self.assertRaises(SpecError):
                _ = fn("read_coords")(bad, "test")

@unittest.skipUnless(ZENO, "set ZENO to a zeno binary")


class Seeds(unittest.TestCase):
    def test_renamed_families_keep_their_draws(self):
        """A family renamed since its first release seeds its draws with its first name (SEED_KEY)."""
        draw_seed = cast(Callable[[str, int, int], int], fn("draw_seed"))
        first = {"symmetric-line": "midway-line", "symmetric-clusters": "midway-clusters",
                 "asymmetric-beyond-goal": "beyond-hubs", "asymmetric-between-hubs": "between-hubs"}
        for name, old in first.items():
            want = int.from_bytes(hashlib.sha256(f"{old}/3000001/17".encode()).digest()[:8], "big")
            self.assertEqual(draw_seed(name, 3000001, 17), want, name)
        new = int.from_bytes(hashlib.sha256(b"asymmetric-off-centre-line/5/0").digest()[:8], "big")
        self.assertEqual(draw_seed("asymmetric-off-centre-line", 5, 0), new)
        self.assertEqual(draw_seed("ns-aligned", 5, 0), int.from_bytes(hashlib.sha256(b"ns-aligned/5/0").digest()[:8], "big"))


class WithZeno(unittest.TestCase):
    zeno: str = ZENO or ""

    def test_flights_match_zeno(self):
        """The Python port of zeno's checkFlights against zeno's own report, on random tables."""
        flights = fn("flights")
        rng = random.Random(2)
        line = re.compile(r"flights: A1-NS (yes|no), T (yes|no), aligned (yes|no), crossed pairs (\d+)")
        with tempfile.TemporaryDirectory() as tmp:
            data = Path(tmp) / "i.dat"
            for k in range(60):
                n = rng.randint(2, 4)
                symmetric = k % 3 == 0
                d = [rng.randint(1, 9) for _ in range(n)]
                db = d if symmetric else [rng.randint(1, 9) for _ in range(n)]
                table = [[0] * n for _ in range(n)]
                for i in range(n):
                    for j in range(i + 1, n):
                        table[i][j] = table[j][i] = rng.randint(1, 20)
                c = [rng.randint(0, 9) for _ in range(n)]
                inst = cast(Callable[..., object], getattr(df, "Instance"))(
                    tuple(d), tuple(db), tuple(c), 2, 1, tuple(tuple(row) for row in table))
                if not symmetric and d == db:
                    continue
                _ = data.write_text(cast(Callable[[], str], getattr(inst, "data_file"))(), encoding="utf-8")
                stderr = subprocess.run([self.zeno, "-n", str(n), "-t", "2", "-p", "1", "-d", str(data), "--stats",
                                         "--refine-seconds", "0"], capture_output=True, text=True, check=True).stderr
                f = flights(inst)
                if symmetric:
                    a1, tri = cast(bool, getattr(f, "a1")), cast(bool, getattr(f, "triangle"))
                    said = ("satisfy (A1)" in stderr, "(AΔ)" in stderr and "neither" not in stderr)
                    self.assertEqual(said[0], a1, stderr)
                    self.assertEqual(said[1], tri, stderr)
                    continue
                m = line.search(stderr)
                assert m is not None
                self.assertEqual((m.group(1) == "yes", m.group(2) == "yes", m.group(3) == "yes", int(m.group(4))),
                                 (getattr(f, "a1ns"), getattr(f, "hub_triangles"), getattr(f, "aligned"),
                                  getattr(f, "crossed")), (d, db, table))

    def test_metric_durations_match_zeno_generate(self):
        metric = cast(Callable[[random.Random, int, int], tuple[list[int], Table, Json]], getattr(pool, "metric_durations"))
        with tempfile.TemporaryDirectory() as tmp:
            coords = Path(tmp) / "coords.txt"
            for seed in range(20):
                n = 2 + seed % 5
                d, table, points = metric(random.Random(seed), n, 60)
                hub = cast(list[int], points["hub"])
                cities = cast(list[list[int]], points["cities"])
                listed = [hub, *cities]
                if len({tuple(q) for q in listed}) < len(listed):
                    continue  # zeno gives coincident points a flight of 0, pool of 1
                _ = coords.write_text("".join(f"{x},{y}\n" for x, y in listed), encoding="utf-8")
                out = subprocess.run([self.zeno, "generate", "-n", str(n), "-t", "1", "-p", "1", "--metric", "plane",
                                      "--hubs", "same", "--coords", str(coords)], capture_output=True, text=True,
                                     check=True).stdout.split("\n")
                self.assertEqual(out[0].split(), [str(v) for v in d])
                self.assertEqual([row.split() for row in out[3:3 + n]], [[str(v) for v in row] for row in table])

    def test_example_spec_draws_twice_identically_and_describes(self):
        with tempfile.TemporaryDirectory() as tmp:
            outs = [Path(tmp) / "a", Path(tmp) / "b"]
            for out in outs:
                status, err = run_main("draw", "--spec", str(EXAMPLE_SPEC), "--out", str(out), "--zeno", self.zeno)
                self.assertEqual(status, 0, err)
            self.assertEqual(same_tree(outs[0], outs[1]), [])
            rows = read_tsv(outs[0] / "index.tsv")
            regimes = cast(tuple[str, ...], getattr(pool, "REGIMES"))
            self.assertEqual([r["regime"] for r in rows], [name for name in regimes for _ in range(3)])
            for row in rows:
                check_row(self, outs[0], row)
                if row["regime"].startswith("ns-") or row["regime"] in MAP_FAMILIES:
                    self.assertIn("; zeno: ", row["check"])
                self.assertEqual(bool(row["coords"]), row["regime"] in MAP_FAMILIES, row)

            argv = ["describe", str(outs[0]), "--zeno", self.zeno, "--refine-seconds", "1", "--workers", "2"]
            status, err = run_main(*(argv + (["--check", LEAN_CHECK] if LEAN_CHECK else [])))
            self.assertEqual(status, 0, err)
            described = read_tsv(outs[0] / "descriptors.tsv")
            self.assertEqual([r["id"] for r in described], [r["id"] for r in rows])
            for r in described:
                self.assertEqual((r["status"], r["regime_confirmed"]), ("ok", "yes"), r)
                if r["regime"].startswith("sym"):
                    self.assertEqual(r["verdict"], "exact", r)
                if r["verdict"] == "exact":
                    self.assertEqual(r["cpp_check"], "accepted", r)
                    if LEAN_CHECK:
                        self.assertEqual(r["lean_check"], "accepted", r)
                else:
                    self.assertEqual(r["cpp_check"], "", r)
                result = cast(Json, json.loads((outs[0] / "describe" / f"{r['id']}.json").read_text(encoding="utf-8")))
                descriptors = cast(Json, result["descriptors"])
                self.assertEqual(cast(Json, descriptors["source"])["verdict"], r["verdict"])
                self.assertEqual(cast(Json, descriptors["front"])["cardinality"], int(r["cardinality"]))
                self.assertIn(r["shape_class"], cast(tuple[str, ...], getattr(df, "SHAPE_CLASSES")))
                self.assertIn(r["gapped"], ("yes", "no"))
                if r["regime"] in MAP_FAMILIES:  # describe carries the map
                    row = next(x for x in rows if x["id"] == r["id"])
                    coordinates = cast(Json, result["coordinates"])
                    read = cast(Json, fn("read_coords")((outs[0] / row["coords"]).read_text(encoding="utf-8"), row["coords"]))
                    self.assertEqual({k: coordinates[k] for k in read}, read)
                    self.assertEqual(len(cast(list[object], coordinates["cities"])), int(r["n"]))
                else:
                    self.assertNotIn("coordinates", result)
            # A crossed instance with two planes or more may stay a bracket. With one plane the front is
            # exact (Corollary 5.18, certified by the kind odd): the draw that was a bracket has one plane.
            one_plane = [r for r in described if r["regime"] == "ns-crossed" and int(r["p"]) == 1]
            self.assertTrue(one_plane)
            for r in one_plane:
                self.assertEqual(r["verdict"], "exact", r)

            # A data file or a coordinates file changed after the draw is refused.
            for changed in (outs[0] / rows[0]["path"], outs[1] / next(r["coords"] for r in rows if r["coords"])):
                _ = changed.write_text(changed.read_text(encoding="utf-8") + "\n", encoding="utf-8")
                status, err = run_main("describe", str(changed.parent.parent), "--zeno", self.zeno)
                self.assertEqual(status, 2)
                self.assertIn("sha256", err)

    def test_map_families_by_the_solver(self):
        """Every instance of each map family has its family's property as zeno itself reports it, read here
        from its --stats-json record and not through pool.py's checks: symmetric with (AΔ) and not (A1)
        (symmetric families), aligned with route T+AL (aligned families), crossed with route none
        (asymmetric-between-hubs); and zeno's
        own metric generator, given the coordinates file, builds the durations of the data file."""
        regimes: Json = {name: dict(cast(Json, body), draws=8) for name, body in FAMILIES.items()}
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "pool"
            status, err = run_main("draw", "--spec", str(spec_file(tmp, regimes)), "--out", str(out), "--zeno", self.zeno)
            self.assertEqual(status, 0, err)
            rows = read_tsv(out / "index.tsv")
            self.assertEqual(Counter(r["regime"] for r in rows), {name: 8 for name in FAMILIES})
            for row in rows:
                check_row(self, out, row)
                name, n, data = row["regime"], row["n"], out / row["path"]
                coords = out / row["coords"]
                self.assertEqual(cast(Callable[[Path], str], fn("sha256_file"))(coords), row["coords_sha256"])
                stats = Path(tmp) / "stats.json"
                _ = subprocess.run([self.zeno, "-n", n, "-t", row["t"], "-p", row["p"], "-d", str(data), "--refine-seconds",
                                    "0", "--stats-json", str(stats)], capture_output=True, text=True, check=True)
                record = cast(Json, json.loads(stats.read_text(encoding="utf-8")))
                symmetric, flights = cast(Json, record["instance"])["symmetric"], cast(Json, record["flights"])
                if name.startswith("symmetric"):
                    self.assertEqual((symmetric, flights["a1"], flights["triangle"], flights["route"]),
                                     (True, False, True, "AD"), row)
                else:
                    self.assertEqual((symmetric, flights["a1_ns"], flights["hub_triangles"]), (False, False, True), row)
                    beyond = name in ("asymmetric-beyond-goal", "asymmetric-off-centre-line")  # aligned
                    self.assertEqual((flights["aligned"], flights["crossed_pairs"] == 0, flights["route"]),
                                     (beyond, beyond, "T+AL" if beyond else "none"), row)
                generated = subprocess.run([self.zeno, "generate", "-n", n, "-t", row["t"], "-p", row["p"], "--metric",
                                            "plane", "--hubs", "apart", "--coords", str(coords), "-r", "1"],
                                           capture_output=True, text=True, check=True).stdout.splitlines()
                written = data.read_text(encoding="utf-8").splitlines()
                rows_of_durations = 1 if name.startswith("symmetric") else 2  # d, then dbar if not symmetric
                self.assertEqual(generated[:rows_of_durations], written[:rows_of_durations], row)
                self.assertEqual(generated[rows_of_durations + 1:], written[rows_of_durations + 1:], row)  # the central block
                # The hub durations lie in the spec's range.
                lo, hi = cast(list[int], cast(Json, FAMILIES[name])["durations"])
                values = [int(v) for line in written[:rows_of_durations] for v in line.split()]
                self.assertTrue(all(lo <= v <= hi for v in values), row)


if __name__ == "__main__":
    _ = unittest.main()
