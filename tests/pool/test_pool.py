"""Tests of bench/tools/pool.py, the seeded instance pool in five regimes.

    ZENO=build/release/zeno python3 -m unittest discover -s tests/pool

Without ZENO (CTest sets it), only the tests that need no solver run: the spec checks, E12's
construction against E12's own code, the exact rounding of distances, and the symmetric draws.
"""

from __future__ import annotations

import ast
import contextlib
import filecmp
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
from collections.abc import Callable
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
        ]
        for spec in bad_specs:
            with self.assertRaises(SpecError, msg=json.dumps(spec)):
                _ = parse(spec)

    def test_the_example_spec_parses(self):
        regimes = cast(list[object], fn("parse_spec")(json.loads(EXAMPLE_SPEC.read_text(encoding="utf-8"))))
        self.assertEqual([getattr(r, "name") for r in regimes], list(cast(tuple[str, ...], getattr(pool, "REGIMES"))))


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
            for row in rows:
                check_row(self, outs[0], row)

@unittest.skipUnless(ZENO, "set ZENO to a zeno binary")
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
            self.assertEqual([r["regime"] for r in rows],
                             ["sym-a1"] * 3 + ["sym-metric"] * 3 + ["ns-a1ns"] * 3 + ["ns-aligned"] * 3 + ["ns-crossed"] * 3)
            for row in rows:
                check_row(self, outs[0], row)
                if row["regime"].startswith("ns-"):
                    self.assertIn("; zeno: ", row["check"])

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
            self.assertIn("bracket", {r["verdict"] for r in described if r["regime"] == "ns-crossed"})

            # A data file changed after the draw is refused.
            first = outs[0] / rows[0]["path"]
            _ = first.write_text(first.read_text(encoding="utf-8") + "\n", encoding="utf-8")
            status, err = run_main("describe", str(outs[0]), "--zeno", self.zeno)
            self.assertEqual(status, 2)
            self.assertIn("sha256", err)


if __name__ == "__main__":
    _ = unittest.main()
