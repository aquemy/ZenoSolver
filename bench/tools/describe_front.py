#!/usr/bin/env python3
"""Describe a MultiZenoTravel instance and its exact Pareto front with established descriptors.

    describe_front.py [--front FRONT] [--zeno ZENO] [--gap-factor G] [--timeout S] [--out FILE]
                      [--] INSTANCE...

INSTANCE is the instance in zeno's instance options (`zeno --help`): `-n N -t T -p P -d FILE` for a
data file, or generator options. With --zeno, the instance is the data file that `ZENO generate
INSTANCE` writes, so every option zeno accepts works. Without it, only -n, -t, -p and -d are
understood, with zeno's defaults (n = 3, t = 3, p = 2), and the data file is read here: 2 lines (d,
c) or 3 lines (d, dbar, c) of n integers, then optionally a line `central` and n rows of n integers.

FRONT is the exact front: a file of `cost makespan` lines (blank lines and # comments skipped; the
output of zeno), or a problem file written by `zeno pddl` (its `; Pareto points` comments). Without
--front, `ZENO INSTANCE --stats` is run and its front is used. zeno's report then says whether that
front is exact, and `source.verdict` records it: `exact`; `bracket`, the achieved points of a
non-symmetric run whose gaps are not all certified; or `unproved`, a symmetric instance whose
central flights satisfy neither (A1) nor (AΔ). The descriptors of a bracket describe achieved
points, not the front, and a warning says so.

Output: one JSON object, on standard output or in --out. Exit status 0, or 2 on a usage or input
error. Python 3.11 or later, standard library only.

Arithmetic. Every value that classifies or compares points is computed exactly, with integers and
fractions.Fraction. Exact rationals are written as strings "p/q" (or "p"); a key ending in `_float`
holds the float of the exact value next to it. Spearman's rho is a float and decides nothing.

Front (key `front`). The input F is a set of k points (cost, makespan) that must be pairwise
incomparable: a point weakly dominated by another one is an input error (repeated lines count once).
f_1, ..., f_k are its points by increasing cost, hence decreasing makespan (`points`).

  cardinality       k.
  ideal, nadir      the componentwise minimum and maximum over F: ideal = (cost of f_1, makespan of
                    f_k), nadir = (cost of f_k, makespan of f_1).
  range             nadir - ideal, per objective.

Supported points (key `front.supported`). A point f of F is supported iff some strictly positive
weights w1, w2 > 0 make f a minimiser of w1 * cost + w2 * makespan over F; equivalently, f lies on
the boundary of the lower-left convex hull conv(F) + R^2_+. Each point is in one class:

  extreme           supported and a vertex of conv(F) + R^2_+: the unique minimiser of some strictly
                    positive weighted sum. f_1 and f_k are extreme.
  non_extreme       supported, not a vertex: it lies inside an edge of the hull, and minimises only
                    the weighted sum normal to that edge, as do the edge's two ends.
  unsupported       not supported: strictly above the hull, so no positive weighted sum finds it.
  unsupported_share unsupported / k.
  classes           the class of each point, in the order of `points`.

The hull is Andrew's monotone chain over F by increasing cost, keeping strict turns only, with exact
cross products. Every edge of it has a negative slope, so its normal is strictly positive.

Shape class (key `front.shape_class`). Exactly one of the following, for the k points f_1, ..., f_k
by increasing cost; the interior points are f_2, ..., f_{k-1}. f_1 and f_k are always extreme, so
"supported" below can be read on the interior points alone.

  single            k = 1.
  pair              k = 2.
  linear            k >= 3 and every point lies on the straight line through f_1 and f_k (exact
                    cross products); equivalently, every interior point is non_extreme.
  convex            k >= 3, not linear, and every point is supported (no unsupported point).
  concave           k >= 3 and only f_1 and f_k are supported: every interior point is unsupported.
  mixed             k >= 3 otherwise: some interior point is supported and some is unsupported.

The classes partition the fronts: for k >= 3, with u the number of unsupported interior points, u = 0
gives linear or convex, u = k - 2 concave, and 0 < u < k - 2 mixed. A linear front has u = 0 and is
therefore not convex by definition; for k = 3 the middle point decides: non_extreme (linear), extreme
(convex) or unsupported (concave).

  gapped            (key `front.gapped`) large_gaps > 0 under the gap rule of `shape` below, with
                    --gap-factor; false when k = 1 (no two consecutive points).

Shape (key `shape`; null when k = 1 or a range is 0). The points are normalised by the ideal and
the nadir, x = (cost - ideal cost) / cost range and y = (makespan - ideal makespan) / makespan
range, so f_1 = (0, 1), f_k = (1, 0) and x_1 < ... < x_k.

  hypervolume       the area of the part of [0, 1]^2 that some normalised point weakly dominates
                    (reference point (1, 1)): the sum over i < k of (x_{i+1} - x_i)(1 - y_i).
  convexity_index   kappa = A - 1/2, where A = sum over i < k of (x_{i+1} - x_i)(1 - (y_i + y_{i+1})/2)
                    is the hypervolume (reference (1, 1)) of the polyline that joins consecutive
                    normalised points. Convention: the straight segment from (0, 1) to (1, 0) has
                    A = 1/2, so collinear points give kappa = 0; kappa > 0 when the polyline bulges
                    toward the ideal (0, 0) (convex front), kappa < 0 when it bulges toward the
                    nadir (concave front); -1/2 < kappa < 1/2. The polyline, not the point set: the
                    staircase of the points (`hypervolume`) is lower than A by half the sum of
                    (x_{i+1} - x_i)(y_i - y_{i+1}), which would score collinear points below 0.
  hull_convexity_index
                    kappa_H = A_H - 1/2, the same for the polyline through the extreme points only,
                    the boundary of the lower-left hull. kappa_H >= max(kappa, 0), with kappa_H =
                    kappa iff every point is supported; kappa_H - kappa is the area between the hull
                    and the front's polyline, the size of the front's non-convex parts.
  knee_strength     the largest of 1 - x_i - y_i: the largest distance of a normalised point to the
                    chord x + y = 1 through f_1 and f_k, on the ideal's side, divided by the
                    ideal's distance 1/sqrt(2) (the knee measure of Das, Structural Optimization
                    18, 1999). It lies in [0, 1): 0 when no point is on the ideal's side of the
                    chord (collinear or concave front). knee_point is the point attaining it (the
                    cheapest if several), null when the strength is 0.
  largest_gap       the largest Euclidean distance between consecutive normalised points,
                    sqrt((x_{i+1} - x_i)^2 + (y_{i+1} - y_i)^2), compared exactly through its square
                    (`largest_gap_squared`); `largest_gap_at` gives its two points.
  large_gaps        the number of i < k whose distance exceeds tau = G * sqrt(2) / (k - 1), where
                    sqrt(2) / (k - 1) is the distance between consecutive points of k points evenly
                    spaced on the chord and G is --gap-factor (default 2). Compared exactly: squared
                    distance > 2 G^2 / (k - 1)^2. `gap_threshold_float` is tau.

Instance (key `instance`): the n central cities, with durations d to C_I and dbar to C_G and landing
costs c, as zeno builds them.

  n, t, p, s        as given; s = 2t - p, the least number of landings of a plan.
  symmetric         d = dbar (zeno's test, Instance::symmetric).
  central_table     whether the data file has a `central` block; without one, zeno's default table
                    satisfies (A1) and (A1-NS).
  kendall_tau_b     Kendall's tau-b between c and d + dbar over the n cities (Kendall, Biometrika 33,
                    1945): (n_c - n_d) / sqrt((n_0 - n_1)(n_0 - n_2)), with n_0 = n(n - 1)/2 pairs,
                    n_c concordant and n_d discordant pairs (tied in neither variable), n_1 the pairs
                    tied in c and n_2 the pairs tied in d + dbar. Negative when the dearer cities are
                    the faster ones, as in zeno's generator. Null when n < 2 or a variable is
                    constant. `kendall` holds the integers: tau_b is irrational in general, so its
                    sign and any comparison are exact through kendall.numerator = n_c - n_d and
                    kendall.denominator_squared = (n_0 - n_1)(n_0 - n_2).
  spearman_rho      Spearman's rho between c and d + dbar: Pearson's correlation of their ranks,
                    with average ranks for ties. A float, for information. Null as above.
  crossed_pairs     the pairs {x, y} of cities with d_x < d_y and dbar_y < dbar_x (Definition 1.8 of
                    doc/theory/exact-front.md); 0 when symmetric. zeno's `flights:` line reports the
                    same count.
  dominated_cities  the cities x for which another city y is no slower to either hub and no dearer
                    (d_y <= d_x, dbar_y <= dbar_x, c_y <= c_x) and either differs from x or is
                    identical to x with a smaller index. They are counted, not dropped. The count is
                    n minus zeno's `cities` statistic: its dominance reduction keeps the others.
  duplicate_cities  among those, the cities identical (same d, dbar and c) to a city of smaller index.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import math
import re
import subprocess
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from types import ModuleType
from typing import cast

HERE = Path(__file__).resolve().parent
DEFAULT_GAP_FACTOR = Fraction(2)
VERSION = 1

Number = int | Fraction
Point = tuple[Number, Number]
Unit = tuple[Fraction, Fraction]  # a normalised point
Json = dict[str, object]


def load_tool(name: str) -> ModuleType:
    """A sibling script of bench/tools, loaded as a module."""
    spec = importlib.util.spec_from_file_location(name, HERE / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module  # dataclasses look their module up there (Python < 3.14)
    spec.loader.exec_module(module)
    return module


# The front of a `zeno pddl` problem is read with score_front's patterns (its `; Pareto points`
# comments, `makespan cost` per line); the numbers themselves are read exactly here.
_score_front = load_tool("score_front")
FRONT_HEADER = cast(re.Pattern[str], getattr(_score_front, "FRONT_HEADER"))
COMMENT_PAIR = cast(re.Pattern[str], getattr(_score_front, "COMMENT_PAIR"))


class InputError(Exception):
    pass


# --- reading --------------------------------------------------------------------------------------


def exact_number(text: str) -> Number:
    """An integer, or an exact rational for a decimal or p/q string."""
    try:
        value = Fraction(text)
    except (ValueError, ZeroDivisionError):
        raise ValueError(text) from None
    return value.numerator if value.denominator == 1 else value


def read_pairs(lines: list[str], path: str) -> list[Point]:
    """`cost makespan` lines; blank lines and # comments skipped."""
    points: list[Point] = []
    for k, line in enumerate(lines, 1):
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        fields = line.replace(",", " ").split()
        if len(fields) != 2:
            raise InputError(f"{path}:{k}: expected `cost makespan`, got {line!r}")
        try:
            points.append((exact_number(fields[0]), exact_number(fields[1])))
        except ValueError:
            raise InputError(f"{path}:{k}: not two numbers: {line!r}") from None
    return points


def read_front_file(path: str) -> list[Point]:
    """The points of a `cost makespan` file or of the `; Pareto points` comments of a problem file."""
    lines = Path(path).read_text(encoding="utf-8").splitlines()
    if "(define" not in "\n".join(lines):
        return read_pairs(lines, path)
    for i, line in enumerate(lines):
        if FRONT_HEADER.match(line):
            points: list[Point] = []
            for later in lines[i + 1:]:
                m = COMMENT_PAIR.match(later)
                if not m:
                    break
                points.append((exact_number(m.group(2)), exact_number(m.group(1))))
            return points
    raise InputError(f"{path}: no `; Pareto points` comment (zeno pddl writes the front of symmetric "
                     + "instances, without --no-front)")


def as_front(points: list[Point]) -> list[Point]:
    """The points by increasing cost, checked pairwise incomparable (repeats count once)."""
    front = sorted(set(points))
    if not front:
        raise InputError("the front has no point")
    for a, b in zip(front, front[1:]):
        if b[1] >= a[1]:
            raise InputError(f"not a front: ({a[0]}, {a[1]}) weakly dominates ({b[0]}, {b[1]})")
    return front


@dataclass(frozen=True)
class Instance:
    """n central cities: durations d (to C_I), dbar (to C_G), landing costs c; t passengers, p planes;
    the central-flight table, or None for zeno's default."""

    d: tuple[int, ...]
    dbar: tuple[int, ...]
    c: tuple[int, ...]
    t: int
    p: int
    central: tuple[tuple[int, ...], ...] | None = None

    @property
    def n(self) -> int:
        return len(self.d)

    @property
    def s(self) -> int:
        return 2 * self.t - self.p

    @property
    def symmetric(self) -> bool:
        return self.d == self.dbar

    def validate(self) -> None:
        """The checks of zeno's Instance::validate."""
        n = self.n
        if n < 1:
            raise InputError("an instance needs at least one central city")
        if self.p < 1 or self.t < self.p:
            raise InputError(f"need 1 <= p <= t, got t = {self.t}, p = {self.p}")
        if len(self.dbar) != n or len(self.c) != n:
            raise InputError("d, dbar and c need one value per central city")
        if min(self.d + self.dbar + self.c) < 0:
            raise InputError("durations and costs must be non-negative")
        if self.central is not None:
            table = self.central
            if len(table) != n or any(len(row) != n for row in table):
                raise InputError("the central-flight table needs n rows of n values")
            for i in range(n):
                if table[i][i] != 0:
                    raise InputError("the central-flight table needs a zero diagonal")
                for j in range(n):
                    if table[i][j] < 0 or table[i][j] != table[j][i]:
                        raise InputError("the central-flight table must be symmetric and non-negative")

    def data_file(self) -> str:
        """The data file `zeno -d` reads: d (then dbar if not symmetric), c, then the central block."""
        rows = [self.d] if self.symmetric else [self.d, self.dbar]
        rows.append(self.c)
        text = "".join(" ".join(map(str, row)) + "\n" for row in rows)
        if self.central is not None:
            text += "central\n" + "".join(" ".join(map(str, row)) + "\n" for row in self.central)
        return text


def parse_data(text: str, t: int, p: int, path: str = "data file", n: int | None = None) -> Instance:
    """A data file: 2 rows (d, c) or 3 rows (d, dbar, c), then optionally `central` and n rows."""
    rows: list[tuple[int, ...]] = []
    table: list[tuple[int, ...]] | None = None
    for k, line in enumerate(text.splitlines(), 1):
        tokens = line.split()
        if not tokens:
            continue
        if tokens[0] == "central":
            if table is not None or len(tokens) != 1:
                raise InputError(f"{path}:{k}: 'central' must appear once, alone on its line")
            table = []
            continue
        try:
            row = tuple(int(token) for token in tokens)
        except ValueError:
            raise InputError(f"{path}:{k}: expected integers, got {line!r}") from None
        (table if table is not None else rows).append(row)
    if len(rows) not in (2, 3):
        raise InputError(f"{path}: expected 2 rows (d, c) or 3 rows (d, dbar, c), got {len(rows)}")
    if n is not None and any(len(row) != n for row in rows):
        raise InputError(f"{path}: every row needs n = {n} values")
    d, c = rows[0], rows[-1]
    dbar = rows[1] if len(rows) == 3 else rows[0]
    instance = Instance(d, dbar, c, t, p, None if table is None else tuple(table))
    instance.validate()
    return instance


def option_value(args: list[str], flag: str, default: int) -> int:
    """The integer value of an instance option (the last one given), or the default."""
    value = default
    for i, a in enumerate(args):
        if a == flag:
            if i + 1 >= len(args):
                raise InputError(f"missing value for {flag}")
            try:
                value = int(args[i + 1])
            except ValueError:
                raise InputError(f"expected an integer for {flag}, got {args[i + 1]!r}") from None
    return value


def instance_from_args(args: list[str], zeno: str | None, timeout: float | None = None) -> Instance:
    """The instance that zeno builds from its instance options."""
    t, p = option_value(args, "-t", 3), option_value(args, "-p", 2)
    if zeno:
        out = run([zeno, "generate", *args], timeout)
        if out.returncode != 0:
            raise InputError(f"zeno generate failed: {out.stderr.strip()}")
        return parse_data(out.stdout, t, p, "zeno generate")
    known = {"-n", "-t", "-p", "-d"}
    for i in range(0, len(args), 2):
        if args[i] not in known or i + 1 >= len(args):
            raise InputError(f"without --zeno only -n, -t, -p and -d are understood, got {args[i]!r}")
    path = next((args[i + 1] for i in range(0, len(args), 2) if args[i] == "-d"), None)
    if path is None:
        raise InputError("without --zeno the instance needs a data file (-d FILE)")
    try:
        text = Path(path).read_text(encoding="utf-8")
    except OSError as e:
        raise InputError(f"cannot read the data file: {e}") from None
    return parse_data(text, t, p, path, option_value(args, "-n", 3))


# --- running zeno ---------------------------------------------------------------------------------


def run(cmd: list[str], timeout: float | None) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        raise InputError(f"timed out after {timeout} s: {' '.join(cmd)}") from None
    except OSError as e:
        raise InputError(f"cannot run {cmd[0]}: {e}") from None


def zeno_verdict(stderr: str, symmetric: bool) -> str:
    """Whether zeno's front is exact, from its report on stderr: exact, bracket or unproved."""
    if symmetric:
        return "unproved" if "may not be exact" in stderr else "exact"
    if "the front is exact" in stderr:
        return "exact"
    if "the front is a bracket" in stderr:
        return "bracket"
    raise InputError("zeno's report says neither `the front is exact` nor `the front is a bracket`")


# --- descriptors of the front ---------------------------------------------------------------------


def text(value: Number) -> int | str:
    """JSON form of an exact number: an integer as is, a non-integer rational as "p/q"."""
    if isinstance(value, Fraction):
        return value.numerator if value.denominator == 1 else f"{value.numerator}/{value.denominator}"
    return value


def ratio(value: Number) -> str:
    """JSON form of an exact rational descriptor: always a string."""
    value = Fraction(value)
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def point(p: Point) -> list[int | str]:
    return [text(p[0]), text(p[1])]


def cross(o: Point, a: Point, b: Point) -> Number:
    """(a - o) x (b - o): positive when o, a, b turn counterclockwise."""
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def lower_left_hull(front: list[Point]) -> list[int]:
    """Indices of the vertices of conv(F) + R^2_+, for F by increasing cost (Andrew's monotone chain,
    strict turns only)."""
    hull: list[int] = []
    for i, p in enumerate(front):
        while len(hull) >= 2 and cross(front[hull[-2]], front[hull[-1]], p) <= 0:
            _ = hull.pop()
        hull.append(i)
    return hull


EXTREME, NON_EXTREME, UNSUPPORTED = "extreme", "non_extreme", "unsupported"
SINGLE, PAIR, LINEAR, CONVEX, CONCAVE, MIXED = "single", "pair", "linear", "convex", "concave", "mixed"
SHAPE_CLASSES = (SINGLE, PAIR, LINEAR, CONVEX, CONCAVE, MIXED)


def classify(front: list[Point]) -> list[str]:
    """The class of each point of a front given by increasing cost."""
    hull = lower_left_hull(front)
    vertices = set(hull)
    classes = [EXTREME if i in vertices else UNSUPPORTED for i in range(len(front))]
    for a, b in zip(hull, hull[1:]):
        for j in range(a + 1, b):
            turn = cross(front[a], front[b], front[j])
            assert turn >= 0, "a point below the lower hull"
            classes[j] = NON_EXTREME if turn == 0 else UNSUPPORTED
    return classes


def shape_class(front: list[Point], classes: list[str]) -> str:
    """The shape class of a front by increasing cost, from its points and their classes (module docstring)."""
    k = len(front)
    if k == 1:
        return SINGLE
    if k == 2:
        return PAIR
    if all(cross(front[0], front[-1], q) == 0 for q in front[1:-1]):
        return LINEAR
    unsupported = classes[1:-1].count(UNSUPPORTED)
    if unsupported == 0:
        return CONVEX
    if unsupported == k - 2:
        return CONCAVE
    return MIXED


def normalised(front: list[Point]) -> list[Unit] | None:
    """The points mapped to [0, 1]^2 by the ideal and the nadir; None when k = 1 or a range is 0."""
    cmin, cmax = front[0][0], front[-1][0]
    mmin, mmax = front[-1][1], front[0][1]
    if len(front) < 2 or cmax == cmin or mmax == mmin:
        return None
    rc, rm = Fraction(cmax - cmin), Fraction(mmax - mmin)
    return [(Fraction(c - cmin) / rc, Fraction(m - mmin) / rm) for c, m in front]


def staircase_area(points: list[Unit]) -> Fraction:
    """Hypervolume of normalised points by increasing x, reference (1, 1)."""
    return sum(((b[0] - a[0]) * (1 - a[1]) for a, b in zip(points, points[1:])), Fraction(0))


def polyline_area(points: list[Unit]) -> Fraction:
    """Area of [0, 1]^2 on the reference's side of the polyline through the points (by increasing x)."""
    return sum(((b[0] - a[0]) * (1 - (a[1] + b[1]) / 2) for a, b in zip(points, points[1:])), Fraction(0))


def shape(front: list[Point], classes: list[str], gap_factor: Fraction) -> Json | None:
    """The shape descriptors of a front by increasing cost, or None when undefined."""
    pts = normalised(front)
    if pts is None:
        return None
    k = len(pts)
    hv = staircase_area(pts)
    kappa = polyline_area(pts) - Fraction(1, 2)
    kappa_hull = polyline_area([q for q, cls in zip(pts, classes) if cls == EXTREME]) - Fraction(1, 2)
    depth = [1 - x - y for x, y in pts]
    knee = max(depth)
    knee_at = depth.index(knee)
    squares = [(b[0] - a[0]) ** 2 + (b[1] - a[1]) ** 2 for a, b in zip(pts, pts[1:])]
    widest = max(squares)
    widest_at = squares.index(widest)
    threshold_squared = 2 * gap_factor ** 2 / (k - 1) ** 2
    return {
        "hypervolume": ratio(hv),
        "hypervolume_float": float(hv),
        "convexity_index": ratio(kappa),
        "convexity_index_float": float(kappa),
        "hull_convexity_index": ratio(kappa_hull),
        "hull_convexity_index_float": float(kappa_hull),
        "knee_strength": ratio(knee),
        "knee_strength_float": float(knee),
        "knee_point": point(front[knee_at]) if knee > 0 else None,
        "largest_gap_squared": ratio(widest),
        "largest_gap_float": math.sqrt(widest),
        "largest_gap_at": [point(front[widest_at]), point(front[widest_at + 1])],
        "gap_factor": ratio(gap_factor),
        "gap_threshold_float": float(gap_factor) * math.sqrt(2) / (k - 1),
        "large_gaps": sum(1 for g in squares if g > threshold_squared),
    }


def describe_front(front: list[Point], gap_factor: Fraction = DEFAULT_GAP_FACTOR) -> tuple[Json, Json | None]:
    """The descriptors of a front (pairwise incomparable points), and its shape (None if undefined)."""
    front = as_front(front)
    classes = classify(front)
    k = len(front)
    counts = {cls: classes.count(cls) for cls in (EXTREME, NON_EXTREME, UNSUPPORTED)}
    ideal, nadir = (front[0][0], front[-1][1]), (front[-1][0], front[0][1])
    out: Json = {
        "cardinality": k,
        "ideal": {"cost": text(ideal[0]), "makespan": text(ideal[1])},
        "nadir": {"cost": text(nadir[0]), "makespan": text(nadir[1])},
        "range": {"cost": text(nadir[0] - ideal[0]), "makespan": text(nadir[1] - ideal[1])},
        "supported": {
            "extreme": counts[EXTREME],
            "non_extreme": counts[NON_EXTREME],
            "supported": counts[EXTREME] + counts[NON_EXTREME],
            "unsupported": counts[UNSUPPORTED],
            "unsupported_share": ratio(Fraction(counts[UNSUPPORTED], k)),
            "unsupported_share_float": counts[UNSUPPORTED] / k,
        },
        "points": [point(p) for p in front],
        "classes": classes,
        "shape_class": shape_class(front, classes),
    }
    shape_out = shape(front, classes, gap_factor)
    out["gapped"] = shape_out is not None and cast(int, shape_out["large_gaps"]) > 0
    return out, shape_out


# --- descriptors of the instance ------------------------------------------------------------------


def sign(v: int) -> int:
    return (v > 0) - (v < 0)


def kendall(x: list[int], y: list[int]) -> dict[str, int]:
    """Pair counts of Kendall's tau-b between x and y, exactly."""
    n = len(x)
    concordant = discordant = tied_x = tied_y = 0
    for i in range(n):
        for j in range(i + 1, n):
            sx, sy = sign(x[i] - x[j]), sign(y[i] - y[j])
            tied_x += sx == 0
            tied_y += sy == 0
            if sx and sy:
                if sx == sy:
                    concordant += 1
                else:
                    discordant += 1
    pairs = n * (n - 1) // 2
    return {"pairs": pairs, "concordant": concordant, "discordant": discordant, "tied_cost": tied_x,
            "tied_duration": tied_y, "numerator": concordant - discordant,
            "denominator_squared": (pairs - tied_x) * (pairs - tied_y)}


def tau_b(counts: dict[str, int]) -> float | None:
    if counts["denominator_squared"] == 0:
        return None
    return counts["numerator"] / math.sqrt(counts["denominator_squared"])


def average_ranks(values: list[int]) -> list[Fraction]:
    order = sorted(range(len(values)), key=lambda i: values[i])
    ranks = [Fraction(0)] * len(values)
    i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and values[order[j + 1]] == values[order[i]]:
            j += 1
        for k in range(i, j + 1):
            ranks[order[k]] = Fraction(i + j + 2, 2)  # ranks i + 1 .. j + 1, averaged
        i = j + 1
    return ranks


def spearman(x: list[int], y: list[int]) -> float | None:
    n = len(x)
    if n < 2:
        return None
    rx, ry = average_ranks(x), average_ranks(y)
    mx, my = sum(rx, Fraction(0)) / n, sum(ry, Fraction(0)) / n
    sxy = sum(((a - mx) * (b - my) for a, b in zip(rx, ry)), Fraction(0))
    sxx = sum(((a - mx) ** 2 for a in rx), Fraction(0))
    syy = sum(((b - my) ** 2 for b in ry), Fraction(0))
    if sxx == 0 or syy == 0:
        return None
    return float(sxy) / math.sqrt(sxx * syy)


def crossed_pairs(d: tuple[int, ...], dbar: tuple[int, ...]) -> int:
    n = len(d)
    return sum(1 for i in range(n) for j in range(i + 1, n)
               if (d[i] < d[j] and dbar[j] < dbar[i]) or (d[j] < d[i] and dbar[i] < dbar[j]))


def dominated_cities(inst: Instance) -> tuple[int, int]:
    """(dominated, duplicate) cities, as defined in the module docstring."""
    cities = list(zip(inst.d, inst.dbar, inst.c))
    dominated = duplicate = 0
    for x, cx in enumerate(cities):
        same = any(cities[y] == cx for y in range(x))
        better = any(cy != cx and all(a <= b for a, b in zip(cy, cx)) for cy in cities)
        dominated += same or better
        duplicate += same
    return dominated, duplicate


def describe_instance(inst: Instance) -> Json:
    durations = [a + b for a, b in zip(inst.d, inst.dbar)]
    counts = kendall(list(inst.c), durations)
    dominated, duplicate = dominated_cities(inst)
    return {
        "n": inst.n,
        "t": inst.t,
        "p": inst.p,
        "s": inst.s,
        "symmetric": inst.symmetric,
        "central_table": inst.central is not None,
        "kendall_tau_b": tau_b(counts),
        "kendall": counts,
        "spearman_rho": spearman(list(inst.c), durations),
        "crossed_pairs": crossed_pairs(inst.d, inst.dbar),
        "dominated_cities": dominated,
        "duplicate_cities": duplicate,
    }


def describe(inst: Instance, front: list[Point], gap_factor: Fraction = DEFAULT_GAP_FACTOR,
             source: Json | None = None) -> Json:
    """The JSON object of the tool: source, instance, front and shape."""
    front_out, shape_out = describe_front(front, gap_factor)
    return {"version": VERSION, "source": source or {}, "instance": describe_instance(inst),
            "front": front_out, "shape": shape_out}


# --- command line ---------------------------------------------------------------------------------


def gap_factor_value(value: str) -> Fraction:
    try:
        factor = Fraction(value)
    except (ValueError, ZeroDivisionError):
        raise argparse.ArgumentTypeError(f"not a number: {value!r}") from None
    if factor <= 0:
        raise argparse.ArgumentTypeError("--gap-factor must be positive")
    return factor


def main(argv: list[str] | None = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    instance_args: list[str] = []
    if "--" in argv:
        cut = argv.index("--")
        argv, instance_args = argv[:cut], argv[cut + 1:]
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter,
                                     allow_abbrev=False)
    _ = parser.add_argument("--front", help="the exact front: `cost makespan` lines, or a `zeno pddl` problem file")
    _ = parser.add_argument("--zeno", help="the zeno executable: builds the instance (zeno generate) and, "
                            + "without --front, computes the front")
    _ = parser.add_argument("--gap-factor", type=gap_factor_value, default=DEFAULT_GAP_FACTOR,
                            help="a gap is large above this many times sqrt(2)/(k-1) (default 2)")
    _ = parser.add_argument("--timeout", type=float, help="seconds allowed to each zeno run")
    _ = parser.add_argument("--out", help="write the JSON here instead of standard output")
    args, rest = parser.parse_known_args(argv)
    front_path = cast(str | None, args.front)
    zeno = cast(str | None, args.zeno)
    gap_factor = cast(Fraction, args.gap_factor)
    timeout = cast(float | None, args.timeout)
    out_path = cast(str | None, args.out)
    instance_args = rest + instance_args
    if not instance_args:
        parser.error("no instance: give zeno's instance options, e.g. -n 3 -t 3 -p 2 -d FILE")
    if not front_path and not zeno:
        parser.error("give the front (--front) or a solver to compute it (--zeno)")

    try:
        inst = instance_from_args(instance_args, zeno, timeout)
        source: Json = {"instance": instance_args}
        if front_path:
            front = read_front_file(front_path)
            source.update(front=front_path, verdict=None)
        else:
            assert zeno is not None
            out = run([zeno, *instance_args, "--stats"], timeout)
            if out.returncode != 0:
                raise InputError(f"zeno failed: {out.stderr.strip()}")
            front = read_pairs(out.stdout.splitlines(), "zeno")
            verdict = zeno_verdict(out.stderr, inst.symmetric)
            source.update(front="zeno", verdict=verdict)
            if verdict != "exact":
                print(f"describe_front: warning: zeno reports the front as {verdict}: the descriptors "
                      + "describe the points it achieves", file=sys.stderr)
        result = describe(inst, front, gap_factor, source)
    except (InputError, OSError) as e:
        print(f"describe_front: {e}", file=sys.stderr)
        return 2

    text_out = json.dumps(result, indent=2) + "\n"
    if out_path:
        _ = Path(out_path).write_text(text_out, encoding="utf-8")
    else:
        _ = sys.stdout.write(text_out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
