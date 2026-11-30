#!/usr/bin/env python3
"""Draw a seeded pool of MultiZenoTravel instances in five regimes, and describe every instance.

    pool.py draw --spec SPEC.json --out DIR --zeno ZENO [--timeout S] [--workers N]
    pool.py describe DIR --zeno ZENO [--timeout S] [--workers N] [--refine-seconds S]
                     [--threads N] [--check ZENO_CHECK]

Python 3.11 or later, standard library only. The assumptions named below are those of
doc/theory/exact-front.md: (A1), (A1-NS), (AΔ) (Definition 1.4) and the hub triangles (T) and
crossed pairs (Definition 1.8). A central flight d_ij joins central cities i and j; without a
`central` block in the data file, zeno uses its default table d_ij = max(d_i, dbar_i) + max(d_j,
dbar_j) + 100.

Regimes (names exact). An instance must meet every condition of its regime, tested as stated, or it
is drawn again.

  sym-a1      Symmetric (d = dbar), no central block: the default table satisfies (A1), d_ij >= d_i +
              d_j, so central flights are useless and the front is exact (Theorems 4.4 and 4.5).
              Tested in Python: (A1) on the default table.
  sym-metric  Symmetric, with a central table that satisfies the triangle inequality (AΔ) over C_I,
              C_G and the central cities, and violates (A1): the front is exact through (AΔ)
              (Theorems 4.4 and 4.5), and some central flight is shorter than its hub detour.
              Tested in Python: (AΔ) holds, (A1) fails. `describe` also reads zeno's report
              "central flights satisfy (AΔ), not (A1)".
  ns-a1ns     Non-symmetric (d != dbar), no central block: the default table satisfies (A1-NS),
              d_ij >= min(d_i + d_j, dbar_i + dbar_j), so the front is exact (Corollary 5.6). Crossed
              pairs are allowed. Tested in Python and by zeno's `flights:` line: A1-NS yes, route
              A1-NS.
  ns-aligned  Non-symmetric, aligned (no crossed pair), with a central table within (AΔ), hence (T),
              that violates (A1-NS): only Theorem 5.12 (route T+AL) makes the front exact. Tested in
              Python and by zeno's `flights:` line: A1-NS no, T yes, aligned yes, crossed pairs 0,
              route T+AL.
  ns-crossed  Non-symmetric, at least one crossed pair, with a central table within (AΔ) that
              violates (A1-NS): no theorem applies, and zeno reports a bracket unless lemma R alone
              closes it. These are the open instances. Tested in Python and by zeno's `flights:`
              line: A1-NS no, T yes, aligned no, crossed pairs as counted in Python (at least 1),
              route none.

SPEC. A JSON object {"regimes": {NAME: REGIME, ...}}, with one REGIME object per regime drawn:

  seed          base seed, an integer.
  draws         the number of instances.
  n, t, p       [lo, hi], inclusive integer ranges: n, then t in [max(t_lo, p_lo), t_hi], then p in
                [p_lo, min(p_hi, t)].
  durations     [lo, hi], lo >= 1: the hub durations d_i, dbar_i (every regime but sym-metric).
  side          sym-metric only: the points have integer coordinates in [0, side].
  costs         [lo, hi], lo >= 0: the landing costs.
  associations  a non-empty list of "anti", "independent", "correlated": draw i uses entry i mod its
                length, so the modes alternate.
  tight         ns-aligned and ns-crossed: the probability that every central flight starts at its
                least value (default 0.5, as in E12).

Seeds. Draw i of regime R uses random.Random(S), where S is the integer of the first 8 bytes (big
endian) of sha256("R/SEED/i"); index.tsv records S. It draws n, t and p, then makes attempts until the
conditions hold, each drawing the durations and the central table, then the costs. An instance thus
depends only on its regime's spec, R and i; the solver's test only accepts or rejects it, and a
rejection after the Python test accepted is reported, since one of the two tests is then wrong.

Constructions, per attempt.
  sym-a1      d_i uniform in `durations`, dbar = d.
  sym-metric  the hub and the n cities are points with integer coordinates uniform in [0, side]^2.
              Each flight lasts the Euclidean distance between its ends rounded to the nearest
              integer (exactly, through integer square roots; no tie can occur), at least 1; then
              every duration becomes its shortest path over the flights (Floyd-Warshall over the hub
              and the cities), so (AΔ) holds exactly. zeno generate --metric plane --hubs same builds
              such instances too; this one is computed here so that the pool does not depend on
              zeno's generator.
  ns-a1ns     d_i and dbar_i uniform in `durations`, independently, until d != dbar.
  ns-aligned  draw() of experiments/E12_aligned_fronts/run.py: d and dbar uniform, each sorted
              increasingly (so aligned), again if d = dbar; `tight` with probability `tight`; then
              central(): each flight uniform in [lo, hi] (lo if tight), with lo = max(1, |d_i - d_j|,
              |dbar_i - dbar_j|) and hi = min(d_i + d_j, dbar_i + dbar_j), again if some lo > hi,
              then closed under shortest paths among the central cities; kept if (AΔ) holds
              (triangle_ok) and (A1-NS) fails.
  ns-crossed  as ns-aligned, but d and dbar are not sorted, and kept only with a crossed pair.

Costs. v_1, ..., v_n uniform integers in `costs`, then:
  independent c_i = v_i.
  correlated  the v sorted increasingly go to the cities by increasing d_i + dbar_i (ties by index):
              the dearer cities are the slower ones.
  anti        the same with the v sorted decreasingly: the dearer cities are the faster ones, as in
              zeno's generator (anti-correlated only).
The realised association, Kendall's tau-b between c and d + dbar, is a descriptor (`describe`).

Output of draw, in DIR, which must be new or empty; drawing the same spec twice gives identical
files.
  REGIME/ID.dat  the data file (zeno -d), ID = REGIME-iiii.
  index.tsv      id, regime, index, seed, n, t, p, parameters (compact JSON: association, ranges,
                 attempts, zeno_rejections, and tight, or side and the points), check (which tests
                 established the regime), path (relative to DIR), sha256 (of the data file).
  pool.json      the spec, its sha256, and the sha256 of the zeno binary that checked the regimes.

describe. For each instance of index.tsv, whose sha256 is checked first:
  1. zeno -n N -t T -p P -d FILE --stats [--refine-seconds S] [--threads N], timed (wall and CPU
     seconds, peak RSS of the child): the front, zeno's verdict (exact; bracket, a non-symmetric
     front with gaps not all certified; unproved), its assumptions, its statistics, and whether its
     report confirms the regime;
  2. when the front is exact, the same with --certificate DIR/certificates/ID.cert (timed apart),
     then `zeno check` on the certificate and, with --check, the Lean zeno-check: their verdicts;
  3. describe_front.py on the instance and the front (achieved points for a bracket).
  Writes DIR/describe/ID.json (everything) and DIR/descriptors.tsv (one row per instance). Instances
  that time out or fail keep a row with their status. With --workers above 1 the timings are
  contended, and zeno uses every core unless --threads is given.

descriptors.tsv: id, regime, n, t, p, s, status, verdict, assumptions, regime_confirmed, seconds,
cpu_seconds, peak_rss_mib, certificate_seconds, cpp_check, lean_check, cardinality, extreme,
non_extreme, unsupported, unsupported_share, hypervolume, convexity_index, hull_convexity_index,
knee_strength, largest_gap, large_gaps, kendall_tau_b, spearman_rho, crossed_pairs, dominated_cities,
duplicate_cities, levels, cities, states. Exact values are written exactly (p/q), the others as
floats; describe_front.py's docstring defines the descriptors. Empty cells are undefined values.

Exit status: 0 done, 1 some instance failed or was not confirmed, 2 usage or input error.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from fractions import Fraction
from math import isqrt
from pathlib import Path
from typing import TypeVar, cast

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import describe_front as df  # noqa: E402  # pyright: ignore[reportImplicitRelativeImport]  (a sibling script)

VERSION = 1
REGIMES = ("sym-a1", "sym-metric", "ns-a1ns", "ns-aligned", "ns-crossed")
ASSOCIATIONS = ("anti", "independent", "correlated")
MAX_ATTEMPTS = 100_000
Json = dict[str, object]
Table = list[list[int]]
T = TypeVar("T")
R = TypeVar("R")


class SpecError(Exception):
    pass


# --- the assumptions, as zeno tests them (src/zeno/flights.cpp) -----------------------------------


@dataclass(frozen=True)
class Flights:
    a1: bool
    a1ns: bool
    triangle: bool  # (AΔ)
    hub_triangles: bool  # (T)
    crossed: int

    @property
    def aligned(self) -> bool:
        return self.crossed == 0


def central_flight(inst: df.Instance, i: int, j: int) -> int:
    """The duration of the flight between central cities i != j: the table's, or zeno's default."""
    if inst.central is not None:
        return inst.central[i][j]
    return max(inst.d[i], inst.dbar[i]) + max(inst.d[j], inst.dbar[j]) + 100


def flights(inst: df.Instance) -> Flights:
    """checkFlights of src/zeno/flights.cpp, in Python: (A1) (under symmetry), (A1-NS), (AΔ), (T), and
    the number of crossed pairs."""
    n, goal = inst.n, inst.n + 1
    a1, a1ns, hub = inst.symmetric, True, True
    for i in range(n):
        for j in range(i + 1, n):
            dij = central_flight(inst, i, j)
            west, east = inst.d[i] + inst.d[j], inst.dbar[i] + inst.dbar[j]
            a1 = a1 and dij >= west
            a1ns = a1ns and dij >= min(west, east)
            hub = hub and dij >= max(abs(inst.d[i] - inst.d[j]), abs(inst.dbar[i] - inst.dbar[j]))

    def dur(a: int, b: int) -> int:  # locations: 0 = C_I, 1..n central, n + 1 = C_G
        a, b = min(a, b), max(a, b)
        if a == 0:
            return inst.d[b - 1]
        if b == goal:
            return inst.dbar[a - 1]
        return central_flight(inst, a - 1, b - 1)

    def hubs(a: int, b: int) -> bool:
        return {a, b} == {0, goal}

    triangle = True
    for a in range(goal + 1):
        for b in range(a + 1, goal + 1):
            if hubs(a, b):
                continue
            ab = dur(a, b)
            for x in range(goal + 1):
                if x not in (a, b) and not hubs(a, x) and not hubs(x, b) and ab > dur(a, x) + dur(x, b):
                    triangle = False
                    break
            if not triangle:
                break
        if not triangle:
            break
    return Flights(a1, a1ns, triangle, hub, df.crossed_pairs(inst.d, inst.dbar))


def python_check(regime: str, inst: df.Instance) -> tuple[bool, str]:
    """Whether the instance meets its regime's conditions, by the Python test, and what was tested."""
    f = flights(inst)
    if regime == "sym-a1":
        return inst.symmetric and inst.central is None and f.a1, "python: A1 (default table)"
    if regime == "sym-metric":
        return inst.symmetric and inst.central is not None and f.triangle and not f.a1, "python: AΔ, not A1"
    if regime == "ns-a1ns":
        return not inst.symmetric and f.a1ns, "python: A1-NS (default table)"
    if regime == "ns-aligned":
        ok = not inst.symmetric and f.aligned and f.triangle and f.hub_triangles and not f.a1ns
        return ok, "python: aligned, AΔ, not A1-NS"
    if regime == "ns-crossed":
        ok = not inst.symmetric and f.crossed >= 1 and f.triangle and f.hub_triangles and not f.a1ns
        return ok, f"python: crossed pairs {f.crossed}, AΔ, not A1-NS"
    raise SpecError(f"unknown regime {regime!r}")


FLIGHTS_LINE = re.compile(r"^flights: A1-NS (yes|no), T (yes|no), aligned (yes|no), crossed pairs (\d+), route (\S+)$",
                          re.MULTILINE)


def solver_check(regime: str, inst: df.Instance, stderr: str) -> tuple[bool, str]:
    """Whether zeno's report confirms the regime: its `flights:` line (non-symmetric, with --stats),
    or its report on a symmetric central table."""
    if regime == "sym-a1":
        ok = "central flights" not in stderr and "may not be exact" not in stderr
        return ok, "zeno: default table"
    if regime == "sym-metric":
        return "central flights satisfy (AΔ), not (A1)" in stderr, "zeno: AΔ, not A1"
    m = FLIGHTS_LINE.search(stderr)
    if m is None:
        return False, "zeno: no flights line"
    a1ns, tri, aligned, crossed, route = m.group(1), m.group(2), m.group(3), int(m.group(4)), m.group(5)
    line = m.group(0)[len("flights: "):]
    if regime == "ns-a1ns":
        return a1ns == "yes" and route == "A1-NS", f"zeno: {line}"
    if regime == "ns-aligned":
        return (a1ns, tri, aligned, crossed, route) == ("no", "yes", "yes", 0, "T+AL"), f"zeno: {line}"
    if regime == "ns-crossed":
        expected = df.crossed_pairs(inst.d, inst.dbar)
        ok = (a1ns, tri, aligned, route) == ("no", "yes", "no", "none") and crossed == expected >= 1
        return ok, f"zeno: {line}"
    raise SpecError(f"unknown regime {regime!r}")


# --- E12's construction (experiments/E12_aligned_fronts/run.py), unchanged ------------------------
# Copied rather than imported: E12 imports numpy and the flow model, and the pool must not change when
# an experiment does. tests/pool checks that these functions still agree with E12's.


def crossed_pairs(d: list[int], db: list[int]) -> list[tuple[int, int]]:
    """Pairs of cities that the two hubs rank in opposite order."""
    n = len(d)
    return [(i, j) for i in range(n) for j in range(n) if d[i] < d[j] and db[j] < db[i]]


def central(rng: random.Random, d: list[int], db: list[int], tight: bool) -> Table | None:
    """A central table within the triangle inequality, or None if the hub durations leave no room.

    Each flight is drawn between the least value the triangles through a hub allow and the shorter
    hub detour (the least value if `tight`), then closed under shortest paths among the cities."""
    n = len(d)
    D = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            lo = max(1, abs(d[i] - d[j]), abs(db[i] - db[j]))
            hi = min(d[i] + d[j], db[i] + db[j])
            if lo > hi:
                return None
            D[i][j] = D[j][i] = lo if tight else rng.randint(lo, hi)
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if len({i, j, k}) == 3 and D[i][k] + D[k][j] < D[i][j]:
                    D[i][j] = D[i][k] + D[k][j]
    return D


def triangle_ok(d: list[int], db: list[int], D: Table) -> bool:
    """The triangle inequality on every triple of existing flights (there is no flight C_I - C_G)."""
    n = len(d)
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            if D[i][j] < 1 or D[i][j] != D[j][i]:
                return False
            if d[j] > d[i] + D[i][j] or db[j] > db[i] + D[i][j]:
                return False
            if D[i][j] > d[i] + d[j] or D[i][j] > db[i] + db[j]:
                return False
            if any(D[i][j] > D[i][k] + D[k][j] for k in range(n) if k not in (i, j)):
                return False
    return True


def a1ns(d: list[int], db: list[int], D: Table) -> bool:
    """(A1-NS): every central flight is at least as long as the shorter hub detour."""
    n = len(d)
    return all(D[i][j] >= min(d[i] + d[j], db[i] + db[j]) for i in range(n) for j in range(n) if i != j)


# --- the spec -------------------------------------------------------------------------------------


@dataclass(frozen=True)
class RegimeSpec:
    name: str
    seed: int
    draws: int
    n: tuple[int, int]
    t: tuple[int, int]
    p: tuple[int, int]
    costs: tuple[int, int]
    associations: tuple[str, ...]
    durations: tuple[int, int] | None = None
    side: int | None = None
    tight: float = 0.5


def _int(value: object, where: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise SpecError(f"{where}: expected an integer, got {value!r}")
    return value


def _range(value: object, where: str, least: int) -> tuple[int, int]:
    if not isinstance(value, list) or len(cast(list[object], value)) != 2:
        raise SpecError(f"{where}: expected [lo, hi], got {value!r}")
    items = cast(list[object], value)
    lo, hi = _int(items[0], where), _int(items[1], where)
    if not least <= lo <= hi:
        raise SpecError(f"{where}: need {least} <= lo <= hi, got [{lo}, {hi}]")
    return lo, hi


def parse_spec(data: object) -> list[RegimeSpec]:
    """The regimes of a spec, in the order of REGIMES, checked."""
    if not isinstance(data, dict) or set(cast(dict[str, object], data)) - {"regimes", "comment"}:
        raise SpecError('the spec is a JSON object {"regimes": {...}} (and optionally "comment")')
    regimes = cast(dict[str, object], data).get("regimes")
    if not isinstance(regimes, dict) or not regimes:
        raise SpecError('"regimes" must be a non-empty object')
    out: list[RegimeSpec] = []
    for name, body in cast(dict[str, object], regimes).items():
        if name not in REGIMES:
            raise SpecError(f"unknown regime {name!r} (regimes: {', '.join(REGIMES)})")
        if not isinstance(body, dict):
            raise SpecError(f"{name}: expected an object")
        spec = cast(dict[str, object], body)
        allowed = {"seed", "draws", "n", "t", "p", "costs", "associations", "comment"}
        allowed |= {"side"} if name == "sym-metric" else {"durations"}
        allowed |= {"tight"} if name in ("ns-aligned", "ns-crossed") else set()
        required = allowed - {"comment", "tight"}
        if missing := required - set(spec):
            raise SpecError(f"{name}: missing {', '.join(sorted(missing))}")
        if unknown := set(spec) - allowed:
            raise SpecError(f"{name}: unknown {', '.join(sorted(unknown))}")
        associations = spec["associations"]
        if (not isinstance(associations, list) or not associations
                or any(a not in ASSOCIATIONS for a in cast(list[object], associations))):
            raise SpecError(f"{name}.associations: a non-empty list of {', '.join(ASSOCIATIONS)}")
        n = _range(spec["n"], f"{name}.n", 2 if name in ("sym-metric", "ns-aligned", "ns-crossed") else 1)
        p = _range(spec["p"], f"{name}.p", 1)
        t = _range(spec["t"], f"{name}.t", 1)
        if t[1] < p[0]:
            raise SpecError(f"{name}: t can never reach p (t <= {t[1]} < {p[0]} <= p)")
        tight = spec.get("tight", 0.5)
        if isinstance(tight, bool) or not isinstance(tight, (int, float)) or not 0 <= tight <= 1:
            raise SpecError(f"{name}.tight: a probability, got {tight!r}")
        draws = _int(spec["draws"], f"{name}.draws")
        if draws < 0:
            raise SpecError(f"{name}.draws: must be non-negative")
        side = _int(spec["side"], f"{name}.side") if "side" in spec else None
        if side is not None and side < 1:
            raise SpecError(f"{name}.side: must be positive")
        out.append(RegimeSpec(
            name=name, seed=_int(spec["seed"], f"{name}.seed"), draws=draws, n=n, t=t, p=p,
            costs=_range(spec["costs"], f"{name}.costs", 0),
            associations=tuple(cast(list[str], associations)),
            durations=_range(spec["durations"], f"{name}.durations", 1) if "durations" in spec else None,
            side=side, tight=float(tight)))
    return sorted(out, key=lambda r: REGIMES.index(r.name))


# --- drawing --------------------------------------------------------------------------------------


def draw_seed(regime: str, seed: int, index: int) -> int:
    return int.from_bytes(hashlib.sha256(f"{regime}/{seed}/{index}".encode()).digest()[:8], "big")


def rounded_distance(a: tuple[int, int], b: tuple[int, int]) -> int:
    """The Euclidean distance between integer points rounded to the nearest integer, exactly, and at
    least 1. sqrt(q) is never a half-integer for an integer q, so there is no tie."""
    q = (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
    r = isqrt(q)
    return max(1, r + 1 if q - r * r > r else r)


def metric_durations(rng: random.Random, n: int, side: int) -> tuple[list[int], Table, Json]:
    """Hub durations and central table from random points (hub first), closed under shortest paths."""
    points = [(rng.randint(0, side), rng.randint(0, side)) for _ in range(n + 1)]
    dist = [[0 if a == b else rounded_distance(points[a], points[b]) for b in range(n + 1)] for a in range(n + 1)]
    for k in range(n + 1):
        for a in range(n + 1):
            for b in range(n + 1):
                if dist[a][k] + dist[k][b] < dist[a][b]:
                    dist[a][b] = dist[a][k] + dist[k][b]
    d = [dist[0][i] for i in range(1, n + 1)]
    table = [[dist[i][j] for j in range(1, n + 1)] for i in range(1, n + 1)]
    return d, table, {"hub": list(points[0]), "cities": [list(q) for q in points[1:]]}


def draw_costs(rng: random.Random, association: str, lo: int, hi: int, d: list[int], dbar: list[int]) -> list[int]:
    values = [rng.randint(lo, hi) for _ in range(len(d))]
    if association == "independent":
        return values
    order = sorted(range(len(d)), key=lambda i: (d[i] + dbar[i], i))
    ranked = sorted(values, reverse=association == "anti")
    costs = [0] * len(d)
    for city, value in zip(order, ranked):
        costs[city] = value
    return costs


def construct(rs: RegimeSpec, rng: random.Random, n: int) -> tuple[list[int], list[int], Table | None, Json] | None:
    """One attempt at the durations and the central table, or None to draw again."""
    extra: Json = {}
    if rs.name == "sym-metric":
        assert rs.side is not None
        d, table, extra["points"] = metric_durations(rng, n, rs.side)
        return d, d, table, extra
    assert rs.durations is not None
    lo, hi = rs.durations
    if rs.name in ("sym-a1", "ns-a1ns"):
        d = [rng.randint(lo, hi) for _ in range(n)]
        if rs.name == "sym-a1":
            return d, d, None, extra
        db = [rng.randint(lo, hi) for _ in range(n)]
        return (d, db, None, extra) if d != db else None
    # ns-aligned (E12's draw) and ns-crossed: the same, without sorting
    aligned = rs.name == "ns-aligned"
    d = [rng.randint(lo, hi) for _ in range(n)]
    db = [rng.randint(lo, hi) for _ in range(n)]
    if aligned:
        d, db = sorted(d), sorted(db)
    if d == db or bool(crossed_pairs(d, db)) == aligned:
        return None
    tight = rng.random() < rs.tight
    table = central(rng, d, db, tight)
    if table is None or not triangle_ok(d, db, table) or a1ns(d, db, table):
        return None
    extra["tight"] = tight
    return d, db, table, extra


@dataclass
class Drawn:
    regime: str
    index: int
    seed: int
    instance: df.Instance
    parameters: Json
    check: str

    @property
    def id(self) -> str:
        return f"{self.regime}-{self.index:04d}"

    @property
    def path(self) -> str:
        return f"{self.regime}/{self.id}.dat"


def zeno_args(inst: df.Instance, path: str) -> list[str]:
    return ["-n", str(inst.n), "-t", str(inst.t), "-p", str(inst.p), "-d", path]


def zeno_report(zeno: str, inst: df.Instance, timeout: float) -> str:
    """zeno's stderr on the instance, with --stats and no refinement: enough for its flights line."""
    with tempfile.TemporaryDirectory() as tmp:
        data = Path(tmp) / "instance.dat"
        _ = data.write_text(inst.data_file(), encoding="utf-8")
        cmd = [zeno, *zeno_args(inst, str(data)), "--stats", "--refine-seconds", "0"]
        try:
            out = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            raise SpecError(f"zeno took more than {timeout} s to check an instance; raise --timeout, since a "
                            + "timeout must not decide the pool") from None
    if out.returncode != 0:
        raise SpecError(f"zeno failed on a drawn instance: {out.stderr.strip()}")
    return out.stderr


def draw_one(rs: RegimeSpec, index: int, zeno: str | None, timeout: float) -> Drawn:
    """Draw i of a regime: a function of the regime's spec and i (zeno only accepts or rejects)."""
    seed = draw_seed(rs.name, rs.seed, index)
    rng = random.Random(seed)
    n = rng.randint(*rs.n)
    t = rng.randint(max(rs.t[0], rs.p[0]), rs.t[1])
    p = rng.randint(rs.p[0], min(rs.p[1], t))
    association = rs.associations[index % len(rs.associations)]
    rejections = 0
    for attempt in range(1, MAX_ATTEMPTS + 1):
        made = construct(rs, rng, n)
        if made is None:
            continue
        d, db, table, extra = made
        costs = draw_costs(rng, association, rs.costs[0], rs.costs[1], d, db)
        inst = df.Instance(tuple(d), tuple(db), tuple(costs), t, p,
                           None if table is None else tuple(tuple(row) for row in table))
        ok, check = python_check(rs.name, inst)
        if not ok:
            continue
        if not inst.symmetric:
            if zeno is None:
                raise SpecError("non-symmetric regimes need --zeno to check the instances")
            confirmed, said = solver_check(rs.name, inst, zeno_report(zeno, inst, timeout))
            if not confirmed:
                rejections += 1
                print(f"pool: warning: {rs.name} draw {index} attempt {attempt}: the Python test accepts it, zeno "
                      + f"does not ({said}); drawn again", file=sys.stderr)
                continue
            check += "; " + said
        parameters: Json = {"association": association, "attempts": attempt, "costs": list(rs.costs),
                            "zeno_rejections": rejections}
        if rs.durations is not None:
            parameters["durations"] = list(rs.durations)
        if rs.side is not None:
            parameters["side"] = rs.side
        parameters.update(extra)
        return Drawn(rs.name, index, seed, inst, parameters, check)
    raise SpecError(f"{rs.name} draw {index}: no instance after {MAX_ATTEMPTS} attempts; widen the ranges")


def pmap(fn: Callable[[T], R], items: Iterable[T], workers: int) -> list[R]:
    """Order-preserving map over threads (the work is in subprocesses)."""
    items = list(items)
    if workers <= 1:
        return [fn(x) for x in items]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        return list(pool.map(fn, items))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def compact(value: object) -> str:
    return json.dumps(value, separators=(",", ":"), sort_keys=True, ensure_ascii=False)


INDEX_COLUMNS = ("id", "regime", "index", "seed", "n", "t", "p", "parameters", "check", "path", "sha256")


def write_tsv(path: Path, columns: tuple[str, ...], rows: list[dict[str, str]]) -> None:
    lines = ["\t".join(columns)]
    for row in rows:
        cells = [row.get(c, "") for c in columns]
        assert not any("\t" in c or "\n" in c for c in cells), cells
        lines.append("\t".join(cells))
    _ = path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def read_tsv(path: Path) -> list[dict[str, str]]:
    lines = path.read_text(encoding="utf-8").splitlines()
    if not lines:
        raise SpecError(f"{path}: empty")
    header = lines[0].split("\t")
    return [dict(zip(header, line.split("\t"))) for line in lines[1:] if line]


def draw(spec_path: Path, out: Path, zeno: str | None, timeout: float, workers: int) -> int:
    try:
        raw = cast(object, json.loads(spec_path.read_text(encoding="utf-8")))
    except (OSError, json.JSONDecodeError) as e:
        raise SpecError(f"cannot read the spec: {e}") from None
    regimes = parse_spec(raw)
    if out.exists() and any(out.iterdir()):
        raise SpecError(f"{out} is not empty: draw writes a pool into a new or empty directory")
    jobs = [(rs, i) for rs in regimes for i in range(rs.draws)]
    drawn = pmap(lambda job: draw_one(job[0], job[1], zeno, timeout), jobs, workers)
    out.mkdir(parents=True, exist_ok=True)
    rows: list[dict[str, str]] = []
    for item in drawn:
        path = out / item.path
        path.parent.mkdir(parents=True, exist_ok=True)
        _ = path.write_text(item.instance.data_file(), encoding="utf-8")
        inst = item.instance
        rows.append({"id": item.id, "regime": item.regime, "index": str(item.index), "seed": str(item.seed),
                     "n": str(inst.n), "t": str(inst.t), "p": str(inst.p), "parameters": compact(item.parameters),
                     "check": item.check, "path": item.path, "sha256": sha256_file(path)})
    write_tsv(out / "index.tsv", INDEX_COLUMNS, rows)
    pool: Json = {"tool": "bench/tools/pool.py", "version": VERSION, "spec": raw,
                  "spec_sha256": hashlib.sha256(compact(raw).encode()).hexdigest(),
                  "zeno_sha256": sha256_file(Path(shutil.which(zeno) or zeno)) if zeno else None}
    _ = (out / "pool.json").write_text(json.dumps(pool, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    counts = {rs.name: rs.draws for rs in regimes}
    print(f"pool: {len(rows)} instances in {out} ({', '.join(f'{k} {v}' for k, v in counts.items())})", file=sys.stderr)
    return 0


# --- describing -----------------------------------------------------------------------------------


@dataclass
class Measured:
    status: str  # ok, timeout, error
    returncode: int | None
    wall: float
    cpu: float | None
    rss_bytes: int | None
    stdout: str
    stderr: str


def run_measured(cmd: list[str], timeout: float | None) -> Measured:
    """Run cmd once; its wall and CPU time and peak RSS (reaped with wait4, as bench/tools/run_suite.py
    does), with stdout and stderr in temporary files so that neither can block the child."""
    with tempfile.TemporaryFile(mode="w+") as out, tempfile.TemporaryFile(mode="w+") as err:
        start = time.perf_counter()
        proc = subprocess.Popen(cmd, stdout=out, stderr=err)
        while True:
            pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid != 0:
                break
            if timeout is not None and time.perf_counter() - start > timeout:
                proc.kill()
                _ = os.wait4(proc.pid, 0)
                proc.returncode = -9  # already reaped; keep Popen from waiting again
                return Measured("timeout", None, float(timeout), None, None, "", "")
            time.sleep(0.001)
        wall = time.perf_counter() - start
        proc.returncode = code = os.waitstatus_to_exitcode(status)
        _ = out.seek(0)
        _ = err.seek(0)
        stdout, stderr = out.read(), err.read()
    rss = usage.ru_maxrss if sys.platform == "darwin" else usage.ru_maxrss * 1024
    return Measured("ok" if code == 0 else "error", code, wall, usage.ru_utime + usage.ru_stime, rss, stdout, stderr)


def read_stats(stderr: str) -> Json:
    """zeno's --stats report, parsed from its stderr.

    STATS-JSON: zeno is gaining a machine-readable --stats-json (branch feat/solver-level-stats). When
    it lands, read that here instead, and keep this parser for older binaries."""
    stats: Json = {}
    patterns: list[tuple[str, tuple[str, ...]]] = [
        (r"^levels (-?\d+)\.\.(-?\d+) \(x(\d+), (\d+) levels\), cities (\d+), max tree (\d+)$",
         ("lowest_level", "highest_level", "scale", "levels", "cities", "max_tree")),
        (r"^settled: bracket (\d+), pairs (\d+), chains (\d+), monotone (\d+), exact (\d+)$",
         ("settled_bracket", "settled_pairs", "settled_chains", "settled_monotone", "exact_calls")),
        (r"^work: (\d+) states, (\d+) relaxations$", ("states", "relaxations")),
    ]
    for pattern, keys in patterns:
        m = re.search(pattern, stderr, re.MULTILINE)
        if m:
            stats.update({k: int(v) for k, v in zip(keys, m.groups())})
    m = re.search(r"^seconds: table (\S+), bracket (\S+), chains (\S+), exact (\S+), plans (\S+)$", stderr, re.MULTILINE)
    if m:
        stats["seconds"] = dict(zip(("table", "bracket", "chains", "exact", "plans"), map(float, m.groups())))
    m = re.search(r"^gap proofs:(.*)$", stderr, re.MULTILINE)
    if m:
        words = m.group(1).split()
        stats["gap_proofs"] = {words[i]: int(words[i + 1]) for i in range(0, len(words) - 1, 2)}
    m = FLIGHTS_LINE.search(stderr)
    if m:
        stats["flights"] = {"a1ns": m.group(1) == "yes", "hub_triangles": m.group(2) == "yes",
                            "aligned": m.group(3) == "yes", "crossed_pairs": int(m.group(4)), "route": m.group(5)}
    m = re.search(r"^non-symmetric instance: (\d+) achieved points; fastest makespan ([^;]+); (\d+) of (\d+) gaps certified",
                  stderr, re.MULTILINE)
    if m:
        stats["bracket"] = {"achieved": int(m.group(1)), "fastest": m.group(2), "gaps_certified": int(m.group(3)),
                            "gaps": int(m.group(4))}
    return stats


def assumptions(stderr: str, inst: df.Instance) -> str:
    """What zeno's exact front rests on, from its report."""
    m = re.search(r"the front is exact, assuming (.+)$", stderr, re.MULTILINE)
    if m:
        return m.group(1).strip()
    if inst.symmetric:
        m = re.search(r"^central flights satisfy (.+?): the front is exact", stderr, re.MULTILINE)
        if m:  # "(A1)", "(A1) and (AΔ)", "(AΔ), not (A1)", or "neither (A1) nor (AΔ), but the relaxation L ..."
            return m.group(1).replace("(", "").replace(")", "")
        return "A1 (default table)" if inst.central is None else ""
    return ""


@dataclass
class Options:
    zeno: str
    timeout: float | None
    refine_seconds: float | None
    threads: int | None
    check: str | None
    gap_factor: Fraction = field(default_factory=lambda: Fraction(2))


def verdict_of(cmd: list[str], timeout: float | None) -> Json:
    """The verdict of a certificate checker: accepted (exit 0) or rejected, and its first line."""
    try:
        out = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"verdict": "timeout", "output": ""}
    first = (out.stdout.strip() or out.stderr.strip()).splitlines()
    return {"verdict": "accepted" if out.returncode == 0 else "rejected", "output": first[0] if first else ""}


def describe_one(directory: Path, row: dict[str, str], opts: Options) -> Json:
    path = directory / row["path"]
    if sha256_file(path) != row["sha256"]:
        raise SpecError(f"{row['path']}: its sha256 differs from index.tsv")
    inst = df.parse_data(path.read_text(encoding="utf-8"), int(row["t"]), int(row["p"]), row["path"], int(row["n"]))
    args = zeno_args(inst, str(path))
    extra = (["--refine-seconds", str(opts.refine_seconds)] if opts.refine_seconds is not None else []) + \
        (["--threads", str(opts.threads)] if opts.threads is not None else [])
    out: Json = {"id": row["id"], "regime": row["regime"], "index": int(row["index"]), "seed": int(row["seed"]),
                 "path": row["path"], "sha256": row["sha256"], "zeno_args": [*args[:-1], row["path"], *extra]}
    run = run_measured([opts.zeno, *args, "--stats", *extra], opts.timeout)
    out.update(status=run.status, seconds=run.wall, cpu_seconds=run.cpu,
               peak_rss_mib=None if run.rss_bytes is None else run.rss_bytes / (1 << 20))
    if run.status != "ok":
        out["error"] = run.stderr.strip()[-2000:] if run.status == "error" else f"timeout after {opts.timeout} s"
        return out
    verdict = df.zeno_verdict(run.stderr, inst.symmetric)
    confirmed, said = solver_check(row["regime"], inst, run.stderr)
    out.update(verdict=verdict, assumptions=assumptions(run.stderr, inst), regime_confirmed=confirmed,
               regime_report=said, stats=read_stats(run.stderr), report=run.stderr.strip().splitlines())
    if verdict == "exact":
        cert = directory / "certificates" / f"{row['id']}.cert"
        cert.parent.mkdir(parents=True, exist_ok=True)
        made = run_measured([opts.zeno, *args, *extra, "--certificate", str(cert)], opts.timeout)
        certificate: Json = {"status": made.status, "seconds": made.wall}
        if made.status == "ok" and cert.exists():
            certificate.update(path=f"certificates/{row['id']}.cert", sha256=sha256_file(cert),
                               cpp_check=verdict_of([opts.zeno, "check", str(cert)], opts.timeout))
            if opts.check:
                certificate["lean_check"] = verdict_of([opts.check, str(cert)], opts.timeout)
        out["certificate"] = certificate
    points = df.read_pairs(run.stdout.splitlines(), "zeno")
    out["descriptors"] = df.describe(inst, points, opts.gap_factor, {"front": "zeno", "verdict": verdict})
    return out


DESCRIPTOR_COLUMNS = (
    "id", "regime", "n", "t", "p", "s", "status", "verdict", "assumptions", "regime_confirmed", "seconds",
    "cpu_seconds", "peak_rss_mib", "certificate_seconds", "cpp_check", "lean_check", "cardinality", "extreme",
    "non_extreme", "unsupported", "unsupported_share", "hypervolume", "convexity_index", "hull_convexity_index",
    "knee_strength", "largest_gap", "large_gaps", "kendall_tau_b", "spearman_rho", "crossed_pairs",
    "dominated_cities", "duplicate_cities", "levels", "cities", "states")


def cell(value: object) -> str:
    if value is None:
        return ""
    if isinstance(value, bool):
        return "yes" if value else "no"
    if isinstance(value, float):
        return f"{value:.6g}"
    return str(value)


def get(obj: object, *keys: str) -> object:
    for key in keys:
        if not isinstance(obj, dict):
            return None
        obj = cast(dict[str, object], obj).get(key)
    return obj


def descriptor_row(r: Json) -> dict[str, str]:
    d = r.get("descriptors")
    cert = r.get("certificate")
    values: dict[str, object] = {
        "id": r["id"], "regime": r["regime"],
        "n": get(d, "instance", "n"), "t": get(d, "instance", "t"), "p": get(d, "instance", "p"),
        "s": get(d, "instance", "s"),
        "status": r["status"], "verdict": r.get("verdict"), "assumptions": r.get("assumptions"),
        "regime_confirmed": r.get("regime_confirmed"), "seconds": r.get("seconds"),
        "cpu_seconds": r.get("cpu_seconds"), "peak_rss_mib": r.get("peak_rss_mib"),
        "certificate_seconds": get(cert, "seconds"),
        "cpp_check": get(cert, "cpp_check", "verdict"), "lean_check": get(cert, "lean_check", "verdict"),
        "cardinality": get(d, "front", "cardinality"),
        "extreme": get(d, "front", "supported", "extreme"),
        "non_extreme": get(d, "front", "supported", "non_extreme"),
        "unsupported": get(d, "front", "supported", "unsupported"),
        "unsupported_share": get(d, "front", "supported", "unsupported_share"),
        "hypervolume": get(d, "shape", "hypervolume"),
        "convexity_index": get(d, "shape", "convexity_index"),
        "hull_convexity_index": get(d, "shape", "hull_convexity_index"),
        "knee_strength": get(d, "shape", "knee_strength"),
        "largest_gap": get(d, "shape", "largest_gap_float"),
        "large_gaps": get(d, "shape", "large_gaps"),
        "kendall_tau_b": get(d, "instance", "kendall_tau_b"),
        "spearman_rho": get(d, "instance", "spearman_rho"),
        "crossed_pairs": get(d, "instance", "crossed_pairs"),
        "dominated_cities": get(d, "instance", "dominated_cities"),
        "duplicate_cities": get(d, "instance", "duplicate_cities"),
        "levels": get(r, "stats", "levels"), "cities": get(r, "stats", "cities"), "states": get(r, "stats", "states"),
    }
    return {k: cell(v) for k, v in values.items()}


def describe(directory: Path, opts: Options, workers: int) -> int:
    rows = read_tsv(directory / "index.tsv")
    (directory / "describe").mkdir(exist_ok=True)

    def one(row: dict[str, str]) -> Json:
        result = describe_one(directory, row, opts)
        target = directory / "describe" / f"{row['id']}.json"
        _ = target.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
        shown = result.get("verdict") or result["status"]
        print(f"pool: {row['id']}: {shown}", file=sys.stderr, flush=True)
        return result

    results = pmap(one, rows, workers)
    write_tsv(directory / "descriptors.tsv", DESCRIPTOR_COLUMNS, [descriptor_row(r) for r in results])
    failed = [r["id"] for r in results if r["status"] != "ok" or r.get("regime_confirmed") is False]
    if failed:
        print(f"pool: {len(failed)} instance(s) failed or not confirmed: {', '.join(map(str, failed))}", file=sys.stderr)
    return 1 if failed else 0


# --- command line ---------------------------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    p_draw = commands.add_parser("draw", help="draw the instances of a spec")
    _ = p_draw.add_argument("--spec", required=True, type=Path, help="the spec, a JSON file")
    _ = p_draw.add_argument("--out", required=True, type=Path, help="the pool directory")
    _ = p_draw.add_argument("--zeno", help="zeno, to check the non-symmetric regimes (required for them)")
    _ = p_draw.add_argument("--timeout", type=float, default=600.0, help="seconds per zeno check (default 600)")
    _ = p_draw.add_argument("--workers", type=int, default=1, help="draws in parallel (default 1)")
    p_desc = commands.add_parser("describe", help="run zeno on every instance and describe it")
    _ = p_desc.add_argument("directory", type=Path, help="a pool directory written by draw")
    _ = p_desc.add_argument("--zeno", required=True, help="the zeno executable")
    _ = p_desc.add_argument("--timeout", type=float, help="seconds per zeno run (default: none)")
    _ = p_desc.add_argument("--workers", type=int, default=1, help="instances in parallel (default 1)")
    _ = p_desc.add_argument("--refine-seconds", type=float, help="zeno --refine-seconds (default: zeno's)")
    _ = p_desc.add_argument("--threads", type=int, help="zeno --threads (default: zeno's, every core)")
    _ = p_desc.add_argument("--check", help="the Lean zeno-check, run on every certificate")
    args = parser.parse_args(argv)
    try:
        if cast(str, args.command) == "draw":
            return draw(cast(Path, args.spec), cast(Path, args.out), cast(str | None, args.zeno),
                        cast(float, args.timeout), cast(int, args.workers))
        opts = Options(zeno=cast(str, args.zeno), timeout=cast(float | None, args.timeout),
                       refine_seconds=cast(float | None, args.refine_seconds), threads=cast(int | None, args.threads),
                       check=cast(str | None, args.check))
        return describe(cast(Path, args.directory), opts, cast(int, args.workers))
    except (SpecError, df.InputError, OSError) as e:
        print(f"pool: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
