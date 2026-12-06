"""E18, a diagnosis of what zeno leaves uncertified on crossed instances: a plan, prices, or more.

On an instance with a crossed pair of cities whose central flights violate (A1-NS), zeno certifies
its fastest point and a gap only by proved bounds: lemma R, the work bound (Propositions 3.7 and 3.9)
and the price bound (Proposition 3.8), whose prices its own search finds (zeno::searchPrices). E15
and E17 measured how often that fails. E18 says why, item by item. An *item* is the fastest point or
a gap of a front; for each item that zeno leaves uncertified, exactly one of:

  a  plan missing      the flow model of all plans (flowplan.py, CP-SAT) has a plan that zeno lacks:
                       faster than its fastest point, or cheaper below the next makespan;
  b  a linear bound    zeno's point is right and the linear program of the fractional flow model at
                       the item's level proves the bound that is needed (its least cost, rounded up,
                       reaches zeno's cost; or it has no fractional plan below zeno's fastest makespan);
  c  beyond            zeno's point is right (CP-SAT) and the fractional model stays below the needed
                       bound: no bound that holds for fractional plans closes the item;
  d  undecided         CP-SAT or a linear program did not finish within the limits.

Class b is split by the weakest of three linear programs that proves the bound: b1, the program whose
dual is Proposition 3.8 itself (planes in time, passengers without time, one coupling row per flight,
on the least central table that (T) allows): prices that zeno's certificates can state exist; b2, the
same program on the instance's own central table; b3, only the fractional flow model (passengers in
time, one coupling row per flight and departure). For b1 the prices are read from the dual, scaled to
integers and a denominator, and given to zeno's own evaluation (zeno::evaluatePrice, through
price_verify.cpp); zeno's search is run again at that level without its work limits (E14's probe).
For class c: the distance to the truth, and whether one case split closes the item (on the number of
departures from C_I by a time, of arrivals in C_G by a time, of landings in a city, or on whether a
central flight is flown).

Nothing in the solver, the Lean development or the checkers is changed. The design, the sizes and
the limits are in README.md, written before the run; the constants below are that design.

Pass: no bound that zeno counts as certified is contradicted by the flow model; the flow model has
every plan of zeno; the linear programs are ordered (b1's <= b2's <= the fractional model's <= the
least cost of a plan); a bound that zeno certified by the work or the price bound is proved by the
fractional model, and one certified by prices by the program of b1; no prices that zeno's evaluation
accepts exceed the truth; the fixed case (Example 15.8 of general-crossed.md) is in class c; no
instance fails. The shares are measurements.

`ZS_EXPERIMENT_WORKERS` sets the processes (4 by default). `ZS_E18_DRAWS` caps the draws per cell and
`ZS_E18_NS` restricts n (a quick run). `run.py --tables` writes the tables again from summary.json.
CP-SAT and HiGHS never run in one process: each stage has its own pool of workers.
"""

from __future__ import annotations

import csv
import hashlib
import importlib.util
import json
import math
import multiprocessing
import os
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
os.environ.setdefault("ZS_EXPERIMENT_WORKERS", "4")
import common as C  # noqa: E402


def load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


E15 = load("e15_run", C.EXPERIMENTS / "E15_coverage" / "run.py")  # the families, the cells' seeds, the draws
pool = E15.pool

NAME, CLAIM, SEED = "E18_gap_diagnosis", "exp-e18-gap-diagnosis", 0
HERE = Path(__file__).resolve().parent
WORK = C.REPO / "build" / "experiments" / NAME
WORKERS = int(os.environ["ZS_EXPERIMENT_WORKERS"])
BIN = C.REPO / "build" / "experiments" / "bin"
VERIFY, PROBE = BIN / "price_verify", BIN / "price_probe"
CORE = C.REPO / "build" / "release" / "libzeno_core.a"

# --- the design (README.md states it; change both together) --------------------------------------

NS = {"ns-crossed": (2, 3, 4, 5, 6), "asymmetric-between-hubs": (2, 3, 4)}
# (p, t) per family, among E15's cells: p in 2..4 and r = t - p in 1..4 for the tables; the map's durations are
# three times longer and its cells stop where CP-SAT finishes (the pilot: README.md).
PT = {"ns-crossed": ((2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (4, 8)),
      "asymmetric-between-hubs": ((2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6))}
DRAWS = {"ns-crossed": 50, "asymmetric-between-hubs": 80}  # the first draws of each of E15's cells
SAFETY_DRAWS = 5  # per cell: the certified items of the first draws also go to CP-SAT
FLOW_SECONDS, CPSAT_WORKERS = 120, 1  # per CP-SAT model
LP_SECONDS = 300  # per linear program (HiGHS, one thread)
SPLIT_LPS = 80  # linear programs at most per item and kind of split
POOL_JOBS = 400  # jobs of a stage per pool of processes
EPS = 1e-6  # two values of a linear program within EPS are equal (they are fractions of small denominator)
DENOMINATORS = (1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 60, 120, 360, 1000, 10000, 1000000)
ZENO_DENOMINATORS = (1, 2, 3, 4, 6, 8, 12)  # those of zeno's search (PriceSearchOptions)
SEARCH_ITERATIONS = (1000, 5000, 20000, 100000)  # zeno's search again, without its work limits

CAP = int(os.environ["ZS_E18_DRAWS"]) if "ZS_E18_DRAWS" in os.environ else None
ONLY_NS = tuple(int(x) for x in os.environ["ZS_E18_NS"].split(",")) if "ZS_E18_NS" in os.environ else None
FAMILIES = tuple(PT)
EX158 = {"family": "example-15-8", "n": 4, "p": 2, "t": 3, "index": 0, "d": [4, 5, 7, 7], "db": [8, 7, 5, 3], "c": [1, 1, 1, 1],
         "D": [[0, 1, 3, 5], [1, 0, 2, 4], [3, 2, 0, 2], [5, 4, 2, 0]]}


def sizes(family: str) -> list[int]:
    return [n for n in NS[family] if ONLY_NS is None or n in ONLY_NS]


def draws(family: str) -> int:
    return DRAWS[family] if CAP is None else min(DRAWS[family], CAP)


def build_tools() -> None:
    BIN.mkdir(parents=True, exist_ok=True)
    cxx = os.environ.get("CXX", "c++")
    for out, src in ((VERIFY, HERE / "price_verify.cpp"), (PROBE, C.EXPERIMENTS / "E14_price_bound" / "price_probe.cpp")):
        if not out.exists() or out.stat().st_mtime < max(src.stat().st_mtime, CORE.stat().st_mtime):
            subprocess.run([cxx, "-std=c++20", "-O2", f"-I{C.REPO / 'include'}", str(src), str(CORE), "-o", str(out), "-pthread"],
                           check=True)


# --- stage 1: zeno ---------------------------------------------------------------------------------


def zeno_row(row: dict, inst) -> dict:
    """The front of the default command and its verdicts (E15's command, without the certificate)."""
    text = inst.data_file()
    row.update(d=list(inst.d), db=list(inst.dbar), c=list(inst.c), D=[list(r) for r in inst.central],
               sha=hashlib.sha256(text.encode()).hexdigest()[:16])
    with tempfile.TemporaryDirectory() as tmp:
        data, stats = Path(tmp) / "instance.dat", Path(tmp) / "stats.json"
        data.write_text(text)
        start = time.perf_counter()
        r = subprocess.run([str(C.ZENO), *pool.zeno_args(inst, str(data)), "--threads", "1", "--refine-seconds",
                            str(E15.REFINE_SECONDS), "--stats-json", str(stats)], capture_output=True, text=True,
                           timeout=E15.ZENO_TIMEOUT)
        row["seconds"] = round(time.perf_counter() - start, 4)
        if r.returncode not in (0, 1) or not stats.exists():
            return dict(row, status="error", error=f"zeno exit {r.returncode}: {r.stderr.strip()[-300:]}")
        js = json.loads(stats.read_text())
    ps = js.get("price_search") or {}
    fastest = js["fastest"]
    row.update(status="ok", front=[[q["cost"], q["makespan"]] for q in js["front"]], zeno_exact=bool(js["certified"]),
               fastest={"certified": bool(fastest["certified"]), "kind": fastest["kind"], "lower_bound": fastest["lower_bound"]},
               gaps=[{"certified": bool(g["certified"]), "kind": g["kind"], "open_reason": g.get("open_reason")} for g in js["gaps"]],
               price_out_of_time=ps.get("out_of_time", 0), price_gaps_skipped=ps.get("gaps_skipped", 0),
               price_fastest_skipped=bool(ps.get("fastest_skipped")), price_fastest_tried=bool(ps.get("fastest_tried")),
               run_configs=bool((js.get("run_configurations") or {}).get("applied")),
               tri_table=row["D"] == tri_lower(row["d"], row["db"]))
    return row


def zeno_cell(task: tuple[str, int, int, int, int]) -> list[dict]:
    family, n, p, t, count = task
    rows = []
    for index in range(count):
        row = {"family": family, "n": n, "p": p, "t": t, "index": index}
        try:
            drawn = pool.draw_one(E15.cell_spec(family, n, p, t), index, str(E15.zeno_wrapper()), E15.DRAW_TIMEOUT)
            rows.append(zeno_row(row, drawn.instance))
        except Exception as e:  # never dropped: the instance is reported as failed
            rows.append(dict(row, status="error", error=f"{type(e).__name__}: {e}"[:400]))
    return rows


def items_of(row: dict) -> list[dict]:
    """The fastest point and the gaps of a front: the level whose plans the bound is about, and the
    cost they must reach (a gap) or None (the fastest point: no plan within the level)."""
    front = row["front"]
    out = [{"item": "fastest", "level": front[0][1] - 1, "target": None, **row["fastest"]}]
    for k, ((cost, _), (_, nxt)) in enumerate(zip(front, front[1:])):
        out.append({"item": k, "level": nxt - 1, "target": cost, **row["gaps"][k]})
    return out


# --- stages 2 and 4: the linear programs (HiGHS; never in a process that ran CP-SAT) ------------------


def tri_lower(d, db):
    """The least central table that (T) allows (Network.triLower): the table of zeno's price evaluation."""
    n = len(d)
    return [[max(abs(d[i] - d[j]), abs(db[i] - db[j])) for j in range(n)] for i in range(n)]


def flight_list(d, db, table, zero: bool):
    """The directed flights (a, b, duration): 0 = C_I, 1..n the cities, n + 1 = C_G. A central entry 0 is
    no flight (flowplan.py's convention), or with `zero` a flight of duration 0 (the least table)."""
    n = len(d)
    G = n + 1
    out = []
    for i in range(1, n + 1):
        out += [(0, i, d[i - 1]), (i, 0, d[i - 1]), (i, G, db[i - 1]), (G, i, db[i - 1])]
        out += [(i, j, table[i - 1][j - 1]) for j in range(1, n + 1) if j != i and (zero or table[i - 1][j - 1] > 0)]
    return out


class FlowLP:
    """A linear program on the time-expanded network up to M: p plane units from (C_I, 0) to (C_G, M),
    waiting allowed, and f passenger units from C_I to C_G that ride at most as many planes.

    timed    the passengers flow in the same network, and every flight arc (a flight and a departure)
             carries at most as many passengers as planes: the fractional relaxation of flowplan.py;
    untimed  the passengers flow on the flights without time, and every flight carries at most as many
             passengers as planes over all its departures: the program whose dual is Proposition 3.8
             (prices = the duals of these rows, the walk bound = the planes' side, the route bound = the
             passengers' side).
    cost     f = t, and the landing costs of the planes are minimised (a gap); otherwise f in [0, t] is
             maximised (the fastest point: a fractional plan exists iff f reaches t)."""

    def __init__(self, d, db, c, table, t, p, M, timed: bool, cost: bool, zero: bool = False):
        import highspy
        import numpy as np

        self.np, self.hs = np, highspy
        n = len(d)
        L, G, T1 = n + 2, n + 1, M + 1
        self.flights = flight_list(d, db, table, zero)
        self.t, self.M, self.cost, self.timed = t, M, cost, timed
        counts = [max(0, M - dur + 1) for (_, _, dur) in self.flights]
        self.off = [L * M + sum(counts[:k]) for k in range(len(counts))]  # the first plane column of a flight
        self.counts = counts
        nP = L * M + sum(counts)
        nZ = nP if timed else len(self.flights)
        nC = nP + nZ + 1
        fcol = nC - 1
        prow = L * T1  # the passengers' conservation rows
        crow = prow + (L * T1 if timed else L)  # the coupling rows
        nR = crow + (sum(counts) if timed else len(self.flights))
        rows, cols, vals = [], [], []

        def add(r, col, v):
            rows.append(np.asarray(r, dtype=np.int64))
            cols.append(np.asarray(col, dtype=np.int64))
            vals.append(np.full(len(rows[-1]), v))

        def conservation(col0, row0):
            for x in range(L):
                tau = np.arange(M)
                add(row0 + x * T1 + tau, col0 + x * M + tau, 1.0)
                add(row0 + x * T1 + tau + 1, col0 + x * M + tau, -1.0)
            for k, (a, b, dur) in enumerate(self.flights):
                tau = np.arange(counts[k])
                add(row0 + a * T1 + tau, col0 + self.off[k] + tau, 1.0)
                add(row0 + b * T1 + tau + dur, col0 + self.off[k] + tau, -1.0)

        conservation(0, 0)
        lower, upper = np.zeros(nR), np.zeros(nR)
        lower[0] = upper[0] = p
        lower[G * T1 + M] = upper[G * T1 + M] = -p
        lower[crow:] = -highspy.kHighsInf
        ub = np.full(nC, highspy.kHighsInf)
        objective = np.zeros(nC)
        self.coupling = []  # the coupling rows of each flight
        for k, (a, b, dur) in enumerate(self.flights):
            tau = np.arange(counts[k])
            if cost and 1 <= b <= n:
                objective[self.off[k] + tau] = c[b - 1]
            if timed:
                r = crow + (self.off[k] - L * M) + tau
                add(r, nP + self.off[k] + tau, 1.0)
                add(r, self.off[k] + tau, -1.0)
                self.coupling.append(r)
                if b == 0 or a == G:  # clean journeys, as in flowplan.py (Lemma 3.2)
                    ub[nP + self.off[k] + tau] = 0.0
            else:
                add([prow + a], [nP + k], 1.0)
                add([prow + b], [nP + k], -1.0)
                add([crow + k], [nP + k], 1.0)
                add(np.full(counts[k], crow + k), self.off[k] + tau, -1.0)
                self.coupling.append(np.array([crow + k]))
        if timed:
            conservation(nP, prow)
            add([prow, prow + G * T1 + M], [fcol, fcol], 1.0)
            vals[-1] = np.array([-1.0, 1.0])
        else:
            add([prow, prow + G], [fcol, fcol], 1.0)
            vals[-1] = np.array([-1.0, 1.0])
        lb = np.zeros(nC)
        ub[fcol] = t
        if cost:
            lb[fcol] = t
        else:
            objective[fcol] = -1.0
        rows, cols, vals = np.concatenate(rows), np.concatenate(cols), np.concatenate(vals)
        order = np.lexsort((rows, cols))
        lp = highspy.HighsLp()
        lp.num_col_, lp.num_row_ = nC, nR
        lp.col_cost_, lp.col_lower_, lp.col_upper_ = objective, lb, ub
        lp.row_lower_, lp.row_upper_ = lower, upper
        lp.a_matrix_.format_ = highspy.MatrixFormat.kColwise
        lp.a_matrix_.start_ = np.searchsorted(cols[order], np.arange(nC + 1)).astype(np.int32)
        lp.a_matrix_.index_ = rows[order].astype(np.int32)
        lp.a_matrix_.value_ = vals[order]
        self.lp, self.nR, self.nP, self.n, self.L = lp, nR, nP, n, L
        self.h = self._solver("choose")

    def _solver(self, presolve: str):
        h = self.hs.Highs()
        h.setOptionValue("output_flag", False)
        h.setOptionValue("threads", 1)
        h.setOptionValue("time_limit", float(LP_SECONDS))
        h.setOptionValue("presolve", presolve)
        h.passModel(self.lp)
        return h

    def _status(self, h) -> str:
        st = h.getModelStatus()
        if st == self.hs.HighsModelStatus.kOptimal:
            return "optimal"
        return "infeasible" if st == self.hs.HighsModelStatus.kInfeasible else "unresolved"

    def solve(self):
        """(status, value): the least cost, or the most passengers; "infeasible" (no plane reaches C_G by M,
        or with cost no fractional plan) only when a second run without presolve says so too."""
        self.h.run()
        status = self._status(self.h)
        if status == "infeasible":
            self.h = self._solver("off")
            self.h.run()
            status = self._status(self.h)
        return self._read(status)

    def _read(self, status):
        if status != "optimal":
            self.x = self.dual = None
            return status, None
        sol = self.h.getSolution()
        self.x, self.dual = self.np.array(sol.col_value), self.np.array(sol.row_dual)
        value = self.h.getInfo().objective_function_value
        return status, (value if self.cost else -value)

    def proves(self, status, value, target) -> bool | None:
        """Whether the program proves the needed bound; None if it did not finish."""
        if status == "unresolved":
            return None
        if status == "infeasible":
            return True
        return math.ceil(value - EPS) >= target if self.cost else value < self.t - EPS

    def prices(self) -> list[float]:
        """The dual of the coupling row of each flight (untimed), non-negative."""
        return [abs(float(self.dual[r[0]])) for r in self.coupling]

    def branch(self, cols, lo, hi):
        """The program with lo <= sum of the plane columns `cols` <= hi: (status, value, solution)."""
        inf = self.hs.kHighsInf
        self.h.addRow(-inf if lo is None else float(lo), inf if hi is None else float(hi), len(cols),
                      self.np.asarray(cols, dtype=self.np.int32), self.np.ones(len(cols)))
        self.h.run()
        status, value = self._read(self._status(self.h))
        x = self.x
        self.h.deleteRows(1, self.np.array([self.nR], dtype=self.np.int32))
        return status, value, x

    def departures(self, tau: int):
        """The plane columns of the flights that leave C_I by time tau."""
        return [self.off[k] + s for k, (a, _, _) in enumerate(self.flights) if a == 0 for s in range(min(self.counts[k], tau + 1))]

    def arrivals(self, tau: int):
        """The plane columns of the flights that land in C_G by time tau."""
        G = self.n + 1
        return [self.off[k] + s for k, (_, b, dur) in enumerate(self.flights) if b == G
                for s in range(min(self.counts[k], max(0, tau - dur + 1)))]

    def landings(self):
        """(label, plane columns) of the flights that land in each city."""
        return [(f"landings in city {x}", [c for k, (_, b, _) in enumerate(self.flights) if b == x
                                           for c in range(self.off[k], self.off[k] + self.counts[k])]) for x in range(1, self.n + 1)]

    def central(self):
        """(label, plane columns) of every flight between two cities."""
        return [(f"{a}->{b}", list(range(self.off[k], self.off[k] + self.counts[k])))
                for k, (a, b, _) in enumerate(self.flights) if 1 <= a <= self.n and 1 <= b <= self.n]


def run_tool(tool: Path, row: dict, *args: str) -> list[list[str]]:
    r = subprocess.run([str(tool), *(",".join(map(str, row[k])) for k in ("d", "db", "c")), str(row["t"]), str(row["p"]), *args],
                       capture_output=True, text=True, timeout=3600)
    if r.returncode != 0:
        raise RuntimeError(f"{tool.name} failed: {r.stderr.strip()[-300:]}")
    return [line.split() for line in r.stdout.splitlines()]


def extract(row: dict, item: dict, lp: FlowLP) -> dict:
    """Prices of Proposition 3.8 from the dual of the untimed program on the least table: for each
    denominator q, round(q mu), given to zeno's evaluation. The first q whose prices certify the bound."""
    mu = lp.prices() if lp.dual is not None else [0.0] * len(lp.flights)  # no plane reaches C_G: any prices do
    kind = "gap" if lp.cost else "fast"
    queries, tables = [], []
    for q in DENOMINATORS:
        table = [(a, b, round(q * m)) for (a, b, _), m in zip(lp.flights, mu) if round(q * m) > 0]
        tables.append(table)
        queries.append(f"{kind}:{item['level']}:{q}:" + ",".join(f"{a}-{b}-{v}" for a, b, v in table))
    out = {"verified": False, "exact_denominator": next((q for q in range(1, 121) if all(abs(q * m - round(q * m)) < 1e-7 for m in mu)), None)}
    bounds = []
    for q, table, line in zip(DENOMINATORS, tables, run_tool(VERIFY, row, *queries)):
        ok = line[3] == "verified" and (line[4] == "infeasible" if kind == "fast" else line[4] == "inf" or int(line[4]) >= item["target"])
        if kind == "gap" and line[3] == "verified":
            bounds.append(None if line[4] == "inf" else int(line[4]))
        if ok and not out["verified"]:
            out.update(verified=True, q=q, prices=len(table), max_price=max((v for _, _, v in table), default=0),
                       zeno_denominator=q in ZENO_DENOMINATORS, table=table)
    out["verified_bounds"] = bounds  # every bound that zeno's evaluation accepts: none may exceed the truth
    return out


def search_again(row: dict, item: dict) -> dict:
    """zeno's own search at the item's level without its work limits (E14's probe), with more iterations."""
    query = f"fast:{item['level']}" if item["target"] is None else f"gap:{item['level']}:{item['target']}"
    out = {}
    for iterations in SEARCH_ITERATIONS:
        out[str(iterations)] = run_tool_probe(row, iterations, query)
        if out[str(iterations)]:
            break
    return out


def run_tool_probe(row: dict, iterations: int, query: str) -> bool:
    r = subprocess.run([str(PROBE), *(",".join(map(str, row[k])) for k in ("d", "db", "c")), str(row["t"]), str(row["p"]),
                        str(iterations), query], capture_output=True, text=True, timeout=3600)
    if r.returncode != 0:
        raise RuntimeError(f"price_probe failed: {r.stderr.strip()[-300:]}")
    f = r.stdout.split()
    return (f[3] if f[0] == "gap" else f[2]) == "found"


def lp_instance(row: dict) -> dict:
    """The three linear programs at every uncertified item; at a certified one, the programs that must
    prove it (the fractional model for the work and the price bound, b1's program for the price bound)."""
    out = {k: row[k] for k in ("family", "n", "p", "t", "index")}
    started = time.time()
    try:
        d, db, c, D, t, p = (row[k] for k in ("d", "db", "c", "D", "t", "p"))
        tri = tri_lower(d, db)
        res, problems = [], []
        for item in items_of(row):
            M, target, cost = item["level"], item["target"], item["target"] is not None
            rec = {"item": item["item"]}

            def program(name, table, timed, zero=False):
                lp = FlowLP(d, db, c, table, t, p, M, timed, cost, zero)
                status, value = lp.solve()
                rec[name] = {"status": status, "value": None if value is None else round(value, 7), "proves": lp.proves(status, value, target)}
                return lp

            if item["certified"]:
                if item["kind"] in ("work", "price"):
                    program("full", D, True)
                    if rec["full"]["proves"] is False:
                        problems.append(f"item {item['item']}: certified by the {item['kind']} bound, not proved by the fractional model")
                if item["kind"] == "price":
                    program("price_tri", tri, False, True)
                    if rec["price_tri"]["proves"] is False:
                        problems.append(f"item {item['item']}: certified by prices, not proved by the program of Proposition 3.8")
            else:
                program("full", D, True)
                program("price_table", D, False)
                lp = program("price_tri", tri, False, True)
                values = [rec[k]["value"] for k in ("price_tri", "price_table", "full")]
                infeasible = [rec[k]["status"] == "infeasible" for k in ("price_tri", "price_table", "full")]
                for x in range(2):  # the weaker program has the lower cost (the more passengers), and is feasible if the stronger is
                    if infeasible[x] and not infeasible[x + 1]:
                        problems.append(f"item {item['item']}: a weaker program is infeasible and a stronger one is not")
                    if values[x] is not None and values[x + 1] is not None and (values[x] - values[x + 1]) * (1 if cost else -1) > 1e-5:
                        problems.append(f"item {item['item']}: the programs are not ordered: {values}")
                if cost and rec["full"]["value"] is not None and rec["full"]["value"] > target + 1e-5:
                    problems.append(f"item {item['item']}: the fractional model costs {rec['full']['value']}, above zeno's plan {target}")
                if rec["price_tri"]["proves"]:
                    rec["extraction"] = extract(row, item, lp)
                    rec["search_again"] = search_again(row, item)
            res.append(rec)
        out.update(status="ok", items=res, problems=problems)
    except Exception as e:
        out.update(status="error", error=f"{type(e).__name__}: {e}"[:400])
    out["seconds"] = round(time.time() - started, 1)
    return out


def split_search(lp: FlowLP, base, forms: list[tuple[str, list[int]]], reached) -> dict:
    """Whether one split X <= k or X >= k + 1 on one of the forms X (a sum of plane columns, an integer
    in every plan) closes the item: both programs must prove the bound. A program that does not is a
    fractional plan below the bound: it rules out every form on which it is not strictly between two
    integers, and the split of a form is at the integers around its value in the first plan."""
    np = lp.np
    witnesses = [base]
    value = lambda cols, x: float(x[cols].sum()) if cols else 0.0  # noqa: E731
    cands = []
    for label, cols in forms:
        v = value(cols, base)
        k = math.floor(v + EPS)
        if EPS < v - k < 1 - EPS:
            cands.append((abs(v - k - 0.5), label, cols, k))
    lps, unresolved = 0, 0
    for _, label, cols, k in sorted(cands, key=lambda cand: cand[0]):
        if any(not (k + EPS < value(cols, w) < k + 1 - EPS) for w in witnesses):
            continue
        closes = True
        for lo, hi in ((None, k), (k + 1, None)):
            if lps >= SPLIT_LPS:
                return {"closes": None, "lps": lps, "candidates": len(cands), "why": "limit on the programs"}
            status, val, x = lp.branch(np.asarray(cols), lo, hi)
            lps += 1
            if status == "unresolved":
                unresolved += 1
                closes = False
                break
            if not reached(status, val):
                witnesses.append(x)
                closes = False
                break
        if closes:
            return {"closes": True, "on": label, "at": k, "lps": lps, "candidates": len(cands)}
    return {"closes": None if unresolved else False, "lps": lps, "candidates": len(cands)}


def all_splits(lp: FlowLP, target) -> dict:
    """The four kinds of split on a solved program that does not prove the bound."""
    base = lp.x.copy()
    reached = lambda st, val: lp.proves(st, val, target)  # noqa: E731
    taus = range(lp.M)
    return {"departures": split_search(lp, base, [(f"departures from C_I by {tau}", lp.departures(tau)) for tau in taus], reached),
            "arrivals": split_search(lp, base, [(f"arrivals in C_G by {tau + 1}", lp.arrivals(tau + 1)) for tau in taus], reached),
            "central": split_search(lp, base, [(f"flight {label} flown", cols) for label, cols in lp.central()], reached),
            "landings": split_search(lp, base, lp.landings(), reached)}


def split_instance(job: dict) -> dict:
    """The items of class c of one instance: the distance of the fractional model to the truth, and the splits."""
    out = {k: job[k] for k in ("family", "n", "p", "t", "index")}
    started = time.time()
    try:
        d, db, c, D, t, p = (job[k] for k in ("d", "db", "c", "D", "t", "p"))
        res = []
        for item in job["items"]:
            M, target, cost = item["level"], item["target"], item["target"] is not None
            lp = FlowLP(d, db, c, D, t, p, M, True, cost)
            status, value = lp.solve()
            if status != "optimal" or lp.proves(status, value, target):
                raise RuntimeError(f"item {item['item']}: the fractional model changed ({status}, {value})")
            rec = {"item": item["item"], "value": round(value, 7)}
            if cost:
                rec.update(distance=round(target - value, 6), distance_rounded=target - math.ceil(value - EPS))
            else:  # the least level with a fractional plan, between zeno's proved lower bound and its fastest makespan
                lo, hi = job["fastest_lower"] - 1, M  # no fractional plan within lo (checked), one within hi
                probe = FlowLP(d, db, c, D, t, p, lo, True, False)
                if not probe.proves(*probe.solve(), None):
                    raise RuntimeError(f"a fractional plan within {lo}, below zeno's proved lower bound")
                while hi - lo > 1:
                    mid = (lo + hi) // 2
                    probe = FlowLP(d, db, c, D, t, p, mid, True, False)
                    proved = probe.proves(*probe.solve(), None)
                    if proved is None:
                        raise RuntimeError("a linear program of the bisection did not finish")
                    lo, hi = (mid, hi) if proved else (lo, mid)
                rec.update(fractional_fastest=hi, distance=M + 1 - hi)
            rec["splits"] = all_splits(lp, target)
            # The same splits with the program of Proposition 3.8 in both cases: a split that prices close.
            prices = FlowLP(d, db, c, tri_lower(d, db), t, p, M, False, cost, True)
            status, value = prices.solve()
            if status != "optimal" or prices.proves(status, value, target):
                raise RuntimeError(f"item {item['item']}: the program of Proposition 3.8 changed ({status}, {value})")
            rec["splits_prices"] = all_splits(prices, target)
            res.append(rec)
        out.update(status="ok", items=res)
    except Exception as e:
        out.update(status="error", error=f"{type(e).__name__}: {e}"[:400])
    out["seconds"] = round(time.time() - started, 1)
    return out


# --- stage 3: the truth (CP-SAT; never in a process that ran HiGHS) --------------------------------


def truth_instance(job: dict) -> dict:
    """The flow model of all plans (flowplan.py, CP-SAT on one thread, every plan re-simulated) at the
    uncertified items, and at the certified ones of the safety sample.

    A gap: the least cost of a plan within its level. Below zeno's cost, a plan is missing; then the
    same model without central flights says whether hub flights alone give one. The fastest point: a
    plan within M_1 - 1; if there is one, the fastest makespan of all plans, by bisection down to
    zeno's proved lower bound (a plan below it is a contradiction)."""
    sys.path.insert(0, str(C.CHECKS))
    import flowplan as fp  # read-only research program; only its CP-SAT model and its simulator are used
    from ortools.sat.python import cp_model

    out = {k: job[k] for k in ("family", "n", "p", "t", "index")}
    started = time.time()
    d, db, c, D, t, p = (job[k] for k in ("d", "db", "c", "D", "t", "p"))
    n = len(d)
    none = [[0] * n for _ in d]
    uses_central = lambda routes: any(1 <= a <= n and 1 <= b <= n for legs in routes for (a, b, _, _) in legs)  # noqa: E731

    def least(table, M):
        """("ok", cost or None, routes) or ("unresolved", None, None)."""
        try:
            r = fp._solve_cpsat(d, db, c, table, t, p, M, FLOW_SECONDS, workers=CPSAT_WORKERS)
        except RuntimeError:
            return "unresolved", None, None
        if r is None:
            return "ok", None, None
        cost, routes, journeys = r
        sim = fp.simulate(d, db, c, table, t, p, routes, journeys)
        if sim[0] != cost or sim[1] > M:
            raise RuntimeError(f"the simulator gives {sim} for a plan of cost {cost} within {M}")
        return "ok", cost, routes

    def exists(table, M):
        """(True, routes), (False, None), or (None, None) at the time limit: E15's model without objective."""
        if M < 1:
            return False, None
        _, arcs, out_arcs, in_arcs, nodes = fp._structure(d, db, table, t, p, M)
        G = n + 1
        m = cp_model.CpModel()
        y = [m.NewIntVar(0, p, "") for _ in arcs]
        z = [m.NewIntVar(0, 0 if fl and (b == 0 or a == G) else t, "") for (a, _, b, _, fl) in arcs]
        for var, units in ((y, p), (z, t)):
            for node in nodes:
                rhs = units if node == (0, 0) else (-units if node == (G, M) else 0)
                m.Add(sum(var[k] for k in out_arcs.get(node, [])) - sum(var[k] for k in in_arcs.get(node, [])) == rhs)
        for k, arc in enumerate(arcs):
            if arc[4]:
                m.Add(z[k] <= y[k])
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = FLOW_SECONDS
        solver.parameters.num_workers = CPSAT_WORKERS
        status = solver.Solve(m)
        if status == cp_model.INFEASIBLE:
            return False, None
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return None, None
        zero = [0] * n
        _, routes, journeys = fp._finish(n, arcs, [solver.Value(v) for v in y], [solver.Value(v) for v in z], zero, t, p, M)
        if fp.simulate(d, db, zero, table, t, p, routes, journeys)[1] > M:
            raise RuntimeError(f"the simulator gives a makespan above {M}")
        return True, routes

    try:
        res, contradictions = [], []
        for item in job["items"]:
            M, target = item["level"], item["target"]
            rec = {"item": item["item"], "certified": item["certified"]}
            if target is None:
                found, routes = exists(D, M)
                rec["side"] = "unresolved" if found is None else "plan" if found else "bound"
                if found:
                    if item["certified"]:
                        contradictions.append(f"fastest point {M + 1} certified, but a plan has makespan at most {M}")
                    rec["plan_flies_central"] = uses_central(routes)
                    hub, _ = exists(none, M)
                    rec["hub_only"] = "unresolved" if hub is None else hub
                    lo, hi = item["lower_bound"] - 1, M  # zeno proved that no plan is within lo
                    below, _ = exists(D, lo)
                    if below:
                        contradictions.append(f"a plan of makespan at most {lo}, below zeno's lower bound {item['lower_bound']}")
                    while below is False and hi - lo > 1:
                        mid = (lo + hi) // 2
                        found, _ = exists(D, mid)
                        if found is None:
                            hi = None
                            break
                        lo, hi = (lo, mid) if found else (mid, hi)
                    rec["true_fastest"] = hi if below is False else None
            else:
                status, cost, routes = least(D, M)
                rec["truth"] = cost
                if status == "unresolved":
                    rec["side"] = "unresolved"
                elif cost is None or cost > target:
                    rec["side"] = "model"
                    contradictions.append(f"gap {item['item']}: the flow model has no plan of cost {target} within {M} (least: {cost})")
                elif cost < target:
                    rec["side"] = "plan"
                    if item["certified"]:
                        contradictions.append(f"gap {item['item']} certified at cost {target}, but a plan within {M} costs {cost}")
                    rec["plan_flies_central"] = uses_central(routes)
                    hub_status, hub_cost, _ = least(none, M)
                    rec["hub_only"] = "unresolved" if hub_status == "unresolved" else bool(hub_cost is not None and hub_cost < target)
                else:
                    rec["side"] = "bound"
            res.append(rec)
        out.update(status="ok", items=res, contradictions=contradictions)
    except Exception as e:
        out.update(status="error", error=f"{type(e).__name__}: {e}"[:400])
    out["seconds"] = round(time.time() - started, 1)
    return out


# --- the classes -------------------------------------------------------------------------------------


def classify(lp: dict, truth: dict) -> tuple[str, str | None]:
    """The class of an uncertified item and, in class b, the weakest program that proves it."""
    side = truth["side"]
    proved = {k: lp[k]["proves"] for k in ("price_tri", "price_table", "full")}
    if side == "plan":
        return "a", None
    if proved["full"]:
        return "b", "b1" if proved["price_tri"] else "b2" if proved["price_table"] else "b3"
    if side == "bound" and proved["full"] is False:
        return "c", None
    return "d", None


def bucket_points(points: int) -> str:
    return E15.bucket(points, (1, 2, 3, 5, 9))


def position(item) -> str:
    return "fastest point" if item == "fastest" else "first gap" if item == 0 else "later gaps"


MARGINS = {
    "family": lambda r: r["family"],
    "n": lambda r: r["n"],
    "p": lambda r: r["p"],
    "r": lambda r: r["t"] - r["p"],
    "p_divides_t": lambda r: "yes" if r["t"] % r["p"] == 0 else "no",
    "position": lambda r: r["position"],
    "front_points": lambda r: bucket_points(r["points"]),
    "family_and_position": lambda r: f"{r['family']}, {r['position']}",
    "family_and_r": lambda r: f"{r['family']}, r = {r['t'] - r['p']}",
}
CLASSES = ("a", "b", "c", "d")
SPLITS = ("departures", "arrivals", "central", "landings")
SUBS = ("b1", "b2", "b3")


def share(k: int, n: int) -> dict:
    lo, hi = C.wilson(k, n) if n else (0.0, 0.0)
    return {"count": k, "of": n, "share": round(k / n, 4) if n else None, "wilson95": [round(lo, 4), round(hi, 4)]}


def class_counts(recs: list[dict]) -> dict:
    n = len(recs)
    out = {"items": n}
    for cls in CLASSES:
        out[cls] = share(sum(r["class"] == cls for r in recs), n)
    for sub in SUBS:
        out[sub] = share(sum(r["sub"] == sub for r in recs), n)
    return out


def by_margin(recs: list[dict]) -> dict:
    out = {}
    for name, key in MARGINS.items():
        groups: dict = {}
        for r in recs:
            groups.setdefault(key(r), []).append(r)
        out[name] = {str(k): class_counts(groups[k]) for k in sorted(groups, key=lambda k: (E15.leading(k), str(k)))}
    return out


def quantiles(xs: list[float]) -> dict:
    xs = sorted(xs)
    if not xs:
        return {"count": 0, "median": None, "p90": None, "max": None}
    pick = lambda f: xs[min(len(xs) - 1, int(f * len(xs)))]  # noqa: E731
    return {"count": len(xs), "median": pick(0.5), "p90": pick(0.9), "max": xs[-1]}


def front_verdict(recs: list[dict]) -> str:
    """Where a front that zeno does not certify stands, from its uncertified items."""
    if any(r["class"] == "a" for r in recs):
        return "a plan is missing"
    if any(r["class"] == "d" for r in recs):
        return "undecided"
    if any(r["class"] == "c" for r in recs):
        return "an item beyond the fractional model"
    if all(r["sub"] == "b1" and r["extracted"] for r in recs):
        return "certified with the prices extracted"
    if all(r["sub"] == "b1" for r in recs):
        return "prices exist, extraction failed on an item"
    return "a linear bound on every item, not all by prices of Proposition 3.8"


def found_within(iterations: int):
    return lambda x: x["sub"] == "b1" and x["zeno_search_again"] not in (None, "none") and int(x["zeno_search_again"]) <= iterations


def any_closes(x: dict, prefix: str) -> bool:
    return any(x.get(f"{prefix}{name}") == "closes" for name in SPLITS)


# What would certify a front: every uncertified item closed by ...
LADDER = {
    "zeno's search with 5,000 iterations": found_within(5000),
    "zeno's search with 20,000 iterations": found_within(20000),
    "zeno's search with 100,000 iterations": found_within(100000),
    "the best prices of Proposition 3.8 (extracted and verified)": lambda x: x["sub"] == "b1" and bool(x["extracted"]),
    "the best prices, also on the instance's central table": lambda x: x["sub"] in ("b1", "b2"),
    "the best prices of Proposition 3.8, and one split closed by such prices": lambda x: (x["sub"] == "b1" and bool(x["extracted"]))
    or (x["class"] == "c" and any_closes(x, "split_prices_")),
    "any bound of the fractional model, and one split": lambda x: x["class"] == "b" or (x["class"] == "c" and any_closes(x, "split_")),
}
FRONT_VERDICTS = ("certified with the prices extracted", "prices exist, extraction failed on an item",
                  "a linear bound on every item, not all by prices of Proposition 3.8", "an item beyond the fractional model",
                  "a plan is missing", "undecided")
ITEM_COLUMNS = ("family", "n", "p", "t", "index", "item", "position", "points", "level", "target", "class", "sub", "truth_side",
                "truth", "true_fastest", "plan_flies_central", "hub_only", "full", "price_table", "price_tri", "extracted", "q",
                "max_price", "prices", "exact_denominator", "zeno_search_again", "distance", "distance_rounded", "fractional_fastest",
                "split_departures", "split_arrivals", "split_central", "split_landings", "split_on", "split_prices_departures",
                "split_prices_arrivals", "split_prices_central", "split_prices_landings", "price_out_of_time", "run_configs")


# --- the cache and the pool ----------------------------------------------------------------------------


def cache_dir() -> Path:
    design = json.dumps([NS, PT, DRAWS, SAFETY_DRAWS, FLOW_SECONDS, LP_SECONDS, SPLIT_LPS, DENOMINATORS, SEARCH_ITERATIONS,
                         E15.REFINE_SECONDS, EX158, 1], sort_keys=True)
    sources = "/".join(C.sha256(f) for f in (C.ZENO, HERE / "price_verify.cpp", C.CHECKS / "flowplan.py"))
    return WORK / hashlib.sha256((sources + design).encode()).hexdigest()[:16]


def cached_map(cache: Path, name: str, fn, jobs: list[dict], key) -> list:
    """fn over the jobs on a pool of its own (fresh processes: one solver library each), each result kept."""
    done, todo = {}, []
    for job in jobs:
        path = cache / name / f"{key(job)}.json"
        if path.exists():
            done[key(job)] = json.loads(path.read_text())
        else:
            todo.append(job)
    print(f"{name}: {len(done)} from the cache, {len(todo)} to run on {WORKERS} processes", flush=True)
    (cache / name).mkdir(parents=True, exist_ok=True)
    finished = 0
    for start in range(0, len(todo), POOL_JOBS):  # a fresh pool for every POOL_JOBS jobs
        with ProcessPoolExecutor(max_workers=WORKERS, mp_context=multiprocessing.get_context("spawn")) as ex:
            futures = {ex.submit(fn, job): job for job in todo[start:start + POOL_JOBS]}
            for fut in as_completed(futures):
                job = futures[fut]
                res = fut.result()
                tmp = cache / name / f"{key(job)}.tmp"
                tmp.write_text(json.dumps(res))
                tmp.replace(cache / name / f"{key(job)}.json")
                done[key(job)] = res
                finished += 1
                if finished % 50 == 0 or finished == len(todo):
                    print(f"  {name}: {finished} of {len(todo)} ({time.time() - C._STARTED:.0f} s)", flush=True)
    return [done[key(job)] for job in jobs]


def ident(r) -> str:
    return f"{r['family']}-n{r['n']}p{r['p']}t{r['t']}-{r['index']}"


def fixed_case() -> dict:
    """Example 15.8 of general-crossed.md as an instance: zeno's front, with unit costs."""
    inst = pool.df.Instance(tuple(EX158["d"]), tuple(EX158["db"]), tuple(EX158["c"]), EX158["t"], EX158["p"],
                            tuple(tuple(r) for r in EX158["D"]))
    return zeno_row({k: EX158[k] for k in ("family", "n", "p", "t", "index")}, inst)


# --- main ------------------------------------------------------------------------------------------------


def main() -> int:
    if "--tables" in sys.argv:
        write_tables()
        return 0
    C.require_zeno()
    build_tools()
    clean = C._git("status", "--porcelain") == ""
    load_start = os.getloadavg()
    cache = cache_dir()
    cache.mkdir(parents=True, exist_ok=True)
    E15.zeno_wrapper()

    cells = [(family, n, p, t, draws(family)) for family in FAMILIES for n in sizes(family) for (p, t) in PT[family]]
    assert all((n, p, t) in E15.CELLS for (_, n, p, t, _) in cells), "a cell that E15 does not have"
    rows = [r for cell in cached_map(cache, "zeno", _zeno_cell_job, [{"task": list(c)} for c in cells],
                                     lambda j: "{}-n{}p{}t{}-{}".format(*j["task"])) for r in cell]
    fixed = fixed_case()
    failed = [r for r in rows if r["status"] != "ok"]
    ok = [r for r in rows if r["status"] == "ok"] + [fixed]
    by_id = {ident(r): r for r in ok}
    open_rows = [r for r in ok if not r["zeno_exact"]]

    lps = cached_map(cache, "lp", lp_instance, ok, ident)
    lp_of = {ident(r): r for r in lps}

    jobs = []
    for r in ok:
        safety = r["index"] < SAFETY_DRAWS
        items = [{**i, "certified": i["certified"]} for i in items_of(r) if not i["certified"] or safety]
        if items:
            jobs.append({**{k: r[k] for k in ("family", "n", "p", "t", "index", "d", "db", "c", "D")}, "items": items})
    truths = cached_map(cache, "truth", truth_instance, jobs, ident)
    truth_of = {ident(r): r for r in truths}

    # The classes.
    recs, problems, contradictions = [], [], []
    for r in lps + truths:
        if r["status"] != "ok":
            problems.append({"instance": ident(r), "error": r["error"]})
    for r in lps:
        problems += [{"instance": ident(r), "problem": x} for x in r.get("problems", [])]
    for r in truths:
        contradictions += [{"instance": ident(r), "contradiction": x} for x in r.get("contradictions", [])]
    for r in open_rows:
        lp, truth = lp_of[ident(r)], truth_of.get(ident(r))
        if lp["status"] != "ok" or truth is None or truth["status"] != "ok":
            continue
        lp_items = {i["item"]: i for i in lp["items"]}
        truth_items = {i["item"]: i for i in truth["items"]}
        for item in items_of(r):
            if item["certified"]:
                continue
            li, ti = lp_items[item["item"]], truth_items[item["item"]]
            cls, sub = classify(li, ti)
            if ti["side"] == "plan" and li["full"]["proves"]:
                problems.append({"instance": ident(r), "problem": f"item {item['item']}: the fractional model proves a bound that a plan beats"})
            if item["target"] is not None and ti.get("truth") is not None and li["full"]["value"] is not None \
                    and li["full"]["value"] > ti["truth"] + 1e-5:
                problems.append({"instance": ident(r), "problem": f"item {item['item']}: the fractional model costs more than the least plan"})
            ex = li.get("extraction") or {}
            for b in ex.get("verified_bounds", []):  # zeno's evaluation accepted these prices: the bound is a theorem
                if ti.get("truth") is not None and (b is None or b > ti["truth"]):
                    contradictions.append({"instance": ident(r), "contradiction": f"item {item['item']}: verified prices give {b}, "
                                                                                     f"above the least cost {ti['truth']}"})
            if ex.get("verified") and ti["side"] == "plan":
                contradictions.append({"instance": ident(r), "contradiction": f"item {item['item']}: verified prices, and a better plan"})
            again = li.get("search_again") or {}
            recs.append({
                **{k: r[k] for k in ("family", "n", "p", "t", "index", "price_out_of_time", "run_configs")},
                "item": item["item"], "position": position(item["item"]), "points": len(r["front"]), "level": item["level"],
                "target": item["target"], "class": cls, "sub": sub, "truth_side": ti["side"], "truth": ti.get("truth"),
                "true_fastest": ti.get("true_fastest"), "plan_flies_central": ti.get("plan_flies_central"), "hub_only": ti.get("hub_only"),
                "full": li["full"]["value"] if li["full"]["status"] == "optimal" else li["full"]["status"],
                "price_table": li["price_table"]["value"] if li["price_table"]["status"] == "optimal" else li["price_table"]["status"],
                "price_tri": li["price_tri"]["value"] if li["price_tri"]["status"] == "optimal" else li["price_tri"]["status"],
                "extracted": bool(ex.get("verified")) if sub == "b1" else None, "q": ex.get("q"), "max_price": ex.get("max_price"),
                "prices": ex.get("prices"), "exact_denominator": ex.get("exact_denominator"),
                "zeno_denominator": ex.get("zeno_denominator"),
                "zeno_search_again": (next((k for k, v in again.items() if v), "none") if again else None),
                "fastest_lower": r["fastest"]["lower_bound"],
            })

    # Class c: the distance to the truth and the splits.
    beyond: dict = {}
    for rec in recs:
        if rec["class"] == "c":
            beyond.setdefault(ident(rec), []).append({"item": rec["item"], "level": rec["level"], "target": rec["target"]})
    split_jobs = [{**{k: by_id[key][k] for k in ("family", "n", "p", "t", "index", "d", "db", "c", "D")}, "items": items,
                   "fastest_lower": by_id[key]["fastest"]["lower_bound"]} for key, items in beyond.items()]
    splits = cached_map(cache, "split2", split_instance, split_jobs, ident)
    split_of = {}
    for s in splits:
        if s["status"] != "ok":
            problems.append({"instance": ident(s), "error": s["error"]})
            continue
        for i in s["items"]:
            split_of[(ident(s), i["item"])] = i
    verdict = lambda s: "closes" if s["closes"] else "undecided" if s["closes"] is None else "does not close"  # noqa: E731
    for rec in recs:
        s = split_of.get((ident(rec), rec["item"]))
        if s:
            rec.update(distance=s["distance"], distance_rounded=s.get("distance_rounded"), fractional_fastest=s.get("fractional_fastest"),
                       split_departures=verdict(s["splits"]["departures"]), split_arrivals=verdict(s["splits"]["arrivals"]),
                       split_central=verdict(s["splits"]["central"]), split_landings=verdict(s["splits"]["landings"]),
                       split_detail=s["splits"], **{f"split_prices_{name}": verdict(s["splits_prices"][name]) for name in SPLITS},
                       split_on=next((s["splits"][name].get("on") for name in SPLITS[::-1] if s["splits"][name]["closes"]), None))

    fixed_recs = [r for r in recs if r["family"] == EX158["family"]]
    recs = [r for r in recs if r["family"] != EX158["family"]]
    fixed_ok = bool(fixed_recs) and all(r["class"] == "c" for r in fixed_recs if r["item"] == "fastest") \
        and any(r["item"] == "fastest" for r in fixed_recs)
    passed = not contradictions and not problems and not failed and fixed_ok

    # Aggregation.
    sampled = [r for r in rows if r["status"] == "ok"]
    mine_of: dict = {}
    for x in recs:
        mine_of.setdefault(ident(x), []).append(x)
    fronts = {}
    for family in (*FAMILIES, "both"):
        rs = [r for r in sampled if family in (r["family"], "both")]
        not_exact = [r for r in rs if not r["zeno_exact"]]
        verdicts = Counter()
        for r in not_exact:
            mine = mine_of.get(ident(r), [])
            verdicts[front_verdict(mine) if mine else "undecided"] += 1
        exact = len(rs) - len(not_exact)

        def with_items(pred):
            """Fronts certified if every uncertified item that satisfies `pred` were closed: of all instances."""
            return share(exact + sum(bool(mine_of.get(ident(r))) and all(pred(x) for x in mine_of[ident(r)]) for r in not_exact), len(rs))

        fronts[family] = {
            "ladder": {name: with_items(pred) for name, pred in LADDER.items()},
            "instances": len(rs), "certified_by_zeno": share(exact, len(rs)), "not_certified": len(not_exact),
            "verdicts": {v: share(verdicts[v], len(not_exact)) for v in FRONT_VERDICTS},
            "certified_with_the_prices_extracted": share(exact + verdicts[FRONT_VERDICTS[0]], len(rs)),
            "certified_if_prices_exist": share(exact + verdicts[FRONT_VERDICTS[0]] + verdicts[FRONT_VERDICTS[1]], len(rs)),
            "certified_with_any_linear_bound": share(exact + sum(verdicts[v] for v in FRONT_VERDICTS[:3]), len(rs)),
            "items": sum(len(r["front"]) for r in rs), "items_certified_by_zeno": sum(sum(i["certified"] for i in items_of(r)) for r in rs),
        }
    b1 = [r for r in recs if r["sub"] == "b1"]
    got = [r for r in b1 if r["extracted"]]
    cs = [r for r in recs if r["class"] == "c"]
    as_ = [r for r in recs if r["class"] == "a"]

    def beyond_summary(rs):
        gaps, fast = [r for r in rs if r["item"] != "fastest"], [r for r in rs if r["item"] == "fastest"]
        any_split = lambda r: any(r.get(f"split_{name}") == "closes" for name in SPLITS)  # noqa: E731
        return {
            "items": len(rs), "gaps": len(gaps), "fastest_points": len(fast),
            "gap_cost_minus_fractional_value": quantiles([r["distance"] for r in gaps if r.get("distance") is not None]),
            "gap_cost_minus_fractional_value_rounded_up": quantiles([r["distance_rounded"] for r in gaps if r.get("distance_rounded") is not None]),
            "gap_relative": quantiles([round(r["distance"] / r["target"], 4) for r in gaps if r.get("distance") is not None and r["target"]]),
            "fastest_makespan_minus_fractional_fastest": quantiles([r["distance"] for r in fast if r.get("distance") is not None]),
            "fastest_relative": quantiles([round(r["distance"] / (r["level"] + 1), 4) for r in fast if r.get("distance") is not None]),
            "one_split_closes": share(sum(any_split(r) for r in rs), len(rs)),
            "one_split_closes_with_prices": share(sum(any(r.get(f"split_prices_{name}") == "closes" for name in SPLITS) for r in rs), len(rs)),
            "splits_with_prices": {name: dict(Counter(r.get(f"split_prices_{name}", "not run") for r in rs)) for name in SPLITS},
            "splits_undecided": sum(any(r.get(f"split_{name}") == "undecided" for name in SPLITS) and not any_split(r) for r in rs),
            "splits": {name: dict(Counter(r.get(f"split_{name}", "not run") for r in rs)) for name in SPLITS},
            "by_position": {pos: {"items": sum(r["position"] == pos for r in rs),
                                  "one_split_closes": sum(any_split(r) for r in rs if r["position"] == pos),
                                  **{name: sum(r.get(f"split_{name}") == "closes" for r in rs if r["position"] == pos)
                                     for name in SPLITS}}
                            for pos in ("fastest point", "first gap", "later gaps")},
        }

    def plan_summary(rs):
        out = {}
        for r_value in sorted({r["t"] - r["p"] for r in rs}):
            part = [r for r in rs if r["t"] - r["p"] == r_value]
            out[str(r_value)] = {
                "items": len(part), "fastest_points": sum(r["item"] == "fastest" for r in part),
                "gaps": sum(r["item"] != "fastest" for r in part),
                "plan_found_flies_between_cities": sum(bool(r["plan_flies_central"]) for r in part),
                "hub_flights_alone_give_a_better_plan": sum(r["hub_only"] is True for r in part),
                "needs_a_central_flight": sum(r["hub_only"] is False for r in part),
                "hub_only_unresolved": sum(r["hub_only"] == "unresolved" for r in part),
                "run_configurations_applied": sum(bool(r["run_configs"]) for r in part),
                "fastest_makespan_minus_true_fastest": quantiles([r["level"] + 1 - r["true_fastest"] for r in part
                                                                  if r["item"] == "fastest" and r["true_fastest"] is not None]),
                "gap_cost_minus_least_cost": quantiles([r["target"] - r["truth"] for r in part if r["item"] != "fastest" and r["truth"] is not None]),
            }
        return out

    metrics = {
        "commit": C._git("rev-parse", "HEAD"),
        "instances": len(rows), "resolved": len(sampled), "failed": len(failed),
        "failed_list": [{k: r.get(k) for k in ("family", "n", "p", "t", "index", "error")} for r in failed[:20]],
        "fronts_not_certified": len(open_rows) - (0 if fixed["zeno_exact"] else 1),
        "uncertified_items": len(recs),
        "classes": {"all": class_counts(recs), **by_margin(recs)},
        "classes_by_family": {family: by_margin([r for r in recs if r["family"] == family]) for family in FAMILIES},
        "fronts": fronts,
        "programs": {
            "items_with_three_values": sum(all(isinstance(r[k], float) for k in ("full", "price_table", "price_tri")) for r in recs),
            "fractional_model_differs_from_the_program_on_the_table": sum(
                all(isinstance(r[k], float) for k in ("full", "price_table")) and abs(r["full"] - r["price_table"]) > 1e-5 for r in recs),
            "program_on_the_table_differs_from_the_least_table": sum(
                all(isinstance(r[k], float) for k in ("price_table", "price_tri")) and abs(r["price_table"] - r["price_tri"]) > 1e-5 for r in recs),
            "class_c_items_where_the_three_values_are_equal": sum(
                r["class"] == "c" and all(isinstance(r[k], float) for k in ("full", "price_table", "price_tri"))
                and abs(r["full"] - r["price_tri"]) <= 1e-5 for r in recs),
        },
        "prices": {
            "items_where_prices_exist": len(b1),
            "extracted_and_verified": share(len(got), len(b1)),
            "extracted_by_family": {f: share(sum(r["extracted"] for r in b1 if r["family"] == f), sum(r["family"] == f for r in b1))
                                    for f in FAMILIES},
            "extracted_by_position": {pos: share(sum(r["extracted"] for r in b1 if r["position"] == pos), sum(r["position"] == pos for r in b1))
                                      for pos in ("fastest point", "first gap", "later gaps")},
            "denominator": dict(sorted(Counter(r["q"] for r in got).items())),
            "denominator_among_zeno_s": share(sum(bool(r["zeno_denominator"]) for r in got), len(got)),
            "exact_denominator_of_the_dual": dict(sorted(Counter(str(r["exact_denominator"]) for r in b1).items(),
                                                         key=lambda kv: (kv[0] == "None", int(kv[0]) if kv[0] != "None" else 0))),
            "max_price": quantiles([r["max_price"] for r in got]),
            "max_price_over_denominator": quantiles([round(r["max_price"] / r["q"], 3) for r in got]),
            "flights_priced": quantiles([r["prices"] for r in got]),
            "zeno_search_again_without_work_limits": dict(Counter(r["zeno_search_again"] for r in b1)),
            "zeno_ran_out_of_time_on_the_instance": sum(bool(r["price_out_of_time"]) for r in b1),
        },
        "beyond": {"all": beyond_summary(cs), **{f: beyond_summary([r for r in cs if r["family"] == f]) for f in FAMILIES}},
        "plans": {"all": {"items": len(as_), "t_is_p_plus_1": sum(r["t"] == r["p"] + 1 for r in as_)},
                  "by_p": dict(sorted(Counter(r["p"] for r in as_).items())),
                  "by_position": dict(Counter(r["position"] for r in as_)),
                  **{f: plan_summary([r for r in as_ if r["family"] == f]) for f in FAMILIES}},
        "safety": {
            "contradictions": contradictions, "problems": problems,
            "certified_items_against_cpsat": sum(i["certified"] and i["side"] != "unresolved" for r in truths if r["status"] == "ok"
                                                 for i in r["items"]),
            "certified_items_cpsat_unresolved": sum(i["certified"] and i["side"] == "unresolved" for r in truths if r["status"] == "ok"
                                                    for i in r["items"]),
            "certified_by_work_or_price_proved_by_the_fractional_model": sum("price_table" not in i and bool(i.get("full", {}).get("proves"))
                                                                             for r in lps if r["status"] == "ok" for i in r["items"]),
            "certified_by_price_proved_by_the_program_of_proposition_3_8": sum("price_table" not in i and bool(i.get("price_tri", {}).get("proves"))
                                                                               for r in lps if r["status"] == "ok" for i in r["items"]),
            "cpsat_models_unresolved_on_uncertified_items": sum(r["truth_side"] == "unresolved" for r in recs),
        },
        "fixed_case": {"instance": EX158, "front": fixed["front"], "zeno_exact": fixed["zeno_exact"],
                       "items": [{k: r.get(k) for k in ("item", "class", "sub", "level", "full", "distance", "fractional_fastest",
                                                        "split_departures", "split_arrivals", "split_central", "split_landings", "split_detail")}
                                 for r in fixed_recs], "in_class_c": fixed_ok},
        "seconds": {"lp": quantiles([r["seconds"] for r in lps]), "truth": quantiles([r["seconds"] for r in truths]),
                    "split": quantiles([r["seconds"] for r in splits]),
                    "lp_total": round(sum(r["seconds"] for r in lps), 1), "truth_total": round(sum(r["seconds"] for r in truths), 1),
                    "split_total": round(sum(r["seconds"] for r in splits), 1)},
        "files": {"items": "items.csv", "tables": "tables.md"},
    }
    results = C.RESULTS / NAME
    results.mkdir(parents=True, exist_ok=True)
    with open(results / "items.csv", "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(ITEM_COLUMNS)
        for r in fixed_recs + recs:
            w.writerow(["" if r.get(k) is None else r[k] for k in ITEM_COLUMNS])
    allc = metrics["classes"]["all"]
    result = C.Result(
        name=NAME, claim=CLAIM, seed=SEED, passed=passed,
        criterion="no bound that zeno counts as certified is contradicted by the flow model of all plans (flowplan.py, CP-SAT); the "
                  "flow model has every plan of zeno; the linear programs are ordered and below the least cost of a plan; a bound "
                  "certified by the work or the price bound is proved by the fractional model, and one certified by prices by the "
                  "program of Proposition 3.8; no prices accepted by zeno's evaluation exceed the truth; Example 15.8 is in class "
                  "c; no instance fails. The shares are measurements, not a criterion",
        metrics=metrics,
        sizes={
            "families": {f: {"n": sizes(f), "p_t": [list(q) for q in PT[f]], "draws_per_cell": draws(f),
                             "pool_spec": E15.FAMILIES[f][3]} for f in FAMILIES},
            "draws": "E15's cells and seeds (E15_coverage/run.py, cell_spec), the first draws of each cell",
            "zeno": f"--threads 1 --refine-seconds {E15.REFINE_SECONDS} --stats-json, as E15",
            "limits": {"cpsat_seconds_per_model": FLOW_SECONDS, "cpsat_workers": CPSAT_WORKERS, "lp_seconds": LP_SECONDS,
                       "split_programs_per_item_and_kind": SPLIT_LPS, "processes": WORKERS, "lp_tolerance": EPS},
            "safety": f"the certified items of the first {SAFETY_DRAWS} draws of each cell also go to CP-SAT",
            "denominators": list(DENOMINATORS), "zeno_search_again_iterations": list(SEARCH_ITERATIONS),
            "overrides": {"ZS_E18_DRAWS": CAP, "ZS_E18_NS": list(ONLY_NS) if ONLY_NS else None},
        },
        tests=[],
        hypothesis="Where zeno does not certify a fastest point or a gap of a crossed instance, either a plan is missing, or prices "
                   "that close it exist and its search did not find them, or no bound that holds for fractional plans closes it.",
        explanation=f"{len(sampled)} instances, {metrics['fronts_not_certified']} fronts not certified, {len(recs)} uncertified items: "
                    f"plan missing {allc['a']['count']}, a linear bound {allc['b']['count']} (prices of Proposition 3.8: "
                    f"{allc['b1']['count']}, of which {len(got)} extracted and accepted by zeno's evaluation; on the instance's "
                    f"table: {allc['b2']['count']}; only the fractional flow model: {allc['b3']['count']}), beyond the fractional "
                    f"model {allc['c']['count']}, undecided {allc['d']['count']}. {len(contradictions)} contradictions, "
                    f"{len(problems)} problems. Timings on a shared machine: indicative only.",
        binaries=[C.ZENO, VERIFY, PROBE],
    )
    result.write()
    manifest_path = results / "manifest.json"
    manifest = json.loads(manifest_path.read_text())
    manifest.update(tree_clean_at_start=clean, load_average_start=[round(v, 1) for v in load_start],
                    load_average_end=[round(v, 1) for v in os.getloadavg()], processes=WORKERS,
                    pool_tool={"path": "bench/tools/pool.py", "sha256": C.sha256(C.BENCH / "tools" / "pool.py"), "version": pool.VERSION},
                    flow_model={"path": "doc/theory/checks/flowplan.py", "sha256": C.sha256(C.CHECKS / "flowplan.py")},
                    solvers=solver_versions(), cache=str(cache.relative_to(C.REPO)),
                    stages={"note": "every finished instance of a stage is kept in the cache, so runtime_s is that of the last pass; "
                                    "these are the seconds of the stages, summed over the instances (4 processes)",
                            "zeno": round(sum(r.get("seconds", 0) for r in rows), 1), **{k: metrics["seconds"][f"{k}_total"]
                                                                                         for k in ("lp", "truth", "split")}})
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    write_tables()
    print(f"[{'PASS' if passed else 'FAIL'}] {NAME}: {result.explanation}")
    for name, found in (("CONTRADICTIONS", contradictions), ("problems", problems), ("failed instances", failed)):
        if found:
            print(f"  {name}: {len(found)}; first: {found[0]}")
    if not fixed_ok:
        print(f"  the fixed case is not in class c: {fixed_recs}")
    return 0 if passed else 1


def _zeno_cell_job(job: dict) -> list[dict]:
    return zeno_cell(tuple(job["task"]))


def solver_versions() -> dict:
    """Versions read from the package metadata: neither library is loaded in this process."""
    from importlib.metadata import version

    return {"highspy": version("highspy"), "ortools": version("ortools")}


# --- the tables (markdown), from summary.json -----------------------------------------------------------


def pct(s: dict) -> str:
    """A share with its counts. The share and its Wilson interval are computed from the counts: `share` and `wilson95` in summary.json
    are rounded to 4 digits, and rounding them again moves a share such as 44.495% to 44%."""
    if not s["of"]:
        return "none"
    lo, hi = C.wilson(s["count"], s["of"])
    return f"{s['count']} ({100 * s['count'] / s['of']:.0f}% [{100 * lo:.0f}, {100 * hi:.0f}])"


def class_table(title: str, first: str, groups: dict) -> list[str]:
    out = [f"### {title}", "", f"| {first} | Items | a: plan missing | b: a linear bound | b1: prices of Prop. 3.8 | b2: on the instance's table "
           "| b3: fractional flow model only | c: beyond | d: undecided |", "|---|---|---|---|---|---|---|---|---|"]
    for key, g in groups.items():
        out.append(f"| {key} | {g['items']} | " + " | ".join(pct(g[k]) for k in ("a", "b", "b1", "b2", "b3", "c", "d")) + " |")
    return out + [""]


def q3(q: dict) -> str:
    return "none" if not q["count"] else f"{q['median']}, {q['p90']}, {q['max']} (of {q['count']})"


def write_tables() -> None:
    results = C.RESULTS / NAME
    s = json.loads((results / "summary.json").read_text())
    m = s["metrics"]
    out = ["# E18, gap diagnosis: tables", "",
           f"Written by `run.py` from `summary.json` (commit `{m['commit'][:7]}`). Shares with 95% Wilson intervals, in percent. "
           "The items of one front are not independent: the intervals of the item tables are those of a sample of items, and "
           "the table of fronts counts instances.", "",
           f"{m['resolved']} instances, {m['fronts_not_certified']} fronts not certified by `zeno`, {m['uncertified_items']} "
           "uncertified items (fastest points and gaps).", "",
           "## The classes", ""]
    out += class_table("All items", "", {"all": m["classes"]["all"]})
    titles = {"family": "By family", "n": "By number of cities n", "p": "By number of planes p", "r": "By r = t − p",
              "p_divides_t": "By whether p divides t", "position": "By position in the front", "front_points": "By number of points of the front",
              "family_and_position": "By family and position", "family_and_r": "By family and r"}
    for name, title in titles.items():
        out += class_table(title, name.replace("_", " "), m["classes"][name])
    for family, margins in m["classes_by_family"].items():
        for name in ("n", "p", "p_divides_t", "front_points"):
            out += class_table(f"`{family}`: {titles[name].lower()}", name.replace("_", " "), margins[name])
    names = [f for f in (*FAMILIES, "both") if f in m["fronts"]]  # summary.json sorts its keys
    fr = [m["fronts"][f] for f in names]
    out += ["## The fronts", "", "| | " + " | ".join(f"`{f}`" if f != "both" else f for f in names) + " |", "|---|" + "---|" * len(names)]
    line = lambda label, get: out.append(f"| {label} | " + " | ".join(get(f) for f in fr) + " |")  # noqa: E731
    line("instances", lambda f: str(f["instances"]))
    line("front certified by `zeno`", lambda f: pct(f["certified_by_zeno"]))
    line("not certified", lambda f: str(f["not_certified"]))
    for v in FRONT_VERDICTS:
        line(f"— {v}", lambda f, v=v: pct(f["verdicts"][v]))
    line("certified with the prices extracted (of all instances)", lambda f: pct(f["certified_with_the_prices_extracted"]))
    line("certified if every existing price were found", lambda f: pct(f["certified_if_prices_exist"]))
    line("certified with any bound of the fractional model", lambda f: pct(f["certified_with_any_linear_bound"]))
    out += ["", "Fronts certified, of all instances, if every uncertified item of the front were closed by:", "",
            "| | " + " | ".join(f"`{f}`" if f != "both" else f for f in names) + " |", "|---|" + "---|" * len(names)]
    line("nothing more (`zeno` now)", lambda f: pct(f["certified_by_zeno"]))
    for name in LADDER:
        line(name, lambda f, name=name: pct(f["ladder"][name]))
    pg = m["programs"]
    out += ["", f"The three programs: of {pg['items_with_three_values']} uncertified items with three values, the fractional flow model "
            f"differs from the program of Proposition 3.8 on the instance's table at {pg['fractional_model_differs_from_the_program_on_the_table']}, "
            f"and that one from the program on the least table at {pg['program_on_the_table_differs_from_the_least_table']}; the three "
            f"values are equal at {pg['class_c_items_where_the_three_values_are_equal']} of the items of class c."]
    pr = m["prices"]
    out += ["", "## Prices (class b1)", "",
            f"- items where prices of Proposition 3.8 exist: {pr['items_where_prices_exist']}",
            f"- prices extracted from the dual and accepted by `zeno::evaluatePrice`: {pct(pr['extracted_and_verified'])}",
            "- by family: " + "; ".join(f"`{f}` {pct(v)}" for f, v in pr["extracted_by_family"].items()),
            "- by position: " + "; ".join(f"{f} {pct(v)}" for f, v in pr["extracted_by_position"].items()),
            f"- least denominator of the list that certifies (count): {pr['denominator']}",
            f"- of which a denominator of zeno's search (1, 2, 3, 4, 6, 8, 12): {pct(pr['denominator_among_zeno_s'])}",
            f"- least denominator up to 120 that makes the dual integral (None: none): {pr['exact_denominator_of_the_dual']}",
            f"- largest price (integer): median, 90%, max: {q3(pr['max_price'])}",
            f"- largest price over the denominator: median, 90%, max: {q3(pr['max_price_over_denominator'])}",
            f"- flights with a price: median, 90%, max: {q3(pr['flights_priced'])}",
            f"- `zeno`'s search again at these items without its work limits, by the least number of iterations that finds prices: "
            f"{pr['zeno_search_again_without_work_limits']}",
            f"- of these items, on an instance where `zeno`'s price search ran out of time: {pr['zeno_ran_out_of_time_on_the_instance']}", "",
            "## Beyond the fractional model (class c)", "",
            "| | Items | Gaps | Fastest points | Gap: cost − fractional value (median, 90%, max) | — rounded up | — over the cost | "
            "Fastest: makespan − least fractional level | — over the makespan |", "|---|---|---|---|---|---|---|---|---|"]
    for name, b in m["beyond"].items():
        out.append(f"| {name} | {b['items']} | {b['gaps']} | {b['fastest_points']} | {q3(b['gap_cost_minus_fractional_value'])} | "
                   f"{q3(b['gap_cost_minus_fractional_value_rounded_up'])} | {q3(b['gap_relative'])} | "
                   f"{q3(b['fastest_makespan_minus_fractional_fastest'])} | {q3(b['fastest_relative'])} |")
    out += ["", "One case split, with the fractional flow model in both cases, and with the program of Proposition 3.8 in both cases "
            "(prices close each case):", "",
            "| | Program in the cases | Items | One split closes | departures | arrivals | central flight | landings | Undecided |",
            "|---|---|---|---|---|---|---|---|---|"]
    for name, b in m["beyond"].items():
        out.append(f"| {name} | fractional flow model | {b['items']} | {pct(b['one_split_closes'])} | "
                   + " | ".join(str(b["splits"][k].get("closes", 0)) for k in SPLITS) + f" | {b['splits_undecided']} |")
        out.append(f"| {name} | Proposition 3.8 | {b['items']} | {pct(b['one_split_closes_with_prices'])} | "
                   + " | ".join(str(b["splits_with_prices"][k].get("closes", 0)) for k in SPLITS) + " | |")
    out += ["", "| Position | Items | One split closes | departures | arrivals | central flight | landings |", "|---|---|---|---|---|---|---|"]
    for pos, b in m["beyond"]["all"]["by_position"].items():
        out.append(f"| {pos} | {b['items']} | {b['one_split_closes']} | {b['departures']} | {b['arrivals']} | {b['central']} | {b['landings']} |")
    out += ["", "## Plans missing (class a)", "",
            "| Family | r = t − p | Items | Fastest points | Gaps | Plan found flies between cities | Hub flights alone give a better plan | "
            "Needs a central flight | Unresolved | zeno built run configurations | Fastest: zeno − truth (median, 90%, max) | "
            "Gap: zeno's cost − least cost |", "|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for family in (f for f in m["fronts"] if f != "both"):
        for r_value, a in m["plans"][family].items():
            out.append(f"| `{family}` | {r_value} | {a['items']} | {a['fastest_points']} | {a['gaps']} | {a['plan_found_flies_between_cities']} | "
                       f"{a['hub_flights_alone_give_a_better_plan']} | {a['needs_a_central_flight']} | {a['hub_only_unresolved']} | "
                       f"{a['run_configurations_applied']} | {q3(a['fastest_makespan_minus_true_fastest'])} | "
                       f"{q3(a['gap_cost_minus_least_cost'])} |")
    pa = m["plans"]["all"]
    out += ["", f"All {pa['items']} items: {pa['t_is_p_plus_1']} with t = p + 1; by p: {m['plans']['by_p']}; by position: {m['plans']['by_position']}."]
    sf, fx = m["safety"], m["fixed_case"]
    out += ["", "## Safety and the fixed case", "",
            f"- contradictions: {len(sf['contradictions'])}; problems: {len(sf['problems'])}; instances failed: {m['failed']}",
            f"- certified items checked against CP-SAT: {sf['certified_items_against_cpsat']} ({sf['certified_items_cpsat_unresolved']} unresolved)",
            f"- items certified by the work or the price bound, proved by the fractional model: "
            f"{sf['certified_by_work_or_price_proved_by_the_fractional_model']}",
            f"- items certified by prices, proved by the program of Proposition 3.8: "
            f"{sf['certified_by_price_proved_by_the_program_of_proposition_3_8']}",
            f"- CP-SAT models unresolved on uncertified items: {sf['cpsat_models_unresolved_on_uncertified_items']}",
            f"- Example 15.8 (t = 3, p = 2): front of `zeno` {fx['front']}; in class c: {fx['in_class_c']}; items: "
            + "; ".join(f"{i['item']}: class {i['class']}, least fractional level {i['fractional_fastest']}, departures {i['split_departures']}, "
                        f"arrivals {i['split_arrivals']}, central {i['split_central']}, landings {i['split_landings']}" for i in fx["items"]), ""]
    (results / "tables.md").write_text("\n".join(out))


if __name__ == "__main__":
    sys.exit(main())
