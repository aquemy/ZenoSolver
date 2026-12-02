"""E15, the coverage map: how many fronts zeno certifies exactly, as a function of (n, p, t).

For symmetric, (A1-NS), aligned and one-plane instances the exact front is a theorem. For an
instance with a crossed pair of cities (d_x < d_y and dbar_y < dbar_x) whose central flights violate
(A1-NS), no theorem gives the front of two planes or more, and `zeno` reports a front only when
bounds that hold for its central flights close every gap: lemma R, the work bound (Proposition 3.7)
and the price bound (Proposition 3.8). E13 and E14 give totals (122 of 150 crossed fronts exact on
tiny instances). E15 measures where: the share of instances whose whole front is certified, cell by
cell over the number of cities n, of planes p and of passengers t.

The design, the seeds and the limits are in README.md, written before the run; the constants below
are that design. In short:

* instances drawn by bench/tools/pool.py (its own functions, imported), one spec per family and
  cell, n, p and t fixed, draws 0..N-1: the crossed families asymmetric-between-hubs (a map) and
  ns-crossed (random tables under (AΔ)); as controls the aligned families asymmetric-beyond-goal and
  ns-aligned and the symmetric families symmetric-line and sym-metric;
* the sweep: `zeno --threads 1 --refine-seconds REFINE_SECONDS --stats-json --certificate` on every
  instance; `zeno check` and the Lean `zeno-check` on every certificate written; for one plane, the
  front of `zeno --no-handover`, which is the front of all plans (Corollary 5.18);
* the truth on a sample of small instances: the time-expanded integer flow model of
  doc/theory/checks/flowplan.py with central flights, solved by CP-SAT on one thread, for the least
  cost of a plan within each gap and for a plan faster than the fastest point;
* the time limit: a sample of the instances that ran out of time, run again with more.

Pass: no bound that zeno counts as certified is contradicted by the flow model on the sample or, for
one plane, by the front of Corollary 5.18; no checker rejects a certificate zeno wrote (a checker that
does not finish, by its time limit or killed, is counted apart: README, "The rule on checkers"); zeno writes a
certificate exactly when it reports the front exact; no fastest point is below the work bound; every
symmetric front is exact. The coverage itself is a measurement, not a criterion.

`ZS_EXPERIMENT_WORKERS` sets the processes (4 by default here: the machine is shared).
`ZS_E15_INSTANCES` caps the instances per cell and `ZS_E15_NS` restricts n (for a quick run);
`ZS_E15_BUDGET_HOURS` is the wall-clock budget of the sweep. `run.py --tables` writes the tables
again from summary.json without running anything.
"""

from __future__ import annotations

import csv
import hashlib
import json
import math
import os
import random
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import common as C  # noqa: E402

sys.path.insert(0, str(C.BENCH / "tools"))
import pool  # noqa: E402  (bench/tools/pool.py: the instances are its draws)

NAME, CLAIM, SEED = "E15_coverage", "exp-e15-coverage", 0
HERE = Path(__file__).resolve().parent
README = HERE / "README.md"
WORK = C.REPO / "build" / "experiments" / NAME  # the cache of finished cells and the zeno wrapper

# --- the design (README.md states it; change both together) --------------------------------------

NS = (2, 3, 4, 5, 6, 8, 12)
PS = (1, 2, 3, 4, 6)
RS = (0, 1, 2, 3, 4, 6)  # r = t - p
MULTIPLES = (2, 3)  # and t = 2p, 3p
ASSOCIATIONS = ("anti", "independent", "correlated")  # draw i uses entry i mod 3
MAP = {"durations": [5, 30], "costs": [0, 40]}
TABLE = {"durations": [1, 9], "costs": [0, 9], "tight": 0.5}
FAMILIES = {
    # name: role, how the durations are made, instances per cell, the pool spec
    "asymmetric-between-hubs": ("crossed", "map", 100, {**MAP, "hub_distance": 30, "detour": 1.25}),
    "ns-crossed": ("crossed", "random table", 100, dict(TABLE)),
    "asymmetric-beyond-goal": ("aligned", "map", 20, {**MAP, "hub_distance": 12, "slope": 1}),
    "ns-aligned": ("aligned", "random table", 20, dict(TABLE)),
    "symmetric-line": ("symmetric", "map", 20, {"durations": [10, 30], "costs": [0, 40]}),
    "sym-metric": ("symmetric", "random points", 20, {"side": 30, "costs": [0, 40]}),
}
CROSSED = tuple(f for f, v in FAMILIES.items() if v[0] == "crossed")

REFINE_SECONDS = 10  # zeno --refine-seconds: the time limit of an instance (zeno's default is 30)
ZENO_TIMEOUT = 300  # a run killed after this long is counted as failed
CHECK_TIMEOUT = 120  # per checker and certificate; a checker that does not finish is counted apart, not as a rejection
RECHECK_TIMEOUT = int(os.environ.get("ZS_E15_RECHECK_SECONDS", 3 * 3600))  # for a verdict the first run could not classify
# Rows of an earlier run's cache (same binaries and design, another commit of this file), read instead of
# running the sweep again: nothing is drawn or solved twice. See "The rule on checkers" in README.md.
REUSE = Path(os.environ["ZS_E15_REUSE"]) if "ZS_E15_REUSE" in os.environ else None
REUSE_COMMIT = os.environ.get("ZS_E15_REUSE_COMMIT")
DRAW_TIMEOUT = 600  # pool.py's regime check
BUDGET_HOURS = float(os.environ.get("ZS_E15_BUDGET_HOURS", 6))  # the sweep starts no cell after it

# The truth sample: cells small enough for the flow model.
FLOW_NS = (2, 3, 4)
FLOW_PT = {"ns-crossed": ((1, 1), (1, 2), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5)),
           "asymmetric-between-hubs": ((1, 1), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (3, 5))}
FLOW_UNCERTIFIED, FLOW_CERTIFIED = 10, 5  # instances per family and cell: not exact, exact
FLOW_SECONDS, CPSAT_WORKERS = 300, 1  # per model

# The time limit: instances that ran out of time, run again with SENSITIVITY_SECONDS.
SENSITIVITY_SAMPLE, SENSITIVITY_SECONDS = 30, 60  # per crossed family

WORKERS = int(os.environ.get("ZS_EXPERIMENT_WORKERS", 4))
CAP = int(os.environ["ZS_E15_INSTANCES"]) if "ZS_E15_INSTANCES" in os.environ else None
ONLY_NS = tuple(int(x) for x in os.environ["ZS_E15_NS"].split(",")) if "ZS_E15_NS" in os.environ else NS


def passengers(p: int) -> list[int]:
    return sorted({p + r for r in RS} | {m * p for m in MULTIPLES})


CELLS = [(n, p, t) for n in NS for p in PS for t in passengers(p)]


def planned(family: str, n: int = 0) -> int:
    count = FAMILIES[family][2]
    return count if CAP is None else min(count, CAP)


def cell_seed(n: int, p: int, t: int) -> int:
    """The `seed` of the pool spec of a cell: every cell draws its own instances."""
    return SEED * 1_000_000 + n * 10_000 + p * 100 + t


def cell_spec(family: str, n: int, p: int, t: int) -> pool.RegimeSpec:
    body = dict(FAMILIES[family][3], seed=cell_seed(n, p, t), draws=FAMILIES[family][2], n=[n, n], t=[t, t], p=[p, p],
                associations=list(ASSOCIATIONS))
    return pool.parse_spec({"regimes": {family: body}})[0]


# --- one instance of the sweep (in a worker) ------------------------------------------------------


def zeno_wrapper() -> Path:
    """pool.py checks every draw with zeno, on every core. This wrapper gives its solver runs one thread;
    the checks only read the assumptions on the flights, which do not depend on the threads."""
    path = WORK / "zeno-one-thread"
    text = f'#!/bin/sh\ncase "$1" in generate|check|pddl) exec "{C.ZENO}" "$@";; *) exec "{C.ZENO}" "$@" --threads 1;; esac\n'
    if not path.exists() or path.read_text() != text:
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_suffix(f".{os.getpid()}")
        tmp.write_text(text)
        tmp.chmod(0o755)
        tmp.replace(path)
    return path


def number(x) -> float:
    return float(x)  # costs of --stats-json: integers, or "inf"


def verdict(cmd: list[str], timeout: float = CHECK_TIMEOUT) -> dict:
    """A checker's outcome on a certificate, with its exit status and the last lines it printed.

    accepted    it exited with 0;
    rejected    it ran to its end and said no: a positive exit status and the word `rejected` in its
                output (`certificate rejected` for zeno check, `rejected: ...` for the Lean checker), or
                zeno check's parse error `zeno: certificate: ...`;
    unfinished  anything else: the time limit, a signal (negative exit status: killed, out of memory),
                or a non-zero exit with no verdict printed (a panic, a stack overflow).
    Only `rejected` is a verdict on the certificate."""
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"outcome": "unfinished", "exit": None, "tail": f"time limit of {timeout} s"}
    text = (r.stdout + "\n" + r.stderr).strip()
    tail = " | ".join(text.splitlines()[-3:])[-400:]
    if r.returncode == 0:
        outcome = "accepted"
    elif r.returncode > 0 and ("rejected" in text or text.startswith("zeno: certificate:")):
        outcome = "rejected"
    else:
        outcome = "unfinished"
    return {"outcome": outcome, "exit": r.returncode, "tail": tail}


def check_certificate(row: dict, cert: Path, timeout: float = CHECK_TIMEOUT) -> None:
    for name, cmd in (("cpp", [str(C.ZENO), "check", str(cert)]), ("lean", [str(C.LEAN_CHECK), str(cert)])):
        v = verdict(cmd, timeout)
        row[f"{name}_check"], row[f"{name}_exit"], row[f"{name}_tail"] = v["outcome"], v["exit"], v["tail"]
    row["exact"] = bool(row["zeno_exact"] and row["certificate"] and row["cpp_check"] == "accepted"
                        and row["lean_check"] == "accepted")


def reuse_rows(rows: list[dict]) -> list[dict]:
    """Rows written before the checkers' outcomes were classified. Their `timeout` is `unfinished`. Their
    `rejected` only says that the checker's exit status was not 0, and neither the status nor the output was
    kept: the instance is drawn and solved again as in the sweep, and both checkers run again on its
    certificate with RECHECK_TIMEOUT. The row keeps what the sweep measured and takes the new verdicts."""
    for row in rows:
        if row["status"] != "ok" or not row.get("certificate") or "cpp_exit" in row:
            continue
        for name in ("cpp", "lean"):
            if row[f"{name}_check"] == "timeout":
                row.update({f"{name}_check": "unfinished", f"{name}_exit": None, f"{name}_tail": f"time limit of {CHECK_TIMEOUT} s"})
        if "rejected" not in (row["cpp_check"], row["lean_check"]):
            continue
        row["first_run"] = {"cpp_check": row["cpp_check"], "lean_check": row["lean_check"],
                            "note": "exit status not 0; status and output not kept"}
        inst = pool.draw_one(cell_spec(row["family"], row["n"], row["p"], row["t"]), row["index"], str(zeno_wrapper()),
                             DRAW_TIMEOUT).instance
        text = inst.data_file()
        if hashlib.sha256(text.encode()).hexdigest()[:16] != row["sha"]:
            raise RuntimeError("the instance drawn again differs from the sweep's")
        with tempfile.TemporaryDirectory() as tmp:
            data, cert = Path(tmp) / "instance.dat", Path(tmp) / "front.cert"
            data.write_text(text)
            r = subprocess.run([str(C.ZENO), *pool.zeno_args(inst, str(data)), "--threads", "1", "--refine-seconds",
                                str(REFINE_SECONDS), "--certificate", str(cert)], capture_output=True, text=True, timeout=ZENO_TIMEOUT)
            if r.returncode != 0 or not cert.exists() or not cert.stat().st_size:
                row["recheck"] = {"done": False, "reason": f"zeno wrote no certificate this time (exit {r.returncode})"}
                for name in ("cpp", "lean"):
                    if row[f"{name}_check"] == "rejected":
                        row.update({f"{name}_check": "unfinished", f"{name}_exit": None,
                                    f"{name}_tail": "first run: exit status not 0, not kept; no certificate to check again"})
                row["exact"] = False
                continue
            row["recheck"] = {"done": True, "certificate_sha256": C.sha256(cert), "time_limit_s": RECHECK_TIMEOUT}
            for name, cmd in (("cpp", [str(C.ZENO), "check", str(cert)]), ("lean", [str(C.LEAN_CHECK), str(cert)])):
                start = time.perf_counter()
                v = verdict(cmd, RECHECK_TIMEOUT)
                seconds = round(time.perf_counter() - start, 1)
                row["recheck"][name] = {**v, "seconds": seconds}
                # The sweep's measure keeps the sweep's limit: an acceptance that needs more than
                # CHECK_TIMEOUT is `unfinished` there, with the long verdict recorded beside it.
                late = v["outcome"] == "accepted" and seconds > CHECK_TIMEOUT
                row[f"{name}_check"] = "unfinished" if late else v["outcome"]
                row[f"{name}_exit"] = v["exit"]
                row[f"{name}_tail"] = (f"accepted after {seconds} s, beyond the limit of {CHECK_TIMEOUT} s: " if late else "") + v["tail"]
            row["exact"] = bool(row["zeno_exact"] and row["cpp_check"] == "accepted" and row["lean_check"] == "accepted")
    return rows


def closed_form(d, dbar, t: int, p: int) -> tuple[int, int, int]:
    """Phi0 = min_x (d_x + dbar_x), and the bracket ceil((2t - p) Phi0 / p) <= fastest <= (2 ceil(t/p) - 1) Phi0."""
    phi = min(a + b for a, b in zip(d, dbar))
    return phi, -((-(2 * t - p) * phi) // p), (2 * -(-t // p) - 1) * phi


def gap_ratios(js: dict, floor: int) -> list[float]:
    """For each uncertified gap of a non-symmetric record, C_k over the best lower bound that holds for
    these flights on the cost of a plan of makespan below M_{k+1}: lemma R at the gap's level, the cost
    of the next certified gap (its plans include those of this gap), and s c_min. inf when that is 0."""
    out, later = [], floor
    for g in reversed(js["gaps"]):
        if g["certified"]:
            later = max(later, int(g["cost_to_beat"]))
            continue
        lower = max(later, number(g["bounds"]["relaxed"]))
        out.append(float("inf") if lower <= 0 else round(g["cost_to_beat"] / lower, 4))
    return out[::-1]


def run_instance(family: str, n: int, p: int, t: int, index: int, keep: bool) -> dict:
    row = {"family": family, "n": n, "p": p, "t": t, "index": index, "association": ASSOCIATIONS[index % len(ASSOCIATIONS)]}
    drawn = pool.draw_one(cell_spec(family, n, p, t), index, str(zeno_wrapper()), DRAW_TIMEOUT)
    inst = drawn.instance
    text = inst.data_file()
    phi, low, high = closed_form(inst.d, inst.dbar, t, p)
    row.update(seed=drawn.seed, sha=hashlib.sha256(text.encode()).hexdigest()[:16], attempts=drawn.parameters["attempts"],
               phi0=phi, closed_lower=low, closed_upper=high)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        data, stats, cert = tmp / "instance.dat", tmp / "stats.json", tmp / "front.cert"
        data.write_text(text)
        args = pool.zeno_args(inst, str(data))
        cmd = [str(C.ZENO), *args, "--threads", "1", "--refine-seconds", str(REFINE_SECONDS), "--stats-json", str(stats),
               "--certificate", str(cert)]
        start = time.perf_counter()
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=ZENO_TIMEOUT)
        except subprocess.TimeoutExpired:
            return dict(row, status="timeout", error=f"zeno ran more than {ZENO_TIMEOUT} s")
        row["seconds"] = round(time.perf_counter() - start, 4)
        if r.returncode not in (0, 1) or not stats.exists():
            return dict(row, status="error", error=f"zeno exit {r.returncode}: {r.stderr.strip()[-300:]}")
        js = json.loads(stats.read_text())
        front = [[q["cost"], q["makespan"]] for q in js["front"]]  # by increasing makespan
        fastest = js["fastest"]
        gaps = js["gaps"]
        row.update(
            status="ok", points=len(front), fastest=front[0][1], zeno_exact=bool(js["certified"]),
            fastest_certified=bool(fastest["certified"]), fastest_kind=fastest["kind"], fastest_lower=fastest["lower_bound"],
            gaps=len(gaps), gaps_open=len(js["uncertified_gaps"]),
            kinds=dict(Counter(g["kind"] for g in gaps if g["certified"])),
            open_kinds=dict(Counter(g["kind"] for g in gaps if not g["certified"])),
            crossed_pairs=js["flights"].get("crossed_pairs", 0), solver_seconds=round(sum(js["seconds"].values()), 4))
        if not js["instance"]["symmetric"]:
            ps = js.get("price_search") or {}
            work = fastest["work_bound"]
            row.update(
                work_bound=work["bound"], hub_work_bound=work["hub_bound"],
                price_out_of_time=ps.get("out_of_time", 0), price_skipped=ps.get("gaps_skipped", 0) + bool(ps.get("fastest_skipped")),
                open_incomplete=sum(g.get("open_reason") == "incomplete" for g in gaps),
                open_unscheduled=sum(g.get("open_reason") == "unscheduled" for g in gaps),
                bracket_seconds=round(js["seconds"]["exact"], 4))
            row["cost_ratios"] = gap_ratios(js, (2 * t - p) * min(inst.c))
        open_gaps = js["uncertified_gaps"]
        if open_gaps:  # are they the first gaps (the fast end), and where on average (0 fast end, 1 cheap end)
            row["open_at_fast_end"] = open_gaps == list(range(len(open_gaps)))
            row["open_position"] = round(sum((k + 0.5) / len(gaps) for k in open_gaps) / len(open_gaps), 4)
        row["time_limited"] = bool(row.get("price_out_of_time")) or bool(
            row.get("open_incomplete") and row.get("bracket_seconds", 0) >= 0.95 * REFINE_SECONDS)
        # The certificate: written exactly when the run succeeds, then both checkers.
        written = r.returncode == 0 and cert.exists() and cert.stat().st_size > 0
        row["certificate"] = written
        if written:
            head = cert.read_text().splitlines()
            row["assume"] = next((ln.split()[1:] for ln in head if ln.startswith("assume")), [])
            check_certificate(row, cert)
        else:
            row["exact"] = False
        if p == 1:  # Corollary 5.18: with one plane the front of all plans is the front without hand-over
            nh = subprocess.run([str(C.ZENO), *args, "--threads", "1", "--no-handover"], capture_output=True, text=True,
                                timeout=ZENO_TIMEOUT)
            row["one_plane_theorem"] = nh.returncode == 0 and "the front without hand-over is exact" in nh.stderr
            row["one_plane_equal"] = nh.returncode == 0 and C.parse_front(nh.stdout) == sorted(map(tuple, front))
        if keep:  # what the truth sample needs
            row.update(front=front, gap_certified=[bool(g["certified"]) for g in gaps])
    return row


def run_cell(task: tuple[str, int, int, int, int, bool]) -> list[dict]:
    family, n, p, t, count, keep = task
    rows = []
    for index in range(count):
        try:
            rows.append(run_instance(family, n, p, t, index, keep))
        except Exception as e:  # never dropped: the instance is reported as failed
            rows.append({"family": family, "n": n, "p": p, "t": t, "index": index, "status": "error",
                         "error": f"{type(e).__name__}: {e}"[:400]})
    return rows


# --- the truth on a sample: the flow model of all plans (CP-SAT) ----------------------------------


def least_cost(fp, d, db, c, D, t, p, M):
    """The least cost of a plan of makespan at most M with the central flights D (flowplan.py, CP-SAT,
    one thread), None if there is no plan, "unresolved" at the time limit. The plan is re-simulated."""
    try:
        r = fp._solve_cpsat(d, db, c, D, t, p, M, FLOW_SECONDS, workers=CPSAT_WORKERS)
    except RuntimeError:
        return "unresolved"
    if r is None:
        return None
    cost, routes, journeys = r
    sim_cost, sim_makespan = fp.simulate(d, db, c, D, t, p, routes, journeys)
    if sim_cost != cost or sim_makespan > M:
        raise RuntimeError(f"the simulator gives ({sim_cost}, {sim_makespan}) for a plan of cost {cost} within {M}")
    return cost


def plan_exists(fp, d, db, D, t, p, M):
    """Whether a plan of makespan at most M exists: the model of flowplan._solve_cpsat without its
    objective, as E13 does. None at the time limit. The plan found is re-simulated."""
    from ortools.sat.python import cp_model

    n, arcs, out_arcs, in_arcs, nodes = fp._structure(d, db, D, t, p, M)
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
        return False
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    zero = [0] * n
    _, routes, journeys = fp._finish(n, arcs, [solver.Value(v) for v in y], [solver.Value(v) for v in z], zero, t, p, M)
    _, makespan = fp.simulate(d, db, zero, D, t, p, routes, journeys)
    if makespan > M:
        raise RuntimeError(f"the simulator gives makespan {makespan} for a plan within {M}")
    return True


def fastest_of_all_plans(fp, d, db, D, t, p, lower: int, upper: int):
    """The least makespan of a plan, given a plan within `upper`: bisection down to the work bound
    `lower`, after testing `lower - 1`, where a plan would contradict the work bound (returned as
    ("below", lower - 1)). None when a model does not finish."""
    below = plan_exists(fp, d, db, D, t, p, lower - 1) if lower >= 2 else False
    if below is None:
        return None
    if below:
        return "below", lower - 1
    lo, hi = lower - 1, upper  # no plan within lo, a plan within hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        found = plan_exists(fp, d, db, D, t, p, mid)
        if found is None:
            return None
        lo, hi = (lo, mid) if found else (mid, hi)
    return "fastest", hi


def truth_instance(job: dict) -> dict:
    """Every gap and the fastest point of one instance against the flow model.

    For gap k the least cost of a plan of makespan at most M_{k+1} - 1 must be C_k if the gap is
    certified, and is at most C_k anyway (zeno's own plan). Below C_k: a plan that zeno does not have
    (`plan`); then the same model without central flights says whether hub flights alone give it.
    Equal: only the bound is missing (`bound`). For the fastest point, a plan of makespan at most
    M_1 - 1 must not exist if it is certified; if one exists, the fastest makespan of all plans is
    found by bisection down to the work bound."""
    sys.path.insert(0, str(C.CHECKS))
    import flowplan as fp  # read-only research program; only its CP-SAT model and its simulator are used

    started = time.time()
    out = {k: job[k] for k in ("family", "n", "p", "t", "index", "group", "sha", "closed_lower", "closed_upper")}
    try:
        inst = pool.draw_one(cell_spec(job["family"], job["n"], job["p"], job["t"]), job["index"], str(zeno_wrapper()),
                             DRAW_TIMEOUT).instance
        if hashlib.sha256(inst.data_file().encode()).hexdigest()[:16] != job["sha"]:
            raise RuntimeError("the instance drawn again differs from the sweep's")
        d, db, c, t, p = list(inst.d), list(inst.dbar), list(inst.c), inst.t, inst.p
        D = [list(row) for row in inst.central]
        none = [[0] * len(d) for _ in d]  # no central flight
        front = job["front"]
        items, contradictions = [], []

        def hub_only(M, target):
            r = least_cost(fp, d, db, c, none, t, p, M)
            return "unresolved" if r == "unresolved" else bool(r is not None and (target is None or r < target))

        M1 = front[0][1]
        r = least_cost(fp, d, db, c, D, t, p, M1 - 1)
        item = {"item": "fastest", "level": M1 - 1, "certified": job["fastest_certified"],
                "truth": r, "side": "unresolved" if r == "unresolved" else "bound" if r is None else "plan"}
        if item["side"] == "plan":
            item["hub_only"] = hub_only(M1 - 1, None)
            if job["fastest_certified"]:
                contradictions.append(f"fastest point {M1} certified, but a plan of makespan at most {M1 - 1} costs {r}")
            found = fastest_of_all_plans(fp, d, db, D, t, p, job["closed_lower"], M1 - 1)
            if found is not None and found[0] == "below":
                contradictions.append(f"a plan of makespan at most {found[1]}, below the work bound {job['closed_lower']}")
            item["true_fastest"] = found[1] if found is not None and found[0] == "fastest" else None
        elif item["side"] == "bound":
            item["true_fastest"] = M1
        items.append(item)
        for k, ((cost, _), (_, nxt)) in enumerate(zip(front, front[1:])):
            r = least_cost(fp, d, db, c, D, t, p, nxt - 1)
            item = {"item": k, "level": nxt - 1, "cost": cost, "certified": job["gap_certified"][k], "truth": r}
            if r == "unresolved":
                item["side"] = "unresolved"
            elif r is None or r > cost:
                item["side"] = "model"
                contradictions.append(f"gap {k}: the flow model finds no plan of cost {cost} within {nxt - 1} (least: {r}), "
                                      "but zeno has one")
            elif r < cost:
                item["side"] = "plan"
                item["hub_only"] = hub_only(nxt - 1, cost)
                if job["gap_certified"][k]:
                    contradictions.append(f"gap {k} certified at cost {cost}, but a plan of makespan at most {nxt - 1} costs {r}")
            else:
                item["side"] = "bound"
            items.append(item)
        out.update(status="ok", items=items, contradictions=contradictions)
    except Exception as e:
        out.update(status="error", error=f"{type(e).__name__}: {e}"[:400])
    out["seconds"] = round(time.time() - started, 1)
    return out


def rerun_longer(job: dict) -> dict:
    """An instance that ran out of time, with SENSITIVITY_SECONDS instead of REFINE_SECONDS."""
    out = {k: job[k] for k in ("family", "n", "p", "t", "index")}
    try:
        inst = pool.draw_one(cell_spec(job["family"], job["n"], job["p"], job["t"]), job["index"], str(zeno_wrapper()),
                             DRAW_TIMEOUT).instance
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            data, stats = tmp / "instance.dat", tmp / "stats.json"
            data.write_text(inst.data_file())
            start = time.perf_counter()
            r = subprocess.run([str(C.ZENO), *pool.zeno_args(inst, str(data)), "--threads", "1", "--refine-seconds",
                                str(SENSITIVITY_SECONDS), "--stats-json", str(stats)], capture_output=True, text=True,
                               timeout=ZENO_TIMEOUT + SENSITIVITY_SECONDS)
            js = json.loads(stats.read_text())
        out.update(status="ok", seconds=round(time.perf_counter() - start, 2), exact=bool(js["certified"]),
                   gaps=len(js["gaps"]), gaps_open=len(js["uncertified_gaps"]), points=len(js["front"]),
                   price_out_of_time=(js.get("price_search") or {}).get("out_of_time", 0), exit=r.returncode)
    except Exception as e:
        out.update(status="error", error=f"{type(e).__name__}: {e}"[:400])
    return out


# --- aggregation ----------------------------------------------------------------------------------


def share(k: int, n: int) -> dict:
    lo, hi = C.wilson(k, n)
    return {"count": k, "of": n, "share": round(k / n, 4) if n else None, "wilson95": [round(lo, 4), round(hi, 4)]}


def quantiles(xs: list[float]) -> dict:
    """Median, 90% and max; None for an empty list, and for an infinite value (a lower bound of 0)."""
    xs = sorted(xs)
    if not xs:
        return {"median": None, "p90": None, "max": None}
    pick = lambda f: xs[min(len(xs) - 1, int(f * len(xs)))]  # noqa: E731
    finite = lambda v: None if math.isinf(v) else round(v, 4)  # noqa: E731
    return {"median": finite(pick(0.5)), "p90": finite(pick(0.9)), "max": finite(xs[-1])}


def measures(rows: list[dict]) -> dict:
    """The measures of a set of instances (a cell, a family, a margin)."""
    ok = [r for r in rows if r["status"] == "ok"]
    n = len(ok)
    multi = [r for r in ok if r["points"] > 1]
    rest = [r for r in ok if not r["exact"]]
    gapped = [r for r in rest if r["gaps_open"]]
    open_fast = [r for r in ok if not r["fastest_certified"]]
    ratios = [x for r in rest for x in r.get("cost_ratios", [])]
    divides = [r for r in ok if r["t"] % r["p"] == 0]
    out = {
        "instances": n,
        "failed": len(rows) - n,
        "exact": share(n - len(rest), n),
        "zeno_reports_exact": sum(r["zeno_exact"] for r in ok),
        "checker_timeouts": sum(r["certificate"] and "unfinished" in (r["cpp_check"], r["lean_check"]) for r in ok),
        "exact_among_fronts_of_two_points_or_more": share(sum(r["exact"] for r in multi), len(multi)),
        "single_point_fronts": n - len(multi),
        "fastest_certified": share(n - len(open_fast), n),
        "fastest_certified_by": dict(sorted(Counter(r["fastest_kind"] for r in ok if r["fastest_certified"]).items())),
        "gaps": sum(r["gaps"] for r in ok),
        "gaps_certified": sum(r["gaps"] - r["gaps_open"] for r in ok),
        "gaps_certified_by": dict(sorted(sum((Counter(r["kinds"]) for r in ok), Counter()).items())),
        "time_limited": sum(r["time_limited"] for r in ok),
        "not_exact": {
            "instances": len(rest),
            "time_limited": sum(r["time_limited"] for r in rest),
            "with_uncertified_fastest": sum(not r["fastest_certified"] for r in rest),
            "with_only_the_fastest_point_open": sum(not r["gaps_open"] for r in rest),
            "with_uncertified_gaps": len(gapped),
            "uncertified_gaps_are_the_first_ones": sum(r["open_at_fast_end"] for r in gapped),
            "uncertified_gap_position_mean": round(statistics.mean(r["open_position"] for r in gapped), 4) if gapped else None,
            "gaps": sum(r["gaps"] for r in rest),
            "uncertified_gaps": sum(r["gaps_open"] for r in rest),
            "uncertified_gaps_per_instance": quantiles([r["gaps_open"] for r in rest]),
            "uncertified_gaps_by_bracket_kind": dict(sorted(sum((Counter(r["open_kinds"]) for r in rest), Counter()).items())),
            "open_incomplete": sum(r.get("open_incomplete", 0) for r in rest),
            "open_unscheduled": sum(r.get("open_unscheduled", 0) for r in rest),
            "makespan_ratio_at_fast_end": quantiles([r["fastest"] / r["fastest_lower"] for r in open_fast if r["fastest_lower"] > 0]),
            "cost_ratio_in_gaps": quantiles(ratios),
            "gaps_with_lower_bound_zero": sum(math.isinf(x) for x in ratios),
        },
        "closed_form": {
            "fastest_equals_lower_side": share(sum(r["fastest"] == r["closed_lower"] for r in ok), n),
            "fastest_equals_upper_side": share(sum(r["fastest"] == r["closed_upper"] for r in ok), n),
            "fastest_above_upper_side": sum(r["fastest"] > r["closed_upper"] for r in ok),
            "fastest_below_lower_side": sum(r["fastest"] < r["closed_lower"] for r in ok),
            "p_divides_t": {"instances": len(divides),
                            "fastest_equals_lower_side": sum(r["fastest"] == r["closed_lower"] for r in divides),
                            "fastest_certified": sum(r["fastest_certified"] for r in divides)},
        },
        "seconds": {**quantiles([r["seconds"] for r in ok]), "total": round(sum(r["seconds"] for r in ok), 1)},
        "points_median": statistics.median(r["points"] for r in ok) if ok else None,
        "crossed_pairs_median": statistics.median(r["crossed_pairs"] for r in ok) if ok else None,
    }
    one = [r for r in ok if r["p"] == 1]
    if one:
        out["one_plane"] = {"instances": len(one), "front_is_corollary_5_18": sum(r["one_plane_equal"] for r in one),
                            "exact": sum(r["exact"] for r in one)}
    return out


def slim(m: dict) -> dict:
    """What a margin keeps of the measures."""
    return {"instances": m["instances"], "exact": m["exact"], "fastest_certified": m["fastest_certified"],
            "single_point_fronts": m["single_point_fronts"], "time_limited": m["time_limited"],
            "seconds": {k: m["seconds"][k] for k in ("median", "p90", "max")}}


CELL_COLUMNS = (
    "family", "role", "n", "p", "t", "r", "p_divides_t", "planned", "instances", "failed", "filled",
    "exact", "exact_low", "exact_high", "zeno_reports_exact", "checker_timeouts", "single_point_fronts",
    "fronts_of_two_points_or_more", "exact_among_them",
    "fastest_certified", "fastest_low", "fastest_high", "fastest_by_work", "fastest_by_price", "fastest_by_other",
    "gaps", "gaps_certified", "gaps_by_lemma_r", "gaps_by_price", "time_limited",
    "not_exact", "not_exact_time_limited", "not_exact_fastest_open", "not_exact_gaps", "not_exact_uncertified_gaps",
    "not_exact_only_fastest_open", "not_exact_with_uncertified_gaps", "uncertified_gaps_are_the_first_ones",
    "uncertified_gaps_median", "uncertified_gaps_max", "open_incomplete", "open_unscheduled",
    "makespan_ratio_median", "makespan_ratio_max", "cost_ratio_median", "cost_ratio_p90", "cost_ratio_max",
    "gaps_with_lower_bound_zero", "fastest_equals_lower_side", "fastest_equals_upper_side", "fastest_above_upper_side",
    "seconds_median", "seconds_p90", "seconds_max", "seconds_total", "points_median", "crossed_pairs_median",
    "one_plane_front_is_corollary_5_18")


def flat(family: str, n: int, p: int, t: int, m: dict) -> dict:
    """The line of cells.csv of a cell: counts, and the Wilson bounds of the two shares."""
    by, x, cf = m["fastest_certified_by"], m["not_exact"], m["closed_form"]
    two = m["exact_among_fronts_of_two_points_or_more"]
    return {
        "family": family, "role": FAMILIES[family][0], "n": n, "p": p, "t": t, "r": t - p, "p_divides_t": t % p == 0,
        "planned": planned(family, n), "instances": m["instances"], "failed": m["failed"],
        "filled": m["instances"] == planned(family, n),
        "exact": m["exact"]["count"], "exact_low": m["exact"]["wilson95"][0], "exact_high": m["exact"]["wilson95"][1],
        "zeno_reports_exact": m["zeno_reports_exact"], "checker_timeouts": m["checker_timeouts"],
        "single_point_fronts": m["single_point_fronts"], "fronts_of_two_points_or_more": two["of"], "exact_among_them": two["count"],
        "fastest_certified": m["fastest_certified"]["count"], "fastest_low": m["fastest_certified"]["wilson95"][0],
        "fastest_high": m["fastest_certified"]["wilson95"][1], "fastest_by_work": by.get("work", 0),
        "fastest_by_price": by.get("price", 0), "fastest_by_other": sum(v for k, v in by.items() if k not in ("work", "price")),
        "gaps": m["gaps"], "gaps_certified": m["gaps_certified"], "gaps_by_lemma_r": m["gaps_certified_by"].get("relaxed", 0),
        "gaps_by_price": m["gaps_certified_by"].get("price", 0), "time_limited": m["time_limited"],
        "not_exact": x["instances"], "not_exact_time_limited": x["time_limited"],
        "not_exact_fastest_open": x["with_uncertified_fastest"], "not_exact_gaps": x["gaps"],
        "not_exact_uncertified_gaps": x["uncertified_gaps"],
        "not_exact_only_fastest_open": x["with_only_the_fastest_point_open"],
        "not_exact_with_uncertified_gaps": x["with_uncertified_gaps"],
        "uncertified_gaps_are_the_first_ones": x["uncertified_gaps_are_the_first_ones"],
        "uncertified_gaps_median": x["uncertified_gaps_per_instance"]["median"],
        "uncertified_gaps_max": x["uncertified_gaps_per_instance"]["max"],
        "open_incomplete": x["open_incomplete"], "open_unscheduled": x["open_unscheduled"],
        "makespan_ratio_median": x["makespan_ratio_at_fast_end"]["median"], "makespan_ratio_max": x["makespan_ratio_at_fast_end"]["max"],
        "cost_ratio_median": x["cost_ratio_in_gaps"]["median"], "cost_ratio_p90": x["cost_ratio_in_gaps"]["p90"],
        "cost_ratio_max": x["cost_ratio_in_gaps"]["max"], "gaps_with_lower_bound_zero": x["gaps_with_lower_bound_zero"],
        "fastest_equals_lower_side": cf["fastest_equals_lower_side"]["count"],
        "fastest_equals_upper_side": cf["fastest_equals_upper_side"]["count"], "fastest_above_upper_side": cf["fastest_above_upper_side"],
        "seconds_median": m["seconds"]["median"], "seconds_p90": m["seconds"]["p90"], "seconds_max": m["seconds"]["max"],
        "seconds_total": m["seconds"]["total"], "points_median": m["points_median"], "crossed_pairs_median": m["crossed_pairs_median"],
        "one_plane_front_is_corollary_5_18": m.get("one_plane", {}).get("front_is_corollary_5_18"),
    }


def write_csv(path: Path, columns: tuple[str, ...], rows: list[dict]) -> None:
    with open(path, "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(columns)
        for row in rows:
            w.writerow(["" if row.get(c) is None else row[c] for c in columns])


def read_csv(path: Path) -> list[dict]:
    def value(text: str):
        if text == "":
            return None
        if text in ("True", "False"):
            return text == "True"
        for kind in (int, float):
            try:
                return kind(text)
            except ValueError:
                pass
        return text

    with open(path, newline="") as f:
        return [{k: value(v) for k, v in row.items()} for row in csv.DictReader(f)]


def bucket(value: int, edges: tuple[int, ...]) -> str:
    """The class of `value` among [e_0, e_1 - 1], ..., [e_last, inf)."""
    for lo, hi in zip(edges, edges[1:]):
        if lo <= value < hi:
            return str(lo) if hi == lo + 1 else f"{lo}-{hi - 1}"
    return f"{edges[-1]}+"


RATIO_CLASSES = ("1", "between 1 and 2", "2", "between 2 and 3", "3", "4 or more (p divides t)", "above 3 (p does not divide t)")


def ratio_class(r: dict) -> str:
    """The class of t / p among RATIO_CLASSES; an integer class means that p divides t."""
    t, p = r["t"], r["p"]
    if t % p == 0:
        return str(t // p) if t <= 3 * p else RATIO_CLASSES[5]
    return f"between {t // p} and {t // p + 1}" if t < 3 * p else RATIO_CLASSES[6]


MARGINS = {
    "n": lambda r: r["n"],
    "p": lambda r: r["p"],
    "r": lambda r: r["t"] - r["p"],
    "p_divides_t": lambda r: "yes" if r["t"] % r["p"] == 0 else "no",
    "t_over_p": ratio_class,
    "association": lambda r: r["association"],
    "crossed_pairs": lambda r: bucket(r["crossed_pairs"], (0, 1, 2, 3, 5, 9, 17, 33)),
    "front_points": lambda r: bucket(r["points"], (1, 2, 3, 5, 9, 17, 33)),
}


def leading(key) -> int:
    """The leading integer of a margin's key (0 if none), to sort the keys."""
    digits = ""
    for ch in str(key):
        if not ch.isdigit():
            break
        digits += ch
    return int(digits) if digits else 0


def margins(rows: list[dict], names=tuple(MARGINS)) -> dict:
    out = {}
    ok = [r for r in rows if r["status"] == "ok"]
    for name in names:
        groups: dict = {}
        for r in ok:
            groups.setdefault(MARGINS[name](r), []).append(r)
        order = [k for k in RATIO_CLASSES if k in groups] if name == "t_over_p" else sorted(groups, key=lambda k: (leading(k), str(k)))
        out[name] = {str(k): slim(measures(groups[k])) for k in order}
    if names == tuple(MARGINS):
        # Crossed pairs grow with n: within each n, the instances below the family's median number against the others.
        out["crossed_pairs_within_n"] = {}
        for n in sorted({r["n"] for r in ok}):
            rs = [r for r in ok if r["n"] == n]
            median = statistics.median(r["crossed_pairs"] for r in rs)
            for label, part in ((f"n = {n}, below the median", [r for r in rs if r["crossed_pairs"] < median]),
                                (f"n = {n}, at or above the median", [r for r in rs if r["crossed_pairs"] >= median])):
                if part:
                    out["crossed_pairs_within_n"][label] = slim(measures(part))
    return out


def coverage(cells: dict, family: str) -> dict:
    """The map of a family as counts: for each p, lines n and columns t (None: the cell was not run)."""
    out = {}
    for p in PS:
        ts = passengers(p)
        ns = [n for n in NS if n in ONLY_NS]
        grid = lambda key: [[cells[(family, n, p, t)][key] if (family, n, p, t) in cells else None for t in ts] for n in ns]  # noqa: E731
        out[str(p)] = {"n": ns, "t": ts, "instances": grid("instances"), "exact": grid("exact"),
                       "fastest_certified": grid("fastest_certified"), "time_limited": grid("time_limited")}
    return out


def instance_verdict(r: dict) -> str:
    """`plan` if the flow model has a plan that zeno's points do not dominate at an uncertified gap or
    below an uncertified fastest point; `bound` if every such level has zeno's value, so that its points
    are the front of all plans; `unresolved` otherwise."""
    open_items = [i for i in r["items"] if not i["certified"]]
    if any(i["side"] == "plan" for i in open_items):
        return "plan"
    if any(i["side"] != "bound" for i in open_items):
        return "unresolved"
    return "bound"


def truth_counts(rs: list[dict]) -> dict:
    done = [r for r in rs if r["status"] == "ok"]
    unc = [r for r in done if r["group"] == "uncertified"]
    verdicts = Counter(instance_verdict(r) for r in unc)
    items = [i for r in done for i in r["items"]]
    open_items = [i for r in unc for i in r["items"] if not i["certified"]]
    plan_items = [i for i in open_items if i["side"] == "plan"]
    fast_open = [(r, i) for r in unc for i in r["items"] if i["item"] == "fastest" and not i["certified"]]
    return {
        "sampled": len(rs), "failed": len(rs) - len(done),
        "uncertified_instances": len(unc), "bound_missing_only": verdicts["bound"], "plan_missing": verdicts["plan"],
        "unresolved_instances": verdicts["unresolved"],
        "plan_missing_at_the_fastest_point": sum(any(i["item"] == "fastest" and i["side"] == "plan" and not i["certified"]
                                                     for i in r["items"]) for r in unc),
        "plan_missing_in_a_gap": sum(any(i["item"] != "fastest" and i["side"] == "plan" and not i["certified"]
                                         for i in r["items"]) for r in unc),
        "fastest_open": len(fast_open),
        "fastest_open_no_faster_plan": sum(i["side"] == "bound" for _, i in fast_open),
        "fastest_open_faster_plan": sum(i["side"] == "plan" for _, i in fast_open),
        "fastest_open_faster_plan_reaches_the_work_bound": sum(i["side"] == "plan" and i.get("true_fastest") == r["closed_lower"]
                                                               for r, i in fast_open),
        "fastest_open_true_fastest_unresolved": sum(i["side"] == "plan" and i.get("true_fastest") is None for _, i in fast_open),
        "uncertified_items": len(open_items), "uncertified_items_bound": sum(i["side"] == "bound" for i in open_items),
        "uncertified_items_plan": len(plan_items),
        "uncertified_items_plan_with_hub_flights_only": sum(i.get("hub_only") is True for i in plan_items),
        "uncertified_items_unresolved": sum(i["side"] == "unresolved" for i in open_items),
        "certified_instances": sum(r["group"] == "certified" for r in done),
        "certified_items_checked": sum(bool(i["certified"]) and i["side"] != "unresolved" for i in items),
        "certified_items_unresolved": sum(bool(i["certified"]) and i["side"] == "unresolved" for i in items),
        "models": len(items), "contradictions": sum(len(r["contradictions"]) for r in done),
    }


def truth_summary(results: list[dict]) -> dict:
    def with_shares(c):
        return {**c, "bound_missing_only": share(c["bound_missing_only"], c["uncertified_instances"]),
                "plan_missing": share(c["plan_missing"], c["uncertified_instances"])}

    out = {"all": with_shares(truth_counts(results)), "by_family": {}, "cells": []}
    for family in CROSSED:
        rs = [r for r in results if r["family"] == family]
        out["by_family"][family] = with_shares(truth_counts(rs))
        for key in sorted({(r["n"], r["p"], r["t"]) for r in rs}):
            out["cells"].append({"family": family, "n": key[0], "p": key[1], "t": key[2],
                                 **truth_counts([r for r in rs if (r["n"], r["p"], r["t"]) == key])})
    return out


TRUTH_COLUMNS = ("family", "n", "p", "t", "index", "group", "item", "level", "certified", "cost", "least_cost", "side", "hub_only",
                 "closed_lower", "closed_upper", "true_fastest")


def truth_lines(results: list[dict]) -> list[dict]:
    """truth.csv: one line per level solved. `item` is `fastest` or the gap's index; `least_cost` is empty
    when no plan exists within the level; `side` is bound, plan, model or unresolved; on the line of the
    fastest point, the closed-form bracket and the fastest makespan of all plans when it was computed."""
    return [{**{k: r[k] for k in ("family", "n", "p", "t", "index", "group")}, "item": i["item"], "level": i["level"],
             "certified": i["certified"], "cost": i.get("cost"), "least_cost": i["truth"], "side": i["side"],
             "hub_only": i.get("hub_only"), "closed_lower": r["closed_lower"] if i["item"] == "fastest" else None,
             "closed_upper": r["closed_upper"] if i["item"] == "fastest" else None, "true_fastest": i.get("true_fastest")}
            for r in results if r["status"] == "ok" for i in r["items"]]


# --- the tables (markdown), from summary.json and cells.csv ---------------------------------------


def pct(k: int, n: int) -> str:
    if not n:
        return "none"
    lo, hi = C.wilson(k, n)
    return f"{100 * k / n:.0f}% [{100 * lo:.0f}, {100 * hi:.0f}]"


def pcts(s: dict) -> str:
    return pct(s["count"], s["of"])


def fmt(x, digits=2) -> str:
    return "inf" if x is None else f"{x:.{digits}f}"


def cell_text(cell: dict | None, key: str) -> str:
    if cell is None:
        return ""
    if not cell["instances"]:
        return f"not filled (0 of {cell['planned']})"
    text = pct(cell[key], cell["instances"])
    if cell["instances"] != 100:
        text += f" of {cell['instances']}"
    if not cell["filled"]:
        text += f" (not filled: {cell['planned']} planned)"
    return text


def grid_tables(cells: dict, family: str, key: str) -> list[str]:
    out = []
    for p in PS:
        ts = passengers(p)
        mark = lambda t: f"t = {t} (r = {t - p}" + (", p divides t)" if t % p == 0 else ")")  # noqa: E731
        out += [f"p = {p}:", "", "| n | " + " | ".join(mark(t) for t in ts) + " |", "|---|" + "---|" * len(ts)]
        for n in NS:
            if any((family, n, p, t) in cells for t in ts):
                out.append(f"| {n} | " + " | ".join(cell_text(cells.get((family, n, p, t)), key) for t in ts) + " |")
        out.append("")
    return out


def pooled_tables(cell_rows: list[dict]) -> list[str]:
    """The crossed families pooled over t, from the counts of cells.csv: by n, and by n and p."""
    def total(family, key, **where):
        return sum(c[key] for c in cell_rows if c["family"] == family and all(c[k] == v for k, v in where.items()))

    ns = [n for n in NS if any(c["n"] == n and c["instances"] for c in cell_rows)]
    out = ["### The crossed families by n (pooled over p and t)", "",
           "| Family | n | Instances | Whole front exact | Fronts of two points or more | Exact among them | Fastest point certified | "
           "Ran out of time |", "|---|---|---|---|---|---|---|---|"]
    for family in CROSSED:
        for n in ns:
            k = lambda key: total(family, key, n=n)  # noqa: E731
            out.append(f"| `{family}` | {n} | {k('instances')} | {pct(k('exact'), k('instances'))} | "
                       f"{k('fronts_of_two_points_or_more')} | {pct(k('exact_among_them'), k('fronts_of_two_points_or_more'))} | "
                       f"{pct(k('fastest_certified'), k('instances'))} | {k('time_limited')} |")
    out.append("")
    for family in CROSSED:
        out += [f"### `{family}`: whole front exact, by n and p (pooled over t)", "",
                "| n | " + " | ".join(f"p = {p}" for p in PS) + " |", "|---|" + "---|" * len(PS)]
        for n in ns:
            out.append(f"| {n} | " + " | ".join(pct(total(family, "exact", n=n, p=p), total(family, "instances", n=n, p=p))
                                                for p in PS) + " |")
        out.append("")
    return out


def margin_table(metrics: dict, name: str, title: str) -> list[str]:
    keys = []
    for family in CROSSED:
        keys += [k for k in metrics["margins"][family][name] if k not in keys]
    if name == "t_over_p":
        keys = [k for k in RATIO_CLASSES if k in keys]
    elif name == "crossed_pairs_within_n":
        keys.sort(key=lambda k: (int(k.split(",")[0][4:]), "below" not in k))
    else:
        keys.sort(key=lambda k: (leading(k), k))
    out = [f"| {title} | " + " | ".join(f"`{f}`: whole front | fastest point | instances" for f in CROSSED) + " |",
           "|---|" + "---|---|---|" * len(CROSSED)]
    for k in keys:
        line = []
        for family in CROSSED:
            m = metrics["margins"][family][name].get(k)
            line += ["", "", "0"] if m is None else [pcts(m["exact"]), pcts(m["fastest_certified"]), str(m["instances"])]
        out.append(f"| {k} | " + " | ".join(line) + " |")
    return out + [""]


def render(summary: dict, cell_rows: list[dict]) -> str:
    m = summary["metrics"]
    fam = m["by_family"]
    cells = {(c["family"], c["n"], c["p"], c["t"]): c for c in cell_rows}
    out = [f"Generated by `run.py` from `summary.json` and `cells.csv` in `experiments/results/{NAME}/` (commit "
           f"`{m['commit'][:7]}`, the instances solved at `{m.get('sweep_rows_from_commit', m['commit'])[:7]}`); never typed by hand. A share reads: percent [95% Wilson interval]. The cells of the crossed "
           "families hold 100 instances unless they say otherwise.", ""]
    out += ["### By family", "",
            "| Family | Role | Instances | Whole front exact | Fastest point certified | Fronts of one point | "
            "Exact among fronts of two points or more | Ran out of time |", "|---|---|---|---|---|---|---|---|"]
    for family, v in FAMILIES.items():
        f = fam[family]
        out.append(f"| `{family}` | {v[0]}, {v[1]} | {f['instances']} | {pcts(f['exact'])} | {pcts(f['fastest_certified'])} | "
                   f"{f['single_point_fronts']} | {pcts(f['exact_among_fronts_of_two_points_or_more'])} | {f['time_limited']} |")
    out.append("")
    out += pooled_tables(cell_rows)
    for family in CROSSED:
        out += [f"### `{family}`: share of instances whose whole front is exact", ""] + grid_tables(cells, family, "exact")
    for family in CROSSED:
        out += [f"### `{family}`: share of instances whose fastest point is certified", ""]
        out += grid_tables(cells, family, "fastest_certified")
    low = [c for c in cell_rows if c["role"] != "crossed" and c["instances"] and c["exact"] < c["instances"]]
    out += ["### Controls: the cells below 100%", ""]
    if not low:
        out += ["None: every front of the aligned and symmetric families is exact.", ""]
    else:
        out += ["| Family | n | p | t | Exact | Instances | Ran out of time | Checker unfinished | Open gaps: balanced program not "
                "finished | Open gaps: no schedule found |", "|---|---|---|---|---|---|---|---|---|---|"]
        out += [f"| `{c['family']}` | {c['n']} | {c['p']} | {c['t']} | {c['exact']} | {c['instances']} | "
                f"{c['not_exact_time_limited']} | {c['checker_timeouts']} | {c['open_incomplete']} | {c['open_unscheduled']} |"
                for c in low]
        out.append("")
    out += ["### The fastest point: which bound, and the closed-form bracket", "",
            "| Family | Certified | by `work` | by `price` | by the bracket's bound | by `closed` (symmetric) | Fastest = lower side "
            "| Fastest = upper side | Above the upper side | p divides t: instances | of which fastest = lower side | of which "
            "certified |", "|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for family in FAMILIES:
        f = fam[family]
        by, cf = f["fastest_certified_by"], f["closed_form"]
        other = sum(v for k, v in by.items() if k not in ("work", "price", "closed"))
        out.append(f"| `{family}` | {pcts(f['fastest_certified'])} | {by.get('work', 0)} | {by.get('price', 0)} | {other} | "
                   f"{by.get('closed', 0)} | {pcts(cf['fastest_equals_lower_side'])} | {pcts(cf['fastest_equals_upper_side'])} | "
                   f"{cf['fastest_above_upper_side']} | {cf['p_divides_t']['instances']} | "
                   f"{cf['p_divides_t']['fastest_equals_lower_side']} | {cf['p_divides_t']['fastest_certified']} |")
    out.append("")
    out += ["### The gaps: which bound", "",
            "| Family | Gaps | Certified | by lemma R (`relaxed`) | by `price` | by the other bounds | Uncertified, by the bound of "
            "the bracket that closed them without holding for these flights |", "|---|---|---|---|---|---|---|"]
    for family in FAMILIES:
        f = fam[family]
        by = f["gaps_certified_by"]
        other = sum(v for k, v in by.items() if k not in ("relaxed", "price"))
        kinds = ", ".join(f"{k} {v}" for k, v in f["not_exact"]["uncertified_gaps_by_bracket_kind"].items()) or "none"
        out.append(f"| `{family}` | {f['gaps']} | {pct(f['gaps_certified'], f['gaps'])} | {by.get('relaxed', 0)} | "
                   f"{by.get('price', 0)} | {other} | {kinds} |")
    out.append("")
    out += ["### The fronts that are not exact", "",
            "| Family | Instances | Ran out of time | Fastest point open | Only the fastest point open | With uncertified gaps | "
            "of which they are the first gaps of the front | Gaps | Uncertified gaps | per instance: median, 90%, max | "
            "Makespan ratio at the fast end: median, max | Cost ratio in the gaps: median, 90%, max | Gaps with lower bound 0 |",
            "|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for family in FAMILIES:
        x = fam[family]["not_exact"]
        u, mk, cr = x["uncertified_gaps_per_instance"], x["makespan_ratio_at_fast_end"], x["cost_ratio_in_gaps"]
        if not x["instances"]:
            out.append(f"| `{family}` | 0 | | | | | | | | | | | |")
            continue
        out.append(f"| `{family}` | {x['instances']} | {x['time_limited']} | {x['with_uncertified_fastest']} | "
                   f"{x['with_only_the_fastest_point_open']} | {x['with_uncertified_gaps']} | "
                   f"{x['uncertified_gaps_are_the_first_ones']} | {x['gaps']} | "
                   f"{x['uncertified_gaps']} | {u['median']}, {u['p90']}, {u['max']} | "
                   + (f"{fmt(mk['median'])}, {fmt(mk['max'])}" if x["with_uncertified_fastest"] else "none") + " | "
                   + (f"{fmt(cr['median'])}, {fmt(cr['p90'])}, {fmt(cr['max'])}" if x["uncertified_gaps"] else "none")
                   + f" | {x['gaps_with_lower_bound_zero']} |")
    out.append("")
    out += ["### What drives the coverage (crossed families, margins over the grid)", ""]
    for name, title in (("n", "n"), ("p", "p"), ("r", "r = t - p"), ("p_divides_t", "p divides t"), ("t_over_p", "t / p"),
                        ("association", "cost association"), ("crossed_pairs", "crossed pairs"),
                        ("crossed_pairs_within_n", "crossed pairs, within n"), ("front_points", "points of the front")):
        out += margin_table(m, name, title)
    out += ["### One plane (p = 1): Corollary 5.18 gives the front", "",
            "| Family | Instances | zeno's points are the front of Corollary 5.18 | zeno certifies the front |", "|---|---|---|---|"]
    out += [f"| `{family}` | {o['instances']} | {o['front_is_corollary_5_18']} | {pct(o['exact'], o['instances'])} |"
            for family in FAMILIES if (o := fam[family].get("one_plane"))]
    out.append("")
    t = m["truth"]
    out += ["### The truth on a sample (flow model of all plans, CP-SAT)", "",
            "| Family | n | p | t | Instances that are not exact | Only the bound is missing | A plan is missing | at the fastest "
            "point | in a gap | Unresolved | Exact instances | Certified bounds checked | Contradictions |",
            "|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for c in t["cells"]:
        out.append(f"| `{c['family']}` | {c['n']} | {c['p']} | {c['t']} | {c['uncertified_instances']} | "
                   f"{c['bound_missing_only']} | {c['plan_missing']} | {c['plan_missing_at_the_fastest_point']} | "
                   f"{c['plan_missing_in_a_gap']} | {c['unresolved_instances']} | {c['certified_instances']} | "
                   f"{c['certified_items_checked']} | {c['contradictions']} |")
    for family in (*CROSSED, "all"):
        c = t["all"] if family == "all" else t["by_family"][family]
        name = "**both families**" if family == "all" else f"**`{family}`**"
        out.append(f"| {name} | | | | {c['uncertified_instances']} | {pcts(c['bound_missing_only'])} | {pcts(c['plan_missing'])} | "
                   f"{c['plan_missing_at_the_fastest_point']} | {c['plan_missing_in_a_gap']} | {c['unresolved_instances']} | "
                   f"{c['certified_instances']} | {c['certified_items_checked']} | {c['contradictions']} |")
    out.append("")
    out += ["### The sample: uncertified fastest points", "",
            "| Family | Uncertified fastest points | No faster plan (the bound is missing) | A faster plan exists (zeno's plan is "
            "missing) | of which the fastest plan takes the work bound | Fastest of all plans unresolved |",
            "|---|---|---|---|---|---|"]
    for family in (*CROSSED, "all"):
        c = t["all"] if family == "all" else t["by_family"][family]
        name = "**both families**" if family == "all" else f"`{family}`"
        out.append(f"| {name} | {c['fastest_open']} | {c['fastest_open_no_faster_plan']} | {c['fastest_open_faster_plan']} | "
                   f"{c['fastest_open_faster_plan_reaches_the_work_bound']} | {c['fastest_open_true_fastest_unresolved']} |")
    out.append("")
    s = m["time_limit"]
    out += ["### The time limit", "",
            f"| Family | Not exact and out of time at {REFINE_SECONDS} s | Run again with {SENSITIVITY_SECONDS} s | Exact then | "
            "Still out of time |", "|---|---|---|---|---|"]
    out += [f"| `{family}` | {v['ran_out_of_time']} | {v['run_again']} | {v['exact_then']} | {v['still_out_of_time']} |"
            for family, v in s["by_family"].items()]
    out.append("")
    out += ["### Solver time (wall clock, one thread, shared machine: indicative only)", "",
            "| Family | n | Median (s) | 90% (s) | Max (s) | Ran out of time |", "|---|---|---|---|---|---|"]
    for family in FAMILIES:
        for n, v in sorted(m["margins"][family]["n"].items(), key=lambda kv: int(kv[0])):
            sec = v["seconds"]
            out.append(f"| `{family}` | {n} | {fmt(sec['median'], 3)} | {fmt(sec['p90'], 3)} | {fmt(sec['max'], 2)} | "
                       f"{v['time_limited']} of {v['instances']} |")
    out.append("")
    unfilled = [c for c in cell_rows if not c["filled"]]
    out += ["### Cells not filled", ""]
    if not unfilled:
        out.append("None: every cell has its planned number of instances.")
    else:
        out += ["| Family | n | p | t | Planned | Run | Failed |", "|---|---|---|---|---|---|---|"]
        out += [f"| `{c['family']}` | {c['n']} | {c['p']} | {c['t']} | {c['planned']} | {c['instances']} | {c['failed']} |"
                for c in unfilled]
    return "\n".join(out) + "\n"


BEGIN, END = "<!-- tables: begin (generated by run.py) -->", "<!-- tables: end -->"


def write_tables() -> None:
    """tables.md, and the same text between the markers of README.md, from the results on disk."""
    results = C.RESULTS / NAME
    text = render(json.loads((results / "summary.json").read_text()), read_csv(results / "cells.csv"))
    (results / "tables.md").write_text(text)
    readme = README.read_text()
    if BEGIN in readme and END in readme:
        head, rest = readme.split(BEGIN, 1)
        README.write_text(head + BEGIN + "\n\n" + text + "\n" + END + rest.split(END, 1)[1])


# --- main -----------------------------------------------------------------------------------------


def cache_dir() -> Path:
    """Finished cells are kept per commit, binary and design, so that an interrupted run resumes."""
    design = json.dumps([NS, PS, RS, MULTIPLES, ASSOCIATIONS, {k: list(v) for k, v in FAMILIES.items()}, REFINE_SECONDS,
                         ZENO_TIMEOUT, CHECK_TIMEOUT, FLOW_NS, FLOW_PT, FLOW_SECONDS, SENSITIVITY_SECONDS, CAP], sort_keys=True)
    key = hashlib.sha256("/".join([C._git("rev-parse", "HEAD"), C.sha256(C.ZENO), C.sha256(C.LEAN_CHECK), design]).encode())
    return WORK / key.hexdigest()[:16]


def sweep(cache: Path) -> tuple[dict, list[dict]]:
    """Every cell of every family: the rows by (family, n, p, t), and the cells not started within the
    budget. Order: n <= 8 before n = 12, the crossed families before the controls, then n, p, t."""
    order = sorted(((family, n, p, t) for family in FAMILIES for (n, p, t) in CELLS if n in ONLY_NS),
                   key=lambda k: (k[1] > 8, FAMILIES[k[0]][0] != "crossed", k[1], k[2], k[3]))
    done, tasks, reused = {}, [], 0
    for family, n, p, t in order:
        path = cache / "cells" / family / f"n{n}p{p}t{t}.json"
        old = REUSE / "cells" / family / path.name if REUSE else None
        if path.exists():
            done[(family, n, p, t)] = json.loads(path.read_text())
        elif old is not None and old.exists():
            rows = reuse_rows(json.loads(old.read_text()))
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(rows))
            done[(family, n, p, t)] = rows
            reused += 1
        else:
            keep = family in CROSSED and n in FLOW_NS and (p, t) in FLOW_PT[family]
            tasks.append((family, n, p, t, planned(family, n), keep))
    print(f"sweep: {len(done)} cells from the cache ({reused} of them from {REUSE}), {len(tasks)} to run on {WORKERS} processes",
          flush=True)
    started = time.time()
    deadline = started + 3600 * BUDGET_HOURS
    skipped, queue, pending = [], list(tasks), {}
    with ProcessPoolExecutor(max_workers=WORKERS) as ex:
        while queue or pending:
            while queue and len(pending) < WORKERS:
                task = queue.pop(0)
                if time.time() >= deadline:
                    skipped.append({"family": task[0], "n": task[1], "p": task[2], "t": task[3], "planned": task[4]})
                else:
                    pending[ex.submit(run_cell, task)] = task
            if not pending:
                break
            finished = next(as_completed(pending))
            task = pending.pop(finished)
            rows = finished.result()
            path = cache / "cells" / task[0] / f"n{task[1]}p{task[2]}t{task[3]}.json"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(rows))
            done[task[:4]] = rows
            count = len(tasks) - len(queue) - len(pending) - len(skipped)
            if count % 20 == 0 or not (queue or pending):
                print(f"  {count} / {len(tasks)} cells, {time.time() - started:.0f} s", flush=True)
    return done, skipped


def cached_map(cache: Path, name: str, fn, jobs: list[dict]) -> list[dict]:
    """fn over the jobs on the process pool, each result kept in the cache."""
    out, todo = [None] * len(jobs), []
    for k, job in enumerate(jobs):
        path = cache / name / f"{job['family']}-n{job['n']}p{job['p']}t{job['t']}-{job['index']}.json"
        old = REUSE / name / path.name if REUSE else None
        if not path.exists() and old is not None and old.exists():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(old.read_text())
        if path.exists():
            out[k] = json.loads(path.read_text())
        else:
            todo.append((k, job, path))
    print(f"{name}: {len(jobs) - len(todo)} from the cache, {len(todo)} to run", flush=True)
    started = time.time()
    with ProcessPoolExecutor(max_workers=WORKERS) as ex:
        futures = {ex.submit(fn, job): (k, path) for k, job, path in todo}
        for count, f in enumerate(as_completed(futures), 1):
            k, path = futures[f]
            out[k] = f.result()
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(out[k]))
            if count % 25 == 0 or count == len(todo):
                print(f"  {name}: {count} / {len(todo)}, {time.time() - started:.0f} s", flush=True)
    return out


def main() -> int:
    if "--tables" in sys.argv:
        write_tables()
        return 0
    C.require_zeno()
    C.require_lean()
    clean = C._git("status", "--porcelain") == ""
    load_start = os.getloadavg()
    cache = cache_dir()
    cache.mkdir(parents=True, exist_ok=True)
    zeno_wrapper()
    done, skipped = sweep(cache)
    sweep_seconds = time.time() - C._STARTED

    rows_of = lambda family: [r for key, rows in done.items() if key[0] == family for r in rows]  # noqa: E731
    every = [r for rows in done.values() for r in rows]
    (cache / "instances.jsonl").write_text("".join(json.dumps({k: v for k, v in r.items() if k not in ("front", "gap_certified")})
                                                    + "\n" for r in every))
    cell_rows = [flat(family, n, p, t, measures(done.get((family, n, p, t), [])))
                 for family in FAMILIES for (n, p, t) in CELLS if n in ONLY_NS]
    cells = {(c["family"], c["n"], c["p"], c["t"]): c for c in cell_rows}
    by_family = {family: measures(rows_of(family)) for family in FAMILIES}

    # The truth sample: per crossed family and small cell, instances that are not exact and exact ones.
    jobs = []
    for family in CROSSED:
        for n in FLOW_NS:
            for p, t in FLOW_PT[family]:
                rows = [r for r in done.get((family, n, p, t), []) if r["status"] == "ok"]
                rng = random.Random(f"{SEED}/{family}/{n}/{p}/{t}/truth")
                for group, pick, size in (("uncertified", [r for r in rows if not r["exact"]], FLOW_UNCERTIFIED),
                                          ("certified", [r for r in rows if r["exact"]], FLOW_CERTIFIED)):
                    for r in sorted(rng.sample(pick, min(size, len(pick))), key=lambda r: r["index"]):
                        jobs.append({k: r[k] for k in ("family", "n", "p", "t", "index", "sha", "front", "gap_certified",
                                                       "fastest_certified", "closed_lower", "closed_upper")}
                                    | {"group": group})
    truth = cached_map(cache, "truth", truth_instance, jobs)
    truth_failed = [r for r in truth if r["status"] != "ok"]
    contradictions = [{k: r[k] for k in ("family", "n", "p", "t", "index", "contradictions")} for r in truth
                      if r["status"] == "ok" and r["contradictions"]]

    # The time limit: instances that are not exact and ran out of time, with more time.
    again_rows, limited_count = [], {}
    for family in CROSSED:
        limited = [r for r in rows_of(family) if r["status"] == "ok" and r["time_limited"] and not r["exact"]]
        limited_count[family] = len(limited)
        rng = random.Random(f"{SEED}/{family}/time")
        again_rows += sorted(rng.sample(limited, min(SENSITIVITY_SAMPLE, len(limited))),
                             key=lambda r: (r["n"], r["p"], r["t"], r["index"]))
    again = cached_map(cache, "longer", rerun_longer, [{k: r[k] for k in ("family", "n", "p", "t", "index")} for r in again_rows])
    time_limit = {"by_family": {}, "instances": again}
    for family in CROSSED:
        rs = [r for r in again if r["family"] == family and r["status"] == "ok"]
        time_limit["by_family"][family] = {
            "ran_out_of_time": limited_count[family], "run_again": len(rs),
            "exact_then": sum(r["exact"] for r in rs), "still_out_of_time": sum(bool(r["price_out_of_time"]) for r in rs),
            "failed": sum(r["family"] == family and r["status"] != "ok" for r in again)}

    # The criteria.
    ok = [r for r in every if r["status"] == "ok"]
    failed = [r for r in every if r["status"] != "ok"]
    rejected = [r for r in ok if r["certificate"] and "rejected" in (r["cpp_check"], r["lean_check"])]
    check_timeouts = [r for r in ok if r["certificate"] and "unfinished" in (r["cpp_check"], r["lean_check"])]
    rechecked = [r for r in ok if "first_run" in r]
    detail = lambda rs: [{k: r.get(k) for k in ("family", "n", "p", "t", "index", "seed", "cpp_check", "cpp_exit", "cpp_tail",  # noqa: E731
                                                "lean_check", "lean_exit", "lean_tail", "first_run", "recheck")} for r in rs]
    mismatched = [r for r in ok if r["certificate"] != r["zeno_exact"]]
    below_work = [r for r in ok if r["fastest"] < r["closed_lower"] or r.get("hub_work_bound", r["closed_lower"]) != r["closed_lower"]]
    one_plane = [r for r in ok if r["p"] == 1]
    one_plane_wrong = [r for r in one_plane if r["zeno_exact"] and not r["one_plane_equal"]]
    one_plane_unproved = [r for r in one_plane if not r["one_plane_theorem"]]
    symmetric_open = [r for r in ok if FAMILIES[r["family"]][0] == "symmetric" and not r["zeno_exact"]]
    brief = lambda rs: [{k: r.get(k) for k in ("family", "n", "p", "t", "index", "seed", "status", "error", "cpp_check",  # noqa: E731
                                               "lean_check", "zeno_exact", "certificate", "fastest", "closed_lower")}
                        for r in rs[:20]]
    passed = (not contradictions and not rejected and not mismatched and not below_work and not one_plane_wrong
              and not one_plane_unproved and not symmetric_open and not truth_failed)

    results = C.RESULTS / NAME
    results.mkdir(parents=True, exist_ok=True)
    write_csv(results / "cells.csv", CELL_COLUMNS, cell_rows)
    write_csv(results / "truth.csv", TRUTH_COLUMNS, truth_lines(truth))
    crossed = measures([r for family in CROSSED for r in rows_of(family)])
    summary_truth = truth_summary(truth)
    metrics = {
        "commit": C._git("rev-parse", "HEAD"),
        "sweep_rows_from_commit": REUSE_COMMIT or C._git("rev-parse", "HEAD"),
        "instances": len(every), "resolved": len(ok), "failed": len(failed),
        "cells_planned": len(cell_rows), "cells_filled": sum(c["filled"] for c in cell_rows),
        "cells_not_filled": [{k: c[k] for k in ("family", "n", "p", "t", "planned", "instances", "failed")}
                             for c in cell_rows if not c["filled"]],
        "cells_not_started": skipped,
        "by_family": by_family,
        "crossed": crossed,
        "coverage": {family: coverage(cells, family) for family in FAMILIES},
        "margins": {family: margins(rows_of(family), tuple(MARGINS) if family in CROSSED else ("n",)) for family in FAMILIES},
        "truth": {**summary_truth, "failed": [{k: r.get(k) for k in ("family", "n", "p", "t", "index", "error")}
                                              for r in truth_failed],
                  "seconds": {**quantiles([r["seconds"] for r in truth]), "total": round(sum(r["seconds"] for r in truth), 1)}},
        "time_limit": time_limit,
        "contradictions": contradictions,
        "certificates": {"written": sum(r["certificate"] for r in ok),
                         "accepted_by_zeno_check": sum(r.get("cpp_check") == "accepted" for r in ok),
                         "accepted_by_lean_zeno_check": sum(r.get("lean_check") == "accepted" for r in ok),
                         "rejected": brief(rejected), "checker_timeouts": len(check_timeouts),
                         "checker_unfinished": len(check_timeouts), "checker_unfinished_list": detail(check_timeouts),
                         "rejected_detail": detail(rejected), "checked_again": detail(rechecked),
                         "checker_timeout_list": brief(check_timeouts),
                         "written_without_exact_verdict_or_the_reverse": brief(mismatched),
                         "assumptions": dict(sorted(Counter(" ".join(r["assume"]) for r in ok if r["certificate"]).items()))},
        "fastest_below_work_bound": brief(below_work),
        "one_plane": {"instances": len(one_plane), "front_is_corollary_5_18": sum(r["one_plane_equal"] for r in one_plane),
                      "certified_but_different": brief(one_plane_wrong), "theorem_not_reported": brief(one_plane_unproved)},
        "symmetric_not_exact": brief(symmetric_open),
        "failed_list": brief(failed),
        "sweep_seconds": round(sweep_seconds, 1),
        "files": {"cells": "cells.csv", "truth": "truth.csv", "tables": "tables.md"},
    }
    ta = summary_truth["all"]
    result = C.Result(
        name=NAME, claim=CLAIM, seed=SEED, passed=passed,
        criterion="no bound that zeno counts as certified is contradicted by the flow model of all plans on the sample "
                  "(flowplan.py, CP-SAT) or, for one plane, by the front of Corollary 5.18; no checker rejects a certificate "
                  "zeno wrote; zeno writes a certificate exactly when it reports the front exact; no fastest point is below "
                  "the work bound; every symmetric front is exact; no model of the sample fails. The coverage is a "
                  "measurement, not a criterion",
        metrics=metrics,
        sizes={
            "grid": f"n in {list(NS)}, p in {list(PS)}, t = p + r for r in {list(RS)} and t in 2p, 3p: {len(CELLS)} cells",
            "families": {f: {"role": v[0], "durations": v[1], "instances_per_cell": v[2], "pool_spec": v[3]}
                         for f, v in FAMILIES.items()},
            "draws": "bench/tools/pool.py draw_one, spec seed 10000 n + 100 p + t, draws 0..N-1, n, t and p fixed; costs "
                     "uniform in the spec's range, associations anti, independent, correlated in turn (draw i mod 3)",
            "limits": {"refine_seconds": REFINE_SECONDS, "threads": 1, "zeno_timeout_s": ZENO_TIMEOUT,
                       "checker_timeout_s": CHECK_TIMEOUT, "sweep_budget_hours": BUDGET_HOURS, "processes": WORKERS},
            "truth": {"n": list(FLOW_NS), "p_t": {f: [list(q) for q in v] for f, v in FLOW_PT.items()},
                      "not_exact_per_cell": FLOW_UNCERTIFIED, "exact_per_cell": FLOW_CERTIFIED,
                      "reference": f"flow model of flowplan.py with the instance's central flights, every gap and the "
                                   f"fastest point, CP-SAT on {CPSAT_WORKERS} thread, {FLOW_SECONDS} s per model, plans "
                                   "re-simulated by flowplan.simulate"},
            "time_limit": f"up to {SENSITIVITY_SAMPLE} instances per crossed family that are not exact and ran out of time, "
                          f"run again with --refine-seconds {SENSITIVITY_SECONDS}",
            "overrides": {"ZS_E15_INSTANCES": CAP, "ZS_E15_NS": list(ONLY_NS) if ONLY_NS != NS else None},
        },
        tests=["prop-work-bound", "prop-price-bound", "thm-checker-v2-work", "thm-checker-v2-price"],
        hypothesis="On instances with a crossed pair of cities whose central flights violate (A1-NS), zeno certifies a "
                   "front only with lemma R, the work bound and the price bound. The share of fronts it certifies depends "
                   "on n, p and t; what it certifies is true.",
        explanation=f"{len(ok)} instances; {metrics['cells_filled']} of {len(cell_rows)} cells filled. Crossed families: "
                    f"whole front exact on {crossed['exact']['count']} of {crossed['exact']['of']} ({pcts(crossed['exact'])}), "
                    f"fastest point certified on {crossed['fastest_certified']['count']} ({pcts(crossed['fastest_certified'])}); "
                    f"{crossed['time_limited']} ran out of time. Sample against the flow model: {ta['uncertified_instances']} "
                    f"instances that are not exact, {ta['bound_missing_only']['count']} with only the bound missing, "
                    f"{ta['plan_missing']['count']} with a plan missing, {ta['unresolved_instances']} unresolved; "
                    f"{ta['certified_items_checked']} certified bounds checked, {ta['contradictions']} contradictions. "
                    "Timings on a shared machine: indicative only.",
        binaries=[C.ZENO, C.LEAN_CHECK],
    )
    result.write()
    manifest_path = results / "manifest.json"
    manifest = json.loads(manifest_path.read_text())
    manifest.update(tree_clean_at_start=clean, load_average_start=[round(v, 1) for v in load_start],
                    load_average_end=[round(v, 1) for v in os.getloadavg()], processes=WORKERS,
                    limits={"refine_seconds": REFINE_SECONDS, "zeno_threads": 1, "zeno_timeout_s": ZENO_TIMEOUT,
                            "checker_timeout_s": CHECK_TIMEOUT, "flow_model_seconds": FLOW_SECONDS, "cpsat_workers": CPSAT_WORKERS,
                            "sensitivity_seconds": SENSITIVITY_SECONDS, "sweep_budget_hours": BUDGET_HOURS},
                    pool_tool={"path": "bench/tools/pool.py", "sha256": C.sha256(C.BENCH / "tools" / "pool.py"),
                               "version": pool.VERSION},
                    cache=str(cache.relative_to(C.REPO)),
                    reused_cache={"path": str(REUSE.relative_to(C.REPO)), "commit": REUSE_COMMIT} if REUSE else None,
                    recheck_seconds=RECHECK_TIMEOUT)
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    write_tables()
    print(f"[{'PASS' if passed else 'FAIL'}] {NAME}: {result.explanation}")
    for name, items in (("CONTRADICTIONS", contradictions), ("rejected certificates", brief(rejected)),
                        ("certificate without exact verdict or the reverse", brief(mismatched)),
                        ("below the work bound", brief(below_work)),
                        ("one plane, certified but not the front", brief(one_plane_wrong)),
                        ("one plane, theorem not reported", brief(one_plane_unproved)),
                        ("symmetric not exact", brief(symmetric_open)), ("failed instances", brief(failed)),
                        ("failed truth models", truth_failed), ("cells not started", skipped)):
        if items:
            print(f"  {name}: {len(items)}; first: {items[0]}")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
