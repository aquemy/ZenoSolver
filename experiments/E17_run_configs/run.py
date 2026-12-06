"""E17, run configurations: the fronts of t = p + 1 before and after zeno flies central flights.

E15 measured that in its cells with t = p + 1 zeno's plans are the weak side: its points were plans
without central flight, and on the flow-model sample a better plan with central flights existed
for most of the fronts that were not exact. zeno now also builds the run configurations of
doc/theory/guarantees.md (Definition 7.5) when t = p + 1, with two planes or more and a central
table that violates (A1-NS): plans that may fly between central cities, each checked by simulation.
They add achieved points and no bound. The certificate of a front whose plans fly such flights
lists them (a block `central`; Theorem 8.12 of the theory note).

E17 runs E15's cells with t = p + 1 and p >= 2 again, with E15's own code (its families, seeds,
limits, `run_instance` and `truth_instance`, imported; E15's and E16's committed results are not
touched), on the two crossed families and the two aligned controls whose tables violate (A1-NS):

* *before*: the same binary with `--switches run-configs=off`: the points of the plans without
  central flight, as in E15;
* *after*: the default command.

The *after* arm was first run on the solver that built the plans and wrote no certificate for a
front with a central flight (commit 9c42615); its counts are kept as PREVIOUS. This run replaces
it with the solver that writes those certificates, and says what became of the fronts that were
exact without one.

For every instance of the *after* arm, a second run with `--plans --stats-json` gives the plans,
which a simulator written here re-checks (central flights included, against the instance's table),
and which points are run configurations. The return-route value B of Theorem 7.2 of guarantees.md
(the bottleneck over the return routes, in its closed form under (T)) is computed here from the
instance, as a number: zeno does not use it, and nothing is certified by it.

Mutants: on the certificates with a `central` block of the first draws of every cell, E8's
mutations and six for the block (a central leg lengthened, an entry removed, changed, below what
the listed assumption allows, listed twice, a passenger put on a leg of another plane).

The truth on a sample: E15's flow model (`truth_instance`, CP-SAT with the instance's central
flights) on E15's flow cells with t = p + 1 and p >= 2, on more instances than E15 took (TRUTH), for
the fronts of both arms.

Pass: no front of the *after* arm is worse than that of the *before* arm (every point of the
before arm is weakly dominated by a point of the after arm), and none that was certified stops
being so; zeno writes a certificate exactly when it reports the front exact (E15's rule), and both
checkers accept every certificate; every plan of the after arm is accepted by the simulator
written here with its point; no plan was dropped by zeno's own simulator; the aligned controls
keep their fronts; no checker accepts a mutant that must be rejected; the flow model contradicts
no certified gap or fastest point of either arm; no instance fails. The shares are measurements.

`ZS_EXPERIMENT_WORKERS` sets the processes (4 by default). `ZS_E15_INSTANCES` and `ZS_E15_NS` cap
the instances per cell and restrict n, as for E15 (a quick run).
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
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
os.environ.setdefault("ZS_EXPERIMENT_WORKERS", "4")
import common as C  # noqa: E402


def load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


E15 = load("e15_run", C.EXPERIMENTS / "E15_coverage" / "run.py")  # the cells, the draws, run_instance, truth_instance
E8 = load("e8_run", C.EXPERIMENTS / "E8_certificates" / "run.py")  # the certificate reader and the mutations
pool = E15.pool

NAME, CLAIM, SEED = "E17_run_configs", "exp-e17-run-configs", 0
WORK = C.REPO / "build" / "experiments" / NAME
WORKERS = int(os.environ["ZS_EXPERIMENT_WORKERS"])
ZENO = C.ZENO  # the binary; C.ZENO is replaced by a wrapper in the workers of the `before` arm

CONTROLS = ("asymmetric-beyond-goal", "ns-aligned")  # aligned, tables that violate (A1-NS): Theorem 5.12 gives the front
FAMILIES = (*E15.CROSSED, *CONTROLS)
CELLS = [(n, p, t) for (n, p, t) in E15.CELLS if t == p + 1 and p >= 2 and n in E15.ONLY_NS]
ARMS = ("before", "after")
# The truth sample: instances per cell, the first draws. E15 took 15. The random tables have durations
# up to 9 and their models are small; the map's durations are three times longer.
TRUTH = {"ns-crossed": 100, "asymmetric-between-hubs": 30}
E15_CELLS = C.RESULTS / "E15_coverage" / "cells.csv"
MUTANT_BASES_PER_CELL = 3  # crossed families: the first certificates with a central block of every cell
# The after arm on the solver that wrote no certificate for a front with a central flight (this
# experiment at commit 9c42615, results/E17_run_configs/summary.json there): fronts certified exact,
# and fronts exact by the bounds with or without certificate, of 2,800 per family.
PREVIOUS = {"commit": "9c42615",
            "asymmetric-between-hubs": {"certified_exact": 506, "exact_by_the_bounds": 951},
            "ns-crossed": {"certified_exact": 1133, "exact_by_the_bounds": 1663}}


def before_wrapper() -> Path:
    """zeno without the run configurations: the plans without central flight, as in E15."""
    path = WORK / "zeno-no-run-configs"
    text = (f'#!/bin/sh\ncase "$1" in generate|check|pddl) exec "{ZENO}" "$@";; '
            f'*) exec "{ZENO}" "$@" --switches run-configs=off;; esac\n')
    if not path.exists() or path.read_text() != text:
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_suffix(f".{os.getpid()}")
        tmp.write_text(text)
        tmp.chmod(0o755)
        tmp.replace(path)
    return path


def cache_dir() -> Path:
    design = json.dumps([CELLS, FAMILIES, {k: list(v) for k, v in E15.FAMILIES.items()}, E15.REFINE_SECONDS, E15.ZENO_TIMEOUT,
                         E15.CHECK_TIMEOUT, E15.CAP, TRUTH, MUTANT_BASES_PER_CELL, 3], sort_keys=True)
    key = hashlib.sha256("/".join([C.sha256(ZENO), C.sha256(C.LEAN_CHECK), design]).encode())
    return WORK / key.hexdigest()[:16]


# --- the return-route value B (Theorem 7.2 of guarantees.md), as a number --------------------------


def return_bound(d, db, D) -> int:
    """The least, over the return routes C_G -> y_1 -> ... -> y_k -> C_I through distinct cities, of the
    largest weight of their flights: Phi0 + 2 dbar_y out of C_G, d_y + d_c(y, x) + dbar_x between two
    cities, 2 d_y + Phi0 into C_I, with Phi0 = min_x (d_x + dbar_x). A bottleneck shortest path."""
    n = len(d)
    phi = min(a + b for a, b in zip(d, db))
    reach = [phi + 2 * db[y] for y in range(n)]  # the least largest weight of a route from C_G to y
    done = [False] * n
    for _ in range(n):
        y = min((v for v in range(n) if not done[v]), key=lambda v: reach[v])
        done[y] = True
        for x in range(n):
            if not done[x]:
                reach[x] = min(reach[x], max(reach[y], d[y] + D[y][x] + db[x]))
    return min(max(reach[y], 2 * d[y] + phi) for y in range(n))


# --- a simulator for plans with central flights (written here; shares no code with zeno) ------------


def simulate(inst, routes) -> tuple[int, int]:
    """(cost, makespan) of a plan of `zeno --plans`, or PlanError. As common.simulate, with one more kind
    of leg: a flight between two different central cities, which lasts what the instance's table says.
    Durations are at least 1 in E15's families, so a journey is ordered by its times."""
    n, G = inst.n, inst.n + 1
    if len(routes) != inst.p:
        raise C.PlanError(f"{len(routes)} routes for {inst.p} planes")
    cost = makespan = 0
    journeys: dict[int, list] = {}
    for k, legs in enumerate(routes):
        where, clock = 0, 0
        if not legs:
            raise C.PlanError(f"plane {k + 1} has no leg")
        for leg in legs:
            a, b = leg.frm, leg.to
            if a != where or leg.dep < clock:
                raise C.PlanError(f"plane {k + 1}: leg {a}->{b} at {leg.dep} does not follow ({where}, {clock})")
            if a == b or {a, b} == {0, G} or not (0 <= a <= G and 0 <= b <= G):
                raise C.PlanError(f"plane {k + 1}: no flight {a}->{b}")
            if 0 in (a, b):
                duration = inst.d[max(a, b) - 1]
            elif G in (a, b):
                duration = inst.dbar[min(a, b) - 1]
            else:
                duration = inst.central[a - 1][b - 1]
            if leg.arr - leg.dep != duration:
                raise C.PlanError(f"plane {k + 1}: leg {a}->{b} lasts {leg.arr - leg.dep}, not {duration}")
            if 1 <= b <= n:
                cost += inst.c[b - 1]
            if leg.pax:
                journeys.setdefault(leg.pax, []).append(leg)
            where, clock = b, leg.arr
        if where != G:
            raise C.PlanError(f"plane {k + 1} ends in {where}")
        makespan = max(makespan, clock)
    if sorted(journeys) != list(range(1, inst.t + 1)):
        raise C.PlanError(f"passengers carried: {sorted(journeys)}")
    for pax, legs in journeys.items():
        where, clock = 0, 0
        for leg in sorted(legs, key=lambda leg: (leg.dep, leg.arr)):
            if leg.frm != where or leg.dep < clock:
                raise C.PlanError(f"passenger {pax}: broken journey at {leg.frm}->{leg.to}[{leg.dep},{leg.arr}]")
            where, clock = leg.to, leg.arr
        if where != G:
            raise C.PlanError(f"passenger {pax} ends in {where}")
    return cost, makespan


# --- one cell in one arm (in a worker) ---------------------------------------------------------------


def extras(arm: str, row: dict) -> None:
    """B for both arms; for the after arm, the plans of a second run, re-simulated, and its run configurations."""
    inst = pool.draw_one(E15.cell_spec(row["family"], row["n"], row["p"], row["t"]), row["index"], str(E15.zeno_wrapper()),
                         E15.DRAW_TIMEOUT).instance
    if hashlib.sha256(inst.data_file().encode()).hexdigest()[:16] != row["sha"]:
        raise RuntimeError("the instance drawn again differs from the sweep's")
    row["return_bound"] = return_bound(inst.d, inst.dbar, inst.central)
    row["cheapest_floor"] = (2 * inst.t - inst.p) * min(inst.c)
    if arm != "after":
        return
    with tempfile.TemporaryDirectory() as tmp:
        data, stats = Path(tmp) / "instance.dat", Path(tmp) / "stats.json"
        data.write_text(inst.data_file())
        r = subprocess.run([str(ZENO), *pool.zeno_args(inst, str(data)), "--threads", "1", "--refine-seconds", str(E15.REFINE_SECONDS),
                            "--plans", "--stats-json", str(stats)], capture_output=True, text=True, timeout=E15.ZENO_TIMEOUT)
        if r.returncode != 0:
            raise RuntimeError(f"zeno --plans exit {r.returncode}: {r.stderr.strip()[-300:]}")
        js = json.loads(stats.read_text())
    front = [(q["cost"], q["makespan"]) for q in js["front"]]
    runs = js["run_configurations"]
    row.update(second_run_same=front == [tuple(q) for q in row["front"]], run_applied=runs["applied"], run_complete=runs["complete"],
               run_route_cities=runs["route_cities"], run_rejected=runs["rejected"], run_timetables=runs["timetables"],
               run_points=len(runs["points"]), central_points=len(runs["central_points"]),
               second_exact=bool(js["certified"]))
    plans = C.parse_plans(r.stdout, inst.n)
    bad = []
    for point in front:
        try:
            got = simulate(inst, plans[point])
            if got != point:
                bad.append(f"{point}: simulated {got}")
        except (C.PlanError, KeyError) as e:
            bad.append(f"{point}: {type(e).__name__}: {e}")
    row["plans_checked"], row["plans_bad"] = len(front), bad[:3]
    central = sum(any(1 <= leg.frm <= inst.n and 1 <= leg.to <= inst.n for legs in plans.get(point, []) for leg in legs) for point in front)
    row["central_plans"] = central


def run_cell(task) -> list[dict]:
    """One cell in one arm, by E15's run_instance."""
    arm, family, n, p, t, count = task
    C.ZENO = before_wrapper() if arm == "before" else ZENO
    rows = E15.run_cell((family, n, p, t, count, True))
    for row in rows:
        if row["status"] == "ok":
            try:
                extras(arm, row)
            except Exception as e:
                row.update(status="error", error=f"{type(e).__name__}: {e}"[:400])
    return rows


def sweep(cache: Path) -> dict:
    tasks, done = [], {}
    for arm in ARMS:
        for family in FAMILIES:
            for n, p, t in CELLS:
                path = cache / arm / family / f"n{n}p{p}t{t}.json"
                if path.exists():
                    done[(arm, family, n, p, t)] = json.loads(path.read_text())
                else:
                    tasks.append((arm, family, n, p, t, E15.planned(family, n)))
    print(f"sweep: {len(done)} cells from the cache, {len(tasks)} to run on {WORKERS} processes", flush=True)
    started = time.time()
    with ProcessPoolExecutor(max_workers=WORKERS) as ex:
        futures = {ex.submit(run_cell, task): task for task in tasks}
        for count, f in enumerate(as_completed(futures), 1):
            task = futures[f]
            rows = f.result()
            path = cache / task[0] / task[1] / f"n{task[2]}p{task[3]}t{task[4]}.json"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(rows))
            done[task[:5]] = rows
            if count % 20 == 0 or count == len(tasks):
                print(f"  {count} / {len(tasks)} cells, {time.time() - started:.0f} s", flush=True)
    return done


# --- mutants of the certificates that list central flights -------------------------------------------


def central_block(cert) -> tuple[int, list[tuple[int, int, int]]]:
    """(index of the line `central k`, its entries)."""
    i = cert.index("central")
    k = int(cert.lines[i].split()[1])
    return i, [tuple(map(int, cert.lines[i + 1 + e].split())) for e in range(k)]


def central_legs(cert) -> list[int]:
    n = int(cert.lines[cert.index("instance")].split()[1])
    return [i for i in cert.leg_lines() if all(1 <= int(x) <= n for x in cert.lines[i].split()[:2])]


def set_entries(cert, entries):
    m = cert.copy()
    i, old = central_block(m)
    del m.lines[i:i + 1 + len(old)]
    if entries:
        m.lines[i:i] = [f"central {len(entries)}", *[f"{a} {b} {d}" for a, b, d in entries]]
    return m


def leg_longer(cert, rng):
    m = cert.copy()
    i = rng.choice(central_legs(cert))
    a, b, dep, arr, pax = map(int, m.lines[i].split())
    m.lines[i] = f"{a} {b} {dep} {arr + 1} {pax}"
    return m, True


def entry_removed(cert, rng):
    _, entries = central_block(cert)
    k = rng.randrange(len(entries))
    return set_entries(cert, entries[:k] + entries[k + 1:]), True  # zeno lists only the flights its plans fly


def entry_changed(cert, rng):
    _, entries = central_block(cert)
    k = rng.randrange(len(entries))
    a, b, d = entries[k]
    return set_entries(cert, entries[:k] + [(a, b, d + rng.choice([1, 2]))] + entries[k + 1:]), True


def entry_below(cert, rng):
    """An entry below what (T) allows, in a certificate that lists T or T+AL: no table satisfies both."""
    if not {"T", "T+AL"} & set(cert.assumptions()):
        return None
    d = list(map(int, cert.lines[cert.index("d")].split()[1:]))
    db = list(map(int, cert.lines[cert.index("dbar")].split()[1:]))
    _, entries = central_block(cert)
    low = [(k, max(abs(d[a - 1] - d[b - 1]), abs(db[a - 1] - db[b - 1]))) for k, (a, b, _) in enumerate(entries)]
    low = [(k, v) for k, v in low if v >= 1]
    if not low:
        return None
    k, v = rng.choice(low)
    a, b, _ = entries[k]
    return set_entries(cert, entries[:k] + [(a, b, v - 1)] + entries[k + 1:]), True


def entry_twice(cert, rng):
    _, entries = central_block(cert)
    return set_entries(cert, entries + [rng.choice(entries)]), True


def passenger_two_planes(cert, rng):
    """A leg that carries a passenger gets a passenger that another plane of the same plan carries: the
    first one's journey is broken, and the second one would be on two planes."""
    choices = []
    for s, e in cert.plan_blocks():
        planes, k = [], -1
        for i in range(s + 1, e):
            if cert.lines[i].startswith("plane"):
                k += 1
                planes.append([])
            else:
                planes[k].append(i)
        carried = [{int(cert.lines[i].split()[4]) for i in legs} - {0} for legs in planes]
        for k, legs in enumerate(planes):
            others = set().union(*[c for j, c in enumerate(carried) if j != k]) - carried[k]
            choices += [(i, q) for i in legs if cert.lines[i].split()[4] != "0" for q in sorted(others)]
    if not choices:
        return None
    i, q = rng.choice(choices)
    m = cert.copy()
    m.lines[i] = " ".join(m.lines[i].split()[:4] + [str(q)])
    return m, True


MUTATIONS = {**{k: v for k, v in E8.MUTATIONS.items() if k in ("drop-point", "lower-cost", "lower-makespan", "weaken-gap")},
             "central-leg-longer": leg_longer, "central-entry-removed": entry_removed, "central-entry-changed": entry_changed,
             "central-entry-below-T": entry_below, "central-entry-twice": entry_twice, "passenger-two-planes": passenger_two_planes}


def certificate_of(job) -> dict:
    """The certificate of the default command for one drawn instance, with both verdicts."""
    family, n, p, t, index = job
    inst = pool.draw_one(E15.cell_spec(family, n, p, t), index, str(E15.zeno_wrapper()), E15.DRAW_TIMEOUT).instance
    origin = f"{family}/n{n}p{p}t{t}/{index}"
    with tempfile.TemporaryDirectory() as tmp:
        data, cert = Path(tmp) / "instance.dat", Path(tmp) / "front.cert"
        data.write_text(inst.data_file())
        r = subprocess.run([str(ZENO), *pool.zeno_args(inst, str(data)), "--threads", "1", "--refine-seconds", str(E15.REFINE_SECONDS),
                            "--certificate", str(cert)], capture_output=True, text=True, timeout=E15.ZENO_TIMEOUT)
        if r.returncode != 0 or not cert.exists():
            return {"origin": origin, "text": None}
        return {"origin": origin, "text": cert.read_text(), **E8.verdicts(cert)}


def mutate(job):
    origin, text, mutation, seed = job
    made = MUTATIONS[mutation](E8.Cert(text), random.Random(seed))
    if made is None:
        return origin, mutation, None, None
    mutant, must_reject = made
    return origin, mutation, must_reject, E8.check_text(mutant.text())


def truth_job(job: dict) -> dict:
    """E15's truth_instance on the front of one arm; the arm is kept in the result."""
    out = E15.truth_instance(job)
    out["arm"] = job["arm"]
    return out


# --- measures ----------------------------------------------------------------------------------------


def weakly_dominated(point, front) -> bool:
    return any(c <= point[0] and m <= point[1] for c, m in front)


def state(r: dict) -> str:
    """Where a front stands with today's bounds."""
    if r.get("exact"):
        return "certified"  # a certificate, accepted by both checkers
    if r["zeno_exact"]:
        return "exact_no_certificate"  # reported exact, no accepted certificate: a problem since certificates list central flights
    if r["gaps_open"] == 0:
        return "bracket_fastest_only"  # every gap certified, the fastest point not
    if r["fastest_certified"]:
        return "bracket_gaps_only"
    return "bracket_both"


STATES = ("certified", "exact_no_certificate", "bracket_fastest_only", "bracket_gaps_only", "bracket_both")


def arm_measures(rows: list[dict]) -> dict:
    ok = [r for r in rows if r["status"] == "ok"]
    n = len(rows)
    seconds = sorted(r["seconds"] for r in ok)
    open_fast = [r for r in ok if not r["fastest_certified"]]
    width = [r["fastest"] - r["fastest_lower"] for r in ok]  # 0 when the fastest point is certified
    return {
        "instances": n, "failed": n - len(ok),
        "certified_exact": E15.share(sum(bool(r.get("exact")) for r in ok), n),
        "zeno_reports_exact": E15.share(sum(bool(r["zeno_exact"]) for r in ok), n),
        "fastest_certified": E15.share(sum(bool(r["fastest_certified"]) for r in ok), n),
        "fastest_kinds": dict(Counter(r["fastest_kind"] for r in ok)),
        "states": {s: sum(state(r) == s for r in ok) for s in STATES},
        "fast_end_width": {"mean": round(statistics.fmean(width), 4) if width else None,
                           "mean_when_open": round(statistics.fmean(r["fastest"] - r["fastest_lower"] for r in open_fast), 4) if open_fast else None,
                           "ratio_when_open": E15.quantiles([r["fastest"] / r["fastest_lower"] for r in open_fast if r["fastest_lower"] > 0])},
        "fastest_is_return_bound": E15.share(sum(r["fastest"] == r["return_bound"] for r in ok), n),
        "fastest_is_work_bound": E15.share(sum(r["fastest"] == r["work_bound"] for r in ok), n),
        "fastest_below_return_bound": sum(r["fastest"] < r["return_bound"] for r in ok),
        "return_bound_above_work_bound": E15.share(sum(r["return_bound"] > r["work_bound"] for r in ok), n),
        "points": sum(r["points"] for r in ok),
        "cheapest_is_floor": sum(r["front"][-1][0] == r["cheapest_floor"] for r in ok),
        "certificates": sum(bool(r["certificate"]) for r in ok),
        "certificates_with_central_flights": sum(bool(r["certificate"]) and r.get("central_plans", 0) > 0 for r in ok),
        "cpp_check": dict(Counter(r["cpp_check"] for r in ok if r["certificate"])),
        "lean_check": dict(Counter(r["lean_check"] for r in ok if r["certificate"])),
        "seconds": {"median": round(statistics.median(seconds), 4) if seconds else None,
                    "p90": round(seconds[min(len(seconds) - 1, int(0.9 * len(seconds)))], 4) if seconds else None,
                    "max": round(seconds[-1], 4) if seconds else None, "total": round(sum(seconds), 1)}}


def transitions(before: dict, after: dict) -> dict:
    """What the run configurations change, instance by instance (both arms ok)."""
    keys = [k for k in after if k in before and before[k]["status"] == after[k]["status"] == "ok"]
    improved = [k for k in keys if after[k]["front"] != before[k]["front"]]
    out = {"instances": len(keys), "improved": E15.share(len(improved), len(keys)),
           "improved_fastest_point": sum(after[k]["fastest"] < before[k]["fastest"] for k in improved),
           "improved_states_after": {s: sum(state(after[k]) == s for k in improved) for s in STATES},
           "improved_states_before": {s: sum(state(before[k]) == s for k in improved) for s in STATES},
           "states": {f"{a} -> {b}": c for (a, b), c in sorted(Counter((state(before[k]), state(after[k])) for k in keys).items())}}
    # The fronts that stay brackets only for lack of a bound at the fast end: every gap certified, the
    # fastest point not. Those whose fastest point is the return-route value B would be closed by
    # Theorem 7.2 as a bound (and those with a plan that flies between central cities would still have
    # no certificate).
    for name, pick in (("improved", improved), ("all", keys)):
        fast = [k for k in pick if state(after[k]) == "bracket_fastest_only"]
        both = [k for k in pick if state(after[k]) == "bracket_both"]
        out[f"{name}_fast_end_only"] = {
            "count": len(fast),
            "fastest_is_return_bound": sum(after[k]["fastest"] == after[k]["return_bound"] for k in fast),
            "of_which_no_central_plan": sum(after[k]["fastest"] == after[k]["return_bound"] and after[k]["central_plans"] == 0 for k in fast),
            "fastest_above_return_bound": sum(after[k]["fastest"] > after[k]["return_bound"] for k in fast)}
        out[f"{name}_fastest_open_and_gaps_open"] = {
            "count": len(both), "fastest_is_return_bound": sum(after[k]["fastest"] == after[k]["return_bound"] for k in both)}
        open_fast = [k for k in pick if not after[k]["fastest_certified"]]
        out[f"{name}_fastest_not_certified"] = {
            "count": len(open_fast), "fastest_is_return_bound": sum(after[k]["fastest"] == after[k]["return_bound"] for k in open_fast)}
    return out


def by(rows_of: dict, family: str, axis: int) -> dict:
    """Both arms by n (axis 2) or p (axis 3) for one family: certified, reported exact, fastest certified, fastest = B."""
    out = {}
    for value in sorted({k[axis] for k in rows_of if k[1] == family}):
        out[str(value)] = {}
        for arm in ARMS:
            rows = [r for k, rs in rows_of.items() if k[0] == arm and k[1] == family and k[axis] == value for r in rs]
            ok = [r for r in rows if r["status"] == "ok"]
            out[str(value)][arm] = {
                "certified_exact": E15.share(sum(bool(r.get("exact")) for r in ok), len(rows)),
                "zeno_reports_exact": E15.share(sum(bool(r["zeno_exact"]) for r in ok), len(rows)),
                "fastest_certified": E15.share(sum(bool(r["fastest_certified"]) for r in ok), len(rows)),
                "fastest_is_return_bound": E15.share(sum(r["fastest"] == r["return_bound"] for r in ok), len(rows)),
                "enumeration_complete": E15.share(sum(bool(r.get("run_complete")) for r in ok), len(rows)) if arm == "after" else None}
    return out


def truth_measures(results: list[dict], rows: dict) -> dict:
    """Per arm: how many fronts of the sample are the front of all plans. A front is that front when no
    plan is faster than its first point, the least cost below every next point is the cost of the point
    before, and its last point costs (2t - p) c_min, the least cost of any plan."""
    out = {}
    for arm in ARMS:
        rs = [r for r in results if r["arm"] == arm]
        ok = [r for r in rs if r["status"] == "ok"]
        verdicts = Counter()
        missed = []
        for r in ok:
            row = rows[(arm, r["family"], r["n"], r["p"], r["t"], r["index"])]
            sides = {i["side"] for i in r["items"]}
            floor = row["front"][-1][0] == row["cheapest_floor"]
            if "unresolved" in sides:
                verdicts["unresolved"] += 1
            elif sides <= {"bound"} and floor:
                verdicts["true_front"] += 1
            else:
                verdicts["plan_missing"] += 1
                missed.append({"family": r["family"], "n": r["n"], "p": r["p"], "t": r["t"], "index": r["index"],
                               "items": [{k: i.get(k) for k in ("item", "level", "cost", "truth", "true_fastest", "hub_only")}
                                         for i in r["items"] if i["side"] != "bound"], "cheapest_is_floor": floor})
        fastest = [i for r in ok for i in r["items"] if i["item"] == "fastest"]
        out[arm] = {"instances": len(rs), "failed": [{k: r.get(k) for k in ("family", "n", "p", "t", "index", "error")} for r in rs if r["status"] != "ok"],
                    "true_front": E15.share(verdicts["true_front"], len(ok)), "plan_missing": verdicts["plan_missing"],
                    "unresolved": verdicts["unresolved"],
                    "fastest_is_true_fastest": E15.share(sum(i["side"] == "bound" for i in fastest), len(fastest)),
                    "items": dict(Counter(i["side"] for r in ok for i in r["items"])),
                    "contradictions": [{k: r[k] for k in ("family", "n", "p", "t", "index")} | {"what": c} for r in ok for c in r["contradictions"]],
                    "missed": missed[:40], "missed_count": len(missed)}
    return out


# --- the tables (results/E17_run_configs/tables.md) ------------------------------------------------------


def pct(x: dict) -> str:
    """A share with its counts. The share is computed from the counts: `share` in summary.json is rounded to 4 digits, and rounding it
    again moves a share such as 44.495% to 44%."""
    return "—" if not x["of"] else f"{100 * x['count'] / x['of']:.1f}% ({x['count']} of {x['of']})"


def render(families: dict, truth: dict, e15: dict, mutants: dict, previous: dict) -> str:
    out = ["# E17: the fronts of t = p + 1 before and after the run configurations", "",
           "Written by `experiments/E17_run_configs/run.py` from its results; the numbers are those of `summary.json`.",
           "*Before*: `--switches run-configs=off`. *After*: the default command. Shares with their counts.", ""]
    rows = (("whole front certified exact (a certificate, both checkers)", "certified_exact"),
            ("front exact by zeno's bounds (certificate or not)", "zeno_reports_exact"),
            ("fastest point certified", "fastest_certified"),
            ("fastest achieved makespan = B (Theorem 7.2, computed here)", "fastest_is_return_bound"),
            ("fastest achieved makespan = W (the work bound)", "fastest_is_work_bound"))
    for family, fam in families.items():
        b, a = fam["before"], fam["after"]
        out += [f"## {family} ({fam['role']}; {a['instances']} instances)", "", "| Measure | Before | After |", "|---|---|---|"]
        out += [f"| {label} | {pct(b[key])} | {pct(a[key])} |" for label, key in rows]
        wb, wa = b["fast_end_width"], a["fast_end_width"]
        out += [f"| width at the fast end, M_1 minus the best lower bound: mean over all fronts | {wb['mean']} | {wa['mean']} |",
                f"| the same over the fronts whose fastest point is not certified | {wb['mean_when_open']} | {wa['mean_when_open']} |",
                f"| M_1 over the best lower bound, those fronts: median, 90%, max | {wb['ratio_when_open']['median']}, "
                f"{wb['ratio_when_open']['p90']}, {wb['ratio_when_open']['max']} | {wa['ratio_when_open']['median']}, "
                f"{wa['ratio_when_open']['p90']}, {wa['ratio_when_open']['max']} |",
                f"| achieved points | {b['points']} | {a['points']} |",
                f"| zeno's wall time: median, 90%, max (s) | {b['seconds']['median']}, {b['seconds']['p90']}, {b['seconds']['max']} | "
                f"{a['seconds']['median']}, {a['seconds']['p90']}, {a['seconds']['max']} |", ""]
        out += ["| Where a front stands | Before | After |", "|---|---|---|"]
        names = {"certified": "certified exact", "exact_no_certificate": "reported exact without certificate",
                 "bracket_fastest_only": "bracket: every gap certified, the fastest point not",
                 "bracket_gaps_only": "bracket: the fastest point certified, some gap not", "bracket_both": "bracket: neither"}
        out += [f"| {names[s]} | {b['states'][s]} | {a['states'][s]} |" for s in STATES]
        tr, rc = fam["transitions"], fam["run_configurations"]
        out += ["", f"Fronts that the run configurations change: {pct(tr['improved'])}; the fastest point is faster on "
                    f"{tr['improved_fastest_point']} of them. After the change they are: "
                    + ", ".join(f"{names[s]}: {tr['improved_states_after'][s]}" for s in STATES) + ".", "",
                f"Fronts with a plan that flies between central cities: {rc['fronts_with_a_central_plan']} "
                f"({rc['central_points']} points; {rc['points']} points are run configurations). Enumeration complete on "
                f"{pct(rc['enumeration_complete'])}. Plans re-simulated: {rc['plans_resimulated']}; dropped by zeno's simulator: "
                f"{rc['rejected_by_zeno']}.", ""]
        for name, title in (("improved", "the fronts that changed"), ("all", "all the fronts")):
            f, g, o = tr[f"{name}_fast_end_only"], tr[f"{name}_fastest_open_and_gaps_open"], tr[f"{name}_fastest_not_certified"]
            out += [f"Of {title}, after: {f['count']} are brackets only for lack of a bound at the fast end (every gap certified); "
                    f"the fastest point is B on {f['fastest_is_return_bound']} of them ({f['of_which_no_central_plan']} with no plan "
                    f"that flies between central cities) and above B on {f['fastest_above_return_bound']}. The fastest point is "
                    f"not certified on {o['count']} in all, and is B on {o['fastest_is_return_bound']} of them "
                    f"({g['fastest_is_return_bound']} of the {g['count']} that also have an uncertified gap).", ""]
        for axis, title in (("by_n", "n"), ("by_p", "p")):
            out += [f"| {title} | certified exact, before | after | exact by the bounds, before | after | fastest certified, before | after | "
                    "fastest = B, before | after | enumeration complete |", "|---|---|---|---|---|---|---|---|---|---|"]
            for value, arms in fam[axis].items():
                cell = lambda arm, key: f"{100 * arms[arm][key]['count'] / arms[arm][key]['of']:.0f}%"  # noqa: E731
                out.append(f"| {value} | " + " | ".join(f"{cell('before', k)} | {cell('after', k)}" for k in
                                                         ("certified_exact", "zeno_reports_exact", "fastest_certified", "fastest_is_return_bound"))
                           + f" | {cell('after', 'enumeration_complete')} |")
            out.append("")
    out += ["## The flow model (the front of all plans, on the sample)", "",
            "| Family | Arm | Fronts | Points are the front of all plans | A plan is missing | Unresolved | Fastest point is the fastest of all plans | Contradictions |",
            "|---|---|---|---|---|---|---|---|"]
    for family, arms in truth.items():
        for arm in ARMS:
            x = arms[arm]
            out.append(f"| {family} | {arm} | {x['instances']} | {pct(x['true_front'])} | {x['plan_missing']} | {x['unresolved']} | "
                       f"{pct(x['fastest_is_true_fastest'])} | {len(x['contradictions'])} |")
    out += ["", "## E15's committed counts on the same cells (crossed families)", "",
            "| Family | Cells | E15: exact | Before arm: exact | E15: fastest certified | Before arm: fastest certified |", "|---|---|---|---|---|---|"]
    out += [f"| {family} | {x['cells']} | {x['e15_exact']} | {x['before_exact']} | {x['e15_fastest_certified']} | {x['before_fastest_certified']} |"
            for family, x in e15.items()]
    out += ["", f"## The after arm on the solver without central certificates (commit {PREVIOUS['commit']}) and now", "",
            "| Family | Certified exact then | Exact by the bounds without certificate then | Certified exact now | "
            "Certificates with central flights now | Exact without certificate now |", "|---|---|---|---|---|---|"]
    out += [f"| {family} | {x['certified_exact_then']} | {x['without_certificate_then']} | {x['certified_exact_now']} | "
            f"{x['certificates_with_central_flights_now']} | {x['exact_without_certificate_now']} |" for family, x in previous.items()]
    out += ["", f"## Mutants of {mutants['bases']} certificates that list central flights ({mutants['bases_from_corpus']} from the corpus)", "",
            "| Mutation | Mutants | Must be rejected | Rejected by zeno check | Rejected by the Lean checker |", "|---|---|---|---|---|"]
    out += [f"| {name} | {x.get('mutants', 0)} | {x.get('must_reject', 0)} | {x.get('cpp_rejected', 0)} | {x.get('lean_rejected', 0)} |"
            for name, x in mutants["by_mutation"].items()]
    out += ["", f"Accepted although they must be rejected: {mutants['unsound_acceptances']}. Verdicts that differ between the two "
                f"checkers: {mutants['checker_disagreements']}."]
    return "\n".join(out) + "\n"


def write_tables() -> None:
    """tables.md from the committed summary.json, without running anything (`run.py --tables`)."""
    m = json.loads((C.RESULTS / NAME / "summary.json").read_text())["metrics"]
    # summary.json sorts its keys: the orders of main() are put back.
    families = {f: dict(m["families"][f], **{axis: dict(sorted(m["families"][f][axis].items(), key=lambda kv: int(kv[0])))
                                             for axis in ("by_n", "by_p")}) for f in FAMILIES}
    in_order = lambda d, keys: {k: d[k] for k in keys if k in d}  # noqa: E731
    mutants = dict(m["mutants"], by_mutation=in_order(m["mutants"]["by_mutation"], MUTATIONS))
    (C.RESULTS / NAME / "tables.md").write_text(render(families, in_order(m["truth"], TRUTH), in_order(m["e15_committed"], E15.CROSSED),
                                                       mutants, in_order(m["previous_after_arm"], E15.CROSSED)))


def main() -> int:
    if "--tables" in sys.argv:
        write_tables()
        return 0
    C.require_zeno()
    C.require_lean()
    cache = cache_dir()
    rows_of = sweep(cache)
    index = {(arm, f, n, p, t, r["index"]): r for (arm, f, n, p, t), rows in rows_of.items() for r in rows}

    families, problems = {}, []
    for family in FAMILIES:
        arms = {arm: [r for (a, f, *_), rows in sorted(rows_of.items()) if a == arm and f == family for r in rows] for arm in ARMS}
        before = {(r["n"], r["p"], r["index"]): r for r in arms["before"]}
        after = {(r["n"], r["p"], r["index"]): r for r in arms["after"]}
        ok_after = [r for r in arms["after"] if r["status"] == "ok"]
        families[family] = {
            "role": "control, aligned" if family in CONTROLS else "crossed",
            **{arm: arm_measures(arms[arm]) for arm in ARMS},
            "transitions": transitions(before, after),
            "by_n": by(rows_of, family, 2), "by_p": by(rows_of, family, 3),
            "run_configurations": {
                "applied": sum(bool(r["run_applied"]) for r in ok_after),
                "enumeration_complete": E15.share(sum(bool(r["run_complete"]) for r in ok_after), len(ok_after)),
                "fronts_with_a_run_point": sum(r["run_points"] > 0 for r in ok_after),
                "fronts_with_a_central_plan": sum(r["central_plans"] > 0 for r in ok_after),
                "points": sum(r["run_points"] for r in ok_after), "central_points": sum(r["central_points"] for r in ok_after),
                "plans_resimulated": sum(r["plans_checked"] for r in ok_after),
                "rejected_by_zeno": sum(r["run_rejected"] for r in ok_after),
                "second_run_differs": sum(not r["second_run_same"] for r in ok_after)}}
        for key, r in after.items():
            where = f"{family} n={key[0]} p={key[1]} draw {key[2]}"
            b = before.get(key)
            if r["status"] != "ok" or b is None or b["status"] != "ok":
                problems.append(f"{where}: {r.get('error', r['status'])} / {b.get('error', b['status']) if b else 'no before row'}")
                continue
            if b["sha"] != r["sha"]:
                problems.append(f"{where}: the two arms drew different instances")
            if not all(weakly_dominated(q, r["front"]) for q in b["front"]):
                problems.append(f"{where}: a point of the before arm is not weakly dominated in the after arm")
            if b["zeno_exact"] and not r["zeno_exact"]:
                problems.append(f"{where}: exact before, a bracket after")
            if b.get("exact") and r["front"] != b["front"]:
                problems.append(f"{where}: a certified front changed")
            for arm, x in (("before", b), ("after", r)):
                if x["certificate"] and "rejected" in (x["cpp_check"], x["lean_check"]):
                    problems.append(f"{where}: a checker rejects the certificate of the {arm} arm")
                if x["certificate"] and not x["zeno_exact"]:
                    problems.append(f"{where}: a certificate without an exact front ({arm})")
                if x["zeno_exact"] and not x["certificate"]:
                    problems.append(f"{where}: exact without certificate ({arm})")  # E15's rule
                if x["certificate"] and not x.get("exact"):
                    problems.append(f"{where}: a certificate that a checker did not accept ({arm}: zeno check "
                                    f"{x['cpp_check']}, Lean {x['lean_check']})")
            if r["plans_bad"]:
                problems.append(f"{where}: a plan fails the simulator: {r['plans_bad'][0]}")
            if r["run_rejected"]:
                problems.append(f"{where}: zeno dropped {r['run_rejected']} plans of run configurations")
            if r["central_points"] != r["central_plans"] or r["central_points"] > r["run_points"]:
                problems.append(f"{where}: the counts of plans with central flights disagree")
            if family in CONTROLS and r["front"] != b["front"]:
                problems.append(f"{where}: the front of an aligned control changed")

    # E15's committed measure of the same cells (results/E15_coverage/cells.csv): the before arm should repeat it.
    e15 = {}
    if E15_CELLS.exists() and E15.CAP is None and E15.ONLY_NS == E15.NS:
        committed = {(r["family"], r["n"], r["p"], r["t"]): r for r in E15.read_csv(E15_CELLS)}
        for family in E15.CROSSED:
            was = [committed[(family, n, p, t)] for n, p, t in CELLS if (family, n, p, t) in committed]
            now = families[family]["before"]
            e15[family] = {"cells": len(was), "e15_exact": sum(c["exact"] for c in was), "before_exact": now["certified_exact"]["count"],
                           "e15_fastest_certified": sum(c["fastest_certified"] for c in was),
                           "before_fastest_certified": now["fastest_certified"]["count"]}
            e15[family]["same"] = (e15[family]["e15_exact"] == e15[family]["before_exact"]
                                   and e15[family]["e15_fastest_certified"] == e15[family]["before_fastest_certified"])

    # Mutants of the certificates that list central flights (the default command).
    bases_jobs = []
    for family in E15.CROSSED:
        for n, p, t in CELLS:
            rows = [r for r in rows_of[("after", family, n, p, t)] if r["status"] == "ok" and r["certificate"] and r["central_plans"] > 0]
            bases_jobs += [(family, n, p, t, r["index"]) for r in rows[:MUTANT_BASES_PER_CELL]]
    made = C.pmap(certificate_of, bases_jobs, WORKERS)
    bases = [(b["origin"], b["text"]) for b in made if b["text"] is not None and b["cpp"] and b["lean"] and "\ncentral " in b["text"]]
    corpus = sorted((C.REPO / "lean" / "test" / "certificates" / "accepted").glob("v2-central-*.cert"))
    bases += [(f"corpus:{f.name}", f.read_text()) for f in corpus]
    rng = random.Random(SEED)
    mjobs = [(origin, text, mutation, rng.randrange(1 << 30)) for origin, text in bases for mutation in MUTATIONS]
    table = {m: Counter() for m in MUTATIONS}
    unsound, disagree = [], []
    for origin, mutation, must_reject, v in C.pmap(mutate, mjobs, WORKERS):
        if must_reject is None:
            continue
        tab = table[mutation]
        tab["mutants"] += 1
        tab["must_reject"] += must_reject
        for checker in ("cpp", "lean"):
            tab[f"{checker}_rejected"] += v[checker] is False
            tab[f"{checker}_timeout"] += v[checker] is None
            if must_reject and v[checker] is not False:
                unsound.append({"origin": origin, "mutation": mutation, "checker": checker, "verdict": v[checker]})
        if v["cpp"] != v["lean"]:
            disagree.append({"origin": origin, "mutation": mutation, **v})
    bases_bad = [b["origin"] for b in made if b["text"] is None or not (b["cpp"] and b["lean"])]
    mutants = {"bases": len(bases), "bases_from_corpus": len(corpus), "bases_not_accepted": bases_bad,
               "by_mutation": {m: dict(table[m]) for m in MUTATIONS},
               "generated": sum(x["mutants"] for x in table.values()), "must_reject": sum(x["must_reject"] for x in table.values()),
               "unsound_acceptances": len(unsound), "unsound_examples": unsound[:10],
               "checker_disagreements": len(disagree), "disagreement_examples": disagree[:5]}

    # What became of the fronts that were exact without certificate on the solver of PREVIOUS.
    previous = {}
    if E15.CAP is None and E15.ONLY_NS == E15.NS:
        for family in E15.CROSSED:
            now, was = families[family]["after"], PREVIOUS[family]
            previous[family] = {"commit": PREVIOUS["commit"], "certified_exact_then": was["certified_exact"],
                                "exact_by_the_bounds_then": was["exact_by_the_bounds"],
                                "without_certificate_then": was["exact_by_the_bounds"] - was["certified_exact"],
                                "certified_exact_now": now["certified_exact"]["count"],
                                "certificates_with_central_flights_now": now["certificates_with_central_flights"],
                                "exact_without_certificate_now": now["states"]["exact_no_certificate"]}

    # The truth on a sample: E15's flow model, for the fronts of both arms.
    jobs = []
    for (arm, family, n, p, t), rows in sorted(rows_of.items()):
        if family in TRUTH and n in E15.FLOW_NS and (p, t) in E15.FLOW_PT[family]:
            jobs += [dict(r, group="sample", arm=arm) for r in rows if r["status"] == "ok"][:TRUTH[family]]
    # One model per distinct front: the two arms of an instance share it when their fronts are equal.
    distinct, share_of = [], {}
    for job in jobs:
        key = (job["family"], job["n"], job["p"], job["t"], job["index"], json.dumps(job["front"]), json.dumps(job["gap_certified"]),
               job["fastest_certified"])
        if key not in share_of:
            share_of[key] = len(distinct)
            distinct.append(dict(job, family=job["family"]))
    solved = cached_truth(cache, distinct)
    truth = []
    for job in jobs:
        key = (job["family"], job["n"], job["p"], job["t"], job["index"], json.dumps(job["front"]), json.dumps(job["gap_certified"]),
               job["fastest_certified"])
        truth.append(dict(solved[share_of[key]], arm=job["arm"]))
    truth_by_family = {family: truth_measures([r for r in truth if r["family"] == family], index) for family in TRUTH}
    contradictions = [c for f in truth_by_family.values() for arm in ARMS for c in f[arm]["contradictions"]]
    truth_failed = [x for f in truth_by_family.values() for arm in ARMS for x in f[arm]["failed"]]

    passed = not problems and not contradictions and not truth_failed and not unsound and not bases_bad

    fig, axes = C.new_axes(figsize=(9.6, 4.2), ncols=2)
    for ax, family in zip(axes, E15.CROSSED):
        fam = families[family]
        labels = ["certified exact", "exact by the bounds", "fastest point certified", "fastest = B"]
        keys = ["certified_exact", "zeno_reports_exact", "fastest_certified", "fastest_is_return_bound"]
        width = 0.38
        for k, arm in enumerate(ARMS):
            shares = [100 * fam[arm][key]["share"] for key in keys]
            ax.bar([i + (k - 0.5) * width for i in range(len(keys))], shares, width, color=C.PALETTE[k],
                   label="plans without central flight" if arm == "before" else "with the run configurations")
            for i, v in enumerate(shares):
                ax.text(i + (k - 0.5) * width, v + 1.5, f"{v:.0f}", ha="center", fontsize=8, color=C.MUTED)
        ax.set_xticks(range(len(keys)), [label.replace(" ", "\n", 1) for label in labels], fontsize=8)
        ax.set_ylim(0, 110)
        ax.set_title(f"{family}: {fam['after']['instances']} instances, t = p + 1", fontsize=9)
        ax.grid(axis="x", visible=False)
    axes[0].set_ylabel("share of the fronts (%)")
    axes[0].legend(loc="upper left", fontsize=8)
    C.verdict_badge(axes[1], passed, f"{len(problems)} problems, {len(contradictions)} contradictions", loc=(0.99, 0.93))
    figures = C.save_figure(fig, NAME, "run_configs")

    crossed = {arm: {key: E15.share(sum(families[f][arm][key]["count"] for f in E15.CROSSED), sum(families[f][arm]["instances"] for f in E15.CROSSED))
                     for key in ("certified_exact", "zeno_reports_exact", "fastest_certified", "fastest_is_return_bound")} for arm in ARMS}
    result = C.Result(
        name=NAME, claim=CLAIM, seed=SEED, passed=passed,
        criterion="on E15's cells with t = p + 1 and p >= 2: no front of the default command is worse than without the run "
                  "configurations and none that was certified stops being so; a certificate is written exactly when the front is "
                  "reported exact, and zeno check and the Lean zeno-check accept every one; every plan is accepted by a simulator "
                  "written in the experiment; the aligned controls keep their fronts; no checker accepts a mutant that must be "
                  "rejected; the flow model contradicts no certified gap or fastest point on the sample",
        metrics={"families": families, "crossed_total": crossed, "e15_committed": e15, "problems": len(problems),
                 "problem_examples": problems[:20], "truth": truth_by_family, "mutants": mutants, "previous_after_arm": previous,
                 "truth_models": {"fronts": len(jobs), "distinct": len(distinct)}},
        sizes={"cells": f"E15's cells with t = p + 1 and p >= 2: n in {sorted({n for n, _, _ in CELLS})}, p in {sorted({p for _, p, _ in CELLS})}; "
                        f"{len(CELLS)} cells per family",
               "families": {f: {"role": families[f]["role"], "instances_per_cell": E15.planned(f)} for f in FAMILIES},
               "draws": "E15's: bench/tools/pool.py draw_one, spec seed 10000 n + 100 p + t, draws 0..N-1",
               "limits": {"refine_seconds": E15.REFINE_SECONDS, "threads": 1, "zeno_timeout_s": E15.ZENO_TIMEOUT,
                          "checker_timeout_s": E15.CHECK_TIMEOUT, "processes": WORKERS},
               "truth": f"E15's flow cells with t = p + 1 and p >= 2 (n in {list(E15.FLOW_NS)}, (p, t) in (2, 3), (3, 4)), the first "
                        f"{TRUTH} draws of each cell, both arms; CP-SAT, one thread, {E15.FLOW_SECONDS} s per model",
               "overrides": {"ZS_E15_INSTANCES": E15.CAP, "ZS_E15_NS": os.environ.get("ZS_E15_NS")}},
        tests=["thm-checker-v2-central"],
        hypothesis="For t = p + 1 the plans, not the bounds, are what zeno lacks on crossed instances with short central flights "
                   "(E15); the run configurations of guarantees.md, Definition 7.5, are the missing plans (Theorem 7.7, proved on "
                   "paper only, which this experiment checks on a sample and does not prove).",
        explanation=f"Crossed families, t = p + 1, p >= 2: certified exact {crossed['before']['certified_exact']['count']} -> "
                    f"{crossed['after']['certified_exact']['count']} of {crossed['after']['certified_exact']['of']}; exact by the "
                    f"bounds {crossed['before']['zeno_reports_exact']['count']} -> {crossed['after']['zeno_reports_exact']['count']}; "
                    f"fastest point certified {crossed['before']['fastest_certified']['count']} -> "
                    f"{crossed['after']['fastest_certified']['count']}. Flow model: "
                    + "; ".join(f"{f}: true front {truth_by_family[f]['before']['true_front']['count']} -> "
                                f"{truth_by_family[f]['after']['true_front']['count']} of {truth_by_family[f]['after']['true_front']['of']}"
                                for f in TRUTH) + f". Certificates with central flights: "
                    f"{sum(families[f]['after']['certificates_with_central_flights'] for f in E15.CROSSED)}. Mutants: {mutants['generated']} of "
                    f"{mutants['bases']} certificates, {mutants['must_reject']} that must be rejected, {len(unsound)} accepted. "
                    f"{len(problems)} problems, {len(contradictions)} contradictions.",
        figures=figures, binaries=[ZENO, C.LEAN_CHECK],
    )
    result.write()
    (C.RESULTS / NAME / "tables.md").write_text(render(families, truth_by_family, e15, mutants, previous))
    verdict = "PASS" if passed else "FAIL"
    print(f"[{verdict}] {NAME} ({CLAIM}): {result.explanation}")
    for problem in problems[:20]:
        print("  problem:", problem)
    return 0 if passed else 1


def cached_truth(cache: Path, jobs: list[dict]) -> list[dict]:
    """E15.truth_instance over the distinct fronts, each result kept in the cache under a key of its front."""
    out, todo = [None] * len(jobs), []
    for k, job in enumerate(jobs):
        digest = hashlib.sha256(json.dumps([job["front"], job["gap_certified"], job["fastest_certified"]]).encode()).hexdigest()[:12]
        path = cache / "truth" / f"{job['family']}-n{job['n']}p{job['p']}t{job['t']}-{job['index']}-{digest}.json"
        if path.exists():
            out[k] = json.loads(path.read_text())
        else:
            todo.append((k, job, path))
    print(f"truth: {len(jobs) - len(todo)} from the cache, {len(todo)} to run", flush=True)
    started = time.time()
    with ProcessPoolExecutor(max_workers=WORKERS) as ex:
        futures = {ex.submit(truth_job, job): (k, path) for k, job, path in todo}
        for count, f in enumerate(as_completed(futures), 1):
            k, path = futures[f]
            out[k] = f.result()
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(out[k]))
            if count % 50 == 0 or count == len(todo):
                print(f"  truth: {count} / {len(todo)}, {time.time() - started:.0f} s", flush=True)
    return out


if __name__ == "__main__":
    sys.exit(main())
