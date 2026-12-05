"""E21, thread configurations: the plans of t >= p + 2 before and after zeno flies central flights there.

E18 found that 344 of the 6,718 fastest points and gaps that zeno left uncertified on crossed
instances lack a plan (its class a): all with t >= p + 2, every better plan flying between central
cities. For t = p + r, under the triangle inequality, the front of all plans is the front of the
thread configurations (Definition 5.23, Theorem 5.24 and Corollary 5.25 of the theory note,
machine-checked). zeno now searches them, after its bounds, where something is still uncertified
(switch `thread-configs`), within a work limit that reads no clock, and keeps the plans it finds.
They add points and no bound.

E21 measures the solver before (`--switches thread-configs=off`) and after (the default command),
on the same instances, one after the other in the same process:

  A  E18's instances with t >= p + 2 (its cells and draws; its committed items.csv gives the items
     of class a with the plan the flow model found): how many of those items get their plan, how
     many are then certified, and why the others are not reached (the search again with 10 and 100
     times its work limit, through thread_probe.cpp);
  B  E15's crossed cells with t >= p + 2 (both crossed families, 100 draws): the fronts and the
     fastest points certified before and after, by family and by t - p; the run time per instance;
     how often the search is cut by its work limit, by n and by t - p;
  T  the flow model of all plans (E15's truth_instance, CP-SAT) on a sample of E15's small cells
     with t >= p + 2, on the fronts of both arms: how many are the front of all plans, and whether
     anything certified is contradicted;
  C  mutants (E17's mutations, those of a listed flight on a flight that a plan flies) of certificates whose plans are thread configurations that fly
     between central cities.

Every certificate of the default command is checked by `zeno check` and by the Lean `zeno-check`.
On the first draws of every cell the default command is run a second time with `--plans`: the two
runs must give the same front and the same search, and every plan must pass E17's simulator, which
shares no code with the solver.

Pass: on every instance where neither run reached the time limit (--refine-seconds, a wall clock),
every point of the before arm is weakly dominated by a point of the after arm, a front certified
before is the same front, certified, after, and no fastest point or gap certified before, whose
two ends are still points of the front, is uncertified after; zeno writes a certificate exactly
when it reports a front exact, and no checker rejects one; zeno drops no plan of a thread
configuration, the second run repeats the first, and every plan passes the experiment's simulator;
no point of the after arm is better than the plan E18's flow model found for an item of class a,
and a front certified after has every such plan; the flow model contradicts nothing certified on
the sample; the checkers agree on every mutant and none accepts one that must be rejected; the
fixed case (Example 4.4 of guarantees.md) has its front of all plans; no instance fails. The
shares and the times are measurements.

The design, the sizes and the limits are in README.md; the constants below are that design.
`ZS_EXPERIMENT_WORKERS` sets the processes (4 by default). `ZS_E21_DRAWS` caps the draws per cell
and `ZS_E21_NS` restricts n (a quick run). `run.py --tables` writes the tables again from
summary.json. Every finished cell is kept in build/experiments/E21_thread_configs, so an
interrupted run resumes.
"""

from __future__ import annotations

import csv
import hashlib
import importlib.util
import json
import os
import random
import subprocess
import sys
import tempfile
import time
from collections import Counter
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


E20 = load("e20_run", C.EXPERIMENTS / "E20_price_central" / "run.py")  # the cache, the shares; it loads E18, E15, E8 and the pool tool
E18, E15, E8, pool = E20.E18, E20.E15, E20.E8, E20.pool
E17 = load("e17_run", C.EXPERIMENTS / "E17_run_configs" / "run.py")  # its simulator, its mutations, its truth measures

NAME, CLAIM, SEED = "E21_thread_configs", "exp-e21-thread-configs", 0
HERE = Path(__file__).resolve().parent
WORK = C.REPO / "build" / "experiments" / NAME
WORKERS = int(os.environ["ZS_EXPERIMENT_WORKERS"])
E18_RESULTS = C.RESULTS / "E18_gap_diagnosis"
E20_CELLS = C.RESULTS / "E20_price_central" / "cells.csv"
PROBE = E18.BIN / "thread_probe"

# --- the design (README.md states it; change both together) --------------------------------------

ARMS = {"before": ["--switches", "thread-configs=off"], "after": []}  # added to E15's command
SECOND_RUNS = 3  # the first draws of every cell: the default command again with --plans
TRUTH = {"ns-crossed": 50, "asymmetric-between-hubs": 30}  # the first draws of E15's flow cells with t >= p + 2
MUTANT_BASES_PER_CELL = 2  # the first certificates of a cell whose plans are thread configurations with a central flight
WORK_LIMIT, SET_LIMIT = 3_000_000, 100_000  # SolveOptions::threadWork and threadSetWork
PROBE_FACTORS = (10, 100)  # the search again with these multiples of both limits, on the items of class a it missed
# Example 4.4 of doc/theory/guarantees.md (Example 2.2 of thread-configurations.md): the front of all plans.
EX44 = {"d": [5, 3, 4, 1, 5], "db": [1, 5, 2, 3, 3], "c": [9, 0, 9, 9, 3],
        "D": [[0, 4, 1, 4, 2], [4, 0, 3, 2, 2], [1, 3, 0, 3, 1], [4, 2, 3, 0, 4], [2, 2, 1, 4, 0]], "t": 4, "p": 2,
        "front": [[54, 12], [45, 14], [36, 16], [27, 18], [18, 20], [15, 22], [0, 24]], "thread_point": [15, 22]}

CAP = int(os.environ["ZS_E21_DRAWS"]) if "ZS_E21_DRAWS" in os.environ else None
ONLY_NS = tuple(int(x) for x in os.environ["ZS_E21_NS"].split(",")) if "ZS_E21_NS" in os.environ else None
THREAD_KEYS = ("applied", "searched", "fastest_searched", "gaps_searched", "route_sets", "timetables", "work", "complete", "route_cities",
               "sets_cut", "work_cut", "rejected")


def cells() -> list[tuple]:
    """E15's crossed cells with t >= p + 2."""
    return [(f, n, p, t, E15.FAMILIES[f][2] if CAP is None else min(E15.FAMILIES[f][2], CAP)) for f in E15.CROSSED
            for (n, p, t) in E15.CELLS if t >= p + 2 and (ONLY_NS is None or n in ONLY_NS)]


def e18_draws(family: str, n: int, p: int, t: int) -> int:
    """The draws of a cell that are E18's instances (0 if the cell is not one of E18's)."""
    return E18.DRAWS[family] if n in E18.NS[family] and (p, t) in E18.PT[family] else 0


def build_tools() -> None:
    E18.BIN.mkdir(parents=True, exist_ok=True)
    src = HERE / "thread_probe.cpp"
    if not PROBE.exists() or PROBE.stat().st_mtime < max(src.stat().st_mtime, E18.CORE.stat().st_mtime):
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O2", f"-I{C.REPO / 'include'}", str(src), str(E18.CORE), "-o",
                        str(PROBE), "-pthread"], check=True)


# --- one instance, both arms (in a worker) --------------------------------------------------------


def one_arm(arm: str, args: list[str], tmp: Path) -> dict:
    """E15's command with the arm's switches: the statistics, and the certificate if one is written."""
    stats, cert = tmp / f"{arm}.json", tmp / f"{arm}.cert"
    cmd = [str(C.ZENO), *args, "--threads", "1", "--refine-seconds", str(E15.REFINE_SECONDS), "--stats-json", str(stats),
           "--certificate", str(cert), *ARMS[arm]]
    start = time.perf_counter()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=E15.ZENO_TIMEOUT)
    except subprocess.TimeoutExpired:
        return {"status": "timeout", "error": f"zeno ran more than {E15.ZENO_TIMEOUT} s"}
    seconds = round(time.perf_counter() - start, 4)
    if r.returncode not in (0, 1) or not stats.exists():
        return {"status": "error", "error": f"zeno exit {r.returncode}: {r.stderr.strip()[-300:]}"}
    js = json.loads(stats.read_text())
    th, runs, ps = js.get("thread_configurations") or {}, js.get("run_configurations") or {}, js.get("price_search") or {}
    fastest, gaps = js["fastest"], js["gaps"]
    points = th.get("points") or []
    written = r.returncode == 0 and cert.exists() and cert.stat().st_size > 0
    return {"status": "ok", "seconds": seconds, "front": [[q["cost"], q["makespan"]] for q in js["front"]],
            "exact": bool(js["certified"]), "items": [[bool(fastest["certified"]), fastest["kind"]], *[[bool(g["certified"]), g["kind"]] for g in gaps]],
            "out_of_time": ps.get("out_of_time", 0), "certificate": written,
            "thread": {**{k: int(th.get(k, 0)) for k in THREAD_KEYS}, "seconds": round(th.get("seconds", 0.0), 6), "points": len(points),
                       "central_points": len(set(points) & set(runs.get("central_points") or []))}}


def second_run(inst, args: list[str], first: dict) -> dict:
    """The default command again, with --plans: the same front and the same search, and every plan
    through E17's simulator."""
    with tempfile.TemporaryDirectory() as tmp:
        stats = Path(tmp) / "stats.json"
        r = subprocess.run([str(C.ZENO), *args, "--threads", "1", "--refine-seconds", str(E15.REFINE_SECONDS), "--plans", "--stats-json", str(stats)],
                           capture_output=True, text=True, timeout=E15.ZENO_TIMEOUT)
        if r.returncode != 0:
            raise RuntimeError(f"zeno --plans exit {r.returncode}: {r.stderr.strip()[-300:]}")
        js = json.loads(stats.read_text())
    front = [(q["cost"], q["makespan"]) for q in js["front"]]
    th = js["thread_configurations"]
    plans = C.parse_plans(r.stdout, inst.n)
    bad = []
    for point in front:
        try:
            got = E17.simulate(inst, plans[point])
            if got != point:
                bad.append(f"{point}: simulated {got}")
        except (C.PlanError, KeyError) as e:
            bad.append(f"{point}: {type(e).__name__}: {e}")
    central = sum(any(1 <= leg.frm <= inst.n and 1 <= leg.to <= inst.n for legs in plans.get(point, []) for leg in legs) for point in front)
    return {"same_front": front == [tuple(q) for q in first["front"]],
            "same_search": all(int(th.get(k, 0)) == first["thread"][k] for k in THREAD_KEYS) and len(th["points"]) == first["thread"]["points"],
            "plans_checked": len(front), "plans_bad": bad[:3], "central_plans": central}


def run_instance(family: str, n: int, p: int, t: int, index: int, want_base: bool) -> dict:
    row = {"family": family, "n": n, "p": p, "t": t, "index": index}
    inst = pool.draw_one(E15.cell_spec(family, n, p, t), index, str(E15.zeno_wrapper()), E15.DRAW_TIMEOUT).instance
    text = inst.data_file()
    phi, low, high = E15.closed_form(inst.d, inst.dbar, t, p)
    row.update(sha=hashlib.sha256(text.encode()).hexdigest()[:16], closed_lower=low, closed_upper=high,
               cheapest_floor=(2 * t - p) * min(inst.c))
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        data = tmp / "instance.dat"
        data.write_text(text)
        args = pool.zeno_args(inst, str(data))
        for arm in ARMS:
            row[arm] = one_arm(arm, args, tmp)
            if row[arm]["status"] != "ok":
                return dict(row, status=row[arm]["status"], error=f"{arm}: {row[arm]['error']}")
        after = row["after"]
        if after["certificate"]:  # both checkers, on every certificate of the default command
            for name, cmd in (("cpp", [str(C.ZENO), "check", str(tmp / "after.cert")]), ("lean", [str(C.LEAN_CHECK), str(tmp / "after.cert")])):
                v = E15.verdict(cmd)
                row[f"{name}_check"], row[f"{name}_tail"] = v["outcome"], v["tail"]
            if want_base and after["thread"]["central_points"] > 0 and row["cpp_check"] == row["lean_check"] == "accepted":
                row["certificate_text"] = (tmp / "after.cert").read_text()
        if index < SECOND_RUNS:
            row["second"] = second_run(inst, args, after)
    row["status"] = "ok"
    return row


def run_cell(job: dict) -> list[dict]:
    family, n, p, t, count = job["task"]
    rows, bases = [], 0
    for index in range(count):
        try:
            row = run_instance(family, n, p, t, index, bases < MUTANT_BASES_PER_CELL)
            bases += "certificate_text" in row
            rows.append(row)
        except Exception as e:  # never dropped: the instance is reported as failed
            rows.append({"family": family, "n": n, "p": p, "t": t, "index": index, "status": "error",
                         "error": f"{type(e).__name__}: {e}"[:400]})
    return rows


# --- part A: E18's items of class a -------------------------------------------------------------------


def class_a() -> list[dict]:
    """E18's items of class a: a fastest point or a gap where the flow model has a better plan."""
    out = []
    with open(E18_RESULTS / "items.csv", newline="") as f:
        for r in csv.DictReader(f):
            if r["class"] != "a":
                continue
            out.append({"family": r["family"], "n": int(r["n"]), "p": int(r["p"]), "t": int(r["t"]), "index": int(r["index"]),
                        "item": r["item"], "position": r["position"], "level": int(r["level"]),
                        "target": int(r["target"]) if r["target"] else None, "truth": int(r["truth"]) if r["truth"] else None,
                        "true_fastest": int(r["true_fastest"]) if r["true_fastest"] else None})
    return out


def judge_item(item: dict, row: dict) -> dict:
    """What became of an item of class a: whether the before arm is E18's front there, whether the
    after arm has the plan, whether what the item covered is certified after."""
    before, after = row["before"]["front"], row["after"]["front"]
    out = dict(item, recovered=False, certified_after=False, better_than_truth=False, same_as_e18=False,
               front_certified_after=row["after"]["exact"], **{f"thread_{k}": row["after"]["thread"][k] for k in ("complete", "work_cut", "sets_cut")})
    names = ["fastest", *range(len(after) - 1)]
    levels = [after[0][1] - 1, *[after[k + 1][1] - 1 for k in range(len(after) - 1)]]
    certified = dict(zip(names, (i[0] for i in row["after"]["items"])))
    if item["item"] == "fastest":
        out["same_as_e18"] = before[0][1] - 1 == item["level"]
        out["recovered"] = after[0][1] <= item["true_fastest"]
        out["better_than_truth"] = after[0][1] < item["true_fastest"]
        low = -1
    else:
        k = int(item["item"])
        out["same_as_e18"] = k + 1 < len(before) and before[k][0] == item["target"] and before[k + 1][1] - 1 == item["level"]
        out["recovered"] = any(m <= item["level"] and c <= item["truth"] for c, m in after)
        out["better_than_truth"] = any(m <= item["level"] and c < item["truth"] for c, m in after)
        low = before[k][1] - 1 if out["same_as_e18"] else item["level"]
    # The fastest point and the gaps of the after arm whose level the item covered: all certified.
    inside = [name for name, level in zip(names, levels) if low < level <= item["level"]]
    out["certified_after"] = bool(out["recovered"] and inside and all(certified[name] for name in inside))
    return out


# --- part C: mutants ----------------------------------------------------------------------------------


def flown_entry(change):
    """E17's mutations of a listed flight, on an entry that a plan flies. Since E20 a certificate may also
    list flights that only its price bounds rely on, and a longer duration there can state a true front
    of another table; a flight that a plan flies must be listed with the duration of its legs."""
    def mutation(cert, rng):
        _, entries = E17.central_block(cert)
        used = E20.flown(cert)
        picks = [k for k, (a, b, _) in enumerate(entries) if (a, b) in used]
        if not picks:
            return None
        k = rng.choice(picks)
        a, b, d = entries[k]
        return E17.set_entries(cert, entries[:k] + change(a, b, d, rng) + entries[k + 1:]), True
    return mutation


MUTATIONS = {**E17.MUTATIONS, "central-entry-removed": flown_entry(lambda a, b, d, rng: []),
             "central-entry-changed": flown_entry(lambda a, b, d, rng: [(a, b, d + rng.choice([1, 2]))])}


def mutate(job):
    origin, text, mutation, seed = job
    made = MUTATIONS[mutation](E8.Cert(text), random.Random(seed))
    if made is None:
        return origin, mutation, None, None
    mutant, must_reject = made
    return origin, mutation, must_reject, E8.check_text(mutant.text())


def probe(job: dict) -> dict:
    """The search again with larger work limits, for a front where an item of class a was missed."""
    inst = pool.draw_one(E15.cell_spec(job["family"], job["n"], job["p"], job["t"]), job["index"], str(E15.zeno_wrapper()), E15.DRAW_TIMEOUT).instance
    flat = lambda xs: ",".join(map(str, xs))  # noqa: E731
    r = subprocess.run([str(PROBE), flat(inst.d), flat(inst.dbar), flat(inst.c), str(inst.t), str(inst.p),
                        ";".join(flat(row) for row in inst.central), str(job["factor"] * WORK_LIMIT), str(job["factor"] * SET_LIMIT),
                        str(E15.REFINE_SECONDS)], capture_output=True, text=True, timeout=3600)
    if r.returncode != 0:
        return {"status": "error", "error": r.stderr.strip()[-300:]}
    front = [[int(x) for x in line.split()[1:]] for line in r.stdout.splitlines() if line.startswith("point")]
    words = next(line for line in r.stdout.splitlines() if line.startswith("thread")).split()
    return {"status": "ok", "front": front, **{words[i]: int(words[i + 1]) for i in range(1, len(words), 2)}}


# --- measures -----------------------------------------------------------------------------------------

share, quantiles, ident = E20.share, E20.quantiles, E20.ident


def time_limited(row: dict) -> bool:
    """An arm reached --refine-seconds: zeno stops refining and starts no price search after it, by the
    wall clock, so the points and the searches of such a run are not a function of the instance."""
    return any(row[arm]["seconds"] >= E15.REFINE_SECONDS or row[arm]["out_of_time"] > 0 for arm in ARMS)


def weakly_dominated(point, front) -> bool:
    return any(c <= point[0] and m <= point[1] for c, m in front)


def compare(rows: list[dict], problems: list[str], limited: dict) -> None:
    for r in rows:
        late = time_limited(r)
        limited["instances"] += late
        b, a = r["before"], r["after"]
        found = []
        if not all(weakly_dominated(q, a["front"]) for q in b["front"]):
            found.append("a point of the before arm is not weakly dominated in the after arm")
        if b["exact"] and not (a["exact"] and a["front"] == b["front"]):
            found.append("a front certified before is not the same certified front after")
        # Items certified before whose two ends are still consecutive points after.
        if b["items"][0][0] and a["front"][0] == b["front"][0] and not a["items"][0][0]:
            found.append("the fastest point was certified before and is not after")
        pairs = {(tuple(a["front"][k]), tuple(a["front"][k + 1])): a["items"][k + 1][0] for k in range(len(a["front"]) - 1)}
        for k in range(len(b["front"]) - 1):
            key = (tuple(b["front"][k]), tuple(b["front"][k + 1]))
            if b["items"][k + 1][0] and key in pairs and not pairs[key]:
                found.append(f"gap {k} was certified before and is not after")
        for what in found:
            if late:
                limited["differences"].append(f"{ident(r)}: {what}")
            else:
                problems.append(f"{ident(r)}: {what}")


def coverage(rows: list[dict]) -> dict:
    """Fronts, fastest points and gaps certified in each arm, the time of each arm, and the search."""
    n = len(rows)
    out = {"instances": n, "fronts_changed": share(sum(r["after"]["front"] != r["before"]["front"] for r in rows), n),
           "fastest_point_faster": sum(r["after"]["front"][0][1] < r["before"]["front"][0][1] for r in rows)}
    for arm in ARMS:
        runs = [r[arm] for r in rows]
        gaps = sum(len(x["items"]) - 1 for x in runs)
        out[arm] = {"exact": share(sum(x["exact"] for x in runs), n),
                    "fastest_certified": share(sum(x["items"][0][0] for x in runs), n),
                    "gaps_certified": share(sum(sum(i[0] for i in x["items"][1:]) for x in runs), gaps),
                    "points": sum(len(x["front"]) for x in runs),
                    "seconds": quantiles([x["seconds"] for x in runs])}
    th = [r["after"]["thread"] for r in rows]
    searched = [x for x in th if x["searched"]]
    out["search"] = {"applied": sum(x["applied"] for x in th), "searched": share(len(searched), n),
                     "finished": share(sum(x["complete"] for x in searched), len(searched)),
                     "stopped_at_the_work_limit": share(sum(x["work_cut"] for x in searched), len(searched)),
                     "with_sets_left_unfinished": share(sum(x["sets_cut"] > 0 for x in searched), len(searched)),
                     "fronts_with_a_thread_point": sum(x["points"] > 0 for x in th), "thread_points": sum(x["points"] for x in th),
                     "thread_points_with_central_flights": sum(x["central_points"] for x in th),
                     "seconds_when_searched": quantiles([x["seconds"] for x in searched]),
                     "seconds_total": round(sum(x["seconds"] for x in th), 1)}
    return out


def checks(rows: list[dict]) -> dict:
    written = [r for r in rows if r["after"]["certificate"]]
    out = {"certificates": len(written),
           "with_a_thread_configuration": sum(r["after"]["thread"]["points"] > 0 for r in written),
           "with_a_thread_configuration_that_flies_central": sum(r["after"]["thread"]["central_points"] > 0 for r in written),
           "exact_without_certificate": sum(r["after"]["exact"] and not r["after"]["certificate"] for r in rows),
           "certificate_without_exact": sum(r["after"]["certificate"] and not r["after"]["exact"] for r in rows)}
    for name in ("cpp", "lean"):
        out[name] = dict(Counter(r[f"{name}_check"] for r in written))
    return out


def cache_dir() -> Path:
    design = json.dumps([cells(), ARMS, SECOND_RUNS, MUTANT_BASES_PER_CELL, E15.REFINE_SECONDS, E15.ZENO_TIMEOUT, E15.CHECK_TIMEOUT, 1], sort_keys=True)
    sources = "/".join(C.sha256(f) for f in (C.ZENO, C.LEAN_CHECK))
    return WORK / hashlib.sha256((sources + design).encode()).hexdigest()[:16]


def fixed_case() -> dict:
    """Example 4.4 of guarantees.md, both arms."""
    inst = pool.df.Instance(tuple(EX44["d"]), tuple(EX44["db"]), tuple(EX44["c"]), EX44["t"], EX44["p"], tuple(tuple(r) for r in EX44["D"]))
    out = {}
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        data = tmp / "instance.dat"
        data.write_text(inst.data_file())
        args = pool.zeno_args(inst, str(data))
        for arm in ARMS:
            out[arm] = one_arm(arm, args, tmp)
        v = {name: E15.verdict(cmd)["outcome"] for name, cmd in (("cpp", [str(C.ZENO), "check", str(tmp / "after.cert")]),
                                                                 ("lean", [str(C.LEAN_CHECK), str(tmp / "after.cert")]))}
    ok = (out["after"]["front"] == EX44["front"] and out["after"]["exact"] and out["after"]["thread"]["points"] == 1
          and out["before"]["front"] == [q for q in EX44["front"] if q != EX44["thread_point"]] and not out["before"]["exact"]
          and v == {"cpp": "accepted", "lean": "accepted"})
    return {"ok": ok, "front_before": out["before"]["front"], "front_after": out["after"]["front"], "exact_before": out["before"]["exact"],
            "exact_after": out["after"]["exact"], "checkers": v, "search": out["after"]["thread"]}


# --- main ---------------------------------------------------------------------------------------------


def main() -> int:
    if "--tables" in sys.argv:
        write_tables()
        return 0
    C.require_zeno()
    C.require_lean()
    build_tools()
    cache = cache_dir()
    E20.WORKERS = E17.WORKERS = WORKERS
    jobs = [{"task": task} for task in cells()]
    done = E20.cached_map(cache, "cells", run_cell, jobs, E20.cell_key)
    rows = [r for cell in done for r in cell]
    failed = [r for r in rows if r["status"] != "ok"]
    ok = [r for r in rows if r["status"] == "ok"]
    by_key = {(r["family"], r["n"], r["p"], r["t"], r["index"]): r for r in ok}
    problems, limited = [f"{ident(r)}: {r.get('error', r['status'])}" for r in failed], {"instances": 0, "differences": []}

    # --- the two arms, and the checks of the default command -------------------------------------------
    compare(ok, problems, limited)
    for r in ok:
        a, where = r["after"], ident(r)
        if a["certificate"] != a["exact"]:
            problems.append(f"{where}: {'a certificate without an exact front' if a['certificate'] else 'exact without certificate'}")
        if a["certificate"] and "rejected" in (r["cpp_check"], r["lean_check"]):
            problems.append(f"{where}: a checker rejects the certificate (zeno check {r['cpp_check']}, Lean {r['lean_check']})")
        if a["thread"]["rejected"]:
            problems.append(f"{where}: zeno dropped {a['thread']['rejected']} plans of thread configurations")
        if r["before"]["thread"]["applied"] or r["before"]["thread"]["points"]:
            problems.append(f"{where}: the before arm searched thread configurations")
        s = r.get("second")
        if s:
            if s["plans_bad"]:
                problems.append(f"{where}: a plan fails the experiment's simulator: {s['plans_bad'][0]}")
            if not time_limited(r) and not (s["same_front"] and s["same_search"]):
                problems.append(f"{where}: a second run differs (front the same: {s['same_front']}, search the same: {s['same_search']})")
            if s["same_front"] and s["central_plans"] < a["thread"]["central_points"]:
                problems.append(f"{where}: the counts of plans with central flights disagree")

    # --- B: E15's crossed cells with t >= p + 2 ---------------------------------------------------------
    def group(name: str, key) -> dict:
        groups: dict = {}
        for r in ok:
            groups.setdefault(key(r), []).append(r)
        return {str(k): coverage(v) for k, v in sorted(groups.items())}

    part_b = {"all": coverage(ok), "two_planes_or_more": coverage([r for r in ok if r["p"] >= 2]),
              "by_family": group("family", lambda r: r["family"]),
              "by_r": group("r", lambda r: r["t"] - r["p"]),
              "by_family_and_r": group("family_r", lambda r: (r["family"], r["t"] - r["p"])),
              "by_n": group("n", lambda r: r["n"]), "by_p": group("p", lambda r: r["p"]),
              "by_n_and_r": group("n_r", lambda r: (r["n"], r["t"] - r["p"])),
              "checks": checks(ok),
              "second_runs": {"instances": sum("second" in r for r in ok), "plans_resimulated": sum(r["second"]["plans_checked"] for r in ok if "second" in r),
                              "plans_with_central_flights": sum(r["second"]["central_plans"] for r in ok if "second" in r)}}

    # The before arm against E20's committed after arm (the solver before this change), cell by cell.
    e20 = {}
    if E20_CELLS.exists() and CAP is None:
        committed = {(r["family"], int(r["n"]), int(r["p"]), int(r["t"])): r for r in csv.DictReader(open(E20_CELLS, newline=""))}
        same = differ = differ_limited = 0
        examples = []
        for (f, n, p, t, _count), cell in zip(cells(), done):
            c = committed.get((f, n, p, t))
            good = [r for r in cell if r["status"] == "ok"]
            if c is None or len(good) != int(c["instances"]):
                continue
            now = (sum(r["before"]["exact"] for r in good), sum(r["before"]["items"][0][0] for r in good))
            was = (int(c["exact_after"]), int(c["fastest_certified_after"]))
            if now == was:
                same += 1
            else:
                late = any(time_limited(r) for r in good)
                differ_limited += late
                differ += not late
                examples.append({"cell": f"{f} n={n} p={p} t={t}", "e20": list(was), "before": list(now), "a_run_reached_the_time_limit": late})
        e20 = {"cells_compared": same + differ + differ_limited, "same_counts": same, "different": differ,
               "different_with_a_run_at_the_time_limit": differ_limited, "examples": examples[:12]}

    # --- A: E18's items of class a ---------------------------------------------------------------------
    items = []
    for item in class_a():
        row = by_key.get((item["family"], item["n"], item["p"], item["t"], item["index"]))
        if row is None:
            if CAP is None and ONLY_NS is None:
                problems.append(f"{item['family']}-n{item['n']}p{item['p']}t{item['t']}-{item['index']}: an item of E18's class a without its instance")
            continue
        items.append(judge_item(item, row))
    for i in items:
        where = f"{i['family']}-n{i['n']}p{i['p']}t{i['t']}-{i['index']} item {i['item']}"
        if not i["same_as_e18"]:
            problems.append(f"{where}: the before arm does not have E18's front at this item")
        if i["better_than_truth"]:
            problems.append(f"{where}: a point of the after arm is better than the plan of E18's flow model")
        if i["front_certified_after"] and not i["recovered"]:
            problems.append(f"{where}: the front is certified after, and the flow model has a better plan")
    missed_fronts = sorted({(i["family"], i["n"], i["p"], i["t"], i["index"]) for i in items if not i["recovered"]})
    probes = E20.cached_map(cache, "probes", probe, [dict(zip(("family", "n", "p", "t", "index"), key), factor=f) for key in missed_fronts for f in PROBE_FACTORS],
                            lambda j: f"{j['family']}-n{j['n']}p{j['p']}t{j['t']}-{j['index']}-x{j['factor']}")
    probe_of = {(key, f): probes[k] for k, (key, f) in enumerate((key, f) for key in missed_fronts for f in PROBE_FACTORS)}
    for i in items:
        key = (i["family"], i["n"], i["p"], i["t"], i["index"])
        i["recovered_with"] = "the default limits" if i["recovered"] else "not recovered"
        if not i["recovered"]:
            for f in PROBE_FACTORS:
                pr = probe_of[(key, f)]
                if pr["status"] != "ok":
                    problems.append(f"probe {key} x{f}: {pr['error']}")
                    continue
                got = pr["front"][0][1] <= i["true_fastest"] if i["item"] == "fastest" else any(m <= i["level"] and c <= i["truth"] for c, m in pr["front"])
                if got:
                    i["recovered_with"] = f"{f} times the limits"
                    break

    def items_summary(group: list[dict]) -> dict:
        rec = [i for i in group if i["recovered"]]
        return {"items": len(group), "recovered": share(len(rec), len(group)), "of_which_certified": share(sum(i["certified_after"] for i in rec), len(rec)),
                "not_recovered": dict(Counter(i["recovered_with"] for i in group if not i["recovered"]))}

    def by_item(key) -> dict:
        groups: dict = {}
        for i in items:
            groups.setdefault(key(i), []).append(i)
        return {str(k): items_summary(v) for k, v in sorted(groups.items())}

    fronts_a = sorted({(i["family"], i["n"], i["p"], i["t"], i["index"]) for i in items})
    e18_rows = [r for r in ok if r["index"] < e18_draws(r["family"], r["n"], r["p"], r["t"])]
    part_a = {"instances": len(e18_rows), "all": items_summary(items), "by_family": by_item(lambda i: i["family"]), "by_r": by_item(lambda i: i["t"] - i["p"]),
              "by_n": by_item(lambda i: i["n"]), "by_p": by_item(lambda i: i["p"]), "by_position": by_item(lambda i: i["position"]),
              "fronts": {"with_an_item_of_class_a": len(fronts_a),
                         "every_plan_recovered": sum(all(i["recovered"] for i in items if (i["family"], i["n"], i["p"], i["t"], i["index"]) == key) for key in fronts_a),
                         "certified_after": sum(by_key[key]["after"]["exact"] for key in fronts_a),
                         "certified_before": sum(by_key[key]["before"]["exact"] for key in fronts_a)},
              "coverage": coverage(e18_rows) if e18_rows else {},
              "coverage_by_family": {f: coverage([r for r in e18_rows if r["family"] == f]) for f in E15.CROSSED if any(r["family"] == f for r in e18_rows)}}

    # --- T: the flow model on a sample, both arms --------------------------------------------------------
    jobs_t = []
    for (f, n, p, t, _count), cell in zip(cells(), done):
        if f in TRUTH and n in E15.FLOW_NS and (p, t) in E15.FLOW_PT[f]:
            for r in [r for r in cell if r["status"] == "ok"][:TRUTH[f]]:
                for arm in ARMS:
                    jobs_t.append({**{k: r[k] for k in ("family", "n", "p", "t", "index", "sha", "closed_lower", "closed_upper")}, "group": "sample", "arm": arm,
                                   "front": r[arm]["front"], "fastest_certified": r[arm]["items"][0][0], "gap_certified": [i[0] for i in r[arm]["items"][1:]]})
    distinct, share_of = [], {}

    def model_key(job: dict) -> tuple:
        return (job["family"], job["n"], job["p"], job["t"], job["index"], json.dumps(job["front"]), json.dumps(job["gap_certified"]), job["fastest_certified"])

    for job in jobs_t:
        if model_key(job) not in share_of:
            share_of[model_key(job)] = len(distinct)
            distinct.append(job)
    solved = E17.cached_truth(cache, distinct)
    truth = [dict(solved[share_of[model_key(job)]], arm=job["arm"]) for job in jobs_t]
    index = {(arm, r["family"], r["n"], r["p"], r["t"], r["index"]): {"front": r[arm]["front"], "cheapest_floor": r["cheapest_floor"]} for r in ok for arm in ARMS}
    truth_by_family = {f: E17.truth_measures([x for x in truth if x["family"] == f], index) for f in TRUTH}
    truth_by_r = {}
    for rr in sorted({x["t"] - x["p"] for x in truth}):
        truth_by_r[str(rr)] = {f: {arm: m[arm]["true_front"] for arm in ARMS}
                               for f in TRUTH for m in [E17.truth_measures([x for x in truth if x["family"] == f and x["t"] - x["p"] == rr], index)]}
    contradictions = [c for m in truth_by_family.values() for arm in ARMS for c in m[arm]["contradictions"]]
    truth_failed = [x for m in truth_by_family.values() for arm in ARMS for x in m[arm]["failed"]]
    # A finished search and a plan still missing: allowed by nothing the solver claims, but Corollary 5.25
    # says it cannot happen within the triangle inequality. Counted.
    finished_missing = []
    for f, m in truth_by_family.items():
        for miss in m["after"]["missed"]:
            row = by_key[(miss["family"], miss["n"], miss["p"], miss["t"], miss["index"])]
            if row["after"]["thread"]["complete"] and not time_limited(row):
                finished_missing.append({k: miss[k] for k in ("family", "n", "p", "t", "index")})

    # --- C: mutants -------------------------------------------------------------------------------------
    bases = [(ident(r), r["certificate_text"]) for r in ok if "certificate_text" in r]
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
    mutants = {"bases": len(bases), "by_mutation": {m: dict(table[m]) for m in MUTATIONS},
               "generated": sum(x["mutants"] for x in table.values()), "must_reject": sum(x["must_reject"] for x in table.values()),
               "unsound_acceptances": len(unsound), "unsound_examples": unsound[:10],
               "checker_disagreements": len(disagree), "disagreement_examples": disagree[:5]}

    fixed = fixed_case()
    passed = (not problems and not contradictions and not truth_failed and not unsound and not disagree and fixed["ok"])

    # --- files -------------------------------------------------------------------------------------------
    out = C.RESULTS / NAME
    out.mkdir(parents=True, exist_ok=True)
    columns = ("family", "n", "p", "t", "index", "item", "position", "level", "target", "truth", "true_fastest", "recovered", "certified_after",
               "front_certified_after", "recovered_with", "thread_complete", "thread_work_cut", "thread_sets_cut")
    with open(out / "items.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=columns, extrasaction="ignore")
        w.writeheader()
        w.writerows(items)
    cell_columns = ("family", "n", "p", "t", "instances", "exact_before", "exact_after", "fastest_certified_before", "fastest_certified_after",
                    "fronts_changed", "searched", "search_finished", "stopped_at_the_work_limit", "sets_left_unfinished", "thread_points",
                    "seconds_median_before", "seconds_p95_before", "seconds_median_after", "seconds_p95_after")
    with open(out / "cells.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=cell_columns)
        w.writeheader()
        for (fam, n, p, t, _count), cell in zip(cells(), done):
            good = [r for r in cell if r["status"] == "ok"]
            if not good:
                continue
            m = coverage(good)
            w.writerow({"family": fam, "n": n, "p": p, "t": t, "instances": len(good),
                        "exact_before": m["before"]["exact"]["count"], "exact_after": m["after"]["exact"]["count"],
                        "fastest_certified_before": m["before"]["fastest_certified"]["count"], "fastest_certified_after": m["after"]["fastest_certified"]["count"],
                        "fronts_changed": m["fronts_changed"]["count"], "searched": m["search"]["searched"]["count"],
                        "search_finished": m["search"]["finished"]["count"], "stopped_at_the_work_limit": m["search"]["stopped_at_the_work_limit"]["count"],
                        "sets_left_unfinished": m["search"]["with_sets_left_unfinished"]["count"], "thread_points": m["search"]["thread_points"],
                        "seconds_median_before": m["before"]["seconds"]["median"], "seconds_p95_before": m["before"]["seconds"]["p95"],
                        "seconds_median_after": m["after"]["seconds"]["median"], "seconds_p95_after": m["after"]["seconds"]["p95"]})

    fig, axes = C.new_axes(figsize=(9.6, 4.2), ncols=2)
    for ax, family in zip(axes, E15.CROSSED):
        groups = {k.split(", ")[1].rstrip(")"): v for k, v in part_b["by_family_and_r"].items() if family in k}
        labels = sorted(groups, key=int)
        width = 0.38
        for k, arm in enumerate(ARMS):
            shares = [100 * groups[label][arm]["exact"]["share"] for label in labels]
            ax.bar([i + (k - 0.5) * width for i in range(len(labels))], shares, width, color=C.PALETTE[k],
                   label="plans without central flight" if arm == "before" else "with the thread configurations")
            for i, v in enumerate(shares):
                ax.text(i + (k - 0.5) * width, v + 1.5, f"{v:.0f}", ha="center", fontsize=8, color=C.MUTED)
        ax.set_xticks(range(len(labels)), labels)
        ax.set_xlabel("t − p")
        ax.set_ylim(0, 110)
        ax.set_title(f"{family}: fronts certified exact", fontsize=9)
        ax.grid(axis="x", visible=False)
    axes[0].set_ylabel("share of the fronts (%)")
    axes[0].legend(loc="lower left", fontsize=8)
    C.verdict_badge(axes[1], passed, f"{len(problems)} problems, {len(contradictions)} contradictions", loc=(0.99, 0.02))
    figures = C.save_figure(fig, NAME, "thread_configs")

    a_all, b_all = part_a["all"], part_b["all"]
    result = C.Result(
        name=NAME, claim=CLAIM, seed=SEED, passed=passed,
        criterion="on E15's crossed cells with t >= p + 2, where neither run reached the time limit: every point of the solver without the "
                  "thread configurations is weakly dominated with them, a front certified before is the same certified front after, and no "
                  "fastest point or gap certified before, with its two ends still in the front, is uncertified after; a certificate is "
                  "written exactly when the front is reported exact, and neither checker rejects one; zeno drops no plan of a thread "
                  "configuration, a second run repeats the first, and every plan passes a simulator written for E17; no point is better than "
                  "the plan of E18's flow model at an item of its class a, and a front certified after has every such plan; the flow model "
                  "contradicts nothing certified on the sample; the checkers agree on every mutant and none that must be rejected is "
                  "accepted; Example 4.4 of guarantees.md has its front of all plans; no instance fails",
        metrics={"A_e18_class_a": part_a, "B_e15_cells": part_b, "before_arm_against_e20": e20, "truth": truth_by_family, "truth_by_r": truth_by_r,
                 "truth_models": {"fronts": len(jobs_t), "distinct": len(distinct)}, "finished_search_and_a_plan_missing": finished_missing,
                 "mutants": mutants, "fixed_case": fixed, "problems": len(problems), "problem_examples": problems[:20],
                 "contradictions": contradictions[:20], "time_limited": {"instances": limited["instances"], "differences": len(limited["differences"]),
                                                                         "examples": limited["differences"][:10]},
                 "instances_failed": len(failed)},
        sizes={"cells": f"E15's crossed cells with t >= p + 2: n in {sorted({c[1] for c in cells()})}, p in {sorted({c[2] for c in cells()})}, "
                        f"t - p in {sorted({c[3] - c[2] for c in cells()})}; {len(cells()) // len(E15.CROSSED)} cells per family, "
                        f"{len(rows)} instances",
               "draws": "E15's: bench/tools/pool.py draw_one, spec seed 10000 n + 100 p + t, draws 0..N-1",
               "e18": f"its instances with t >= p + 2 are the first draws of the same cells ({len(e18_rows)} instances); {len(items)} items of class a",
               "limits": {"refine_seconds": E15.REFINE_SECONDS, "threads": 1, "zeno_timeout_s": E15.ZENO_TIMEOUT, "checker_timeout_s": E15.CHECK_TIMEOUT,
                          "processes": WORKERS, "thread_work": WORK_LIMIT, "thread_set_work": SET_LIMIT, "probe_factors": list(PROBE_FACTORS)},
               "second_runs": f"the first {SECOND_RUNS} draws of every cell",
               "truth": f"E15's flow cells with t >= p + 2 (n in {list(E15.FLOW_NS)}), the first {TRUTH} draws of each cell, both arms; CP-SAT, one "
                        f"thread, {E15.FLOW_SECONDS} s per model",
               "mutants": f"the first {MUTANT_BASES_PER_CELL} certificates of every cell whose plans are thread configurations that fly between central cities",
               "overrides": {"ZS_E21_DRAWS": CAP, "ZS_E21_NS": os.environ.get("ZS_E21_NS")}},
        tests=["thm-checker-v2-central"],
        hypothesis="For t >= p + 2 the plans that zeno lacks on crossed instances (E18's class a) fly between central cities, and the thread "
                   "configurations of Definition 5.23 are those plans (Theorem 5.24 and Corollary 5.25, machine-checked, which the solver does "
                   "not rely on): a search of them within a work limit finds most of the missing plans on small instances.",
        explanation=f"E18's class a: {a_all['recovered']['count']} of {a_all['items']} items get their plan, {a_all['of_which_certified']['count']} "
                    f"of them certified; of {part_a['fronts']['with_an_item_of_class_a']} fronts that lacked a plan, "
                    f"{part_a['fronts']['every_plan_recovered']} have every plan and {part_a['fronts']['certified_after']} are certified. E15's "
                    f"crossed cells with t >= p + 2: fronts certified {b_all['before']['exact']['count']} -> {b_all['after']['exact']['count']} of "
                    f"{b_all['instances']}, fastest points {b_all['before']['fastest_certified']['count']} -> "
                    f"{b_all['after']['fastest_certified']['count']}; {b_all['fronts_changed']['count']} fronts change. Flow model: "
                    + "; ".join(f"{f}: true front {truth_by_family[f]['before']['true_front']['count']} -> "
                                f"{truth_by_family[f]['after']['true_front']['count']} of {truth_by_family[f]['after']['true_front']['of']}" for f in TRUTH)
                    + f". Run time per instance: median {b_all['before']['seconds']['median']} -> {b_all['after']['seconds']['median']} s, 95% "
                      f"quantile {b_all['before']['seconds']['p95']} -> {b_all['after']['seconds']['p95']} s. Mutants: {mutants['generated']} of "
                      f"{mutants['bases']} certificates, {mutants['must_reject']} that must be rejected, {len(unsound)} accepted. "
                      f"{len(problems)} problems, {len(contradictions)} contradictions.",
        figures=figures, binaries=[C.ZENO, C.LEAN_CHECK],
    )
    result.write()
    write_tables()
    print(f"[{'PASS' if passed else 'FAIL'}] {NAME} ({CLAIM}): {result.explanation}")
    for problem in problems[:20]:
        print("  problem:", problem)
    for c in contradictions[:10]:
        print("  contradiction:", c)
    return 0 if passed else 1


# --- the tables (results/E21_thread_configs/tables.md) ---------------------------------------------------


def pct(s: dict) -> str:
    """A share with its counts. The share is computed from the counts: `share` in summary.json is rounded to 4 digits, and rounding it
    again moves a share such as 76.552% to 76.5%."""
    return "—" if not s or not s["of"] else f"{s['count']:,} of {s['of']:,} ({100 * s['count'] / s['of']:.1f}%)"


def sec(x) -> str:
    return "—" if x is None else f"{x:.3f}"


def natural(groups: dict) -> dict:
    """The groups by their numbers (summary.json sorts its keys as text)."""
    import re
    return dict(sorted(groups.items(), key=lambda kv: [int(x) if x.isdigit() else x for x in re.findall(r"\d+|\D+", kv[0])]))


def coverage_rows(groups: dict, label: str) -> list[str]:
    out = [f"| {label} | Instances | Fronts certified: before | after | Fastest point certified: before | after | Fronts that change | "
           "Seconds, median: before | after | Seconds, 95%: before | after |", "|---|---|---|---|---|---|---|---|---|---|---|"]
    for name, m in natural(groups).items():
        out.append(f"| {name} | {m['instances']:,} | {pct(m['before']['exact'])} | {pct(m['after']['exact'])} | {pct(m['before']['fastest_certified'])} | "
                   f"{pct(m['after']['fastest_certified'])} | {pct(m['fronts_changed'])} | {sec(m['before']['seconds']['median'])} | "
                   f"{sec(m['after']['seconds']['median'])} | {sec(m['before']['seconds']['p95'])} | {sec(m['after']['seconds']['p95'])} |")
    return out


def search_rows(groups: dict, label: str) -> list[str]:
    out = [f"| {label} | Instances | Searched | Finished | Stopped at the work limit | With sets of routes left unfinished | Fronts with a thread "
           "configuration | Search seconds when searched: median | 95% | max |", "|---|---|---|---|---|---|---|---|---|---|"]
    for name, m in natural(groups).items():
        s = m["search"]
        q = s["seconds_when_searched"]
        out.append(f"| {name} | {m['instances']:,} | {pct(s['searched'])} | {pct(s['finished'])} | {pct(s['stopped_at_the_work_limit'])} | "
                   f"{pct(s['with_sets_left_unfinished'])} | {s['fronts_with_a_thread_point']:,} | {sec(q['median'])} | {sec(q['p95'])} | {sec(q['max'])} |")
    return out


def item_rows(groups: dict, label: str) -> list[str]:
    out = [f"| {label} | Items of class a | Plan found | Of which certified | Not found: found with more work | Not found with 100 times the limits |",
           "|---|---|---|---|---|---|"]
    for name, m in natural(groups).items():
        miss = m["not_recovered"]
        more = ", ".join(f"{v} with {k}" for k, v in sorted(miss.items()) if k != "not recovered") or "0"
        out.append(f"| {name} | {m['items']} | {pct(m['recovered'])} | {pct(m['of_which_certified'])} | {more} | {miss.get('not recovered', 0)} |")
    return out


def write_tables() -> None:
    summary = json.loads((C.RESULTS / NAME / "summary.json").read_text())
    m = summary["metrics"]
    a, b = m["A_e18_class_a"], m["B_e15_cells"]
    out = ["# E21: the fronts of t ≥ p + 2 before and after the thread configurations", "",
           "Written by `experiments/E21_thread_configs/run.py` from its results; the numbers are those of `summary.json`.",
           "*Before*: `--switches thread-configs=off`. *After*: the default command. Shares with their counts.", "",
           "## A. E18's items of class a (a plan was missing)", "",
           *item_rows({"all": a["all"]}, ""), "", *item_rows(a["by_family"], "Family"), "", *item_rows(a["by_r"], "t − p"), "",
           *item_rows(a["by_n"], "n"), "", *item_rows(a["by_p"], "p"), "", *item_rows(a["by_position"], "Position"), "",
           f"Fronts with an item of class a: {a['fronts']['with_an_item_of_class_a']}; every plan found on {a['fronts']['every_plan_recovered']}; "
           f"certified before {a['fronts']['certified_before']}, after {a['fronts']['certified_after']}.", ""]
    if a["coverage"]:
        out += [f"E18's instances with t ≥ p + 2 ({a['instances']:,}):", "",
                *coverage_rows({"all": a["coverage"], **a["coverage_by_family"]}, "E18's instances"), ""]
    out += ["## B. E15's crossed cells with t ≥ p + 2", "",
            *coverage_rows({"all": b["all"], "two planes or more": b["two_planes_or_more"], **b["by_family"]}, "Family"), "",
            *coverage_rows(b["by_r"], "t − p"), "", *coverage_rows(b["by_family_and_r"], "(family, t − p)"), "",
            *coverage_rows(b["by_n"], "n"), "", *coverage_rows(b["by_p"], "p"), "",
            "### The search", "",
            *search_rows({"all": b["all"], **b["by_family"]}, "Family"), "", *search_rows(b["by_r"], "t − p"), "", *search_rows(b["by_n"], "n"), "",
            *search_rows(b["by_n_and_r"], "(n, t − p)"), "",
            f"Thread configurations kept: {b['all']['search']['thread_points']:,} points on {b['all']['search']['fronts_with_a_thread_point']:,} fronts, "
            f"{b['all']['search']['thread_points_with_central_flights']:,} of them with flights between central cities. Time in the search and the "
            f"bounds computed again after it, over all instances: {b['all']['search']['seconds_total']:,} s.", "",
            "### Certificates of the default command", "",
            f"{b['checks']['certificates']:,} certificates; {b['checks']['with_a_thread_configuration']:,} state the plan of a thread configuration, "
            f"{b['checks']['with_a_thread_configuration_that_flies_central']:,} of them one that flies between central cities. `zeno check`: "
            f"{b['checks']['cpp']}; Lean `zeno-check`: {b['checks']['lean']}. Exact without certificate: {b['checks']['exact_without_certificate']}; "
            f"certificate without an exact front: {b['checks']['certificate_without_exact']}.",
            f"Second runs with `--plans`: {b['second_runs']['instances']:,} instances, {b['second_runs']['plans_resimulated']:,} plans through E17's "
            f"simulator, {b['second_runs']['plans_with_central_flights']:,} of them with flights between central cities.", ""]
    e20 = m["before_arm_against_e20"]
    if e20:
        out += [f"The before arm against E20's committed after arm (fronts and fastest points certified, cell by cell): the same counts on "
                f"{e20['same_counts']} of {e20['cells_compared']} cells; {e20['different_with_a_run_at_the_time_limit']} differ and have a run that "
                f"reached the time limit, {e20['different']} differ without one.", ""]
    out += ["## T. The flow model of all plans, on a sample", "",
            "| Family | Fronts | The front of all plans: before | after | A plan missing: before | after | Unresolved: before | after | Contradictions |",
            "|---|---|---|---|---|---|---|---|---|"]
    for f, t in m["truth"].items():
        out.append(f"| `{f}` | {t['after']['instances']} | {pct(t['before']['true_front'])} | {pct(t['after']['true_front'])} | {t['before']['plan_missing']} | "
                   f"{t['after']['plan_missing']} | {t['before']['unresolved']} | {t['after']['unresolved']} | "
                   f"{len(t['before']['contradictions']) + len(t['after']['contradictions'])} |")
    out += ["", "| t − p | Family | The front of all plans: before | after |", "|---|---|---|---|"]
    for rr, fams in natural(m["truth_by_r"]).items():
        for f, arms in fams.items():
            out.append(f"| {rr} | `{f}` | {pct(arms['before'])} | {pct(arms['after'])} |")
    out += ["", f"Fronts of the sample where the search finished and the flow model still has a better plan: {len(m['finished_search_and_a_plan_missing'])}.", "",
            f"## C. Mutants of {m['mutants']['bases']} certificates whose plans are thread configurations with central flights", "",
            "| Mutation | Mutants | Must be rejected | Rejected by `zeno check` | Rejected by Lean |", "|---|---|---|---|---|"]
    out += [f"| {name} | {x.get('mutants', 0)} | {x.get('must_reject', 0)} | {x.get('cpp_rejected', 0)} | {x.get('lean_rejected', 0)} |"
            for name, x in m["mutants"]["by_mutation"].items()]
    out += ["", f"Accepted although they must be rejected: {m['mutants']['unsound_acceptances']}. Verdicts that differ between the two checkers: "
                f"{m['mutants']['checker_disagreements']}.", "",
            "## The fixed case and the verdict", "",
            f"Example 4.4 of `guarantees.md`: before {m['fixed_case']['front_before']} (exact: {m['fixed_case']['exact_before']}), after "
            f"{m['fixed_case']['front_after']} (exact: {m['fixed_case']['exact_after']}; checkers {m['fixed_case']['checkers']}).", "",
            f"Problems: {m['problems']}. Contradictions with the flow model: {len(m['contradictions'])}. Instances that failed: {m['instances_failed']}. "
            f"Instances where a run reached the time limit: {m['time_limited']['instances']} ({m['time_limited']['differences']} differences between "
            "the arms there, counted apart).", ""]
    (C.RESULTS / NAME / "tables.md").write_text("\n".join(out))


if __name__ == "__main__":
    sys.exit(main())
