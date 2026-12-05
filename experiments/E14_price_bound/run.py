"""E14, the price bound in the solver, against the flow model of all plans.

Proposition 3.8. Prices mu >= 0 on the flights and a denominator q >= 1 give the weight q c(b) -
mu(a, b) to a flight a -> b. A walk bound V and a route bound rho, checked one flight at a time,
prove that every plan of makespan at most M costs at least ceil((p V(M, C_G) + t rho(C_G)) / q);
with the weights -mu, a positive p V + t rho rules out every plan of makespan at most M. Under the
hub triangles (T) the bounds may be checked on the least table that (T) allows (Theorem 8.10).
`zeno` now searches such prices, on that table, for the gaps of a non-symmetric bracket that no
bound holding for the instance's table certifies, and for its fastest point when neither those
bounds nor the work bound do; certificates name them in the kind `price`.

The test. Draw small non-symmetric instances whose central table satisfies (T), half of them
aligned and half with a crossed pair of cities (d_x < d_y and dbar_y < dbar_x). For each one, run
`zeno --stats-json` with the switch price-bound off (before) and on (after): the points must be the
same, and the verdicts say which gaps and which fastest points the price bound certifies. The truth
comes from the time-expanded integer flow model of doc/theory/checks/flowplan.py, solved by CP-SAT:
the least cost of a plan of makespan at most M_{i+1} - 1 for every gap that the bounds before do not
certify, and whether a plan of makespan at most M_1 - 1 exists for a fastest point they do not
certify. Independently of the solver's targets, the price search itself (zeno::searchPrices, the
code the solver runs, in the probe price_probe.cpp) is asked at every such level for prices that
reach the least cost, and prices that reach the least cost plus one.

(a) The price bound never exceeds the least cost. A violation is any of: a gap certified by prices
    whose least cost is below the bound the solver reports; a fastest point certified by prices
    although a plan of makespan at most M_1 - 1 exists; a probe that finds prices reaching the least
    cost plus one, or an infeasibility proof at a level where a plan exists. One violation fails the
    run.
(b) How many gaps and fastest points zeno certifies now and did not before, and how many fronts
    become exact; every certificate that uses `price` lists T or T+AL and both checkers accept it.
(c) Of the gaps and fastest points that stay uncertified: how many because zeno's plans are worse
    than the truth (a plan of makespan below M_{i+1} costs less than C_i, or a plan is faster than
    M_1: the upper side), and how many because the bound falls short (the lower side); and how many
    of the latter the search reaches with 5000 iterations instead of 1000.
(d) zeno's run time before and after (wall clock, median of 3 runs each, interleaved, in sequence).

Fixed cases: Example 5.10 (d = (1, 3), dbar = (3, 1), c = (6, 1), a central flight of 2, t = 3,
p = 2), whose fastest point zeno cannot certify because central flights give a plan of makespan 8
and cost 15 that zeno does not find; and the instance of Proposition 5.7 (harmful waiting: d = (3,
19), dbar = (3, 11), c = (5, 1), t = 7, p = 4) with a central flight of 16, the least that satisfies
both (T) and (A1-NS), whose front zeno certifies with its own bounds, so the price search does not
run; the probe is asked at every gap level of both.

The models are solved by CP-SAT on one thread each, under a process pool of `ZS_EXPERIMENT_WORKERS`
processes (one solver per process). `ZS_E14_INSTANCES` overrides the sample size (for a quick run).
"""

from __future__ import annotations

import json
import os
import random
import statistics
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import common as C  # noqa: E402

sys.path.insert(0, str(C.CHECKS))
import flowplan as fp  # noqa: E402  (read-only research program; only its CP-SAT model is used)

NAME, CLAIM, SEED = "E14_price_bound", "exp-e14-price-bound", 0
INSTANCES = int(os.environ.get("ZS_E14_INSTANCES", 300))
DMAX, CMAX, TIME_LIMIT, CPSAT_WORKERS, REPEATS = 9, 9, 600, 1, 3
HERE = Path(__file__).resolve().parent
PROBE = C.REPO / "build" / "experiments" / "bin" / "price_probe"
CORE = C.REPO / "build" / "release" / "libzeno_core.a"
ITERATIONS, MORE_ITERATIONS = 1000, 5000

EX510 = {"name": "Example 5.10", "family": "crossed", "d": [1, 3], "db": [3, 1], "c": [6, 1], "D": [[0, 2], [2, 0]],
         "t": 3, "p": 2, "tight": True}
PROP57 = {"name": "Proposition 5.7", "family": "aligned", "d": [3, 19], "db": [3, 11], "c": [5, 1], "D": [[0, 16], [16, 0]],
          "t": 7, "p": 4, "tight": True}


# --- instances -------------------------------------------------------------------------------------


def tri_lower(d, db):
    """The least central table that (T) allows: max(|d_i - d_j|, |dbar_i - dbar_j|)."""
    n = len(d)
    return [[max(abs(d[i] - d[j]), abs(db[i] - db[j])) for j in range(n)] for i in range(n)]


def crossed_pairs(d, db):
    n = len(d)
    return [(i, j) for i in range(n) for j in range(n) if d[i] < d[j] and db[j] < db[i]]


def draw(rng, family):
    """A non-symmetric instance whose central table satisfies (T): aligned, or with a crossed pair.

    Each central flight is the least that (T) allows (at least 1, as flowplan needs), plus 0 for a
    tight table (half of them) or 0..3 otherwise."""
    while True:
        n = rng.choice((2, 2, 3, 3, 4))
        p = rng.randint(1, 3)
        t = rng.randint(1, 2) if p == 1 else min(5, rng.randint(p, p + 3))  # one plane: t <= 2, as E13
        d = [rng.randint(1, DMAX) for _ in range(n)]
        db = [rng.randint(1, DMAX) for _ in range(n)]
        if family == "aligned":
            d.sort()
            db.sort()
        if d == db or bool(crossed_pairs(d, db)) != (family == "crossed"):
            continue
        tight = rng.random() < 0.5
        low = tri_lower(d, db)
        D = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                D[i][j] = D[j][i] = max(1, low[i][j]) + (0 if tight else rng.randint(0, 3))
        c = [rng.randint(0, CMAX) for _ in range(n)]
        return {"family": family, "d": d, "db": db, "c": c, "D": D, "t": t, "p": p, "tight": tight}


def write_data(path: Path, job) -> list[str]:
    rows = [job["d"], job["db"], job["c"]]
    text = "\n".join(" ".join(map(str, row)) for row in rows) + "\n"
    text += "central\n" + "\n".join(" ".join(map(str, row)) for row in job["D"]) + "\n"
    path.write_text(text)
    return ["-n", str(len(job["d"])), "-t", str(job["t"]), "-p", str(job["p"]), "-d", str(path)]


# --- zeno before and after (in sequence, for the timings) ------------------------------------------


def verdicts(data):
    """The facts of a --stats-json record of a non-symmetric bracket."""
    gaps = [{"interval": g["makespan_interval"], "cost": g["cost_to_beat"], "kind": g["kind"], "certified": g["certified"],
             "price_bound": None if g.get("price") is None else g["price"]["bound"]} for g in data["gaps"]]
    return {"front": [[pt["cost"], pt["makespan"]] for pt in data["front"]], "gaps": gaps,
            "fastest_certified": data["fastest"]["certified"], "fastest_kind": data["fastest"]["kind"],
            "exact": data["certified"], "price_search": data.get("price_search"),
            "flights": data["flights"]}


# The experiment measures zeno's bounds on the points of the plans without central flight, as the solver was
# when it was run. Since then zeno also flies central flights when t = p + 1 (the run configurations, measured
# in E17) and when t >= p + 2 (the thread configurations, measured in E21); the switches keep them out, so that
# a rerun repeats the committed results.
PLANS = ["--switches", "run-configs=off,thread-configs=off"]


def run_zeno(job):
    """zeno with price-bound off and on, REPEATS times each, interleaved: the verdicts, the wall
    times, and the certificate of the run with prices when it writes one."""
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        args = write_data(tmp / "instance.dat", job)
        out, times = {}, {"before": [], "after": []}
        for _ in range(REPEATS):
            for name, extra in (("before", ["--switches", "price-bound=off,run-configs=off,thread-configs=off"]), ("after", PLANS)):
                path = tmp / f"{name}.json"
                start = time.perf_counter()
                r = subprocess.run([str(C.ZENO), *args, *extra, "--stats-json", str(path)], capture_output=True, text=True,
                                   timeout=600)
                times[name].append(time.perf_counter() - start)
                if r.returncode != 0:
                    raise RuntimeError(f"zeno failed: {r.stderr.strip()}")
                out[name] = (r.stdout, json.loads(path.read_text()))
        if out["before"][0] != out["after"][0]:
            raise RuntimeError("the price bound changed zeno's points")
        cert = tmp / "front.cert"
        w = subprocess.run([str(C.ZENO), *args, *PLANS, "--certificate", str(cert)], capture_output=True, text=True, timeout=600)
        text = cert.read_text() if w.returncode == 0 and cert.exists() else None
        return {"before": verdicts(out["before"][1]), "after": verdicts(out["after"][1]),
                "seconds_before": statistics.median(times["before"]), "seconds_after": statistics.median(times["after"]),
                "price_seconds": out["after"][1].get("price_search", {}).get("seconds"), "certificate": text}


def check_both(text: str, tmp: Path):
    path = tmp / "checked.cert"
    path.write_text(text)
    out = {}
    for name, cmd in (("cpp", [str(C.ZENO), "check", str(path)]), ("lean", [str(C.LEAN_CHECK), str(path)])):
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
        out[name] = {"accepted": r.returncode == 0, "output": r.stdout.strip().splitlines()[0] if r.stdout.strip() else ""}
    return out


# --- the truth (CP-SAT) and the probe --------------------------------------------------------------


def least_cost(job, M):
    """The least cost of a plan of makespan at most M (flow model of flowplan.py, CP-SAT, one thread),
    or None if no plan exists; the plan found is re-simulated by flowplan's simulator."""
    if M < 0:
        return None
    d, db, c, D, t, p = job["d"], job["db"], job["c"], job["D"], job["t"], job["p"]
    r = fp._solve_cpsat(d, db, c, D, t, p, M, TIME_LIMIT, workers=CPSAT_WORKERS)
    if r is None:
        return None
    cost, routes, journeys = r
    sim_cost, sim_makespan = fp.simulate(d, db, c, D, t, p, routes, journeys)
    if sim_cost != cost or sim_makespan > M:
        raise RuntimeError(f"the simulator gives ({sim_cost}, {sim_makespan}) for a plan of cost {cost} within {M}")
    return cost


def probe(job, queries, iterations=ITERATIONS):
    """The price search of the solver at the given queries (gap:LEVEL:TARGET, fast:LEVEL)."""
    if not queries:
        return []
    args = [",".join(map(str, job["d"])), ",".join(map(str, job["db"])), ",".join(map(str, job["c"])), str(job["t"]),
            str(job["p"]), str(iterations)]
    r = subprocess.run([str(PROBE), *args, *queries], capture_output=True, text=True, timeout=1200)
    if r.returncode != 0:
        raise RuntimeError(f"price_probe failed: {r.stderr.strip()}")
    rows = []
    for line in r.stdout.splitlines():
        f = line.split()
        if f[0] == "gap":
            rows.append({"level": int(f[1]), "target": int(f[2]), "found": f[3] == "found",
                         "bound": None if f[4] == "-" else (float("inf") if f[4] == "inf" else int(f[4]))})
        else:
            rows.append({"level": int(f[1]), "found": f[2] == "found"})
    return rows


# --- one instance (in the pool) --------------------------------------------------------------------


def evaluate(job):
    started = time.time()
    out = dict(job)
    try:
        z = job["zeno"]
        before, after = z["before"], z["after"]
        violations, gaps = [], []
        # The gaps the bounds before do not certify: the price search ran on them.
        for i, (gb, ga) in enumerate(zip(before["gaps"], after["gaps"])):
            if gb["certified"]:
                continue
            M = ga["interval"][1] - 1
            truth = least_cost(job, M)
            if truth is None:
                raise RuntimeError(f"no plan within {M}, but zeno has one of makespan {ga['interval'][0]}")
            rows = probe(job, [f"gap:{M}:{truth}", f"gap:{M}:{truth + 1}"])
            g = {"index": i, "level": M, "cost": ga["cost"], "truth": truth, "certified_after": ga["certified"],
                 "kind_after": ga["kind"], "price_bound": ga["price_bound"], "probe_reaches_truth": rows[0]["found"],
                 "probe_bound": rows[0]["bound"]}
            if ga["price_bound"] is not None and float(ga["price_bound"]) > truth:
                violations.append(f"gap {i}: the solver's price bound {ga['price_bound']} exceeds the least cost {truth}")
            if rows[0]["found"] and rows[0]["bound"] > truth:
                violations.append(f"gap {i}: the probe's bound {rows[0]['bound']} exceeds the least cost {truth}")
            if rows[1]["found"]:
                violations.append(f"gap {i}: the probe reaches {truth + 1} above the least cost {truth}")
            if not ga["certified"]:
                g["side"] = "upper" if truth < ga["cost"] else "lower"
                if g["side"] == "lower":
                    g["reached_with_more_iterations"] = probe(job, [f"gap:{M}:{ga['cost']}"], MORE_ITERATIONS)[0]["found"]
            gaps.append(g)
        fastest = None
        if not before["fastest_certified"]:
            M0 = after["front"][0][1]
            truth = least_cost(job, M0 - 1)
            rows = probe(job, [f"fast:{M0 - 1}"])
            fastest = {"level": M0 - 1, "plan_exists": truth is not None, "truth": truth, "certified_after": after["fastest_certified"],
                       "kind_after": after["fastest_kind"], "probe_found": rows[0]["found"]}
            if truth is not None and after["fastest_kind"] == "price":
                violations.append(f"fastest: certified by prices although a plan of makespan {M0 - 1} costs {truth}")
            if truth is not None and rows[0]["found"]:
                violations.append(f"fastest: the probe proves no plan within {M0 - 1}, but one costs {truth}")
            if not after["fastest_certified"]:
                fastest["side"] = "upper" if truth is not None else "lower"
        out.update(gaps_checked=gaps, fastest_checked=fastest, violations=violations)
        # Certificates that use the price bound: T or T+AL, and both checkers accept them.
        text = z["certificate"]
        uses_price = text is not None and (" price " in text or "\nfastest price" in text)
        out.update(certificate_written=text is not None, price_certificate=uses_price)
        if uses_price:
            listed = next(ln for ln in text.splitlines() if ln.startswith("assume")).split()[1:]
            with tempfile.TemporaryDirectory() as tmp:
                out.update(listed=listed, checkers=check_both(text, Path(tmp)))
        out["status"] = "ok"
    except Exception as e:  # a solver failure or a time limit: the instance is not counted
        out.update(status="unresolved", error=f"{type(e).__name__}: {e}")
    out["seconds"] = round(time.time() - started, 2)
    out.pop("zeno", None)
    out["zeno"] = {k: job["zeno"][k] for k in ("before", "after", "seconds_before", "seconds_after", "price_seconds")} if "zeno" in job else None
    return out


def fixed_case(job):
    """Every gap level of a fixed case: the least cost, and what the probe reaches."""
    out = dict(job)
    try:
        z = job["zeno"]
        rows = []
        for g in z["after"]["gaps"]:
            M = g["interval"][1] - 1
            truth = least_cost(job, M)
            pr = probe(job, [f"gap:{M}:{truth}", f"gap:{M}:{truth + 1}", f"gap:{M}:{g['cost']}"])
            rows.append({"level": M, "cost": g["cost"], "truth": truth, "kind": g["kind"], "certified": g["certified"],
                         "probe_reaches_truth": pr[0]["found"], "probe_above_truth": pr[1]["found"],
                         "probe_reaches_cost": pr[2]["found"]})
        M0 = z["after"]["front"][0][1]
        fast_truth = least_cost(job, M0 - 1)
        out.update(levels=rows, fastest_level=M0 - 1, fastest_truth=fast_truth,
                   fastest_probe=probe(job, [f"fast:{M0 - 1}"])[0]["found"], status="ok")
    except Exception as e:
        out.update(status="unresolved", error=f"{type(e).__name__}: {e}")
    out["zeno"] = {k: job["zeno"][k] for k in ("before", "after", "seconds_before", "seconds_after")}
    return out


# --- main ------------------------------------------------------------------------------------------


def build_probe() -> Path:
    src = HERE / "price_probe.cpp"
    if not PROBE.exists() or PROBE.stat().st_mtime < max(src.stat().st_mtime, CORE.stat().st_mtime):
        PROBE.parent.mkdir(parents=True, exist_ok=True)
        cxx = os.environ.get("CXX", "c++")
        subprocess.run([cxx, "-std=c++20", "-O2", f"-I{C.REPO / 'include'}", str(src), str(CORE), "-o", str(PROBE), "-pthread"],
                       check=True)
    return PROBE


def share(k, n):
    lo, hi = C.wilson(k, n)
    return {"count": k, "of": n, "share": round(k / n, 4) if n else None, "wilson95": [round(lo, 4), round(hi, 4)]}


def certified_gaps(v):
    return sum(g["certified"] for g in v["gaps"])


def main() -> int:
    C.require_zeno()
    C.require_lean()
    build_probe()
    rng = random.Random(SEED)
    jobs = [draw(rng, "aligned" if k % 2 == 0 else "crossed") for k in range(INSTANCES)]
    fixed = [dict(EX510), dict(PROP57)]
    print(f"zeno before and after on {len(jobs) + len(fixed)} instances, {REPEATS} runs each, in sequence", flush=True)
    for job in jobs + fixed:
        try:
            job["zeno"] = run_zeno(job)
        except Exception as e:
            job["zeno_error"] = f"{type(e).__name__}: {e}"
    runnable = [j for j in jobs if "zeno" in j]
    done = [dict(j, status="unresolved", error=j["zeno_error"]) for j in jobs if "zeno" not in j]
    with ProcessPoolExecutor(max_workers=max(1, C.WORKERS // CPSAT_WORKERS)) as pool:
        fixed_done = list(pool.map(fixed_case, fixed, chunksize=1))
        for r in pool.map(evaluate, runnable, chunksize=1):
            done.append(r)
            if r.get("violations"):
                print(f"  VIOLATION: {r['violations']}", flush=True)
            if len(done) % 25 == 0:
                print(f"  {len(done)} / {len(jobs)} instances, {sum(bool(x.get('violations')) for x in done)} with a violation",
                      flush=True)
    ok = [r for r in done if r["status"] == "ok"]
    unresolved = [r for r in done if r["status"] != "ok"]
    violations = [r for r in ok if r["violations"]]
    price_certs = [r for r in ok if r.get("price_certificate")]
    bad_certs = [r for r in price_certs if not (("T" in r["listed"] or "T+AL" in r["listed"])
                                                and r["checkers"]["cpp"]["accepted"] and r["checkers"]["lean"]["accepted"])]

    # Fixed cases.
    ex, pr = fixed_done
    ex_ok = (ex["status"] == "ok" and ex["zeno"]["after"]["front"] == [[4, 10]] and not ex["zeno"]["after"]["fastest_certified"]
             and ex["fastest_truth"] == 15 and not ex["fastest_probe"] and ex["levels"] == [])
    ex_probe_rows = probe(EX510, ["gap:9:15", "gap:9:16"]) if ex["status"] == "ok" else []
    ex_ok = ex_ok and ex_probe_rows[0]["found"] and not ex_probe_rows[1]["found"]
    pr_ok = (pr["status"] == "ok" and pr["zeno"]["after"]["exact"] and pr["zeno"]["before"]["exact"]
             and pr["zeno"]["after"]["price_search"]["gaps_tried"] == 0
             and all(not row["probe_above_truth"] for row in pr["levels"]))
    harmful = [row for row in pr.get("levels", []) if row["level"] == 73]

    def family(name):
        return [r for r in ok if r["family"] == name]

    by_family = {}
    for name in ("aligned", "crossed", "all"):
        rs = ok if name == "all" else family(name)
        n = len(rs)
        gaps = sum(len(r["zeno"]["after"]["gaps"]) for r in rs)
        before_gaps = sum(certified_gaps(r["zeno"]["before"]) for r in rs)
        after_gaps = sum(certified_gaps(r["zeno"]["after"]) for r in rs)
        tried = [g for r in rs for g in r["gaps_checked"]]
        fast_tried = [r["fastest_checked"] for r in rs if r["fastest_checked"]]
        open_after = [g for g in tried if not g["certified_after"]]
        fast_open = [f for f in fast_tried if not f["certified_after"]]
        by_family[name] = {
            "instances": n,
            "gaps": gaps,
            "gaps_certified_before": before_gaps,
            "gaps_certified_after": after_gaps,
            "gaps_certified_now_not_before": share(after_gaps - before_gaps, gaps - before_gaps),
            "fastest_certified_before": sum(r["zeno"]["before"]["fastest_certified"] for r in rs),
            "fastest_certified_after": sum(r["zeno"]["after"]["fastest_certified"] for r in rs),
            "fastest_certified_now_not_before": share(sum(f["certified_after"] for f in fast_tried), len(fast_tried)),
            "exact_before": sum(r["zeno"]["before"]["exact"] for r in rs),
            "exact_after": sum(r["zeno"]["after"]["exact"] for r in rs),
            "exact_now_not_before": share(sum(r["zeno"]["after"]["exact"] and not r["zeno"]["before"]["exact"] for r in rs), n),
            "gaps_open_after": len(open_after),
            "gaps_open_upper_side": sum(g["side"] == "upper" for g in open_after),
            "gaps_open_lower_side": sum(g["side"] == "lower" for g in open_after),
            "gaps_lower_side_reached_with_5000_iterations": sum(bool(g.get("reached_with_more_iterations")) for g in open_after),
            "fastest_open_after": len(fast_open),
            "fastest_open_upper_side": sum(f["side"] == "upper" for f in fast_open),
            "fastest_open_lower_side": sum(f["side"] == "lower" for f in fast_open),
            "probe_reaches_least_cost": share(sum(g["probe_reaches_truth"] for g in tried), len(tried)),
            "fastest_probe_proves_infeasible_where_true": share(sum(f["probe_found"] for f in fast_tried if not f["plan_exists"]),
                                                                sum(not f["plan_exists"] for f in fast_tried)),
        }

    def timing(rs):
        b = [r["zeno"]["seconds_before"] for r in rs]
        a = [r["zeno"]["seconds_after"] for r in rs]
        ratios = sorted(x / y for x, y in zip(a, b) if y > 0)
        price = [r["zeno"]["price_seconds"] or 0.0 for r in rs]
        q = lambda xs, f: round(sorted(xs)[min(len(xs) - 1, int(f * len(xs)))], 4) if xs else None
        return {"total_before_s": round(sum(b), 3), "total_after_s": round(sum(a), 3),
                "median_before_s": q(b, 0.5), "median_after_s": q(a, 0.5), "p90_before_s": q(b, 0.9), "p90_after_s": q(a, 0.9),
                "max_before_s": round(max(b), 4) if b else None, "max_after_s": round(max(a), 4) if a else None,
                "median_ratio_after_over_before": q(ratios, 0.5), "p90_ratio": q(ratios, 0.9),
                "price_phase_total_s": round(sum(price), 3), "price_phase_max_s": round(max(price), 4) if price else None}

    passed = (not violations and not unresolved and not bad_certs and ex_ok and pr_ok and len(ok) == INSTANCES)
    metrics = {
        "instances_drawn": len(done), "resolved": len(ok), "unresolved": len(unresolved),
        "instances_with_violation": len(violations),
        "gap_levels_checked": sum(len(r["gaps_checked"]) for r in ok),
        "fastest_levels_checked": sum(1 for r in ok if r["fastest_checked"]),
        "by_family": by_family,
        "price_certificates": {"written": len(price_certs), "accepted_by_both_checkers": len(price_certs) - len(bad_certs),
                               "listing_T": sum("T" in r["listed"] for r in price_certs),
                               "listing_T+AL": sum("T+AL" in r["listed"] for r in price_certs)},
        "timing": {"all": timing(ok), "aligned": timing(family("aligned")), "crossed": timing(family("crossed"))},
        "fixed_cases": {
            "example_5_10": {"ok": ex_ok, "front": ex["zeno"]["after"]["front"],
                             "fastest_certified": ex["zeno"]["after"]["fastest_certified"],
                             "plan_within_9": ex.get("fastest_truth"), "probe_reaches_15_at_9": bool(ex_probe_rows and ex_probe_rows[0]["found"]),
                             "probe_reaches_16_at_9": bool(ex_probe_rows and ex_probe_rows[1]["found"]),
                             "price_search": ex["zeno"]["after"]["price_search"]},
            "proposition_5_7": {"ok": pr_ok, "front": pr["zeno"]["after"]["front"], "exact": pr["zeno"]["after"]["exact"],
                                "kinds": [g["kind"] for g in pr["zeno"]["after"]["gaps"]],
                                "levels": pr.get("levels"), "harmful_waiting_gap": harmful,
                                "price_search": pr["zeno"]["after"]["price_search"]},
        },
        "violation_list": [{k: r[k] for k in ("family", "d", "db", "c", "D", "t", "p", "violations")} for r in violations[:20]],
        "unresolved_list": [{k: r.get(k) for k in ("family", "d", "db", "c", "D", "t", "p", "error")} for r in unresolved[:10]],
        "bad_certificate_list": [{k: r.get(k) for k in ("family", "d", "db", "c", "D", "t", "p", "listed", "checkers")}
                                 for r in bad_certs[:10]],
        "instances": [{k: r.get(k) for k in ("family", "d", "db", "c", "D", "t", "p", "tight", "gaps_checked", "fastest_checked",
                                             "price_certificate", "listed", "status", "error", "seconds")}
                      | {"exact_before": r["zeno"]["before"]["exact"] if r.get("zeno") else None,
                         "exact_after": r["zeno"]["after"]["exact"] if r.get("zeno") else None,
                         "seconds_before": r["zeno"]["seconds_before"] if r.get("zeno") else None,
                         "seconds_after": r["zeno"]["seconds_after"] if r.get("zeno") else None} for r in done],
    }
    a, x = by_family["all"], by_family["crossed"]
    result = C.Result(
        name=NAME, claim=CLAIM, seed=SEED, passed=passed,
        criterion=f"on {INSTANCES} non-symmetric instances whose central tables satisfy (T), half aligned and half with a "
                  "crossed pair: no price bound that zeno reports, and no price bound that its search finds at the least "
                  "cost plus one, exceeds the least cost of a plan within the level (flow model of flowplan.py, CP-SAT); no "
                  "fastest point is certified by prices, and no infeasibility proof is found, at a level where a plan "
                  "exists; no model is left unsolved; every certificate that uses `price` lists T or T+AL and both "
                  "checkers accept it; on Example 5.10 the fastest point stays uncertified (a plan of makespan 8 exists) "
                  "and the search reaches 15 at level 9 but not 16; on Proposition 5.7 the front is exact without the "
                  "price search and the search never exceeds the least cost",
        metrics=metrics,
        sizes={"instances": f"{INSTANCES} random non-symmetric instances, alternately aligned (d and dbar sorted alike) and "
                            f"with a crossed pair; n in 2..4, p in 1..3, t in 1..2 for one plane and p..min(p+3, 5) "
                            f"otherwise, d and dbar in [1,{DMAX}], c in [0,{CMAX}]; central flights max(1, the least that "
                            "(T) allows), plus 0 (tight, half) or 0..3",
               "fixed_cases": "Example 5.10; Proposition 5.7 with a central flight of 16",
               "reference": f"flow model of flowplan.py with central flights, least cost within the level, CP-SAT on "
                            f"{CPSAT_WORKERS} thread, time limit {TIME_LIMIT} s per model, plans re-simulated by "
                            "flowplan.simulate",
               "probe": f"zeno::searchPrices ({ITERATIONS} iterations, {MORE_ITERATIONS} for the gaps that stay open on "
                        "the lower side), without the work budget",
               "timing": f"zeno wall time, median of {REPEATS} runs with price-bound off and on, interleaved, in sequence"},
        tests=["prop-price-bound", "thm-checker-v2-price"],
        hypothesis="Proposition 3.8 and Theorem 8.10: prices verified on the least table that (T) allows bound the cost of "
                   "every plan within the level, for every central table under (T); zeno's price search certifies the gaps "
                   "and fastest points it reaches, and only those.",
        explanation=f"{len(ok)} instances resolved: {len(violations)} with a violation. Gaps certified "
                    f"{a['gaps_certified_before']} -> {a['gaps_certified_after']} of {a['gaps']} "
                    f"({x['gaps_certified_before']} -> {x['gaps_certified_after']} of {x['gaps']} crossed); fastest points "
                    f"{a['fastest_certified_before']} -> {a['fastest_certified_after']}; exact fronts {a['exact_before']} -> "
                    f"{a['exact_after']}. Open after: {a['gaps_open_upper_side']} gaps on the upper side, "
                    f"{a['gaps_open_lower_side']} on the lower side; fastest points {a['fastest_open_upper_side']} upper, "
                    f"{a['fastest_open_lower_side']} lower. Evidence on tiny instances; Proposition 3.8 and Theorem 8.10 "
                    "are proved in Lean.",
        binaries=[C.ZENO, C.LEAN_CHECK, PROBE],
    )
    result.write()
    return C.announce(result)


if __name__ == "__main__":
    sys.exit(main())
