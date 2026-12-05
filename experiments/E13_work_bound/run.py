"""E13, the work bound on the fastest makespan, against the flow model of all plans.

Proposition 3.7. A potential gives 0 to C_I, phi_i to central city i and Phi to C_G, and changes by
at most a flight's duration along every flight. Every feasible plan with makespan M then has
p M >= (2t - p) Phi, so M >= W = ceil((2t - p) Phi / p). `zeno` knows the central table of its
instance, so it takes Phi the shortest route from C_I to C_G in it (and phi_i the shortest route to
i, capped at Phi). It now uses W as a lower bound on the fastest makespan next to its other bounds,
and counts its fastest point as certified when its fastest plan takes W. Under the hub triangles
(T), which the triangle inequality implies, Phi = min_i (d_i + dbar_i), the value a certificate can
state (kind `fastest work`, token T, Theorem 8.9).

The test. Draw small non-symmetric instances whose central table satisfies the triangle inequality,
half of them aligned (the two hubs rank the cities alike) and half with a crossed pair of cities
(d_x < d_y and dbar_y < dbar_x), where Theorem 5.12 does not apply. For each one, run `zeno --stats`
and read W, lemma R's bound, the bound of the bracket that holds for the instance (lemma R's unless
the table gives schedulable domination, (A1-NS) or (T) with aligned durations), and the makespan of
zeno's fastest plan. Then compute the fastest makespan F of ALL plans, central flights included,
with the time-expanded integer flow model of doc/theory/checks/flowplan.py, solved by CP-SAT as a
feasibility problem: no plan of makespan at most W - 1, a plan of makespan at most zeno's fastest,
and bisection in between (feasibility is monotone in M). The plan found at F is re-simulated by
flowplan's simulator, which shares no code with the model.

(a) W <= F on every instance. One violation is an error of the theory or of the solver: the run
    fails and lists it.
(b) How often W = F (W is attained).
(c) How often zeno's fastest point is certified now and was not before: W reaches zeno's fastest
    makespan and the bracket's own bound does not. On these, zeno's certificate, when it writes
    one, must have `fastest work` and list T, and both checkers must accept it.
(d) On crossed instances, the bracket on the fastest makespan before ([bracket bound, zeno's
    fastest]) and after ([max(bracket bound, W), zeno's fastest]).

Fixed case: the instance of Example 5.10 (d = (1, 3), dbar = (3, 1), c = (6, 1), a central flight
of 2, t = 3, p = 2): W = 8, zeno's fastest plan takes 10, and the flow model finds 8.

Pass: no violation, no model left unsolved, every certificate with `fastest work` lists T and is
accepted by both checkers, and the fixed case behaves as stated. Evidence on tiny instances; the
bound is proved in Lean (Proposition 3.7).

The models are solved by CP-SAT on one thread each, under a process pool of `ZS_EXPERIMENT_WORKERS`
processes (one solver per process: HiGHS and OR-Tools crash together). `ZS_E13_INSTANCES`
overrides the sample size (for a quick run).
"""

from __future__ import annotations

import os
import random
import re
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

NAME, CLAIM, SEED = "E13_work_bound", "exp-e13-work-bound", 0
INSTANCES = int(os.environ.get("ZS_E13_INSTANCES", 300))
DMAX, CMAX, TIME_LIMIT, CPSAT_WORKERS = 9, 9, 600, 1

EX510 = {"name": "Example 5.10", "d": [1, 3], "db": [3, 1], "c": [6, 1], "D": [[0, 2], [2, 0]], "t": 3, "p": 2,
         "family": "crossed"}

STATS = re.compile(r"work bound: Phi (\d+), W (\d+), one-city Phi (\d+), one-city W (\d+), lemma R (\d+), bracket (\d+), "
                   r"lower (\d+), fastest achieved (\d+), certifies (yes|no), needed (yes|no)")
FLIGHTS = re.compile(r"flights: A1-NS (yes|no), T (yes|no), aligned (yes|no), crossed pairs (\d+), route (\S+)")


# --- instances -------------------------------------------------------------------------------------


def crossed_pairs(d, db):
    """Pairs of cities that the two hubs rank in opposite order."""
    n = len(d)
    return [(i, j) for i in range(n) for j in range(n) if d[i] < d[j] and db[j] < db[i]]


def central(rng, d, db, tight):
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


def triangle_ok(d, db, D):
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


def draw(rng, family):
    """A non-symmetric instance within the triangle inequality: aligned, or with a crossed pair."""
    while True:
        n = rng.choice((2, 2, 3, 3, 4))
        p = rng.randint(1, 3)
        # One plane flies all 2t - 1 segments in a row: its models are the slowest, so t <= 2 there.
        t = rng.randint(1, 2) if p == 1 else min(5, rng.randint(p, p + 3))
        d = [rng.randint(1, DMAX) for _ in range(n)]
        db = [rng.randint(1, DMAX) for _ in range(n)]
        if family == "aligned":
            d.sort()
            db.sort()
        if d == db or bool(crossed_pairs(d, db)) != (family == "crossed"):
            continue
        tight = rng.random() < 0.5
        D = central(rng, d, db, tight)
        if D is None or not triangle_ok(d, db, D):
            continue
        c = [rng.randint(0, CMAX) for _ in range(n)]
        return {"family": family, "d": d, "db": db, "c": c, "D": D, "t": t, "p": p, "tight": tight}


# --- zeno and the two checkers ---------------------------------------------------------------------


def write_data(path: Path, job) -> list[str]:
    """The data file `zeno -d` reads (d, dbar, c, then the central table) and the instance arguments."""
    rows = [job["d"], job["db"], job["c"]]
    text = "\n".join(" ".join(map(str, row)) for row in rows) + "\n"
    text += "central\n" + "\n".join(" ".join(map(str, row)) for row in job["D"]) + "\n"
    path.write_text(text)
    return ["-n", str(len(job["d"])), "-t", str(job["t"]), "-p", str(job["p"]), "-d", str(path)]


# The experiment measures zeno's bounds on the points of the plans without central flight, as the solver was
# when it was run. Since then zeno also flies central flights when t = p + 1 (the run configurations, measured
# in E17) and when t >= p + 2 (the thread configurations, measured in E21); the switches keep them out, so that
# a rerun repeats the committed results.
PLANS = ["--switches", "run-configs=off,thread-configs=off"]


def run_zeno(job, tmp: Path):
    """zeno's points and the facts of its --stats report; then its certificate (None if it writes none).

    The two runs are separate: when no certificate can be written, zeno stops before its stats."""
    args = write_data(tmp / "instance.dat", job)
    out = subprocess.run([str(C.ZENO), *args, *PLANS, "--stats"], capture_output=True, text=True, timeout=600)
    if out.returncode != 0:
        raise RuntimeError(f"zeno failed: {out.stderr.strip()}")
    m, f = STATS.search(out.stderr), FLIGHTS.search(out.stderr)
    if not m or not f:
        raise RuntimeError("zeno's report has no work bound or flights line")
    keys = ("phi", "W", "hub_phi", "hub_W", "lemma_R", "bracket", "lower", "zeno_fastest")
    facts = dict(zip(keys, map(int, m.groups()[:8])))
    facts.update(certifies=m.group(9) == "yes", needed=m.group(10) == "yes", a1ns=f.group(1) == "yes",
                 T=f.group(2) == "yes", aligned=f.group(3) == "yes", crossed_pairs=int(f.group(4)), route=f.group(5),
                 fastest_certified="fastest makespan certified" in out.stderr, exact="the front is exact" in out.stderr,
                 zeno_front=sorted(C.parse_front(out.stdout), key=lambda pt: pt[1]))
    cert = tmp / "front.cert"
    cert.unlink(missing_ok=True)
    w = subprocess.run([str(C.ZENO), *args, *PLANS, "--certificate", str(cert)], capture_output=True, text=True, timeout=600)
    text = cert.read_text() if w.returncode == 0 and cert.exists() else None
    return facts, text


def check_both(text: str, tmp: Path):
    """The verdicts of `zeno check` (C++) and `zeno-check` (Lean) on a certificate, with their output."""
    path = tmp / "checked.cert"
    path.write_text(text)
    out = {}
    for name, cmd in (("cpp", [str(C.ZENO), "check", str(path)]), ("lean", [str(C.LEAN_CHECK), str(path)])):
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
        out[name] = {"accepted": r.returncode == 0, "output": r.stdout.strip()}
    return out


# --- the flow model (CP-SAT, feasibility) ----------------------------------------------------------


def cpsat_plan(d, db, table, t, p, M):
    """A plan of makespan at most M in the flow model of flowplan.py, or None if there is none.

    Same variables and constraints as `flowplan._solve_cpsat`, without its objective: only whether
    a plan exists matters here. One thread (flowplan's own call uses 8, too many under a pool)."""
    from ortools.sat.python import cp_model

    n, arcs, out_arcs, in_arcs, nodes = fp._structure(d, db, table, t, p, M)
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
    solver.parameters.max_time_in_seconds = TIME_LIMIT
    solver.parameters.num_workers = CPSAT_WORKERS
    status = solver.Solve(m)
    if status == cp_model.INFEASIBLE:
        return None
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        raise RuntimeError(f"CP-SAT did not finish (M = {M})")
    return fp._finish(n, arcs, [solver.Value(v) for v in y], [solver.Value(v) for v in z], [0] * n, t, p, M)


def flow_fastest(job, W, upper):
    """The fastest makespan F of all plans of `job`, central flights included, and the models solved.

    `W - 1` is tested first: a plan there is a violation of (a), returned as F = the least feasible
    makespan found below W. Otherwise F is the least feasible M in [W, upper], `upper` being the
    makespan of zeno's fastest plan, which must be feasible."""
    d, db, t, p, D = job["d"], job["db"], job["t"], job["p"], job["D"]
    plans, models = {}, 0

    def feasible(M):
        nonlocal models
        if M < 0:
            return False
        if M not in plans:
            models += 1
            plans[M] = cpsat_plan(d, db, D, t, p, M)
        return plans[M] is not None

    if not feasible(upper):
        raise RuntimeError(f"the flow model has no plan within zeno's fastest makespan {upper}")
    lo, hi = W - 1, upper  # invariant: no plan within lo (if lo >= W - 1 was tested), a plan within hi
    if feasible(W - 1):
        lo, hi = -1, W - 1  # a violation: find the least makespan below W
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if feasible(mid):
            hi = mid
        else:
            lo = mid
    _, routes, journeys = plans[hi]
    cost, makespan = fp.simulate(d, db, [0] * len(d), D, t, p, routes, journeys)
    if makespan != hi:
        raise RuntimeError(f"the simulator gives makespan {makespan}, the model {hi}")
    central_legs = sum(1 for legs in routes for (a, b, _, _) in legs if 1 <= a <= len(d) and 1 <= b <= len(d))
    return hi, central_legs, models


# --- one instance ----------------------------------------------------------------------------------


def evaluate(job):
    started = time.time()
    out = dict(job)
    try:
        with tempfile.TemporaryDirectory() as tmp:
            facts, cert = run_zeno(job, Path(tmp))
            out.update(facts)
            if cert is not None and "\nfastest work\n" in cert:
                listed = next(ln for ln in cert.splitlines() if ln.startswith("assume")).split()[1:]
                out.update(work_certificate=True, listed=listed, checkers=check_both(cert, Path(tmp)))
            else:
                out.update(work_certificate=False, certificate_written=cert is not None)
        F, central_legs, models = flow_fastest(job, facts["W"], facts["zeno_fastest"])
        out.update(flow_fastest=F, flow_central_legs=central_legs, models=models, violation=facts["W"] > F,
                   bracket_violation=facts["bracket"] > F, status="ok")
    except Exception as e:  # a solver failure or a time limit: the instance is not counted
        out.update(status="unresolved", error=f"{type(e).__name__}: {e}")
    out["seconds"] = round(time.time() - started, 2)
    return out


def certificate_ok(r):
    v = r.get("checkers", {})
    return ("T" in r["listed"] or "T+AL" in r["listed"]) and v["cpp"]["accepted"] and v["lean"]["accepted"]


def brief(r):
    keys = ("family", "d", "db", "c", "D", "t", "p", "phi", "W", "hub_W", "lemma_R", "bracket", "lower", "zeno_fastest",
            "flow_fastest", "flow_central_legs", "certifies", "needed", "exact", "a1ns", "route", "work_certificate",
            "listed", "status", "error", "seconds")
    return {k: r[k] for k in keys if k in r}


def share(k, n):
    lo, hi = C.wilson(k, n)
    return {"count": k, "of": n, "share": round(k / n, 4) if n else None, "wilson95": [round(lo, 4), round(hi, 4)]}


# --- main ------------------------------------------------------------------------------------------


def main() -> int:
    C.require_zeno()
    C.require_lean()
    rng = random.Random(SEED)
    jobs = [draw(rng, "aligned" if k % 2 == 0 else "crossed") for k in range(INSTANCES)]
    done = []
    with ProcessPoolExecutor(max_workers=max(1, C.WORKERS // CPSAT_WORKERS)) as pool:
        for r in pool.map(evaluate, jobs + [dict(EX510)], chunksize=1):
            done.append(r)
            if r.get("violation"):
                print(f"  VIOLATION: W = {r['W']} > F = {r['flow_fastest']} on {brief(r)}", flush=True)
            if len(done) % 25 == 0:
                print(f"  {len(done)} / {len(jobs) + 1} instances, {sum(bool(x.get('violation')) for x in done)} violations",
                      flush=True)
    ctrl, done = done[-1], done[:-1]
    ok = [r for r in done if r["status"] == "ok"]
    unresolved = [r for r in done if r["status"] != "ok"]
    violations = [r for r in ok if r["violation"]]
    bracket_violations = [r for r in ok if r["bracket_violation"]]
    work_certs = [r for r in ok if r.get("work_certificate")]
    bad_certs = [r for r in work_certs if not certificate_ok(r)]
    ctrl_ok = (ctrl["status"] == "ok" and ctrl["W"] == 8 and ctrl["zeno_fastest"] == 10 and ctrl["flow_fastest"] == 8
               and ctrl["lower"] == 8 and ctrl["bracket"] == 4 and not ctrl["certifies"] and ctrl["flow_central_legs"] > 0)
    passed = not violations and not unresolved and not bad_certs and ctrl_ok and len(ok) == INSTANCES

    def family(name):
        return [r for r in ok if r["family"] == name]

    by_family = {}
    for name in ("aligned", "crossed", "all"):
        rs = ok if name == "all" else family(name)
        n = len(rs)
        by_family[name] = {
            "instances": n,
            "w_attained": share(sum(r["flow_fastest"] == r["W"] for r in rs), n),
            "w_reaches_zeno_fastest": share(sum(r["certifies"] for r in rs), n),
            "certified_now_not_before": share(sum(r["needed"] for r in rs), n),
            "certified_before": share(sum(r["fastest_certified"] and not r["needed"] for r in rs), n),
            "front_exact_now_not_before": share(sum(r["needed"] and r["exact"] for r in rs), n),
            "zeno_fastest_is_flow_fastest": share(sum(r["zeno_fastest"] == r["flow_fastest"] for r in rs), n),
            "flow_fastest_uses_central_flights": share(sum(r["flow_fastest"] < r["zeno_fastest"] for r in rs), n),
            "w_above_bracket_bound": share(sum(r["W"] > r["bracket"] for r in rs), n),
        }
    crossed = family("crossed")

    def bracket_stats(rs, lower_key):
        widths = [r["zeno_fastest"] - r[lower_key] for r in rs]
        missing = [r["flow_fastest"] - r[lower_key] for r in rs]
        return {"mean_lower": round(sum(r[lower_key] for r in rs) / len(rs), 3) if rs else None,
                "mean_width": round(sum(widths) / len(rs), 3) if rs else None,
                "closed": sum(w == 0 for w in widths),
                "lower_is_flow_fastest": sum(m == 0 for m in missing),
                "mean_flow_fastest_minus_lower": round(sum(missing) / len(rs), 3) if rs else None}

    metrics = {
        "instances_drawn": len(done), "resolved": len(ok), "unresolved": len(unresolved),
        "violations": len(violations), "bracket_bound_violations": len(bracket_violations),
        "by_family": by_family,
        "crossed_bracket": {"before": bracket_stats(crossed, "bracket"), "after": bracket_stats(crossed, "lower"),
                            "instances": len(crossed),
                            "mean_zeno_fastest": round(sum(r["zeno_fastest"] for r in crossed) / len(crossed), 3) if crossed else None,
                            "mean_flow_fastest": round(sum(r["flow_fastest"] for r in crossed) / len(crossed), 3) if crossed else None},
        "phi_below_one_city_phi": sum(r["phi"] < r["hub_phi"] for r in ok),
        "work_certificates": {"written": len(work_certs), "accepted_by_both_checkers": len(work_certs) - len(bad_certs),
                              "listing_T": sum("T" in r["listed"] for r in work_certs),
                              "listing_T+AL": sum("T+AL" in r["listed"] for r in work_certs)},
        "flow_models_solved": sum(r.get("models", 0) for r in done) + ctrl.get("models", 0),
        "control": brief(ctrl) | {"ok": ctrl_ok},
        "violation_list": [brief(r) for r in violations[:20]],
        "unresolved_list": [brief(r) for r in unresolved[:10]],
        "bad_certificate_list": [brief(r) for r in bad_certs[:10]],
        "instances": [brief(r) for r in done],
    }
    a, x = by_family["all"], by_family["crossed"]
    result = C.Result(
        name=NAME, claim=CLAIM, seed=SEED, passed=passed,
        criterion=f"on {INSTANCES} non-symmetric instances within the triangle inequality, half aligned and half with a "
                  "crossed pair: the work bound W that zeno reports never exceeds the fastest makespan of all plans, "
                  "central flights included (flow model of flowplan.py, CP-SAT); no model is left unsolved; every "
                  "certificate zeno writes with `fastest work` lists T or T+AL and both checkers accept it; on Example "
                  "5.10, W = 8, zeno's fastest plan takes 10 and the flow model finds 8",
        metrics=metrics,
        sizes={"instances": f"{INSTANCES} random non-symmetric instances, alternately aligned (d and dbar sorted alike) and "
                            f"with a crossed pair; n in 2..4, p in 1..3, t in 1..2 for one plane and p..min(p+3, 5) "
                            f"otherwise, d and dbar in [1,{DMAX}], c in [0,{CMAX}]; central flights the shortest the "
                            "triangle inequality allows (half) or uniform up to the shorter hub detour, closed under "
                            "shortest paths",
               "control": "the instance of Example 5.10",
               "reference": f"flow model of flowplan.py with central flights, feasibility only, CP-SAT on {CPSAT_WORKERS} "
                            f"thread, time limit {TIME_LIMIT} s per model; the fastest plan re-simulated by "
                            "flowplan.simulate"},
        tests=["prop-work-bound", "thm-checker-v2-work"],
        hypothesis="Proposition 3.7: every plan has makespan at least W = ceil((2t - p) Phi / p), Phi the shortest route "
                   "from C_I to C_G; zeno's fastest point is certified when its fastest plan takes W.",
        explanation=f"{len(ok)} instances resolved ({metrics['flow_models_solved']} flow models): W exceeds the fastest "
                    f"makespan of all plans on {len(violations)}. W is that makespan on {a['w_attained']['count']} of "
                    f"{a['instances']} instances ({x['w_attained']['count']} of {x['instances']} crossed). zeno's fastest "
                    f"point is certified by W and not by its other bounds on {a['certified_now_not_before']['count']} "
                    f"({x['certified_now_not_before']['count']} crossed); on the crossed instances the mean lower bound "
                    f"on the fastest makespan rises from {metrics['crossed_bracket']['before']['mean_lower']} to "
                    f"{metrics['crossed_bracket']['after']['mean_lower']}. On Example 5.10: W = {ctrl.get('W')}, zeno "
                    f"{ctrl.get('zeno_fastest')}, flow model {ctrl.get('flow_fastest')}. Evidence on tiny instances; "
                    "the bound is proved in Lean.",
        binaries=[C.ZENO, C.LEAN_CHECK],
    )
    result.write()
    return C.announce(result)


if __name__ == "__main__":
    sys.exit(main())
