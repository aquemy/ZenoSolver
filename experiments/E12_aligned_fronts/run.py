"""E12, aligned instances end to end: the fronts `zeno` certifies by Theorem 5.12 against all plans.

Theorem 5.12. In a non-symmetric instance whose central flights satisfy the hub triangles (T) and
whose hub durations are aligned (no pair of cities with d_x < d_y and dbar_y < dbar_x), every plan
is weakly dominated by a scheduled configuration, which flies no central flight. So the lower
bounds of the solver hold, and `zeno` reports the front as exact "assuming T+AL" when the central
flights violate (A1-NS), the only assumption it accepted before. Its certificate then lists `T+AL`,
and both checkers accept it (Theorem 8.8).

The test. Draw aligned non-symmetric instances whose central table satisfies the triangle
inequality, hence (T), and violates (A1-NS), so that only the new route applies. For each one:

* `zeno` must report the front as exact, assuming T+AL, and write a certificate that lists `T+AL`;
* `zeno check` (C++) and `zeno-check` (Lean) must accept that certificate, relying on `T+AL`, and
  reject two mutants of it: the certificate without the token, and the certificate with the dbar of
  two cities exchanged so that they are crossed (the checkers test alignment on the durations);
* the front must equal the front of ALL plans, central flights included, computed by a model that
  shares nothing with the solver: the time-expanded integer flow model of
  doc/theory/checks/flowplan.py, solved by CP-SAT. Let R(M) be the least cost of a plan with makespan
  at most M. R is non-increasing, so its drops between a level with no plan and a level where it
  reaches s * c_min (no plan costs less: every plan lands at least s = 2t - p times) are found by
  bisection; the points (R(M), M) at the drops are the front. The plan of every point is re-simulated
  by flowplan's simulator, which shares no code with the model.

Negative control. The instance of Example 5.10 (d = (1, 3), dbar = (3, 1), c = (6, 1), a central
flight of 2, t = 3, p = 2) satisfies the triangle inequality and its two cities are crossed. `zeno`
must NOT report its front as exact and must write no certificate; the certificate of the same
durations without the central flight, with `T+AL` in place of `A1-NS`, must be rejected by both
checkers; and the flow model must find the point of makespan 8 (the plan through both cities) that
no role configuration reaches. Without the control a pass would only show that the comparison sees
nothing.

Pass: every aligned instance agrees on all three counts, at least three quarters of the drawn
instances are compared (the others are closed by lemma R alone, which needs no assumption, or have
an open bracket), no model is left unsolved, and the control behaves as stated. Evidence on tiny instances; the theorem is
proved in Lean.

The models are solved by CP-SAT, not by HiGHS: HiGHS 1.16 can report a feasible model of this
kind as infeasible after presolve (`flowplan.min_cost` guards against it with a second run), and
CP-SAT is not affected. Each model runs on two threads, so the pool has half of
`ZS_EXPERIMENT_WORKERS` processes.
`ZS_E12_INSTANCES` overrides the sample size (for a quick run).
"""

from __future__ import annotations

import os
import random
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

NAME, CLAIM, SEED = "E12_aligned_fronts", "exp-e12-aligned-fronts", 0
INSTANCES = int(os.environ.get("ZS_E12_INSTANCES", 200))
MIN_COMPARED = 3 * INSTANCES // 4
DMAX, CMAX, TIME_LIMIT, CPSAT_WORKERS = 9, 9, 600, 2
INFEASIBLE = 10**9
TOKEN = "T+AL"

EX510 = {"name": "Example 5.10", "d": [1, 3], "db": [3, 1], "c": [6, 1], "D": [[0, 2], [2, 0]], "t": 3, "p": 2}


# --- instances (the aligned family of E11, kept only when the table violates (A1-NS)) ------------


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


def a1ns(d, db, D):
    """(A1-NS): every central flight is at least as long as the shorter hub detour."""
    n = len(d)
    return all(D[i][j] >= min(d[i] + d[j], db[i] + db[j]) for i in range(n) for j in range(n) if i != j)


def draw(rng):
    """An aligned non-symmetric instance within the triangle inequality whose table violates (A1-NS)."""
    while True:
        n = rng.choice((2, 2, 3, 3, 4))
        p = rng.randint(1, 3)
        # One plane flies all 2t - 1 segments in a row: its models are the slowest, so t <= 2 there.
        t = rng.randint(1, 2) if p == 1 else min(5, rng.randint(p, p + 3))
        d = sorted(rng.randint(1, DMAX) for _ in range(n))
        db = sorted(rng.randint(1, DMAX) for _ in range(n))
        if d == db or crossed_pairs(d, db):
            continue
        tight = rng.random() < 0.5
        D = central(rng, d, db, tight)
        if D is None or not triangle_ok(d, db, D) or a1ns(d, db, D):
            continue
        c = [rng.randint(0, CMAX) for _ in range(n)]
        return {"d": d, "db": db, "c": c, "D": D, "t": t, "p": p, "tight": tight}


# --- zeno and the two checkers ---------------------------------------------------------------------


def write_data(path: Path, job, with_central=True) -> list[str]:
    """The data file `zeno -d` reads (d, dbar, c, then the central table) and the instance arguments."""
    rows = [job["d"], job["db"], job["c"]]
    text = "\n".join(" ".join(map(str, row)) for row in rows) + "\n"
    if with_central:
        text += "central\n" + "\n".join(" ".join(map(str, row)) for row in job["D"]) + "\n"
    path.write_text(text)
    return ["-n", str(len(job["d"])), "-t", str(job["t"]), "-p", str(job["p"]), "-d", str(path)]


# The experiment measures zeno's bounds on the points of the plans without central flight, as the solver was
# when it was run. Since then zeno also flies central flights when t = p + 1 (the run configurations, measured
# in E17) and when t >= p + 2 (the thread configurations, measured in E21); the switches keep them out, so that
# a rerun repeats the committed results.
PLANS = ["--switches", "run-configs=off,thread-configs=off"]


def run_zeno(job, tmp: Path, with_central=True):
    """zeno's points, its stderr, and its certificate (None when it writes none)."""
    args = write_data(tmp / "instance.dat", job, with_central)
    cert = tmp / "front.cert"
    cert.unlink(missing_ok=True)
    out = subprocess.run([str(C.ZENO), *args, *PLANS, "--stats", "--certificate", str(cert)], capture_output=True, text=True,
                         timeout=600)
    text = cert.read_text() if out.returncode == 0 and cert.exists() else None
    return sorted(C.parse_front(out.stdout), key=lambda pt: pt[1]), out.stderr, text, out.returncode


def check_both(text: str, tmp: Path):
    """The verdicts of `zeno check` (C++) and `zeno-check` (Lean) on a certificate, with their output."""
    path = tmp / "checked.cert"
    path.write_text(text)
    out = {}
    for name, cmd in (("cpp", [str(C.ZENO), "check", str(path)]), ("lean", [str(C.LEAN_CHECK), str(path)])):
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
        out[name] = {"accepted": r.returncode == 0, "output": r.stdout.strip()}
    return out


def mutants(job, cert: str, tmp: Path):
    """Two mutants of a T+AL certificate, each with the verdicts of both checkers.

    `no token`: the certificate without T+AL, whose bounds then rest on nothing. `crossed`: the dbar
    of two cities that both hubs rank strictly are exchanged, so that the pair is crossed and T+AL
    states something false about the durations (None when every pair has a tie)."""
    out = {}
    assert f"\nassume {TOKEN}\n" in cert
    out["no token"] = check_both(cert.replace(f"\nassume {TOKEN}\n", "\nassume\n"), tmp)
    d, db = job["d"], job["db"]
    pair = next(((x, y) for x in range(len(d)) for y in range(len(d)) if d[x] < d[y] and db[x] < db[y]), None)
    if pair is None:
        out["crossed"] = None
    else:
        x, y = pair
        swapped = list(db)
        swapped[x], swapped[y] = swapped[y], swapped[x]
        line, new = "\ndbar " + " ".join(map(str, db)) + "\n", "\ndbar " + " ".join(map(str, swapped)) + "\n"
        assert cert.count(line) == 1
        out["crossed"] = check_both(cert.replace(line, new), tmp)
        out["crossed"]["names the crossed pair"] = all("crossed durations" in out["crossed"][k]["output"] for k in ("cpp", "lean"))
    return out


# --- the flow model (CP-SAT) -----------------------------------------------------------------------


def cpsat_least(d, db, c, table, t, p, M):
    """The flow model of flowplan.py solved by CP-SAT on two threads (flowplan's own CP-SAT call uses 8,
    too many under a process pool). Same variables and constraints as `flowplan._solve_cpsat`."""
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
    m.Minimize(sum(fp._landing_cost(c, n, arc) * y[k] for k, arc in enumerate(arcs)))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = TIME_LIMIT
    solver.parameters.num_workers = CPSAT_WORKERS
    status = solver.Solve(m)
    if status == cp_model.INFEASIBLE:
        return None
    if status != cp_model.OPTIMAL:
        raise RuntimeError("CP-SAT did not finish")
    return fp._finish(n, arcs, [solver.Value(v) for v in y], [solver.Value(v) for v in z], c, t, p, M)


def flow_front(job, table):
    """The front of all plans of `job` with the central flights of `table`, and the number of models.

    R(M), the least cost of a plan with makespan at most M, is non-increasing. The model must find
    no plan just below the fastest crossing of one city, min_i (d_i + dbar_i) - 1, and reaches
    s * c_min, which no plan beats, at the level where s crossings through the cheapest city fit one
    after the other; its drops in between are found by bisection. Both anchors are checked on the
    model."""
    d, db, c, t, p = job["d"], job["db"], job["c"], job["t"], job["p"]
    n, s = len(d), 2 * t - p
    memo, plans = {}, {}

    def r(M):
        if M not in memo:
            got = cpsat_least(d, db, c, table, t, p, M)
            memo[M] = INFEASIBLE if got is None else got[0]
            if got is not None:
                plans[M] = got
        return memo[M]

    cmin = min(c)
    z = min((i for i in range(n) if c[i] == cmin), key=lambda i: d[i] + db[i])
    lo, hi = min(a + b for a, b in zip(d, db)) - 1, s * (d[z] + db[z])
    if r(lo) != INFEASIBLE or r(hi) != s * cmin:
        raise RuntimeError(f"anchors: R({lo}) = {r(lo)}, R({hi}) = {r(hi)}, s c_min = {s * cmin}")
    drops = []

    def search(a, b):
        if r(a) < r(b):
            raise RuntimeError(f"R increases: R({a}) = {r(a)} < R({b}) = {r(b)}")
        if r(a) == r(b):
            return
        if b == a + 1:
            drops.append(b)
            return
        m = (a + b) // 2
        search(a, m)
        search(m, b)

    search(lo, hi)
    drops.sort()
    front, central_legs = [], []
    for M in drops:
        cost, routes, journeys = plans[M]
        point = fp.simulate(d, db, c, table, t, p, routes, journeys)
        if point != (cost, M):  # the least makespan with this cost is M, so the plan takes exactly M
            raise RuntimeError(f"the simulator gives {point}, the model ({cost}, {M})")
        front.append((cost, M))
        central_legs.append(sum(1 for legs in routes for (a, b, _, _) in legs if 1 <= a <= n and 1 <= b <= n))
    return front, central_legs, len(memo)


# --- one instance ----------------------------------------------------------------------------------


def evaluate(job):
    started = time.time()
    out = dict(job)
    try:
        with tempfile.TemporaryDirectory() as tmp:
            zeno_front, stderr, cert, code = run_zeno(job, Path(tmp))
            exact = "the front is exact, assuming " + TOKEN in stderr
            out.update(zeno_front=zeno_front, zeno_exact=exact, zeno_exit=code,
                       zeno_route=next((ln for ln in stderr.splitlines() if ln.startswith("flights:")), ""))
            if not exact:  # an open bracket, or a front closed by lemma R alone: nothing to compare
                out.update(status="skipped", reason="lemma R alone" if "the front is exact" in stderr else "open bracket")
                return out
            if cert is None:
                raise RuntimeError("zeno reports an exact front and writes no certificate")
            listed = next(ln for ln in cert.splitlines() if ln.startswith("assume")).split()[1:]
            verdicts = check_both(cert, Path(tmp))
            muts = mutants(job, cert, Path(tmp)) if listed == [TOKEN] else {}
            out.update(listed=listed, checkers=verdicts, mutants=muts)
        front, central_legs, solves = flow_front(job, job["D"])
        ok_cert = (listed == [TOKEN] and verdicts["cpp"]["accepted"] and verdicts["lean"]["accepted"]
                   and f"assuming {TOKEN}" in verdicts["cpp"]["output"] and TOKEN in verdicts["lean"]["output"])
        ok_muts = bool(muts) and all(m is None or (not m["cpp"]["accepted"] and not m["lean"]["accepted"]
                                                   and m.get("names the crossed pair", True)) for m in muts.values())
        out.update(flow_front=front, flow_central_legs=central_legs, solves=solves, certificate_ok=ok_cert,
                   mutants_ok=ok_muts, status="equal" if front == zeno_front and ok_cert and ok_muts else "differs")
    except Exception as e:  # a solver failure or a time limit: the instance is not counted
        out.update(status="unresolved", error=f"{type(e).__name__}: {e}")
    out["seconds"] = round(time.time() - started, 2)
    return out


def control():
    """Example 5.10: crossed durations, so the solver must not certify, and all plans beat its points."""
    job = dict(EX510)
    out = dict(job)
    with tempfile.TemporaryDirectory() as tmp:
        zeno_front, stderr, cert, code = run_zeno(job, Path(tmp))
        # The same durations with the default table, which satisfies (A1-NS): a certificate exists.
        # With T+AL in place of A1-NS it claims aligned durations, which is false.
        _, _, plain, _ = run_zeno(job, Path(tmp), with_central=False)
        forged = None if plain is None else plain.replace("assume A1-NS", f"assume {TOKEN}")
        verdicts = check_both(forged, Path(tmp)) if forged else {}
    with_central, central_legs, solves = flow_front(job, job["D"])
    n = len(job["d"])
    without, _, solves0 = flow_front(job, [[0] * n for _ in range(n)])
    missed = [pt for pt in with_central if not C.dominated(pt, zeno_front)]
    out.update(
        zeno_front=zeno_front, zeno_exit=code, zeno_stderr=stderr.strip().splitlines(),
        zeno_marks_exact="the front is exact" in stderr, zeno_says_crossed="hub durations are not aligned: 1 crossed pair" in stderr,
        certificate_written=cert is not None,
        forged_certificate_listed=None if forged is None else next(ln for ln in forged.splitlines() if ln.startswith("assume")),
        forged_certificate=verdicts,
        flow_front_with_central_flights=with_central, flow_central_legs=central_legs,
        flow_front_without_central_flights=without, points_zeno_misses=missed, solves=solves + solves0)
    out["ok"] = (not out["zeno_marks_exact"] and out["zeno_says_crossed"] and cert is None and code != 0
                 and forged is not None and TOKEN in out["forged_certificate_listed"]
                 and not verdicts["cpp"]["accepted"] and not verdicts["lean"]["accepted"]
                 and "crossed" in verdicts["cpp"]["output"] and "crossed" in verdicts["lean"]["output"]
                 and without == zeno_front and any(m == 8 for _, m in missed))
    return out


def brief(r):
    keys = ("d", "db", "c", "D", "t", "p", "zeno_front", "flow_front", "flow_central_legs", "listed", "zeno_route",
            "certificate_ok", "mutants_ok", "status", "reason", "error", "seconds")
    return {k: r[k] for k in keys if k in r}


# --- main ------------------------------------------------------------------------------------------


def main() -> int:
    C.require_zeno()
    C.require_lean()
    rng = random.Random(SEED)
    jobs = [draw(rng) for _ in range(INSTANCES)]
    done = []
    with ProcessPoolExecutor(max_workers=max(1, C.WORKERS // CPSAT_WORKERS)) as pool:
        for r in pool.map(evaluate, jobs, chunksize=1):
            done.append(r)
            if len(done) % 10 == 0:
                print(f"  {len(done)} / {len(jobs)} instances, "
                      f"{sum(x['status'] == 'differs' for x in done)} differences", flush=True)
    ctrl = control()

    def of(status):
        return [r for r in done if r["status"] == status]

    equal, differs, unresolved, skipped = of("equal"), of("differs"), of("unresolved"), of("skipped")
    passed = (not differs and not unresolved and len(equal) >= MIN_COMPARED and ctrl["ok"])
    sizes_n = sorted({len(r["d"]) for r in done})
    by_n = {f"n={n}": {"compared": sum(len(r["d"]) == n for r in equal + differs),
                       "equal": sum(len(r["d"]) == n for r in equal)} for n in sizes_n}
    points = sum(len(r["flow_front"]) for r in equal)
    result = C.Result(
        name=NAME, claim=CLAIM, seed=SEED, passed=passed,
        criterion=f"on every aligned non-symmetric instance within the triangle inequality whose central flights "
                  f"violate (A1-NS) and whose bracket zeno closes with a bound other than lemma R (at least "
                  f"{MIN_COMPARED}): zeno reports the front exact assuming T+AL, its certificate lists T+AL and both "
                  "checkers accept it and reject it once its token is dropped or two of its cities are crossed, and "
                  "the front equals the front of all plans, central flights included (flow model, CP-SAT); no model "
                  "is left unsolved; on Example 5.10 (crossed) zeno certifies nothing, "
                  "both checkers reject a T+AL certificate, and the flow model finds a point of makespan 8 that "
                  "zeno's points do not dominate",
        metrics={
            "instances_drawn": len(done), "compared": len(equal) + len(differs), "equal": len(equal),
            "differences": len(differs), "unresolved": len(unresolved),
            "skipped": {"open bracket": sum(r["reason"] == "open bracket" for r in skipped),
                        "lemma R alone": sum(r["reason"] == "lemma R alone" for r in skipped)},
            "front_points_compared": points,
            "fronts_with_several_points": sum(len(r["flow_front"]) > 1 for r in equal),
            "certificates_accepted_by_both_checkers": sum(bool(r.get("certificate_ok")) for r in equal + differs),
            "mutants": {kind: {"made": sum(r["mutants"].get(kind) is not None for r in equal + differs),
                               "rejected_by_both_checkers": sum(
                                   r["mutants"].get(kind) is not None and not r["mutants"][kind]["cpp"]["accepted"]
                                   and not r["mutants"][kind]["lean"]["accepted"] for r in equal + differs)}
                        for kind in ("no token", "crossed")},
            "flow_models_solved": sum(r.get("solves", 0) for r in done) + ctrl["solves"],
            "by_n": by_n,
            "control": {k: v for k, v in ctrl.items() if k not in ("name", "solves")},
            "difference_list": [brief(r) for r in differs[:20]],
            "unresolved_list": [brief(r) for r in unresolved[:5]],
            "instances": [brief(r) for r in done],
        },
        sizes={"instances": f"{INSTANCES} random aligned non-symmetric instances (d and dbar sorted alike and "
                            f"different), n in 2..4, p in 1..3, t in 1..2 for one plane and p..min(p+3, 5) otherwise, d "
                            f"and dbar in [1,{DMAX}], c in [0,{CMAX}]; central flights the shortest the triangle inequality allows (half) or "
                            "uniform up to the shorter hub detour, closed under shortest paths; kept only if some "
                            "central flight is shorter than both hub detours ((A1-NS) violated)",
               "control": "the instance of Example 5.10",
               "reference": f"flow model of flowplan.py with central flights, CP-SAT on {CPSAT_WORKERS} threads, time limit "
                            f"{TIME_LIMIT} s per model; every front plan re-simulated by flowplan.simulate"},
        tests=["thm-checker-v2-aligned", "conj-aligned", "cor-aligned-front"],
        hypothesis="Theorems 5.12 and 8.8: on an aligned instance whose central flights satisfy (T), the front zeno "
                   "computes without central flights and certifies under T+AL is the Pareto front of all plans.",
        explanation=f"{len(equal) + len(differs)} instances compared ({points} front points, "
                    f"{sum(r.get('solves', 0) for r in done)} flow models): {len(differs)} differences, "
                    f"{len(unresolved)} unresolved; {len(skipped)} drawn instances were not compared (bracket open, or "
                    "closed by lemma R alone, which needs no assumption). On Example 5.10 zeno reports a bracket and "
                    f"the crossed pair, and the flow model finds {ctrl['points_zeno_misses']} beyond zeno's "
                    f"{ctrl['zeno_front']}. Evidence on tiny instances; the theorems are proved in Lean.",
        binaries=[C.ZENO, C.LEAN_CHECK],
    )
    result.write()
    return C.announce(result)


if __name__ == "__main__":
    sys.exit(main())
