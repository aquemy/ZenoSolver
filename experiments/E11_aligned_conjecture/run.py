"""E11, a search for counterexamples to the aligned conjecture.

Status. The conjecture is proved: it is Theorem 5.12 of doc/theory/exact-front.md, machine-checked in
Lean since 29 November 2026 (`schedulableDomination_aligned`). The experiment is kept as a check of the
theorem against an independent model, and for its measurement on crossed instances.

The conjecture. Take a non-symmetric clique instance whose flight times satisfy the triangle
inequality on the flights that exist, and in which the two hubs rank the cities alike: no pair of
cities has d_x < d_y and dbar_y < dbar_x (no crossed pair). Then every plan is weakly dominated by
a plan that uses no central flight. So the front of the instance is the front of the same instance
without its central flights, which the solver computes and certifies (role configurations with
their template makespan; (A1-NS) holds there vacuously).

Why this family. With a crossed pair the statement is false: on d = (1, 3), dbar = (3, 1) with a
central flight of 2, a plane flying C_I -> 2 -> 1 -> C_G brings the makespan from 10 to 8
(Example 5.10). The 2023 paper names crossed pairs as the only case in which its pairing step
fails. Two special cases of the conjecture are proved: symmetric durations, and central flights at
least as long as a hub detour.

The test. The reference is the time-expanded integer flow model of doc/theory/checks/flowplan.py,
exact for integer durations and with no bound on landings. It is solved twice, independently: with
HiGHS (which `flowplan.min_cost` lets report "infeasible" only when presolve on and off agree, since
HiGHS 1.16 with presolve can call a feasible model infeasible), and with CP-SAT, which redoes the
whole search of each instance. An instance counts only when the two solvers agree on its front
without central flights and on every value compared. Let R0(M) be the least cost of
a plan with makespan at most M when the central flights are removed, and R(M) with them. Then
R <= R0, both are non-increasing, and both end at s * c_min (every plan lands at least s = 2t - p
times). R0 is a step function, so R = R0 everywhere as soon as R = R0 at the level just below each
drop of R0, including the level below its first feasible one. A counterexample is such a level
with R < R0; its plan is re-simulated by flowplan's simulator, which shares no code with the model.

Controls. The same test runs on a crossed family (d increasing, dbar decreasing, shortest central
flights), where differences must appear, and on two fixed instances, the line of Example 5.10
and a Euclidean map, which must both be flagged. Without them a pass would only show that the test
sees nothing.

Pass: no counterexample among the aligned instances, both fixed controls flagged, at least one
crossed instance flagged, and no instance on which the two solvers disagree. This is a search on tiny instances, not a proof.

Limits. A model gets `TIME_LIMIT` seconds on one thread. An instance that this leaves unresolved, for
either solver, is solved again by that solver with `LONG_LIMIT` seconds per model (CP-SAT on
`LONG_WORKERS` threads). What is still unresolved is left out and counted, with the kind of failure.

Output. Besides the summary and the figure, `instances.csv` has one line per instance in the order of
the draw: its family and size, its verdict, the number of levels compared, whether it needed the second
pass, and the kind of failure if it stayed unresolved.

`ZS_E11_ALIGNED` and `ZS_E11_CROSSED` override the sample sizes and `ZS_E11_LIMIT` the first time limit
(for a quick run); `--replot` redraws the figure from the stored summary.
"""

from __future__ import annotations

import os
import random
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import common as C  # noqa: E402

sys.path.insert(0, str(C.CHECKS))
import flowplan as fp  # noqa: E402  (read-only research program; HiGHS backend)

NAME, CLAIM, SEED = "E11_aligned_conjecture", "exp-e11-aligned-conjecture", 0
ALIGNED = int(os.environ.get("ZS_E11_ALIGNED", 20000))
CROSSED = int(os.environ.get("ZS_E11_CROSSED", 2000))
DMAX, CMAX = 12, 9
TIME_LIMIT = float(os.environ.get("ZS_E11_LIMIT", 120))  # seconds per model, first pass
LONG_LIMIT, LONG_WORKERS = 1800, 8  # second pass, for the instances the first pass left unresolved
INFEASIBLE = 10**9

LINE = {"family": "control", "name": "line (Example 5.10)", "d": [1, 3], "db": [3, 1], "c": [6, 1],
        "D": [[0, 2], [2, 0]], "t": 3, "p": 2, "tight": True}
MAP = {"family": "control", "name": "map, cities at (5, 12) and (35, 12), hubs 40 apart", "d": [13, 37],
       "db": [37, 13], "c": [1, 1], "D": [[0, 30], [30, 0]], "t": 3, "p": 2, "tight": False}


# --- instances ---------------------------------------------------------------------------------


def crossed_pairs(d, db):
    """Pairs of cities that the two hubs rank in opposite order."""
    n = len(d)
    return [(i, j) for i in range(n) for j in range(n) if d[i] < d[j] and db[j] < db[i]]


def central(rng, d, db, tight):
    """A central table within the triangle inequality, or None if the hub durations leave no room.

    Each flight is drawn between the least value the triangles through a hub allow and the shorter
    hub detour (the least value if `tight`), then closed under shortest paths among the cities,
    which keeps it above the lower bounds."""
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


def useless(d, db, D):
    """(A1-NS): every central flight is at least as long as the shorter hub detour (the proved case)."""
    n = len(d)
    return all(D[i][j] >= min(d[i] + d[j], db[i] + db[j]) for i in range(n) for j in range(n) if i != j)


def draw(rng, family):
    while True:
        n = rng.choice((2, 2, 3, 3, 4))
        p = rng.randint(2, 3)
        t = min(6, rng.randint(p + 1, p + 3))
        d = sorted(rng.randint(1, DMAX) for _ in range(n))
        db = sorted((rng.randint(1, DMAX) for _ in range(n)), reverse=(family == "crossed"))
        if family == "aligned" and (d == db or crossed_pairs(d, db)):
            continue  # symmetric durations are the proved case
        if family == "crossed" and not crossed_pairs(d, db):
            continue
        tight = family == "crossed" or rng.random() < 0.5
        D = central(rng, d, db, tight)
        if D is None or not triangle_ok(d, db, D):
            continue
        c = [rng.randint(0, CMAX) for _ in range(n)]
        return {"family": family, "d": d, "db": db, "c": c, "D": D, "t": t, "p": p, "tight": tight}


# --- the test ----------------------------------------------------------------------------------


def cpsat_least(d, db, c, table, t, p, M, limit, workers):
    """The flow model of flowplan.py solved by CP-SAT on one thread (flowplan's own CP-SAT call uses 8,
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
    solver.parameters.max_time_in_seconds = limit
    solver.parameters.num_workers = workers
    status = solver.Solve(m)
    if status == cp_model.INFEASIBLE:
        return None
    if status != cp_model.OPTIMAL:
        raise RuntimeError("CP-SAT did not finish")
    return fp._finish(n, arcs, [solver.Value(v) for v in y], [solver.Value(v) for v in z], c, t, p, M)


def evaluate(job, solver, limit=None, workers=1):
    """Compare the least-cost functions with and without central flights at every drop of the latter.

    `solver` is "highs" or "cpsat"; a process uses one of them only (HiGHS 1.16 crashed after OR-Tools
    had run in the same process)."""
    started = time.time()
    limit = TIME_LIMIT if limit is None else limit
    d, db, c, D, t, p = job["d"], job["db"], job["c"], job["D"], job["t"], job["p"]
    n, s = len(d), 2 * t - p
    none = [[0] * n for _ in range(n)]
    solves = [0]

    def least(table, M):
        solves[0] += 1
        if solver == "highs":
            r = fp.min_cost(d, db, c, table, t, p, M, time_limit=limit)
        else:
            r = cpsat_least(d, db, c, table, t, p, M, limit, workers)
        return (INFEASIBLE, None) if r is None else (r[0], r)

    out = dict(job)
    try:
        memo = {}

        def r0(M):
            if M not in memo:
                memo[M] = least(none, M)[0]
            return memo[M]

        cmin = min(c)
        z = min((i for i in range(n) if c[i] == cmin), key=lambda i: d[i] + db[i])
        lo, hi = min(a + b for a, b in zip(d, db)) - 1, s * (d[z] + db[z])
        if r0(lo) != INFEASIBLE or r0(hi) != s * cmin:
            raise RuntimeError(f"anchors: R0({lo}) = {r0(lo)}, R0({hi}) = {r0(hi)}, s c_min = {s * cmin}")
        drops = []

        def search(a, b):  # R0 is non-increasing: find every level in (a, b] where it drops
            if r0(a) < r0(b):
                raise RuntimeError(f"R0 increases: R0({a}) = {r0(a)} < R0({b}) = {r0(b)}")
            if r0(a) == r0(b):
                return
            if b == a + 1:
                drops.append(b)
                return
            m = (a + b) // 2
            search(a, m)
            search(m, b)

        search(lo, hi)
        drops.sort()
        cex, with_central = None, []
        for M in drops:
            cost, plan = least(D, M - 1)
            with_central.append(cost)
            if cost > r0(M - 1):
                raise RuntimeError(f"central flights raise the least cost at {M - 1}: {cost} > {r0(M - 1)}")
            if plan is not None and cost < r0(M - 1):
                point = fp.simulate(d, db, c, D, t, p, plan[1], plan[2])
                if point[0] != cost or point[1] > M - 1:
                    raise RuntimeError(f"the simulator gives {point}, the model ({cost}, <= {M - 1})")
                cex = {"makespan_at_most": M - 1, "cost_with_central_flights": cost,
                       "cost_without": None if r0(M - 1) == INFEASIBLE else r0(M - 1),
                       "plan_point": list(point),
                       "central_legs": sum(1 for legs in plan[1] for (a, b, _, _) in legs
                                           if 1 <= a <= n and 1 <= b <= n),
                       "routes": plan[1], "journeys": plan[2]}
                break
        out.update(status="differs" if cex else "equal", front_without=[(r0(M), M) for M in drops],
                   below=[r0(M - 1) for M in drops], with_central=with_central,
                   levels=len(drops), counterexample=cex)
    except Exception as e:  # a solver failure or a time limit: the instance is not counted
        out.update(status="unresolved", error=f"{type(e).__name__}: {e}")
    out.update(solves=solves[0], seconds=round(time.time() - started, 2))
    return out


def test_highs(job):
    return evaluate(job, "highs")


def test_cpsat(job):
    return evaluate(job, "cpsat")


def retry_highs(job):
    return evaluate(job, "highs", limit=LONG_LIMIT)


def retry_cpsat(job):
    return evaluate(job, "cpsat", limit=LONG_LIMIT, workers=LONG_WORKERS)


def kind(error):
    """The error of an unresolved instance without its numbers, to count the kinds."""
    import re

    return re.sub(r"-?\d+", "#", error)


def merge(a, b):
    """The HiGHS result, kept only if CP-SAT found the same front, the same values and the same verdict."""
    if "unresolved" in (a["status"], b["status"]):
        bad = a if a["status"] == "unresolved" else b
        return dict(a, status="unresolved", error=bad.get("error", ""), solves=a["solves"] + b["solves"])
    keys = ("status", "front_without", "below", "with_central")
    if any(a[k] != b[k] for k in keys):
        return dict(a, status="disagree", solves=a["solves"] + b["solves"], cpsat={k: b[k] for k in keys})
    return dict(a, solves=a["solves"] + b["solves"])


def brief(r):
    keys = ("name", "d", "db", "c", "D", "t", "p", "front_without", "counterexample")
    return {k: r[k] for k in keys if k in r}


# --- figure ------------------------------------------------------------------------------------


def plot(table, passed, counterexamples):
    """Share of fronts that central flights change, by family and number of cities, with 95% intervals."""
    fig, ax = C.new_axes(figsize=(6.6, 4.2))
    labels, shares, errs, colors, notes = [], [], [[], []], [], []
    for fam, color in (("aligned", C.PALETTE[0]), ("crossed", C.PALETTE[1])):
        for key, (tested, changed) in sorted(table[fam].items()):
            share = 100 * changed / max(1, tested)
            lo, hi = C.wilson(changed, tested)
            labels.append(f"{fam}\n{key.replace('=', ' = ')}")
            shares.append(share)
            errs[0].append(share - 100 * lo)
            errs[1].append(100 * hi - share)
            colors.append(color)
            notes.append(f"{changed:,} of {tested:,}")
    xs = list(range(len(labels)))
    ax.bar(xs, shares, width=0.6, color=colors, yerr=errs, ecolor=C.INK2, capsize=3, error_kw={"linewidth": 1})
    for x, share, up, note in zip(xs, shares, errs[1], notes):
        ax.text(x, share + up + 0.8, note, ha="center", va="bottom", fontsize=8.5, color=C.INK2)
    ax.set_xticks(xs)
    ax.set_xticklabels(labels)
    ax.set_ylim(0, max(shares) + max(errs[1]) + 9)
    ax.set_ylabel("fronts changed by central flights (%)")
    ax.set_title("Do central flights change the front? Aligned instances against the crossed control",
                 fontsize=9.5)
    C.verdict_badge(ax, passed, f"{counterexamples} aligned counterexamples", loc=(0.02, 0.9), ha="left")
    return C.save_figure(fig, NAME, "aligned_conjecture")


def replot() -> int:
    """Redraw the figure from the stored summary; nothing is measured again."""
    import json

    summary = json.loads((C.RESULTS / NAME / "summary.json").read_text())
    m = summary["metrics"]
    plot(m["by_family_and_n"], summary["passed"], m["aligned_counterexamples"])
    return 0


# --- main --------------------------------------------------------------------------------------


def main() -> int:
    rng = random.Random(SEED)
    jobs = [dict(LINE), dict(MAP)]
    jobs += [draw(rng, "aligned") for _ in range(ALIGNED)]
    jobs += [draw(rng, "crossed") for _ in range(CROSSED)]
    phases, retried, first_errors, second = [], 0, Counter(), set()
    for name, fn in (("HiGHS", test_highs), ("CP-SAT", test_cpsat)):  # one solver per pool of processes
        got = []
        with ProcessPoolExecutor(max_workers=C.WORKERS) as pool:
            for r in pool.map(fn, jobs, chunksize=2):
                got.append(r)
                if len(got) % 500 == 0:
                    bad = sum(x["status"] == "differs" and x["family"] == "aligned" for x in got)
                    print(f"  {name}: {len(got)} / {len(jobs)} instances, {bad} aligned counterexamples", flush=True)
        # Second pass: what a time limit or a solver failure left unresolved, with a longer limit.
        again = [i for i, r in enumerate(got) if r["status"] == "unresolved"]
        first_errors.update(kind(got[i].get("error", "")) for i in again)
        if again:
            retry = retry_highs if name == "HiGHS" else retry_cpsat
            with ProcessPoolExecutor(max_workers=2) as pool:
                for i, r in zip(again, pool.map(retry, [jobs[i] for i in again])):
                    got[i] = r
            left = sum(got[i]["status"] == "unresolved" for i in again)
            print(f"  {name}: {len(again)} instances tried again with {LONG_LIMIT} s, {left} still unresolved", flush=True)
            retried += len(again)
            second.update(again)
        phases.append(got)
    done = [merge(a, b) for a, b in zip(*phases)]
    disagree = [r for r in done if r["status"] == "disagree"]

    def of(family, status=None):
        return [r for r in done if r["family"] == family and (status is None or r["status"] == status)]

    controls = of("control")
    aligned_ok, aligned_cex, aligned_open = of("aligned", "equal"), of("aligned", "differs"), of("aligned", "unresolved")
    crossed_ok, crossed_diff, crossed_open = of("crossed", "equal"), of("crossed", "differs"), of("crossed", "unresolved")
    aligned_done, crossed_done = aligned_ok + aligned_cex, crossed_ok + crossed_diff
    outside = [r for r in aligned_done if not useless(r["d"], r["db"], r["D"])]
    controls_flagged = sum(r["status"] == "differs" for r in controls)
    passed = (not aligned_cex and len(aligned_done) > 0 and controls_flagged == len(controls)
              and len(crossed_diff) > 0 and not disagree)

    sizes_n = sorted({len(r["d"]) for r in done if r["family"] != "control"})
    table = {fam: {f"n={n}": [sum(len(r["d"]) == n for r in rs), sum(len(r["d"]) == n for r in diff)]
                   for n in sizes_n}
             for fam, rs, diff in (("aligned", aligned_done, aligned_cex), ("crossed", crossed_done, crossed_diff))}

    figures = plot(table, passed, len(aligned_cex))

    by_size = {}
    for r in done:
        if r["family"] != "control":
            row = by_size.setdefault(f"{r['family']} n={len(r['d'])} t={r['t']} p={r['p']}", [0, 0, 0])
            row[{"equal": 0, "differs": 1}.get(r["status"], 2)] += 1  # equal, changed, unresolved or disagree
    lines = ["index,family,n,t,p,status,levels,second_pass,failure"]
    for i, r in enumerate(done):
        failure = '"' + kind(r.get("error", "")).replace('"', "'") + '"' if r["status"] == "unresolved" else ""
        lines.append(f"{i},{r['family']},{len(r['d'])},{r['t']},{r['p']},{r['status']},{r.get('levels', '')},"
                     f"{int(i in second)},{failure}")
    out_dir = C.RESULTS / NAME
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "instances.csv").write_text("\n".join(lines) + "\n")

    lo, hi = C.wilson(len(crossed_diff), len(crossed_done))
    result = C.Result(
        name=NAME, claim=CLAIM, seed=SEED, passed=passed,
        criterion="on aligned instances within the triangle inequality, the least cost at every makespan is the "
                  "same with and without central flights (0 counterexamples); both fixed crossed controls and at "
                  "least one random crossed instance are flagged; HiGHS and CP-SAT agree on every instance; a "
                  "search on tiny instances, not a proof",
        metrics={
            "aligned_compared": len(aligned_done), "aligned_counterexamples": len(aligned_cex),
            "aligned_unresolved": len(aligned_open),
            "aligned_outside_the_proved_cases": len(outside),
            "aligned_levels_compared": sum(r["levels"] for r in aligned_done),
            "crossed_compared": len(crossed_done), "crossed_changed": len(crossed_diff),
            "crossed_changed_share": round(len(crossed_diff) / max(1, len(crossed_done)), 4),
            "crossed_changed_ci95": [round(lo, 4), round(hi, 4)], "crossed_unresolved": len(crossed_open),
            "controls_flagged": f"{controls_flagged} of {len(controls)}",
            "solver_disagreements": len(disagree),
            "disagreement_examples": [{k: r[k] for k in ("family", "d", "db", "c", "D", "t", "p", "front_without",
                                                         "below", "with_central", "cpsat")} for r in disagree[:5]],
            "by_family_and_n": table,
            "by_family_and_size": dict(sorted(by_size.items())),
            "by_family_and_size_columns": ["equal", "changed", "unresolved or disagreeing"],
            "instances_file": f"{NAME}/instances.csv",
            "instances_sha256": C.sha256(out_dir / "instances.csv"),
            "flow_models_solved": sum(r["solves"] for r in done),
            "counterexample_list": [brief(r) for r in aligned_cex[:20]],
            "control_list": [brief(r) for r in controls],
            "crossed_examples": [brief(r) for r in crossed_diff[:5]],
            "retried_with_long_limit": retried,
            "first_pass_unresolved_kinds": dict(first_errors),
            "unresolved_kinds": dict(Counter(kind(r.get("error", "")) for r in aligned_open + crossed_open)),
            "unresolved_examples": [{k: r[k] for k in ("family", "d", "db", "c", "D", "t", "p", "error")}
                                    for r in (aligned_open + crossed_open)[:5]],
        },
        sizes={"aligned": f"{ALIGNED:,} random non-symmetric instances with d and dbar sorted alike, n in 2..4, "
                          f"p in 2..3, t in p+1..min(p+3, 6), d and dbar in [1,{DMAX}], c in [0,{CMAX}]; central "
                          "flights the shortest the triangle inequality allows (half) or uniform up to the shorter "
                          "hub detour, closed under shortest paths",
               "crossed": f"{CROSSED:,} instances drawn the same way with dbar sorted in the opposite order and "
                          "the shortest central flights",
               "reference": "flow model of flowplan.py, solved independently by HiGHS (infeasibility confirmed "
                            f"without presolve) and by CP-SAT on one thread, time limit {TIME_LIMIT:g} s per model; an "
                            "instance counts only if the two agree on every value",
               "limits": f"first pass {TIME_LIMIT:g} s per model on one thread, {C.WORKERS} processes; an instance "
                         f"left unresolved is solved again with {LONG_LIMIT} s per model (CP-SAT on "
                         f"{LONG_WORKERS} threads), 2 processes"},
        tests=["conj-aligned"], refutes=["conj-aligned"] if aligned_cex else [],
        hypothesis="Theorem 5.12 (the aligned conjecture until 29 November 2026, now machine-checked): in a "
                   "non-symmetric clique instance within the triangle inequality, if no pair of cities is ranked in "
                   "opposite order by the two hubs, central flights do not change the front.",
        explanation=f"{len(aligned_done):,} aligned instances compared at {sum(r['levels'] for r in aligned_done):,} "
                    f"levels, {len(outside):,} of them outside the proved cases (not symmetric, some central flight "
                    f"shorter than a hub detour): {len(aligned_cex)} counterexamples. On the crossed control, "
                    f"central flights change {len(crossed_diff)} of {len(crossed_done)} fronts, and "
                    f"{controls_flagged} of {len(controls)} fixed controls are flagged, so the test can see a "
                    f"difference. HiGHS and CP-SAT disagree on {len(disagree)} instances; {retried} instance "
                    f"solves needed the second pass, and {len(aligned_open) + len(crossed_open)} instances stay "
                    "unresolved. A check on tiny instances of a statement that Lean proves (Theorem 5.12), and a "
                    "measurement on crossed instances.",
        figures=figures,
    )
    result.write()
    return C.announce(result)


if __name__ == "__main__":
    sys.exit(replot() if "--replot" in sys.argv[1:] else main())
