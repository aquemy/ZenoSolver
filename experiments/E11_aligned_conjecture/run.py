"""E11, a search for counterexamples to the aligned conjecture.

The conjecture. Take a non-symmetric clique instance whose flight times satisfy the triangle
inequality on the flights that exist, and in which the two hubs rank the cities alike: no pair of
cities has d_x < d_y and dbar_y < dbar_x (no crossed pair). Then every plan is weakly dominated by
a plan that uses no central flight. So the front of the instance is the front of the same instance
without its central flights, which the solver computes and certifies (role configurations with
their template makespan; (A1-NS) holds there vacuously).

Why this family. With a crossed pair the statement is false: on d = (1, 3), dbar = (3, 1) with a
central flight of 2, a plane flying C_I -> 2 -> 1 -> C_G brings the makespan from 10 to 8
(Proposition 6.7). The 2023 paper names crossed pairs as the only case in which its pairing step
fails. Two special cases of the conjecture are proved: symmetric durations, and central flights at
least as long as a hub detour.

The test. The reference is the time-expanded integer flow model of doc/theory/checks/flowplan.py
(HiGHS), exact for integer durations and with no bound on landings. Let R0(M) be the least cost of
a plan with makespan at most M when the central flights are removed, and R(M) with them. Then
R <= R0, both are non-increasing, and both end at s * c_min (every plan lands at least s = 2t - p
times). R0 is a step function, so R = R0 everywhere as soon as R = R0 at the level just below each
drop of R0, including the level below its first feasible one. A counterexample is such a level
with R < R0; its plan is re-simulated by flowplan's simulator, which shares no code with the model.

Controls. The same test runs on a crossed family (d increasing, dbar decreasing, shortest central
flights), where differences must appear, and on two fixed instances, the line of Proposition 6.7
and a Euclidean map, which must both be flagged. Without them a pass would only show that the test
sees nothing.

Pass: no counterexample among the aligned instances, both fixed controls flagged, and at least one
crossed instance flagged. This is a search on tiny instances, not a proof.

`ZS_E11_ALIGNED` and `ZS_E11_CROSSED` override the sample sizes (for a quick run); `--replot` redraws the
figure from the stored summary.
"""

from __future__ import annotations

import os
import random
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import common as C  # noqa: E402

sys.path.insert(0, str(C.CHECKS))
import flowplan as fp  # noqa: E402  (read-only research program; HiGHS backend)

NAME, CLAIM, SEED = "E11_aligned_conjecture", "exp-e11-aligned-conjecture", 0
ALIGNED = int(os.environ.get("ZS_E11_ALIGNED", 20000))
CROSSED = int(os.environ.get("ZS_E11_CROSSED", 2000))
DMAX, CMAX, TIME_LIMIT = 12, 9, 120
INFEASIBLE = 10**9

LINE = {"family": "control", "name": "line (Proposition 6.7)", "d": [1, 3], "db": [3, 1], "c": [6, 1],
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


def test(job):
    """Compare the least-cost functions with and without central flights at every drop of the latter."""
    started = time.time()
    d, db, c, D, t, p = job["d"], job["db"], job["c"], job["D"], job["t"], job["p"]
    n, s = len(d), 2 * t - p
    none = [[0] * n for _ in range(n)]
    solves = [0]

    def least(table, M):
        solves[0] += 1
        r = fp.min_cost(d, db, c, table, t, p, M, time_limit=TIME_LIMIT)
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
        cex = None
        for M in drops:
            cost, plan = least(D, M - 1)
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
                   levels=len(drops), counterexample=cex)
    except Exception as e:  # a solver failure or a time limit: the instance is not counted
        out.update(status="unresolved", error=f"{type(e).__name__}: {e}")
    out.update(solves=solves[0], seconds=round(time.time() - started, 2))
    return out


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
    done = []
    with ProcessPoolExecutor(max_workers=C.WORKERS) as pool:
        for r in pool.map(test, jobs, chunksize=2):
            done.append(r)
            if len(done) % 200 == 0:
                bad = sum(x["status"] == "differs" and x["family"] == "aligned" for x in done)
                print(f"  {len(done)} / {len(jobs)} instances, {bad} aligned counterexamples", flush=True)

    def of(family, status=None):
        return [r for r in done if r["family"] == family and (status is None or r["status"] == status)]

    controls = of("control")
    aligned_ok, aligned_cex, aligned_open = of("aligned", "equal"), of("aligned", "differs"), of("aligned", "unresolved")
    crossed_ok, crossed_diff, crossed_open = of("crossed", "equal"), of("crossed", "differs"), of("crossed", "unresolved")
    aligned_done, crossed_done = aligned_ok + aligned_cex, crossed_ok + crossed_diff
    outside = [r for r in aligned_done if not useless(r["d"], r["db"], r["D"])]
    controls_flagged = sum(r["status"] == "differs" for r in controls)
    passed = (not aligned_cex and len(aligned_done) > 0 and controls_flagged == len(controls)
              and len(crossed_diff) > 0)

    sizes_n = sorted({len(r["d"]) for r in done if r["family"] != "control"})
    table = {fam: {f"n={n}": [sum(len(r["d"]) == n for r in rs), sum(len(r["d"]) == n for r in diff)]
                   for n in sizes_n}
             for fam, rs, diff in (("aligned", aligned_done, aligned_cex), ("crossed", crossed_done, crossed_diff))}

    figures = plot(table, passed, len(aligned_cex))

    lo, hi = C.wilson(len(crossed_diff), len(crossed_done))
    result = C.Result(
        name=NAME, claim=CLAIM, seed=SEED, passed=passed,
        criterion="on aligned instances within the triangle inequality, the least cost at every makespan is the "
                  "same with and without central flights (0 counterexamples); both fixed crossed controls and at "
                  "least one random crossed instance are flagged; a search on tiny instances, not a proof",
        metrics={
            "aligned_compared": len(aligned_done), "aligned_counterexamples": len(aligned_cex),
            "aligned_unresolved": len(aligned_open),
            "aligned_outside_the_proved_cases": len(outside),
            "aligned_levels_compared": sum(r["levels"] for r in aligned_done),
            "crossed_compared": len(crossed_done), "crossed_changed": len(crossed_diff),
            "crossed_changed_share": round(len(crossed_diff) / max(1, len(crossed_done)), 4),
            "crossed_changed_ci95": [round(lo, 4), round(hi, 4)], "crossed_unresolved": len(crossed_open),
            "controls_flagged": f"{controls_flagged} of {len(controls)}",
            "by_family_and_n": table,
            "flow_models_solved": sum(r["solves"] for r in done),
            "counterexample_list": [brief(r) for r in aligned_cex[:20]],
            "control_list": [brief(r) for r in controls],
            "crossed_examples": [brief(r) for r in crossed_diff[:5]],
            "unresolved_examples": [{k: r[k] for k in ("family", "d", "db", "c", "D", "t", "p", "error")}
                                    for r in (aligned_open + crossed_open)[:5]],
        },
        sizes={"aligned": f"{ALIGNED:,} random non-symmetric instances with d and dbar sorted alike, n in 2..4, "
                          f"p in 2..3, t in p+1..min(p+3, 6), d and dbar in [1,{DMAX}], c in [0,{CMAX}]; central "
                          "flights the shortest the triangle inequality allows (half) or uniform up to the shorter "
                          "hub detour, closed under shortest paths",
               "crossed": f"{CROSSED:,} instances drawn the same way with dbar sorted in the opposite order and "
                          "the shortest central flights",
               "reference": f"flow model of flowplan.py (HiGHS), time limit {TIME_LIMIT} s per model"},
        tests=["conj-aligned"], refutes=["conj-aligned"] if aligned_cex else [],
        hypothesis="Aligned conjecture: in a non-symmetric clique instance within the triangle inequality, if no "
                   "pair of cities is ranked in opposite order by the two hubs, central flights do not change the "
                   "front.",
        explanation=f"{len(aligned_done):,} aligned instances compared at {sum(r['levels'] for r in aligned_done):,} "
                    f"levels, {len(outside):,} of them outside the proved cases (not symmetric, some central flight "
                    f"shorter than a hub detour): {len(aligned_cex)} counterexamples. On the crossed control, "
                    f"central flights change {len(crossed_diff)} of {len(crossed_done)} fronts, and "
                    f"{controls_flagged} of {len(controls)} fixed controls are flagged, so the test can see a "
                    "difference. Evidence on tiny instances, not a proof.",
        figures=figures,
    )
    result.write()
    return C.announce(result)


if __name__ == "__main__":
    sys.exit(replot() if "--replot" in sys.argv[1:] else main())
