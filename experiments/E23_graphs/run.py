"""E23, fronts of instances on a flight graph: how many `zeno graph` certifies, and how big.

`zeno graph FILE` (zeno/graph_solve.hpp) computes the front of an instance on a flight graph (a graph
whose flights may be one-way, join the hubs, or join a location to itself): plans from the thread
configurations on the graph and from the metric closure, each simulated on the graph; bounds from
trees of case splits on the landings and on the flights, each case closed by the price bound on the
graph (Proposition 8.16), found by a linear program and verified by the checker's own evaluation. A
front is exact when its certificate (format v3) is accepted by the checker (Theorem 8.17).

E23 measures, with no tuning on the data:

  A  the two samples of doc/theory/graph-certificates.md, §6 (data/sample1.jsonl: 200 random sparse
     graphs; data/sample2.jsonl: 150 graphs with fronts of at least 3 points), whose true fronts the
     flow model of doc/theory/checks/graph_checks.py computed (CP-SAT, each front complete): the fronts
     zeno certifies, against the truth; both checkers on every certificate; the gaps left open; the
     time per instance;
  B  a size sweep: random graphs of the generator of sample 1 with n = 4 .. 64 cities, p = 1, 2 and
     t - p = 0 .. 4, three per cell (an undirected graph, one with one-way flights, one with a flight
     between the hubs), each run with a time limit of 60 s: the instances certified within 10 s and
     within 60 s, and the largest n at which they are.

Pass: no instance fails (a crash, or a front or a certificate that cannot be read); zeno writes a
certificate exactly when it reports the front exact; both checkers accept every certificate; every
front of A that zeno reports exact is the true front. The counts are measurements, not a criterion.

`ZS_EXPERIMENT_WORKERS` sets the processes (3 by default). `run.py --tables` writes the tables again
from summary.json. Every finished run is kept in build/experiments/E23_graphs, so an interrupted run
resumes.
"""

from __future__ import annotations

import hashlib
import json
import os
import random
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
os.environ.setdefault("ZS_EXPERIMENT_WORKERS", "3")
import common as C  # noqa: E402

NAME, CLAIM, SEED = "E23_graphs", "exp-e23-graphs", 20261207
HERE = Path(__file__).resolve().parent
WORK = C.REPO / "build" / "experiments" / NAME
WORKERS = int(os.environ["ZS_EXPERIMENT_WORKERS"])
SAMPLES = {"sample1": HERE / "data" / "sample1.jsonl", "sample2": HERE / "data" / "sample2.jsonl"}
SAMPLE_TIMEOUT = 600  # s per instance of A (the pilot took 0.8 s at most)
SWEEP_TIMEOUT = 60  # s per instance of B
LEAN_TIMEOUT = 600
SWEEP_N = [4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256]
SWEEP_P = [1, 2]
SWEEP_R = [0, 1, 2, 3, 4]
SWEEP_FAMILIES = ["und", "oneway", "hub"]


# --- instances ------------------------------------------------------------------------------------


def graph_text(n: int, t: int, p: int, c: list[int], flights: list[list[int]]) -> str:
    lines = ["zeno-graph 1", f"graph {n} {t} {p}", "c " + " ".join(map(str, c)), f"flights {len(flights)}"]
    lines += [f"{a} {b} {d}" for a, b, d in flights]
    return "\n".join(lines + ["end"]) + "\n"


def reaches(n: int, flights, a: int, b: int) -> bool:
    seen, todo = {a}, [a]
    while todo:
        x = todo.pop()
        for f, g, _ in flights:
            if f == x and g not in seen:
                seen.add(g)
                todo.append(g)
    return b in seen


def draw(rng: random.Random, n: int, kind: str) -> tuple[list[int], list[list[int]]]:
    """The generator of sample 1 (doc/theory/graph-certificates.md, §6), for any n: a random spanning
    tree on the n + 2 locations plus 1 to 4 more two-way flights, durations 1 to 3, costs 0 to 9 (not
    all 0); 'oneway': 1 to 3 directed flights removed; 'hub': a flight between the hubs of duration 2
    to 6, one-way in half of the draws. Kept when C_I and C_G reach each other."""
    V, G = n + 2, n + 1
    while True:
        E = set()
        order = list(range(V))
        rng.shuffle(order)
        for i in range(1, V):
            a, b = order[i], order[rng.randrange(i)]
            E.add((min(a, b), max(a, b)))
        for _ in range(rng.randint(1, 4)):
            a, b = rng.randrange(V), rng.randrange(V)
            if a != b:
                E.add((min(a, b), max(a, b)))
        E.discard((0, G))
        dur = {}
        for e in sorted(E):
            v = rng.randint(1, 3)
            dur[e] = dur[(e[1], e[0])] = v
        if kind == "hub":
            v = rng.randint(2, 6)
            dur[(0, G)] = v
            if rng.random() < 0.5:
                dur[(G, 0)] = v
        if kind == "oneway":
            keys = sorted(dur)
            for _ in range(rng.randint(1, 3)):
                dur.pop(keys[rng.randrange(len(keys))], None)
        c = [rng.randint(0, 9) for _ in range(n)]
        flights = [[a, b, d] for (a, b), d in sorted(dur.items())]
        if any(c) and reaches(n, flights, 0, G) and reaches(n, flights, G, 0):
            return c, flights


def draw_tradeoff(rng: random.Random, n: int, kind: str) -> tuple[list[int], list[list[int]]]:
    """The generator of sample 2 (doc/theory/graph-certificates.md, §6), for any n, without its filter
    on the true front: every city has a speed in {1, 2, 3} (at least one of 1 and one of 3); a flight
    lasts the larger speed of its ends (a hub has speed 1) plus 0 or 1; the landing cost falls with the
    speed (0 to 2 for speed 3, about 3 (3 - s) + 3 otherwise); a spanning tree plus 2 to 5 more two-way
    flights; 'oneway': 1 to 3 directed flights removed; 'hub': a slow flight between the hubs (4 to 7,
    one-way in half of the draws). Kept when C_I and C_G reach each other."""
    V, G = n + 2, n + 1
    while True:
        speed = [1] + [rng.randint(1, 3) for _ in range(n)] + [1]
        if 1 not in speed[1:-1] or 3 not in speed[1:-1]:
            continue
        E = set()
        order = list(range(V))
        rng.shuffle(order)
        for i in range(1, V):
            a, b = order[i], order[rng.randrange(i)]
            E.add((min(a, b), max(a, b)))
        for _ in range(rng.randint(2, 5)):
            a, b = rng.randrange(V), rng.randrange(V)
            if a != b:
                E.add((min(a, b), max(a, b)))
        E.discard((0, G))
        dur = {}
        for e in sorted(E):
            v = max(speed[e[0]], speed[e[1]]) + rng.randint(0, 1)
            dur[e] = dur[(e[1], e[0])] = v
        if kind == "hub":
            v = rng.randint(4, 7)
            dur[(0, G)] = v
            if rng.random() < 0.5:
                dur[(G, 0)] = v
        if kind == "oneway":
            keys = sorted(dur)
            for _ in range(rng.randint(1, 3)):
                dur.pop(keys[rng.randrange(len(keys))], None)
        c = [rng.randint(0, 2) if speed[i + 1] == 3 else max(1, 3 * (3 - speed[i + 1]) + 3 + rng.randint(-1, 1)) for i in range(n)]
        flights = [[a, b, d] for (a, b), d in sorted(dur.items())]
        if reaches(n, flights, 0, G) and reaches(n, flights, G, 0):
            return c, flights


def sweep_items(part: str = "sweep") -> list[dict]:
    rng = random.Random(SEED if part == "sweep" else SEED + 1)
    gen = draw if part == "sweep" else draw_tradeoff
    items = []
    for n in SWEEP_N:
        for p in SWEEP_P:
            for r in SWEEP_R:
                for kind in SWEEP_FAMILIES:
                    c, flights = gen(rng, n, kind)
                    items.append({"part": part, "id": f"n{n}-p{p}-r{r}-{kind}", "family": kind, "n": n, "t": p + r, "p": p,
                                  "c": c, "flights": flights, "timeout": SWEEP_TIMEOUT})
    return items


def sample_items() -> list[dict]:
    items = []
    for name, path in SAMPLES.items():
        for line in open(path):
            r = json.loads(line)
            items.append({"part": name, "id": f"{name}-{r['id']}", "family": r["fam"], "n": r["n"], "t": r["t"], "p": r["p"], "c": r["c"],
                          "flights": r["flights"], "truth": sorted([list(x) for x in r["front"]], key=lambda x: x[1]), "timeout": SAMPLE_TIMEOUT})
    return items


# --- one run ---------------------------------------------------------------------------------------


def run_one(item: dict) -> dict:
    text = graph_text(item["n"], item["t"], item["p"], item["c"], item["flights"])
    key = hashlib.sha256((text + str(item["timeout"]) + C.sha256(C.ZENO) + C.sha256(C.LEAN_CHECK)).encode()).hexdigest()[:16]
    d = WORK / item["part"]
    d.mkdir(parents=True, exist_ok=True)
    done = d / f"{item['id']}.{key}.json"
    if done.exists():
        return json.loads(done.read_text())
    graph, cert = d / f"{item['id']}.graph", d / f"{item['id']}.cert"
    graph.write_text(text)
    cert.unlink(missing_ok=True)
    out = {k: item[k] for k in ("part", "id", "family", "n", "t", "p") if k in item}
    out["flights"] = len(item["flights"])
    t0 = time.perf_counter()
    try:
        proc = subprocess.run([str(C.ZENO), "graph", str(graph), "--certificate", str(cert), "--stats"], capture_output=True, text=True,
                              timeout=item["timeout"])
        out["seconds"] = round(time.perf_counter() - t0, 3)
    except subprocess.TimeoutExpired:
        out.update(status="timeout", seconds=float(item["timeout"]))
        done.write_text(json.dumps(out))
        return out
    err = proc.stderr
    out["front"] = sorted([[int(x) for x in line.split()] for line in proc.stdout.splitlines() if line.strip()], key=lambda x: x[1])
    out["exact"] = "the front is exact" in err
    out["bracket"] = "the front is a bracket" in err
    out["no_plan"] = "no plan found" in err
    out["certificate"] = cert.exists()
    out["gaps"] = max(len(out["front"]) - 1, 0)
    out["gaps_open"] = err.count("  open gap between makespans")
    out["fastest_certified"] = "fastest point: certified" in err
    out["floor_certified"] = "floor: certified" in err
    out["thread_complete"] = "searched to the end" in err
    out["closure_points"] = next((int(l.split(" from the metric closure")[0].split(", ")[-1].split()[0]) for l in err.splitlines() if l.startswith("plans:")), 0)
    out["returncode"] = proc.returncode
    expected_rc = 0 if out["exact"] else 1  # --certificate on a bracket, or without a plan, exits 1
    out["status"] = "ok" if proc.returncode == expected_rc and (out["exact"] or out["bracket"] or out["no_plan"]) else "failed"
    if out["status"] != "ok":
        out["error"] = err.strip().splitlines()[-1] if err.strip() else f"exit {proc.returncode}"
    if "truth" in item:
        out["truth"] = item["truth"]
        out["same_front"] = out["front"] == item["truth"]
    if out["certificate"]:
        out["cert_bytes"] = cert.stat().st_size
        c = subprocess.run([str(C.ZENO), "check", str(cert)], capture_output=True, text=True, timeout=LEAN_TIMEOUT)
        out["cpp_check"] = "accepted" if c.returncode == 0 else "rejected"
        t1 = time.perf_counter()
        try:
            lean = subprocess.run([str(C.LEAN_CHECK), str(cert)], capture_output=True, text=True, timeout=LEAN_TIMEOUT)
            out["lean_check"] = "accepted" if lean.returncode == 0 else "rejected"
        except subprocess.TimeoutExpired:
            out["lean_check"] = "timeout"
        out["lean_seconds"] = round(time.perf_counter() - t1, 3)
        text = cert.read_text()
        out["fbranch"] = text.count("fbranch")
        out["branch"] = text.count(" branch ")
    done.write_text(json.dumps(out))
    return out


def run_all(items: list[dict]) -> list[dict]:
    with ProcessPoolExecutor(WORKERS) as ex:
        return list(ex.map(run_one, items))


# --- summary ---------------------------------------------------------------------------------------


def share(k: int, n: int) -> dict:
    lo, hi = C.wilson(k, n) if n else (0.0, 0.0)
    return {"count": k, "of": n, "share": round(k / n, 4) if n else None, "wilson95": [round(lo, 4), round(hi, 4)]}


def quantiles(xs: list[float]) -> dict:
    xs = sorted(xs)
    if not xs:
        return {"count": 0, "median": None, "p90": None, "max": None}
    return {"count": len(xs), "median": xs[len(xs) // 2], "p90": xs[min(len(xs) - 1, int(0.9 * len(xs)))], "max": xs[-1]}


def summarise_sample(rows: list[dict]) -> dict:
    ok = [r for r in rows if r["status"] == "ok"]
    exact = [r for r in ok if r["exact"]]
    gaps = sum(r["gaps"] for r in ok)
    return {
        "instances": len(rows),
        "exact": share(len(exact), len(rows)),
        "exact_and_true_front": sum(r["same_front"] for r in exact),
        "exact_but_not_the_true_front": sum(not r["same_front"] for r in exact),
        "same_front_as_truth": share(sum(r.get("same_front", False) for r in ok), len(rows)),
        "both_checkers_accept": sum(r.get("cpp_check") == "accepted" and r.get("lean_check") == "accepted" for r in ok),
        "points": sum(len(r["front"]) for r in ok),
        "true_points": sum(len(r["truth"]) for r in rows),
        "gaps": gaps,
        "gaps_open": sum(r["gaps_open"] for r in ok),
        "fastest_uncertified": sum(not r["fastest_certified"] for r in ok),
        "floor_uncertified": sum(not r["floor_certified"] for r in ok),
        "with_flight_split": sum(r.get("fbranch", 0) > 0 for r in exact),
        "with_landing_split": sum(r.get("branch", 0) > 0 for r in exact),
        "thread_search_complete": sum(r["thread_complete"] for r in ok),
        "seconds": quantiles([r["seconds"] for r in rows]),
        "lean_seconds": quantiles([r["lean_seconds"] for r in ok if "lean_seconds" in r]),
        "by_family": {f: share(sum(r["exact"] for r in ok if r["family"] == f), sum(r["family"] == f for r in rows)) for f in sorted({r["family"] for r in rows})},
    }


def summarise_sweep(rows: list[dict]) -> dict:
    cells = {}
    for r in rows:
        key = f"n={r['n']} p={r['p']} t-p={r['t'] - r['p']}"
        cell = cells.setdefault(key, {"n": r["n"], "p": r["p"], "r": r["t"] - r["p"], "instances": 0, "certified_10s": 0, "certified_60s": 0,
                                      "timeouts": 0, "brackets": 0, "seconds": []})
        cell["instances"] += 1
        certified = r["status"] == "ok" and r["exact"] and r.get("lean_check") == "accepted" and r.get("cpp_check") == "accepted"
        cell["certified_60s"] += certified
        cell["certified_10s"] += certified and r["seconds"] <= 10
        cell["timeouts"] += r["status"] == "timeout"
        cell["brackets"] += r["status"] == "ok" and not r["exact"]
        cell["seconds"].append(r["seconds"])
    for cell in cells.values():
        cell["seconds"] = quantiles(cell["seconds"])
    largest = {}
    for p in SWEEP_P:
        for r_ in SWEEP_R:
            mine = [c for c in cells.values() if c["p"] == p and c["r"] == r_]
            largest[f"p={p} t-p={r_}"] = {
                "largest_n_all_certified_10s": max([c["n"] for c in mine if c["certified_10s"] == c["instances"]], default=None),
                "largest_n_all_certified_60s": max([c["n"] for c in mine if c["certified_60s"] == c["instances"]], default=None),
                "largest_n_some_certified_60s": max([c["n"] for c in mine if c["certified_60s"] > 0], default=None),
            }
    certified = [r for r in rows if r["status"] == "ok" and r["exact"]]
    points = [len(r["front"]) for r in rows if r["status"] == "ok"]
    by_n = {}
    for n in SWEEP_N:
        mine = [r for r in rows if r["n"] == n]
        ok = [r for r in mine if r["status"] == "ok"]
        by_n[str(n)] = {"instances": len(mine), "certified": sum(r["exact"] for r in ok), "brackets": sum(not r["exact"] for r in ok),
                        "timeouts": len(mine) - len(ok), "points": quantiles([len(r["front"]) for r in ok]),
                        "one_point_fronts": sum(len(r["front"]) == 1 for r in ok), "seconds": quantiles([r["seconds"] for r in mine]),
                        "lean_seconds": quantiles([r["lean_seconds"] for r in ok if "lean_seconds" in r])}
    return {"instances": len(rows), "points": quantiles(points), "one_point_fronts": sum(p == 1 for p in points), "by_n": by_n, "certified_60s": share(len(certified), len(rows)),
            "certified_10s": share(sum(r["seconds"] <= 10 for r in certified), len(rows)),
            "timeouts": sum(r["status"] == "timeout" for r in rows), "brackets": sum(r["status"] == "ok" and not r["exact"] for r in rows),
            "brackets_thread_search_stopped": sum(r["status"] == "ok" and not r["exact"] and not r["thread_complete"] for r in rows),
            "brackets_fastest_uncertified": sum(r["status"] == "ok" and not r["exact"] and not r["fastest_certified"] for r in rows),
            "brackets_open_gaps": sum(r["gaps_open"] for r in rows if r["status"] == "ok" and not r["exact"]),
            "largest": largest, "cells": cells,
            "lean_seconds": quantiles([r["lean_seconds"] for r in rows if "lean_seconds" in r]),
            "cert_bytes": quantiles([r["cert_bytes"] for r in rows if "cert_bytes" in r])}


def write_tables(summary: dict | None = None) -> None:
    d = C.RESULTS / NAME
    s = summary or json.loads((d / "summary.json").read_text())
    m = s["metrics"]
    lines = ["# E23: fronts of instances on a flight graph", "", "Written by `experiments/E23_graphs/run.py` from `summary.json`.", "",
             "## A. The two samples (true fronts from the flow model)", "",
             "| | sample 1 | sample 2 |", "|---|---|---|"]
    a, b = m["samples"]["sample1"], m["samples"]["sample2"]

    def cell(x: dict) -> str:
        return f"{x['count']} of {x['of']}"
    rows = [("instances", a["instances"], b["instances"]),
            ("fronts exact (certificate accepted by both checkers)", cell(a["exact"]), cell(b["exact"])),
            ("... and equal to the true front", a["exact_and_true_front"], b["exact_and_true_front"]),
            ("exact but not the true front", a["exact_but_not_the_true_front"], b["exact_but_not_the_true_front"]),
            ("fronts equal to the true front", cell(a["same_front_as_truth"]), cell(b["same_front_as_truth"])),
            ("points (true points)", f"{a['points']} ({a['true_points']})", f"{b['points']} ({b['true_points']})"),
            ("gaps, open", f"{a['gaps']}, {a['gaps_open']}", f"{b['gaps']}, {b['gaps_open']}"),
            ("fastest point / floor not certified", f"{a['fastest_uncertified']} / {a['floor_uncertified']}", f"{b['fastest_uncertified']} / {b['floor_uncertified']}"),
            ("exact fronts with a split on the landings / on the flights", f"{a['with_landing_split']} / {a['with_flight_split']}",
             f"{b['with_landing_split']} / {b['with_flight_split']}"),
            ("thread search to its end", a["thread_search_complete"], b["thread_search_complete"]),
            ("seconds per instance: median, 90%, max", f"{a['seconds']['median']}, {a['seconds']['p90']}, {a['seconds']['max']}",
             f"{b['seconds']['median']}, {b['seconds']['p90']}, {b['seconds']['max']}"),
            ("Lean checker, seconds: median, max", f"{a['lean_seconds']['median']}, {a['lean_seconds']['max']}", f"{b['lean_seconds']['median']}, {b['lean_seconds']['max']}")]
    lines += [f"| {r[0]} | {r[1]} | {r[2]} |" for r in rows]
    for key, title in (("sweep", "B. Size sweep, the generator of sample 1"), ("tradeoff_sweep", "C. Size sweep, the generator of sample 2 (trade-offs)")):
        w = m.get(key)
        if not w:
            continue
        lines += ["", f"## {title} (time limit 60 s; 3 graphs per cell: undirected, one-way flights, a flight between the hubs)", "",
                  f"{w['instances']} instances; certified within 60 s: {cell(w['certified_60s'])}; within 10 s: {cell(w['certified_10s'])}; "
                  f"time limit reached: {w['timeouts']}; brackets: {w['brackets']} (the thread search stopped at its work limit in "
                  f"{w['brackets_thread_search_stopped']}; fastest point uncertified in {w['brackets_fastest_uncertified']}; "
                  f"{w['brackets_open_gaps']} open gaps); fronts of one point: {w['one_point_fronts']}.", "",
                  "By n: certified, brackets, time limit, points per front (median, max), seconds (median, max), Lean checker seconds (max):", "",
                  "| n | instances | certified | brackets | time limit | points | seconds | Lean |", "|---|---|---|---|---|---|---|---|"]
        for n in map(str, SWEEP_N):
            v = w["by_n"][n]
            lines.append(f"| {n} | {v['instances']} | {v['certified']} | {v['brackets']} | {v['timeouts']} | {v['points']['median']}, {v['points']['max']} | "
                         f"{v['seconds']['median']}, {v['seconds']['max']} | {v['lean_seconds']['max']} |")
        lines += ["", "Certified within 10 s / within 60 s, of 3, by n (rows) and p, t - p (columns):", ""]
        cols = [(p, r) for p in SWEEP_P for r in SWEEP_R]
        lines.append("| n | " + " | ".join(f"p={p} t-p={r}" for p, r in cols) + " |")
        lines.append("|---|" + "---|" * len(cols))
        for n in SWEEP_N:
            row = []
            for p, r in cols:
                c = w["cells"].get(f"n={n} p={p} t-p={r}")
                row.append(f"{c['certified_10s']} / {c['certified_60s']}" if c else "-")
            lines.append(f"| {n} | " + " | ".join(row) + " |")
        lines += ["", "Largest n with all 3 certified within 10 s / within 60 s / with at least one within 60 s:", "",
                  "| p, t - p | 10 s | 60 s | some, 60 s |", "|---|---|---|---|"]
        for k, v in w["largest"].items():
            lines.append(f"| {k} | {v['largest_n_all_certified_10s']} | {v['largest_n_all_certified_60s']} | {v['largest_n_some_certified_60s']} |")
    (d / "tables.md").write_text("\n".join(lines) + "\n")


def main() -> int:
    if "--tables" in sys.argv:
        write_tables()
        return 0
    C.require_zeno()
    C.require_lean()
    items = sample_items() + sweep_items() + sweep_items("tradeoff")
    rows = run_all(items)
    problems = []
    for r in rows:
        where = r["id"]
        if r["status"] == "failed":
            problems.append(f"{where}: {r.get('error')}")
        if r["status"] != "ok":
            continue
        if r["certificate"] != r["exact"]:
            problems.append(f"{where}: {'a certificate without an exact front' if r['certificate'] else 'exact without a certificate'}")
        if r["certificate"] and (r.get("cpp_check") != "accepted" or r.get("lean_check") != "accepted"):
            problems.append(f"{where}: a checker does not accept the certificate (zeno check {r.get('cpp_check')}, Lean {r.get('lean_check')})")
        if r["exact"] and "truth" in r and not r["same_front"]:
            problems.append(f"{where}: reported exact, and the true front differs")
    samples = {s: summarise_sample([r for r in rows if r["part"] == s]) for s in SAMPLES}
    sweep = summarise_sweep([r for r in rows if r["part"] == "sweep"])
    tradeoff = summarise_sweep([r for r in rows if r["part"] == "tradeoff"])
    metrics = {"samples": samples, "sweep": sweep, "tradeoff_sweep": tradeoff, "problems": problems[:50], "problem_count": len(problems),
               "failed": sum(r["status"] == "failed" for r in rows), "commit": C._git("rev-parse", "HEAD"), "workers": WORKERS,
               "load_average": list(os.getloadavg())}
    a, b = samples["sample1"], samples["sample2"]
    explanation = (f"Sample 1: {a['exact']['count']} of {a['instances']} fronts exact, {a['exact_and_true_front']} of them the true front; "
                   f"sample 2: {b['exact']['count']} of {b['instances']}, {b['exact_and_true_front']} the true front. "
                   f"Open gaps: {a['gaps_open']} of {a['gaps']} and {b['gaps_open']} of {b['gaps']}. "
                   f"Sweep: {sweep['certified_60s']['count']} of {sweep['instances']} certified within 60 s, "
                   f"{sweep['certified_10s']['count']} within 10 s; trade-off sweep: {tradeoff['certified_60s']['count']} of "
                   f"{tradeoff['instances']} within 60 s, {tradeoff['certified_10s']['count']} within 10 s. {len(problems)} problems. Timings on a shared machine: indicative only.")
    result = C.Result(
        name=NAME, claim=CLAIM, seed=SEED, passed=not problems,
        criterion="no instance fails; zeno writes a certificate exactly when it reports the front exact; both checkers accept every "
                  "certificate; every front of the samples that zeno reports exact is the true front of the flow model. The counts are "
                  "measurements, not a criterion",
        hypothesis="On small random flight graphs, zeno graph finds the true front with a plan per point and certifies it with trees of case "
                   "splits, in certificates that both checkers accept.",
        explanation=explanation, metrics=metrics,
        sizes={"sample1": a["instances"], "sample2": b["instances"], "sweep": sweep["instances"], "tradeoff_sweep": tradeoff["instances"], "sweep_n": SWEEP_N, "sweep_p": SWEEP_P,
               "sweep_t_minus_p": SWEEP_R, "per_cell": len(SWEEP_FAMILIES)},
        binaries=[C.ZENO, C.LEAN_CHECK])
    result.write()
    write_tables(json.loads((C.RESULTS / NAME / "summary.json").read_text()))
    return C.announce(result)


if __name__ == "__main__":
    sys.exit(main())
