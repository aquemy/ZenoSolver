"""E19, the linear program of the prices: what zeno certifies with it, and what it costs.

E18 found that for 55% of the fastest points and gaps that zeno leaves uncertified on crossed
instances, prices of Proposition 3.8 that close the item exist and zeno's search (a supergradient
ascent) misses them. The price search now solves the linear program of the prices first
(zeno::solvePriceProgram, by column generation; switch `price-program`) and runs the ascent only
where the program stops without a verdict. Every price still goes through zeno::evaluatePrice, and
the certificates and both checkers are unchanged.

E19 measures the solver before (`--switches price-program=off`: the ascent alone) and after (the
default command), on the same instances, one after the other in the same process:

  A  E18's instances (its cells and draws, imported; its committed items.csv gives the class of every
     item that zeno left uncertified): how many items of class b1 are certified now, whole fronts by
     family against E18's forecasts, what remains and why, and whether anything certified now is an
     item where the flow model of all plans has a better plan (class a: a contradiction) or where
     E18's program found no prices;
  B  E15's crossed cells (both crossed families, every cell, 100 draws): the fronts certified before
     and after, and the run time per instance before and after;
  C  mutants of a sample of the certificates that exist only with the program: E8's seven mutations
     and three on the prices themselves.

Every certificate of the default command is checked by `zeno check` and by the Lean `zeno-check`.

Pass: on every instance where neither run reached the time limit (--refine-seconds, a wall clock),
the two arms have the same points and no item certified before is uncertified after; nothing certified after is in E18's class a (0 contradictions with the flow model), and
nothing in a class where E18's program found no prices; zeno writes a certificate whenever it
reports a front exact, and no checker rejects one; no checker accepts a mutant that must be rejected; no instance fails. The shares and the times are
measurements.

The design, the sizes and the limits are in README.md; the constants below are that design.
`ZS_EXPERIMENT_WORKERS` sets the processes (4 by default). `ZS_E19_DRAWS` caps the draws per cell
and `ZS_E19_NS` restricts n (a quick run). `run.py --tables` writes the tables again from
summary.json. Every finished cell is kept in build/experiments/E19_price_program, so an interrupted
run resumes.
"""

from __future__ import annotations

import csv
import hashlib
import importlib.util
import json
import multiprocessing
import os
import random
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


E18 = load("e18_run", C.EXPERIMENTS / "E18_gap_diagnosis" / "run.py")  # its cells and draws; it loads E15 and the pool tool
E8 = load("e8_run", C.EXPERIMENTS / "E8_certificates" / "run.py")  # the certificate reader and the mutations
E15, pool = E18.E15, E18.pool

NAME, CLAIM, SEED = "E19_price_program", "exp-e19-price-program", 0
HERE = Path(__file__).resolve().parent
WORK = C.REPO / "build" / "experiments" / NAME
WORKERS = int(os.environ["ZS_EXPERIMENT_WORKERS"])
E18_RESULTS = C.RESULTS / "E18_gap_diagnosis"

# --- the design (README.md states it; change both together) --------------------------------------

ARMS = {"before": ["--switches", "price-program=off"], "after": []}  # added to E15's command
OLD_DENOMINATORS = (1, 2, 3, 4, 6, 8, 12)  # those of the ascent (PriceSearchOptions::denominators)
MUTANT_BASES = 300  # certificates that exist only with the program, drawn among part A's
PRICE_MUTATIONS = ("drop-prices", "double-denominator", "halve-prices")
POOL_JOBS = 200  # cells per pool of processes
# E18's forecasts of the fronts certified (the keys of its table of fronts, LADDER in its run.py)
FORECASTS = ("zeno's search with 5,000 iterations", "the best prices of Proposition 3.8 (extracted and verified)")

CAP = int(os.environ["ZS_E19_DRAWS"]) if "ZS_E19_DRAWS" in os.environ else None
ONLY_NS = tuple(int(x) for x in os.environ["ZS_E19_NS"].split(",")) if "ZS_E19_NS" in os.environ else None


def e18_cells() -> list[tuple]:
    return [(f, n, p, t, E18.DRAWS[f] if CAP is None else min(E18.DRAWS[f], CAP)) for f in E18.FAMILIES for n in E18.NS[f]
            if ONLY_NS is None or n in ONLY_NS for (p, t) in E18.PT[f]]


def e15_cells() -> list[tuple]:
    return [(f, n, p, t, E15.FAMILIES[f][2] if CAP is None else min(E15.FAMILIES[f][2], CAP)) for f in E15.CROSSED
            for (n, p, t) in E15.CELLS if ONLY_NS is None or n in ONLY_NS]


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
    ps = js.get("price_search") or {}
    fastest, gaps = js["fastest"], js["gaps"]

    def item(x: dict) -> list:
        """[certified, kind, denominator of its prices or None]"""
        return [bool(x["certified"]), x["kind"], (x.get("price") or {}).get("denominator")]

    return {"status": "ok", "seconds": seconds, "solver_seconds": round(sum(js["seconds"].values()), 4),
            "price_seconds": round(ps.get("seconds", 0.0), 6), "front": [[q["cost"], q["makespan"]] for q in js["front"]],
            "exact": bool(js["certified"]), "items": [item(fastest), *[item(g) for g in gaps]],
            "price": {k: ps.get(k, 0) for k in ("gaps_tried", "gaps_certified", "gaps_skipped", "fastest_tried", "fastest_certified",
                                                "fastest_skipped", "out_of_time", "iterations", "evaluations", "program_searches",
                                                "program_certified", "program_without_prices", "program_unfinished", "pivots")},
            "certificate": r.returncode == 0 and cert.exists() and cert.stat().st_size > 0}


def run_instance(family: str, n: int, p: int, t: int, index: int, keep: bool) -> dict:
    row = {"family": family, "n": n, "p": p, "t": t, "index": index}
    inst = pool.draw_one(E15.cell_spec(family, n, p, t), index, str(E15.zeno_wrapper()), E15.DRAW_TIMEOUT).instance
    text = inst.data_file()
    row["sha"] = hashlib.sha256(text.encode()).hexdigest()[:16]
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
            if keep and not row["before"]["exact"]:  # a certificate that exists only with the program: a base for the mutants
                row["certificate_text"] = (tmp / "after.cert").read_text()
        same = row["before"]["front"] == after["front"]
        row.update(status="ok", same_front=same, points=len(after["front"]))
        if not keep:  # part B keeps the counts, not the fronts
            for arm in ARMS:
                del row[arm]["front"]
    return row


def run_cell(job: dict) -> list[dict]:
    family, n, p, t, count = job["task"]
    rows = []
    for index in range(count):
        try:
            rows.append(run_instance(family, n, p, t, index, job["keep"]))
        except Exception as e:  # never dropped: the instance is reported as failed
            rows.append({"family": family, "n": n, "p": p, "t": t, "index": index, "status": "error",
                         "error": f"{type(e).__name__}: {e}"[:400]})
    return rows


# --- part C: mutants of the certificates that exist only with the program ----------------------------


def price_lines(cert) -> list[tuple[int, str, int | None]]:
    """(line, `gap` or `fast`, the cost to reach) of every use of the price bound in a certificate."""
    front = cert.front()
    out = []
    i = cert.index("fastest")
    if cert.lines[i].split()[1] == "price":
        out.append((i, "fast", None))
    for k, g in enumerate(cert.gap_lines()):
        if cert.lines[g].split()[1] == "price":
            out.append((g, "gap", front[k][0]))
    return out


def price_mutation(which: str):
    """A mutation of the prices of one use of the price bound. It must be rejected exactly when zeno's
    evaluation of the mutated prices (price_verify.cpp: zeno::evaluatePrice, nothing else) no longer
    reaches the cost of the point before the gap, or no longer rules out the level."""

    def mutate(cert, rng):
        uses = price_lines(cert)
        if not uses:
            return None
        line, kind, target = rng.choice(uses)
        f = cert.lines[line].split()
        head, level, q, prices = f[:2], int(f[2]), int(f[3]), [int(x) for x in f[5:]]
        triples = [prices[i:i + 3] for i in range(0, len(prices), 3)]
        if which == "drop-prices":
            triples = []
        elif which == "double-denominator":
            q *= 2
        else:
            triples = [[a, b, v // 2] for a, b, v in triples if v // 2 > 0]
        if [q, triples] == [int(f[3]), [prices[i:i + 3] for i in range(0, len(prices), 3)]]:
            return None
        m = cert.copy()
        m.lines[line] = " ".join([*head, str(level), str(q), str(len(triples)), *(str(x) for tr in triples for x in tr)])
        inst = cert.instance()
        row = {"d": inst.d, "db": inst.db, "c": inst.c, "t": inst.t, "p": inst.p}
        out = E18.run_tool(E18.VERIFY, row, f"{kind}:{level}:{q}:" + ",".join(f"{a}-{b}-{v}" for a, b, v in triples))[0]
        if kind == "fast":
            holds = out[3] == "verified" and out[4] == "infeasible"
        else:
            holds = out[3] == "verified" and (out[4] == "inf" or int(out[4]) >= target)
        return m, not holds

    return mutate


MUTATIONS = {**E8.MUTATIONS, **{name: price_mutation(name) for name in PRICE_MUTATIONS}}


def mutate(job: dict) -> dict:
    made = MUTATIONS[job["mutation"]](E8.Cert(job["text"]), random.Random(job["seed"]))
    if made is None:
        return {"applies": False}
    mutant, must_reject = made
    return {"applies": True, "must_reject": must_reject, **E8.check_text(mutant.text())}


# --- the cache and the pool -------------------------------------------------------------------------


def cache_dir() -> Path:
    design = json.dumps([E18.NS, E18.PT, E18.DRAWS, list(E15.CELLS), {f: E15.FAMILIES[f][2:] for f in E15.CROSSED}, ARMS,
                         E15.REFINE_SECONDS, E15.ZENO_TIMEOUT, E15.CHECK_TIMEOUT, MUTANT_BASES, PRICE_MUTATIONS, 1], sort_keys=True)
    sources = "/".join(C.sha256(f) for f in (C.ZENO, C.LEAN_CHECK, E18_RESULTS / "items.csv"))
    return WORK / hashlib.sha256((sources + design).encode()).hexdigest()[:16]


def cached_map(cache: Path, name: str, fn, jobs: list[dict], key) -> list:
    """fn over the jobs on a pool of processes, each result kept, so that an interrupted run resumes."""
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
    for start in range(0, len(todo), POOL_JOBS):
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
                if finished % 20 == 0 or finished == len(todo):
                    print(f"  {name}: {finished} of {len(todo)} ({time.time() - C._STARTED:.0f} s)", flush=True)
    return [done[key(job)] for job in jobs]


def cell_key(job: dict) -> str:
    f, n, p, t, count = job["task"]
    return f"{f}-n{n}p{p}t{t}-{count}"


# --- measures -----------------------------------------------------------------------------------------


def share(k: int, n: int) -> dict:
    lo, hi = C.wilson(k, n) if n else (0.0, 0.0)
    return {"count": k, "of": n, "share": round(k / n, 4) if n else None, "wilson95": [round(lo, 4), round(hi, 4)]}


def quantiles(xs: list[float]) -> dict:
    xs = sorted(xs)
    if not xs:
        return {"count": 0, "median": None, "p95": None, "max": None, "sum": 0.0}
    pick = lambda f: xs[min(len(xs) - 1, int(f * len(xs)))]  # noqa: E731
    return {"count": len(xs), "median": pick(0.5), "p95": pick(0.95), "max": xs[-1], "sum": round(sum(xs), 1)}


def ident(r: dict) -> str:
    return f"{r['family']}-n{r['n']}p{r['p']}t{r['t']}-{r['index']}"


def time_limited(row: dict) -> bool:
    """An arm reached --refine-seconds: zeno stops refining and starts no price search after it, by the
    wall clock, so the points and the searches of such a run are not a function of the instance."""
    return any(row[arm]["seconds"] >= E15.REFINE_SECONDS or row[arm]["price"]["out_of_time"] > 0 for arm in ARMS)


def compare(rows: list[dict], problems: list[str], lost: list[str], limited: dict) -> None:
    """The two arms of every instance: the same points, and nothing certified before that is not after.
    A difference on an instance that reached the time limit is counted apart."""
    for r in rows:
        late = time_limited(r)
        limited["instances"] += late
        if not r["same_front"]:
            if late:
                limited["different_points"].append(ident(r))
            else:
                problems.append(f"{ident(r)}: the two arms have different points")
            continue
        for name, b, a in zip(item_names(r), r["before"]["items"], r["after"]["items"]):
            if b[0] and not a[0]:
                (limited["lost_items"] if late else lost).append(f"{ident(r)} item {name}")


def item_names(row: dict) -> list[str]:
    return ["fastest", *[str(k) for k in range(len(row["after"]["items"]) - 1)]]


def coverage(rows: list[dict]) -> dict:
    """Fronts, fastest points and gaps certified in each arm, and the time of each arm, over instances."""
    n = len(rows)
    out = {"instances": n}
    for arm in ARMS:
        runs = [r[arm] for r in rows]
        gaps = sum(len(x["items"]) - 1 for x in runs)
        out[arm] = {"exact": share(sum(x["exact"] for x in runs), n),
                    "fastest_certified": share(sum(x["items"][0][0] for x in runs), n),
                    "gaps_certified": share(sum(sum(i[0] for i in x["items"][1:]) for x in runs), gaps),
                    "items_by_price": sum(sum(i[0] and i[1] == "price" for i in x["items"]) for x in runs),
                    "seconds": quantiles([x["seconds"] for x in runs]),
                    "price_seconds": quantiles([x["price_seconds"] for x in runs]),
                    "price": {k: sum(x["price"][k] for x in runs) for k in runs[0]["price"]} if runs else {}}
    return out


def program_denominators(rows: list[dict]) -> dict:
    """The denominators of the prices that the default command states."""
    qs = [i[2] for r in rows for i in r["after"]["items"] if i[0] and i[1] == "price"]
    return {"uses": len(qs), "denominator_1": sum(q == 1 for q in qs), "in_the_ascent_list": sum(q in OLD_DENOMINATORS for q in qs),
            "above_12": sum(q > 12 for q in qs), "largest": max(qs, default=None),
            "counts": {str(q): k for q, k in sorted(Counter(qs).items())}}


def checks(rows: list[dict]) -> dict:
    written = [r for r in rows if r["after"]["certificate"]]
    out = {"certificates": len(written),
           "exact_without_certificate": sum(r["after"]["exact"] and not r["after"]["certificate"] for r in rows),
           "certificate_without_exact": sum(r["after"]["certificate"] and not r["after"]["exact"] for r in rows)}
    for name in ("cpp", "lean"):
        out[name] = dict(Counter(r[f"{name}_check"] for r in written))
    return out


# --- main ---------------------------------------------------------------------------------------------


def main() -> int:
    if "--tables" in sys.argv:
        write_tables()
        return 0
    C.require_zeno()
    if not C.LEAN_CHECK.exists():
        subprocess.run(["lake", "build", "zeno-check"], cwd=C.REPO / "lean", check=True)
    E18.build_tools()
    clean = C._git("status", "--porcelain") == ""
    load_start = os.getloadavg()
    cache = cache_dir()
    cache.mkdir(parents=True, exist_ok=True)
    E15.zeno_wrapper()
    problems, contradictions = [], []

    # Part A: E18's instances.
    acells = e18_cells()
    arows = [r for cell in cached_map(cache, "e18", run_cell, [{"task": list(c), "keep": True} for c in acells], cell_key) for r in cell]
    afailed = [r for r in arows if r["status"] != "ok"]
    aok = [r for r in arows if r["status"] == "ok"]
    e18_items = {}
    with open(E18_RESULTS / "items.csv", newline="") as f:
        for x in csv.DictReader(f):
            e18_items[(x["family"], int(x["n"]), int(x["p"]), int(x["t"]), int(x["index"]), x["item"])] = x
    recs, lost, unknown = [], [], 0
    limited = {"instances": 0, "different_points": [], "lost_items": []}
    compare(aok, problems, lost, limited)
    for r in aok:
        if not r["same_front"]:
            continue
        for name, b, a in zip(item_names(r), r["before"]["items"], r["after"]["items"]):
            if b[0]:
                continue
            x = e18_items.get((r["family"], r["n"], r["p"], r["t"], r["index"], name))
            unknown += x is None
            cls = "unknown" if x is None else (x["sub"] or x["class"])
            rec = {"family": r["family"], "n": r["n"], "p": r["p"], "t": r["t"], "index": r["index"], "item": name, "class": cls,
                   "position": "fastest point" if name == "fastest" else "gap", "certified": a[0], "kind": a[1], "denominator": a[2],
                   "search_again": None if x is None else (x["zeno_search_again"] or None),
                   "e18_denominator": None if x is None or not x["q"] else int(x["q"])}
            recs.append(rec)
            if a[0] and cls == "a":
                contradictions.append(f"{ident(r)} item {name}: certified, and the flow model has a better plan (E18)")
            elif a[0] and cls not in ("b1", "unknown"):
                problems.append(f"{ident(r)} item {name}: certified, and E18's program found no prices (class {cls})")
    known = {k for k in e18_items if k[0] in E18.FAMILIES}
    mine = {(x["family"], x["n"], x["p"], x["t"], x["index"], x["item"]) for x in recs}
    complete = CAP is None and ONLY_NS is None
    before_differs = len(known ^ mine) if complete else None
    b1 = [x for x in recs if x["class"] == "b1"]

    def b1_group(key) -> dict:
        groups: dict = {}
        for x in b1:
            groups.setdefault(key(x), []).append(x)
        return {str(k): share(sum(x["certified"] for x in g), len(g)) for k, g in sorted(groups.items(), key=lambda kv: str(kv[0]))}

    again = {"5000": "found by the ascent with 5,000 iterations", "20000": "with 20,000", "100000": "with 100,000",
             "none": "not found with 100,000"}
    remaining = [x for x in b1 if not x["certified"]]
    by_row = {ident(r): r for r in aok}
    remaining_why = Counter()
    for x in remaining:
        ps = by_row[ident(x)]["after"]["price"]
        remaining_why["out of time" if ps["out_of_time"] else "beyond the size caps" if ps["gaps_skipped"] or ps["fastest_skipped"]
                      else "the program stopped without a verdict" if ps["program_unfinished"] else "other"] += 1
    e18_summary = json.loads((E18_RESULTS / "summary.json").read_text())["metrics"]["fronts"]
    fronts = {}
    for family in [*E18.FAMILIES, "both"]:
        rs = [r for r in aok if family == "both" or r["family"] == family]
        fronts[family] = {**coverage(rs), "items_uncertified_before": sum(x["family"] == family or family == "both" for x in recs)}
        if complete:
            ladders = [e18_summary[f]["ladder"] for f in (E18.FAMILIES if family == "both" else [family])]
            fronts[family]["e18_forecast"] = {k: sum(ladder[k]["count"] for ladder in ladders)
                                              for k in FORECASTS}
            fronts[family]["e18_certified_by_zeno"] = sum(e18_summary[f]["certified_by_zeno"]["count"]
                                                          for f in (E18.FAMILIES if family == "both" else [family]))
    achecks = checks(aok)

    # Part C: mutants of certificates that exist only with the program.
    bases = sorted((ident(r), r["certificate_text"]) for r in aok if "certificate_text" in r
                   and r.get("cpp_check") == "accepted" and r.get("lean_check") == "accepted")
    rng = random.Random(SEED)
    if len(bases) > MUTANT_BASES:
        bases = sorted(rng.sample(bases, MUTANT_BASES))
    mjobs = [{"origin": origin, "text": text, "mutation": mutation, "seed": rng.randrange(1 << 30)}
             for origin, text in bases for mutation in MUTATIONS]
    mres = cached_map(cache, "mutants", mutate, mjobs, lambda j: f"{j['origin']}-{j['mutation']}")
    mtable, unsound = {m: Counter() for m in MUTATIONS}, []
    for job, v in zip(mjobs, mres):
        if not v["applies"]:
            continue
        tab = mtable[job["mutation"]]
        tab["mutants"] += 1
        tab["must_reject"] += v["must_reject"]
        for checker in ("cpp", "lean"):
            tab[f"{checker}_rejected"] += v[checker] is False
            tab[f"{checker}_unfinished"] += v[checker] is None
            if v["must_reject"] and v[checker]:
                unsound.append({"origin": job["origin"], "mutation": job["mutation"], "checker": checker})
    mutants = {"bases": len(bases), "by_mutation": {m: dict(mtable[m]) for m in MUTATIONS},
               "generated": sum(x["mutants"] for x in mtable.values()), "must_reject": sum(x["must_reject"] for x in mtable.values()),
               "unsound_acceptances": unsound}

    # Part B: E15's crossed cells.
    bcells = e15_cells()
    brows = [r for cell in cached_map(cache, "e15", run_cell, [{"task": list(c), "keep": False} for c in bcells], cell_key) for r in cell]
    bfailed = [r for r in brows if r["status"] != "ok"]
    bok = [r for r in brows if r["status"] == "ok"]
    compare(bok, problems, lost, limited)
    margins = {"family": lambda r: r["family"], "n": lambda r: r["n"], "p": lambda r: r["p"], "r = t - p": lambda r: r["t"] - r["p"],
               "family and n": lambda r: f"{r['family']}, n = {r['n']}"}
    e15 = {"all": coverage(bok), "by": {}}
    for name, key in margins.items():
        groups: dict = {}
        for r in bok:
            groups.setdefault(key(r), []).append(r)
        e15["by"][name] = {str(k): coverage(groups[k]) for k in sorted(groups, key=lambda k: (E15.leading(k), str(k)))}
    e15["two_planes_or_more"] = coverage([r for r in bok if r["p"] > 1])
    cell_rows = []
    groups = {}
    for r in bok:
        groups.setdefault((r["family"], r["n"], r["p"], r["t"]), []).append(r)
    for (family, n, p, t), rs in sorted(groups.items()):
        c = coverage(rs)
        cell_rows.append({"family": family, "n": n, "p": p, "t": t, "instances": len(rs),
                          **{f"{k}_{arm}": c[arm][k]["count"] for arm in ARMS for k in ("exact", "fastest_certified", "gaps_certified")},
                          "gaps": c["after"]["gaps_certified"]["of"],
                          **{f"seconds_{q}_{arm}": c[arm]["seconds"][q] for arm in ARMS for q in ("median", "p95")}})
    bchecks = checks(bok)

    problems += [f"{ident(r)}: zeno reports the front exact and writes no certificate" for r in aok + bok
                 if r["after"]["exact"] and not r["after"]["certificate"]]
    rejected = [f"{ident(r)}: {name} {r[f'{name}_tail']}" for r in aok + bok if r["after"]["certificate"] for name in ("cpp", "lean")
                if r[f"{name}_check"] == "rejected"]
    failed = afailed + bfailed
    passed = not (problems or contradictions or lost or rejected or unsound or failed)
    metrics = {
        "commit": C._git("rev-parse", "HEAD"),
        "e18": {"instances": len(arows), "resolved": len(aok),
                "uncertified_items_before": len(recs), "before_arm_differs_from_e18_items": before_differs,
                "items_unknown_to_e18": unknown,
                "by_class": {cls: share(sum(x["certified"] for x in recs if x["class"] == cls), sum(x["class"] == cls for x in recs))
                             for cls in ("b1", "b2", "a", "c", "d", "unknown")},
                "b1": {"all": share(sum(x["certified"] for x in b1), len(b1)), "by_family": b1_group(lambda x: x["family"]),
                       "by_position": b1_group(lambda x: x["position"]),
                       "by_e18_search_again": b1_group(lambda x: again.get(x["search_again"], "not run")),
                       "by_e18_denominator": b1_group(lambda x: "in the ascent's list" if x["e18_denominator"] in OLD_DENOMINATORS
                                                      else "another denominator"),
                       "remaining": len(remaining), "remaining_why": dict(remaining_why),
                       "denominators_stated": program_denominators(aok)},
                "fronts": fronts, "certificates": achecks},
        "mutants": mutants,
        "e15": {"instances": len(brows), "resolved": len(bok), **e15, "certificates": bchecks,
                "denominators_stated": program_denominators(bok)},
        "contradictions": contradictions, "problems": problems[:50], "problems_count": len(problems),
        "lost_items": lost[:50], "lost_items_count": len(lost), "rejected_certificates": rejected[:50],
        "time_limited": limited,
        "failed": len(failed), "failed_list": [{k: r.get(k) for k in ("family", "n", "p", "t", "index", "status", "error")} for r in failed[:50]],
        "files": {"cells": "cells.csv", "items": "items.csv", "tables": "tables.md"},
    }
    results = C.RESULTS / NAME
    results.mkdir(parents=True, exist_ok=True)
    with open(results / "items.csv", "w", newline="") as f:
        columns = ("family", "n", "p", "t", "index", "item", "class", "certified", "kind", "denominator", "search_again", "e18_denominator")
        w = csv.writer(f, lineterminator="\n")
        w.writerow(columns)
        for x in recs:
            w.writerow(["" if x[k] is None else x[k] for k in columns])
    with open(results / "cells.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(cell_rows[0]) if cell_rows else ["family"], lineterminator="\n")
        w.writeheader()
        w.writerows(cell_rows)
    fa, fb = fronts["both"], e15["all"]
    result = C.Result(
        name=NAME, claim=CLAIM, seed=SEED, passed=passed,
        criterion="on every instance where neither run reached --refine-seconds, the solver with the switch price-program off and on "
                  "has the same points, and no fastest point or gap certified with the switch off is uncertified with it on (the "
                  "differences on the instances that reached the time limit are counted apart); no item certified with it on is one where the flow "
                  "model of all plans has a better plan (E18's class a), nor one where E18's program found no prices; the default "
                  "command writes a certificate whenever it reports a front exact, and no checker rejects one; no checker accepts a mutant that must be rejected; no instance "
                  "fails. The shares and the times are measurements, not a criterion",
        metrics=metrics,
        sizes={"e18": {"families": {f: {"n": [n for n in E18.NS[f] if ONLY_NS is None or n in ONLY_NS], "p_t": [list(q) for q in E18.PT[f]],
                                        "draws_per_cell": E18.DRAWS[f] if CAP is None else min(E18.DRAWS[f], CAP)} for f in E18.FAMILIES},
                       "classes": "E18's committed items.csv"},
               "e15": {"families": list(E15.CROSSED), "cells_per_family": len(bcells) // max(1, len(E15.CROSSED)),
                       "draws_per_cell": E15.FAMILIES[E15.CROSSED[0]][2] if CAP is None else min(E15.FAMILIES[E15.CROSSED[0]][2], CAP)},
               "arms": {k: " ".join(v) or "the default command" for k, v in ARMS.items()},
               "zeno": f"--threads 1 --refine-seconds {E15.REFINE_SECONDS} --stats-json --certificate, as E15",
               "mutants": {"bases": MUTANT_BASES, "mutations": list(MUTATIONS)},
               "limits": {"processes": WORKERS, "zeno_timeout_s": E15.ZENO_TIMEOUT, "checker_timeout_s": E15.CHECK_TIMEOUT},
               "overrides": {"ZS_E19_DRAWS": CAP, "ZS_E19_NS": list(ONLY_NS) if ONLY_NS else None}},
        tests=[],
        hypothesis="The linear program of the prices finds, within the default command and its certificates, the prices of "
                   "Proposition 3.8 that E18 showed to exist where the supergradient ascent finds none, at no cost in run time.",
        explanation=f"E18's {len(aok)} instances: {metrics['e18']['b1']['all']['count']} of {len(b1)} items of class b1 certified; "
                    f"fronts certified {fa['before']['exact']['count']} before, {fa['after']['exact']['count']} after. E15's "
                    f"{len(bok)} crossed instances: fronts certified {fb['before']['exact']['count']} before, "
                    f"{fb['after']['exact']['count']} after; seconds per instance, median {fb['before']['seconds']['median']} before "
                    f"and {fb['after']['seconds']['median']} after, 95% quantile {fb['before']['seconds']['p95']} and "
                    f"{fb['after']['seconds']['p95']}. {len(contradictions)} contradictions, {len(problems)} problems, {len(lost)} "
                    f"items lost ({limited['instances']} instances reached the time limit: {len(limited['different_points'])} of them "
                    f"have different points in the two arms and {len(limited['lost_items'])} items are certified before only), {len(rejected)} certificates rejected, {len(unsound)} mutants accepted that must be rejected. "
                    "Timings on a shared machine: indicative only.",
        binaries=[C.ZENO, C.LEAN_CHECK, E18.VERIFY],
    )
    result.write()
    manifest_path = results / "manifest.json"
    manifest = json.loads(manifest_path.read_text())
    manifest.update(tree_clean_at_start=clean, load_average_start=[round(v, 1) for v in load_start],
                    load_average_end=[round(v, 1) for v in os.getloadavg()], processes=WORKERS,
                    pool_tool={"path": "bench/tools/pool.py", "sha256": C.sha256(C.BENCH / "tools" / "pool.py"), "version": pool.VERSION},
                    e18_items={"path": "experiments/results/E18_gap_diagnosis/items.csv", "sha256": C.sha256(E18_RESULTS / "items.csv")},
                    cache=str(cache.relative_to(C.REPO)),
                    note="every finished cell is kept in the cache, so runtime_s is that of the last pass")
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    write_tables()
    print(f"[{'PASS' if passed else 'FAIL'}] {NAME}: {result.explanation}")
    for name, found in (("CONTRADICTIONS", contradictions), ("problems", problems), ("lost items", lost), ("rejected", rejected),
                        ("unsound", unsound), ("failed instances", failed)):
        if found:
            print(f"  {name}: {len(found)}; first: {found[0]}")
    return 0 if passed else 1


# --- the tables (markdown), from summary.json -----------------------------------------------------------


def pct(s: dict) -> str:
    """A share with its counts. The share and its Wilson interval are computed from the counts: `share` and `wilson95` in summary.json
    are rounded to 4 digits, and rounding them again moves a share such as 44.495% to 44%."""
    if not s["of"]:
        return "none"
    lo, hi = C.wilson(s["count"], s["of"])
    return f"{s['count']} of {s['of']} ({100 * s['count'] / s['of']:.0f}% [{100 * lo:.0f}, {100 * hi:.0f}])"


def ms(x) -> str:
    return "none" if x is None else f"{1000 * x:.1f}"


def coverage_rows(groups: dict) -> list[str]:
    out = ["| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after "
           "| ms per instance, median, before | after | 95% quantile, before | after |", "|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for key, c in groups.items():
        b, a = c["before"], c["after"]
        out.append(f"| {key} | {c['instances']} | {pct(b['exact'])} | {pct(a['exact'])} | {pct(b['fastest_certified'])} | "
                   f"{pct(a['fastest_certified'])} | {pct(b['gaps_certified'])} | {pct(a['gaps_certified'])} | {ms(b['seconds']['median'])} | "
                   f"{ms(a['seconds']['median'])} | {ms(b['seconds']['p95'])} | {ms(a['seconds']['p95'])} |")
    return out + [""]


def write_tables() -> None:
    results = C.RESULTS / NAME
    m = json.loads((results / "summary.json").read_text())["metrics"]
    a, e15, mut = m["e18"], m["e15"], m["mutants"]
    out = ["# E19, the linear program of the prices: tables", "",
           f"Written by `run.py` from `summary.json` (commit `{m['commit'][:7]}`). *Before*: `zeno --switches price-program=off` (the "
           "supergradient ascent alone). *After*: the default command (the linear program of the prices first). Shares with 95% Wilson "
           "intervals, in percent. Times are wall-clock seconds of one run per arm on a shared machine, in milliseconds: indicative.", "",
           "## A. E18's instances", "",
           f"{a['resolved']} instances, {a['uncertified_items_before']} fastest points and gaps uncertified before. Items uncertified "
           f"before that differ from E18's committed items: {a['before_arm_differs_from_e18_items']}.", "",
           "### Items uncertified before, by E18's class: certified after", "", "| E18's class | Certified after |", "|---|---|"]
    names = {"b1": "b1: prices of Proposition 3.8 exist", "b2": "b2: prices on the instance's table only", "a": "a: a plan is missing",
             "c": "c: beyond the fractional model", "d": "d: undecided", "unknown": "not an item of E18"}
    out += [f"| {names[k]} | {pct(v)} |" for k, v in a["by_class"].items()]
    b1 = a["b1"]
    out += ["", f"Items of class b1 still uncertified: {b1['remaining']} ({b1['remaining_why'] or 'none'}).", ""]
    for title, key in (("By family", "by_family"), ("By position", "by_position"), ("By what E18's rerun of the ascent needed", "by_e18_search_again"),
                       ("By the denominator of the prices that E18 read from its program", "by_e18_denominator")):
        out += [f"### Class b1, certified after. {title}", "", "| | Certified after |", "|---|---|"]
        out += [f"| {k} | {pct(v)} |" for k, v in b1[key].items()] + [""]
    out += ["### Whole fronts", ""] + coverage_rows(a["fronts"])
    if "e18_forecast" in a["fronts"]["both"]:
        out += ["E18's forecasts, in fronts certified:", "", "| | Certified by `zeno` in E18 | E18: the ascent with 5,000 iterations | "
                "E18: the best prices of Proposition 3.8 | E19, before | E19, after |", "|---|---|---|---|---|---|"]
        for family, c in a["fronts"].items():
            f = c["e18_forecast"]
            out.append(f"| {family} | {c['e18_certified_by_zeno']} | {f[FORECASTS[0]]} | {f[FORECASTS[1]]} | {c['before']['exact']['count']} | "
                       f"{c['after']['exact']['count']} |")
        out.append("")

    def searches(c: dict) -> list[str]:
        rows = ["| | Before | After |", "|---|---|---|"]
        labels = {"gaps_tried": "gaps searched", "gaps_certified": "gaps certified by prices", "fastest_tried": "fastest points searched",
                  "fastest_certified": "fastest points certified by prices", "gaps_skipped": "gaps beyond the size caps",
                  "out_of_time": "searches not started (out of time)", "iterations": "iterations of the ascent",
                  "evaluations": "verified evaluations", "program_searches": "searches where the program ran",
                  "program_certified": "certified by the program", "program_without_prices": "the program finished without prices",
                  "program_unfinished": "the program stopped without a verdict", "pivots": "pivots of the program"}
        for k, label in labels.items():
            rows.append(f"| {label} | {c['before']['price'].get(k, 0)} | {c['after']['price'].get(k, 0)} |")
        rows.append(f"| seconds in the price search, summed | {c['before']['price_seconds']['sum']} | {c['after']['price_seconds']['sum']} |")
        return rows + [""]

    def denominators(d: dict) -> str:
        return (f"Uses of the price bound stated after: {d['uses']}; denominator 1: {d['denominator_1']}; one of the ascent's "
                f"(1, 2, 3, 4, 6, 8, 12): {d['in_the_ascent_list']}; above 12: {d['above_12']}; the largest: {d['largest']}.")

    def checkers(c: dict) -> str:
        return (f"Certificates of the default command: {c['certificates']}; `zeno check`: {c['cpp']}; Lean `zeno-check`: {c['lean']}. "
                f"Fronts reported exact without a certificate: {c['exact_without_certificate']}.")

    out += ["### The price searches", ""] + searches(a["fronts"]["both"]) + [denominators(b1["denominators_stated"]), "",
                                                                             checkers(a["certificates"]), ""]
    out += ["## B. E15's crossed cells", "", f"{e15['resolved']} instances.", "", "### All, and with two planes or more", ""]
    out += coverage_rows({"all": e15["all"], "p ≥ 2": e15["two_planes_or_more"]})
    for name, groups in e15["by"].items():
        out += [f"### By {name}", ""] + coverage_rows(groups)
    out += ["### The price searches", ""] + searches(e15["all"]) + [denominators(e15["denominators_stated"]), "", checkers(e15["certificates"]), ""]
    out += ["## C. Mutants", "", f"{mut['bases']} certificates that exist only with the program (part A), {mut['generated']} mutants, "
            f"{mut['must_reject']} that must be rejected.", "",
            "| Mutation | Mutants | Must be rejected | Rejected by `zeno check` | Rejected by Lean `zeno-check` |", "|---|---|---|---|---|"]
    out += [f"| {name} | {x.get('mutants', 0)} | {x.get('must_reject', 0)} | {x.get('cpp_rejected', 0)} | {x.get('lean_rejected', 0)} |"
            for name, x in mut["by_mutation"].items()]
    out += ["", f"Accepted although they must be rejected: {len(mut['unsound_acceptances'])}.", "",
            "## Verdict", "", f"Contradictions with the flow model (items certified after in E18's class a): {len(m['contradictions'])}. "
            f"Problems: {m['problems_count']}. Items certified before and not after: {m['lost_items_count']}. Certificates rejected: "
            f"{len(m['rejected_certificates'])}. Instances failed: {m['failed']}.", "",
            f"Instances where a run reached the time limit (`--refine-seconds`), counted apart: {m['time_limited']['instances']}. Of them, "
            f"with different points in the two arms: {len(m['time_limited']['different_points'])} "
            f"({', '.join(m['time_limited']['different_points']) or 'none'}); items certified before and not after: "
            f"{len(m['time_limited']['lost_items'])} ({', '.join(m['time_limited']['lost_items']) or 'none'}).", ""]
    (results / "tables.md").write_text("\n".join(out))


if __name__ == "__main__":
    sys.exit(main())
