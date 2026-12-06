"""E20, the price bound on the instance's central flights: what zeno certifies with it, and what it costs.

E18 found a class b2 among the fastest points and gaps that zeno leaves uncertified on crossed
instances: the price bound of Proposition 3.8 closes them on the instance's own central table and
not on the least table that the hub triangles (T) allow, which is the table of the kind `price`.
zeno now solves the linear program of the prices on the instance's table for what the least table
leaves open (switch `price-central`), keeps the central flights that the bounds rely on, and writes
them in the certificate, whose bounds of the kind `price-central` both checkers verify on the listed
flights (Theorem 8.13 of the theory note). An accepted certificate then states the front for the
central tables that agree with the listed flights.

E20 measures the solver before (`--switches price-central=off`) and after (the default command), on
the same instances, one after the other in the same process:

  A  E18's instances (its cells and draws, imported; its committed items.csv gives the class of every
     item that zeno left uncertified): how many items of class b2 are certified now, whole fronts by
     family against E18's forecast, the central flights that the certificates list, and whether
     anything certified now is an item where the flow model of all plans has a better plan (class a:
     a contradiction) or where E18's program on the instance's table does not prove the bound;
  B  E15's crossed cells (both crossed families, every cell, 100 draws): the fronts certified before
     and after, and the run time per instance before and after;
  C  mutants of a sample of the certificates that use the kind `price-central`: E8's mutations, three
     on the prices, and five on the listed flights and the kind.

Every certificate of the default command is checked by `zeno check` and by the Lean `zeno-check`.

Pass: on every instance where neither run reached the time limit (--refine-seconds, a wall clock),
the two arms have the same points and no item certified before is uncertified after; nothing
certified after is in E18's class a (0 contradictions with the flow model), and nothing in a class
where E18's program on the instance's table does not prove the bound (c, d); zeno writes a
certificate whenever it reports a front exact, and no checker rejects one; the two checkers agree on
every mutant, and none accepts a mutant that must be rejected; no instance fails. The shares, the
sizes and the times are measurements.

The design, the sizes and the limits are in README.md; the constants below are that design.
`ZS_EXPERIMENT_WORKERS` sets the processes (4 by default). `ZS_E20_DRAWS` caps the draws per cell
and `ZS_E20_NS` restricts n (a quick run). `run.py --tables` writes the tables again from
summary.json. Every finished cell is kept in build/experiments/E20_price_central, so an interrupted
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

NAME, CLAIM, SEED = "E20_price_central", "exp-e20-price-central", 0
HERE = Path(__file__).resolve().parent
WORK = C.REPO / "build" / "experiments" / NAME
WORKERS = int(os.environ["ZS_EXPERIMENT_WORKERS"])
E18_RESULTS = C.RESULTS / "E18_gap_diagnosis"
VERIFY = E18.BIN / "price_verify_listed"  # zeno::evaluatePrice on listed central flights, nothing else

# --- the design (README.md states it; change both together) --------------------------------------

ARMS = {"before": ["--switches", "price-central=off"], "after": []}  # added to E15's command
PRICES = ("price", "price-central")
MUTANT_BASES = 300  # certificates that use the kind price-central, drawn among part A's
PRICE_MUTATIONS = ("drop-prices", "double-denominator", "halve-prices")  # on one use of the kind price-central
CENTRAL_MUTATIONS = ("as-price", "entry-removed", "duration-lowered", "duration-below-T", "block-removed")
POOL_JOBS = 200  # cells per pool of processes
# E18's forecast of the fronts certified (the key of its table of fronts, LADDER in its run.py), and E19's result
FORECAST = "the best prices, also on the instance's central table"
PREVIOUS = "the best prices of Proposition 3.8 (extracted and verified)"
ALLOWED = ("b1", "b2")  # E18's classes where a price bound on the instance's table closes the item

CAP = int(os.environ["ZS_E20_DRAWS"]) if "ZS_E20_DRAWS" in os.environ else None
ONLY_NS = tuple(int(x) for x in os.environ["ZS_E20_NS"].split(",")) if "ZS_E20_NS" in os.environ else None


def e18_cells() -> list[tuple]:
    return [(f, n, p, t, E18.DRAWS[f] if CAP is None else min(E18.DRAWS[f], CAP)) for f in E18.FAMILIES for n in E18.NS[f]
            if ONLY_NS is None or n in ONLY_NS for (p, t) in E18.PT[f]]


def e15_cells() -> list[tuple]:
    return [(f, n, p, t, E15.FAMILIES[f][2] if CAP is None else min(E15.FAMILIES[f][2], CAP)) for f in E15.CROSSED
            for (n, p, t) in E15.CELLS if ONLY_NS is None or n in ONLY_NS]


def build_tools() -> None:
    E18.build_tools()
    src = HERE / "price_verify_listed.cpp"
    if not VERIFY.exists() or VERIFY.stat().st_mtime < max(src.stat().st_mtime, E18.CORE.stat().st_mtime):
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O2", f"-I{C.REPO / 'include'}", str(src), str(E18.CORE), "-o",
                        str(VERIFY), "-pthread"], check=True)


# --- one instance, both arms (in a worker) --------------------------------------------------------

PRICE_KEYS = ("gaps_tried", "gaps_certified", "gaps_skipped", "fastest_tried", "fastest_certified", "fastest_skipped", "out_of_time",
              "iterations", "evaluations", "program_searches", "program_certified", "program_without_prices", "program_unfinished", "pivots")
CENTRAL_KEYS = ("searched", "gaps_tried", "gaps_certified", "fastest_tried", "fastest_certified", "pivots", "evaluations",
                "list_evaluations", "pairs", "listed_for_bounds")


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
    ps, pc = js.get("price_search") or {}, js.get("price_central") or {}
    fastest, gaps = js["fastest"], js["gaps"]

    def item(x: dict) -> list:
        """[certified, kind, denominator of its prices or None]"""
        return [bool(x["certified"]), x["kind"], (x.get("price") or {}).get("denominator")]

    written = r.returncode == 0 and cert.exists() and cert.stat().st_size > 0
    # A gap that the bracket's own bounds leave open (its lower bound is below the cost) and prices certify.
    open_by_price = sum(g["kind"] in PRICES and g["lower_bound"] is not None and float(g["lower_bound"]) < float(g["cost_to_beat"])
                        for g in gaps)
    return {"status": "ok", "seconds": seconds, "solver_seconds": round(sum(js["seconds"].values()), 4),
            "price_seconds": round(ps.get("seconds", 0.0), 6), "central_seconds": round(pc.get("seconds", 0.0), 6),
            "front": [[q["cost"], q["makespan"]] for q in js["front"]],
            "exact": bool(js["certified"]), "items": [item(fastest), *[item(g) for g in gaps]],
            "price": {k: ps.get(k, 0) for k in PRICE_KEYS},
            "central": {**{k: int(pc.get(k, 0)) for k in CENTRAL_KEYS}, "flights": len(pc.get("flights") or [])},
            "open_by_price": open_by_price, "certificate": written, "certificate_bytes": cert.stat().st_size if written else 0}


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
                start = time.perf_counter()
                v = E15.verdict(cmd)
                row[f"{name}_check"], row[f"{name}_tail"], row[f"{name}_seconds"] = v["outcome"], v["tail"], round(time.perf_counter() - start, 4)
            uses = sum(i[0] and i[1] == "price-central" for i in after["items"])
            if keep and uses:  # a certificate that uses the kind price-central: a base for the mutants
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


# --- part C: mutants of the certificates that use the kind price-central ------------------------------


def central_block(cert) -> tuple[int, list[tuple[int, int, int]]]:
    """(index of the line `central k`, its entries)."""
    i = cert.index("central")
    k = int(cert.lines[i].split()[1])
    return i, [tuple(map(int, cert.lines[i + 1 + e].split())) for e in range(k)]


def set_entries(cert, entries):
    m = cert.copy()
    i, old = central_block(m)
    del m.lines[i:i + 1 + len(old)]
    if entries:
        m.lines[i:i] = [f"central {len(entries)}", *[f"{a} {b} {d}" for a, b, d in entries]]
    return m


def price_uses(cert, kinds=("price-central",)) -> list[tuple[int, str, int | None]]:
    """(line, `gap` or `fast`, the cost to reach) of every use of the given kinds in a certificate."""
    front = cert.front()
    out = []
    i = cert.index("fastest")
    if cert.lines[i].split()[1] in kinds:
        out.append((i, "fast", None))
    for k, g in enumerate(cert.gap_lines()):
        if cert.lines[g].split()[1] in kinds:
            out.append((g, "gap", front[k][0]))
    return out


def use_fields(cert, line: int) -> tuple[int, int, list[list[int]]]:
    f = cert.lines[line].split()
    prices = [int(x) for x in f[5:]]
    return int(f[2]), int(f[3]), [prices[i:i + 3] for i in range(0, len(prices), 3)]


def holds(cert, entries, kind: str, target, level: int, q: int, triples) -> bool:
    """zeno's evaluation of these prices on these listed flights (price_verify_listed.cpp: zeno::evaluatePrice and
    nothing else) reaches the cost of the point before the gap, or rules out the level."""
    inst = cert.instance()
    row = {"d": inst.d, "db": inst.db, "c": inst.c, "t": inst.t, "p": inst.p}
    listed = ",".join(f"{a}-{b}-{d}" for a, b, d in entries) or "-"
    out = E18.run_tool(VERIFY, row, listed, f"{kind}:{level}:{q}:" + ",".join(f"{a}-{b}-{v}" for a, b, v in triples))[0]
    if out[3] != "verified":
        return False
    return out[4] == "infeasible" if kind == "fast" else out[4] == "inf" or int(out[4]) >= target


def all_hold(cert, entries) -> bool:
    """Every use of the kind price-central of the certificate, on these listed flights."""
    return all(holds(cert, entries, kind, target, *use_fields(cert, line)) for line, kind, target in price_uses(cert))


def flown(cert) -> set[tuple[int, int]]:
    """The pairs of central cities that a plan of the certificate flies between."""
    n = int(cert.lines[cert.index("instance")].split()[1])
    out = set()
    for i in cert.leg_lines():
        a, b = (int(x) for x in cert.lines[i].split()[:2])
        if 1 <= a <= n and 1 <= b <= n and a != b:
            out.add((min(a, b), max(a, b)))
    return out


def least(cert, a: int, b: int) -> int:
    """The least duration that (T) allows between cities a and b."""
    d = list(map(int, cert.lines[cert.index("d")].split()[1:]))
    db = list(map(int, cert.lines[cert.index("dbar")].split()[1:]))
    return max(abs(d[a - 1] - d[b - 1]), abs(db[a - 1] - db[b - 1]))


def price_mutation(which: str):
    """A mutation of the prices of one use of the kind price-central. It must be rejected exactly when zeno's
    evaluation of the mutated prices on the listed flights no longer reaches its target."""

    def mutate(cert, rng):
        uses = price_uses(cert)
        if not uses:
            return None
        line, kind, target = rng.choice(uses)
        head = cert.lines[line].split()[:2]
        level, q, triples = use_fields(cert, line)
        old = [q, triples]
        if which == "drop-prices":
            triples = []
        elif which == "double-denominator":
            q *= 2
        else:
            triples = [[a, b, v // 2] for a, b, v in triples if v // 2 > 0]
        if [q, triples] == old:
            return None
        m = cert.copy()
        m.lines[line] = " ".join([*head, str(level), str(q), str(len(triples)), *(str(x) for tr in triples for x in tr)])
        return m, not holds(cert, central_block(cert)[1], kind, target, level, q, triples)

    return mutate


def as_price(cert, rng):
    """One use of the kind price-central renamed `price`: the same prices, verified on the least table."""
    uses = price_uses(cert)
    if not uses:
        return None
    line, kind, target = rng.choice(uses)
    m = cert.copy()
    f = m.lines[line].split()
    m.lines[line] = " ".join([f[0], "price", *f[2:]])
    return m, not holds(cert, [], kind, target, *use_fields(cert, line))


def entries_mutation(which: str):
    """A mutation of the listed flights. It must be rejected when a plan flies the changed pair (the leg no longer
    lasts a listed duration), when the duration falls below what (T) allows, or when a use of the kind
    price-central no longer reaches its target on the mutated flights; without the block, always."""

    def mutate(cert, rng):
        _, entries = central_block(cert)
        if which == "block-removed":
            return set_entries(cert, []), True
        k = rng.randrange(len(entries))
        a, b, d = entries[k]
        low = least(cert, a, b)
        if which == "entry-removed":
            new = entries[:k] + entries[k + 1:]
            if not new:
                return set_entries(cert, []), True
        elif which == "duration-lowered":
            if d == low:
                return None
            new = entries[:k] + [(a, b, low)] + entries[k + 1:]
        else:
            if low == 0:
                return None
            return set_entries(cert, entries[:k] + [(a, b, low - 1)] + entries[k + 1:]), True
        return set_entries(cert, new), (a, b) in flown(cert) or not all_hold(cert, new)

    return mutate


def drop_t(cert, rng):
    """The token T removed: the kinds work, price and price-central need it."""
    have = cert.assumptions()
    if "T" not in have:
        return None
    m = cert.copy()
    m.lines[m.index("assume")] = " ".join(["assume", *[a for a in have if a != "T"]])
    return m, True


MUTATIONS = {**E8.MUTATIONS, "drop-T": drop_t, **{name: price_mutation(name) for name in PRICE_MUTATIONS}, "as-price": as_price,
             **{name: entries_mutation(name) for name in CENTRAL_MUTATIONS if name != "as-price"}}


def mutate(job: dict) -> dict:
    made = MUTATIONS[job["mutation"]](E8.Cert(job["text"]), random.Random(job["seed"]))
    if made is None:
        return {"applies": False}
    mutant, must_reject = made
    return {"applies": True, "must_reject": must_reject, **E8.check_text(mutant.text())}


# --- the cache and the pool -------------------------------------------------------------------------


def cache_dir() -> Path:
    design = json.dumps([E18.NS, E18.PT, E18.DRAWS, list(E15.CELLS), {f: E15.FAMILIES[f][2:] for f in E15.CROSSED}, ARMS,
                         E15.REFINE_SECONDS, E15.ZENO_TIMEOUT, E15.CHECK_TIMEOUT, MUTANT_BASES, list(MUTATIONS), 1], sort_keys=True)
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


def item_names(row: dict) -> list[str]:
    return ["fastest", *[str(k) for k in range(len(row["after"]["items"]) - 1)]]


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
                    "items_by_price_central": sum(sum(i[0] and i[1] == "price-central" for i in x["items"]) for x in runs),
                    "seconds": quantiles([x["seconds"] for x in runs]),
                    "price_seconds": quantiles([x["price_seconds"] for x in runs]),
                    "central_seconds": quantiles([x["central_seconds"] for x in runs]),
                    "price": {k: sum(x["price"][k] for x in runs) for k in PRICE_KEYS},
                    "central": {k: sum(x["central"][k] for x in runs) for k in (*CENTRAL_KEYS, "flights")}}
    return out


def listed(rows: list[dict]) -> dict:
    """The central flights that the certificates of the default command list when a bound has the kind
    price-central: how many, against the pairs of cities (what a certificate would list with the whole table)."""
    used = [r for r in rows if r["after"]["certificate"] and any(i[0] and i[1] == "price-central" for i in r["after"]["items"])]
    if not used:
        return {"certificates": 0}
    cs = [r["after"]["central"] for r in used]
    by_n: dict = {}
    for r in used:
        by_n.setdefault(r["n"], []).append(r["after"]["central"])
    plain = [r["after"]["certificate_bytes"] for r in rows if r["after"]["certificate"]
             and not any(i[1] == "price-central" for i in r["after"]["items"])]

    def one(group: list[dict]) -> dict:
        return {"certificates": len(group), "flights_listed": sum(c["flights"] for c in group), "pairs": sum(c["pairs"] for c in group),
                "listed_for_the_bounds_alone": sum(c["listed_for_bounds"] for c in group),
                "every_pair_listed": sum(c["flights"] == c["pairs"] for c in group),
                "flights_per_certificate": quantiles([c["flights"] for c in group]),
                "pairs_per_certificate": quantiles([c["pairs"] for c in group])}

    return {**one(cs), "by_n": {str(n): one(g) for n, g in sorted(by_n.items())},
            "uses_per_certificate": quantiles([sum(i[0] and i[1] == "price-central" for i in r["after"]["items"]) for r in used]),
            "bytes": quantiles([r["after"]["certificate_bytes"] for r in used]),
            "bytes_of_the_other_certificates": quantiles(plain),
            "cpp_check_seconds": quantiles([r["cpp_seconds"] for r in used]), "lean_check_seconds": quantiles([r["lean_seconds"] for r in used]),
            "lean_check_seconds_of_the_other_certificates": quantiles([r["lean_seconds"] for r in rows if r["after"]["certificate"] and r not in used][:20000]),
            "list_evaluations": sum(c["list_evaluations"] for c in cs)}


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
    build_tools()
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
                   "position": "fastest point" if name == "fastest" else "first gap" if name == "0" else "later gaps",
                   "certified": a[0], "kind": a[1], "denominator": a[2]}
            recs.append(rec)
            if a[0] and cls == "a":
                contradictions.append(f"{ident(r)} item {name}: certified, and the flow model has a better plan (E18)")
            elif a[0] and cls not in (*ALLOWED, "unknown"):
                problems.append(f"{ident(r)} item {name}: certified, and E18's program on the instance's table does not prove it (class {cls})")
    # The before arm is the solver of E19: it leaves E18's items uncertified, but those of class b1.
    known = {k for k, x in e18_items.items() if k[0] in E18.FAMILIES and (x["sub"] or x["class"]) != "b1"}
    mine = {(x["family"], x["n"], x["p"], x["t"], x["index"], x["item"]) for x in recs}
    complete = CAP is None and ONLY_NS is None
    before_differs = len(known ^ mine) if complete else None
    b2 = [x for x in recs if x["class"] == "b2"]

    def b2_group(key) -> dict:
        groups: dict = {}
        for x in b2:
            groups.setdefault(key(x), []).append(x)
        return {str(k): share(sum(x["certified"] for x in g), len(g)) for k, g in sorted(groups.items(), key=lambda kv: str(kv[0]))}

    remaining = [x for x in b2 if not x["certified"]]
    by_row = {ident(r): r for r in aok}
    remaining_why = Counter()
    for x in remaining:
        a = by_row[ident(x)]["after"]
        ps, pc = a["price"], a["central"]
        remaining_why["out of time" if ps["out_of_time"] else "beyond the size caps" if ps["gaps_skipped"] or ps["fastest_skipped"]
                      else "the program on the instance's table was not run" if not pc["searched"]
                      else "the program on the instance's table gave no prices"] += 1
    e18_summary = json.loads((E18_RESULTS / "summary.json").read_text())["metrics"]["fronts"]
    fronts = {}
    for family in [*E18.FAMILIES, "both"]:
        rs = [r for r in aok if family == "both" or r["family"] == family]
        fronts[family] = {**coverage(rs), "items_uncertified_before": sum(x["family"] == family or family == "both" for x in recs)}
        if complete:
            ladders = [e18_summary[f]["ladder"] for f in (E18.FAMILIES if family == "both" else [family])]
            fronts[family]["e18_forecast"] = {k: sum(ladder[k]["count"] for ladder in ladders) for k in (PREVIOUS, FORECAST)}
            fronts[family]["e18_certified_by_zeno"] = sum(e18_summary[f]["certified_by_zeno"]["count"]
                                                          for f in (E18.FAMILIES if family == "both" else [family]))
    achecks = checks(aok)

    # Part C: mutants of certificates that use the kind price-central.
    bases = sorted((ident(r), r["certificate_text"]) for r in aok if "certificate_text" in r
                   and r.get("cpp_check") == "accepted" and r.get("lean_check") == "accepted")
    rng = random.Random(SEED)
    if len(bases) > MUTANT_BASES:
        bases = sorted(rng.sample(bases, MUTANT_BASES))
    mjobs = [{"origin": origin, "text": text, "mutation": mutation, "seed": rng.randrange(1 << 30)}
             for origin, text in bases for mutation in MUTATIONS]
    mres = cached_map(cache, "mutants", mutate, mjobs, lambda j: f"{j['origin']}-{j['mutation']}")
    mtable, unsound, disagree = {m: Counter() for m in MUTATIONS}, [], []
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
        if v["cpp"] is not None and v["lean"] is not None and v["cpp"] != v["lean"]:
            disagree.append({"origin": job["origin"], "mutation": job["mutation"], "cpp": v["cpp"], "lean": v["lean"]})
    mutants = {"bases": len(bases), "by_mutation": {m: dict(mtable[m]) for m in MUTATIONS},
               "generated": sum(x["mutants"] for x in mtable.values()), "must_reject": sum(x["must_reject"] for x in mtable.values()),
               "unsound_acceptances": unsound, "checkers_disagree": disagree}

    # Part B: E15's crossed cells.
    bcells = e15_cells()
    brows = [r for cell in cached_map(cache, "e15", run_cell, [{"task": list(c), "keep": False} for c in bcells], cell_key) for r in cell]
    bfailed = [r for r in brows if r["status"] != "ok"]
    bok = [r for r in brows if r["status"] == "ok"]
    compare(bok, problems, lost, limited)
    margins = {"family": lambda r: r["family"], "n": lambda r: r["n"], "p": lambda r: r["p"], "r = t - p": lambda r: r["t"] - r["p"],
               "family and n": lambda r: f"{r['family']}, n = {r['n']}", "family and r = t - p": lambda r: f"{r['family']}, r = {r['t'] - r['p']}"}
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
                          "gaps": c["after"]["gaps_certified"]["of"], "items_by_price_central": c["after"]["items_by_price_central"],
                          "flights_listed": c["after"]["central"]["flights"],
                          **{f"seconds_{q}_{arm}": c[arm]["seconds"][q] for arm in ARMS for q in ("median", "p95")}})
    bchecks = checks(bok)
    # Fronts that the default command certifies although its bracket leaves a gap open, prices certifying it
    # (the case of the certificate guard of the command line, fixed before E19's committed run).
    guard = [f"{ident(r)} ({r['after']['open_by_price']})" for r in aok + bok if r["after"]["exact"] and r["after"]["open_by_price"]]

    problems += [f"{ident(r)}: zeno reports the front exact and writes no certificate" for r in aok + bok
                 if r["after"]["exact"] and not r["after"]["certificate"]]
    rejected = [f"{ident(r)}: {name} {r[f'{name}_tail']}" for r in aok + bok if r["after"]["certificate"] for name in ("cpp", "lean")
                if r[f"{name}_check"] == "rejected"]
    problems += [f"{ident(r)}: the two checkers disagree on zeno's certificate" for r in aok + bok if r["after"]["certificate"]
                 and {r["cpp_check"], r["lean_check"]} == {"accepted", "rejected"}]
    failed = afailed + bfailed
    passed = not (problems or contradictions or lost or rejected or unsound or disagree or failed)
    metrics = {
        "commit": C._git("rev-parse", "HEAD"),
        "e18": {"instances": len(arows), "resolved": len(aok),
                "uncertified_items_before": len(recs), "before_arm_differs_from_e18_items_but_b1": before_differs,
                "items_unknown_to_e18": unknown,
                "by_class": {cls: share(sum(x["certified"] for x in recs if x["class"] == cls), sum(x["class"] == cls for x in recs))
                             for cls in ("b1", "b2", "a", "c", "d", "unknown")},
                "b2": {"all": share(sum(x["certified"] for x in b2), len(b2)), "by_family": b2_group(lambda x: x["family"]),
                       "by_position": b2_group(lambda x: x["position"]), "by_r": b2_group(lambda x: f"r = {x['t'] - x['p']}"),
                       "by_n": b2_group(lambda x: f"n = {x['n']}"),
                       "remaining": len(remaining), "remaining_why": dict(remaining_why)},
                "fronts": fronts, "certificates": achecks, "listed": listed(aok)},
        "mutants": mutants,
        "e15": {"instances": len(brows), "resolved": len(bok), **e15, "certificates": bchecks, "listed": listed(bok)},
        "fronts_exact_with_a_gap_open_in_the_bracket": {"count": len(guard), "first": guard[:20]},
        "contradictions": contradictions, "problems": problems[:50], "problems_count": len(problems),
        "lost_items": lost[:50], "lost_items_count": len(lost), "rejected_certificates": rejected[:50],
        "time_limited": limited,
        "failed": len(failed), "failed_list": [{k: r.get(k) for k in ("family", "n", "p", "t", "index", "status", "error")} for r in failed[:50]],
        "files": {"cells": "cells.csv", "items": "items.csv", "tables": "tables.md"},
    }
    results = C.RESULTS / NAME
    results.mkdir(parents=True, exist_ok=True)
    with open(results / "items.csv", "w", newline="") as f:
        columns = ("family", "n", "p", "t", "index", "item", "class", "position", "certified", "kind", "denominator")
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
        criterion="on every instance where neither run reached --refine-seconds, the solver with the switch price-central off and on "
                  "has the same points, and no fastest point or gap certified with the switch off is uncertified with it on (the "
                  "differences on the instances that reached the time limit are counted apart); no item certified with it on is one where "
                  "the flow model of all plans has a better plan (E18's class a), nor one where E18's program on the instance's central "
                  "table does not prove the bound (its classes c and d); the default command writes a certificate whenever it reports a "
                  "front exact, and no checker rejects one; the two checkers give the same verdict on every certificate and every mutant, "
                  "and none accepts a mutant that must be rejected; no instance fails. The shares, the sizes and the times are "
                  "measurements, not a criterion",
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
               "overrides": {"ZS_E20_DRAWS": CAP, "ZS_E20_NS": list(ONLY_NS) if ONLY_NS else None}},
        tests=["thm-checker-v2-price-central"],
        hypothesis="The price bound of Proposition 3.8, solved on the instance's own central table and stated in a certificate that "
                   "lists the central flights it relies on, certifies the items of E18's class b2 and the fronts that E18 forecast, "
                   "with no item certified where the flow model has a better plan.",
        explanation=f"E18's {len(aok)} instances: {metrics['e18']['b2']['all']['count']} of {len(b2)} items of class b2 certified; "
                    f"fronts certified {fa['before']['exact']['count']} before, {fa['after']['exact']['count']} after. E15's "
                    f"{len(bok)} crossed instances: fronts certified {fb['before']['exact']['count']} before, "
                    f"{fb['after']['exact']['count']} after; seconds per instance, median {fb['before']['seconds']['median']} before "
                    f"and {fb['after']['seconds']['median']} after, 95% quantile {fb['before']['seconds']['p95']} and "
                    f"{fb['after']['seconds']['p95']}. {len(contradictions)} contradictions, {len(problems)} problems, {len(lost)} "
                    f"items lost ({limited['instances']} instances reached the time limit: {len(limited['different_points'])} of them "
                    f"have different points in the two arms and {len(limited['lost_items'])} items are certified before only), "
                    f"{len(rejected)} certificates rejected, {len(unsound)} mutants accepted that must be rejected, {len(disagree)} "
                    "mutants on which the checkers disagree. Timings on a shared machine: indicative only.",
        binaries=[C.ZENO, C.LEAN_CHECK, VERIFY],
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
                        ("unsound", unsound), ("checkers disagree", disagree), ("failed instances", failed)):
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


def listed_rows(x: dict) -> list[str]:
    if not x.get("certificates"):
        return ["No certificate uses the kind `price-central`.", ""]

    def row(name: str, g: dict) -> str:
        return (f"| {name} | {g['certificates']} | {g['flights_listed']} | {g['pairs']} | {g['listed_for_the_bounds_alone']} | "
                f"{g['every_pair_listed']} | {g['flights_per_certificate']['median']} | {g['flights_per_certificate']['max']} | "
                f"{g['pairs_per_certificate']['max']} |")

    out = ["| | Certificates with `price-central` | Central flights listed | Pairs of cities (the whole table) | Listed for the bounds alone "
           "| Certificates that list every pair | Flights per certificate, median | largest | Pairs per certificate, largest |",
           "|---|---|---|---|---|---|---|---|---|", row("all", x)]
    out += [row(f"n = {n}", g) for n, g in x["by_n"].items()]
    b, o = x["bytes"], x["bytes_of_the_other_certificates"]
    out += ["", f"Bounds of the kind `price-central` per such certificate: median {x['uses_per_certificate']['median']}, largest "
            f"{x['uses_per_certificate']['max']}. Size of such a certificate: median {b['median']} bytes, 95% quantile {b['p95']}, "
            f"largest {b['max']}; of the other certificates: median {o['median']}, 95% quantile {o['p95']}, largest {o['max']}. A listed "
            "flight is one line of three numbers. Checking such a certificate: `zeno check` "
            f"{ms(x['cpp_check_seconds']['median'])} ms at the median and {ms(x['cpp_check_seconds']['max'])} at most, Lean `zeno-check` "
            f"{ms(x['lean_check_seconds']['median'])} ms at the median, {ms(x['lean_check_seconds']['p95'])} at the 95% quantile and "
            f"{ms(x['lean_check_seconds']['max'])} at most (the other certificates: {ms(x['lean_check_seconds_of_the_other_certificates']['median'])}, "
            f"{ms(x['lean_check_seconds_of_the_other_certificates']['p95'])} and {ms(x['lean_check_seconds_of_the_other_certificates']['max'])}). "
            f"Evaluations run to choose the flights: {x['list_evaluations']}.", ""]
    return out


def write_tables() -> None:
    results = C.RESULTS / NAME
    m = json.loads((results / "summary.json").read_text())["metrics"]
    a, e15, mut = m["e18"], m["e15"], m["mutants"]
    out = ["# E20, the price bound on the instance's central flights: tables", "",
           f"Written by `run.py` from `summary.json` (commit `{m['commit'][:7]}`). *Before*: `zeno --switches price-central=off` (the "
           "price bound on the least central table that (T) allows only). *After*: the default command (then the linear program of the "
           "prices on the instance's table, for what is left). Shares with 95% Wilson intervals, in percent. Times are wall-clock seconds "
           "of one run per arm on a shared machine, in milliseconds: indicative.", "",
           "## A. E18's instances", "",
           f"{a['resolved']} instances, {a['uncertified_items_before']} fastest points and gaps uncertified before. Items uncertified "
           f"before that differ from E18's committed items other than class b1: {a['before_arm_differs_from_e18_items_but_b1']}.", "",
           "### Items uncertified before, by E18's class: certified after", "", "| E18's class | Certified after |", "|---|---|"]
    names = {"b1": "b1: prices of Proposition 3.8 exist on the least table", "b2": "b2: prices on the instance's table only",
             "a": "a: a plan is missing", "c": "c: beyond the fractional model", "d": "d: undecided", "unknown": "not an item of E18"}
    out += [f"| {names[k]} | {pct(v)} |" for k, v in a["by_class"].items()]
    b2 = a["b2"]
    out += ["", f"Items of class b2 still uncertified: {b2['remaining']} ({b2['remaining_why'] or 'none'}).", ""]
    for title, key in (("By family", "by_family"), ("By position", "by_position"), ("By r = t − p", "by_r"), ("By n", "by_n")):
        out += [f"### Class b2, certified after. {title}", "", "| | Certified after |", "|---|---|"]
        out += [f"| {k} | {pct(v)} |" for k, v in b2[key].items()] + [""]
    out += ["### Whole fronts", ""] + coverage_rows(a["fronts"])
    if "e18_forecast" in a["fronts"]["both"]:
        out += ["E18's forecasts, in fronts certified:", "", "| | Instances | Certified by `zeno` in E18 | E18: the best prices of Proposition 3.8 "
                "(E19 reached it) | E18: the best prices, also on the instance's central table | E20, before | E20, after |",
                "|---|---|---|---|---|---|---|"]
        for family, c in a["fronts"].items():
            f = c["e18_forecast"]
            n = c["instances"]
            out.append(f"| {family} | {n} | {c['e18_certified_by_zeno']} ({100 * c['e18_certified_by_zeno'] / n:.0f}%) | {f[PREVIOUS]} "
                       f"({100 * f[PREVIOUS] / n:.0f}%) | {f[FORECAST]} ({100 * f[FORECAST] / n:.0f}%) | {c['before']['exact']['count']} "
                       f"({100 * c['before']['exact']['count'] / c['before']['exact']['of']:.0f}%) | {c['after']['exact']['count']} "
                       f"({100 * c['after']['exact']['count'] / c['after']['exact']['of']:.0f}%) |")
        out.append("")

    def searches(c: dict) -> list[str]:
        rows = ["| | Before | After |", "|---|---|---|"]
        labels = {"gaps_tried": "gaps searched on the least table", "gaps_certified": "gaps certified there", "fastest_tried": "fastest points searched there",
                  "fastest_certified": "fastest points certified there", "out_of_time": "searches not started (out of time)",
                  "program_searches": "programs on the least table", "pivots": "their pivots"}
        for k, label in labels.items():
            rows.append(f"| {label} | {c['before']['price'].get(k, 0)} | {c['after']['price'].get(k, 0)} |")
        central = {"searched": "instances where the programs on the instance's table ran", "gaps_tried": "gaps given to them",
                   "gaps_certified": "gaps they certified", "fastest_tried": "fastest points given to them",
                   "fastest_certified": "fastest points they certified", "pivots": "their pivots", "evaluations": "their verified evaluations",
                   "list_evaluations": "evaluations to choose the flights to list"}
        for k, label in central.items():
            rows.append(f"| {label} | {c['before']['central'].get(k, 0)} | {c['after']['central'].get(k, 0)} |")
        rows.append(f"| seconds in the price search on the least table, summed | {c['before']['price_seconds']['sum']} | {c['after']['price_seconds']['sum']} |")
        rows.append(f"| seconds in the programs on the instance's table and the choice of the flights, summed | {c['before']['central_seconds']['sum']} | "
                    f"{c['after']['central_seconds']['sum']} |")
        rows.append(f"| the same, per instance: 95% quantile and largest, in ms | none | {ms(c['after']['central_seconds']['p95'])}, "
                    f"{ms(c['after']['central_seconds']['max'])} |")
        rows.append(f"| seconds of the whole runs, summed | {c['before']['seconds']['sum']} | {c['after']['seconds']['sum']} |")
        return rows + [""]

    def checkers(c: dict) -> str:
        return (f"Certificates of the default command: {c['certificates']}; `zeno check`: {c['cpp']}; Lean `zeno-check`: {c['lean']}. "
                f"Fronts reported exact without a certificate: {c['exact_without_certificate']}.")

    out += ["### The price searches", ""] + searches(a["fronts"]["both"]) + [checkers(a["certificates"]), ""]
    out += ["### The central flights that the certificates list", ""] + listed_rows(a["listed"])
    out += ["## B. E15's crossed cells", "", f"{e15['resolved']} instances.", "", "### All, and with two planes or more", ""]
    out += coverage_rows({"all": e15["all"], "p ≥ 2": e15["two_planes_or_more"]})
    for name, groups in e15["by"].items():
        out += [f"### By {name}", ""] + coverage_rows(groups)
    out += ["### The price searches", ""] + searches(e15["all"]) + [checkers(e15["certificates"]), ""]
    out += ["### The central flights that the certificates list", ""] + listed_rows(e15["listed"])
    out += ["## C. Mutants", "", f"{mut['bases']} certificates that use the kind `price-central` (part A), {mut['generated']} mutants, "
            f"{mut['must_reject']} that must be rejected.", "",
            "| Mutation | Mutants | Must be rejected | Rejected by `zeno check` | Rejected by Lean `zeno-check` |", "|---|---|---|---|---|"]
    out += [f"| {name} | {x.get('mutants', 0)} | {x.get('must_reject', 0)} | {x.get('cpp_rejected', 0)} | {x.get('lean_rejected', 0)} |"
            for name, x in mut["by_mutation"].items()]
    g = m["fronts_exact_with_a_gap_open_in_the_bracket"]
    out += ["", f"Accepted although they must be rejected: {len(mut['unsound_acceptances'])}. Mutants on which the two checkers disagree: "
            f"{len(mut['checkers_disagree'])}.", "",
            "## Verdict", "", f"Contradictions with the flow model (items certified after in E18's class a): {len(m['contradictions'])}. "
            f"Problems: {m['problems_count']}. Items certified before and not after: {m['lost_items_count']}. Certificates rejected: "
            f"{len(m['rejected_certificates'])}. Instances failed: {m['failed']}.", "",
            f"Instances where a run reached the time limit (`--refine-seconds`), counted apart: {m['time_limited']['instances']}. Of them, "
            f"with different points in the two arms: {len(m['time_limited']['different_points'])} "
            f"({', '.join(m['time_limited']['different_points']) or 'none'}); items certified before and not after: "
            f"{len(m['time_limited']['lost_items'])} ({', '.join(m['time_limited']['lost_items']) or 'none'}).", "",
            f"Fronts reported exact whose bracket leaves a gap open that prices certify (each has its certificate): {g['count']}"
            f"{' (' + ', '.join(g['first']) + ')' if g['first'] else ''}.", ""]
    (results / "tables.md").write_text("\n".join(out))


if __name__ == "__main__":
    sys.exit(main())
