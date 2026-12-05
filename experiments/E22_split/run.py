"""E22, case splits on the landings: how many gaps beyond the fractional model the kind `split` closes.

E18 found a class c among the gaps that zeno leaves uncertified on crossed instances: no plan is
missing, and the fractional flow model has a fractional plan below the cost to prove, so no price
bound (Proposition 3.8) closes the gap, on any central table. It measured that one case split on the
number of landings in a city, with the program of Proposition 3.8 in both cases, closes 77% of them;
a split was then two linear programs, not a certificate.

The kind `split` of a certificate (Proposition 8.14 and Theorem 8.15 of the theory note) states such
splits: a tree whose branches split the plans by their number of landings in a city and whose leaves
are price bounds with charges on the landings. Both checkers verify it. zeno does not search for
trees: `zeno --splits FILE` reads them, verifies each, and writes the kind.

E22 measures, on the gaps of E18's class c (its committed items.csv), with today's solver:

  A  for each gap that today's default command still leaves uncertified with the same two points, a
     tree searched by `splits.py` (a branch and bound on the landings, HiGHS, the duals rounded into
     prices and charges and kept only if the exact evaluation reaches the cost); then
     `zeno --splits --certificate`: the gaps zeno certifies with the trees, the fronts that become
     exact, and both checkers on every certificate;
  B  mutants of the certificates that use the kind: E8's mutations, the token T removed, and seven
     mutations of a tree, each judged by an evaluation written here (`splits.tree_bound`);
  C  the fixed case: asymmetric-between-hubs.M.d2.c1k-0000 (n = 4, t = 12, p = 4), whose 12 open
     gaps are closed by the 12 trees of fixed/, found by the same search.

Pass: no instance fails; every tree that the search returns is accepted by zeno for its gap (the
evaluation written here and zeno's agree); zeno writes a certificate exactly when it reports the
front exact, and both checkers accept every one; the two checkers give the same verdict on every
mutant, and none accepts a mutant that must be rejected; the fixed case is certified, and both
checkers accept its certificate. The shares are measurements.

The design, the sizes and the limits are in README.md; the constants below are that design.
`ZS_EXPERIMENT_WORKERS` sets the processes (3 by default). `ZS_E22_FRONTS` caps the fronts (a quick
run). `run.py --tables` writes the tables again from summary.json. Every finished front is kept in
build/experiments/E22_split, so an interrupted run resumes.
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
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
os.environ.setdefault("ZS_EXPERIMENT_WORKERS", "3")
import common as C  # noqa: E402
import splits as S  # noqa: E402


def load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


E18 = load("e18_run", C.EXPERIMENTS / "E18_gap_diagnosis" / "run.py")  # its cells and draws; it loads E15 and the pool tool
E8 = load("e8_run", C.EXPERIMENTS / "E8_certificates" / "run.py")  # the certificate reader and the mutations
E15, pool = E18.E15, E18.pool

NAME, CLAIM, SEED = "E22_split", "exp-e22-split", 0
HERE = Path(__file__).resolve().parent
WORK = C.REPO / "build" / "experiments" / NAME
WORKERS = int(os.environ["ZS_EXPERIMENT_WORKERS"])
E18_RESULTS = C.RESULTS / "E18_gap_diagnosis"
FIXED = HERE / "fixed"

# --- the design (README.md states it; change both together) --------------------------------------

LP_SECONDS = 120.0  # per linear program (HiGHS, one thread)
MAX_LPS = 60  # linear programs at most per gap and per set of cities to split on
MUTANT_BASES = 300  # certificates that use the kind split, drawn among part A's
TREE_MUTATIONS = ("drop-charges", "halve-prices", "double-denominator", "swap-cases", "shift-branch", "prune-case", "shift-level")
POOL_JOBS = 200  # fronts per pool of processes
FIXED_CASE = {"name": "asymmetric-between-hubs.M.d2.c1k-0000", "n": 4, "t": 12, "p": 4, "open_gaps": 12}

CAP = int(os.environ["ZS_E22_FRONTS"]) if "ZS_E22_FRONTS" in os.environ else None


# --- part A: one front --------------------------------------------------------------------------------


def zeno_run(inst, tmp: Path, extra: list[str]) -> dict:
    """E15's command with --stats-json: the front and, per gap, its kind and whether it is certified."""
    data, stats = tmp / "instance.dat", tmp / "stats.json"
    data.write_text(inst.data_file())
    if stats.exists():
        stats.unlink()
    r = subprocess.run([str(C.ZENO), *pool.zeno_args(inst, str(data)), "--threads", "1", "--refine-seconds", str(E15.REFINE_SECONDS),
                        "--stats-json", str(stats), *extra], capture_output=True, text=True, timeout=E15.ZENO_TIMEOUT)
    if r.returncode not in (0, 1) or not stats.exists():
        raise RuntimeError(f"zeno exit {r.returncode}: {r.stderr.strip()[-300:]}")
    js = json.loads(stats.read_text())
    return {"front": [[q["cost"], q["makespan"]] for q in js["front"]], "exact": bool(js["certified"]),
            "gaps": [{"certified": bool(g["certified"]), "kind": g["kind"]} for g in js["gaps"]], "code": r.returncode}


def run_front(job: dict) -> dict:
    """The gaps of E18's class c of one front: today's verdict, the trees, and zeno with the trees."""
    out = {k: job[k] for k in ("family", "n", "p", "t", "index")}
    started = time.time()
    try:
        drawn = pool.draw_one(E15.cell_spec(job["family"], job["n"], job["p"], job["t"]), job["index"], str(E15.zeno_wrapper()),
                              E15.DRAW_TIMEOUT)
        inst = drawn.instance
        d, db, c, t, p = list(inst.d), list(inst.dbar), list(inst.c), job["t"], job["p"]
        with tempfile.TemporaryDirectory() as tmpname:
            tmp = Path(tmpname)
            base = zeno_run(inst, tmp, [])
            front = base["front"]
            where = {(front[k + 1][1] - 1, front[k][0]): k for k in range(len(front) - 1)}
            items, lines = [], []
            for it in job["items"]:
                rec = {"item": it["item"], "level": it["level"], "target": it["target"]}
                k = where.get((it["level"], it["target"]))
                if k is None:
                    rec["state"] = "points changed"
                elif base["gaps"][k]["certified"]:
                    rec.update(state="certified without a tree", kind=base["gaps"][k]["kind"])
                else:
                    s = time.time()
                    tree, found = S.find_any(d, db, c, t, p, it["level"], it["target"], seconds=LP_SECONDS, max_lps=MAX_LPS)
                    rec.update(state="tree" if tree is not None else "no tree", gap=k, search=found, seconds=round(time.time() - s, 2))
                    if tree is not None:
                        rec["tokens"] = len(S.tree_tokens(tree).split())
                        lines.append(f"{it['level']} {S.tree_tokens(tree)}")
                items.append(rec)
            out.update(status="ok", items=items, exact_before=base["exact"], points=len(front))
            if lines:
                splits, cert = tmp / "trees.splits", tmp / "front.cert"
                splits.write_text("\n".join(lines) + "\n")
                after = zeno_run(inst, tmp, ["--splits", str(splits), "--certificate", str(cert)])
                if after["front"] != front:
                    raise RuntimeError("the points changed between two runs of zeno")
                for rec in items:
                    if rec["state"] == "tree":
                        rec["zeno_kind"] = after["gaps"][rec["gap"]]["kind"]
                        rec["zeno_certified"] = after["gaps"][rec["gap"]]["certified"]
                # zeno opens the file before it knows whether a certificate exists: an empty file is none.
                written = after["code"] == 0 and cert.exists() and cert.stat().st_size > 0
                out.update(exact_after=after["exact"], wrote=written)
                if written:
                    text = cert.read_text()
                    out.update(verdicts=E8.verdicts(cert), cert_bytes=len(text), uses_split=any(g["kind"] == "split" for g in after["gaps"]),
                               central="\ncentral " in text)
                    if out["uses_split"]:
                        out["cert"] = text
            else:
                out.update(exact_after=base["exact"], wrote=None)
    except Exception as e:  # never dropped: the front is reported as failed
        out.update(status="error", error=f"{type(e).__name__}: {e}"[:400])
    out["seconds"] = round(time.time() - started, 1)
    return out


# --- part B: mutants of the certificates that use the kind ---------------------------------------------


def parse_tree(tok: list[str], pos: int = 0):
    """A tree from the tokens of a `split` gap (after the level): (tree, next position). Cities 0-based."""
    if tok[pos] == "branch":
        low, at = parse_tree(tok, pos + 3)
        high, at = parse_tree(tok, at)
        return ("branch", int(tok[pos + 1]) - 1, int(tok[pos + 2]), low, high), at
    q, m = int(tok[pos + 1]), int(tok[pos + 2])
    charges = {int(tok[pos + 3 + 2 * j]) - 1: int(tok[pos + 4 + 2 * j]) for j in range(m)}
    at = pos + 3 + 2 * m
    k = int(tok[at])
    prices = {(int(tok[at + 1 + 3 * j]), int(tok[at + 2 + 3 * j])): int(tok[at + 3 + 3 * j]) for j in range(k)}
    return ("leaf", q, charges, prices), at + 1 + 3 * k


def cert_data(cert):
    """(d, dbar, c, t, p, table) of a certificate: the listed duration for a listed pair of cities, the
    least duration that (T) allows for the others (CentralCert.table)."""
    n, t, p = map(int, cert.lines[cert.index("instance")].split()[1:])
    d = list(map(int, cert.lines[cert.index("d")].split()[1:]))
    db = list(map(int, cert.lines[cert.index("dbar")].split()[1:]))
    c = list(map(int, cert.lines[cert.index("c")].split()[1:]))
    table = S.tri_lower(d, db)
    if any(ln.split()[0] == "central" for ln in cert.lines):
        i = cert.index("central")
        for e in range(int(cert.lines[i].split()[1])):
            a, b, dur = map(int, cert.lines[i + 1 + e].split())
            table[a - 1][b - 1] = table[b - 1][a - 1] = dur
    return d, db, c, t, p, table


def dense(tree, n: int):
    """The tree with the charges of a leaf as a list per city (splits.tree_bound's form)."""
    if tree[0] == "leaf":
        return ("leaf", tree[1], [tree[2].get(x, 0) for x in range(n)], tree[3])
    return ("branch", tree[1], tree[2], dense(tree[3], n), dense(tree[4], n))


def split_uses(cert) -> list[tuple[int, int, int]]:
    """(line, level, the cost to reach) of every gap of the kind split."""
    front = cert.front()
    return [(g, int(cert.lines[g].split()[2]), front[k][0]) for k, g in enumerate(cert.gap_lines()) if cert.lines[g].split()[1] == "split"]


def reaches(cert, tree, level: int, target: int, next_makespan: int) -> bool:
    """The evaluation written here (splits.tree_bound, exact integers): the tree, at its level on the
    certificate's table, reaches the cost, and the level is the one of the gap."""
    d, db, c, t, p, table = cert_data(cert)
    if level + 1 != next_makespan:
        return False
    b = S.tree_bound(d, db, c, table, t, p, level, dense(tree, len(d)))
    return b is not None and b >= target


def nodes(tree, path=()):
    """(path, node) of every node, a path being the list of 3 (low) and 4 (high) from the root."""
    yield path, tree
    if tree[0] == "branch":
        yield from nodes(tree[3], path + (3,))
        yield from nodes(tree[4], path + (4,))


def replace(tree, path, new):
    if not path:
        return new
    t = list(tree)
    t[path[0]] = replace(tree[path[0]], path[1:], new)
    return tuple(t)


def sparse_tokens(tree) -> str:
    if tree[0] == "leaf":
        _, q, charges, prices = tree
        ch = sorted((x + 1, v) for x, v in charges.items())
        pr = sorted((a, b, v) for (a, b), v in prices.items())
        return " ".join(["leaf", str(q), str(len(ch))] + [f"{x} {v}" for x, v in ch] + [str(len(pr))] + [f"{a} {b} {v}" for a, b, v in pr])
    return f"branch {tree[1] + 1} {tree[2]} {sparse_tokens(tree[3])} {sparse_tokens(tree[4])}"


def tree_mutation(which: str):
    """A mutation of the tree of one gap of the kind split. It must be rejected exactly when the mutated
    tree no longer reaches the cost of its gap (`reaches`)."""

    def mutate(cert, rng):
        uses = split_uses(cert)
        if not uses:
            return None
        line, level, target = rng.choice(uses)
        gap = cert.gap_lines().index(line)
        next_makespan = cert.front()[gap + 1][1]
        tree, _ = parse_tree(cert.lines[line].split()[3:])
        leaves = [(path, node) for path, node in nodes(tree) if node[0] == "leaf"]
        branches = [(path, node) for path, node in nodes(tree) if node[0] == "branch"]
        new_level, new = level, None
        if which == "shift-level":
            new_level, new = level - 1, tree
        elif which in ("drop-charges", "halve-prices", "double-denominator"):
            path, (_, q, charges, prices) = rng.choice(leaves)
            if which == "drop-charges":
                if not any(charges.values()):
                    return None
                new = replace(tree, path, ("leaf", q, {}, prices))
            elif which == "halve-prices":
                halved = {k: v // 2 for k, v in prices.items() if v // 2 > 0}
                if halved == prices:
                    return None
                new = replace(tree, path, ("leaf", q, charges, halved))
            else:
                new = replace(tree, path, ("leaf", 2 * q, charges, prices))
        else:
            if not branches:
                return None
            path, (_, x, k, low, high) = rng.choice(branches)
            if which == "swap-cases":
                new = replace(tree, path, ("branch", x, k, high, low))
            elif which == "shift-branch":
                new = replace(tree, path, ("branch", x, k + rng.choice([-1, 1]) if k > 0 else k + 1, low, high))
            else:
                new = replace(tree, path, rng.choice([low, high]))
        m = cert.copy()
        m.lines[line] = f"{gap + 1} split {new_level} {sparse_tokens(new)}"
        return m, not reaches(cert, new, new_level, target, next_makespan)

    return mutate


def drop_t(cert, rng):
    """The token T removed: the kinds work, price, price-central and split need it."""
    have = cert.assumptions()
    if "T" not in have:
        return None
    m = cert.copy()
    m.lines[m.index("assume")] = " ".join(["assume", *[a for a in have if a != "T"]])
    return m, True


MUTATIONS = {**E8.MUTATIONS, "drop-T": drop_t, **{name: tree_mutation(name) for name in TREE_MUTATIONS}}


def mutate(job: dict) -> dict:
    made = MUTATIONS[job["mutation"]](E8.Cert(job["text"]), random.Random(job["seed"]))
    if made is None:
        return {"applies": False}
    mutant, must_reject = made
    return {"applies": True, "must_reject": must_reject, **E8.check_text(mutant.text())}


# --- part C: the fixed case ---------------------------------------------------------------------------


def fixed_case() -> dict:
    """zeno on the fixed instance, without and with its committed trees, and both checkers."""
    f = FIXED_CASE
    data, trees = FIXED / f"{f['name']}.dat", FIXED / f"{f['name']}.splits"
    args = ["-n", str(f["n"]), "-t", str(f["t"]), "-p", str(f["p"]), "-d", str(data)]
    out = {"name": f["name"], "trees": sum(1 for ln in trees.read_text().splitlines() if ln.strip())}
    with tempfile.TemporaryDirectory() as tmpname:
        tmp = Path(tmpname)
        for arm, extra in (("without", []), ("with", ["--splits", str(trees), "--certificate", str(tmp / "front.cert")])):
            stats = tmp / f"{arm}.json"
            r = subprocess.run([str(C.ZENO), *args, "--stats-json", str(stats), *extra], capture_output=True, text=True, timeout=1800)
            js = json.loads(stats.read_text())
            kinds = Counter(g["kind"] for g in js["gaps"])
            out[arm] = {"exit": r.returncode, "points": len(js["front"]), "gaps": len(js["gaps"]), "exact": bool(js["certified"]),
                        "certified_gaps": sum(bool(g["certified"]) for g in js["gaps"]), "kinds": dict(kinds),
                        "cases": sum(g["split"]["cases"] for g in js["gaps"] if g.get("split")),
                        "deepest": max([g["split"]["depth"] for g in js["gaps"] if g.get("split")] or [0])}
        cert = tmp / "front.cert"
        out["wrote"] = out["with"]["exit"] == 0 and cert.exists() and cert.stat().st_size > 0
        if out["wrote"]:
            start = time.time()
            cpp = subprocess.run([str(C.ZENO), "check", str(cert)], capture_output=True, text=True, timeout=1800)
            mid = time.time()
            lean = subprocess.run([str(C.LEAN_CHECK), str(cert)], capture_output=True, text=True, timeout=3600)
            out.update(cert_bytes=cert.stat().st_size, cpp=cpp.returncode == 0, lean=lean.returncode == 0,
                       cpp_seconds=round(mid - start, 2), lean_seconds=round(time.time() - mid, 2),
                       lean_verdict=lean.stdout.strip()[:400], cpp_verdict=cpp.stdout.strip().splitlines()[0] if cpp.stdout.strip() else "")
    return out


# --- the cache and the pool -------------------------------------------------------------------------


def cache_dir() -> Path:
    design = json.dumps([LP_SECONDS, MAX_LPS, MUTANT_BASES, list(MUTATIONS), E15.REFINE_SECONDS, E15.ZENO_TIMEOUT, E15.CHECK_TIMEOUT, 1],
                        sort_keys=True)
    sources = "/".join(C.sha256(f) for f in (C.ZENO, C.LEAN_CHECK, E18_RESULTS / "items.csv", HERE / "splits.py"))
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


def ident(r: dict) -> str:
    return f"{r['family']} n={r['n']} p={r['p']} t={r['t']} #{r['index']}"


def share(k: int, n: int) -> dict:
    lo, hi = C.wilson(k, n) if n else (0.0, 0.0)
    return {"count": k, "of": n, "share": round(k / n, 4) if n else None, "wilson95": [round(lo, 4), round(hi, 4)]}


def quantiles(xs: list[float]) -> dict:
    if not xs:
        return {"n": 0}
    s = sorted(xs)
    at = lambda q: s[min(len(s) - 1, int(q * len(s)))]  # noqa: E731
    return {"n": len(s), "median": at(0.5), "p90": at(0.9), "max": s[-1]}


# --- main -------------------------------------------------------------------------------------------


def main() -> int:
    if "--tables" in sys.argv:
        write_tables()
        return 0
    C.require_zeno()
    if not C.LEAN_CHECK.exists():
        subprocess.run(["lake", "build", "zeno-check"], cwd=C.REPO / "lean", check=True)
    clean = C._git("status", "--porcelain") == ""
    load_start = os.getloadavg()
    cache = cache_dir()
    cache.mkdir(parents=True, exist_ok=True)
    E15.zeno_wrapper()
    problems = []

    # E18's class c, gaps only, by front.
    by_front = defaultdict(list)
    e18 = {}
    with open(E18_RESULTS / "items.csv", newline="") as f:
        for x in csv.DictReader(f):
            if x["class"] != "c" or x["item"] == "fastest" or x["family"] not in E18.FAMILIES:
                continue
            key = (x["family"], int(x["n"]), int(x["p"]), int(x["t"]), int(x["index"]))
            by_front[key].append({"item": x["item"], "level": int(x["level"]), "target": int(x["target"])})
            e18[(*key, x["item"])] = x
    keys = sorted(by_front)
    if CAP is not None:
        keys = keys[:: max(1, len(keys) // CAP)][:CAP]
    jobs = [{"family": k[0], "n": k[1], "p": k[2], "t": k[3], "index": k[4], "items": by_front[k]} for k in keys]
    rows = cached_map(cache, "fronts", run_front, jobs, lambda j: f"{j['family']}-n{j['n']}p{j['p']}t{j['t']}-{j['index']}")
    failed = [r for r in rows if r["status"] != "ok"]
    ok = [r for r in rows if r["status"] == "ok"]

    recs, rejected, guard = [], [], []
    for r in ok:
        for it in r["items"]:
            x = e18[(r["family"], r["n"], r["p"], r["t"], r["index"], it["item"])]
            rec = {"family": r["family"], "n": r["n"], "p": r["p"], "t": r["t"], "index": r["index"], "item": it["item"],
                   "level": it["level"], "target": it["target"], "state": it["state"],
                   "e18_one_split_prices": x["split_prices_landings"] == "closes",
                   "e18_any_split_prices": any(x[f"split_prices_{k}"] == "closes" for k in ("departures", "arrivals", "central", "landings")),
                   "distance_rounded": int(x["distance_rounded"]) if x["distance_rounded"] else None}
            if it["state"] in ("tree", "no tree"):
                s = it["search"]
                rec.update(lps=s["lps"], seconds=it["seconds"])
                if it["state"] == "tree":
                    rec.update(on=s["on"], leaves=s["leaves"], depth=s["depth"], cities=len(s["cities"]), max_q=s["max_q"], tokens=it["tokens"],
                               zeno=bool(it.get("zeno_certified")) and it.get("zeno_kind") == "split")
                    if not rec["zeno"]:
                        problems.append(f"{ident(r)} gap {it['item']}: a tree that the evaluation written here accepts, and zeno does not "
                                        f"({it.get('zeno_kind')})")
                else:
                    rec["why"] = "; ".join(sorted(set(s["why"].values())))
            recs.append(rec)
        if r.get("wrote") is not None:
            if bool(r["wrote"]) != bool(r["exact_after"]):
                guard.append(f"{ident(r)}: exact {r['exact_after']}, certificate written {r['wrote']}")
            if r["wrote"] and not (r["verdicts"]["cpp"] and r["verdicts"]["lean"]):
                rejected.append(f"{ident(r)}: {r['verdicts']}")

    # Part B: mutants of certificates that use the kind split.
    rng = random.Random(SEED)
    bases = sorted(i for i, r in enumerate(ok) if r.get("cert"))
    all_bases = len(bases)
    if len(bases) > MUTANT_BASES:
        bases = sorted(rng.sample(bases, MUTANT_BASES))
    mjobs = [{"origin": ident(ok[i]).replace(" ", "_").replace("#", ""), "text": ok[i]["cert"], "mutation": m, "seed": SEED + 1000 * i + j}
             for i in bases for j, m in enumerate(MUTATIONS)]
    mres = cached_map(cache, "mutants", mutate, mjobs, lambda j: f"{j['origin']}-{j['mutation']}")
    mtable = {m: Counter() for m in MUTATIONS}
    unsound, disagree = [], []
    for job, res in zip(mjobs, mres):
        if not res["applies"]:
            continue
        tab = mtable[job["mutation"]]
        tab["mutants"] += 1
        tab["must_reject"] += bool(res["must_reject"])
        tab["cpp_rejected"] += res["cpp"] is False
        tab["lean_rejected"] += res["lean"] is False
        if res["cpp"] != res["lean"]:
            disagree.append(f"{job['origin']} {job['mutation']}: cpp {res['cpp']}, lean {res['lean']}")
        if res["must_reject"] and (res["cpp"] or res["lean"]):
            unsound.append(f"{job['origin']} {job['mutation']}: cpp {res['cpp']}, lean {res['lean']}")
    mutants = {"bases": len(bases), "certificates_with_the_kind": all_bases, "by_mutation": {m: dict(mtable[m]) for m in MUTATIONS},
               "generated": sum(x["mutants"] for x in mtable.values()), "must_reject": sum(x["must_reject"] for x in mtable.values()),
               "unsound_acceptances": unsound[:50], "checkers_disagree": disagree[:50]}

    # Part C: the fixed case.
    fixed = fixed_case()
    fixed_ok = (fixed["with"]["exact"] and fixed["wrote"] and fixed.get("cpp") and fixed.get("lean") and not fixed["without"]["exact"]
                and fixed["with"]["kinds"].get("split", 0) == FIXED_CASE["open_gaps"])
    if not fixed_ok:
        problems.append(f"the fixed case is not certified: {json.dumps(fixed)[:600]}")

    # Measures.
    searched = [x for x in recs if x["state"] in ("tree", "no tree")]
    trees = [x for x in searched if x["state"] == "tree"]

    def closes(group) -> dict:
        return share(sum(x["state"] == "tree" for x in group), len(group))

    def by(fn) -> dict:
        groups = defaultdict(list)
        for x in searched:
            groups[fn(x)].append(x)
        return {str(k): closes(v) for k, v in sorted(groups.items(), key=lambda kv: str(kv[0]))}

    fronts_searched = [r for r in ok if any(it["state"] in ("tree", "no tree") for it in r["items"])]
    metrics = {
        "commit": C._git("rev-parse", "HEAD"),
        "items": {"e18_class_c_gaps": sum(len(v) for v in by_front.values()), "fronts": len(by_front), "fronts_run": len(rows),
                  "resolved_fronts": len(ok), "states": dict(Counter(x["state"] for x in recs)),
                  "searched": len(searched), "closed_by_a_tree": closes(searched),
                  "by_family": by(lambda x: x["family"]), "by_r": by(lambda x: f"r = {x['t'] - x['p']}"), "by_n": by(lambda x: f"n = {x['n']}"),
                  "by_p": by(lambda x: f"p = {x['p']}"),
                  "against_e18": {"e18_one_split_on_landings_with_prices": closes([x for x in searched if x["e18_one_split_prices"]]),
                                  "e18_no_such_split": closes([x for x in searched if not x["e18_one_split_prices"]]),
                                  "e18_some_split_with_prices_of_its_four_kinds": closes([x for x in searched if x["e18_any_split_prices"]]),
                                  "e18_none_of_its_four_kinds": closes([x for x in searched if not x["e18_any_split_prices"]])},
                  "not_closed_why": dict(Counter(x["why"] for x in searched if x["state"] == "no tree"))},
        "trees": {"count": len(trees), "leaves": quantiles([x["leaves"] for x in trees]), "depth": dict(Counter(x["depth"] for x in trees)),
                  "cities_split": dict(Counter(x["cities"] for x in trees)), "found_on": dict(Counter("one city" if x["on"] != "all" else "several cities" for x in trees)),
                  "denominator": dict(Counter(x["max_q"] for x in trees)), "tokens": quantiles([x["tokens"] for x in trees]),
                  "programs_per_gap": quantiles([x["lps"] for x in searched]), "seconds_per_gap": quantiles([x["seconds"] for x in searched]),
                  "accepted_by_zeno": share(sum(x["zeno"] for x in trees), len(trees))},
        "fronts": {"searched": len(fronts_searched),
                   "exact_before": sum(bool(r["exact_before"]) for r in fronts_searched),
                   "exact_with_the_trees": share(sum(bool(r["exact_after"]) for r in fronts_searched), len(fronts_searched)),
                   "by_family": {f: share(sum(bool(r["exact_after"]) for r in fronts_searched if r["family"] == f),
                                          sum(r["family"] == f for r in fronts_searched)) for f in E18.FAMILIES},
                   "certificates": {"written": sum(bool(r.get("wrote")) for r in ok), "with_the_kind": all_bases,
                                    "with_the_kind_and_a_central_block": sum(bool(r.get("cert")) and bool(r.get("central")) for r in ok),
                                    "accepted_by_both": sum(bool(r.get("wrote")) and bool(r["verdicts"]["cpp"]) and bool(r["verdicts"]["lean"]) for r in ok),
                                    "bytes": quantiles([r["cert_bytes"] for r in ok if r.get("cert")])}},
        "mutants": mutants, "fixed_case": fixed,
        "fronts_exact_and_certificate_disagree": guard[:20], "rejected_certificates": rejected[:50],
        "problems": problems[:50], "problems_count": len(problems),
        "failed": len(failed), "failed_list": [{k: r.get(k) for k in ("family", "n", "p", "t", "index", "status", "error")} for r in failed[:50]],
        "files": {"items": "items.csv", "tables": "tables.md"},
    }
    passed = not (problems or guard or rejected or unsound or disagree or failed)
    results = C.RESULTS / NAME
    results.mkdir(parents=True, exist_ok=True)
    with open(results / "items.csv", "w", newline="") as f:
        columns = ("family", "n", "p", "t", "index", "item", "level", "target", "state", "on", "leaves", "depth", "cities", "max_q", "tokens",
                   "lps", "seconds", "zeno", "why", "e18_one_split_prices", "e18_any_split_prices", "distance_rounded")
        w = csv.writer(f, lineterminator="\n")
        w.writerow(columns)
        for x in recs:
            w.writerow(["" if x.get(k) is None else x.get(k) for k in columns])
    it, fr = metrics["items"], metrics["fronts"]
    result = C.Result(
        name=NAME, claim=CLAIM, seed=SEED, passed=passed,
        criterion="no instance fails; every tree that the search returns is accepted by zeno for its gap (the kind split, certified); zeno "
                  "writes a certificate exactly when it reports the front exact, and both checkers accept every one; the two checkers give "
                  "the same verdict on every mutant, and none accepts a mutant that must be rejected; the fixed case is certified with its "
                  "trees and both checkers accept its certificate. The shares are measurements, not a criterion",
        metrics=metrics,
        sizes={"items": "the gaps of class c of E18's committed items.csv, on its two crossed families",
               "search": {"seconds_per_program": LP_SECONDS, "programs_per_gap_and_set_of_cities": MAX_LPS, "denominators": list(S.DENOMINATORS),
                          "order": "one city at a time, then all cities"},
               "zeno": f"--threads 1 --refine-seconds {E15.REFINE_SECONDS} --stats-json, as E15; then --splits and --certificate",
               "mutants": {"bases": MUTANT_BASES, "mutations": list(MUTATIONS)},
               "fixed_case": FIXED_CASE,
               "limits": {"processes": WORKERS, "zeno_timeout_s": E15.ZENO_TIMEOUT, "checker_timeout_s": E15.CHECK_TIMEOUT},
               "overrides": {"ZS_E22_FRONTS": CAP}},
        tests=["thm-checker-v2-split", "prop-price-bound-landings"],
        hypothesis="A tree of case splits on the numbers of landings in the cities, each case closed by a price bound with charges on "
                   "the landings, closes most of the gaps of E18's class c, in certificates that both checkers accept.",
        explanation=f"E18's class c: {it['e18_class_c_gaps']} gaps on {it['fronts']} fronts; today {it['states'].get('certified without a tree', 0)} "
                    f"are certified without a tree, {it['states'].get('points changed', 0)} have other points, and {it['searched']} are searched: "
                    f"a tree closes {it['closed_by_a_tree']['count']} of them. Fronts exact with the trees: {fr['exact_with_the_trees']['count']} of "
                    f"{fr['searched']} ({fr['exact_before']} before). {fr['certificates']['written']} certificates written, "
                    f"{fr['certificates']['accepted_by_both']} accepted by both checkers; {mutants['generated']} mutants, "
                    f"{mutants['must_reject']} that must be rejected, {len(unsound)} of them accepted, {len(disagree)} on which the checkers "
                    f"disagree. Fixed case: {fixed['with']['certified_gaps']} of {fixed['with']['gaps']} gaps certified with the trees "
                    f"({fixed['without']['certified_gaps']} without). {len(problems)} problems, {len(failed)} failed instances. Timings on a "
                    "shared machine: indicative only.",
        binaries=[C.ZENO, C.LEAN_CHECK],
    )
    result.write()
    manifest_path = results / "manifest.json"
    manifest = json.loads(manifest_path.read_text())
    manifest.update(tree_clean_at_start=clean, load_average_start=[round(v, 1) for v in load_start],
                    load_average_end=[round(v, 1) for v in os.getloadavg()], processes=WORKERS,
                    pool_tool={"path": "bench/tools/pool.py", "sha256": C.sha256(C.BENCH / "tools" / "pool.py"), "version": pool.VERSION},
                    e18_items={"path": "experiments/results/E18_gap_diagnosis/items.csv", "sha256": C.sha256(E18_RESULTS / "items.csv")},
                    search={"path": "experiments/E22_split/splits.py", "sha256": C.sha256(HERE / "splits.py")},
                    cache=str(cache.relative_to(C.REPO)),
                    note="every finished front is kept in the cache, so runtime_s is that of the last pass")
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    write_tables()
    print(f"[{'PASS' if passed else 'FAIL'}] {NAME}: {result.explanation}")
    for name, found in (("problems", problems), ("exact and certificate disagree", guard), ("rejected", rejected), ("unsound", unsound),
                        ("checkers disagree", disagree), ("failed instances", failed)):
        if found:
            print(f"  {name}: {len(found)}; first: {found[0]}")
    return 0 if passed else 1


# --- the tables (markdown), from summary.json -----------------------------------------------------------


def pct(s: dict) -> str:
    return f"{s['count']} of {s['of']}" + (f" ({100 * s['share']:.0f}%)" if s["of"] else "")


def write_tables() -> None:
    m = json.loads((C.RESULTS / NAME / "summary.json").read_text())["metrics"]
    it, tr, fr, mut, fx = m["items"], m["trees"], m["fronts"], m["mutants"], m["fixed_case"]
    out = ["# E22, case splits on the landings: tables", "", "Written by `run.py` from `summary.json`; shares with 95% Wilson intervals are there.", "",
           "## A. The gaps of E18's class c", "",
           f"{it['e18_class_c_gaps']} gaps on {it['fronts']} fronts ({it['resolved_fronts']} resolved).", "",
           "| State today | Gaps |", "|---|---|"]
    out += [f"| {k} | {v} |" for k, v in sorted(it["states"].items())]
    out += ["", f"Searched: {it['searched']}. Closed by a tree that zeno accepts: {pct(it['closed_by_a_tree'])}.", "",
            "| Group | Closed by a tree |", "|---|---|"]
    for title in ("by_family", "by_r", "by_n", "by_p"):
        out += [f"| {k} | {pct(v)} |" for k, v in it[title].items()]
    out += ["", "| Against E18's splits with prices | Closed by a tree |", "|---|---|"]
    out += [f"| {k.replace('_', ' ')} | {pct(v)} |" for k, v in it["against_e18"].items()]
    out += ["", "| Why no tree | Gaps |", "|---|---|"]
    out += [f"| {k} | {v} |" for k, v in sorted(it["not_closed_why"].items(), key=lambda kv: -kv[1])]
    out += ["", "## The trees", "",
            f"{tr['count']} trees. Leaves: median {tr['leaves'].get('median')}, 90% quantile {tr['leaves'].get('p90')}, most {tr['leaves'].get('max')}. "
            f"Tokens in the certificate: median {tr['tokens'].get('median')}, most {tr['tokens'].get('max')}. Linear programs per gap searched: "
            f"median {tr['programs_per_gap'].get('median')}, most {tr['programs_per_gap'].get('max')}; seconds per gap: median "
            f"{tr['seconds_per_gap'].get('median')}, 90% quantile {tr['seconds_per_gap'].get('p90')}, most {tr['seconds_per_gap'].get('max')}.", "",
            "| Longest chain of branches | Trees |", "|---|---|"]
    out += [f"| {k} | {v} |" for k, v in sorted(tr["depth"].items(), key=lambda kv: int(kv[0]))]
    out += ["", "| Cities split on | Trees |", "|---|---|"]
    out += [f"| {k} | {v} |" for k, v in sorted(tr["cities_split"].items(), key=lambda kv: int(kv[0]))]
    out += ["", "| Largest denominator of a leaf | Trees |", "|---|---|"]
    out += [f"| {k} | {v} |" for k, v in sorted(tr["denominator"].items(), key=lambda kv: int(kv[0]))]
    c = fr["certificates"]
    out += ["", "## The fronts", "",
            f"{fr['searched']} fronts with a gap searched; exact before: {fr['exact_before']}; exact with the trees: {pct(fr['exact_with_the_trees'])}.", "",
            "| Family | Exact with the trees |", "|---|---|"]
    out += [f"| `{k}` | {pct(v)} |" for k, v in fr["by_family"].items()]
    out += ["", f"Certificates written: {c['written']}, {c['with_the_kind']} with the kind `split` ({c['with_the_kind_and_a_central_block']} of them "
                f"list central flights); accepted by both checkers: {c['accepted_by_both']}. Bytes of a certificate with the kind: median "
                f"{c['bytes'].get('median')}, most {c['bytes'].get('max')}.", "",
            "## B. Mutants", "", f"{mut['bases']} certificates that use the kind `split`, {mut['generated']} mutants, {mut['must_reject']} that must be "
                                 "rejected.", "",
            "| Mutation | Mutants | Must be rejected | Rejected by `zeno check` | Rejected by Lean `zeno-check` |", "|---|---|---|---|---|"]
    out += [f"| {name} | {x.get('mutants', 0)} | {x.get('must_reject', 0)} | {x.get('cpp_rejected', 0)} | {x.get('lean_rejected', 0)} |"
            for name, x in mut["by_mutation"].items()]
    out += ["", f"Accepted although they must be rejected: {len(mut['unsound_acceptances'])}. Mutants on which the two checkers disagree: "
                f"{len(mut['checkers_disagree'])}.", "",
            "## C. The fixed case", "", f"`{fx['name']}`: {fx['trees']} trees.", "",
            "| | Points | Gaps certified | Front exact | Kinds of the gaps |", "|---|---|---|---|---|"]
    for arm in ("without", "with"):
        a = fx[arm]
        out.append(f"| {arm} the trees | {a['points']} | {a['certified_gaps']} of {a['gaps']} | {'yes' if a['exact'] else 'no'} | "
                   + ", ".join(f"{v} {k}" for k, v in sorted(a["kinds"].items())) + " |")
    out += ["", f"The trees have {fx['with']['cases']} cases in all, and at most {fx['with']['deepest']} branches on a chain. Certificate: "
                f"{fx.get('cert_bytes')} bytes; `zeno check` {'accepts' if fx.get('cpp') else 'rejects'} it in {fx.get('cpp_seconds')} s, Lean "
                f"`zeno-check` {'accepts' if fx.get('lean') else 'rejects'} it in {fx.get('lean_seconds')} s.", ""]
    (C.RESULTS / NAME / "tables.md").write_text("\n".join(out))


if __name__ == "__main__":
    sys.exit(main())
