"""E16, one plane: the share of one-plane fronts that zeno certifies, before and after Corollary 5.18.

With one plane, under the hub triangles through C_I (H), the front of all plans is the front of the
odd multisets of 2t - 1 landings (Corollary 5.18), whatever the durations to C_G. E15 measured that
zeno's points were that front on every one-plane instance, but that it certified only 57% and 58% of
the crossed ones, because its default command bracketed the front. zeno now takes the corollary's
route for one plane under (H): it reports that front, and writes a certificate of the kind `odd`
under the assumption `H`, which `zeno check` and the Lean `zeno-check` verify (Theorem 8.11).

E16 runs E15's one-plane cells again, with E15's own code (its families, seeds, limits and
`run_instance`, imported; E15's committed results are not touched):

* *before*: the same binary with `--switches one-plane=off`, which runs the bracket as before;
* *after*: the default command.

Then, on the certificates of the default command:

* mutants, as in E8 (its mutations, imported) and four more for the new kind: the token `H`
  dropped, another token in its place, two planes, the fastest bound weakened to `relaxed`;
* the truth on a sample: E15's flow model check (`truth_instance`, CP-SAT, central flights
  included) on its one-plane cells.

Pass: in the *after* arm every instance is reported exact with a certificate that both checkers
accept, whose kinds are all `odd` and whose assumptions are `H` alone; its front is the front of the
*before* arm and of `zeno --no-handover`; no checker accepts a mutant that must be rejected; the flow
model contradicts no certified gap or fastest point, and finds no model unresolved to be counted as
agreement. The shares themselves are measurements.

`ZS_EXPERIMENT_WORKERS` sets the processes (3 by default: the machine is shared). `ZS_E15_INSTANCES`
and `ZS_E15_NS` cap the instances per cell and restrict n, as for E15 (a quick run).
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import random
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
os.environ.setdefault("ZS_EXPERIMENT_WORKERS", "3")
import common as C  # noqa: E402


def load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


E15 = load("e15_run", C.EXPERIMENTS / "E15_coverage" / "run.py")  # the cells, the draws, run_instance, truth_instance
E8 = load("e8_run", C.EXPERIMENTS / "E8_certificates" / "run.py")  # the certificate reader and the mutations
pool = E15.pool

NAME, CLAIM, SEED = "E16_one_plane", "exp-e16-one-plane", 0
WORK = C.REPO / "build" / "experiments" / NAME
WORKERS = int(os.environ["ZS_EXPERIMENT_WORKERS"])
ZENO = C.ZENO  # the binary; C.ZENO is replaced by a wrapper in the workers of the `before` arm

FAMILIES = tuple(f for f, v in E15.FAMILIES.items() if v[0] != "symmetric")  # symmetric instances go to solveFront
CELLS = [(n, p, t) for (n, p, t) in E15.CELLS if p == 1 and n in E15.ONLY_NS]
ARMS = ("before", "after")
MUTANT_BASES_PER_CELL = 5  # crossed families: the first draws of every cell
TRUTH_PER_CELL = 15  # as E15: FLOW_UNCERTIFIED + FLOW_CERTIFIED
E15_SUMMARY = C.RESULTS / "E15_coverage" / "summary.json"


def bracket_wrapper() -> Path:
    """zeno with the one-plane route off: the bracket, as before the change."""
    path = WORK / "zeno-bracket"
    text = (f'#!/bin/sh\ncase "$1" in generate|check|pddl) exec "{ZENO}" "$@";; '
            f'*) exec "{ZENO}" "$@" --switches one-plane=off;; esac\n')
    if not path.exists() or path.read_text() != text:
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_suffix(f".{os.getpid()}")
        tmp.write_text(text)
        tmp.chmod(0o755)
        tmp.replace(path)
    return path


def cache_dir() -> Path:
    design = json.dumps([CELLS, FAMILIES, {k: list(v) for k, v in E15.FAMILIES.items()}, E15.REFINE_SECONDS, E15.ZENO_TIMEOUT,
                         E15.CHECK_TIMEOUT, E15.CAP, MUTANT_BASES_PER_CELL, TRUTH_PER_CELL], sort_keys=True)
    key = hashlib.sha256("/".join([C.sha256(ZENO), C.sha256(C.LEAN_CHECK), design]).encode())
    return WORK / key.hexdigest()[:16]


def run_cell(task) -> list[dict]:
    """One cell in one arm, by E15's run_instance."""
    arm, family, n, t, count, keep = task
    C.ZENO = bracket_wrapper() if arm == "before" else ZENO
    return E15.run_cell((family, n, 1, t, count, keep))


def sweep(cache: Path) -> dict:
    tasks, done = [], {}
    for arm in ARMS:
        for family in FAMILIES:
            for n, _, t in CELLS:
                path = cache / arm / family / f"n{n}t{t}.json"
                if path.exists():
                    done[(arm, family, n, t)] = json.loads(path.read_text())
                else:
                    keep = arm == "after" and family in E15.CROSSED and n in E15.FLOW_NS and (1, t) in E15.FLOW_PT[family]
                    tasks.append((arm, family, n, t, E15.planned(family, n), keep))
    print(f"sweep: {len(done)} cells from the cache, {len(tasks)} to run on {WORKERS} processes", flush=True)
    started = time.time()
    with ProcessPoolExecutor(max_workers=WORKERS) as ex:
        futures = {ex.submit(run_cell, task): task for task in tasks}
        for count, f in enumerate(as_completed(futures), 1):
            task = futures[f]
            rows = f.result()
            path = cache / task[0] / task[1] / f"n{task[2]}t{task[3]}.json"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(json.dumps(rows))
            done[task[:4]] = rows
            if count % 20 == 0 or count == len(tasks):
                print(f"  {count} / {len(tasks)} cells, {time.time() - started:.0f} s", flush=True)
    return done


# --- mutants of the one-plane certificates -------------------------------------------------------


def drop_h(cert, rng):
    have = cert.assumptions()
    if "H" not in have:
        return None
    m = cert.copy()
    m.lines[m.index("assume")] = " ".join(["assume", *[a for a in have if a != "H"]])
    return m, True


def other_token(cert, rng):
    if "H" not in cert.assumptions():
        return None
    m = cert.copy()
    m.lines[m.index("assume")] = "assume " + rng.choice(["T", "A1-NS"])
    return m, True


def two_planes(cert, rng):
    """The header says two planes (and at least two passengers); the bound is not one of two planes."""
    n, t, p = map(int, cert.lines[cert.index("instance")].split()[1:])
    if p != 1:
        return None
    m = cert.copy()
    m.lines[m.index("instance")] = f"instance {n} {max(t, 2)} 2"
    return m, True


def fastest_relaxed(cert, rng):
    i = cert.index("fastest")
    if cert.lines[i].split()[1] != "odd":
        return None
    m = cert.copy()
    m.lines[i] = "fastest relaxed"
    return m, False  # lemma R may or may not rule out faster plans: either verdict is allowed


MUTATIONS = {**{k: v for k, v in E8.MUTATIONS.items() if k != "drop-assumption"},
             "drop-H": drop_h, "other-token": other_token, "two-planes": two_planes, "fastest-relaxed": fastest_relaxed}


def certificate_of(job) -> dict:
    """The certificate of the default command for one drawn instance, with both verdicts."""
    family, n, t, index = job
    inst = pool.draw_one(E15.cell_spec(family, n, 1, t), index, str(E15.zeno_wrapper()), E15.DRAW_TIMEOUT).instance
    with tempfile.TemporaryDirectory() as tmp:
        data, cert = Path(tmp) / "instance.dat", Path(tmp) / "front.cert"
        data.write_text(inst.data_file())
        r = subprocess.run([str(ZENO), *pool.zeno_args(inst, str(data)), "--threads", "1", "--certificate", str(cert)],
                           capture_output=True, text=True, timeout=E15.ZENO_TIMEOUT)
        if r.returncode != 0 or not cert.exists():
            return {"origin": f"{family}/n{n}t{t}/{index}", "text": None}
        return {"origin": f"{family}/n{n}t{t}/{index}", "text": cert.read_text(), **E8.verdicts(cert)}


def mutate(job):
    origin, text, mutation, seed = job
    made = MUTATIONS[mutation](E8.Cert(text), random.Random(seed))
    if made is None:
        return origin, mutation, None, None
    mutant, must_reject = made
    return origin, mutation, must_reject, E8.check_text(mutant.text())


# --- measures --------------------------------------------------------------------------------------


def arm_measures(rows: list[dict]) -> dict:
    ok = [r for r in rows if r["status"] == "ok"]
    seconds = sorted(r["seconds"] for r in ok)
    return {"instances": len(rows), "failed": len(rows) - len(ok),
            "exact": E15.share(sum(bool(r.get("exact")) for r in ok), len(rows)),
            "zeno_reports_exact": sum(bool(r["zeno_exact"]) for r in ok),
            "certificates": sum(bool(r["certificate"]) for r in ok),
            "cpp_check": dict(Counter(r["cpp_check"] for r in ok if r["certificate"])),
            "lean_check": dict(Counter(r["lean_check"] for r in ok if r["certificate"])),
            "gap_kinds": dict(sum((Counter(r["kinds"]) for r in ok), Counter())),
            "uncertified_gap_kinds": dict(sum((Counter(r["open_kinds"]) for r in ok), Counter())),
            "fastest_kinds": dict(Counter(r["fastest_kind"] for r in ok)),
            "assume": dict(Counter(" ".join(r["assume"]) or "(none)" for r in ok if r["certificate"])),
            "crossed_instances": sum(r["crossed_pairs"] > 0 for r in ok),
            "single_point_fronts": sum(r["points"] == 1 for r in ok),
            "seconds": {"median": round(statistics.median(seconds), 4) if seconds else None,
                        "p90": round(seconds[min(len(seconds) - 1, int(0.9 * len(seconds)))], 4) if seconds else None,
                        "max": round(seconds[-1], 4) if seconds else None, "total": round(sum(seconds), 1)}}


def by(rows_of: dict, family: str, key: str) -> dict:
    """The exact share of both arms by a parameter (n or t) of the cells of one family."""
    out = {}
    for value in sorted({k[2 if key == "n" else 3] for k in rows_of if k[1] == family}):
        out[str(value)] = {arm: E15.share(sum(bool(r.get("exact")) for k, rows in rows_of.items() for r in rows
                                              if k[0] == arm and k[1] == family and k[2 if key == "n" else 3] == value),
                                          sum(len(rows) for k, rows in rows_of.items()
                                              if k[0] == arm and k[1] == family and k[2 if key == "n" else 3] == value))
                           for arm in ARMS}
    return out


def main() -> int:
    C.require_zeno()
    C.require_lean()
    cache = cache_dir()
    rows_of = sweep(cache)

    # 1. The two arms, family by family.
    families, problems = {}, []
    for family in FAMILIES:
        arms = {arm: [r for (a, f, _, _), rows in sorted(rows_of.items()) if a == arm and f == family for r in rows] for arm in ARMS}
        families[family] = {"role": E15.FAMILIES[family][0], **{arm: arm_measures(arms[arm]) for arm in ARMS},
                            "by_n": by(rows_of, family, "n"), "by_t": by(rows_of, family, "t")}
        before = {(r["n"], r["t"], r["index"]): r for r in arms["before"]}
        for r in arms["after"]:
            where = f"{family} n={r['n']} t={r['t']} draw {r['index']}"
            if r["status"] != "ok":
                problems.append(f"{where}: {r.get('error', r['status'])}")
                continue
            b = before.get((r["n"], r["t"], r["index"]))
            if b is None or b["status"] != "ok":
                problems.append(f"{where}: no result in the before arm")
            elif b["sha"] != r["sha"] or (b["points"], b["fastest"]) != (r["points"], r["fastest"]) or not b["one_plane_equal"]:
                problems.append(f"{where}: the two arms differ (instance, number of points, fastest point or front)")
            if not (r["zeno_exact"] and r["certificate"] and r.get("exact")):
                problems.append(f"{where}: not exact (zeno {r['zeno_exact']}, certificate {r['certificate']}, "
                                f"zeno check {r.get('cpp_check')}, Lean {r.get('lean_check')})")
            elif r["assume"] != ["H"] or set(r["kinds"]) - {"odd"} or r["fastest_kind"] != "odd" or r["open_kinds"]:
                problems.append(f"{where}: the certificate is not a one-plane certificate ({r['assume']}, {r['kinds']}, {r['fastest_kind']})")
            if not (r["one_plane_equal"] and r["one_plane_theorem"]):
                problems.append(f"{where}: the front is not that of zeno --no-handover under (H)")
        for r in arms["before"]:
            if r["status"] == "ok" and r["certificate"] and "rejected" in (r["cpp_check"], r["lean_check"]):
                problems.append(f"{family} n={r['n']} t={r['t']} draw {r['index']}: a checker rejects the bracket's certificate")

    # 2. E15's committed measure of the same cells (crossed families, p = 1): the before arm should repeat it.
    e15 = {}
    if E15_SUMMARY.exists() and E15.CAP is None and E15.ONLY_NS == E15.NS:
        margins = json.loads(E15_SUMMARY.read_text())["metrics"]["margins"]
        for family in E15.CROSSED:
            was = margins[family]["p"]["1"]["exact"]
            e15[family] = {"e15_exact": was["count"], "e15_of": was["of"], "before_exact": families[family]["before"]["exact"]["count"],
                           "same": was["count"] == families[family]["before"]["exact"]["count"]}

    # 3. Mutants of the certificates of the default command.
    bases_jobs = [(family, n, t, index) for family in E15.CROSSED for n, _, t in CELLS
                  for index in range(min(MUTANT_BASES_PER_CELL, E15.planned(family, n)))]
    made = C.pmap(certificate_of, bases_jobs, WORKERS)
    bases = [(b["origin"], b["text"]) for b in made if b["text"] is not None and b["cpp"] and b["lean"]]
    corpus = sorted((C.REPO / "lean" / "test" / "certificates" / "accepted").glob("v2-odd-*.cert"))
    bases += [(f"corpus:{f.name}", f.read_text()) for f in corpus]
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
    bases_bad = [b["origin"] for b in made if b["text"] is None or not (b["cpp"] and b["lean"])]

    # 4. The truth on a sample: E15's flow model, on its one-plane cells.
    jobs = []
    for (arm, family, n, t), rows in sorted(rows_of.items()):
        if arm == "after" and family in E15.CROSSED and n in E15.FLOW_NS and (1, t) in E15.FLOW_PT[family]:
            jobs += [dict(r, group="exact") for r in rows if r["status"] == "ok" and "front" in r][:TRUTH_PER_CELL]
    truth = E15.cached_map(cache, "truth", E15.truth_instance, jobs)
    items = [i for r in truth if r["status"] == "ok" for i in r["items"]]
    sides = Counter(i["side"] for i in items)
    contradictions = [{k: r[k] for k in ("family", "n", "p", "t", "index")} | {"what": c}
                      for r in truth if r["status"] == "ok" for c in r["contradictions"]]
    truth_failed = [{k: r[k] for k in ("family", "n", "p", "t", "index", "error")} for r in truth if r["status"] != "ok"]

    passed = not problems and not unsound and not bases_bad and not contradictions and not truth_failed and set(sides) <= {"bound"}

    fig, ax = C.new_axes(figsize=(7.6, 4.2))
    names = list(FAMILIES)
    width = 0.36
    for k, arm in enumerate(ARMS):
        shares = [100 * families[f][arm]["exact"]["share"] for f in names]
        bars = ax.bar([i + (k - 0.5) * width for i in range(len(names))], shares, width, color=C.PALETTE[k],
                      label="bracket (switch one-plane off)" if arm == "before" else "default command (Corollary 5.18)")
        for bar, f in zip(bars, names):
            ax.text(bar.get_x() + bar.get_width() / 2, bar.get_height() + 1.5, f"{families[f][arm]['exact']['count']}", ha="center",
                    fontsize=8, color=C.MUTED)
    ax.set_xticks(range(len(names)), [f"{f}\n({families[f]['role']})" for f in names], fontsize=8)
    ax.set_ylabel("one-plane fronts certified exact (%)")
    ax.set_ylim(0, 115)
    ax.set_title(f"One plane: {sum(families[f]['after']['instances'] for f in names)} instances of E15's cells with p = 1")
    ax.grid(axis="x", visible=False)
    ax.legend(loc="lower right", fontsize=8)
    C.verdict_badge(ax, passed, f"{len(problems)} problems, {len(unsound)} unsound acceptances", loc=(0.01, 0.93), ha="left")
    figures = C.save_figure(fig, NAME, "one_plane_certified")

    total = {arm: E15.share(sum(families[f][arm]["exact"]["count"] for f in E15.CROSSED),
                            sum(families[f][arm]["instances"] for f in E15.CROSSED)) for arm in ARMS}
    result = C.Result(
        name=NAME, claim=CLAIM, seed=SEED, passed=passed,
        criterion="with the default command, every one-plane instance of E15's non-symmetric cells is reported exact with a "
                  "certificate of the kind odd under H that zeno check and the Lean zeno-check accept, and its front is that of "
                  "the bracket and of zeno --no-handover; no checker accepts a mutant that must be rejected; the flow model "
                  "contradicts nothing on the sample",
        metrics={"families": families, "crossed_total": total, "e15_committed": e15, "problems": len(problems),
                 "problem_examples": problems[:20],
                 "mutants": {"bases": len(bases), "bases_from_corpus": len(corpus), "bases_not_accepted": bases_bad,
                             "by_mutation": {m: dict(table[m]) for m in MUTATIONS},
                             "generated": sum(t["mutants"] for t in table.values()),
                             "must_reject": sum(t["must_reject"] for t in table.values()),
                             "unsound_acceptances": len(unsound), "unsound_examples": unsound[:10],
                             "checker_disagreements": len(disagree),
                             "disagreements_by_mutation": dict(Counter(d["mutation"] for d in disagree)),
                             "disagreement_examples": disagree[:5]},
                 "truth": {"instances": len(truth), "failed": truth_failed, "items": len(items), "sides": dict(sides),
                           "gaps": sum(i["item"] != "fastest" for i in items), "fastest_points": sum(i["item"] == "fastest" for i in items),
                           "contradictions": contradictions,
                           "by_cell": dict(Counter(f"{r['family']} n={r['n']} t={r['t']}" for r in truth))}},
        sizes={"cells": f"E15's cells with p = 1: n in {sorted({n for n, _, _ in CELLS})}, t in {sorted({t for _, _, t in CELLS})}; "
                        f"{len(CELLS)} cells per family",
               "families": {f: {"role": E15.FAMILIES[f][0], "instances_per_cell": E15.planned(f)} for f in FAMILIES},
               "draws": "E15's: bench/tools/pool.py draw_one, spec seed 10000 n + 100 p + t, draws 0..N-1",
               "limits": {"refine_seconds": E15.REFINE_SECONDS, "threads": 1, "zeno_timeout_s": E15.ZENO_TIMEOUT,
                          "checker_timeout_s": E15.CHECK_TIMEOUT, "processes": WORKERS},
               "mutants": f"the first {MUTANT_BASES_PER_CELL} draws of every cell of the crossed families and the corpus's "
                          f"v2-odd certificates; {len(MUTATIONS)} mutation kinds each, where applicable",
               "truth": f"E15's flow cells with p = 1 (n in {list(E15.FLOW_NS)}; "
                        f"{ {f: [pt for pt in E15.FLOW_PT[f] if pt[0] == 1] for f in E15.CROSSED} }), the first {TRUTH_PER_CELL} "
                        f"draws of each; CP-SAT, one thread, {E15.FLOW_SECONDS} s per model",
               "overrides": {"ZS_E15_INSTANCES": E15.CAP, "ZS_E15_NS": os.environ.get("ZS_E15_NS")}},
        tests=["thm-checker-v2-one-plane", "cor-one-plane-front", "thm-verified-solver-nh"],
        hypothesis="Corollary 5.18 and Theorem 8.11: with one plane, under the hub triangles through C_I, the front of all plans "
                   "is the front of the odd multisets of 2t - 1 landings, and a certificate of the kind odd states it.",
        explanation=f"Crossed families, one plane: {total['before']['count']} of {total['before']['of']} fronts certified by the "
                    f"bracket, {total['after']['count']} of {total['after']['of']} by the default command. "
                    f"{sum(t['mutants'] for t in table.values())} mutants of {len(bases)} certificates, "
                    f"{sum(t['must_reject'] for t in table.values())} that must be rejected, {len(unsound)} accepted. Flow model: "
                    f"{len(items)} gaps and fastest points of {len(truth)} instances, {len(contradictions)} contradictions.",
        figures=figures, binaries=[ZENO, C.LEAN_CHECK],
    )
    result.write()
    return C.announce(result)


if __name__ == "__main__":
    sys.exit(main())
