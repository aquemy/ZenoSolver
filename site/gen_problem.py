#!/usr/bin/env python3
"""Generate the data of the Problem page from zeno.

    python3 site/gen_problem.py [--zeno build/release/zeno]

Runs `zeno generate` and `zeno --plans` on the example instance (`site/problem/example.dat`,
n = 3, t = 3, p = 2) and writes

* `site/problem/plans.json`: the instance (durations, costs), its Pareto front, and for every
  front point the plan zeno prints (one route per plane, legs `from->to[depart,arrive]pK`), with
  its landings and its hand-offs (a passenger who changes planes);
* `site/_problem-example.md`: the instance and its front as Markdown tables, included by
  `problem.qmd`, so the page states the numbers without JavaScript;
* `site/problem/demos.json`: the instances of the home page's selector, one per shape of front
  (linear, convex, concave, mixed), each with its front and a plan per front point, checked the same
  way: small instances of ZenoBench v1, whose fronts must be the suite's.

Nothing is typed: every number comes from zeno. Each plan is checked against the instance: legs
chain in time, last the duration of their flight, carry each passenger from C_I to C_G at most one
at a time, and give back the cost (landing costs summed) and makespan (last arrival) of its front
point.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

SITE = Path(__file__).resolve().parent
ROOT = SITE.parent
DATA = "site/problem/example.dat"
N, T, P = 3, 3, 2
OUT = SITE / "problem" / "plans.json"
PARTIAL = SITE / "_problem-example.md"

LEG = re.compile(r"(CI|CG|c\d+)->(CI|CG|c\d+)\[(\d+),(\d+)\](?:p(\d+))?$")
HEAD = re.compile(r"# cost (\d+), makespan (\d+)$")


def zeno(binary: str, *args: str) -> str:
    return subprocess.run([binary, *args], cwd=ROOT, capture_output=True, text=True, check=True).stdout


def instance(binary: str, n: int = N, t: int = T, p: int = P, data: str = DATA) -> dict:
    """Durations and costs, as `zeno generate` writes them: durations then costs (2 lines), or
    C_I-side durations, C_G-side durations, costs (3 lines), then optionally a central block."""
    lines = [l.split() for l in zeno(binary, "generate", "-n", str(n), "-t", str(t), "-p", str(p),
                                     "-d", data).splitlines() if l.strip()]
    cut = next((i for i, l in enumerate(lines) if l == ["central"]), len(lines))
    rows = [[int(x) for x in l] for l in lines[:cut]]
    d, dbar, c = (rows[0], rows[0], rows[1]) if len(rows) == 2 else rows[:3]
    central = [[int(x) for x in l] for l in lines[cut + 1:]] if cut < len(lines) else None
    return {"n": n, "t": t, "p": p, "d": d, "dbar": dbar, "c": c, "central": central}


def duration(inst: dict, a: str, b: str) -> int:
    hub = {"CI": inst["d"], "CG": inst["dbar"]}
    if a in hub:
        return hub[a][int(b[1:]) - 1]
    if b in hub:
        return hub[b][int(a[1:]) - 1]
    i, j = int(a[1:]) - 1, int(b[1:]) - 1
    if inst["central"]:
        return inst["central"][i][j]
    m = lambda k: max(inst["d"][k], inst["dbar"][k])  # noqa: E731, zeno's default central table
    return m(i) + m(j) + 100


def parse_plans(text: str) -> tuple[list[list[int]], list[dict]]:
    front, plans = [], []
    for line in text.splitlines():
        parts = line.split()
        if not parts:
            continue
        if len(parts) == 2 and all(p.isdigit() for p in parts) and not plans:
            front.append([int(parts[0]), int(parts[1])])
        elif m := HEAD.match(line):
            plans.append({"cost": int(m[1]), "makespan": int(m[2]), "planes": []})
        elif line.startswith("plane "):
            k, legs = line.split(":", 1)
            assert int(k.split()[1]) == len(plans[-1]["planes"]) + 1, line
            route = []
            for tok in legs.split():
                m = LEG.match(tok)
                assert m, f"unparsed leg {tok!r}"
                route.append({"from": m[1], "to": m[2], "dep": int(m[3]), "arr": int(m[4]),
                              "pax": int(m[5]) if m[5] else None})
            plans[-1]["planes"].append(route)
    return front, plans


def check_and_annotate(inst: dict, plan: dict) -> None:
    """Check the plan against the instance and add its landings and hand-offs."""
    cost, last, journeys = 0, 0, {}
    plan["landings"] = []
    for k, route in enumerate(plan["planes"], 1):
        at, free = "CI", 0
        for leg in route:
            assert leg["from"] == at and leg["dep"] >= free, (k, leg)
            assert leg["arr"] - leg["dep"] == duration(inst, leg["from"], leg["to"]), (k, leg)
            at, free = leg["to"], leg["arr"]
            if at.startswith("c"):
                cost += inst["c"][int(at[1:]) - 1]
                plan["landings"].append({"plane": k, "city": at, "time": leg["arr"],
                                         "cost": inst["c"][int(at[1:]) - 1]})
            if leg["pax"]:
                journeys.setdefault(leg["pax"], []).append({**leg, "plane": k})
        assert at == "CG", f"plane {k} ends in {at}"
        last = max(last, free)
    assert cost == plan["cost"] and last == plan["makespan"], (cost, last, plan["cost"], plan["makespan"])
    assert sorted(journeys) == list(range(1, inst["t"] + 1)), sorted(journeys)
    plan["handoffs"] = []
    for pax, legs in sorted(journeys.items()):
        legs.sort(key=lambda l: l["dep"])
        assert legs[0]["from"] == "CI" and legs[-1]["to"] == "CG", (pax, legs)
        for a, b in zip(legs, legs[1:]):
            assert a["to"] == b["from"] and b["dep"] >= a["arr"], (pax, a, b)
            if a["plane"] != b["plane"]:
                plan["handoffs"].append({"pax": pax, "city": a["to"], "from": a["plane"], "to": b["plane"],
                                         "drop": a["arr"], "pick": b["dep"]})
    plan["landings"].sort(key=lambda l: (l["time"], l["plane"]))


def partial(inst: dict, front: list[list[int]]) -> str:
    cities = " | ".join(f"city {i}" for i in range(1, inst["n"] + 1))
    sep = "|".join(["---"] * (inst["n"] + 1))
    rows = [f"| | {cities} |", f"|{sep}|",
            "| flight to or from a hub, $d_i$ | " + " | ".join(map(str, inst["d"])) + " |",
            "| landing cost, $c_i$ | " + " | ".join(map(str, inst["c"])) + " |"]
    if inst["dbar"] != inst["d"]:
        rows.insert(3, "| flight to $C_G$, $\\bar d_i$ | " + " | ".join(map(str, inst["dbar"])) + " |")
    pts = ", ".join(f"({c}, {m})" for c, m in front)
    return ("<!-- Generated by site/gen_problem.py from zeno; do not edit. -->\n\n"
            + "\n".join(rows) + "\n\n: The example instance, as `zeno generate` reads it from "
            f"`{DATA}`: $n = {inst['n']}$ central cities, $t = {inst['t']}$ passengers, "
            f"$p = {inst['p']}$ planes. {{#tbl-example}}\n\n"
            f"<p class=\"zs-front-static\">Front, as (cost, makespan): {pts}.</p>\n")


DEMOS = SITE / "problem" / "demos.json"
SUITE_DATA = SITE / "suite" / "v1" / "data"

# The selector of the home page: one front per shape class of the suite's descriptors, each a small
# instance of ZenoBench v1 read from the suite's data.
SHAPE_DEMOS = [
    ("linear", "Linear front", "asymmetric-off-centre-line.S.d1.c10-0227",
     "Every point lies on the straight line from the cheapest plan to the fastest: each unit of makespan saved costs the same."),
    ("convex", "Convex front", "asymmetric-beyond-goal.S.d1.c1k-0297",
     "Each unit of makespan saved costs more than the one before: every point is the best plan for some weighting of cost and makespan."),
    ("concave", "Concave front", "asymmetric-beyond-goal.S.d2.c1k-0032",
     "Only the two ends are the best plan for some weighting of cost and makespan: a weighted sum misses every point in between."),
    ("mixed", "Mixed front", "asymmetric-off-centre-line.S.d2.c10-0196",
     "Some points between the ends are the best plan for some weighting of cost and makespan, others are not."),
]


def demos(binary: str, example: dict) -> list[dict]:
    """The demos of the home page's selector, each with its front and one checked plan per point."""
    import tempfile
    sys.path.insert(0, str(SITE))
    from gen_suite import dat_text
    index = json.loads((SUITE_DATA / "index.json").read_text())["data"]
    out = []
    for key, label, iid, text in SHAPE_DEMOS:
        i = index["id"].index(iid)
        assert index["shape"][i] == key, f"{iid} has the shape {index['shape'][i]}, not {key}"
        x = json.loads((SUITE_DATA / "strata" / f"{index['stratum'][i]}.json").read_text())[iid]
        central = x.get("central_full") or x["central"]
        n, tt, pp = index["n"][i], index["t"][i], index["p"][i]
        with tempfile.NamedTemporaryFile("w", suffix=".dat", delete=False) as f:
            f.write(dat_text(x["d"], x["db"], x["c"], central))
        inst = instance(binary, n, tt, pp, f.name)
        front, plans = parse_plans(zeno(binary, "-n", str(n), "-t", str(tt), "-p", str(pp), "-d", f.name, "--plans"))
        Path(f.name).unlink()
        suite_front = [list(q) for q in zip(x["front"][::2], x["front"][1::2])]
        assert sorted(front) == sorted(suite_front), f"{iid}: zeno's front is not the suite's"
        assert [[q["cost"], q["makespan"]] for q in plans] == front, f"{iid}: one plan per front point"
        for plan in plans:
            check_and_annotate(inst, plan)
        out.append({"key": key, "label": label, "text": text, "id": iid, "default": key == "mixed",
                    "featured": front[len(front) // 2][0], "data": {"instance": inst, "front": front, "plans": plans}})
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--zeno", default=str(ROOT / "build/release/zeno"))
    opt = ap.parse_args()
    inst = instance(opt.zeno)
    args = ["-n", str(N), "-t", str(T), "-p", str(P), "-d", DATA, "--plans"]
    front, plans = parse_plans(zeno(opt.zeno, *args))
    assert [[p["cost"], p["makespan"]] for p in plans] == front, "one plan per front point"
    for plan in plans:
        check_and_annotate(inst, plan)
    data = {"generator": "site/gen_problem.py",
            "command": "build/release/zeno " + " ".join(args),
            "instance": inst, "front": front, "plans": plans}
    OUT.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    PARTIAL.write_text(partial(inst, front))
    ds = demos(opt.zeno, data)
    DEMOS.write_text(json.dumps({"generator": "site/gen_problem.py", "demos": ds}, separators=(",", ":")) + "\n")
    print(f"{DEMOS.relative_to(ROOT)}: " + ", ".join(f"{d['key']} ({len(d['data']['plans'])} plans)" for d in ds))
    print(f"{OUT.relative_to(ROOT)}: {len(plans)} plans, "
          f"{sum(len(p['handoffs']) for p in plans)} hand-offs; {PARTIAL.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
