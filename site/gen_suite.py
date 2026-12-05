#!/usr/bin/env python3
"""Build the data of the benchmark suite's explorer (site/suite/v1/), from the suite's release.

    python3 site/gen_suite.py --suite SUITE [--zeno build/release/zeno]

SUITE is the suite's folder, with
* `v1/`, the built release: index.tsv, descriptors.tsv, extra.tsv, describe/ID.json,
  instances/STRATUM/ID.dat and .coords, nh/ID.front, limits.json, build.json and records.json (their
  `second_pass`: the open part described again by a later solver before the release), MANIFEST.sha256;
* `selection/`, the frozen list (frozen.tsv) and the selection report (selection.md);
* `pool/`, the candidate pool: index.tsv and extra.tsv, read only for counts, and waiting/README.md,
  the record of the Lean check of the one pool instance where waiting matters.

Writes site/suite/v1/data/:
* index.json: one column per field and instance, the grid's candidate counts, the trap pairs, and
  `meta`, every number that the explorer's text states;
* strata/STRATUM.json: each instance's flight times, costs, map and fronts, loaded on demand;
* examples.json: the four examples of the Difficulties view, from site/suite/v1/examples-source.json;
and the partials site/suite/v1/_revision.md (the revision line), site/suite/v1/_open.md (what the
revisions did to the open part) and site/suite/_versions.md (the table of versions).

It stops, writing nothing, unless
* every file of v1/MANIFEST.sha256 has its sha256, and frozen.tsv the one in v1/build.json;
* the release's revision is a v1.x (the page's address holds the major version only);
* every instance of the second pass matches the release (verdict, points, open gaps), keeps
  every point of the first build, and, when certified, has its certificate accepted by both checkers;
* every example checks out: the first three are instances of the suite, byte for byte (v1/index.tsv
  and their files), with the suite's maps, which give their flight times; the instance of the
  waiting example is Example 5.20 of the theory note; every plan is simulated (continuity, flight
  times, passengers, cost, makespan) and its point is where the text puts it; every point of the
  greedy is weakly dominated by the front; with --zeno, every front is recomputed.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

SITE = Path(__file__).resolve().parent
ROOT = SITE.parent
MAJOR = 1
PAGE = SITE / "suite" / f"v{MAJOR}"
OUT = PAGE / "data"
EXAMPLES = PAGE / "examples-source.json"
NOTE = ROOT / "doc" / "theory" / "exact-front.md"
MAX_CENTRAL_N = 12  # the diagram draws direct flights up to 10 cities; larger maps use coordinates


def fail(msg: str) -> None:
    raise SystemExit(f"gen_suite: {msg}")


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def tsv(path: Path) -> dict[str, dict[str, str]]:
    with open(path, encoding="utf-8") as f:
        return {r["id"]: r for r in csv.DictReader(f, delimiter="\t")}


def num(x, kind=float):
    if x in (None, "", "null"):
        return None
    try:
        return kind(x)
    except ValueError:
        if "/" in str(x):
            a, b = str(x).split("/")
            return float(a) / float(b)
        return None


def dat_text(d, db, c, central) -> str:
    """The data file of an instance, byte for byte as the pool writes it."""
    rows = [d] + ([db] if db else []) + [c]
    lines = [" ".join(map(str, r)) for r in rows] + ["central"] + [" ".join(map(str, r)) for r in central]
    return "\n".join(lines) + "\n"


def parse_dat(path: Path):
    lines = [l.split() for l in path.read_text(encoding="utf-8").splitlines() if l.strip()]
    k = next(i for i, l in enumerate(lines) if l[0] == "central")
    head, central = [list(map(int, l)) for l in lines[:k]], [list(map(int, l)) for l in lines[k + 1:]]
    d, db, c = (head[0], None, head[1]) if len(head) == 2 else head
    return d, db, c, central


def parse_coords(path: Path, n: int) -> dict:
    pts = {}
    for l in path.read_text(encoding="utf-8").splitlines():
        if l and not l.startswith("#"):
            lab, x, y = l.split(",")
            pts[lab] = [int(x), int(y)]
    return {"S": pts["CI"], "G": pts["CG"], "cities": [pts[f"c{i + 1}"] for i in range(n)]}


# ---------------------------------------------------------------- the release

def check_release(v1: Path, selection: Path) -> dict:
    manifest = (v1 / "MANIFEST.sha256").read_text(encoding="utf-8").splitlines()
    for line in manifest:
        digest, name = line.split(None, 1)
        if sha256((v1 / name).read_bytes()) != digest:
            fail(f"{name} does not match v1/MANIFEST.sha256")
    build = json.loads((v1 / "build.json").read_text(encoding="utf-8"))
    if sha256((selection / "frozen.tsv").read_bytes()) != build["frozen_sha256"]:
        fail("selection/frozen.tsv does not match build.json's frozen_sha256")
    m = re.search(r"\bv(\d+)\.(\d+)$", build["suite"])
    if not m or int(m[1]) != MAJOR:
        fail(f"the release is {build['suite']!r}, not a v{MAJOR}.x")
    build["revision"] = f"{m[1]}.{m[2]}"
    build["files"] = len(manifest)
    return build


def selection_report(path: Path, by_pair: dict) -> tuple[dict, list, dict]:
    text = path.read_text(encoding="utf-8")
    m = re.search(r"small <= (\d+), medium <= (\d+), large above; ceiling s <= (\d+)", text)
    c = re.search(r"Cells: (\d+), (\d+) with fewer than 3 candidates", text)
    if not m or not c:
        fail(f"{path.name}: the bands or the cell count line changed")
    rule = {"small": int(m[1]), "medium": int(m[2]), "ceiling": int(m[3]), "cells": int(c[1])}
    cells, pairs, sec = {}, [], None
    for line in text.splitlines():
        if line.startswith("## "):
            sec = line[3:]
        row = [x.strip() for x in line.strip("|").split("|")] if line.startswith("|") else []
        if sec is None and len(row) == 5 and row[0] not in ("family", "---") and row[3].isdigit():
            cells[f"{row[0]}|{row[1]}|{row[2]}"] = int(row[4])
        if sec == "Pairs" and len(row) == 8 and row[0] not in ("trap", "---"):
            trap, fam, band, hits, tryable, tried, draws, route = row
            lab = f"{trap}-{fam}"
            pairs.append({"trap": trap, "family": fam, "band": band, "hits": hits, "tryable": tryable,
                          "tried": tried, "draws": draws, "route": route,
                          "trap_id": by_pair.get(lab, {}).get("trap", ""),
                          "control_id": by_pair.get(lab, {}).get("control", "")})
    if len(cells) != rule["cells"]:
        fail(f"{path.name}: {len(cells)} cells in the table, {rule['cells']} announced")
    return cells, pairs, rule


COLS = ["id", "family", "stratum", "grp", "purpose", "band", "dscale", "cscale", "assoc", "seed", "n", "t", "p",
        "s", "certified", "why_not", "verdict", "route", "k", "ext", "nonext", "unsup", "unsup_share", "hv",
        "kappa", "knee", "gap", "gapped", "shape", "tau", "crossed", "dominated", "levels", "parity_gaps",
        "greedy", "greedy_missed", "waiting_gaps", "needs_ho", "ho_points", "nh_k", "sec", "lean_sec",
        "cost_min", "cost_max", "mk_min", "mk_max", "part", "pair", "rank", "partner", "cell"]


# The release may rename a part of the frozen list in v1/index.tsv: frozen.tsv keeps the selection's names (its
# sha256 is in build.json), and the site shows the release's. Any other difference stops the build.
RELABEL = {"open": "between-hubs"}
SECOND_PASS_PART = "between-hubs"


# The suite page and the explorer say that the instances of this family satisfy the triangle inequality
# (AΔ), with every flight between two different locations lasting at least 1, so that their front is that
# of the thread configurations (Corollary 5.25). Checked on every instance file, not on the generator.
TRIANGLE_FAMILY = "asymmetric-between-hubs"


def triangle_and_positive(d: list, db: list | None, central: list) -> bool:
    """(AΔ) and every flight between two different locations lasting at least 1, on the network of
    Definition 1.1: C_I-i lasts d_i and i-C_G lasts dbar_i in both directions, the central table is
    complete and directed (i -> i included), and no flight joins the hubs."""
    db = db or d
    n, I, G = len(d), "I", "G"
    def dur(a, b):
        if a in (I, G) and b in (I, G):
            return None
        if I in (a, b):
            return d[b if a == I else a]
        if G in (a, b):
            return db[b if a == G else a]
        return central[a][b]
    locs = [I, G, *range(n)]
    flights = [(a, b, dur(a, b)) for a in locs for b in locs if dur(a, b) is not None]
    if any(a != b and w < 1 for a, b, w in flights):
        return False
    return all(w <= dur(a, x) + dur(x, b) for a, b, w in flights if a != b
               for x in locs if dur(a, x) is not None and dur(x, b) is not None)


def frozen_list(path: Path) -> tuple[dict, dict, dict]:
    """The frozen list's rows per instance, the trap pairs (label -> part -> id), and each partner."""
    fz: dict[str, list] = {}
    with open(path, encoding="utf-8") as f:
        for r in csv.DictReader(f, delimiter="\t"):
            fz.setdefault(r["id"], []).append(r)
    by_pair: dict[str, dict] = {}
    for iid, rs in fz.items():
        for r in rs:
            if r["pair"]:
                by_pair.setdefault(r["pair"], {})[r["part"]] = iid
    partner = {}
    for m in by_pair.values():
        partner[m["trap"]], partner[m["control"]] = m["control"], m["trap"]
    return fz, by_pair, partner


def suite_tables(v1: Path, fz: dict, partner: dict, rule: dict) -> tuple[dict, dict]:
    index, desc, extra = tsv(v1 / "index.tsv"), tsv(v1 / "descriptors.tsv"), tsv(v1 / "extra.tsv")
    if set(fz) != set(index):
        fail("frozen.tsv and v1/index.tsv list different instances")
    table = {c: [] for c in COLS}
    strata: dict[str, dict] = {}
    for iid, ix in index.items():
        x, dt = extra.get(iid, {}), desc.get(iid, {})
        rec = json.loads((v1 / "describe" / f"{iid}.json").read_text(encoding="utf-8"))
        stratum = ix["stratum"]
        fam, grp, dscale, cscale = stratum.split(".")
        params = json.loads(ix.get("parameters") or "{}")
        D = rec.get("descriptors") or {}
        fr, sh, inst = D.get("front") or {}, D.get("shape") or {}, D.get("instance") or {}
        pts = fr.get("points") or []
        n, t, p = int(ix["n"]), int(ix["t"]), int(ix["p"])
        s = 2 * t - p
        nh_path = v1 / "nh" / f"{iid}.front"
        nh = ([tuple(map(int, l.split())) for l in nh_path.read_text(encoding="utf-8").splitlines() if l.strip()]
              if nh_path.exists() else None)
        sup = fr.get("supported") or {}
        row = {
            "id": iid, "family": fam, "stratum": stratum, "grp": grp, "purpose": ix.get("purpose") or "core",
            "band": "small" if s <= rule["small"] else "medium" if s <= rule["medium"] else "large",
            "dscale": dscale, "cscale": cscale,
            "assoc": params.get("association") or x.get("association"), "seed": ix.get("seed"),
            "n": n, "t": t, "p": p, "s": s,
            "certified": x.get("certified") == "yes", "why_not": x.get("why_not") or "",
            "verdict": rec.get("verdict") or "", "route": x.get("route") or "",
            "k": len(pts) if pts else num(x.get("k"), int),
            "ext": sup.get("extreme"), "nonext": sup.get("non_extreme"), "unsup": sup.get("unsupported"),
            "unsup_share": sup.get("unsupported_share_float"), "hv": sh.get("hypervolume_float"),
            "kappa": sh.get("convexity_index_float"), "knee": sh.get("knee_strength_float"),
            "gap": sh.get("largest_gap_float"), "gapped": dt.get("gapped") == "yes",
            "shape": dt.get("shape_class") or None, "tau": inst.get("kendall_tau_b"),
            "crossed": inst.get("crossed_pairs"), "dominated": inst.get("dominated_cities"),
            "levels": num(x.get("levels"), int), "parity_gaps": num(x.get("parity_gaps"), int),
            "greedy": x.get("greedy_status") or "", "greedy_missed": num(x.get("greedy_missed"), int),
            "waiting_gaps": num(x.get("waiting_gaps"), int),
            "needs_ho": {"yes": True, "no": False}.get(x.get("needs_handover")),
            "ho_points": num(x.get("handover_points"), int), "nh_k": num(x.get("nh_k"), int),
            "sec": rec.get("seconds"), "lean_sec": num(x.get("lean_seconds")),
            "cost_min": (fr.get("ideal") or {}).get("cost"), "cost_max": (fr.get("nadir") or {}).get("cost"),
            "mk_min": (fr.get("ideal") or {}).get("makespan"), "mk_max": (fr.get("nadir") or {}).get("makespan"),
            "part": ix["part"],
            "pair": next((r["pair"] for r in fz[iid] if r["pair"]), ""),
            "rank": next((int(r["rank"]) for r in fz[iid] if r["part"] in ("core", "open") and r["rank"]), None),
            "partner": partner.get(iid, ""), "cell": next((r["shape"] for r in fz[iid] if r["part"] == "core"), ""),
        }
        frozen = "+".join(RELABEL.get(r["part"], r["part"]) for r in fz[iid])
        if ix["part"] != frozen:
            fail(f"{iid}: v1/index.tsv gives the part {ix['part']!r}, frozen.tsv {frozen!r}")
        for c in COLS:
            v = row[c]
            table[c].append(round(v, 5) if isinstance(v, float) else v)
        d, db, c, central = parse_dat(v1 / ix["path"])
        if dat_text(d, db, c, central) != (v1 / ix["path"]).read_text(encoding="utf-8"):
            fail(f"{iid}: the instance file is not rebuilt byte for byte from its numbers")
        if fam == TRIANGLE_FAMILY and not triangle_and_positive(d, db, central):
            fail(f"{iid}: violates (AΔ) or has a flight of duration 0 between two different locations, "
                 f"which the suite page says no instance of {TRIANGLE_FAMILY} does")
        cls = "".join({"extreme": "E", "non_extreme": "N", "unsupported": "U"}.get(k, "?")
                      for k in (fr.get("classes") or []))
        strata.setdefault(stratum, {})[iid] = {
            "d": d, "db": db, "c": c, "central": central if n <= MAX_CENTRAL_N else None, "has_central": True,
            # the table the diagram does not draw, kept so the sheet can offer the instance file
            **({"central_full": central} if n > MAX_CENTRAL_N else {}),
            "coords": parse_coords(v1 / ix["coords"], n),
            "front": [v for q in pts for v in q], "cls": cls,
            "nh": [v for q in nh for v in q] if nh is not None else None,
            "args": " ".join(rec.get("zeno_args", [])), "report": rec.get("report") or [],
        }
    return table, strata


def second_pass(v1: Path, build: dict, table: dict, strata: dict) -> dict | None:
    """The build's second pass over the open part (records.json and build.json, `second_pass`), checked against
    the release: the verdict, the number of points and the open gaps of every instance, both checkers' acceptance
    of each new certificate, and every point of the first build kept (its points plus the new ones)."""
    rec = json.loads((v1 / "records.json").read_text(encoding="utf-8")).get("second_pass")
    if rec is None:
        return None
    run = build.get("second_pass") or fail("records.json has a second pass, build.json does not")
    at = {iid: i for i, iid in enumerate(table["id"])}
    certified, still, new = [], [], {}
    for iid, r in rec.items():
        i = at[iid] if iid in at else fail(f"records.json second_pass: {iid} is not in the suite")
        exact = r["second_pass"] == "exact"
        front = strata[table["stratum"][i]][iid]["front"]
        pts = [front[j:j + 2] for j in range(0, len(front), 2)]
        if SECOND_PASS_PART not in table["part"][i].split("+") or r["first_build"] != "bracket" \
                or table["verdict"][i] != r["second_pass"] or table["certified"][i] != exact \
                or table["k"][i] != r["points_second_pass"] or (r["open_gaps_second_pass"] == 0) != exact:
            fail(f"records.json second_pass: {iid} does not match the release's describe and extra files")
        if r["points_second_pass"] != r["points_first_build"] + len(r["new_points"]) \
                or any(list(q) not in pts for q in r["new_points"]):
            fail(f"records.json second_pass: {iid} lost a point of the first build, or a new point is not on its front")
        if exact:
            cert = json.loads((v1 / "describe" / f"{iid}.json").read_text(encoding="utf-8")).get("certificate") or {}
            if (cert.get("cpp_check") or {}).get("verdict") != "accepted" \
                    or (cert.get("lean_check") or {}).get("verdict") != "accepted":
                fail(f"{iid}: certified by the second pass, but a checker did not accept its certificate")
            certified.append(iid)
        else:
            still.append({"id": iid, "open_gaps": r["open_gaps_second_pass"],
                          "open_gaps_before": r["open_gaps_first_build"]})
        if r["new_points"]:
            new[iid] = [list(q) for q in r["new_points"]]
    # Trees of case splits that zeno verified (build.json, splits_sha256): a search outside zeno found them.
    kinds = {iid: dict((k, int(v)) for k, v in (e.split(":") for e in (x.get("kinds") or "").split(",") if e))
             for iid, x in tsv(v1 / "extra.tsv").items()}
    splits = {}
    for iid, digest in (run.get("splits_sha256") or {}).items():
        n = kinds.get(iid, {}).get("split", 0)
        if iid not in certified or not n:
            fail(f"build.json second_pass: {iid} has split trees, but no certified gap of the kind split")
        # the trees ship in v1/splits/, and the recorded command reads them
        trees = v1 / "splits" / f"{iid}.splits"
        args = json.loads((v1 / "describe" / f"{iid}.json").read_text(encoding="utf-8")).get("zeno_args") or []
        if not trees.exists() or sha256(trees.read_bytes()) != digest \
                or "--splits" not in args or args[args.index("--splits") + 1:][:1] != [f"splits/{iid}.splits"]:
            fail(f"{iid}: v1/splits/{iid}.splits is missing, differs from splits_sha256, or zeno_args does not read it")
        splits[iid] = {"gaps": n, "of": table["k"][at[iid]] - 1}
    if any(k.get("split") for iid, k in kinds.items() if iid not in splits):
        fail("extra.tsv: an instance has gaps of the kind split, but build.json lists no split trees for it")
    return {"date": run["date"][:10], "certified": sorted(certified), "open": still, "new_points": new,
            "splits": splits}


def open_text(table: dict, sp: dict | None) -> str:
    """The sentences of the suite's page on the open part, from the release (written to _open.md)."""
    if sp is None:
        return "These instances are published with the points achieved and the bounds proved so far, and they " \
               "count in no score."
    n = sum(SECOND_PASS_PART in p.split("+") for p in table["part"])
    a, still, new = len(sp["certified"]), sp["open"], sp["new_points"]
    count = lambda v, one, many: f"{v} {one if v == 1 else many}"
    s = (f"The first build left them with the points achieved and the bounds proved so far. On {sp['date']}, before "
         f"the suite's release, a second pass described them again with a later version of zeno, under the same "
         f"limits: it closed every gap of {f'all {n}' if a == n else f'{a} of the {n}'}, and both certificate "
         f"checkers accepted their certificates, so they are scored like the rest.")
    for iid, x in sp["splits"].items():
        s += (f" For {'one of them' if len(sp['splits']) == 1 else iid}, zeno's bounds leave {x['gaps']} of its "
              f"{x['of']} gaps open; its certificate closes them by case splits on the landings of the cities "
              f"([the kind `split`](../../solver/certificates.qmd)), whose trees a search outside zeno found, and "
              f"which zeno and both checkers verified.")
    s += " Every point the first build found is on their fronts"
    s += (f"; {count(len(new), 'of them gains', 'of them gain')} {count(sum(map(len, new.values())), 'point', 'points')} "
          f"that the first build had not found." if new else ".")
    if still:
        g, g0 = sum(x["open_gaps"] for x in still), sum(x["open_gaps_before"] for x in still)
        s += (f" {'The other one keeps its' if len(still) == 1 else f'The other {len(still)} keep their'} bounds, "
              f"with {count(g, 'gap', 'gaps')} still open ({g0} after the first build), and "
              f"{'counts' if len(still) == 1 else 'count'} in no score.")
    return s


def pool_counts(pool: Path) -> dict:
    index, extra = tsv(pool / "index.tsv"), tsv(pool / "extra.tsv")
    fams = Counter(r["regime"] for r in index.values())
    cert = Counter(r["regime"] for i, r in index.items() if extra[i]["certified"] == "yes")
    wait = Counter(r["regime"] for i, r in index.items() if (num(extra[i].get("waiting_gaps"), int) or 0) > 0)
    return {"draws": len(index),
            "families": {f: {"draws": fams[f], "certified": cert[f], "waiting": wait[f]} for f in sorted(fams)}}


def waiting_record(path: Path) -> dict:
    text = path.read_text(encoding="utf-8")
    iid = re.search(r"Instance `([^`]+)`", text)
    peak = re.search(r"peak resident set\s+[\d,]+ kB \(([\d.]+) GiB\)", text)
    after = re.search(r"after\s+(\d+)\s+min\s+(\d+)\s+s", text)
    if not (iid and peak and after) or "Not certified" not in text:
        fail(f"{path}: the record of the waiting instance changed")
    return {"id": iid[1], "gib": float(peak[1]), "minutes": int(after[1]), "seconds": int(after[2])}


# ---------------------------------------------------------------- the examples

def city(x: str) -> int:
    return int(x[1:]) - 1


def flight(inst: dict, a: str, b: str) -> int:
    d, db = inst["d"], inst["db"] or inst["d"]
    if a == "CI" and b[0] == "c":
        return d[city(b)]
    if a[0] == "c" and b == "CI":
        return d[city(a)]
    if a == "CG" and b[0] == "c":
        return db[city(b)]
    if a[0] == "c" and b == "CG":
        return db[city(a)]
    if a[0] == "c" and b[0] == "c" and a != b:
        return inst["central"][city(a)][city(b)]
    fail(f"examples: no flight {a} -> {b}")


def simulate(inst: dict, planes: list, what: str) -> tuple[int, int, list[int]]:
    """Cost, makespan and each plane's flying time of a plan, after checking it."""
    if len(planes) != inst["p"]:
        fail(f"examples, {what}: {len(planes)} planes, the instance has {inst['p']}")
    cost, end, flying, trips = 0, 0, [], {}
    for k, legs in enumerate(planes):
        at, t, fly = "CI", 0, 0
        for g in legs:
            if g["from"] != at or g["s"] < t or g["e"] - g["s"] != flight(inst, g["from"], g["to"]):
                fail(f"examples, {what}: plane {k + 1} cannot fly {g}")
            if g["to"][0] == "c":
                cost += inst["c"][city(g["to"])]
            if g["pax"]:
                trips.setdefault(g["pax"], []).append(g)
            at, t, fly = g["to"], g["e"], fly + g["e"] - g["s"]
        if at != "CG":
            fail(f"examples, {what}: plane {k + 1} ends at {at}")
        end, flying = max(end, t), flying + [fly]
    if sorted(trips) != list(range(1, inst["t"] + 1)):
        fail(f"examples, {what}: passengers carried {sorted(trips)}, the instance has {inst['t']}")
    for pax, legs in trips.items():
        at, t = "CI", 0
        for g in sorted(legs, key=lambda g: g["s"]):
            if g["from"] != at or g["s"] < t:
                fail(f"examples, {what}: passenger {pax} cannot board {g}")
            at, t = g["to"], g["e"]
        if at != "CG":
            fail(f"examples, {what}: passenger {pax} ends at {at}")
    return cost, end, flying


def zeno_front(zeno: str, inst: dict, *extra: str) -> list[list[int]]:
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "x.dat"
        f.write_text(dat_text(inst["d"], inst["db"], inst["c"], inst["central"]), encoding="utf-8")
        out = subprocess.run([zeno, "-n", str(len(inst["d"])), "-t", str(inst["t"]), "-p", str(inst["p"]),
                              "-d", str(f), "--threads", "1", *extra],
                             capture_output=True, text=True, check=True, timeout=60).stdout
    return [list(map(int, l.split())) for l in out.splitlines() if re.fullmatch(r"\d+ \d+", l)]


def check_examples(ex: dict, v1: Path, zeno: str | None) -> dict:
    index = tsv(v1 / "index.tsv")
    for key in ("ho", "parity", "greedy"):
        inst = ex[key]["inst"]
        row = index.get(inst["id"]) or fail(f"examples: {inst['id']} is not in the suite")
        text = dat_text(inst["d"], inst["db"], inst["c"], inst["central"])
        if sha256(text.encode()) != row["sha256"] or (int(row["t"]), int(row["p"])) != (inst["t"], inst["p"]) \
                or (v1 / row["path"]).read_text(encoding="utf-8") != text:
            fail(f"examples: {inst['id']} is not the suite's instance")
        co = inst["coords"]
        if co != parse_coords(v1 / row["coords"], len(inst["d"])):
            fail(f"examples: {inst['id']}'s map is not the suite's")
        hubs = [("S", inst["d"]), ("G", inst["db"] or inst["d"])]
        for i, q in enumerate(co["cities"]):
            for h, dur in hubs:
                if abs(math.dist(co[h], q) - dur[i]) > 0.5:
                    fail(f"examples: {inst['id']}'s map does not give its flight time {h}-c{i + 1}")
            for j, r in enumerate(co["cities"]):
                if i != j and abs(math.dist(q, r) - inst["central"][i][j]) > 0.5:
                    fail(f"examples: {inst['id']}'s map does not give its flight time c{i + 1}-c{j + 1}")

    note = re.search(r"\*\*Example 5\.20 .*?\$n = (\d+)\$, \$d = \(([^)]*)\)\$, \$\\bar d =\s*\(([^)]*)\)\$, "
                     r"\$c = \(([^)]*)\)\$, \$t = (\d+)\$ and \$p = (\d+)\$", NOTE.read_text(encoding="utf-8"), re.S)
    w = ex["wait"]["inst"]
    ints = lambda s: [int(v) for v in s.split(",")]
    if not note or (int(note[1]), ints(note[2]), ints(note[3]), ints(note[4]), int(note[5]), int(note[6])) != \
            (len(w["d"]), w["d"], w["db"], w["c"], w["t"], w["p"]):
        fail("examples: the waiting example is no longer Example 5.20 of the theory note")

    def on(point, front, what):
        if list(point) not in [list(q) for q in front]:
            fail(f"examples, {what}: {point} is not on its front")

    def dominated(q, front):
        return any(a <= q[0] and b <= q[1] for a, b in front)

    ho = ex["ho"]
    for plan, front, what in ((ho["plans"][0], ho["front"], "hand-over plan"),
                              (ho["plans"][1], ho["nh"], "plan without hand-over")):
        cost, end, _ = simulate(ho["inst"], plan["planes"], what)
        if (cost, end) != (plan["cost"], plan["makespan"]):
            fail(f"examples, {what}: simulated ({cost}, {end}), stated ({plan['cost']}, {plan['makespan']})")
        on((cost, end), front, what)
    if [list(q) for q in ho["ho_points"]] != [list(q) for q in ho["front"] if not dominated(q, ho["nh"])]:
        fail("examples: the hand-over points are not the front points that the front without hand-over misses")

    par = ex["parity"]
    cost, end, _ = simulate(par["inst"], par["real"]["planes"], "relaxation gap")
    best = min(a for a, b in par["front"] if b <= par["limit"])
    if (cost, end) != (par["real"]["cost"], par["real"]["makespan"]) or end > par["limit"] or cost != best:
        fail("examples: the relaxation-gap plan is not the cheapest within the limit")
    groups = par["relaxed"]["groups"]
    rcost = sum(par["inst"]["c"][x - 1] for g in groups for x in g)
    if rcost != par["relaxed"]["cost"] or rcost >= best or \
            any(sum(2 * par["inst"]["d"][x - 1] for x in g) > par["limit"] for g in groups):
        fail("examples: the relaxation's groups do not give its cost within the limit")

    gr = ex["greedy"]
    cost, end, _ = simulate(gr["inst"], gr["plan"]["planes"], "greedy")
    missed = [q for q in gr["front"] if q not in gr["greedy"]]
    if [cost, end] != list(gr["missed"][0]) or missed != [list(q) for q in gr["missed"]] or \
            not all(dominated(q, gr["front"]) for q in gr["greedy"]):
        fail("examples: the greedy's points and the missed plan do not match the front")

    wa = ex["wait"]
    cost, end, flying = simulate(w, wa["plan"]["planes"], "waiting")
    if (cost, end) != (wa["plan"]["cost"], wa["plan"]["makespan"]) or flying != wa["plan"]["loads"]:
        fail("examples: the waiting plan does not have its stated cost, makespan and loads")
    phantom = wa["phantom"]
    if phantom[0] != cost or phantom[1] != max(flying) or dominated(phantom, wa["front"]):
        fail("examples: the point that flying time alone gives is on the front")

    if zeno:
        for key, front, extra in (("ho", ho["front"], ()), ("ho", ho["nh"], ("--no-handover",)),
                                  ("parity", par["front"], ()), ("greedy", gr["front"], ()),
                                  ("wait", wa["front"], ())):
            if zeno_front(zeno, ex[key]["inst"], *extra) != [list(q) for q in front]:
                fail(f"examples: zeno {' '.join(extra)} gives another front for the {key} example")

    check_stated(ex)
    keep = {"ho": ["inst", "front", "nh", "ho_points", "plans"],
            "parity": ["inst", "front", "limit", "relaxed", "real"],
            "greedy": ["inst", "front", "greedy", "missed", "plan"],
            "wait": ["inst", "front", "phantom", "plan"]}
    return {k: {f: ex[k][f] for f in fs} for k, fs in keep.items()}


def landings(legs: list) -> list[int]:
    return sorted(city(g["to"]) + 1 for g in legs if g["to"][0] == "c")


def check_stated(ex: dict) -> None:
    """The numbers that the Difficulties view writes out in its prose (suite/v1/explorer.js)."""
    ho, par, gr, wa = ex["ho"], ex["parity"], ex["greedy"], ex["wait"]
    with_ho, without = ho["plans"][0]["planes"], ho["plans"][1]["planes"]
    p1 = [g for k, legs in enumerate(with_ho) for g in legs if g["pax"] == 1]
    cheapest = lambda front: min(front)[1]
    stated = {
        "hand-over: cost 6 ends at 766, 980 without": (ho["plans"][0]["cost"], ho["plans"][0]["makespan"],
                                                       ho["plans"][1]["makespan"]) == (6, 766, 980),
        "hand-over: passenger 1 left at city 3 at 107, picked up at 659 by plane 2":
            [(g["from"], g["to"], g["e"] if g["to"] == "c3" else g["s"]) for g in p1] == [("CI", "c3", 107), ("c3", "CG", 659)]
            and p1[0] in with_ho[0] and p1[1] in with_ho[1],
        "hand-over: plane 2 delivers passenger 3 first": next(g["pax"] for g in with_ho[1] if g["pax"]) == 3,
        "hand-over: each plane lands twice": [len(landings(l)) for l in with_ho] == [2, 2],
        "hand-over: without, the landings split 1 + 3": sorted(len(landings(l)) for l in without) == [1, 3],
        "hand-over: three of the four front points": (len(ho["ho_points"]), len(ho["front"])) == (3, 4),
        "hand-over: cheapest plan at 1,656 instead of 1,104": (cheapest(ho["nh"]), cheapest(ho["front"])) == (1656, 1104),
        "relaxation: limit 1,280, A twice at city 4, B at city 1 and three times at 7, flying 1,252 and 1,280":
            par["limit"] == 1280 and par["relaxed"]["groups"] == [[4, 4], [1, 7, 7, 7]]
            and [sum(2 * par["inst"]["d"][x - 1] for x in g) for g in par["relaxed"]["groups"]] == [1252, 1280],
        "relaxation: plane B lands at city 4 instead of city 1, plane A as in the relaxation":
            [landings(l) for l in par["real"]["planes"]] == [[4, 4], [4, 7, 7, 7]],
        "relaxation: passenger 1 changes plane at city 4":
            [g["to"] for g in par["real"]["planes"][0] if g["pax"] == 1][-1] == "c4"
            and [g["from"] for g in par["real"]["planes"][1] if g["pax"] == 1][0] == "c4",
        "relaxation: the front stays at the real cost between makespans 1,252 and 1,296":
            [b for a, b in par["front"] if a == par["real"]["cost"]] == [1252]
            and not any(1252 < b < 1296 for _, b in par["front"]) and any(b == 1296 for _, b in par["front"]),
        "greedy: four of the five front points": (sum(q in gr["front"] for q in gr["greedy"]), len(gr["front"])) == (4, 5),
        "greedy: the missed plan lands four times at city 1 and ten at city 2, filling every plane to 144":
            sorted(landings(l) for l in gr["plan"]["planes"]) == [[1, 1, 2], [1, 1, 2], [2, 2, 2, 2], [2, 2, 2, 2]]
            and all(sum(g["e"] - g["s"] for g in l) == 144 for l in gr["plan"]["planes"]),
        "greedy: the two planes landing only at city 2 hand a passenger over":
            [k for k, l in enumerate(gr["plan"]["planes"]) if any(g["pax"] == 1 for g in l)] == [k for k, l in enumerate(gr["plan"]["planes"]) if landings(l) == [2, 2, 2, 2]],
        "greedy: no greedy plan of cost 120 or less by 144; its best by 144 costs 130":
            not any(a <= 120 and b <= 144 for a, b in gr["greedy"]) and min(a for a, b in gr["greedy"] if b <= 144) == 130,
        "waiting: 11 passengers, 5 planes, hubs 1.5 apart":
            (wa["inst"]["t"], wa["inst"]["p"]) == (11, 5) and math.dist(wa["inst"]["coords"]["S"], wa["inst"]["coords"]["G"]) == 1.5,
        "waiting: cost 5, every plane flies 14, ends at 15": (wa["plan"]["cost"], set(wa["plan"]["loads"]), wa["plan"]["makespan"]) == (5, {14}, 15),
        "waiting: planes 1 and 2 drop passengers at city 1 at 2, 6 and 10":
            all([g["e"] for g in l if g["to"] == "c1" and g["pax"]] == [2, 6, 10] for l in wa["plan"]["planes"][:2]),
        "waiting: planes 3 to 5 reach city 1 at 5, plane 5 leaves at 6":
            all(any(g["to"] == "c1" and g["e"] == 5 for g in l) for l in wa["plan"]["planes"][2:])
            and any(g["from"] == "c1" and g["s"] == 6 for g in wa["plan"]["planes"][4]),
        "waiting: no plan by 14 costs less than 6": min(a for a, b in wa["front"] if b <= 14) == 6,
    }
    wrong = [k for k, ok in stated.items() if not ok]
    if wrong:
        fail("examples: the Difficulties text no longer holds: " + "; ".join(wrong))


# ---------------------------------------------------------------- main

def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--suite", type=Path, required=True, help="the suite's folder (v1/, selection/, pool/)")
    ap.add_argument("--zeno", help="a built zeno, to recompute the examples' fronts")
    args = ap.parse_args()
    v1, sel, pool = args.suite / f"v{MAJOR}", args.suite / "selection", args.suite / "pool"

    build = check_release(v1, sel)
    limits = json.loads((v1 / "limits.json").read_text(encoding="utf-8"))
    fz, by_pair, partner = frozen_list(sel / "frozen.tsv")
    cells, pairs, rule = selection_report(sel / "selection.md", by_pair)
    table, strata = suite_tables(v1, fz, partner, rule)
    sp = second_pass(v1, build, table, strata)
    examples = check_examples(json.loads(EXAMPLES.read_text(encoding="utf-8")), v1, args.zeno)
    meta = {"revision": build["revision"], "built": build["date"][:10], "files": build["files"],
            "frozen_sha256": build["frozen_sha256"], "limits": limits, "rule": rule,
            "pool": pool_counts(pool), "waiting_record": waiting_record(pool / "waiting" / "README.md"),
            "second_pass": sp}

    if OUT.exists():
        for f in sorted(OUT.rglob("*.json")):
            f.unlink()
    (OUT / "strata").mkdir(parents=True, exist_ok=True)
    dump = lambda o: json.dumps(o, separators=(",", ":"), ensure_ascii=False)
    (OUT / "index.json").write_text(
        dump({"meta": meta, "columns": COLS, "data": table, "cells": cells, "pairs": pairs}), encoding="utf-8")
    for name, v in sorted(strata.items()):
        (OUT / "strata" / f"{name}.json").write_text(dump(v), encoding="utf-8")
    (OUT / "examples.json").write_text(dump(examples), encoding="utf-8")
    n, exact = len(table["id"]), sum(table["certified"])
    gen = "<!-- generated by site/gen_suite.py from the suite's release; do not edit -->\n"
    built = meta["built"] + (f", second pass on {sp['date']}" if sp else "")
    (PAGE / "_revision.md").write_text(
        gen + f"Revision **{meta['revision']}**, built on {built}: {n} instances, "
        f"{'each' if exact == n else f'{exact} of them'} with a certified exact front. [All versions](../index.qmd).\n",
        encoding="utf-8")
    (PAGE / "_open.md").write_text(gen + open_text(table, sp) + "\n", encoding="utf-8")
    (SITE / "suite" / "_versions.md").write_text(
        gen + "| Version | Address | Latest revision | Built | Instances | Exact fronts |\n"
        "|---|---|---|---|---:|---:|\n"
        f"| v{MAJOR} | [suite/v{MAJOR}/](v{MAJOR}/index.qmd) | {meta['revision']} | {built} | {n} | {exact} |\n",
        encoding="utf-8")
    size = sum(f.stat().st_size for f in OUT.rglob("*.json"))
    print(f"suite: v{meta['revision']}, {len(table['id'])} instances, {len(strata)} strata, "
          f"{size // 1024} KiB of data in {OUT.relative_to(ROOT)}")


if __name__ == "__main__":
    sys.exit(main())
