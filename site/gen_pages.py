#!/usr/bin/env python3
"""Generate the data-driven partials of the website (everything but the blueprint).

    python3 site/gen_pages.py [--zeno build/release/zeno]

* `site/_results-*.md`: the figures of the results page, computed from the committed baselines
  (`bench/baselines/*/apple-m4-max/*.json`) and, for the aligned experiments, from
  `experiments/results/E1[1-9]_*/summary.json`, never typed by hand;
* `site/solver/_zeno-help.md`: the output of `zeno --help`, when a built `zeno` is found (the
  committed copy is kept otherwise);
* `site/solver/_certificate-format.md`: `doc/certificate-format.md` without its title;
* `site/instances/_suites*.md`, `_golden.md`, `_table1.md`: the test and timing suites
  (`bench/instances/*.txt`), the golden instances (`tests/golden`) and the Table 1 front sizes;
* `site/instances/_pddl-*.md`: the PDDL domain file, and a problem written by `zeno pddl`.
"""

from __future__ import annotations

import argparse
import json
import math
import re
import statistics
import subprocess
import tempfile
from decimal import ROUND_HALF_UP, Decimal
from pathlib import Path

SITE = Path(__file__).resolve().parent
ROOT = SITE.parent
BASE = ROOT / "bench" / "baselines"
MACHINE = "apple-m4-max"
SUITES = ["quick", "paper-table1", "regimes", "families", "adversarial",
          "scaling-n", "scaling-t", "scaling-p", "scaling-D", "scaling-distinct"]


def load(solver: str, name: str) -> tuple[dict, list[dict]]:
    data = json.loads((BASE / solver / MACHINE / f"{name}.json").read_text())
    return data["context"], data["benchmarks"]


def seconds(ms: float) -> str:
    if ms < 1000:
        return f"{ms:.0f} ms" if ms >= 10 else f"{ms:.1f} ms"
    return f"{ms / 1000:.1f} s" if ms < 100_000 else f"{ms / 1000:.0f} s"


def suite_args() -> dict[str, str]:
    """name -> zeno arguments, from bench/instances/*.txt."""
    out = {}
    for suite in SUITES:
        for line in (ROOT / "bench" / "instances" / f"{suite}.txt").read_text().splitlines():
            if line.strip() and not line.startswith("#"):
                name, args = line.split("|", 1)
                out[f"{suite}/{name}"] = args.replace("@DATA@/", "")
    return out


def certificate_summary(rel: str) -> str:
    """'99 points; gaps: 89 balanced, 7 lagrangian, 2 roles', read from a version 2 certificate."""
    lines = (ROOT / rel).read_text().splitlines()
    points = next(int(line.split()[1]) for line in lines if line.startswith("front "))
    start = next(i for i, line in enumerate(lines) if line.startswith("lower-bounds"))
    kinds: dict[str, int] = {}
    for line in lines[start + 1:]:
        if line.strip() == "end":
            break
        kinds[line.split()[1]] = kinds.get(line.split()[1], 0) + 1
    gaps = ", ".join(f"{k_n} {k}" for k, k_n in sorted(kinds.items(), key=lambda kv: -kv[1]))
    return f"{points} points; gaps: {gaps}"


# The owner's decision of 2026-12-06: the site does not show the flight-graph work for now
# (`zeno graph`, the graph format, version 3 certificates), though the repository has it.
def graph_certificate(name: str) -> bool:
    return name.rsplit("/", 1)[-1].startswith("v3-")


def without_graph_help(text: str) -> str:
    """`zeno --help` without the command `graph` and the sentence on version 3 certificates."""
    text = re.sub(r"\n *zeno graph [^\n]*(\n {20,}\[[^\n]*)*", "", text)
    text = re.sub(r"\ngraph {5}.*?(?=\n\S)", "", text, flags=re.S)
    text = re.sub(r" A certificate\s+of version 3 .*?GraphCert\.check_sound", "", text, flags=re.S)
    return text


def results() -> None:
    _, zeno = load("zeno", "zeno")
    zctx = load("zeno", "zeno")[0]
    fctx, front = load("lean", "zeno-front-suite")
    _, check = load("lean", "zeno-check-suite")
    by = lambda rows: {r["name"]: r for r in rows}
    z, f, c = by(zeno), by(front), by(check)
    n = len(zeno)

    def ok(rows, key="status", good="ok"):
        return [r for r in rows if r.get(key) == good]

    zt = [r["real_time"] for r in ok(zeno)]
    ft = [r["real_time"] for r in front if r.get("verdict") == "accepted"]
    ct = [r["real_time"] for r in ok(check, "verdict", "accepted")]
    slow_z = max(zeno, key=lambda r: r["real_time"])
    slow_f = max(front, key=lambda r: r["real_time"])
    slow_c = max(check, key=lambda r: r["real_time"])
    equal = sum(1 for r in front if r.get("front_equals_zeno"))
    lines = [
        "| Solver | Finished | Median | Slowest | Conditions |",
        "|---|---|---|---|---|",
        f"| `zeno` (C++, all cores) | {len(zt)} of {n} | {seconds(statistics.median(zt))} | "
        f"{seconds(slow_z['real_time'])} (`{slow_z['name']}`) | {zctx.get('zs_timeout_s', 30):.0f} s timeout, median of 3 runs |",
    ]
    lines.append(f"| Lean `zeno-front` (verified solver) | {len(ft)} of {n} | {seconds(statistics.median(ft))} | "
                 f"{seconds(slow_f['real_time'])} (`{slow_f['name']}`) | 60 s timeout, one run; front equal to "
                 f"`zeno front` on {equal} of {n} |")
    lines.append(f"| Lean `zeno-check` on `zeno`'s certificates | {len(ct)} of {n} accepted | "
                 f"{seconds(statistics.median(ct))} | {seconds(slow_c['real_time'])} (`{slow_c['name']}`) | "
                 f"{seconds(sum(ct))} in total |")
    (SITE / "_results-summary.md").write_text("\n".join(lines) + "\n")

    # per instance
    args = suite_args()
    rows = ["| Instance | Arguments | Front | `zeno` | `zeno-front` | `zeno-check` | Certificate |",
            "|---|---|--:|--:|--:|--:|--:|"]
    for r in zeno:
        name = r["name"]
        fr = f.get(name, {})
        fr_t = seconds(fr["real_time"]) + ("" if fr.get("front_equals_zeno") else " (differs)") if fr else "—"
        ch = c.get(name, {})
        ch_t = seconds(ch["real_time"]) if ch.get("verdict") == "accepted" else ch.get("verdict", "—")
        size = ch.get("certificate_bytes")
        size_s = f"{size / 1e6:.1f} MB" if size and size >= 1e6 else (f"{size / 1e3:.0f} kB" if size else "—")
        rows.append(f"| `{name}` | `{args.get(name, r.get('arguments', ''))}` | {r.get('front_size', '')} | "
                    f"{seconds(r['real_time'])} | {fr_t} | {ch_t} | {size_s} |")
    (SITE / "_results-instances.md").write_text("\n".join(rows) + "\n")

    # the Lean checker on its own test sets
    sets = [("zeno-check", "test certificates (`lean/test/certificates`, versions 1 and 2)"),
            ("zeno-check-v2", "version 2 certificates of random non-symmetric instances"),
            ("zeno-check-many-cities", "certificates whose cities all survive the dominance merge")]
    def verdicts(b: list[dict]) -> str:
        acc = sum(1 for x in b if x.get("verdict") == "accepted")
        text = f"{acc} accepted, {len(b) - acc} rejected"
        # the test set is split into accepted/ and rejected/ by expected verdict
        expected = [x for x in b if x["name"].split("/")[0] in ("accepted", "rejected")]
        if expected and len(expected) == len(b):
            got = lambda x: "accepted" if x.get("verdict") == "accepted" else "rejected"
            wrong = [x["name"] for x in b if x["name"].split("/")[0] != got(x)]
            text += " (each as expected)" if not wrong else f" ({len(wrong)} unexpected)"
        return text

    out = ["| Set | Certificates | Verdicts | Median | Slowest | Recorded |", "|---|--:|---|--:|---|---|"]
    notes = []
    tctx, tests = load("lean", sets[0][0])
    tests = [x for x in tests if not graph_certificate(x["name"])]
    for name, what in sets:
        ctx, b = load("lean", name)
        b = [x for x in b if not graph_certificate(x["name"])]
        slow = max(b, key=lambda x: x["real_time"])
        out.append(f"| Lean `zeno-check`, {what} | {len(b)} | {verdicts(b)} | "
                   f"{seconds(statistics.median(x['real_time'] for x in b))} | "
                   f"{seconds(slow['real_time'])} (`{slow['name']}`) | {ctx['date'][:10]} |")
        # A slowest certificate whose instance is also in a more recent test set: show its time there.
        tag = slow["name"].rsplit("/", 1)[-1]
        same = [x for x in tests if x["name"].endswith(("/" + tag, "-" + tag))]
        rejected = [x["name"] for x in b if x.get("verdict") != "accepted"]
        if name != sets[0][0] and rejected:
            listed = ", ".join(f"`{r}`" for r in rejected)
            notes.append(f"Rejected in the set of {what} (recorded {ctx['date'][:10]}): {listed}.")
        if name != sets[0][0] and same and tctx["date"] > ctx["date"]:
            notes.append(f"The instance of `{slow['name']}` is also the test certificate `{same[0]['name']}`: "
                         f"recorded on {tctx['date'][:10]}, the checker takes {seconds(same[0]['real_time'])} on it.")
    cctx, cpp = load("zeno", "zeno-check-cpp")
    cpp = [x for x in cpp if not graph_certificate(x["name"])]
    slow = max(cpp, key=lambda x: x["real_time"])
    out.append(f"| C++ `zeno check`, test certificates | {len(cpp)} | {verdicts(cpp)} | "
               f"{seconds(statistics.median(x['real_time'] for x in cpp))} | "
               f"{seconds(slow['real_time'])} (`{slow['name']}`) | {cctx['date'][:10]} |")
    # One large certificate, timed by both checkers (bench/certificates).
    for solver, name, label in [("lean", "zeno-check-balanced", "Lean `zeno-check`"),
                                ("zeno", "zeno-check-cpp-balanced", "C++ `zeno check`")]:
        ctx, b = load(solver, name)
        for x in b:
            cert = f"bench/{x['name']}.cert"
            out.append(f"| {label}, `{cert}` ({certificate_summary(cert)}) | 1 | {verdicts([x])} | "
                       f"{seconds(x['real_time'])} | {seconds(x['real_time'])}, median of {x['repetitions']} runs | "
                       f"{ctx['date'][:10]} |")
    for note in notes:
        out += ["", note]
    (SITE / "_results-checker.md").write_text("\n".join(out) + "\n")

    # time against the level range: -n 10 -t 8 -p 3 -C 2 -D 2 -r R (bm-core)
    _, core = load("zeno", "bm-core")
    rows = ["| `-r` | Levels | Levels evaluated | Front size | Median time |", "|--:|--:|--:|--:|--:|"]
    for x in core:
        if x["name"].startswith("BM_SolveLargeDurations/") and x.get("aggregate_name") == "median":
            r = int(x["name"].split("/")[1].split("_")[0])
            ms = x["real_time"] * {"ms": 1, "us": 1e-3, "ns": 1e-6}[x["time_unit"]]
            rows.append(f"| {r:,} | {int(x['levels']):,} | {int(x['evaluations']):,} | "
                        f"{int(x['front_size'])} | {seconds(ms)} |")
    (SITE / "_results-largedurations.md").write_text("\n".join(rows) + "\n")

    dates = sorted({ctx["date"][:10] for ctx in (zctx, fctx)})
    (SITE / "_results-meta.md").write_text(
        f"Apple M4 Max, 16 cores, macOS, Release builds; recorded {', '.join(dates)}. "
        f"Source: `bench/baselines/*/{MACHINE}/`.\n")


def zeno_help(exe: Path | None) -> None:
    target = SITE / "solver" / "_zeno-help.md"
    candidates = [exe] if exe else [ROOT / "build" / p / "zeno" for p in ("release", "bench", "default")]
    for c in candidates:
        if c and c.exists():
            text = without_graph_help(
                subprocess.run([str(c), "--help"], capture_output=True, text=True, check=True).stdout)
            target.write_text("```text\n$ zeno --help\n" + text.rstrip() + "\n```\n")
            print(f"pages: zeno --help from {c}")
            return
    if not target.exists():
        raise SystemExit("pages: no built zeno and no committed solver/_zeno-help.md")
    print("pages: no built zeno; keeping solver/_zeno-help.md")


def certificate_format() -> None:
    text = (ROOT / "doc" / "certificate-format.md").read_text()
    text = re.sub(r"\n## Version 3: instances on a flight graph\n.*?(?=\n## |\Z)", "\n", text, flags=re.S)
    text = text.splitlines()
    if text and text[0].startswith("# "):
        text = text[1:]
    # nest the document's sections under the page's "The specification"
    fence = False
    for k, line in enumerate(text):
        if line.startswith("```"):
            fence = not fence
        elif not fence and line.startswith("#"):
            text[k] = "#" + line
    (SITE / "solver" / "_certificate-format.md").write_text("\n".join(text).lstrip() + "\n")


def comments(path: Path) -> list[str]:
    return [l[1:].strip() for l in path.read_text().splitlines() if l.startswith("#")]


def suites() -> None:
    """The test and timing suites and the golden instances, from their files."""
    _, zeno = load("zeno", "zeno")
    sizes = {r["name"]: r.get("front_size") for r in zeno}
    out = ["| Suite | Instances | Content (from the file's header) |", "|---|--:|---|"]
    detail = []
    for suite in SUITES:
        path = ROOT / "bench" / "instances" / f"{suite}.txt"
        entries = [l.split("|", 1) for l in path.read_text().splitlines() if l.strip() and not l.startswith("#")]
        head = " ".join(c for c in comments(path)[1:])  # the first line documents the syntax
        head = re.sub(r"Table 1 of [^:]*: ", "", head)  # the site does not cite the earlier papers
        out.append(f"| [`{suite}`](#suite-{suite}) | {len(entries)} | {head} |")
        detail += [f"### `{suite}` {{#suite-{suite}}}", "", "| Name | Arguments | Front size |", "|---|---|--:|"]
        for name, args in entries:
            detail.append(f"| `{name}` | `{args.replace('@DATA@/', '')}` | {sizes.get(f'{suite}/{name}', '')} |")
        detail.append("")
    total = sum(int(l.split("|")[2]) for l in out[2:])
    out.append(f"| **all** | **{total}** | |")
    (SITE / "instances" / "_suites.md").write_text("\n".join(out) + "\n")
    (SITE / "instances" / "_suites-detail.md").write_text("\n".join(detail) + "\n")

    golden = ROOT / "tests" / "golden"
    rows = ["| Name | Arguments | Front size |", "|---|---|--:|"]
    for line in (golden / "instances.txt").read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            name, args = line.split("|", 1)
            front = golden / "fronts" / f"{name}.front"
            size = sum(1 for l in front.read_text().splitlines() if l.strip()) if front.exists() else "—"
            rows.append(f"| `{name}` | `{args.replace('@DATA@/', '')}` | {size} |")
    (SITE / "instances" / "_golden.md").write_text("\n".join(rows) + "\n")

    # Table 1 of EvoCOP 2015: -n N -t N -p 2 has (N - 1)^2 + 1 points (as the 2015 paper reports)
    rows = ["| $N$ | $(N-1)^2+1$ | `zeno` front size (`bench/baselines`) |", "|--:|--:|--:|"]
    for r in zeno:
        if r["name"].startswith("paper-table1/"):
            n = int(r["name"].split("/n")[1].split("t")[0])
            mark = "" if r["front_size"] == (n - 1) ** 2 + 1 else " (differs)"
            rows.append(f"| {n} | {(n - 1) ** 2 + 1} | {r['front_size']}{mark} |")
    (SITE / "instances" / "_table1.md").write_text("\n".join(rows) + "\n")


def pddl(exe: Path | None) -> None:
    domain = (ROOT / "pddl" / "multi-zeno-travel.pddl").read_text()
    (SITE / "instances" / "_pddl-domain.md").write_text("```lisp\n" + domain.rstrip() + "\n```\n")
    target = SITE / "instances" / "_pddl-problem.md"
    candidates = [exe] if exe else [ROOT / "build" / p / "zeno" for p in ("release", "bench", "default")]
    for c in candidates:
        if c and c.exists():
            with tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp) / "example.pddl"
                subprocess.run([str(c), "pddl", "-n", "2", "-t", "2", "-p", "1", "-O", str(out)], check=True)
                text = out.read_text()
            target.write_text("```text\n$ zeno pddl -n 2 -t 2 -p 1 -O example.pddl\n```\n\n```lisp\n"
                              + text.rstrip() + "\n```\n")
            return
    if not target.exists():
        raise SystemExit("pages: no built zeno and no committed instances/_pddl-problem.md")


def percent(x: float) -> str:
    """0.2015 -> '20.2%': half up on the decimal value, as a reader rounds."""
    return f"{(Decimal(str(x)) * 100).quantize(Decimal('0.1'), rounding=ROUND_HALF_UP)}%"


def aligned_experiments() -> None:
    """E11 and E12, the aligned instances, from their summary.json (never typed by hand)."""
    def summary(name: str) -> dict:
        s = json.loads((ROOT / "experiments" / "results" / name / "summary.json").read_text())
        if not s.get("passed"):
            raise SystemExit(f"pages: {name} did not pass its criterion; the results page says it did")
        return s

    m11 = summary("E11_aligned_conjecture")["metrics"]
    m12 = summary("E12_aligned_fronts")["metrics"]
    lo, hi = m11["crossed_changed_ci95"]
    rows = ["| Experiment | Instances | What is compared | Result |", "|---|--:|---|---|",
            f"| E11, aligned | {m11['aligned_compared']:,} | the least cost at each of "
            f"{m11['aligned_levels_compared']:,} makespans, with and without central flights | "
            f"{m11['aligned_counterexamples']:,} differ |",
            f"| E11, crossed control | {m11['crossed_compared']:,} | the front, with and without central "
            f"flights | {m11['crossed_changed']:,} differ ({percent(m11['crossed_changed_share'])}, 95% "
            f"interval {percent(lo)} to {percent(hi)}) |",
            f"| E12 | {m12['compared']:,} | `zeno`'s front, certified under `T+AL`, against the front of "
            f"all plans | {m12['differences']:,} differ; {m12['certificates_accepted_by_both_checkers']:,} "
            f"certificates accepted by both checkers |",
            "",
            f"The two solvers of E11 disagree on {m11['solver_disagreements']:,} instances, and "
            f"{m11['aligned_unresolved'] + m11['crossed_unresolved']:,} instances of E11 and "
            f"{m12['unresolved']:,} of E12 are left unresolved."]
    (SITE / "_results-aligned.md").write_text("\n".join(rows) + "\n")


def work_bound_experiment() -> None:
    """E13, the work bound, from its summary.json (never typed by hand)."""
    s = json.loads((ROOT / "experiments" / "results" / "E13_work_bound" / "summary.json").read_text())
    if not s.get("passed"):
        raise SystemExit("pages: E13_work_bound did not pass its criterion; the results page says it did")
    m = s["metrics"]
    crossed, before_after = m["by_family"]["crossed"], m["crossed_bracket"]
    exact = crossed["front_exact_now_not_before"]
    lo, hi = exact["wilson95"]
    certs = m["work_certificates"]
    rows = ["| Question | Instances | Result |", "|---|--:|---|",
            f"| Does W ever exceed the fastest makespan of all plans? | {m['resolved']:,} | "
            f"{m['violations']:,} times |",
            f"| Crossed instances whose fastest point `zeno` certifies | {before_after['instances']:,} | "
            f"{before_after['before']['closed']:,} without W, {before_after['after']['closed']:,} with it |",
            f"| Crossed instances whose front becomes exact only with W | {exact['of']:,} | "
            f"{exact['count']:,} ({percent(ratio(exact))}, 95% interval {percent(lo)} to {percent(hi)}) |",
            f"| Aligned instances whose fastest point `zeno` certifies | "
            f"{m['by_family']['aligned']['instances']:,} | "
            f"{m['by_family']['aligned']['certified_before']['count']:,} without W |",
            f"| Certificates with a `work` bound | {certs['written']:,} written | "
            f"{certs['accepted_by_both_checkers']:,} accepted by both checkers |",
            "",
            f"{m['unresolved']:,} of the {m['instances_drawn']:,} instances are left unresolved."]
    (SITE / "_results-work.md").write_text("\n".join(rows) + "\n")


def price_bound_experiment() -> None:
    """E14, the price bound, from its summary.json (never typed by hand)."""
    s = json.loads((ROOT / "experiments" / "results" / "E14_price_bound" / "summary.json").read_text())
    if not s.get("passed"):
        raise SystemExit("pages: E14_price_bound did not pass its criterion; the results page says it did")
    m = s["metrics"]
    crossed, aligned = m["by_family"]["crossed"], m["by_family"]["aligned"]
    certs, t = m["price_certificates"], m["timing"]["crossed"]
    rows = ["| Question | Instances | Result |", "|---|--:|---|",
            f"| Does a certified bound ever exceed the least cost of all plans, central flights included? | "
            f"{m['resolved']:,} ({m['gap_levels_checked']:,} gap levels, {m['fastest_levels_checked']:,} "
            f"fastest levels) | {m['instances_with_violation']:,} instances with a violation |",
            f"| Gaps of crossed instances that `zeno` certifies | {crossed['gaps']:,} gaps of "
            f"{crossed['instances']:,} instances | {crossed['gaps_certified_before']:,} without the price "
            f"bound, {crossed['gaps_certified_after']:,} with it |",
            f"| Crossed instances whose fastest point `zeno` certifies | {crossed['instances']:,} | "
            f"{crossed['fastest_certified_before']:,} without, {crossed['fastest_certified_after']:,} with it |",
            f"| Crossed instances whose front `zeno` reports exact | {crossed['instances']:,} | "
            f"{crossed['exact_before']:,} without, {crossed['exact_after']:,} with it |",
            f"| Aligned instances whose front `zeno` reports exact | {aligned['instances']:,} | "
            f"{aligned['exact_before']:,} without, {aligned['exact_after']:,} with it |",
            f"| Certificates with price bounds | {certs['written']:,} written | "
            f"{certs['accepted_by_both_checkers']:,} accepted by both checkers |",
            f"| Median time of `zeno` on the crossed instances | {crossed['instances']:,} | "
            f"{seconds(1000 * t['median_before_s'])} without, {seconds(1000 * t['median_after_s'])} with it |",
            "",
            f"{m['unresolved']:,} of the {m['instances_drawn']:,} instances are left unresolved."]
    (SITE / "_results-price.md").write_text("\n".join(rows) + "\n")


def ratio(d: dict) -> float:
    """The share of a {'count', 'of', 'share'} record, from its counts when it has them: the stored share
    is rounded to four digits, and rounding it again to one decimal of a percent can be 0.1 off."""
    return d["count"] / d["of"] if d.get("of") and "count" in d else d["share"]


def share(d: dict) -> str:
    """{'share': 0.5508, 'wilson95': [0.5443, 0.5574]} -> '55.1% [54.4, 55.7]'."""
    lo, hi = (percent(x).rstrip("%") for x in d["wilson95"])
    return f"{percent(ratio(d))} [{lo}, {hi}]"


def coverage_experiment() -> None:
    """E15, the coverage map over (n, p, t), from its summary.json (never typed by hand)."""
    s = json.loads((ROOT / "experiments" / "results" / "E15_coverage" / "summary.json").read_text())
    if not s.get("passed"):
        raise SystemExit("pages: E15_coverage did not pass its criterion; the results page says it did")
    m, z = s["metrics"], s["sizes"]
    lim, fams = z["limits"], z["families"]
    order = {"crossed": 0, "aligned": 1, "symmetric": 2}
    names = sorted(fams, key=lambda f: (order[fams[f]["role"]], f))
    crossed = [f for f in names if fams[f]["role"] == "crossed"]
    per_cell = {fams[f]["instances_per_cell"] for f in crossed}
    per_cell_controls = {fams[f]["instances_per_cell"] for f in names if f not in crossed}
    rerun_m = re.search(r"--refine-seconds (\d+)", z["time_limit"])
    if rerun_m is None:
        raise SystemExit("pages: E15 summary.json no longer states the time limit of its rerun")
    rerun_s = rerun_m.group(1)

    design = (f"{m['instances']:,} random instances in {m['cells_filled']:,} cells, "
              f"{'/'.join(map(str, sorted(per_cell)))} per cell for the crossed families and "
              f"{'/'.join(map(str, sorted(per_cell_controls)))} for the controls; grid: {z['grid']}. "
              f"One thread and {lim['refine_seconds']} s of refinement per instance; every certificate "
              f"goes through both checkers, the Lean one with {lim['checker_timeout_s']} s per "
              f"certificate.")

    fam = ["| Family | Kind | Instances | Whole front exact | Fastest point certified | Ran out of time |",
           "|---|---|--:|---|---|--:|"]
    for f in names:
        d = m["by_family"][f]
        fam.append(f"| `{f}` | {fams[f]['role']}, {fams[f]['durations']} | {d['instances']:,} | "
                   f"{share(d['exact'])} | {share(d['fastest_certified'])} | {d['time_limited']:,} |")

    head = " | ".join(f"{fams[f]['durations']}: whole front | fastest point | instances" for f in crossed)
    drv = [f"| Crossed | {head} |", "|---|" + "--:|--:|--:|" * len(crossed)]

    def row(name: str, pick) -> str:
        cells = []
        for f in crossed:
            d = pick(m["margins"][f])
            cells += [percent(ratio(d["exact"])), percent(ratio(d["fastest_certified"])),
                      f"{d['instances']:,}"]
        return f"| {name} | " + " | ".join(cells) + " |"

    drv += [row("t = p", lambda g: g["r"]["0"]),
            row("p divides t", lambda g: g["p_divides_t"]["yes"]),
            row("p does not divide t", lambda g: g["p_divides_t"]["no"])]
    for k in ["1", "2", "3-4", "5-8", "9-16", "17-32", "33+"]:
        drv.append(row(f"{k.replace('-', '–')} point{'' if k == '1' else 's'}",
                       lambda g, k=k: g["front_points"][k]))

    t, c, one = m["truth"]["all"], m["certificates"], m["one_plane"]
    cf = m["crossed"]["closed_form"]["p_divides_t"]
    again = m["time_limit"]["by_family"]
    rerun = sum(v["run_again"] for v in again.values())
    rerun_exact = sum(v["exact_then"] for v in again.values())
    unfinished = c["checker_unfinished"]
    sound = ["| Question | Instances | Result |", "|---|--:|---|",
             f"| Does the flow model of all plans contradict a bound `zeno` certified? | "
             f"{t['sampled']:,} sampled, {t['certified_items_checked']:,} certified bounds | "
             f"{t['contradictions']:,} contradictions |",
             f"| One plane: are `zeno`'s points the front that {{{{< node \"Corollary 5.18\" >}}}} gives? | "
             f"{one['instances']:,} | {one['front_is_corollary_5_18']:,} |",
             f"| Is a fastest point below the work bound? | {m['instances']:,} | "
             f"{len(m['fastest_below_work_bound']):,} |",
             f"| Do the checkers accept `zeno`'s certificates? | {c['written']:,} written | "
             f"`zeno check` {c['accepted_by_zeno_check']:,}, Lean `zeno-check` "
             f"{c['accepted_by_lean_zeno_check']:,}, {len(c['rejected']):,} rejected, {unfinished:,} not "
             f"finished within {lim['checker_timeout_s']} s |",
             f"| Crossed, p divides t: is the fastest point certified? | {cf['instances']:,} | "
             f"{cf['fastest_certified']:,} |",
             f"| Crossed, out of time at {lim['refine_seconds']} s: exact with {rerun_s} s? | "
             f"{rerun:,} run again | {rerun_exact:,} |"]

    def total(pick) -> tuple[int, int]:
        ds = [pick(m["margins"][f]) for f in crossed]
        return sum(d["count"] for d in ds), sum(d["of"] for d in ds)

    def all_or(counts: tuple[int, int], noun: str) -> str:
        k, n = counts
        return f"every one of the {n:,} {noun}" if k == n else f"{k:,} of the {n:,} {noun}"

    eq = total(lambda g: g["r"]["0"]["exact"])
    pdt = (cf["fastest_certified"], cf["instances"])
    patterns = (f"Over the crossed families, when t = p the whole front is exact on "
                f"{all_or(eq, 'instances')}, and when p divides t the fastest point is certified on "
                f"{all_or(pdt, 'instances')}"
                + (", so in every cell of the grid." if eq[0] == eq[1] and pdt[0] == pdt[1] else "."))

    pm, bm = t["plan_missing"], t["bound_missing_only"]
    tail = (f"On the sample, the flow model of all plans (CP-SAT) solved {t['uncertified_instances']:,} "
            f"fronts that `zeno` does not certify. {bm['count']:,} of them ({share(bm)}) lack only the "
            f"bound: `zeno`'s points are the front of all plans. {pm['count']:,} ({share(pm)}) lack a "
            f"plan, at the fastest point in {t['plan_missing_at_the_fastest_point']:,} and in a gap in "
            f"{t['plan_missing_in_a_gap']:,}. Of the {t['uncertified_items_plan']:,} levels where a "
            f"better plan exists, hub flights alone reach it at "
            f"{t['uncertified_items_plan_with_hub_flights_only']:,} of them; the others need central "
            f"flights. Of the {t['fastest_open']:,} sampled fastest points that `zeno` leaves open, "
            f"{t['fastest_open_faster_plan']:,} have a faster plan and {t['fastest_open_no_faster_plan']:,} "
            f"lack only the bound.")

    out = [design, "", "A share reads: percent [95% Wilson interval].", "", *fam, "",
           "The crossed families by t and p, then by the number of points of the front:", "", *drv, "", *sound,
           "", patterns, "", tail]
    (SITE / "_results-coverage.md").write_text("\n".join(out) + "\n")


def one_plane_experiment() -> None:
    """E16, one plane under (H), from its summary.json (never typed by hand)."""
    s = json.loads((ROOT / "experiments" / "results" / "E16_one_plane" / "summary.json").read_text())
    if not s.get("passed"):
        raise SystemExit("pages: E16_one_plane did not pass its criterion; the results page says it did")
    m, z = s["metrics"], s["sizes"]
    fams = z["families"]
    order = {"crossed": 0, "aligned": 1, "symmetric": 2}
    names = sorted(fams, key=lambda f: (order[fams[f]["role"]], f))
    rows = ["| Family | Kind | Instances | Exact before | Exact after | Certificates accepted by both "
            "checkers, after | Median time, before and after (indicative) |", "|---|---|--:|--:|--:|--:|---|"]
    for f in names:
        b, a = m["families"][f]["before"], m["families"][f]["after"]
        both = min(a["cpp_check"].get("accepted", 0), a["lean_check"].get("accepted", 0))
        rows.append(f"| `{f}` | {fams[f]['role']} | {a['instances']:,} | {b['exact']['count']:,} | "
                    f"{a['exact']['count']:,} | {both:,} of {a['certificates']:,} | "
                    f"{seconds(1000 * b['seconds']['median'])}, {seconds(1000 * a['seconds']['median'])} |")
    same = all(v["same"] for v in m["e15_committed"].values())
    mu, tr = m["mutants"], m["truth"]
    rows += ["",
             f"Cells: {z['cells']}. *Before* is the solver of E15"
             + (", and its counts equal E15's committed ones" if same else
                ", and its counts differ from E15's committed ones") + "; *after* is the default command, "
             f"whose certificates use the `odd` bound under `H`.",
             "",
             "| Question | Instances | Result |", "|---|--:|---|",
             f"| Does a checker accept a mutated certificate that must be rejected? | {mu['must_reject']:,} of "
             f"{mu['generated']:,} mutants of {mu['bases']:,} certificates | {mu['unsound_acceptances']:,} "
             f"accepted |",
             f"| Does the flow model of all plans contradict an `odd` bound? | {tr['instances']:,} sampled, "
             f"{tr['items']:,} gaps and fastest points | {len(tr['contradictions']):,} contradictions |"]
    (SITE / "_results-one-plane.md").write_text("\n".join(rows) + "\n")


def run_configs_experiment() -> None:
    """E17, plans with central flights for t = p + 1, from its summary.json (never typed by hand)."""
    s = json.loads((ROOT / "experiments" / "results" / "E17_run_configs" / "summary.json").read_text())
    if not s.get("passed"):
        raise SystemExit("pages: E17_run_configs did not pass its criterion; the results page says it did")
    m, z = s["metrics"], s["sizes"]
    fams = z["families"]
    names = sorted(fams, key=lambda f: (fams[f]["role"] != "crossed", f))
    rows = ["| Family | Kind | Instances | Whole front exact, before → after | Fastest point certified, "
            "before → after | Fronts the new plans change | Certificates that list central flights | "
            "Median time, before → after (indicative) |", "|---|---|--:|--:|--:|--:|--:|---|"]
    total = both = plans = 0
    for f in names:
        F = m["families"][f]
        b, a = F["before"], F["after"]
        total += a["certificates"]
        both += min(a["cpp_check"].get("accepted", 0), a["lean_check"].get("accepted", 0))
        if fams[f]["role"] == "crossed":
            plans += F["run_configurations"]["plans_resimulated"]
        rows.append(f"| `{f}` | {fams[f]['role']} | {a['instances']:,} | {b['certified_exact']['count']:,} → "
                    f"{a['certified_exact']['count']:,} | {b['fastest_certified']['count']:,} → "
                    f"{a['fastest_certified']['count']:,} | {F['transitions']['improved']['count']:,} | "
                    f"{a['certificates_with_central_flights']:,} | {seconds(1000 * b['seconds']['median'])} → "
                    f"{seconds(1000 * a['seconds']['median'])} |")
    same = all(v["same"] for v in m["e15_committed"].values())
    accepted = f"all {total:,}" if both == total else f"{both:,} of {total:,}"
    rows += ["",
             f"Cells: {z['cells'].replace('>=', '≥')}. *Before* is `--switches run-configs=off`, the solver of E15"
             + (", and its counts equal E15's committed ones" if same else
                ", and its counts differ from E15's committed ones") + "; *after* is the default command. "
             f"A front counts as exact when `zeno` reports it exact and both checkers accept its certificate; "
             f"they accept {accepted} certificates of the after arm.",
             "",
             "| Question | Instances | Result |", "|---|--:|---|"]
    for f in names:
        if f not in m["truth"]:
            continue
        b, a = m["truth"][f]["before"], m["truth"][f]["after"]
        rows.append(f"| Are the points the front of all plans, central flights included (flow model, `{f}`)? | "
                    f"{a['instances']:,} sampled | before {b['true_front']['count']:,}, "
                    f"after {a['true_front']['count']:,} |")
    contra = sum(len(m["truth"][f][arm]["contradictions"]) for f in m["truth"] for arm in ("before", "after"))
    items = sum(sum(m["truth"][f][arm]["items"].values()) for f in m["truth"] for arm in ("before", "after"))
    mu = m["mutants"]
    rows += [f"| Does the flow model contradict a certified gap or fastest point, in either arm? | "
             f"{items:,} gaps and fastest points | {contra:,} contradictions |",
             f"| Does a plan fail a simulator written in the experiment, which knows the central flights? | "
             f"{plans:,} plans of the crossed families | " + ("none" if m["problems"] == 0 else
                                                              f"{m['problems']:,} problems") + " |",
             f"| Does a checker accept a mutated certificate that must be rejected? | {mu['must_reject']:,} of "
             f"{mu['generated']:,} mutants of {mu['bases']:,} certificates that list central flights | "
             f"{mu['unsound_acceptances']:,} accepted |"]
    (SITE / "_results-run-configs.md").write_text("\n".join(rows) + "\n")


def price_program_experiment() -> None:
    """E19, the linear program of the prices, from its summary.json and those of E15 to E17 (never typed
    by hand)."""
    results = ROOT / "experiments" / "results"
    s = json.loads((results / "E19_price_program" / "summary.json").read_text())
    if not s.get("passed"):
        raise SystemExit("pages: E19_price_program did not pass its criterion; the results page says it did")
    m, z = s["metrics"], s["sizes"]
    e15, e18 = m["e15"], m["e18"]

    def arrow(F: dict, key: str) -> str:
        return f"{percent(ratio(F['before'][key]))} → {percent(ratio(F['after'][key]))}"

    def times(F: dict, q: str) -> str:
        return f"{seconds(1000 * F['before']['seconds'][q])} → {seconds(1000 * F['after']['seconds'][q])}"

    fams = e15["by"]["family"]
    rows = ["| E15's crossed instances | Instances | Whole front exact, before → after | Fastest point certified, "
            "before → after | Gaps certified, before → after | Median time, before → after | "
            "95% quantile of the time, before → after |", "|---|--:|--:|--:|--:|--:|--:|"]
    groups = [(f"`{f}`", fams[f]) for f in sorted(fams)]
    groups += [("both families", e15["all"]), ("both, two planes or more", e15["two_planes_or_more"])]
    for name, F in groups:
        rows.append(f"| {name} | {F['instances']:,} | {arrow(F, 'exact')} | {arrow(F, 'fastest_certified')} | "
                    f"{arrow(F, 'gaps_certified')} | {times(F, 'median')} | {times(F, 'p95')} |")

    # The before arm is today's solver without the program: E15's counts plus what E16 and E17 added.
    old15 = json.loads((results / "E15_coverage" / "summary.json").read_text())["metrics"]["by_family"]
    e16 = json.loads((results / "E16_one_plane" / "summary.json").read_text())["metrics"]["families"]
    e17 = json.loads((results / "E17_run_configs" / "summary.json").read_text())["metrics"]["families"]
    added = all(fams[f]["before"]["exact"]["count"] == old15[f]["exact"]["count"]
                + e16[f]["after"]["exact"]["count"] - e16[f]["before"]["exact"]["count"]
                + e17[f]["after"]["certified_exact"]["count"] - e17[f]["before"]["certified_exact"]["count"]
                for f in fams)
    certs = [e15["certificates"], e18["certificates"]]
    total = sum(c["certificates"] for c in certs)
    both = sum(min(c["cpp"].get("accepted", 0), c["lean"].get("accepted", 0)) for c in certs)
    accepted = f"all {total:,}" if both == total else f"{both:,} of {total:,}"
    rows += ["", f"{e15['instances']:,} instances: E15's {z['e15']['draws_per_cell']} draws in each of its "
             f"{z['e15']['cells_per_family']} cells, on its two crossed families. *Before* is "
             f"`{z['arms']['before']}`, the supergradient ascent alone"
             + (": its whole fronts exact are E15's, plus those that the one-plane bound (E16) and the run "
                "configurations (E17) added" if added else "") + "; *after* is the default command. "
             f"Both checkers accept {accepted} certificates that the after arm writes, on these instances and "
             "on E18's. The times are one run per arm on a shared machine: indicative.", ""]

    by = e15["by"]
    rows += ["| By | Instances | Whole front exact, before → after |", "|---|--:|--:|"]
    for key, label in (("n", "n"), ("p", "p")):
        for v in sorted(by[key], key=int):
            rows.append(f"| ${label} = {v}$ | {by[key][v]['instances']:,} | {arrow(by[key][v], 'exact')} |")

    names = {"a": "a: the flow model of all plans has a better plan", "b1": "b1: prices of Proposition 3.8 exist",
             "b2": "b2: prices exist on the instance's own central table only", "b3": "b3: the fractional flow model only",
             "c": "c: beyond the fractional flow model", "d": "d: undecided", "unknown": "not an item of E18"}
    if set(e18["by_class"]) - set(names):
        raise SystemExit(f"pages: E19 has E18 classes this page does not name: {set(e18['by_class']) - set(names)}")
    same = e18["before_arm_differs_from_e18_items"] == 0
    rows += ["", "| Items that `zeno` left uncertified on E18's instances, by E18's class | Items | Certified after |",
             "|---|--:|--:|"]
    for k, d in e18["by_class"].items():
        if d["of"]:
            rows.append(f"| {names[k]} | {d['of']:,} | {d['count']:,} |")
    fr = e18["fronts"]["both"]
    b, a = fr["before"]["exact"]["count"], fr["after"]["exact"]["count"]
    rows += ["", f"{e18['instances']:,} instances, those of E18. The before arm leaves "
             + (f"uncertified exactly E18's {e18['uncertified_items_before']:,} items" if same else
                f"{e18['uncertified_items_before']:,} items uncertified, not exactly E18's")
             + f". Whole fronts exact: {b:,} before, {a:,} after.", ""]

    tl, mu = m["time_limited"], m["mutants"]
    rows += ["E18's instances are draws of E15's cells, so the questions count them in both parts.", "",
             "| Question | Instances, both parts | Result |", "|---|--:|---|",
             f"| Is an item certified after one where the flow model of all plans has a better plan (E18's class a)? | "
             f"{e18['by_class']['a']['of']:,} items of class a | {len(m['contradictions']):,} |",
             f"| Where neither run reached the time limit, do the arms differ in their points, or does an item "
             f"certified before lose its certificate after? | {e15['instances'] + e18['instances'] - tl['instances']:,} | "
             f"{m['problems_count'] + m['lost_items_count']:,} |",
             f"| Where a run reached the time limit (`--refine-seconds`), do they? | {tl['instances']:,} | "
             f"{len(tl['different_points']):,} with different points; {len(tl['lost_items']):,} items certified "
             "before only |",
             f"| Does a checker accept a mutated certificate that must be rejected? | {mu['must_reject']:,} of "
             f"{mu['generated']:,} mutants of {mu['bases']:,} certificates with the program's prices | "
             f"{len(mu['unsound_acceptances']):,} accepted |",
             f"| Does an instance fail? | {e15['instances'] + e18['instances']:,} | {m['failed']:,} |"]
    (SITE / "_results-price-program.md").write_text("\n".join(rows) + "\n")


def price_central_experiment() -> None:
    """E20, the price bound on the instance's central flights, from its summary.json (never typed by
    hand)."""
    s = json.loads((ROOT / "experiments" / "results" / "E20_price_central" / "summary.json").read_text())
    if not s.get("passed"):
        raise SystemExit("pages: E20_price_central did not pass its criterion; the results page says it did")
    m, z = s["metrics"], s["sizes"]
    e15, e18 = m["e15"], m["e18"]

    def arrow(F: dict, key: str) -> str:
        return f"{percent(ratio(F['before'][key]))} → {percent(ratio(F['after'][key]))}"

    rows = ["| E15's crossed instances | Instances | Whole front exact, before → after | Fastest point certified, "
            "before → after | Gaps certified, before → after |", "|---|--:|--:|--:|--:|"]
    fams = e15["by"]["family"]
    groups = [(f"`{f}`", fams[f]) for f in sorted(fams)]
    groups += [("both families", e15["all"]), ("both, two planes or more", e15["two_planes_or_more"])]
    by_r = e15["by"]["r = t - p"]
    groups += [(f"both, $t - p = {r}$", by_r[r]) for r in sorted(by_r, key=int)]
    for name, fr in groups:
        rows.append(f"| {name} | {fr['before']['exact']['of']:,} | {arrow(fr, 'exact')} | "
                    f"{arrow(fr, 'fastest_certified')} | {arrow(fr, 'gaps_certified')} |")

    rows += ["", "| E18's instances | Instances | Whole front exact, before → after |", "|---|--:|--:|"]
    for f in sorted(k for k in e18["fronts"] if k != "both"):
        fr = e18["fronts"][f]
        rows.append(f"| `{f}` | {fr['before']['exact']['of']:,} | {arrow(fr, 'exact')} |")
    fr = e18["fronts"]["both"]
    rows.append(f"| both | {fr['before']['exact']['of']:,} | {arrow(fr, 'exact')} |")

    certs = [e15["certificates"], e18["certificates"]]
    total = sum(c["certificates"] for c in certs)
    both = sum(min(c["cpp"].get("accepted", 0), c["lean"].get("accepted", 0)) for c in certs)
    accepted = f"all {total:,}" if both == total else f"{both:,} of {total:,}"
    b2 = e18["by_class"]["b2"]
    mutants = m["mutants"]
    unfinished = sum(x.get("cpp_unfinished", 0) + x.get("lean_unfinished", 0)
                     for x in mutants["by_mutation"].values())
    if mutants["unsound_acceptances"] or mutants["checkers_disagree"] or unfinished:
        raise SystemExit("pages: E20 has mutants accepted, undecided or judged differently; the page says none")
    rows += ["", f"*Before* is `{z['arms']['before']}`; *after* is {z['arms']['after']}. E15's instances: "
             f"{z['e15']['draws_per_cell']} draws in each of its {z['e15']['cells_per_family']} cells, on its two "
             f"crossed families. Of E18's class b2, the items whose prices exist only on the instance's own "
             f"central table, {b2['count']:,} of {b2['of']:,} are certified after. Both checkers accept "
             f"{accepted} certificates that the after arm writes; of {mutants['generated']:,} mutated certificates, "
             f"both reject the {mutants['must_reject']:,} that must be rejected.", ""]
    (SITE / "_results-price-central.md").write_text("\n".join(rows) + "\n")


def thread_configs_experiment() -> None:
    """E21, the thread configurations for t >= p + 2, from its summary.json (never typed by hand)."""
    s = json.loads((ROOT / "experiments" / "results" / "E21_thread_configs" / "summary.json").read_text())
    if not s.get("passed"):
        raise SystemExit("pages: E21_thread_configs did not pass its criterion; the results page says it did")
    m = s["metrics"]
    A, B = m["A_e18_class_a"], m["B_e15_cells"]
    ch, mu = B["checks"], m["mutants"]
    if (m["problems"] or m["contradictions"] or m["instances_failed"] or m["finished_search_and_a_plan_missing"]
            or mu["unsound_acceptances"] or mu["checker_disagreements"]
            or ch["certificate_without_exact"] or ch["exact_without_certificate"]
            or ch["cpp"].get("accepted", 0) != ch["certificates"]
            or ch["lean"].get("accepted", 0) != ch["certificates"]):
        raise SystemExit("pages: E21 has a problem, a contradiction, a failed instance, a mutant accepted or a "
                         "certificate rejected; the page says none")

    def arrow(F: dict, key: str) -> str:
        return f"{percent(ratio(F['before'][key]))} → {percent(ratio(F['after'][key]))}"

    rows = ["| E15's crossed instances, $t \\ge p + 2$ | Instances | Whole front exact, before → after | "
            "Fastest point certified, before → after | Gaps certified, before → after | Fronts that change |",
            "|---|--:|--:|--:|--:|--:|"]
    groups = [(f"`{f}`", B["by_family"][f]) for f in sorted(B["by_family"])]
    groups += [("both families", B["all"]), ("both, two planes or more", B["two_planes_or_more"])]
    groups += [(f"both, $t - p = {r}$", B["by_r"][r]) for r in sorted(B["by_r"], key=int)]
    for name, F in groups:
        rows.append(f"| {name} | {F['instances']:,} | {arrow(F, 'exact')} | {arrow(F, 'fastest_certified')} | "
                    f"{arrow(F, 'gaps_certified')} | {F['fronts_changed']['count']:,} |")

    rows += ["", "| $t - p$ | Searched | Finished within the work limit | Stopped at the work limit | "
             "With sets of routes left unfinished | Seconds of the search, median (indicative) |", "|--:|--:|--:|--:|--:|--:|"]
    for r in sorted(B["by_r"], key=int):
        S = B["by_r"][r]["search"]
        rows.append(f"| {r} | {S['searched']['count']:,} | {S['finished']['count']:,} | "
                    f"{S['stopped_at_the_work_limit']['count']:,} | {S['with_sets_left_unfinished']['count']:,} | "
                    f"{seconds(1000 * S['seconds_when_searched']['median'])} |")

    rows += ["", "| E18's items that lacked a plan | Items | Plan found | Of which certified |", "|---|--:|--:|--:|"]
    items = [("all", A["all"])] + [(f"`{f}`", A["by_family"][f]) for f in sorted(A["by_family"])]
    items += [(f"$t - p = {r}$", A["by_r"][r]) for r in sorted(A["by_r"], key=int)]
    items += [(k, A["by_position"][k]) for k in ("fastest point", "first gap", "later gaps")]
    for name, F in items:
        rows.append(f"| {name} | {F['items']:,} | {F['recovered']['count']:,} | "
                    f"{F['of_which_certified']['count']:,} of {F['of_which_certified']['of']:,} |")

    fr, tl, lim = A["fronts"], m["time_limited"], s["sizes"]["limits"]
    truth = "; ".join(f"`{f}` {m['truth'][f]['before']['true_front']['count']:,} → "
                      f"{m['truth'][f]['after']['true_front']['count']:,} of {m['truth'][f]['after']['instances']:,}"
                      for f in sorted(m["truth"]))
    left = sum(A["all"]["not_recovered"].values())
    if set(A["all"]["not_recovered"]) - {"10 times the limits"}:
        raise SystemExit("pages: E21 has items that ten times the limits do not find; the page says they do")
    rs = sorted((r for r in m["truth_by_r"] if any(v["after"]["of"] for v in m["truth_by_r"][r].values())), key=int)
    small = ", ".join(rs[:-1]) + " and " + rs[-1] if len(rs) > 1 else rs[0]
    sr = B["second_runs"]
    rows += ["",
             f"*Before* is `--switches thread-configs=off`; *after* is the default command, with the work limits "
             f"`threadWork` {lim['thread_work']:,} and `threadSetWork` {lim['thread_set_work']:,}. E15's instances: "
             f"its crossed cells with $t \\ge p + 2$, {B['all']['instances']:,} instances; with one plane nothing is "
             f"searched. Of the {fr['with_an_item_of_class_a']:,} fronts of E18 that lacked a plan, "
             f"{fr['every_plan_recovered']:,} have every plan after, and {fr['certified_after']:,} are certified "
             f"({fr['certified_before']:,} before); the {left:,} items still missing are found with ten times both "
             f"limits. Points that are the front of all plans (flow model, small instances with $t - p$ of {small}), "
             f"before → after: {truth}; no contradiction. Both checkers accept all {ch['certificates']:,} "
             f"certificates of the after arm, {ch['with_a_thread_configuration_that_flies_central']:,} of which list "
             f"the central flights of a thread configuration; of {mu['generated']:,} mutated certificates, both "
             f"reject the {mu['must_reject']:,} that must be rejected. {sr['plans_resimulated']:,} plans of "
             f"{sr['instances']:,} second runs pass a simulator written in the experiment, and each second run "
             f"repeats the first. {tl['instances']:,} instances reached `--refine-seconds`; the "
             f"{tl['differences']:,} differences between the arms on them are counted apart.", ""]
    (SITE / "_results-thread-configs.md").write_text("\n".join(rows) + "\n")


def split_experiment() -> None:
    """E22, trees of case splits on the landings (the kind split), from its summary.json (never typed by hand)."""
    s = json.loads((ROOT / "experiments" / "results" / "E22_split" / "summary.json").read_text())
    if not s.get("passed"):
        raise SystemExit("pages: E22_split did not pass its criterion; the results page says it did")
    m = s["metrics"]
    it, fr, tr, mu, fx = m["items"], m["fronts"], m["trees"], m["mutants"], m["fixed_case"]
    ce = fr["certificates"]
    if (m["problems_count"] or m["failed"] or m["rejected_certificates"] or m["fronts_exact_and_certificate_disagree"]
            or mu["unsound_acceptances"] or mu["checkers_disagree"]
            or not (ce["written"] == ce["accepted_by_both"] == ce["with_the_kind"] == fr["exact_with_the_trees"]["count"])
            or tr["accepted_by_zeno"]["count"] != tr["accepted_by_zeno"]["of"]
            or it["closed_by_a_tree"]["count"] != it["states"].get("tree")
            or sum(it["states"].values()) != it["e18_class_c_gaps"]):
        raise SystemExit("pages: E22 has a problem, a failed instance, a certificate or a tree rejected, or a mutant "
                         "accepted or judged differently; the page says none")
    if not (fx["cpp"] and fx["lean"] and fx["with"]["exact"] and fx["with"]["certified_gaps"] == fx["with"]["gaps"]):
        raise SystemExit("pages: E22's fixed case is not certified with its trees; the page says it is")
    if any(v for k, v in it["states"].items() if k not in ("tree", "no tree")):
        raise SystemExit("pages: E22 has gaps whose points changed or that are certified without a tree; the page says none")
    why = it["not_closed_why"]
    if any(not k.startswith("a fractional plan with whole numbers of landings") for k in why):
        raise SystemExit("pages: E22 has a gap left without a tree for another reason; the page gives only one")

    rows = ["| Gaps of E18's class c | Gaps | Closed by a tree [95% interval] |", "|---|--:|--:|"]
    groups = [("both families", it["closed_by_a_tree"])]
    groups += [(f"`{f}`", it["by_family"][f]) for f in sorted(it["by_family"])]
    for key in ("by_r", "by_p", "by_n"):
        for g in sorted(it[key], key=lambda k: int(k.split("=")[1])):
            name = g.replace("r = ", "t - p = ")
            groups.append((f"${name}$", it[key][g]))
    for name, d in groups:
        rows.append(f"| {name} | {d['of']:,} | {share(d)} |")

    e18 = it["against_e18"]
    rows += ["", "| E18's diagnosis of the gap | Gaps | Closed by a tree |", "|---|--:|--:|"]
    for key, name in (("e18_one_split_on_landings_with_prices", "one split on the landings of a city, prices in both cases"),
                      ("e18_no_such_split", "no such split"),
                      ("e18_some_split_with_prices_of_its_four_kinds", "one split of any of its four kinds, prices in both cases"),
                      ("e18_none_of_its_four_kinds", "no such split of any of its four kinds")):
        d = e18[key]
        rows.append(f"| {name} | {d['of']:,} | {d['count']:,} ({percent(ratio(d))}) |")

    e8 = s["sizes"]["mutants"]["mutations"][:7]
    labels = {"drop-T": "the token `T` removed", "drop-charges": "the charges of a leaf dropped",
              "halve-prices": "the prices of a leaf halved", "double-denominator": "the denominator of a leaf doubled",
              "swap-cases": "the two cases of a branch swapped", "shift-branch": "the number of a branch moved by one",
              "prune-case": "a branch replaced by one of its cases", "shift-level": "the level lowered by one"}
    bm = mu["by_mutation"]
    if set(bm) - set(e8) - set(labels) or any(v.get("cpp_rejected", 0) != v.get("lean_rejected", 0) for v in bm.values()):
        raise SystemExit("pages: E22 has a mutation the page does not name, or the checkers reject different counts")
    rows += ["", "| Mutation | Mutants | Must be rejected | Rejected by both checkers |", "|---|--:|--:|--:|"]
    tot = lambda ks, f: sum(bm.get(k, {}).get(f, 0) for k in ks)
    rows.append(f"| E8's seven (a point dropped, a cost or a makespan lowered, a leg shifted, a passenger changed, "
                f"an assumption dropped, a gap weakened to `relaxed`) | {tot(e8, 'mutants'):,} | "
                f"{tot(e8, 'must_reject'):,} | {tot(e8, 'cpp_rejected'):,} |")
    for k, name in labels.items():
        rows.append(f"| {name} | {tot([k], 'mutants'):,} | {tot([k], 'must_reject'):,} | {tot([k], 'cpp_rejected'):,} |")

    weak = bm["weaken-gap"]["cpp_rejected"] - bm["weaken-gap"]["must_reject"]
    if tot(e8, "cpp_rejected") - tot(e8, "must_reject") != weak:
        raise SystemExit("pages: E22 rejects E8 mutants beyond the weakened gaps; the page names only those")
    left = sum(why.values())
    limit = sum(v for k, v in why.items() if "limit" in k)
    one = tr["cities_split"].get("1", 0)
    ex = fr["exact_with_the_trees"]
    fams = "; ".join(f"`{f}` {d['count']:,} of {d['of']:,}" for f, d in sorted(fr["by_family"].items()))
    w, wo = fx["with"], fx["without"]
    sz = s["sizes"]["fixed_case"]
    rows += ["",
             f"Items: the {it['e18_class_c_gaps']:,} gaps of E18's class c, on {it['fronts']:,} fronts, solved again by "
             f"E15's command; none is certified without a tree. `zeno` accepts all {tr['accepted_by_zeno']['count']:,} "
             f"trees that the search returns. The other {left:,} gaps have no tree: at each the search ends at a "
             f"fractional plan whose numbers of landings are whole in every city it may split on ({limit:,} of them "
             f"also met the limit on the programs). {one:,} trees split on one city, the others on 2 to "
             f"{max(int(k) for k in tr['cities_split'])}; a tree has {tr['leaves']['median']} cases at the median, "
             f"{tr['leaves']['p90']} at the 90% quantile and {tr['leaves']['max']} at most; the search of a gap takes "
             f"{tr['programs_per_gap']['median']} linear programs and {seconds(1000 * tr['seconds_per_gap']['median'])} "
             f"at the median (indicative). Whole fronts exact: {fr['exact_before']:,} without the trees, "
             f"{ex['count']:,} of {ex['of']:,} ({percent(ratio(ex))}) with them ({fams}). Both checkers accept all "
             f"{ce['written']:,} certificates, {ce['with_the_kind_and_a_central_block']:,} of which list central "
             f"flights; of {mu['generated']:,} mutated certificates, from {mu['bases']:,} of them, both reject the "
             f"{mu['must_reject']:,} that must be rejected. A mutated tree must be rejected when it no longer reaches "
             f"the cost of its gap, by a third evaluation written in the experiment. Beyond those, both also reject "
             f"the {weak:,} gaps weakened to `relaxed`, which the experiment does not require.",
             "",
             f"The fixed case `{fx['name']}` ($n = {sz['n']}$, $t = {sz['t']}$, $p = {sz['p']}$, a map with "
             f"durations in the hundreds) is beyond these sizes. It has {w['points']} points; without trees "
             f"{wo['certified_gaps']} of its {wo['gaps']} gaps are certified, and with its {fx['trees']} trees "
             f"({w['cases']} cases, found by the same search with longer limits) all {w['gaps']}: the front is exact, "
             f"assuming `T`. `zeno check` accepts the certificate in {fx['cpp_seconds']} s and the Lean `zeno-check` "
             f"in {fx['lean_seconds']} s.", ""]
    (SITE / "_results-split.md").write_text("\n".join(rows) + "\n")


def ablation() -> None:
    """The optimisation switches of the symmetric solver, from bench/ablation (never typed by hand):
    the speed-up of a variant over a base, geometric mean over the instances that take at least 0.5 s
    with every switch off, as bench/ablation/README.md computes it."""
    folder = ROOT / "bench" / "ablation" / MACHINE

    def speedups(results: list[dict], base: str, variant: str, key: str) -> list[tuple[float, str]]:
        return [(r["variants"][base][key] / r["variants"][variant][key], r["instance"]) for r in results
                if r["variants"][base]["status"] == "ok" and r["variants"][variant]["status"] == "ok"
                and r["variants"]["off"]["wall_median"] >= 0.5]

    def row(name: str, results: list[dict], base: str, variant: str) -> str:
        wall, cpu = (speedups(results, base, variant, k) for k in ("wall_median", "cpu_median"))
        gmean = lambda xs: math.exp(sum(math.log(x) for x, _ in xs) / len(xs))
        top, where = max(wall)
        return f"| {name} | {len(wall)} | {gmean(wall):.2f}x | {gmean(cpu):.2f}x | {top:.1f}x (`{where}`) |"

    sym = json.loads((folder / "2026-11-29-symmetric.json").read_text())
    tm = json.loads((folder / "2026-11-29-table-merge.json").read_text())
    rows = ["| Switch | Instances | Wall | CPU | Largest, wall |", "|---|--:|--:|--:|---|"]
    for v in sym["manifest"]["variants"]:
        if v != "off":
            rows.append(row("every switch on" if v == "on" else f"`{v}` alone", sym["results"], "off", v))
    rows.append(row("`table-merge`, as shipped with against without", tm["results"],
                    "default-without-table-merge", "default"))
    dates = sorted({m["manifest"]["date"][:10] for m in (sym, tm)})
    rows += ["", f"Recorded {', '.join(dates)} on an Apple M4 Max shared with other jobs. "
             f"Source: `bench/ablation/{MACHINE}/`."]
    (SITE / "_results-ablation.md").write_text("\n".join(rows) + "\n")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--zeno", type=Path, help="path of a built zeno (default: build/*/zeno)")
    a = ap.parse_args()
    (SITE / "solver").mkdir(exist_ok=True)
    (SITE / "instances").mkdir(exist_ok=True)
    results()
    aligned_experiments()
    work_bound_experiment()
    price_bound_experiment()
    coverage_experiment()
    one_plane_experiment()
    run_configs_experiment()
    price_program_experiment()
    price_central_experiment()
    thread_configs_experiment()
    split_experiment()
    ablation()
    zeno_help(a.zeno)
    certificate_format()
    suites()
    pddl(a.zeno)
    print("pages: results, help, certificate format, suites and PDDL written")


if __name__ == "__main__":
    main()
