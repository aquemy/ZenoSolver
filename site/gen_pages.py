#!/usr/bin/env python3
"""Generate the data-driven partials of the website (everything but the blueprint).

    python3 site/gen_pages.py [--zeno build/release/zeno]

* `site/_results-*.md`: the figures of the results page, computed from the committed baselines
  (`bench/baselines/*/apple-m4-max/*.json`) and, for the aligned experiments, from
  `experiments/results/E1[1-4]_*/summary.json`, never typed by hand;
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
    for name, what in sets:
        ctx, b = load("lean", name)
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
            text = subprocess.run([str(c), "--help"], capture_output=True, text=True, check=True).stdout
            target.write_text("```text\n$ zeno --help\n" + text.rstrip() + "\n```\n")
            print(f"pages: zeno --help from {c}")
            return
    if not target.exists():
        raise SystemExit("pages: no built zeno and no committed solver/_zeno-help.md")
    print("pages: no built zeno; keeping solver/_zeno-help.md")


def certificate_format() -> None:
    text = (ROOT / "doc" / "certificate-format.md").read_text().splitlines()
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
            f"{exact['count']:,} ({percent(exact['share'])}, 95% interval {percent(lo)} to {percent(hi)}) |",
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
    ablation()
    zeno_help(a.zeno)
    certificate_format()
    suites()
    pddl(a.zeno)
    print("pages: results, help, certificate format, suites and PDDL written")


if __name__ == "__main__":
    main()
