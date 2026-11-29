#!/usr/bin/env python3
"""Ablation benchmark: time each algorithmic optimisation of zeno alone, against
all of them off, over one-parameter sweeps, and check that no variant changes
the front.

Variants are sets of switches as `zeno --switches` takes them. By default:
`off` (all=off, the reference), one variant per switch named with --item
(all=off,<switch>=on), `on` (every switch on) and `default` (the switches as
shipped, which may leave some off).
Add others with --variant NAME=SWITCHES.

For every instance of every suite and every variant:
  - one checked run with --certificate, whose certificate `zeno check` must
    accept (symmetric instances, and non-symmetric ones whose front is exact);
  - --repetitions timed runs without a certificate (writing one builds plans):
    median, minimum and maximum wall time, median CPU time, peak RSS, and the
    statistics printed by --stats.

Optimality, against the reference variant:
  - symmetric instances: the front must be identical;
  - non-symmetric instances: when both brackets are exact, identical fronts;
    otherwise no achieved point of one variant may lie in a gap (or below the
    fastest makespan) that the other certified.

Writes a JSON file (results and a manifest: commit, machine, options) and a
Markdown summary, one table per suite, with the speed-up of each variant over
the reference.

Example:
  bench/tools/ablation.py --exe build/release/zeno \\
      --suite bench/instances/sweep-sym-t.txt --item forest-prune --item thread-pool \\
      --repetitions 3 --timeout 120 --out ablation.json --summary ablation.md
"""

import argparse
import datetime
import json
import os
import platform
import re
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run_suite import read_suite  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]


def run_measured(cmd, timeout):
    """Run cmd once; return (status, wall_s, cpu_s, peak_rss_bytes, stdout, stderr).

    The child is reaped with wait4, so its CPU time and peak RSS are its own;
    both streams go to temporary files, so large outputs cannot block it.
    """
    with tempfile.TemporaryFile(mode="w+") as out, tempfile.TemporaryFile(mode="w+") as err:
        start = time.perf_counter()
        proc = subprocess.Popen(cmd, stdout=out, stderr=err)
        deadline = start + timeout
        while True:
            pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid != 0:
                break
            if time.perf_counter() > deadline:
                proc.kill()
                os.wait4(proc.pid, 0)
                proc.returncode = -9  # already reaped
                return "timeout", float(timeout), None, None, "", ""
            time.sleep(0.001)
        wall = time.perf_counter() - start
        proc.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0)
        err.seek(0)
        stdout, stderr = out.read(), err.read()
    rss = usage.ru_maxrss if sys.platform == "darwin" else usage.ru_maxrss * 1024
    return ("ok" if proc.returncode == 0 else "error"), wall, usage.ru_utime + usage.ru_stime, rss, stdout, stderr


def parse_front(stdout):
    """(cost, makespan) lines of zeno's front, as a sorted tuple."""
    points = []
    for line in stdout.splitlines():
        parts = line.split()
        if len(parts) >= 2 and parts[0].lstrip("-").isdigit() and parts[1].lstrip("-").isdigit():
            points.append((int(parts[0]), int(parts[1])))
    return tuple(sorted(points))


NUMBER = r"([0-9.e+-]+)"


def parse_stats(stderr):
    """The counters zeno prints with --stats, and the bracket of a non-symmetric instance."""
    s = {}
    m = re.search(r"settled: bracket (\d+), pairs (\d+), chains (\d+), monotone (\d+), exact (\d+)", stderr)
    if m:
        s.update(zip(["bracket", "pairs", "chains", "monotone", "exact_calls"], map(int, m.groups())))
    m = re.search(r"work: (\d+) states, (\d+) relaxations", stderr)
    if m:
        s["states"], s["relaxations"] = map(int, m.groups())
    m = re.search(rf"seconds: table {NUMBER}, bracket {NUMBER}, chains {NUMBER}, exact {NUMBER}, plans {NUMBER}", stderr)
    if m:
        s.update(zip(["s_table", "s_bracket", "s_chains", "s_exact", "s_plans"], map(float, m.groups())))
    m = re.search(r"gap proofs:(.*)", stderr)
    if m:
        words = m.group(1).split()
        s["gap_proofs"] = {words[i]: int(words[i + 1]) for i in range(0, len(words) - 1, 2)}
    m = re.search(r"non-symmetric instance: (\d+) achieved points; fastest makespan (.*?); (\d+) of (\d+) gaps certified; the front is (exact|a bracket)", stderr)
    if m:
        s["ns"] = {
            "achieved": int(m.group(1)),
            "fastest_certified": m.group(2) == "certified",
            "gaps_certified": int(m.group(3)),
            "gaps": int(m.group(4)),
            "exact": m.group(5) == "exact",
            # gaps that are not certified, as (makespan of upper[i], makespan of upper[i + 1])
            "uncertified": [tuple(map(int, g)) for g in re.findall(r"(?:open|unproved) gap between makespans (\d+) and (\d+)", stderr)],
        }
    return s


def consistent_brackets(front_a, ns_a, front_b):
    """No achieved point of b lies in a gap of a that a certified, nor below a's certified fastest makespan."""
    ups = sorted(front_a, key=lambda p: p[1])  # by increasing makespan, decreasing cost
    uncertified = set(ns_a["uncertified"])
    for c, m in front_b:
        if ns_a["fastest_certified"] and m < ups[0][1]:
            return False
        for i in range(len(ups) - 1):
            if (ups[i][1], ups[i + 1][1]) in uncertified:
                continue
            if m < ups[i + 1][1] and c < ups[i][0]:
                return False
    return True


def check_certificate(exe, args, extra, timeout):
    """Run once with a certificate and check it; returns (status, detail).

    Status: accepted, rejected (with the checker's first line), bracket (no
    certificate: the front has open gaps), error, or timeout (of the solver
    or of the checker)."""
    with tempfile.TemporaryDirectory() as tmp:
        cert = Path(tmp) / "front.cert"
        try:
            proc = subprocess.run([exe] + extra + args + ["--certificate", str(cert)], capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return "timeout", "solver"
        if proc.returncode != 0:
            if "no certificate: the front is a bracket" in proc.stderr:
                return "bracket", ""
            return "error", proc.stderr.strip().splitlines()[-1] if proc.stderr.strip() else "non-zero exit"
        try:
            check = subprocess.run([exe, "check", str(cert)], capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return "timeout", "checker"
        first = check.stdout.strip().splitlines()[0] if check.stdout.strip() else ""
        return ("accepted" if check.returncode == 0 else "rejected"), first


def git_commit():
    try:
        return subprocess.run(["git", "-C", str(ROOT), "rev-parse", "--short", "HEAD"], capture_output=True, text=True).stdout.strip()
    except OSError:
        return "unknown"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--exe", required=True, help="zeno executable")
    parser.add_argument("--suite", action="append", required=True, help="suite file, `name|arguments` lines (repeatable)")
    parser.add_argument("--item", action="append", default=[], help="a switch to time alone (repeatable)")
    parser.add_argument("--variant", action="append", default=[], help="extra variant NAME=SWITCHES (repeatable)")
    parser.add_argument("--no-default-variants", action="store_true", help="only the --variant ones; the first is the reference")
    parser.add_argument("--args", default="", help="extra zeno arguments for every run (e.g. '--threads 8 --refine-seconds 60')")
    parser.add_argument("--repetitions", type=int, default=3)
    parser.add_argument("--timeout", type=float, default=120.0, help="seconds per run")
    parser.add_argument("--no-certificates", action="store_true", help="skip the checked certificate runs")
    parser.add_argument("--machine", default=platform.node().split(".")[0])
    parser.add_argument("--out", required=True, help="JSON results")
    parser.add_argument("--summary", help="Markdown summary")
    opts = parser.parse_args()

    variants = []
    if not opts.no_default_variants:
        variants.append(("off", "all=off"))
        variants += [(item, f"all=off,{item}=on") for item in opts.item]
        variants.append(("on", "all=on"))
        variants.append(("default", ""))  # the switches as shipped
    for v in opts.variant:
        name, _, switches = v.partition("=")
        variants.append((name, switches))
    reference = variants[0][0]

    exe = str(Path(opts.exe).resolve())
    extra = opts.args.split()
    results = []
    for suite in opts.suite:
        suite_name = Path(suite).stem
        for name, args in read_suite(suite):
            per_variant = {}
            for vname, switches in variants:
                cmd_args = args + (["--switches", switches] if switches else []) + extra
                runs = []
                for _ in range(opts.repetitions):
                    status, wall, cpu, rss, out, err = run_measured([exe, "--stats"] + cmd_args, opts.timeout)
                    runs.append({"status": status, "wall": wall, "cpu": cpu, "rss": rss, "stdout": out, "stderr": err})
                    if status != "ok":
                        break
                ok = [r for r in runs if r["status"] == "ok"]
                entry = {"switches": switches, "status": runs[-1]["status"], "repetitions": len(ok)}
                if ok:
                    walls = [r["wall"] for r in ok]
                    entry.update(wall_median=statistics.median(walls), wall_min=min(walls), wall_max=max(walls),
                                 cpu_median=statistics.median(r["cpu"] for r in ok),
                                 peak_rss_mib=max(r["rss"] for r in ok) / (1024 * 1024))
                    fronts = {parse_front(r["stdout"]) for r in ok}
                    if len(fronts) > 1:
                        entry["status"] = "unstable front across repetitions"
                    entry["front"] = parse_front(ok[-1]["stdout"])
                    entry["stats"] = parse_stats(ok[-1]["stderr"])
                    if not opts.no_certificates:
                        entry["certificate"], entry["certificate_detail"] = check_certificate(exe, cmd_args, [], opts.timeout)
                per_variant[vname] = entry

            # Optimality against the reference.
            ref = per_variant[reference]
            for vname, entry in per_variant.items():
                if "front" not in entry or "front" not in ref:
                    entry["optimality"] = "unknown"
                    continue
                ns_ref, ns_v = ref["stats"].get("ns"), entry["stats"].get("ns")
                if ns_ref is None or (ns_ref["exact"] and ns_v["exact"]):
                    entry["optimality"] = "identical" if entry["front"] == ref["front"] else "DIFFERENT"
                else:
                    sound = consistent_brackets(ref["front"], ns_ref, entry["front"]) and consistent_brackets(entry["front"], ns_v, ref["front"])
                    entry["optimality"] = "consistent" if sound else "CONTRADICTED"
                if entry.get("certificate") in ("rejected", "error", "timeout"):
                    entry["optimality"] += "; certificate " + entry["certificate"]
            for entry in per_variant.values():
                entry["front_size"] = len(entry.pop("front", ()))
            results.append({"suite": suite_name, "instance": name, "arguments": " ".join(args), "variants": per_variant})
            line = "  ".join(f"{v}={e.get('wall_median', float('nan')):.3f}s[{e['optimality']}]" for v, e in per_variant.items())
            print(f"{suite_name}/{name}: {line}", flush=True)
            write(opts, variants, reference, exe, results)  # after every instance: a crash loses nothing

    write(opts, variants, reference, exe, results)


def write(opts, variants, reference, exe, results):
    manifest = {
        "date": datetime.datetime.now().astimezone().isoformat(timespec="seconds"),
        "commit": git_commit(),
        "machine": opts.machine,
        "platform": f"{platform.system()} {platform.machine()}",
        "cpus": os.cpu_count(),
        "executable": Path(exe).name,
        "args": opts.args,
        "repetitions": opts.repetitions,
        "timeout_s": opts.timeout,
        "variants": dict(variants),
        "reference": reference,
    }
    Path(opts.out).parent.mkdir(parents=True, exist_ok=True)
    Path(opts.out).write_text(json.dumps({"manifest": manifest, "results": results}, indent=1) + "\n")
    if opts.summary:
        Path(opts.summary).write_text(summarize(manifest, results))


def summarize(manifest, results):
    names = list(manifest["variants"])
    ref = manifest["reference"]
    lines = [f"# Ablation, {manifest['date']}", "",
             f"Commit `{manifest['commit']}`, {manifest['machine']} ({manifest['platform']}, {manifest['cpus']} CPUs), "
             f"{manifest['repetitions']} repetitions, timeout {manifest['timeout_s']:g} s, extra arguments `{manifest['args'] or '-'}`.",
             f"Median wall time in seconds, and the speed-up over `{ref}`. A cell is marked when the front differs "
             f"or a bracket is contradicted (it must never be).", ""]
    for suite in dict.fromkeys(r["suite"] for r in results):
        lines += [f"## {suite}", "", "| Instance | " + " | ".join(names) + " |", "|---" * (len(names) + 1) + "|"]
        for r in (r for r in results if r["suite"] == suite):
            base = r["variants"][ref].get("wall_median")
            cells = []
            for v in names:
                e = r["variants"][v]
                if "wall_median" not in e:
                    cells.append(e["status"])
                    continue
                cell = f"{e['wall_median']:.3f}"
                if v != ref and base:
                    cell += f" (×{base / e['wall_median']:.2f})"
                ns = e.get("stats", {}).get("ns")
                if ns and not ns["exact"]:
                    cell += f" [{ns['gaps_certified']}/{ns['gaps']} gaps]"
                if e["optimality"] not in ("identical", "consistent"):
                    cell += f" **{e['optimality']}**"
                cells.append(cell)
            lines.append(f"| {r['instance']} | " + " | ".join(cells) + " |")
        lines.append("")
    return "\n".join(lines)


if __name__ == "__main__":
    main()
