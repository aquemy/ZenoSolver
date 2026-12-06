"""End-to-end tests of `zeno --stats-json FILE` (doc/stats-json.md).

    ZENO=build/release/zeno python3 -m unittest discover -s tests/stats

CTest sets ZENO; without it the tests are skipped. They check, on the instances of the repository:

- symmetric fronts: gap by gap, `relaxation_below_front` agrees with the certificate's `forest` and
  `relaxed` kinds, on the instances whose certificates have forest gaps (lean/test/instances), a
  metric instance, and an instance whose central flights satisfy neither (A1) nor (AΔ);
- non-symmetric brackets: the kinds agree with the version 2 certificate (Proposition 5.7, the
  aligned route and the other v2 instances), and an open or uncertified bracket says so;
- the counters are those `--stats` prints in the same run;
- the default output (stdout, stderr, certificate) is byte-identical with and without the option.
"""

import json
import os
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
ZENO = os.environ.get("ZENO")
INSTANCES = ROOT / "lean" / "test" / "instances"
ALIGNED = ROOT / "tests" / "aligned"
THREADS = ROOT / "tests" / "thread-configs"
GOLDEN = ROOT / "tests" / "golden"

# Proposition 5.7 of the theory note: d = (3, 19), dbar = (3, 11), c = (5, 1), t = 7, p = 4.
PROP_5_7 = ["-n", "2", "-t", "7", "-p", "4", "-d", str(INSTANCES / "v2p65.dat")]
METRIC = ["-n", "5", "-t", "7", "-p", "4", "--metric", "plane", "--seed", "5", "-r", "0.3", "--random-costs", "0,60"]


def listed(path, data):
    """(name, arguments) of an instance list: '<name>|<arguments>' lines, @DATA@ expanded."""
    out = []
    for line in path.read_text().splitlines():
        if not line.strip() or line.startswith("#") or "|" not in line:
            continue
        name, args = line.split("|", 1)
        out.append((name, args.replace("@DATA@", str(data)).split()))
    return out


def read_certificate(path):
    """The front, the gap kinds, the assumptions and the fastest kind of a certificate, and its text."""
    lines = [l.split() for l in Path(path).read_text().splitlines() if l.strip() and not l.startswith("#")]
    front, kinds, assume, fastest = [], [], [], "closed"
    i = 0
    while i < len(lines):
        words = lines[i]
        if words[0] == "assume":
            assume = words[1:]
        elif words[0] == "front":
            count = int(words[1])
            front = [[int(c), int(m)] for c, m in lines[i + 1:i + 1 + count]]
            i += count
        elif words[0] == "fastest":
            fastest = words[1]
        elif words[0] == "lower-bounds":
            count = int(words[1])
            kinds = [w[1] for w in lines[i + 1:i + 1 + count]]
            i += count
        i += 1
    return {"front": front, "kinds": kinds, "assume": assume, "fastest": fastest, "text": Path(path).read_text()}


@unittest.skipUnless(ZENO, "set ZENO to a zeno binary")
class StatsJson(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def zeno(self, args, code=0):
        run = subprocess.run([ZENO, *args], capture_output=True, timeout=300)
        self.assertEqual(run.returncode, code, f"zeno {' '.join(args)}: {run.stderr.decode()}")
        return run

    def solve(self, args, certificate=True, code=0, extra=()):
        """Runs zeno with --stats-json (and --certificate): (stats, certificate or None, run)."""
        stats, cert = self.dir / "stats.json", self.dir / "front.cert"
        for f in (stats, cert):
            f.unlink(missing_ok=True)
        run = self.zeno([*args, *extra, "--stats-json", str(stats), *(["--certificate", str(cert)] if certificate else [])], code)
        data = json.loads(stats.read_text())
        self.assertEqual(data["version"], 1)
        return data, (read_certificate(cert) if certificate and code == 0 else None), run

    def check_common(self, data, args):
        """Fields every record has, and the gaps between consecutive front points."""
        front, gaps = data["front"], data["gaps"]
        self.assertEqual(len(gaps), len(front) - 1, args)
        for k, gap in enumerate(gaps):
            self.assertEqual(gap["makespan_interval"], [front[k]["makespan"], front[k + 1]["makespan"]], args)
            self.assertEqual(gap["cost_to_beat"], front[k]["cost"], args)
            self.assertEqual(gap["level"], (front[k + 1]["makespan"] - 1) // data["levels"]["makespan_per_level"], args)
        uncertified = [k for k, gap in enumerate(gaps) if not gap["certified"]]
        self.assertEqual(data["uncertified_gaps"], uncertified, args)
        self.assertEqual(data["certified"], not uncertified and data["fastest"]["certified"], args)
        n = int(args[args.index("-n") + 1])
        t, p = int(args[args.index("-t") + 1]), int(args[args.index("-p") + 1])
        self.assertEqual([data["instance"][k] for k in ("n", "t", "p", "s")], [n, t, p, 2 * t - p], args)

    def check_symmetric(self, args):
        data, cert, _ = self.solve(args)
        self.check_common(data, args)
        self.assertTrue(data["instance"]["symmetric"])
        self.assertEqual([[pt["cost"], pt["makespan"]] for pt in data["front"]], cert["front"], args)
        self.assertEqual(len(data["gaps"]), len(cert["kinds"]), args)
        for k, (gap, kind) in enumerate(zip(data["gaps"], cert["kinds"])):
            where = f"{args} gap {k + 1}"
            self.assertEqual(gap["kind"], kind, where)
            self.assertEqual(gap["relaxation_below_front"], kind == "forest", where)
            self.assertEqual(gap["relaxation"] < gap["cost_to_beat"], kind == "forest", where)
            self.assertEqual(gap["levels_relaxation_below"] > 0, kind == "forest", where)
            self.assertLessEqual(gap["levels_relaxation_below"], gap["levels"], where)
            self.assertTrue(gap["certified"], where)
        self.assertEqual(data["relaxation_below_front"]["gaps"], cert["kinds"].count("forest"), args)
        self.assertEqual(data["relaxation_below_front"]["levels"], sum(g["levels_relaxation_below"] for g in data["gaps"]), args)
        self.assertEqual(data["gap_proofs"], {"relaxed": cert["kinds"].count("relaxed"), "forest": cert["kinds"].count("forest")}, args)
        self.assertTrue(data["certified"], args)
        return cert["kinds"].count("forest")

    # (1) Symmetric: relaxation_below_front agrees with the certificate's forest gaps.
    def test_symmetric_forest_gaps(self):
        forest = 0
        for name, args in listed(INSTANCES / "instances.list", INSTANCES):
            if not name.startswith("v2"):
                with self.subTest(name):
                    forest += self.check_symmetric(args)
        for name, args in listed(GOLDEN / "instances.txt", GOLDEN / "data"):
            with self.subTest(name):
                forest += self.check_symmetric(args)
        self.assertGreaterEqual(forest, 7, "the r* instances and tree12 have forest gaps")

    def test_metric_instance(self):
        self.assertGreater(self.check_symmetric(METRIC), 0)
        data, _, _ = self.solve(METRIC, certificate=False)
        self.assertEqual(data["flights"], {"central_table": True, "a1": False, "triangle": True, "route": "AD"})

    def test_symmetric_neither_assumption(self):
        # r169 with central flights of 1: neither (A1) nor (AΔ). Its forest gap is not certified,
        # as stderr says, and no certificate is written.
        d, c = (INSTANCES / "r169.dat").read_text().split("\n")[:2]
        n = len(d.split())
        table = "\n".join(" ".join("0" if i == j else "1" for j in range(n)) for i in range(n))
        data_file = self.dir / "short.dat"
        data_file.write_text(f"{d}\n{c}\ncentral\n{table}\n")
        args = ["-n", str(n), "-t", "7", "-p", "4", "-d", str(data_file)]
        data, _, run = self.solve(args, certificate=False)
        self.check_common(data, args)
        self.assertEqual(data["flights"]["route"], "none")
        self.assertFalse(data["certified"])
        forest = [k for k, gap in enumerate(data["gaps"]) if gap["relaxation_below_front"]]
        self.assertTrue(forest)
        self.assertEqual(data["uncertified_gaps"], forest)
        unproved = re.findall(r"unproved gap between makespans (\d+) and (\d+)", run.stderr.decode())
        self.assertEqual([[int(a), int(b)] for a, b in unproved], [data["gaps"][k]["makespan_interval"] for k in forest])
        self.solve(args, certificate=True, code=1)

    def check_nonsymmetric(self, args, cert_expected=True):
        data, cert, run = self.solve(args, certificate=cert_expected)
        self.check_common(data, args)
        self.assertFalse(data["instance"]["symmetric"])
        for gap in data["gaps"]:
            bounds = gap["bounds"]
            self.assertIsNotNone(bounds["relaxed"])
            self.assertIsNotNone(bounds["roles"])
            if gap["kind"] == "search":
                self.assertEqual(bounds["search"]["outcome"], "closed")
            if gap["kind"] != "open":
                self.assertIsNone(gap["open_reason"])
        if cert is not None:
            self.assertEqual([[pt["cost"], pt["makespan"]] for pt in data["front"]], cert["front"], args)
            self.assertEqual([gap["kind"] for gap in data["gaps"]], cert["kinds"], args)
            self.assertEqual(data["fastest"]["kind"], cert["fastest"], args)
            self.assertTrue(data["certified"], args)
            route = data["flights"]["route"]
            # Lemma R needs no assumption, the work and price bounds only the hub triangles (token T,
            # or T+AL, which states them); every other kind needs the route that gives schedulable
            # domination.
            # One plane under (H) is certified by the kind odd alone, with the token H (Corollary 5.18).
            if "odd" in cert["kinds"] + [cert["fastest"]]:
                self.assertEqual(set(cert["kinds"] + [cert["fastest"]]), {"odd"}, args)
                self.assertEqual(cert["assume"], ["H"], args)
                self.assertEqual(data["instance"]["p"], 1, args)
            elif any(kind not in ("relaxed", "work", "price", "price-central", "split") for kind in cert["kinds"] + [cert["fastest"]]):
                self.assertIn(route, cert["assume"], args)
            if cert["fastest"] == "work":
                self.assertIn("T", cert["assume"], args)
                self.assertTrue(data["fastest"]["work_bound"]["certifies"], args)
            # The kind price-central is the price bound verified on the listed central flights
            # (Theorem 8.13): the same record, with `central` true, and the flights under price_central.
            prices = ("price", "price-central")
            if any(kind in prices for kind in cert["kinds"] + [cert["fastest"]]):
                self.assertTrue("T" in cert["assume"] or "T+AL" in cert["assume"], args)
                self.assertTrue(data["flights"]["hub_triangles"], args)
            for gap in data["gaps"]:
                self.assertEqual(gap["price"] is not None, gap["kind"] in prices, args)
                if gap["kind"] in prices:
                    self.assertGreaterEqual(float(gap["price"]["bound"]), gap["cost_to_beat"], args)
                    self.assertEqual(gap["price"]["level"], gap["makespan_interval"][1] - 1, args)
                    self.assertEqual(gap["price"]["central"], gap["kind"] == "price-central", args)
                # The kind split (Theorem 8.15): a tree of case splits read from --splits, with its record.
                self.assertEqual(gap["split"] is not None, gap["kind"] == "split", args)
                if gap["kind"] == "split":
                    self.assertTrue("T" in cert["assume"] or "T+AL" in cert["assume"], args)
                    self.assertGreaterEqual(float(gap["split"]["bound"]), gap["cost_to_beat"], args)
                    self.assertEqual(gap["split"]["level"], gap["makespan_interval"][1] - 1, args)
                    self.assertGreaterEqual(gap["split"]["cases"], 1, args)
            self.assertEqual(data["fastest"]["price"] is not None, data["fastest"]["kind"] in prices, args)
            kinds = [g["kind"] for g in data["gaps"]]
            central = data["price_central"]
            self.assertEqual(data["price_search"]["gaps_certified"], kinds.count("price"), args)
            self.assertEqual(central["gaps_certified"], kinds.count("price-central"), args)
            self.assertEqual(central["fastest_certified"], data["fastest"]["kind"] == "price-central", args)
            uses = kinds.count("price-central") + (data["fastest"]["kind"] == "price-central")
            self.assertEqual(bool(central["flights"]), uses > 0, args)
            if uses:
                self.assertTrue(central["searched"], args)
                self.assertLessEqual(central["listed_for_bounds"], len(central["flights"]), args)
                self.assertLessEqual(len(central["flights"]), central["pairs"], args)
                self.assertIn(f"central {len(central['flights'])}", cert["text"], args)
                for i, j, duration in central["flights"]:
                    self.assertIn(f"\n{i} {j} {duration}\n", cert["text"], args)
        return data, run

    # (2) Non-symmetric: the kinds agree with the version 2 certificate.
    def test_nonsymmetric_certificates(self):
        for name, args in listed(INSTANCES / "instances.list", INSTANCES):
            if name.startswith("v2"):
                with self.subTest(name):
                    self.check_nonsymmetric(args)
        data, _ = self.check_nonsymmetric(["-n", "2", "-t", "3", "-p", "2", "-d", str(ALIGNED / "aligned.dat")])
        self.assertEqual(data["flights"]["route"], "T+AL")

    def test_proposition_5_7(self):
        data, _ = self.check_nonsymmetric(PROP_5_7)
        kinds = [gap["kind"] for gap in data["gaps"]]
        self.assertEqual(kinds, ["balanced", "balanced", "balanced", "search", "balanced", "balanced", "search", "balanced"])
        # Harmful waiting: at the two search gaps, the cheapest balanced configuration fits by its
        # loads and costs less than the front, but no schedule of it finishes inside the gap.
        for gap in data["gaps"]:
            below = gap["kind"] == "search"
            self.assertEqual(gap["balanced_below_front"], below)
            if below:
                balanced = gap["bounds"]["balanced"]
                self.assertTrue(balanced["exact"])
                self.assertLess(balanced["value"], gap["cost_to_beat"])
                self.assertGreaterEqual(balanced["schedule_makespan"], gap["makespan_interval"][1])

    def test_short_flight_uncertified(self):
        args = ["-n", "2", "-t", "3", "-p", "2", "-d", str(ALIGNED / "short-flight.dat")]
        data, run = self.check_nonsymmetric(args, cert_expected=False)
        self.assertEqual(data["flights"], {"central_table": True, "a1_ns": False, "hub_triangles": False, "aligned": True, "crossed_pairs": 0,
                                           "route": "none"})
        self.assertFalse(data["certified"])
        self.assertFalse(data["fastest"]["certified"])
        unproved = re.findall(r"unproved gap between makespans (\d+) and (\d+): closed by the (\w+) bound", run.stderr.decode())
        self.assertEqual([[int(a), int(b), kind] for a, b, kind in unproved],
                         [[*gap["makespan_interval"], gap["kind"]] for gap in data["gaps"]])
        self.assertEqual(data["uncertified_gaps"], list(range(len(data["gaps"]))))

    # (3) Open instances: certified is false.
    def test_crossed_instance_is_open(self):
        # Example 5.10 without the run configurations: the plans without central flight.
        args = ["-n", "2", "-t", "3", "-p", "2", "-d", str(ALIGNED / "example-5-10.dat")]
        data, _, _ = self.solve(args, certificate=False, extra=["--switches", "run-configs=off"])
        self.check_common(data, args)
        self.assertFalse(data["certified"])
        self.assertFalse(data["fastest"]["certified"])
        self.assertEqual(data["flights"]["route"], "none")
        self.assertEqual(data["flights"]["crossed_pairs"], 1)
        self.assertFalse(data["flights"]["aligned"])
        self.assertEqual(data["run_configurations"], {"applied": False, "timetables": 0, "complete": True, "route_cities": 0,
                                                      "rejected": 0, "points": [], "central_points": []})

    # (3b) t = p + 1 with a central table that violates (A1-NS): the run configurations add points.
    def test_run_configurations(self):
        args = ["-n", "2", "-t", "3", "-p", "2", "-d", str(ALIGNED / "example-5-10.dat")]
        data, _, run = self.solve(args, certificate=False)
        self.check_common(data, args)
        self.assertEqual(data["front"], [{"cost": 15, "makespan": 8}, {"cost": 4, "makespan": 10}])
        runs = data["run_configurations"]
        self.assertTrue(runs["applied"] and runs["complete"])
        self.assertEqual((runs["points"], runs["central_points"], runs["rejected"], runs["route_cities"]), ([0], [0], 0, 2))
        # They add no bound: the work bound and prices certify, as they would any achieved point.
        self.assertTrue(data["certified"])
        self.assertEqual((data["fastest"]["kind"], [g["kind"] for g in data["gaps"]]), ("work", ["price"]))
        self.assertIn("1 of the 2 achieved points is the plan of a run configuration", run.stderr.decode())
        # The certificate lists the central flight that the plan flies.
        _, cert, _ = self.solve(args, certificate=True)
        self.assertIn("central 1\n1 2 2\n", (self.dir / "front.cert").read_text())
        self.assertTrue(data["closed_by_bounds"])
        # Default table, or p = 1, or t != p + 1: not applied.
        for other in (["-n", "2", "-t", "4", "-p", "2", "-d", str(ALIGNED / "example-5-10.dat")],
                      ["-n", "2", "-t", "2", "-p", "1", "-d", str(ALIGNED / "example-5-10.dat")]):
            data, _, _ = self.solve(other, certificate=False)
            self.assertFalse(data["run_configurations"]["applied"], other)

    # The refinement of the open gaps: what ran, and its time by step.
    def test_refinement(self):
        args = ["-n", "5", "-t", "6", "-p", "3", "-C", "2", "-E", "1", "-W", "3", "-r", "100"]
        data, _, _ = self.solve(args, certificate=False, extra=["--threads", "1"])
        fs = data["refinement"]
        self.assertEqual(set(fs), {"rounds", "lagrangian_runs", "lagrangian_iterations", "balanced_runs", "balanced_incomplete",
                                   "balanced_timed_out", "schedules", "searches", "seconds"})
        self.assertEqual(set(fs["seconds"]), {"lagrangian", "balanced", "schedule", "search", "total"})
        self.assertGreaterEqual(fs["rounds"], 1)
        self.assertGreater(fs["balanced_runs"], 0)
        self.assertEqual((fs["balanced_incomplete"], fs["balanced_timed_out"]), (0, 0))
        # Every balanced gap was proved by a balanced program that ran.
        self.assertGreater(data["gap_proofs"]["balanced"], 0)
        # With one thread, the steps fit in the refinement's wall time.
        steps = sum(v for k, v in fs["seconds"].items() if k != "total")
        self.assertLessEqual(steps, fs["seconds"]["total"] * 1.05 + 0.01)
        # The switch balanced-first: the same front and verdict in either order,
        # with the Lagrangian bound only where the program gives up (here, nowhere).
        self.assertEqual(fs["lagrangian_runs"], 0)
        off, _, _ = self.solve(args, certificate=False, extra=["--threads", "1", "--switches", "balanced-first=off"])
        self.assertEqual((off["front"], off["certified"]), (data["front"], data["certified"]))
        self.assertGreater(off["refinement"]["lagrangian_runs"], 0)
        proved = lambda d: d["gap_proofs"]["balanced"] + d["gap_proofs"]["lagrangian"]
        self.assertEqual(proved(off), proved(data))
        # The same in the `refinement:` line of --stats.
        text = self.zeno([*args, "--threads", "1", "--stats"]).stderr.decode()
        self.assertRegex(text, r"refinement: rounds \d+, Lagrangian bounds \d+ \(iterations \d+, seconds [0-9.e-]+\), balanced programs [1-9]")

    # (3c) t = p + 2 with a central table that violates (A1-NS): the thread configurations add points.
    def test_thread_configurations(self):
        # Example 4.4 of doc/theory/guarantees.md: the point (15, 22) needs a central flight.
        args = ["-n", "5", "-t", "4", "-p", "2", "-d", str(THREADS / "example-4-4.dat")]
        data, _, run = self.solve(args, certificate=False)
        self.check_common(data, args)
        self.assertEqual([(q["cost"], q["makespan"]) for q in data["front"]],
                         [(54, 12), (45, 14), (36, 16), (27, 18), (18, 20), (15, 22), (0, 24)])
        threads = data["thread_configurations"]
        self.assertEqual(set(threads), {"applied", "searched", "fastest_searched", "gaps_searched", "route_sets", "timetables", "work",
                                        "complete", "route_cities", "sets_cut", "work_cut", "rejected", "points", "seconds"})
        self.assertTrue(threads["applied"] and threads["searched"] and threads["complete"])
        self.assertEqual((threads["fastest_searched"], threads["gaps_searched"], threads["points"], threads["rejected"], threads["sets_cut"],
                          threads["work_cut"], threads["route_cities"]), (False, 1, [5], 0, 0, False, 10))
        self.assertEqual(data["run_configurations"]["central_points"], [5])
        self.assertFalse(data["run_configurations"]["applied"])
        # They add no bound: the work bound and prices certify, as they would any achieved point.
        self.assertTrue(data["certified"])
        self.assertEqual((data["fastest"]["kind"], {g["kind"] for g in data["gaps"]}), ("work", {"price"}))
        self.assertIn("1 of the 7 achieved points is the plan of a thread configuration", run.stderr.decode())
        # The certificate lists the central flight that the plan flies.
        self.solve(args, certificate=True)
        self.assertRegex((self.dir / "front.cert").read_text(), r"central 1\n\d \d \d\n")
        # Two runs give the same search.
        again, _, _ = self.solve(args, certificate=False)
        self.assertEqual({k: v for k, v in again["thread_configurations"].items() if k != "seconds"},
                         {k: v for k, v in threads.items() if k != "seconds"})
        # The switch off: the plans without central flight, a bracket, nothing searched.
        off, _, _ = self.solve(args, certificate=False, extra=["--switches", "thread-configs=off"])
        self.assertEqual(len(off["front"]), 6)
        self.assertFalse(off["certified"])
        self.assertFalse(off["thread_configurations"]["applied"] or off["thread_configurations"]["searched"])
        self.assertEqual(off["thread_configurations"]["points"], [])
        # A front that the bounds certify is not searched; t = p + 1 is the run configurations'.
        data, _, _ = self.solve(["-n", "2", "-t", "4", "-p", "2", "-d", str(ALIGNED / "example-5-10.dat")], certificate=False)
        self.assertTrue(data["thread_configurations"]["applied"] and not data["thread_configurations"]["searched"])
        data, _, _ = self.solve(["-n", "2", "-t", "3", "-p", "2", "-d", str(ALIGNED / "example-5-10.dat")], certificate=False)
        self.assertFalse(data["thread_configurations"]["applied"])

    def test_open_gaps(self):
        # Without refinement, Proposition 5.7 keeps open gaps; stderr reports their lower bounds.
        data, _, run = self.solve(PROP_5_7, certificate=False, extra=["--refine-seconds", "0"])
        self.check_common(data, PROP_5_7)
        self.assertFalse(data["certified"])
        reported = re.findall(r"open gap between makespans (\d+) and (\d+): a plan with makespan < \d+ costs at least (\d+)", run.stderr.decode())
        opened = [gap for gap in data["gaps"] if gap["kind"] == "open"]
        self.assertTrue(opened)
        self.assertEqual([[int(a), int(b), int(c)] for a, b, c in reported], [[*gap["makespan_interval"], gap["lower_bound"]] for gap in opened])
        for gap in opened:
            self.assertEqual(gap["open_reason"], "incomplete")
            self.assertIsNone(gap["bounds"]["lagrangian"])
            self.assertIsNone(gap["bounds"]["balanced"])
            self.assertIsNone(gap["bounds"]["search"])
            self.assertIsNone(gap["balanced_below_front"])

    # (3c) The bounds close, and no certificate can state it: not certified.
    def test_closed_without_certificate(self):
        args = ["-n", "3", "-t", "6", "-p", "3", "-d", str(ALIGNED / "work-no-t.dat")]
        data, _, run = self.solve(args, certificate=False)
        self.assertTrue(data["closed_by_bounds"])
        self.assertFalse(data["certified"])
        self.assertTrue(data["fastest"]["certified"])
        self.assertIn("not reported as exact", run.stderr.decode())
        self.assertNotIn("the front is exact", run.stderr.decode())

    # The counters are those --stats prints in the same run.
    def test_same_counters_as_stats(self):
        for args in (PROP_5_7, ["-n", "12", "-t", "10", "-p", "4", "-d", str(INSTANCES / "tree12.dat")]):
            with self.subTest(" ".join(args)):
                data, _, run = self.solve(args, certificate=False, extra=["--stats"])
                err = run.stderr.decode()
                lv, s, w = data["levels"], data["settled"], data["work"]
                self.assertIn(f"levels {lv['lowest']}..{lv['highest']} (x{lv['gcd']}, {lv['count']} levels), cities {data['cities']}, "
                              f"max tree {data['q_max']}\n", err)
                self.assertIn(f"settled: bracket {s['bracket']}, pairs {s['pairs']}, chains {s['chains']}, monotone {s['monotone']}, "
                              f"exact {s['exact']}\n", err)
                self.assertIn(f"work: {w['states']} states, {w['relaxations']} relaxations\n", err)
                if not data["instance"]["symmetric"]:
                    proofs = " ".join(f"{k} {v}" for k, v in sorted(data["gap_proofs"].items()) if v)
                    self.assertIn(f"gap proofs: {proofs}\n", err)
                    f = data["flights"]
                    yes = lambda b: "yes" if b else "no"
                    self.assertIn(f"flights: A1-NS {yes(f['a1_ns'])}, T {yes(f['hub_triangles'])}, aligned {yes(f['aligned'])}, "
                                  f"crossed pairs {f['crossed_pairs']}, route {f['route']}\n", err)

    # (4) The default output does not change.
    def test_default_output_unchanged(self):
        cases = listed(GOLDEN / "instances.txt", GOLDEN / "data") + listed(INSTANCES / "instances.list", INSTANCES)
        cases += [(f.stem, ["-n", "2", "-t", "3", "-p", "2", "-d", str(f)]) for f in sorted(ALIGNED.glob("*.dat"))]
        cases += [("metric", METRIC)]
        for name, args in cases:
            for extra in ([], ["--plans"]):
                with self.subTest(name=name, extra=extra):
                    plain = subprocess.run([ZENO, *args, *extra], capture_output=True)
                    with_json = subprocess.run([ZENO, *args, *extra, "--stats-json", str(self.dir / "s.json")], capture_output=True)
                    self.assertEqual(plain.returncode, with_json.returncode)
                    self.assertEqual(plain.stdout, with_json.stdout)
                    self.assertEqual(plain.stderr, with_json.stderr)
                    self.assertTrue(json.loads((self.dir / "s.json").read_text()))
            with self.subTest(name=name, certificate=True):
                a, b = self.dir / "a.cert", self.dir / "b.cert"
                ra = subprocess.run([ZENO, *args, "--certificate", str(a)], capture_output=True)
                rb = subprocess.run([ZENO, *args, "--certificate", str(b), "--stats-json", str(self.dir / "s.json")], capture_output=True)
                self.assertEqual((ra.returncode, ra.stdout, ra.stderr), (rb.returncode, rb.stdout, rb.stderr))
                if ra.returncode == 0:
                    self.assertEqual(a.read_bytes(), b.read_bytes())

    def test_standard_output_refused(self):
        run = subprocess.run([ZENO, "-n", "2", "-t", "3", "-p", "2", "--stats-json", "-"], capture_output=True)
        self.assertEqual(run.returncode, 1)
        self.assertEqual(run.stdout, b"")
        self.assertIn(b"--stats-json needs a file", run.stderr)


if __name__ == "__main__":
    unittest.main()
