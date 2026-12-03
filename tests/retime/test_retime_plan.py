"""Tests of bench/tools/retime_plan.py, which re-times a plan's printed starts in exact arithmetic.

    python3 -m unittest discover -s tests/retime

The fixtures are those of tests/score: example.pddl, the homepage example (n = 3, t = 3, p = 2), and
plan-20-14.ipc, a plan for it with PDDL 2.1 separations of 0.001. Each re-timed plan is checked by
`execute` below, an executor of the domain written apart from the tool: it walks the actions by start
and checks each precondition, the 0.001 separation between two actions of one plane or one person,
and the goal. VAL is not needed.
"""

import importlib.util
import struct
import subprocess
import sys
import tempfile
import unittest
from decimal import Decimal
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TOOL = ROOT / "bench" / "tools" / "retime_plan.py"
_spec = importlib.util.spec_from_file_location("retime_plan", TOOL)
assert _spec is not None and _spec.loader is not None
rp = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(rp)

PROBLEM = (ROOT / "tests" / "score" / "example.pddl").read_text()
PLAN = (ROOT / "tests" / "score" / "plan-20-14.ipc").read_text()
SEP = Decimal("0.001")


def parse(text):
    """(start, words, duration) for each action line, in file order."""
    out = []
    for line in text.splitlines():
        m = rp.ACTION.match(line)
        if m:
            out.append((Decimal(m[1]), m[2].split(), Decimal(m[3] or 0)))
    return out


def execute(text):
    """None if the plan executes and reaches the goal, else why not."""
    at, libre = {}, set()
    init = PROBLEM.split(":init", 1)[1].split(":goal", 1)[0]
    goal = PROBLEM.split(":goal", 1)[1]
    for line in init.splitlines():
        w = line.strip().strip("()").split()
        if len(w) == 3 and w[0] == "at":
            at[w[1]] = w[2]
        elif len(w) == 2 and w[0] == "libre":
            libre.add(w[1])
    end = {}  # resource -> end of its last action
    for start, w, d in sorted(parse(text), key=lambda a: a[0]):
        kind = w[0].lower()
        users = [w[1]] if kind == "fly" else [w[1], w[2]]
        for u in users:
            if u in end and start < end[u] + SEP:
                return f"{start}: ({' '.join(w)}) starts less than 0.001 after {u}'s last action"
        if kind == "board":
            if not (at.get(w[1]) == w[3] and at.get(w[2]) == w[3] and w[2] in libre):
                return f"{start}: ({' '.join(w)}) cannot board"
            at[w[1]] = ("in", w[2])
            libre.discard(w[2])
        elif kind == "debark":
            if not (at.get(w[1]) == ("in", w[2]) and at.get(w[2]) == w[3]):
                return f"{start}: ({' '.join(w)}) cannot debark"
            at[w[1]] = w[3]
            libre.add(w[2])
        elif kind == "fly":
            if at.get(w[1]) != w[2]:
                return f"{start}: ({' '.join(w)}) is not at {w[2]}"
            at[w[1]] = w[3]  # the separation above keeps every use of the plane after its landing
        else:
            return f"unknown action {w}"
        for u in users:
            end[u] = start + d
    for line in goal.splitlines():
        w = line.strip().strip("()").split()
        if len(w) == 3 and w[0] == "at" and at.get(w[1]) != w[2]:
            return f"goal ({' '.join(w)}) not reached"
    return None


def replace(text, old, new):
    assert old in text, old
    return text.replace(old, new, 1)


def float32(t):
    """t as a planner computing in single precision prints it."""
    return f"{struct.unpack('f', struct.pack('f', float(t)))[0]:.4f}"


class Retime(unittest.TestCase):
    def test_fixture_executes(self):
        self.assertIsNone(execute(PLAN))

    def test_executing_plan_is_unchanged(self):
        lines, shift, reordered = rp.retime(PLAN, PROBLEM)
        self.assertEqual(parse("\n".join(lines)), parse(PLAN))
        self.assertEqual(shift, 0)
        self.assertFalse(reordered)

    def test_start_before_its_dependency_is_raised(self):
        # The debark printed before the flight it needs has landed (2.001), the next flight right after it.
        plan = replace(PLAN, "2.002: (debark person1 plane1 city1)", "1.9996: (debark person1 plane1 city1)")
        plan = replace(plan, "2.003: (fly plane1 city1 city0)", "2.0001: (fly plane1 city1 city0)")
        self.assertIsNotNone(execute(plan))
        lines, shift, reordered = rp.retime(plan, PROBLEM)
        self.assertIsNone(execute("\n".join(lines)))
        self.assertEqual(parse("\n".join(lines)), parse(PLAN))
        self.assertEqual(shift, Decimal("0.0029"))  # the flight: 2.0001 -> 2.003
        self.assertFalse(reordered)

    def test_inverted_instant_is_reordered(self):
        # At instant 4 the flight is printed before the board it waits for.
        plan = replace(PLAN, "4.004: (board person2 plane1 city0)", "4.0050: (board person2 plane1 city0)")
        plan = replace(plan, "4.005: (fly plane1 city0 city3) [5.000]", "4.0040: (fly plane1 city0 city3) [5.000]")
        self.assertIsNotNone(execute(plan))
        lines, shift, reordered = rp.retime(plan, PROBLEM)
        self.assertIsNone(execute("\n".join(lines)))
        self.assertTrue(reordered)
        self.assertEqual(shift, Decimal("0.002"))
        acts = parse("\n".join(lines))
        board = next(i for i, a in enumerate(acts) if a[1][:2] == ["board", "person2"])
        self.assertEqual(acts[board][0], Decimal("4.005"))
        self.assertEqual(acts[board + 1], (Decimal("4.006"), ["fly", "plane1", "city0", "city3"], Decimal(5)))

    def test_single_precision_printing(self):
        # The fixture delayed by a large offset and printed in single precision: above 8192 a float's step
        # exceeds 0.0005, above 16384 it exceeds 0.001, so separations collapse. Re-timing restores them.
        for offset in (8000, 8192, 16384, 30000, 70000):
            with self.subTest(offset=offset):
                plan = "\n".join(f"{float32(t + offset)}: ({' '.join(w)})" + (f" [{d}]" if d else "")
                                 for t, w, d in parse(PLAN))
                lines, shift, _ = rp.retime(plan, PROBLEM)
                self.assertIsNone(execute("\n".join(lines)))
                self.assertLess(shift, Decimal("0.05"))
                if offset >= 16384:
                    self.assertIsNotNone(execute(plan))
                    self.assertGreater(shift, 0)

    def test_stuck_plan_stays_as_printed(self):
        plan = "0.000: (debark person1 plane1 city0)\n0.001: (fly plane1 city0 city1) [2.000]\n"
        lines, _, reordered = rp.retime(plan, PROBLEM)
        self.assertEqual([a[1] for a in parse("\n".join(lines))], [a[1] for a in parse(plan)])
        self.assertFalse(reordered)
        self.assertIsNotNone(execute("\n".join(lines)))

    def test_start_far_from_an_instant_is_an_error(self):
        with self.assertRaisesRegex(ValueError, "not near an integer instant"):
            rp.retime("3.500: (fly plane1 city0 city1) [2.000]\n", PROBLEM)

    def test_unknown_action_is_an_error(self):
        with self.assertRaisesRegex(ValueError, "unknown action"):
            rp.retime("0.000: (refuel plane1 city0)\n", PROBLEM)

    def test_command_line(self):
        plan = replace(PLAN, "4.004: (board person2 plane1 city0)", "4.0050: (board person2 plane1 city0)")
        plan = replace(plan, "4.005: (fly plane1 city0 city3) [5.000]", "4.0040: (fly plane1 city0 city3) [5.000]")
        with tempfile.TemporaryDirectory() as tmp:
            src, dst = Path(tmp) / "in.plan", Path(tmp) / "out.plan"
            src.write_text(plan)
            r = subprocess.run([sys.executable, str(TOOL), str(ROOT / "tests" / "score" / "example.pddl"), str(src),
                                "-o", str(dst)], capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertEqual(r.stdout, "")
            self.assertIn("shift 0.0020, reordered yes", r.stderr)
            self.assertIsNone(execute(dst.read_text()))
            src.write_text("3.500: (fly plane1 city0 city1) [2.000]\n")
            r = subprocess.run([sys.executable, str(TOOL), str(ROOT / "tests" / "score" / "example.pddl"), str(src)],
                               capture_output=True, text=True)
            self.assertEqual(r.returncode, 2)
            self.assertIn("not near an integer instant", r.stderr)


if __name__ == "__main__":
    unittest.main()
