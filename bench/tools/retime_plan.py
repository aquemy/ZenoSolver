#!/usr/bin/env python3
"""Re-time a MultiZenoTravel plan in exact decimal arithmetic, so that VAL checks its actions, not its printing.

    retime_plan.py PROBLEM PLAN [-o OUT]

PROBLEM is the problem file the plan solves (as `zeno pddl` writes it); PLAN is a plan in the IPC
format, one action per line (`0.001: (fly plane1 city0 city1) [2.000]`). The re-timed plan goes to OUT
(standard output by default), and one line to standard error: the largest raise of a start, in time
units, and whether the order of the actions changed. Exit status 2 when a start is not near an
integer instant or an action is not one of the domain's.

Why: some planners print their times in single precision. Above 8192 time units a 32-bit float
cannot resolve 0.001, so an action can be printed to start before the flight it depends on has ended
(8050.0234 for a flight landing at 8013.0239 + 37), and VAL, at tolerance 0.001, rejects the plan.
Above 16384 the float's step (0.002, then 0.004 ...) exceeds the planner's own separations, and even
the order of the actions of one instant can be printed inverted (a plane's `fly` printed at 30548.0000
before the `board` it waits for, printed at 30548.0020). The actions are right; their printed times
are not.

The rule, the same for every planner:
- Instants. Every duration of the domain is an integer, so every start of a plan lies near an integer
  instant: within 0.25 is required (an error otherwise), and the nearest integer names the instant.
- Order. Instants in increasing order. Within an instant, the printed order, except that when the
  next printed action cannot execute yet, the earliest printed one that can is taken first. "Can
  execute" follows the domain from the problem's initial state: board needs the person and the plane
  at the city and the plane empty (`libre`); debark needs the person in the plane and the plane at
  the city; a flight leaves its city at its start and arrives at its end, and is taken only after
  every board and debark of its plane at that instant (the plane lands at least 1 later, so they
  happen where it departs). A plan that executes as printed keeps its printed order exactly. When
  nothing can execute, the rest stays in printed order, and VAL rejects the plan.
- Times. Each action starts at max(printed start, end of the last action of its plane + 0.001, end
  of the last action of its person + 0.001), in Decimal. Starts are only ever raised, never lowered.
  A plane and a person are the only resources of the domain, so these are the only separations a
  plan needs.

Validate the re-timed plan with VAL at `-t 0.001`. Every start is printed with four decimals and
every action with its duration (0 for board and debark).
"""

from __future__ import annotations

import argparse
import re
import sys
from decimal import Decimal
from pathlib import Path
from typing import Union

ACTION = re.compile(r"^\s*(\d+(?:\.\d+)?)\s*:\s*\(([^)]*)\)\s*(?:\[\s*(\d+(?:\.\d+)?)\s*\])?")
SEP = Decimal("0.001")
NEAR = Decimal("0.25")

Action = tuple[Decimal, list[str], Decimal]  # (printed start, words, duration)
Where = Union[str, tuple[str, str], None]  # a city, ("in", plane), or None for a plane in flight


def initial_state(problem: str) -> tuple[dict[str, Where], set[str]]:
    """Where every person and plane is at the start, and which planes are empty."""
    init = problem.split(":init", 1)[1].split(":goal", 1)[0]
    at: dict[str, Where] = dict(re.findall(r"\(\s*at\s+(\S+)\s+(\S+?)\s*\)", init))
    libre = set(re.findall(r"\(\s*libre\s+(\S+?)\s*\)", init))
    return at, libre


def order(acts: list[Action], problem: str) -> list[Action]:
    """The order of the plan's actions (see the module's docstring)."""
    loc, libre = initial_state(problem)  # loc: person or plane -> city; person in a plane -> ("in", plane)
    arrivals: list[tuple[int, str, str]] = []  # (instant, plane, city)

    def can(act: Action, group: list[Action]) -> bool:
        w = [x.lower() for x in act[1]]
        if w[0] == "board":
            return loc.get(w[1]) == w[3] and loc.get(w[2]) == w[3] and w[2] in libre
        if w[0] == "debark":
            return loc.get(w[1]) == ("in", w[2]) and loc.get(w[2]) == w[3]
        if w[0] == "fly":
            busy = any(y is not act and y[1][0].lower() in ("board", "debark") and y[1][2].lower() == w[1] for y in group)
            return loc.get(w[1]) == w[2] and not busy
        raise ValueError(f"unknown action ({' '.join(act[1])})")

    def apply(act: Action, instant: int) -> None:
        w = [x.lower() for x in act[1]]
        if w[0] == "board":
            loc[w[1]] = ("in", w[2])
            libre.discard(w[2])
        elif w[0] == "debark":
            loc[w[1]] = w[3]
            libre.add(w[2])
        else:
            loc[w[1]] = None
            arrivals.append((instant + int(act[2]), w[1], w[3]))

    out: list[Action] = []
    i = 0
    while i < len(acts):
        instant = int(acts[i][0].to_integral_value())
        j = i
        while j < len(acts) and acts[j][0].to_integral_value() == instant:
            j += 1
        for arr in [x for x in arrivals if x[0] <= instant]:
            loc[arr[1]] = arr[2]
            arrivals.remove(arr)
        group = acts[i:j]
        while group:
            k = next((k for k, y in enumerate(group) if can(y, group)), None)
            if k is None:  # stuck: the plan does not execute; leave the rest as printed
                out.extend(group)
                break
            apply(group[k], instant)
            out.append(group.pop(k))
        i = j
    return out


def retime(text: str, problem: str) -> tuple[list[str], Decimal, bool]:
    """The re-timed plan's lines, the largest raise of a start, and whether the order changed."""
    acts: list[Action] = []
    for line in text.splitlines():
        m = ACTION.match(line)
        if m:
            t = Decimal(m[1])
            if abs(t - t.to_integral_value()) >= NEAR:
                raise ValueError(f"start {t} is not near an integer instant")
            acts.append((t, m[2].split(), Decimal(m[3] or 0)))
    printed = sorted(acts, key=lambda x: x[0])  # stable: file order among equal printed times
    acts = order(printed, problem)
    free: dict[tuple[str, str], Decimal] = {}
    out: list[str] = []
    shift = Decimal(0)
    for t, words, d in acts:
        name = words[0].lower()
        owners = [("plane", words[1])] if name == "fly" else [("person", words[1]), ("plane", words[2])]
        start = max([t] + [free[o] + SEP for o in owners if o in free])
        shift = max(shift, start - t)
        for o in owners:
            free[o] = start + d
        out.append(f"{start:.4f}: ({' '.join(words)}) [{d:.4f}]")
    return out, shift, acts != printed


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("problem", type=Path)
    ap.add_argument("plan", type=Path)
    ap.add_argument("-o", "--out", type=Path, help="write the re-timed plan here (default: standard output)")
    a = ap.parse_args(argv)
    try:
        lines, shift, reordered = retime(a.plan.read_text(errors="replace"), a.problem.read_text())
    except ValueError as e:
        print(f"retime_plan: {a.plan}: {e}", file=sys.stderr)
        return 2
    text = "\n".join(lines) + "\n"
    if a.out:
        a.out.write_text(text)
    else:
        sys.stdout.write(text)
    print(f"retime_plan: {a.plan}: shift {shift:.4f}, reordered {'yes' if reordered else 'no'}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
