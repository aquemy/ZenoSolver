#!/usr/bin/env python3
"""Independent sparse controls for the current compiler's price obstruction.

The construction module only supplies literal durations, costs and local groups.
This checker independently verifies four actual hub walks, rational plane mass,
passenger flow, every used flight capacity, time-expanded conservation at sparse
event times, and cost. No time-horizon table is generated. All checks survive -O.
"""
from collections import defaultdict
from fractions import Fraction
import argparse
import json
from pathlib import Path


import factoring_transition_path as compiler

F = Fraction
I, G = "I", "G"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def language_nonempty(r, starts, transitions, finishes):
    states = set(starts)
    for relation in transitions:
        states = {b for a, b in relation if a in states}
    return bool(states.intersection(finishes))


def literal_flight(inst, a, b):
    check(a in inst.d or a in (I, G), "unknown departure location")
    check(b in inst.d or b in (I, G), "unknown arrival location")
    check(not (a in (I, G) and b in (I, G)), "hub-to-hub flight")
    duration = inst.d.get(a, 0) + inst.d.get(b, 0)
    cost = inst.K - inst.d[b] if b in inst.d else 0
    return duration, cost


def mirrored_walks(group):
    check(len(group) >= 1, "empty group")
    marked, *other = group
    first = [I]
    for city in other:
        first += [city, I]
    first += [marked, G]
    swap = lambda loc: G if loc == I else I if loc == G else loc
    second = [swap(loc) for loc in reversed(first)]
    return (first, second)


def verify_witness(inst, groups_and_masses):
    plane_arcs = defaultdict(F)
    passengers = defaultdict(F)
    time_balance = defaultdict(F)
    total_cost = F(0)
    total_plane_mass = F(0)
    total_landings = F(0)
    walks = []
    for group, mass in groups_and_masses:
        check(mass > 0, "nonpositive group mass")
        for walk in mirrored_walks(group):
            weight = mass / 2
            check(walk[0] == I and walk[-1] == G, "wrong walk endpoints")
            tau = 0
            landing_cost = 0
            landing_count = 0
            for a, b in zip(walk, walk[1:]):
                duration, cost = literal_flight(inst, a, b)
                check(duration > 0, "nonpositive flight duration")
                time_balance[(a, tau)] += weight
                tau += duration
                time_balance[(b, tau)] -= weight
                plane_arcs[a, b] += weight
                landing_cost += cost
                landing_count += int(b in inst.d)
            check(tau == 2 * inst.T, "walk does not fill horizon exactly")
            check(landing_count == len(group), "wrong landing count")
            total_cost += weight * landing_cost
            total_plane_mass += weight
            total_landings += weight * landing_count
            walks.append((walk, weight, landing_cost))
    check(total_plane_mass == inst.p, "wrong total plane mass")
    check(total_landings == inst.s, "wrong total landing mass")
    check(total_cost == inst.C, "wrong aggregate cost")
    for event, balance in time_balance.items():
        expected = inst.p if event == (I, 0) else -inst.p if event == (G, 2 * inst.T) else 0
        check(balance == expected, "time-expanded flow conservation failed")

    # Independent forward capacities define two-leg untimed passenger routes.
    # Every other passenger arc is explicitly zero.
    for city in inst.d:
        check(plane_arcs[I, city] == plane_arcs[city, G], "forward capacity mismatch")
        passengers[I, city] = passengers[city, G] = plane_arcs[I, city]
    passenger_balance = defaultdict(F)
    for (a, b), flow in passengers.items():
        check(0 <= flow <= plane_arcs[a, b], "passenger capacity violated")
        passenger_balance[a] += flow
        passenger_balance[b] -= flow
    for loc in [I, G, *inst.d]:
        expected = inst.t if loc == I else -inst.t if loc == G else 0
        check(passenger_balance[loc] == expected, "passenger conservation failed")
    for arc, capacity in plane_arcs.items():
        check(passengers[arc] <= capacity, "aggregate flight capacity violated")

    # Check the weight accounting used by weak duality for several deterministic
    # nonnegative price assignments and denominators, including feasibility q=0.
    locations = [I, G, *sorted(inst.d, key=repr)]
    ids = {loc: k for k, loc in enumerate(locations)}
    for denominator in (0, 1, 7):
        for seed in (0, 1, 19):
            price = lambda a, b: (ids[a] * 13 + ids[b] * 7 + seed * 11) % 23
            plane_price = sum(flow * price(a, b) for (a, b), flow in plane_arcs.items())
            route_price = sum(flow * price(a, b) for (a, b), flow in passengers.items())
            direct_weight = F(0)
            for walk, mass, _ in walks:
                for a, b in zip(walk, walk[1:]):
                    _, cost = literal_flight(inst, a, b)
                    direct_weight += mass * (denominator * cost - price(a, b))
            check(direct_weight == denominator * total_cost - plane_price,
                  "weighted-walk accounting failed")
            check(route_price <= plane_price, "nonnegative-price capacity bound failed")

    return {
        "plane_mass": str(total_plane_mass),
        "passenger_flow": inst.t,
        "landing_mass": str(total_landings),
        "cost": str(total_cost),
        "cost_equals_threshold": True,
        "walks": len(walks),
        "walk_legs": sum(len(walk) - 1 for walk, _, _ in walks),
        "sparse_time_events": len(time_balance),
        "used_flight_types": sum(flow > 0 for flow in plane_arcs.values()),
        "price_accounting_checks": 9,
        "all_capacities_verified": True,
    }


def one_case(name, r, q, starts, transitions, finishes, expected, kind):
    check(language_nonempty(r, starts, transitions, finishes) == expected,
          "wrong declared language status")
    inst = compiler.Instance(r, q, starts, transitions, finishes)
    left = next(option.group for option in inst.options if option.position == 1)
    if kind == "endpoints":
        high = next(option.group for option in inst.options if option.position == r)
    elif kind == "D-repeat":
        city = max(inst.small, key=lambda c: inst.d[c])
        high = (city,) * (2 * inst.s + 1)
    else:
        raise ValueError("unknown witness kind")
    beta = F(inst.s - inst.p * len(left), len(high) - len(left))
    alpha = inst.p - beta
    data = verify_witness(inst, [(left, alpha), (high, beta)])
    data.update(name=name, r=r, q=q, language_nonempty=expected, kind=kind,
                alpha=str(alpha), beta=str(beta), T_bits=inst.T.bit_length(),
                cities=len(inst.d))
    return data


def no_options_certificate(r, q):
    inst = compiler.Instance(r, q, [], [[]] * (r - 2), [])
    c0 = inst.K - inst.D
    check(c0 > 0, "nonpositive minimum city cost")
    rho = lambda loc: 0 if loc == I else 2 * c0 if loc == G else c0
    V = lambda loc: -c0 if loc == G else 0
    mu = lambda a, b: c0 if a == I or b == G else 0
    check(V(I) <= 0 and rho(I) <= 0, "certificate source condition failed")
    locations = [I, G, *inst.d]
    flight_count = 0
    for a in locations:
        for b in locations:
            if a in (I, G) and b in (I, G):
                continue
            _, cost = literal_flight(inst, a, b)
            check(mu(a, b) >= 0, "negative certificate price")
            check(V(b) <= V(a) + cost - mu(a, b), "walk-bound inequality failed")
            check(rho(b) <= rho(a) + mu(a, b), "route-bound inequality failed")
            flight_count += 1
    # V is constant in time, so all waiting constraints hold identically.
    bound = inst.p * V(G) + inst.t * rho(G)
    check(bound == inst.s * c0, "wrong positive certificate value")
    check(bound > inst.C, "certificate fails to exclude no-options instance")
    return {"r": r, "q": q, "flight_types_checked": flight_count,
            "bound": bound, "threshold": inst.C, "gap": bound - inst.C,
            "V_time_constant": True, "certificate_rejects": True}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    rows = []
    for r, q in [(2, 2), (3, 2), (4, 3), (7, 8), (12, 2), (31, 3)]:
        relations = [[]] * (r - 2)
        rows.append(one_case(f"empty-endpoints-r{r}-q{q}", r, q, [0], relations,
                             [1], False, "endpoints"))
    for r, q in [(2, 1), (2, 2), (3, 2), (4, 3), (12, 2), (31, 3)]:
        rows.append(one_case(f"empty-start-only-r{r}-q{q}", r, q, [0],
                             [[]] * (r - 2), [], False, "D-repeat"))
    for r, q in [(2, 1), (3, 2), (4, 3), (7, 8), (12, 2)]:
        identity = [(a, a) for a in range(q)]
        for kind in ("endpoints", "D-repeat"):
            rows.append(one_case(f"valid-{kind}-r{r}-q{q}", r, q, [0],
                                 [identity] * (r - 2), [0], True, kind))
    negative_controls = [no_options_certificate(r, q) for r, q in [(2, 1), (3, 2), (7, 3)]]
    output = json.dumps({"schema": 1, "scope": "exact sparse checks; not a formal proof",
                      "cases": rows, "no_options_positive_certificates": negative_controls,
                      "summary": {"witness_cases": len(rows),
                                  "empty_languages": sum(not row["language_nonempty"] for row in rows),
                                  "valid_languages": sum(row["language_nonempty"] for row in rows),
                                  "positive_certificate_controls": len(negative_controls),
                                  "horizon_expansion": False,
                                  "all_checks_passed": True}}, sort_keys=True, indent=2)+'\n'
    if args.output:
        args.output.write_text(output)
    print(output, end='')


if __name__ == "__main__":
    main()
