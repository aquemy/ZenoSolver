"""Deterministic exactness and operation-count controls; no wall-clock claims."""
import argparse
from hashlib import sha256
import json
from math import isqrt
from random import Random

from factoring_quadratic_support import (FloorEngine, QuadraticSupport, dyadic_frontier,
                                          verify_witness)
from factoring_symbolic import lattice_for_residue

MODULI = (4, 16, 64, 256)
MODES = QuadraticSupport.MODES
FRONTIER_NUMBERS = tuple(2 ** e + offset for e in (12, 20, 28, 32) for offset in (1, 17))
FRONTIER_DEPTHS = (0, 1)


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def literal(n, left, right, m, r):
    """Scan a physical rectangle and test original inequalities/congruences."""
    points = []
    for x in range(left, right + 1):
        for y in range((n + right - 1) // right, n // left + 1):
            if (left * right * y <= n * (left + right - x)
                    and left * left * y >= n * (2 * left - x)
                    and right * right * y >= n * (2 * right - x)
                    and x % m == r and (x * y - n) % (m ** 3) == 0):
                points.append((x, y))
    return sorted(points)


def add_numbers(target, source):
    for key, value in source.items():
        if type(value) is int:
            if key == "maximum_argument_bits":
                target[key] = max(target.get(key, 0), value)
            else:
                target[key] = target.get(key, 0) + value


def merge_report(target, source):
    for part in ("preprocessing", "work", "floor"):
        if source[part] is not None:
            add_numbers(target.setdefault(part, {}), source[part])


def correctness():
    rng = Random(20261203)
    engines = (FloorEngine(False), FloorEngine(True))
    for _ in range(600):
        n, m = rng.randrange(60), rng.randrange(1, 80)
        a, b = rng.randrange(-200, 201), rng.randrange(-200, 201)
        expected = sum((a * i + b) // m for i in range(n))
        for engine in engines:
            ensure(engine.sum(n, m, a, b) == expected, "floor-sum mismatch")
    formula_checks = component_checks = 0
    for _ in range(100):
        n = 2 * rng.randrange(2, 100000) + 1
        m = rng.choice(MODULI)
        r = 2 * rng.randrange(m // 2) + 1
        support = QuadraticSupport(n, m, r)
        ensure(support.base == lattice_for_residue(n, m, r), "base lattice mismatch")
        for a in range(support.root):
            actual = support.component(a)
            ensure(actual == lattice_for_residue(n, m * support.root, r + m * a),
                   "Newton-prepared component mismatch")
            component_checks += 1
        for _ in range(20):
            u, v = rng.randrange(-100, 101), rng.randrange(-100, 101)
            x, y = support.base.point(u, v)
            ensure(((v - support.quadratic(u)) % m == 0)
                   == ((x * y - n) % (m ** 3) == 0), "quadratic equivalence mismatch")
            if (v - support.quadratic(u)) % m == 0:
                ensure(support.component(u % support.root).contains(x, y), "component coverage mismatch")
            formula_checks += 1

    cases = set()
    for n in tuple(range(15, 128, 8)) + (143, 187, 391, 899, 10403):
        end = isqrt(n)
        intervals = {(2, min(17, end)), (max(2, end // 2), end)}
        for m in MODULI:
            residues = {1, 3, m - 1}
            # Factor labels are used only in these independent correctness controls.
            residues.update(d % m for d in range(3, end + 1, 2) if n % d == 0)
            for r in residues:
                for a, b in intervals:
                    if a < b:
                        cases.add((n, m, r, a, b))
    literal_points = ranks = witness_checks = factor_witnesses = slab_checks = 0
    for n, m, r, a, b in sorted(cases):
        expected = literal(n, a, b, m, r)
        literal_points += len(expected)
        for mode in MODES:
            support = QuadraticSupport(n, m, r)
            panel = support.panel(a, b)
            ensure(support.count(panel, mode) == len(expected), "literal count mismatch")
            for rank, point in enumerate(expected, 1):
                ensure(support.select(panel, rank, mode) == point, "rank/select mismatch")
                ranks += 1
                ensure(verify_witness(n, a, b, m, r, point), "valid witness rejected")
                witness_checks += 1
                factor_witnesses += point[0] * point[1] == n
            if panel.lo <= panel.hi:
                mid = (panel.lo + panel.hi) // 2
                selected = [point for point in expected if (point[0] - r) // m <= mid]
                ensure(support.count(panel, mode, panel.lo, mid) == len(selected), "slab count mismatch")
                slab_checks += 1
            for bad in (0, len(expected) + 1, True):
                try:
                    support.select(panel, bad, mode)
                except ValueError:
                    pass
                else:
                    raise RuntimeError("invalid rank accepted")
        ensure(not verify_witness(n, a, b, m, r, (b + 1, n)), "outside witness accepted")
    invalid_inputs = 0
    for args in ((True, 4, 1), (2, 4, 1), (10, 4, 1), (17, 2, 1), (17, 8, 1),
                 (17, 16, 2), (17, 16, 16), (17, 16, -1), (17, 16.0, 1)):
        try:
            QuadraticSupport(*args)
        except ValueError:
            invalid_inputs += 1
        else:
            raise RuntimeError("malformed support input accepted")
    return dict(floor_sum_problems=600, floor_sum_evaluations=1200,
                signed_coordinate_equivalences=formula_checks,
                independent_component_constructions=component_checks,
                literal_panels=len(cases), literal_points=literal_points,
                full_count_comparisons=len(cases) * len(MODES),
                rank_select_comparisons=ranks, slab_count_comparisons=slab_checks,
                witness_checks=witness_checks, factor_witness_checks=factor_witnesses,
                rejected_invalid_inputs=invalid_inputs,
                rejected_invalid_ranks=3 * len(cases) * len(MODES))


def frontier_experiment():
    records = []
    for n in FRONTIER_NUMBERS:
        frontiers = [(d, *dyadic_frontier(n, d)) for d in FRONTIER_DEPTHS]
        for depth, intervals, singles in frontiers:
            covered = sorted([x for a, b in intervals for x in range(a, b + 1)] + singles)
            ensure(covered == list(range(2, isqrt(n) + 1)), "frontier does not partition factor range")
        for m in MODULI:
            totals = {mode: {} for mode in MODES}
            outcomes, old_total = [], 0
            contexts = queries = empty_before = empty_after = strict_reductions = 0
            for r in range(1, m, 2):
                contexts += 1
                supports = {mode: QuadraticSupport(n, m, r) for mode in MODES}
                for depth, intervals, _ in frontiers:
                    for a, b in intervals:
                        values = {}
                        for mode in MODES:
                            support = supports[mode]
                            panel = support.panel(a, b)
                            values[mode] = support.count(panel, mode)
                        ensure(len(set(values.values())) == 1, "frontier methods disagree")
                        old = panel.count()
                        new = values["columns"]
                        ensure(0 <= new <= old, "stronger support grew")
                        old_total += old
                        empty_before += old == 0
                        empty_after += new == 0
                        strict_reductions += new < old
                        queries += 1
                        outcomes.append([r, depth, a, b, old, new])
                for mode, support in supports.items():
                    merge_report(totals[mode], support.report(mode))
            digest = sha256(json.dumps(outcomes, separators=(",", ":")).encode()).hexdigest()
            records.append(dict(n=n, modulus=m, contexts=contexts, panel_queries=queries,
                                frontier_depths=list(FRONTIER_DEPTHS),
                                singleton_abscissas_per_depth={str(d): len(s) for d, _, s in frontiers},
                                old_candidate_sum=old_total,
                                stronger_candidate_sum=sum(row[-1] for row in outcomes),
                                empty_before=empty_before, empty_after=empty_after,
                                strict_reductions=strict_reductions,
                                outcome_sha256=digest, methods=totals))
    return records


def distinct_root_family():
    records = []
    for j in range(1, 9):
        m, root = 4 ** j, 2 ** j
        lifted = m * root
        n, a, b = 64 * m ** 4 + 1, 4 * lifted, 8 * lifted - 1
        support = QuadraticSupport(n, m, 1)
        panel = support.panel(a, b)
        upper_engine, slopes = FloorEngine(True), set()
        for k in range(root):
            lattice = support.component(k)
            slopes.add(lattice.slope)
            component = type(panel)(n, a, b, lattice)
            ensure(component.hi - component.lo + 1 == 4, "family component width changed")
            upper_engine.line_sum(component.lo, component.hi, component.upper)
        ensure(len(slopes) == root // 2, "distinct slope formula failed")
        if j >= 2:
            ensure(len(upper_engine.nonterminal_roots) >= root // 4,
                   "nonterminal normalized-root lower bound failed")
        count = support.count(panel, "cached")
        direct = QuadraticSupport(n, m, 1)
        ensure(direct.count(direct.panel(a, b), "columns") == count, "family count mismatch")
        records.append(dict(j=j, modulus=m, n=n, residue=1, interval=[a, b],
                            lifted_components=root, distinct_lifted_slopes=len(slopes),
                            nonterminal_root_lower_bound=root // 4 if j >= 2 else 0,
                            upper_floor=upper_engine.report(),
                            old_count=panel.count(), stronger_count=count,
                            lifted_report=support.report("cached"),
                            direct_report=direct.report("columns")))
    return records


def run():
    return dict(schema_version=1,
                scope="exact support and operation/scaling records; no timing or factoring speedup claim",
                preprocessing_scope="charged separately for every N, M, r and method; reused only within its frontier",
                counters="distinct arithmetic categories, not interchangeable time units; diagnostic sets add instrumentation storage",
                mode_contract="all methods return complete counts; no existence-query early stopping",
                correctness=correctness(),
                frontier_parameters=dict(numbers=list(FRONTIER_NUMBERS), moduli=list(MODULI),
                                         depths=list(FRONTIER_DEPTHS), residues="all odd residues at each modulus"),
                frontiers=frontier_experiment(), distinct_root_family=distinct_root_family())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output")
    args = parser.parse_args()
    encoded = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if args.output:
        with open(args.output, "w") as stream:
            stream.write(encoded)
    else:
        print(encoded, end="")
