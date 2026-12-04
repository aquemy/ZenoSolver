#!/usr/bin/env python3
"""Lazy exact relation search: cheap rational windows, bounded scan fallback.

Each modular bucket can spend B*max(1,ceil(log2(B))) coarse candidate scans.
Before exceeding that budget, build its exact angular hull tree once and use
that tree for the whole current query and every later query in the bucket.
"""
from dataclasses import asdict, dataclass
from factoring_relations import Problem, Relation, halves
from factoring_ratio_slabs import ratio_sort, ratio_position, endpoint_compare
from factoring_ratio_tree import TreeWork, build_tree, support


@dataclass
class HybridWork(TreeWork):
    hybrid_window_queries: int = 0
    hybrid_tree_queries: int = 0
    hybrid_activated_buckets: int = 0
    hybrid_scan_budget_total: int = 0
    hybrid_window_candidates_scanned: int = 0
    hybrid_window_candidates_counted: int = 0
    hybrid_trigger_candidates: int = 0


@dataclass
class Bucket:
    rows: list
    minimum: int
    budget: int
    consumed: int = 0
    root: object = None


def window_indices(bucket, a, nv, limit, work):
    rows = bucket.rows
    denominator = a.u*bucket.minimum
    centre = nv*bucket.minimum
    low, high = centre-limit, centre+limit
    work.window_groups_visited += 1
    if (endpoint_compare(rows[0], high, denominator, work) > 0 or
            endpoint_compare(rows[-1], low, denominator, work) < 0):
        work.window_groups_rejected += 1
        return 0, 0
    begin = (0 if endpoint_compare(rows[0], low, denominator, work) >= 0
             else ratio_position(rows, low, denominator, False, work))
    end = (len(rows) if endpoint_compare(rows[-1], high, denominator, work) <= 0
           else ratio_position(rows, high, denominator, True, work))
    return begin, end


def report_tree(bucket, a, number, limit, work, found):
    """The same exact traversal as the separately frozen support-tree method."""
    rows, nv = bucket.rows, number*a.v
    stack = [bucket.root]
    visits_before = work.query_nodes_visited
    while stack:
        node = stack.pop()
        work.query_nodes_visited += 1
        if node.left is None:
            work.query_leaves_checked += 1
            for index in range(node.begin, node.end):
                b = rows[index]
                u, v = a.u*b.u, a.v*b.v
                residual = u-number*v
                work.residual_evaluations += 1
                if 0 < abs(residual) <= limit:
                    found.append(Relation(u, v, residual, a.exponents+b.exponents))
            continue
        first = rows[node.begin]
        work.ratio_side_tests += 1
        first_residual = a.u*first.u-nv*first.v
        if first_residual > 0:
            work.query_positive_nodes += 1
            if support(node.lower, a.u, nv, True, work) > limit:
                work.query_nodes_pruned += 1
                continue
            work.query_one_sided_nodes_expanded += 1
        else:
            last = rows[node.end-1]
            work.ratio_side_tests += 1
            last_residual = a.u*last.u-nv*last.v
            if last_residual < 0:
                work.query_negative_nodes += 1
                if support(node.upper, a.u, nv, False, work) < -limit:
                    work.query_nodes_pruned += 1
                    continue
                work.query_one_sided_nodes_expanded += 1
            else:
                work.query_straddling_nodes += 1
        stack.append(node.right)
        stack.append(node.left)
    work.maximum_nodes_per_query = max(
        work.maximum_nodes_per_query, work.query_nodes_visited-visits_before)


def collect(left, right, number, modulus, limit, work=None):
    """Collect from preconstructed positive Half rows; return rows and counters.

    This low-level API supports independent geometric controls. Its contracts
    are positive coordinates, unique right slopes, nonempty right list, N>1,
    Q>=1, H>=0, and coordinates coprime to Q. It does not assert that arbitrary
    supplied rows constitute a disjoint-prime exponent box; ``search`` does.
    Arithmetic witnesses remain attached to every input row. The output bound
    also assumes at most one zero-residual right row per left query, which
    follows from the unique-slope contract.
    """
    if work is None:
        work = HybridWork()
    work.stored_half_states = len(left)+len(right)
    grouped = {}
    for row in right:
        if modulus == 1:
            residue = 0
        else:
            residue = row.u*pow(row.v, -1, modulus) % modulus
            work.modular_inversions += 1
            work.residue_products += 1
        grouped.setdefault(residue, []).append(row)
    work.right_groups = len(grouped)
    work.largest_group = max(map(len, grouped.values()), default=0)
    indexed = {}
    for residue, group in grouped.items():
        rows = ratio_sort(group, work)
        budget = len(rows)*max(1, (len(rows)-1).bit_length())
        work.hybrid_scan_budget_total += budget
        indexed[residue] = Bucket(rows, min(row.v for row in rows), budget)
    found = []
    for a in left:
        nv = number*a.v
        if modulus == 1:
            target = 0
        else:
            target = nv*pow(a.u, -1, modulus) % modulus
            work.modular_inversions += 1
            work.residue_products += 2
        bucket = indexed.get(target)
        if bucket is None:
            continue
        if bucket.root is None:
            work.hybrid_window_queries += 1
            begin, end = window_indices(bucket, a, nv, limit, work)
            count = end-begin
            work.hybrid_window_candidates_counted += count
            if bucket.consumed+count <= bucket.budget:
                bucket.consumed += count
                work.hybrid_window_candidates_scanned += count
                for index in range(begin, end):
                    b = bucket.rows[index]
                    u, v = a.u*b.u, a.v*b.v
                    residual = u-number*v
                    work.residual_evaluations += 1
                    if 0 < abs(residual) <= limit:
                        found.append(Relation(u, v, residual, a.exponents+b.exponents))
                continue
            bucket.root, _coordinates = build_tree(
                bucket.rows, 0, len(bucket.rows), 8, work)
            work.hybrid_activated_buckets += 1
            work.hybrid_trigger_candidates += count
        work.hybrid_tree_queries += 1
        report_tree(bucket, a, number, limit, work, found)
    found.sort(key=lambda row: row.exponents)
    work.output_relations = len(found)
    result = asdict(work)
    result['leaf_size'] = 8
    result['scan_budget_policy'] = 'B*max(1,ceil(log2(B)))'
    result['buckets'] = [dict(residue=residue, size=len(bucket.rows),
                              budget=bucket.budget, consumed=bucket.consumed,
                              activated=bucket.root is not None)
                         for residue, bucket in sorted(indexed.items())]
    return tuple(found), result


def search(problem, method='hybrid'):
    if type(problem) is not Problem:
        raise ValueError('Problem required')
    problem.validate()
    if method != 'hybrid':
        raise ValueError('unknown hybrid search method')
    work = HybridWork()
    split = len(problem.primes)//2
    left = halves(problem.primes[:split], problem.exponent_bound, work)
    right = halves(problem.primes[split:], problem.exponent_bound, work)
    return collect(left, right, problem.number, problem.modulus,
                   problem.modulus*problem.cofactor_limit, work)
