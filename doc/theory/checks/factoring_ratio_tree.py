#!/usr/bin/env python3
"""Exact bounded relation reporting with angular order and convex support.

Every original row remains in a leaf. Convex hulls certify empty subtrees; they
never replace the arithmetic relations stored there. See factoring-ratio-tree.md.
"""
from dataclasses import asdict, dataclass
from factoring_relations import Problem, Relation, Work, halves
from factoring_ratio_slabs import RatioWork, ratio_sort


@dataclass
class TreeWork(RatioWork):
    tree_nodes_built: int = 0
    tree_leaves_built: int = 0
    maximum_tree_depth: int = 0
    hull_nodes_built: int = 0
    hull_vertices_stored: int = 0
    maximum_hull_chain_vertices: int = 0
    maximum_hull_node_vertices: int = 0
    hull_coordinate_merge_comparisons: int = 0
    hull_orientation_tests: int = 0
    hull_points_processed: int = 0
    query_nodes_visited: int = 0
    query_nodes_pruned: int = 0
    query_positive_nodes: int = 0
    query_negative_nodes: int = 0
    query_straddling_nodes: int = 0
    query_one_sided_nodes_expanded: int = 0
    query_leaves_checked: int = 0
    maximum_nodes_per_query: int = 0
    ratio_side_tests: int = 0
    hull_support_calls: int = 0
    hull_support_comparisons: int = 0
    hull_dot_products: int = 0


@dataclass(slots=True)
class Node:
    begin: int
    end: int
    lower: tuple
    upper: tuple
    left: object = None
    right: object = None


def coordinate_merge(left, right, work):
    """Merge by (denominator, numerator), charging every comparison."""
    out = []
    i = j = 0
    while i < len(left) and j < len(right):
        work.hull_coordinate_merge_comparisons += 1
        if (left[i].v, left[i].u) <= (right[j].v, right[j].u):
            out.append(left[i]); i += 1
        else:
            out.append(right[j]); j += 1
    return out+left[i:]+right[j:]


def coordinate_sort(rows, work):
    if len(rows) < 2:
        return list(rows)
    mid = len(rows)//2
    return coordinate_merge(coordinate_sort(rows[:mid], work),
                            coordinate_sort(rows[mid:], work), work)


def orientation(a, b, c, work):
    """Orientation of points (denominator, numerator)."""
    work.hull_orientation_tests += 1
    return (b.v-a.v)*(c.u-a.u)-(b.u-a.u)*(c.v-a.v)


def hull_chains(coordinates, work):
    """Return strict lower/upper chains, selecting extremes at repeated x."""
    lower, upper = [], []
    index = 0
    while index < len(coordinates):
        end = index+1
        while end < len(coordinates) and coordinates[end].v == coordinates[index].v:
            end += 1
        low, high = coordinates[index], coordinates[end-1]
        work.hull_points_processed += end-index
        while len(lower) >= 2 and orientation(lower[-2], lower[-1], low, work) <= 0:
            lower.pop()
        lower.append(low)
        while len(upper) >= 2 and orientation(upper[-2], upper[-1], high, work) >= 0:
            upper.pop()
        upper.append(high)
        index = end
    work.hull_nodes_built += 1
    work.hull_vertices_stored += len(lower)+len(upper)
    work.maximum_hull_chain_vertices = max(
        work.maximum_hull_chain_vertices, len(lower), len(upper))
    work.maximum_hull_node_vertices = max(
        work.maximum_hull_node_vertices, len(lower)+len(upper))
    return tuple(lower), tuple(upper)


def build_tree(rows, begin, end, leaf_size, work, depth=0):
    work.tree_nodes_built += 1
    work.maximum_tree_depth = max(work.maximum_tree_depth, depth)
    if end-begin <= leaf_size:
        work.tree_leaves_built += 1
        return Node(begin, end, (), ()), coordinate_sort(rows[begin:end], work)
    middle = (begin+end)//2
    left, left_coordinates = build_tree(rows, begin, middle, leaf_size, work, depth+1)
    right, right_coordinates = build_tree(rows, middle, end, leaf_size, work, depth+1)
    coordinates = coordinate_merge(left_coordinates, right_coordinates, work)
    lower, upper = hull_chains(coordinates, work)
    return Node(begin, end, lower, upper, left, right), coordinates


def support(chain, u, nv, minimum, work):
    """Exact minimum on a lower chain, or maximum on an upper chain.

    Consecutive chain slopes are monotone, so the sign of the difference of
    adjacent dot products changes at most once. No floating-point angle exists.
    """
    work.hull_support_calls += 1
    low, high = 0, len(chain)-1
    while low < high:
        mid = (low+high)//2
        a, b = chain[mid], chain[mid+1]
        fa, fb = u*a.u-nv*a.v, u*b.u-nv*b.v
        work.hull_dot_products += 2
        work.hull_support_comparisons += 1
        if (fa <= fb) if minimum else (fa >= fb):
            high = mid
        else:
            low = mid+1
    row = chain[low]
    work.hull_dot_products += 1
    return u*row.u-nv*row.v


def search(problem, method='tree', *, leaf_size=8):
    """Return every original bounded relation and selected work counters.

    ``leaf_size`` is an explicitly charged fixed implementation parameter.
    The frozen research default is eight; no evaluation-instance tuning occurs.
    """
    if type(problem) is not Problem:
        raise ValueError('Problem required')
    problem.validate()
    if method != 'tree':
        raise ValueError('unknown tree search method')
    if type(leaf_size) is not int or leaf_size < 1:
        raise ValueError('positive integer leaf size required')
    work = TreeWork()
    split = len(problem.primes)//2
    left = halves(problem.primes[:split], problem.exponent_bound, work)
    right = halves(problem.primes[split:], problem.exponent_bound, work)
    work.stored_half_states = len(left)+len(right)
    q, limit = problem.modulus, problem.modulus*problem.cofactor_limit
    grouped = {}
    for row in right:
        if q == 1:
            residue = 0
        else:
            residue = row.u*pow(row.v, -1, q) % q
            work.modular_inversions += 1
            work.residue_products += 1
        grouped.setdefault(residue, []).append(row)
    work.right_groups = len(grouped)
    work.largest_group = max(map(len, grouped.values()), default=0)
    indexed = {}
    for residue, group in grouped.items():
        rows = ratio_sort(group, work)
        root, _coordinates = build_tree(rows, 0, len(rows), leaf_size, work)
        indexed[residue] = rows, root
    found = []
    for a in left:
        nv = problem.number*a.v
        if q == 1:
            target = 0
        else:
            target = nv*pow(a.u, -1, q) % q
            work.modular_inversions += 1
            work.residue_products += 2
        entry = indexed.get(target)
        if entry is None:
            continue
        rows, root = entry
        stack = [root]
        visits_before = work.query_nodes_visited
        while stack:
            node = stack.pop()
            work.query_nodes_visited += 1
            if node.left is None:
                work.query_leaves_checked += 1
                for index in range(node.begin, node.end):
                    b = rows[index]
                    u, v = a.u*b.u, a.v*b.v
                    residual = u-problem.number*v
                    work.residual_evaluations += 1
                    if 0 < abs(residual) <= limit:
                        found.append(Relation(u, v, residual, a.exponents+b.exponents))
                continue
            # Strict signs keep an exactly equal slope on the crossing path.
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
    found.sort(key=lambda row: row.exponents)
    work.output_relations = len(found)
    result = asdict(work)
    result['leaf_size'] = leaf_size
    return tuple(found), result
