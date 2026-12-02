#!/usr/bin/env python3
"""Nonempty geometric stress controls for lazy exact relation collection.

These explicit normalized half-pair lists are not asserted to arise from a
complete disjoint-prime exponent box. This checks the indexed search primitive,
not factoring yield or a benchmark speedup against a factoring package.
"""
import json
from hashlib import sha256
from math import gcd
from factoring_relations import Half, Relation
from factoring_ratio_hybrid import collect


def require(condition, message):
    if not condition:
        raise ValueError(message)


def family(size):
    require(type(size) is int and size >= 20 and size % 5 == 0,
            'stress size must be a multiple of five, at least twenty')
    left = [Half(size+a, size+a-1, (a,))
            for a in range(1, size+1) if (size+a) % 5]
    right = [Half(2, 1, (-1,)), Half(size-1, size//5, (-2,))]
    right.extend(Half(11*i+5, 2*i+1, (i,))
                 for i in range(2, size+2) if i % 5)
    return left, right


def controls():
    samples = []
    for size in (20, 40, 80, 160, 320):
        number, modulus, limit = 5, 1, 2*size
        left, right = family(size)
        require(all(gcd(row.u, row.v) == 1 for row in left+right),
                'half pair not normalized')
        require(len({(row.u, row.v) for row in right}) == len(right),
                'duplicate normalized right slope')
        literal = []
        coarse_count = 0
        for a in left:
            for b in right:
                u, v = a.u*b.u, a.v*b.v
                residual = u-number*v
                # The minimum denominator is exactly one. This cross-product
                # test counts the coarse window independently of its index.
                if abs(residual) <= limit*b.v:
                    coarse_count += 1
                if 0 < abs(residual) <= limit and residual % modulus == 0:
                    literal.append(Relation(u, v, residual, a.exponents+b.exponents))
        literal.sort(key=lambda row: row.exponents)
        found, work = collect(left, right, number, modulus, limit)
        require(tuple(literal) == found, 'hybrid differs from complete pair scan')
        require(len(found) == len(left), 'not exactly one output per query')
        require(all(row.exponents[-1] == -2 for row in found),
                'unexpected factor-pair source')
        require(coarse_count == len(left)*(len(right)-1),
                'coarse window does not contain all intended false candidates')
        require(work['hybrid_activated_buckets'] == 1,
                'the fixed scan budget did not activate the tree')
        require(all(bucket['consumed'] <= bucket['budget'] for bucket in work['buckets']),
                'coarse scan budget exceeded')
        payload = [[row.u, row.v, row.residual, list(row.exponents)] for row in found]
        samples.append(dict(
            size=size, left_rows=len(left), right_rows=len(right),
            complete_pair_checks=len(left)*len(right),
            independent_coarse_window_candidates=coarse_count,
            output_relations=len(found),
            output_sha256=sha256(json.dumps(payload, separators=(',', ':')).encode()).hexdigest(),
            hybrid_window_candidates_scanned=work['hybrid_window_candidates_scanned'],
            hybrid_total_leaf_residual_checks=work['residual_evaluations'],
            hybrid_tree_queries=work['hybrid_tree_queries'],
            hybrid_query_nodes=work['query_nodes_visited'],
            hybrid_support_dot_products=work['hull_dot_products'],
            hybrid_hull_vertices_stored=work['hull_vertices_stored'],
            buckets=work['buckets']))
    return dict(scope='geometric controls, not a full prime-exponent-box benchmark',
                verified_sizes=len(samples), samples=samples)


if __name__ == '__main__':
    print(json.dumps(controls(), indent=2, sort_keys=True))
