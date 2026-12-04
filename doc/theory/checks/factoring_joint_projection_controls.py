"""Independent exact controls for two projections of the same factor pair.

This is a bounded arithmetic oracle, not an implemented joint search kernel or
complete factorer. No production factoring helper is imported. Literal divisor
lists check both-root line recovery, inverse-coordinate exclusion, integrality,
and modular product identities. No timing or performance claim is made.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path


def need(condition, message):
    if not condition:
        raise ValueError(message)


def line_roots(n, a, b, level):
    """All proper integer x satisfying a*x+b*(n/x)=level."""
    need(all(type(x) is int for x in (n, a, b, level)) and n > 1 and (a or b),
         'invalid line input')
    if a == 0:
        candidates = [] if level == 0 or (b*n) % level else [b*n//level]
    else:
        discriminant = level*level-4*a*b*n
        if discriminant < 0:
            return []
        root = isqrt(discriminant)
        if root*root != discriminant:
            return []
        candidates = [(level+sign*root)//(2*a) for sign in (-1, 1)
                      if (level+sign*root) % (2*a) == 0]
    return sorted({x for x in candidates if 1 < x < n and n % x == 0 and
                   a*x+b*(n//x) == level})


def smaller_projection(n, matrix, first, second):
    """Reference exact-block oracle; both roots are checked before membership."""
    a, b, c, d = matrix
    need(a*d-b*c != 0, 'singular projection matrix')
    result = set()
    if len(first) <= len(second):
        for u in first:
            result.update(x for x in line_roots(n, a, b, u) if c*x+d*(n//x) in second)
    else:
        for v in second:
            result.update(x for x in line_roots(n, c, d, v) if a*x+b*(n//x) in first)
    return sorted(result)


def poly_roots(roots, modulus):
    coefficients = [1]
    for root in roots:
        following = [0]*(len(coefficients)+1)
        for i, value in enumerate(coefficients):
            following[i] = (following[i]-root*value) % modulus
            following[i+1] = (following[i+1]+value) % modulus
        coefficients = following
    return coefficients


def evaluate(coefficients, point, modulus):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value*point+coefficient) % modulus
    return value


def main():
    counts, evidence, examples = Counter(), sha256(), {}

    def record(kind, value):
        evidence.update(json.dumps([kind, value], sort_keys=True, separators=(',', ':')).encode()+b'\n')

    # Signed and zero coefficients are valid, but a whole zero row is not.
    for n in range(2, 81):
        divisors = [x for x in range(2, n) if n % x == 0]
        for a, b in product(range(-2, 3), repeat=2):
            if not (a or b):
                continue
            levels = sorted(set(range(-6, 7)) | {a*x+b*(n//x) for x in divisors})
            for level in levels:
                expected = [x for x in divisors if a*x+b*(n//x) == level]
                actual = line_roots(n, a, b, level)
                need(actual == expected, 'line root recovery differs from literal divisors')
                counts['line_cases'] += 1
                counts['zero_coefficient_line_cases'] += a == 0 or b == 0
                counts['two_root_line_cases'] += len(actual) == 2
                record('line', [n, a, b, level, actual])

    matrices = [matrix for matrix in product(range(-1, 2), repeat=4)
                if matrix[0]*matrix[3]-matrix[1]*matrix[2] != 0]
    exclusions, positives, whole = 0, 0, 0
    for n in range(2, 81):
        divisors = [x for x in range(2, n) if n % x == 0]
        anchor = divisors[0] if divisors else max(1, isqrt(n))
        for matrix in matrices:
            a, b, c, d = matrix
            delta = a*d-b*c
            u0, v0 = a*anchor+b*(n//anchor), c*anchor+d*(n//anchor)
            blocks = [((-2, -1, 0, 1), (-1, 0, 1, 2)),
                      (tuple(range(u0-1, u0+2)), tuple(range(v0-1, v0+2))),
                      ((), (v0,))]
            for first, second in blocks:
                expected = [x for x in divisors if a*x+b*(n//x) in first and c*x+d*(n//x) in second]
                need(smaller_projection(n, matrix, first, second) == expected,
                     'smaller-projection recovery lost a same-pair witness')
                counts['joint_block_cases'] += 1
                counts['joint_block_witnesses'] += len(expected)
                differences = []
                for u, v in product(first, second):
                    left, right = d*u-b*v, a*v-c*u
                    conic = left*right-delta*delta*n
                    integral = left % delta == right % delta == 0
                    if integral:
                        x, y = left//delta, right//delta
                        need((conic == 0) == (x*y == n), 'inverse projection identity failed')
                        need(a*x+b*y == u and c*x+d*y == v, 'inverse projection failed')
                    need(conic % n == (left*right) % n, 'joint conic did not split modulo N')
                    differences.append(left % n)
                    counts['literal_projection_pairs'] += 1
                if gcd(delta, n) == 1:
                    retained = [value for value in differences if value]
                    residual = prod(retained) % n
                    divisor = gcd(residual, n)
                    if divisor == 1:
                        need(not expected, 'unit cross-product excluded a real factor pair')
                        exclusions += 1
                    elif divisor < n:
                        need(n % divisor == 0, 'cross-product positive is not a divisor')
                        positives += 1
                    else:
                        whole += 1
                    for x in expected:
                        need((delta*x) % n != 0 and gcd(delta*x, n) == x,
                             'proper-divisor collision or whole-N-zero rule failed')
                        counts['all_proper_divisor_collisions'] += 1
                    counts['unit_determinant_blocks'] += 1
                record('block', [n, list(matrix), list(first), list(second), expected])

    # Product evaluation agrees with the full Cartesian oracle. Exact-zero
    # factors are removed individually here; this is not a fast implementation.
    for n in (15, 21, 25, 35, 49, 77, 101, 105):
        for b, d in product(range(-2, 3), repeat=2):
            for first, second in (((-2, 0, 3), (-1, 0, 2)), ((1, 1, 4), (1, 2, 2)),
                                  ((8, 11), (8,)), ((), (0, 1))):
                roots, queries = [d*u % n for u in first], [b*v % n for v in second]
                polynomial = poly_roots(roots, n)
                via_poly = prod(evaluate(polynomial, query, n) for query in queries) % n
                literal = prod((query-root) % n for root in roots for query in queries) % n
                need(via_poly == literal, 'Cartesian product/multipoint identity failed')
                deflated = prod(evaluate(poly_roots([root for root in roots if root != query], n), query, n)
                                for query in queries) % n
                nonzero_literal = prod((query-root) % n for root in roots for query in queries if root != query) % n
                need(deflated == nonzero_literal, 'individual exact-zero deletion failed')
                unique_roots, unique_queries = sorted(set(roots)), sorted(set(queries))
                deduplicated = prod((query-root) % n for root in unique_roots for query in unique_queries
                                    if root != query) % n
                need((gcd(deduplicated, n) == 1) == (gcd(deflated, n) == 1),
                     'residue deduplication changed the unit exclusion')
                proper_before = {gcd(query-root, n) for root in roots for query in queries
                                 if 1 < gcd(query-root, n) < n}
                proper_after = {gcd(query-root, n) for root in unique_roots for query in unique_queries
                                if 1 < gcd(query-root, n) < n}
                need(proper_before == proper_after, 'residue deduplication changed a proper-GCD incidence')
                counts['residue_deduplication_checks'] += 1
                counts['polynomial_product_cases'] += 1
                record('product', [n, b, d, list(first), list(second), via_poly, deflated])

    # Both exact marginal sets can be inhabited by different factor pairs.
    n, matrix, first, second = 105, (1, 1, 1, -1), (38,), (-16,)
    left_roots, right_roots = line_roots(n, 1, 1, 38), line_roots(n, 1, -1, -16)
    need(left_roots == [3, 35] and right_roots == [5] and
         smaller_projection(n, matrix, first, second) == [], 'unrelated exact marginal counterexample failed')
    examples['unrelated_exact_marginals'] = dict(n=n, matrix=matrix, first=first, second=second,
                                                first_roots=left_roots, second_roots=right_roots,
                                                reconstructed_pair=[11, 27], reconstructed_product=297)
    # Even the SAME prime can divide both modular marginal tests without a
    # joint physical witness. Such a GCD already gives a useful factor of N.
    n, alpha, u, v = 35, 2, 8, 6
    first_gcd = gcd(pow(alpha, 1+n-u, n)-1, n)
    second_gcd = gcd(pow(alpha, 1-n-v, n)-1, n)
    need(first_gcd == second_gcd == 5 and smaller_projection(n, (1, 1, 1, -1), (u,), (v,)) == [],
         'common-prime modular marginal counterexample failed')
    examples['same_prime_modular_marginals'] = dict(n=n, alpha=alpha, matrix=[1, 1, 1, -1],
                                                   first=[u], second=[v], gcds=[first_gcd, second_gcd],
                                                   reconstructed_pair=[7, 1])
    # A whole-N exact match cannot justify deleting all roots at that query.
    n, matrix, first, second = 15, (2, 1, 1, 1), (8, 11), (8,)
    need(smaller_projection(n, matrix, first, second) == [3], 'query-deletion counterexample missing')
    need([u-v for u in first for v in second] == [0, 3], 'query differences changed')
    examples['unsafe_whole_query_deletion'] = dict(n=n, matrix=matrix, first=first, second=second,
                                                  differences=[0, 3], represented_pair=[3, 5],
                                                  left_derivative_gcd=3)
    # The determinant-unit condition is necessary for discarding exact zeros.
    need(smaller_projection(15, (15, 0, 0, 1), (45,), (5,)) == [3], 'nonunit determinant fixture failed')
    examples['nonunit_determinant'] = dict(n=15, matrix=[15, 0, 0, 1], delta=15,
                                          first=[45], second=[5], difference=45,
                                          difference_mod_n=0, represented_pair=[3, 5])
    # The conic equation alone can describe a nonintegral rational pair.
    a, b, c, d, u, v, n = 2, 0, 0, 1, 3, 10, 15
    delta, left, right = a*d-b*c, d*u-b*v, a*v-c*u
    need(left*right == delta*delta*n and left % delta != 0, 'integrality counterexample failed')
    examples['missing_integrality'] = dict(n=n, matrix=[a, b, c, d], first=[u], second=[v],
                                           rational_pair=['3/2', '10'])
    need(line_roots(15, 1, 1, 8) == [3, 5] and
         smaller_projection(15, (1, 1, 1, -1), (8,), (2,)) == [5], 'second root was lost')
    examples['second_root_needed'] = dict(n=15, matrix=[1, 1, 1, -1], first=[8], second=[2],
                                         line_roots=[3, 5], joint_roots=[5])
    for parameters in ((15, 0, 0, 1), (1, 1, 1, 2), (True, 1, 1, 2),
                       (15, 1.0, 1, 8), (15, 1, 1, '8')):
        try:
            line_roots(*parameters)
        except ValueError:
            counts['rejected_invalid_line_inputs'] += 1
        else:
            raise ValueError('invalid line input accepted')
    need(exclusions and positives and whole, 'cross-product GCD classes not all covered')
    examples['cross_product_gcd_classes'] = dict(unit_exclusions=exclusions, proper_factors=positives,
                                                unresolved_whole_modulus=whole)
    for key, value in sorted(examples.items()):
        record('example', [key, value])
    return dict(schema_version=1, status='passed', counts=dict(sorted(counts.items())),
                examples=examples, evidence_sha256=evidence.hexdigest(),
                source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                scope='bounded independent arithmetic controls, not a joint search kernel; exclusion covers all proper divisors; auxiliary factors need not be represented by the block; no timing, novelty, or competitive factoring claim')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    text = json.dumps(main(), sort_keys=True, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end='')
