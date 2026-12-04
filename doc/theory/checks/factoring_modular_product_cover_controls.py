"""Bounded exact controls for the modular-product complete-cover gate.

This file implements literal/reference range decomposition only. It is not the
fast 2D polynomial engine, a complete factorer, a timing, or a complexity proof.
No production solver or support-count implementation is imported.
"""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
from random import Random


def need(value, message):
    if not value:
        raise RuntimeError(message)


def ceilq(value):
    return -((-value.numerator)//value.denominator)


def root_up(value):
    root = isqrt(value)
    return root + (root*root < value)


def fourth_bound(left, coefficient, n):
    return left <= 0 or left**4 <= coefficient**4*n


class ReferenceRangeTree:
    """Explicit labels, used only to check canonical range partitions."""
    def __init__(self, points):
        self.degree = 0
        self.secondary_nodes = 0
        self.primary_nodes = 0

        def secondary(items):
            self.secondary_nodes += 1
            self.degree += len(items)
            node = dict(lo=items[0][0], hi=items[-1][0], labels=[i for s, i in items])
            if len(items) > 1:
                mid = len(items)//2
                node['children'] = (secondary(items[:mid]), secondary(items[mid:]))
            return node

        def primary(items):
            self.primary_nodes += 1
            node = dict(lo=items[0][0], hi=items[-1][0],
                        secondary=secondary(sorted((s, i) for w, s, i in items)))
            if len(items) > 1:
                mid = len(items)//2
                node['children'] = (primary(items[:mid]), primary(items[mid:]))
            return node
        self.root = primary(sorted(points))

    def rectangle(self, lo, hi, threshold):
        groups = []

        def prefix(node):
            if node['lo'] > threshold:
                return
            if node['hi'] <= threshold:
                groups.append(node['labels'])
            else:
                for child in node['children']:
                    prefix(child)

        def interval(node):
            if hi < node['lo'] or node['hi'] < lo:
                return
            if lo <= node['lo'] and node['hi'] <= hi:
                prefix(node['secondary'])
            else:
                for child in node['children']:
                    interval(child)
        if lo <= hi:
            interval(self.root)
        return groups



class ReferenceThreeDimensionalTree:
    """Explicit range-tree labels; checks shared tails, not fast evaluation."""
    def __init__(self, points):
        self.degree = 0

        def build(dimension, items):
            items = sorted(items, key=lambda row: (row[dimension], row[2]))
            node = dict(lo=items[0][dimension], hi=items[-1][dimension])
            if dimension < 2:
                node['next'] = build(dimension+1, items)
            else:
                node['labels'] = [row[2] for row in items]
                self.degree += len(items)
            if len(items) > 1:
                middle = len(items)//2
                node['children'] = (build(dimension, items[:middle]),
                                    build(dimension, items[middle:]))
            return node
        self.root = build(0, points)

    def box(self, bounds):
        groups = []
        def visit(node, dimension):
            low, high = bounds[dimension]
            if high < node['lo'] or node['hi'] < low:
                return
            if low <= node['lo'] and node['hi'] <= high:
                if dimension == 2:
                    groups.append(node['labels'])
                else:
                    visit(node['next'], dimension+1)
            else:
                for child in node['children']:
                    visit(child, dimension)
        if all(low <= high for low, high in bounds):
            visit(self.root, 0)
        return groups


def physical_boundaries(n, left, right, x):
    # Independent interpolation and endpoint derivatives, not cleared formulas.
    vleft, vright = Fraction(n, left), Fraction(n, right)
    upper = vleft+(vright-vleft)*(x-left)/(right-left)
    lower = max(vleft-Fraction(n, left*left)*(x-left),
                vright-Fraction(n, right*right)*(x-right))
    return lower, upper


def run():
    random = Random(0x434F56455250524F44)
    counts, maxima, digest = Counter(), Counter(), sha256()
    named = {}

    def evidence(value):
        digest.update((json.dumps(value, sort_keys=True, separators=(',', ':'))+'\n').encode())

    def strip(nmod, length, a, b, m, c, d, n, z, step, requested_h=None, label=None):
        need(nmod >= 2 and length >= 0 and m > 0 and n > 0, 'control strip inputs')
        counts['strips'] += 1
        expected = []
        equality = False
        for i in range(length):
            low, high = Fraction(c*i+d, n), Fraction(a*i+b, m)
            witness = ceilq(low)
            if witness <= high:
                expected.append(i)
                counts['literal_integer_v_witnesses'] += 1
            equality |= low.denominator == 1 or high.denominator == 1
        counts['strips_with_integral_boundary'] += equality
        counts['empty_support_strips'] += not expected
        counts['full_support_strips'] += len(expected) == length
        counts['signed_coefficient_strips'] += min(a, b, c, d) < 0
        counts['negative_physical_step_strips'] += step < 0
        counts['zero_physical_step_strips'] += step == 0
        E, F = n*a-m*c, n*b-m*d
        formula = [i for i in range(length) if n*((a*i+b) % m) <= E*i+F]
        need(expected == formula, 'literal existence versus cleared support')
        counts['support_identity_indices'] += length
        if not length:
            evidence([nmod, length, a, b, m, c, d, n, z, step, expected])
            return expected
        h = min(length, requested_h or root_up(length))
        depth = (h-1).bit_length()+1
        points = [(a*r % m, n*(a*r % m)-E*r, r) for r in range(h)]
        tree = ReferenceRangeTree(points)
        need(tree.degree <= h*depth*depth, 'stored secondary degree bound')
        counts['stored_secondary_degree'] += tree.degree
        counts['primary_nodes'] += tree.primary_nodes
        counts['secondary_nodes'] += tree.secondary_nodes
        counts['base_points'] += h
        counts['repeated_base_residues'] += h-len({w for w, s, r in points})
        maxima['base_points'] = max(maxima['base_points'], h)
        maxima['integer_bits'] = max(maxima['integer_bits'],
            max(abs(v).bit_length() for v in (nmod, length, a, b, m, c, d, n, z, step)))
        blocks, tail = divmod(length, h)
        selected, products, block_indices = [], [], []
        for q in range(blocks):
            shift = (a*q*h+b) % m
            threshold = E*q*h+F-n*shift
            domains = [(0, m-shift-1, threshold), (m-shift, m-1, threshold+n*m)]
            groups, accepted = [], []
            for low, high, bound in domains:
                found = tree.rectangle(low, high, bound)
                literal = sorted(r for w, s, r in points if low <= w <= high and s <= bound)
                flattened = sorted(r for group in found for r in group)
                need(flattened == literal, 'canonical rectangle partition')
                need(len(flattened) == len(set(flattened)), 'rectangle duplicate labels')
                groups.extend(found)
                accepted.extend(flattened)
                counts['rectangle_queries'] += 1
            need(len(accepted) == len(set(accepted)), 'wrap domains overlap')
            need(len(groups) <= 4*depth*depth, 'canonical request bound')
            counts['canonical_requests'] += len(groups)
            counts['wrap_boundary_hits'] += sum(w == m-shift for w, s, r in points)
            indices = sorted(q*h+r for r in accepted)
            selected.extend(indices)
            block_indices.append(indices)
            point = z+step*q*h
            product = 1
            # Literal evaluation of each canonical subset polynomial (not fast).
            for group in groups:
                value = 1
                for r in group:
                    value = value*(point+step*r) % nmod
                product = product*value % nmod
            literal_product = 1
            for i in indices:
                literal_product = literal_product*(z+step*i) % nmod
            need(product == literal_product, 'canonical subset product')
            products.append(product)
            counts['full_blocks'] += 1
        if tail:
            indices = [i for i in range(blocks*h, length) if i in expected]
            selected.extend(indices)
            block_indices.append(indices)
            product = 1
            for i in indices:
                product = product*(z+step*i) % nmod
            products.append(product)
            counts['tail_indices'] += tail
        need(selected == expected, 'blocked versus literal projected support')
        actual, direct = 1, 1
        for product in products:
            actual = actual*product % nmod
        for i in expected:
            direct = direct*(z+step*i) % nmod
        need(actual == direct, 'complete selected product')
        counts['product_checks'] += 1
        if all(1 < z+step*i < nmod for i in expected):
            counts['proper_domain_cases'] += 1
            total_gcd = gcd(actual, nmod)
            if total_gcd > 1:
                nonunit = next(j for j, value in enumerate(products) if gcd(value, nmod) > 1)
                local = gcd(products[nonunit], nmod)
                if local == nmod:
                    proper = [gcd(z+step*i, nmod) for i in block_indices[nonunit]
                              if gcd(z+step*i, nmod) > 1]
                    need(proper and all(1 < value < nmod for value in proper), 'leaf localization')
                    need(len(block_indices[nonunit]) <= h, 'one-block localization budget')
                    counts['whole_gcd_leaf_localizations'] += 1
                else:
                    need(1 < local < nmod, 'proper block gcd')
                    counts['proper_block_localizations'] += 1
        row = [nmod, length, a, b, m, c, d, n, z, step, h, expected, actual]
        if label:
            named[label] = row
        evidence(row)
        return expected

    strip(15, 4, 0, 10, 1, 0, -10, 1, 3, 1, 4, 'whole_gcd_with_proper_leaves')
    strip(9, 2, 0, 0, 1, 0, 0, 1, 3, 0, 2, 'prime_power_repeated_leaf')
    strip(35, 7, 0, -2, 1, 0, 2, 1, 2, 1, 3, 'empty_reversed_strip')
    strip(77, 11, -6, -3, 9, -7, -3, 9, 30, -1, 4, 'signed_wrapped_tail')
    strip(77, 0, 1, 0, 1, 1, 0, 1, 2, 1, label='empty_index_domain')
    for index in range(900):
        length = random.randrange(61)
        nmod = (4, 9, 15, 35, 77, 221)[index % 6]
        strip(nmod, length, random.randrange(-25, 26), random.randrange(-40, 41),
              random.randrange(1, 25), random.randrange(-25, 26), random.randrange(-40, 41),
              random.randrange(1, 25), random.randrange(-20, 60), random.randrange(-5, 6),
              (None, 1, 3, length+3)[index % 4])
    for bits in (65, 129, 257):
        big = 1 << bits
        strip(big+15, 23, -big-7, 3*big+1, big+3, -2*big+1,
              -big+9, big-1, big//2, -11, 7, 'signed_large_'+str(bits))


    # Several offset contexts reuse one base geometry, including empty and
    # shorter-than-h contexts. A third range coordinate handles every tail.
    for a, c, m, n in ((7, 3, 11, 13), (-7, -11, 11, 13), (0, 0, 1, 1)):
        E, step, nmod = n*a-m*c, 2, 221
        for h in (1, 3, 7, 10):
            points = [(a*r % m, n*(a*r % m)-E*r, r) for r in range(h)]
            tree = ReferenceThreeDimensionalTree(points)
            depth = (h-1).bit_length()+1
            need(tree.degree <= h*depth**3, 'shared three-dimensional stored degree')
            counts['shared_geometry_trees'] += 1
            counts['shared_stored_degree'] += tree.degree
            floor_s = min(s for w, s, r in points)
            for context, length in enumerate((0, 1, max(1, h-1), h, h+1, 2*h-1, 2*h+3)):
                b, d, z = 7*context-17, 11-9*context, 20+3*context
                F = n*b-m*d
                expected = [i for i in range(length)
                            if ceilq(Fraction(c*i+d, n)) <= Fraction(a*i+b, m)]
                selected, product = [], 1
                counts['shared_contexts'] += 1
                counts['shared_short_contexts'] += 0 < length < h
                counts['shared_empty_contexts'] += length == 0
                for q in range((length+h-1)//h):
                    remaining = min(h, length-q*h)
                    v = (a*q*h+b) % m
                    threshold = E*q*h+F-n*v
                    accepted = []
                    for lo, hi, bound in ((0, m-v-1, threshold), (m-v, m-1, threshold+n*m)):
                        groups = tree.box(((lo, hi), (floor_s, bound), (0, remaining-1)))
                        need(len(groups) <= 8*depth**3, 'shared canonical box requests')
                        literal = sorted(r for w, s, r in points
                                         if lo <= w <= hi and s <= bound and r < remaining)
                        flat = sorted(r for group in groups for r in group)
                        need(flat == literal, 'shared three-dimensional canonical decomposition')
                        accepted.extend(flat)
                        for group in groups:
                            value = 1
                            for r in group:
                                value = value*(z+step*q*h+step*r) % nmod
                            product = product*value % nmod
                        counts['shared_box_queries'] += 1
                        counts['shared_canonical_requests'] += len(groups)
                    need(len(accepted) == len(set(accepted)), 'shared wrap overlap')
                    selected.extend(sorted(q*h+r for r in accepted))
                    counts['shared_partial_blocks'] += remaining < h
                need(selected == expected, 'shared-tail support')
                literal_product = 1
                for i in expected:
                    literal_product = literal_product*(z+step*i) % nmod
                need(product == literal_product, 'shared-tail product')
                counts['shared_product_checks'] += 1
                evidence(['shared', a, c, m, n, h, length, b, d, z, expected, product])


    def panel(nmod, left, right, modulus):
        counts['physical_panels'] += 1
        need(right*right <= 16*nmod, 'control band bound b0=4')
        if left == right:
            counts['singleton_panels'] += 1
            support = [left] if left % 2 and nmod % left == 0 else []
            return support, 0
        width, period = right-left, modulus*modulus
        denseleft = Fraction(left)+Fraction(period*left*left*right, nmod*width)
        denseright = Fraction(right)-Fraction(period*left*right*right, nmod*width)
        saturated = denseleft <= denseright
        if not saturated:
            tail_test = lambda x: True
        elif denseleft-left >= right-denseright:
            tail_test = lambda x: x < denseleft
        else:
            tail_test = lambda x: x > denseright
        counts['panels_with_saturated_middle'] += saturated
        support, tail = [], []
        for x in range(left+(left % 2 == 0), right+1, 2):
            low, high = physical_boundaries(nmod, left, right, Fraction(x))
            ys = range(ceilq(low), high.numerator//high.denominator+1)
            retained = [y for y in ys if (x*y-nmod) % period == 0]
            counts['literal_physical_y_tests'] += len(ys)
            if retained:
                support.append(x)
            if tail_test(x):
                tail.append(x)
        visits = len({x % modulus for x in tail})
        # Reconstruct every represented affine context independently of the oracle.
        projected = []
        for residue in range(1, modulus, 2):
            ulo = -((residue-left)//modulus)
            uhi = (right-residue)//modulus
            if ulo > uhi:
                continue
            inv = pow(residue, -1, modulus)
            other = nmod*inv % modulus
            slope = -other*inv % modulus
            intercept = ((nmod-residue*other)//modulus)*inv % modulus
            ybase = other+modulus*intercept
            cross = (2*left*right-residue*(left+right))//(modulus*(left+right))
            for start, stop, endpoint in ((ulo, min(uhi, cross), left),
                                          (max(ulo, cross+1), uhi, right)):
                if start > stop:
                    continue
                a = -nmod*modulus-left*right*modulus*slope
                b = nmod*(left+right-residue)-left*right*ybase
                m = left*right*modulus*modulus
                c = -nmod*modulus-endpoint*endpoint*modulus*slope
                d = nmod*(2*endpoint-residue)-endpoint*endpoint*ybase
                n = endpoint*endpoint*modulus*modulus
                indices = strip(nmod, stop-start+1, a, b+a*start, m,
                                c, d+c*start, n, residue+modulus*start, modulus)
                projected.extend(residue+modulus*(start+i) for i in indices)
                counts['triangle_strip_contexts'] += 1
        need(sorted(projected) == support, 'exact triangle projection versus physical oracle')
        counts['triangle_projection_checks'] += 1
        return support, visits

    for case in range(72):
        nmod = 2*random.randrange(30, 1200)+1
        root = isqrt(nmod)
        first, last = max(2, root//2), 2*root+random.randrange(root+1)
        cursor, panels = first, []
        while cursor <= last:
            stop = min(last, cursor+random.randrange(1, root+2)-1)
            panels.append((cursor, stop, 2**random.randrange(1, 5)))
            cursor = stop+1
        support, visits = [], 0
        for left, right, modulus in panels:
            retained, paid = panel(nmod, left, right, modulus)
            support.extend(retained)
            visits += paid
        need(len(support) == len(set(support)), 'physical partition overlap')
        length, T, P = last-first+1, len(support), len(panels)
        need(fourth_bound(Fraction(length-2*T-11*P), 64*visits, nmod),
             'literal acquisition inequality')
        W = P+visits
        need(fourth_bound(Fraction(length-2*T), 64*W, nmod), 'enlarged acquisition bound')
        # Supplied-family cardinalities include square padding and occasional overlap.
        lengths, remaining = [], T
        while remaining:
            size = min(remaining, random.randrange(1, 8))
            lengths.append(root_up(size)**2)
            remaining -= size
        if T and case % 3 == 0:
            lengths.append(root_up(min(T, 3))**2)
            counts['overlapping_product_budgets'] += 1
        budget = W+sum(isqrt(v) for v in lengths)
        need(sum(lengths) >= T and (budget-W)**2 >= sum(lengths), 'coverage/sqrt composition')
        need(fourth_bound(Fraction(length-2*budget*budget), 64*budget, nmod),
             'complete structural budget inequality')
        counts['complete_partitions'] += 1
        counts['acquisition_bound_checks'] += 1
        counts['composed_budget_checks'] += 1
        counts['retained_physical_candidates'] += T
        counts['represented_tail_visits'] += visits
        evidence([nmod, panels, support, visits, lengths, budget])

    # Nonvacuous exact algebra at perfect fourth powers, independent of geometry.
    for root4 in range(1, 9):
        for W in range(1, 5):
            roots = [1, 2, root4]
            T = sum(v*v for v in roots)
            C, cN = 3, root4
            length = 2*T+C*cN*W
            budget = W+sum(roots)
            need(length <= 2*budget*budget+C*cN*budget, 'abstract quadratic substitution')
            counts['exact_composition_algebra_cases'] += 1
            evidence(['algebra', root4**4, W, T, length, budget])

    need(counts['whole_gcd_leaf_localizations'] > 0 and counts['tail_indices'] > 0
         and counts['repeated_base_residues'] > 0 and counts['wrap_boundary_hits'] > 0
         and counts['singleton_panels'] > 0 and counts['panels_with_saturated_middle'] > 0,
         'missing required boundary class')
    return dict(schema_version=1, status='passed',
                scope='bounded exact reference controls; no fast 2D implementation, timings, or factorer',
                seed=0x434F56455250524F44, acquisition_constants=dict(b0=4, C=64),
                counts=dict(sorted(counts.items())), maxima=dict(sorted(maxima.items())),
                named_controls=named, evidence_sha256=digest.hexdigest())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = run()
    text = json.dumps(result, indent=2, sort_keys=True)+'\n'
    if args.output is not None:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
