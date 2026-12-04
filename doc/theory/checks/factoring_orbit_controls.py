"""Independent exact controls for signed square-orbit compression.

Arithmetic identity oracles do not import implementation helpers. Exhaustive
roots/lifts check the CRT representation; the separate kernel controls compare
production outcomes with literal arithmetic. Supplied factors are oracle-only.
Product/resultant diagnostics count concrete work and are not timings, a fast
resultant implementation, or an evaluation lower bound.
"""
import argparse
from bisect import bisect_left
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path


def need(condition, message):
    if not condition:
        raise ValueError(message)


def isprime(value):
    return value >= 2 and all(value % d for d in range(2, isqrt(value)+1))


def balanced(value, modulus):
    half = (modulus-1)//2
    return (value+half) % modulus-half


def compressed(n, primes, r, a, b):
    need(all(type(x) is int for x in (n, r, a, b)) and n > 1, 'invalid integer parameters')
    need(type(primes) in (tuple, list) and primes and
         all(type(p) is int and p >= 3 and p % 2 and isprime(p) for p in primes)
         and len(set(primes)) == len(primes), 'need distinct odd primes')
    m = prod(primes)
    need(gcd(n, m) == gcd(r, m) == 1, 'nonunit input')
    need((b*r*r-a*n) % m == 0, 'common-lattice congruence failed')
    modulus, coefficients, residues = m*m, [], []
    for prime in primes:
        local_modulus, s = prime*prime, r % prime
        local_center = (a*n*pow(s, -1, local_modulus)+b*s) % local_modulus
        rest = modulus//local_modulus
        idempotent = rest*pow(rest, -1, local_modulus)
        coefficients.append(balanced(local_center*idempotent, modulus))
        rest = m//prime
        residues.append((s*rest*pow(rest, -1, prime)) % m)
    rows = []
    for signs in product((-1, 1), repeat=len(primes)):
        sigma = sum(e*x for e, x in zip(signs, residues)) % m
        raw = sum(e*c for e, c in zip(signs, coefficients))
        carry = (raw+(modulus-1)//2)//modulus
        rows.append(dict(signs=list(signs), sigma=sigma, raw=raw, carry=carry,
                         center=raw-modulus*carry))
    return dict(m=m, modulus=modulus, coefficients=coefficients, rows=rows)


def direct_center(n, modulus, lift, a, b):
    return balanced(a*n*pow(lift, -1, modulus)+b*lift, modulus)


def multiply(first, second, modulus, work):
    values = [0]*(len(first)+len(second)-1)
    for i, a in enumerate(first):
        for j, b in enumerate(second):
            values[i+j] = (values[i+j]+a*b) % modulus
            work['polynomial_coefficient_multiply_adds'] += 1
    return values


def polynomial(roots, modulus, work):
    value = [1]
    for root in roots:
        value = multiply(value, [-root % modulus, 1], modulus, work)
    return value


def horner(coefficients, point, modulus, work):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value*point+coefficient) % modulus
        work['horner_multiply_adds'] += 1
    return value


def bareiss(matrix, work):
    """Integer determinant oracle. No division in the composite residue ring."""
    matrix = [list(row) for row in matrix]
    previous, sign, size = 1, 1, len(matrix)
    for index in range(size-1):
        pivot_row = next((j for j in range(index, size) if matrix[j][index]), None)
        if pivot_row is None:
            return 0
        if pivot_row != index:
            matrix[index], matrix[pivot_row] = matrix[pivot_row], matrix[index]
            sign = -sign
        pivot = matrix[index][index]
        for row in range(index+1, size):
            for column in range(index+1, size):
                numerator = matrix[row][column]*pivot-matrix[row][index]*matrix[index][column]
                value, remainder = divmod(numerator, previous)
                need(remainder == 0, 'Bareiss oracle lost exact divisibility')
                matrix[row][column] = value
                work['integer_multiplications'] += 2
                work['exact_integer_divisions'] += 1
                work['maximum_integer_bits'] = max(work['maximum_integer_bits'], abs(value).bit_length())
            matrix[row][index] = 0
        previous = pivot
    return sign*matrix[-1][-1]


def scalar_resultant(first, second, point, modulus, work):
    """Res(P_first(Y), Y^R P_second(point/Y)), checked over integers."""
    left, right = len(first), len(second)
    aa = polynomial(first, modulus, work)
    bb = [1]
    for root in second:
        bb = multiply(bb, [point % modulus, -root % modulus], modulus, work)
    width = left+right
    ad, bd = aa[::-1], bb[::-1]
    matrix = [[0]*shift+ad+[0]*(right-1-shift) for shift in range(right)]
    matrix += [[0]*shift+bd+[0]*(left-1-shift) for shift in range(left)]
    need(all(len(row) == width for row in matrix), 'invalid Sylvester oracle')
    work['scalar_resultant_calls'] += 1
    work['sylvester_dimension_sum'] += width
    return bareiss(matrix, work) % modulus


def interval_product_evaluate(n, a, b, alpha, representation, points):
    """Concrete exact carry-band evaluator using a right-half interval tree.

    Its polynomials and Horner evaluations are deliberately elementary. Counts
    describe this algorithm; an improved resultant/multipoint method may differ.
    """
    work = Counter()
    m2, cs = representation['modulus'], representation['coefficients']
    middle = len(cs)//2
    left = [sum(e*c for e, c in zip(signs, cs[:middle]))
            for signs in product((-1, 1), repeat=middle)]
    right = sorted(sum(e*c for e, c in zip(signs, cs[middle:]))
                   for signs in product((-1, 1), repeat=len(cs)-middle))
    roots = [pow(alpha, -value, n) for value in right]
    nodes = []

    def build(lo, hi):
        index = len(nodes)
        nodes.append(None)
        if hi-lo == 1:
            coefficients, children = [-roots[lo] % n, 1], None
        else:
            split = (lo+hi)//2
            children = build(lo, split), build(split, hi)
            coefficients = multiply(nodes[children[0]][2], nodes[children[1]][2], n, work)
        nodes[index] = lo, hi, coefficients, children
        work['stored_polynomial_coefficients'] += len(coefficients)
        return index

    def cover(index, lo, hi):
        start, end, _, children = nodes[index]
        if hi <= start or end <= lo:
            return []
        if lo <= start and end <= hi:
            return [index]
        return cover(children[0], lo, hi)+cover(children[1], lo, hi)

    root = build(0, len(right))
    beta, constant = pow(alpha, m2, n), pow(alpha, a*n+b, n)
    cap, half, groups = len(cs)//2, (m2-1)//2, []
    work['half_list_entries'] = len(left)+len(right)
    work['preparation_modular_power_calls'] = len(right)+2
    for left_sum in left:
        left_value = pow(alpha, -left_sum, n)
        work['preparation_modular_power_calls'] += 1
        for carry in range(-cap, cap+1):
            low = bisect_left(right, carry*m2-half-left_sum)
            high = bisect_left(right, (carry+1)*m2-half-left_sum)
            work['binary_search_calls'] += 2
            if low == high:
                continue
            selected = cover(root, low, high)
            multiplier = constant*left_value*pow(beta, carry, n) % n
            groups.append((pow(multiplier, -1, n), pow(multiplier, high-low, n), selected))
            work['preparation_modular_power_calls'] += 3
            work['nonempty_carry_bands'] += 1
            work['canonical_interval_nodes'] += len(selected)
    outputs, queries = [], set()
    for point in points:
        value = 1
        for inverse, scale, selected in groups:
            target = point*inverse % n
            work['evaluation_modular_multiplications'] += 1
            value = value*scale % n
            work['evaluation_modular_multiplications'] += 1
            for index in selected:
                value = value*horner(nodes[index][2], target, n, work) % n
                work['evaluation_modular_multiplications'] += 1
                work['polynomial_evaluation_calls'] += 1
                queries.add((index, target))
        outputs.append(value)
    work['distinct_node_point_queries'] = len(queries)
    return outputs, dict(work)


def kernel_controls(counts, record, examples):
    """Compare the implementation to literal arithmetic, without its helpers."""
    import factoring_orbit_kernel as kernel
    from random import Random

    def valid_result(n, result, negative, forbidden=False):
        need(type(result) is dict and result['status'] in ('factor', negative, 'unresolved'),
             'unknown kernel outcome')
        factor = result['factor']
        if result['status'] == 'factor':
            need(type(factor) is int and 1 < factor < n and n % factor == 0,
                 'kernel returned an invalid positive divisor')
        else:
            need(factor is None, 'nonpositive outcome contains a factor')
        if result['status'] == negative:
            need(not forbidden, 'kernel excluded a literal represented collision/factor')
        need(all(type(value) is int and value >= 0 for value in result['work'].values()),
             'malformed deterministic work count')

    generic_status, wrapper_status, reasons = Counter(), Counter(), Counter()
    # Complete singleton comparison covers full equality, unit differences,
    # proper differences and prime-power GCDs without any callback assumption.
    for n in range(3, 50, 2):
        units = [value for value in range(1, n) if gcd(value, n) == 1]
        for left in units:
            for right in units:
                result = kernel.collision_lists(n, [(left, {'side': 'left'})],
                                                [(right, ['right'])])
                common = gcd(left-right, n)
                valid_result(n, result, 'no_collision', common != 1)
                expected = 'unresolved' if common == n else 'factor' if common > 1 else 'no_collision'
                need(result['status'] == expected, 'singleton collision status disagrees with literal GCD')
                generic_status[result['status']] += 1
                counts['kernel_literal_singleton_pairs'] += 1
                record('kernel_singleton', [n, left, right, result])
    rng = Random(0x5349474E45444F52424954)
    for index in range(480):
        n = (15, 21, 25, 35, 49, 77, 101, 143)[index % 8]
        units = [value for value in range(1, n) if gcd(value, n) == 1]
        left = [(rng.choice(units), {'left': j}) for j in range(rng.randrange(7))]
        right = [(rng.choice(units), ['right', j]) for j in range(rng.randrange(8))]
        literal = [gcd(a-b, n) for a, _ in left for b, _ in right]
        result = kernel.collision_lists(n, left, right)
        valid_result(n, result, 'no_collision', any(value != 1 for value in literal))
        generic_status[result['status']] += 1
        reasons[str(result['reason'])] += 1
        counts['kernel_literal_list_cases'] += 1
        counts['kernel_literal_cross_differences'] += len(literal)
        record('kernel_lists', [n, left, right, result])

    fixtures = [
        (15, [(1, 0), (4, 1), (11, 2)], [(2, 3)], None, 'separation_difference_gcd'),
        (15, [(1, 0)], [(4, 1), (11, 2)], None, 'localized_gcd'),
        (15, [(1, 0), (1, 1)], [(2, 2)], None, 'duplicate_left_residue'),
        (15, [(1, 0)], [(1, 1)], None, 'exact_collision_without_recovery'),
        (15, [(1, 0)], [(1, 1)], lambda left, right: 3, 'exact_recovery'),
        (15, [(3, 0)], [(2, 1)], None, 'input_gcd'),
        (15, [(0, 0)], [(2, 1)], None, 'nonunit_input'),
    ]
    for n, left, right, callback, expected_reason in fixtures:
        result = kernel.collision_lists(n, left, right, callback)
        valid_result(n, result, 'no_collision')
        need(result['reason'] == expected_reason, 'required kernel branch fixture changed')
        counts['kernel_branch_fixtures'] += 1
        record('kernel_branch', [n, left, right, expected_reason, result])
    callbacks = []
    result = kernel.collision_lists(15, [(1, ['left'])], [(1, ['first']), (1, ['second'])],
                                   lambda left, right: callbacks.append((left, right)))
    need(result['status'] == 'no_collision' and len(callbacks) == 2 and
         result['work']['discharged_exact_queries'] == 2, 'duplicate queries lost labelled recoveries')
    callbacks.clear()
    result = kernel.collision_lists(15, [(1, 0), (4, 1)], [(1, 2)],
                                   lambda left, right: callbacks.append((left, right)))
    need(result['status'] == 'factor' and not callbacks, 'unsafe exact deletion preceded separation')
    counts['kernel_callback_contract_checks'] += 2

    def represented(n, moduli, r, a, b, low, high):
        return [p for p in range(2, n) if isprime(p) and n % p == 0 and
                all(p % q in (r % q, -r % q) for q in moduli) and
                low <= a*(n//p)+b*p <= high]

    def wrapper_case(n, moduli, r, a, b, low, high, alpha=2):
        wanted = represented(n, moduli, r, a, b, low, high)
        result = kernel.batch_signed_orbit(n, moduli, r, a, b, low, high, alpha)
        valid_result(n, result, 'no_prime_factor', bool(wanted))
        wrapper_status[result['status']] += 1
        reasons[str(result['reason'])] += 1
        counts['kernel_wrapper_cases'] += 1
        counts['kernel_represented_prime_factors'] += len(wanted)
        counts['kernel_padding_collisions'] += result['work'].get('padding_collisions', 0)
        counts['kernel_exact_line_recoveries'] += result['work'].get('line_recoveries', 0)
        if result['work'].get('padding_collisions') and 'kernel_padding_example' not in examples:
            examples['kernel_padding_example'] = result
        if result['reason'] == 'exact_recovery' and 'kernel_exact_recovery_example' not in examples:
            examples['kernel_exact_recovery_example'] = result
        if 'crt_coefficients' in result:
            m, modulus = prod(moduli), prod(moduli)**2
            literal_signs = [s for s in range(m) if all(s % q in (r % q, -r % q) for q in moduli)]
            literal_centers = sorted(direct_center(n, modulus, s, a, b) for s in literal_signs)
            raw_sums = [sum(e*c for e, c in zip(signs, result['crt_coefficients']))
                        for signs in product((-1, 1), repeat=len(moduli))]
            need(sorted(balanced(raw, modulus) for raw in raw_sums) == literal_centers,
                 'kernel CRT centers differ from literal signed residue centers')
            radius = sum(abs(c) for c in result['crt_coefficients'])
            need(result['t_low'] == -((radius-low)//modulus) and
                 result['t_high'] == (high+radius)//modulus, 'raw-window endpoints differ')
            length = max(0, result['t_high']-result['t_low']+1)
            need(result['carry_window'] == length, 'raw-window length differs')
            if length:
                h = 2**len(moduli)
                sizes = [2**j+length*(h//2**j) for j in range(len(moduli)+1)]
                need(result['planned_list_entries'] == min(sizes) and
                     result['split_bits'] == sizes.index(min(sizes)), 'unequal split is not the specified optimum')
                need(result['left_count']+result['right_count'] == min(sizes), 'generated list size mismatch')
            for p in wanted:
                physical = a*(n//p)+b*p
                candidates = [(physical-z)//modulus for z in raw_sums if (physical-z) % modulus == 0]
                need(candidates and all(result['t_low'] <= t <= result['t_high'] for t in candidates),
                     'carry-expanded window omitted a represented factor')
            counts['kernel_literal_center_checks'] += len(literal_centers)
        record('kernel_wrapper', [n, list(moduli), r, a, b, low, high, alpha, wanted, result])
        return result

    for n in range(3, 128, 2):
        for moduli in ((3,), (5,), (9,), (15,), (3, 5), (5, 7)):
            m = prod(moduli)
            if gcd(n, m) != 1:
                continue
            for r in sorted({1, 2, m-1}):
                if gcd(r, m) != 1:
                    continue
                for b in (-1, 1):
                    for shift in (-1, 0):
                        a = b*r*r*pow(n, -1, m) % m+shift*m
                        windows = [(-1, 1), (-m*m, m*m)]
                        primes = [p for p in range(2, n) if isprime(p) and n % p == 0 and
                                  all(p % q in (r % q, -r % q) for q in moduli)]
                        if primes:
                            center = a*(n//primes[0])+b*primes[0]
                            windows.append((center, center))
                        for low, high in windows:
                            wrapper_case(n, moduli, r, a, b, low, high)
    examples['kernel_carry_witness'] = wrapper_case(77, (3, 5), 7, 13, -1, 136, 136, 3)
    partial = wrapper_case(437, (15,), 1, 8, 1, 203, 203)
    full = wrapper_case(437, (3, 5), 1, 8, 1, 203, 203)
    need(represented(437, (15,), 1, 8, 1, 203, 203) == [] and
         represented(437, (3, 5), 1, 8, 1, 203, 203) == [19], 'composite-modulus scope witness failed')
    examples['composite_modulus_scope'] = dict(n=437, omitted_prime=19, physical_line=203,
        partial_signed_moduli=[15], full_signed_moduli=[3, 5], partial_result=partial, full_result=full)
    wrapper_case(77, (3, 5), 7, 13, -1, 136, 136, 7)
    wrapper_case(77, (3, 5), 7, 13, -1, 136, 136, 0)

    invalid = [(2, [(1, 0)], [(1, 0)]), (True, [], []),
               (15, [(True, 0)], [(1, 0)]), (15, [(1.0, 0)], [(1, 0)]),
               (15, [(-1, 0)], [(1, 0)]), (15, [(15, 0)], [(1, 0)]),
               (15, [(1,)], [(1, 0)]), (15, {1: 0}, [(1, 0)]),
               (15, [(1, 0)], [(1, 0)], 4)]
    for parameters in invalid:
        try:
            kernel.collision_lists(*parameters)
        except ValueError:
            counts['kernel_rejected_malformed_inputs'] += 1
        else:
            raise ValueError('malformed generic kernel input accepted')
    for bad in (True, 1, 15, 2, 3.0, '3'):
        try:
            kernel.collision_lists(15, [(1, 0)], [(1, 0)], lambda left, right: bad)
        except ValueError:
            counts['kernel_rejected_malformed_inputs'] += 1
        else:
            raise ValueError('invalid recovery callback factor accepted')
    base = [77, (3, 5), 7, 13, -1, 136, 136, 3]
    changed = [(0, True), (0, 2), (1, ()), (1, (2,)), (1, (3, 3)),
               (1, (3, 9)), (1, (3, 5.0)), (2, 3), (2, 7.0),
               (3, 12), (3, True), (5, 137), (7, -1), (7, 77)]
    for index, value in changed:
        parameters = base.copy()
        parameters[index] = value
        try:
            kernel.batch_signed_orbit(*parameters)
        except ValueError:
            counts['kernel_rejected_malformed_inputs'] += 1
        else:
            raise ValueError('malformed signed-orbit input accepted')
    for a, b in ((0, 0), (26, -2)):
        parameters = base.copy()
        parameters[3:5] = [a, b]
        try:
            kernel.batch_signed_orbit(*parameters)
        except ValueError:
            counts['kernel_rejected_malformed_inputs'] += 1
        else:
            raise ValueError('invalid/nonprimitive coefficients accepted')
    need(counts['kernel_padding_collisions'] > 0 and counts['kernel_exact_line_recoveries'] > 0,
         'padding and physical recovery branches were not covered')
    need(set(generic_status) == {'factor', 'no_collision', 'unresolved'}, 'generic statuses not all covered')
    need(set(wrapper_status) == {'factor', 'no_prime_factor', 'unresolved'}, 'wrapper statuses not all covered')
    examples['kernel_status_counts'] = dict(generic=dict(generic_status), wrapper=dict(wrapper_status), reasons=dict(reasons))
    examples['kernel_source_sha256'] = sha256(Path(kernel.__file__).read_bytes()).hexdigest()
    examples['kernel_scope'] = ('physical a*(N/p)+b*p; only represented proper prime divisors are excluded; '
                               'pairwise-coprime composite moduli encode their specified signs, not all square roots; '
                               'generic callbacks are trusted semantic obligations, not arbitrary negative certificates')


def main():
    counts, evidence, examples = Counter(), sha256(), {}

    def record(kind, value):
        evidence.update(json.dumps([kind, value], sort_keys=True, separators=(',', ':')).encode()+b'\n')

    cases = []
    for primes in ((3,), (5,), (7,), (3, 5), (3, 7), (5, 7)):
        m = prod(primes)
        for n in range(2, 16):
            if gcd(n, m) != 1:
                continue
            for r in range(1, m):
                if gcd(r, m) != 1:
                    continue
                for b in (-1, 0, 1):
                    a = b*r*r*pow(n, -1, m) % m-m
                    cases.append((n, primes, r, a, b))
    for primes in ((3, 5, 7), (3, 5, 7, 11)):
        m = prod(primes)
        for n in (101, 143, 221, 1009):
            if gcd(n, m) != 1:
                continue
            for r in (1, 2, 4, 11, 16, m-1):
                if gcd(r, m) != 1:
                    continue
                for b in (-3, 1, 2):
                    a = b*r*r*pow(n, -1, m) % m+m
                    cases.append((n, primes, r, a, b))
    for n, primes, r, a, b in cases:
        rep = compressed(n, primes, r, a, b)
        m, modulus, rows = rep['m'], rep['modulus'], rep['rows']
        literal = [s for s in range(m) if (s*s-r*r) % m == 0]
        need(sorted(row['sigma'] for row in rows) == literal, 'CRT signs do not equal complete square orbit')
        need(len(rows) == len(literal) == 2**len(primes), 'orbit multiplicity changed')
        for row in rows:
            sigma = row['sigma']
            center = direct_center(n, modulus, sigma, a, b)
            need(row['center'] == center and abs(row['carry']) <= len(primes)//2, 'balanced center/carry identity')
            lifts = range(m) if m <= 35 else (-m, -1, 0, 1, 2, m//2, m-1, m)
            for offset in lifts:
                need(direct_center(n, modulus, sigma+m*offset, a, b) == center, 'center depends on lift')
                counts['literal_lift_checks'] += 1
            counts['literal_centers'] += 1
        if gcd(a, b) == 1:
            need(len({row['center'] for row in rows}) == len(rows), 'primitive orbit centers collided')
            counts['primitive_center_injectivity_cases'] += 1
        counts['complete_literal_orbits'] += 1
        counts['literal_residues_scanned'] += m
        record('orbit', [n, list(primes), r, a, b, rep])

    # Without ambient primitivity duplicate roots must retain multiplicity.
    for primes in ((3, 5), (3, 5, 7)):
        modulus = prod(primes)**2
        rep = compressed(2, primes, 1, modulus, modulus)
        need(all(row['center'] == 0 for row in rep['rows']), 'nonprimitive duplicate-center witness')
        need(len(rep['rows']) == 2**len(primes), 'duplicate roots were silently removed')
        counts['duplicate_center_cases'] += 1
        record('duplicates', rep)

    wrong = None
    for primes in ((3,), (5,), (3, 5), (3, 7), (5, 7), (3, 5, 7)):
        m = prod(primes)
        for p in (7, 11, 13, 17, 19, 23, 101, 107):
            for q in (11, 17, 29, 31, 49):
                n = p*q
                if gcd(n, m) != 1:
                    continue
                r = p % m
                for b in (-1, 1, 2):
                    for shift in (-1, 0, 1):
                        a = b*r*r*pow(n, -1, m) % m+shift*m
                        rep = compressed(n, primes, r, a, b)
                        chosen = next(row for row in rep['rows'] if row['sigma'] == r)
                        t, rem = divmod(a*q+b*p-chosen['center'], m*m)
                        need(rem == 0, 'true factor does not lie on centered level')
                        for alpha in (2, 3):
                            need(gcd(alpha, n) == 1, 'Fermat fixture base is not a unit')
                            beta = pow(alpha, m*m, n)
                            target = pow(alpha, a*n+b-chosen['center'], n)
                            raw_target = pow(alpha, a*n+b-chosen['raw'], n)
                            need(target % p == pow(beta, t, p), 'true-prime Fermat collision failed')
                            need(target == raw_target*pow(beta, chosen['carry'], n) % n, 'missing carry factor')
                            need(raw_target % p == pow(beta, t-chosen['carry'], p), 'shifted Fermat collision failed')
                            for height in (1, 2, 7):
                                cap = len(primes)//2
                                for index in (0, height-1):
                                    need(-cap <= index-chosen['carry'] <= height-1+cap, 'carry-enlarged window lost a level')
                                    counts['enlarged_window_checks'] += 1
                            counts['fermat_collision_checks'] += 1
                            counts['negative_true_levels'] += t < 0
                            if wrong is None and chosen['carry']:
                                point = pow(beta, t, p)
                                naive = prod((point-pow(alpha, a*n+b-row['raw'], p)) % p for row in rep['rows']) % p
                                correct = prod((point-pow(alpha, a*n+b-row['center'], p)) % p for row in rep['rows']) % p
                                if correct == 0 and naive != 0:
                                    wrong = dict(n=n, p=p, q=q, primes=list(primes), r=r, a=a, b=b,
                                                 alpha=alpha, beta_mod_p=beta % p, chosen=chosen, level=t,
                                                 correct_product_mod_p=correct, wrong_no_carry_product_mod_p=naive)
                            record('fermat', [n, list(primes), a, b, alpha, chosen, t])
    need(wrong is not None and counts['negative_true_levels'] > 0, 'required carry/signed-level witness missing')
    examples['wrong_no_carry'] = wrong

    # A concrete carry-band evaluator and independent scalar-resultant identity.
    diagnostics = []
    prime_list, n, alpha = (3, 5, 7, 11, 13, 17, 19, 23), 1009*1013, 2
    for count in range(1, 9):
        primes = prime_list[:count]
        m = prod(primes)
        a, b = pow(n, -1, m), 1
        rep = compressed(n, primes, 1, a, b)
        modulus, h = m*m, 2**count
        half = count//2
        sums_left = [sum(e*c for e, c in zip(es, rep['coefficients'][:half])) for es in product((-1, 1), repeat=half)]
        sums_right = [sum(e*c for e, c in zip(es, rep['coefficients'][half:])) for es in product((-1, 1), repeat=count-half)]
        first = [pow(alpha, -value, n) for value in sums_left]
        constant, beta = pow(alpha, a*n+b, n), pow(alpha, modulus, n)
        second = [constant*pow(alpha, -value, n) % n for value in sums_right]
        raw_roots = [x*y % n for x in first for y in second]
        centered_roots = [pow(alpha, a*n+b-row['center'], n) for row in rep['rows']]
        need(len(raw_roots) == len(centered_roots) == h, 'half-product lost multiplicity')
        for height in sorted({1, isqrt(h-1)+1}):
            points = [pow(beta, index, n) for index in range(height)]
            expected = [prod((point-root) % n for root in centered_roots) % n for point in points]
            actual, work = interval_product_evaluate(n, a, b, alpha, rep, points)
            need(actual == expected, 'carry-band interval-product evaluation failed')
            scalar_work = Counter()
            enlarged_height = height+2*(count//2)
            if count <= 5:
                for index in range(-(count//2), height+count//2):
                    point = pow(beta, index, n)
                    expected_raw = prod((point-root) % n for root in raw_roots) % n
                    need(scalar_resultant(first, second, point, n, scalar_work) == expected_raw,
                         'scalar resultant differs from full Cartesian product')
                    counts['scalar_resultant_identity_checks'] += 1
            counts['carry_band_evaluation_points'] += height
            diagnostics.append(dict(primes=count, orbit_size=h, half_sizes=[len(first), len(second)],
                  original_height=height, carry_enlarged_height=enlarged_height,
                  independent_scalar_resultant_calls=enlarged_height,
                  scalar_degree_sum_proxy=enlarged_height*max(len(first), len(second)),
                  carry_band_work=work, integer_resultant_oracle_work=dict(scalar_work),
                  literal_oracle_pair_roots=h, literal_oracle_evaluation_multiplications=h*height))
            record('evaluation', diagnostics[-1])
    examples['evaluation_diagnostics'] = diagnostics

    # Strict hypotheses are not optional; all probes use our independent helper.
    invalid = ((2, (2,), 1, 1, 1), (2, (3, 3), 1, 1, 1), (2, (9,), 1, 1, 1),
               (3, (3,), 1, 1, 1), (2, (3,), 3, 1, 1), (2, (3,), 1, 0, 1),
               (True, (3,), 1, 1, 1), (2, (), 1, 1, 1), (2, (3,), 1.0, 1, 1))
    for parameters in invalid:
        try:
            compressed(*parameters)
        except ValueError:
            counts['rejected_invalid_orbit_inputs'] += 1
        else:
            raise ValueError('malformed orbit input accepted')
    kernel_controls(counts, record, examples)
    return dict(schema_version=2, coefficient_convention="a*(N/p)+b*p", status='passed', counts=dict(sorted(counts.items())),
                evidence_sha256=evidence.hexdigest(), examples=examples,
                source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                scope='exact independent orbit, carry, lift, collision and product identities; operation counts belong only to the displayed elementary evaluators, with no timing or universal evaluation lower bound')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    text = json.dumps(main(), sort_keys=True, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end='')
