"""Independent arithmetic controls for the periodic rational-strip product gate.

This is a bounded proof control, not a complete factoring algorithm or a timing
harness. Literal integer inequalities and products are the primary oracles;
small dense polynomial multiplication checks the separately grouped identity.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def floor_sum(n, m, a, b):
    """Signed Euclidean count implementation, checked against literal sums."""
    out = 0
    while True:
        qa, a = divmod(a, m)
        qb, b = divmod(b, m)
        out += qa*n*(n-1)//2 + qb*n
        y = a*n+b
        if y < m:
            return out
        n, b, a, m = y//m, y % m, m, a


def count(t, a, b, w, m):
    return floor_sum(t, m, a, b+w)-floor_sum(t, m, a, b)


def select(rank, p, a, b, w, m):
    low, high = -1, p
    while low+1 < high:
        middle = (low+high)//2
        if count(middle+1, a, b, w, m) > rank:
            high = middle
        else:
            low = middle
    return high


def indicator(i, a, b, w, m):
    return (a*i+b+w)//m-(a*i+b)//m


def literal_membership(i, a, b, w, m):
    z = a*i+b
    # Enumerate integer ordinates and test closed bounds after clearing m>0.
    return sum(z+1 <= m*j <= z+w
               for j in range(z//m-1, (z+w)//m+2))


def multiply(first, second, n):
    coefficients = [0]*(len(first)+len(second)-1)
    for i, x in enumerate(first):
        for j, y in enumerate(second):
            coefficients[i+j] = (coefficients[i+j]+x*y) % n
    return coefficients


def evaluate(coefficients, z, n):
    out = 0
    for coefficient in reversed(coefficients):
        out = (out*z+coefficient) % n
    return out


def ceil_root(n):
    return isqrt(n-1)+1 if n else 0


def run():
    counters = Counter()
    evidence = sha256()
    moduli = (15, 21, 25, 35, 49, 77)
    for m in range(1, 9):
        for a in range(-2, m+3):
            for b in (-m, -1, 0, 1, m):
                for w in range(m+1):
                    p = m//gcd(a, m)
                    support = [i for i in range(p) if indicator(i, a, b, w, m)]
                    retained = count(p, a, b, w, m)
                    check(retained == len(support), 'period count')
                    acquired = [select(j, p, a, b, w, m) for j in range(retained)]
                    check(acquired == support, 'rank acquisition')
                    counters['period_acquisitions'] += 1
                    counters['selected_period_positions'] += retained
                    for k in sorted({0, 1, max(0, p-1), p, p+1, 2*p+3}):
                        n = moduli[counters['strips'] % len(moduli)]
                        literal = [literal_membership(i, a, b, w, m) for i in range(k)]
                        check(all(value in (0, 1) for value in literal), 'thin strip')
                        check(literal == [indicator(i, a, b, w, m) for i in range(k)],
                              'closed-boundary identity')
                        check(literal == [indicator(i % p, a, b, w, m) for i in range(k)],
                              'period identity')
                        check(count(k, a, b, w, m) == sum(literal), 'prefix count')
                        counters['strips'] += 1
                        q, t = divmod(k, p)
                        check(sum(literal) == q*retained+sum(j < t for j in support),
                              'retained-count decomposition')
                        for r, d in ((2, 1), (3, 2), (2, 3)):
                            leaves = [r+d*i for i, occupied in enumerate(literal) if occupied]
                            direct = prod(leaves) % n
                            tail = [r+d*(q*p+j) for j in support if j < t]
                            represented = prod(r+d*(p*ell+j) for ell in range(q)
                                               for j in support)*prod(tail) % n
                            check(direct == represented, 'period product')
                            counters['period_products'] += 1
                            evidence.update(repr((m, a, b, w, k, n, r, d, support, direct)).encode())
                            if q and retained:
                                h = 1 if q < retained else ceil_root((q+retained-1)//retained)
                                check(1 <= h <= q, 'block-length bounds')
                                check(h*retained <= ceil_root(retained*q)+retained,
                                      'degree balance bound')
                                check(q//h <= ceil_root(retained*q), 'evaluation balance bound')
                                counters['balanced_cost_checks'] += 1
                            for h in range(1, min(q, 3)+1):
                                polynomial = [1]
                                for ell in range(h):
                                    for j in support:
                                        polynomial = multiply(polynomial,
                                                              [(r+d*(j+p*ell)) % n, d*p % n], n)
                                check(len(polynomial) == h*retained+1, 'formal degree budget')
                                full = q//h
                                blocks = [evaluate(polynomial, h*z, n) for z in range(full)]
                                remainder = [r+d*(j+p*ell) for ell in range(full*h, q)
                                             for j in support]+tail
                                grouped = prod(blocks)*prod(remainder) % n
                                check(grouped == direct, 'block polynomial evaluation')
                                counters['block_polynomials'] += 1
                                if gcd(d*p, n) > 1:
                                    counters['nonunit_leading_coefficient_cases'] += 1
                                proper_domain = not k or (r >= 2 and r+d*(k-1) < n)
                                if proper_domain and gcd(grouped, n) == n:
                                    components = [(value, z) for z, value in enumerate(blocks)]
                                    components += [(value % n, None) for value in remainder]
                                    value, index = next((value, index) for value, index in components
                                                        if gcd(value, n) > 1)
                                    factor = gcd(value, n)
                                    if factor == n:
                                        check(index is not None, 'proper-range tail cannot be zero')
                                        local = [r+d*(j+p*(index*h+ell)) for ell in range(h)
                                                 for j in support]
                                        factor = next(gcd(x, n) for x in local if gcd(x, n) > 1)
                                        check(len(local) <= h*retained, 'localization leaf budget')
                                        counters['localized_full_gcd_blocks'] += 1
                                    check(1 < factor < n and n % factor == 0, 'localized factor')
                                    counters['full_gcd_localizations'] += 1
                            if not k or (r >= 2 and r+d*(k-1) < n):
                                g = gcd(direct, n)
                                check((g == 1) == all(gcd(x, n) == 1 for x in leaves), 'unit criterion')
                                if g == n:
                                    witness = next(gcd(x, n) for x in leaves if gcd(x, n) > 1)
                                    check(1 < witness < n, 'proper leaf after full gcd')
                                counters['proper_domain_cases'] += 1
    for length in range(1, 9):
        for m in range(2, 8):
            for a in range(1, m):
                for b in range(m):
                    height = (a*(length-1)+b)//m
                    for z in (1, 3):
                        weighted = prod((z+i)**((a*i+b)//m) for i in range(length))
                        thresholds = [(j*m-b+a-1)//a for j in range(1, height+1)]
                        denominator = prod(prod(z+i for i in range(t)) for t in thresholds)
                        numerator = prod(z+i for i in range(length))**height
                        check(weighted*denominator == numerator, 'transpose cross multiplication')
                        counters['transpose_identities'] += 1
    example = dict(n=4, m=3, a=1, b=0, z=3, modulus=15,
                   weighted_product=6, numerator=360, denominator=60)
    check(example['weighted_product']*example['denominator'] == example['numerator'],
          'noninvertible exact quotient')
    check(example['numerator'] % 15 == example['denominator'] % 15 == 0,
          'full-modulus denominator counterexample')
    return dict(schema_version=1, purpose='exact periodic-strip product identities; no timing claim',
                counts=dict(sorted(counters.items())), evidence_sha256=evidence.hexdigest(),
                noninvertible_quotient_example=example)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    record = json.dumps(run(), sort_keys=True, indent=2)+'\n'
    if args.output is None:
        print(record, end='')
    else:
        args.output.write_text(record)


if __name__ == '__main__':
    main()
