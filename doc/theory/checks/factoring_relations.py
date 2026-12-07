#!/usr/bin/env python3
"""Exact bounded smooth-relation search, not a general factoring algorithm.

No Pareto deletion is performed. The range join preserves every signed-exponent
assignment satisfying the same absolute residual bound as the literal controls.
All validation is active under Python -O. See factoring-relations.md.
"""
from dataclasses import dataclass, asdict
from math import gcd, isqrt, prod


def integer(value, name, minimum=None):
    if type(value) is not int or (minimum is not None and value < minimum):
        raise ValueError(f'invalid {name}')


def prime(value):
    integer(value, 'prime', 2)
    if any(value % d == 0 for d in range(2, isqrt(value)+1)):
        raise ValueError('factor-base entry is not prime')


@dataclass(frozen=True)
class Problem:
    number: int
    primes: tuple
    exponent_bound: int
    modulus_factors: tuple
    cofactor_limit: int

    @property
    def modulus(self):
        return prod(p**e for p, e in self.modulus_factors)

    @property
    def factor_base(self):
        return tuple(sorted((*self.primes, *(p for p, _ in self.modulus_factors))))

    def validate(self):
        integer(self.number, 'number', 2)
        integer(self.exponent_bound, 'exponent bound', 0)
        integer(self.cofactor_limit, 'cofactor limit', 0)
        if type(self.primes) is not tuple or type(self.modulus_factors) is not tuple:
            raise ValueError('tuple factor bases required')
        seen = set()
        for p in self.primes:
            prime(p)
            if p in seen or gcd(p, self.number) != 1:
                raise ValueError('duplicate prime or input has an easy factor')
            seen.add(p)
        for item in self.modulus_factors:
            if type(item) is not tuple or len(item) != 2:
                raise ValueError('invalid modulus factor')
            p, e = item
            prime(p)
            integer(e, 'modulus exponent', 1)
            if p in seen or gcd(p, self.number) != 1:
                raise ValueError('reserved prime overlaps or input has an easy factor')
            seen.add(p)


@dataclass(frozen=True)
class Half:
    u: int
    v: int
    exponents: tuple


@dataclass(frozen=True)
class Relation:
    u: int
    v: int
    residual: int
    exponents: tuple


@dataclass
class Work:
    prime_power_values: int = 0
    half_expansions: int = 0
    half_multiplications: int = 0
    half_states: int = 0
    modular_inversions: int = 0
    residue_products: int = 0
    right_groups: int = 0
    largest_group: int = 0
    sorting_comparisons: int = 0
    denominator_groups_visited: int = 0
    endpoint_divisions: int = 0
    search_comparisons: int = 0
    residual_evaluations: int = 0
    residual_modulus_tests: int = 0
    output_relations: int = 0
    stored_half_states: int = 0


def halves(primes, bound, work):
    rows = [Half(1, 1, ())]
    for p in primes:
        powers = tuple(p**e for e in range(bound+1))
        work.prime_power_values += len(powers)
        new = []
        for row in rows:
            for e in range(-bound, bound+1):
                new.append(Half(row.u * powers[max(e, 0)],
                                row.v * powers[max(-e, 0)], row.exponents+(e,)))
                work.half_expansions += 1
                work.half_multiplications += 2
        rows = new
    work.half_states += len(rows)
    return rows


def merge_sort(rows, work):
    """Deterministic comparison count, independent of Python's sorting version."""
    if len(rows) < 2:
        return list(rows)
    mid = len(rows)//2
    left, right = merge_sort(rows[:mid], work), merge_sort(rows[mid:], work)
    result = []
    i = j = 0
    while i < len(left) and j < len(right):
        work.sorting_comparisons += 1
        if left[i].u <= right[j].u:
            result.append(left[i]); i += 1
        else:
            result.append(right[j]); j += 1
    return result + left[i:] + right[j:]


def bisect_u(rows, value, right, work):
    lo, hi = 0, len(rows)
    while lo < hi:
        mid = (lo+hi)//2
        work.search_comparisons += 1
        if rows[mid].u < value or (right and rows[mid].u == value):
            lo = mid+1
        else:
            hi = mid
    return lo


def search(problem, method='range'):
    problem.validate()
    if method not in ('cartesian', 'residue', 'range'):
        raise ValueError('unknown search method')
    work = Work()
    split = len(problem.primes)//2
    left = halves(problem.primes[:split], problem.exponent_bound, work)
    right = halves(problem.primes[split:], problem.exponent_bound, work)
    work.stored_half_states = len(left)+len(right)
    q, limit = problem.modulus, problem.modulus*problem.cofactor_limit
    grouped = {}
    if method != 'cartesian':
        for row in right:
            residue = row.u * pow(row.v, -1, q) % q
            work.modular_inversions += 1
            work.residue_products += 1
            key = residue if method == 'residue' else (residue, row.v)
            grouped.setdefault(key, []).append(row)
        work.right_groups = len(grouped)
        work.largest_group = max(map(len, grouped.values()), default=0)
        if method == 'range':
            by_residue = {}
            for (residue, denominator), rows in grouped.items():
                by_residue.setdefault(residue, []).append(
                    (denominator, merge_sort(rows, work)))
            grouped = by_residue
    found = []

    def consider(a, b, test_modulus):
        u, v = a.u*b.u, a.v*b.v
        residual = u-problem.number*v
        work.residual_evaluations += 1
        if test_modulus:
            work.residual_modulus_tests += 1
            if residual % q:
                return
        if 0 < abs(residual) <= limit:
            found.append(Relation(u, v, residual, a.exponents+b.exponents))

    for a in left:
        if method == 'cartesian':
            for b in right:
                consider(a, b, True)
            continue
        target = problem.number*a.v*pow(a.u, -1, q) % q
        work.modular_inversions += 1
        work.residue_products += 2
        if method == 'residue':
            for b in grouped.get(target, ()):
                consider(a, b, False)
        else:
            for denominator, rows in grouped.get(target, ()):
                work.denominator_groups_visited += 1
                centre = problem.number*a.v*denominator
                low = -((-(centre-limit))//a.u)
                high = (centre+limit)//a.u
                work.endpoint_divisions += 2
                begin = bisect_u(rows, low, False, work)
                end = bisect_u(rows, high, True, work)
                for index in range(begin, end):
                    consider(a, rows[index], False)
    work.output_relations = len(found)
    # Canonicalization is shared presentation/postprocessing; timings include it.
    found.sort(key=lambda r: r.exponents)
    return tuple(found), asdict(work)


def verify_relation(problem, row):
    """Reconstruct from signed exponents independently of half/join operations."""
    problem.validate()
    if type(row) is not Relation or type(row.exponents) is not tuple:
        raise ValueError('invalid relation shape')
    for value, name in ((row.u, 'U'), (row.v, 'V'), (row.residual, 'residual')):
        integer(value, name)
    if len(row.exponents) != len(problem.primes):
        raise ValueError('wrong exponent vector size')
    u = v = 1
    for p, e in zip(problem.primes, row.exponents):
        integer(e, 'signed exponent')
        if abs(e) > problem.exponent_bound:
            raise ValueError('exponent out of range')
        if e > 0:
            u *= p**e
        else:
            v *= p**(-e)
    if (row.u, row.v) != (u, v) or gcd(u, v) != 1:
        raise ValueError('wrong normalized pair')
    r = u-problem.number*v
    if row.residual != r or r == 0 or r % problem.modulus:
        raise ValueError('wrong arithmetic relation')
    if abs(r) > problem.modulus*problem.cofactor_limit:
        raise ValueError('residual bound exceeded')
    return True


def smooth_record(problem, row, work):
    verify_relation(problem, row)
    value = abs(row.residual)
    r_exponents = []
    for p in problem.factor_base:
        exponent = 0
        while True:
            work['smooth_divisibility_tests'] += 1
            if value % p:
                break
            value //= p
            exponent += 1
        r_exponents.append(exponent)
    if value != 1:
        return None
    active = dict(zip(problem.primes, row.exponents))
    u_exponents = tuple(max(active.get(p, 0), 0) for p in problem.factor_base)
    parity = int(row.residual < 0)
    for index, (u_e, r_e) in enumerate(zip(u_exponents, r_exponents), 1):
        parity |= ((u_e-r_e) % 2) << index
    return dict(relation=row, u_exponents=u_exponents,
                r_exponents=tuple(r_exponents), parity=parity)


def check_square_witness(number, x, y, factor):
    for value, name in ((number, 'N'), (x, 'X'), (y, 'Y'), (factor, 'factor')):
        integer(value, name)
    if number < 2 or not (0 <= x < number and 0 <= y < number):
        raise ValueError('invalid square residues')
    if (x*x-y*y) % number or not (1 < factor < number) or number % factor:
        raise ValueError('invalid square factor witness')
    if factor not in (gcd(x-y, number), gcd(x+y, number)):
        raise ValueError('factor not produced by the square witness')
    return True


def recover(problem, relations):
    """Retain all smooth relations; try deterministic GF(2) dependencies.

Success is verified. Failure says nothing about primality or the existence of
other relations. Equal parity vectors are NOT deduplicated.
"""
    problem.validate()
    work = dict(relations_checked=0, smooth_divisibility_tests=0,
                smooth_relations=0, basis_rank=0, parity_xors=0,
                dependency_attempts=0, square_checks=0, gcd_calls=0)
    smooth = []
    for original_index, row in enumerate(relations):
        work['relations_checked'] += 1
        record = smooth_record(problem, row, work)
        if record is not None:
            record['original_index'] = original_index
            smooth.append(record)
    work['smooth_relations'] = len(smooth)
    basis = {}
    witnesses = []
    for index, record in enumerate(smooth):
        vector, provenance = record['parity'], 1 << index
        while vector:
            pivot = vector.bit_length()-1
            if pivot not in basis:
                basis[pivot] = (vector, provenance)
                break
            other, combo = basis[pivot]
            vector ^= other
            provenance ^= combo
            work['parity_xors'] += 1
        if vector:
            continue
        work['dependency_attempts'] += 1
        selected = [i for i in range(index+1) if provenance >> i & 1]
        differences = [sum(smooth[i]['u_exponents'][j]-smooth[i]['r_exponents'][j]
                           for i in selected) for j in range(len(problem.factor_base))]
        if any(e % 2 for e in differences) or sum(
                smooth[i]['relation'].residual < 0 for i in selected) % 2:
            raise RuntimeError('invalid parity dependency')
        x = y = 1
        for p, difference in zip(problem.factor_base, differences):
            half = difference//2
            if half >= 0:
                x = x*pow(p, half, problem.number) % problem.number
            else:
                y = y*pow(p, -half, problem.number) % problem.number
        work['square_checks'] += 1
        if (x*x-y*y) % problem.number:
            raise RuntimeError('dependency failed exact square check')
        for difference in (x-y, x+y):
            work['gcd_calls'] += 1
            factor = gcd(difference, problem.number)
            if 1 < factor < problem.number:
                check_square_witness(problem.number, x, y, factor)
                witnesses.append(dict(factor=factor, x=x, y=y,
                                      relation_indices=tuple(smooth[i]['original_index'] for i in selected)))
    work['basis_rank'] = len(basis)
    return dict(work=work, factors=sorted(set(w['factor'] for w in witnesses)),
                witnesses=witnesses)
