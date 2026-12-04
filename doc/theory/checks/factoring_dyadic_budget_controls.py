"""Exact controls for the restricted dyadic table-budget floor.

These are algebra, row/mask and preparation controls, not a benchmark or a
factoring lower bound. Large inputs are prepared only. The four bounded kernel
fixtures distinguish planned baby length from early order-GCD execution.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path

from factoring_global_batching import batch_layer_union
from factoring_screened_search import prepare

BASE = Path(__file__).resolve().parent


def need(condition, message):
    if not condition:
        raise ValueError(message)


def left_for(n):
    need(type(n) is int and n >= 64, 'dyadic witness needs integer N>=64')
    limit = isqrt(n)//4
    return 1 << (limit.bit_length()-1)


def retained(left):
    exponent = left.bit_length()-1
    return (left+2*(-1)**exponent)//3


def mask(n, a, b, c0):
    """Literal four unit pairs; independent of all production mask helpers."""
    return [r for r in range(3) if any((x*y-n) % 3 == 0 and
            (a*x+b*y-c0-4*r) % 3 == 0 for x in (1, 2) for y in (1, 2))]


def split(n, row):
    a, b, c0, count = row
    return [(a, b, c0+4*r, 1+(count-1-r)//3)
            for r in mask(n, a, b, c0) if r < count]


def ceil_root(value):
    return isqrt(value-1)+1 if value else 0


def physical_vertices(n, left):
    right = 2*left-1
    return [(F(left), F(n, left)), (F(right), F(n, right)),
            (F(2*left*right, left+right), F(2*n, left+right))]


def main():
    counts, digest = Counter(), sha256()
    examples = {}

    def record(kind, data):
        digest.update(json.dumps([kind, data], sort_keys=True, separators=(',', ':')).encode())
        digest.update(b'\n')

    # Algebra does not need primality, oddness or a factorization routine.
    algebra = list(range(64, 8193))
    for exponent in (1, 2, 3, 7, 15, 31, 47, 61):
        left = 1 << exponent
        algebra.extend(64*left*left+offset for offset in (-1, 0, 1))
    for n in algebra:
        left = left_for(n)
        need(left >= 2 and 16*left*left <= n < 64*left*left, 'maximal dyadic witness')
        right, width = 2*left-1, left-1
        need(right <= isqrt(n), 'witness is not a full partition panel')
        difference = 16*left*left*width-2*left*right*(left+right)
        need(difference == 2*left*(2*left*left-3*left-1) > 0, 'strict screen constant')
        need(n*width > 2*left*right*(left+right), 'witness failed strict screen')
        count = retained(left)
        need(count >= 0 and 3*count >= left-2, 'exact count lower bound')
        # Equivalent to R(L)>sqrt(N)/24-2/3; no floating roots.
        need(n < (24*count+16)**2, 'strict square-root count bound')
        baby = ceil_root(count)
        if n >= 1024:
            need((48*count)**2 > n and (48*baby*baby)**2 > n, 'finite quarter-root constant')
        counts['algebra_cases'] += 1
        record('algebra', [n, left, count, baby])

    # Literal positions and split-residue lengths, including the zero-survivor L=2.
    for exponent in range(1, 13):
        left, length = 1 << exponent, 1 << (exponent-1)
        xs = list(range(left+1, 2*left, 2))
        literal = [x for x in xs if x % 3]
        need(len(xs) == length and len(literal) == retained(left), 'literal coordinate survivor count')
        for n in (16*left*left+1, 16*left*left+3):
            need(n % 2 and n % 3, 'mask fixture is not a unit context')
            row = (2, 0, 2*left+2, length)
            allowed = mask(n, *row[:3])
            rows = split(n, row)
            decoded = sorted((c0+12*k)//2 for _, _, c0, count in rows for k in range(count))
            need(decoded == literal, 'literal split lost/duplicated a coordinate')
            need(len(allowed) == 2 and sum(r[3] for r in rows) == retained(left), 'coordinate mask count')
            counts['literal_mask_cases'] += 1
            counts['literal_coordinate_positions'] += length
            record('mask', [left, n % 3, allowed, rows])

    # Signed directions over the full real triangle, with literal index checks.
    for n in (67, 257, 1027, 4099, 65537):
        left = left_for(n)
        vertices = physical_vertices(n, left)
        lattice = [((x-1)/2, (y-(n % 4)-(x-1))/4) for x, y in vertices]
        for a in range(-4, 5):
            for b in range(-4, 5):
                if gcd(a, b) != 1:
                    continue
                values = [a*u+b*v for u, v in lattice]
                low, high = min(values), max(values)
                need(high-low >= F(left-1, 2), 'direction beat forced coordinate width')
                lower, upper = -((-low.numerator)//low.denominator), high.numerator//high.denominator
                length = max(0, upper-lower+1)
                need(length >= left//2-1, 'complete real interval lost its integer-level floor')
                aa, bb = 2*a-b, b
                c0 = 4*lower+aa+bb*(n % 4)
                allowed = mask(n, aa, bb, c0)
                need(len(allowed) in (1, 2), 'primitive direction has empty unit image')
                literal = sum(k % 3 in allowed for k in range(length))
                need(literal == sum(row[3] for row in split(n, (aa, bb, c0, length))), 'signed mask rounding')
                need(literal >= length//3 >= (left-2)//6, 'arbitrary-direction retained floor')
                counts['signed_direction_cases'] += 1
                counts['literal_signed_levels'] += length
                record('direction', [n, a, b, lower, upper, allowed, literal])

    # Strict boundary: the first full-bin threshold is exactly 60, not 64.
    for exponent in range(1, 63):
        left = 1 << exponent
        numerator = 2*left*(2*left-1)*(3*left-1)
        floor_threshold = numerator//(left-1)
        need(floor_threshold*(left-1) <= numerator < (floor_threshold+1)*(left-1), 'threshold rounding')
        need(16*left*left > F(numerator, left-1), 'sufficient constant was not strict')
        counts['threshold_pairs'] += 1
    need(left_for(64) == 2 and left_for(255) == 2 and left_for(256) == 4, 'first dyadic transition')
    examples['small_zero_witness'] = dict(n=67, left=2, retained=0)
    need(retained(2) == 0 and prepare(67)['work']['baby_length'] == 0, 'small-N zero budget changed')
    need(mask(1029, 2, 0, 18) == [], 'nonunit countercase unexpectedly has a unit pair')
    examples['excluded_nonunit_context'] = dict(n=1029, left=8, unit_mask=[])
    for n, reason in ((4096, 'even'), (4095, 'small_prime'), (10201, 'square')):
        result = prepare(n)
        need(result['terminal'] and result['reason'] == reason and result['work']['baby_length'] == 0,
             'precheck countercase changed')
        need(n >= 1024, 'precheck countercase too small to refute unconditional budget')
        counts['precheck_countercases'] += 1
    for malformed in (None, True, 63, 0, -1, 64.0, '64'):
        try:
            left_for(malformed)
        except ValueError:
            counts['rejected_witness_inputs'] += 1
        else:
            raise ValueError('invalid theorem input accepted')

    # Both exact preparations, all selected rows reconstructed by literal masks.
    inputs = [n for n in range(65, 2049, 2) if gcd(n, 30) == 1 and isqrt(n)**2 != n]
    large = []
    for exponent in (8, 16, 32, 64, 96, 128):
        for sign in (-1, 1):
            n = (1 << exponent)+sign
            while gcd(n, 30) != 1 or isqrt(n)**2 == n:
                n += 2*sign
            large.append(n)
    inputs.extend(n for n in large if n not in inputs)
    for n in inputs:
        first, second = prepare(n, screen=False), prepare(n, screen=True)
        need(not first['terminal'] and not second['terminal'], 'unexpected precheck in admissible preparation')
        for key in ('panels', 'layers', 'selected', 'layout'):
            need(first[key] == second[key], 'screen changed prepared '+key)
        independently_split = [part for row in first['layers'] for part in split(n, row)]
        need(independently_split == first['selected'], 'production mask differs from literal unit pairs')
        left = left_for(n)
        pairs = list(zip([p for p in first['panels'] if p['kind'] != 'singleton'], first['layers']))
        witness = [(p, row) for p, row in pairs if p['left'] == left]
        need(len(witness) == 1, 'witness panel missing/duplicated')
        panel, row = witness[0]
        need(panel == dict(left=left, right=2*left-1, kind='prime_exclusion', normal=[1, 0],
                           lower=left//2, upper=left-1), 'coordinate descriptor mismatch')
        need(row == (2, 0, 2*left+2, left//2), 'coordinate physical row mismatch')
        need(sum(part[3] for part in split(n, row)) == retained(left), 'witness retained count mismatch')
        total = sum(row[3] for row in independently_split)
        baby = ceil_root(total)
        need(total >= retained(left) and n < (24*total+16)**2, 'complete selected count below floor')
        need(first['work']['retained_layer_total'] == total and first['work']['baby_length'] == baby,
             'production planned budget mismatch')
        if n >= 1024:
            need((48*total)**2 > n and (48*baby*baby)**2 > n, 'production finite budget bound')
        # Sampling alternative positive budget sizes tests the exact AM-GM proxy,
        # never execution or a performance comparison.
        for size in sorted({1, max(1, baby//2), max(1, baby), max(1, 2*baby), max(1, total)}):
            giants = sum((row[3]+size-1)//size for row in independently_split)
            need(size*giants >= total and (size+giants)**2 >= 4*total, 'planned-list tradeoff')
            counts['alternate_budget_checks'] += 1
        counts['preparation_pairs'] += 1
        counts['independently_split_rows'] += len(first['layers'])
        if n.bit_length() > 12:
            counts['large_preparation_pairs'] += 1
            examples.setdefault('large_preparations', []).append(dict(n=n, bits=n.bit_length(), left=left,
                     witness_retained=retained(left), selected_total=total, baby_length=baby))
        record('prepare', [n, left, total, baby, first['selected']])
    need(max(n.bit_length() for n in inputs) == 129, 'large preparation coverage changed')

    # Fixed old/small fixtures only. No complete search/fallback is invoked here.
    phase_examples = []
    for n in (1027, 187, 257, 2147483647):
        prepared = prepare(n)
        baby = prepared['work']['baby_length']
        beta, value, exit_at, divisor = pow(2, 12, n), 1, None, None
        for index in range(1, baby):
            value = value*beta % n
            divisor = gcd(value-1, n)
            if divisor != 1:
                exit_at = index
                break
        outcome = batch_layer_union(n, prepared['selected'], step=12, alpha=2)
        work = outcome['work']
        need(work['baby_length'] == baby, 'kernel planned length changed')
        if exit_at is not None:
            need(work['modular_multiplications'] == exit_at and work['gcds'] == exit_at+1,
                 'early baby-loop execution mismatch')
            need(work.get('giant_steps', 0) == 0, 'early order exit entered giant phase')
            if divisor == n:
                need(outcome['status'] == 'unresolved' and outcome['reason'] == 'order', 'full-order exit mismatch')
                counts['full_modulus_order_exits'] += 1
            else:
                need(outcome['factor'] == divisor and outcome['status'] == 'factor', 'proper order-GCD exit mismatch')
                counts['proper_order_exits'] += 1
            need(exit_at < baby-1, 'fixture did not stop before prescribed baby construction ended')
        else:
            need(work.get('giant_steps', 0) > 0 and work['modular_multiplications'] >= baby-1
                 and work['gcds'] >= baby, 'reached giant phase without completed baby loop')
            counts['reached_giant_fixtures'] += 1
        phase_examples.append(dict(n=n, baby_length=baby, baby_loop_exit=exit_at, status=outcome['status'],
                                   factor=outcome['factor'], reason=outcome['reason'], work=work))
        record('kernel_phase', phase_examples[-1])
    examples['kernel_phases'] = phase_examples
    sources = ('factoring_dyadic_budget_controls.py', 'factoring_screened_search.py',
               'factoring_global_batching.py', 'factoring_sparse_search.py')
    return dict(schema_version=1, status='passed', counts=dict(sorted(counts.items())),
                evidence_sha256=digest.hexdigest(), examples=examples,
                source_sha256={name: sha256((BASE/name).read_bytes()).hexdigest() for name in sources},
                scope='exact algebra, literal masks, preparation and bounded kernel-phase controls; no timing or universal factoring lower bound')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    encoded = json.dumps(main(), sort_keys=True, indent=2)+'\n'
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded, end='')
