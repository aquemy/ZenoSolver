"""Bounded exact controls for periodic-band support; no factorer or timings."""
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path
from random import Random

from factoring_fine_cover_cf import bounded_convergent, prepare, safe_radius


def require(condition, message='control failed'):
    if not condition:
        raise ValueError(message)


def width(n, left, delta, a, b):
    right = left+delta
    vertices = ((Fraction(left), Fraction(n, left)),
                (Fraction(right), Fraction(n, right)),
                (Fraction(2*left*right, left+right), Fraction(2*n, left+right)))
    values = [((2*a-b)*x+b*y)/4 for x, y in vertices]
    return max(values)-min(values), values


def literal_cf(num, den, cap):
    value, terms, result = Fraction(num, den), [], None
    while True:
        whole = value.numerator//value.denominator
        terms.append(whole)
        convergent = Fraction(terms[-1])
        for term in reversed(terms[:-1]):
            convergent = term+1/convergent
        if convergent.denominator > cap:
            return result.numerator, result.denominator
        result = convergent
        value -= whole
        if not value:
            return result.numerator, result.denominator
        value = 1/value


def binary_radius(n, left, a, b, target):
    residual = abs((2*a-b)*left*left-b*n)
    def acceptable(delta):
        return b*n*delta*delta+residual*left*delta <= 4*target*left**3
    low, high = 0, 1
    while acceptable(high):
        high *= 2
    while low+1 < high:
        middle = (low+high)//2
        if acceptable(middle):
            low = middle
        else:
            high = middle
    return low


def product(values, modulus):
    result = 1
    for value in values:
        result = result*value % modulus
    return result


def polynomial(roots, modulus):
    coefficients = [1]
    for root in roots:
        output = [0]*(len(coefficients)+1)
        for i, coefficient in enumerate(coefficients):
            output[i] = (output[i]+root*coefficient) % modulus
            output[i+1] = (output[i+1]+coefficient) % modulus
        coefficients = output
    return coefficients


def evaluate(coefficients, point, modulus):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value*point+coefficient) % modulus
    return value


def run():
    counts, digest = Counter(), hashlib.sha256()
    rng = Random(2026120421)
    def record(value):
        digest.update(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()+b'\n')

    # An independent bounded literal existential search over v checks the
    # closed-endpoint convention, including K=b exactly and signed u/a.
    for b in range(1, 9):
        for a in range(-5, 6):
            if gcd(a, b) != 1:
                continue
            for low in (-3, 0, 4):
                for k in range(b+3):
                    high = low+k-1
                    period = []
                    for u in range(-2*b, 3*b):
                        literal = any(low <= a*u+b*v <= high for v in range(-32, 33))
                        formula = ((high-a*u)//b-(low-1-a*u)//b) > 0
                        residue = any((level-a*u) % b == 0 for level in range(low, high+1))
                        require(literal == formula == residue)
                        if k >= b:
                            require(literal)
                        if 0 <= u < b:
                            period.append(literal)
                        counts['literal_band_coordinates'] += 1
                    require(sum(period) == min(k, b))
                    counts['band_cases'] += 1
                    counts['closed_saturation_boundaries'] += k == b
                    record((a, b, low, k, period))

    # Fixed slope/thickness has at most two mechanical-word shapes as the
    # intercept varies. The phase is derived arithmetically, not searched.
    for modulus in range(1, 9):
        for slope in range(-4, 5):
            common = gcd(slope, modulus)
            period, reduced = modulus//common, slope//common
            for thickness in range(modulus+1):
                shapes = set()
                for intercept in range(-5, 6):
                    quotient, remainder = divmod(intercept, common)
                    reduced_width = (remainder+thickness)//common
                    phase = quotient*pow(reduced, -1, period) % period if period > 1 else 0
                    shapes.add(reduced_width)
                    for i in range(-period, 2*period+1):
                        original = ((slope*i+intercept+thickness)//modulus
                                    -(slope*i+intercept)//modulus)
                        shifted = ((reduced*(i+phase)+reduced_width)//period
                                   -(reduced*(i+phase))//period)
                        require(original == shifted and original in (0, 1))
                        counts['phase_coordinates'] += 1
                    counts['phase_cases'] += 1
                    record((modulus, slope, thickness, intercept, reduced_width, phase))
                require(len(shapes) <= 2)

    # Aligned complete periods can share a single block polynomial, including
    # different phases/origins and composite rings. Partial-period costs are
    # deliberately outside this conditional identity.
    for period in range(1, 9):
        for retained in range(period+1):
            support = [j for j in range(period) if (3*j+1) % period < retained]
            for stride in (1, 2, 3):
                for block in (1, 2, 4):
                    for modulus in (15, 25, 77):
                        coefficients = polynomial((stride*(j+period*t)
                                                   for t in range(block) for j in support), modulus)
                        for origin in (-7, 2, 9):
                            for offset in (0, block, 3*block):
                                expected = product((origin+stride*(j+period*t)
                                                    for t in range(offset, offset+block) for j in support), modulus)
                                actual = evaluate(coefficients, origin+stride*period*offset, modulus)
                                require(actual == expected)
                                counts['shared_block_evaluations'] += 1
                        record((period, retained, stride, block, modulus, coefficients))

    # General exact vertex ranges check the constant used in the CF argument.
    for unused in range(1500):
        n, left = rng.randrange(1, 100001), rng.randrange(1, 301)
        delta, b, a = rng.randrange(1, left+1), rng.randrange(1, 21), rng.randrange(-30, 31)
        actual, unused_values = width(n, left, delta, a, b)
        residual = abs((2*a-b)*left*left-b*n)
        f = Fraction(residual*delta, left*left)+Fraction(b*n*delta*delta, left**3)
        require(actual >= f/48)
        counts['signed_range_lower_bounds'] += 1
        record((n, left, delta, a, b, actual.numerator, actual.denominator))

    # Local panels cover huge integers without constructing exponentially
    # many panels. Binary search and tail-rebuilt CF are separate oracles.
    local_records = []
    for j in (256, 257, 512, 4096, 65536, 1 << 26):
        for n in ((j-1)**5+1, j**5-1):
            limit = isqrt(n)
            for left in (2*j*j+1, (2*j*j+limit)//2, limit):
                if left > limit:
                    continue
                cap = (left+j*j-1)//(j*j)
                a, b = literal_cf(n+left*left, 2*left*left, cap)
                require((a, b) == bounded_convergent(n+left*left, 2*left*left, cap))
                delta = binary_radius(n, left, a, b, j)
                require(delta == safe_radius(n, left, (a, b), j)[0])
                require(2*j <= delta < left)
                actual, values = width(n, left, delta, a, b)
                require(actual > Fraction(j, 13))
                ceil_sqrt_j = isqrt(j-1)+1
                require(b <= ceil_sqrt_j <= Fraction(j, 13))
                # Canonical coordinate offset changes endpoint rounding.
                offset = (2*a-b)+b*(n % 4)
                values = [value-Fraction(offset, 4) for value in values]
                low = min(values); high = max(values)
                levels = high.numerator//high.denominator-(-((-low.numerator)//low.denominator))+1
                require(levels >= b)
                if j >= 4096:
                    require(levels >= 3*b)
                    counts['q3_saturation_panels'] += 1
                counts['large_local_panels'] += 1
                local_records.append(dict(n_bits=n.bit_length(), j=j, left=left,
                                          normal=[a, b], radius=delta, levels=levels))
                record(local_records[-1])

    # One actual complete CF cover exercises terminal clipping separately.
    n = (1 << 40)-3
    cover = prepare(n)
    saturated = terminal = 0
    for panel in cover['panels']:
        if panel['kind'] != 'cf':
            continue
        if panel['right'] < panel['left']+panel['radius']:
            terminal += 1
            continue
        require(panel['row'][3] >= panel['normal'][1])
        saturated += 1
    require(saturated > 0 and terminal <= 1)
    counts['complete_cover_nonterminal_panels'] = saturated
    counts['complete_cover_clipped_panels'] = terminal
    record((n, len(cover['panels']), saturated, terminal))

    return dict(schema_version=1, status='passed', counts=dict(counts),
                evidence_sha256=digest.hexdigest(), local_panels=local_records,
                complete_cover=dict(n=n, panels=len(cover['panels']),
                                    nonterminal_saturated=saturated, clipped=terminal),
                scope='exact band/phase identities and bounded CF geometry; no factorer, timing, or full-triangle density claim')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    text = json.dumps(run(), sort_keys=True, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end='')
