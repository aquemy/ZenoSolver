"""Prospective 24-input development cohort; never pass factor labels to search."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from random import Random

BASE = Path(__file__).resolve().parent
MANIFEST = BASE / 'factoring_form_compression_manifest.json'
BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def prime(n):
    if n < 2 or n >= 2**64:
        return False
    if n % 2 == 0:
        return n == 2
    d, s = n-1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n-1):
            continue
        for unused in range(s-1):
            x = x*x % n
            if x == n-1:
                break
        else:
            return False
    return True


def named_numbers(value):
    found = set()
    if isinstance(value, dict):
        for key, item in value.items():
            if key.lower() in ('n', 'number') and type(item) is int:
                found.add(item)
            if key == 'panel' and isinstance(item, list) and len(item) == 8 and type(item[0]) is int:
                found.add(item[0])
            found.update(named_numbers(item))
    elif isinstance(value, list):
        for item in value:
            found.update(named_numbers(item))
    return found


def old_numbers():
    numbers, files = set(), []
    for path in sorted(BASE.glob('factoring_*timing*.json*')):
        if path.name.startswith('factoring_form_'):
            continue
        data = path.read_bytes()
        files.append(dict(file=path.name, sha256=sha256(data).hexdigest()))
        values = [json.loads(line) for line in data.splitlines() if line] if path.suffix == '.jsonl' else [json.loads(data)]
        for value in values:
            numbers.update(named_numbers(value))
    return numbers, files


def generate():
    seen, sources = old_numbers()
    old_count, rng = len(seen), Random(2026120402)
    records = []
    for bits in (24, 32, 40, 48):
        for family in ('balanced', 'unbalanced'):
            a = bits//(2 if family == 'balanced' else 3)
            b = bits-a
            for index in range(3):
                while True:
                    factors = []
                    for width in (a, b):
                        while True:
                            candidate = 2*rng.randrange(1 << (width-2), 1 << (width-1))+1
                            if prime(candidate):
                                factors.append(candidate)
                                break
                    p, q = factors
                    n = p*q
                    if p != q and n not in seen:
                        break
                seen.add(n)
                records.append(dict(id=f'{bits}-{family}-{index}', target_bits=bits,
                                    family=family, n=n, p=p, q=q))
    return dict(seed=2026120402, prior_numbers=old_count, exclusion_sources=sources, inputs=records)


def load():
    value = json.loads(MANIFEST.read_text())
    records = value['inputs']
    if len(records) != 24 or len({r['n'] for r in records}) != 24:
        raise ValueError('wrong development cohort')
    for row in records:
        if not (prime(row['p']) and prime(row['q']) and row['p'] != row['q'] and row['n'] == row['p']*row['q']):
            raise ValueError('invalid cohort product')
    return records


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--generate', action='store_true')
    args = parser.parse_args()
    if args.generate:
        if MANIFEST.exists():
            raise FileExistsError('refusing to replace frozen manifest')
        MANIFEST.write_text(json.dumps(generate(), indent=2, sort_keys=True)+'\n')
    print(json.dumps(dict(inputs=len(load()), manifest=MANIFEST.name), sort_keys=True))
