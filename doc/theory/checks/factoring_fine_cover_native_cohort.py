"""Prospective 24-input CF/native cohort; audit labels never enter a solver."""
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

SEED = 'zenosolver-cf-native-v1-2026-12-04'
SIZES = (24, 28, 32, 36, 40, 44)
SAMPLES = 2
MANIFEST = Path(__file__).with_name('factoring_fine_cover_native_manifest.json')


def prime_by_trial(n):
    if n < 2:
        return False
    if n % 2 == 0 or n % 3 == 0:
        return n in (2, 3)
    limit = isqrt(n)
    return all(n % d and (d+2 > limit or n % (d+2)) for d in range(5, limit+1, 6))


def generate():
    counter = 0
    def prime(bits):
        nonlocal counter
        while True:
            data = sha256(f'{SEED}:{counter}'.encode('ascii')).digest()
            counter += 1
            value = (int.from_bytes(data, 'big') & ((1 << bits)-1)) | (1 << (bits-1)) | 1
            if prime_by_trial(value):
                return value
    rows, seen = [], set()
    for size in SIZES:
        for family in ('balanced', 'unbalanced'):
            pbits = size//(2 if family == 'balanced' else 4)
            for sample in range(SAMPLES):
                while True:
                    p, q = prime(pbits), prime(size-pbits)
                    n = p*q
                    if p != q and n.bit_length() == size and n not in seen:
                        break
                seen.add(n)
                rows.append(dict(size=size, family=family, sample=sample, n=n,
                                 p=min(p, q), q=max(p, q)))
    return dict(schema_version=1, seed=SEED, sizes=list(SIZES), samples_per_family=SAMPLES,
                candidates_drawn=counter, rows=rows)


def load():
    value = json.loads(MANIFEST.read_text())
    if value.get('seed') != SEED or len(value.get('rows', [])) != 24:
        raise ValueError('frozen CF/native cohort metadata differs')
    return value


def cohort():
    return [{key: row[key] for key in ('size', 'family', 'sample', 'n')} for row in load()['rows']]


if __name__ == '__main__':
    with MANIFEST.open('x') as stream:
        json.dump(generate(), stream, indent=2, sort_keys=True)
        stream.write('\n')
