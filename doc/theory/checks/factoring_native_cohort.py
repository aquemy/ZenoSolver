"""Prospectively fixed random-prime cohort; never supplies labels to solvers."""
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

SEED = 'zenosolver-native-v1-2026-12-04'
SIZES = (32, 40, 48, 56, 64)
SAMPLES = 8
MANIFEST = Path(__file__).with_name('factoring_native_manifest.json')


def prime_by_trial(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def generate():
    counter = 0
    def prime(bits):
        nonlocal counter
        while True:
            data = sha256(f'{SEED}:{counter}'.encode('ascii')).digest()
            counter += 1
            candidate = (int.from_bytes(data, 'big') & ((1 << bits) - 1)) | (1 << (bits - 1)) | 1
            if prime_by_trial(candidate):
                return candidate
    rows = []
    seen = set()
    for size in SIZES:
        for family in ('balanced', 'unbalanced'):
            pbits = size // (2 if family == 'balanced' else 4)
            for sample in range(SAMPLES):
                while True:
                    p, q = prime(pbits), prime(size - pbits)
                    n = p*q
                    if p != q and n not in seen:
                        break
                seen.add(n)
                rows.append(dict(size=size, family=family, sample=sample, n=n,
                                 p=min(p,q), q=max(p,q)))
    return dict(schema_version=1, seed=SEED, sizes=list(SIZES), samples_per_family=SAMPLES,
                candidates_drawn=counter, rows=rows)


def load():
    document = json.loads(MANIFEST.read_text())
    if document['seed'] != SEED or len(document['rows']) != 80:
        raise ValueError('frozen cohort metadata changed')
    return document


def cohort():
    return [{k:r[k] for k in ('size','family','sample','n')} for r in load()['rows']]


if __name__ == '__main__':
    # Refuse overwrite: generation is a prospective experiment artifact.
    with MANIFEST.open('x') as stream:
        json.dump(generate(), stream, indent=2, sort_keys=True)
        stream.write('\n')
