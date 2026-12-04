"""Bounded differential controls; never reads benchmark manifests or records times."""
import argparse
from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
from random import Random
import json
import subprocess

CHECKS = Path(__file__).resolve().parent
import factoring_global_batching as global_search
import factoring_layer_bsgs as arithmetic


def ensure(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def run(binary):
    rng = Random(2026120407)
    commands, expected, labels = [], [], []
    outcomes, branches = Counter(), Counter()

    def append(label, tokens, value):
        labels.append(label)
        commands.append(' '.join(map(str, tokens)))
        expected.append(value)

    def batch(n, rows, step=12, alpha=2):
        result = global_search.batch_layer_union(n, rows, step, alpha)
        append('batch', ['B', n, step, alpha, len(rows), *(x for row in rows for x in row)], result)
        outcomes[result['status'] + ':' + str(result['reason'])] += 1
        for key in ('padding_collisions', 'collision_localizations', 'exact_collisions'):
            branches[key] += bool(result['work'].get(key))
        if result['status'] == 'factor':
            ensure(1 < result['factor'] < n and n % result['factor'] == 0, 'invalid proper factor')
        elif result['status'] == 'no_prime_factor' and n < 1024:
            ensure(global_search.verify_layer_union_exclusion(n, rows, step, alpha), 'negative oracle checker failed')

    def polynomial(n, a, b):
        work = Counter()
        got = arithmetic.polynomial_multiply(a, b, n, work)
        oracle = [] if not a or not b else [sum(a[j] * b[i-j] for j in range(len(a))
                 if 0 <= i-j < len(b)) % n for i in range(len(a)+len(b)-1)]
        ensure(got == oracle, 'polynomial oracle mismatch')
        append('polynomial', ['P', n, len(a), len(b), *a, *b], dict(values=got, work=dict(work)))

    def product(n, roots):
        work = Counter()
        got = arithmetic.product_polynomial(roots, n, work)
        oracle = [1]
        for root in roots:
            new = [0] * (len(oracle)+1)
            for i, coefficient in enumerate(oracle):
                new[i] = (new[i] - root*coefficient) % n
                new[i+1] = (new[i+1] + coefficient) % n
            oracle = new
        ensure(got == oracle, 'polynomial oracle mismatch')
        append('product', ['R', n, len(roots), *roots], dict(values=got, work=dict(work)))

    def evaluate(n, beta, steps, coefficients):
        work = Counter()
        got = arithmetic.geometric_evaluate(coefficients, beta, steps, n, work)
        ensure(got == [sum(c*pow(beta, i*j, n) for j,c in enumerate(coefficients)) % n
                       for i in range(steps)], 'geometric evaluation oracle mismatch')
        append('evaluate', ['E', n, beta, steps, len(coefficients), *coefficients],
               dict(values=got, work=dict(work)))

    for index in range(5000):
        n = rng.randrange(3, 512)
        rows = []
        for j in range(rng.randrange(0, 8)):
            a,b = rng.randrange(-20,21), rng.randrange(-20,21)
            if a == b == 0: a = 1
            rows.append((a,b,rng.randrange(-1000,1001),rng.randrange(0,70)))
        if rows and index % 5 == 0: rows.append(rows[0])
        batch(n, rows, rng.choice((1,4,12,16,64)), rng.randrange(n))

    # Deterministic previously established collision witnesses, not timing inputs.
    saved = json.loads((CHECKS/'factoring_global_batching_results.json').read_text())
    for entry in saved['examples'].values():
        batch(entry['n'], entry['layers'], entry['step'], entry['alpha'])

    for args in [(17,[(1,1,0,9)],4,2), (35,[(1,1,0,9)],4,0), (35,[],4,0),
                 (35,[(1,1,10,0)],4,2), (35,[(1,1,0,2**40)],2**64-1,0)]:
        batch(*args)

    batch(101*107,[(1,1,208,1)],12,2)

    # Wide signed physical coefficients, negative exponents, full 64-bit moduli.
    for index in range(120):
        n = rng.choice((2**64-1, 2**64-59, 2**63+1, 2**32+15))
        width = rng.choice((65,127,257,1024,2048))
        rows = [(rng.getrandbits(width)*rng.choice((-1,1)),
                 rng.getrandbits(width)*rng.choice((-1,1)),
                 rng.getrandbits(width)*rng.choice((-1,1)),rng.randrange(0,80))
                for _ in range(rng.randrange(1,5))]
        batch(n, rows, rng.choice((1,12,2**63+13,2**64-1)), rng.randrange(n))

    for n in (3,15,256,65537,2**32-1,2**63,2**64-1):
        for sizes in ((0,0),(0,3),(1,1),(1,17),(7,8),(31,32),(63,65)):
            a,b = [[n-1]*size for size in sizes]
            polynomial(n,a,b)
            polynomial(n,[0]*len(a),[0]*len(b))
        for length in (0,1,2,3,7,31,64):
            product(n,[rng.randrange(-n*3,n*3) for _ in range(length)])
        for count,steps in ((1,0),(1,1),(1,9),(2,17),(32,7),(65,64)):
            beta = next(x for x in range(1,20) if gcd(x,n)==1 and x>1)
            evaluate(n,beta,steps,[rng.randrange(n) for _ in range(count)])

    for _ in range(300):
        n = rng.randrange(3,2**64)
        polynomial(n,[rng.randrange(n) for _ in range(rng.randrange(30))],
                     [rng.randrange(n) for _ in range(rng.randrange(30))])

    for _ in range(5000):
        n = rng.randrange(3,1024)
        a,b = rng.randrange(-12,13),rng.randrange(-12,13)
        if not(a or b): a=1
        c = rng.randrange(-1000,1001)
        if _ % 2 == 0:
            p = rng.randrange(2,n)
            if n%p==0: c=a*p+b*(n//p)
        answer=arithmetic.line_factor(n,a,b,c)
        if answer is not None:
            ensure(1 < answer < n and n % answer == 0, 'line recovery returned an invalid factor')
        append('line',['L',n,a,b,c],dict(factor=answer))

    malformed = [
     ['B',2,12,1,0], ['B',35,0,2,0], ['B',35,12,-1,0], ['B',35,12,35,0],
     ['B',35,12,2,1,0,0,0,1], ['B',35,12,2,1,1,1,0,-1],
     ['B',35,12,2,1,1,1,0,2**40+1], ['B',2**64,12,2,0],
     ['P',3,1,1,-1,0], ['P',3,1,1,3,0], ['P',2,1,1,0,0],
     ['E',15,3,2,1,1], ['E',15,-1,2,1,1], ['E',15,2,2,0],
     ['E',15,2,2**40,1,1], ['L',35,0,0,0],
    ]
    for tokens in malformed: append('rejected',tokens,None)

    run = subprocess.run([binary],input='\n'.join(commands)+'\n',text=True,capture_output=True,check=True,timeout=60)
    results = [json.loads(line) for line in run.stdout.splitlines()]
    ensure(len(results) == len(expected), (len(results), len(expected), run.stderr))
    for i,(want,got) in enumerate(zip(expected,results)):
        if want is None:
            ensure('error' in got, (i, commands[i], got))
        else:
            ensure(want == got, (i, commands[i], want, got))
    ensure(all(branches.values()), branches)
    ensure(all(name in outcomes for name in ('factor:exact_line', 'factor:polynomial_gcd', 'factor:localized_gcd')), 'missing factor exit coverage')
    record = dict(schema_version=1, seed=2026120407, controls=dict(Counter(labels)),outcomes=dict(outcomes),branches=dict(branches),
                  total=len(results),deterministic_digest=sha256(json.dumps(results,sort_keys=True).encode()).hexdigest())
    return record


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=Path, required=True,
                        help='compiled native/factoring_kernel_controls.cpp executable')
    parser.add_argument('--output', type=Path)
    options = parser.parse_args()
    text = json.dumps(run(str(options.binary.resolve())), sort_keys=True, indent=2) + '\n'
    if options.output:
        options.output.write_text(text)
    else:
        print(text, end='')
