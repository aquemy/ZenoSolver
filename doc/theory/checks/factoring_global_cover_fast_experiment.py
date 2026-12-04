"""Fresh, separately specified integer-query follow-up and exact evidence audit."""
import argparse
import hashlib
import json
from math import gcd, isfinite, isqrt
from pathlib import Path
import platform
from random import Random
from statistics import median
from time import perf_counter

from factoring_global_cover import plan, verify_plan
from factoring_global_cover_fast import fast_plan
from factoring_line_peeling import require
from factoring_screened_search import factor, verify_result

METHODS = ('reach', 'fast_fixed', 'fast_adaptive', 'coalesced')
SEMANTIC = ('n', 'h', 'endpoints', 'normals', 'panels', 'rows', 'selected', 'proxy', 'giants')


def cohort():
    rng, values = Random(2026120402), []
    for bits in (16, 20, 24, 28, 32, 36):
        for index in range(3):
            while True:
                n = rng.randrange(1 << (bits-1), 1 << bits) | 1
                if gcd(n, 30) == 1 and isqrt(n)**2 != n:
                    break
            values.append(dict(id=f'{bits}-{index}', bits=bits, n=n))
    return values


def generate(n, method):
    if method.startswith('fast_'):
        return fast_plan(n, adaptive=method == 'fast_adaptive')
    return plan(n, method)


def aggregate(rows):
    out = {}
    for m in METHODS:
        out[m] = dict(proxy_total=sum(r['records'][m]['proxy'] for r in rows),
                      construction_workload=sum(median(r['construction_seconds'][m]) for r in rows),
                      proxy_wins_over_coalesced=sum(r['records'][m]['proxy'] < r['records']['coalesced']['proxy'] for r in rows),
                      construction_faster_than_complete=sum(median(r['construction_seconds'][m]) < median(r['baseline_complete_seconds']) for r in rows))
    out['baseline_complete_workload'] = sum(median(r['baseline_complete_seconds']) for r in rows)
    return out


def run():
    rows = []
    for item in cohort():
        n, records = item['n'], {}
        timings = {m: [] for m in METHODS}
        for rep in range(3):
            for m in METHODS[rep:]+METHODS[:rep]:
                before = perf_counter()
                result = generate(n, m)
                require(verify_plan(n, result))
                timings[m].append(perf_counter()-before)
                if m in records:
                    require(result == records[m])
                records[m] = result
        require(all(records['reach'][k] == records['fast_fixed'][k] for k in SEMANTIC))
        baseline, previous = [], None
        for unused in range(3):
            before = perf_counter()
            output = factor(n)
            require(verify_result(n, output))
            baseline.append(perf_counter()-before)
            if previous is not None:
                require(previous == output)
            previous = output
        rows.append(dict(**item, records=records, construction_seconds=timings,
                         baseline_complete_seconds=baseline, baseline_factor=output['factor'],
                         baseline_reason=output['reason']))
        print(json.dumps(dict(id=item['id'], proxy={m: records[m]['proxy'] for m in METHODS},
                              construction={m: median(timings[m]) for m in METHODS},
                              baseline=median(baseline))), flush=True)
    root = Path(__file__).parent
    sources = ['factoring_global_cover.py', 'factoring_global_cover_fast.py',
               'factoring_global_cover_fast_controls.py', 'factoring_global_cover_fast_experiment.py',
               'factoring_screened_search.py', 'factoring_form_compression.py',
               'factoring_global_batching.py', 'factoring_sparse_search.py',
               'factoring_symbolic.py', 'factoring_line_peeling.py', 'factoring_width_closure.py',
               '../factoring-global-cover-fast-protocol.md']
    return dict(schema_version=1, seed=2026120402, repetitions=3, status='development_followup_only',
                python=platform.python_version(), platform=platform.platform(), rows=rows,
                source_sha256={p: hashlib.sha256((root/p).read_bytes()).hexdigest() for p in sources},
                summary=aggregate(rows))


def audit(path):
    data = json.loads(path.read_text())
    root = Path(__file__).parent
    require(data['seed'] == 2026120402 and data['repetitions'] == 3)
    require([{k: r[k] for k in ('id', 'bits', 'n')} for r in data['rows']] == cohort())
    for p, digest in data['source_sha256'].items():
        require(hashlib.sha256((root/p).read_bytes()).hexdigest() == digest, 'changed frozen source: '+p)
    for r in data['rows']:
        for m in METHODS:
            actual = generate(r['n'], m)
            require(actual == r['records'][m] and verify_plan(r['n'], actual))
        require(all(r['records']['reach'][k] == r['records']['fast_fixed'][k] for k in SEMANTIC))
        for values in list(r['construction_seconds'].values())+[r['baseline_complete_seconds']]:
            require(len(values) == 3 and all(type(v) in (int, float) and isfinite(v) and v > 0 for v in values))
        d = r['baseline_factor']
        require(d is None or type(d) is int and 1 < d < r['n'] and r['n'] % d == 0)
    require(data['summary'] == aggregate(data['rows']))
    return dict(inputs=len(data['rows']), replayed_records=4*len(data['rows']), hashes=len(data['source_sha256']), status='passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    parser.add_argument('--audit', type=Path)
    args = parser.parse_args()
    if args.audit:
        print(json.dumps(audit(args.audit), sort_keys=True))
    else:
        require(args.output is not None)
        data = run()
        args.output.write_text(json.dumps(data, indent=2, sort_keys=True)+'\n')
        print(json.dumps(data['summary'], indent=2, sort_keys=True))
