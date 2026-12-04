"""Fixed development input generation, complete acquisition timing, exact replay."""
import argparse
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path
import platform
from random import Random
from statistics import median
from time import perf_counter

from factoring_global_cover import plan, verify_plan
from factoring_line_peeling import require
from factoring_screened_search import factor, verify_result

METHODS = ('coarse', 'coalesced', 'exact', 'reach')


def cohort():
    rng, inputs = Random(2026120401), []
    for bits in (16, 20, 24, 28, 32, 36):
        for index in range(3):
            while True:
                n = rng.randrange(1 << (bits-1), 1 << bits) | 1
                if gcd(n, 30) == 1 and isqrt(n)**2 != n:
                    break
            inputs.append(dict(id=f'{bits}-{index}', bits=bits, n=n))
    return inputs


def run(repetitions):
    rows = []
    for item in cohort():
        n, records, timings = item['n'], {}, {m: [] for m in METHODS}
        for rep in range(repetitions):
            for m in METHODS[rep % 4:]+METHODS[:rep % 4]:
                before = perf_counter()
                value = plan(n, m)
                require(verify_plan(n, value))
                timings[m].append(perf_counter()-before)
                if m in records:
                    require(value == records[m])
                records[m] = value
        baseline, outcome = [], None
        for unused in range(repetitions):
            before = perf_counter()
            output = factor(n)
            require(verify_result(n, output))
            baseline.append(perf_counter()-before)
            if outcome is not None:
                require(output == outcome)
            outcome = output
        rows.append(dict(**item, records=records, construction_seconds=timings,
                         baseline_complete_seconds=baseline,
                         baseline_factor=outcome['factor'], baseline_reason=outcome['reason']))
        print(json.dumps(dict(id=item['id'], proxy={m: records[m]['proxy'] for m in METHODS},
                              construction={m: median(timings[m]) for m in METHODS},
                              baseline=median(baseline))), flush=True)
    summary = {}
    for m in METHODS:
        summary[m] = dict(proxy_total=sum(r['records'][m]['proxy'] for r in rows),
                         median_construction_workload=sum(median(r['construction_seconds'][m]) for r in rows),
                         proxy_wins_over_coarse=sum(r['records'][m]['proxy'] < r['records']['coarse']['proxy'] for r in rows),
                         construction_faster_than_complete=sum(median(r['construction_seconds'][m]) < median(r['baseline_complete_seconds']) for r in rows),
                         direction_evaluations=sum(r['records'][m]['work']['oracle'].get('direction_evaluations', 0) for r in rows))
    summary['baseline_complete_workload'] = sum(median(r['baseline_complete_seconds']) for r in rows)
    root = Path(__file__).parent
    sources = ['factoring_global_cover.py', 'factoring_global_cover_controls.py',
               'factoring_global_cover_experiment.py', 'factoring_screened_search.py',
               'factoring_form_compression.py', 'factoring_global_batching.py',
               'factoring_sparse_search.py', 'factoring_symbolic.py',
               'factoring_line_peeling.py', 'factoring_width_closure.py',
               '../factoring-global-cover-protocol.md']
    hashes = {p: hashlib.sha256((root/p).read_bytes()).hexdigest() for p in sources}
    return dict(schema_version=1, seed=2026120401, repetitions=repetitions,
                python=platform.python_version(), platform=platform.platform(),
                status='development_only', source_sha256=hashes, rows=rows, summary=summary)


def replay(path):
    data = json.loads(path.read_text())
    require([{k: row[k] for k in ('id', 'bits', 'n')} for row in data['rows']] == cohort())
    for row in data['rows']:
        for m in METHODS:
            actual = plan(row['n'], m)
            require(actual == row['records'][m] and verify_plan(row['n'], actual))
    return dict(inputs=len(data['rows']), records=len(data['rows'])*len(METHODS), status='passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    parser.add_argument('--replay', type=Path)
    parser.add_argument('--repetitions', type=int, default=3)
    args = parser.parse_args()
    if args.replay:
        print(json.dumps(replay(args.replay), sort_keys=True))
    else:
        require(args.output is not None and args.repetitions > 0)
        data = run(args.repetitions)
        args.output.write_text(json.dumps(data, sort_keys=True, indent=2)+'\n')
        print(json.dumps(data['summary'], indent=2, sort_keys=True))
