"""Validate the saved first-cohort protocol, provenance and aggregation."""
import argparse
import hashlib
import json
from math import isfinite
from pathlib import Path
from statistics import median

from factoring_global_cover_experiment import cohort, METHODS, replay
from factoring_line_peeling import require


def audit(path):
    data = json.loads(path.read_text())
    root = Path(__file__).parent
    for name, digest in data['source_sha256'].items():
        require(hashlib.sha256((root/name).read_bytes()).hexdigest() == digest,
                'changed frozen source: '+name)
    require(data['seed'] == 2026120401 and data['repetitions'] == 3)
    replay(path)
    summary = {}
    for row in data['rows']:
        for values in list(row['construction_seconds'].values())+[row['baseline_complete_seconds']]:
            require(len(values) == 3 and all(isinstance(v, (float, int)) and isfinite(v) and v > 0 for v in values))
        d = row['baseline_factor']
        require(d is None or type(d) is int and 1 < d < row['n'] and row['n'] % d == 0)
        require(row['records']['exact']['proxy'] <= row['records']['coarse']['proxy'])
    for m in METHODS:
        summary[m] = dict(proxy_total=sum(r['records'][m]['proxy'] for r in data['rows']),
                         median_construction_workload=sum(median(r['construction_seconds'][m]) for r in data['rows']),
                         proxy_wins_over_coarse=sum(r['records'][m]['proxy'] < r['records']['coarse']['proxy'] for r in data['rows']),
                         construction_faster_than_complete=sum(median(r['construction_seconds'][m]) < median(r['baseline_complete_seconds']) for r in data['rows']),
                         direction_evaluations=sum(r['records'][m]['work']['oracle'].get('direction_evaluations', 0) for r in data['rows']))
    summary['baseline_complete_workload'] = sum(median(r['baseline_complete_seconds']) for r in data['rows'])
    require(data['summary'] == summary)
    return dict(inputs=len(cohort()), replayed_records=4*len(cohort()), hashes=len(data['source_sha256']), status='passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--input', type=Path, default=Path(__file__).with_name('factoring_global_cover_results.json'))
    args = parser.parse_args()
    print(json.dumps(audit(args.input), sort_keys=True))
