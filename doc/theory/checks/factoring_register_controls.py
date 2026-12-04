#!/usr/bin/env python3
"""Independent bounded-factor controls; automaton checks only, no MZT build.

Place the instruction compiler beside this script as ``factoring_register_multiplier.py``
or pass its path with --module. Only the arithmetic automaton is exercised; no MZT horizon search is run.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import sys


def run(module):
    records=[]
    for bits in (2,3,4,5):
        bound=1 << (2*bits)
        targets=list(range(bound))+[-1,-9,bound+9,bound+25]
        maximum=0
        odd_controls=0
        for target in targets:
            _,layers,edges,annotations=module.build_automaton(target,bits)
            paths=module.accepting_paths(edges,annotations,set(range(len(layers[-1]))))
            decoded={module.decode(reads,bits) for _,reads in paths}
            expected={(a,b) for a in range(3,1 << bits,2)
                      for b in range(3,1 << bits,2) if a*b==target}
            assert decoded==expected,(bits,target,decoded,expected)
            width=max(map(len,layers))
            maximum=max(maximum,width)
            if target%2:
                assert width >= (1 << bits)-2,(bits,target,width)
                odd_controls+=1
        records.append(dict(bits=bits,targets=len(targets),
                            maximum_reachable_layer=maximum,
                            odd_target_width_lower_bounds_checked=odd_controls,
                            proved_width_lower_bound=(1 << bits)-2))
    assert sum(r['targets'] for r in records)==1376
    return records


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--module',type=Path,
                        default=Path(__file__).with_name('factoring_register_multiplier.py'))
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    spec=importlib.util.spec_from_file_location('register_multiplier_under_review',args.module)
    module=importlib.util.module_from_spec(spec)
    sys.modules[spec.name]=module
    spec.loader.exec_module(module)
    result=run(module)
    text=json.dumps(result,indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text,end='')


if __name__=='__main__':
    main()
