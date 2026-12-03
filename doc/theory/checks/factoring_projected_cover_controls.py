"""Physical-oracle, factor-recovery and malformed projected-cover controls."""
import argparse
from copy import deepcopy
import hashlib
import json
from math import isqrt
from pathlib import Path

from factoring_cheap_hyperbola import screened_candidates
from factoring_hyperbola_closure import verify_hyperbola_cover
from factoring_projected_cover import close_projected_cover, verify_projected_cover, recover_projected_factors
from factoring_projection_probe import check, physical_oracle, levels
from factoring_symbolic import Panel, lattice_for_residue


def run():
    counts = dict(covers=0, empty_support=0, nonempty_zero_levels=0,
                  positive_queries=0, factors_recovered=0, malformed_rejected=0,
                  old_contract_rejected=0, cap_rejections=0, malformed_panels_rejected=0,
                  malformed_contexts_rejected=0)
    digest = hashlib.sha256()
    for n in range(3,180,2):
        for kind, moduli in (('affine',(2,4,16)),('quadratic',(4,16))):
            for m in moduli:
                for r in range(1,m,2):
                    for left,right in ((2,8),(3,13),(isqrt(n)+1,isqrt(n)+8)):
                        panel = Panel(n,left,right,lattice_for_residue(n,m,r))
                        cs = next(screened_candidates(panel))[0] if panel.lo < panel.hi else (-m*panel.lo,m,0,0)
                        result = close_projected_cover(panel,cs,kind,4096)
                        check(result['status'] == 'closed', 'unexpected control cap failure')
                        cert = result['certificate']
                        oracle = physical_oracle(n,left,right,m,r,3 if kind == 'quadratic' else 2,cs)
                        check(len(cert['levels']) == levels(oracle['bounds']), 'literal level count mismatch')
                        check(verify_projected_cover(panel,cert), 'checker rejects valid certificate')
                        found = recover_projected_factors(panel,cert)
                        expected = [x for x in oracle['divisors'] if 1 < x < n]
                        check(found == expected, 'proper-factor recovery mismatch')
                        counts['covers'] += 1
                        counts['empty_support'] += not oracle['xs']
                        counts['nonempty_zero_levels'] += bool(oracle['xs']) and not cert['levels']
                        counts['positive_queries'] += bool(expected)
                        counts['factors_recovered'] += len(expected)
                        digest.update(json.dumps([n,left,right,m,r,kind,cs,cert['levels'],found],separators=(',',':')).encode())
                        bads = []
                        for key,value in [('schema_version',True),('kind','hyperbola-only'),
                                          ('support_kind','unknown'),('level_budget',True),
                                          ('coefficients',[0,0,0,0]),('levels',[False])]:
                            bad=deepcopy(cert);bad[key]=value;bads.append(bad)
                        bad=deepcopy(cert);bad['panel'][0]+=2;bads.append(bad)
                        bad=deepcopy(cert);bad['coefficients'][0]+=1;bads.append(bad)
                        bad=deepcopy(cert);bad['extra']=1;bads.append(bad)
                        bad=deepcopy(cert)
                        bad['levels']=cert['levels'][1:] if cert['levels'] else [0]
                        bads.append(bad)
                        for bad in bads:
                            check(not verify_projected_cover(panel,bad), 'malformed certificate accepted')
                            counts['malformed_rejected'] += 1
                        check(not verify_hyperbola_cover(panel,cert), 'old checker accepts wrong contract')
                        counts['old_contract_rejected'] += 1
                        if len(cert['levels']) > 1:
                            limited=close_projected_cover(panel,cs,kind,1)
                            check(limited['status']=='unresolved' and limited['certificate'] is None,'cap ignored')
                            counts['cap_rejections']+=1
    panel=Panel(101,2,12,lattice_for_residue(101,4,1))
    cs=next(screened_candidates(panel))[0]
    cert=close_projected_cover(panel,cs,'quadratic',4096)['certificate']
    for name in ('upper','neg_lower_left','neg_lower_right'):
        bad=deepcopy(panel);setattr(bad,name,tuple(float(v) for v in getattr(bad,name)))
        check(not verify_projected_cover(bad,cert),'floating bounds accepted')
        counts['malformed_panels_rejected']+=1
    for bad in (False,0,[],{}):
        try:
            close_projected_cover(panel,cs,'quadratic',4096,bad)
        except (TypeError,ValueError):
            counts['malformed_contexts_rejected']+=1
        else:
            raise RuntimeError('falsey malformed context accepted')
    check(counts['positive_queries'] > 0 and counts['nonempty_zero_levels'] > 0,'missing positive/negative controls')
    return dict(schema_version=1, counts=counts, trace_sha256=digest.hexdigest(),
                mismatches=0, checker_dependencies='shared point-count, integer sign-run and polynomial-root primitives; independent range reconstruction')


if __name__ == '__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path)
    args=parser.parse_args();result=json.dumps(run(),indent=2,sort_keys=True)+'\n'
    args.output.write_text(result) if args.output else print(result,end='')
