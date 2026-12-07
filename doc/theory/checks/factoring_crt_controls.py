#!/usr/bin/env python3
"""Independent controls and a fully retained exploratory CRT certificate cohort.

This is a development experiment, not a preregistered or held-out benchmark.
Operation categories retain their meanings; counts of unlike operations are
not a hardware-independent cost comparison. Normal and -O runs must agree.
"""
import argparse
from dataclasses import asdict, replace
from itertools import combinations, product
import json
from math import gcd, isqrt
from pathlib import Path
from random import Random

from factoring_crt_baselines import (
    build_system, factor_sum_interval, interval_sieve, crt_combinations,
    mitm_interval, run_controls as baseline_controls,
)
from factoring_crt_certificate import Certificate, Envelope, generate, verify
from factoring_crt_direct_dp import solve as direct_dp
from factoring_crt_coverage import run_controls as coverage_controls, run_sweep as coverage_sweep


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def rejected(call):
    try:
        call()
    except ValueError:
        return True
    raise RuntimeError('malformed input or certificate was accepted')


def local_passes(system, lower, upper):
    return all(any(lower + (r - lower) % m <= upper for r in residues)
               for m, residues in zip(system.moduli, system.residues))


def certificate_summary(certificate, result):
    return dict(scale=certificate.scale, requested_ticks=certificate.max_ticks,
                generation_transitions=certificate.generation_transitions,
                verification_transition_tests=result.transition_tests,
                verification_target_tests=result.target_tests,
                stored_envelopes=result.stored_envelopes,
                largest_layer=max(map(len, certificate.layers)),
                possible_target_buckets=len(result.possible_target_buckets),
                excludes=result.excludes)


def exhaustive_certificate_controls():
    rng = Random(20261202)
    problems = certificates = exclusions = exact_probes = prefix_assignments = 0
    for _ in range(160):
        groups = tuple(tuple(rng.randrange(41) for _ in range(rng.randrange(4)))
                       for _ in range(rng.randrange(6)))
        modulus = rng.randrange(1, 80)
        lower = rng.randrange(-90, 91)
        upper = lower + rng.randrange(31)
        total_max = sum(max(group, default=0) for group in groups)
        # Independent literal selection enumeration, including empty tuples/groups.
        sums = tuple(sum(choice) for choice in product(*groups))
        truth = any(any((value - target) % modulus == 0
                        for target in range(lower, upper + 1)) for value in sums)
        for budget in sorted(set((0, 1, 3, 8, 32, total_max))):
            certificate = generate(groups, modulus, lower, upper, max_ticks=budget)
            result = verify(groups, modulus, lower, upper, certificate)
            require(not result.excludes or not truth, 'false exclusion')
            direct = direct_dp(groups, modulus, lower, upper, max_ticks=budget)
            require(direct.excludes == result.excludes, 'direct DP decision mismatch')
            require(direct.transitions == certificate.generation_transitions, 'direct DP count mismatch')
            require(direct.final_envelopes == tuple((row.bucket,row.lower,row.upper)
                    for row in certificate.layers[-1]), 'direct DP envelope mismatch')
            for layer_index, layer in enumerate(certificate.layers):
                exact = {}
                for choice in product(*groups[:layer_index]):
                    prefix_assignments += 1
                    bucket = sum(value // certificate.scale for value in choice)
                    residual = sum(value % certificate.scale for value in choice)
                    exact.setdefault(bucket, []).append(residual)
                observed = {row.bucket: (row.lower, row.upper) for row in layer}
                expected = {bucket: (min(values), max(values))
                            for bucket, values in exact.items()}
                require(observed == expected, 'generated layer disagrees with literal choices')
            if certificate.scale == 1:
                exact_probes += 1
                require(result.excludes == (not truth), 'unit scale incomplete')
            certificates += 1
            exclusions += result.excludes
        problems += 1
    return dict(problems=problems, certificates=certificates, exclusions=exclusions,
                exact_scale_probes=exact_probes, literal_prefix_assignments=prefix_assignments,
                seed=20261202, independent_direct_dp_comparisons=certificates)


def corruption_controls():
    groups, modulus, lower, upper = ((1, 4), (0, 6), (2, 7)), 19, 3, 5
    certificate = generate(groups, modulus, lower, upper, max_ticks=8)
    first_row = certificate.layers[1][0]
    def change_layer(layer):
        return replace(certificate, layers=(certificate.layers[0], layer,
                                            *certificate.layers[2:]))
    mutations = [
        replace(certificate, scale=True), replace(certificate, scale=0),
        replace(certificate, max_ticks=True), replace(certificate, max_ticks=-1),
        replace(certificate, layers=list(certificate.layers)),
        replace(certificate, layers=certificate.layers[:-1]),
        replace(certificate, layers=((Envelope(0, 0, 1),), *certificate.layers[1:])),
        replace(certificate, generation_transitions=certificate.generation_transitions+1),
        change_layer(certificate.layers[1][1:]),
        change_layer((first_row, first_row, *certificate.layers[1][1:])),
        change_layer((replace(first_row, bucket=True), *certificate.layers[1][1:])),
        change_layer((replace(first_row, lower=-1), *certificate.layers[1][1:])),
        change_layer((replace(first_row, upper=100000), *certificate.layers[1][1:])),
    ]
    for mutation in mutations:
        rejected(lambda mutation=mutation: verify(groups, modulus, lower, upper, mutation))
    malformed = [lambda: generate(((True,),), 3, 0, 0),
                 lambda: generate(((-1,),), 3, 0, 0),
                 lambda: generate(((1.0,),), 3, 0, 0),
                 lambda: generate(((1,),), 0, 0, 0),
                 lambda: generate(((1,),), 3, 2, 1),
                 lambda: generate(((1,),), 3, 0, 0, max_ticks=False)]
    for call in malformed:
        rejected(call)
    # Wider envelopes are deliberately allowed; the checker tests containment.
    wider_layers = tuple(tuple(Envelope(row.bucket, 0, i*(certificate.scale-1))
                               for row in layer)
                         for i, layer in enumerate(certificate.layers))
    wide = replace(certificate, layers=wider_layers)
    verify(groups, modulus, lower, upper, wide)
    # Larger budgets need not produce nested partitions.
    example = ((35, 30, 34), (43, 19, 45), (19, 27, 46))
    small = generate(example, 53, 36, 36, max_ticks=2)
    larger = generate(example, 53, 36, 36, max_ticks=3)
    require(verify(example, 53, 36, 36, small).excludes, 'nonmonotonic fixture changed')
    require(not verify(example, 53, 36, 36, larger).excludes, 'nonmonotonic fixture changed')
    crt=build_system(143,(3,5,7))
    crt_small=generate(crt.groups,crt.modulus,30,33,max_ticks=5)
    crt_large=generate(crt.groups,crt.modulus,30,33,max_ticks=6)
    require(verify(crt.groups,crt.modulus,30,33,crt_small).excludes, 'CRT nonmonotonic fixture changed')
    require(not verify(crt.groups,crt.modulus,30,33,crt_large).excludes, 'CRT nonmonotonic fixture changed')
    return dict(crt_nonmonotonic_budget_control=dict(number=143,factor_interval=(5,6),
                    sum_interval=(30,33),moduli=(3,5,7),smaller_budget=5,smaller_scale=25,
                    smaller_excludes=True,larger_budget=6,larger_scale=21,larger_excludes=False),
                corrupt_certificates_rejected=len(mutations), malformed_inputs_rejected=len(malformed),
                wider_certificate_accepted=True,
                nonmonotonic_budget_control=dict(groups=example, modulus=53, target=36,
                    smaller_budget=2, smaller_scale=small.scale, smaller_excludes=True,
                    larger_budget=3, larger_scale=larger.scale, larger_excludes=False))


def pairwise_fixture():
    number, xlo, xhi, moduli = 187, 5, 6, (3, 5, 7)
    system = build_system(number, moduli)
    lower, upper = factor_sum_interval(number, xlo, xhi)
    require(local_passes(system, lower, upper), 'individual filter unexpectedly rejects')
    pairs = []
    for pair in combinations(moduli, 2):
        result = interval_sieve(build_system(number, pair), lower, upper)
        require(not result['empty'], 'pair unexpectedly rejects')
        pairs.append(dict(moduli=pair, candidates=result['candidates']))
    certificate = generate(system.groups, system.modulus, lower, upper, max_ticks=16)
    checked = verify(system.groups, system.modulus, lower, upper, certificate)
    require(checked.excludes, 'combined fixture failed')
    sieve = interval_sieve(system, lower, upper)
    require(sieve['empty'], 'literal fixture has a candidate')
    return dict(number=number, factor_interval=(xlo,xhi), sum_interval=(lower,upper),
                system=system.statistics(), groups=system.groups,
                individual_tests_pass=True, pairwise_controls=pairs,
                certificate=asdict(certificate), checked=certificate_summary(certificate, checked),
                interval_sieve=sieve,
                crt_combinations=crt_combinations(system, lower, upper, first_only=True),
                meet_in_middle=mitm_interval(system, lower, upper, first_only=True),
                trial_divisor_candidates=xhi-xlo+1,
                conclusion='Joint exclusion, but no useful factoring advantage on this fixture.')


def exploratory_cohort():
    # Chosen on development data; five N values, three prime prefixes, three
    # factor-interval anchors, three widths. All queries and all caps retained.
    numbers = (1009, 10403, 1022117, 100160063, 1000036000099)
    prefixes = ((3,5,7), (3,5,7,11), (3,5,7,11,13))
    budgets = (16, 64, 256, 1024)
    cases = []
    seen = set()
    duplicate_queries_skipped = 0
    for number in numbers:
        root = isqrt(number)
        for moduli in prefixes:
            require(all(gcd(number, m) == 1 for m in moduli), 'cohort input nonunit')
            system = build_system(number, moduli, shift=2*root)
            for anchor in (root//2, 3*root//4, 7*root//8):
                for width in (4,16,64):
                    xlo, xhi = max(2,anchor), min(root,max(2,anchor)+width)
                    key=(number,moduli,xlo,xhi)
                    if key in seen:
                        duplicate_queries_skipped += 1
                        continue
                    seen.add(key)
                    lower, upper = factor_sum_interval(number,xlo,xhi,system.shift)
                    require(lower<=upper, 'empty rounded interval needs separate handling')
                    sieve = interval_sieve(system, lower, upper, first_only=True)
                    crt = crt_combinations(system, lower, upper, first_only=True)
                    mitm = mitm_interval(system, lower, upper, first_only=True)
                    require(sieve['complete'] and crt['complete'] and mitm['complete'], 'baseline cap reached')
                    require(sieve['empty']==crt['empty']==mitm['empty'], 'baseline decision mismatch')
                    trials = 0
                    divisor = None
                    for value in range(xlo,xhi+1):
                        trials += 1
                        if number%value==0:
                            divisor=value
                            break
                    if divisor is not None:
                        require(not sieve['empty'], 'actual factor rejected by modular conditions')
                    probes = []
                    first_success = None
                    sequential_transitions = sequential_checks = sequential_targets = 0
                    for budget in budgets:
                        certificate = generate(system.groups,system.modulus,lower,upper,max_ticks=budget)
                        checked = verify(system.groups,system.modulus,lower,upper,certificate)
                        require(not checked.excludes or sieve['empty'], 'cohort false exclusion')
                        probe=certificate_summary(certificate,checked)
                        direct=direct_dp(system.groups,system.modulus,lower,upper,max_ticks=budget)
                        require(direct.excludes==checked.excludes, 'cohort direct DP mismatch')
                        require(direct.transitions==certificate.generation_transitions, 'cohort transition mismatch')
                        probe['direct_rounded_dp']=dict(excludes=direct.excludes,
                            transitions=direct.transitions, target_tests=direct.target_tests,
                            peak_buckets=direct.peak_buckets)
                        probes.append(probe)
                        if first_success is None:
                            sequential_transitions += certificate.generation_transitions
                            sequential_checks += checked.transition_tests
                            sequential_targets += checked.target_tests
                            if checked.excludes:
                                first_success=budget
                    cases.append(dict(number=number, factor_interval=(xlo,xhi),
                        shifted_sum_interval=(lower,upper), system=system.statistics(),
                        each_individual_modulus_passes=local_passes(system,lower,upper),
                        modular_query_empty=sieve['empty'], actual_divisor=divisor,
                        direct_trial_divisions=trials, probes=probes,
                        first_success_budget=first_success,
                        through_first_success_or_all=dict(generation_transitions=sequential_transitions,
                            verification_transition_tests=sequential_checks,
                            verification_target_tests=sequential_targets),
                        baselines=dict(interval_sieve=sieve,crt_combinations=crt,meet_in_middle=mitm)))
    negatives=[case for case in cases if case['modular_query_empty']]
    hard=[case for case in negatives if case['each_individual_modulus_passes']]
    successful=[case for case in hard if case['first_success_budget'] is not None]
    # This is a deliberately narrow operation-count statement, not a wall-time
    # theorem. It ignores candidate setup, divisions, sorting and memory costs.
    fewer_core_tests=[]
    for case in successful:
        cost=case['through_first_success_or_all']
        core=sum(cost.values())
        if core < case['baselines']['interval_sieve']['operations']['modular_membership_tests']:
            fewer_core_tests.append(cases.index(case))
    return dict(protocol='exploratory-development; not held out; all caps retained',
        numbers=numbers, prime_prefixes=prefixes, interval_widths=(4,16,64), budgets=budgets,
        summary=dict(duplicate_queries_skipped=duplicate_queries_skipped, cases=len(cases), probes=sum(len(case['probes']) for case in cases),
            empty_modular_queries=len(negatives), empty_queries_passing_individual_tests=len(hard),
            latter_queries_with_certificate=len(successful), false_exclusions=0,
            successful_joint_queries_with_fewer_core_tests_than_sieve=len(fewer_core_tests)),
        fewer_core_test_case_indices=fewer_core_tests, cases=cases)


def run():
    return dict(status='research controls; no new factoring speedup established',
                arithmetic_baselines=baseline_controls(),
                exhaustive=exhaustive_certificate_controls(),
                corruption=corruption_controls(),
                separating_fixture=pairwise_fixture(),
                exploratory=exploratory_cohort(),
                coverage_controls=coverage_controls(),
                coverage_sweep=coverage_sweep())


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    output=json.dumps(run(),indent=2,sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(output)
    else:
        print(output,end='')
