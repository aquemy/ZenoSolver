"""Independent controls for direct arithmetic encoding and bounded prices.

Exact deterministic records only. Circuit assignment enumeration and direct
divisibility are test oracles; neither is called by the compiler or generator.
The arithmetic price cohort is exploratory, not a performance benchmark.
"""
import argparse
from copy import deepcopy
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from math import isqrt
from pathlib import Path
from random import Random

from factoring_direct_encoding import compile_region, construct_witness, decode_witness
from factoring_direct_price import generate_tight_fill, check_generated
from factoring_price_certificate import Piece
from factoring_moments import panel_moments
from factoring_symbolic import Panel, lattice_for_residue


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def rejected(call):
    try:
        call()
    except ValueError:
        return True
    raise AssertionError('malformed input was accepted')


def circuit_accepts(circuit, x, y):
    """Separate literal Boolean evaluator, without compiler gate evaluation."""
    if circuit.contradictory:
        return False
    values = list(circuit.fixed)
    for bits, value in ((circuit.x, x), (circuit.y, y)):
        for position, wire in enumerate(bits):
            bit = (value >> position) & 1
            if values[wire] is not None and values[wire] != bit:
                return False
            values[wire] = bit
    for gate in circuit.gates:
        inp = [values[wire] for wire in gate.inputs]
        require(all(bit in (0, 1) for bit in inp), 'undefined gate input')
        if gate.kind == 'and':
            out = [int(all(inp))]
        elif gate.kind == 'or':
            out = [int(any(inp))]
        elif gate.kind == 'not':
            out = [int(not inp[0])]
        elif gate.kind == 'add':
            out = [sum(inp) % 2, sum(inp) // 2]
        else:
            raise AssertionError('unexpected gate')
        for wire, bit in zip(gate.outputs, out):
            if values[wire] is not None and values[wire] != bit:
                return False
            values[wire] = bit
    return True


def digest_ints(values):
    digest = sha256()
    for value in values:
        encoded = value.to_bytes(max(1, (value.bit_length()+7)//8), 'big')
        digest.update(len(encoded).to_bytes(8, 'big'))
        digest.update(encoded)
    return digest.hexdigest()


def encoding_controls():
    compiled = assignments = accepted = roundtrips = corruptions = 0
    for number in range(9, 32, 2):
        top = isqrt(number)
        regions = sorted({(2, top), (max(2, top-1), top), (top, top)})
        for lo, hi in regions:
            for modulus, residue in ((2, 1), (4, 1), (4, 3)):
                e = compile_region(number, lo, hi, modulus, residue)
                compiled += 1
                require(e.landings % 2 == 1 and e.target < (e.landings+1)*min(e.durations),
                        'tight-fill hypotheses')
                require(all(0 < d <= e.target for d in e.durations), 'duration range')
                require(all(c > 0 for c in e.costs), 'cost positivity')
                require(all(0 <= c.raw <= e.raw_target for c in e.choices), 'raw range')
                for x in range(1 << number.bit_length()):
                    for y in range(1 << number.bit_length()):
                        assignments += 1
                        expected = lo <= x <= hi and x % modulus == residue and x*y == number
                        require(circuit_accepts(e.circuit, x, y) == expected, 'circuit/arithmetic mismatch')
                        if not expected:
                            continue
                        accepted += 1
                        selection = construct_witness(e, x, y)
                        require(sum(e.durations[i] for i in selection) == e.target, 'scalar fill')
                        require(sum(e.costs[i] for i in selection) == e.cost_limit, 'cost fill')
                        require(decode_witness(e, tuple(reversed(selection))) == (x, y), 'decoder')
                        # Independently count every raw digit, including repeated ports.
                        columns = [0] * len(e.columns)
                        for i in selection:
                            for column in e.choices[i].digits:
                                columns[column] += 1
                        require(all(value == 1 for value in columns), 'digit consistency')
                        roundtrips += 1
                        for mutant in (selection[:-1], (selection[1],)+selection[1:],
                                       (True,)+selection[1:], (len(e.choices),)+selection[1:]):
                            rejected(lambda m=mutant: decode_witness(e, m))
                            corruptions += 1
    # Larger witnesses use arithmetic only to construct the control, never the input compiler.
    rng = Random(77192026)
    for _ in range(200):
        x = rng.randrange(3, 64, 2)
        y = rng.randrange(x, 128, 2)
        number = x*y
        lo, hi = rng.randint(2, x), rng.randint(x, isqrt(number))
        modulus = 1 << rng.randint(1, min(5, number.bit_length()))
        e = compile_region(number, lo, hi, modulus, x % modulus)
        selection = construct_witness(e, x, y)
        require(decode_witness(e, selection[::-1]) == (x, y), 'larger witness')
        roundtrips += 1
    invalid = ((8, 2, 2, 2, 1), (True, 2, 3, 2, 1), (15, 1, 3, 2, 1),
               (15, 2, 4, 2, 1), (15, 3, 2, 2, 1), (15, 2, 3, 3, 1),
               (15, 2, 3, 32, 1), (15, 2, 3, 4, 2), (15, 2, 3, 4, 5),
               (15, 2, 3, 2, True), (15, 2.0, 3, 2, 1))
    for args in invalid:
        rejected(lambda a=args: compile_region(*a))
    size_examples = []
    for number, lo, hi in ((35, 2, 5), (143, 2, 11), (1009, 16, 31), (1000036000099, 999900, 1000100)):
        e = compile_region(number, lo, min(hi, isqrt(number)))
        size_examples.append(dict(number=number, lower=lo, upper=e.upper,
                                  **e.statistics(), durations_sha256=digest_ints(e.durations)))
    return dict(compiled_exhaustive_regions=compiled, exhaustive_input_assignments=assignments,
                accepting_assignments=accepted, witness_roundtrips=roundtrips,
                malformed_witness_rejections=corruptions, malformed_input_rejections=len(invalid),
                size_examples=size_examples)


def packing_controls():
    rng = Random(239712)
    cases = certificates = unavailable = exclusions = 0
    for _ in range(150):
        landings = rng.choice((1, 3, 5))
        durations = sorted({rng.randrange(3, 16) for _ in range(rng.randrange(1, 5))})
        target = rng.randrange(max(max(durations), landings*min(durations)),
                               (landings+1)*min(durations)) if max(durations) < (landings+1)*min(durations) else None
        if target is None:
            continue
        cases += 1
        attainable = [(k, sum(items)) for k in range(1, landings+1)
                      for items in combinations_with_replacement(durations, k) if sum(items) <= target]
        optimum = landings*(target+2)-max(k+total for k,total in attainable)
        exact_fill = any(k == landings and total == target for k,total in attainable)
        for cap in (1, 2*landings+2, 2*target+max(durations)):
            c = generate_tight_fill(durations, landings, target, max_ticks=cap)
            if not c['available']:
                unavailable += 1
                continue
            result = check_generated(c)
            full = check_generated(c, full=True)
            require(result.cost_bound == full.cost_bound, 'specialized/full checker discrepancy')
            require(result.cost_bound <= optimum, 'bound exceeds exhaustive optimum')
            if cap >= 2*target+max(durations):
                require(result.cost_bound == optimum, 'unrounded clock loses exact optimum')
            require(not exact_fill or not result.excludes(c['threshold']), 'false exclusion')
            certificates += 1
            exclusions += result.excludes(c['threshold'])
    scaled_controls = []
    for scale in (1, 10**30):
        c = generate_tight_fill([10*scale, 13*scale, 17*scale], 3, 38*scale, max_ticks=93)
        checked = check_generated(c, full=True)
        require(checked.cost_bound == 77*scale+3, 'scaled positive control')
        scaled_controls.append(dict(scale=scale, bound=checked.cost_bound,
                                    threshold=c['threshold'], strict_gap=checked.cost_bound-c['threshold'],
                                    generation=c['generation'],
                                    scalar_endpoint_tests=check_generated(c).flight_tests))
    c = generate_tight_fill([10, 13, 17], 3, 38, max_ticks=93)
    require(check_generated(c).excludes(c['threshold']), 'positive packing control')
    bad = deepcopy(c)
    bad['proposed_exclusion'] = False
    rejected(lambda: check_generated(bad))
    bad = deepcopy(c)
    bad['proposed_bound'] += 1
    rejected(lambda: check_generated(bad))
    bad = deepcopy(c)
    bad['costs'][0] += 1
    rejected(lambda: check_generated(bad))
    bad = deepcopy(c)
    bad['scalar_potential'] = [Piece(0, bad['scalar_horizon'], 0, 0)]
    rejected(lambda: check_generated(bad))
    bad = deepcopy(c)
    bad['scalar_potential'] = [Piece(p.lo, p.hi, p.slope, p.intercept+1)
                               for p in bad['scalar_potential']]
    rejected(lambda: check_generated(bad))
    for key, value in (('planes', True), ('q', 1.0), ('proposed_bound', 80.0)):
        bad = deepcopy(c)
        bad[key] = value
        rejected(lambda: check_generated(bad))
    malformed = (([0], 1, 1, 10), ([2], 2, 4, 10), ([2], 1, 4, 10),
                 ([True], 1, 1, 10), ([2], 1, 2, True), ([2.0], 1, 2, 10))
    for args in malformed:
        rejected(lambda a=args: generate_tight_fill(*a))
    return dict(seed=239712, packing_cases=cases, checked_certificates=certificates,
                full_graph_crosschecks=certificates, unavailable_probes=unavailable,
                genuine_exclusions=exclusions, certificate_mutations_rejected=8,
                malformed_generator_inputs_rejected=len(malformed), scaled_controls=scaled_controls)


def arithmetic_price_controls():
    # Declared exploratory cohort contains positive and negative regions; every
    # attempted budget is reported. This is not a held-out performance study.
    cohort = ((35, 2, 5, 2, 1), (31, 2, 5, 2, 1), (49, 3, 6, 2, 1),
              (77, 3, 7, 2, 1), (119, 5, 9, 2, 1), (143, 5, 10, 2, 1),
              (1009, 16, 31, 2, 1), (1009, 16, 31, 4, 1))
    records = []
    for number, lo, hi, modulus, residue in cohort:
        e = compile_region(number, lo, hi, modulus, residue)
        true_factors = [x for x in range(lo, hi+1) if x % modulus == residue and number % x == 0]
        panel = Panel(number, lo, hi, lattice_for_residue(number, modulus, residue))
        moments = panel_moments(panel)
        for multiplier in (3, 8, 32):
            cap = multiplier*e.landings
            c = generate_tight_fill(e.durations, e.landings, e.target, max_ticks=cap)
            row = dict(number=number, lower=lo, upper=hi, modulus=modulus, residue=residue,
                       true_factors_oracle_only=true_factors, candidate_divisibility_tests=sum(x % modulus == residue for x in range(lo, hi+1)),
                       lattice_count=moments['count'], lattice_rank=moments['rank'],
                       encoding=e.statistics(), tick_budget=cap, available=c['available'])
            if c['available']:
                checked = check_generated(c)
                gap = checked.cost_bound-e.cost_limit
                require(not true_factors or gap <= 0, 'false arithmetic exclusion')
                row.update(excluded=checked.excludes(e.cost_limit), gap_sign=(gap>0)-(gap<0),
                           absolute_gap_bits=abs(gap).bit_length(),
                           checked_bound_sha256=digest_ints([checked.cost_bound]),
                           generation={key:value for key,value in c['generation'].items()
                                       if key not in ('scale','initial_bound','extended_horizon')},
                           flight_endpoint_tests=checked.flight_tests,
                           wait_tests=checked.wait_tests)
            else:
                row['reason'] = c['reason']
            records.append(row)
    return dict(scope='exploratory arithmetic cohort; no speedup claim', regions=len(cohort),
                probes=len(records), exclusions=sum(row.get('excluded', False) for row in records),
                records=records)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    results = dict(scope='informal proof plus independent exact controls; no factoring speedup',
                   encoding=encoding_controls(), packing=packing_controls(),
                   arithmetic=arithmetic_price_controls())
    output = json.dumps(results, indent=2, sort_keys=True)+'\n'
    if args.output:
        args.output.write_text(output)
    print(output, end='')


if __name__ == '__main__':
    main()
