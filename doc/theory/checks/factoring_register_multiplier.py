"""Compile a real small multiplication program into the MZT transition path.

This is a correctness control. Reachable register-state enumeration can be
exponential in the input width; no efficient factoring claim is made.
"""
from dataclasses import dataclass, asdict
from collections import Counter
from pathlib import Path
import json
import random


import factoring_transition_path as transition_path


@dataclass
class Instruction:
    op: str
    args: tuple


def program(n, bits=3):
    """Schoolbook row multiplication with early finished-column checks.

    The factors are odd and less than 2**bits. No factor pairs or products are
    enumerated while constructing this instruction sequence.
    """
    if bits < 2:
        raise ValueError('factor bit width must be at least 2')
    instructions = []
    emit = lambda op, *args: instructions.append(Instruction(op, args))
    for j in range(1, bits):
        emit('input', f'b{j}')
    emit('assert_any', *(f'b{j}' for j in range(1, bits)))
    for i in range(bits):
        if i:
            emit('input', f'a{i}')
            if i == bits-1:
                emit('assert_any', *(f'a{j}' for j in range(1, bits)))
        emit('set', 'carry', 0)
        for pos in range(i, 2*bits):
            j = pos-i
            if j < bits:
                emit('and', 'tmp', f'a{i}' if i else 1, f'b{j}' if j else 1)
            else:
                emit('set', 'tmp', 0)
            emit('fulladder', f'acc{pos}', 'carry', f'acc{pos}', 'tmp', 'carry')
            emit('forget', 'tmp')
        emit('assert_eq', 'carry', 0)
        emit('forget', 'carry')
        emit('assert_eq', f'acc{i}', (n >> i) & 1)
        emit('forget', f'acc{i}')
        if i == bits-1:
            emit('forget', *(f'a{j}' for j in range(1, bits)),
                 *(f'b{j}' for j in range(1, bits)))
    for pos in range(bits, 2*bits):
        emit('assert_eq', f'acc{pos}', (n >> pos) & 1)
        emit('forget', f'acc{pos}')
    if n >= (1 << (2*bits)) or n < 0:
        emit('reject')
    return instructions


def key(registers):
    return tuple(sorted(registers.items()))


def execute_one(instruction, state):
    """Literal operation semantics, never a whole-factor multiplication test."""
    registers = dict(state)
    op, args = instruction.op, instruction.args
    value = lambda x: registers[x] if isinstance(x, str) else x
    if op == 'input':
        name, = args
        assert name not in registers
        return [(key({**registers, name: bit}), {name: bit}) for bit in (0, 1)]
    if op == 'set':
        name, val = args
        registers[name] = val
    elif op == 'and':
        dest, left, right = args
        registers[dest] = value(left) & value(right)
    elif op == 'fulladder':
        sum_dest, carry_dest, left, right, incoming = args
        total = value(left) + value(right) + value(incoming)
        assert 0 <= total <= 3
        registers[sum_dest], registers[carry_dest] = total & 1, total >> 1
    elif op == 'forget':
        for name in args:
            del registers[name]
    elif op == 'assert_any':
        if not any(value(x) for x in args):
            return []
    elif op == 'assert_eq':
        left, right = args
        if value(left) != value(right):
            return []
    elif op == 'reject':
        return []
    else:
        raise ValueError(op)
    return [(key(registers), {})]


def build_automaton(n, bits=3):
    instructions = program(n, bits)
    layers = [[key({f'acc{i}': 0 for i in range(2*bits)})]]
    transitions, annotations = [], []
    for instruction in instructions:
        targets, target_ids = [], {}
        edges, edge_annotations = [], {}
        for left, state in enumerate(layers[-1]):
            for target, input_read in execute_one(instruction, state):
                if target not in target_ids:
                    target_ids[target] = len(targets)
                    targets.append(target)
                right = target_ids[target]
                edge = (left, right)
                assert edge not in edge_annotations
                edges.append(edge)
                edge_annotations[edge] = input_read
        transitions.append(edges)
        annotations.append(edge_annotations)
        layers.append(targets)
    assert all(not state for state in layers[-1])
    return instructions, layers, transitions, annotations


def accepting_paths(transitions, annotations, finishes):
    """Recover input choices from edges, even after their registers are gone."""
    paths = [(0, [0], {})]
    for edges, metadata in zip(transitions, annotations):
        successors = {}
        for a, b in edges:
            successors.setdefault(a, []).append(b)
        next_paths = []
        for current, states, reads in paths:
            for nxt in successors.get(current, []):
                next_reads = {**reads, **metadata[(current, nxt)]}
                next_paths.append((nxt, states+[nxt], next_reads))
        paths = next_paths
    return [(states, reads) for final, states, reads in paths if final in finishes]


def decode(reads, bits):
    a = 1 + sum(reads[f'a{i}'] << i for i in range(1, bits))
    b = 1 + sum(reads[f'b{i}'] << i for i in range(1, bits))
    return a, b


def decode_mzt_groups(groups, instance, instructions, layers, annotations, bits):
    """Recover factors from canonical groups without a preexisting FSM path.

    Plane names and city ordering are irrelevant. The supplied instance and
    instruction metadata are public parts of the reduction, not a witness.
    """
    if len(groups) != instance.r:
        raise ValueError('wrong number of planes')
    by_anchor = {o.anchor: o for o in instance.options}
    recovered = []
    for group in groups:
        anchors = [city for city in group if city[0] == 'anchor']
        if len(anchors) != 1 or anchors[0] not in by_anchor:
            raise ValueError('a group needs one known anchor')
        option = by_anchor[anchors[0]]
        if Counter(group) != Counter(option.group):
            raise ValueError('group differs from its anchor option')
        if sum(instance.d[city] for city in group) != instance.T:
            raise ValueError('incorrect plane load')
        recovered.append(option)
    recovered.sort(key=lambda option: option.position)
    if [o.position for o in recovered] != list(range(1, instance.r+1)):
        raise ValueError('missing or repeated program position')
    if recovered[0].left is not None or recovered[-1].right is not None:
        raise ValueError('incorrect endpoints')
    if recovered[0].right != 0:
        raise ValueError('incorrect start state')
    if any(left.right != right.left for left, right in zip(recovered, recovered[1:])):
        raise ValueError('inconsistent neighboring states')
    if sum(map(len, groups)) != instance.s:
        raise ValueError('incorrect landing count')
    if sum(instance.K-instance.d[c] for group in groups for c in group) != instance.C:
        raise ValueError('incorrect total cost')
    reads = {}
    states = [recovered[0].right]
    for index, option in enumerate(recovered[1:-1]):
        edge = (option.left, option.right)
        if edge not in annotations[index]:
            raise ValueError('unknown instruction transition')
        annotation = annotations[index][edge]
        before, after = layers[index][option.left], layers[index+1][option.right]
        if (after, annotation) not in execute_one(instructions[index], before):
            raise ValueError('instruction transition does not replay')
        if set(reads) & set(annotation):
            raise ValueError('input bit read more than once')
        reads.update(annotation)
        states.append(option.right)
    final_state = recovered[-1].left
    if final_state >= len(layers[-1]) or layers[-1][final_state]:
        raise ValueError('nonaccepting final state')
    factors = decode(reads, bits)
    return {'factors': factors, 'input_reads': reads, 'state_path': states,
            'anchors': [list(o.anchor) for o in recovered]}


def compile_target(n, bits=3, include_detail=False):
    instructions, layers, transitions, annotations = build_automaton(n, bits)
    starts, finishes = {0}, set(range(len(layers[-1])))
    paths = accepting_paths(transitions, annotations, finishes)
    # The independent multiplication oracle is used only after construction.
    expected = {(a, b) for a in range(3, 1 << bits, 2)
                for b in range(3, 1 << bits, 2) if a*b == n}
    decoded = {decode(reads, bits) for _, reads in paths}
    assert decoded == expected, (n, decoded, expected)
    width = max(map(len, layers))
    instance = transition_path.Instance(len(transitions)+2, max(1, width),
                                        starts, transitions, finishes)
    option_map = {(o.position, o.left, o.right): o for o in instance.options}
    witnesses = []
    for states, reads in paths:
        ab = decode(reads, bits)
        edges = [(None, states[0])] + list(zip(states[:-1], states[1:])) + [(states[-1], None)]
        options = [option_map[(i, a, b)] for i, (a, b) in enumerate(edges, 1)]
        groups = [o.group for o in options]
        assert len(groups) == instance.p
        assert sum(map(len, groups)) == instance.s
        assert all(sum(instance.d[c] for c in group) == instance.T for group in groups)
        assert sum(instance.K-instance.d[c] for group in groups for c in group) == instance.C
        assert transition_path.parity_gaussian(groups)
        scrambled = [tuple(reversed(group)) for group in groups]
        random.Random(20261202+n+ab[0]).shuffle(scrambled)
        reverse = decode_mzt_groups(scrambled, instance, instructions, layers, annotations, bits)
        assert reverse['factors'] == ab
        assert reverse['input_reads'] == reads and reverse['state_path'] == states
        assert reverse['factors'][0]*reverse['factors'][1] == n
        # A malformed canonical witness must not be decoded successfully.
        for bad in (scrambled[:-1], scrambled[:-1]+[scrambled[0]]):
            try:
                decode_mzt_groups(bad, instance, instructions, layers, annotations, bits)
            except ValueError:
                pass
            else:
                raise AssertionError('malformed MZT witness was accepted')
        witnesses.append({'factors': ab, 'input_reads': reads, 'state_path': states,
                          'anchors': [list(o.anchor) for o in options],
                          'reverse_decoded_from_scrambled_groups': reverse['factors']})
    result = {'target': n, 'factor_bits': bits, 'instruction_count': len(instructions),
              'operation_counts': {op: sum(i.op == op for i in instructions)
                                   for op in sorted({i.op for i in instructions})},
              'width_profile': list(map(len, layers)), 'max_width': width,
              'transition_count': sum(map(len, transitions)),
              'accepted': sorted(decoded), 'accepted_path_count': len(paths),
              'mzt': {'r': instance.r, 'q': instance.q, 'cities': len(instance.d),
                      'planes': instance.p, 'passengers': instance.t,
                      'landings': instance.s, 'horizon': instance.T,
                      'horizon_bits': instance.T.bit_length(),
                      'cost_bound': instance.C,
                      'cost_bound_bits': instance.C.bit_length(),
                      'local_options': len(instance.options)},
              'witnesses': witnesses}
    if include_detail:
        result['instructions'] = [asdict(i) for i in instructions]
        result['layers'] = [[dict(s) for s in layer] for layer in layers]
        result['transitions'] = transitions
        result['transition_input_reads'] = [
            [{'left': a, 'right': b, 'reads': metadata[(a, b)]} for a, b in edges]
            for edges, metadata in zip(transitions, annotations)]
    return result


def main():
    details = {n: compile_target(n)
               for n in range(50)}
    summary = {'targets_checked': len(details),
               'accepting_targets': [n for n, data in details.items() if data['accepted']],
               'total_accepting_paths': sum(d['accepted_path_count'] for d in details.values()),
               'max_width': max(d['max_width'] for d in details.values()),
               'max_horizon_bits': max(d['mzt']['horizon_bits'] for d in details.values()),
               'reverse_decoded_witnesses': sum(len(d['witnesses']) for d in details.values()),
               'scope': 'Instruction-derived transition automata and direct MZT witness checks; no dense horizon solver run.'}
    output = {'summary': summary, 'targets': details}
    destination = Path(__file__).with_name('factoring_register_multiplier_results.json')
    destination.write_text(json.dumps(output, indent=2)+'\n')
    print(json.dumps(summary, indent=2))
    for n in (15, 21, 25, 31, 35, 49):
        data = details[n]
        print(json.dumps({'n': n, 'factors': data['accepted'], 'width': data['max_width'],
                          'instructions': data['instruction_count'], 'mzt': data['mzt']}))


if __name__ == '__main__':
    main()
