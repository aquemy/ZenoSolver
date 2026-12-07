"""Compact factor-region -> exact-cardinality packing -> one-plane MZT compiler.

Only local Boolean truth tables are enumerated. All integers are exact; no
factor search, dense central table, horizon scan, or price generation occurs.
The encoding has polynomial bit length, NOT polynomial numeric horizon.
"""
from dataclasses import dataclass
from itertools import product
from math import isqrt


def _integer(value, name, minimum=0):
    if type(value) is not int or value < minimum:
        raise ValueError(f'{name}: invalid integer')


def _evaluate(kind, values):
    if kind == 'and':
        return (values[0] & values[1],)
    if kind == 'or':
        return (values[0] | values[1],)
    if kind == 'not':
        return (1 - values[0],)
    if kind == 'add':
        total = sum(values)
        return (total & 1, total >> 1)
    raise ValueError('unknown gate')


@dataclass(frozen=True)
class Gate:
    kind: str
    inputs: tuple[int, ...]
    outputs: tuple[int, ...]


@dataclass(frozen=True)
class Circuit:
    names: tuple[str, ...]
    fixed: tuple[int | None, ...]
    gates: tuple[Gate, ...]
    x: tuple[int, ...]
    y: tuple[int, ...]
    product: tuple[int, ...]
    contradictory: bool


@dataclass(frozen=True)
class Group:
    kind: str
    name: str
    variables: tuple[int, ...]
    rows: tuple[tuple[int, ...], ...]


@dataclass(frozen=True)
class Choice:
    group: int
    row: tuple[int, ...]
    digits: tuple[int, ...]
    raw: int


@dataclass(frozen=True)
class Encoding:
    number: int
    lower: int
    upper: int
    modulus: int
    residue: int
    circuit: Circuit
    groups: tuple[Group, ...]
    choices: tuple[Choice, ...]
    group_choices: tuple[tuple[int, ...], ...]
    columns: tuple[str, ...]
    base: int
    raw_target: int
    shift: int
    durations: tuple[int, ...]
    target: int

    @property
    def landings(self):
        return len(self.groups)

    @property
    def passengers(self):
        return (self.landings + 1) // 2

    @property
    def planes(self):
        return 1

    @property
    def horizon(self):
        return 2 * self.target

    @property
    def costs(self):
        return tuple(self.target + 1 - d for d in self.durations)

    @property
    def cost_limit(self):
        return self.landings * (self.target + 1) - self.target

    def central_duration(self, first, second):
        """Additive central duration, zero-based city indices, including self."""
        for index in (first, second):
            _integer(index, 'city index')
            if index >= len(self.durations):
                raise ValueError('city index out of range')
        return self.durations[first] + self.durations[second]

    def statistics(self):
        return dict(input_bits=self.number.bit_length(), wires=len(self.circuit.names),
                    gates=len(self.circuit.gates), groups=self.landings,
                    cities=len(self.choices), columns=len(self.columns), base=self.base,
                    horizon_bits=self.horizon.bit_length(),
                    max_duration_bits=max(self.durations).bit_length(),
                    duration_total_bits=sum(d.bit_length() for d in self.durations),
                    empty_groups=sum(not ids for ids in self.group_choices))


class _Builder:
    def __init__(self):
        self.names, self.fixed, self.gates = [], [], []
        self.contradictory = False
        self.zero = self.wire('zero', 0)
        self.one = self.wire('one', 1)

    def wire(self, name, fixed=None):
        index = len(self.names)
        self.names.append(name)
        self.fixed.append(fixed)
        return index

    def force(self, wire, value):
        previous = self.fixed[wire]
        if previous is not None and previous != value:
            self.contradictory = True
        else:
            self.fixed[wire] = value

    def gate(self, kind, *inputs):
        known = tuple(self.fixed[wire] for wire in inputs)
        if all(bit is not None for bit in known):
            return tuple(self.one if bit else self.zero for bit in _evaluate(kind, known))
        # The elementary identities avoid gates whose output is already an input.
        if kind in ('and', 'or'):
            absorbing = 0 if kind == 'and' else 1
            identity = 1 - absorbing
            if absorbing in known:
                return (self.one if absorbing else self.zero,)
            if known[0] == identity:
                return (inputs[1],)
            if known[1] == identity or inputs[0] == inputs[1]:
                return (inputs[0],)
        if kind == 'add':
            for repeated in (0, 1):
                positions = [j for j, bit in enumerate(known) if bit == repeated]
                if len(positions) >= 2:
                    remaining = next(j for j in range(3) if j not in positions[:2])
                    return (inputs[remaining], self.one if repeated else self.zero)
        count = 2 if kind == 'add' else 1
        outputs = tuple(self.wire(f'{kind}{len(self.gates)}:{j}') for j in range(count))
        self.gates.append(Gate(kind, tuple(inputs), outputs))
        return outputs

    def le_constant(self, bits, constant):
        """Wire for the exact unsigned comparison bits <= constant."""
        equal, smaller = self.one, self.zero
        for position in reversed(range(len(bits))):
            bit = bits[position]
            if (constant >> position) & 1:
                negative = self.gate('not', bit)[0]
                less_here = self.gate('and', equal, negative)[0]
                smaller = self.gate('or', smaller, less_here)[0]
                equal = self.gate('and', equal, bit)[0]
            else:
                negative = self.gate('not', bit)[0]
                equal = self.gate('and', equal, negative)[0]
        return self.gate('or', smaller, equal)[0]


def _circuit(number, lower, upper, modulus, residue):
    width = number.bit_length()
    builder = _Builder()
    x = tuple(builder.wire(f'x:{j}') for j in range(width))
    y = tuple(builder.wire(f'y:{j}') for j in range(width))
    # Bits shared by every integer in these intervals are safe to fix before
    # constructing gates. This uses interval endpoints, not a divisor search.
    y_lower = (number + upper - 1) // upper
    y_upper = number // lower
    for wires, low, high in ((x, lower, upper), (y, y_lower, y_upper)):
        for position, wire in enumerate(wires):
            if low >> position == high >> position:
                builder.force(wire, (low >> position) & 1)
    for position in range(modulus.bit_length() - 1):
        builder.force(x[position], (residue >> position) & 1)
    # Odd N necessarily has odd y; this is a safe local consequence, not a search.
    builder.force(y[0], 1)
    builder.force(builder.le_constant(x, upper), 1)
    builder.force(builder.le_constant(x, lower - 1), 0)
    accumulator = (builder.zero,) * (2 * width)
    for j in range(width):
        row = [builder.zero] * (2 * width)
        for i in range(width):
            row[i + j] = builder.gate('and', x[i], y[j])[0]
        output = []
        carry = builder.zero
        for old, addend in zip(accumulator, row):
            bit, carry = builder.gate('add', old, addend, carry)
            output.append(bit)
        # No actual partial product can overflow 2L bits, but forcing the carry
        # explicitly keeps that boundary condition visible in the circuit.
        builder.force(carry, 0)
        accumulator = tuple(output)
    for position, wire in enumerate(accumulator):
        builder.force(wire, (number >> position) & 1)
    return Circuit(tuple(builder.names), tuple(builder.fixed), tuple(builder.gates),
                   x, y, accumulator, builder.contradictory)


def compile_region(number, lower, upper, modulus=2, residue=1):
    """Compile odd N and 2<=lower<=x<=upper<=sqrt(N), x=residue mod modulus.

    modulus must be a power of two with 2<=modulus<=2**bit_length(N), and
    residue must be odd in [1,modulus). y is an unsigned L-bit variable.
    All arguments must be exact Python int (bool is rejected).
    The description is polynomial in L; numeric durations are not.
    """
    for value, name, minimum in ((number, 'number', 9), (lower, 'lower', 2),
                                 (upper, 'upper', 2), (modulus, 'modulus', 2),
                                 (residue, 'residue', 1)):
        _integer(value, name, minimum)
    if number % 2 != 1:
        raise ValueError('number must be odd')
    if not lower <= upper <= isqrt(number):
        raise ValueError('invalid smaller-factor interval')
    if modulus & (modulus - 1) or modulus > (1 << number.bit_length()):
        raise ValueError('modulus must be an L-bit-range power of two')
    if residue >= modulus or residue % 2 != 1:
        raise ValueError('residue must be odd and smaller than modulus')
    circuit = _circuit(number, lower, upper, modulus, residue)
    groups = []
    for index, fixed in enumerate(circuit.fixed):
        rows = ((0,), (1,)) if fixed is None else ((fixed,),)
        groups.append(Group('wire', circuit.names[index], (index,), rows))
    for index, gate in enumerate(circuit.gates):
        variables = gate.inputs + gate.outputs
        rows = []
        for inputs in product((0, 1), repeat=len(gate.inputs)):
            row = inputs + _evaluate(gate.kind, inputs)
            if all(circuit.fixed[wire] in (None, bit) for wire, bit in zip(variables, row)):
                rows.append(row)
        groups.append(Group('gate', f'{gate.kind}:{index}', variables, tuple(rows)))
    if circuit.contradictory:
        groups.append(Group('contradiction', 'inconsistent forced bit', (), ()))
    if len(groups) % 2 == 0:
        groups.append(Group('dummy', 'odd-cardinality padding', (), ((),)))
    s = len(groups)
    columns = [f'choose:{group.name}' for group in groups]
    occurrences = [[] for _ in circuit.names]
    ports = {}
    for group_id, group in enumerate(groups):
        if group.kind != 'gate':
            continue
        positions = []
        for port, wire in enumerate(group.variables):
            column = len(columns)
            columns.append(f'match:{group.name}:{port}:{circuit.names[wire]}')
            positions.append(column)
            occurrences[wire].append(column)
        ports[group_id] = tuple(positions)
    base = s + 1
    powers = [1]
    for _ in range(1, len(columns)):
        powers.append(powers[-1] * base)
    raw_target = sum(powers)
    choices, group_choices = [], []
    for group_id, group in enumerate(groups):
        indices = []
        for row in group.rows:
            digits = [group_id]
            if group.kind == 'wire' and row[0]:
                digits.extend(occurrences[group.variables[0]])
            if group.kind == 'gate':
                digits.extend(column for column, bit in zip(ports[group_id], row) if not bit)
            digits = tuple(sorted(digits))
            indices.append(len(choices))
            choices.append(Choice(group_id, row, digits, sum(powers[j] for j in digits)))
        group_choices.append(tuple(indices))
    # The factor two gives coarse-clock relaxations genuine cardinality slack.
    shift = 2 * (raw_target + 1)
    durations = tuple(shift + choice.raw for choice in choices)
    target = s * shift + raw_target
    return Encoding(number, lower, upper, modulus, residue, circuit, tuple(groups),
                    tuple(choices), tuple(group_choices), tuple(columns), base,
                    raw_target, shift, durations, target)


def construct_witness(encoding, x, y):
    """Return city indices of an exact fill from a supplied genuine factor pair.

    This is a witness constructor for validation; compile_region never calls it.
    It evaluates the circuit and does not search for factors.
    """
    if type(encoding) is not Encoding:
        raise ValueError('expected Encoding')
    for value, name in ((x, 'x'), (y, 'y')):
        _integer(value, name, 1)
    if (x * y != encoding.number or not encoding.lower <= x <= encoding.upper
            or x % encoding.modulus != encoding.residue):
        raise ValueError('factor pair is outside the encoded region')
    circuit = encoding.circuit
    if y >= 1 << len(circuit.y):
        raise ValueError('factor exceeds wire width')
    values = list(circuit.fixed)

    def assign(wire, bit):
        if values[wire] not in (None, bit):
            raise ValueError('factor witness conflicts with a fixed circuit bit')
        values[wire] = bit

    for wires, value in ((circuit.x, x), (circuit.y, y)):
        for position, wire in enumerate(wires):
            assign(wire, (value >> position) & 1)
    for gate in circuit.gates:
        inputs = tuple(values[wire] for wire in gate.inputs)
        if any(bit is None for bit in inputs):
            raise ValueError('circuit is not in evaluation order')
        for wire, bit in zip(gate.outputs, _evaluate(gate.kind, inputs)):
            assign(wire, bit)
    selected = []
    for group_id, group in enumerate(encoding.groups):
        row = tuple(values[wire] for wire in group.variables)
        matching = [index for index in encoding.group_choices[group_id]
                    if encoding.choices[index].row == row]
        if len(matching) != 1:
            raise ValueError('factor witness does not select one choice per group')
        selected.append(matching[0])
    result = tuple(selected)
    if decode_witness(encoding, result) != (x, y):
        raise ValueError('internal witness round-trip failure')
    return result


def decode_witness(encoding, selection):
    """Check an arbitrary repeated-city exact fill and recover its factors.

    No distinctness assumption is made: the digit checks themselves force one
    selection from every group and prohibit repetitions within a group.
    """
    if type(encoding) is not Encoding:
        raise ValueError('expected Encoding')
    if type(selection) not in (list, tuple) or len(selection) != encoding.landings:
        raise ValueError('selection must contain exactly s city indices')
    for index in selection:
        _integer(index, 'choice index')
        if index >= len(encoding.choices):
            raise ValueError('choice index out of range')
    if sum(encoding.durations[index] for index in selection) != encoding.target:
        raise ValueError('selection is not an exact fill')
    chosen = {}
    for index in selection:
        choice = encoding.choices[index]
        if choice.group in chosen:
            raise ValueError('repeated group in exact fill')
        chosen[choice.group] = choice.row
    if len(chosen) != len(encoding.groups):
        raise ValueError('missing group')
    values = [chosen[index][0] for index in range(len(encoding.circuit.names))]
    for index, group in enumerate(encoding.groups):
        if chosen[index] != tuple(values[wire] for wire in group.variables):
            raise ValueError('inconsistent gate occurrence')
    x = sum(values[wire] << j for j, wire in enumerate(encoding.circuit.x))
    y = sum(values[wire] << j for j, wire in enumerate(encoding.circuit.y))
    if (x * y != encoding.number or not encoding.lower <= x <= encoding.upper
            or x % encoding.modulus != encoding.residue):
        raise ValueError('decoded pair is not in the factor region')
    return x, y
