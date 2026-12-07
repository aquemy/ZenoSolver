"""Exact GMP geometry controls against the unchanged rational Python oracle.

This is a correctness/differential control, not a performance experiment.
The temporary C++17 executable emits decimal strings for all geometry values.
Run this script normally and with -O; the evidence is deterministic and contains
neither elapsed times nor platform/build paths. GMP headers/libraries are required.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import argparse
import json
import os
import shlex
import shutil
import subprocess

from factoring_global_batching import partition_intervals, prepare_panel
from factoring_screened_search import _prepare_interval
from factoring_sparse_search import _split_layers
from factoring_symbolic import Panel, lattice_for_residue
from factoring_width_closure import Work as WidthWork, minimum_width

HERE = Path(__file__).resolve().parent
NATIVE = HERE / 'native'
SEED = 20261204


def ensure(condition, message):
    if not condition:
        raise RuntimeError(message)


def string_integers(value):
    if type(value) is int:
        return str(value)
    if type(value) in (list, tuple):
        return [string_integers(item) for item in value]
    if type(value) is dict:
        return {key: string_integers(item) for key, item in value.items()}
    return value


def reference_preparation(n, screen):
    geometry = dict(width_gauss_steps=0, width_direction_tests=0)
    if screen:
        geometry.update(screen_tests=0, screen_passes=0)
    panels, layers = [], []
    lattice = lattice_for_residue(n, 2, 1)
    for left, right in partition_intervals(n, 'dyadic'):
        if left == right:
            panels.append(dict(left=left, right=right, kind='singleton'))
            if n % left == 0:
                return dict(panels=string_integers(panels), layers=string_integers(layers),
                            selected=[], geometry=geometry, layout={}, singleton_factor=str(left))
        else:
            description, row = _prepare_interval(n, left, right, lattice, geometry, screen)
            # Screened descriptors are also checked against the original unconditional Gauss path.
            original, original_row = prepare_panel(Panel(n, left, right, lattice), 'width',
                                                   dict(width_gauss_steps=0, width_direction_tests=0))
            ensure(description == original and row == original_row,
                   f'Python screen changed original row for N={n}, panel={left,right}')
            panels.append(description)
            layers.append(row)
    layout = Counter()
    selected = _split_layers(n, layers, layout)
    return dict(panels=string_integers(panels), layers=string_integers(layers),
                selected=string_integers(selected), geometry=geometry,
                layout=dict(layout), singleton_factor=None)


def preparation_inputs():
    rng = Random(SEED)
    values = {n for n in range(5, 2049, 2) if n % 3}
    for bits in (16, 25, 32, 39, 40, 48, 63, 64, 65, 80, 96, 127, 128, 129):
        for _ in range(12):
            n = rng.randrange(1 << (bits-1), 1 << bits) | 1
            if n % 3:
                values.add(n)
    for exponent in range(2, 65):
        for offset in (-3, -1, 1, 3, 5):
            n = (1 << (2*exponent)) + offset
            if n >= 5 and n % 2 and n % 3:
                values.add(n)
        n = ((1 << exponent)-1)**2
        if n % 3:
            values.add(n)
    return sorted(values)


def width_inputs():
    values = [((0, 0), (2, 1), (1, 2)),
              ((0, 0), (1, 0), (0, 1)),
              ((-1, -2), (0, -2), (-1, -1))]
    rng = Random(SEED+1)
    for _ in range(700):
        while True:
            vertices = tuple(tuple(Fraction(rng.randrange(-200, 201), rng.randrange(1, 24))
                                   for _ in range(2)) for _ in range(3))
            (a, b), (c, d), (e, f) = vertices
            if (c-a)*(f-b) != (d-b)*(e-a):
                values.append(vertices)
                break
    # Arbitrary precision, signed translations, and independent denominators.
    for exponent in (63, 64, 127, 128, 129):
        z = 1 << exponent
        values.append(((Fraction(-z, 17), Fraction(z+1, 23)),
                       (Fraction(3-z, 17), Fraction(z-2, 23)),
                       (Fraction(5-z, 17), Fraction(z+4, 23))))
    return [tuple(tuple(Fraction(x) for x in point) for point in vertices) for vertices in values]


def build(executable):
    compiler = shlex.split(os.environ.get('CXX', 'c++'))
    ensure(compiler and shutil.which(compiler[0]), 'a C++17 compiler is required')
    command = compiler + ['-std=c++17', '-O2', '-Wall', '-Wextra', '-Werror']
    prefix = os.environ.get('GMP_PREFIX')
    if prefix is None and Path('/opt/homebrew/opt/gmp/include/gmpxx.h').exists():
        prefix = '/opt/homebrew/opt/gmp'
    if prefix:
        command += ['-I'+str(Path(prefix)/'include'), '-L'+str(Path(prefix)/'lib')]
    command += [str(NATIVE/'factoring_geometry_controls.cpp'), '-lgmpxx', '-lgmp', '-o', str(executable)]
    subprocess.run(command, check=True, capture_output=True, text=True)


def run():
    inputs = preparation_inputs()
    requests = [(n, screen) for n in inputs for screen in (False, True)]
    invalid = [-100, -3, -1, 0, 1, 2, 3, 4, 6, 9, 12, 99]
    widths = width_inputs()
    singular = [((0, 0), (0, 0), (0, 0)), ((1, 1), (2, 2), (3, 3)),
                ((-3, 4), (-1, 5), (3, 7))]
    commands = [f'prepare {n} {int(screen)}' for n, screen in requests]
    commands += [f'prepare {n} 1' for n in invalid]
    commands += ['width '+' '.join(str(x) for point in vertices for x in point)
                 for vertices in widths + singular]
    with TemporaryDirectory(prefix='factoring-native-geometry-') as directory:
        executable = Path(directory)/'controls'
        build(executable)
        completed = subprocess.run([str(executable)], input='\n'.join(commands)+'\n',
                                   check=True, text=True, capture_output=True)
    actual = [json.loads(line) for line in completed.stdout.splitlines()]
    ensure(len(actual) == len(commands), 'native harness dropped outputs')
    counts = Counter()
    digests = sha256()
    for (n, screen), result in zip(requests, actual):
        expected = reference_preparation(n, screen)
        ensure(result == expected, f'native preparation mismatch for N={n}, screen={screen}')
        counts['panel_checks'] += len(result['panels'])
        counts['gauss_steps'] += result['geometry']['width_gauss_steps']
        counts['screen_passes'] += result['geometry'].get('screen_passes', 0)
        counts['empty_layer_rows'] += sum(int(row[3]) == 0 for row in result['layers'])
        counts['singleton_panels'] += sum(panel['kind'] == 'singleton' for panel in result['panels'])
        digests.update(json.dumps([n, screen, result], sort_keys=True, separators=(',', ':')).encode())
    offset = len(requests)
    for n, result in zip(invalid, actual[offset:]):
        ensure(result == {'error': True}, f'invalid preparation accepted: {n}')
    offset += len(invalid)
    for vertices, result in zip(widths, actual[offset:]):
        work = WidthWork()
        normal, low, high = minimum_width(vertices, work)
        expected = dict(normal=[str(x) for x in normal], low=str(low), high=str(high),
                        work=dict(width_gauss_steps=work.width_gauss_steps,
                                  width_direction_tests=work.width_direction_tests))
        ensure(result == expected, f'native signed-rational width mismatch: {vertices}')
        counts['signed_normal_width_cases'] += normal[1] < 0
        counts['negative_support_width_cases'] += low < 0
        digests.update(json.dumps(result, sort_keys=True, separators=(',', ':')).encode())
    offset += len(widths)
    ensure(all(result == {'error': True} for result in actual[offset:]), 'singular triangle accepted')
    ensure(counts['signed_normal_width_cases'] > 0 and counts['negative_support_width_cases'] > 0,
           'signed controls were vacuous')
    sources = [NATIVE/'factoring_common.hpp', NATIVE/'factoring_geometry.hpp',
               NATIVE/'factoring_geometry_controls.cpp', Path(__file__),
               HERE/'factoring_width_closure.py', HERE/'factoring_screened_search.py',
               HERE/'factoring_global_batching.py', HERE/'factoring_sparse_search.py',
               HERE/'factoring_sparse_layout.py', HERE/'factoring_symbolic.py']
    return dict(schema_version=1, status='passed', seed=SEED,
                input_count=len(inputs), preparation_checks=len(requests),
                maximum_preparation_bits=max(inputs).bit_length(),
                malformed_input_checks=len(invalid), signed_rational_width_checks=len(widths),
                singular_triangle_rejections=len(singular), counts=dict(sorted(counts.items())),
                evidence_sha256=digests.hexdigest(),
                source_sha256={str(path.relative_to(HERE)): sha256(path.read_bytes()).hexdigest()
                               for path in sources})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    options = parser.parse_args()
    rendered = json.dumps(run(), indent=2, sort_keys=True)+'\n'
    if options.output:
        options.output.write_text(rendered)
    else:
        print(rendered, end='')


if __name__ == '__main__':
    main()
