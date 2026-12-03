"""Pinned native FLINT one-factor adapter, with bounded unresolved outcomes.

Set FACTORING_FLINT_LIBRARY to an installed libflint, then call setup() outside
any query clock. The isolated study dependency was installed with:
  uv venv --python /opt/homebrew/bin/python3.12 /private/tmp/factoring-native-env
  uv pip install --python /private/tmp/factoring-native-env/bin/python python-flint==0.8.0
Its standalone FLINT library can be used from Python 3.15 through ctypes.

Primary API/source verification (FLINT 3.3.1):
https://flintlib.org/doc/ulong_extras.html
https://raw.githubusercontent.com/flintlib/flint/v3.3.1/src/flint.h.in
https://raw.githubusercontent.com/flintlib/flint/v3.3.1/src/ulong_extras/factor_pollard_brent.c

The native max_iters parameter bounds doubling-cycle attempts, not an exact
count of polynomial evaluations. Internal iterations and actual attempts are
not exposed by this API. There is no trial or full-factorization fallback.
"""
import argparse
import ctypes
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import platform
import sys

MAX_TRIES = 8
MAX_ITERS = 1 << 20
SEEDS = (1234567, 89101112)
FLINT_VERSION = '3.3.1'
ADAPTER_VERSION = 1
_BACKEND = None
_METADATA = None


def require(condition, message):
    if not condition:
        raise ValueError(message)


def _library_path(path):
    explicit = path or os.environ.get('FACTORING_FLINT_LIBRARY')
    if explicit:
        candidate = Path(explicit).expanduser().resolve()
        require(candidate.is_file(), 'FLINT shared library does not exist')
        return candidate
    spec = importlib.util.find_spec('flint')
    if spec is not None and spec.origin:
        parent = Path(spec.origin).parent
        candidates = list((parent / '.dylibs').glob('libflint*.dylib'))
        candidates += list((parent.parent / 'python_flint.libs').glob('libflint*.so*'))
        candidates += list((parent.parent / 'flint.libs').glob('libflint*.so*'))
        if len(candidates) == 1:
            return candidates[0].resolve()
    raise RuntimeError('set FACTORING_FLINT_LIBRARY or install pinned python-flint==0.8.0')


def setup(path=None):
    """Load and fingerprint native dependencies outside measured query calls."""
    global _BACKEND, _METADATA
    library_path = _library_path(path)
    if _BACKEND is not None:
        require(str(library_path) == _METADATA['library_path'], 'backend already loaded from another path')
        return json.loads(json.dumps(_METADATA))
    require(ctypes.sizeof(ctypes.c_ulong) == 8, 'this pinned adapter requires a 64-bit unsigned long ABI')
    library = ctypes.CDLL(str(library_path))
    first = ctypes.c_char.in_dll(library, 'flint_version')
    version = ctypes.cast(ctypes.addressof(first), ctypes.c_char_p).value.decode('ascii')
    require(version == FLINT_VERSION, 'FLINT version differs from reviewed 3.3.1 ABI/source')
    pointer, word = ctypes.c_void_p, ctypes.c_ulong
    for name, arguments, result in (
        ('flint_rand_alloc', [], pointer),
        ('flint_rand_init', [pointer], None),
        ('flint_rand_set_seed', [pointer, word, word], None),
        ('flint_rand_clear', [pointer], None),
        ('flint_rand_free', [pointer], None),
        ('n_factor_pollard_brent', [ctypes.POINTER(word), pointer, word, word, word], ctypes.c_int),
    ):
        function = getattr(library, name)
        function.argtypes, function.restype = arguments, result
    dependencies = []
    for dependency in sorted(library_path.parent.iterdir()):
        if dependency.is_file() and any(dependency.name.startswith(name) for name in ('libflint', 'libgmp', 'libmpfr')):
            dependencies.append(dict(name=dependency.name, sha256=sha256(dependency.read_bytes()).hexdigest()))
    distribution = library_path.parent.parent.parent / 'python_flint-0.8.0.dist-info'
    # macOS wheel layout is site-packages/flint/.dylibs; Linux wheels may differ.
    if not distribution.exists():
        distribution = library_path.parent.parent / 'python_flint-0.8.0.dist-info'
    origin = (dict(package='python-flint', version='0.8.0',
                   installation='installed wheel metadata found; no source compilation by adapter')
              if distribution.is_dir() else
              dict(installation='external shared library; original package metadata unavailable'))
    for filename in ('METADATA', 'WHEEL', 'RECORD'):
        artifact = distribution / filename
        if artifact.exists():
            origin[('wheel_metadata' if filename=='WHEEL' else filename.lower())+'_sha256'] = sha256(artifact.read_bytes()).hexdigest()
    if (distribution/'WHEEL').exists():
        origin['wheel_tags'] = [line.partition(': ')[2] for line in (distribution/'WHEEL').read_text().splitlines()
                                if line.startswith('Tag: ')]
    _METADATA = dict(adapter_version=ADAPTER_VERSION, api='n_factor_pollard_brent',
                     library_version=version, library_path=str(library_path),
                     library_sha256=sha256(library_path.read_bytes()).hexdigest(),
                     dependencies=dependencies, build_origin=origin,
                     python=sys.version, platform=platform.platform(), word_bits=64,
                     max_tries=MAX_TRIES, max_iters=MAX_ITERS, seeds=list(SEEDS),
                     counter_scope='configured native limits only; actual native iterations not exposed')
    _BACKEND = library
    return json.loads(json.dumps(_METADATA))


def factor(n):
    """One bounded native attempt; allocation, seeding and cleanup are included."""
    require(type(n) is int and 2 <= n < 1 << 64, 'N must be an integer in [2,2^64)')
    if _BACKEND is None:
        raise RuntimeError('call setup() before timing factor()')
    work = dict(native_calls=0, max_tries=MAX_TRIES, max_iters=MAX_ITERS,
                seed1=SEEDS[0], seed2=SEEDS[1], native_return_code=None,
                state_allocations=0, state_clears=0)
    divisor = None
    if n > 2 and n % 2 == 0:
        divisor = 2
    elif n >= 4:
        state = _BACKEND.flint_rand_alloc()
        if not state:
            raise MemoryError('FLINT random-state allocation failed')
        work['state_allocations'] = 1
        initialized = False
        try:
            _BACKEND.flint_rand_init(state)
            initialized = True
            _BACKEND.flint_rand_set_seed(state, *SEEDS)
            native_factor = ctypes.c_ulong(0)
            returned = _BACKEND.n_factor_pollard_brent(ctypes.byref(native_factor), state, n,
                                                     MAX_TRIES, MAX_ITERS)
            work['native_calls'], work['native_return_code'] = 1, returned
            require(returned in (0, 1), 'unexpected native return code')
            if returned:
                divisor = native_factor.value
                require(1 < divisor < n and n % divisor == 0, 'native API returned an invalid factor')
        finally:
            if initialized:
                _BACKEND.flint_rand_clear(state)
                work['state_clears'] = 1
            _BACKEND.flint_rand_free(state)
    return dict(schema_version=1, method='flint_pollard_brent', n=n,
                status='completed' if divisor is not None else 'unresolved', factor=divisor,
                cofactor=None if divisor is None else n//divisor, work=work)


def verify_result(n, result):
    """A successful native result is checked only by proper-factor multiplication."""
    return (type(n) is int and type(result) is dict and result.get('n') == n
            and result.get('status') == 'completed' and type(result.get('factor')) is int
            and type(result.get('cofactor')) is int and 1 < result['factor'] < n
            and 1 < result['cofactor'] < n and result['factor']*result['cofactor'] == n)


def controls():
    """Untimed bounded correctness/reproducibility controls; no cohort tuning."""
    cases = (4,6,9,15,21,25,35,49,77,121,143,221,1009*1013,65537*65539,
             1048583*1048589)
    digest, count = sha256(), 0
    for n in cases:
        first, second = factor(n), factor(n)
        require(first == second, 'fixed-seed native output is not deterministic')
        require(verify_result(n,first), 'native control did not produce a checked proper factor')
        digest.update(json.dumps(first,sort_keys=True,separators=(',',':')).encode())
        count += 1
    malformed = 0
    for n in (None,True,False,-1,0,1,2.0,'2',1<<64):
        try:factor(n)
        except ValueError:malformed += 1
        else:raise RuntimeError('malformed native input accepted')
    for n in (2,3):
        outcome=factor(n)
        require(outcome['status']=='unresolved' and outcome['factor'] is None,
                'small prime claimed a proper factor')
        require(not verify_result(n,outcome), 'unresolved treated as verified factoring')
    return dict(status='passed',cases=count,malformed_inputs=malformed,small_unresolved=2,
                result_sha256=digest.hexdigest())


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library',type=Path)
    parser.add_argument('--controls',action='store_true')
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    result=dict(setup=setup(args.library))
    if args.controls:result['controls']=controls()
    encoded=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.output:
        with args.output.open('x') as stream:stream.write(encoded)
    else:print(encoded,end='')
