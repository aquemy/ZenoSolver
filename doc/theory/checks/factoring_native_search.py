"""Exact GMP implementation blocks with a single-call complete native bulk path.

Compile explicitly before setup or timing. All calls include decimal/JSON
transport, native allocation, cleanup and Python result construction. An
unresolved native kernel uses the unchanged complete Python width52 fallback.
"""
import argparse
import ctypes
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import shlex
import subprocess
import sys

from factoring_screened_search import finish

BASE = Path(__file__).resolve().parent
NATIVE = BASE / 'native'
SOURCES = ('factoring_common.hpp', 'factoring_geometry.hpp', 'factoring_kernel.hpp', 'factoring_native.cpp')
_BACKEND = None
_METADATA = None


def require(condition, message):
    if not condition:
        raise ValueError(message)


def source_hashes():
    return {name: sha256((NATIVE/name).read_bytes()).hexdigest() for name in SOURCES}


def build(path):
    path = Path(path).resolve()
    sidecar = Path(str(path)+'.json')
    require(not path.exists() and not sidecar.exists(), 'refusing to overwrite native build')
    compiler = os.environ.get('CXX', 'c++')
    flags = shlex.split(subprocess.check_output(['pkg-config', '--cflags', '--libs', 'gmpxx'], text=True))
    command = [compiler, '-std=c++17', '-O3', '-DNDEBUG', '-fPIC', '-shared',
               str(NATIVE/'factoring_native.cpp'), '-o', str(path), *flags]
    subprocess.run(command, check=True)
    libdir = Path(subprocess.check_output(['pkg-config', '--variable=libdir', 'gmp'], text=True).strip())
    cflags = shlex.split(subprocess.check_output(['pkg-config', '--cflags', 'gmpxx'], text=True))
    dependency_text = subprocess.check_output(
        [compiler, '-std=c++17', '-M', '-x', 'c++', '-', *cflags],
        input='#include <gmpxx.h>\n', text=True)
    # Ask the compiler: Debian multiarch keeps gmp.h and gmpxx.h in different directories.
    header_paths = {Path(token).name:Path(token).resolve()
                    for token in shlex.split(dependency_text.replace('\\\n', ' '))
                    if Path(token).name in ('gmp.h', 'gmpxx.h') and Path(token).is_file()}
    require(set(header_paths) == {'gmp.h', 'gmpxx.h'}, 'compiler GMP header discovery failed')
    dependencies = sorted({p.resolve() for p in libdir.glob('libgmp*')
                           if p.is_file() and ('.so' in p.name or p.suffix == '.dylib')})
    metadata = dict(schema_version=1, command=command,
                    compiler=subprocess.check_output([compiler, '--version'], text=True).splitlines()[0],
                    source_sha256=source_hashes(), library_sha256=sha256(path.read_bytes()).hexdigest(),
                    headers={name:dict(path=str(header),sha256=sha256(header.read_bytes()).hexdigest())
                             for name,header in sorted(header_paths.items())},
                    dependencies=[dict(path=str(p),sha256=sha256(p.read_bytes()).hexdigest()) for p in dependencies])
    with sidecar.open('x') as stream:
        json.dump(metadata,stream,sort_keys=True,indent=2); stream.write('\n')
    return metadata


def _decoded(pointer):
    if not pointer:
        raise MemoryError('native result allocation failed')
    try:
        value=json.loads(ctypes.string_at(pointer).decode('utf-8'))
    finally:
        _BACKEND.zf_free(pointer)
    if type(value) is not dict:
        raise RuntimeError('invalid native result document')
    if 'error' in value:
        raise ValueError(value['error'])
    return value


def setup(path=None):
    global _BACKEND, _METADATA
    candidate=path or os.environ.get('FACTORING_SEARCH_LIBRARY')
    require(candidate is not None, 'set FACTORING_SEARCH_LIBRARY or pass the compiled library path')
    path=Path(candidate).resolve()
    require(path.is_file(), 'native search library does not exist')
    if _BACKEND is not None:
        require(str(path)==_METADATA['library_path'], 'native search backend already loaded elsewhere')
        return json.loads(json.dumps(_METADATA))
    built=json.loads(Path(str(path)+'.json').read_text())
    require(built['source_sha256']==source_hashes(), 'native library was built from different sources')
    require(built['library_sha256']==sha256(path.read_bytes()).hexdigest(), 'native library binary changed')
    for dependency in [*built['headers'].values(), *built['dependencies']]:
        dependency_path=Path(dependency['path'])
        require(dependency_path.is_file() and
                sha256(dependency_path.read_bytes()).hexdigest()==dependency['sha256'],
                'recorded GMP header or library changed: '+str(dependency_path))
    library=ctypes.CDLL(str(path))
    for name,args,result in (
        ('zf_free',[ctypes.c_void_p],None),
        ('zf_info',[],ctypes.c_void_p),
        ('zf_prepare',[ctypes.c_char_p,ctypes.c_int],ctypes.c_void_p),
        ('zf_batch',[ctypes.c_char_p,ctypes.c_char_p,ctypes.c_uint64,ctypes.c_char_p],ctypes.c_void_p),
        ('zf_search',[ctypes.c_char_p,ctypes.c_int],ctypes.c_void_p),
    ):
        function=getattr(library,name); function.argtypes=args; function.restype=result
    _BACKEND=library
    try:
        runtime=_decoded(library.zf_info())
        require(runtime['abi_version']==1 and runtime['ulong_bits']==64, 'unsupported native ABI')
        require(runtime['gmp']=='6.3.0', 'this experiment pins GMP 6.3.0')
        _METADATA=dict(library_path=str(path),build=built,runtime=runtime,
                       python=sys.version,platform=platform.platform())
    except Exception:
        _BACKEND=None
        raise
    return json.loads(json.dumps(_METADATA))


def _input(n, screen=None):
    require(type(n) is int and 2<=n<1<<64, 'N must be an integer in [2,2^64)')
    require(screen is None or type(screen) is bool, 'screen must be bool')
    if _BACKEND is None:
        raise RuntimeError('call setup before native search')
    return str(n).encode('ascii')


def prepare(n,screen=True):
    require(type(screen) is bool, 'screen must be bool')
    value=_decoded(_BACKEND.zf_prepare(_input(n,screen),screen)) if _BACKEND is not None else _missing(n,screen)
    for key in ('layers','selected'):
        value[key]=[tuple(row) for row in value[key]]
    return value


def _missing(n,screen=None):
    _input(n,screen)
    raise RuntimeError('native backend absent')


def batch(n,rows,step=12,alpha=2):
    encoded_n=_input(n)
    require(type(step) is int and 0<step<1<<64 and type(alpha) is int and 0<=alpha<n,'invalid native kernel parameters')
    require(type(rows) in (list,tuple),'rows must be explicit')
    require(all(type(row) in (list,tuple) and len(row)==4 and all(type(x) is int for x in row)
                and (row[0] or row[1]) and row[3]>=0 for row in rows),'invalid native row')
    encoded=(str(len(rows))+'\n'+'\n'.join(' '.join(map(str,row)) for row in rows)).encode('ascii')
    return _decoded(_BACKEND.zf_batch(encoded_n,encoded,step,str(alpha).encode('ascii')))


def factor(n,screen=True):
    require(type(screen) is bool, 'screen must be bool')
    encoded_n=_input(n,screen)
    value=_decoded(_BACKEND.zf_search(encoded_n,screen))
    return finish(n,value['prepared'],value['outcome'])


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build',type=Path)
    parser.add_argument('--library',type=Path)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    if args.output:
        require(not args.output.exists(),'refusing to overwrite metadata')
    result=build(args.build) if args.build else setup(args.library)
    encoded=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.output:
        with args.output.open('x') as stream:stream.write(encoded)
    else:print(encoded,end='')
