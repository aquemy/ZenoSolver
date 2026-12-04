#!/usr/bin/env python3
"""Build an untouched library and narrowly instrumented research copy.

This performs compilation only, never an ECM call or benchmark. The downloaded
archive is verified and every regular source file is checked against it. All
patches are exact-count replacements on the pinned source in a fresh build tree.
"""
import argparse
import hashlib
import json
import os
import platform
from pathlib import Path
import shutil
import subprocess
import tarfile

COMMIT='8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e'
ARCHIVE_SHA='32339eaedca0664e20049894821d030d04d3265703d262ab38dfe6e0e6af1494'
HELPERS=('factoring_ecm_native_hooks.h','factoring_ecm_native_driver.c','factoring_ecm_native_prepare.py')
CONFIGURE=('--disable-shared','--disable-openmp','--disable-asm-redc','--disable-gmp-cflags')


def require(ok,message):
    if not ok: raise ValueError(message)


def sha(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def replace_once(text,old,new):
    require(text.count(old)==1,'patch anchor not unique: '+repr(old[:80]))
    return text.replace(old,new)


def source_check(source,archive):
    require(sha(archive)==ARCHIVE_SHA,'wrong pinned archive')
    files={}
    with tarfile.open(archive,'r:gz') as bundle:
        for member in bundle.getmembers():
            if not member.isfile(): continue
            name=Path(member.name)
            require(len(name.parts)>1 and '..' not in name.parts,'invalid source member')
            relative=Path(*name.parts[1:]); content=bundle.extractfile(member).read()
            require((source/relative).read_bytes()==content,'source differs from archive: '+str(relative))
            files[relative.as_posix()]=hashlib.sha256(content).hexdigest()
    actual={p.relative_to(source).as_posix() for p in source.rglob("*") if p.is_file()}
    require(actual==set(files),"source tree has extra or missing files")
    return files


def patch(source):
    hook='#include "ecm-impl.h"\n#define FACTORING_ECM_NATIVE_INTERNAL 1\n#include "factoring_ecm_native_hooks.h"'
    p=source/'ecm2.c'; text=p.read_text()
    text=replace_once(text,'#include "ecm-impl.h"',hook)
    start=text.index('int\necm_rootsF ('); end=text.index('ecm_roots_state_t *\necm_rootsG_init (')
    body=text[start:end]
    body=replace_once(body,'  mpz_t t;','  mpz_t t;\n  uint64_t fe_pre_start = fe_tick();\n  int fe_pre_done = 0;')
    body=replace_once(body,'  /* Init finite differences tables */',
        '  fe_override_f (params, root_params, dF);\n\n  /* Init finite differences tables */')
    body=replace_once(body,'  /* Now for the actual calculation of the roots. */',
        '  fe_add (FE_F_PREPARE, fe_pre_start);\n  fe_pre_done = 1;\n\n  /* Now for the actual calculation of the roots. */')
    body=replace_once(body,' clear:\n',
        ' clear:\n  if (!fe_pre_done) fe_add (FE_F_PREPARE, fe_pre_start);\n')
    text=text[:start]+body+text[end:]
    start=text.index('ecm_roots_state_t *\necm_rootsG_init ('); end=text.index('void \necm_rootsG_clear (')
    body=text[start:end]
    body=replace_once(body,'  params->size_fd = params->nr * (params->S + 1);',
        '  params->size_fd = params->nr * (params->S + 1);\n  fe_override_g (params, root_params, dF, blocks);')
    text=text[:start]+body+text[end:]; p.write_text(text)
    p=source/'stage2.c'; text=p.read_text()
    text=replace_once(text,'#include "ecm-impl.h"',hook)
    start=text.index('int\nstage2 ('); prefix,body=text[:start],text[start:]
    body=replace_once(body,'  /* check alloc. size of f */',
        '  uint64_t fe_stage_start = fe_tick();\n\n  /* check alloc. size of f */')
    body=replace_once(body,'  if (use_ntt)\n    {\n      mpzspm = mpzspm_init',
        '  fe_parameters (root_params, dF, k, modulus, use_ntt);\n\n  if (use_ntt)\n    {\n      mpzspm = mpzspm_init')
    old='  youpi = ecm_rootsF (f, F, root_params, dF, (curve*) X, modulus);'
    new='''  {
    uint64_t fe_start = fe_tick();
    fe.f_calls++;
    youpi = ecm_rootsF (f, F, root_params, dF, (curve*) X, modulus);
    fe_add (FE_ROOTS_F, fe_start);
    if (!youpi && fe_force_failure (f, modulus))
      youpi = fe.fault_injection == 1 ? ECM_FACTOR_FOUND_STEP2 : ECM_ERROR;
    if (!youpi) fe_trace_roots ('F', F, dF);
  }'''
    body=replace_once(body,old,new)
    old='''  rootsG_state = ecm_rootsG_init (f, (curve *) X, root_params, dF, k, 
                                  modulus);'''
    new='''  {
    uint64_t fe_start = fe_tick();
    fe.g_init_calls++;
    rootsG_state = ecm_rootsG_init (f, (curve *) X, root_params, dF, k,
                                    modulus);
    fe_add (FE_G_INIT, fe_start);
  }'''
    body=replace_once(body,old,new)
    old='''      youpi = ecm_rootsG (f, G, dF, (ecm_roots_state_t *) rootsG_state, 
                          modulus);'''
    new='''      {
        uint64_t fe_start = fe_tick();
        fe.g_emit_calls++;
        youpi = ecm_rootsG (f, G, dF, (ecm_roots_state_t *) rootsG_state,
                            modulus);
        fe_add (FE_G_EMIT, fe_start);
        if (!youpi && fe_force_failure (f, modulus))
          youpi = fe.fault_injection == 1 ? ECM_FACTOR_FOUND_STEP2 : ECM_ERROR;
        if (!youpi) fe_trace_roots ('G', G, dF);
      }'''
    body=replace_once(body,old,new)
    # The upstream G path cannot error; our explicit error injection needs its
    # own cleanup branch before the unchanged upstream assertion/coercion.
    body=replace_once(body,'      ASSERT(youpi != ECM_ERROR); /* xxx_rootsG cannot fail */',
        '      if (fe.fault_triggered && youpi == ECM_ERROR) goto clear_fd;\n      ASSERT(youpi != ECM_ERROR); /* xxx_rootsG cannot fail */')
    old='  ecm_rootsG_clear ((ecm_roots_state_t *) rootsG_state, modulus);'
    new='''  {
    uint64_t fe_start = fe_tick();
    fe.g_clear_calls++;
    ecm_rootsG_clear ((ecm_roots_state_t *) rootsG_state, modulus);
    fe_add (FE_G_CLEAR, fe_start);
  }'''
    body=replace_once(body,old,new)
    body=replace_once(body,'  return youpi;','  fe_add (FE_STAGE2, fe_stage_start);\n  return youpi;')
    p.write_text(prefix+body)


def build(args):
    require(not args.build_root.exists(),'build root already exists')
    originals=source_check(args.source_dir,args.archive)
    helpers=Path(__file__).resolve().parent
    args.build_root.mkdir(parents=True)
    pristine=args.build_root/'pristine'; patched=args.build_root/'patched'
    shutil.copytree(args.source_dir,pristine)
    env=dict(os.environ)
    if args.automake_bin:
        env['PATH']=str(args.automake_bin)+os.pathsep+env['PATH']
    # Isolated Automake otherwise misses Homebrew's Libtool macros.
    if args.aclocal_path: env['ACLOCAL_PATH']=str(args.aclocal_path)
    env['LIBTOOLIZE']=args.libtoolize
    commands=[]
    def run(command,cwd,name):
        commands.append(dict(command=list(map(str,command)),directory=cwd.name))
        with (args.build_root/name).open('w') as output:
            subprocess.run(list(map(str,command)),cwd=cwd,env=env,stdout=output,
                           stderr=subprocess.STDOUT,check=True)
    run(['autoreconf','-fi'],pristine,'autoreconf.log')
    run(['./configure',*CONFIGURE,'--with-gmp='+str(args.gmp_prefix),
         'CC='+args.cc,'CFLAGS=-O2 -g'],pristine,'configure.log')
    run(['make','-j'+str(args.jobs),'libecm.la'],pristine,'pristine-build.log')
    shutil.copytree(pristine,patched)
    shutil.copyfile(helpers/HELPERS[0],patched/HELPERS[0])
    patch(patched)
    # Force both changed objects and their archive to rebuild even on a
    # filesystem with coarse timestamps. No timestamp ordering is trusted.
    for stem in ('libecm_la-ecm2', 'libecm_la-stage2'):
        for relative in (stem+'.lo', stem+'.o', '.libs/'+stem+'.o'):
            (patched/relative).unlink(missing_ok=True)
    (patched/'libecm.la').unlink()
    run(['make','-j'+str(args.jobs),'libecm.la'],patched,'patched-build.log')
    for name,source,flags in [('untouched',pristine,['-DFE_PRISTINE=1']),('research',patched,[])]:
        run([args.cc,'-std=c11','-O2','-g',*flags,'-I'+str(source),'-I'+str(helpers),
             '-I'+str(args.gmp_prefix/'include'),helpers/HELPERS[1],
             source/'.libs/libecm.a','-L'+str(args.gmp_prefix/'lib'),'-lgmp','-lm','-pthread',
             '-o',args.build_root/('factoring_ecm_native_'+name)],args.build_root,name+'-driver.log')
    data=dict(schema='factoring_ecm_native_build_v1',source_commit=COMMIT,
              source_archive_sha256=ARCHIVE_SHA,source_sha256=originals,
              helper_sha256={p:sha(helpers/p) for p in HELPERS},
              patched_sha256={p:sha(patched/p) for p in ('stage2.c','ecm2.c',HELPERS[0])},
              binary_sha256={p.name:sha(p) for p in args.build_root.glob('factoring_ecm_native_*') if p.is_file()},
              compiler=subprocess.check_output([args.cc,'--version'],text=True).strip(),
              platform=platform.platform(),
              build_tool_versions={tool:subprocess.check_output([tool,'--version'],env=env,text=True).splitlines()[0]
                                   for tool in ('autoconf','automake',args.libtoolize)},
              generated_sha256={name:{p:sha(directory/p) for p in ('config.h','ecm.h','Makefile','libtool')}
                                for name,directory in (('pristine',pristine),('patched',patched))},
              gmp_library_sha256={p.name:sha(p) for p in (args.gmp_prefix/'lib').glob('libgmp*') if p.is_file()},
              gmp_header_sha256=sha(args.gmp_prefix/'include/gmp.h'),
              commands=commands,
              timing_boundary='ecm_init/setup/search/check/cleanup/retry plus returned-gcd decimal conversion and mpz cleanup; parsed-input and returned-string lifetime/printing excluded',
              fallback_boundary='baseline arithmetic and original schedule in the patched library; primary comparison baseline is the separate pristine library',
              scope='build only; no ECM call or benchmark executed')
    (args.build_root/'build-manifest.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    return data


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source-dir',required=True,type=Path)
    p.add_argument('--archive',required=True,type=Path)
    p.add_argument('--build-root',required=True,type=Path)
    p.add_argument('--gmp-prefix',required=True,type=Path)
    p.add_argument('--automake-bin',type=Path)
    p.add_argument('--aclocal-path',type=Path)
    p.add_argument('--libtoolize',default='glibtoolize' if os.uname().sysname=='Darwin' else 'libtoolize')
    p.add_argument('--cc',default='clang'); p.add_argument('--jobs',default=4,type=int)
    args=p.parse_args(); require(args.jobs>0,'invalid build jobs')
    data=build(args)
    print(json.dumps({k:data[k] for k in ('schema','source_commit','binary_sha256','scope')},sort_keys=True))
