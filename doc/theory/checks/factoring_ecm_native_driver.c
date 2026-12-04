/* Exact one-curve public-API harness for a pinned research build of GMP-ECM.
   Input parsing/trace-file opening is outside the whole-call clock. Parameters,
   allocations, factor checking, cleanup, and any incumbent retry are inside.
   The returned gcd is converted once to decimal and its mpz limbs are cleared
   inside the clock. Printing/freeing that returned string is caller lifetime. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <sys/resource.h>
#include <gmp.h>
#include "ecm.h"
#include "factoring_ecm_native_hooks.h"
fe_state fe;
static long number(const char *s) {
  char *end; long x;
  errno=0; x=strtol(s,&end,10);
  if(errno || !*s || *end) { fprintf(stderr,"invalid integer\n"); exit(2); }
  return x;
}
static int attempt(mpz_t answer, const mpz_t input, unsigned long B1,
                   const mpz_t B2, unsigned long sigma, int S,
                   unsigned long k, int ntt, int repr) {
  mpz_t n; ecm_params p; int result;
  mpz_init_set(n,input);
  ecm_init(p);
  p->param=ECM_PARAM_SUYAMA; mpz_set_ui(p->sigma,sigma);
  mpz_set(p->B2,B2); p->S=S; p->k=k; p->use_ntt=ntt; p->repr=repr;
  p->verbose=0; p->maxmem=0;
  result=ecm_factor(answer,n,(double)B1,p);
  ecm_clear(p); mpz_clear(n);
  return result;
}
static int proper(const mpz_t f,const mpz_t n) {
  return mpz_cmp_ui(f,1)>0 && mpz_cmp(f,n)<0 && mpz_divisible_p(n,f);
}
int main(int argc,char **argv) {
  char *answer_text; void (*release_string)(void *, size_t);
  mpz_t input,B2,answer; long B1,sigma,S,k,ntt,repr,policy,mode,fault;
  fe_state first_state;
  int first,ret,valid; uint64_t start=0,elapsed=0,cpu_start=0,cpu_elapsed=0; struct rusage usage;
  unsigned long long rss=0; unsigned j;
  const char *phase_names[]={"stage2","roots_f","roots_f_prepare","roots_g_init","roots_g_emit","roots_g_clear"};
  if(argc!=13) {
    fprintf(stderr,"usage: driver N B1 B2 sigma S k NTT repr policy timing_mode trace_path fault\n");
    return 2;
  }
  mpz_init(input); mpz_init(B2);
  if(mpz_set_str(input,argv[1],10) || mpz_cmp_ui(input,2)<0 ||
     mpz_set_str(B2,argv[3],10) || mpz_sgn(B2)<0) return 2;
  B1=number(argv[2]); sigma=number(argv[4]); S=number(argv[5]); k=number(argv[6]);
  ntt=number(argv[7]); repr=number(argv[8]); policy=number(argv[9]);
  mode=number(argv[10]); fault=number(argv[12]);
  if(B1<2 || sigma<6 || k<1 || S<INT_MIN || S>INT_MAX || repr<INT_MIN || repr>INT_MAX ||
     (ntt!=0 && ntt!=1) || (policy!=0 && policy!=1) || mode<0 || mode>2 ||
     fault<0 || fault>2 || (fault && (mode || !policy))) return 2;
#ifdef FE_PRISTINE
  if(policy || mode==2 || fault) return 2;
#endif
  if(policy && !((B1==11000 && mpz_cmp_ui(B2,1900000)==0 && S==1 && k==2 && !ntt) ||
                 (B1==1000000 && mpz_cmp_ui(B2,1000000000)==0 && S==-6 && k==6 && ntt))) return 2;
  memset(&fe,0,sizeof fe); fe.candidate=(int)policy; fe.profiling=mode==2;
  fe.attempt=1; fe.fault_injection=(int)fault;
  if(strcmp(argv[11],"-")) {
    if(mode) return 2; /* never mix root dumping with timing */
    fe.trace=fopen(argv[11],"wx"); if(!fe.trace) return 2;
  }
  if(mode) { start=fe_now(); cpu_start=fe_cpu_now(); }
  mpz_init(answer);
  ret=attempt(answer,input,(unsigned long)B1,B2,(unsigned long)sigma,(int)S,
              (unsigned long)k,(int)ntt,(int)repr);
  first=ret; valid=proper(answer,input); first_state=fe;
  /* Preserve unchanged coverage if a modified chain encounters whole N/error.
     Retrying also repeats stage one and parameter initialization, all charged. */
  if(policy && fe.override_applied && (ret<0 || (ret>0 && !valid))) {
    fe.fallback_count++; fe.candidate=0; fe.attempt=2;
    mpz_set_ui(answer,0);
    ret=attempt(answer,input,(unsigned long)B1,B2,(unsigned long)sigma,(int)S,
                (unsigned long)k,(int)ntt,(int)repr);
    valid=proper(answer,input);
  }
  answer_text=mpz_get_str(NULL,10,answer);
  if(!answer_text) abort();
  mpz_clear(answer);
  if(mode) { cpu_elapsed=fe_cpu_now()-cpu_start; elapsed=fe_now()-start; }
  if(fe.trace && fclose(fe.trace)) return 3;
  if(mode && getrusage(RUSAGE_SELF,&usage)==0) {
#ifdef __APPLE__
    rss=(unsigned long long)usage.ru_maxrss;
#else
    rss=1024ULL*(unsigned long long)usage.ru_maxrss;
#endif
  }
  gmp_printf("{\"n\":\"%Zd\",\"status\":%d,\"first_status\":%d,\"factor\":",input,ret,first);
  if(valid) printf("\"%s\"",answer_text); else printf("null");
  printf(",\"returned_gcd\":\"%s\",\"ecm_version\":\"%s\",\"gmp_version\":\"%s\",",answer_text,ecm_version(),gmp_version);
  printf("\"whole_call_ns\":"); if(mode) printf("%llu",(unsigned long long)elapsed); else printf("null");
  printf(",\"whole_call_cpu_ns\":"); if(mode) printf("%llu",(unsigned long long)cpu_elapsed); else printf("null");
  printf(",\"peak_rss_bytes\":"); if(mode) printf("%llu",rss); else printf("null");
  printf(",\"phase_ns\":{");
  for(j=0;j<FE_PHASES;j++) { if(j)printf(","); printf("\"%s\":",phase_names[j]);
    if(mode==2)printf("%llu",(unsigned long long)fe.ns[j]); else printf("null"); }
  printf("},\"calls\":{\"stage2\":%lu,\"roots_f\":%lu,\"roots_g_init\":%lu,\"roots_g_emit\":%lu,\"roots_g_clear\":%lu}",fe.stage2_calls,fe.f_calls,fe.g_init_calls,fe.g_emit_calls,fe.g_clear_calls);
  printf(",\"roots\":{\"f\":%lu,\"g\":%lu},\"fd_points\":{\"f\":%lu,\"g\":%lu}",fe.f_roots,fe.g_roots,fe.f_fd_points,fe.g_fd_points);
  printf(",\"schedule\":{\"f_before\":%lu,\"f_after\":%lu,\"g_before\":%lu,\"g_after\":%lu}",first_state.f_sieve_before,first_state.f_sieve_after,first_state.g_nr_before,first_state.g_nr_after);
  printf(",\"parameters\":{\"d1\":%lu,\"d2\":%lu,\"d\":%lu,\"k\":%lu,\"i0\":%ld,\"S\":%d,\"repr\":%d,\"ntt\":%d}",fe.d1,fe.d2,fe.degree,fe.blocks,fe.i0,fe.S,fe.representation,fe.actual_ntt);
  printf(",\"override_applied\":%d,\"fallbacks\":%d,\"fault_triggered\":%d}\n",fe.override_applied,fe.fallback_count,fe.fault_triggered);
  mp_get_memory_functions(NULL,NULL,&release_string);
  release_string(answer_text,strlen(answer_text)+1);
  mpz_clear(B2);mpz_clear(input);
  return ret<0 ? 1 : 0;
}
