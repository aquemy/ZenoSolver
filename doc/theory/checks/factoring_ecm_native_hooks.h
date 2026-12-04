#ifndef FACTORING_ECM_NATIVE_HOOKS_H
#define FACTORING_ECM_NATIVE_HOOKS_H
/* Research-only hooks. Included after ecm-impl.h in copied upstream sources.
   No timers run unless profiling is explicitly enabled. One curve per process. */
#include <stdint.h>
#include <time.h>
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
enum { FE_STAGE2, FE_ROOTS_F, FE_F_PREPARE, FE_G_INIT, FE_G_EMIT,
       FE_G_CLEAR, FE_PHASES };
typedef struct {
  int profiling, candidate, attempt, override_applied, fallback_count;
  int fault_injection, fault_triggered;
  FILE *trace;
  uint64_t ns[FE_PHASES];
  unsigned long stage2_calls, f_calls, g_init_calls, g_emit_calls, g_clear_calls;
  unsigned long f_roots, g_roots, f_fd_points, g_fd_points;
  unsigned long f_sieve_before, f_sieve_after, g_nr_before, g_nr_after;
  unsigned long d1, d2, degree, blocks;
  long i0;
  int S, representation, actual_ntt;
} fe_state;
extern fe_state fe;
static uint64_t fe_now(void) {
  struct timespec t;
  if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) abort();
  return (uint64_t)t.tv_sec*UINT64_C(1000000000)+(uint64_t)t.tv_nsec;
}
static uint64_t fe_cpu_now(void) {
  struct timespec t;
  if (clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t) != 0) abort();
  return (uint64_t)t.tv_sec*UINT64_C(1000000000)+(uint64_t)t.tv_nsec;
}
static uint64_t fe_tick(void) { return fe.profiling ? fe_now() : 0; }
static void fe_add(unsigned phase, uint64_t start) {
  if (fe.profiling) fe.ns[phase] += fe_now()-start;
}
/* The remaining helpers need upstream internal types, unavailable to driver. */
#ifdef FACTORING_ECM_NATIVE_INTERNAL
static void fe_parameters(root_params_t *p, unsigned long d, unsigned long k,
                          mpmod_t modulus, int ntt) {
  fe.stage2_calls++;
  fe.d1=p->d1; fe.d2=p->d2; fe.degree=d; fe.blocks=k;
  if (!mpz_fits_slong_p(p->i0)) abort();
  fe.i0=mpz_get_si(p->i0); fe.S=p->S;
  fe.representation=modulus->repr; fe.actual_ntt=ntt;
  if (fe.trace) gmp_fprintf(fe.trace,
    "PARAM %d %lu %lu %lu %lu %Zd %d %d %d\n", fe.attempt,
    p->d1,p->d2,d,k,p->i0,p->S,modulus->repr,ntt);
}
static int fe_cell_a(root_params_t *p, unsigned long d) {
  return p->d1==3150 && p->d2==11 && d==360 && fe.blocks==2 &&
         p->S==1 && mpz_cmp_si(p->i0,-7)==0 && fe.actual_ntt==0;
}
static int fe_cell_b(root_params_t *p, unsigned long d, unsigned long k) {
  return p->d1==39270 && p->d2==13 && d==4096 && k==6 &&
         p->S==-6 && mpz_cmp_si(p->i0,13)==0 && fe.actual_ntt==1;
}
static void fe_override_f(progression_params_t *p, root_params_t *r,
                          unsigned long d) {
  fe.f_sieve_before=p->dsieve;
  if (fe.candidate && fe_cell_a(r,d)) {
    if (p->dsieve!=30 || p->nr!=4 || p->S!=1) abort();
    p->dsieve=210; p->nr=24; p->size_fd=p->nr*(p->S+1);
    fe.override_applied++;
  }
  fe.f_sieve_after=p->dsieve;
  if (p->size_fd>fe.f_fd_points) fe.f_fd_points=p->size_fd;
}
static void fe_override_g(progression_params_t *p, root_params_t *r,
                          unsigned long d, unsigned long k) {
  fe.g_nr_before=p->nr;
  if (fe.candidate && fe_cell_b(r,d,k)) {
    if (p->nr!=12 && p->nr!=24) abort();
    if (p->nr!=12) fe.override_applied++;
    p->nr=12;
  }
  p->size_fd=p->nr*(p->S+1);
  fe.g_nr_after=p->nr;
  if (p->size_fd>fe.g_fd_points) fe.g_fd_points=p->size_fd;
}
static void fe_trace_roots(char kind, listz_t values, unsigned long length) {
  unsigned long j, *count = kind=='F' ? &fe.f_roots : &fe.g_roots;
  if (fe.trace) for(j=0;j<length;j++)
    gmp_fprintf(fe.trace,"%c %d %lu %Zd\n",kind,fe.attempt,*count+j,values[j]);
  *count += length;
}
static int fe_force_failure(mpz_t f, mpmod_t modulus) {
  if (fe.fault_injection && fe.candidate && fe.override_applied && !fe.fault_triggered) {
    fe.fault_triggered=1;
    if (fe.fault_injection==1) mpz_set(f,modulus->orig_modulus);
    else mpz_set_si(f,-1);
    return 1;
  }
  return 0;
}
#endif
#endif
