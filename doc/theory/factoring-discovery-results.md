# Factor-discovery results and remaining gap

The bounded geometric early probe does not improve the complete workload. The
existing split solver remains the fastest of the two geometric research methods,
but native FLINT wins every input median. The useful positive result is a
constructive joint-selection theorem with explicit limits, rather than a new
competitive factorer.

## Frozen comparison

The [protocol](factoring-discovery-protocol.md) and 48-input random-semiprime
manifest were committed as `7de4e75` before search. Methods were committed as
`60156a5` before timing. The raw evidence contains all 1200 planned queries:
five methods, 48 inputs, five repetitions. All queries completed with a proper
factor accepted by the identical strict multiplication checker. No timing was
repeated or replaced. The pre-measurement clarification of the native API
cycle cap and deferred SIGALRM delivery is recorded in the protocol. There
were no changes to fixed methods, inputs, budgets or endpoints after timing.

Products span 31–48 bits. Each of three target sizes has eight independently
sampled balanced and eight unbalanced semiprimes. Factor labels are used only
for corpus validation, never supplied to a solver. These are small integers,
not cryptographic-size evidence.

| Method | Median full 48-input workload (ms) | Range of five workload totals (ms) |
| --- | ---: | ---: |
| Existing split solver | 69.959452 | 69.293–74.739 |
| Geometric probe 16 + split | 71.311043 | 70.877–75.545 |
| Ordinary Fermat 16 + split | 68.369292 | 66.971–70.978 |
| Elementary Python rho | 17.077913 | 16.939–18.180 |
| Native FLINT Pollard-Brent | 0.680460 | 0.666–0.738 |

The primary endpoint is the median of five summed workload totals. It is not
a sum of per-input medians. These local differences are descriptive; five
repetitions on one machine do not establish a general speedup.

The geometric probe is 1.01932 times the original cost, or 1.93% slower. It
finds 3 of 48 factors early and falls back on 45. On those 45 misses it costs 6.49%
more than the original. Ordinary Fermat finds 2 early and falls back on 46. Its
full workload is 2.27% faster, while its miss subset costs 0.324% more. It captures
two of the three geometric successes much more cheaply. The sole additional
geometric success is N=578776542899; its ordinary Fermat solution is at step 44,
outside the fixed 16-step budget. That geometric success still takes 4.67 times
the native baseline time. No budget was enlarged after seeing it.

Per-input median wins are 3/48 for the geometric probe over original, 18/48 for
ordinary Fermat over original, and 1/48 for the geometric probe over ordinary
Fermat. Native FLINT beats all three on all 48 input medians, and beats the
original on all 240 paired repetitions. Original/native is 102.812 times overall;
original/elementary-Python-rho is 4.096 times.

## Size and balance

| Target bits / family | Split (ms) | Geometric probe (ms) | Fermat probe (ms) | Python rho (ms) | Native Brent (ms) |
| --- | ---: | ---: | ---: | ---: | ---: |
| 32 / balanced | 7.162668 | 6.150457 | 5.491459 | 0.447084 | 0.071957 |
| 32 / unbalanced | 6.120585 | 6.942543 | 6.111250 | 0.053793 | 0.028167 |
| 40 / balanced | 10.627040 | 10.010459 | 10.733584 | 1.761292 | 0.107583 |
| 40 / unbalanced | 12.539625 | 13.205956 | 12.586998 | 0.085498 | 0.029709 |
| 48 / balanced | 22.678793 | 23.503667 | 22.949750 | 14.611709 | 0.406625 |
| 48 / unbalanced | 10.463126 | 11.555961 | 10.652247 | 0.129875 | 0.035126 |

The 48-bit balanced stratum narrows the split/Python-rho ratio to about 1.55,
but split/native remains about 55.8. This is not an observed crossover.
Unbalanced inputs are especially unfavorable because the current solver
prepares the global geometry before finding a small factor.

## What the profile says

A separate pass profiles the unchanged split method. All 48 complete result
fingerprints, exit reasons and work counters match untouched runs. Every
nanosecond is assigned to a phase or measured bookkeeping. The source-pinned
AST instrumentation preserves operations, with restoration checked after errors.

| Phase | Instrumented workload (ms) | Share of instrumented wall time |
| --- | ---: | ---: |
| geometry | 44.485547 | 45.12% |
| power table | 21.177487 | 21.48% |
| giant traversal | 8.549711 | 8.67% |
| order checks | 5.362312 | 5.44% |
| polynomial | 4.271709 | 4.33% |
| orchestration | 4.008243 | 4.07% |
| masks | 2.457043 | 2.49% |
| final verification | 0.100832 | 0.10% |
| exact recovery | 0.029171 | 0.03% |
| fallback | 0.000000 | 0.00% |
| Measured bookkeeping | 8.150443 | 8.27% |

The profiled workload takes 98.592498 ms, versus 69.959452 ms for the primary
unmodified workload median. Instrumentation warms caches through an unmeasured
comparison run, and wrapper dispatch remains inside phases. These percentages
are diagnostic, not overhead-free measurements or valid Amdahl speedup bounds.

Geometry and power/table preparation are the largest attributed costs. Only
one of 48 runs reaches polynomial GCD recovery:23 stop at exact line matching
and 24 at an order GCD. There is no width fallback on this cohort. Optimizing
only the collision polynomial would miss most complete factor discoveries.
Final multiplication checking is tiny in the primary measurements as well,
so dropping verification would not address the practical gap.

## Constructive result and limits

The [joint-selection proof](factoring-joint-selection.md) gives a finite global
optimizer of residue-image cardinality times real triangle width. With the
existing reduced basis and cached widths, it needs at most five additional
width tests per panel. A related exact-count policy switches only to a
singleton-image direction with fewer retained levels. At a fixed shared baby
length, retained levels, groups and giant count cannot increase. All rows
keep step 12 and the existing geometric evaluator.

Two qualifications are proved. Recomputing ceil(sqrt(S)) can turn a 9-element
list estimate into 10 despite fewer levels, so the old baby budget must remain
an option. Also, on actual dyadic panels [4, 7], forced singleton alignment has
width inflation at least 3N/616 for N=900t^2+30t+1. No uniform fixed-factor
alignment guarantee is possible. The finite selector must keep the incumbent.

The proof is informal, independently reviewed and checked by 640 independent
width-oracle cases, 384 panels and 24, 576 budget inequalities. It has not been
integrated into a complete solver or timed. Closely related reduced-vector
selection and image alignment appear in [Stanica’s preprint](https://arxiv.org/html/2611.06580v1);
no priority or new exponent is claimed.

## Next decision

Park the geometric early probe: its complete measured cost does not justify
promotion. Keep the original split implementation as the research comparator.
The [coordinate-screen proof](factoring-coordinate-screen.md) now supplies a
specific preparation shortcut. For a panel [L,R], the integer inequality
N(R-L)>2LR(L+R) certifies the exact coordinate direction. Across the original
dyadic partition, all but at most two nonsingleton panels pass such a screen.
Only those terminal exceptions need Gauss reduction. This is an informal
proof with 1,935 panel controls and selected inputs through 129 bits. No full
solver uses the screen yet and no speedup has been measured. An integration
can preserve normals and layer rows, then must be tested on a fresh cohort
against native arithmetic. The weighted-width variant leaves at most three
exceptions, but does not certify minimum rounded retained count.

The joint selector is worthwhile only if its extra acquisition costs less
than the arithmetic it removes. Neither smaller lists nor a faster Python
microkernel by itself establishes a competitive factoring algorithm. A native
port would test implementation overhead, but would still need to beat the
native reference on complete searches. The broader novelty and competitiveness
goals remain open.

## Reproduction and evidence

- [Frozen manifest](checks/factoring_discovery_manifest.json) and [driver](checks/factoring_discovery_comparison.py).
- [Complete timing summary](checks/factoring_discovery_timings.json) and [append-only raw records](checks/factoring_discovery_timings.raw.jsonl).
- [Phase records](checks/factoring_discovery_profile_results.json).
- [Independent audit](checks/factoring_discovery_audit.py) and [192-query replay output](checks/factoring_discovery_audit_results.json).
- [Native-inclusive 240-query replay](checks/factoring_discovery_native_audit_results.json). The original native binary and dependency hashes match locally. CI can replay the same FLINT 3.3.1 API and fixed seeds on a different platform build, reported explicitly.
- [Early-probe controls](checks/factoring_early_recovery_results.json), [profiler controls](checks/factoring_discovery_profile_controls_results.json), and [native controls](checks/factoring_native_controls_results.json).

FLINT 3.3.1 is loaded from the isolated python-flint 0.8.0 wheel via ctypes.
All methods use the same recorded Python interpreter. Library loading is
excluded; per-query state allocation, seeding, marshaling, cleanup and result
verification are included. The native budget is 8 tries with max_iters=2^20,
seeds 1234567 and 89101112. This returns one factor, with unresolved outcomes
allowed and no hidden trial fallback. The [pinned source](https://github.com/flintlib/flint/blob/v3.3.1/src/ulong_extras/factor_pollard_brent.c)
defines the cycle-cap semantics. The adapter is limited to 64-bit unsigned
integers. Neither full prime factorization nor large-input NFS is being compared.
