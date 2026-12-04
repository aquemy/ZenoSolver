# Frozen sparse-baby and unit-mask results

The stronger modulo-three unit mask reduces the search lists. Shared sparse
babies reduce the matched generic kernel's complete time by 21.66%, but this
kernel remains 7.06 times slower than the existing geometric implementation.
Representing the same mask by split progressions gives a smaller improvement:
9.18% less time on the complete certification workload, concentrated in prime
exclusions, and 1.50% less time on the fixed composites. The generic sparse
implementation is not a practical improvement on the existing solver in this
experiment.

## 1. Fixed experiment and independent audit

The [protocol](factoring-sparse-protocol.md) was committed as
`93567ea4beb639fc3adaa7ba4e38eb6ec8fce4a4`. Methods and correctness controls
were committed as `a88a73200e4b3b72b5560a5a47b3b5586a8d017d` before the
single timing run. The fresh cohort contains 16 integers of 25 to 39 bits,
with close balanced, separated balanced, prime and unbalanced cases at each
of four exponents. It is disjoint from the earlier timing cohorts. Algorithms
receive N alone. The four research methods receive all 16 inputs, and the
three elementary references receive the predetermined 12 composites.

Five repetitions rotate method order while retaining cohort order. All 500
queries completed within the five-second combined search and verification
deadline. There were no failures, discarded repetitions, replacement runs, or
width fallbacks. The independent audit checked the manifest, literal trial
labels, raw ordering, full-workload totals and medians. It regenerated all 100
distinct outcomes with matching result hashes and diagnostics. Its record
matches the separately saved audit byte for byte. This checks consistency and
reproducibility; it does not independently measure the original clock.

The run used Python 3.15.2 on macOS 15.7.1, ARM64. Times include small-prime
checks, geometry, all mask and layout construction, separation checks,
polynomial arithmetic, recovery, fallback if needed, and final verification.
Positive answers receive the same proper-factor multiplication check. Negative
answers require complete independently reconstructed exclusions. Imports,
input generation, oracle labels, fingerprints, diagnostics and serialization
are outside the clock. The references use the frozen elementary trial, bounded
Fermat, and bounded rho implementations, not modern large-input software.

Evidence:

- [Raw records](checks/factoring_sparse_timings.raw.jsonl), SHA-256
  `1bb9e272aadb073adb1abfc0ba7a17d2040ab9cf23ccb9e30666b31e481582eb`.
- [Summary](checks/factoring_sparse_timings.json), SHA-256
  `94ead007f66f9c5788818b46deadbada893c98553fe90fe91f70c0222b37c196`.
- [Independent audit](checks/factoring_sparse_timing_audit_results.json), SHA-256
  `594dedd4b48dc8b4a5ecb9eaba0b9d6142b3b0612f5b5155c8e786c1dd6c950f`.
  Its regenerated-outcome digest is
  `2b92bc6e1ca499ecb0d99e4497c76ed84f1faf4efc2a2a7e3e4db86eae42581d`.

## 2. Complete-workload times

Each total is the median of five complete workload sums, in milliseconds.
Search and verification medians are computed separately and need not add to
the total median. Ranges are the minimum and maximum repetition totals, not
confidence intervals.

| Method | Search | Verification | Total | Total range |
|---|---:|---:|---:|---:|
| original global dyadic width | 21.2494 | 6.5994 | 27.9359 | 27.2943–28.2008 |
| generic kernel, dense babies | 187.1935 | 64.3786 | 251.5721 | 249.9263–252.6399 |
| generic kernel, sparse unit mask | 145.7895 | 51.5929 | 197.0933 | 194.5665–197.9969 |
| geometric kernel, split unit mask | 19.8461 | 5.5254 | 25.3715 | 25.1358–25.7996 |

Sparse/dense uses the same generic kernel and complete wrapper, isolating the
mask and layout policy within that implementation. Dense/sparse is 1.27641,
and sparse wins all five paired repetitions. Nevertheless, sparse/original is
7.05520, and sparse loses all five paired repetitions. Split is 7.76828 times
faster than sparse on this workload. Original/split is 1.10107, corresponding
to a 9.18% reduction in total time, and split wins all five paired repetitions.

The fixed composite workload gives:

| Method | Median total, ms | Five-repetition range, ms |
|---|---:|---:|
| original global dyadic width | 12.2690 | 11.9995–12.4314 |
| generic dense | 121.3412 | 119.4981–121.8645 |
| generic sparse | 92.2770 | 90.4375–92.6841 |
| geometric split | 12.0848 | 11.9335–12.3178 |
| odd trial division | 25.8713 | 25.4070–26.1997 |
| bounded Fermat, then trial | 12.8095 | 12.7450–13.0633 |
| bounded rho, then trial | 0.7935 | 0.7837–0.8289 |

Dense/sparse is 1.31497 on composites, with five paired wins. Original/split
is only 1.01524, with four paired wins out of five. Generic sparse takes
116.296 times the rho reference's total; even split takes 15.2305 times rho's
total. These results do not establish competitiveness with practical factoring
software.

## 3. Per-input results

Ratios use each input's median of five total times. A ratio above one favors
the method in the denominator. Exponent and family identify the exact frozen
N in the protocol.

| Exponent | Family | Dense / sparse | Original / sparse | Original / split |
|---:|---|---:|---:|---:|
| 10 | close balanced | 1.1587 | 0.3385 | 0.9697 |
| 10 | separated balanced | 1.1456 | 0.2990 | 0.9434 |
| 10 | prime | 1.2016 | 0.2294 | 0.9547 |
| 10 | unbalanced | 1.0929 | 0.3120 | 0.9879 |
| 13 | close balanced | 1.2253 | 0.2612 | 0.9476 |
| 13 | separated balanced | 1.1454 | 0.2470 | 0.9558 |
| 13 | prime | 1.2833 | 0.2027 | 1.0131 |
| 13 | unbalanced | 1.1772 | 0.2232 | 1.0015 |
| 16 | close balanced | 1.2110 | 0.1424 | 0.9619 |
| 16 | separated balanced | 1.2079 | 0.1385 | 0.9582 |
| 16 | prime | 1.2069 | 0.1508 | 1.0902 |
| 16 | unbalanced | 2.3062 | 0.3003 | 1.1344 |
| 19 | close balanced | 1.2170 | 0.0715 | 1.0406 |
| 19 | separated balanced | 1.2323 | 0.0721 | 1.0409 |
| 19 | prime | 1.2527 | 0.1334 | 1.2707 |
| 19 | unbalanced | 1.2444 | 0.0509 | 0.9809 |

Sparse beats generic dense on all 16 input medians and loses to the original
on all 16. Split wins seven input medians and loses nine. Its 0.15% advantage
on the exponent-13 unbalanced input wins only three individual repetitions;
that tiny difference should not be treated as a reliable input-level gain.
The exponent-16 prime and unbalanced inputs and exponent-19 close balanced
and prime inputs win all five split/original repetitions.

The prime-only workload median falls from 15.5537 to 13.2867 ms, a 14.58%
reduction. The largest prime, N=281330463893, falls from 9.1297 to 7.1848 ms.
Prime exclusions contribute most of the complete-workload saving. By contrast,
the composite-only advantage is small, and the grouped close-balanced and
separated-balanced workloads are slightly slower under split. The larger
certification gain should not be presented as a comparable improvement in
finding factors of composite inputs.

## 4. Exit mechanisms and attribution

The original and split methods have the same exit categories on the same
inputs: eight exact line collisions, three polynomial gcd recoveries, one
early order gcd, and four complete prime exclusions. No extra early order
recovery explains split's wins. The prime inputs cannot obtain an early proper
factor and complete their exclusion work; their smaller lists and arithmetic
counts provide evidence that filtering can pay within the existing geometric
implementation on this bounded cohort. A changed exponent step, row order and
list lengths remain part of the measured policy, so this is not a pure timing
isolation of the mask operation alone.

The only order-gcd input is N=322393248943, with recovered factor 1201.
The order of 2^4 modulo 1201 is 75, while that of 2^12 is 25. Split reduces
executed gcd calls from 76 to 26, including the initial base gcd. Yet its
per-input median rises from 0.9116 to 0.9294 ms after all mask and preparation
costs. This incidental order change does not produce the observed aggregate
improvement.

Generic dense has eight exact line exits, three polynomial gcd exits, one
separation gcd, and four prime exclusions. Generic sparse has eight exact line
exits, one polynomial gcd, one localized collision gcd, two separation gcds,
and four prime exclusions. The largest sparse/dense input advantage, 2.30619,
is on N=15789181091. Dense reaches its collision polynomial; sparse finds 941
during baby separation and executes no giant steps. The order of 2^4 modulo
941 is 235. Dense uses exponents 0 through 215, while sparse's 179 exponents
extend through 266 and include a pair separated by 235. Thus the derivative
separation detects a nonunit pair before the later search. For example, exponents 1 and 236 are both present and

    gcd(2^(4*235)-1, 15789181091) = 941.

This extra gain
comes from a changed exponent span and an earlier factor recovery, not only
from the smaller count of baby entries. The exact order and gcd checks here
are post-run explanations using recovered factors, not inputs to the searches.

## 5. Planned lists and executed costs

The following counts sum once over each of the 16 inputs, not over all five
repetitions. All methods prepare the same 242 physical panels, with 979349
original linear indices. The necessary unit masks retain 602496 indices, a
38.48% reduction. Of the 242 rows, 236 admit two residues modulo three and six
admit one; none admit all three.

| Policy | Nonempty search rows | Planned babies | Planned giants | Planned total |
|---|---:|---:|---:|---:|
| original / generic dense | 242 | 3028 | 3178 | 6206 |
| generic sparse | 242 | 2474 | 2631 | 5105 |
| geometric split | 446 | 2396 | 2700 | 5096 |

Sparse reduces planned entries by 17.74%, and split by 17.89%. Splitting raises
the row count, but the stronger mask makes the retained-level reduction large
enough to offset the extra row ceilings here. This differs from the earlier
weak discriminant-mask experiment. The cohorts differ, so that cross-run
observation is structural, not a matched timing comparison.

All 16 selected sparse layouts have thresholds `[3,t,t]`. They use exponent
zero plus the two nonzero residue classes modulo three below t. They are
actually sparse, rather than dense tables with a retuned length. Because the
shared set also covers the one-residue rows and contains exponent zero, it
represents 655406 in-range row indices, including extra indices beyond the
602496 necessary mask survivors. These are counts within rows, not counts
of distinct physical candidate factors across overlapping panels. The
selector is a finite deterministic policy, not a claimed global optimizer.

Search execution differs from the planned lists because factors can be found
early. The recorded search counters are:

| Policy | Executed giants | Polynomial products | Coefficient visits | GCDs | Modular powers |
|---|---:|---:|---:|---:|---:|
| original | 2629 | 1133 | 28031 | 3390 | 274 |
| generic dense | 2629 | 36268 | 637012 | 779 | 3488 |
| generic sparse | 1993 | 28012 | 479716 | 670 | 2902 |
| geometric split | 2229 | 960 | 23104 | 2618 | 454 |

The generic kernel builds the baby subproduct tree and evaluates its derivative
before looking for exact line collisions. It pays polynomial costs even on
the eight balanced composites where the original and split methods recover
a factor before constructing a collision polynomial. Sparse reduces that
cost relative to dense but still performs many more products and coefficient
visits than the geometric kernel. Counts of polynomial products are not
uniform operation costs: their degrees and coefficient sizes differ. The
full timings, not any one counter, determine the comparison.

Sparse also pays for 72 candidate layouts, 1604 candidate-row visits and 3687
exponent scan steps. Both mask policies perform 144 modular pair trials, 726
residue-mask trials and 1452 modular line tests. Split additionally visits
726 candidate subrow residues, admits 478 and materializes 446 nonempty rows.
The 32 admitted but empty residues remain charged. These counters describe
search only. Timing totals also include independent verification; sparse's
51.5929 ms verification median is itself much larger than the original's
6.5994 ms.

## 6. What remains useful and the next bounded target

The [sparse-baby proof](factoring-sparse-babies.md) gives a valid explicit
representation, independently checkable coverage and a list-count improvement.
The generic implementation also establishes sound arithmetic for arbitrary
explicit baby sets over a composite modulus. Those are correctness and
representation results. This experiment supplies no new factoring exponent,
no novelty claim for the known ingredients, and no practical improvement for
the generic sparse route over the existing implementation.

The concrete remaining implementation question is narrower: can the structured
baby set be processed with the existing geometric arithmetic, while keeping
complete coverage, separation and recovery checks? In the layouts observed
here, write beta=2^4 modulo N. The points are 1 and two geometric sequences
beta^(3j+1), beta^(3j+2). For a collision polynomial G, they can be evaluated
by scaling its coefficients to form G(beta*z) and G(beta^2*z), evaluating
both at (beta^3)^j, and separately evaluating G(1). The scaling, two evaluation
calls, additional points and full preparation must all be charged.

That identity alone is not a faster complete algorithm. It still needs a
cheap sound separation certificate, exact row and padding handling, complete
fallback, and an independent negative checker. A conservative prefix order
check could supply separation, but its stronger requirement and every failed
probe must be counted. It may also change early factor recoveries. These are
proof and implementation obligations for a future test, not measured gains.

There is an analytical gate before implementing that proposal. In the current
Bluestein routine, a degree-G polynomial evaluated at t dense points has
convolution output length 2G+t. Two separate coset calls of length t/3 each
have total output length 4G+2t/3, before coefficient scaling and evaluation at
1. For the same polynomial and block length, the latter is smaller only when
t>6G. Near the proposed list optimum t^2 approximately equals 3S/2 and G is
approximately S/t, so this condition fails. This is a warning about a concrete
convolution-size proxy, not a lower bound on all structured evaluators or on
wall-clock time.

The next positive target should therefore be a shared evaluation construction
that avoids duplicating the degree-G contribution, or a different cheap
representation with a proved complete arithmetic saving. Two separate coset
calls alone do not meet that gate. Any implementation should include a dense
control at the same t as well as the existing original and split controls,
separate exact-line exits from full prime exclusions, and freeze a fresh cohort
before timing. The current evidence supports avoiding the generic remainder
machinery in this small-input path. It does not support tuning thresholds on
these 16 inputs, replacing the saved run, or treating the modest split gain
as evidence for a new asymptotic factoring algorithm.
