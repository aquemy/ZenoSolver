# Inexpensive curves and progressive batching: results

This follow-up makes curve generation cheaper and narrows the structural reason
that it still loses. It also tests earlier exits in shared arithmetic. Neither
new complete policy beats the existing global dyadic research baseline in
aggregate. A new four-point theorem limits genuinely quadratic range covers,
independently of the chosen multiplier. No new competitive factoring algorithm,
bit-complexity lower bound, or literature priority is claimed.

## What was frozen and measured

[Protocol](factoring-inexpensive-protocol.md) commit `8da1108` fixes sixteen fresh
24- to 39-bit inputs, six complete research policies, three unchanged references,
five repetitions, cyclic method order, and a five-second checked-query deadline.
Method commit `c64dd94` precedes timing. The cohort is disjoint from the five
previous complete-search cohorts. All algorithms receive N alone.

All 660 queries completed and verified. There were no timeouts, failed queries,
reruns, or protocol deviations. No measured policy changed after timing.
Preparation, failed screens, modular arithmetic, polynomial work, recovery,
fallback and final checking are included. Imports, input construction and labels,
fingerprints, diagnostic extraction and serialization are excluded.

The table reports medians of five complete workload totals. References run on
the twelve predetermined composites; research methods also check complete
negative results on four primes. These are small Python experiments, not
cryptographic-size or optimized factoring-package benchmarks.

| Method | All 16, checked seconds | Fixed 12 composites, checked seconds |
|---|---:|---:|
| Previous local batching | 0.054865 | 0.027554 |
| Global dyadic batching | 0.023234 | 0.009132 |
| Progressive dyadic batching | 0.031914 | 0.015415 |
| Width52 | 0.668916 | 0.424450 |
| Thirteen-candidate curve hybrid | 5.387058 | 3.538380 |
| Four-candidate screened curve hybrid | 1.343104 | 0.863816 |
| Odd trial division | — | 0.024215 |
| Bounded Fermat plus trial | — | 0.012272 |
| Bounded rho plus trial | — | 0.000486 |

## Direct candidates remove much of the curve overhead

The new generator rounds four coefficient vectors directly, using reciprocal
multipliers 1, 2, 4 and 8. Exact Taylor and rational Bernstein enclosures screen
them before any exact range computation. A successful screen needs at most one
exact curve range. The unchanged independent checker verifies the final exact
certificate, and cubic recovery still includes every represented proper divisor.
The [proof and prior-art boundary](factoring-cheap-curve-research.md) explain why
screen failure only means this fixed policy did not close the panel.

The screened hybrid is 4.011 times faster than the previous thirteen-candidate
LLL hybrid and wins all sixteen per-input medians. It is nevertheless 2.008
times slower than width52 and loses all sixteen comparisons against width52.
There is no demonstrated complete-search advantage for adding this screen.

Over one deterministic workload it visits 7644 nodes rather than width52's
8266, a 7.52 percent reduction. It makes 4036 screen attempts, constructs 16144
coefficient candidates and accepts 311 curve closures. Those closures require
311 exact range computations. No LLL work occurs. The old curve hybrid visits
5496 nodes, but generates 49400 candidates, performs 25088 LLL size reductions and
12677 swaps, and closes 1149 curve panels. All failed attempts are charged.

Thus the four-candidate policy trades certificate strength for lower generation
cost. Its improvement over the earlier curve hybrid does not justify choosing
it over width-only search, much less over shared arithmetic.

## Progressive sharing trades global efficiency for earlier exits

The progressive method prepares consecutive dyadic regions in chunks of
1, 2, 4, 8, ... and shares arithmetic within each chunk. Each negative chunk is
independently checked; a base/order failure restarts the unchanged full width52
fallback. The policy can return before preparing later regions.

It is 1.719 times faster than local batching, winning fourteen of sixteen
per-input medians. Against global dyadic batching it is 1.374 times slower in
aggregate. It wins three of four unbalanced inputs and loses the other thirteen
comparisons. This supports an early-exit benefit on some small-factor inputs,
not a generally better policy.

Progressive sharing prepares 212 nonsingleton panels in 66 chunks, versus 235
panels in one batch per input globally. It prepares 722864 levels rather than
898161. Repeated batches use planned baby lengths totaling 2950 rather than
2802, and giant bounds totaling 2998 rather than 2937. These are workload sums,
not maximum per-query memory. None of the timed batching methods uses fallback;
the progressive controls exercise real fallback at N=65537 separately.

Global dyadic remains the fastest research method here. On composites it is
18.79 times slower than the bounded rho reference and loses every per-input
comparison. Progressive is 31.72 times slower than that reference. No production
factoring superiority follows from either internal improvement.

## Why increasing coefficients is not enough

The [four-point theorem](factoring-curve-curvature.md) concerns the exact
certificate contract used here: list every integer between the minimum and
maximum of h(u)=g(u,v_hyperbola(u))/M over all integer coordinates in the panel.
For g=a+bu+cu²+dv and four equally spaced coordinates with step V, let Xbar be
the mean physical x coordinate. If c is a nonzero integer, the range width R
satisfies

    R >= 3|c|V³/(2 Xbar).

The bound does not depend on d. A certificate listing at most K levels must
have R<K+1. Consequently a fixed-K genuinely quadratic certificate cannot span
more than O_K(N^(1/6)) physical distance in a balanced region when M is fixed.
Large reciprocal coefficients cannot overcome this local limitation.

An aggregate corollary considers a complete balanced-region cover using only
genuinely quadratic certificates. With P panels and S total listed levels,
the optimistic sharing proxy P+sqrt(S) is at least Omega(N^(1/4)), even with
disconnected coordinate domains, overlapping panels and different moduli. This is a
lower bound on that explicitly prescribed proxy and certificate class, not on
factoring or actual arithmetic implementations. Mixed covers that use linear
certificates are outside it. The previous degree-two sufficient estimate
allowed linear outputs, so there is no contradiction with its exponent 2/9.
The divided-difference extension only needs distinct integer coordinates;
consecutive intervals are unnecessary. The detailed note states the range,
coverage and integrality assumptions.

These are informal proofs, independently reviewed and checked on exact bounded
controls. The finite-difference argument is elementary; priority for its
factoring-certificate specialization has not been established.

## Evidence and next focus

- [Original raw timing rows](checks/factoring_inexpensive_timings.raw.jsonl).
- [Complete summary, per-query work and outcomes](checks/factoring_inexpensive_timings.json).
- [Independent timing audit](checks/factoring_inexpensive_timing_audit_results.json).
- [Direct-candidate controls](checks/factoring_cheap_hyperbola_results.json).
- [Progressive complete-search and corruption controls](checks/factoring_progressive_batching_results.json).
- [Complete comparison controls](checks/factoring_inexpensive_results.json).
- [Curvature identity and inequality controls](checks/factoring_curve_curvature_results.json).

The independent audit verifies all 660 original rows and reproduces all 132
unique method/input outcomes, including their fingerprints and work diagnostics.
It also checks workload totals, medians, labels, fixed ordering and proper-factor
products. Normal and optimized Python control records agree. This verifies
outcome consistency; it does not independently reproduce wall-clock timings.

The next serious target must reduce the required candidate set or change how
certificates share work. Merely adding quadratic candidates, larger multipliers,
or disconnected domains cannot remove the count-based obstruction. If
T=N^(tau+o(1)) distinct balanced candidates remain, the quadratic-only proxy
is at least N^((3tau-1/2)/4-o(1)) for 1/6<tau<=1/2. Reaching exponent 1/5
therefore requires tau<=13/30; beating it by a fixed positive power requires
a strictly smaller tau. Reducing sqrt(N) candidates by only a polylogarithmic factor retains the
exponent 1/4, up to subpolynomial factors.

This is a necessary target, not a sufficient construction. Preprocessing must
cheaply certify every excluded candidate and be included in total cost. A
mixture with linear certificates must beat the existing global linear baseline
after all selection costs. A different sharing mechanism must account for its
actual arithmetic costs rather than inherit the prescribed proxy.

The separate [budgeted-discovery note](factoring-budgeted-cover-research.md)
keeps strict baseline-work guarantees distinct from cost-proxy bounds. Its
scheduler and cover-selection proposals are not implemented or measured here.
