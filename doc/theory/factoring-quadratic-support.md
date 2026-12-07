# One more multiplication block: exact quadratic support and a reuse barrier

Status: exact research primitive, informal proofs, and deterministic operation
counts. No new factoring exponent, measured runtime advantage, or priority
claim. The tested exact-state reuse mechanism did not produce a useful gain.

The stronger support is real: a panel can retain `xy = N mod M³` instead of
only `xy = N mod M²`. In its lattice coordinates this is a modular parabola.
However, the correct direct baseline is a union of **sqrt(M)** existing affine
lattices, not M residue classes. Across the complete frontiers below, exact
Euclidean-state caching saved 15 expansions out of 122,376. A growing family
also forces at least sqrt(M)/4 distinct nonterminal top states in this specific
representation. This closes the naive memoization route, not the possibility
of a different quadratic-floor algorithm.

## 1. The exact stronger support

Take odd N≥3, M=4^j with j≥1, and an odd residue 0<r<M. The existing suffix
lattice represents

    x = r + M u,
    y = y₀ + M λ u + M² v,

where every lattice point satisfies xy=N modulo M². Put

    C = (r y₀ − N)/M²,
    B = (r λ + y₀)/M.

Both are integers by the existing lattice construction. Expanding gives

    (xy−N)/M² = C + B u + λ u² + r v + M u v.

Since r is invertible modulo M,

    xy = N (mod M³)
    iff v = q(u) (mod M),
    q(u) = −r⁻¹(C+B u+λu²) (mod M).                       (1)

Let K be the old panel triangle in (u,v) coordinates. The represented set is

    S = {(u,v) in K∩Z² : v=q(u) mod M}.                   (2)

It contains every factor pair represented by the original panel. It also
contains false candidates; membership does not prove xy=N over the integers.
Unlike K∩Z², S need not be lattice-convex. Therefore the earlier
[convex-set line-peeling theorem](factoring-convex-closure-barrier.md) cannot be
applied to S without further argument. This escapes that theorem's hypothesis;
it does not establish that useful nonlinear closure has become cheap.

## 2. The square-root decomposition is ordinary suffix lifting

Write L=sqrt(M) and m'=ML=M^(3/2). For each a=0,...,L−1, put u=a+Lt. Since
L²=M, a quadratic satisfies

    q(a+Lt) = q(a)+Lq'(a)t (mod M).

Consequently this component of S has the affine parameterization

    u = a+Lt,
    v = q(a)+Lq'(a)t+Mw,          t,w in Z.               (3)

The components are disjoint by u modulo L and cover S exactly. In physical
coordinates, the horizontal step is ML=m' and the vertical step is M³=m'².
Thus each is exactly the old suffix lattice for residue r+Ma modulo m', with
product congruence xy=N modulo m'². No new geometric primitive is required.

The implementation prepares those lattices lazily. One inverse of r modulo
M³ is enough for all components: with h=Ma,

    (r+h)⁻¹ = r⁻¹ − h r⁻² + h² r⁻³ (mod M³),            (4)

because h³ is divisible by M³. Compute y_a=N(r+h)⁻¹ modulo M³ and the ordinary
suffix slope −N(r+h)⁻² modulo m'. This saves repeated inverse calculations but
still constructs one object per used component. Its arithmetic complexity is
linear in the number of prepared components, not logarithmic in that number.
Independent controls compare every prepared component against the old
`lattice_for_residue` constructor.

A query containing U old u-columns touches at most min(L,U) components. For
U<L the implementation visits only the represented classes. Components and the
inverse are reused across queries for the same (N,M,r); no preprocessing is
silently repeated or supplied without charge.

## 3. Four exact counting methods and witness recovery

The implementation is
[`factoring_quadratic_support.py`](checks/factoring_quadratic_support.py).

- `lifted`: count each applicable affine component with exact linear floor
  sums. Reuse prepared component lattices but not floor-sum values.
- `cached`: the identical component decomposition, additionally caching exact
  normalized Euclidean states across the entire (N,M,r) frontier.
- `columns`: scan old u-columns. In each vertical interval [l,h], the number
  with v=q(u) modulo M is
  `floor((h−q(u))/M)−floor((l−1−q(u))/M)`. Update q by its first difference.
- `period`: the same column scan, using a fully charged table of all M values
  q(u) modulo M. It does not make a varying rational panel boundary periodic.

All methods return full counts. They are compared under that common contract,
not against a direct existence test forced to enumerate every answer.

Counts on u-prefixes provide rank/select by binary search. Once the selected
column is known, its surviving v values form an arithmetic progression of step
M. The resulting physical point is checked using the original three triangle
inequalities, x modulo M, and xy modulo M³. This witness check does not call the
q formula or the panel's membership routine. A selected candidate is a proper
factor witness only when its exact product equals N; the implementation does
not claim that the first surviving candidate must factor N.

This module is not a complete factoring search. It does not export a cheap
independent negative-count certificate. Its counts have an informal proof and
are cross-checked by independently structured bounded oracles; positive
candidate witnesses have direct independent checks.

## 4. What the exact-value cache does and costs

For a linear floor sum

    F(n,m,a,b) = Σ_{i=0}^{n−1} floor((ai+b)/m),

first remove the integer parts of a/m and b/m. Divide the remaining a,b,m by
their common gcd. The exact normalized state is the tuple (n,m,a,b). The cache
stores its value, including all four parameters. When the largest summand is
zero it returns immediately; otherwise the usual Euclidean transposition
reduces the denominator. Only the root needs a gcd computation: removing
integer parts preserves gcd(a,b,m), and after transposition the triple is
(a,m,an+b−qm), whose gcd is again gcd(a,m,b). Thus a primitive root stays
primitive throughout the recurrence. The one root gcd and the subsequent
Euclidean chain together use O(H) integer arithmetic operations. An explicit
stack avoids recursion-depth limits. The linear-floor recurrence itself is
standard; see the primary implementation in
[AtCoder Library, `floor_sum_unsigned`](https://github.com/atcoder/ac-library/blob/master/atcoder/internal_math.hpp).
The experiment here concerns exact-state sharing across these panel queries.

This is a directed acyclic graph of repeated exact subproblems. It is not a
symbolic sum over distinct states, and equal answers alone do not justify
merging states. The controls count requests, nonterminal expansions, cache
hits, distinct roots, prepared components, and column work separately. Those
categories are not interchangeable time units.

Let H be the bit length of the input panel description, including N and M.
Every key, value, lattice coefficient, and intermediate integer has O(H) bits
for these generated panels; a count is bounded by the number of lattice points
in a box with O(H)-bit bounds. A noncached count uses
O(min(sqrt(M),U) H) arithmetic operations after component preparation. Preparing
D used components costs O(D) arithmetic operations and one additional modular
inverse, plus the shared O(poly(H)) construction of (1). Binary-search selection
adds O(H) count queries. Direct columns take O(U) arithmetic operations; the
period version additionally prepares and stores M residues.

For cached queries, charge every normalization and lookup plus every expanded
state. If E distinct values are retained, their keys and values occupy O(EH)
bits. Diagnostic sets also occupy storage in this instrumented implementation.
The JSON sums `stored_values` and distinct-state counts across separately run
contexts: these are cumulative allocations, **not peak memory**. No
polynomial-space-in-log(N) claim is made for the retained cache or diagnostics.

## 5. A growing obstruction for this cache representation

**Proposition.** Let M=4^j, j≥2, L=sqrt(M), m'=ML, r=1, and choose

    N = 64 M⁴ + 1,
    [a,b] = [4m', 8m'−1].                                 (5)

The interval is a genuine dyadic slab below sqrt(N). Its L lifted components
each contain exactly four abscissas. Their upper-bound floor sums contain at
least L/4 distinct nonterminal normalized root states, even after the common
gcd normalization used above.

This family diagnoses the counting representation, not factoring difficulty:
N=(8M²−4M+1)(8M²+4M+1) has an explicit algebraic factorization.

**Proof.** N=1 modulo m', and M² is divisible by m'. For residue r_t=1+Mt,

    λ_t = −N r_t⁻² = −1+2Mt (mod m').

As t runs through 0,...,L−1, these are exactly L/2 distinct slopes, each occurring
twice: equality is equivalent to L dividing 2(t−t'). The normalized fractional
slope of the upper floor sum is

    frac(−N/(abm') − λ_t/m').

These L/2 values form a uniform grid modulo one, of spacing 2/L. At least L/4
lie in [1/2,1). Each component has four columns because the physical interval
has exactly 4m' consecutive integer abscissas. For a normalized floor sum of
length four with fractional slope at least 1/2, its last summand is positive,
regardless of the normalized intercept. Such a state is nonterminal. Different
fractional slopes remain different after dividing a,b,m by a common gcd, so
the corresponding root tuples are distinct. ∎

Starting from a cold exact-value cache, each such nonterminal key must be
expanded at least once, even if it is first encountered inside another call.
Moving that work into preprocessing does not remove it from the total. A warm
cache can avoid those expansions but this implementation still visits every
applicable component and performs its lookup.

Therefore a method which expands this component list and reuses only identical
normalized floor states retains Ω(sqrt(M)) top-level work on this family. This
is an obstruction to that stipulated representation. It is not a lower bound
for modular-parabola counting, symbolic aggregation of different states,
approximate bounds with rigorous rounding, or factorization.

A new sub-sqrt(M) method would have to sum different parameterized states
without first visiting all of them. Merely replacing the dictionary or
sharing the component inverse does not accomplish that. The ordinary
linear-floor recurrence is also not automatically a quadratic-floor
recurrence: transposing a parabolic boundary introduces square-root boundaries.

## 6. Deterministic controls and complete-frontier experiment

Controls are in
[`factoring_quadratic_support_controls.py`](checks/factoring_quadratic_support_controls.py),
with their full record in
[`factoring_quadratic_support_results.json`](checks/factoring_quadratic_support_results.json).
They contain 600 signed floor-sum problems evaluated by both engines, 2,000
signed-coordinate checks of (1), and 740 independently constructed lifted
lattices. For 459 physical panels, literal rectangle enumeration checks 1,836
full counts, 1,392 rank/select results and 840 prefix counts. Direct witness
checks include 368 true-factor occurrences across the four methods. Nine
malformed support inputs and 5,508 invalid rank requests are rejected.

The operation experiment uses every odd residue for each M in {4,16,64,256},
N=2^e+c for e in {12,20,28,32} and c in {1,17}, and complete dyadic frontiers at
bisection depths zero and one. Singleton abscissas are recorded separately;
all other intervals are included without selection by candidate density or
factor labels. Every frontier is checked to partition [2,floor(sqrt(N))]. Each
method receives its own fully charged (N,M,r) preprocessing, reused across
that context's two frontiers. The experiment has 1,360 contexts and 40,120
panel queries. Counts agree for all four methods.

| M | Queries | Lifted component visits | Uncached Euclidean expansions | Cached expansions | Cache hits | Direct columns | Prepared period entries |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 472 | 824 | 3,930 | 3,930 | 0 | 165,992 | 64 |
| 16 | 1,888 | 4,520 | 17,987 | 17,987 | 0 | 165,992 | 1,024 |
| 64 | 7,552 | 21,608 | 48,670 | 48,655 | 15 | 165,992 | 16,256 |
| 256 | 30,208 | 84,072 | 51,789 | 51,789 | 0 | 165,992 | 212,480 |

Preprocessing additionally constructs respectively 32, 254, 1,598 and 9,276
lifted component lattices across those contexts. Each method also pays for
base coefficients. The record contains the full category totals and maximum
argument bit lengths. Reading one row as a wall-clock ordering would be wrong:
a Euclidean expansion, a large-integer column evaluation and a cache lookup
have different costs.

The extra congruence makes 9,243 previously nonempty query supports empty.
Across queries, old/new candidate sums are 385,272,845/96,318,286 for M=4,
24,079,515/1,505,075 for M=16, 1,505,075/23,486 for M=64, and 94,253/398 for
M=256. These sums count overlapping frontiers separately. They measure the
stronger arithmetic condition, not unique factor candidates or factoring
speed. Ordinary suffix lifting obtains exactly the same sets.

The growing family (5) is also checked for j=1,...,8, up to M=65,536.
For M=16,64,256,1024,4096,16384,65536, the measured distinct nonterminal upper
roots are respectively 2,6,13,25,53,105,212, consistent with the proved lower
bound. Direct column counts agree, including the larger integer parameters.

## 7. Decision

Retain the exact modular-parabola support, its square-root baseline, and its
rank/select primitive as research infrastructure. Stop exact-value memoization
of the lifted floor sums as the proposed source of an exponent improvement:
the tested frontiers show negligible reuse, and (5) supplies a precise growing
obstruction for its top layer.

The remaining mathematical target is still open: aggregate the different
quadratic-parameter states in genuinely sub-sqrt(M) total work, with all
preprocessing, coefficient growth, query work and witness recovery charged.
Neither this experiment nor its obstruction establishes that such an algorithm
is impossible. A subsequent complete-search claim would also have to count
how many (N,M,r) contexts it constructs and compare against established
factoring algorithms, not only this local primitive.

The complete stored JSON reproduced byte-for-byte in both ordinary Python
and `python -O`, after the root-only gcd normalization was applied.

```sh
python3 doc/theory/checks/factoring_quadratic_support_controls.py --output doc/theory/checks/factoring_quadratic_support_results.json
python3 -O doc/theory/checks/factoring_quadratic_support_controls.py --output /tmp/factoring-quadratic-support-optimized.json
cmp doc/theory/checks/factoring_quadratic_support_results.json /tmp/factoring-quadratic-support-optimized.json
```
