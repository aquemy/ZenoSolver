# Exact geometric relation search: prospective protocol

This is an internal protocol, fixed before evaluating the inputs below. The old
relation cohorts, including their former evaluation split, are development data
for this cycle. They were inspected while choosing the geometric methods. No claim
of an untouched old evaluation split is made.

## Question

Can an exact geometric index find every normalized bounded relation
U - NV = R, Q | R, 0 < |R| <= KQ, with an output-sensitive search bound and a
measured advantage over the strongest simple ratio-window comparator?

A theorem about bounded collection is distinct from a complete factoring
algorithm: enough useful smooth relations, the cost of choosing the exponent box,
and comparison with production factoring methods remain separate obligations.

## Fixed methods and outcomes

Compare four exact collectors on identical ordered prime bases and midpoint splits:

1. Compatible-residue Cartesian scan (`residue`).
2. Sorted rational window using the smallest denominator in each residue bucket
   (`window`); this is the strongest simple development comparator.
3. Dyadic denominator slabs (`slabs`).
4. Balanced tree in rational order with exact convex-hull support tests (`tree`).

The old exact-denominator join already lost on development data and is omitted
from this focused comparison. No floating-point pruning or scalar/parity dominance
is permitted. All four methods retain the full bounded relation set and use the
same verification, smoothness test, dependency basis, and factor extraction.

Primary success requires exact agreement and a proved search bound. A practical
improvement additionally requires lower total runtime than `window`, including
construction and recovery, on the predeclared cohort or an explicitly identified
predeclared size stratum. A win only over the residue scan is reported as such.
Keep all failures and empty queries. No retuning or dropping cases after results.

## Fixed fresh evaluation inputs

- N = 17947 (131*137), 27221 (163*167), 1022117 (1009*1013),
  100160063 (10007*10009). Factors are disclosed only to check recovered outputs;
  they are not passed to the collectors. All have no factor in the selected bases.
- Ordered active base = (2,3,7,11,13,17,19,23,29,31,37,41).
- Primary cohort: every combination of those four N, the first 6/8/10 active
  primes, Q = 5/25, and K = 64/256: 48 queries.
- Scaling cohort: all four N, all 12 active primes, Q = 25, and K = 64/256:
  8 queries. Total: 56 queries.
- Every signed exponent lies in [-2,2]. Prime 5 is reserved for the residual.
- Method constants and tree leaf policy are fixed by the initial implementation;
  bug repairs require rerunning every method and disclosure, not input selection.

## Verification and measurements

Use a separate full-vector literal oracle on seeded small cases, covering empty
bases, zero exponent/range bounds, Q=1, prime powers, negative residuals and endpoint
equality. Test convex support queries independently against linear scans of
arbitrary point sets, including collinearity and repeated x coordinates. Check the
tree's entire output against the residue scan on every cohort query. Independently
reconstruct every reported relation and verify each congruence-of-squares witness.

Record deterministic relation digests, outputs, smooth relations, factors, half
states, modular inversions, sorting/search/support work, visited tree nodes,
stored hull vertices, and false candidates. These counters count different
operations and must not be equated with CPU time. Run normal Python and Python -O;
checks must remain effective with assertions disabled.

Optional local timings use three repetitions with cyclic method order. Charge
half construction, index construction, exact relation collection, relation
verification, smoothness and dependency recovery. Retain per-query times and
median cohort/size-stratum totals. State Python/platform and do not infer scaling
in the bit length of N from this small cohort. Do not present the comparison as
SIQS, NFS, lattice reduction or SSS benchmarking.

If the tree is slower than `window`, retain the output-sensitive theorem and the
negative practical result, then seek a costed next mechanism instead of claiming a
factoring breakthrough.
