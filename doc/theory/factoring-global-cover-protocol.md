# Direct global cover development gate

Status: prospective development protocol, 2026-12-04. This is a structural and
construction-cost experiment, not a confirmation benchmark or novelty claim.
No existing frozen method or cohort is changed.

## Contract fixed before measurement

Inputs are 18 public-seed odd integers, three each at bit lengths 16, 20, 24,
28, 32, and 36, from Python Random(2026120401). Reject only gcd(N,30)>1 and
perfect squares. No factor labels or timing outcomes determine eligibility.
The full integer interval [2,floor(sqrt(N))] is covered, including singleton
point triangles. Each dyadic bin contributes its endpoints and midpoint to a
fixed endpoint grid. The global normal family consists of primitive oriented
vectors with coordinates of absolute value at most two, plus every coarse
minimum-width normal. Coarse acquisition is charged to both new methods.

Fix H to ceil(sqrt(total retained coarse levels)), with minimum one. A panel
cost is 1+sum ceil(K/H), over its literal modulo-three filtered physical
progressions. The total proxy is H+sum(panel costs). It counts panel overhead
and list entries with equal weights; it is not a time model. The coarse proxy
uses the original width directions, with coordinate point rows for singletons.
It is a geometric cover comparator; singleton handling need not equal an
incumbent early factor check.

Also include exact coalescing of the already acquired coarse physical rows as
a fourth, inexpensive comparator. Its proxy charges the number of resulting
physical families; all original coarse acquisition remains charged separately.
This comparator was added before any experiment measurements.

Compare (1) exact shortest-path partition over all grid intervals and normals,
(2) a portfolio of farthest-reach greedy covers with per-panel budgets
2,4,8,16,32, plus the unchanged coarse cover. Each greedy reach uses binary
search. Charge every direction and interval query in all portfolio trials,
including unsuccessful trials. Reuse caches only within one complete method
invocation. The exact method is an existence/headroom diagnostic, not presumed
cheap. Direction acquisition, reconstruction, and an independent check belong
to construction timing. Report proxy ratios separately from those timings.

## Evidence and promotion rule

Validate bounds from physical rational vertices, enumerate all partitions on
small grids, compare literal factor-pair coverage, check truncation monotonicity,
and reject corrupt covers. Normal and optimized Python must agree on exact
records. Source hashes and all input values accompany the result.

For three fresh repetitions, rotate the four construction methods. Report
raw samples and medians, no significance or broad speedup claim. Also measure
and verify the existing screened complete factorer on the same N as a context
bound: if planning alone is slower than that complete baseline, the proposed
construction cannot win there even with free downstream arithmetic. These
inputs are not a semiprime or application benchmark.

Promote to complete arithmetic integration only if a directly generated cover
reduces the proxy on most inputs and its total construction is cheaper than
the incumbent complete search on most inputs. A proxy win without acquisition
savings sends research back to the reach oracle rather than another kernel
port. A failed gate does not refute other grids, normal families, native
implementations, or the abstract cover idea. No exponent inference comes from
these finite measurements.
