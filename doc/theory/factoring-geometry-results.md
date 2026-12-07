# Exact geometric relation search: results and next focus

The geometric collectors preserve every relation in the declared exponent box.
The elementary hull tree has a proved output-sensitive search bound, but the
simple rational window is faster on this cohort. This is a bounded relation-search
result, not a new general factoring bound or a comparison with SIQS/NFS/SSS.

## Frozen cohort and exact outcomes

The [prospective protocol](factoring-geometry-protocol.md) was committed before
running the 56 fresh queries. The previous relation cohorts were explicitly
reclassified as development data. No query was dropped or retuned.

All four methods returned identical canonical relations and recovery outcomes:
460 bounded relations, 228 smooth relations, and eight factor-producing queries.
Those queries cover N=17947=131*137 and N=27221=163*167. Neither of the two
larger inputs was factored by the declared boxes. Empty or unproductive boxes
remain part of the result; they do not establish primality or factor absence.

[Deterministic records](checks/factoring_geometry_results.json) include each
problem, output digest, work counters and representative square-congruence
witnesses. Independent controls checked 9,840 convex-support extrema on 205
arbitrary point sets and 924 collector comparisons on 154 small problems against
a full-vector literal oracle. The oracle covered 30,980 exponent assignments;
22 malformed inputs were rejected. Reproduction under Python -O was byte-identical.
These are implementation controls, separate from the informal proofs.

## Full-cost local timings

Three cyclic-order repetitions include half/index construction, collection,
relation checking, smoothness processing, parity dependencies and factor recovery.
[Raw per-query timings](checks/factoring_geometry_local_timings.json) retain the
platform and every repetition. These are local Python 3.15.2 measurements on
macOS arm64, with no statistical generalization to cryptographic inputs.

| Active primes | Queries | Residue scan | Ratio window | Dyadic slabs | Hull tree |
|---|---:|---:|---:|---:|---:|
| 6 | 16 | 0.007455 s | 0.005605 s | 0.009664 s | 0.009506 s |
| 8 | 16 | 0.143361 s | 0.039312 s | 0.099001 s | 0.094727 s |
| 10 | 16 | 3.627668 s | 0.280944 s | 0.954896 s | 0.833250 s |
| 12 | 8 | 16.684774 s | 0.848735 s | 4.423855 s | 2.663582 s |
| All | 56 | 20.452385 s | 1.174597 s | 5.484513 s | 3.601065 s |

Each entry is the median of that stratum's repetition totals, so the displayed
stratum medians need not sum to the overall median. The ratio window is about
17.4 times faster than the informed residue scan on the aggregate cohort. The
hull tree is about 5.7 times faster than the scan, but about 3.1 times slower
than the window. The tree therefore fails this protocol's stronger practical
criterion of improving on the window.

The slab method evaluates very few coarse candidates, yet pays for many slab
searches. The tree pays for support queries and index construction. These costs
explain why candidate counts alone are inadequate performance evidence.

## What is proved

The [slab theorem](factoring-ratio-slabs.md) limits its extra inspected candidates
to residual magnitude less than twice the requested bound. The
[hull-tree theorem](factoring-ratio-tree.md) removes even that inflated-output
term: with A left and B right half states and Z outputs, the raw search costs
O(B log(B+1) + (A+Z) log²(B+1)), plus the separately charged construction,
modular, bit-arithmetic and witness costs. Global output sorting is additional.
For an even-dimensional exponent box with T assignments, A=B=sqrt(T).

Angular ordering, convex support and restricted range reporting have established
prior art. This implementation is not evidence that those geometric primitives
are new. The useful result here is exact bounded collection with an explicit
cost bound and a strong arithmetic comparator.

## Next explore-focus cycle

The first refinement is an online budget for coarse-window scans. Start with the
window, and build a bucket's hull index only when its next scan would exceed a
fixed cumulative budget B*max(1,ceil(log2 B)). This bounds all pre-index scans
by O(B log(B+1)); building once preserves the output-sensitive global bound.
It is a proposal motivated by this development result, not part of the frozen
four-method experiment. Its tests and any confirmation cohort must be separate.

The larger research obligation remains useful relation yield. A complete factoring
claim must price the selection/expansion of exponent boxes and show enough useful
smooth dependencies. Faster exact collection of an empty box does not solve that
obligation. The current boxes provide useful small exact oracles for checking
heuristic collectors, with no demonstrated advantage over production factoring.

## Reproduction

```sh
python3 doc/theory/checks/factoring_geometry_controls.py --output doc/theory/checks/factoring_geometry_results.json
python3 -O doc/theory/checks/factoring_geometry_controls.py --output /tmp/factoring-geometry-optimized.json
cmp doc/theory/checks/factoring_geometry_results.json /tmp/factoring-geometry-optimized.json
python3 doc/theory/checks/factoring_geometry_controls.py --timings --output /tmp/factoring-geometry-timings.json
```

Timing files are observations and are not required to reproduce byte-for-byte.
