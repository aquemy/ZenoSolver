# Lazy geometric index: fresh confirmation

The fixed-budget hybrid preserves exact bounded relations and the output-sensitive
collector bound. On the fresh 16-query confirmation it stays close to the cheap
window, but does not beat it: 1.019 seconds versus 0.986 seconds in the local
full-cost comparison. It avoids the always-built tree's 3.030-second cost.

The [protocol](factoring-hybrid-protocol.md) was committed before the new cohort.
All four methods agree on 297 bounded relations and 159 smooth relations. Six
queries recover factors, covering N=19043 and N=23707; the two larger inputs
remain unproductive. [Exact records](checks/factoring_hybrid_results.json) retain
every query and its witnesses. No threshold or input was changed after evaluation.

## Costs and scope

| Method | Median total, 16 queries |
|---|---:|
| Compatible-residue scan | 17.603380 s |
| Simple ratio window | 0.985972 s |
| Always-built hull tree | 3.029752 s |
| Fixed-budget lazy hybrid | 1.018669 s |

[Raw timings](checks/factoring_hybrid_local_timings.json) include three cyclic
repetitions and per-query observations. Construction, collection, checking,
smoothness and factor recovery are charged. The hybrid is about 17.3 times
faster than the residue scan, 3.0 times faster than the tree, and 3.3% slower
than the window. This is a local Python diagnostic, not a statistical population
estimate or a comparison with production factoring implementations.

None of the 320 residue buckets in this cohort activated a tree. The data therefore
test the hybrid's cheap path and bookkeeping overhead; they do not establish a
practical win for its switching mechanism on exponent boxes. Both window and
hybrid directly check 48,472 residuals, against 101,561,000 for the residue scan.

## Independent activation controls

Two hundred seeded small Problems match the full-exponent literal oracle over
50,386 assignments, including 32 activated buckets. Four malformed calls are
rejected. Normal Python and Python -O reproduce identical records.

The [nonempty geometric stress family](factoring-ratio-hybrid.md) forces the
window to inspect quadratically many candidates while producing only linearly
many results. At its largest fixed size, there are 256 queries, 258 right rows,
65,792 coarse-window candidates and exactly 256 outputs. The hybrid performs
2,313 pre-switch scans within its 2,322 budget, then uses the hull tree. Total
leaf residual checks are 6,265, with 2,717 visited nodes and 2,964 hull dot
products; these distinct operations must not be equated. All outputs match
literal whole-pair enumeration.

That stress family consists of explicit normalized geometric lists, not a full
prime-exponent box. Its role is to validate activation and the asymptotic
safeguard, not to claim faster factoring on a constructed arithmetic family.

## Result and remaining obligation

The hybrid supplies a practical bounded collector with a proved safeguard against
unbounded coarse-window inflation. On easy boxes its cost approaches the simple
window. The underlying geometric and amortized ingredients are established;
novelty of the arithmetic application remains unestablished.

The next substantive factoring obligation is affordable, sufficiently productive
box selection or a provably useful nonconvex arithmetic representation. The
complete factorization complexity cannot be inferred from this collector bound.

```sh
python3 doc/theory/checks/factoring_hybrid_controls.py --output doc/theory/checks/factoring_hybrid_results.json
python3 -O doc/theory/checks/factoring_hybrid_controls.py --output /tmp/factoring-hybrid-optimized.json
cmp doc/theory/checks/factoring_hybrid_results.json /tmp/factoring-hybrid-optimized.json
python3 doc/theory/checks/factoring_hybrid_controls.py --timings --output /tmp/factoring-hybrid-timings.json
```
