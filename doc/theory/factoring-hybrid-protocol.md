# Lazy geometric index: confirmation protocol

This second cycle follows the original geometric experiment. Its 56 numbers and
queries are now development evidence for this refinement; the original recorded
four-method comparison stays unchanged. The hybrid implementation and threshold
were fixed before running this fresh confirmation cohort.

## Fixed algorithm and question

Use the simple residue-bucket rational window until a bucket's cumulative scanned
candidate count plus the next window length would exceed
B*max(1,ceil(log2 B)), with B its original right-list size. Before scanning that
triggering query, build the bucket's hull tree once, using leaf size eight, and
serve that whole query and all subsequent queries with the tree. No threshold
or leaf-size tuning is allowed. The theorem bounds coarse scans before the switch
by O(B log(B+1)); it does not predict a wall-clock competitive ratio.

Can this preserve exact output and the output-sensitive bound while avoiding the
always-built tree's cost? Compare `residue`, `window`, `tree`, and `hybrid`.
The comparison includes construction, checking, smoothness and factor recovery.
A difference from `window` must be reported in either direction.

## Fresh confirmation cohort

- N=(19043=137*139, 23707=151*157, 1065023=1031*1033,
  100761443=10037*10039).
- Ordered active base=(2,3,7,11,13,17,19,23,29,31,37,41).
- Every combination of four N, first 10/12 primes, Q=25, and K=64/256:
  16 queries. Signed exponent bound E=2 and midpoint split.
- The factors are used only to validate outcomes, not supplied to collectors.
- Keep all queries, including empty/unproductive boxes. No post-result retuning.

## Controls and reporting

Use a full-vector literal oracle on seeded small Problems, malformed-input
checks, per-bucket scan-budget checks, and independent verification of every
cohort relation and factor witness. Compare complete canonical output and recovery
objects. Normal Python and Python -O deterministic records must match exactly.

The geometric stress family in the hybrid theory note is a separate mathematical
control: its normalized point lists are not claimed to be a full disjoint-prime
exponent box. Test growing M=20,40,80,160,320 against literal Cartesian outputs,
report coarse-window scans, actual hybrid work and activation. Do not present its
work reduction as a factoring speedup.

Optional local timings use three cyclic-order repetitions and report per-query
times and median cohort/size totals. No production factoring comparison is covered.
