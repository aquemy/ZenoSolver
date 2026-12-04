# Frozen factor-discovery experiment

Status: prospective protocol, fixed before timing or testing any search on the
new cohort. This extends the existing factoring research branch. It does not
replace or retime any earlier experiment.

## Questions

Where does the unchanged `split_hyperbola` spend complete factor-finding time?
Does a bounded positive-recovery probe before global preparation improve that
time, beyond an ordinary Fermat probe? How large is the gap to a native
one-factor Pollard-Brent implementation?

## Inputs

The checked-in `checks/factoring_discovery_manifest.json` contains 48 distinct
semiprimes. The generation seed is `zenosolver-discovery-v1-2026-12-03`.
For each size in (32,40,48), generate eight balanced cases with factor bit
lengths (size/2,size/2) and eight unbalanced cases with lengths
(size/4,3size/4). Actual product lengths may be size-1 or size.

Candidate odd integers with the required top bit are rejection sampled from
SHA256(seed + ':' + decimal counter), counter initially zero. Take the low
requested bits and set the top and bottom bits. Increment counter on every
candidate. Accept a candidate exactly when independent trial division proves
it prime. Draw p then q, redrawing both for p=q or a duplicate product. No
closeness, smoothness or factor-search-performance filter is applied. Commit
the manifest before any factor-search run on it. Solvers receive N alone.

## Fixed methods

Canonical order:

1. `split_hyperbola`: unchanged surviving split-mask solver.
2. `terminal_width16`: identical even/3/5/square prechecks, then the last two
   dyadic intervals in decreasing order, computed directly from isqrt(N).
   Prepare the existing minimum-width layer (A,B,C0,K) on each. Start at the
   first C=C0+4j at or above the exact real minimum of Ax+BN/x on that interval.
   For positive A,B with stationary point in the interval, obtain its integer
   ceiling from sqrt(4ABN). Otherwise use endpoint rational minima. Test the
   first eight indices per panel surviving the exact modulo-three unit mask,
   clipped to 0<=j<K. At most16 line recoveries and48 residue trials. A
   singleton uses one division. On a miss call unchanged split_hyperbola.
3. `terminal_fermat16`: same prechecks, then sixteen ordinary Fermat steps
   from ceil(sqrt(N)); on a miss call unchanged split_hyperbola.
4. `bounded_rho_trial`: unchanged elementary Python reference, constants1..8,
   at most4096 iterations each, then odd trial division.
5. `native_brent`: FLINT bounded native one-factor Pollard-Brent, fixed seeds,
   eight tries and native max_iters=2^20 per try. The reviewed FLINT source
   uses this as a doubling-cycle cap, not an exact polynomial-evaluation count.
   No trial or complete-factor
   fallback. Record unresolved as an unsuccessful query, never as primality.
   Pin the library, adapter, seed values and build metadata in a method commit
   before timing. If unavailable, retain an explicit unavailable entry rather
   than silently substitute a different baseline.

Both new probes are known Fermat/Lehman-style exact line recovery mechanisms.
Novelty is not asserted. All missed probes and repeated fallback preparation
are charged. No tuning or policy selection after seeing the cohort results.

## Complete timings

Commit methods and correctness controls before measurement. Use five complete
repetitions rotating the five-method order by one per repetition, with cohort
order fixed within each method:1200 planned queries. No warmup, discarded
repetition, replacement run, or overwritten evidence. Use one interpreter for
all methods. A30second combined search-plus-check deadline applies to each
query. Python search is interrupted with SIGALRM. A ctypes native call may
return before Python can deliver that signal: any overdeadline return is
recorded as a timeout, and the native cycle cap supplies its execution bound.
This is not a process-enforced native wall kill. Preserve every
failure and suppress any incomplete full-workload median.

The clock includes validation, prechecks, geometry, residue masks, powers,
order checks, lists, collision polynomials, recovery, failed probes, all
fallbacks, native state setup and marshaling, and final verification. Exclude
imports/library loading, corpus generation and label validation, fingerprints,
diagnostics and serialization. Every successful method returns a proper
factor and cofactor, accepted by the identical strict multiplication checker.

Primary endpoint: median of the five summed complete-workload total times.
Also report all six size/family strata, per-input median wins, probe hits,
fallbacks and exit mechanisms. Keep search and final-check times separately.
A saved-record audit independently recomputes order, products, totals, medians
and labels, and reproduces deterministic research/Python results without
retiming. The native bridge is separately checked against trial labels and
replayed when its dependency is available.

## Separate phase profile

After complete timings, run one profiled pass over the same48 cases for the
unchanged split solver. A source-derived instrumented kernel and scoped
geometry/mask/fallback wrappers must return exactly the same full result and
work counters as the original function. Record source hashes. Partition
exclusive clock time into geometry, masks, order checks, power/table setup,
giant traversal, exact recovery, polynomial work, fallback, final checking,
and orchestration/instrumentation residual. Reconcile phase sums to walltime.
Do not use profiled times as speed comparisons or subtract timer overhead to
claim gains. If instrumentation changes an outcome, retain that failure and
withhold the associated attribution. No second tuning round on this cohort.

Pre-measurement API clarification: the native max_iters parameter above is
a cycle limit. Its value and all fixed methods remain unchanged. This
clarification precedes the method commit and every new-cohort search.

## Mathematical track

Prove or refute a cheap constructive joint direction/modulo-three selector.
State finite rounding, group-count and acquisition costs. A list-size bound
alone is not a runtime result. Check nearby lattice-vector selection against
Stănică's quadratic-image-sieving preprint and earlier lattice factorization.
Any theorem-driven implementation needs a later prospective timing cohort.
