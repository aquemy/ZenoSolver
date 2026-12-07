# Prospective coordinate-screen and native factoring comparison

Status: protocol fixed before search or timing on this cohort. Date: 2026-12-04.
This tests the existing split-hyperbola algorithm and an exact preparation
shortcut. Neither a new factoring exponent nor novelty is assumed.

## Inputs and separation

Generate 80 random semiprimes with SHA-256 counter seed
`zenosolver-native-v1-2026-12-04`. Target sizes are 32, 40, 48, 56 and 64 bits,
with eight balanced and eight unbalanced products per size. Factor bit lengths
are size/2 and size/2, or size/4 and 3size/4, with integer division. Products
can have size-1 bits. Rejection sampling fixes odd prime candidates with their
high bit set. Deterministic trial division checks primality. Unequal factors
and unique products are required. The committed manifest records labels only
for independent corpus validation. Solvers receive N alone.

The generator and protocol are committed before any solver sees these inputs.
Require disjointness from every prior committed timing cohort. Correctness
controls and implementation repairs use old inputs, small exhaustive ranges
and arithmetic fixtures. No timing or work-counter results from this new
cohort may inform a method change. Commit all methods before the one timing
run. No post-run tuning, replacement timings or selective restarts.

## Eight fixed methods

1. `split_original`: unchanged `factoring_sparse_search.factor`, split_hyperbola.
2. `python_refactored`: new split orchestration, with screen disabled. This
   control quantifies any cost of introducing preparation/kernel interfaces.
3. `python_screen`: the same Python orchestration, with the proved strict
   coordinate screen and direct row construction.
4. `native_geometry`: native unscreened preparation and masks, Python shared
   arithmetic, using the same Python orchestration as method 2.
5. `native_kernel`: Python unscreened preparation, native complete arithmetic
   kernel, using the same Python orchestration as method 2.
6. `native_full`: one native call for unchanged prechecks, unscreened
   preparation, masks and complete arithmetic. Python constructs the final
   result and runs the unchanged width52 fallback if required.
7. `native_screen`: method 6 with the strict coordinate screen enabled.
8. `native_brent`: unchanged pinned FLINT 3.3.1 one-factor Pollard-Brent adapter,
   eight tries, max_iters=2^20, fixed seeds 1234567 and 89101112.

Methods 2-7 preserve factor choice, row order, rational rounding, exact Gauss
and direction ties, base 2, step 12, early exits, padding and fallback. Geometry
counters may differ with screening; other logical counters must agree.
No new direction portfolio, row ordering, base choice or batch size is added.

The native implementation uses C++17 and GMP 6.3.0 exact integers/rationals,
with -O3 -DNDEBUG -fPIC and the platform C++ compiler. No native CPU tuning flag.
Record the exact compiler command/version, sources, headers, binary and shared
library hashes. Its complete interface is limited to 2<=N<2^64. Intermediate
geometry and exponents remain arbitrary precision. Kernel resource guards
reject rather than truncate: total explicit levels<=2^40, each buffer/array
<=1 GiB and at most 1,000,000 explicit rows at the bridge. The complete 64-bit
dyadic use is within those guards. Native error or resource failure is retained.

## Measurement and endpoints

Five repetitions, eight fixed method blocks per repetition, rotating the
method order by repetition index. Keep input order fixed. There are 3,200
planned queries. No concurrent tests, builds or other research jobs during
timing. Import, library loading, compilation, corpus validation and hashing
are outside the query clock. Count all per-query preparation, marshaling,
JSON encoding/decoding, allocation, cleanup, fallback and final result creation.
The same strict proper-factor multiplication check is timed for every method.
Raw records include every completed, unresolved, error, timeout and failed
verification result, with result fingerprints and logical work counters.

A query has the same 30-second wall budget as the previous experiment.
SIGALRM can be delivered only after a native call returns, so native calls do
not have a hard process deadline. A return beyond 30 seconds is classified as
a timeout. Native execution has finite structural/resource budgets. A crash
leaves its raw prefix and invalidates complete-run conclusions; do not rerun
and replace it. A missing native dependency invalidates that method, not its
cost as zero. Diagnostic serialization and file writing are outside the clock.

The primary endpoint is the median of the five sums of complete checked query
times over all 80 inputs. Report each repetition total. A missing or failed
query makes the affected workload total unavailable. Report failures separately,
never rank a partial method by its successful subset. Also report the same
endpoint for each of the ten predeclared size/balance strata and paired
per-input medians. The old experiment is context, not pooled data.

## Decisions fixed in advance

The screen is promoted as a practical preparation improvement only if complete
cost improves, with semantic equality independently verified. Primary
mechanistic comparisons are native_geometry/python_refactored,
native_kernel/python_refactored, native_full/python_refactored,
python_screen/python_refactored and native_screen/native_full.

A competitive whole-cohort result requires complete checked outcomes and
native_screen total <= native_brent total. A candidate useful-stratum result
requires all outcomes, at least 10 percent lower stratum workload time and
wins on at least six of eight per-input medians against native_brent. These
are fixed descriptive decision gates, not claims of statistical generalization.
Any other outcome is reported without redefining a favorable input family.
A native speedup alone does not establish competitiveness or novelty. If this
port remains slower, conclude only that the tested implementation did not
close the gap, not that every possible native implementation must fail.

Independent audits regenerate the manifest, verify all labels and rows,
source/binary provenance, method order, positive checks, deterministic outputs,
logical equivalence and complete-only summaries. Replay is permitted without
retiming. Cross-platform controls may rebuild the same sources and report
binary differences explicitly. Frozen timing records are never regenerated
by CI. Informal proof and independent control evidence remain distinct from
formal proof or performance measurements.
