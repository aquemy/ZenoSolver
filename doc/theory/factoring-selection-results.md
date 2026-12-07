# Direct selection and width closure: measured results

The direct selector removes a logarithmic factor from the conservative peeling
bound. The exact width comparator gives the larger measured improvement. Neither
result establishes a new factoring exponent or practical superiority over
established factoring algorithms. Proofs are informal, independently reviewed,
and accompanied by exact controls. They are not Lean formalizations.

## 1. What is proved and implemented

The [direct selector](factoring-direct-selection.md) obtains a fixed prefix of
lattice points outside at most two deleted lines without counting or binary
search. Its own Euclidean recursion uses O(L) arithmetic operations on O(L)-bit
integers. The bit cost is O(L D(L)), where D bounds multiplication and division.
The conservative schoolbook bound is O(L³). The complete peeling search now has
O(N^(1/3) log² N) arithmetic work, matching the old rank solver's bound and
leaving the numeric exponent unchanged.

The [width comparator](factoring-width-closure.md) exactly minimizes the lattice
width of a rational triangle by Gauss reduction and a proved constant search
box. If the winning direction intersects at most 52 integer layers, those layers
form a complete certificate. Its checking path recomputes the support interval
and exact line roots without trusting the direction optimizer. Established
flatness bounds imply that this comparator closes every degree-two peeling
panel. A sharper 35-layer consequence is proved separately; the experiment
retains the prospectively fixed cap 52.

These are uses and specializations of established two-dimensional lattice
methods. Priority of the particular implementation has not been established.
The direct selector is not the full Eisenbrand–Rote algorithm and does not
inherit its bit complexity merely by citation.

## 2. Frozen twenty-input comparison

The [protocol](factoring-selection-protocol.md) fixes twenty fresh integers,
five methods, five cyclic repetitions and a 30-second per-query timeout. The
same selector is available to peeling and count-first rank closure. Timed work
includes panel construction, generation, factor recovery and final independent
verification. Prime inputs require complete negative covers. Measurements used Python 3.15.2
on macOS 15.7.1 arm64. All 500 corrected
queries completed; no result or timeout is omitted.

Median total seconds over the complete twenty-input cohort:

| Method | Corrected run | Original run with first lazy imports |
| --- | ---: | ---: |
| Peeling, count/bisection selection | 2.178789 | 2.247809 |
| Peeling, direct selection | 1.960622 | 2.047896 |
| Count-first rank, count/bisection selection | 2.138041 | 2.177770 |
| Count-first rank, direct selection | 2.182022 | 2.228411 |
| Exact width, cap 52 | 0.189131 | 0.191563 |

The corrected run gives a 10.0% reduction for peeling with direct selection.
Rank closure is 2.1% slower with that selector, so the selector is not uniformly
beneficial. Width is 11.30 times faster than the prior best count-first rank
baseline on this cohort. Its five complete-cohort totals span 0.184938–0.191697
seconds, against 2.064466–2.153994 for that rank baseline. These ranges describe
observed runs, not confidence intervals or population-level estimates.
On the twenty fresh inputs, width visits 2,128 nodes versus 18,862 for rank
closure and 14,476 for peeling. Direct selection leaves each closure's tree
unchanged. Width's gain therefore includes a substantial reduction in search,
while the direct-selector comparison isolates work within the same tree.

The original run mistakenly included first lazy imports in the measured
region. This was identified before any timing values were inspected. It is
preserved in full; the unchanged protocol was rerun with preloaded modules.
The original record's `excludes` field reflects the intended policy and is
inaccurate for those initial imports. The table reports both runs. A subsequent
review also moved alarm cancellation before result fingerprinting, which is
excluded from timing; all recorded queries had completed and were unaffected.

Raw records:

- [Corrected full timing record](checks/factoring_selection_search_timings.json).
- [Preserved original timing record](checks/factoring_selection_search_with_imports_timings.json).
- [Complete-search exact controls](checks/factoring_selection_search_results.json).

## 3. Independent correctness controls

The complete search passed 5,215 checked searches: five methods on every integer
2 through 1,024 plus the twenty fresh inputs. Direct and previous selection
produce byte-identical ordered certificate trees, returned divisors and
cofactors for both closures, in 2,086 comparisons. Width satisfies the expected
node dominance in all 1,043 cases. Fourteen malformed selector inputs and six
corrupted results are rejected.

The direct primitive additionally passes 64,827 exhaustive signed strips,
51,060 panel-prefix comparisons and a continued-fraction adversary reaching
4,094 steps. Its controls disable the old count and selection methods, so a
hidden fallback fails. Width is checked against complete bounded direction
oracles, large unimodular shears and literal physical points. Negative-cover
checking and true factor recovery are distinct from candidate membership.
Normal and optimized Python reproduce the deterministic records byte-for-byte.

## 4. Stronger arithmetic support did not supply the next speedup

The [quadratic-support investigation](factoring-quadratic-support.md) exactly
represents the extra condition xy=N modulo M³. Its correct affine baseline has
sqrt(M) components, not M. On complete generated frontiers, four exact engines
agree on 40,120 panel queries. Identical-state caching saves only 15 of 122,376
Euclidean expansions. Stronger pruning alone does not establish cheaper search.

A growing example proves an Omega(sqrt(M)) top-level obstruction for this
specific explicit component and exact-state-cache representation. The example
has an easy explicit factorization, which is disclosed. It is a representation
lower bound, not a factoring lower bound. Different symbolic states might still
be aggregated algebraically; this experiment does not establish how to do so.

## 5. Larger confirmation and elementary factoring references

A [second frozen protocol](factoring-confirmation-protocol.md), committed before
timing at `55a3392`, tests sixteen disjoint inputs through 43 bits. The harness
and deterministic controls were committed at `6b919c3` before timing. Five
cyclic repetitions produce 340 queries. Every query completed and passed its
checker. Raw JSONL rows exactly match the final JSON. No post-timing algorithm,
cohort, budget or timeout change was made.

The prescribed cohort initially contained a formula collision. Before any
controls or timing, one separated-factor offset changed globally from 151 to
173. The protocol records the collision and every final integer. This correction
was unrelated to algorithm outcomes.

For the full sixteen-input certification workload, median sums in seconds are:

| Method | Search | Final verification | Total |
| --- | ---: | ---: | ---: |
| Count-first rank closure | 23.245981 | 0.524266 | 23.768098 |
| Exact width, cap 52 | 1.689441 | 0.127034 | 1.816475 |

The medians in each column are computed separately and need not add exactly.
Width is 13.08 times faster by the ratio of median totals. Its totals range from
1.763701 to 1.874856 seconds; rank ranges from 23.528252 to 23.866411. Width
visits 20,152 nodes versus 175,133 for rank. Both still retain their complete
certificate data, and all internal certificate work remains in search time.
The final-verification column is only the additional final check.

The practical comparison uses the twelve composites fixed by the protocol.
The four prime rows remain in the certification comparison above, but elementary
references are not asked to produce negative covers. All five methods receive
N alone and use the identical proper-factor multiplication check for positives.
The same measured research rows are reused for this twelve-input subset.

| Method | Median checked total, seconds |
| --- | ---: |
| Count-first rank closure | 15.738578 |
| Exact width, cap 52 | 1.148404 |
| Odd trial division | 0.092177 |
| Bounded Fermat with trial fallback | 0.045958 |
| Bounded Pollard rho with trial fallback | 0.001999 |

Width is about 12.5 times slower than trial division and 575 times slower than
this elementary Pollard rho reference on these composites. No rho query uses
its trial fallback. Fermat uses its fallback on four inputs in every repetition.
Width beats rank in all sixteen per-input medians, but loses to every elementary
reference on all twelve composite per-input medians. The separate family totals
and every per-input measurement are in the record.
These are small, internally specified families on one host. The references are
transparent instrumented Python implementations, not optimized libraries or
modern general-purpose factoring systems. Even with that limited comparison,
there is no demonstrated practical factoring advantage.

The confirmation controls include 5,183 searches: all five methods on N=2..1024,
both research methods on the sixteen new inputs and all references on the twelve
new composites. They establish 1,039 width node-dominance comparisons, reject
50 invalid N values, ten corrupted positives and three false reference negatives,
and exercise five malformed failure-record cases. Normal and optimized Python
produce identical deterministic outputs.

Artifacts:

- [Deterministic confirmation record](checks/factoring_confirmation_results.json).
- [Full confirmation timings and aggregates](checks/factoring_confirmation_timings.json).
- [Append-only raw query stream](checks/factoring_confirmation_timings.raw.jsonl).

## 6. Decision and next mathematical target

Retain width52 as the current checked geometric baseline. Retain direct selection
as a proved exact primitive and a modest improvement to peeling, rather than
assuming it accelerates every closure. Stop identical-state caching of the
sqrt(M) lifted components as the proposed source of a better exponent.

The ambitious open target is an exact count and witness mechanism that combines
different quadratic-parameter states without visiting all sqrt(M) components.
A possible benchmark target is O((M^(1/2-delta)+R) poly(log N)) total work for R
related queries and some fixed delta>0, including every distinct context's
preprocessing. This is an aspirational target, not a proved or empirically
supported bound. Any local result must then be charged over the whole factoring
search. The current complete-search exponent remains 1/3, and no claim of
quasi-polynomial factoring or established literature novelty follows.

## 7. Reproduction

Run from the repository root:

```sh
python3 doc/theory/checks/factoring_selection_search_controls.py --output /tmp/selection.json
python3 -O doc/theory/checks/factoring_selection_search_controls.py --output /tmp/selection-optimized.json
cmp /tmp/selection.json /tmp/selection-optimized.json
python3 doc/theory/checks/factoring_selection_search_controls.py --timings --output /tmp/selection-timings.json
```

Run timings without concurrent research computation. Exact result records are
part of CI; machine-dependent wall-clock records are preserved separately and
are not compared byte-for-byte by CI.

For the separately fixed confirmation, use the commands in its protocol. Timing
output names are exclusive to preserve earlier runs. Both timing experiments
use Python 3.15.2 on macOS 15.7.1 arm64. The research workflow reproduces all five
new deterministic control records in normal and optimized Python.
