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

## 5. Reproduction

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
