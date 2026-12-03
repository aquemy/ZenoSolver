# Direct witness selection: fixed comparison protocol

This protocol is fixed on 2026-12-03 before inspecting timing results for the
new selector. Existing research code starts at `483a630`. The experiment tests
whether changing witness selection reduces the complete checked-search cost.
It does not test a new factoring exponent or establish literature novelty.

## Primary comparison

Use the existing fixed interval traversal and four methods:

1. Degree-two peeling with existing count/binary-search selection.
2. Degree-two peeling with direct selection.
3. Count-first rank-plus-four closure with existing selection.
4. Count-first rank-plus-four closure with direct selection.

The selector must return the same lexicographically ordered lattice points.
Require byte-identical root/certificate trees, divisors, cofactors and reasons
between the two selectors for each closure. Diagnostic work counters may differ.
Do not replace the independent rational-edge coverage checker. A direct
bounded-width closure will be assessed as an explicitly secondary comparator
if an exact, independently checked implementation is available before timing.
Its different certificates and traversal are not part of selector equivalence.

## Fresh cohort and accounting

For each e in {8,10,12,14,16}, let nextprime(a) be the least prime >=a, and set
p=nextprime(2^e+53), q=nextprime(2^e+211). Use four inputs:

- close balanced: p*q;
- separated balanced: p*nextprime(3*2^(e-1)+73);
- prime: nextprime(p*q+317);
- unbalanced: nextprime(2^(e//2)+47)*nextprime(2^(3*e//2)+89).

These twenty integers must be distinct and disjoint from the previous cohort.
Construction and trial-division labels belong only to the evaluator. The
algorithm receives N alone. Freeze five repetitions, cyclic method rotation,
and a 30-second per-query timeout. Run without concurrent research benchmarks.
Keep all raw repetitions, failures and timeouts. Report median sums over the
whole cohort, per-input times, nodes and selected operation counters. Do not
interpret differences within timing variability as established speedups.

Timed work includes panel construction, closure generation, factor recovery,
and final independent positive/complete-negative verification. Imports, labels
and serialization of experiment results are excluded. A prime input requires a
complete checked negative cover, not a primality shortcut.

## Correctness gates

- Exhaustive factor/nonfactor agreement for N=2..1024.
- Exact selector equivalence for the two primary closure methods, including all
  certificates and visited nodes, on exhaustive and fresh inputs.
- Independent literal lattice-point controls for direct selection, including
  removed vertical lines, negative coordinates, empty and degenerate cells,
  and large-coefficient stress cases.
- Malformed-input and mutated-certificate rejection controls.
- Identical deterministic records under normal and optimized Python.

## Decision gates

The direct implementation's complexity needs its own argument. A theorem that
an E–R integer optimizer exists does not certify a different implementation's
runtime. Record a proved abstraction theorem separately from an implemented
bound. If constants erase the gain, retain the exact primitive and null result.
If both closures improve equally, do not attribute the saving to peeling's
additional closure power. Any protocol adjustment must be recorded before its
results are inspected; changed cohorts require separate confirmation.


## Import-accounting correction

The first completed timing run included the first lazy import of the direct
selector and width comparator inside their first timed query. This violated
the stated exclusion of imports. The issue was identified before inspecting
any timing values. Preserve all 500 original rows separately in
`factoring_selection_search_with_imports_timings.json`; its recorded `excludes`
field reflects the intended protocol and is inaccurate for those first imports.
Preload both modules before the timer, then repeat the unchanged twenty-input,
five-method, five-repetition protocol. The corrected run is
`factoring_selection_search_timings.json`. Report both aggregate comparisons
and this deviation; do not discard the initial run or change algorithms,
cohort, caps, timeouts or test order in response to its results.
