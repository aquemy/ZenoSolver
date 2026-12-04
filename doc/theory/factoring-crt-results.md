# Combined modular certificates: result and stopping decision

The combined modular certificate is sound and sometimes excludes regions that
individual and paired modular tests leave open. It has **not** established a
new useful factoring algorithm. Its calculation is a rounded multiple-choice
dynamic program, and the direct version has the same exclusion power with less
proof storage and no verification pass. Stop this particular generator as a
proposed factoring acceleration; retain the theorem and controls as research
infrastructure.

This is a completed bounded investigation, not completion of the broader goal
of a useful new MZT-derived factorization algorithm. The result does not rule
out other arithmetic-aware bounds or other representations.

## What was proved and implemented

The [theory note](factoring-crt-certificate.md) defines one choice from each
CRT residue group, a quotient bucket and an interval of residual sums. An
independent verifier checks every local transition. If all final envelopes miss
every modular translate of the target interval, the query has no solution.
The forward implication from true factors to this necessary modular condition
is unconditional; no factor-sum isolation heuristic is used.

For n total choices, k groups and bucket cap b, generation and verification
each use O((n+k+1)(b+1)) integer operations. The proof stores O((k+1)(b+1))
triples. Coefficient bit lengths and CRT group construction are charged
separately in the theorem and record. At unit rounding scale the grouped-sum
calculation is exact, but its numerical range can be large. Completeness for
that modular query is not completeness of factoring: surviving sums still need
the discriminant-square and parity checks.

The [direct rolling DP](checks/factoring_crt_direct_dp.py) independently computes
the same final envelopes and transition count while retaining only two layers.
This equivalence is an algorithmic limitation, not just a timing observation.
A proof wrapper can make an answer checkable; it cannot create extra pruning
power from the identical recurrence. These arithmetic certificates have not
been transferred to the existing MZT Proposition 3.8 checker or Lean.

## A real combination that separate tests miss

For N=187=11*17, consider a factor x in [5,6]. Its sum with the other factor
would have to lie in [38,42]. The modulo-3, modulo-5 and modulo-7 conditions
leave the following candidates when tested in pairs:

| Moduli | Surviving factor sums |
|---|---|
| 3 and 5 | 38 |
| 3 and 7 | 41 |
| 5 and 7 | 42 |

All three conditions together leave none. The certificate uses 18 generation
transitions, 18 verification transition tests, 10 final-envelope tests and 17
stored envelopes at budget 16. This demonstrates combined exclusion. It does
not demonstrate a factoring advantage: the factor interval contains only two
integers, and the exact CRT construction has only 12 combinations.

## Complete exploratory record

[factoring_crt_results.json](checks/factoring_crt_results.json) is reproduced by
[factoring_crt_controls.py](checks/factoring_crt_controls.py). The development
cohort uses five declared integers, three small-prime prefixes, three interval
anchors and three widths; 15 duplicate clipped queries are removed. It is not
held out, randomized performance sampling, or a preregistered experiment.

| Quantity | Result |
|---|---:|
| Distinct factor-region queries | 120 |
| Budget attempts, all retained | 480 |
| Queries with no jointly allowed modular sum | 61 |
| Such queries surviving every individual modulus | 44 |
| Those 44 excluded by at least one attempted certificate | 43 |
| False exclusions | 0 |
| Successful joint queries with fewer counted core tests than the direct interval sieve | 0 |

The last row counts generation transitions plus verification transitions and
final-envelope tests, charging all attempts through the first success. It
compares that count with direct modular-membership tests. These are different
operations, so this row is **not a runtime theorem or a wall-clock benchmark**.
It does not charge all candidate overhead and does not establish a universal
cost ordering. It supplies no positive cost evidence for these separately charged probes. The
identical direct DP independently reproduces all 480 outcomes.

Every query also records CRT combination enumeration, meet-in-the-middle,
direct trial divisions, local support construction, failed probes and actual
positive witnesses when encountered. Existence queries stop at the first
witness; they are not forced to enumerate all answers. The four budgets are
independent probes. Larger budgets do not always strengthen the result: for
N=143, x in [5,6], the modulo-(3,5,7) query is excluded at budget 5 and remains
open at budget 6 because the rounding partitions change.

## Limits of reuse at these budgets

A separate diagnostic merges the final envelopes modulo M. When their union
covers every residue, this representation cannot exclude any nonempty integer
interval. This checks all possible placements of the query, not just a chosen
sample of unsuccessful intervals.

For N=1000036000099, the following exact counts were obtained at budget 4096.
Prime prefixes start at 3; the exact CRT support count is the product of local
support sizes by CRT injectivity.

| Last prime | M | Exact CRT support size | Residues covered by envelopes |
|---|---:|---:|---:|
| 7 | 105 | 18 | 18 |
| 11 | 1155 | 108 | 108 |
| 13 | 15015 | 648 | 944 |
| 17 | 255255 | 5184 | 223750 |
| 19 | 4849845 | 46656 | 4849845 (all) |
| 23 | 111546435 | 559872 | 111546435 (all) |

Across six prefixes and five budgets, 18 of 30 envelope representations cover
all residues. Prefixes through 19 and 23 have full coverage at every tested
budget: 16, 64, 256, 1024 and 4096. Reusing those particular tables for additional
intervals cannot produce an exclusion. This is an exact diagnosis for the
stated input, representations and budgets, not an asymptotic impossibility
result for all coarse certificates. The per-query comparison does not measure
amortized reuse of the 12 partial-coverage tables. For a fixed N, modulus set,
shift and scale, generation and transition verification can be reused; the
identical direct DP supports the same reuse. Any batching comparison would
need matched preprocessing and query costs on both sides.

## Validation and prior-art boundary

The persisted controls include:

- 160 small grouped-sum problems and 919 certificate probes checked against
  literal choice enumeration; 352 unit-scale probes also check completeness.
  Generated envelopes and transition counts agree with the independently
  implemented rolling DP.
- 13 malformed certificates and six malformed generator inputs rejected;
  deliberately wider sound envelopes accepted.
- 246 CRT systems and 984 interval queries checked against literal modular
  products, including 32894 interval points and 134 supplied factor witnesses.
- 3524 residue-projection cases, 163774 literal interval points, 560 singleton
  queries, two enormous-modulus cases and seven rejected projection inputs.

The complete record is identical under ordinary Python and `python3 -O`.
These controls support the informal proofs; they are not a Lean formalization.
No production solver or certificate-checker behavior changes.

Hittmeir already formulates factor-sum CRT constraints as multiple-choice
subset sum and develops a direct meet-in-the-middle comparison in sections 5
and 6 of [Integer Factorization as Subset-Sum Problem](https://arxiv.org/html/2205.10074v2).
Scaling for multiple-choice knapsack is established in
[Lawler (1979)](https://doi.org/10.1287/moor.4.4.339). The present verifier is not
claimed to be verbatim from either source; no literature priority is asserted
for the recurrence, arithmetic formulation or independently checkable packaging.

The next proposed generator must identify what arithmetic work it avoids that
these direct algorithms still perform. Another encoding, another certificate
wrapper, or a larger budget for this recurrence is not evidence of that benefit.

## Reproduce

```sh
python3 doc/theory/checks/factoring_crt_controls.py --output doc/theory/checks/factoring_crt_results.json
python3 -O doc/theory/checks/factoring_crt_controls.py --output /tmp/factoring-crt-optimized.json
cmp doc/theory/checks/factoring_crt_results.json /tmp/factoring-crt-optimized.json
```
