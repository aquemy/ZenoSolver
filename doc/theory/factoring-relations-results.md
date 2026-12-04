# Bounded relation search: results and decision

Status: measured bounded research milestone. The proofs are informal; no new
factoring complexity bound, established novelty or practical factoring advantage
is claimed. The [prospective protocol](factoring-relations-protocol.md) fixes the
cohort and matched methods. The [theory note](factoring-relations.md) supplies the
normalization, counterexamples, completeness and recovery arguments.

## Main finding

The proposed scalar Pareto pruning is unsafe. Smaller residuals can lose a smooth
completion; identical prefix parity can hide different completed parity; even
identical completed parity can hide a nontrivial square congruence. Three explicit
counterexamples are reproduced by the controls. This rules out those pruning
rules, not every possible completion-preserving compression.

The replacement exact range join preserves every bounded relation, but it is
slower than the equally informed residue join on the fixed cohort. Reducing
residual evaluations alone is not sufficient: denominator visits and interval
searches carry substantial cost. Stop this implementation as an acceleration
candidate; retain it as a correctness reference and bounded relation collector.

## Frozen cohort results

All three methods return identical exponent assignments, relations, recovery
counts and factors for all 56 queries. The [deterministic record](checks/factoring_relation_results.json)
retains every query, selected operation categories, complete-output SHA256,
and representative square witnesses. The split is disjoint by input integer.

| Quantity | Development | Evaluation |
|---|---:|---:|
| Queries | 28 | 28 |
| Bounded relation candidates | 389 | 312 |
| Smooth relations | 189 | 156 |
| Queries yielding a nontrivial factor | 11 | 11 |
| Distinct inputs yielding a factor, out of four | 3 | 3 |
| Cartesian residual evaluations | 1,937,500 | 1,937,500 |
| Compatible-residue residual evaluations | 290,622 | 290,610 |
| Range-join residual evaluations | 389 | 312 |
| Range-join denominator groups visited | 134,213 | 134,228 |
| Range-join binary-search comparisons | 369,300 | 368,276 |

Factor-producing inputs are 899, 1517, 3127 in development and 1333, 2501,
4891 in evaluation. No query factors 10403 or 11663. These are tiny diagnostic
inputs, and query outcomes are correlated because several Q and K values share
one input. A failed bounded query does not prove primality. No supplied factors
enter search or recovery.

The collector is exhaustive within its declared exponent box and residual bound.
For odd inputs with unit factor-base primes, the implemented incremental parity
elimination processes a basis of the full dependency space. The accompanying
proof shows that this is sufficient to find some nontrivial factor if any subset
of this fixed smooth-relation collection yields one. It does not enumerate every
dependency, guarantee all factors, or guarantee that the box contains a productive
collection. Signed exponent differences and the sign of each residual matter.

## Local timing diagnostic

The [separate timing record](checks/factoring_relation_local_timings.json) contains
three cyclically reordered repetitions over all 56 queries, using Python 3.15.2
on macOS 15.7.1 arm64. Times include half-list construction, grouping, searching,
canonicalization, independent relation checking, smoothness, parity elimination
and factor recovery. Deterministic JSON serialization and test orchestration are
outside the timed routine. All methods receive identical inputs and constraints.

| Method | Median total time |
|---|---:|
| Full Cartesian pairs | 528.862 ms |
| Compatible-residue pairs | 89.785 ms |
| Exact denominator range join | 134.051 ms |

The range join takes about 1.49 times the residue join's time. Its approximately
3.95-fold gain over full Cartesian enumeration is not evidence of a new useful
factoring algorithm. The stronger residue comparator is already faster. Three
repetitions of tiny Python instances are a diagnostic, not a performance study
against compiled relation collectors, SSS, SIQS or NFS.

The operation counters cover selected high-level categories, not every executed
operation. In particular, input primality/gcd validation, dictionary operations,
canonical output sorting and some recovery arithmetic are not all counted there;
they are included in wall-clock timings. Unlike operations are never summed into
a claimed speedup. Trial-division input validation must be charged separately
in any unrestricted bit-complexity analysis.

## Reproduction and independent checks

```sh
python3 doc/theory/checks/factoring_relation_controls.py --output doc/theory/checks/factoring_relation_results.json
python3 -O doc/theory/checks/factoring_relation_controls.py --output /tmp/factoring-relations-optimized.json
cmp doc/theory/checks/factoring_relation_results.json /tmp/factoring-relations-optimized.json
```

Persisted controls include:

- 100 independently enumerated exponent boxes, 300 method comparisons and
  5,270 complete exponent assignments, including empty bases, E=0, K=0 and Q=1.
- 60 smooth-relation collections and all 8,040 nonempty subsets, checked with
  literal integer products and square roots rather than parity elimination;
  49 collections expose factors. The basis method agrees in every case.
- Three dominance counterexamples and an exact varying-denominator regression.
- Two negative residuals whose products are individually nonsquares but whose
  signed exponent differences give a valid dependency, with original-row indices.
- Eight malformed relations, nine malformed inputs and four corrupt square
  witnesses, all rejected with and without Python optimization.

Independent reviewers additionally tested 369 randomized boxes and 150 separate
signature-certificate cases. Those review diagnostics supplement the committed
controls; they are not part of the frozen performance cohort. Normal Python and
Python -O produce byte-identical deterministic records. No assertions are relied
on for verifier rejection.

Local timings are intentionally separate and nondeterministic. A fresh timing
measurement can be requested with:

```sh
python3 doc/theory/checks/factoring_relation_controls.py --timings --output /tmp/factoring-relations-timings.json
```

## Prior art and next proof obligation

Forcing a known smooth divisor and minimizing the remaining cofactor is already
part of Hittmeir's [Smooth Subsum Search](https://arxiv.org/html/2301.10529v2),
section 3. Lattice-based smooth-relation search is earlier still. The contribution
of this milestone is a precise safe bounded primitive and explicit failure modes
for the proposed pruning, not priority for the relation objective.

The next relation-search proposal must preserve productive dependencies and beat
an equally informed arithmetic collector after indexing, checking and recovery.
A promising question is whether entire blocks can be excluded by a cheap joint
arithmetic bound, rather than replacing distinct relations by a scalar winner.
Any geometric index must also be compared with established range-reporting methods.

The parallel [signature-certificate diagnostic](factoring-signature-certificate.md)
finds real exclusions beyond every pair of primes but has high generation cost.
Together these outcomes locate the bottleneck: cheap access to joint arithmetic
structure. A new theorem about affordable block bounds or low-degree modular
correlations is needed before extending these prototypes or asserting a new
pseudo-polynomial factoring algorithm.
