# Modular signature certificates: measured results

The [certificate definition and proof](factoring-signature-certificate.md) explain
the fixed feature space, exact generator, independent checker and prospective
protocol. These small diagnostic results establish neither literature novelty
nor a useful new factoring algorithm.

## Frozen results and stopping decision

The fixed split produced 96 queries and 180 certificate attempts. Six queries
had empty integer factor-sum intervals and were rejected immediately without
certificate generation; they remain in the record. The first execution exposed
this input boundary case before producing a completed cohort record. Handling
it did not change the chosen integers, intervals, primes, degrees or thresholds.

| Quantity | Development | Evaluation |
|---|---:|---:|
| Queries including empty sum intervals | 48 | 48 |
| Certificate attempts | 92 | 88 |
| Empty modular queries surviving every single modulus | 18 | 19 |
| Such queries excluded by degree one | 11 | 12 |
| Such queries excluded by degree two | 18 | 18 |
| Empty modular queries surviving every pair of moduli | 9 | 9 |
| Such queries excluded by degree one | 2 | 3 |
| Such queries excluded by degree two | 9 | 8 |
| False exclusions | 0 | 0 |

The pairwise comparator and the descriptive minimum-obstruction-size diagnostic
were added after the first frozen results, to check whether the apparent gain
was simply a rejecting pair of moduli. They did not change certificate choices
or the development/evaluation split. The minimum obstruction size is measured
from independently enumerated signatures and is never available to generation.
A direct CRT pair filter supplies separately counted comparison work.

A concrete held-out example has N=667, x in [12,16], hence factor sum in [58,67],
and primes (3,5,7,11,13). Every one- and two-modulus test survives. Degree-one
weights (4/9,1/21,4/9,5/9,4/7) give the exact squared-sum bound 26/63<1. Thus
pairwise moment information can prove a joint exclusion that testing every pair
for emptiness does not prove. This is a sound arithmetic result, not a cost
advantage: direct sieving visits ten sums and performs 22 modular membership
tests. The certificate uses 334 rational arithmetic operations for generation
and checking alone, plus local residue and CRT moment work.

The one evaluation failure among the 19 empty queries surviving individual
moduli is N=1763, x in [10,14], sum in [140,186], with all five primes. Its exact
optimal degree-two bound is 28679536115/23404557657>1. Increasing the optimization
budget cannot help this fixed feature space: a stronger family of features or
another method is needed. The frozen protocol does not expand the degree.

In every successful attempt, rational arithmetic operations alone outnumber
the direct sieve's modular membership tests. Those different operations are not
a unit-cost speed comparison, so a separate local timing diagnostic was run.
The [timing record](checks/factoring_signature_local_timings.json) contains three
cyclically shifted repetitions across the 44 nontrivial evaluation queries,
using Python 3.15.2 on Darwin arm64. Every method rebuilds its local data for
each query. Certificates include generation and independent checking. Direct
methods include full `build_system` construction, even though the interval sieve
does not need its CRT weights. No batching or preprocessing amortization is used.

| Method | Median total over 44 queries |
|---|---:|
| Degree-one generation and independent checking | 9.855 ms |
| Degree-two generation and independent checking | 69.033 ms |
| Direct interval sieve | 0.458 ms |
| Direct CRT enumeration | 3.103 ms |
| Direct CRT meet-in-the-middle | 1.038 ms |
| Direct one-/two-modulus filter | 0.887 ms |

The two certificate paths are about 21.5 and 150.7 times the direct interval
sieve in this small local diagnostic. These timings measure these Python
implementations, not general factoring performance. The direct complete methods
also decide more queries; the pairwise filter is incomplete. Three repetitions
are a small timing check, not a publication performance study.

**Stop this naive moment-enumeration generator as an acceleration candidate.**
Retain the exact joint-exclusion example, the independence barrier and the
low-degree-separation parameter. A future algorithmic proposal must explain how
it computes useful moments or separating polynomials substantially more cheaply;
raising the polynomial degree is not evidence of that improvement. No new
pseudo-polynomial factoring bound or practical improvement has been established.

## Validation evidence

The independent controls verify 96 certificates, 552 exact moments and 1296
literal interval points, together with a full-period interval of width
1501500000000000000000000 starting at 10^80. The huge-interval bound exactly
matches the independent-density formula, with no interval traversal. Four exact
probability-model checks verify the arbitrary-density independence formula;
synthetic one- and two-weight shells verify separating polynomials. Seventeen
malformed certificate mutations and six invalid calls are rejected. A sound
nonoptimal certificate is accepted deliberately. Every cohort bound is also
checked against literal interval evaluation, and every generated optimizer
in the independent controls satisfies the independently built normal equations.

Normal Python and `python3 -O` produce byte-identical deterministic records.
The optional timing file is intentionally nondeterministic and excluded from
that comparison. Regenerate it only for an explicit new timing measurement:

```sh
python3 doc/theory/checks/factoring_signature_controls.py --timings-output /tmp/factoring-signature-timings.json
```
