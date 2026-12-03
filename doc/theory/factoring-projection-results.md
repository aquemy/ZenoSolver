# What arithmetic support buys, and what it costs

The [frozen diagnostic](factoring-projection-protocol.md), committed as
`88dbb1b` before its first run, checks 90 complete settings and 2,646 panel
contexts. Every point count, distinct-position count and curve range agrees
with a separate physical-coordinate oracle. Every actual divisor survives.
Normal and Python -O records agree byte for byte.

The [full evidence](checks/factoring_projection_probe_results.json) contains
all six inputs, all three complete partitions, every odd residue for every
fixed modulus, all empty cases and all work counters. Its settings hash is
`2dfd9c400643e760b567bdc8a6e91903a56475886184d1bcb48dd9d981d2d9ec`.

## Whole-grid observations

These are sums across distinct fixed settings, not counts for one factorization.
Each comparison uses the same curve before and after restricting its domain.

| Support | Panel contexts | Full levels | Supported levels | Reduction | Projection point-count calls |
|---|---:|---:|---:|---:|---:|
| Affine | 1,386 | 120,203 | 111,495 | 7.24% | 7,060 |
| Quadratic | 1,260 | 29,126 | 20,935 | 28.12% | 3,967 |

There are 1,122 empty affine contexts and 1,165 empty quadratic contexts.
Eleven affine and seven quadratic contexts cross from more than 52 levels to at
most 52. Some empty contexts also have no integer coordinate at all, so counting
all of them as arithmetic pruning would be misleading. The evidence records
coordinate counts separately.

The quadratic runs construct 648 lifted components and visit components 11,788 times,
with 26,149 linear floor-sum calls and 6,271 reciprocal expansions. These totals
include the extra 1,260 point-count queries used only by the diagnostic. The
per-projection counters separately record the method's own queries. These
operation categories are not interchangeable time units.

## A useful exclusion with its complete acquisition bill

For N=4,194,427, partition the balanced band [1024,2048] into four disjoint
integer blocks and use quadratic support with M=16. Across all eight odd residue
contexts, there are 512 candidate positions. Only two survive the support filter.
Their exact curve ranges contain no integer levels, while the unrestricted
ranges contain 516 levels in total. Since actual factors must have an integer
curve value, the projected certificates exclude the whole band.

Obtaining these ranges takes 107 point-count calls over 32 panel contexts.
Including 32 extra diagnostic point-count calls, the underlying engine visits
546 components and makes 1,410 floor-sum calls. It constructs 32 lifted components
and performs 16 modular inversions. This is a strong exclusion with an explicit
cost, not a demonstrated speedup against direct search or shared batching.
The band exclusion is not a primality certificate for the whole input.

## Method and review chronology

After the first diagnostic run, malformed-input controls showed that Python's
numeric equality allowed floating-point line tuples through an older validator.
The new primitive now requires integer line tuples explicitly. This is the only
protocol deviation. Every valid-input record and counter is unchanged; both
source fingerprints and the unchanged settings hash are retained in the evidence.

A tail-only variant of the projection identity was considered after that run.
It was not used in these records. Its possible reduction in component visits
remains a separate implementation proposal.

The [new certificate contract](factoring-projected-support.md) has a separately
reconstructed checker and complete proper-factor recovery within a panel. Its
bounded controls include 5,607 covers, 735 positive queries and 142 nonempty supports
with no integer level. These are local certificates. The complete research
factorers and their prior timing records remain unchanged by this primitive.

## Decision

Support restriction can strengthen the certificate. The current way of acquiring
it is the limitation: the [complete-residue acquisition bound](factoring-support-acquisition.md)
requires Omega(N^(1/4)) represented-context work to leave a sublinear fraction
of balanced candidates in its stated model. The result is about that explicit
query model, not every possible arithmetic algorithm.

The next constructive experiment instead uses small-prime filters on the
existing shared linear batches. It asks whether a modest level reduction can be
obtained with O(PQ) small-mask work, without first constructing all modular
support contexts. Its [protocol](factoring-sieved-protocol.md) was frozen before
implementation completion and timing. The known sieve ingredient is not claimed
as a new number-theoretic algorithm.
