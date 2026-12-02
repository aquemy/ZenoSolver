# Exact certificates from modular failure signatures

Status: bounded research diagnostic; informal arithmetic proof. No novelty,
practical factoring speedup, or transfer into the MZT price checker is asserted.
This work changes the bounding function, rather than compiling arithmetic into
another scheduling instance.

## Prospectively fixed diagnostic

Before the first cohort execution, the protocol is fixed in
[`factoring_signature_controls.py`](checks/factoring_signature_controls.py).
Development integers are 323, 437, 1009 and 1517; evaluation integers are 667,
899, 1013 and 1763. They are disjoint by integer, not a claim of statistical
independence. Both splits use primes (3,5,7) and (3,5,7,11,13), all degree-one
or degree-at-most-two square-free monomials, factor-interval widths two and
five, and anchors at one quarter, one half and the top of the integer square
root range. Clipped duplicate factor intervals are removed. The necessary
real factor-sum interval comes from x+N/x; its lower endpoint is rounded up
and its upper endpoint down to retain exactly the enclosed integers. Each attempt has a cap of
100000 moment residue combinations. No choice is tuned after evaluation.
The canonical protocol SHA256 is persisted with all results. This is an
internal prospective split, not an external preregistration or a representative
sample of difficult factoring inputs.

A successful exclusion requires an exact independently recomputed bound below
one. All attempts, including failures, are retained. Generation and verification
costs are charged together, by operation category. Direct interval sieving,
full CRT combination enumeration and CRT meet-in-the-middle are existence-query
baselines that stop at the first survivor. They use precisely the same modular
constraints; parity and a final discriminant-square test are not included in
any matched method. Local support construction is recorded separately. No sum
of unlike operations is interpreted as a runtime measurement.

## Certificate and soundness

Let N be coprime to the distinct odd selected primes, and I=[a,b]. Define

    b_p(s) = 1 if s^2-4N is a nonzero quadratic nonresidue modulo p, else 0.

Every factor sum s=x+y with xy=N has every b_p(s)=0, because its discriminant
is (x-y)^2. The converse is unnecessary and generally false. For selected
nonempty prime-index subsets A, put z_A(s)=product_{i in A} b_i(s). The
implementation uses all |A|<=d for d=1 or 2. For rational weights lambda_A,

    f(s) = 1 - sum_A lambda_A z_A(s),
    U = sum_{s in I} f(s)^2.

Every jointly allowed sum contributes exactly one to U; all other terms are
nonnegative. Thus the number C(I) of modular survivors satisfies C(I)<=U.
Since C(I) is an integer, U<1 proves C(I)=0 and excludes genuine factor sums.
This conclusion holds for arbitrary rational weights, whether optimal or not.

Define v_A=sum_I z_A and G_AB=sum_I z_{A union B}. Then

    U = |I| - 2 lambda^T v + lambda^T G lambda.

The Gram matrix is positive semidefinite. If X contains feature evaluations
as rows, G=X^T X and v=X^T 1, so v is in the image of G even when G is singular.
Any solution of G lambda=v minimizes U; its value is |I|-lambda^T v. Exact
RREF with zero free coordinates selects one deterministic optimizer. The
checker does not trust optimality: it recomputes the full displayed quadratic
form from the supplied weights.

Each moment is an exact count of simultaneous bad residue classes. Generation
merges CRT residues incrementally, then uses two floor divisions per progression.
Verification independently builds allowed residues as x+N/x modulo p, takes
complements, combines them using CRT idempotents, and counts progressions from
their first point in I. Neither procedure enumerates the interval. Independent
small controls instead build quadratic-square sets and enumerate every s.

## The structural parameter and an independence barrier

The useful parameter is the least degree of a polynomial that equals one at
the all-zero signature and vanishes on the interval's actual failure signatures.
A low-degree separator gives U=0. More generally, the minimum squared norm of
such a normalized polynomial measures how cheaply zero can be separated. This
is a moment-matrix interpolation quantity, closely related to a Christoffel
function; no favorable value is assumed for arithmetic instances.

For independent bad bits with probabilities q_i in (0,1), the minimum expected
squared value over all degree-at-most-d polynomials normalized to one at zero is

    1 / sum_{|A|<=d} product_{i in A} q_i/(1-q_i).

To prove this, use the orthonormal product basis made from
(b_i-q_i)/sqrt(q_i(1-q_i)). The squared norm of the evaluation vector at zero is
the denominator above. Cauchy-Schwarz gives the lower bound, attained by a
coefficient vector proportional to that evaluation vector. Multiplying by |I|
gives the independent-model benchmark for U. In degree one it is

    |I| / (1 + sum_i q_i/(1-q_i)).

For common probability q this is |I|(1-q)/(1+(k-1)q); optimal weights are
lambda_i=1/(1+(k-1)q). For unbiased bits and degree d the denominator is
sum_{j=0}^d binomial(k,j). Low degree therefore does not recover an exponential
sieve saving under independence. The diagnostic uses exact local bad densities
q_i=|B_i|/p_i for this reference. It is a model comparison, not an inequality
for finite arithmetic intervals.

The coding-theory connection is concrete: if all actual signatures occupy r
nonzero Hamming-weight layers w_1,...,w_r, then

    f(b) = product_{j=1}^r (1 - (sum_i b_i)/w_j)

separates zero using degree r. For a single nonzero weight layer, degree one is
already exact. The controls include synthetic one- and two-layer supports to
verify this mechanism; these examples are not factoring achievements. The
cohort records observed weight layers, distinct signatures, Gram rank and the
ratio to the independent-model bound, without using literal signatures to
choose or generate certificates.

## Costs and limits

For k primes and degree d, there are m=sum_{j=1}^d binomial(k,j) features and
moments for subsets of size at most 2d. If B_i is the bad residue set, the
unreduced moment construction can enumerate

    T = sum_{A needed, A nonempty} product_{i in A} |B_i|

CRT tuples, plus their construction overhead. Generation uses O(m^3) rational
operations for RREF. Verification uses O(m^2) rational operations after its own
moment construction. Rational numerator and denominator bit sizes matter;
operation counts are not bit-complexity bounds or timings. Exact input interval
endpoints enter floor-count bit costs even though the interval width is never
scanned. The implementation is deliberately capped at eight odd primes at most
97 and degree two, not presented as an unrestricted solver.

A checker can be cheaper than rational optimization, but still costs more than
using an already computed decision without a proof. A useful algorithm would
need a family theorem about low-degree separation and generation costs that
beats matched direct arithmetic. This milestone does not supply that theorem.
The stopping rule forbids expanding degree merely to recover known expensive
exact enumeration.

The squared-majorant optimization is classical Selberg sieve in spirit;
see Green and Tao, Appendix section 8 of
[Restriction theory of the Selberg sieve, with applications](https://www.numdam.org/item/10.5802/jtnb.538.pdf).
The arithmetic CRT factor-sum formulation and meet-in-the-middle baseline
already appear in Hittmeir, sections 5 and 6 of
[Integer Factorization as Subset-Sum Problem](https://arxiv.org/html/2205.10074v2).
Neither the generic connection nor its proof packaging establishes priority.

## Reproduce

```sh
python3 doc/theory/checks/factoring_signature_controls.py --output doc/theory/checks/factoring_signature_results.json
python3 -O doc/theory/checks/factoring_signature_controls.py --output /tmp/factoring-signature-optimized.json
cmp doc/theory/checks/factoring_signature_results.json /tmp/factoring-signature-optimized.json
```

## Measured outcome

The fixed cohort, local timings and stopping decision are recorded separately in
[the signature-certificate results](factoring-signature-results.md). The prototype
has sound additional joint exclusions but no measured acceleration over the
matched direct arithmetic baseline.
