# Budgeted generation of shared scalar price certificates

Status: informal proof and exact research prototype. This establishes bounded
certificate generation and an independently checkable representation for the
additive tight-fill family. It does not establish a useful factor-region
exclusion, a faster factoring algorithm, or a novelty claim.

The earlier [tight-fill construction](factoring-tight-fill-prices.md) proves
that suitable price certificates can detect every failed exact fill, but its
sparse optimal-potential generator has an exponential worst case in the landing
count. The construction here makes a different guarantee: a chosen tick budget
bounds every attempt, and failure to certify leaves the query unresolved.

## One shared function supplies all location potentials

Assume the same tight-fill hypotheses: positive integer durations d_i<=T,
positive odd s, and T<(s+1) min_i d_i. Set

    H=2T, K=T+1, A=T+2, p=1, t=(s+1)/2,
    c_i=K-d_i, d_c(i,j)=d_i+d_j, C=sK-T.

Let E=H+max_i d_i. Suppose a finite integer-valued function P on 0..E satisfies

    P(0)<=0,
    P(tau+1)<=P(tau),
    P(tau+2d_i)<=P(tau)-1-d_i whenever tau+2d_i<=E.

Define

    V_I(tau)=P(tau),
    V_i(tau)=P(tau+d_i),
    V_G(tau)=P(tau)-A.

Use q=1, prices mu(I,i)=mu(i,G)=A and zero on all other flights, and route
potential rho(I)=0, rho(i)=A, rho(G)=2A.

**Theorem.** These are valid Proposition 3.8 price potentials on the original
MZT instance. The certified cost lower bound is

    B_price=P(H)+sA.

**Proof.** Waiting follows from monotonicity of P. The I-to-i flight requires

    P(tau+2d_i)<=P(tau)+c_i-A=P(tau)-1-d_i,

which is a stated recurrence. For i-to-I, both sides equal P(tau+d_i).
For i-to-G, both sides equal P(tau+d_i)-A. For G-to-i, the same recurrence
applies because c_i=A-1-d_i. Every required argument is at most H+d_i<=E.
For a central flight i-to-j, the recurrence starting at tau+d_i gives

    V_j(tau+d_i+d_j)
      =P(tau+d_i+2d_j)
      <=P(tau+d_i)-1-d_j
      =V_i(tau)+c_j-A
      <=V_i(tau)+c_j.

Here tau+d_i+d_j<=H implies tau+d_i+2d_j<=H+d_j<=E, including i=j.
The fixed route potentials satisfy every route inequality. The initial
conditions are P(0)<=0 and rho(I)=0. Finally, the price numerator is

    V_G(H)+t*rho(G)=P(H)-A+(s+1)A=P(H)+sA.

No noninitial location needs a nonnegative initial potential. Negative values
there are permitted by Proposition 3.8. QED.

This theorem is specific to symmetric hub durations and the additive central
table. The prototype does not accept an arbitrary central table under this
specialized representation.

## Rounded-clock generation with a hard budget

Choose an integer tick budget b>=1. Let

    Delta=ceil((E+1)/(b+1)),
    B=floor(E/Delta)<=b,
    w_i=floor(2d_i/Delta).

If Delta>2 min_i d_i, the attempt returns unavailable: it does not introduce
zero-duration negative cycles or silently exceed the budget. Otherwise w_i>=1.
On ticks 0..B compute

    D(0)=0,
    D(u)=min(D(u-1), min_(i:w_i<=u) (D(u-w_i)-1-d_i)).

Set P(tau)=D(floor(tau/Delta)). This is a finite nonincreasing step function.
For every eligible tau and i,

    floor((tau+2d_i)/Delta)>=floor(tau/Delta)+w_i.

Monotonicity of D and its recurrence therefore imply the required scalar
inequality. Equal consecutive values are merged into one interval. The budget
covers the entire extended horizon E, not just H.

The scalar value has a direct arithmetic interpretation:

    -D(floor(H/Delta))
      = max sum_j(1+d_j),
        subject to sum_j floor(2d_j/Delta)<=floor(H/Delta),

where item repetitions are allowed. Thus the generator is a rounded unbounded
packing relaxation. It uses no factors, packing oracle, solver call, enumeration
of full arithmetic assignments, or scan through the original numeric horizon.
The same scalar recurrence is the required direct packing baseline in any
performance comparison; packaging it as an MZT certificate does not make the
underlying calculation faster.

At Delta=1 the recurrence is exact: feasible multisets satisfy sum d_j<=T and
therefore have at most s items. The price gap is positive exactly when no
s-item multiset sums to T. Achieving Delta=1 can require b>=E, which is
pseudo-polynomial in the numeric input and exponential in its binary length.
For smaller budgets there is no completeness guarantee. In particular, rounding
may permit extra landings or a slightly overweight multiset, preventing a strict
bound even when the arithmetic region is empty.

## Independent verification and complexity

The implementation is [factoring_direct_price.py](checks/factoring_direct_price.py).
`generate_tight_fill` produces the shared scalar pieces. `verify_scalar` checks
only the original, unrounded mathematical inequalities: the interval partition,
initial value, waiting, and every shift 2d_i with weight -1-d_i. It does not trust
the rounded clock, DP recurrence, or claimed exclusion flag. `check_generated`
checks the fixed family metadata and rejects a claimed bound or exclusion flag
that disagrees with the verified result.

The [existing endpoint checker](checks/factoring_price_certificate.py) supplies
the partition validation and affine shift comparison. If P has J pieces, the
scalar proof takes O(J+nJ) endpoint tests. Its serialized representation has
O(n+J) integer fields, rather than a separate J-piece function at every city.
`lift_scalar` explicitly constructs the location potentials for controls;
`check_generated(full=True)` additionally checks every flight of the complete
network using the older independent verifier. The additive-only verifier also
remains available as a third cross-check.

Generation takes O(nb) integer operations and O(b) DP words, plus O(n+J) output
words, with J<=b+1. It also performs O(n) integer divisions and coefficient
construction. If input numbers have at most beta bits, DP values have
O(beta+log(b+1)) bits. A conservative schoolbook bound for generation,
serialization, and scalar verification is

    O(n(b+1)(beta+log(b+1))^2) bit operations,
    O((n+b)(beta+log(b+1))) bits of stored input, DP, and certificate.

The word bound is not a bit bound. Expanding all location potentials costs
O(nJ) words; the optional full-network cross-check costs O(n^2 J) endpoint tests.
Neither expansion is required for ordinary scalar verification.

For repeated probes, add the cost of every requested budget, including every
failed attempt. Choosing b polynomial in the factor input length makes each
probe polynomial when the direct arithmetic compiler has polynomial size, but
says nothing about how often a probe will close a region. An unchanged search
fallback is essential until a separate savings theorem is proved.

## Scope of the controls

The packing positive control d=(10,13,17), s=3, T=38 has E=93. At budget 93 the
generator uses 94 DP values, 202 item relaxations and 16 shared pieces. Its
independent scalar check uses 88 flight endpoint tests and certifies cost 80
against query cost 79. Multiplying d and T by 10^30 at the same budget uses the
same 94 DP values and 202 relaxations, with 18 shared pieces and 150 endpoint
tests, and certifies the corresponding gap 10^30. This scaling is a horizon-scan
control only: ordinary GCD normalization already simplifies that family.

These examples establish the implementation mechanism. A factor-region
exclusion, comparisons against direct arithmetic and the identical packing
recurrence, and any empirical or asymptotic advantage require separate evidence.
