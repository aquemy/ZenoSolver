# Why higher degree alone does not improve the uniform batching estimate

Status: independently reviewed informal calculation for a specified sufficient
upper-bound model. This is not a lower bound on factoring or on the actual
ranges of polynomial certificates. It changes no implemented method or frozen
experiment.

The exact-curve result raises a natural question: does increasing polynomial
degree improve the global exponent? Within the same Taylor/LLL estimate and
explicit shared-batch cost model, the answer is no. The exponent certified by
that analysis is smallest at degree one. This identifies the estimate that must
be strengthened; it does not exclude exceptional small ranges.

## Model and local bound

Fix M=2 and a degree d>=1 independent of N. Use

    g(u,v)=a+sum_{j=1}^d b_j u^j+e v

in the canonical suffix coordinates of the
[hyperbola certificate](factoring-hyperbola-closure.md). Require g to be a
multiple of M on true factor pairs. For d>=2, the coefficientwise conditions
are a=eC, b1=eB, b2=e lambda, and b_j=0 for j>=3, modulo two. The nonconstant
coefficient lattice has determinant 2^d. For d=1, take b1 and e even, giving
determinant four. These indices are independent of N at fixed d.

In a dyadic slab with x comparable to X, a physical interval of diameter
Delta_X has coordinate radius U=O(Delta_X). Expand v_hyp to degree d about
its midpoint. Its exact geometric-series remainder is

    R_d(s)=(-1)^(d+1) N M^(d-1) s^(d+1)
           / [x0^(d+1)(x0+M s)].

Thus |R_d|<=W with W=O_d(N Delta_X^(d+1)/X^(d+2)). The Taylor shear followed
by weights U,U²,...,U^d,W has determinant

    U^[d(d+1)/2] W.

Fixed-dimensional LLL supplies a vector whose norm is at most a d-dependent
constant times the (d+1)-st root of the weighted lattice determinant. Bounding
the polynomial's variation by the sum of its weighted coefficients gives

    K_X = O_d(1 + N^[1/(d+1)] Delta_X^[(d+2)/2]
                   / X^[(d+2)/(d+1)]).                    (1)

This is a sufficient bound on the number of integral levels. It can be loose.
Generation and exact fixed-degree range/root operations cost poly(log N) per
panel, with constants and polynomial powers allowed to depend on fixed d.
There is no claim uniform in growing d.

Recovery does not hide an identically zero factor curve. After multiplying
g=kM by D(u)=r+Mu and substituting the hyperbola, its equation is

    H_k(u)=D(u)(a-kM+sum b_j u^j)-e(C+Bu+lambda u²)=0.

If H_k were identically zero, evaluation at u=-r/M would give eN/M²=0. Since
N>0, e=0, then all b_j=0 and a=kM, violating the nonconstant requirement.
Consequently each level has at most d+1 integer roots. This fact alone does
not authorize enumerating all S levels in a square-root batching claim.

## Full coverage and the shared-batch model

Subdivide every original dyadic interval into at most J relative bins, using
the exact integer partition from [global batching](factoring-global-batching.md).
Then Delta_X<=X/J. Small slabs become singletons, with O(J) total such checks.
The total number of panels is P=O(J log N).

Relative bins are essential to this accounting. Using a common physical
width Delta and trial-dividing everything below Delta would add a term that
can exceed the stated bound. Substitution into (1) gives

    K_X = O_d(1 + N^[1/(d+1)] X^[(d+2)(d-1)/(2(d+1))]
                   / J^[(d+2)/2]).                        (2)

The X exponent is nonnegative for d>=1. The largest slab X~sqrt(N) therefore
controls the uniform upper bound. Summing all panels gives

    S = O_d((J + N^A J^(-d/2)) log N),
    A = (d²+d+2)/(4(d+1)).                                (3)

Now explicitly assume a complete shared-batch implementation with cost
P+sqrt(S), up to logarithmic factors, including preparation, order handling,
exact-match recovery and negative checking. It must keep level intervals
compact rather than perform O(S) preparation. The existing linear kernel
provides the concrete example; arbitrary higher degrees are not implemented
here. A Fermat transform of fixed-degree physical polynomials is compatible
with a common step after clearing fixed powers of M, but that observation is
not a measured implementation.

The resulting numeric majorant, ignoring logarithmic factors, is

    J + N^(A/2) J^(-d/4).

The sqrt(J) part from (3) is dominated by J. Choosing J to balance the displayed
terms gives

    J=N^E_d,
    E_d=(d²+d+2)/(2(d+1)(d+4)).                            (4)

| Fixed degree d | Optimized exponent in this model |
|---:|---:|
| 1 | 1/5 |
| 2 | 2/9 |
| 3 | 1/4 |

For every integer d>=1,

    E_d-1/5 = (3d-2)(d-1) / [10(d+1)(d+4)] >= 0.

Thus choosing a larger fixed degree cannot improve the exponent obtained by
optimizing this sufficient-bound analysis. This is a statement about the
analysis, not an assertion that its upper bound is attained by hard inputs.

## What remains outside the model

Actual exact ranges, adaptive degrees, different monomial sets, stronger
arithmetic support, shared implicit covers and different batching designs
remain outside this conclusion. Determinant growth alone proves no lower
bound on any of them. The practical result that curve generation loses time
is a separate [measurement](factoring-global-results.md), not evidence for an
asymptotic impossibility theorem.

There is also a concrete algebraic refinement left unimplemented. For integer
u, all positive powers u^j are congruent to u modulo two. Functional congruences
therefore need only

    a=eC,     sum b_j=e(B+lambda)   (mod 2),

giving a nonconstant coefficient lattice of determinant two at every degree.
The quotient polynomial may then be integer-valued without having integral
monomial coefficients; clearing its fixed denominator restores exact root and
range operations. This changes constants at fixed degree, not the exponent
in (4). It is an elementary possible refinement, not a claimed novel result
or a change to the frozen coefficientwise generator.

The focused question is whether some stronger arithmetic structure or cheaply
recognizable exceptional range can improve total cost beyond (3), including
all failed discovery attempts and complete coverage.
