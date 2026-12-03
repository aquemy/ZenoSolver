# Cheap generation and screening of curve certificates

Status: a fixed candidate policy and proved enclosure formulas. The policy is
implemented in [the cheap curve module](checks/factoring_cheap_hyperbola.py).
This note supplies no timing result or
factoring exponent improvement. Rational Bernstein range bounds are established
prior art. The proposed contribution to this code is avoiding lattice reduction
and most exact range computations before a certificate has a chance to close.

## 1. Four candidates, with no lattice reduction

Use the canonical panel and notation from
[the exact-curve certificate](factoring-hyperbola-closure.md). In particular,

    x=r+M u,  y=y0+M lambda u+M² v,
    v=q0+q1 u+q2 u²  (mod M)

at every actual factor pair. Let lo and hi be the extreme integer u coordinates.
Handle an empty or singleton coordinate interval by the existing direct rule.
Otherwise define

    u0=(lo+hi)/2,       U=(hi-lo)/2,
    x0=r+M u0,         x_min=r+M lo,
    v0=[N/x0-y0-M lambda u0]/M²,
    v1=-N/(M x0²)-lambda/M,       v2=N/x0³,
    W=NM U³/(x0³ x_min).

For real s in [-U,U], the exact identity is

    v_hyp(u0+s)=v0+v1 s+v2 s²+R(s),
    R(s)=-NM s³/[x0³(x0+M s)],       |R(s)|<=W.             (1)

For a rational target t and integer residue rho, let

    round_residue(t,rho,M)
       =rho+M floor((t-rho)/M+1/2).

This selects a nearest integer in rho+M Z, with ties toward the larger integer.
Residue representatives can be taken in [0,M). Use the fixed positive values

    d in {1,2,4,8}.                                          (2)

For each d, construct

    c=round_residue(-d v2,             -d q2 mod M, M),
    b=round_residue(-2u0 c-d v1,       -d q1 mod M, M),
    a_residue=-d q0 mod M,
    a=a_residue-M floor((a_residue+b u0+c u0²+d v0)/M+1/2).   (3)

The final centering follows the existing generator: its ties select the smaller
a. The c and b ties follow round_residue and select the larger coefficient.

The polynomial g=a+bu+cu²+dv is nonconstant because d is positive. Its three
coefficient congruences imply g=0 modulo M at all actual factor pairs, exactly
as required by the existing certificate. No short-vector claim is made for
these choices. All four coefficients are computed before screening; failed
candidates still count as work.

For later use, define

    g0=a+b u0+c u0²+d v0,
    e1=b+2u0 c+d v1,       e2=c+d v2.

The rounding rule gives |g0|, |e1|, |e2| <= M/2. This elementary guarantee can
be weak on a large interval. It is not the determinant bound supplied by LLL.
The choices in (2) are a small fixed search policy, not a theorem that these
four multipliers suffice whenever a curve certificate exists.

## 2. A Taylor enclosure with a constant number of operations

**Proposition 1.** Every real u in [lo,hi] satisfies h(u)=g(u,v_hyp(u))/M in
[T_low,T_high], where

    T_low =[g0-|e1|U+min(0,e2 U²)-|d|W]/M,
    T_high=[g0+|e1|U+max(0,e2 U²)+|d|W]/M.                  (4)

**Proof.** Equation (1) gives

    M h(u0+s)=g0+e1 s+e2 s²+d R(s).

The linear term lies in [-|e1|U,|e1|U], the quadratic term in
[min(0,e2 U²),max(0,e2 U²)], and the last term in [-|d|W,|d|W].
Adding these intervals and dividing by positive M proves the claim.

The center in (4) is the unscaled value g0. If an implementation instead stores
h0=g0/M, it must add the error terms divided by M to h0; it must not divide h0
by M again. Half-integral u0 and U are retained exactly.

The width of (4) is

    [2U|e1|+U²|e2|+2|d|W]/M.                                (5)

The actual integer-curve range may be smaller, so failure of this bound must
not reject a candidate before the second enclosure has been computed.

## 3. Four rational values enclose the exact cubic quotient

The coefficient congruences give the integral cubic P from the existing note,
with h(u)=P(u)/(r+Mu). Put

    T=hi-lo,        x_left=r+M lo,        H=M T,
    P(lo+T t)=p0+p1 t+p2 t²+p3 t³.

The p_i are integers. For example, if P(u)=A0+A1 u+A2 u²+A3 u³, then

    p0=P(lo),
    p1=T(A1+2A2 lo+3A3 lo²),
    p2=T²(A2+3A3 lo),
    p3=T³ A3.

**Proposition 2.** The real range of h over [lo,hi] lies between the minimum
and maximum of the four rational numbers

    z0= p0 / x_left,
    z1=(3p0+p1)/(3x_left+H),
    z2=(3p0+2p1+p2)/(3x_left+2H),
    z3=(p0+p1+p2+p3)/(x_left+H).                            (6)

**Proof.** Write B_i(t)=binom(3,i)t^i(1-t)^(3-i). The numerator's coefficients
in this basis are p0, p0+p1/3, p0+2p1/3+p2/3, and p0+p1+p2+p3. The denominator
x_left+Ht has coefficients w_i=x_left+iH/3, all strictly positive. Therefore

    h(lo+Tt)=sum_i [w_i B_i(t)/(x_left+Ht)] z_i.

The four bracketed weights are nonnegative and sum to one on [0,1]. Thus h
is a convex combination of the four scalar values in (6), proving the bound.

This is the univariate cubic/affine specialization of the rational Bernstein
range enclosure in [Narkawicz, Garloff, Smith and Muñoz (2012), Theorem 3.1,
*Bounding the Range of a Rational Function over a Box*, Reliable Computing 17,
34–39](https://www.reliable-computing.org/reliable-computing-17-pp-034-039.pdf).
The general range-enclosure principle is not new. The assertion here concerns
scalar values; it does not assert that the graph lies in the convex hull of
points (i/3,z_i).

For an implementation, each z_i can be stored as an integer numerator and a
positive denominator. Cross multiplication orders the values exactly; integer
floor and ceiling then avoid floating point. Fraction normalization is also
valid, but its gcd work must be included.

## 4. Combine the bounds, then compute one exact range

Let B_low=min z_i and B_high=max z_i. Define

    low=max(T_low,B_low),       high=min(T_high,B_high),
    C=max(0,floor(high)-ceil(low)+1).                         (7)

Both intervals contain every real value of h, so their intersection does too.
It is nonempty on a nonempty coordinate interval. An empty intersection in
exact code indicates an invalid input or an implementation error, rather than
a mathematical rejection of the panel.

**Corollary.** The exact integer-coordinate certificate has at most C levels.
In particular, if C<=cap, the existing exact range computation must produce a
certificate with at most cap levels.

To prove this, the exact minimum is at least low and the exact maximum is at
most high. Their inclusive integer interval is therefore a subset of the
inclusive integer interval in (7). This remains true when C=0 or an enclosure
endpoint is an integer. No width-only rounding convention is needed.

The proposed fixed policy is:

1. Generate all four candidates in (2)–(3).
2. Compute both enclosures for each candidate. Do not reject after Taylor alone.
3. Select the candidate minimizing the tuple
   `(C, high-low, coefficient_bit_length_sum, (a,b,c,d))`.
4. If its C exceeds 52, return unresolved without an exact curve-range query.
5. Otherwise call the existing exact integer-curve range routine for this one
   candidate, emit the unchanged certificate format, and use the existing
   independent checker and factor recovery.

The integer-level bound, not just real interval width, is the primary score.
Selecting by this score does not guarantee the best actual range among the four
candidates. It guarantees one exact range query after a successful screen and
none after a failed screen. The certificate continues to record the exact
integer-coordinate range, not the larger screening interval.

The following helper specifies (6) independently of the panel representation:

```python
from fractions import Fraction

def cubic_ratio_enclosure(p, x_left, H):
    # p are coefficients after u=lo+T*t, in increasing degree order.
    if len(p) != 4 or x_left <= 0 or H < 0:
        raise ValueError("invalid positive-denominator cubic quotient")
    p0, p1, p2, p3 = p
    controls = (
        Fraction(p0, x_left),
        Fraction(3*p0+p1, 3*x_left+H),
        Fraction(3*p0+2*p1+p2, 3*x_left+2*H),
        Fraction(p0+p1+p2+p3, x_left+H),
    )
    return min(controls), max(controls)
```

This is a specification snippet, not an alternative checker implementation.
Production input/type validation and the panel congruences remain necessary.

## 5. Exact cost and limits

Let L bound the input bit length of the canonical panel, including N, M, r and
its endpoints. The policy uses a fixed number of arithmetic operations on
O(L)-bit integers and rationals. Setup includes one modular inverse for a
general suffix M; in the intended M=2 policy that inverse is trivial. There is
no loop over the coordinate interval, denominator size, or level count during
screening. With A(L) bounding multiplication, division and gcd normalization
on O(L)-bit integers, screening costs O(A(L)) for fixed M=2 and uses O(L) bits
of working storage. This is a constant operation count, not constant bit time.

A successful screen still pays for one exact range computation, independent
verification, and cubic recovery. The existing fixed-degree finite-difference
range procedure uses O(log(hi-lo+2)) polynomial evaluations, with arithmetic
and rational normalization charged. Recovery is proportional to the number of
levels, at most 52 under this policy. Whole-search comparisons must also charge
all failed screens and any additional tree nodes caused by missing certificates
that the LLL generator would have found.

This policy has no uniform success theorem comparable to LLL. The rounding
bounds only give the conservative width guarantee

    width(h) <= U+U²/2+2|d|W/M.

Useful behavior therefore requires small actual rounding errors or tighter
Bernstein bounds. Neither screen failure nor failure of all four candidates
implies that no small curve certificate exists. Retaining the complete width
search fallback preserves completeness, without improving its established
worst-case exponent.

## 6. Why continued fractions are deferred

There is a natural one-dimensional approximation subproblem. Write

    c=M j-q2 d,
    e2=M(j+theta d),       theta=(v2-q2)/M.

A rational approximation p/d to theta gives j=-p and a small quadratic error
e2. It does not, by itself, control the separate centered linear error

    e1=b+2u0 c+d v1.

Rounding b leaves a possible error as large as M/2. Enlarging d also enlarges
the Taylor remainder contribution |d|W. Thus a good curvature approximation
alone is insufficient for a small certificate, even when it is easy to find.
This is not an impossibility result for continued fractions or simultaneous
approximation. It explains why the first test uses four fixed multipliers and
a rigorous screen instead of an additional adaptive approximation search.

A later continued-fraction policy would need a fixed denominator budget, a
charged stopping rule, and the same two enclosures. Its coefficientwise error,
linear residual, remainder, and total generation cost must all be measured.
Adding more convergents after seeing benchmark failures would define a new
policy and require a separate frozen comparison.

## 7. Restrictions on nonlinear candidates

[The curvature note](factoring-curve-curvature.md) proves a restriction on the
entire four-monomial certificate family. Four equally spaced coordinates give
an exact lower bound on its range. For fixed M and a balanced band, every
nonzero quadratic coefficient requires a panel width O_K(N^(1/6)) at a fixed
level cap. This obstruction holds for arbitrarily large d. A nonlinear-only
cover of a dense set of candidate integers in the balanced band also has batching estimate
P+sqrt(sum_i K_i)=Omega(N^(1/4)) under that note's explicit coverage and charge
assumptions. That aggregate bound also holds for arbitrary finite coordinate
supports, overlapping images and different moduli: fragmentation alone does
not evade it. Mixed covers containing linear c=0 certificates remain outside
that conclusion.

A separate three-point identity requires large d on some balanced panels.
That magnitude requirement alone is not a reason to prioritize large-coefficient
generation: such coefficients cannot defeat the four-point range restriction.
Any later approximation policy must target domains where a useful nonlinear
certificate remains possible. To improve the nonlinear-only batching exponent,
a support restriction must establish that fewer physical candidates require
coverage, not merely divide the same candidates into disconnected sets.

## 8. Falsifiable controls before timing

- Compare both enclosures with literal rational values at every coordinate of
  bounded signed intervals, and with the existing exact range on larger panels.
- Include half-integral centers, negative coefficients, integer enclosure
  endpoints, empty/singleton domains, and a zero-level certificate.
- Verify that a successful screen never has more exact levels than its bound.
- Exercise examples where Bernstein accepts after Taylor alone fails, and the
  reverse; check that the intersection is used before the rejection decision.
- Guard the LLL and exact range routines: rejected screens must call neither;
  accepted screens make at most one generator range query.
- Compare every recovered divisor with independent physical enumeration on
  bounded panels, and retain rejected or unresolved cases in the totals.

The full-cost matched comparison is now complete. Its
[results](factoring-inexpensive-results.md) show that the screened policy
improves the earlier thirteen-candidate curve policy but still loses to
width-only search on this cohort. Cheaper certificate generation has not yet
produced a complete-search advantage over width. No novelty claim follows from
this comparison.
