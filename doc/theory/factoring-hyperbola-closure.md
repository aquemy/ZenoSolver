# Factor certificates on the exact hyperbola

Status: implemented exact local primitive, informal proofs, independently
reviewed algebra, deterministic controls, and a strict separation between two
certificate contracts. No new general factoring exponent or practical speed
claim follows from this note. The separation family is deliberately easy to
factor by an integer cube root.

The previous [quadratic certificate](factoring-quadratic-closure.md) bounded a
polynomial over an entire rational triangle. For factoring, it is enough to
bound that polynomial at the actual curve `xy=N`, at integer suffix coordinates.
The smaller domain can have a much smaller range. We can compute its exact range
without visiting those coordinates, then recover all represented proper divisors
from a bounded number of cubic equations.

## 1. The contract covers every proper divisor in an interval and suffix

Let N be odd, M a power of two with M>=2, and r an odd integer with 0<r<M.
Use the canonical suffix lattice

    x=r+M u,
    y=y0+M lambda u+M² v,
    (xy-N)/M²=C+B u+lambda u²+(r+M u)v,
    C=(r y0-N)/M²,       B=(r lambda+y0)/M.

Its construction makes C and B integers. Every factor pair with x congruent to
r modulo M belongs to this lattice. In particular every such factor pair has

    v = -r⁻¹(C+B u+lambda u²)  (mod M).

For a nonconstant integer polynomial

    g(u,v)=a+b u+c u²+d v,

require

    r a=d C,     r b=d B,     r c=d lambda       (mod M).       (1)

These sufficient congruences make g a multiple of M on all true factor pairs.
They are the same coefficientwise conditions used by the previous certificate;
we do not enlarge the coefficient lattice using null polynomials modulo M.

The supplied physical interval [left,right] determines

    lo=ceil((left-r)/M),       hi=floor((right-r)/M).

On the exact curve put

    v_hyp(u)=[N/(r+M u)-y0-M lambda u]/M²,
    h(u)=g(u,v_hyp(u))/M.                                      (2)

The certificate lists every integer between the exact minimum and maximum of
h over integer lo<=u<=hi. At every true divisor in this interval and suffix,
h(u) is an integer in that list. The certificate thus covers all proper first
divisors, including composite divisors. It neither asserts nor needs coverage
of every modular-support point in the triangle.

The certificate format has `kind="hyperbola-only"`. This explicit distinction
prevents a factor-curve certificate from being used as an empty-support or
support-count certificate. An empty level list excludes represented divisors;
it does not prove that the triangular modular support is empty. Empty integer
coordinate domains also receive an empty list. A singleton domain receives a
simple nonconstant polynomial and needs no lattice reduction.

## 2. Exact ranges from a cubic finite difference

Let D(u)=r+M u, which is positive throughout the physical interval, and define

    P(u)=[D(u)(a+b u+c u²)-d(C+B u+lambda u²)]/M.              (3)

By (1), P is an integral polynomial of degree at most three. Direct substitution
in (2) gives h=P/D. The sign of h(u+1)-h(u) is the sign of

    Q(u)=P(u+1)D(u)-P(u)D(u+1).                              (4)

The degree-four terms cancel, so Q has degree at most three. Each constant-sign
run of Q on the integer interval [lo,hi-1] makes h monotone on its adjacent
integer coordinates. Its minimum and maximum therefore occur among lo, hi,
and the two adjacent endpoints of each run. We evaluate h at just those
coordinates using exact rational arithmetic.

The existing finite-difference sign primitive finds those runs by recursively
partitioning according to the sign of Q(u+1)-Q(u), whose degree is lower. It
uses binary search on each monotone interval. At fixed degree three, the number
of runs is bounded, and the number of polynomial evaluations is
O(log(hi-lo+2)). There is no coordinate scan, divisor enumeration, floating-point
root finder, or real-algebraic-number representation.

The checker reconstructs a different expression directly from physical x,y
coordinates. Write

    A(u)=M²(a+b u+c u²)-d(y0+M lambda u).

Then h=[A+dN/D]/M³, and its finite-difference sign is the sign of

    Q_check(u)=D(u)D(u+1)[2M²c u+M²(c+b)-dM lambda]-dNM.       (5)

The checker expands (5) independently of (3)-(4), obtains its sign intervals,
and evaluates (2) directly. It also reconstructs C and B and verifies (1).
It trusts neither the generator's claimed range nor its LLL calculation.

The two paths share exact integer/rational arithmetic, panel validation, and
the previously tested finite-difference sign primitive. They are separate
algebraic checking paths, not independent software stacks or a formal proof.

## 3. A bounded number of levels gives complete cubic recovery

For each listed integer k, solve

    P(u)-kD(u)=0,             lo<=u<=hi.                      (6)

This polynomial is nonzero. To see this, multiply (6) by M and compare
coefficients under the contrary assumption that it vanishes identically.
The leading coefficient gives c=0. The next two coefficients give
Mb=d lambda and M²(a-kM)=d y0. The constant coefficient then gives
dN/M²=0. Since N>0, this forces d=b=c=0 and a=kM, contrary to the nonconstant
condition.

Each level has at most three integer roots. The same fixed-degree sign
machinery finds every integer root without scanning the numeric interval.
For every root, recovery checks x=r+M u, 1<x<N, N mod x=0, and membership of
(x,N/x) in the original panel. All true represented divisors survive those
checks; spurious roots do not. With T levels, at most 3T candidate roots need
final physical checks.

Both certificate verification and recovery have bit complexity polynomial in
the encoded panel and certificate size, times T for recovery. The statement is
about binary input lengths: it does not hide a scan of the coordinate radius.
The rational LLL implementation used by generation includes normalization and
gcd work, so its fixed-dimensional cost is stated as polynomial bit complexity,
not as a linear count of unit-cost integer operations.

## 4. Thirteen candidates from a quadratic Taylor shear

The implementation exports `close_panel_hyperbola(panel, cap=52)`,
`verify_hyperbola_cover`, and `recover_hyperbola_factors` in
[`factoring_hyperbola_closure.py`](checks/factoring_hyperbola_closure.py).
The candidate generator is also exposed as `candidate_coefficients`.

For a nonsingleton integer coordinate interval let

    u0=(lo+hi)/2,       U=(hi-lo)/2,
    x0=r+M u0,         x_min=r+M lo.

For s=u-u0 the exact Taylor identity is

    v_hyp(u)=v0+v1 s+v2 s²+R(s),
    v1=-N/(M x0²)-lambda/M,       v2=N/x0³,
    R(s)=-NM s³/[x0³(x0+M s)].

Hence |R(s)|<=W with

    W=NM U³/(x0³ x_min).                                    (7)

Write q(u)=q2 u²+q1 u+q0 modulo M for the support polynomial.
The valid nonconstant coefficient vectors (b,c,d) have the basis

    (M,0,0),   (0,M,0),   (-q1,-q2,1),

of determinant M². Apply the real weighted shear

    (b,c,d) -> (U(b+2u0 c+v1 d), U²(c+v2 d), W d).           (8)

Its determinant is U³W, so the weighted lattice has determinant M²U³W.
The implemented exact delta=3/4 LLL reduction retains integral coefficient
preimages. It tries every nonzero combination of the three reduced vectors
with coefficients in {-1,0,1}, identifying opposite signs. This gives exactly
13 candidates. It chooses a modulo M using (1), shifts a by a multiple of M
to put its value at the expansion point near zero, evaluates each candidate's exact integer-curve range, and
selects the smallest level count. Range width, coefficient bit length, and
lexicographic coefficient order break ties deterministically.

This policy is a bounded generator, not an optimizer over all polynomials.
It evaluates all 13 candidates and accepts at most 52 levels in the fixed
default protocol. It never calls the panel's count, select, or support oracle.

For a weighted vector z in (8), the variation of g is at most

    2|z1|+|z2|+2|z3| <= 3||z||.

The first LLL vector in dimension three has norm at most
sqrt(2)(M²U³W)^(1/3), and it is among the candidates. Therefore the generated
level count K satisfies the sufficient bound

    K <= 1+3sqrt(2)(U³W/M)^(1/3)
      = 1+3sqrt(2)[N U⁶/(x0³ x_min)]^(1/3).                 (9)

The actual exact range can be much smaller. Equation (9) is an upper bound
from this construction, not a characterization of successful panels.

## 5. One curve level versus arbitrarily many triangle-range levels

This section compares contracts for the same restricted four-monomial
polynomials. The triangle contract includes every integer between the real
triangle extrema. We do not claim that all those levels contain discrete
modular-support points.

For any integer U>=4, set

    P=64U³+1,        N=P(P²+8),        M=2,        r=1,
    left=P-2U,       right=P+2U,       u0=(P-1)/2.

Here y0=1 and lambda=1. Use

    g(u,v)=-(3P²-3P+8)/4 + ((3P-1)/2)u - u² + v.            (10)

Its coefficients are integers and satisfy (1). For s=u-u0, direct algebra gives

    g(u,v_hyp(u))/2 = -s(s²+2)/(P+2s).                       (11)

Since |s|<=U, P=64U³+1, and 2U³+6U<P,

    |g(u,v_hyp(u))/2| <= U(U²+2)/(P-2U) < 1/2.

Thus the exact-curve certificate contains only level zero. Equation (11)
vanishes exactly at the integer coordinate s=0, and recovery returns the proper
divisor P.

Now consider any nonconstant integer g=a+bu+cu²+dv satisfying (1), and its full
real-triangle range:

- If c is nonzero, restrict g to the upper chord of the triangle. There v is
  affine in u, and u runs from u0-U to u0+U. The average of the two endpoint
  values minus the midpoint value is cU². Therefore the range of g is at least
  |c|U², regardless of b and d.
- If c=0 and d is nonzero, use the vertical segment at physical x=P. Its height
  in v coordinates is exactly

      2NU²/[(P-2U)(P+2U)²] >= U².

  The inequality follows from N>P³ and
  (1-z)(1+z)²<2 for z=2U/P in (0,1). The range of g is therefore at least
  |d|U².
- If c=d=0, congruence (1) makes the nonzero b an even integer. The u interval
  has length 2U, so the range of g is at least 4U.

Consequently every such nonconstant polynomial has

    range(g/2) >= min(U²/2, 2U) = 2U.

A closed real interval of length at least the integer 2U contains at least 2U
integers. Every triangle-range certificate of this form therefore requires at
least 2U levels, while (10) needs exactly one level on the exact hyperbola.
This lower bound concerns every admissible coefficient choice in this class,
not only the implementation's 13 candidates. For the matched M=4 suffix, the
same argument gives at least U levels when U>=16, because the u coordinate and
v coordinate scale by factors two and four respectively.

This is a strict certificate-power separation. It is not a difficult factoring
family: for P>=3,

    P³ < N=P³+8P < (P+1)³,

so the integer cube root of N already gives P. No factor neighborhood, suffix,
or hard-instance claim should be inferred from the experiment. Even the
interval center is discoverable from N by that easy baseline.

## 6. What the construction does and does not change

The use of short lattice polynomials and integer root recovery belongs to the
established small-root toolkit. Coppersmith's primary paper describes rational
lattice reduction and the conversion of modular relations into integer
polynomial equations; those general ingredients are not novelty claims here.
See [Coppersmith, 1997, sections 2-6](https://link.springer.com/content/pdf/10.1007/s001459900030.pdf).
Our checked local object is the exact integer range of a rational function
P(u)/(r+Mu), together with a bounded list of integral quotient levels.

Two independent low-range polynomials do not by themselves give a better
factor-recovery bound. Eliminating v between g1=k1M and g2=k2M gives a quadratic
in u for each pair of levels, provided their nonconstant coefficient vectors
are independent and their v coefficients are not both zero. This gives at most
2T1T2 candidate roots, whereas either single certificate already gives at most
3 min(T1,T2) roots. If both v coefficients vanish, each certificate is already
univariate. An improvement would require an additional way to avoid enumerating
level pairs or to certify their feasible subset compactly.

The uniform estimate (9) also does not give a better full-cover exponent. For
fixed M, a physical panel of width Delta around x~X has

    K=O(1+N^(1/3) Delta²/(M² X^(4/3))).

On a balanced slab X~sqrt(N), constant K permits Delta=O(N^(1/6)), up to
constants depending on the fixed level budget. A flat full cover can therefore
use O(N^(1/3)) panels under this sufficient condition. This is not a lower
bound on actual certificates, whose exact ranges may be smaller.

Even the proposed shared exponent-progression batching model does not improve
its uniform estimate merely by replacing lines with these quadratic curves.
For fixed M on the balanced slab, let P_count=O(sqrt(N)/Delta) and let S be the
sum of the level counts. The bound above gives

    S=O(P_count+N^(1/6) Delta).

If an implementation achieved cost sqrt(S)+P_count up to logarithmic factors,
balancing these terms gives Delta=N^(5/18) and cost N^(2/9). This model is worse
than the already studied linear N^(1/5) batching route. It is an upper-bound
calculation for the stated model, not a general impossibility result. A useful
advance must come from systematically smaller observed ranges, a stronger
arithmetic condition, or additional batch compression, with full interval and
suffix coverage charged.

## 7. Reproducible controls

Run from the repository root:

    python3 doc/theory/checks/factoring_hyperbola_closure_controls.py --output /tmp/hyperbola-controls.json
    python3 -O doc/theory/checks/factoring_hyperbola_closure_controls.py --output /tmp/hyperbola-controls-optimized.json
    cmp /tmp/hyperbola-controls.json /tmp/hyperbola-controls-optimized.json

The two recorded outputs are byte-identical. The deterministic controls cover
4,750 exhaustive/random rational-function ranges, five translated ranges with
centers through 513 bits, 1,801 physical panels, 3,225 literal integer-curve
coordinates, 503 recovered proper divisors, 14,035 rejected certificate
corruptions, and 12 invalid-input rejections. They include empty and singleton
domains, M=2, M=4, higher powers of two, and an unresolved broad panel. No timing
claim is made by this control script.

Five growing constructed cases use P=2^b+1 with b=18,24,30,42,60 and
U=2^(b/3)/4. The generator finds the one-level curve certificate in all five.
At b=24,30,42,60, the ordinary minimum straight width is respectively
128, 512, 8192, 524288. The theorem above gives the same lower bounds for the
number of levels in any full-triangle range certificate of this coefficient
class. The matched M=4 old generator exceeds its budget on these cases.
The raw controls record exact fractions, coefficients, and recovered divisors,
including the explicit cube-root baseline. Global search and timing records
are separate and must include the work of constructing every visited panel.

The [fixed-degree model analysis](factoring-degree-model.md) extends the uniform
Taylor/determinant calculation: degree one minimizes the resulting exponent.
It places no lower bound on actual certificate ranges or other factoring methods.
