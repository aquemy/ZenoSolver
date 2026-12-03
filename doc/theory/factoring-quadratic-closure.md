# Quadratic level certificates beyond straight lattice width

Status: implemented exact panel primitive, informal proofs, deterministic
controls, and a constructed separation family. No new general factoring
exponent, measured practical advantage, or priority claim. The polynomial
construction uses established LLL and small-root ideas.

The new certificate covers the stronger modular support with a few quadratic
curves. It does not count that support or visit its square-root number of
lifted affine components. On an explicit family of actual hyperbola panels,
one curve suffices while the original triangle's minimum lattice width grows
as a positive constant times sqrt(M). Standard Coppersmith methods also handle
this family, so this is a separation from our previous geometric certificate,
not from existing small-root algorithms.

## 1. A small number of polynomial levels is enough

Use the canonical suffix coordinates from
[quadratic support](factoring-quadratic-support.md):

    x = r + M u,
    y = y0 + M lambda u + M² v,
    F(u,v) = (xy-N)/M² = C+B u+lambda u²+(r+M u)v.

Here M is a positive power of four, N and r are odd, and

    C=(r y0-N)/M²,        B=(r lambda+y0)/M.

All factor pairs in the panel triangle K belong to the stronger support

    S = {(u,v) in K∩Z² : v=q(u) mod M},
    q(u) = -r⁻¹(C+B u+lambda u²) mod M.

Choose a nonconstant integer polynomial of the restricted form

    g(u,v)=a+b u+c u²+d v,

with coefficient congruences

    r a=d C,    r b=d B,    r c=d lambda       (mod M).       (1)

Then g=d(v-q(u)) modulo M. In particular every point of S has g=kM
for an integer k. If l and h are the exact real minimum and maximum of g on K,
all supported points lie in the consecutive level curves

    g(u,v)=kM,      ceil(l/M) ≤ k ≤ floor(h/M).               (2)

The certificate stores g and this entire integer interval. At most 52 levels
are accepted by the fixed default protocol. A zero-level certificate proves
that S is empty. No count, prefix oracle, support enumeration, or assumption
about the distribution of residues is needed.

Checking (1) is sufficient, not a characterization of every polynomial that
vanishes as a function modulo M. For example integer-valued polynomial bases
can also exploit the null polynomial (M/2)u(u-1). That optional enlargement is
not part of this implementation or its measured controls.

## 2. Exact extrema and an independent checking path

For g=a+bu+cu²+dv, every extremum on a triangle occurs on its boundary. If d is
nonzero, the v derivative rules out an interior critical point. If d=0, an
interior extremum extends along a vertical line to the boundary. Each edge
substitution gives a univariate quadratic, whose extrema are its endpoints and
its stationary point when that point belongs to the edge.

Generation evaluates those derivatives in the rational (u,v) coordinates.
The checker independently reconstructs the three physical vertices

    (left,N/left), (right,N/right),
    (2 left right/(left+right), 2N/(left+right)).

It evaluates g at each edge's endpoints and midpoint to interpolate the edge
quadratic and recomputes its exact extrema. It checks the modular relation
using C,B,lambda from the physical multiplication expansion rather than
calling the generator's q constructor. The checker does not trust the LLL
reduction, a claimed optimum, or an asserted range.

The implementations share integer/rational arithmetic and elementary
polynomial evaluation. They are different checking paths, not independent
software stacks or a Lean proof.

## 3. Every accepted curve has affordable factor recovery

Write h_k(u)=a-kM+b u+c u² and D(u)=r+M u. Eliminating v between
g=kM and F=0 gives

    H_k(u)=D(u)h_k(u)-d(C+B u+lambda u²).                    (3)

This is a polynomial of degree at most three, with coefficients

    r(a-kM)-dC,
    M(a-kM)+r b-dB,
    M b+r c-d lambda,
    M c.

It is not identically zero. If it were, its leading coefficient forces c=0;
the next coefficients give Mb=d lambda and M²(a-kM)=d y0. The constant then
forces dN/M²=0. Since N>0, this implies d=b=c=0 and a=kM, contradicting the
nonconstant requirement. Thus an accepted curve cannot return the original
unresolved equation xy=N as a common component.

A nonzero cubic has at most three integer roots. The implementation isolates
all its roots in the panel's integer u interval using finite differences:
ΔP(t)=P(t+1)-P(t) has lower degree, and each constant-sign interval of ΔP makes
P monotone on the adjacent integer points. Recursing in degree and binary
searching each monotone interval finds all zero runs. There are only a fixed
number of runs at degree at most three. This uses O(log(U+2)) polynomial
evaluations for an interval of U integer coordinates, with constant-degree
recursion; it does not scan the interval or enumerate divisors of a constant.

For every candidate u, recover x=r+Mu and check divisibility N mod x, proper
factor bounds, and the original panel membership. These checks reject
elimination artifacts and modular candidates whose product is not N.
All represented factors are retained, including when d=0. With T levels,
at most 3T integer roots need final physical checks.

## 4. Bounded exact LLL generation

The code is [`factoring_quadratic_closure.py`](checks/factoring_quadratic_closure.py).
Its public functions are `close_panel_quadratic`, `verify_quadratic_cover`, and
`recover_quadratic_factors`. The returned certificate is a separate format
from the straight-line cover.

Write q(u)=Au²+Bu+C modulo M in this paragraph only. Modulo the irrelevant
constant coefficient, valid vectors (b,c,d) form the rank-three lattice with
basis

    (M,0,0), (0,M,0), (-B,-A,1),                            (4)

of determinant M². Constants are determined modulo M after choosing this
vector. Removing the constant direction avoids selecting the unhelpful
shortest polynomial g=M.

Center the u interval at u0 with radius U. Take the slope p of the upper chord,
and enclose the residual v-pu in a centered interval of radius V. Transform a
coefficient vector to

    (U(b+2u0 c+p d), U²c, Vd).                             (5)

The weighted lattice determinant is M²U³V. The implementation performs exact
rational LLL with delta=3/4, keeping integer preimages in (4), and evaluates
thirteen combinations with coordinates in {-1,0,1}, up to overall sign. This
is a fixed candidate generator, not a global minimizer of polynomial range.
The shortest reduced basis vector is among its candidates.

The standard LLL guarantee gives a first vector of norm at most
sqrt(2)(M²U³V)^(1/3). On the enclosing sheared rectangle, its polynomial range
is bounded by

    2|b+2u0c+pd|U+|c|U²+2|d|V
    ≤3 sqrt(2)(M²U³V)^(1/3).                               (6)

Consequently U³V<M/(54 sqrt(2)) is sufficient for a range shorter than M and
at most one integer level. The same calculation with a fixed level cap T
allows U³V<T³M/(54 sqrt(2)). The exact triangle-range checker can succeed
outside this conservative norm bound.

All rational numerator/denominator lengths in the construction are polynomial
in the input description length H. Exact fixed-dimensional LLL has polynomial
bit complexity; Fraction reductions and their gcd computations are charged.
Checking and fixed-degree recovery are also polynomial in H for fixed T.
We make no O(H)-arithmetic claim for this Python Fraction implementation.
No preprocessing over M residues, sqrt(M) components, or interval coordinates
is hidden in this bound.

This does not lower the general exponent. For panel width Δ=right-left,

    U=Δ/(2M),
    V=NΔ²/[2M² left right(left+right)],
    U³V=NΔ⁵/[16M⁵ left right(left+right)].                  (7)

For a whole slab with left,right,Δ of order X, the uniform sufficient condition
requires M of order (N X²)^(1/6). Enumerating all residues therefore still costs
N^(1/3) in the largest slabs X of order sqrt(N), before logarithmic factors.
Adding this test to the existing complete search retains its previous node
bound and incurs polynomial-in-log(N) work per attempted panel. A stronger
local certificate alone does not prove a better global factoring exponent.

### 4.1 Nonuniform panels do not improve this sufficient-condition route

The preceding cubic-root estimate is not just an artifact of equal panel
widths. Fix a level cap T. Consider an explicit cover of every odd integer x
in the balanced slab [ceil(sqrt(N)/2),floor(sqrt(N))]. Each nonsingleton leaf
uses an interval [a,b] contained in that slab and one odd residue r modulo M.
Require that its closure be justified solely by the sufficient norm criterion
above, and charge at least one unit for processing each leaf. Direct singleton
tests are also allowed and cost at least one unit.

Put Delta=b-a and kappa_T=54 sqrt(2)/(16T³). The sufficient criterion requires

    M⁶ > kappa_T N Delta⁵/[ab(a+b)].                        (13)

For a lower bound we may weaken this to a non-strict inequality. Since
ab(a+b)≤2N^(3/2) and Delta≤sqrt(N)/2, each leaf covers at most

    Delta/M+1
    ≤ (2/kappa_T)^(1/6) N^(1/12) Delta^(1/6)+1
    ≤ kappa_T^(-1/6) N^(1/6)+1                            (14)

integer abscissas in its residue class. There are Theta(sqrt(N)) odd
abscissas to cover. Even when leaves overlap and each residue has its own
interval widths, moduli and refinement order, (14) therefore forces
Omega(N^(1/3)) leaves and work. Singletons satisfy the same coverage bound.

This is a lower bound for an explicitly specified coverage model, not for
actual polynomial success or integer factorization. It does not constrain
short polynomials found outside the sufficient norm criterion, simultaneous
processing of many residue contexts, implicit covers with sublinear cost per
leaf, early factor discovery, or other arithmetic exclusions. Its implication
is limited but useful: changing panel sizes alone cannot turn this conservative
uniform guarantee into a better general exponent. Those other mechanisms need
a separate proof and complete-cost comparison.

## 5. Actual panels with one quadratic level and unbounded straight width

Let j≥3, L=2^j, M=L², and choose

    N=3 L M⁵+1,    r=1,
    center=M²,     halfwidth=ML/8,
    [left,right]=[center-halfwidth,center+halfwidth].        (8)

These are legitimate positive intervals below sqrt(N). Since N=1 modulo M³,
the canonical lattice has y0=1, lambda=M-1 and

    q(u)=u²-u mod M.

The explicit polynomial

    g(u,v)=v-u²+(2M+1)u-M²
          =v+u-(u-M)²                                    (9)

satisfies (1). Its range obeys

    (3L-1/2)M < g(u,v) < (3L+1/2)M        throughout K.    (10)

For a direct bound, put e=1/(8L). On the triangle,
N/[M²(1+e)]≤y≤N/[M²(1-e)],
M²(1-e)≤x≤M²(1+e), and |u-M|≤L/8+1/M. Also
v+u=(x+y-2)/M². Dividing by M, the dominant deviation of
v+u from 3LM is at most (3/8)/(1-e); subtracting (u-M)²/M
costs at most (1/8+1/L³)². The remaining positive terms are
bounded by (1+e)/M+1/[M⁵(1-e)]. For L≥8 these bounds are strictly
less than 1/2 in either direction. This proves (10), so the sole required
level is k=3L.

To compare straight width, use the integer unimodular coordinate change

    s=u-M,    w=v+(3L+1)u-(6LM+1).

After scaling both coordinates by 1/L, the triangle vertices converge to

    (-1/8,3/64), (1/8,3/64), (0,-3/64).                   (11)

This limit triangle has minimum Euclidean width 3/32. Indeed its longest
side is its horizontal base, and its altitude is 3/32. Every nonzero integer
direction has Euclidean norm at least one. Continuity of the minimum
Euclidean width gives a lower bound (3/32+o(1))L for the lattice width;
projection onto w gives the matching upper bound. Thus

    width_Z(K)=(3/32+o(1))sqrt(M).                         (12)

Any fixed straight-width cap eventually fails, while (9) continues to close
with one quadratic level. This proves a genuine change in certificate
expressiveness on the solver's actual panels. It is not a claim that the
integers (8) are difficult to factor.

The exact controls give minimum widths 96.0057, 384.0058, 1536.0059 and
6144.0059 for j=10,12,14,16, respectively; both explicit and automatically
LLL-generated covers use one level. All these panels have no represented
factor, as checked by the complete cubic recovery. Direct stronger-support
column counts are also checked through j=10. The family is a structural
control, not an independent performance benchmark.

A second growing control contains an actual represented factor. Set

    p=M²+1,  q=(3L+1)M³-M²+1,  N=pq,

and retain the same interval and polynomial (9). Then N=1 modulo M³,
and the factor has u=M and g=(3L+1)M. Replacing 3L by 3L+1 in the
range bound above, followed by the perturbation
N-(3L+1)M⁵=-M⁴+(3L+1)M³+1, keeps the polynomial range within half
an M of that level for L≥8. For this second family use the adapted
unimodular coordinates s=u-M and
w=v+(3L+2)u-((6L+2)M+1). The scaled triangle then has the same limit (11).
At j=10,12,16, the exact controls recover the planted factors through the
ordinary generator and cubic algorithm; their straight widths are
96.0369, 384.0370 and 6144.0371. The known factors are used only by the
control oracle. The solver receives N and the panel, not the construction's
factor labels. This is a positive recovery control, not a hard-input benchmark.

## 6. Prior art and the stronger comparison we must retain

LLL-generated small polynomial equations and their use in factor recovery are
established. Coppersmith's original
[*Small Solutions to Polynomial Equations, and Low Exponent RSA Vulnerabilities*](https://link.springer.com/content/pdf/10.1007/s001459900030.pdf)
provides the relevant lattice and small-root framework. This implementation
isolates a four-monomial certificate with a particularly simple range checker
and an algebraic independence guarantee; no priority claim is made for that
combination.

The separation family also lies within a known univariate small-root regime.
Any represented divisor p in (8) has the form p=M²+1+Mt, with
|t|≤L/8+1 and p of order L⁴ while N is of order L¹¹. Since gcd(M,N)=1,
multiplying by M⁻¹ modulo N gives the monic polynomial
f(t)=t+(M²+1)M⁻¹ modulo N, which vanishes modulo the unknown divisor p.
For sufficiently large L, p≥N^(1/3), and
|t|<N^(1/9). The unknown-divisor theorem therefore recovers all these roots
in polynomial time. See Theorem 1 and its proof in section 3 of Alexander May's
[*Using LLL-Reduction for Solving RSA and Factorization Problems*](https://voidma.in/assets/2019/09/happy/lll_survey.pdf).
Hence (12) does not establish superiority over Coppersmith or an unexplored
hard family.

The next meaningful comparison is a complete search using a prospectively
fixed ordering of cheap width, polynomial levels, and refinement, against
both the existing search and an appropriate small-root baseline. A local
success rate or a smaller search tree alone is insufficient: LLL generation,
checking, recovery, failed attempts, and memory must all be charged.

## 7. Deterministic controls

[`factoring_quadratic_closure_controls.py`](checks/factoring_quadratic_closure_controls.py)
checks 3,400 exhaustive/random integer polynomials, 1,000 full signed sign
partitions, and ten translated or repeated-root polynomials through 512-bit
planted roots. Independent physical rectangle enumeration checks 258 panels,
367 supported points and 60 recovered factors. Of those generated certificates,
239 are nonlinear. There are 1,369 rejected certificate corruptions, eight
invalid-argument controls, a broad unresolved panel, and the eight separation
family inputs j=3,4,6,8,10,12,14,16, plus three positive growing-family
controls at j=10,12,16. Panel count calls are monkeypatched to
raise during generation, checking and recovery. Normal and optimized Python
runs produce identical records.

Independent review additionally checked 2,796 exhaustive root/sign cases,
100 planted cubics through 1,024-bit roots, and 2,460 small-panel closures and
recoveries. Those review checks are separate from the persisted control record.

```sh
python3 doc/theory/checks/factoring_quadratic_closure_controls.py --output /tmp/quadratic-closure.json
python3 -O doc/theory/checks/factoring_quadratic_closure_controls.py --output /tmp/quadratic-closure-optimized.json
cmp /tmp/quadratic-closure.json /tmp/quadratic-closure-optimized.json
```
