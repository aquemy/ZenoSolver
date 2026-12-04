# Acquiring fine covers from continued-fraction tangents

Status: constructive informal proof and exact bounded implementation, with
independent rational-geometry controls. This is a new acquisition policy in
this repository, not a new factoring exponent or a claim of mathematical
priority. No timing or complete-factorer advantage follows from this note.

The previous [finite-grid optimizer](factoring-global-cover-theory.md) cannot
escape its grid's quarter-exponent list floor. The construction here has no
endpoint grid. It emits one coordinate prefix, then derives each next endpoint
from one continued-fraction query and one integer square root. It never asks
for minimum triangle width, and never searches candidate endpoints.

## 1. A sufficient width bound that can be inverted

Let N>0, L>0, Delta>=0, R=L+Delta, and consider the usual outer triangle with
vertices

    (L,N/L), (R,N/R), (2LR/(L+R),2N/(L+R)).

At Delta=0 this is a point. In canonical M=2 coordinates,

    x=1+2u, y=y0+2u+4v.

For any nonzero signed integer normal (a,b), put

    A=2a-b,
    E=|A-bN/L^2|,
    D=|A L^2-bN|=E L^2.

**Lemma 1.** Its real triangle width is at most

    (E Delta+|b|N Delta^2/L^3)/4.                         (1)

To see this, subtract the tangent t_L(x)=2N/L-Nx/L^2 from the y coordinate.
Every point of the triangle satisfies L<=x<=R and

    0<=y-t_L(x)<=N Delta^2/(L^2 R)<=N Delta^2/L^3.

The lower inequality follows from the tangent half-plane; for the upper
inequality, subtract t_L from the secant. This affine difference increases
from zero at L to N Delta^2/(L^2 R) at R. The normal, apart from a constant,
becomes

    ((A-bN/L^2)(x-L)+b(y-t_L(x)))/4.

The range of a sum is at most the sum of the two ranges. This proves (1),
including negative a or b. Constants y0 and the normal's origin do not affect
width.

For an integer target W>=0, inequality (1) is at most W whenever

    |b|N Delta^2+D L Delta <=4W L^3.                     (2)

For b!=0 define A2=|b|N, B2=D L and C2=4W L^3. The largest nonnegative integer
Delta satisfying (2) is exactly

    Delta=floor((isqrt(B2^2+4A2*C2)-B2)/(2A2)).           (3)

The integer square root can be taken before the division because B2 and 2A2
are integers and the denominator is positive. Equivalently, (3) is the unique
integer with A2 Delta^2+B2 Delta<=C2 but the same expression at Delta+1>C2.
This characterization independently checks every emitted radius. For b=0,
use Delta=floor(C2/B2); here B2>0 because the normal is nonzero.

Equation (3) is maximal for this sufficient enclosure. It need not be maximal
for the actual triangle width, and it is not an optimal-direction claim.
A small linear residual cannot remove the quadratic term: even E=0 gives
Delta<=sqrt(4W L^3/(|b|N)) when b!=0. Denominators therefore remain a real cost.

## 2. One charged approximation query supplies a useful normal

For an integer denominator cap Q>=1, let a/b be the last ordinary continued
fraction convergent of

    theta=(N+L^2)/(2L^2)

with 1<=b<=Q. Accept the exact terminal rational if its denominator is at most
Q. The standard integer Euclidean recurrence constructs this convergent in
O(B) arithmetic steps for B-bit input. The implementation charges every
quotient division, including the first convergent whose denominator exceeds
Q. It does not silently enumerate semiconvergents or alternative directions.

The convergent is primitive and satisfies

    |a-b theta|<=1/Q, hence E<=2/Q.                      (4)

For completeness, if the expansion terminates before crossing Q the error is
zero. Otherwise the next convergent has denominator b'>Q. The determinant
identity for consecutive convergents, together with the positive remaining
continued-fraction tail, gives |b theta-a|<=1/b'<1/Q. These statements also
cover the first denominator-one convergent and the repeated initial
denominator-one case. In the emitted high region L<=sqrt(N), theta>=1, so
(a,b) already has the canonical positive orientation.

This is ordinary rational approximation. It is not a claim to a new
continued-fraction or lattice-reduction method.

## 3. A fixed, factor-independent endpoint policy

The implementation fixes

    J=ceil(N^(1/5)), W=J, X=floor(sqrt(N)).

It requires N>=7 coprime to 30; existing complete-factorer prechecks can handle
the excluded small factors. All roots use exact integer arithmetic. No input
factor, label, timing outcome or learned parameter enters the policy.

1. Emit one coordinate-normal panel [2,min(X,2J^2)]. Its number of unfiltered
   integer levels is at most J^2. This entire prefix remains part of the
   arithmetic cover; no trial-division or primality oracle is substituted.
2. If the prefix ends below X, start at L=2J^2+1. Set Q=ceil(L/J^2), compute
   the one convergent in Section 2, and its radius (3) with W=J.
3. Emit [L,min(X,L+Delta)], using the exact projection interval of this
   normal. Continue from the next integer after the right endpoint.

There is no singleton exception in the high-region proof. If the last panel
is a point after truncation, its exact projection and checker still apply.
The exact projection uses the previously proved integer-vertex formula; only
one chosen normal is projected per output panel.

**Lemma 2.** At every high-region start L>=J^2, the radius in (3) satisfies

    Delta>=floor(L/J).                                  (5)

Indeed Q>=L/J^2, Q<=L/J^2+1, b<=Q, and N<=J^5. At any d<=L/J, (4) gives

    E d <=2J,
    bN d^2/L^3 <= Q J^3/L <= J+J^3/L <=2J.

Thus d=floor(L/J) satisfies (2) with W=J. This proves positive progress and
complete coverage without a fallback search. The actual radius can be larger
when the approximant has a smaller residual or denominator, but no average
or input-family advantage is assumed.

## 4. Full acquisition and arithmetic costs

Let P be the number of emitted panels. Each high-region update has

    L_next=L+Delta+1>(1+1/J)L.

Consequently P=O(J log N). More explicitly, if X>2J^2, the number of high
panels is at most

    1+(J+1) max(0, log(X/(2J^2+1))),

rounded upward; the coordinate prefix adds one. If X<=2J^2 there is just the
prefix. This follows from log(1+1/J)>=1/(J+1).

Every high panel has real width at most J, so the whole consecutive integer
projection interval has at most J+1 levels. Let S be the total number of
levels after the same modulo-three unit-hyperbola mask as the existing
shared arithmetic. The mask cannot add levels, hence

    S<=J^2+(P-1)(J+1)=O(J^2 log N).                      (6)

Each panel produces at most two nonempty step-12 groups. At common baby
length H=ceil(sqrt(S)), or H=1 if S=0, their planned giant count obeys

    G=sum_r ceil(K_r/H)<=S/H+2P.

Thus H+G+P=O(J log N)=N^(1/5) polylog(N). This is the same exponent already
available to the [uniform fifth-root mesh](factoring-global-batching.md),
with a different, directly generated cover.

Acquisition is not free. The implementation pays for one initial fifth-root
calculation, the search-limit root, and the coordinate prefix. Each remaining
panel pays for an O(B)-step continued fraction, one B-bit-scale square root,
a constant number of integer products/divisions, its exact projection and
modulo-three split. All intermediate integers have O(B) bits for B=ceil(log2(N+1)); this
includes the coefficients and the quadratic discriminants. A conservative acquisition bound is

    O(P poly(log N)).                                    (7)

With standard fast integer arithmetic, the ordinary Euclidean implementation
can be bounded by O(P B M_int(B)), plus the initial root work. This does not
assume unit-cost large integers or that Python has the asymptotic multiplier
used by the theoretical bound. Counters expose divisions, formed convergents,
root calls, projections, output panels and observed integer sizes. Different
counter types are not equated to equal time.

The existing shared arithmetic still needs exponent generation, baby order
checks, products, geometric evaluation, exact collision recovery and global
negative verification. Its packed-polynomial cost has the form

    O(M_int((H+G)(B+log(H+G))) log(H+G)
      +(H+G+P) poly(B)),

in addition to (7). With a suitable base this gives the established
N^(1/5) polylog(N) bound. A fixed base can fail its order condition; this
constructor alone removes neither that failure nor the complete fallback.
The existing large-order black-box composition can supply a theoretical
unconditional variant, as explained in the global batching note. It has not
been newly implemented here.

A negative geometric certificate occupies O(P log N) bits. Its independent
checker reconstructs all selected physical triangle projections with exact
fractions, the coverage, literal modulo-three unit pairs, radius inequalities
and the declared J. It does not trust the continued-fraction or root routines.
It does not certify that the particular last convergent was selected; exact
policy/counter replay is separate. A checked cover is not itself an arithmetic
factor-exclusion certificate.

## 5. What is being compared

The deterministic comparator uses the existing fifth-root partition and its
exact minimum-width routine, but completes the entire cover, including
coordinate point rows. Both constructions receive the identical modulo-three
mask and the identical baby-size rule. This is an acquisition/list comparison,
not a replay of the old full factorer's singleton or order-GCD early exits.

The CF policy can retain more levels while reducing the number of groups and
preparation calls. Neither fewer queries nor a lower planned proxy proves a
speedup. A promotion test must compare construction plus independent checking,
then all downstream arithmetic, against both this full fine-cover comparator
and the screened/coalesced coarse incumbent. The latter remains essential:
beating the earlier expensive fine policy alone is insufficient.

The code does not merge repeated forms, enlarge the normal family after seeing
results, or optimize W against a timing cohort. Such additions would be new
policies. Reusing continued-fraction states across adjacent panels may be
possible, but no amortized reuse theorem is claimed here.

## 6. Closest established ingredients and scope

[Harvey (2020), Theorem 1.1 and Sections 3-4](https://arxiv.org/html/2010.05450v1)
proves a rigorous deterministic fifth-exponent factoring bound. Its Lehman
presentation uses rational approximation, and its global baby-step/giant-step
search and geometric evaluation are direct precedents for the arithmetic
used here. Our construction approximates a known endpoint tangent rather
than an unknown factor ratio; that descriptive difference is not a priority
claim. It does not improve Harvey's proved exponent.

[Harvey and Hittmeir (2026), Theorem 1.1](https://arxiv.org/html/2601.11131)
removes a lower-threshold restriction on deterministic large-order acquisition.
The global batching note explains the existing black-box use. That ingredient
is not the new acquisition mechanism in this note.

The earlier quadratic-curve limitation is not being bypassed by coefficient
tuning: these are linear normals on a finer, N-dependent cover. Likewise the
fixed dyadic-plus-midpoint floor does not apply because these endpoints need
not belong to that grid. The surviving claim is precise: one convergent and
one analytic radius suffice per emitted fine panel, with the full cover bound
(6) and all acquisition charged. Novelty and practical competitiveness remain
unestablished.

Implementation: [continued-fraction constructor](checks/factoring_fine_cover_cf.py).
Independent controls and deterministic work comparisons:
[fine-cover controls](checks/factoring_fine_cover_controls.py),
[retained results](checks/factoring_fine_cover_results.json).
