# An exact coordinate screen for dyadic panels

Status: informal elementary proof with independent exact controls. This is a
proposed preparation shortcut for the existing width policy, not a new
factoring exponent, a measured speedup, or a change to the frozen methods.

On all but at most two nonsingleton panels of the original dyadic partition,
a constant number of integer operations certifies that the coordinate normal
(1,0) is the unique minimum-width primitive direction up to sign. Those
panels need no Gauss reduction. A stronger screen certifies the modulo-three
weighted-width optimum on all but at most three nonsingleton panels.

## 1. A transverse-width lower bound

Let 0<L<R and N>0. The physical triangle enclosing the hyperbola between L
and R has vertices

    (L,N/L), (R,N/R), (2LR/(L+R),2N/(L+R)).

Use the canonical M=2 coordinates

    x=1+2u, y=y0+2u+4v.

The constant y0 does not affect width. For the existing factoring context N
is odd and y0 is its canonical residue representative. Write w=R-L>0.

At x_h=2LR/(L+R), the triangle's upper secant minus its lower tangent is

    N(L+R-x_h)/(LR)-2N/(L+R)
      =Nw^2/(LR(L+R)).

This is a vertical segment inside the triangle. Its endpoints have the same
u coordinate and their v coordinates differ by

    H=Nw^2/(4LR(L+R)).                                    (1)

Every integer direction (a,b) with b!=0 consequently has real width

    W(a,b)>=|b|H>=H.                                      (2)

This includes negative coefficients. The coordinate direction has width

    W(1,0)=w/2.                                          (3)

Among primitive directions with b=0, only (1,0) and (-1,0) occur.

## 2. The ordinary minimum-width screen

If

    Nw > 2LR(L+R),                                       (4)

then H>w/2. Equations (2) and (3) prove that (1,0) is the unique minimum-width
primitive direction up to sign. No lattice reduction or direction search is
required. Its support interval is simply

    [(L-1)/2,(R-1)/2].

Thus the same exact integer support bounds and physical layer row as the
existing width routine can be constructed directly. With the existing
canonical sign convention, the selected normal is exactly (1,0).

Use the strict comparison in (4). Equality only establishes that the
coordinate direction is a minimizer; uniqueness need not follow. For example
N=315 and [L,R]=[5,9] have H=w/2=2, and both primitive directions (1,0) and
(4,1) have width two. This example tests the geometric statement; a complete
factorer would already handle its small factors. On a failed strict test,
including equality, retain the ordinary exact width routine.

## 3. At most two ordinary reductions on the original partition

The original partition has left endpoints L=2,4,8,... and right endpoints
R=min(2L-1,floor(sqrt(N))). Ignore singleton intervals, which use a division
check rather than triangle geometry.

For a full interval R=2L-1 with L>=2, the threshold in (4) is

    2L(2L-1)(3L-1)/(L-1) <= 15L^2 < 16L^2.              (5)

For the first inequality, subtract its left side from 15L^2 and multiply by
L-1. The result is

    L(3L+1)(L-2)>=0.

Equality in the first part of (5) occurs only at L=2. Therefore the simple
integer condition

    N>=16L^2                                             (6)

implies the strict screen (4), including equality in (6).

Every dyadic panel with L<=sqrt(N)/4 is full: its right endpoint 2L-1 is
strictly below sqrt(N). Thus every such nonsingleton panel passes. There are
at most two powers of two in (sqrt(N)/4,sqrt(N)], so at most two remaining
nonsingleton panels can require Gauss reduction. The final truncated panel
is among these possible exceptions. When it is a singleton it requires no
Gauss reduction either. Small N with no nonsingleton panel obey the same
bound.

This counts reductions, not total solver work. The algorithm still prepares
and records O(log N) rows and performs its unchanged shared arithmetic.

## 4. The modulo-three weighted-width screen

Assume additionally gcd(N,3)=1. In the
[joint selection format](factoring-joint-selection.md), a primitive normal has
unit-image cardinality m(a,b) in {1,2}. The coordinate normal has m(1,0)=2,
so its weighted width is

    J(1,0)=m(1,0)W(1,0)=w.

Every transverse direction has J(a,b)>=W(a,b)>=H. Consequently

    Nw > 4LR(L+R)                                       (7)

certifies that (1,0) is the unique global weighted-width minimizer up to sign.
For a full dyadic interval, twice (5) gives

    4L(2L-1)(3L-1)/(L-1) <= 30L^2 < 32L^2.

Thus N>=32L^2 suffices for the strict weighted screen. All panels with
L<=sqrt(N/32) pass and are full. There are at most three powers of two in
(sqrt(N/32),sqrt(N)], since four would have largest-to-smallest ratio at
least eight, whereas sqrt(32)<8. Hence at most three nonsingleton panels
require the joint weighted-width search.

This is specifically a real weighted-width result. It does not prove
minimum rounded retained-level count. The finite exact-count selector in
the joint note may exploit projection offsets even when (1,0) minimizes
weighted width. Skipping that selector is therefore a different policy;
no equality of its diagnostic output is asserted.

## 5. Exact costs and integration boundary

Evaluate (4) or (7) by integer multiplication and a strict integer comparison.
No square root or floating-point tolerance is required for an individual
screen. In the factoring partition, N has B bits and
2<=L<R<=floor(sqrt(N)); all products in these comparisons have O(B) bits.
The direct support bounds and canonical line coefficients also have O(B)
bits. Each panel screen therefore costs O(M_int(B)+B) bit operations, where
M_int is integer multiplication cost. The sign of a possible competing
normal is already covered by |b| in (2).

Across O(B) dyadic panels the screens cost O(B M_int(B)+B^2). At most two
ordinary reductions, or three weighted reductions, remain. With the existing
classical Gauss bound of O(B) arithmetic steps on O(B)-bit integers, this
removes the O(B) number of reduction calls without assuming constant-time
big integers. Exact operation counts and the costs of division, certificates,
modular powers, order checks, recovery and checking still belong in a full
implementation comparison.

A future ordinary-width integration can preserve the selected normals and
layer rows exactly, because the screen proves uniqueness and uses the same
support interval. Its geometry counters will change. No solver code was
changed for this note. The current experiment's protocol forbids tuning on
its phase profile; any implementation needs correctness controls followed
by a new prospective timing comparison. The proof alone gives neither a
wall-time speedup nor an improvement over an established factorer.

The argument uses an elementary vertical segment already present in the
triangle representation and the ordinary definition of directional width.
No priority or new geometry-of-numbers result is asserted.

## 6. Controls

[The exact control program](checks/factoring_coordinate_screen_controls.py)
compares screened ordinary directions with the existing exact Gauss-width
routine. For weighted screens it independently enumerates every improving
original-coordinate direction using an inverse-edge bound. It also checks
the vertical segment directly from physical lines, signed directions,
full-panel constants, truncated/singleton boundaries, the equality example,
and the bounds on the number of unscreened panels.

[Saved results](checks/factoring_coordinate_screen_results.json) come from
normal Python and `python3 -O` runs with identical output. The controls include
odd nonsquares through 1025 and selected inputs through 129 bits. These are
mathematical controls, not new complete-search timings or a tuned cohort.
