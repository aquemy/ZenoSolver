# Exact lattice-width closure as a factoring comparator

Status: proved elementary reduction and exact Python implementation, checked
against bounded independent oracles. No factoring exponent improvement or
novelty claim. This comparator is necessary when evaluating polynomial or
line-peeling closure on the existing convex affine-lattice triangles.

## 1. What the comparator does

For a rational triangle T in lattice coordinates (u,v), compute its exact
lattice width

    min over primitive integer (a,b) of
    max_{z in T}(a*u+b*v) - min_{z in T}(a*u+b*v).

Let [low,high] be the support interval of a minimizing direction. Every integer
point of T lies on one of the parallel lines

    a*u+b*v = c,  ceil(low) <= c <= floor(high).

If there are at most K such integer levels, emit all their lines as a cover
certificate. Intersecting each line with the physical hyperbola xy=N recovers
all proper factors represented by the panel. The method does not enumerate
the integer points on a layer. Empty layers are harmless and count toward K.

`close_panel_width(panel, max_layers=52)` returns the same
`status/certificate/work` structure as line peeling. The 52-layer cap is fixed
before complete-search comparisons. `unresolved` only means that this
particular minimum-real-width cover exceeds the cap. It does not prove that
no other direction has at most K integer levels: offsets can change the
integer-layer count without changing the real-width ordering.

## 2. An exact constant-size search after Gauss reduction

Write the vertices as p, p+e1, p+e2. Define

    G*d = (e1 dot d, e2 dot d).

For z=(s,t)=G*d, the directional triangle width is

    H(z) = max(|s|, |t|, |s-t|).

The two elementary inequalities

    ||z||_2 <= sqrt(2)*H(z),
    H(z) <= sqrt(2)*||z||_2

hold for every z. Clear the four rational entries of G using a common
positive denominator D. Gauss-reduce the integral rank-two lattice D*G*Z^2,
retaining the unimodular integer preimages of its reduced basis b1,b2.
The reduced basis satisfies

    ||b1|| <= ||b2||,
    |mu| <= 1/2,  where mu=(b1 dot b2)/||b1||^2,
    h >= sqrt(3)/2 * ||b1||,

where h is the perpendicular height of b2. Its first vector is a shortest
nonzero Euclidean lattice vector. For completeness: vectors with second
coefficient zero are at least as long as b1; those with absolute second
coefficient at least two have perpendicular component at least sqrt(3)||b1||;
for second coefficient plus or minus one, size reduction makes zero first
coefficient a nearest choice and its norm is at least ||b1||.

Let z* minimize H over this lattice. Then

    ||z*|| <= sqrt(2)*H(z*) <= sqrt(2)*H(b1) <= 2*||b1||.

Writing z*=i*b1+j*b2 gives |j| <= 4/sqrt(3), hence |j|<=2. Its parallel
component gives |i+j*mu|<=2, hence |i|<=3. Therefore inspecting the finite box
-3<=i,j<=3, excluding (0,0), is globally sufficient. The implementation
normalizes each resulting direction to a primitive vector and removes its
sign duplicate. This retains a minimizer because dividing by a common factor
cannot increase width. Width comparisons use the integer H(D*G*d), so only
the winning support interval needs rational projection arithmetic.

This is not a heuristic direction sample. The finite box is justified in
reduced coordinates, which may correspond to extremely large original
integer directions. Fibonacci unimodular shear controls exercise this case.

## 3. Why bounded-width closure subsumes peel-two closure

The convex-closure note establishes the following consequence of
[Averkov, Hofscheier and Nill, Theorem 2.1 and Corollary 2.12](https://link.springer.com/article/10.1007/s00229-021-01363-x):
if a nonzero polynomial of total degree at most d vanishes on every integer
point of a convex body T, then

    width(T) < 4*Flt(2)*d,  Flt(2)=1+2/sqrt(3).

Indeed, a body at least that wide contains an integer unimodular copy of
d times the standard triangle. The triangular integer grid inside it is
unisolvent for total degree d. This is a consequence of established flatness
results, not a new theorem about flatness.

A peel-two certificate consists of at most two lines and four exceptional
integer points. Multiplying the two line equations and one arbitrary integer
line equation through each exception yields a nonzero polynomial of degree
at most six. Thus width<24*Flt(2)<52, and more precisely width<51.713; the
number of intersecting integer levels is at most 52. The exact width52
comparator therefore closes every peel-two-closed triangle, independently
of the size of its lattice-point set.

There is a modest sharper consequence: pair the four exceptions and take
one integer line through each pair, with an arbitrary line for any singleton.
Then at most four lines cover the entire set, so degree four suffices.
Consequently width<16*Flt(2)<35, giving at most 35 integer levels. The
prespecified main comparator retains the conservative cap 52. The tighter
35-layer dominance is checked separately and is not a tuned parameter.

The polynomial construction remains nonzero even when some factors repeat.
For the empty set any fixed nonzero degree-at-most-four polynomial suffices.
This observation does not assert that the width cap is optimal.

## 4. Costs and verification

Let L be the bit length of the triangle's rational coordinates. Clearing a
fixed number of denominators increases their bit length by at most a constant
factor. Classical two-dimensional Gauss reduction has O(L) arithmetic steps
on O(L)-bit integers; the subsequent direction box is constant size. With
K fixed, layer generation is O_K(L) arithmetic including the existing exact
floor count. All line coefficients also have O(L) bits. This is an arithmetic
bound, not a claim that each arbitrary-precision operation is unit time in
practice or a claim of a new factoring exponent. For the complete search,
the existing node bound therefore gives O_K(N^(1/3) log^2 N) arithmetic work
when this closure and line-root recovery are charged per node.

`verify_width_cover` does not invoke or trust Gauss reduction or the selected
direction's optimality. It recomputes the exact support interval directly
from the physical triangle vertices and requires all consecutive integer
levels, a primitive canonical direction, no exceptions, and the correct
candidate count. Since the layers are parallel, there is no need for pairwise
intersection correction or a separate rational clipping operation per line.
`recover_width_factors` runs this checker and solves the line-hyperbola
quadratics. The generic existing `verify_cover` and `recover_factors` remain
independent cross-checks in controls; the two verification paths still share
the underlying floor-count and affine-lattice representation.

Gauss reduction and two-dimensional lattice optimization are established
methods. [Eisenbrand and Rote](https://page.mi.fu-berlin.de/rote/Papers/pdf/Fast%2B2-variable%2Binteger%2Bprogramming.pdf)
review the O(L) arithmetic cost of shortest-vector computation in dimension
two. The implementation here is an explicit comparator, not a claim to have
invented a new shortest-vector algorithm or exact-width method.

## 5. Reproduction and remaining scope

Run from the repository root:

    python3 doc/theory/checks/factoring_width_controls.py

The controls compare exact width with a complete original-direction search
bounded using the inverse edge matrix, test large unimodular shears and
rational translations, compare cover/factor recovery with literal physical
point enumeration, reject corrupt certificates, and test peel-two dominance.
They do not measure performance or establish novelty. Complete-search timing
must include generation, independent verification and factor recovery and
use the same panel traversal and small-divisor work as the competing methods.
