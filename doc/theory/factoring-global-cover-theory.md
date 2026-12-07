# Exact reach and finite global covers

Status: informal elementary proofs with independent finite controls. These
results justify a cover-construction experiment. They do not establish a new
factoring algorithm, a better factoring exponent, or a novelty claim.

The experiment in [the frozen protocol](factoring-global-cover-protocol.md)
asks whether selecting complete panels directly can save more than merging
already acquired rows. A cover is computed from N and explicit rational
geometry. Neither a factor, a true-factor support, nor a free reach oracle is
an input. Acquisition and checking remain part of the complete cost.

## 1. A concrete cover contract

Let N>=7 be coprime to 30, as in the implementation. Put X=floor(sqrt(N)).
Use the canonical M=2 lattice

    x=1+2u,  y=y0+2s*u+4v,

where s=1 and y0 is the canonical residue representative from N. Let

    2=e0<e1<...<em=X+1

be integer grid endpoints. A panel from endpoint i to endpoint j represents
all integers in [ei,ej-1]. For L<R its outer triangle has physical vertices

    (L,N/L), (R,N/R), (2LR/(L+R),2N/(L+R)).                 (1)

For L=R use the single point (L,N/L). Computing this rational point does not
ask whether L divides N. The triangle contains every point (x,N/x) with
L<=x<=R. Only the lattice-integral factor pairs need occur on its integer
projection levels.

Fix a finite nonempty global family D of canonical primitive integer
normals (a,b), and a shared positive integer baby budget H. The same D and H
are used for every interval. For each normal, list the entire integer
projection interval

    lower=ceil(min_T(a*u+b*v)), upper=floor(max_T(a*u+b*v)).

The physical row has coefficients A=2a-b*s and B=b, first constant
C0=4*lower+A+b*y0, and length K=max(0,upper-lower+1). Its equations are

    A*x+B*y=C0+4k,  0<=k<K.                              (2)

Keep only constants in the exact unit-hyperbola image modulo three:

    {A*z+B*(N/z) mod 3 : z=1,2}.                         (3)

This is a necessary test for represented factors because 3 does not divide
N. Splitting by the accepted k residues gives zero, one or two nonempty
step-12 rows. Let their lengths be K_r. Define

    c_H([L,R],a,b)=1+sum_r ceil(K_r/H),
    C_H([L,R])=min_(a,b in D) c_H([L,R],a,b).              (4)

The one charges the raw physical row even if all its levels disappear after
filtering. The total declared proxy is H plus the sum of panel costs. It is
an arithmetic-list proxy with unit row charges, not a bit-runtime model.

The current grid contains each original dyadic endpoint and midpoint. D
contains all coarse minimum-width directions and the primitive oriented
vectors obtained from the box |a|,|b|<=2. H is fixed from the acquired coarse
retained-level total. This makes the entire coarse cover available to the
finite optimizer. Acquiring that coarse cover and normal family is charged.

## 2. Exact integer projection queries

There is no need to construct Fraction objects for every queried direction.
For an arbitrary valid lattice of the displayed form, with x=a0+2u, put

    A=2a-b*s, C=A*a0+b*y0.

The projection values at the three vertices in (1) are exactly the fractions
with numerator/positive-denominator pairs

    (A*L^2+b*N-C*L,                         4L),
    (A*R^2+b*N-C*R,                         4R),
    (2A*L*R+2b*N-C*(L+R),                   4(L+R)).       (5)

Indeed a*u+b*v=(A*x+b*y-C)/4. For any finite set of real numbers,
ceil(min z)=min ceil(z) and floor(max z)=max floor(z). Thus the exact lower
bound is the minimum of the three signed ceiling divisions in (5), and the
upper bound is the maximum of their floor divisions. At L=R all three
fractions coincide, so the same rule handles a singleton.

This removes rational normalization and repeated vertex construction. It
does not reduce the number of directions or intervals queried, and it does
not change the asymptotic bit cost of a query. All products and signed
divisions must still be charged. The separate integer-query implementation
must agree with the frozen rational implementation on the chosen row,
normal, tie-breaking, proxy and coverage.

## 3. Truncation gives monotone reach

**Lemma 1.** If [l,r] contains [c,d], with positive endpoints, then
T[c,d] is contained in T[l,r]. This includes point triangles.

For f(x)=N/x, the outer secant is above the inner secant on [c,d]: both are
affine and the inequality holds at c and d by convexity. The lower boundary
is the maximum of the two endpoint tangents

    t_z(x)=2N/z-N*x/z^2.

For l<=c<=x<=d<=r, t_c(x)>=t_l(x) and t_d(x)>=t_r(x). For example,

    t_c(x)-t_l(x)
      =N(c-l)[x(c+l)-2cl]/(l^2*c^2)>=0.

The right endpoint inequality is symmetric. The inner triangle consequently
lies above the outer lower boundary and below its upper boundary. The same
argument covers a point on the hyperbola. An affine lattice transformation
preserves the inclusion.

For a fixed normal, the integer projection interval therefore shrinks under
truncation. The physical coefficients and the offset modulo four in (2)
remain fixed. Intersecting with (3) preserves inclusion in each *global*
step-12 physical progression. Relative k-residue labels can change when C0
changes; the nested objects are the physical progressions. Their counts,
the ceilings in (4), and their minimum over the same D cannot increase.

**Corollary.** C_H(I) is nondecreasing under interval inclusion. A direction
family regenerated independently for each queried interval does not inherit
this conclusion without an additional proof.

For an endpoint index i and integer budget q>=0, define

    R_q(i)=max({i} union {j>i : C_H([ei,ej-1])<=q}).        (6)

Set R_q(m)=m. This reach is nondecreasing both in q and in i. To prove the
second statement, truncate a feasible interval after moving its left
endpoint right; if the new start already passes its old end there is nothing
to prove. For fixed i, binary search over endpoints finds R_q(i) with
O(log(m+1)) explicit edge queries. Binary search is not a free reach oracle.

## 4. What the two finite optimizers prove

The exact shortest-path recurrence is

    V[0]=0
    for j=1,...,m:
        V[j],previous[j]=min_(0<=i<j) (V[i]+C_H([ei,ej-1]),i)
    backtrack previous from m to 0

It minimizes the sum in (4) over all partitions of this grid and all normals
in D. Adding the fixed H leaves the minimizer unchanged. In particular it
cannot have larger proxy than the acquired coarse cover. It does not
optimize arbitrary endpoints, all primitive normals, the cost after global
row coalescing, true execution time, or early factor discovery.

For a fixed cap q, the direct greedy policy repeatedly takes the farthest
R_q(i). If it stalls, no complete q-capped cover on the grid exists. If it
finishes, it uses the fewest panels among covers in which every panel costs
at most q. Inductively, its endpoint after k panels is at least that of any
other q-capped k-panel cover. This does **not** minimize the sum of the actual
panel costs or prove an approximation ratio for the unrestricted optimum.
The frozen portfolio tries q=2,4,8,16,32 and retains the coarse incumbent.
A separate follow-up may declare caps from the whole-interval cost; computing
that cost and every unsuccessful trial must also be charged.

There is an exact budget-frontier formulation, but it is not automatically
cheap. Let F_b be the farthest endpoint reachable with total cost at most b.
Then

    F_0=0
    F_b=max(F_(b-1), max_(1<=q<=b) R_q(F_(b-q))).           (7)

For the upper bound, take the last panel of any cover, with cost q. Its start
is no farther than F_(b-q). If that frontier already passes its endpoint,
there is nothing to show. Otherwise truncate the last panel to the frontier
and apply Lemma 1. The reverse inequality concatenates a witness for the
frontier with a feasible reach interval. Thus the first b with F_b=m is the
exact optimum. Direct evaluation up to budget B uses O(B^2) reach requests;
(7) alone does not establish a fast factoring construction.

## 5. Rounding prevents a generic Monge shortcut

Even a one-direction version of (4) has neither Monge sign in general. Take
N=1009, H=2 and D={(1,0)}. For a half-open physical interval [a,b), the
retained positions are exactly the integers congruent to 1 or 5 modulo six.
Writing n_s(a,b) for the number in residue s, its cost is

    C(a,b)=1+ceil(n_1(a,b)/2)+ceil(n_5(a,b)/2).

For (a,b,c,d)=(2,6,8,12), the four costs

    (C(a,c),C(b,d),C(a,d),C(b,c))=(3,3,3,2)

give 6>5, violating C(a,c)+C(b,d)<=C(a,d)+C(b,c). For
(a,b,c,d)=(2,6,12,18) the costs are (3,3,4,3), giving 6<7 and violating the
reverse inequality. All the intervals in these witnesses are nonsingletons.
These exact counterexamples rule out inferring a Monge acceleration from
interval geometry alone. They are not a lower bound on all cover algorithms.

## 6. Full acquisition and independent checking

Let d=|D| and let b bound the bit lengths of N, coordinates, coefficients and
intermediate products. An exact edge query costs d*poly(b), with a constant
number of rational operations or integer divisions per normal. Computing
all edges and the shortest path costs

    A0 + O(m^2*d*poly(b)),                                (8)

where A0 is the acquired coarse geometry and direction-family setup. A
cached table has O(m^2) records, each carrying its integer descriptors. A
greedy cover with g panels costs O(g*d*log(m+1)*poly(b)) query work, before
summing over all attempted caps. Cache hits may reduce this count, but all
requests, misses and direction evaluations remain recorded. Equation (7)
has the safe direct bound A0+O(B^2*d*log(m+1)*poly(b)).

For the present grid m=O(log N), and D has O(log N) directions of polynomial
bit size. The exhaustive construction is therefore polynomial in log N.
This observation says nothing about the much larger scheduled arithmetic
lists and does not make its measured constants negligible.

The checker reconstructs every chosen triangle in physical rational
coordinates, its exact integer projection, literal modulo-three unit pairs,
and complete consecutive coverage of [2,X]. It does not trust the reach
queries or chosen optimum. For a coalesced record it reconstructs the supplied panel rows and uses an
independent endpoint sweep to verify their physical union. It does not check
that these panels are the original coarse partition, or certify the declared
grid, normal-family acquisition, H-selection rule or work counters. Compliance
with that frozen policy is a separate deterministic-replay obligation. The
checker checks the proxy at the declared H. This proves a search
cover; it is **not** a certificate excluding factors. An integrated factorer
would also need its arithmetic exclusion checker, exact recovery, order
handling and complete fallback. Its implementation must honor this H; an
unadvertised replacement by ceil(sqrt(S_new)) does not preserve the fixed-H
comparison.

The comparable arithmetic proxy for every construction is

    H + number of physical step-4 rows actually retained
      + sum over selected step-12 rows ceil(K_r/H).       (9)

For the DP, the physical rows correspond to panels. For coalescing they are
the resulting merged families. Coalescing may also drop empty rows. Both
still pay all original acquisition and verification separately. Thus (9)
is a consistent representation-dependent list proxy, not a claim that both
certificates have equal size or equal checker cost. Global coalescing is
nonadditive across panels, so the additive DP is not asserted optimal for
(9) after such a transformation.

## 7. A quarter-exponent floor for the current endpoint grid

The following limitation is stronger than a bad finite construction time,
but is restricted to the declared certificate class. Assume N>=16384 is
odd, 3 does not divide N, and the endpoint grid contains only the original
dyadic endpoints and their midpoints. Allow any primitive normal, even
outside the finite D. Require the full real-triangle integer level interval
followed by the modulo-three mask, as above.

Let L be the largest power of two satisfying 16L^2<=N. Then L>=32 and

    sqrt(N)/8<L<=sqrt(N)/4.

The full dyadic bin [L,2L-1] contains the unsplittable grid atom

    I=[L,3L/2-1].

Put R=3L/2-1 and w=R-L. The strict coordinate-screen condition holds:

    N*w-2L*R*(L+R)
      >=16L^2*(L/2-1)-2L*(3L/2-1)*(5L/2-1)
      =L*(L^2-16L-4)/2>0.                               (10)

By the [coordinate-screen proof](factoring-coordinate-screen.md), the
minimum primitive real width on I is w/2=L/4-1/2. Every grid cover has one
panel containing I. By Lemma 1 that panel's projection width in its chosen
primitive direction is at least this much. A real interval of width W
contains at least floor(W) integers, so its whole listed level interval has

    K>=L/4-1.                                           (11)

The integer map (a,b)->(A,B)=(2a-b,b) is invertible modulo three. Primitivity
therefore excludes A=B=0 modulo three. The unit-hyperbola image is nonempty
(and has one or two residues), so at least one out of every three listed
levels survives. Hence the retained total S obeys

    S>=floor(K/3)>=floor((L/4-1)/3)
      >=L/12-1>sqrt(N)/96-1.                            (12)

The last weak inequality uses that L/4 is an integer. This step accounts for
both endpoint rounding and modulo-three rounding; replacing K by W without
rounding would not justify the finite constant.

For any shared positive baby budget H, the full scheduled lists satisfy

    H+sum_r ceil(K_r/H)>=H+S/H>=2sqrt(S)=Omega(N^(1/4)).   (13)

The row charges and acquisition are additional. Exact physical row union
cannot remove the surviving levels of this one mandatory wide certificate,
so it cannot remove this asymptotic floor either.

This is a floor on the prescribed complete list budget, not on factoring,
actual wall time, or executions that return a factor before constructing the
lists. It does not cover a finer N-dependent mesh, a range on the exact curve,
occupied arithmetic support, different filtering, or a different arithmetic
kernel. It explains why this particular finite grid can offer constant
headroom without a new exponent. The earlier
[dyadic-budget floor](factoring-dyadic-budget-floor.md) concerns the unsplit
coarse policy. The existing [global batching analysis](factoring-global-batching.md)
already studies a finer fifth-root mesh; its theoretical bound and its
previous finite losses must not be renamed as a new result here.

## 8. Decision boundary

The frozen construction experiment separates three questions: whether exact
grid optimization has any list headroom, whether cheap union captures that
headroom, and whether direct reach acquires the remaining improvement for
less than the incumbent complete factor search costs. A positive answer to
the first is insufficient for arithmetic integration. Cheap union is an
essential comparator because it pays no new interval-direction search.

The completed original experiment did not pass its construction-cost gate.
Its numerical report is maintained separately. An integer-only query
follow-up tests a specific implementation cost exposed by that result while
preserving the original method and evidence. It supplies no new exponent or
promise of competitive factoring. After that bounded test, any further
promotion requires a complete-cost improvement, not only a smaller (9).

Implementation: [finite cover and checker](checks/factoring_global_cover.py).
Independent bounded controls: [cover controls](checks/factoring_global_cover_controls.py).
Earlier scope: [budgeted cover research](factoring-budgeted-cover-research.md).
