# Modular products and the complete-cover gate

Status: informal proofs of a local restricted-product construction and a lower
bound on a declared full-cover structural budget. Neither statement is a
factoring lower bound. No timing or novelty claim is made.

The new modular-interval product removes explicit enumeration of a supplied
periodic support. This is a useful local improvement over the earlier recipe.
It does not, by itself, produce a competitive complete factoring algorithm.
The current flat residue-context cover still has a quarter-power budget floor.

## 1. What the new primitive changes

For supplied integers N>=2, m>=1, R>=0 and signed c,t,z,d, the primitive in
[factoring-modular-product.md](factoring-modular-product.md) computes

    product_{0 <= j < R} [z+d*((c*j+t) mod m)] mod N,          (1)

optionally restricted to a closed interval of physical values. Repeated
indices and repeated values retain multiplicity. Square-root blocking makes
only h base residues, and batches O((R/h) log h) canonical range requests.
Fast monic product and remainder trees give soft-O(h+R/h) arithmetic work,
including one incomplete block. Taking h near sqrt(R) removes the former
linear-in-R support-acquisition term. Input bit lengths, sorting, queries,
polynomial construction, and localization must all be charged.

This is a product over an already specified modular interval. It does not
find the useful interval or certify that such intervals cover every possible
factor. Physical clipping does not confer either property. The complete
factoring use also needs proper-factor recovery when the product GCD is N;
for certified physical leaves 1<x<N, a nonunit block followed by at most h
literal leaves suffices. Without that domain restriction, a leaf divisible
by N can require an unresolved result.

## 2. Exact triangle projection also has a blocked product construction

A full triangle is more restrictive than its parallel projection band. The
following construction handles its exact projected support, without assuming
thin columns and without enumerating an entire rational period.

Consider the supplied rational strip

    0 <= i < U,
    (c*i+d)/n <= v <= (a*i+b)/m,    v integral,                (2)

where m,n>0 and all other coefficients are signed integers. The physical
coordinate is x_i=z+D*i. A nonzero starting coordinate is absorbed into b,d,z.
The product is over each supported index i once, regardless of how many v
values its column contains. For D!=0 these are distinct physical coordinates.
For D=0 identical physical leaves retain their multiplicity across supported
indices. It is not a product over all lattice points. Empty strips and columns
with either endpoint integral are included.

Put

    E = n*a-m*c,       F = n*b-m*d,
    w_i = (a*i+b) mod m.

An integer v exists precisely when the largest candidate,
floor((a*i+b)/m), is at least the rational lower bound. Clearing positive
denominators gives the exact equivalence

    i is supported  <=>  n*w_i <= E*i+F.                     (3)

This uses no inverse modulo N or m. It is valid for signed slopes and for
columns of any height; if lower>upper the same test rejects the column.

Choose 1<=h<=U and write each complete-block index as i=q*h+r, 0<=r<h.
Precompute the h labelled points

    w_r = (a*r) mod m,       s_r = n*w_r-E*r.                 (4)

For block q define

    v_q = (a*q*h+b) mod m,
    T_q = E*q*h+F-n*v_q.

The accepted r values are the disjoint union of two orthogonal ranges:

    w_r <  m-v_q,    s_r <= T_q;                              (5a)
    w_r >= m-v_q,    s_r <= T_q+n*m.                          (5b)

Indeed (a*i+b) mod m is w_r+v_q in the first case and w_r+v_q-m
in the second. Equality at m-v_q belongs to the wrapped case. When v_q=0,
that case is empty. Repeated w_r or s_r values keep their distinct r labels.

Build a balanced range tree on (w_r,r). At each primary node build a
secondary tree on (s_r,r). Each secondary canonical subset C stores

    P_C(X) = product_{r in C}(X+D*r) mod N.                   (6)

A rectangle in (5) decomposes into O(log^2(2h)) disjoint canonical subsets.
A request for subset C in block q is P_C(z+D*q*h). These requests can be
collected first and then evaluated in batches, separately for every stored
polynomial.

Each r occurs in O(log(2h)) primary ancestors. Within a secondary product
tree, the sum of degrees over each level is its number of leaves. Hence
the total stored degree is O(h log^2(2h)). The number of evaluation requests
is O((U/h) log^2(2h)). Products and all evaluations therefore cost

    soft-O(h+U/h)                                             (7)

ring operations with fast polynomial arithmetic. Constructing the integer
range trees and collecting requests has the same bound up to logarithmic
factors. A last incomplete block is inspected literally in O(h) work.
The conventional logarithmic factors are absorbed in soft-O; they are not
removed by calling the support implicit.

More conservatively, if B bounds the bit lengths of N,U and every input
coefficient, the complete construction has cost

    (h+U/h)*poly(B),                                         (8)

with deterministic integer comparisons and arithmetic. The modular
polynomial-tree contribution is soft-O((h+U/h) log N) bit operations using
fast integer multiplication and Kronecker substitution. Intermediate
integer range coordinates have O(B) bits. This statement does not assign
quasi-linear integer multiplication to Python's built-in integer backend.
All polynomial divisors used for evaluation are monic, so the construction
works over Z/NZ even for composite N and repeated query points. It does not
use the unit assumptions required for interpolation on arbitrary points.

The block products also localize a nonunit. If all included physical leaves
satisfy 1<x_i<N, scanning O(U/h) block GCDs finds either a proper factor or
a block with GCD N. Inspecting its at most h original indices then finds a
proper factor. A leaf in that domain cannot itself be divisible by N.
Thus localization preserves (8), including prime powers and repeated leaves.
Outside that domain the exact product remains valid, but a GCD of N need
not yield a proper factor through this argument.

### Applying the strip construction to the actual triangle

For a panel [L,R], 0<L<R, the upper edge is the secant of N/x and the lower
edge is the maximum of the two endpoint tangents. The tangents cross at
x=2LR/(L+R). In any supplied affine lattice context

    x=r+M*u,
    y=y0+M*s*u+M^2*v,       M>0,

the upper edge and each tangent become rational affine bounds on v with
positive denominators. Split the integer u domain after
floor((2LR/(L+R)-r)/M). The left part uses the left tangent; the right part
uses the right tangent. These domains are disjoint, even if the crossover
is integral. Both parts have form (2). Singleton panels are checked directly.
The two products consequently equal the exact distinct-x projection product
of that lattice triangle. Constructing these coefficients uses polynomial
bit cost; it is not a point-count or factor-location oracle.

This is a proved construction, rather than an implemented fast 2D product
engine. The accompanying bounded controls test its identities, range
decomposition, and products with literal arithmetic. They do not measure (7).

### Exactly when contexts can share these trees

Contexts with the same a,m,n,E,D and h have the same base points (4) and
polynomials (6). Their b,d,z offsets only change v_q,T_q and the evaluation
points. Batching complete blocks shares construction, but literal tails cost
sum_j (U_j mod h), potentially C*h for C contexts. That term cannot be omitted.

There is an exact way to batch the tails too: add the coordinate r to the
range tree and impose r<min(h,U_j-q*h) in each query. A three-dimensional
range tree has total stored polynomial degree O(h log^3(2h)) and decomposes
each such box into O(log^3(2h)) canonical subsets. Collecting complete and
partial block requests therefore costs soft-O(h+sum_j U_j/h+C), plus context
acquisition. Empty contexts have no requests. This extension is a construction
argument, checked by a bounded reference range tree; it is not an implemented
fast 3D engine or a performance result.

This is an explicit reuse condition; equal physical panel endpoints alone
do not imply it. Changing the lattice residue can change the affine slope,
the modular base points, or their ordering. Those changes need their own
construction or a new common representation.

## 3. The unmasked comparator remains decisive

For one context, ignoring (2) gives the full physical progression
z,z+D,...,z+D*(U-1). The ordinary polynomial-blocking product already has
soft-O(sqrt(U)) cost. When these are possible divisors in [2,floor(sqrt(N))],
a proper factor found outside the strip is still a valid factoring result.
Thus (7) is a stronger restricted-support contract at the same asymptotic
cost, not an asymptotic factoring improvement over that comparator.

The complete unmasked trial interval has U=Theta(sqrt(N)), giving the known
quarter-exponent product template. The established deterministic
N^(1/5+o(1)) algorithms are a stronger full-search comparator. Neither a
smaller count of retained terms nor the absence of period enumeration proves
an improvement over them.

The saturated-band result in
[factoring-periodic-cover-gate.md](factoring-periodic-cover-gate.md) concerns
unbounded projection bands, not exact triangle projection. Formula (3)
retains that distinction. Replacing a saturated band by a triangle can
reduce support, but all its contexts and their construction still count.

## 4. A lower bound on the composed full-cover budget

Use the explicit-residue acquisition model and notation of
[factoring-support-acquisition.md](factoring-support-acquisition.md),
Sections 2 and 3. In particular:

- N is odd, and a balanced physical band has L consecutive integer candidates;
- its complete partition has P panels, each with an adaptive power-of-two
  modulus m_i>=2 and product modulus m_i^2;
- T is the number of distinct retained odd physical x values across all
  contexts, including false modular candidates;
- E_i counts the represented odd residues in the longer thin tail, even
  those whose point count is zero, and W=P+sum_i E_i;
- saturated middle columns may be obtained for free in this model.

The proved acquisition inequality is

    L <= 2T+C*N^(1/4)*W,                                     (9)

where C depends only on the fixed balanced band. It permits nonuniform
moduli, adaptive partition endpoints, short panels, and empty support.
The currently explicit lifted quadratic components have the same scope
through the residue conversion stated in that note.

Now append supplied product calls with index lengths R_1,...,R_J. Assume
their images cover all T retained physical candidates. Products may overlap,
contain repeated values, include padding, or be clipped. Since a call has
at most R_j distinct physical images,

    sum_j R_j >= T,
    sum_j sqrt(R_j) >= sqrt(sum_j R_j) >= sqrt(T).            (10)

The same conclusion holds with the strip construction's input lengths U_j.
Define the declared complete-cover structural budget

    F = W+sum_j sqrt(R_j).                                   (11)

Combining W<=F and T<=F^2 with (9) yields

    L <= 2F^2+C*N^(1/4)*F.                                   (12)

If L>=c*sqrt(N) for a fixed c>0, solving this quadratic gives

    F >= [(sqrt(C^2+8c)-C)/4]*N^(1/4).                       (13)

The coefficient is positive. The proof also handles T=0: obtaining complete
empty support still incurs acquisition through (9).

**Scope.** This is a lower bound on the declared full-cover budget (11),
not on actual runtime, not on every early-factor execution, and not on all
algorithms for computing these products. In particular, (10) does not prove
that every product algorithm needs sqrt(R_j) operations. It says that this
chosen square-root budget, even after eliminating explicit-period setup,
cannot be smaller under the stated acquisition and coverage assumptions.
An early product GCD can stop a run before it pays the planned full budget.

Shared arithmetic with a single sqrt(sum R_j) budget still satisfies the
same argument, provided W remains the stipulated complete flat-residue
charge. A method that avoids those context visits, proves a stronger
structured product bound, or uses a different certificate family is outside
this result. It would need a fresh acquisition and coverage proof.

## 5. Finite controls and the decision

`checks/factoring_modular_product_cover_controls.py` checks the following
with exact integers and rationals:

- literal integer-v existence against (3), the two wrap ranges (5), and an
  independent canonical range decomposition, including signed coefficients,
  equality, repeated residues, empty support, and incomplete blocks;
- the resulting supported-index products modulo composite numbers,
  with a separate proper-domain nonunit localization check;
- actual physical triangle supports and represented thin-tail residues for
  bounded complete partitions, followed by the acquisition inequality (9)
  and finite instances of the composition step (12).

The [saved result](checks/factoring_modular_product_cover_results.json) passes
2,215 strips and 28,705 support-index identities, 22,778 rectangle queries,
2,198 product checks, 305 nonsingleton physical triangles, and 72 complete
partitions. It includes 17 whole-modulus GCD cases localized to proper leaves,
16 singleton panels, and inputs through 259 bits. Another 84 offset contexts
reuse 12 three-dimensional reference trees, including 42 partial blocks,
18 short contexts, and 12 empty contexts. These test the repaired shared-tail
accounting through 246 box queries. The normal and optimized Python records
are byte-identical. The mathematical evidence digest is
`5e453b62cda2f0df0d1a921029d23ce883ac92ef2ec67775ea3282407701fc65`.

These controls are evidence for bounded cases, not proofs of the asymptotic
bound and not a benchmark. No complete factoring method is added here.

```sh
python3 doc/theory/checks/factoring_modular_product_cover_controls.py --output /tmp/modular-cover.json
python3 -O doc/theory/checks/factoring_modular_product_cover_controls.py --output /tmp/modular-cover-optimized.json
cmp /tmp/modular-cover.json /tmp/modular-cover-optimized.json
cmp /tmp/modular-cover.json doc/theory/checks/factoring_modular_product_cover_results.json
```

The local primitive survives this gate. The present flat-context complete
factoring composition does not. Do not justify another CF factoring timing
by the reduced support-acquisition term alone. A next factoring construction
must supply a factor-blind complete family with **jointly** charged context
acquisition and products that beats the whole-progression comparator and
the relevant fifth-exponent baseline. The precise unfilled task is to share
or bypass changing modular base-point families across residues; batching
offsets of an already common tree is insufficient under (9).

## 6. Relation to established algorithms

Strassen's factorial blocking and fast product/multipoint evaluation are
established ingredients. Costa and Harvey explicitly charge the complexity
of omitted small-prime patterns in their generalized-factorial construction.
Their Section 2 interpolation-based shifts require specified units; our
monic remainder-tree statements do not invoke those shifts.
[Costa and Harvey, Faster deterministic integer factorization](https://arxiv.org/pdf/1201.2116).

Harvey's Sections 2.2 and 2.3 describe polynomial arithmetic, product trees
and the Strassen baseline. Theorem 1.1 supplies a rigorous deterministic
fifth-exponent full factoring comparator.
[Harvey, An exponent one-fifth algorithm for deterministic integer factorisation](https://arxiv.org/pdf/2010.05450).

For the ring-level distinction, generic monic multipoint evaluation works
over arbitrary rings; interpolation needs invertible point differences.
[FLINT, Multipoint evaluation and interpolation](https://fredrikj.net/fdoc/html/algorithms/polynomials/subproduct-tree.html).

These sources establish the neighboring machinery. The bounded source
review did not establish priority for the exact sorted modular-interval
construction or the range-tree variant above. The identities and scoped
proofs are recorded without a novelty claim; a new local formulation is not
by itself a new useful factoring algorithm.
