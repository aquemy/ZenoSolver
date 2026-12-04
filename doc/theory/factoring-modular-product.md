# Products over modular intervals without listing their full support

Status: an exact arithmetic primitive, an informal cost proof, and independent
literal controls. No useful complete factoring cover, timing advantage, new
factoring exponent, or mathematical priority is established.

The product below previously appeared to require preparing every occupied
residue. Blocking changes that obligation: modular wrapping is a threshold
query on one short sorted list. The resulting product tree is reused across
blocks, including physical interval clipping.

## 1. Supplied inputs and output

Let N>=2, m>=1 and R>=0 be integers. Let c,t,z,d be arbitrary signed integers.
For j=0,...,R-1 define

    u_j = (c*j+t) mod m,  0<=u_j<m,
    x_j = z+d*u_j.                                         (1)

An optional closed physical interval [L,U], with L<=U, retains only leaves
with L<=x_j<=U. With no clip all leaves are retained. The required output is

    P = product_(retained j) x_j mod N.                     (2)

Empty products are one. Repeated residues and physical leaves keep their
multiplicity. No invertibility or coprimality of c,d,m,N is assumed. In
particular, m=1, d=0 and R larger than the residue period are permitted.

These parameters are supplied. The theorem does not acquire a valid factor
region or establish that the selected leaves contain a divisor of N.

For d>0 the physical clip is equivalent to

    max(0,ceil((L-z)/d)) <= u <= min(m-1,floor((U-z)/d)).

For d<0 use ceil((z-U)/(-d)) and floor((z-L)/(-d)) instead. For d=0 retain
every u if z belongs to the clip, otherwise none. Denote the resulting
integer interval by [l,v], which may be empty. This conversion takes a
constant number of signed integer operations; it does not inspect R leaves.

## 2. One short list handles every modular wrap

Choose 1<=h<=R when R>0 and write j=q*h+r, 0<=r<h. Prepare

    w_r = c*r mod m,
    s_q = c*q*h+t mod m.

For each complete block,

    u_(qh+r) = w_r+s_q-m*epsilon,
    epsilon = 0 if w_r<m-s_q, otherwise 1.                 (3)

Sort the h values w_r, preserving repetitions. For epsilon=0, retained values
are exactly those in

    [0,m-s_q-1] intersect [l-s_q,v-s_q].

For epsilon=1 they are exactly those in

    [m-s_q,m-1] intersect [l-s_q+m,v-s_q+m].                (4)

Thus there are at most two sorted intervals, including closed endpoints and
the equality w_r=m-s_q. Binary searches locate their positions even when
values repeat. Each retained leaf contributes

    (z+d*(s_q-m*epsilon)) + d*w_r.                          (5)

As a small example, take m=11,c=4,t=2,R=8,z=2,d=1 and h=3. The base list is
0,4,8. Complete-block shifts are 2 and 3. The physical leaves, in their
original order, are 4,8,12,5,9,2,6,10. Clipping to [3,10] keeps
4,8,5,9,6,10, whose product is 86,400, or 6 modulo 77. The first block loses
an upper-clipped leaf; the next loses its wrapped leaf. The last two leaves
are a literal tail shorter than h.

## 3. Batch queries at product-tree nodes

Build a balanced binary tree over the sorted list. For every node containing
positions I store the monic polynomial

    F_I(X) = product_(r in I) (X+d*w_r) mod N.              (6)

A sorted interval is a disjoint union of O(log(h+1)) canonical tree nodes.
For each interval in (4), request the corresponding node values at
X=z+d*(s_q-m*epsilon). Multiplying those values gives that block's exact
product. All requests to the same node are collected and evaluated together
by a monic subproduct/remainder tree. Query points may repeat.

Every polynomial division is by a monic polynomial. Reversing that divisor
produces a series with constant coefficient one; Newton inversion therefore
uses only ring additions and multiplications. It never divides by an
unverified residue modulo N. Composite N and repeated roots cause no problem.

Process the remaining R mod h indices literally. There are fewer than h.
Multiplying complete-block and tail products proves (2).

## 4. Construction, query and bit costs

Put Q=floor(R/h). The total degree of all stored node polynomials is
O(h log(h+1)): each base leaf appears in at most one node per depth. The
number of requested node values is O(Q log(h+1)). The tree is built once,
not once per block. There are O(h) base residues and O(Q) shifts.

Assume polynomial multiplication and monic multipoint evaluation have their
usual quasi-linear bounds, with logarithmic factors suppressed. If node I
has degree d_I and receives q_I requests, its evaluation costs
soft-O(d_I+q_I). Summing over used nodes, and adding construction, assembly,
sorting, index arithmetic and the tail, gives

    soft-O(h+R/h) arithmetic size.                         (7)

Here sorting and index division are explicitly additional integer operations,
not unit-cost ring operations hidden in polynomial evaluation. The ring part
has the same soft bound. Taking h=ceil(sqrt(R)), clipped to R, gives
soft-O(sqrt(R)) size. R=0 and an empty coordinate clip return immediately.

For bit accounting, let B bound the bit lengths of every supplied integer,
including N,m,c,t,R,z,d, a supplied custom block size, and the clip endpoints.
The implementation clips a custom block size to R but still charges reading
its original bits. Intermediate unreduced indices,
shifts and physical values have O(B) bits. Reduced polynomial coefficients
have at most log2(N)+1 bits. Carry-safe Kronecker multiplication with a fast
integer multiplier, monic Newton inversion and product/remainder trees yield
a conservative bound

    (h+R/h) poly(B) bit operations,                        (8)

or soft-O((h+R/h)B) with standard quasi-linear integer arithmetic. The logarithmic
factors include polynomial degree, query count, sorting and GCD work. The
stored tree, requests and block products occupy soft-O((h+R/h)B) bits.
An explicitly unbalanced choice of h must retain both terms in (7).

Standard fast polynomial construction, monic remainder and multipoint tools
are reviewed in Section 2 of Harvey's
[*An exponent one-fifth algorithm for deterministic integer factorisation*](https://arxiv.org/pdf/2010.05450),
which was opened for this note. Their use here is not a novelty claim. The
specific question investigated here is how to express the wrap and clipping
queries so that their total degree and request counts stay small.

## 5. GCD answers and properly bounded localization

The implementation returns P and g=gcd(P,N) in every case.

- If g=1, every retained leaf is coprime to N.
- If 1<g<N, g itself is a proper divisor.
- If g=N, the product alone does not identify a proper divisor.

For the last case assume every retained physical leaf satisfies 1<x_j<N.
A sufficient certificate is obtained from the two endpoint values of
z+d*u on [l,v]. Requiring their minimum to exceed one and maximum to be
less than N certifies all retained leaves without an R-element scan. It may
conservatively fail when unused coordinates make the endpoint test too weak.

Under that certificate, scan the already computed O(Q) block products until
one has nonunit GCD. A proper block GCD is an answer. Otherwise its GCD is N;
scan only its at most h original indices, applying the clip. Some retained
leaf is nonunit, and none has GCD N because 1<x_j<N. Hence a proper factor
is found. Total additional work is O(Q+h) GCDs and index operations, within
(7)--(8), including prime powers and repeated leaves.

Without the domain certificate, a whole-modulus GCD may return unresolved.
For example a selected zero leaf is not a factor certificate. The routine
never reports absence of factors of N from an unresolved case. Even a unit
product excludes only the supplied leaves; completeness of a factoring cover
is an entirely separate requirement.

## 6. Implementation and checking contract

The standalone [module](checks/factoring_modular_product.py) exposes

    modular_product(N,m,c,t,R,z=0,d=1,
                    clip=None,block_size=None,backend='python')
    verify_result(result,backend='python')

The Python keyword spelling uses lowercase n and r. The returned record has
input metadata, exact product, retained count, GCD, an optional proper factor,
a status, the conservative localization-domain flag, and work counters.
Strict integer validation rejects booleans and floats.

The portable backend uses carry-safe byte packing and Python integer
multiplication. It is not a naive polynomial implementation, but CPython's
integer multiplication is not assumed quasi-linear. Consequently (7) is a
structural and fast-arithmetic theorem, not a square-root wall-time claim for
this backend. Counters expose coefficient traffic and packed integer sizes.
An optional already installed python-flint backend performs polynomial
multiplication through fmpz_mod_poly_ctx; the remaining monic arithmetic is
shared. The [official API documentation](https://python-flint.readthedocs.io/en/latest/fmpz_mod_poly.html)
was opened. No library installation or performance measurement was needed.

The semantic checker reconstructs the transformed clip and recomputes the
product with a different near-square-root blocking. Its structural cost is
within (7), even when the generator used an unbalanced block. It does not
invoke the public generator, but it shares the monic polynomial primitives
and core block evaluator. It is therefore an alternate-decomposition check,
not a fully independent implementation. Diagnostic counter types are checked;
their numerical truth is not part of the semantic certificate. The separate
literal controls supply an independent bounded oracle.

## 7. Controls and remaining factoring obligation

The [control script](checks/factoring_modular_product_controls.py) and
[portable result](checks/factoring_modular_product_results.json) contain:

- 1,607 exact products against 37,414 literal index evaluations, including
  21,020 retained leaves and 9,060 repeated selected leaves.
- 240 independent naive polynomial multiplication checks, 240 monic-division
  checks, and 240 literal multipoint problems with 1,921 evaluation points.
- Empty products, m=1, c=0, d=0, signed parameters, positive and negative
  physical slopes, exact clip boundaries, periods shorter than R, unbalanced
  block sizes and large supplied coefficients. Growing default-block cases
  use R=256,1024,4096, with a complete literal oracle for each.
- Actual product-GCD, block-GCD and within-block leaf-GCD recovery; whole-
  modulus unresolved cases; 54 generator-disabled semantic checks.
- 648 corrupted results and 37 malformed inputs rejected. Structural degree,
  request-count and one-block localization bounds are checked separately.

Normal and optimized Python records are byte-identical. The same controls
also pass through installed python-flint 0.8.0, with identical mathematical
evidence apart from backend metadata. Its separate
[result](checks/factoring_modular_product_flint_results.json) is retained.
These are correctness and structural controls, not timings. The evidence digest is
`760a83c5a89fe1d5b420dccbdf347bf3212c5004a65e924ea6170a5b84e7bd56`.

For an affine band l<=a*u+b*v<=h with coprime a,b and b>0, a thin level
interval K=h-l+1<b selects a modular interval permutation using a inverse
modulo b. Thus the primitive can remove its explicit K-residue preparation.
However, the existing full-radius CF cover has K>=b in the established
large-parameter regime, so that family supplies no sparse pattern to exploit.
See the [periodic gate](factoring-periodic-cover-gate.md). Exact triangle
restrictions, all residue contexts, repeated periods and complete coverage
must still be acquired and charged. A future complete construction must beat
both the unmasked physical-interval product and existing factoring methods,
not merely the old explicit-pattern implementation.

```sh
python3 doc/theory/checks/factoring_modular_product_controls.py --output /tmp/modular-product.json
python3 -O doc/theory/checks/factoring_modular_product_controls.py --output /tmp/modular-product-optimized.json
cmp /tmp/modular-product.json /tmp/modular-product-optimized.json
cmp /tmp/modular-product.json doc/theory/checks/factoring_modular_product_results.json
```
