# A paid product recurrence for one rational strip

Status: proved bounded-family identities and a cost gate, 2026-12-04. This is
an independently derived specialization of known polynomial blocking. It is
not a new complete factorer, a novelty claim, or a measured speedup.

The useful question is precise: can a strip's candidate product be evaluated
without visiting every candidate, after charging acquisition of the strip's
repeating pattern and localization of a nontrivial GCD? For the periodic family
below the answer is yes, with a square-root product bound and an explicit
pattern-acquisition term. A logarithmic-time floor-count routine by itself
does not provide that bound for a general strip.

## 1. Exact family and the meaning of a product result

Let N >= 3, m >= 1, a,b integers, 0 <= w <= m, and K >= 0. Set

    e(i) = floor((a i+b+w)/m) - floor((a i+b)/m),   0 <= i < K.

Then e(i) is either zero or one. For w >= 1 it is exactly the number of integer
j in the closed thin strip

    (a i+b+1)/m <= j <= (a i+b+w)/m.

For w=0 the support is empty. The one-unit offset is essential: these closed
bounds give the stated floor difference even when an endpoint is integral.

Let x_i = r+d i, with integers d >= 1 and r >= 2, and assume x_i < N for every
0 <= i < K. Define

    P_K = product over i with e(i)=1 of x_i, modulo N.

If gcd(P_K,N)=1, no represented x_i is a divisor of N. More strongly, every
represented x_i is coprime to N. A proper GCD is a valid factor of N, although
it need not be a represented x_i. A GCD equal to N requires localization.
Because every leaf lies strictly between 1 and N, any nonunit leaf has a
proper GCD with N. This assumption avoids treating a zero residue itself as
a recovered proper factor.

The result concerns this supplied family only. It is not a primality result
unless a separate cover argument includes every required candidate divisor.

## 2. Period acquisition is part of the algorithm

Write

    g = gcd(a,m),   p = m/g,
    S = {j : 0 <= j < p and e(j)=1},   R = |S|.

The convention gcd(0,m)=m gives p=1 when a=0. Since a p/m=a/g is an integer,

    e(i+p) = e(i).

Thus p is a valid period, though it need not be the smallest period of this
particular support. The prefix count is the difference of two ordinary floor
sums:

    E(t) = sum_{i=0}^{t-1} floor((a i+b+w)/m)
         - sum_{i=0}^{t-1} floor((a i+b)/m).

Euclidean floor sums evaluate E(t) in a number of integer arithmetic operations
polynomial in the input bit length. They also allow exact rank selection by
binary search. Consequently R=E(p) is cheap, and acquiring the explicit list
S costs at most O((R+1) log(p+1) log(m+1)) arithmetic operations under the
usual Euclidean floor-sum accounting, with bit costs charged separately.
The logarithmic factors can instead be absorbed into poly(B), where B bounds
the binary lengths of the inputs and indices.

The new product construction below uses this explicit S. Its cost R is not
removed by describing S with one floor formula. A direct strip-selection
routine can change the acquisition constants but does not make its R outputs
free. If K<p, acquire only the occupied prefix [0,K); acquiring an unused full
period would be an avoidable cost.

## 3. Exact polynomial recurrence and blocking theorem

Suppose K=q p+t, 0 <= t < p, with q >= 1 and R >= 1. Define

    F(Z) = product_{j in S} (r+d j+d p Z),
    U_0 = 1,   U_{ell+1} = F(ell) U_ell.

Then

    P_K = U_q * product_{j in S, j<t} (r+d(q p+j)).                 (1)

All operations in (1) can be performed in Z/NZ. No coefficient, slope, or
index difference is assumed invertible.

For an integer block length 1 <= h <= q, form

    G_h(Z) = product_{ell=0}^{h-1} F(Z+ell).

Construct G_h directly from its hR affine factors. It has degree at most hR.
For Q=floor(q/h), evaluate it at 0,h,...,(Q-1)h. These Q values are exactly the
products for Q complete groups of h periods. Multiply the remaining fewer
than h periods and the final partial period literally. There are fewer than
hR+R such remaining factors.

Using product trees and monic multipoint remainder trees, the complete cost
is bounded by

    (R+1) poly(B) integer work for pattern acquisition,
    soft-O(hR + q/h + R + 1) ring operations and GCD work.         (2)

Here soft-O hides polylogarithmic factors in the displayed sizes. Equivalently,
with a polynomial multiplication cost M_poly(D), the construction/evaluation
part is O(M_poly(hR+Q) log(hR+Q+2)) ring operations, plus the indicated tails
and localization. Monic remainder trees do not require distinct evaluation
points or invertible differences, so this bound applies over the composite
ring Z/NZ. Fast interpolation formulas with unverified unit denominators are
not being used.

Choose h=1 if q<R, and h=ceil(sqrt(q/R)) otherwise. In the latter case h<=q,
hR<=sqrt(Rq)+R, and q/h<=sqrt(Rq). Thus (2) gives

    soft-O(R + sqrt(Rq) + 1),                                    (3)

apart from bit-cost factors. If T is the number of retained columns, then
T=qR+E(t), so this is also soft-O(R+sqrt(T)+1). A conservative full bit bound
is (R+sqrt(T)+1) poly(B), rather than a unit-cost claim about large integers.
Memory is soft-O(hR+q/h+R+1) residue words for the direct implementation.

R=0 gives the empty product immediately. If q=0, the present construction
only gives the explicit-prefix fallback, soft-O(T+1) work. It supplies no
square-root bound for an arbitrary unrepeated prefix.

### Localization remains within the same bound

Retain the Q block values and the remainder/tail factors. If the final GCD is
N, inspect these values until a nonunit component is found. If that component
already has a proper GCD, return it. Otherwise reconstruct the at most hR
physical factors of that block and inspect their GCDs. One must be nonunit,
and every such leaf GCD is proper by the range assumption in Section 1.

This simple procedure costs O(Q+hR+R) further modular/GCD operations. A
product-tree descent can reduce the number of GCD calls, but is unnecessary
for the asymptotic bound. Repeated residues and prime powers do not invalidate
the argument: it uses divisibility of an actual product and performs no
cancellation or division.

## 4. What this buys, and the stronger baseline it must beat

The recurrence handles many repetitions of a paid finite support pattern.
It does not establish cheap acquisition of a short pattern for the actual
factoring panels. Large p with q=0, or R comparable to the full search size,
removes the proposed saving. The stated period may itself be needlessly long;
for example w=m has all columns occupied and should use an ordinary arithmetic
progression directly, rather than acquiring p identical support decisions.

There is also a stronger global-factor baseline than literal enumeration:
ignore the strip mask and batch the whole progression x_0,...,x_{K-1}. The
same polynomial-block construction with one affine factor per step costs
soft-O(sqrt(K)+1). A factor found outside the strip support is still a useful
factor of N; it is not a witness that the strip contains a divisor. A unit
product for this superset safely excludes the strip.

Therefore a proposed use of (3) must beat both paid explicit support and this
full-progression baseline, after adding the costs of choosing and covering
all required families. The comparison must also include the incumbent
complete factorer. A smaller local product does not alone imply a smaller
complete search cost.

The relevant primary precedent is the polynomial blocking in Bostan, Gaudry,
and Schost, *Linear Recurrences with Polynomial Coefficients and Application
to Integer Factorization and Cartier-Manin Operator*, SIAM J. Comput. 36(6),
2007, pp. 1777-1806, DOI 10.1137/S0097539704443793. Their introduction, especially
pp. 1779-1780, explains the Strassen factorial product construction; Section 2
states the arbitrary-ring polynomial arithmetic used here. This note applies
those ingredients to the explicitly acquired periodic strip, without claiming
that specialization is new. [Opened full primary text](https://specfun.inria.fr/bostan/publications/BoGaSc07.pdf).

## 5. A precise failure of the naive Euclidean-product transfer

The existing count and fixed-moment recursions exploit the fact that summing a
fixed-degree polynomial over a prefix produces another fixed-degree
polynomial. That closure does not carry over merely by replacing sums with
products.

For example, take n>=1, 0<a<m, and 0<=b<m, and define

    W(z) = product_{i=0}^{n-1} (z+i)^floor((a i+b)/m),
    Y = floor((a(n-1)+b)/m),
    t_j = ceil((j m-b)/a),   1<=j<=Y.

Exchanging rows and columns gives the exact identity

    W(z) = product_{j=1}^{Y} product_{i=t_j}^{n-1} (z+i).          (4)

Writing (z)_v=product_{i=0}^{v-1}(z+i), its quotient form is

    W(z) * product_{j=1}^{Y} (z)_{t_j} = ((z)_n)^Y.               (5)

Unlike a bounded-degree prefix power sum, (z)_{t_j} has degree t_j. Formula
(5) does not close the recursion within a fixed-size family of scalar
polynomials. Materializing those factors charges their degrees; recursively
evaluating them requires a separate algorithm and a full cost analysis.
A logarithmic Euclidean recursion depth is not a logarithmic product cost.

Nor is the quotient in (5) automatically an executable modular division.
For n=4,m=3,a=1,b=0,z=3,N=15, its integer numerator is 360, its denominator is
60, and W=6. Both numerator and denominator are zero modulo 15. The congruence
0=0 does not determine the quotient 6. A denominator GCD may give a proper
factor, or it may equal N and require localization; neither case licenses an
inverse. Charged GCD branching can be useful for global factoring, but must
be included in a proposed recurrence rather than assumed away.

This is an obstruction to that specific count-to-product derivation, not a
lower bound on all product algorithms. A high polynomial degree is not by
itself an evaluation lower bound: the factorial example and Section 3 already
show otherwise. A different product recurrence, a compact shift operator, or
a structured resultant remains possible if its setup, coefficient growth,
nonunit handling, and localization are accounted for.

## 6. Bounded independent arithmetic checks

The retained controls are
[`factoring_implicit_product_controls.py`](checks/factoring_implicit_product_controls.py)
and [`factoring_implicit_product_results.json`](checks/factoring_implicit_product_results.json).
They compare literal integer strip inequalities and selected products with an
independently acquired period, explicitly multiplied block polynomials, and
Horner evaluation. The fixed grid uses m=1,...,8, signed a,b, w=0,...,m,
empty/prefix/full/repeated periods, physical strides 1,2,3, and composite
moduli 15,21,25,35,49,77. The recorded checks passed:

- 12,580 strip/period identities, including integral strip endpoints.
- 2,300 exact period acquisitions with 4,806 selected coordinates, and 37,740
  product decompositions.
- 32,040 block-polynomial evaluations, including 6,941 nonunit leading
  coefficients, and 14,877 balanced-cost inequalities.
- 34,251 cases satisfying the proper physical leaf range.
- 5,124 full-modulus GCD localizations, including 3,272 requiring a scan inside
  a block rather than a proper GCD from the block itself.
- 1,792 integer cross-multiplied identities (5), plus the explicit 0/0 modular
  example above.

The evidence digest is
`d548270f851f395fc9df6e771923ab4c73aa4cff11035b00102e52bf7685b971`.
Normal and optimized Python produce byte-identical records. Run from the
repository root:

```sh
python3 doc/theory/checks/factoring_implicit_product_controls.py --output /tmp/implicit-product.json
python3 -O doc/theory/checks/factoring_implicit_product_controls.py --output /tmp/implicit-product-optimized.json
cmp /tmp/implicit-product.json /tmp/implicit-product-optimized.json
cmp /tmp/implicit-product.json doc/theory/checks/factoring_implicit_product_results.json
```

These bounded controls support the identities; the symbolic arguments supply
the general claims. They are not performance measurements or a complete
factoring implementation.

## 7. Decision for this research cycle

The bounded positive result is a costed periodic-strip product primitive.
The next gate for any implementation is to exhibit naturally generated
factoring families with small paid R and enough repetition q that
R+sqrt(Rq), plus family acquisition and complete-cover costs, improves on the
whole-progression and incumbent-search baselines. No such complete-family
advantage is established here.

Do not promote a proposed Euclidean product recursion on its shallow call
depth alone. Require an explicit recurrence state, every polynomial degree or
shifted evaluation it creates, and a nonunit/localization path. If those costs
expand to the candidate count or to the existing progression product bound,
stop that proposed compression while retaining the exact algebraic identity.
