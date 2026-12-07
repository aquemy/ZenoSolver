# Exact relation search with rational windows and denominator slabs

## Scope

This note proves completeness and a candidate-work bound for the bounded relation
problem in [factoring-relations.md](factoring-relations.md). It does not prove a
new factoring complexity bound, sufficient relation yield, or novelty of the
geometric primitives. The implementation is
[checks/factoring_ratio_slabs.py](checks/factoring_ratio_slabs.py).

Use the existing split into left pairs \((u,v)\) and right pairs \((c,d)\), with
positive integer coordinates, disjoint prime supports, and the same valid
`Problem` assumptions. Write

\[
H=KQ,\qquad R=uc-Nvd.
\]

A bounded candidate has \(Q\mid R\) and \(0<|R|\le H\). Let \(Z(H)\) be the
number of such candidates in the entire exponent box. When a larger argument is
used, the prime sets, exponent bounds and modulus remain unchanged. In
particular, \(Z(2H)\) is a different output count, not another name for \(Z(H)\).

## 1. Rational windows preserve every candidate

As before, group right points by the modular ratio
\(s=cd^{-1}\bmod Q\). A left point needs only the group
\(s=Nvu^{-1}\bmod Q\). All inverses exist under the problem assumptions.
The case \(Q=1\) has one group and needs no inverse.

Within such a group, sort the exact rational slopes \(c/d\). Comparisons use
cross products, without floating-point logarithms or division. If every point
in a subgroup has \(d\ge D>0\), then

\[
|uc-Nvd|\le H
\quad\Longrightarrow\quad
\left|\frac cd-\frac{Nv}{u}\right|\le\frac{H}{uD}. \tag{1}
\]

Therefore two binary searches for the rational interval

\[
\left[\frac{NvD-H}{uD},\frac{NvD+H}{uD}\right] \tag{2}
\]

retrieve a superset of the bounded candidates. Recompute each retrieved
residual and retain it only when it satisfies the original bound. Negative
lower endpoints and equality at either endpoint are handled exactly.

The `window` comparator uses a single slope-sorted list for each modular ratio,
with \(D\) its actual minimum denominator. This is an inexpensive baseline;
its candidate inflation can be as large as the ratio of the group's maximum
denominator to its minimum. It must be included when evaluating any more
elaborate index. A stronger index that is slower than this comparator has not
established a practical advantage.

## 2. Dyadic slabs bound the extra work

The `slabs` method partitions each modular ratio group further according to

\[
D=2^j\le d<2^{j+1}=2D.
\]

The slab index is the denominator's integer bit length minus one. Each right
point belongs to exactly one slab and keeps its exponent witness. Sort each
slab by \(c/d\), then use (2) independently in each compatible slab.

**Theorem (bounded completeness and expanded-output work).** The slab method
reports exactly all candidates counted by \(Z(H)\), once each. If \(C\) is the
number of retrieved pairs subjected to the final residual check, then

\[
Z(H)\le C\le Z(2H). \tag{3}
\]

*Proof.* For a qualifying full exponent assignment, its unique half-pair has the
required modular ratio. Its denominator belongs to one visited slab. Equation
(1) places its slope in that slab's searched interval, and the final exact check
retains it. Conversely, every retained pair passes the congruence by modular
grouping and passes the original magnitude bound by explicit checking. Unique
half assignments and unique slab membership prevent duplicates.

For any retrieved pair in a slab, (2) and \(d<2D\) imply

\[
|uc-Nvd|=ud\left|\frac cd-\frac{Nv}{u}\right|
\le H\frac dD<2H.
\]

Its residual is divisible by \(Q\). It cannot be zero: the active primes are
coprime to \(N>1\), so \(\gcd(uc,N)=1\), whereas \(uc=Nvd\) would imply
\(N\mid uc\). Thus every retrieved pair is counted in \(Z(2H)\). When \(H=0\),
there are no retrieved pairs for the same reason. QED.

The theorem permits many candidates just outside the requested boundary.
Neither \(Z(2H)=O(Z(H))\) nor a favorable ratio of these quantities is assumed.
Measurements must record the extra candidates. This is a safe superset search,
not state dominance or deletion of a relation with an inconvenient signature.

## 3. A modular spacing bound

Distinct right points have distinct reduced slopes: prime factorization makes
the signed exponent assignment uniquely recoverable from the coprime pair
\((c,d)\). For two points in the same modular ratio group,

\[
c_1d_2-c_2d_1\equiv0\pmod Q.
\]

Since their slopes differ, this determinant is a nonzero integer multiple of
\(Q\). In a slab with both denominators below \(2D\), their slope separation is
therefore strictly greater than \(Q/(4D^2)\). The query interval has length
\(2H/(uD)\), so it contains at most

\[
1+\frac{8HD}{uQ}=1+\frac{8KD}{u} \tag{4}
\]

points, with the right side interpreted as a real upper bound on the integer
count. The modulus improves the spacing by a factor of \(Q\), exactly
cancelling \(Q\) in the residual budget \(H=KQ\).

Let \(d_{\max}\) be the largest right denominator and
\(L=1+\lfloor\log_2d_{\max}\rfloor\). Summing (4) over dyadic slab minima,
whose sum is less than \(2d_{\max}\), gives for each left point

\[
C_{u,v}\le L+\frac{16K d_{\max}}u. \tag{5}
\]

Also \(C_{u,v}\) cannot exceed the size of its compatible modular group. These
bounds can be combined by taking the smaller one. They show a concrete regime
of cheap queries when \(u\) is large relative to \(K d_{\max}\); they do not
assert that most left assignments occupy that regime. A full exponent box
contains small numerators, including one, and those entries must still be
processed.

## 4. Complexity and bit costs

Let \(A,B\) be the left and right list sizes. The raw collector, excluding
output witness copying, has the conservative exact-arithmetic bound

\[
O\!\left((A+B)+B\log(B+1)+A L\log(B+1)+Z(2H)\right), \tag{6}
\]

plus the cost of at most \(A+B\) modular inverses. The actual query bound sums
only compatible, nonempty slabs. Storage is \(O(A+B)\) arithmetic records plus
reconstruction data and retained outputs. Each sorted subgroup is disjoint;
there is no \(B\times L\) duplication of points. The simple `window` comparator
replaces the \(A L\) term by \(A\), at the expense of a potentially much larger
candidate count.

The half-list generator stores complete exponent tuples, whose construction and
storage have an additional coordinate cost. Materializing \(Z(H)\) exponent
witnesses costs \(O(mZ(H))\); canonical output sorting costs up to
\(O(mZ(H)\log(Z(H)+1))\) coordinate comparisons. All implementations include
this sorting for reproducible comparison. Smoothness tests, independent
verification, parity processing and factor recovery are additional shared work.

A sufficient integer bit-length bound is

\[
\beta=O\!\left(1+\log N+\log(Q+1)+\log(H+1)+E\sum_{p\in\mathcal A}\log p\right).
\]

Cross-product comparisons and final residual checks use \(O(\beta)\)-bit
integers up to a constant factor. Charging \(O(\beta^2)\) per multiplication
provides a conservative schoolbook bit bound for the comparison and residual
terms in (6). Modular inversions add their extended-Euclidean bit cost on
\(O(\log(Q+1))\)-bit inputs. No unit-cost assumption for arbitrarily large
integers is intended. The prototype's primality validation is inherited from
`Problem.validate`; its cost is also additional and included in elapsed time.

As a conditional growing-family statement, if \(A\asymp B\to\infty\),
\(L\) and \(\beta\) are polylogarithmic in \(B\), and
\(Z(2H)=O(B\operatorname{polylog}B)\), then the slab collector takes
\(O(B\operatorname{polylog}B)\) bit operations apart from validation and
relation processing. A compatible-residue Cartesian collector that checks
\(\Theta(B^2)\) pairs takes quadratically many residual evaluations. This
statement is parameterized by an explicit, checkable expanded-output condition;
it is not a proof that useful factoring instances satisfy that condition.
Globally impossible queries rejected by elementary size bounds are not evidence
of useful acceleration.

## 5. Extensions and prior-art boundary

Geometric slabs \(D\le d<\rho D\), for fixed rational \(\rho>1\), would give
\(C\le Z(\rho H)\) and \(O(1+\log d_{\max}/\log\rho)\) slab visits per query.
That trades more index queries for a tighter residual envelope. It is a theorem
extension, not an implemented or tuned parameter in this probe. Defining and
computing those slab boundaries requires exact arithmetic too.

Ratio ordering and coarse range reporting are established geometric ideas. The
present contribution is an explicit safe application to this bounded arithmetic
collector, with a measurable candidate inflation bound. It is not claimed as a
new general range-searching data structure.

There is also a stronger exact geometric avenue. Every strip
\(|uc-Nvd|\le H\) contains the origin. On either side of its centre ray, the
query is an angular interval plus a single halfplane. Origin-containing polygon
queries are a known restricted range-searching problem; Benbernou, Ishaque and
Souvaine give near-linear-space, polylogarithmic-query reporting structures for
this class in [*Data Structures for Restricted Triangular Range Searching*
(2008)](https://cccg.ca/proceedings/2008/paper03.pdf). This means a generic
square-root lower-bound intuition for unrestricted triangle queries would be
misleading here.

For context, static planar halfplane reporting with \(O(n\log n)\)
preprocessing and \(O(\log n+k)\) query time is summarized in Section 1 of
Chan's [*Three Problems about Dynamic Convex Hulls*
(2011)](https://tmc.web.engr.illinois.edu/env_3_11.pdf). Applying such a reporter
to canonical angular intervals yields an exact-output alternative. Its
implementation and empirical comparison are separate from the slab theorem;
ordinary sorted-window search remains a required inexpensive baseline.
