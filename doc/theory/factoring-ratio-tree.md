# Exact bounded relation reporting with an angular hull tree

## Status and purpose

This note gives an informal proof of an exact, output-sensitive collector for
the bounded arithmetic relations defined in
[factoring-relations.md](factoring-relations.md). Its implementation is
[checks/factoring_ratio_tree.py](checks/factoring_ratio_tree.py). It combines
established angular ordering and convex-support data structures; no new general
geometric primitive or general factoring complexity bound is claimed.

The preceding exact denominator join paid for every distinct denominator. The
[slab collector](factoring-ratio-slabs.md) reduces that cost but can still visit
many slabs and inspect candidates outside the requested bound. The present
structure certifies the emptiness of entire sets by their exact linear extrema.
It retains every original point and exponent witness in its leaves.

## 1. Query geometry

For a left half assignment \((u,v)\), a right half assignment \((c,d)\), and
\(H=KQ\), the target conditions are

\[
Q\mid uc-Nvd,\qquad 0<|uc-Nvd|\le H.
\]

All four coordinates are positive integers and are units modulo \(Q\). Group
right points by \(cd^{-1}\bmod Q\); the left query selects the single group
\(Nvu^{-1}\bmod Q\). For \(Q=1\), use its unique group without inversion.
Modular preprocessing is charged and performs no deletion of relation states.

Sort each right group by its exact rational angle \(c/d\). The query centre
is \(t=Nv/u\). A contiguous interval of angles falls into one of three cases:

1. All its angles are strictly below \(t\), so every residual is negative.
2. All are strictly above \(t\), so every residual is positive.
3. Its angle range contains \(t\).

For the first case, the interval contains a bounded candidate exactly when

\[
\max_{(c,d)}(uc-Nvd)\ge-H. \tag{1}
\]

For the second case, the corresponding condition is

\[
\min_{(c,d)}(uc-Nvd)\le H. \tag{2}
\]

These are attained extrema over actual stored points. A successful test
therefore certifies the existence of a qualifying point, not just the overlap
of independently computed coordinate bounds. In the third case, descend into
both children. Strict endpoint comparisons keep any equal angle in this third
case.

Actual valid `Problem` inputs have no zero residual: every active prime is
coprime to \(N>1\), implying \(\gcd(uc,N)=1\), while \(uc=Nvd\) would imply
\(N\mid uc\). Nevertheless the final leaf check explicitly rejects zero.

## 2. Exact support on monotone hull chains

Use planar coordinates \((x,y)=(d,c)\). For each internal node, store the lower
and upper convex chains of all its points in increasing \(x\). Repeated
\(x\)-coordinates contribute only their smallest \(y\) to the lower chain
and their largest \(y\) to the upper chain. This is only a hull summary: every
original point, including the others with that denominator, remains in a leaf.
Remove intermediate collinear hull vertices by exact orientation tests.

The required linear functional is

\[
f(x,y)=uy-Nvx,\qquad u>0.
\]

Its minimum is attained on the lower chain and its maximum on the upper chain.
For consecutive vertices \(i,i+1\) with strictly increasing \(x\),

\[
f_{i+1}-f_i=(x_{i+1}-x_i)
\left(u\frac{y_{i+1}-y_i}{x_{i+1}-x_i}-Nv\right). \tag{3}
\]

Lower-chain edge slopes strictly increase. Thus the signs of (3) pass from
negative to nonnegative at most once, and the values are unimodal with a
minimum. Upper-chain slopes decrease and give the analogous maximum. Comparing
adjacent functional values in binary search therefore finds the exact extremum
in \(O(\log(h+1))\) operations for \(h\) hull vertices. One-vertex chains need
one evaluation; equal adjacent values may select either minimizer or maximizer.
No floating-point slope, angle, logarithm, or approximate convex hull is used.

Low-level test APIs are `coordinate_sort(rows, work)`,
`hull_chains(sorted_coordinates, work)`, and
`support(chain, u, nv, minimum, work)`. Here `rows` may contain arbitrary
`Half(c, d, witness)` records with positive coordinates, including repeated
coordinates and collinear points. The support contract requires a nonempty
appropriate chain and positive `u` and `nv`; these conditions hold internally.
A lower chain is passed with `minimum=True`, an upper chain with `False`.

## 3. Structure, traversal, and bounded completeness

Build a balanced binary tree over each group's sorted angle sequence. A node
represents a contiguous interval of original rows. Its children split this
interval at its midpoint. Leaves hold at most \(s\) original rows; the fixed
research implementation uses \(s=8\).

The query traverses the tree as follows:

- At a leaf, directly check every original row against the residual bound.
- At a strictly negative internal node, prune it if its exact maximum is below
  \(-H\), using (1).
- At a strictly positive internal node, prune it if its exact minimum exceeds
  \(H\), using (2).
- Otherwise descend to both children.

**Theorem (exact bounded reporting).** The query reports every full signed
exponent assignment satisfying the bounded query, once each, and no others.

*Proof.* Every full exponent assignment has a unique left/right split. Its
congruence selects exactly its right modular group. The original right row
belongs to exactly one leaf and is never replaced by a hull representative. A
node containing a qualifying row cannot be pruned: in the negative case that
row makes the maximum at least \(-H\), and in the positive case it makes the
minimum at most \(H\). A node crossing the centre angle is never pruned by a
support test. Thus every qualifying row reaches its leaf check and is reported.
Every reported row is congruent by construction and passes the direct magnitude
and nonzero check. Disjoint leaves and unique half assignments prevent duplicate
reporting. QED.

The guarantee does not depend on smoothness, parity, or factor yield. Exact
smoothness and parity processing take place after collection, with the same
relation witnesses used by the direct comparators.

## 4. Why empty searches need only logarithmically many nodes

Fix one left query, and let \(z\) be the number of reported right rows. The
right slopes are distinct: normalized coprime pairs with the same rational
value would be equal, and unique prime factorization identifies their exponent
assignment.

**Theorem (output-sensitive traversal).** At each depth, at most \(z\)
strictly one-sided nodes pass their support test, and at most one node has an
angle range containing the centre. With fixed leaf size, the query costs

\[
O\bigl((z+1)\log^2(B+1)\bigr) \tag{4}
\]

exact arithmetic operations, where \(B\) bounds the group's size. More
explicitly, allowing arbitrary leaf size \(s\), a safe bound is

\[
O\bigl((z+1)(\log^2(B+1)+s)\bigr). \tag{5}
\]

*Proof.* Every successful strictly one-sided node contains at least one
reported point by (1) or (2). Nodes at one depth have disjoint row sets, so at
most \(z\) of these nodes can succeed. Since their angle intervals are ordered
and disjoint, at most one node's interval can contain the centre angle. Thus at
most \(z+1\) internal nodes at each depth expand. Every visited non-root node
is a child of an expanding node; rejected children add at most a constant factor
to the count. The tree has \(O(\log(B+1))\) levels and each support query costs
\(O(\log(B+1))\), proving the support part of (4) and (5).

For the leaf term, each visited leaf is a child of a successful one-sided node
or a crossing node. Among successful one-sided parents of leaves, disjoint
subtrees allow charging at most two child leaves to each output. A balanced
binary midpoint tree has leaf depths differing by at most one, so at most two
crossing parents can produce leaves at the bottom levels. The root may itself
be a leaf. Hence \(O(z+1)\) leaves are visited, each scanning at most \(s\)
rows, giving the final term in (5). QED.

The proof uses exact hull support. A bound based only on a node's minimum
denominator and its endpoint ratios can combine values from different points.
Passing such a bound does not certify an output, so the above charging argument
would not apply to that weaker tree.

The theorem is also not a statement that general planar strip reporting admits
this bound. These strips all contain the origin, and this common point makes
the angular split possible. It is a known restricted range-query setting.

## 5. Preprocessing, storage, and bit accounting

Let \(A,B\) be the total left and right half-list sizes, and \(Z\) the total
number of bounded candidates reported by all left queries. The implementation
sorts each modular group by angle. During recursive tree construction, children
return their point lists sorted by \((d,c)\). A parent merges these two lists
and constructs its chains by a linear monotone-chain scan. Each level therefore
performs \(O(B)\) coordinate and hull work; it does not independently re-sort
each node's point set.

With fixed \(s=8\), preprocessing takes \(O(B\log(B+1))\) arithmetic
comparisons and hull operations, following half-list generation and modular
index construction. Stored hulls have at most \(O(B\log(B+1))\) vertex
references in the worst case. Original point records remain stored once per
half list; internal hulls refer to those records. Temporary coordinate lists
used while merging need only \(O(B)\) additional references.

The raw join bound is consequently

\[
O\!\left((A+B)\log(B+1)+(A+Z)\log^2(B+1)\right), \tag{6}
\]

plus half-list construction, modular inversions and witness/output processing.
A more precise grouping bound sums the logarithms of the selected modular
groups rather than using the largest \(B\) for all queries. There are at most
\(A+B\) modular inversions, and none when \(Q=1\). Python dictionary grouping
is used in the prototype; deterministic sorted grouping gives the same stated
asymptotic bound without an expected constant-time hashing assumption.

Half-list generation materializes exponent tuples, contributing at most
\(O(m(A+B))\) coordinate work beyond its arithmetic products. Reporting each
full exponent tuple costs \(O(m)\), so output construction adds \(O(mZ)\).
The prototype canonicalizes the **global** output by exponent-tuple sorting.
This shared postprocessing adds up to \(O(mZ\log(Z+1))\) coordinate comparisons;
it cannot be absorbed into (6) without additional assumptions relating \(Z\)
and \(B\). Exact verification, smoothness testing, parity elimination and gcd
recovery are additional shared costs. Their elapsed time belongs in end-to-end
comparisons.

Let

\[
\beta=O\!\left(1+\log N+\log(Q+1)+\log(H+1)+E\sum_{p\in\mathcal A}\log p\right)
\]

bound the bit lengths of arithmetic coordinates, query coefficients and residual
bounds. Cross products, hull orientations and support values use
\(O(\beta)\)-bit integers up to constant factors. If multiplication on those
integers costs \(M(\beta)\), the comparison/hull terms in (6) cost at most
that bound times \(O(M(\beta))\), with cheaper additions and comparisons
included. Schoolbook arithmetic permits the conservative substitution
\(M(\beta)=O(\beta^2)\). Modular inverse construction separately incurs its
extended-Euclidean cost for \(O(\log(Q+1))\)-bit values. Validating prime inputs
is inherited from `Problem.validate`; its trial-primality cost is additional,
not silently polynomial in the input primes' bit lengths.

A conservative storage bound is
\(O((A+B)\beta+B\beta\log(B+1))\) bits plus exponent and output witnesses.
In the actual reference-sharing implementation, hull vertex references only
need \(O(\log(B+1))\) bits each rather than duplicating the coordinates.
Materialized exponent tuples add
\(O((A+B)m\log(E+2))\) bits, with further space for retained output.

The counters distinguish direct leaf residual checks from angular endpoint tests
and hull dot products. A reduced `residual_evaluations` counter alone is not a
runtime improvement: support and preprocessing arithmetic must be charged too.
The implementation records hull-building comparisons, orientations, vertex
storage, node visits, support calls, support comparisons and dot products.
These are selected work categories, not a complete machine-instruction count.

## 6. What this changes, and what it does not

For a balanced exponent split with \(T=(2E+1)^m\) full assignments, the exact
half-list sizes are \(A=(2E+1)^{\lfloor m/2\rfloor}\) and
\(B=(2E+1)^{\lceil m/2\rceil}\). For even \(m\), both equal
\(\sqrt T\). For odd \(m\), the larger size is
\(\sqrt{(2E+1)T}\), which is within a constant factor of \(\sqrt T\)
only when \(E\) is fixed. For even \(m\), or fixed \(E\), the raw
collector therefore has an output-sensitive

\[
O\!\left((\sqrt T+Z)\operatorname{polylog}(T+1)\right)
\]

arithmetic bound, with the separately stated bit, witness, validation and
postprocessing costs. Unlike the denominator join, it does not pay one query
operation per distinct denominator. Unlike the slab collector, it does not
need a condition on the larger output set \(Z(2H)\) to prove its query bound.

This is a bound for a declared finite relation box. Factoring still requires a
rule choosing the box and modulus, enough suitable smooth relations, their
linear dependencies, and a nontrivial square-congruence witness. None of those
yield or parameter-selection guarantees follows from faster exact reporting.
The cheap single-window comparator may also be faster on particular cohorts,
despite its weaker worst-case candidate bound; measured comparisons decide that
practical question.

There is a simple structural observation about these point sets. Before modular
grouping or angular restriction, a whole half box has convex hull equal to the
triangle with vertices \((c,d)=(1,1),(P,1),(1,P)\), where
\(P=\prod p^E\). Indeed, every point has \(c,d\ge1\),
\(cd\le P\), and \(c+d\le cd+1\le P+1\), and all three vertices occur.
The degenerate case \(P=1\) is a single point. Restricted groups need not have
constant-size hulls, so this observation is not used to claim a stronger bound;
actual chain sizes are recorded as an empirical property.

## 7. Prior-art boundary

Benbernou, Ishaque and Souvaine's
[*Data Structures for Restricted Triangular Range Searching*
(2008)](https://cccg.ca/proceedings/2008/paper03.pdf) treats triangles containing
the origin and explains the angular-interval plus halfplane decomposition.
It also notes that an origin-containing convex polygon can be decomposed into
these restricted triangles. Our strip geometry fits that established setting.

Static planar halfplane reporting with \(O(n\log n)\) preprocessing and
\(O(\log n+k)\) queries is summarized in Section 1 of Chan's
[*Three Problems about Dynamic Convex Hulls*
(2011)](https://tmc.web.engr.illinois.edu/env_3_11.pdf). Applying a stronger
halfplane reporter at canonical angular intervals can improve the output term
over the elementary support-and-recursion implementation here. We have not
implemented that data structure and do not attribute its optimal query bound to
this prototype.

The research result to assess is the concrete exact collector, its independently
checked completeness, its fully charged comparison with direct arithmetic
methods, and whether it helps obtain useful factoring relations. A fresh
benchmark advantage would not by itself establish mathematical novelty of the
angular hull tree.
