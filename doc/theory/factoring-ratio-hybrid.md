# A lazy window and hull-tree relation collector

## Scope and fixed rule

The [exact angular hull tree](factoring-ratio-tree.md) provides an
output-sensitive query bound, but building and querying hulls can cost more than
a [single rational window](factoring-ratio-slabs.md) on easy instances. The
hybrid begins with the cheap window and pays for the tree only after a bucket
has consumed a declared amount of coarse scanning work. The implementation is
[checks/factoring_ratio_hybrid.py](checks/factoring_ratio_hybrid.py).

For each modular-ratio bucket containing \(B_j\ge1\) right rows, sort its
exact angles once, remember its minimum denominator, and initialize

\[
W_j=B_j\max\{1,\lceil\log_2 B_j\rceil\},\qquad S_j=0. \tag{1}
\]

These are exact integer quantities; the implementation computes the ceiling by
integer bit length. The threshold is fixed independently of instance outcomes.

For a query to an unconverted bucket, find its coarse rational window with two
binary searches. Its candidate count \(c\) is known from the two resulting
indices, before checking any candidate residual.

- If \(S_j+c\le W_j\), scan that whole window and update \(S_j\leftarrow S_j+c\).
- Otherwise, build that bucket's hull tree once. Send the **whole current query**
  through the exact tree, then use this tree for every subsequent query in the
  bucket.

There is no partial scan on the triggering query and no duplicate emission.
The tree uses the separately fixed leaf size eight. There is one window per
selected modular bucket; this policy does not run a collection of slab windows.

## Exactness and amortized work

**Theorem.** The hybrid reports precisely the same bounded relations as direct
compatible-pair enumeration. Its coarse candidate scans total at most
\(\sum_j W_j=O(B\log(B+1))\), where \(B=\sum_j B_j\). Its raw collector has
the same asymptotic output-sensitive bound as the exact tree:

\[
O\!\left((A+B)\log(B+1)+(A+Z)\log^2(B+1)\right), \tag{2}
\]

apart from the separately charged half-list construction, modular inversions,
output witnesses, validation and downstream relation processing.

*Proof.* Before activation, the rational-window theorem retains every true
candidate and the direct residual filter rejects false candidates. After
activation, exactness follows from the hull-tree theorem. The current query
uses exactly one of these reporting paths. Each left/right assignment therefore
is reported exactly when it satisfies the original bounded query.

A scan is permitted only when its entire count fits the remaining budget. Thus
\(S_j\le W_j\) at every step; switching never performs the scan that would
exceed it. Summing over disjoint buckets gives the claimed coarse-scan bound.
Every pre-activation query, including an empty one, still pays for its window
search. This totals \(O(A\log(B+1))\), rather than disappearing from the work
accounting when the candidate count is zero.

The angular lists take \(O(B\log(B+1))\) preprocessing. Each activated bucket
builds one tree, so their total construction also costs at most that amount.
The remaining queries have the tree's output-sensitive cost. Combining these
charges proves (2). QED.

The accounting is an operation bound, not a wall-clock competitive ratio against
the faster comparator on every instance. Window endpoints, budget bookkeeping,
Python object allocation and hull construction have different costs. The hybrid
can be slower than the plain window even if it saves leaf residual checks.
All those costs belong in measured construction-through-recovery timings.

The bit, witness and storage qualifications in the tree note carry over. In
particular, with

\[
\beta=O\!\left(1+\log N+\log(Q+1)+\log(H+1)
+E\sum_{p\in\mathcal A}\log p\right),
\]

exact comparison and support terms in (2) receive their \(M(\beta)\)
multiplication cost, and inverses retain their extended-Euclidean cost. Emitting
full exponent tuples costs \(O(mZ)\), and the prototype's global canonical
sort adds up to \(O(mZ\log(Z+1))\) coordinate comparisons. Lazy tree storage
never exceeds the always-built tree's \(O(B\log(B+1))\) vertex-reference
bound. The policy neither removes a relation by parity nor establishes enough
relations to factor \(N\).

## A nonempty growing stress family

The standalone [stress controls](checks/factoring_hybrid_stress.py) construct a
geometric family where the cheap window must inspect quadratically many pairs,
yet only one right row qualifies per query. It is a control for the search
primitive, not a factoring benchmark or a claim that these lists form a full
disjoint-prime exponent box.

Let \(M\ge20\) be divisible by five. Set \(N=5,Q=1,H=2M\). Left query rows are

\[
(u,v)=(M+a,M+a-1),\quad 1\le a\le M,\quad 5\nmid M+a.
\]

The right list consists of an anchor \((2,1)\), one useful row
\((M-1,M/5)\), and the rows

\[
(c_i,d_i)=(11i+5,2i+1),\quad 2\le i\le M+1,\quad 5\nmid i.
\]

All listed pairs are positive and individually coprime. The anchor gives the
bucket minimum denominator one, but its residual \(5-3u<-2M\) fails the
original bound. The useful row gives residual \(M-u=-a\), so it qualifies for
every query. Each other row gives

\[
uc_i-5vd_i=ui+5(2i+1)>2M,
\]

so it fails. Nevertheless its angle is
\(5+i/(2i+1)\), within the coarse radius \(2M/u\) around
\(5-5/u\) for this family. The useful row also lies in that window. Therefore
each coarse query visits every non-anchor row and reports just one.

Both list sizes are \(\Theta(M)\). The always-window method inspects
\(\Theta(M^2)\) candidates while producing \(\Theta(M)\) outputs. The hybrid
activates after \(O(\log M)\) full-window scans, then has the proved
\(O(M\log^2 M)\) arithmetic bound. The family has genuine outputs and cannot
be dismissed by a global all-points-above or all-points-below residual bound:
the anchor and rejected rows lie on opposite sides of the accepted row.

`controls()` independently scans every whole pair, independently counts coarse
window membership by cross multiplication, checks exact output equality, and
checks each bucket's budget and activation. The fixed sizes are
\(M=20,40,80,160,320\); no elapsed-time claim is derived from this control.
The arbitrary-list API is `collect(left, right, N, Q, H, work=None)`. Its
positive-coordinate, unique-slope and modular-unit contracts are documented in
the module. It does not validate or assert prime-box provenance; `search` is
the entry point for validated `Problem` instances.

## Interpretation

The hybrid is a conservative algorithm-selection mechanism built from the two
already analyzed exact collectors. Budgeting cheap scans before constructing a
stronger index is a standard amortized technique, not an asserted new geometric
data structure. The research question is whether this particular collector is
useful in measured arithmetic relation search and whether its exact output and
cost guarantees support a stronger factoring method. The latter remains a
separate yield and complexity question.
