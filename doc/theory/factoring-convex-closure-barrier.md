# Convex candidate sets admit count-only algebraic closure

Status: informal theorem and a bounded implementation target. No formal Lean
proof, novelty claim, new general factoring exponent, or measured factoring
speedup is asserted. This note concerns the convex affine-lattice panels in
[factoring-moment-search.md](factoring-moment-search.md).

**Result.** Any panel whose lattice points satisfy a nonzero polynomial of
fixed total degree d can be closed using only exact counts and bounded
rank/select queries. The method extracts at most d lines and at most d²
remaining points. It never needs to construct that polynomial or compute
higher moments. This gives a concrete comparator for proposed higher-degree
moment closures and a limit on what those closures can reveal on a convex
candidate set.

## 1. The represented set matters

Let K be a bounded convex subset of R², and put S=K∩Z². Let d≥1 be an integer.
A vanishing polynomial means a **nonzero** P∈R[u,v] of total degree at most d
such that P(z)=0 for every z∈S. The zero polynomial gives no information.

For an existing factoring panel, K is its rational triangle after applying the
inverse affine lattice map. Its integer coordinates are (u,v), with

    x = r + M u,
    y = y_base + M λ u + M² v.

Residue comparisons below must use (u,v), not physical coordinates (x,y).
A physical integer midpoint need not belong to the determinant-M³ affine
lattice. In lattice coordinates, integer segment points stay in that lattice.
Affine changes of variables preserve total polynomial degree.

The set S contains **every** lattice point in K. Convexity alone of the real
envelope is insufficient if arithmetic filters have already deleted some of
its lattice points. The main theorem need not apply to that nonconvex support.

## 2. A residue collision forces a line factor

**Lemma 1.** Suppose P vanishes on S. If distinct a,b∈S satisfy a≡b (mod d)
coordinate by coordinate, then the affine line through a and b is a factor of P.

**Proof.** For j=0,...,d, the d+1 distinct points

    a + (j/d)(b−a)

have integer coordinates, because b−a is divisible by d. They belong to K by
convexity, so P vanishes at all of them. Restrict P to the line through a and
b. This is a univariate polynomial of degree at most d with d+1 distinct
zeros, and hence is identically zero. A polynomial in two variables vanishing
identically on an affine line is divisible by that line's affine linear
equation: change affine coordinates to make the line v=0 and inspect the
constant coefficient in v. This proves the claim, including d=1. ∎

**Corollary 2.** Let H contain all distinct affine-line factors of P. Then
|H|≤d and at most d² points of S lie outside their union.

**Proof.** Distinct line factors consume at least one degree each. If two
points outside H had the same residue pair modulo d, Lemma 1 would put both
on a line factor of P, a contradiction. These exceptional points inject into
(Z/dZ)², which has d² elements. ∎

In particular, an irreducible quadratic polynomial can vanish on at most four
points of a convex lattice set. A conic containing five or more such points
must have a line component. Higher-degree moments therefore cannot reveal
arbitrarily many points on a genuinely nonlinear low-degree curve inside this
convex relaxation: all but d² points already lie on at most d lines.

## 3. Discover the cover without constructing P

Fix d and begin with an empty list H of removed lines. Repeat at most d times:

1. Compute the exact number of points in S outside H.
2. If that number is at most d², enumerate those points by rank/select and
   return the resulting line-and-point cover.
3. Otherwise obtain d²+1 distinct points outside H. By the pigeonhole
   principle, two have the same coordinate residues modulo d. Append their
   joining line to H.

After the d-th removal, return a cover if at most d² points remain. Otherwise
return **unresolved**. A returned cover is always checked by exact counts.
An unresolved result is not a proof of primality, factor absence, or the
absence of all useful structure.

**Theorem 3.** If S admits a nonzero vanishing polynomial of total degree at
most d, the procedure returns a cover by at most d lines and at most d²
explicit points. The procedure does not require that polynomial as input.

**Proof.** Apply Lemma 1 to the original convex set S at every step. Every
chosen line is a factor of P. The lines are distinct, because the two selected
points lie outside all previously removed lines. Thus at most d such factors
can be selected. If the algorithm has selected d lines and still has more
than d² points, a further residue collision would supply a (d+1)-st distinct
line factor, contradicting deg(P)≤d. Every earlier return has the claimed
cover by its exact remaining count. ∎

The remaining set after a removal can be nonconvex. This does not invalidate
the proof: the intermediate segment points need only be in the original S,
where P still vanishes. They need not remain outside H. Keep the original
modulus d and threshold d² throughout the procedure; reducing the degree
budget does not automatically justify reducing the residue modulus.

The procedure can also return covers when no degree-d annihilator exists.
Correctness depends on the verified cover, not on a promise about P.

## 4. Exact counts after deleting lines

The original panel already computes |S∩{l≤u≤h}| by Euclidean floor sums.
A line selected from two lattice points has an integer anchor z₀ and a
primitive integer direction w. All its integer points are z₀+t w for t∈Z.
Substitution into the panel's fixed number of rational linear inequalities
and into l≤u≤h gives an integer interval of admissible t. Its length is the
line's exact count in that slab. Vertical lines and empty intersections are
handled by the same one-dimensional inequalities.

For distinct removed lines L₁,...,L_j, enumerate their O(j²) pairwise
intersections. Keep only distinct intersections z that are integer points of
the panel. Let m(z) be the number of removed lines containing z. Then

    |S∩slab outside H|
      = |S∩slab| − Σ_i |S∩slab∩L_i|
        + Σ_{z in slab} (m(z)−1).

The last correction is needed at triple intersections as well as at ordinary
crossings. Merely adding every pair intersection once overcounts when three
or more lines meet. Parallel distinct lines have no correction; duplicate
lines are rejected or normalized away before counting.

Binary search in u using these counts finds the column of the requested
remaining point. In that column the panel provides an integer v interval.
A nonvertical removed line deletes at most one integer v; a removed vertical
line deletes the whole column. A column selected with positive remaining
count cannot be wholly deleted. Sorting and skipping the at most j forbidden
v values recovers the desired point. Thus rank/select does not scan all
represented candidates.

A cover certificate contains normalized lattice-coordinate lines and distinct
remaining lattice points. A checker independently recomputes the line-union
count, verifies membership and noncoverage of every explicit point, and checks
that the number of explicit points equals the exact remaining count. Those
conditions prove that no represented point was omitted.

## 5. Recover factors and charge every operation

Transform each selected line back to physical (x,y) coordinates and intersect
it with xy=N. Substitution gives a quadratic, or a linear equation for a
vertical or horizontal line. For N>0, the hyperbola has no affine-line
component, so each line contributes at most two candidate factors. Check each
candidate's integrality, divisibility, original factor interval, and affine
lattice membership. Test the at most d² explicit exceptional points directly.
The maximum number of candidate point checks is 2d+d².

Unlike the naive instruction to find an annihilator and then solve it, this
procedure cannot return the already known equation xy−N as an unsolved
subproblem. It returns lines and explicit points, with complete coverage.

Let L be the bit length of the panel's rational description and coordinate
bounds. For the panels generated by the existing search, L=O(log N). With
fixed d, a count query takes O_d(log N) arithmetic operations; rank/select
uses O(log N) such queries. At most d(d²+1)+d² points are requested, so cover
generation takes O_d(log² N) arithmetic operations, including line-union
corrections. All arithmetic uses integers of O_d(log N) bits. Verification
and factor recovery take polynomial time in log N for fixed d. For variable
d, the direct implementation is polynomial in the numeric value of d and L;
d is not a free parameter and these are not bounds polynomial in log d.

These costs do not depend on |S|. They do depend on exact floor-count and
rank/select operations being available; a small description without those
operations would not establish the result.

This is a conditional **panel closure** improvement. It does not prove that
all factoring panels acquire bounded-degree annihilators early. If used as
an additional fixed-d stopping rule in the current complete binary search,
the existing O(N^(1/3) log N) node guarantee remains valid. Charging the
additional rank/select work gives the conservative overall bound
O_d(N^(1/3) log³ N) arithmetic operations, rather than an improved exponent.
An actual runtime benefit needs a matched comparison with ordinary rank
closure, small-count enumeration, and direct lattice-width line search.

## 6. Scope of prior work and novelty

Peeling forced rich lines and obtaining a quadratic-size residual kernel is
established Point Line Cover machinery. Kratsch, Philip and Ray explain the
standard k² reduction in the introduction of
[*Point Line Cover: The Easy Kernel is Essentially Tight*](https://arxiv.org/pdf/1307.2521).
Chen, Huang, Kanj and Xia give improved explicit-input algorithms in
[*Near-Optimal Algorithms for Point-Line Covering Problems*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2022.21).
The generic rich-line rule and k² kernel are not claimed as new here. Their
lower bounds for arbitrary explicitly supplied point sets do not establish a
lower bound for our structured implicit panels.

Vanishing degrees of lattice points in convex sets are studied directly by
Gundlach in
[*Polynomials vanishing at lattice points in a convex set*](https://arxiv.org/abs/2107.05353).
The work here isolates a simple residue argument and a count-oracle consequence
for this solver's two-dimensional panels. Priority of that particular
combination has not been established by the present limited search.

There is a related width obstruction. Averkov, Hofscheier and Nill's
[Theorem 2.1](https://link.springer.com/article/10.1007/s00229-021-01363-x)
implies that if K has lattice width at least 4 Flt(2)d, K contains an integer
unimodular copy of d times the standard triangle. Its triangular integer grid
is unisolvent for polynomials of total degree at most d. Therefore a nonzero
degree-d annihilator implies width(K)<4 Flt(2)d, where
Flt(2)=1+2/sqrt(3). This is a corollary of their theorem, not an independent
new flatness result. The elementary line-factor proof above avoids relying
on that result for the closure algorithm.

The next algebraic search should preserve genuinely nonconvex arithmetic
support if it is intended to escape this restriction. Such a representation
must still provide affordable exact counts or moments and explicit factor
recovery. Simply raising the Gram-matrix degree on the existing convex panel
does not meet that target.

## 7. Bounded implementation and checks

The implementation is
[`factoring_line_peeling.py`](checks/factoring_line_peeling.py).
`close_panel(panel, degree)` returns either a cover certificate or `unresolved`.
`verify_cover` checks coverage; `recover_factors` verifies the certificate and
returns all proper divisors represented in that panel. Generation parameterizes
integer points on each line. Verification independently intersects each line
with the triangle's rational edges and counts the resulting congruence class.
The two paths share the existing floor-count primitive and affine-lattice
representation; the entire software stacks are not independent.

The deterministic controls in
[`factoring_line_peeling_controls.py`](checks/factoring_line_peeling_controls.py)
scan a rectangular physical envelope and test the three original triangle
inequalities. The results are stored in
[`factoring_line_peeling_results.json`](checks/factoring_line_peeling_results.json).
They cover 325 panels with 5,297 literal points, 1,300 slab queries, 3,560
rank/select comparisons, 506 independent line counts, and 106 concurrent-line
cases. All 273 old rank-closure cases, 284 degree-two annihilator cases, and 74
degree-three cases were included by the count-only closure. These categories
overlap and include empty and small sets. Twelve malformed cover certificates
and five invalid degree arguments were rejected. Normal and `python -O` runs
produced identical results.

An exploratory seven-repetition timing uses those same correctness panels. It
includes generation, independent cover checking, and factor recovery; shared
panel construction is excluded. Median aggregate times and closure counts were:

| Method | Closed panels / 325 | Aggregate time |
| --- | ---: | ---: |
| Existing moment rank closure | 273 | 16.085 ms |
| Rank closure plus enumeration of at most four points | 279 | 16.502 ms |
| Count-only peeling, d=2 | 292 | 10.778 ms |

The raw runs and host information are in
[`factoring_line_peeling_timings.json`](checks/factoring_line_peeling_timings.json).
This is a positive bounded panel diagnostic, approximately 35% less time than
the rank-plus-four comparator. It is not a representative factoring benchmark,
a complete-search speedup, or an asymptotic improvement. The cohort contains
many small/empty panels and five fixed examples selected to exercise closure.

```sh
python3 doc/theory/checks/factoring_line_peeling_controls.py --output doc/theory/checks/factoring_line_peeling_results.json
python3 -O doc/theory/checks/factoring_line_peeling_controls.py --output /tmp/factoring-line-peeling-optimized.json
cmp doc/theory/checks/factoring_line_peeling_results.json /tmp/factoring-line-peeling-optimized.json
python3 doc/theory/checks/factoring_line_peeling_controls.py --timings --output /tmp/factoring-line-peeling-timings.json
```

## 8. Prospectively fixed complete-search probe

Before executing either complete-search comparison, freeze the following
bounded follow-up protocol. This is internal prospective specification, not
external preregistration. Use only fixed interval bisection, retaining the
initial modulus two and odd residue one. Compare the existing interval/rank
solver with a separate degree-two count-only solver; neither chooses its
policy or degree from these results. Include a third comparator: rank closure
plus enumeration of at most four points, using exactly the new solver's lazy
fixed tree traversal and independent cover checker. This controls for the old
solver's eager analysis of both children and for small-point enumeration. The
three method names are `legacy_rank`, `lazy_rank_four`, and `peel_two`.

Correctness control: every integer N from 2 through 1,024 inclusive, checked
against independent trial division. For each N, check the returned factor
or the complete negative cover, and verify that the peeling search visits
no more nodes than either interval/rank or matched lazy rank-plus-four search.

Fresh timing cohort: for each t in (7,9,11,13,15), let `nextprime(a)` be the
least prime at least a, obtained by trial division solely during cohort
construction. Define

    p = nextprime(2^t + 17),
    q = nextprime(2^t + 137),
    balanced = p*q,
    prime = nextprime(balanced + 123),
    unbalanced = nextprime(2^floor(t/2) + 29)
                 * nextprime(2^floor(3t/2) + 43).

This gives fifteen prespecified integers. Factor labels are retained only by
the evaluator; each solver receives N. Use five cyclic-order repetitions
per method over the whole cohort, rotating the three methods each repetition, including panel construction, generation,
cover checking, and factor recovery. Report every query, total nodes, and all
raw runtimes. Stop an individual query after 30 seconds if necessary, retaining
the timeout; do not replace timed-out integers or retune the method. The
comparison does not include state-of-the-art general-purpose factoring methods
and cannot establish competitiveness with them.

For the same fixed interval tree, Theorem 3 implies a node dominance property:
every rank-closed panel has a degree-one annihilator and therefore is also
closed by the degree-two procedure. Every additional early closure deletes a
subtree of the rank search. Factor recovery on a closed panel is complete, so
first-factor early termination cannot reverse this relation. Thus the peeling
finder visits no more nodes than the interval/rank finder, although it may do
more work per node. This property does not extend automatically to separately
chosen adaptive refinement policies.

The matched rank-plus-four comparator is also dominated in node count: any
closed panel either has at most four candidates or has a degree-one
annihilator. Degree-two peeling closes both kinds. These are statements about
visited nodes; legacy eager analyses and per-node arithmetic are measured
separately. All three methods' complete checked search time is reported.

Independent review added a count-first rank-plus-four schedule before its
implementation and before inspection of any complete-search timing. The exact
amendment and the concurrent-start chronology are recorded in
[the comparator supplement](factoring-peeling-comparator-supplement.md).
The original three-method timing is retained separately from the four-method
follow-up on the same fifteen inputs; these are not independent input cohorts.

## 9. Complete-search implementation contract and cost

The separate implementation is
[`factoring_peeling_search.py`](checks/factoring_peeling_search.py), with
[`factoring_peeling_search_controls.py`](checks/factoring_peeling_search_controls.py).
It handles even inputs and perfect squares directly, then covers every integer
abscissa from 2 through floor(sqrt(N)) by the same dyadic root intervals as the
existing search. Each unresolved node is split at its integer midpoint, and a
left-first stack visits children lazily. All panels use modulus two, odd
residue one and the corresponding affine lattice; every actual factor pair of
odd N is contained in this lattice. Closure always uses degree two. The matched
`lazy_rank_four` mode changes only the closure generator.

A positive result is accepted only by a direct proper-divisor and cofactor
check. A negative result retains the entire root and binary-branch cover. Its
checker independently reconstructs the expected roots, midpoint intervals and
suffix lattice, rejects missing, reordered or aliased nodes, and checks every
leaf. Singleton abscissas use direct divisibility. Other leaves use the
rational-edge line-cover checker and complete quadratic/exception recovery;
none may contain a proper factor. The checker does not invoke the search,
the closure generator, its child constructors or moment construction. It does
share the exact floor-count and quadratic-root primitives. This is algorithmic
independence of the stated construction steps, not a formal proof assistant
verification or entirely independent arithmetic implementation.

The theoretical bound counts arithmetic operations. The established interval
cover has O(N^(1/3) log N) nodes. Fixed-degree peeling costs O(log² N) arithmetic
operations per panel through a constant number of count-based rank selections;
generation, cover checking and recovery therefore give the conservative
O(N^(1/3) log³ N) complete-search bound. Integer operands have O(log N) bits for
this fixed-degree, fixed-modulus construction, so unit-cost arithmetic is not
bit complexity. No smaller exponent follows from the additional closures.

This implementation always retains its search trace. Its worst-case
certificate storage is O(N^(1/3) log N) records, each of O(log N) bits, rather
than a polynomial-space no-trace claim in the bit length. A streaming verifier
and a different output contract could reduce retained memory, but are not
implemented here.

## 10. Complete-search findings

The original three-method correctness run checked 3,114 searches. The amended
four-method run checked 4,152 searches: four solvers on every N from 2 through
1,024 and on the fifteen fixed larger inputs. All factors or complete negative
covers agreed with independent trial division. Peeling satisfied all 3,114
pairwise node-dominance checks. The two rank-plus-four schedules had identical
visited tree structures in all 1,038 comparisons, including node kinds and cell
coordinates. Fifty-three corrupted certificates or invalid checker inputs were
rejected, as were eleven invalid search arguments. Normal and `python -O`
outputs were byte-identical. Evidence is retained separately in
[`factoring_peeling_search_results.json`](checks/factoring_peeling_search_results.json)
and
[`factoring_peeling_search_count_first_results.json`](checks/factoring_peeling_search_count_first_results.json).

Each timing column below is the median total for all fifteen integers over five
repetitions. Every query includes panel construction, generation, recovery and
final independent factor or complete-negative-cover verification. The original
run contains 225 queries; the amended run contains 300. Neither had a timeout.
The later run reuses the same inputs and is not independent-cohort validation.

| Method | Nodes on fifteen inputs | Original three-method median | Four-method follow-up median |
| --- | ---: | ---: | ---: |
| Existing interval/rank | 8,032 | 1.094228 s | 1.105780 s |
| Lazy rank plus four, moments first | 7,242 | 1.079422 s | 1.093037 s |
| Degree-two peeling | 5,618 | 0.804859 s | 0.825046 s |
| Lazy rank plus four, count first | 7,242 | Not included | 0.824401 s |

The original comparison suggested a substantial runtime advantage over
moment-first rank closure. The count-first comparator removes that conclusion:
the two aggregate medians differ by about 0.08%, much less than the variation
across these local repetitions. Peeling visits 22.4% fewer nodes than either
rank-plus-four schedule, but additional closure work offsets that reduction in
the aggregate measured time. This is a useful algorithmic closure result and a
bounded implementation check, not demonstrated overall practical superiority.
It does not improve the worst-case exponent or establish competitiveness with
current general-purpose factoring algorithms. The cohort is small, structured,
and local to one host; no thresholds or policies were changed after inspection.

Raw query timings, all repetitions and host information are retained in
[`factoring_peeling_search_timings.json`](checks/factoring_peeling_search_timings.json)
and
[`factoring_peeling_search_count_first_timings.json`](checks/factoring_peeling_search_count_first_timings.json).
The comparator supplement records the concurrent-start chronology explicitly;
the added comparator was chosen before implementation or inspection of any
complete-search timings, and the original run was preserved.

```sh
python3 doc/theory/checks/factoring_peeling_search_controls.py --output /tmp/peeling-original.json
python3 -O doc/theory/checks/factoring_peeling_search_controls.py --output /tmp/peeling-original-optimized.json
cmp /tmp/peeling-original.json /tmp/peeling-original-optimized.json
python3 doc/theory/checks/factoring_peeling_search_controls.py --count-first-followup --output /tmp/peeling-count-first.json
python3 -O doc/theory/checks/factoring_peeling_search_controls.py --count-first-followup --output /tmp/peeling-count-first-optimized.json
cmp /tmp/peeling-count-first.json /tmp/peeling-count-first-optimized.json
python3 doc/theory/checks/factoring_peeling_search_controls.py --timings --output /tmp/peeling-original-timings.json
python3 doc/theory/checks/factoring_peeling_search_controls.py --count-first-followup --timings --output /tmp/peeling-count-first-timings.json
```
