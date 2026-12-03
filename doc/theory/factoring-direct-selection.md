# Direct lattice-point selection for factoring panels

Status: exact implementation, an elementary Euclidean correctness and arithmetic
cost proof, and bounded independent controls. This is a specialization of known
two-dimensional integer optimization ideas. No novelty, improved factoring
exponent, or runtime advantage is asserted here. Complete-search measurements
belong to the separately frozen comparison protocol.

## 1. Interface and the distinction from counting

[`factoring_direct_select.py`](checks/factoring_direct_select.py) provides

    points, work = select_first(panel, lines=(), limit=5)

The output is the first requested lattice points, in lexicographic (u,v) order,
after deleting zero, one, or two distinct integral lines. There may be fewer
points than requested. Coordinates are the panel's integer lattice coordinates,
not the physical factor coordinates. The work dictionary uses `direct_*` keys;
`direct_max_depth` is a maximum and must be aggregated with `max`, not addition.

The implementation never calls `Panel.count`, `Panel.select`, or the old
count-and-bisect selector. It does not scan empty integer columns. It enumerates
only bounded output prefixes within convex sign cells: at most 2^k*r points for
k deleted lines and requested prefix length r. Sorting those cell prefixes
returns the first r global points. For variable r, output and sorting costs
must be charged; the logarithmic result below treats r as fixed.

## 2. What established two-dimensional integer optimization supplies

Eisenbrand and Rote's
[*Fast 2-variable integer programming*](https://page.mi.fu-berlin.de/rote/Papers/abstract/Fast%2B2-variable%2Binteger%2Bprogramming.html)
(IPCO 2001, pp. 78–89) gives O(m+L log m) arithmetic operations for m
constraints with L-bit coefficients. For fixed m this is O(L). Their algorithm
avoids the extra binary search associated with optimization by repeated
feasibility tests. The
[author PDF](https://page.mi.fu-berlin.de/rote/Papers/pdf/Fast%2B2-variable%2Binteger%2Bprogramming.pdf)
also distinguishes arithmetic operations from bit complexity.

A general abstraction follows. Delete k integral lines from a bounded rational
polygon with a fixed number of facets. For each line a*u+b*v=c, its complement
on integer points is the disjoint union

    a*u+b*v <= c-1,     a*u+b*v >= c+1.

The 2^k sign choices give convex polygons with a fixed number of constraints.
Bound the polygon's v-coordinate range and choose an integer B strictly larger
than that range. The objective B*u+v orders integer points lexicographically and
is injective on them. Repeated optimization, adding B*u+v >= previous+1 after
each result, finds a fixed prefix using a fixed number of two-variable integer
programs. All coefficients and objective values retain O(L) bits. Thus a fixed
prefix outside fixed-many lines is computable in O(L) arithmetic operations by
established two-dimensional integer optimization.

The prototype does **not** implement Eisenbrand–Rote's full parametric-width
algorithm or inherit its bit complexity. It implements the direct strip
recursion proved next. Its O(L) arithmetic bound is established independently;
no feasibility bisection is hidden inside the implementation.

## 3. Direct first hitting between two affine edges

Let lo and hi be integers, and let

    lower(x) = (a*x+b)/m,
    upper(x) = (c*x+d)/n,       m,n > 0.

We seek the lexicographically first integer (x,y) satisfying lo<=x<=hi and
lower(x)<=y<=upper(x). Every arithmetic quantity is integral or rational and
represented exactly.

First clip [lo,hi] by the linear condition

    (c*m-a*n)*x + (d*m-b*n) >= 0.

This removes every real-empty column. If the interval becomes empty there is
no point. Otherwise test x=lo directly, using ceil(lower(lo)) and
floor(upper(lo)). If the column contains a point, its lowest point is the
answer. The rest of the argument assumes this first real-nonempty column has
no integer point.

### 3.1 An integer slope separates the edges

Suppose an integer q lies between a/m and c/n. Apply the integral shear

    z = y-q*x.

The two sheared slopes are A/m and C/n with A=a-q*m and C=c-q*n. If
A>=0>=C, the vertical intervals shrink as x increases. The first one contains
no integer, so no later one can contain an integer.

In the other order, A<=0<=C, the intervals expand. Since the first interval
is real-nonempty but contains no integer, it is strictly between two successive
integers k and k+1, where k=floor((C*lo+d)/n). Its first integer hit must be one
of these two levels. For each level z, clip [lo,hi] by

    -A*x + z*m-b >= 0,
     C*x + d-z*n >= 0.

Both are linear integer inequalities. If a feasible interval remains, its left
endpoint gives the first point at that level. Return the lexicographically
smaller candidate after reversing the shear. Constant, equal, negative and
integer slopes are included; no strict-positivity assumption is made here.

### 3.2 The slopes have a common integer part

If no integer lies between the slopes, both lie strictly inside the same open
unit interval (q,q+1). After the same shear, write

    0 < A=a-q*m < m,       0 < C=c-q*n < n.

Both edge functions now increase with slopes strictly between zero and one.
Swap coordinates and solve the new strip in z:

    ceil((A*lo+b)/m) <= z <= floor((C*hi+d)/n),
    (n*z-d)/C <= x <= (m*z-b)/A.

Two facts justify dropping the original explicit x bounds inside this recursive
strip. The first original column was empty, so its proposed minimum integer
z is strictly above its upper edge. Hence every recursed z satisfies
(n*z-d)/C > lo. Also z<=floor((C*hi+d)/n) implies
ceil((n*z-d)/C)<=hi. Thus the least feasible x in each recursed z-column is
inside the original interval.

The least feasible x for a fixed z is ceil((n*z-d)/C), a nondecreasing function
of z. Therefore the first feasible z gives a globally least original x. In
case of a tie in x, choosing the least z also minimizes the original y=z+q*x.
The recursive lexicographic answer is consequently the required original
lexicographic answer. Reverse the coordinate swap and shear by

    original_x = returned_y,
    original_y = returned_x + q*returned_y.

This is an invertible integral transformation. The implementation records
shears on an explicit stack, so long continued fractions do not encounter a
Python recursion-depth limit.

### 3.3 Termination and actual prototype cost

Each reciprocal step replaces the two denominators, up to their exchanged
roles, by the positive remainders A and C. The two rational slopes advance
through a common continued-fraction prefix. After the first step, the usual
Euclidean remainder argument bounds the number of steps by O(L), where L
bounds the initial integer bit lengths. A slope becoming integral is handled
by the separating-slope case, so the recursion cannot pass a zero remainder.

Every step uses a constant number of arithmetic operations. The intercepts do
not grow: a shear leaves b,d unchanged, and inversion replaces (b,d) with
(-d,-b). Since 0<A/m,C/n<1, each new interval endpoint has magnitude at most
an old endpoint's magnitude plus max(|b|,|d|)+1. O(L) such steps preserve O(L)
bit lengths. The inverse transforms are unimodular continued-fraction
transforms; their coefficients have O(L) bits. Equivalently, every unwound
point is feasible in its recorded strip, whose endpoints and coefficients
already have O(L) bits. Thus working integers have O(L) bits throughout.

The implemented strip selector therefore uses O(L) arithmetic operations on
O(L)-bit integers, with O(L) stored transform records. It is not merely an
experimental logarithmic fit. If D(L) bounds the bit cost of both multiplication
and integer division on L-bit integers, its bit cost is O(L*D(L)). Schoolbook
arithmetic gives the conservative O(L³) bound. An implementation with division
and multiplication both costing O(M(L)) gives O(L*M(L)), but Python's integer
division is not assumed to match its multiplication complexity. Neither that
fast-arithmetic realization nor the faster bit bound from the Eisenbrand–Rote
algorithm is claimed for this Python prototype.

## 4. From strips to panels with line deletions

Write each polygon constraint as alpha*u+beta*v+gamma>=0. Positive beta gives
a lower affine edge, negative beta gives an upper edge, and beta=0 clips the
integer u interval. For each lower/upper edge pair, use linear inequalities to
restrict u to the interval where that lower edge is maximal and that upper
edge is minimal. On that interval the feasible lattice points are exactly the
strip points. Taking the smallest answer over all active pairs is complete;
ties between coincident or active edges are harmless.

There are O(m²) pairs for m constraints, and each pair uses O(m) linear clips
and one direct strip call. The per-polygon cost is O(m³+m²*L), which is O(L)
when m is fixed. Degenerate segments, single points, empty cells and zero-width
strips require no separate floating-point geometry or full-dimensionality
assumption.

After finding a cell's first point, emit only the requested number of successive
v values in its column. If another column is needed, call the same direct
selector with u at least one larger. This performs at most r polygon calls
for a prefix of length r. Split the deleted line complements into their at most
2^k disjoint integer sign cells, compute each cell's prefix, and merge them.
An overall first-r point must appear in its own cell's first-r prefix, proving
that the merge is complete.

For fixed k and r and a fixed-facet panel, the actual implementation thus has
O(L) arithmetic cost. Its public contract currently allows k<=2. It does not
provide an O(L) bound independent of arbitrarily increasing the number of
removed lines or the requested output size.

With fixed degree two, replacing the old selector preserves the exact greedy
peeling choices and certificates. The existing O(N^(1/3) log N) search-node
bound and O(log N) per-panel arithmetic then give the conservative
O(N^(1/3) log² N) complete-search bound, provided generation, checking and
recovery use the stated fixed-size operations. This removes a logarithmic
factor from the earlier conservative peeling bound; it changes neither the
numeric exponent nor the established rank solver's exponent. A lower node
count still does not imply a measured runtime advantage.

## 5. Independent controls and limitations

[`factoring_direct_select_controls.py`](checks/factoring_direct_select_controls.py)
and the deterministic
[`results`](checks/factoring_direct_select_results.json) record:

- 64,827 exhaustive small strips with signed, zero and integer slopes;
- 160 large signed affine translations with coefficients reaching thousands of bits;
- 60 Fibonacci congruence-strip controls, including empty ranges immediately
  before the first solution, with a maximum depth of 4,094;
- 25 large unimodular images of small polygons, including degenerate and empty cases;
- 2,316 physical panels and 51,060 prefix comparisons against literal points;
- 948 arbitrary zero/one/two-line combinations, 739 old rank/select comparisons,
  and 36 large-panel comparisons against the old exact count oracle;
- eleven rejected invalid selector arguments.

Large parallel-strip expected answers are obtained independently by modular
inversion, not by the recursion under test. Large skew polygons are unimodular
images of explicitly known small lattice sets. Panel-prefix tests temporarily
replace both `panel.count` and `panel.select` with functions that raise, so a
hidden fallback would fail. No timing comparison is included in these controls.

```sh
python3 doc/theory/checks/factoring_direct_select_controls.py --output /tmp/direct-select.json
python3 -O doc/theory/checks/factoring_direct_select_controls.py --output /tmp/direct-select-optimized.json
cmp /tmp/direct-select.json /tmp/direct-select-optimized.json
```

The implementation and proof have received an independent code/proof review,
but are not formalized in Lean. The floor-hitting recursion is related to
established two-variable integer programming and continued-fraction methods;
its priority has not been established. Performance must be assessed with the
same selector available to the rank-plus-four comparator and with the exact
bounded-width comparator retained.
