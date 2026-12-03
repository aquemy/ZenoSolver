# The cost of acquiring sparse modular support

Status: a proved limitation of an explicit-residue query model, and a proposed
cross-residue research target. This is not a lower bound for factoring or for
all support-count algorithms. No running-time improvement is claimed here.

The local projection primitive can expose a much smaller candidate set. The
missing global step is obtaining that set cheaply over every residue context.
The theorem below charges that step even when the thick middle of each panel
is counted for free. It leaves genuinely shared cross-residue queries open.

## 1. The geometry and the exact projection identity

Let N be odd and let 0 < a < b. Write Delta=b-a. The physical panel contains
x in [a,b], with upper boundary the secant of N/x and lower boundary the
maximum of its two endpoint tangents. Its vertical height is exactly

    H(x) = min(N Delta (x-a)/(a^2 b),
               N Delta (b-x)/(a b^2)).                         (1)

Consequently

    max H = N Delta^2/[ab(a+b)],
    area = N Delta^3/[2ab(a+b)].                              (2)

On a balanced interval a,b=Theta(sqrt(N)), these scales are respectively
Theta(Delta^2/sqrt(N)) and Theta(Delta^3/sqrt(N)).

Fix a power-of-two period Q and an odd x. The solutions to xy=N modulo Q
form exactly one vertical arithmetic progression of period Q. For a query
on one residue context x=r+s u, let C(I) count its supported lattice points,
with integer u in I. Define the saturated coordinates J by H(r+s u)>=Q.
Then the number D(I) of distinct supported u coordinates is

    D(I) = C(I) - C(I intersect J) + |I intersect J|.          (3)

Outside J a section has height less than Q, so it contains at most one point
of that progression. Inside J it has height at least Q, so it contains at
least one. Closed equality belongs to J: both progression endpoints can
occur when H=Q, and still count as one physical x. An empty J needs only
C(I). A query contained in J needs no point count at all.

The physical saturated interval is

    [a + Q a^2 b/(N Delta), b - Q ab^2/(N Delta)],             (4)

when its left endpoint does not exceed its right endpoint. Integer u bounds
follow by substituting x=r+s u and rounding inward. Query restriction keeps
the original triangle; it does not rebuild a triangle with new endpoints.

The current implementation is `checks/factoring_projection_support.py`:
`ProjectionSupport.count`, `prefix_count`, `select`, and `hyperbola_range`.
The point-count engines are `Panel.count` in `checks/factoring_symbolic.py`
and `QuadraticSupport.count` in `checks/factoring_quadratic_support.py`.
The former counts one affine context. The latter explicitly visits lifted
affine components. The projected-cover checker in
`checks/factoring_projected_cover.py` reconstructs extrema through point-count
existence queries; its cost must also be charged. Formula (3) is not a free
certificate of an empty count.

For a fixed modulus, different x residues are disjoint, so their projection
counts add. Mixed moduli or overlapping physical intervals require a union
argument. Counting (x,y) points and counting distinct physical x are different
contracts.

## 2. A model that charges all residue visits

Fix constants 0<a0<b0. Let the integer band [A,B] lie inside
[a0 sqrt(N), b0 sqrt(N)], and put L=B-A+1. Partition it into P nonempty,
disjoint, consecutive integer intervals [a_i,b_i]. Their endpoints and
moduli may be chosen adaptively from N and earlier answers. The final
partition must cover every integer of the band.

On interval i choose m_i>=2, a power of two, and Q_i=m_i^2. Retain every
triangle point satisfying xy=N modulo Q_i. Let T be the number of distinct
odd physical x retained by this complete collection. No prime-only oracle
or uncharged preliminary elimination is assumed.

The query model permits saturated columns to be counted for free. On a thin
tail, however, it visits each odd residue modulo m_i represented by that
tail's candidate x coordinates. A represented residue need not actually
contain a retained point. Knowing all zero-count contexts in advance would
be a stronger oracle and is outside this model.

For each interval let E_i count the distinct residues represented in its
longer thin tail, or zero when there is no tail. Charge

    W = P + sum_i E_i.                                       (5)

Any implementation that visits both tails, makes several prefix queries,
checks certificates separately, or inspects rejected panels pays at least
this model charge. Sharing context preparation does not remove per-query
visits. Shared algebraic queries that bypass individual residues are
explicitly outside the model.

This covers the ordinary affine support with Q=m^2. It also covers the
current lifted quadratic support with outer modulus M=4^j: its product
period is Q=M^3=m^2 for m=M sqrt(M). Across all outer odd residues modulo M
and all sqrt(M) lifted components, its component residues are exactly the
odd residues modulo m. A component whose physical x range is empty need
not be visited. The theorem charges only represented residues.

## 3. The acquisition bound, including a free saturated middle

**Proposition.** There is a constant C depending only on b0 such that

    L <= 2T + C N^(1/4) W.                                  (6)

In particular, on a band with L=Theta(sqrt(N)), acquiring T=o(sqrt(N))
residual candidates requires W=Omega(N^(1/4)) in this model. More generally,
T<=(1-epsilon)L/2 for fixed epsilon>0 already has that consequence.

**Proof.** Write Delta_i=b_i-a_i. Singleton intervals contribute at most P
to L and require no geometric argument. On every other interval, let ell_i
be the real length of its saturated middle (zero if empty), and put
w_i=Delta_i-ell_i. From (4),

    w_i = min(Delta_i, m_i^2 a_i b_i(a_i+b_i)/(N Delta_i)).    (7)

The saturated middle includes at least ell_i/2-1 odd integer x, all of which
are retained because they are units modulo Q_i. Distinct panel intervals
are disjoint, so

    sum_i ell_i <= 2T + 2P.                                 (8)

Since b_i<=b0 sqrt(N), equation (7) gives

    w_i <= min(Delta_i, 2 b0^3 m_i^2 sqrt(N)/Delta_i)
        <= C0 m_i N^(1/4),   C0=sqrt(2) b0^(3/2).             (9)

If w_i>=8, one thin tail has length at least w_i/2. Even if its boundary at
the saturated middle is open, it contains at least w_i/4-1>=w_i/8 odd
integers. Consecutive odd integers cycle through all m_i/2 odd residues,
so with c=min(1/(2C0),1/8),

    E_i >= min(m_i/2,w_i/8) >= c w_i/N^(1/4).                (10)

For w_i<8 charge w_i to its panel instead. Thus

    sum_i w_i <= 8P + c^(-1) N^(1/4) sum_i E_i.              (11)

Finally L=sum_i Delta_i+P. Combining (8) and (11) gives the explicit form

    L <= 2T + 11P + c^(-1) N^(1/4) sum_i E_i.                (12)

Taking C=max(11,c^(-1)) proves (6), since N>=1. The proof allows an empty
saturated interval, a single saturated point, short tails, empty coordinate
contexts, nonuniform moduli, and adaptive choices of the final partition.

This proposition is deliberately narrower than a lower bound for the
implemented research pipeline. It applies when sparse support is acquired
through the stipulated complete flat residue/component visits. A recursive
residue tree that certifies many absent descendants at once, a nonflat
residue-dependent cover, another charged filter, or a shared product query
needs a new analysis. Reusing cached Euclidean states is not automatically
such a bypass: the cost model charges visits, even when their internal work
is small.

## 4. Cross-residue aggregation has a concrete arithmetic form

The product discrepancy inside the triangle satisfies

    -Eminus <= xy-N <= Eplus,
    Eminus = N Delta^2/(a+b)^2,
    Eplus  = N Delta^2/(4ab).                                (13)

Indeed x times the secant minus N is N(x-a)(b-x)/(ab). The corresponding
quantity for the maximum of the two tangents is
-min(N(x-a)^2/a^2, N(b-x)^2/b^2). Their maxima give (13).

Thus every supported point has

    xy=N+kQ,
    -Eminus <= kQ <= Eplus.                                 (14)

Summing over residues can therefore be transposed into restricted-divisor
queries for the O(1+(Eminus+Eplus)/Q) integers N+kQ. The exact interval and
triangle restrictions still have to be checked for each divisor. This is
an identity, not an algorithm with that many constant-cost steps. Factoring
those integers cannot be supplied for free, and k=0 includes the original
factoring problem.

The ordinary linear `floor_sum` recursion does not directly survive this
transposition. Across all odd x the vertical offset is N*x^(-1) modulo Q,
not an affine function with one fixed denominator. Modular-inverse
reciprocity changes the modulus to x; it does not by itself produce a
shared linear floor-sum recurrence.

## 5. A quantitative escape target and its factoring reduction

Consider an oracle that, for a dyadic triangle b<=2a and a physical prefix
restriction, returns whether its **all-residue** modular support is empty.
All preparation and checking are part of its cost A(N,Q). Exact projection
count or rank is stronger than necessary. The oracle must cover every odd
x of the physical query, without a supplied suffix or factor neighborhood.

Remove powers of two first, so the oracle reduction has odd N as assumed
above. Choose Q to be the smallest power of four greater than N. Then N<Q<=4N,
and on every dyadic panel

    Eplus<=N/8,   Eminus<=N/9.

Equation (14) has only k=0. Hence its modular support is exactly its true
factor pairs. Cover [2,floor(sqrt(N))] by O(log N) dyadic panels. Ask the
oracle for each panel. In any nonempty panel, binary-search physical prefix
restrictions while keeping the original triangle. After O(log N) further
queries the remaining x is a proper divisor, checked by exact division.
If all panels are empty, N is prime. Singleton panels are checked directly.

**Oracle reduction.** An all-residue support-emptiness oracle with cost
A(N,Q), including setup and proof checking for Q=Theta(N), yields a
deterministic factoring-or-primality algorithm in

    O(A(N,Theta(N)) log N + poly(log N))                     (15)

bit operations, interpreted with a uniform worst-case bound over the
queried panels and prefixes. For full prime factorization, also assume a
uniform bound for subinputs Nprime<=N, or replace A by a monotone majorant.
Repeating on proper factors then adds only logarithmic overhead. For the quadratic family restricted to Q=M^3
with M a power of four, choose the next power of 64 instead; Q<=64N and
the same exponent conclusion holds.

This is the strongest concrete aggregation target identified here. It is
also a difficulty warning: at large Q, exact all-residue emptiness is
already a factoring-strength query. A method taking Q^(theta+o(1)) bit
operations would give N^(theta+o(1)) factoring. Obtaining theta<1/5 would
improve the established deterministic fifth-exponent bound, rather than
merely accelerate a local subroutine. Harvey's primary paper proves the
N^(1/5+o(1)) baseline:
[An exponent one-fifth algorithm for deterministic integer factorisation](https://arxiv.org/abs/2010.05450).
No such new oracle is constructed in this note.

An existence/exclusion contract is more promising than exact counting if
one can share algebraic products across contexts. It only needs to prove
absence of true factors or return one. The existing `batch_layer_union` in
`checks/factoring_global_batching.py` is a concrete reference for that
contract change, but already uses a known factoring mechanism. A new
cross-residue kernel must specify its shared object, construction cost,
negative-answer check, and factor recovery before claiming an improvement.

## 6. What the standard alternatives currently establish

For fixed rectangles, classical modular-hyperbola distribution estimates
have a main area term and error Q^(1/2+o(1)); see equation (10) of
Shparlinski's [Modular Hyperbolas](https://arxiv.org/html/1103.2879v4).
This approximate count is not an exact prefix or emptiness oracle. A
Fourier or character-sum reformulation must charge its own exact evaluation,
and a nonzero error term cannot silently certify a zero count.

The present `count_support_layers` in
`checks/factoring_quadratic_layers.py` aggregates the quadratic support on
each chosen affine layer. Visiting W layers still costs W times polynomial
bit overhead. The existing direct line-hyperbola intersection can recover
true factors on those same W layers at that scale, so this explicit-layer
count is not by itself a faster acquisition route.

The completed local projection/checker and complete-context structural
probe are useful diagnostics: they measure the support reduction, range
reduction, and query work separately. Their small candidate sets do not
supply the cross-residue oracle in (15). Tail-only evaluation can reduce
work relative to counting a whole interval and subtracting its saturated
middle; it is a future implementation refinement, not a change to the
frozen measured methods or an escape from proposition (6).

## 7. Next falsifiable step

Keep the current exact projection primitive as the reference. Any proposed
aggregation should answer the same complete physical-prefix query and be
checked against it on a frozen small grid. Record distinct physical x,
outer contexts, represented components, prefix calls, shared-object size,
construction work, independent checking, and recovery separately.

The success criterion is bypassing individual represented-residue visits,
not just obtaining a small residual set after paying for them. A shared
negative-answer certificate is sufficient; an exact cardinality is optional.
For an asymptotic claim, prove the total bound across the full physical
cover and compare it with (15) and the existing fifth-exponent baseline.
No empirical gain, new factoring exponent, or novelty claim follows from
this note alone.

## 8. Bounded exact controls

`checks/factoring_support_acquisition_controls.py` uses independently
interpolated physical boundaries, literal integer (x,y) tests, and sets of
represented odd x residues. It imports none of the support-count or
projection implementations. The saved
`checks/factoring_support_acquisition_controls_results.json` records:

- 326 complete partitions with 980 panels and 234 geometry-dependent splits;
- 143,024 literal point tests and 1,906 product-extremum checks;
- 244 dyadic large-Q cases where support agrees with exact factor pairs;
- singleton panels, empty or singleton saturated intervals, short and long
  tails, and two closed height-equality columns with two progression endpoints.

Normal Python and `python3 -O` produce byte-identical records. The controls
use the safe rational enlargements C0=32 and c^(-1)=64 for b0=4, so their
inequality checks use exact fourth powers without floating-point roots.
These are finite algebraic controls of the formulas, not timings or a
substitute for the proof above.
