# Factoring by exact moments of modular candidate regions

**Research question.** Can the compact-state and moment ideas investigated for
MZT produce a complete new pseudo-polynomial integer-factorization algorithm?

**This milestone.** We implement a deterministic factor finder that summarizes
whole modular candidate regions by six exact moments. When those moments show
that all candidates lie on a line, one quadratic recovers every possible factor
in the region. Otherwise the search refines the factor interval or its residue.
An informal proof bounds the complete search by
O(N^(1/3) log² N) arithmetic operations on O(log N)-bit integers. This is
pseudo-polynomial in the numeric input N, and exponential in its bit length.

The candidate contribution is **moment-based termination in an adaptive
factor search**, with a proof that either kind of refinement preserves the
same worst-case bound. The modular linearization, geometric area argument,
weighted floor-sum primitive and one-third exponent all have prior art.
Novelty of this particular algorithmic combination is not established.
This is an arithmetic algorithm inspired by the MZT work; it does not run the
C++ planning DP, and its bound does not follow from the planning solver's bound.

## 1. What one search node represents

Handle even N directly. For odd N, every nontrivial factorization N=xy has an
odd smaller factor 2<=x<=floor(sqrt(N)). A node stores an integer interval [a,b],
a power-of-two modulus M>=2 and an odd residue r modulo M. The initial residue
is r=1 modulo 2. Define

    s = N r^(-1) mod M,
    c = (N-rs)/M,
    lambda = -s r^(-1) mod M,
    mu = c r^(-1) mod M.

Any true factor pair with x=r mod M satisfies

    (x,y) = (r, s+M mu) + u(M,M lambda) + v(0,M²),  u,v in Z.       (1)

Indeed, writing x=r+Mu, y=s+Mw in xy=N and reducing after division by M gives
s u+r w=c mod M. Equation (1) expresses that congruence. Its lattice determinant
is M³. Membership alone implies xy=N mod M², not equality. This is the same
residue-class linearization used by Lenstra [1, Section 1].

For a<b, enclose the hyperbola arc y=N/x in the triangle between its endpoint
chord and endpoint tangents:

    max(N(2a-x)/a², N(2b-x)/b²) <= y <= N(a+b-x)/(ab),
    a <= x <= b.                                                (2)

Convexity places the entire factor arc inside this triangle. Let S be the
finite set of points satisfying (1) and (2). It is an exact, computable
relaxation of the possible factor pairs. The search never assumes every point
in S is a factor pair.

## 2. Exact moments without point enumeration

Substitution of (1) into (2) gives a range of integer u and rational affine
upper/lower bounds on v. The two lower bounds cross at x=2ab/(a+b), so there
are at most two strips. Each strip has the form

    l <= u <= h,  ceil(L(u)) <= v <= floor(U(u)).

Compute

    C=|S|, X=sum x, Y=sum y, XX=sum x², XY=sum xy, YY=sum y².

The inner sums over v use the polynomial formulas for sums of integers and
squares, including signed endpoints. The remaining sums are a fixed collection

    F[p,q](n,m,A,B) = sum_{i=0}^{n-1} i^p floor((Ai+B)/m)^q,
    p+q <= 3, m>0.                                              (3)

These are weighted Euclidean floor sums, a known algorithmic primitive [3].
For completeness the implementation has a direct recurrence:

For n=0 all moments are zero. For n>0:

1. Write A=q_A m+A', B=q_B m+B', with 0<=A',B'<m. Expand
   `(q_A i+q_B+floor((A'i+B')/m))^q` by the binomial theorem. The total degree
   stays at most three, including when q_A or q_B is negative.
2. For normalized A,B, put H=floor((A(n-1)+B)/m). If H=0, every positive
   floor-power is zero. Otherwise transpose the columns at levels j+1:

       t_j = floor((m(j+1)-B-1)/A),  0<=j<H,
       F[p,q] = P_p(n) H^q
                 - sum_j ((j+1)^q-j^q) Q_p(t_j),                (4)

   where P_p(n)=sum_{i=0}^{n-1}i^p and Q_p(t)=sum_{i=0}^{t}i^p.
   The polynomial Q_p has degree p+1, so every child moment has total degree
   at most p+q. The child's denominator is A<m.

Each level computes all ten moments together and makes one recursive call.
Normalization and transposition follow Euclid, hence O(log N) arithmetic
operations suffice when the node parameters have O(log N) bits. Transforming
lattice-coordinate moments back to physical x,y uses only a constant number
of integer operations. There is no loop over the points represented by S.

## 3. The moment closure lemma and factor recovery

For C>0 form the exact centered second-moment matrix

    G = [[C*XX-X², C*XY-X*Y],
         [C*XY-X*Y, C*YY-Y²]].

**Lemma.** `det(G)=0` if and only if every point of S lies on an affine line
(the one-point case is included).

**Proof.** G is C times the sum of the outer products of centered point
vectors. It is positive semidefinite. A nonzero vector is in its kernel exactly
when its scalar product with every centered point is zero. This says precisely
that all points lie on one line. All calculations are exact; no numerical rank
threshold is used. The rank fact itself is standard linear algebra.

If C=0, the node contains no factor. If Vx=C*XX-X²=0, all candidates have the
single x-coordinate X/C: test this integer for divisibility. Otherwise put

    A=C*XY-X*Y, B=-Vx, D=XY*X-XX*Y.

When det(G)=0 every candidate lies on `A*x+B*y=D`. Intersect with xy=N by
solving

    A*x²-D*x+B*N=0.                                             (5)

Handle vertical and horizontal lines separately, use an exact integer square
root for the discriminant, and check divisibility, interval membership and
lattice membership for each integer root. Equation (5) yields at most two
candidates. A true factor cannot be lost by this procedure.

This criterion can close triangles much larger than the area guarantee below:
large geometric area does not imply that the points of this particular affine
lattice have rank two. The implemented search exploits that difference.

For example, take N=4,623,071, interval [1024,2047], M=64 and r=11. Its four
candidate points are

    (1291,3581), (1483,3261), (1675,2941), (1867,2621).

The triangle area is about 2.93 times the permitted area threshold. Nevertheless
the exact moments yield the line `5x+3y=17198`. Its quadratic recovers
`4623071 = 1291 * 3581`. All preceding residues along this pure-modulus path,
M=2,4,8,16,32, have rank two. This is a reachable first rank-one stop, not an
example inserted after the factors have been supplied to the search.

A small negative example is N=347, interval [8,15], M=2, r=1. The candidates
are (9,39), (11,33), (13,27), all on `3x+y=66`. The discriminant is 192, a
nonsquare, so the whole interval is excluded. Its area exceeds the threshold
by more than a factor of five. These point lists are independently enumerated
only in the controls; the solver obtains the lines from exact floor moments.

## 4. Refinement and complete search

Cover `[2,floor(sqrt(N))]` by disjoint integer slabs `[A,min(2A-1,floor(sqrt(N)))]`
for A=2,4,8,... . In each slab begin with residue 1 modulo 2.

At a node, compute its moments. Close an empty or rank-at-most-one region as
above. A single integer x can also be tested directly. Otherwise choose one
of two refinements:

- **Interval:** partition [a,b] at its integer midpoint, retaining M and r.
- **Residue:** retain [a,b], double M, and use residues r and r+M modulo 2M.

Both interval children together contain every factor represented by the parent.
The same is true of the two residue children, since any integer with residue
r modulo M has exactly one of these two residues modulo 2M. The child lattices
are stricter relaxations: their union need not cover every *non-factor* point
in the parent lattice. Completeness requires coverage of true factors only.

The policy may compare a constant number of child summaries. This lookahead
work is charged. Processing both children whenever neither returns a factor,
and every slab if necessary, returns a proper divisor or proves there is none
in the required range. The latter proves primality. Repeatedly applying the
finder to each returned divisor and quotient gives the complete prime
factorization; no external factoring or primality oracle is used in the solver.

## 5. Worst-case complexity, including recovery

Let R=ceil(N^(1/3)). The exact area of (2) is

    area = N(b-a)³ / (2ab(a+b)).                                 (6)

Three noncollinear points of a determinant-M³ lattice form a triangle of area
at least M³/2. Therefore `area<M³/2` forces rank at most one.
This geometric argument is a termination guarantee; the algorithm can stop
earlier when the exact moments show smaller rank.

In one initial slab [A,2A-1], after d interval splits its width is at most
A/2^d. After k residue refinements M=2^(k+1). Hence

    area/M³ <= N / (4 * 2^(3(d+k+1))).                            (7)

For d+k>=ceil(log2 R), this is strictly below 1/2. Consequently every branch
terminates by depth ceil(log2 R), or earlier at an integer singleton. The
refinement tree is binary, so it has O(R) nodes per slab, **regardless of how
the policy mixes the two refinements**. O(log N) slabs give O(R log N) nodes.
Constant child lookahead multiplies this by only a constant.

Each node needs O(log N) arithmetic operations for exact moments, modular
inversion and recovery. All parameters, coordinates, moments and line
coefficients are bounded by fixed powers of N; they have O(log N) bits.
The factor finder therefore uses

    O(N^(1/3) log² N) arithmetic operations,
    O(N^(1/3) log⁴ N) bit operations with schoolbook arithmetic.

The second bound is deliberately conservative. Recursing to a complete prime
factorization adds at most O(log N) calls bounded by the original N, giving
the conservative O(N^(1/3) log⁵ N) bit bound for the wrapper. Both bounds are
N^(1/3+o(1)); neither is quasipolynomial in the bit length.

Depth-first search needs polynomial space in log N if it discards closed nodes
and emits certificates as a stream. Retaining the whole certificate tree, as
the research implementation may do, takes O(R polylog N) bits. Certificate
storage is therefore an explicit implementation option, not free memory.

## 6. What comes from MZT, and what is new to this branch

The earlier MZT compiler requires explicit states. Ordinary multiplication
prefixes create too many such states. Here a node denotes many arithmetic
candidates symbolically, and a fixed number of moments supplies an exact
closure test and witness recovery. This follows the earlier research plan's
requirements to define the represented set, implement operations, recover
witnesses and account for total growth.

The transfer is conceptual and algorithmic: moment constraints and independently
checked closure replace explicit candidate lists. We have not proved that
these symbolic operations can be executed by the existing MZT dynamic program,
and converting the search tree into an MZT instance would not by itself improve
the arithmetic algorithm. A small description alone still gives no speedup;
the Euclidean moment computation is the essential executable operation here.

## 7. Reproduction and verification scope

The standard-library Python implementation is in
[the adaptive search](checks/factoring_adaptive.py),
[the moment kernel](checks/factoring_moments.py), and
[the geometric baseline](checks/factoring_symbolic.py).

```sh
python3 doc/theory/checks/factoring_adaptive.py 4623071 --certificate /tmp/factoring-proof.json
python3 doc/theory/checks/factoring_adaptive.py --verify /tmp/factoring-proof.json
python3 doc/theory/checks/factoring_search_check.py
```

The factorization command runs the actual search, including recursive searches
on the returned cofactors. The checker script reproduces the recorded controls
and operation counts in [the result record](checks/factoring_search_results.json).

The search-independent certificate checker recomputes every terminal claim from
its public interval and residue, and checks binary factor coverage. A positive
factor is checked by multiplication/division. A negative result requires a
complete cover; a missing branch is not accepted. This checker shares the
exact moment kernel with the search. Separate literal-enumeration tests check
that kernel and its coordinate transformations; this is not a second independent
implementation of all arithmetic, nor a Lean proof. Certificate checks use
explicit conditionals and remain active under Python's `-O` option.

The recorded area ablation uses the same moment kernel and suppresses closure
outside the area threshold. Its node counts isolate the effect of the stronger
terminal test within this search. It is not an optimized geometry-only runtime
baseline. The separate fixed-modulus implementation supplies that comparison.
Fewer nodes need not mean lower runtime because a moment evaluation costs more
than a plain floor count or two geometric contacts.

The recorded controls include:

- 31,752 exhaustive and 10,000 seeded signed floor-moment cases; 3,074
  enumerated panels; and a 1,042-bit denominator with a long Euclidean chain.
- A separate oracle using the original x,y inequalities and product
  congruences: 2,001 additional floor cases and 600 random panels.
- Every N from 2 through 1,000 under four refinement policies, with complete
  certificate checks; 360 additional seeded searches; 40 complete-factorization
  controls; and malformed proofs rejected under ordinary Python and `-O`.
- A geometric baseline checked on every N from 2 through 5,000 under five
  modulus settings, for 24,995 searches.
- Actual full recovery of
  `1000036000099 = 1000003 * 1000033`, using 32,898 visited nodes and 65,773
  moment evaluations across the three divisor searches, including prime leaves.

These are finite controls, not proofs of asymptotic complexity or novelty.
The main matched closure ablation is:

| N | Rank closure: nodes / analyses | Area closure: nodes / analyses |
|---|---:|---:|
| 1,009 | 8 / 12 | 18 / 32 |
| 4,623,071 | 305 / 606 | 711 / 1,418 |
| 1,000,000,007 | 2,880 / 5,746 | 6,932 / 13,850 |

An analysis includes lookahead evaluations, including children that are not
chosen for further search. Both columns use the same adaptive scoring rule;
the available closure decisions can change which refinement it chooses.
These are divisor-search counts, not complete-factorization totals.

[Local timing observations](checks/factoring_search_local_timings.json) contain
three cyclic-order repetitions on Darwin/arm64 with Python 3.15.2. For the
prime 1,000,000,007, median divisor-search times were 0.573 s with rank closure,
0.917 s for the area ablation, and 0.00890 s for the standalone geometric
baseline. Thus moment closure improves this matched ablation, while the current
implementation is substantially slower than the simpler baseline. These two
local targets do not support a general performance claim. Timing observations
are descriptive; CI checks exact operation records, not wall-clock equality.

The research implementation uses unbounded Python integers. Its moment kernel
uses an explicit stack; the search and proof-tree checker still use Python
recursion of O(log N) depth. Extremely deep inputs can therefore hit the
interpreter's recursion limit. This implementation limit is separate from the
mathematical running-time bound; an explicit DFS stack removes it without
changing the algorithm. No huge-input completion claim is made.

## 8. Prior art and the remaining novelty question

| Ingredient | Primary-source overlap | Claim made here |
|---|---|---|
| Residue lattice and congruence modulo M² | Lenstra [1], Section 1 | Reused arithmetic linearization |
| Interval batching and quadratic recovery at one-third scale | Hiary [2], Algorithm 1 and Theorem 2.1 | Baseline complexity, not a new exponent |
| Fixed-degree Euclidean floor moments | Babichev and Babichev [3], Lemmas 4–5 and Appendix B | Reused exact arithmetic primitive |
| Factoring through a hyperbola's integer geometry | Alcántara et al. [4] | Known general connection |
| Exact covariance closure plus mixed interval/residue refinement | Not identified in the closest sources checked | Candidate algorithmic combination; priority unestablished |
| Faster asymptotic deterministic factoring | Harvey [5] proves N^(1/5+o(1)) | This work is not a record bound |

The positive research target is a useful new algorithmic formulation, possibly
with fewer processed regions or smaller exclusion certificates on specified
input families. A finite benchmark advantage would support only that measured
claim. It would not establish a better worst-case exponent or literature
priority. A fuller comparison with Lenstra, Hiary and geometric counting
methods remains necessary before a publication novelty claim.

## References

1. H. W. Lenstra Jr. (1984), *Divisors in Residue Classes*, Mathematics of
   Computation 42, 331–340.
   https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1984b/art.pdf
2. G. A. Hiary (2016 revision), *A deterministic algorithm for integer
   factorization*, arXiv:1408.2608v3. https://arxiv.org/abs/1408.2608v3
3. D. Babichev and S. Babichev (2026), *Counting All Lattice Rectangles in the
   Square Grid in Near-Linear Time*, MFCS 2026, Article 26.
   https://doi.org/10.4230/LIPIcs.MFCS.2026.26
4. D. Alcántara, M. Blanco, F. Criado and F. Santos (2025), *On the convex hull
   of integer points above the hyperbola*. https://arxiv.org/abs/2501.19193
5. D. Harvey (2020), *An exponent one-fifth algorithm for deterministic integer
   factorisation*. https://arxiv.org/abs/2010.05450
