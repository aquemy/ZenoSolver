# Exact-load gadgets: progress towards a factoring reduction

The isolated bit-consistency problem has a polynomial-size construction.
The follow-up [research overview](factoring-research.md) now proves safe
composition for explicitly listed layered transitions and validates bounded
multiplication with factor recovery. A compact general multiplication reduction
remains open. The counterexamples here still apply to naive external gate
attachments. No improved factoring algorithm or literature novelty is claimed.

These are informal proofs and reproducible finite checks. They do not add Lean
theorems or change the solver. The underlying symmetric MZT correspondence and
solver bounds are those of [the theory note](exact-front.md), especially
Definition 2.1 and Theorems 4.1, 4.5, and 7.3.

## 1. What was established

| Result | Status and scope |
|---|---|
| Exact-fill query using complementary costs | Direct consequence of the existing canonical-front theorem |
| Two-plane equality and local AND/carry gadgets | Explicit parameters; exhaustive checks |
| Polynomial equality path with distinct positions | [Informal proof](factoring-equality-path.md), independently reviewed; finite checks |
| Exponential duration bound for mandatory ports on one plane | [Informal proof](factoring-port-limit.md); restricted encoding only |
| Naive attachment of arithmetic gates | Explicit feasible counterexample with inconsistent wires |
| A complete, compact multiplication encoding | Open |
| An improved integer-factorization algorithm | Not established |

The positive path result addresses both omissions and repetitions: its accepted
canonical partitions contain each intended position exactly once. Planes are
interchangeable and city visits are unrestricted throughout the construction.

## 2. The exact-fill mechanism

Use symmetric hub durations and central durations d(i,j)=d_i+d_j. Set s=2t-p,
choose K>max d_i, and give city i cost c_i=K-d_i. The decision query

    makespan <= 2T, cost <= sK-pT

holds exactly when an admissible canonical partition has s landings and load T
on every plane. Its total load D is at most pT by makespan and at least pT by
cost. The existing domination theorem supplies a canonical partition from a
physical plan; the achievability theorem supplies a plan from a partition.

This is an existential correspondence. It does not say that every physical
plan has the prescribed number of landings or that a scalar objective value
alone decodes the factors.

## 3. Small gates and the first composition failure

For two-plane equality, take durations (4,7,5,6), costs (4,1,3,2), p=2, t=3,
T=11 and cost bound 10. There are four landings. Since three durations sum to
at least 12, both exact-load groups have two landings. The only options are
{4,7} and {5,6}, representing bits 0 and 1. Two even groups are admissible iff
they share a city, so exactly 00 and 11 pass.

With four planes and eight landings the population 00,11 passes as two separate
pairs. Repeating this gadget therefore does not enforce one bit everywhere.

The following one-plane gates have five landings, hence are admissible. Each
listed variable has its two bit options; the dummy is mandatory. Exhausting all
five-element city multisets leaves exactly the four correct assignments.

| Gate | Duration pairs in bit order (0,1) | Dummy | Exact load |
|---|---|---:|---:|
| z=u AND v, w=u XOR v | u:(11,12), v:(22,23), z:(46,44), w:(89,88) | 176 | 344 |
| a+b+q=n+2v, with fixed result bit n | a:(11,12), b:(22,23), q:(44,45), v:(90,88) | 176 | 343+n |

The AND equation is u+v+2(1-z)+(1-w)=3. Constant-size local choice tags do not
solve global reuse of u and v. Binary tagging for fixed-cardinality choice is
already present in Jansen and Rohwedder's
[Theorem 11 proof](https://drops.dagstuhl.de/storage/00lipics/lipics-vol124-itcs2019/LIPIcs.ITCS.2019.43/LIPIcs.ITCS.2019.43.pdf),
pp. 43:13–14. These local arithmetic encodings are not offered as a novelty claim.

For comparison, indistinguishable repetition is easy: for even r>=2, durations
(1,2,2r+2,r+2), r+1 landings, and load 3r+2 admit exactly r copies of 1 plus
selector 2r+2, or r copies of 2 plus selector r+2. There cannot be zero selectors
(load too small) or two selectors (load at least 3r+3). This gives no distinct
destination to an output occurrence. Even r=2,...,40 were checked exhaustively.

## 4. A polynomial equality path

The [full construction](factoring-equality-path.md) works for any r>=2 and uses

    n=6r-2, p=r, t=(r+1)^2, T=O(r^14).

Small-city durations encode four sums:

    d(x,b)=1+B*x+B^2*x^2+B^3*b.

B exceeds every possible digit sum. A private anchor fixes the remaining count,
position sum, squared-position sum and bit sum of its plane. The first two
position moments force the intended adjacent ports and fillers; the last sum
forces all those landings to have the same bit.

The left endpoint has 2 landings, the right endpoint 4r+6, and every internal
position 2r+3. Total plane and landing counts force exactly one of each endpoint.
Admissibility then connects them through every intermediate position. Only r-2
planes remain, so each intermediate position must occur exactly once. Adjacent
positions can share a port only at the same bit.

Consequently exactly two canonical partitions satisfy the query, up to plane
permutation: the all-zero path and the all-one path. No prescribed multiset or
externally fixed plane roles are assumed.

Polynomial size here is an asymptotic statement. The deliberately loose
construction already has T=595,069,398 at r=2. The pilot does not run a dense
time-indexed solver on these horizons or claim practical acceleration.

## 5. Why the path cannot yet be used as a circuit wire

Admissibility remembers only whether each connected component of the plane–city
incidence graph contains an even number of even-sized groups. It does not
remember which two endpoints were intended to connect.

Take two r=2 paths, A and B, choosing bit 0 at both left endpoints and bit 1 at
both right endpoints. Add two odd groups carrying correct local assignments
0 AND 0=0 and 1 AND 1=1. One joins A0 to B0; the other joins A1 to B1. A parity
witness selects:

| Group | Selected cities |
|---|---|
| A-left, B-left | {A0}, {B0}, respectively |
| A-right, B-right | {A1}, {B1}, respectively |
| Gate 0 | {A0,B0} |
| Gate 1 | {A1,B1} |

Each selected city occurs twice. The four endpoint groups have even size and
one selected city each; the two gate groups have odd size and two selected
cities each. Every parity equation holds, although both paths are inconsistent.

`factoring_arithmetic_results.json` gives positive integer durations, costs,
every group, and this parity witness. All six loads equal T=595,069,398; there
are 42 landings and 24 passengers. The checker verifies each equality directly.

This is an interface counterexample: even if a separate mechanism enforced all
the selected local gate options and their positions, the parity constraints
would accept this inconsistent wiring. The added groups are not claimed to be
the fixed duration-344 AND gadget transplanted unchanged into the path instance.
Nor is this a refutation of every possible redesigned composition scheme.

There is a second, purely arithmetic regression example. Independently copied
inputs can produce the product-bit matrix

    1 1 1
    0 1 0
    1 0 1

with weighted sum 31 and carry sequence (0,0,0,1,0,0,0). Every local AND and
column equation is correct, and every purported factor is odd and has exactly
three bits. But actual factors in {5,7} produce only 25,35,49. Thus valid local
arithmetic and valid carries are insufficient to certify multiplication.

## 6. The next required theorem

A useful next result must protect a variable's intended connections when many
variables and gates coexist. The theorem needs both directions:

1. Every factorization produces a feasible scheduling witness.
2. Every feasible witness decodes consistent factor bits, correct products and
   carries, and nontrivial factors whose product is the input integer.

For an input integer N of bit length ell, construction time, number of oracle
calls, cities, passengers, planes, duration horizon and coefficient bit lengths
must all be bounded explicitly. The existing per-level DP bound is
O(n^2 p^2 t^2 T) in its stated step-count model; integer bit-operation costs must
also be included. Polynomial numeric parameters in ell, together with polynomial witness recovery
or a polynomial number of prefix-constrained decision calls, would imply
polynomial-time factoring. A decision reduction of compositeness alone is not
enough. Corresponding quasipolynomial bounds could support a quasipolynomial
factoring algorithm. A horizon polynomial in N remains only
pseudo-polynomial and does not itself improve factoring.

Generic circuit composition is an especially strong target: if the same compact
scheme encoded arbitrary Boolean satisfiability, the pseudo-polynomial solver
with polynomially bounded parameters would give a polynomial SAT algorithm.
It is therefore worth looking for a property specific to multiplication, not
assuming that arbitrary gates can be connected safely.

The earlier CRT/Lehman pilot and its inherited factoring exponent remain
separate. Hittmeir's [Integer Factorization as Subset-Sum Problem](https://arxiv.org/abs/2205.10074)
already develops the CRT/multiple-choice connection. The present path theorem
does not change that pilot's complexity or establish priority over the literature.

## 7. Reproduction and evidence boundary

From the repository root:

```sh
cmake -S . -B /tmp/zeno-consistency-build -DZS_BUILD_TESTS=OFF \
  -DZS_BUILD_BENCHMARKS=OFF -DZS_ENABLE_IPO=OFF -DCMAKE_BUILD_TYPE=Release
cmake --build /tmp/zeno-consistency-build --target zeno_core -j4
c++ -std=c++23 -O2 -I include doc/theory/checks/factoring_consistency_driver.cpp \
  /tmp/zeno-consistency-build/libzeno_core.a -pthread \
  -o /tmp/zeno-consistency-build/factoring_consistency_driver
python3 doc/theory/checks/factoring_consistency.py \
  --solver /tmp/zeno-consistency-build/factoring_consistency_driver
python3 doc/theory/checks/factoring_chain.py
python3 doc/theory/checks/factoring_arithmetic.py
```

Recorded JSON outputs sit beside the scripts, with matching `_results.json`
suffixes. The solver library was built from base revision
`dc52233fc9953df59e5f037948f2f3b9a0e2734c`; these changes do not modify it.

- 1,770 small partitions: literal parity-matrix enumeration versus the component
  criterion, including empty groups as negative cases.
- 41 tiny instances: complete fronts against the unchanged C++ solver, with
  witness plan construction/checking enabled. The 40 random cases use seed
  20261201; exact-fill equivalence is also checked at every tiny candidate level.
- Equality path at r=2: all 74,613 raw scalar small-city multisets checked.
- Equality paths at r=2,...,6: all local moment possibilities and respectively
  10,56,330,2002,12376 unordered populations; parity solved independently by
  binary Gaussian elimination. Exactly two consistent paths survive each size.
- Local AND, both fixed-bit full-adders, repetitions through r=40, the false
  product 31, and the numerical gate-attachment counterexample.

The quantified path theorem and port lower bound rest on their written proofs.
Finite checks support those proofs; they do not replace them. The path theorem
has not been formalized in Lean. A focused primary-source check found classical
anchor, arithmetic-field and parity ingredients; see the path note for those
sources. Novelty of the specific MZT combination remains unverified.
