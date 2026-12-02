# A polynomial equality path in symmetric MZT

Status: informal proof, independently reviewed, with finite parity-equation checks;
not yet a Lean theorem. This is a standalone equality construction, not a multiplication
construction or a factoring algorithm. It is not claimed novel until a literature audit.

Source model: `doc/theory/exact-front.md` at the audited checkout, Definition 2.1,
Theorems 4.1 and 4.5. All cities have symmetric hub durations. Set
central duration `d_c(i,j)=d_i+d_j`, satisfying (A1) and hence (H).

## 1. Incidence criterion

For a partition X_1,...,X_p, form the bipartite incidence graph whose left vertices
are planes and right vertices are city names; an edge joins k to i exactly when
city i occurs in X_k. Let Q be the set of planes whose group cardinality is even.
The partition is admissible exactly when every connected component contains an
even number of Q vertices.

Proof. A parity matrix is an edge subset with odd degree exactly at Q, and even
degree at all city vertices. Necessity follows by summing degrees in each
component. For sufficiency, pair the Q vertices within each component, take a
path for each pair, and take the symmetric difference of these path edge sets.
Its degree parities are the required ones. The resulting edge subset is the
parity matrix of Definition 2.1.

## 2. Equal loads from the original two bounds

Fix K larger than every city duration, and costs c_i=K-d_i. Let s=2t-p. The query

    makespan <= 2T, cost <= sK-pT

is feasible if and only if there exists an admissible canonical partition with
s landings and every plane load exactly T. Indeed, the symmetric domination
theorem takes any feasible physical plan to a canonical admissible partition
with those bounds. Writing D for its total load, the cost bound gives D>=pT,
while p loads <=T give D<=pT. Every load is T. Conversely, the achievability
theorem schedules any such partition at makespan 2T and cost sK-pT.

## 3. Parameters and cities

Choose an integer r>=2. Define

    p=r, t=(r+1)^2, s=2r^2+3r+2,
    B=4r^2 s+1.

For each coordinate x=2,...,2r and bit b in {0,1}, introduce a small city

    d(x,b)=1+B x+B^2 x^2+B^3 b.

Even coordinate 2i is the filler city of position i. Odd coordinate 2i+1 is the
port shared between positions i and i+1. The bit is part of the city identity
and of its numeric duration; the two bit versions do not have equal durations.

The desired total group cardinalities are

    m_1=2, m_r=4r+6, m_i=2r+3 for 1<i<r.

Put h_i=m_i-1. For each position i and bit b, its desired small multiset Y_i,b
contains one left port (2i-1,b) if i>1, one right port (2i+1,b) if i<r, and
h_i minus that number of ports copies of filler (2i,b). All multiplicities are
nonnegative, including the left endpoint, where h_1=1 and no filler occurs.
Let R_i,b be the sum of their durations.

Set

    D=d(2r,1), T=(2s+1)D, K=T+1.

For every i,b introduce a private anchor city of duration T-R_i,b. Its intended
group is X_i,b = Y_i,b plus one copy of this anchor. Assign every city cost K-d.
There are (4r-2)+2r=6r-2 cities, with strictly positive integer durations and costs.

## 4. Every possible exact-T group is an intended group

Consider any multiset of at most s cities whose durations sum to T.

Every R_i,b is a sum of at most s small cities, so R_i,b<=sD. Each anchor has
duration at least (s+1)D>T/2. Two anchors cannot fit. A group without an anchor
has load at most sD<T. Therefore exactly one anchor occurs. If its type is i,b,
the remaining small cities have total duration R_i,b.

There is no carrying in their base-B encoding: at most s small cities give
count <=s, coordinate sum <=2rs, square sum <=4r^2s=B-1 and bit sum <=s, all below
B. Thus equality to R_i,b fixes separately the count h_i, coordinate sum, square
sum, and bit sum. The bit sum is h_i b, so all small-city bits equal b.

Write x_0=2i. At an internal position these moment equations imply

    sum(x-x_0)=0, sum((x-x_0)^2)=2.

Since coordinates are integers, there must be exactly two nonzero deviations,
one +1 and one -1, and every remaining coordinate equals x_0. Hence exactly
the prescribed two ports and fillers occur.

At the left endpoint the equations give deviation sum +1 and square sum 1;
at the right endpoint they give deviation sum -1 and square sum 1. Thus exactly
one appropriate port occurs, and all remaining small cities are fillers.

There are therefore exactly 2r possible groups, X_i,b. Anchor durations are
distinct: their residual count digits distinguish endpoints from internal
positions; for equal count, the first moment distinguishes positions, and the
bit-count digit distinguishes bits. Anchors and small cities lie on opposite
sides of T/2, so their identities do not accidentally coincide numerically.

## 5. Cardinality and parity force every position exactly once

Select any r of these groups with total cardinality s. Let a and b denote the
numbers of left and right endpoint groups, respectively (these count both bit
versions). The remaining r-a-b groups are internal. The cardinality equation is

    -(2r+1)a+(2r+3)b=2.

As gcd(2r+1,2r+3)=1, its integer solutions are

    a=1+(2r+3)k, b=1+(2r+1)k.

Nonnegativity and a+b<=r force k=0. Thus exactly one left and one right endpoint
occur, leaving r-2 internal groups.

The two endpoint groups have even size; all internal groups have odd size.
The incidence criterion therefore says that a selected population is admissible
if and only if the two endpoints belong to one connected component.

Different position types can share a city only if their indices are adjacent,
and then only through their shared port with equal bit. Anchors and fillers
are private to their own position and bit. A path in the incidence graph from
position 1 to position r must therefore visit every index 2,...,r-1. There are
only r-2 internal groups, so each internal position occurs exactly once.

With one group per position, connectivity of the endpoints requires every
neighboring port to match. Thus every group has the same bit. Conversely, taking
all r groups with bit 0, or all r with bit 1, gives a connected path incidence
graph with exactly two even-group vertices, hence an admissible partition.

Up to permutations of plane names, these are the only two admissible canonical
partitions satisfying the cost and makespan query. Both are physically
schedulable by the existing theorem. This provides r consistent occurrences
of one freely chosen Boolean value.

## 6. Size bound

We have n=6r-2, p=r, t=(r+1)^2, B=O(r^4), D=O(r^12), T=O(r^14), and K=T+1.
The cost threshold is O(r^16). The instance has O(r) numeric entries, each using
O(log r) bits, or O(r^2) entries if the central table is written explicitly.
All arithmetic and instance construction take polynomial time in r.

The constants are intentionally loose. For r=2 the construction already uses
T=595,069,398, so an actual dense horizon DP is inappropriate for the pilot.
The tests below establish semantic facts through exact arithmetic; they do not
measure planner speed or demonstrate practical scalability.

## 7. Verification performed

`python3 doc/theory/checks/factoring_chain.py` constructs r=2,...,6 and prints the results. The recorded output is `doc/theory/checks/factoring_chain_results.json`.

* At r=2, enumerates all 74,613 multisets of at most s small cities and checks
  the raw scalar residual equation, without moment pruning. Every anchor has
  exactly its intended residual solution.
* At r=2,...,6, exhausts the integer moment equations for every anchor, checking
  unique local options and all no-carry/anchor inequalities.
* At r=2,...,6, exhausts every unordered selection of r intended options:
  respectively 10, 56, 330, 2,002 and 12,376 populations. For populations meeting
  total cardinality s, solves Definition 2.1's original parity equations by
  independent binary Gaussian elimination. Exactly the two constant-bit paths
  are accepted in every case.

## 8. Composition limitation

The theorem above is for an isolated path. Attaching extra groups to its ports
can change incidence connectivity and supply new parity endpoints or bypass
paths. It is not safe to infer that this construction remains an equality wire
inside an arbitrary multiplication circuit. The next theorem would need a
boundary condition or a composition rule that prevents those bypasses.

In particular, simple population replication is a genuine danger: with small
durations {1,5,2,4}, T=6, p=4, s=8, K=6, the exact two-landing options {1,5}
and {2,4} encode two values. Two copies of each form an admissible pair forest,
at cost 24 and makespan 12. Pairwise equality does not automatically extend to
untyped fanout. The moment/path construction above resolves this for its
isolated path through exact type counts and the incidence topology.

## 9. Prior ingredients and novelty boundary

The component criterion is the classical T-join existence condition; see Heuer,
Steiner and Wiederrecht, [Lemma 4.17](https://escholarship.org/content/qt95h763tz/qt95h763tz_noSplash_b908306cb6a7b3137fcc1e3cee05ee19.pdf),
where it is explicitly described as folklore. Large anchor jobs leaving prescribed
gaps occur in Chen, Jansen and Zhang's [scheduling reductions, section 2.1](https://arxiv.org/pdf/1310.0398).
Separated arithmetic fields and equality enforcement via average-free sets occur
in Abboud et al., [section 2.2](https://www.weizmann.ac.il/math/AmirAbboud/sites/math.AmirAbboud/files/uploads/LIPIcs-ICALP-2020-4.pdf).

A focused search found no exact prior MZT construction of this path. It was not
an exhaustive novelty review. The specific contribution to investigate further
is enforcing every position once despite interchangeable planes and unrestricted
city reuse; the arithmetic fields, anchors, and parity criterion are not new
methods in themselves.
