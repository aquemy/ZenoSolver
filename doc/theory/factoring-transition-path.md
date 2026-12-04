# Layered finite-state paths encoded as unrestricted symmetric MZT

Status: informal mathematical proof and exact finite checks; independently
reviewed; not Lean-formalized. A positive bounded-interface composition theorem,
not a polynomial factoring algorithm or a novelty claim.

## Statement

Let r>=2. A layered transition system has state alphabet Q={0,...,q-1}, permitted
initial states S, final states F, and relations A_i subset Q x Q for positions
2<=i<r. A run is a sequence z_1,...,z_(r-1) with z_1 in S,
(z_(i-1),z_i) in A_i and z_(r-1) in F. Relation entries are deduplicated.

Construct symmetric MZT with polynomial numeric parameters in r and q, and a
cost/makespan query whose admissible canonical partitions correspond bijectively,
up to permutation of planes, to accepted runs. No group roles or visit
multiplicities are prescribed externally. Sound local gate annotations can be
attached to relation entries and read from the accepted run. If two distinct
annotations have identical state pairs, choose one deterministically, or enlarge
the state to retain whichever distinction subsequent constraints need.

## Construction

Set p=r, t=(r+1)^2, s=2t-p=r(2r+3)+2 and

    B = 1+s*max(4r^2,2r(q-1)).

For each even x=2,4,...,2r, include only a filler city (x,0).
For each odd x=3,5,...,2r-1 include port cities (x,a), a in Q.
Their durations are

    d(x,a)=1+B*x+B^2*x^2+B^3*a+B^4*x*a.

The filler-state restriction is essential: fillers do not carry uncontrolled
values. This differs from the earlier constant-state path.

At position1 an option b in S consists of small city (3,b).
At internal position i an option (a,b) in A_i consists of

    (2i-1,a), (2i+1,b), and 2r copies of (2i,0).

At position r an option a in F consists of (2r-1,a) and
4r+4 copies of (2r,0).

Consequently the small counts are 1, 2r+2, and 4r+5. Let R be the sum of the
small-city durations of an option. Let D be the largest small-city duration,
T=(2s+1)D, K=T+1. Add one private anchor of duration T-R per option.
All city costs are K-d. Set central flights d_c(i,j)=d_i+d_j.
The query is makespan<=2T and cost<=sK-rT.

The [canonical-front theorem](exact-front.md) makes this query equivalent to an admissible
partition with s landings and every plane load exactly T.

## Local uniqueness proof

Every anchor exceeds T/2, because R<=sD and T=(2s+1)D.
A group without an anchor has load at most sD<T. Thus every exact-T group with
at most s landings contains exactly one anchor.

All digit sums are below B: count<=s, x sum<=2rs, square sum<=4r^2s,
state sum<=s(q-1), cross sum<=2rs(q-1). Thus the scalar equation uniquely fixes
all five sums without carrying.

The count and first/second position moments force exactly the intended
coordinate multiset, by the [equality-path proof](factoring-equality-path.md): internal centered deviations have
sum0 and squared sum2, hence exactly one -1 and one +1. Endpoint centered
moments force their sole adjacent port. The rest are center fillers.

At an internal option let a',b' be the actual left and right port states. Since
fillers have state0, the last two digits give

    a'+b'=a+b,
    (2i-1)a'+(2i+1)b'=(2i-1)a+(2i+1)b.

The coefficient matrix has determinant2, so a'=a and b'=b. At an endpoint,
the state-sum digit fixes its sole port. Thus every exact-T group is exactly one
listed transition option.

Anchor residuals are distinct. Count separates endpoint/internal classes;
first position moment separates internal indices; the two state moments
separate ordered state pairs. Deduplication removes repeated identical relation
entries. Anchors and small cities lie on opposite sides of T/2.

## Every position occurs once and transitions connect correctly

Selected group sizes are 2 at the left endpoint, 4r+6 at the right endpoint,
and L=2r+3 internally. If a and z count selected endpoint options, p=r and the
landing count imply

    L(z-a)+2a=2.

Since 0<=2a<=2r<L, reduction moduloL gives a=1 and then z=1. Exactly r-2 internal
options remain. The two endpoint groups are the only even-sized groups.

Admissibility is equivalent to each component of the support-incidence graph
having an even number of even-sized groups. Thus the endpoints must lie in one
component. A city can connect different positions only when they are neighbors,
via the identical port state at their shared odd coordinate. Private anchors
and fillers connect only equal positions. Any endpoint-to-endpoint path must
therefore visit every internal index. With only r-2 available groups, every
internal position occurs exactly once.

There is then one route of position indices from1 to r. Adjacent selected
options share a port iff their outgoing and incoming states agree. Connectivity
therefore gives an accepted run. Conversely, every accepted run gives one
connected chain with two even-sized endpoints and is admissible.

This simultaneously handles omitted positions, duplicate positions, incorrect
transition state matches and arbitrary relabeling of planes.

## Decoder and bounds

From a canonical witness, locate each group's unique anchor, read its position
and state pair, order by position and output the shared port states and local
annotations. This is polynomial time for a canonical witness. Obtain that
witness by recording and following minimizing choices in the existing canonical
DP recurrence. This adds polynomial storage/traceback overhead in the same
parameters. The existence of a canonical witness follows from the physical
plan domination theorem, but no polynomial extraction bound from an arbitrary
physical-plan encoding is assumed here. Objective values alone are not a
decoding certificate.

Number of cities is

    n = r+(r-1)q+|S|+|F|+sum_i |A_i|
      <= r+(r+1)q+(r-2)q^2 = O(rq^2).

Put M=max(r,q). Then s=O(r^2), B=O(r^3 M),
D=O(r q B^4), and T=O(r^15 q M^4). Numeric coefficient bit lengths are
O(log r+log q). An explicitly written central table has n^2 entries.

For a width-w representation with q<=2^w, construction and the existing
single-level pseudo-polynomial algorithm are r^O(1)*2^O(w), including arithmetic
bit costs. The existing single-level bound O(n^2 p^2 t^2 T) yields conservatively
O(r^23 q^5 max(r,q)^4) steps, plus polynomial-bit arithmetic; this is deliberately
loose. State tables and permitted transitions must themselves be generated
within that bound, not defined by an unsolved global constraint.

If w=polylog(input bit length), this could support quasi-polynomial search.
No such general bounded-width multiplication representation has been supplied.
Ordinary layered-system reachability can already be solved directly without
MZT, so the compiler alone is not an improved factoring algorithm.

## Two inputs used in two AND gates

Use r=4 and uniform q=8. State bits initially hold u+2v for all four assignments.
Gate1 writes z=u AND v into bit2:

    0->0, 1->1, 2->2, 3->7.

Gate2 checks a second local AND using the retained u,v, recording its output
as an annotation and retaining the state:

    0->0, 1->1, 2->2, 7->7.

Initial states are {0,1,2,3}; final states {0,1,2,7}. This is genuinely state
changing at input11, with accepted runs (0,0,0), (1,1,1), (2,2,2), (3,7,7).
All four independent assignments survive. Both local AND outputs agree with
their retained inputs. A gate input copied inconsistently from another run
breaks adjacent port equality and is rejected.

This is an explicit three-bit interface example. It does enumerate the constant
four local input assignments; it does not claim this remains constant when the
number of simultaneously live independent inputs grows.

## Verification

[factoring_transition_path.py](checks/factoring_transition_path.py) constructs the actual integer durations and costs and checks
all anchor inequalities/collisions. At r=2,q=2 and q=3 it enumerates all small-city
multisets with cardinality at most s against the raw scalar equation, without
moment pruning (4,845 and 20,349 multisets).

For r,q=(2,2),(2,3),(3,2),(3,3),(4,2), every unordered population of r local groups
is checked against the original parity equations by binary Gaussian elimination,
not the connectivity theorem. Accepted populations are compared with direct
layered-relation traversal.

The two-AND instance exhausts 3,876 populations, of which 576 meet the landing
count; exactly the four intended runs pass. A separate changing-carry check
encodes fixed-bit addition 11_2+01_2=100_2 and accepts only carry states (0,1,1).

The enormous conservative horizons mean these are semantic exact-arithmetic
checks, not dense C++ DP benchmarks. The general theorem rests on the proof.
