# Price certificates cannot reject the current transition compiler

Status: informal proof, independently reviewed, with exact rational-flow controls.
Not Lean-formalized. This strengthens the earlier
[work-bound obstruction](factoring-work-bound-obstruction.md). It applies to
Proposition 3.8's price relaxation for this compiler, not to all MZT encodings
or to every possible strengthening of the relaxation.

## Statement

Use the [transition compiler](factoring-transition-path.md), with r>=2,

    p=r, t=(r+1)^2, s=2t-p, T=(2s+1)D, K=T+1,
    H=2T, C*=sK-pT, c_i=K-d_i, dbar_i=d_i.

The actual central table is d_c(i,j)=d_i+d_j, including its diagonal. An option
at the left endpoint is a multiset of two cities whose durations sum to T.

**Theorem (price obstruction).** If the initial-state set S is nonempty, every
valid Proposition 3.8 price certificate satisfies

    p*v+t*rho(G) <= q*C*.

Thus no price cost bound rejects the query cost<=C*, no q=0 price certificate
proves infeasibility at H, and no valid walk bound can assign +infinity to
V(H,G). This holds whether or not the encoded transition language is empty.
It also holds on the least central table allowed by (T).

## Four fractional plane walks

For any nonempty multiset Y of m cities with duration sum T, distinguish one
occurrence j. Construct a walk W from I to G: visit every other occurrence as
an I->city->I loop, then take I->j->G. Construct W' by reversing W and exchanging
I with G. Both use only hub flights, last exactly 2T, and cost mK-T.

Give each walk half a positive rational mass lambda. If city i occurs m_i
times and e_i is 1 for the distinguished occurrence's city and 0 otherwise,
its aggregate flight capacities are

    x(I,i)=x(i,G)=lambda*(m_i+e_i)/2,
    x(i,I)=x(G,i)=lambda*(m_i-e_i)/2.

Use x(I,i) units of untimed passenger flow on I->i->G. All capacities hold;
the total passenger flow is lambda*(m+1)/2. These flows need not be an actual
timed passenger schedule. That is precisely the relaxation used by the bound.

Choose one left option Y_L (size 2), possible because S is nonempty. A second
exact-T multiset Y_D consists of 2s+1 copies of a small city of maximum duration
D. Set

    beta=(s-2p)/(2s-1), alpha=p-beta.

Both are positive for r>=2, and

    alpha+beta=p, 2alpha+(2s+1)beta=s.

Apply the preceding construction to masses alpha and beta. The four walks
have total plane mass p, central-landing mass s, passenger flow (s+p)/2=t, and
aggregate cost

    alpha*(2K-T)+beta*((2s+1)K-T)=sK-pT=C*.

Every supporting plane walk individually meets H. The high-landing walk has
more than s landings, which is permitted by the price relaxation; its fractional
mass gives the required aggregate count. Imposing an additional per-walk count
restriction would require a new soundness argument, rather than being a price
choice inside Proposition 3.8.

If both endpoint option sets are nonempty, a shorter witness replaces Y_D by a
right-endpoint option of size 4r+6. Then

    beta=(s-2r)/(4r+4), alpha=r-beta.

This uses only O(r) legs per supporting walk. For r=2, S={0}, F={1}, the language
is empty, yet alpha=beta=1 gives the same feasible fractional witness.

## Why every price certificate fails

Let x_e be the aggregate plane-flight capacities and z_e the constructed
passenger flows. Apply an arbitrary valid walk inequality along each supporting
walk and multiply by its rational mass. With v<=V(H,G),

    p*v <= q*C* - sum_e mu(e)*x_e.

Apply the route bound to the two-leg passenger routes. Nonnegative prices and
z_e<=x_e give

    t*rho(G) <= sum_e mu(e)*z_e <= sum_e mu(e)*x_e.

Adding proves the theorem. For q>=1, rounding the lower bound upward still
cannot exceed the integer C*. For q=0, the numerator is nonpositive. Any one
of the actual I-to-G walks also forces V(H,G) to be finite by its walk
inequalities, so the +infinity alternative fails. No LP solver or strong-duality
assumption is needed. The walks only use hub flights, hence the same witness
works for the least-(T) table. QED.

## The relaxation is exactly tight on the additive table

For any feasible fractional plane/passenger flow on the actual additive table,
let A be plane departures from I, B arrivals at G, F central-to-central flights,
L central landings, and W the sum of landing durations, all counted with mass.
Passenger flow conservation and capacities imply A,B>=t. Plane hub conservation
implies L=A+B-p+F>=s. Every plane walk has flight duration twice its sum of landing
durations, so W<=pT, even if the walk waits. Since K>0,

    cost=K*L-W >= K*s-pT=C*.

The four-walk witness attains this value. Thus the relaxation using time-bounded plane-walk mixtures and untimed
passenger flow has optimum C* on the additive table. This equality is not asserted
on the least-(T) table, whose shorter central flights can lower the optimum;
there the witness only proves optimum<=C*, sufficient for the obstruction.
If a separate adapter uses duration-zero central self-loops, they can be removed
at nonincreasing cost before applying the identity; all city costs are positive.

## Scope control and exact reproduction

The assumption on available options matters. If all option sets are empty,
only small cities remain. Put c0=K-D, q=1,

    mu(I,i)=mu(i,G)=c0, all other prices zero,
    rho(I)=0, rho(i)=c0, rho(G)=2c0,
    V(I)=V(i)=0, V(G)=-c0, constant in time.

Every walk and route inequality holds, and the cost bound is
s*(K-D)>sK-pT=C*. This is a positive control, not a useful factoring exclusion:
the compiler's empty-option case is already trivially rejected by reachability.

[factoring_price_obstruction_controls.py](checks/factoring_price_obstruction_controls.py)
uses the compiler only for literal durations and local groups. It independently
checks four actual walks, sparse time-event conservation, rational masses,
passenger conservation, every used flight capacity, and exact cost. Its
[results](checks/factoring_price_obstruction_results.json) contain 22 witnesses
(12 empty languages, 10 nonempty), with r up to 31 and 111-bit horizons, plus
three no-option positive-certificate controls. All reproduce under Python -O.
A second independent implementation checked 22 further mixtures for r=2..12;
this is supplementary finite evidence, not a replacement for the proof.

## Consequence for the factoring objective

Searching for more prices, larger denominators, or a more compact V cannot
rescue this compiler when S is nonempty. The next candidate must change the
encoding or retain constraints that the present fractional mixture discards.
The broader objective—MZT-derived certificates that cheaply exclude arithmetic
regions—remains open. This theorem rules out one entire route to that objective;
it is not a faster factoring algorithm and no literature-novelty claim is made.
