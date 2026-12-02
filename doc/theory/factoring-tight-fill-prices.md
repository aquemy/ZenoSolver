# A tight-fill encoding where price certificates can exclude

Status: informal proof and exact positive controls; independently reviewed.
Not Lean-formalized. This is an arithmetic packing result, not yet a reduction
from a factor-search region and not a factorization speedup.

The current transition compiler has a [universal price obstruction](factoring-price-obstruction.md).
This note identifies a different encoding where that fractional mixture is
impossible, then exposes the remaining certificate-generation cost.

## Statement and explicit prices

Let s>=1 be odd, let T be a positive integer, and let positive integer durations d_1,...,d_n satisfy

    min(d)<=T, d_i<=T, T<(s+1)*min(d).

Set p=1, t=(s+1)/2, H=2T, K=T+1, c_i=K-d_i, symmetric hub durations, and
central durations d_c(i,j)=d_i+d_j. Query cost<=C=sK-T.
For each feasible k define S_k(T) as the largest sum of k durations, with
repetition allowed, at most T. Omit k for which no such sum exists.

Use A=K+1 and q=1, with

    mu(I,i)=mu(i,G)=A, all other prices zero,
    rho(I)=0, rho(i)=A, rho(G)=2A.

Every route inequality holds.

**Theorem (tight-fill price bound).** The exact minimum complete-walk weight is

    V(H,G)=-A-max_(1<=k<=s, feasible) (k+S_k(T)).

Consequently the price lower bound is

    B=s*A-max_k(k+S_k(T)) >= C.

It satisfies B>C iff no multiset of exactly s durations sums to T. If such a
multiset exists, a one-plane transport plan of cost C and makespan H exists.

## Proof

A plane walk with k central landings and duration sum S has flight time 2S,
so a walk completing by 2T satisfies S<=T. Each landing contributes at least
min(d); hence k<=s by the strict hypothesis on T. There is at least one landing,
since the model has no direct hub-to-hub flight.

Let a be the number of departures from I, b arrivals at G, and f central-to-central
flights in the walk. Counting central landings and hub visits gives

    a+b=k+1-f <= k+1.

Its price weight is therefore

    k*K-S-A*(a+b) >= -A-k-S.

For every multiset of k durations, a walk consisting of I-loops followed by
one I-to-G trip realizes equality, uses no central-to-central flight, and has
duration 2S. Waiting at G fills any remaining horizon. Minimizing over k and
attainable sums gives the displayed formula. The usual exact shortest-walk
potential, with +infinity for unreachable states, satisfies the walk inequalities.

Since 2t=s+1, Proposition 3.8 gives B=V(H,G)+(s+1)A. Subtract C=sA-s-T:

    B-C=s+T-max_k(k+S_k(T)).

Every feasible term has k<=s and S_k(T)<=T. Equality occurs exactly when both
are equal, i.e. there is an s-landing exact fill. Otherwise the integer difference
is positive. With an exact fill and odd s, alternate I-to-G and G-to-I hub trips
through the chosen cities, carrying one new passenger on each outward trip.
There are (s+1)/2 outward trips, so this is a valid transport plan. QED.

This removes the previous fractional loophole: no support walk can use more
than s landings, while passenger capacity requires at least s in aggregate.
Together with the cost threshold, every positive-mass support walk must exactly
fill T with s landings. It does not make that exact-fill search easy.

## Positive control with finite certificates

Take s=3, d=(10,13,17), T=38. Then p=1,t=2,H=76,K=39,C=79,A=40.
The three-landing sums at most 38 are 30,33,36,37. Thus max_k(k+S_k)=40,
V(H,G)=-80, and the certified cost lower bound is 80>79.

Positivity, the cardinality interval [3*min(d),3*max(d)], the ordinary duration
GCD, and the fixed-cardinality difference GCD do not reject this instance.
This does not claim to defeat sophisticated packing or factoring algorithms.

[factoring_price_packing_control.py](checks/factoring_price_packing_control.py)
generates finite piecewise-constant walk potentials by a sparse event search.
It starts I at value zero and every other location at a sufficiently large
finite value. Every event improving the earliest available weight is propagated
along positive-duration flights; waiting allows earlier cheaper arrivals to
dominate later dearer ones. Nonnegative zero-duration self-flights are harmless.
An initial value exceeding the largest possible negative weight accumulation
keeps artificial-start paths above the negative actual complete-walk optimum.
The resulting finite functions are checked by the separate
[endpoint verifier](checks/factoring_price_certificate.py), independently of
the event generator. A separate multiset enumeration checks the exact-fill claim.

The [recorded results](checks/factoring_price_packing_results.json) use 150
pushed/popped events and 55 pieces, at most 13 per location, for the unscaled
example. Multiplying all durations and T by 10^30 still uses 150 events, with
57 pieces and at most 14 per location. The certified gap becomes 10^30.
This is only a control against accidentally scanning the numeric horizon:
GCD normalization also reduces the scaled packing problem to the small example.
It is not evidence of an advantage over an optimized baseline.

## Generation cost and the next gate

Let Delta be the largest outgoing degree and h=floor(H/min_positive_duration).
The sparse search is bounded by O(|X|*sum_(k=0)^h Delta^k) path candidates before
heap and integer-arithmetic costs. In this family h<=2s+1, so it is independent
of the numeric scale but exponential in the landing count. Its observed small
size for three landings does not imply polynomial generation in general.
Indeed, the exact formula above shows that obtaining the best V(H,G) computes
a fixed-cardinality unbounded packing optimization. The constant-size price
assignment does not remove that difficulty.

Before claiming a factorization milestone, a new construction must:

1. Map a specified divisor region into this or another price-sensitive MZT
   family, using only the region description and N, without solving the region
   during construction.
2. Supply a compact potential within an explicit affordable generation budget.
3. Exclude a region left unresolved by the declared cheap arithmetic controls.
4. Include unsuccessful probes and all verification in a total savings comparison.

No such multiplication-region transfer was obtained in this milestone. The
current result is a positive mechanism control and a precise obstacle to turning
that mechanism into a useful factor-search subroutine.
