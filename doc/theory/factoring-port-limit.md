# A limit on mandatory ports in one-plane encodings

Status: informal proof. This is an elementary counting argument for a restricted
encoding, not a lower bound for integer factorization or for all MZT reductions.

## Claim

Consider symmetric one-plane MZT. Suppose an intended canonical witness contains
each of r distinct designated port cities exactly once, together with any fixed
auxiliary multiset. Its total number of landings is odd. Let the port durations
be positive integers at most D; costs may be arbitrary additive nonnegative
integers. The encoding accepts witnesses using an upper bound on makespan and
an upper bound on cost, with no per-city multiplicity constraints.

If every witness admitted by these bounds must contain every designated port
exactly once, then, for k=floor(r/2),

    binomial(r,k) <= kD+1,
    D >= (binomial(r,k)-1)/k = Omega(2^r / r^(3/2)).

The statement concerns r>=2. It also applies when cost is used to select a
Pareto-optimal witness: objective values alone cannot enforce the port counts.

## Proof

Suppose two distinct k-subsets A and B of the port cities have equal duration
sum. From the intended multiplicity vector m, form

    m_plus  = m - 1_A + 1_B,
    m_minus = m - 1_B + 1_A.

Both are nonnegative because every port occurred once. They preserve the total
number of landings and its odd parity; every one-plane odd group is admissible
by Definition 2.1 of [the theory note](exact-front.md). They preserve total load,
hence makespan, and leave all auxiliary multiplicities unchanged. Since A != B,
both omit at least one designated port and repeat at least one other port.

Writing Delta=c(B)-c(A), their costs are C+Delta and C-Delta. At least one is
no more expensive than the intended witness. Thus any pair of upper bounds
admitting the intended witness admits a witness with incorrect port counts.
If the intended objective vector is nondominated, the alternative either has
the same vector or demonstrates that it was dominated.

Consequently all k-subset duration sums must be distinct. There are binomial(r,k)
such subsets and at most kD+1 integer sums in [0,kD]. The inequality follows.
The central binomial estimate gives the asymptotic bound. QED.

## Scope

This explains why independently addressed mandatory outputs cannot be packed
into one additive load with polynomial numeric size using this method. Repeating
one indistinguishable output city is different. Multiple planes can also impose
support-incidence conditions that invalidate these exchanges; the claim does not
apply to them.

The proof uses no assumption that costs are complementary to durations. Choosing
special additive costs cannot remove the collision, because the two exchanges
change cost in opposite directions. The counting argument does not establish
novelty; it records the exact limitation relevant to this research attempt.
