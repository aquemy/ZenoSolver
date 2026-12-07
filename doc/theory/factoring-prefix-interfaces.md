# Multiplication-specific prefix interface audit

This note derives an obstruction for an exact table interface, not a lower
bound for integer factorization or arbitrary symbolic representations. It is
an elementary calculation; novelty is not asserted.

## 1. Low-prefix validity never selects a factor

Fix an odd positive integer N. Let M=2^k. For every odd a in [0,M), there is a
unique b in [0,M) with

    ab = N (mod M), namely b = N*a^(-1) (mod M).

There are exactly 2^(k-1) such pairs. Consequently, testing only the first k
product bits cannot prune any odd candidate a. A low-bit branching algorithm
that asks only truncated-product feasibility visits the full binary prefix
tree. This statement concerns that test, not a full-product extension oracle.

## 2. The exact next-block relation

Write possible factor extensions as a+MA and b+MB, with 0<=A,B<M. Expansion gives

    (a+MA)(b+MB) = ab + M(aB+bA) (mod M^2).

Because ab mod M = N mod M, define c=floor(ab/M). The next block of product
bits is correct exactly when

    aB + bA + c = floor(N/M) (mod M).

As a is odd, the exact continuation relation is the graph

    B = s_a A + h_a (mod M),
    s_a = -b*a^(-1) = -N*a^(-2) (mod M),
    h_a = (floor(N/M)-c)*a^(-1) (mod M).

This supplies both directions: every pair on the graph satisfies the next k
product bits, and every satisfying extension pair lies on the graph. Nothing
here tests the higher product bits or proves that either candidate is a factor.

## 3. Exponentially many exact continuation types

For k>=3, distinct slopes occur exactly 2^(k-3) times. Indeed, two odd prefixes
a,a' have the same slope iff a'^2=a^2 mod 2^k, since N is odd and invertible.
Writing u=a'/a gives u^2=1 mod 2^k. Among u-1 and u+1, one has 2-adic valuation1
and the other at least k-1; therefore u is congruent to 1 or -1 mod 2^(k-1),
yielding exactly four possible roots modulo2^k. Each slope has four preimages.

Two distinct affine graphs have different valid extension queries (A,B).
An exact deterministic summary of a prefix that must answer all concrete
next-block queries therefore needs at least2^(k-3) different states. In
particular, k=Theta(L) at an internal boundary produces exponentially many
states in the input bit length L. One may take k approximately L/4, so that
the next blocks still fit within factor candidates of at most L/2 bits.

For a Q-symbol joint-state equality path storing these residual types, one
requires Q>=2^(k-3). If Q=2^w represents w Boolean state bits, w>=k-3. A
compiler polynomial in Q therefore has exponential, rather than quasi-
polynomial, dependence on L for this ordinary scan at k=Theta(L).

If the interface uses q integer coordinates in 0..T, it requires

    (T+1)^q >= 2^(k-3), so q*log2(T+1) >= k-3.

This is multiplication-specific: it uses the actual continuation relations
for a single fixed N, not the expressiveness of arbitrary Boolean circuits.
It does NOT exclude a symbolic representation of the whole family of graphs,
nor an algorithm using higher-bit restrictions to eliminate prefixes early.

## 4. A carry-only summary already fails at three bits

Set N=31,k=3. Both low-prefix pairs (a,b)=(1,7) and(3,5) produce the low product
bits 111. Their schoolbook carry into column3 is zero. Nevertheless extending
both factors with next bit 0 fails for (1,7) and succeeds for (3,5), since
7 !=15 mod16 while15=31 mod16. The omitted cross products of earlier factor
bits determine the difference; the carry does not encode them.

## 5. Consequences for three proposed routes

### Small blocks

Using w=O(log L) bits per block makes local tables polynomial, but after k
processed bits the continuation graph still distinguishes 2^(k-3) histories.
One must retain a growing factor-prefix representation, rather than just a
small local carry. Merely choosing a smaller block does not bound the global
interface.

### Recursive multiplication

A shallow multiplication recursion does not imply a small state space. At a
balanced split the operands' halves have Theta(L) bits; a constant number of
integer boundary values can each have exponential numeric range. Any claimed
DP bound must count their domain sizes, not only the number of coordinates or
recursion depth. The theorem above applies if the recursion's interface is
required to preserve all these exact continuation queries.

### Prefix-constrained scheduling queries

Define EXT(N,P) to mean that there is a nontrivial divisor of N with a specified
binary prefix P. An exact, compact scheduling encoding of EXT would permit
factor recovery by O(L) adaptive prefix queries (plus possible length choices).
But truncated-product feasibility is not EXT: every odd low prefix survives.
Building a compact EXT encoding therefore requires a new full-product
constraint theorem; calling the current carry tests does not supply it.

## 6. The remaining positive target

The family B=s_a A+h_a is compactly parameterized by odd a; exponentially many
distinct states do not imply an exponentially long symbolic formula. A possible
useful new result would be an exact data structure closed under intersecting
this inverse-based relation with upper/lower factor bounds and further product
blocks, with quasipolynomial size and update/witness-recovery cost in L.
The planning DP currently provides no such closure theorem. No new general
factoring algorithm follows from this audit.

## 7. Verification

[factoring_prefix_interfaces.py](checks/factoring_prefix_interfaces.py) exhaustively checks both directions of the next-block
relation for k<=4, samples extensions for all low-prefix states through k=12,
checks the exact distinct-slope count, and verifies the carry collision.
Results are in [factoring_prefix_interfaces_results.json](checks/factoring_prefix_interfaces_results.json). The written algebra is the proof for all k.

Recorded checks: 44 parameter cases, 49,767 exact extension checks, prefix
lengths 1 through 12. For k<=4 all alternative next-block values B are tested;
at larger k every odd low prefix is included and a few A values are sampled.

## 8. Closest primary-source context

Woelfel, *Bounds on the OBDD-Size of Integer Multiplication via Universal
Hashing*, JCSS 71(4), 2005, Theorem 3, proves a lower bound
2^floor(n/2)/61-4 for an OBDD computing the middle product bit, under any
variable order. Its Lemma 5 uses distinct residual subfunctions, which is the
nearest general proof mechanism to the interface calculation above.

https://cspages.ucalgary.ca/~woelfel/paper/OBDD-MUL/obdd-mul-journal.pdf

Bryant's 1991 primary paper proves the earlier 2^(n/8) lower bound:

https://www.cs.cmu.edu/~bryant/pubdir/ieeetc91.pdf

These are different predicates and representation models. The present note
fixes N and examines a specified low-prefix/truncated-product interface; it
does not claim a new general multiplication lower bound, a lower bound for
the fixed full-product relation, or a lower bound for factoring algorithms.
