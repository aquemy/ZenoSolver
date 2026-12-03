# Arithmetic holes in the level set

Status: proposed kernel integration and informal proofs. The sieve ingredient is
known. The proposed comparison tests whether it is useful with our existing
minimum-width panels after preprocessing, checking, and fallback are charged.
No new factoring exponent or measured improvement is claimed here.

## The selected route

Keep the original dyadic panels and linear width certificates. Before the
[shared arithmetic search](factoring-global-batching.md), discard layer indices
whose line cannot contain an integer factor pair modulo a fixed small prime.
Represent the survivors as arithmetic progressions. They use one common
geometric baby table and the existing polynomial evaluator, so this proposal
does not require a new sparse multipoint-evaluation implementation.

This route avoids the acquisition problem of exact occupied hyperbola levels.
It computes a necessary modular condition from the already available line
coefficients. Its price is more progression groups and a changed multiplicative
order condition. The first policies are fixed Q=1, Q=3, and Q=15. They are
separate policies, with identical trial checks at 3 and 5 before panel work.

## Exact residue-splitting lemma

Suppose the original certificate supplies integer groups

    A_i x + B_i y = C_i + 4k,  0 <= k < K_i,

covering every prime-divisor row required by the whole search. The coefficients
may be signed, one of A_i,B_i may be zero, and K_i may be zero. Let Q be a
squarefree odd positive integer. Q=1 is the empty sieve. Small prime divisors of
N can be returned before preparing the sieve; the filters themselves remain
necessary conditions even without this precheck.

For each prime ell dividing Q, define

    R_i,ell = {r mod ell : (C_i+4r)^2 - 4A_i B_i N
                              is a square modulo ell},

where zero is a square. Let R_i consist of the residues 0 <= r < Q satisfying
all these tests. For r in R_i define

    K_i,r = max(0, 1 + floor((K_i-1-r)/Q)).

Replace the original group by the nonempty groups

    (A_i, B_i, C_i+4r, K_i,r), with common step 4Q.             (1)

Every original integer factor pair is preserved. Indeed, if xy=N, then

    (A_i x+B_i y)^2 - 4A_i B_i N = (A_i x-B_i y)^2.

Its original k therefore belongs to R_i modulo Q. The unique representation
k=r+Qj has 0 <= j < K_i,r, and (1) is exactly the original physical line.
Conversely each retained group represents only original in-range indices.
This is a necessary sieve, not a claim that a retained index contains a factor.

There is a useful exact local count. If ell does not divide A_i B_i N, then

    |R_i,ell| = (ell + chi_ell(A_i B_i N))/2.                  (2)

If ell divides A_i B_i N, all ell residues are retained. To prove (2), write
T=A_i B_i N modulo ell. There are ell-1 pairs (z,C) satisfying
z^2=C^2-4T: the invertible transformation (C-z,C+z) identifies them with
nonzero pairs whose product is 4T. There are 1+chi_ell(T) solutions with z=0.
Counting one C for those and one C for each pair of opposite nonzero z gives
(ell-1+1+chi_ell(T))/2. Multiplication by 4 and translation by C_i permute
residues, so this is also the count of r. CRT gives

    rho_i = |R_i|/Q = product_{ell|Q} (|R_i,ell|/ell).

For Q=3 a nondegenerate group retains one third or two thirds of its residues.
A group with 3 dividing A_i B_i receives no reduction from that prime. No
uniform improvement over all coefficient sets follows from (2).

## Shared arithmetic and a negative certificate

Let alpha be invertible modulo N and put beta=alpha^(4Q). The target for a
retained group is

    alpha^(A_i+B_i N-C_i-4r).

If a proper prime divisor p lies on its j-th line, Fermat's theorem gives

    alpha^(A_i+B_i N-C_i-4r) = beta^j (mod p).                 (3)

Here p=1 and N/p=N modulo p-1. Signed exponents are valid because alpha is a
unit. Thus the existing union kernel accepts exactly the groups (1) and
step=4Q. Its proof needs no geometric or modular inversion of A_i or B_i.

All existing safeguards remain necessary. For baby length t, check

gcd(beta^j-1,N) for 1 <= j < t. A proper GCD is a valid factor. A GCD equal
to N leaves the kernel unresolved and invokes the complete width fallback.
Otherwise the babies are distinct modulo every prime divisor. An exact match
modulo N is removed only after its own physical line is checked. A match in
the final padding is safe by the same uniqueness condition. After exact
matches are removed, a full-modulus evaluation GCD can be localized among
nonzero individual differences. The argument applies to prime powers and
composite cofactors as well as semiprimes. A proper factor discovered outside
the current panel still solves the factor-search task.

A negative verifier reconstructs the original panels and checks their supplied
width certificates. It independently rebuilds the square-residue masks and
the progressions (1), then verifies one shared union exclusion. Repeating the
polynomial search separately for every residue would lose the sharing benefit.
The verifier must not trust a submitted list of retained residues. It may
reconstruct them from Q and the original lines, keeping the serialized proof
at O(P log N + log Q) bits under the existing coefficient-size assumptions;
its working union still has the full number of retained progression groups.
An empty union is valid only after original coverage and the filters have been
checked. Positive answers retain the strict proper-divisor multiplication test.

The fixed base alpha=2 can encounter a new order failure after replacing 4 by
4Q. This effect is charged to the sieve policy. A theoretical large-order
variant can instead request ord_N(alpha)>4Qt from the cited subroutine in
[global batching](factoring-global-batching.md), then repeat the GCD checks.
Its additional cost is sqrt(Qt) times logarithmic factors, subject to that
subroutine's input conditions. This is an optional known composition, not an
implemented or automatically faster policy.

## What the size reduction proves

Write

    P = number of original groups,       S = sum_i K_i,
    P_star = sum_i |R_i|,
    P_Q = number of nonempty groups (1),  S_Q = sum_i,r K_i,r.

Empty original groups can be removed before these definitions. For S>0,

    S_Q <= sum_i rho_i K_i + P_star,       P_Q <= P_star.      (4)

Every full block of Q indices contributes exactly |R_i| indices, and the
last block contributes at most that number. This proves (4). The exact S_Q
is available from the integer formula without scanning all S original levels.

If S_Q>0, choose t=ceil(sqrt(S_Q)). Before any early factor or exact-match
removal, the number of giant positions is

    G_Q = sum_{i,r:K_i,r>0} ceil(K_i,r/t)
        <= S_Q/t + P_Q.

Consequently

    t + G_Q <= 2 sqrt(S_Q) + P_Q + 1.                       (5)

If S_Q=0 there is no arithmetic list. For every positive dense baby length s,
the original list count satisfies

    s + sum_i ceil(K_i/s) >= s + S/s >= 2 sqrt(S).            (6)

Equations (4)-(6) are list-size statements. They do not say that every list
entry has equal runtime, that polynomial work is exactly linear, or that the
same early-exit path is taken. In particular they do not prove a bit-runtime
or wall-clock speedup.

A precise conditional crossover can be stated in a declared proxy model.
Charge the additional sieve acquisition by A_Q units in that model and charge
one unit per baby or giant position. If

    A_Q + 2 sqrt(S_Q) + P_Q + 1 < 2 sqrt(S),                 (7)

then even this upper bound for the sieve's charged proxy is smaller than the
lower bound for every dense baby length. The units and any weights defining
A_Q must be stated; (7) cannot mix measured seconds and operation counts.

For a family with weighted density sum_i rho_i K_i / S <= rho < 1, assume
P_star=o(sqrt(S)) and A_Q=o(sqrt(S)). Then (4)-(6) give a leading list-proxy
ratio at most sqrt(rho)+o(1). This conditional constant-factor reduction is a
useful target for fixed Q. It is not an exponent improvement. Short groups,
degenerate coefficients, subgroup setup, order failure, or early dense success
can eliminate the practical benefit.

## Full acquisition and arithmetic costs

For the fixed proposed Q values, enumerate r=0,...,Q-1 and test each small
prime literally. Precompute the square-residue sets once. With variable Q,
this deliberately simple construction costs

    O((sum_{ell|Q} ell + P Q omega(Q)) poly(log N + log Q))

bit operations, in addition to original panel generation. It is explicit and
makes no free CRT-enumeration assumption. More efficient CRT generation would
be a separate implementation with its own cost. Constructing all nonempty
subgroups, computing their targets, and reconstructing them in the verifier
are charged as well. The existing kernel makes one modular target power per
nonempty subgroup. Shared target-shift precomputation could reduce this work,
but is not assumed in the comparison.

With L=log N+log Q and H=t+G_Q, the existing packed product construction and
geometric evaluation have the same form of bound as before,

    O(M_int(H (L+log(H+1))) log(H+1)
      + (H+P_Q) poly(L)),

plus the acquisition cost, original geometry, and any fallback. M_int is the
bit cost of integer multiplication. Packed integers are charged by their full
lengths; Python multiplication is not assumed quasi-linear. Order checks,
sorted exact-match lookup, root recovery, and possible GCD localization are
included in the polynomial factors. The independent verifier incurs these
costs again. These formulas are upper bounds, so comparing their leading
arguments alone is not a strict bit-complexity speed theorem.

For fixed Q the dyadic-width worst-case exponent is unchanged. Changing Q
with N requires charging P_star, mask construction, coefficient sizes, and
large-order work. Merely multiplying local densities does not supply a new
factoring complexity result.

## Minimal falsifiable experiment

Freeze three complete policies with Q=1,3,15, all using the same original
dyadic panels, minimum-width certificates, fixed base, small-prime prechecks,
independent checker, and full width fallback. Q=1 must reproduce the original
ordered nonempty kernel progressions and their arithmetic behavior after the
common prechecks. The untouched wrapper may include empty rows in its
layer-group diagnostic, whereas the sieve wrapper discards them. Sieve mask
construction and its counters are also charged for Q=1. These differences
preclude claiming that every work counter is identical.

Before timing, compare retained indices against literal enumeration for small
signed groups, including A=0 or B=0, degenerate residues, empty groups, K<Q,
negative C, square discriminants including zero, and final padding. Check all
small whole inputs against trial division. Include prime powers, a composite
cofactor, true order failure, exact full-modulus collisions, a product GCD
of N, and forged negative proofs. The independent checker reconstructs masks
using literal squares rather than the generator's density formula.

Freeze fresh complete inputs and budgets before running. Record search plus
verification time, every timeout and fallback, original P,S, retained
P_star,P_Q,S_Q, masks and residue tests, modular power calls and exponent bits,
baby and giant counts, packed operand sizes, and terminal factor mechanism.
Report both Q policies against Q=1 separately. Do not select the faster Q from
the confirmation inputs. A smaller S_Q accompanied by larger total time
refutes the proposed practical benefit at that tested scale. A win confined
to small-prime prechecks is excluded by the matched baseline. A win caused by
changed order checks is real whole-search behavior, but should not be
attributed solely to elimination of impossible layers.

## Why the other apparent escapes do not yet supply a shortcut

The separate [occupied-level proof](factoring-occupied-levels.md) makes two
acquisition obligations explicit. A nonconstant bounded-degree rational map
has bounded fibers, so listing only its occupied integral values cannot
compress a dense integral support arbitrarily. In our current certificates
with odd x and nonzero power-of-two d, integrality of the level itself already
implies x divides N. An exact occupied-level oracle must therefore be paid for
as divisor-discovery work.

Fixed-degree integer-valued bases alone do not remove the curvature scale.
If f is a rational polynomial of exact degree q, integer-valued on every
integer, its q-th unit finite difference is an integer and equals q! times
its leading coefficient. That coefficient has magnitude at least 1/q!.
This only changes constants for fixed q. It does not apply without further
argument to an arbitrary sparse support. Dividing exponent polynomials also
requires care: f(x)=x(x-1)/2 is integer-valued, but f(3)=3 and f(1)=0 are not
congruent modulo 2. Integrality alone does not preserve the Fermat exponent
substitution modulo p-1. Clearing denominators restores an integral relation
and changes the base/order condition, which must be charged.

These observations complement the [range-cover obstruction](factoring-curve-curvature.md).
The selected modular sieve supplies independently verifiable reasons to omit
layers without claiming that arbitrary holes, large coefficients, or a free
occupied-level oracle defeat that obstruction.

## Primary-source scope

[Hittmeir, Integer factorization as subset-sum problem, Sections 2-3 and 5](https://arxiv.org/pdf/2205.10074)
already studies modular-hyperbola restrictions on linear combinations of
co-divisors, CRT enumeration, and a multiple-choice subset-sum formulation.
The discriminant sieve above is an instance of that established arithmetic
idea. It is not a new reduction from factorization to subset sum.

[Stănică, Improved deterministic integer factorization by quadratic-image
sieving, Section 3](https://arxiv.org/html/2611.06580v1) explicitly combines
local image restrictions, shared collision arithmetic, and sparse evaluation.
Its claimed global theorem is not independently verified here. Our simpler
fixed-Q residue splitting retains the existing geometric evaluator and makes
the extra group cost explicit. Novelty cannot be claimed from filtering the
level set or sharing the resulting arithmetic alone.

[Peruginelli, Lemma 1.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC4986407/)
shows that the fixed divisor of a degree-q integer-valued polynomial is the
GCD of its values at 0,...,q. This provides a finite normalization check;
it does not justify silently dividing the modular exponent relation.

The immediate research result sought is narrower: a sound, independently
checked integration with a demonstrated total-cost advantage on a declared
input class, or a decisive failure identifying subgroup/order costs as the
next obstruction. The experiment is pending until its frozen results exist.
