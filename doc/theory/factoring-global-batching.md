# Shared arithmetic across a geometric partition

Status: informal proof, independently reviewed, with exact bounded controls.
This is a geometric realization of established global baby-step/giant-step
factoring. It is not a claim to a new factoring exponent. The fixed base can
fail its order check, so its fifth-exponent bound is conditional. The complete
implementation retains its width fallback. A separate theoretical variant
below removes the condition using a cited large-order algorithm.

## What changes

The [previous complete search](factoring-layer-bsgs.md) paid separately for each
panel. The new search partitions the whole interval [2,floor(sqrt(N))], prepares
all its linear forms, and uses one baby table and one giant-root polynomial.
The negative checker repeats one global arithmetic exclusion. Checking the
panels separately would lose the claimed bound even if search were shared.

For odd nonsquare N all panels use the canonical M=2, r=1 coordinates
x=1+2u, y=y0+2 lambda u+4v. A primitive normal (a,b) and an integer projection
interval [l,h] give physical lines

    A x + B y = C0 + 4j,  0 <= j < K,
    A=2a-b lambda, B=b, C0=4l+A+b y0, K=max(0,h-l+1).

Every proper prime divisor in the panel lies on one of those lines. We do not
claim to exclude all composite-divisor rows by the modular argument.

## One arithmetic exclusion for a union

Let S be the sum of all K values, P the number of panels, and
s=ceil(sqrt(S)). Handle S=0 directly. Set beta=alpha^4 mod N, with alpha=2 in
the complete policy. A proper gcd(alpha,N) finishes the search. Otherwise,
for every 1 <= i < s compute gcd(beta^i-1,N). A proper gcd is again a factor;
a full-modulus gcd means unresolved, and invokes the complete fallback.
If every gcd is one, beta has order at least s modulo every prime dividing N.

The common babies are beta^i, 0 <= i < s. The giant at offset js in a group
(A,B,C0,K) is alpha^(A+B N-C0) beta^(-js). For a prime factor p lying on
line k, Fermat's theorem gives

    alpha^(A+B N-C0) = beta^k (mod p).

This uses p=1 and N/p=N modulo p-1, and is valid for signed A,B,C0 because
alpha is invertible. Every possible k belongs to one giant block and one baby
index.

An exact match modulo N is removed only from its own giant block. First test
its in-range physical line by solving A x^2-(C0+4k)x+B N=0 and validating
proper divisors. The order condition says that modulo any prime there is at
most one matching baby in a block. Consequently, when its exact line contains
no proper divisor, that block contains no prime-divisor row. An exact match in
the final padding is safe to remove for the same uniqueness reason.

Build F(T)=product(T-z) from all remaining giant values, including duplicates.
Evaluate F at all babies by the existing exact geometric evaluator. A proper
GCD is a factor. If gcd(F(beta^i),N)=N, inspect individual differences for that
baby. Each difference is nonzero modulo N because exact matches were removed.
A product divisible by N must contain a nonunit difference. Since every
difference is nonzero modulo N, that difference has a proper GCD. This also handles prime powers and composite cofactors.
If all evaluation GCDs are one, the union contains no prime-divisor row.

The checker independently rebuilds the prescribed integer partition, verifies
the primitive normal and its rational support endpoints, reconstructs the
physical lines, and applies this global exclusion. It does not call partition
generation, width optimization or the search control flow. It shares the exact
polynomial primitives, which have separate literal-arithmetic controls. This
is independent certificate checking, not formal verification of the arithmetic
library. Positive results need only the common strict proper-factor check.

## Why the fifth-root partition works

Let J=ceil(N^(1/5)), computed by exact integer binary search. Split each original
dyadic interval [X,min(2X-1,floor(sqrt(N)))] of integer length L into
P_X=min(J,L) bins with endpoints

    a_i=X+floor(i L/P_X), b_i=X+floor((i+1)L/P_X)-1.

If L<J these are singletons checked by division. Otherwise each nonsingleton
has diameter Delta=ceil(L/J)-1 or smaller, hence Delta<X/J. Its physical
hyperbola-enclosing triangle has area

    N Delta^3 / (2 a_i b_i (a_i+b_i)).

The coordinate transform has determinant M^3=8, so the lattice-coordinate
triangle has area less than or equal to N/(32 J^3). The exact width theorem
from [width closure](factoring-width-closure.md) gives width at most
sqrt(8 area/sqrt(3)). Its number of integer layers therefore satisfies

    K_i <= 1 + sqrt(N/(4 sqrt(3) J^3)).

There are O(J log N) bins, including singleton checks. Thus

    P = O(J log N),
    S = O((J + sqrt(N/J)) log N).

The number G of giant values before exact-match removal satisfies
G=sum ceil(K_i/s) <= S/s+P. With s=ceil(sqrt(S)), arithmetic list size is
O(s+G+P). At J=ceil(N^(1/5)), this is N^(1/5) times logarithmic factors.
All partitioning, width optimization, modular powers, order checks, recovery,
and global negative verification are included. Coordinate sizes and exponent
bit lengths are polynomial in log N.

More explicitly, if L_N=ceil(log2(N+1)) and M_int(t) is the cost of t-bit
integer multiplication, the packed polynomial work is bounded by

    O(M_int((s+G)(L_N+log(s+G))) log(s+G)
      + (s+G+P) poly(L_N)).

With quasi-linear multiplication this yields the conditional bit bound
N^(1/5) polylog(N). The Python prototype's packed integers are charged by their
full lengths; Python multiplication is not assumed quasi-linear. A generated negative proof without fallback
has size O(P log N) bits, not polylogarithmic. The returned fallback proof
can be larger and retains the earlier width-search bound. Peak arithmetic space is linear
in the list sizes up to coefficient and packing bit lengths.

If a fixed-base order check is unresolved, the implementation restarts the
unchanged complete width52 search. The earlier work is still charged. The
unconditional conservative bound remains N^(1/3) times logarithmic factors.
This is a pseudo-polynomial bound in N, exponential in a fixed fraction of the
input bit length, not a quasi-polynomial-time factoring algorithm.

## A theoretical variant that removes the order condition

An existing subroutine resolves this condition without changing the exponent.
[Harvey and Hittmeir (2026), Theorem 1.1, version 2](https://arxiv.org/html/2601.11131)
gives a deterministic algorithm that, for N>=3 and 1<=D<N-1, returns either a
proper divisor or an invertible alpha with ord_N(alpha)>D. Its bit cost is
O(sqrt(D) log(D) log(N)/sqrt(loglog(max(D,3)))). We use this cited theorem as
a black box, not a new result proved or implemented in this repository.

After preparing the fifth-root panels, take D=4s. If this violates D<N-1,
use trial division; the displayed bound on S implies this happens only for
bounded N. Otherwise invoke the subroutine. A returned factor finishes. For
a returned alpha, beta=alpha^4 has order greater than s modulo N. Therefore
none of our GCD checks for 1<=i<s can equal N: they either find a proper factor
or certify order at least s modulo every prime divisor. The existing union
argument now applies unconditionally. Preprocessing costs N^(1/10) polylog(N),
below the N^(1/5) polylog(N) panel and arithmetic cost.

This defines an unconditional deterministic fifth-exponent theoretical variant
with fast arithmetic. For independently checked negatives, store alpha and
repeat the GCD checks and union verification; the checker need not trust the
large-order routine. The current fixed-base wrapper and frozen measurements
use alpha=2 and width fallback, so their scope is unchanged. Neither this
composition nor the exponent is asserted to be novel.

## A matched geometry comparator

On the identical fifth-root partition, choose normal (1,0) instead of minimum
width. The sum of its layer counts is Theta(sqrt(N)); removing O(J) early
singleton bins and rounding each of O(J log N) projections does not change
that asymptotic count. If setup reaches batching, its prescribed s=ceil(sqrt(S)) therefore has order
N^(1/4). The conditional width bound N^(1/5) improves this specified comparator.
This is neither a lower bound for factoring nor a proof of empirical speedup.
An order failure or a factor found during setup may stop either policy early.

## Relation to known work and nonlinear levels

[Harvey (2020)](https://arxiv.org/abs/2010.05450) explicitly obtains the fifth
exponent by using one baby-step/giant-step search over the entire search space.
This global sharing principle is prior art. [Gao, Feng, Hu and Pan
(2025)](https://arxiv.org/abs/2512.19076) also batch quadratic lattice relations
across residue classes. [Stanica's 2026 preprint](https://arxiv.org/abs/2611.06580)
claims further improvement through quadratic-image sieving. Its theorem has
not been independently verified in this repository. These sources prevent a
novelty claim based merely on shared babies or polynomial-level collisions.

There is nevertheless a precise connection to our new
[hyperbola-only certificates](factoring-hyperbola-closure.md). For
 g=a+bu+cu^2+dv with modulus M and residue r, multiply by M^2 to obtain

    M^2 g = c x^2 + A x + d y + C,
    A=bM-2cr-d lambda,
    C=aM^2-bMr+cr^2-d y0+d lambda r.

At an actual factor pair, g=kM, and the physical level is kM^3. Modulo a prime
p dividing N, Fermat gives alpha^(c+A+dN+C)=alpha^(kM^3). Thus these nonlinear
levels could use common beta=alpha^(M^3), with exact collisions recovered from
c x^3+A x^2+(C-kM^3)x+dN=0. This cubic cannot vanish identically unless the
nonconstant coefficients b,c,d are all zero, which the certificate forbids.
This is a valid possible integration, not part of the frozen timing policies.

The uniform quadratic Taylor estimate does not improve the fifth exponent.
With fixed M=2, J subdivisions per dyadic interval give

    S_quadratic = O((J+N^(2/3)/J) log N).

Balancing J with sqrt(S_quadratic) gives J=N^(2/9), hence exponent 2/9, which
is worse than 1/5. This bounds what the sufficient estimate certifies; it is not
a lower bound on all quadratic certificates. Any practical case must exploit
smaller actual level counts and pay for finding them. Mixing linear and
quadratic batches also requires a common step. Multiplying a physical linear
equation A x+B y=C0+M²k by M preserves its integer solutions and level count,
while giving coefficients MA,MB,MC0 and step M³. This supplies the common base
alpha^(M³); changed order behavior must not be attributed to geometry.

## Reproduction

- Implementation and independent checker: [global batching](checks/factoring_global_batching.py).
- Signed unions, padding, duplicate groups, real fallback, partitions and roots:
  [controls](checks/factoring_global_batching_controls.py).
- Complete integration and timing: [harness](checks/factoring_global_search_controls.py).
- Policy, inputs, deadlines and decision rules fixed before timing:
  [protocol](factoring-global-protocol.md).
