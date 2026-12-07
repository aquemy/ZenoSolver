# A table-budget floor for the current dyadic split policy

Status: informal elementary proof, independently reviewed, with exact bounded
controls. This is a lower bound on the prescribed
layer/table budget of a specific policy, not a lower bound for integer
factorization, a wall-time prediction, or a novelty claim. It changes no
method or frozen measurement.

The coordinate screen saves preparation work while preserving exactly the
same rows. One of those forced coordinate rows already contains enough
modulo-three survivors to give the current global baby-table budget an
N^(1/4) floor.

## 1. One full dyadic panel forces many surviving levels

Let N>=64 be an odd integer with 3 not dividing N. Consider the complete
original dyadic partition, canonical M=2 residue-1 lattice, exact
minimum-width normals, and the modulo-three unit-hyperbola split used by
[the complete split policy](checks/factoring_sparse_search.py). Let S be the
sum of all selected step-12 row counts before the arithmetic kernel starts.
For the actual wrapper this statement applies only when its small-factor and
square prechecks have not already returned. The mathematical policy is defined
for arbitrarily large N under these hypotheses; the current native interface
applies it only for N<2^64.

Choose L as the largest power of two satisfying 16L^2<=N. Then

    L>=2, 16L^2<=N<64L^2, and sqrt(N)/8<L<=sqrt(N)/4.       (1)

The original partition contains the full nonsingleton interval [L,2L-1],
since 2L-1<sqrt(N). It passes the strict
[coordinate screen](factoring-coordinate-screen.md):

    N(L-1)-2L(2L-1)(3L-1)
      >= 2L(2L^2-3L-1) > 0.                              (2)

Thus (1,0) is the unique minimum-width primitive normal up to sign,
including when 16L^2=N. This conclusion applies to both the original Gauss
routine and the screened/native implementations.

Its integer coordinate levels correspond exactly to the L/2 odd positions

    x=L+1+2k,  0<=k<L/2.                                 (3)

The physical row has A=2, B=0, C0=2L+2. For 3 not dividing N, its literal
unit-hyperbola mask retains k exactly when 3 does not divide x. Indeed every
nonzero x modulo three has the unique unit partner y=N/x; x=0 has none.
Splitting the allowed k residues into step-12 rows neither loses nor
duplicates any retained level.

Writing L=2^j, the exact retained count from this one panel is

    R(L)=(L-2)/3 when L=2 modulo 6,
    R(L)=(L+2)/3 when L=4 modulo 6.                       (4)

Equivalently R(L)=(L+2(-1)^j)/3. Counting every third position in (3) proves
(4), including L=2, where R(L)=0. Other panels contribute nonnegative counts.
Consequently

    S >= R(L) >= (L-2)/3 > sqrt(N)/24-2/3.                (5)

This counts all prescribed candidate levels, not just levels occupied by
actual divisors.

## 2. What this forces, and what it does not

The current policy chooses B=ceil(sqrt(S)) when S>0, and B=0 when S=0.
For N>=1024, equation (5) gives the convenient finite bounds

    S > sqrt(N)/48,
    B > N^(1/4)/sqrt(48).                                (6)

Therefore S=Omega(sqrt(N)) and the planned baby length is Omega(N^(1/4)).
No change of programming language or exact coordinate-screen implementation
removes this budget floor while the prescribed rows and size rule stay the
same.

Both [the Python kernel](checks/factoring_global_batching.py) and
[the native kernel](checks/native/factoring_kernel.hpp) construct babies and
check gcd(beta^i-1,N) together. If that loop completes, it performs exactly
B-1 modular multiplications and B-1 order GCDs before giant traversal.
For N>=1024 their count satisfies

    B-1 > N^(1/4)/sqrt(48)-1.                            (7)

Thus each executed-operation count is Omega(N^(1/4)) on this branch.
A proper GCD can return a factor earlier; a full-modulus GCD can return
unresolved and enter fallback earlier. Wrapper prechecks can also finish
before preparation. The theorem does not force those early executions to
materialize B babies or take Omega(N^(1/4)) time. It is not a lower bound on
all executions or on all factoring algorithms.

More generally, if a positive baby length b is chosen and the full selected
rows are scheduled, the planned giant count is
G(b)=sum_i ceil(K_i/b)>=S/b. Hence b+G(b)>=2sqrt(S).
This concerns the full scheduled lists; early recovery or later removal of
exact collisions can avoid materializing part of the giant list.

## 3. Changing only the direction does not remove this floor

Keep the same full dyadic panels and canonical M=2 lattice, but allow any
primitive direction on each panel. Require its certificate to list the whole
consecutive integer interval between its minimum and maximum projections
over the real triangle, followed only by the same modulo-three unit mask.
This is a restricted certificate class, not a statement about ranges on the
exact curve or on a sparse arithmetic support.

On the panel selected in (1), the minimum real width is (L-1)/2. Every such
direction therefore lists at least

    K >= floor((L-1)/2) = L/2-1

integer levels. The unit-hyperbola image modulo three is nonempty. At least
one residue class of level indices is admitted, and any K consecutive indices
contain at least floor(K/3) members of that class. Thus its retained count is
at least

    floor((L-2)/6) = Omega(sqrt(N)).                      (8)

The image assertion can also be checked directly: the physical transformation
(A,B)=(2a-b,b) is invertible modulo three, so a primitive (a,b) cannot give
A=B=0 modulo three; the two unit pairs give one or two admitted residues.
Their existence is enough for (8).

Accordingly, a direction portfolio, even an unrestricted one, cannot change
the quarter-exponent planned-list floor under these particular interval and
filter assumptions. Subdivision, stronger exclusions, a different modulus,
and a different representation of allowed levels are outside this corollary.

## 4. Relation to the existing fifth-root construction

The [global batching theorem](factoring-global-batching.md) uses a different
mesh: J=ceil(N^(1/5)) bins per original dyadic interval. Its bounds are

    P=O(J log N), S=O((J+sqrt(N/J)) log N),
    B+G+P=N^(1/5) polylog(N)

with fast arithmetic and the stated order condition. The separately cited
large-order subroutine gives that note's unconditional theoretical variant.
The present proof does not apply to that mesh because the full panel in (1)
is subdivided. There is no contradiction between the fifth-exponent upper
bound and this dyadic budget floor.

The finer mesh has already been implemented and measured: its
[earlier frozen comparison](factoring-global-results.md) lost to the dyadic
method after all panel-generation costs were included. The next algorithmic
target therefore needs to reduce the complete cover-plus-arithmetic cost,
including acquisition and additional groups. Merely repeating that finer
partition, choosing another direction on the same full panels, or making
unchanged preparation faster does not establish a competitive factorer.

The finite constants use only the existing coordinate-screen proof and
literal modulo-three counting. The [independent controls](checks/factoring_dyadic_budget_controls.py)
and [saved results](checks/factoring_dyadic_budget_results.json) check 8,153
algebra cases, 529 full preparation pairs through 129 bits, signed directions,
exact masks, alternative baby budgets and both early-order and reached-giant
branches. Normal and optimized Python runs produced identical results. These
controls are distinct from the informal proof and from timing evidence.
