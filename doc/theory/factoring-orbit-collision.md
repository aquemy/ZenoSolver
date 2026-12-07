# Signed residue orbits and the missing shared collision kernel

Status: informal proofs and a bounded research result. The orbit identities
and the charged unbalanced split below are established here. The requested
shared cost `soft-O(H + R sqrt(h))` is **not established**. The split uses known
meet-in-the-middle and polynomial tools; no novelty or competitive factoring
claim follows. Independent exact controls and the experimental kernel are
separate from this proof note. No frozen method or measurement is changed.

The outcome of this phase is a concrete partial kernel, together with the
reason it does not provide the intended improvement in the known long-index
parameter regime. This is enough to stop extending this mechanism and move to
the next structural direction. It is not an impossibility result for a future
algorithm exploiting these orbits.

## 1. Contract and notation

Let `N>1`, let `m>=3` be odd and squarefree with `gcd(m,N)=1`, and write

    m = product(ell in P) ell,  k=|P|,  M=m^2,  h=2^k.

The factorization of m into primes is supplied or separately acquired and
charged. Fix a unit r modulo m and a nonzero integer coefficient pair (a,b)
with

    b r^2 = a N (mod m).                                      (1)

The physical linear form throughout this note is **a q + b p**, where
`N=pq`. Thus an existing helper whose arguments represent `A p+B q=C` must
receive `(A,B)=(b,a)`. This convention agrees with the kernel contract; it
must not be silently interchanged with `a p+b q`.

Let

    O_r = {sigma unit mod m : sigma^2=r^2 mod m},
    L_r = {(a,b) in Z^2 : b r^2=aN mod m}.                     (2)

There are exactly h elements in O_r. Each is obtained by choosing independently
`sigma=+r` or `sigma=-r` modulo every prime ell. The lattice L_r has index m:
its defining map to Z/m is surjective because N is a unit modulo m. It has
basis `(1, N r^(-2) mod m), (0,m)`.

Every sigma in one orbit has the same lattice. Consequently an interval-based
short-vector objective that depends on N and the physical interval, but not on
the chosen representative sigma, can be computed once for the orbit. Finding
and covering all relevant orbits remains a cost. There are `phi(m)/h` complete
orbits, before accounting for physical intervals.

## 2. Lift independence, signs, and distinct centers

For any lift s of sigma that is a unit modulo M, define

    J_sigma = aN/s + b s (mod M).                             (3)

Fractions in congruences mean modular inverses. Replacing s by `s+tm` gives

    (s+tm)^(-1) = s^(-1)-tm s^(-2) (mod M),
    Delta J = tm (b-aN s^(-2)) = 0 (mod M),                   (4)

where the last equality follows from (1). Thus J_sigma is independent of the
lift. In particular, for any integer p in this residue class with `pq=N`,

    a q+b p = J_sigma (mod M).                               (5)

No primality assumption is needed for (3)--(5).

Choose `s_ell=r mod ell` in `1,...,ell-1`. Let E_ell be the CRT idempotent
modulo M for the factor ell^2, and let

    j_ell = aN/s_ell + b s_ell (mod ell^2),
    c_ell = balanced(j_ell E_ell mod M),                      (6)

where balanced representatives lie in `[-(M-1)/2,(M-1)/2]`. The local center
for sign epsilon_ell is `epsilon_ell j_ell`, since (3) is odd in s. For a sign
vector epsilon define

    z_epsilon = sum_ell epsilon_ell c_ell,
    kappa_epsilon = floor((z_epsilon+(M-1)/2)/M),
    J_epsilon = z_epsilon-M kappa_epsilon.                   (7)

Then J_epsilon is exactly the balanced representative of (3), and

    |kappa_epsilon| <= floor(k/2).                            (8)

Indeed `|z_epsilon|<=k(M-1)/2`; rounding this odd-modulus representative gives
(8), including both endpoints and negative z. No sign-dependent carry may be
silently dropped.

If `gcd(a,b)=1`, then a and b are units modulo every ell dividing m: (1) says
ell divides one coefficient if and only if it divides both. More generally,
`gcd(ab,m)=1` suffices. In this case

    j_ell = 2 b s_ell (mod ell)

is a unit. The two local signs have different centers already modulo ell,
and all h centers are distinct modulo m, hence also modulo M. Therefore exact
center deduplication does not save h in this case. Without this hypothesis,
center repetitions are permitted and must not be mistaken for different
physical equations.

## 3. The factor collision and the carry band

Let alpha be a unit modulo N and put

    beta=alpha^M,  C=alpha^(aN+b) (mod N).                    (9)

Signed powers are allowed because alpha is a unit. If p is a prime divisor of
N and `q=N/p`, then

    aN+b-(a q+b p) = (p-1)(a q-b),
    alpha^(aN+b) = alpha^(a q+b p) (mod p).                 (10)

Consequently, if `p mod m` belongs to O_r and

    a q+b p = J_epsilon+M t,

then

    C alpha^(-J_epsilon) = beta^t (mod p).                  (11)

This is prime-factor completeness, including prime powers and composite
cofactors q. It is not a claim that Fermat's congruence holds for an arbitrary
composite candidate p.

Suppose a separately proved range contract places the actual t in an integer
interval `[L,U]`, of length `H=U-L+1>=1`. Let `c=floor(k/2)`. Substituting (7)
turns (11) into

    C product_ell alpha^(-epsilon_ell c_ell)
      = beta^u (mod p),  u=t-kappa_epsilon,
    L-c <= u <= U+c.                                        (12)

Thus one common band of length `H'=H+2c<=H+k` safely covers all carries without
listing the h centers. It may contain extra collisions. A proper divisor
found by any such collision is useful. A negative answer requires checking
all represented possibilities, not treating the extra band as an exact
arithmetic description of the original interval.

An exact whole-N match with recovered signs and raw index u corresponds to
one physical equation

    a q+b p = z_epsilon+M u.                                (13)

This equation can be checked directly; no carry needs to be reconstructed for
factor recovery. Its prime candidate satisfies

    b p^2-(z_epsilon+M u)p+aN=0.                             (14)

The polynomial is nonzero because `(a,b)!=(0,0)`. Linear cases are handled
separately. Check all integer roots by exact arithmetic and multiplication;
return only a proper divisor of N. An exact line with no such divisor can be
excluded independently of the modular collision.

For completeness, a common t interval need not be guessed. If the physical
form is certified to lie in `[F_min,F_max]`, let `D=(M-1)/2`. Every represented
factor has

    ceil((F_min-D)/M) <= t <= floor((F_max+D)/M).             (15)

Rational endpoints and signed floor/ceiling operations must be exact. The
cost of constructing this bound belongs to preparation.

## 4. A concrete failure when carries are omitted

The independently checked example uses

    N=77, p=7, q=11, m=15, r=7,
    a=13, b=-1, alpha=3.

For the relevant sign vector, `z=136`, `kappa=1`, `J=-89`, and
`a q+b p=136=J+225`. The true centered index is t=1 and the raw index is u=0.
The centered full-orbit product at `beta^t` vanishes modulo 7. The full-orbit
product obtained by using all uncentered z values at that same t is 1 modulo
7. Thus this is a missed factor collision for the entire orbit, not merely a
relabelled individual sign. The common band in (12) includes the correct u.

## 5. A valid unbalanced two-list kernel

Split the k signs into two parts with `d=2^j` and `e=2^(k-j)`, so `de=h`.
Enumerate the integer half-sums z_A,z_B together with their signs and form

    A = {C alpha^(-z_A) mod N},
    B = {alpha^(-z_B) mod N},
    P_A(X) = product_{A_i in A} (X-A_i).                    (16)

For each right half-sum and every u in (12), generate the labelled query

    y_(B,u) = beta^u/B (mod N).                             (17)

There are `Q=H'e` queries. A true prime collision means `P_A(y)=0 mod p` for
one of them. Half-product generation, polynomial construction, and arbitrary
multipoint evaluation give the charged arithmetic size

    d + e + Q = O(d+H'h/d).                                 (18)

This does not enumerate h sign combinations when both halves are smaller.
It does explicitly generate all Q queries, and it is not justified to count
only the H distinct powers of beta.

Here is a complete negative/factor path under an explicit separation test.

1. Sort the residues in A. An equality between different integer half-sums
   is an unresolved order/representation case, unless a separate safe label
   merge has been proved. It is not a negative certificate. Equal integer
   half-sums can be represented by one identical equation if their coverage
   is preserved.
2. For distinct residues, evaluate `P_A'(A_i)` and check that their product is
   a unit modulo N. If not, a proper factor can be recovered: scan derivative
   GCDs; if one is N, scan its differences `A_i-A_j`. None is zero modulo N,
   so some nonunit difference gives a proper factor. This scan costs O(d)
   additional GCDs. Unit derivative values establish that A is injective
   modulo every prime divisor of N.
3. Use sorted exact lookup for every query. If `y=A_i mod N`, recover that
   unique left half-sum and its right label, check (14), and either return a
   proper factor or delete only that labelled query. This deletion is sound:
   a true prime collision at that query cannot use any other left residue,
   by separation. Duplicate query values with different right labels still
   require their own physical-line checks.
4. Evaluate P_A at all remaining query points with monic product/remainder
   trees. A unit GCD of all values proves that no remaining query collides
   modulo any prime divisor of N.
5. Otherwise localize a nonunit value. A proper GCD returns a factor. If a
   remaining value is zero modulo N, descend the left product tree. Since
   exact whole-N root matches were already removed, this descent finds a
   proper divisor before a leaf. Horner evaluations along one descent cost
   O(d) ring operations. Only one such factor-producing descent is needed.

The monic arithmetic in steps 2 and 4 works over Z/N; it does not silently
assume that N is prime. Sorting and binary lookup avoid adversarial integer
hash complexity. This is a factor-or-exclude-or-unresolved kernel. A complete
factorer needs an honest fallback for unresolved cases, and that fallback's
cost is additional. Low order or a full-modulus GCD is never itself evidence
that a prime factor has been excluded.

For supplied block data of bit size at most B, the fast polynomial-tree
arithmetic costs `soft-O((d+Q)B)` bit operations. In addition, modular exponent
setup costs `O(kB)` modular multiplications, or `soft-O(kB^2)` bits with fast
integer multiplication. Charge all GCDs, sorting, and up to Q exact physical
line recoveries, each polynomial in B. The safe combined statement is

    (d+Q+k) poly(B) bit operations.                         (19)

Here B includes the bit lengths of N, m, a, b, L, U, and the half-sum/line
constants. Signs can be enumerated by product-tree or Gray-code updates after
setup. The generated tables and an explicit replayable exclusion record have
O((d+Q)B) size up to logarithmic bookkeeping factors. Verification must rebuild
or independently check the coverage and separation. A tiny final GCD does not
make acquisition or verification free.

The separate [reference kernel](checks/factoring_orbit_kernel.py) uses the
reciprocal-scaled equivalent lists `A=alpha^(z_A)` and
`y=alpha^(aN+b-z_B-Mu)`. It builds the remaining-query polynomial and evaluates
it at separated left points. Its final full-GCD localization scans O(Q) query
values instead of the proof-level O(d) left-tree descent above; both are
within O(d+Q). It derives the raw window directly from a physical interval
`[low,high]`: with `W=sum |c_ell|`, use
`ceil((low-W)/M)<=u<=floor((high+W)/M)`. Whole-N matches outside that physical
window can be discharged as padding. The API also accepts pairwise-coprime
odd component moduli without claiming they are prime: then its coverage is
only the explicit signed CRT subset, not necessarily the full square-root
orbit (2). These differences do not enlarge the proved exclusion scope.

For `H'<=h`, choose a power of two d between `sqrt(hH')` and twice that value.
Then

    d+H'h/d <= 3 sqrt(hH').                                 (20)

For `H'>h`, use d=h, e=1, at cost `h+H'`. Thus (18) is a constructive partial
improvement, not the requested shared bound. It uses established tools.

## 6. The scalar resultant is a positive baseline

For the two half polynomials in (16), define

    Q_B(Y)=product_(B_i in B)(Y-B_i),
    F(Z)=product_(A_i in A,B_j in B)(Z-A_i B_j).

The exact identity is

    F(z)=Res_Y(P_A(Y), Y^e Q_B(z/Y)).                        (21)

The second argument is a polynomial, so no inversion of Y is being assumed.
For one z, a balanced split permits quasi-linear-in-sqrt(h) field arithmetic
through a scalar resultant. More directly, build P_A and evaluate it at the
sqrt(h) points z/B_j, obtaining the same product up to a known unit. This
second argument also works with the monic composite-ring machinery above.
The O(k) carry enlargement keeps the H=1 case within soft-O(sqrt(h)).

Therefore degree h is **not** an evaluation lower bound. Evaluating this
particular degree-h product at one point is already possible without writing
its h+1 coefficients. The missing result is sharing this work over many
geometric points and many orbit blocks.

## 7. Why the attempted sharing mechanisms do not yet meet the target

The desired global contract has R prepared orbit/interval blocks and one
common baby progression of length H. Its proposed cost is

    soft-O(H + R sqrt(h)),                                  (22)

plus all preparation, verification, separation, localization, and fallback.
This bound is a research target, not a consequence of (21).

* Independent balanced scalar resultants at H points cost roughly
  `R H sqrt(h)`. The unbalanced construction reduces this to (18), but does
  not remove the right-half-by-index query count.
* Constructing every F coefficient and then geometrically evaluating the
  product over all blocks gives the established `soft-O(Rh+H)` strategy.
  Geometric evaluation does not include coefficient construction for free.
* Computing (21) in the quotient algebra defined by the H baby points makes
  each coefficient an H-coordinate object. A direct lift of a fast scalar
  resultant therefore retains a multiplicative H cost. A specialized faster
  quotient computation would be a new obligation, not an already supplied
  algorithm. Failed inversions in that algebra also require localization.
* Global sign reversal gives `T_epsilon T_(-epsilon)=C^2` for balanced or raw
  centers. Pairing the roots rewrites F as

      F(Z)=Z^(h/2) G(Z+C^2/Z),  deg(G)=h/2.                 (23)

  It saves a factor of two in this representation. It does not derive a
  square-root-sized representation or evaluation algorithm. With canonical
  centers in `[0,M)`, the reciprocal constant changes to `C^2 beta^(-1)`
  when no center is zero; the convention must be explicit.
* For formal alpha over Q, every coefficient of F is a nonzero Laurent
  polynomial: each elementary symmetric coefficient is a same-sign sum of
  monomials. In `F(beta^t)=sum_(i=0)^h f_i beta^(it)`, the h+1 bases are
  distinct. Vandermonde independence implies minimal constant-coefficient
  recurrence order h+1. This rules out the proposed small constant-coefficient
  recurrence for the formal family. It does not rule out low-order
  variable-coefficient recurrences or other algorithms. Finite-ring special
  cases can have shorter recurrences and need their own coverage analysis.

The half-products also have structure that must not be erased in a claimed
lower bound. If `g_ell=alpha^(-c_ell)`, then

    g_ell^(ell^2)=beta^(-c_ell ell^2/M).                     (24)

The exponent is integral because c_ell is a multiple of M/ell^2. We did not
find an algorithm using (24) that achieves (22) without expanding a large
quotient or the query product. This is a limitation of the attempted
constructions, not a lower bound for all structured algorithms.

## 8. Full-cost gate and decision

For R blocks, running (18) separately costs

    sum_j soft-O(d_j+H'_j h/d_j),                           (25)

in addition to obtaining the blocks. Shared beta powers do not remove their
scaled query points. The ordinary complete union costs roughly `H+Rh` when
all blocks have the same H, before preparation. Retain that incumbent when
comparing a new construction.

The nontrivial two-list saving is in the regime `H'<=h`. For polynomially
bounded m, however,

    h=2^omega(m)=N^o(1).                                    (26)

An elementary justification is that the product of k distinct odd primes is
at least `(k+2)!/2`; hence `k=O(log m/log log m)`. In the usual one-fifth
parameter balance, H is a positive power of N while h is subpolynomial.
The saving regime is then inactive. Increasing m or narrowing intervals to
force H small changes the number of orbits/blocks, lattice acquisition, and
coverage. Those costs must be recalculated, including empty or singleton
blocks and ceiling terms; there is no free repartition.

This phase therefore establishes no better complete factoring bound and no
practical advantage. Its constructive kernel and controls are worth retaining
as an exact reference. The intended shared bound remains unproved, and the
known partial construction does not justify another complete-factorer timing
cycle in its present parameter regime. Advance to the next structural
direction rather than claiming that reciprocal pairing, a compact symbolic
resultant, or a sparse final GCD has solved the missing work.

## 9. Closest opened primary sources

* [Stănică, *Improved deterministic integer factorization by quadratic-image
  sieving*, Lemmas 3.1--3.3](https://arxiv.org/html/2611.06580v1): the
  residue-known lattice and the modulo-m^2 linear-form congruence are explicit
  prior ingredients, themselves attributed there to Harvey--Hittmeir. We use
  the displayed local identities, not an independent validation of that
  preprint's global complexity theorem.
* [Hittmeir, *Integer Factorization as Subset-Sum Problem*, Sections 5--6,
  especially Algorithm 6.1 and Proposition 6.2](https://arxiv.org/html/2205.10074v2):
  CRT decomposition, two-list joining, carry intervals, and output-sensitive
  accounting for modular-hyperbola constraints are close prior work. A sign
  or subset-sum reformulation is not by itself a new factoring algorithm.
* [Harvey, *An exponent one-fifth algorithm for deterministic integer
  factorisation*, Section 2](https://arxiv.org/pdf/2010.05450): fast product
  trees, multipoint evaluation, and factor recovery are the relevant existing
  arithmetic tools. Their application here does not establish priority.
* [Moroz and Schost, *A fast algorithm for computing the truncated resultant*,
  introduction and main result](https://cs.uwaterloo.ca/~eschost/publications/resultant_series_final.pdf):
  scalar resultants admit fast evaluation, while the cited truncated
  bivariate algorithm charges both truncation length and polynomial degree.
  This supports the distinction between a compact resultant formula and its
  fully charged computation, not an impossibility assertion.
* [Bostan and Yurkevich, *Fast Computation of the N-th Term of a q-Holonomic
  Sequence and Applications*, Section 3.4](https://arxiv.org/pdf/2012.08656):
  recurrence-based acceleration has explicit order and coefficient-degree
  costs. Merely naming a sequence q-holonomic does not supply the missing
  bound when those parameters grow with the sign orbit.
