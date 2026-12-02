# Exact bounded arithmetic relation search

## Status and scope

This note gives informal proofs for an arithmetic relation collector and explicit
counterexamples to the proposed scalar dominance rule. It does not establish a
new factoring complexity bound, an MZT transfer theorem, or a speedup over existing
relation collectors. Experimental results belong in a separate results note.

The useful change from factor-region exclusion is to collect exact relations

\[
U-NV=R
\]

whose residuals are smooth. The relation mechanism is established. The research
question is whether completion-preserving search or compression can collect
useful, distinct relations more cheaply than equally informed arithmetic methods.

## 1. Problem and normalization

Let \(N>1\). Let \(\mathcal A=\{p_1,\ldots,p_m\}\) be distinct active primes,
let \(E\geq0\) be an integer exponent bound, and choose a reserved prime-power
factorization

\[
Q=\prod_{q\in\mathcal Q}q^{a_q},\qquad a_q>0.
\]

The active and reserved prime sets are disjoint. Require
\(\gcd(N,Q\prod_{p\in\mathcal A}p)=1\); a nontrivial gcd discovered during
preprocessing is already a factor, outside the relation search considered here.
For \(e\in\{-E,\ldots,E\}^m\), define

\[
U(e)=\prod_i p_i^{\max(e_i,0)},\qquad
V(e)=\prod_i p_i^{\max(-e_i,0)}.
\]

Then \(\gcd(U,V)=1\). Unique prime factorization makes the map
\(e\mapsto(U,V)\) injective. Fix an integer \(K\geq0\). The bounded query is

\[
Q\mid R=U-NV,\qquad 0<|R|\leq KQ. \tag{1}
\]

For \(K=0\), the query has no candidates. A candidate satisfying (1) is a **bounded relation candidate**, not necessarily
a smooth relation. Let \(\mathcal F\) be the declared smoothness factor base,
containing the active and reserved primes. Smoothness requires an exact check
that \(|R|\) factors completely over \(\mathcal F\). Since \(Q\) is already
factored, checking the remaining integer \(|R|/Q\) suffices. A smaller remaining
cofactor need not be smooth when a larger one is smooth.

The reservation of primes is necessary, rather than cosmetic. If a prime
\(q\mid Q\) divided \(U\), then \(U\equiv NV\pmod q\), together with
\(\gcd(N,q)=1\), would imply \(q\mid V\), contradicting normalization.
The same argument interchanging \(U,V\) shows that every normalized candidate
has \(\gcd(UV,Q)=1\). Thus an exponent of a reserved prime in \(U/V\) must be
zero; common factors cannot create useful forced divisibility.

No finite choice of \(\mathcal A,E,Q,K\) is asserted to contain enough useful
relations to factor \(N\). Completeness below is solely for the bounded query (1).

## 2. Why scalar dominance fails

A partial state is a normalized pair \((u,v)\) from already assigned primes.
A common suffix uses disjoint primes and contributes a pair \((c,d)\), producing
\(U=uc,V=vd\) and residual

\[
R_{u,v}(c,d)=cu-Ndv.
\]

Comparing only the current residual, product size, modular state, and prefix
parity does not safely preserve smooth completions.

### 2.1 A smaller residual can discard the only smooth completion

Take \(N=143\), \(Q=5\), active primes \(2,3,7\), and smoothness base
\(\mathcal F=\{2,3,5,7\}\). After assigning the primes \(2,3\), consider

\[
A=(u,v)=(1,4),\qquad B=(u,v)=(1,9).
\]

Both pairs are normalized. They have the same exact modular pair
\((u\bmod5,v\bmod5)=(1,4)\), hence also the same modular ratio. Their signed
prefix exponent vectors \((-2,0)\) and \((0,-2)\) have the same parity.
Nevertheless all the following scalar comparisons favor \(A\):

- Product size: \(uv=4<9\).
- Current residual magnitude: \(571<1286\).
- Multiplicative distance to the target: \(u/v=1/4\) is closer to \(143\)
  than \(1/9\), equivalently its absolute logarithmic error is smaller.

Apply the common suffix \((c,d)=(7,1)\). Then

\[
R_A=7-143\cdot4=-565=-5\cdot113,
\]
\[
R_B=7-143\cdot9=-1280=-2^8\cdot5.
\]

Both satisfy (1) with \(K=256\), and the remaining cofactor for \(A\) is even
smaller: \(113<256\). But only \(B\)'s residual is smooth over \(\mathcal F\).
Pruning \(B\) by these scores loses a smooth relation for this suffix.

This failure does not require a sign crossing. For every real suffix ratio
\(r=c/d\) with \(0<r\leq572\),

\[
|r-572|\leq|r-1287|.
\]

Thus \(A\) is uniformly better in residual magnitude throughout that whole
ratio interval. Even this stronger local comparison does not preserve smoothness.

### 2.2 Retaining a smooth relation need not preserve its useful parity

Take \(N=209\), \(Q=5\), and the same active and smoothness bases. Consider

\[
A=(1,1),\qquad B=(81,16).
\]

Both have modular pair \((1,1)\) modulo 5 and even prefix exponents. State
\(A\) has lower product size \(1<1296\) and lower current residual magnitude
\(208<3263\). Apply the common suffix \((c,d)=(49,1)\):

\[
R_A=49-209=-160=-2^5\cdot5,
\]
\[
R_B=81\cdot49-209\cdot16=625=5^4.
\]

Both residuals are smooth and satisfy (1) with \(K=125\). The remaining
cofactor of \(A\) is smaller, \(32<125\). But \(B\) immediately gives

\[
63^2\equiv25^2\pmod{209},\qquad
\gcd(63-25,209)=19,
\]

whereas \(A\)'s relation has nonzero exponent parity. In the coordinate order
\((-1,2,3,5,7)\), the parity of \(UR\) is \((1,1,0,1,0)\) for \(A\) and zero
for \(B\). The same prefix parity therefore does not imply the same completed
relation parity. This example refutes preservation of that immediate factor
witness; it does not claim that \(A\) could never help a larger collection.

### 2.3 Even identical completed parity can hide different factor yield

Take \(N=15\), \(Q=16\), active primes \((7,11,19)\), exponent bound
\(E=2\), cofactor bound \(K=16\), and smoothness base
\(\mathcal F=\{2,7,11,19\}\). Two completed normalized relations are

\[
A:\quad 121-15\cdot7=16,\qquad e_A=(-1,2,0),
\]
\[
B:\quad 361-15\cdot7=256,\qquad e_B=(-1,0,2).
\]

Both satisfy (1), have the same modular pair \((U\bmod16,V\bmod16)=(9,7)\),
the same signed-exponent parity, and exponent \(\ell_1\) cost three. Both
completed relation signatures are zero: \(U\) and \(R\) are individually
squares in each case. State \(A\) nevertheless has the smaller residual and
remaining cofactor, \(16<256\) and \(1<16\). Retaining only \(A\) gives

\[
11^2\equiv4^2\pmod{15},\qquad
\gcd(11-4,15)=1,\quad\gcd(11+4,15)=15,
\]

which is trivial. State \(B\) instead gives

\[
19^2\equiv16^2\pmod{15},\qquad
\gcd(19-16,15)=3,\quad\gcd(19+16,15)=5.
\]

Thus even a smooth representative with the same **completed** parity cannot
replace another relation solely because its residual is smaller. Modular square
root values, not just the parity vector, determine whether the final gcd is
nontrivial.

This does not invalidate standard incremental linear algebra over
\(\mathbb F_2\). An independent row can enter a parity basis. A dependent row
must first be reduced with its provenance and its resulting modular square
witness processed; treating it as a redundant row before that step loses exactly
the information illustrated here. Discarding a row from the linear basis is a
different operation from discarding its arithmetic dependency without processing
it.

### 2.4 Universal residual dominance is trivial after normalization

**Proposition.** Fix \(N>0\) and positive real pairs
\(A=(u_A,v_A)\), \(B=(u_B,v_B)\). Then

\[
|cu_A-Ndv_A|\leq|cu_B-Ndv_B|\quad\text{for every }c,d>0 \tag{2}
\]

holds if and only if \(A=\lambda B\) for some \(0<\lambda\leq1\).
Consequently, for normalized positive integer pairs, (2) holds only when
\(A=B\).

*Proof.* Set \(c/d=Nv_B/u_B\). The right side of (2) is zero, so
\(u_Av_B=u_Bv_A\). Positivity gives \(A=\lambda B\). For any ratio other
than the common zero, (2) becomes \(\lambda\leq1\), and this condition is
also sufficient. For coprime positive integer pairs, equality of the reduced
fractions \(u_A/v_A=u_B/v_B\) forces the numerator and denominator to agree.
When N is also an integer, for integer pairs it is enough to quantify over positive integer suffix pairs:
the zero can be tested using \(c=Nv_B,d=u_B\). QED.

The proposition quantifies over every positive suffix ratio. Actual bounded
prime-exponent suffix sets are finite and may permit more comparisons; it is not
an impossibility result for all state compression. It also implies that retaining
one state per **exact** normalized ratio performs no compression at all.

On a restricted real ratio interval, the magnitude comparison can be checked at
the interval endpoints and the two possible zeroes \(Nv_A/u_A,Nv_B/u_B\)
that fall inside it: the difference of absolute affine functions is linear
between those points. Such a check can preserve the existence of a candidate
below a magnitude threshold. Sections 2.1--2.3 show why it still does not
preserve arbitrary smooth relations, their parity, or factor yield.

## 3. An exact denominator-group range join

Split the active primes into disjoint left and right sets. Enumerate their signed
exponent assignments into half-lists

\[
\mathcal L=\{(u,v)\},\qquad \mathcal R=\{(c,d)\}.
\]

Every full exponent assignment has exactly one pair of half-list entries.
Disjoint prime supports ensure \(\gcd(uc,vd)=1\). Store exponent witnesses or
an equivalent reconstruction index; preserve every resulting relation, rather
than one scalar representative of a modular bucket.

Group the right list by its modular ratio \(s=cd^{-1}\bmod Q\) and exact
denominator \(d\). Sort each group's numerators \(c\). For a left entry
\((u,v)\), all quantities \(u,v,d\) are units modulo \(Q\). Thus the
congruence in (1) is equivalent to

\[
c\equiv Nvd\,u^{-1}\pmod Q. \tag{3}
\]

Equivalently, the right modular ratio must equal \(Nv u^{-1}\bmod Q\),
independently of its denominator. Only groups with that ratio are visited.
A numerator-residue index per denominator gives the equivalent formulation (3).
Put \(H=KQ\). Since \(u>0\), the size
condition is equivalent to the exact integer interval

\[
\left\lceil\frac{Nvd-H}{u}\right\rceil
\leq c\leq
\left\lfloor\frac{Nvd+H}{u}\right\rfloor. \tag{4}
\]

Intersect this with \(c>0\). Binary-search both endpoints in the sorted bucket,
report the entries between them, and reject any entry with residual zero.
Negative lower numerators require mathematical ceiling division, not truncation
toward zero. If the empty reserved set \(Q=1\) is supported, use its unique
residue bucket directly; no modular inverse is needed in that special case.

**Theorem (bounded completeness).** The join reports exactly the full signed
exponent assignments satisfying (1), with no loss of relation parity or diversity
from state pruning.

*Proof.* A reported pair is a valid pair of half assignments. Equation (3) gives
\(Q\mid uc-Nvd\), equation (4) gives \(|uc-Nvd|\leq H\), and the explicit
zero test supplies strict positivity. Conversely, every full assignment splits
uniquely into a left and a right entry. Its right denominator is visited, its
numerator belongs to the selected bucket by divisibility, and it lies in the
reported interval by its residual bound. Therefore it is reported. The argument
uses no smoothness assumption. Subsequent exact smoothness filtering preserves
exactly the smooth relations among these reported candidates. QED.

This is a direct arithmetic meet-in-the-middle range join. It is a matched
baseline and a safe prototype, not an MZT-derived dominance result. It may avoid
many pair checks when the residual interval is narrow, while retaining all
candidates in that interval. Search work and output size must both be charged.

## 4. Safe exclusion of whole blocks

For fixed denominators \(v,d\), suppose a block has positive numerator ranges
\(u\in[u_-,u_+]\) and \(c\in[c_-,c_+]\). Every residual in that block lies in

\[
[u_-c_- - Nvd,\; u_+c_+ - Nvd]. \tag{5}
\]

If (5) does not intersect \([-H,H]\), discard the entire block. This follows
from monotonicity of multiplication on positive numbers. Modular incompatibility
may independently discard a block. These are necessary-condition exclusions;
an intersecting block is not asserted to contain a candidate.

For a fixed prefix \((u,v)\), another valid bound uses a suffix ratio enclosure
\(r=c/d\in[\ell,h]\), with \(d\geq d_{\min}>0\):

\[
|cu-Ndv|=d|ru-Nv|
\geq d_{\min}\operatorname{dist}(Nv,[u\ell,uh]). \tag{6}
\]

If the right side exceeds \(H\), no suffix in the block qualifies. Rational
endpoints can be compared by cross multiplication. Bounds (5) and (6) reject
sets that cannot contain any bounded candidate; they never substitute one
relation for another. Their computational usefulness requires measurement.

## 5. Exact cost and limits

Let \(A=|\mathcal L|\), \(B=|\mathcal R|\), let \(D_L,D_R\) be the numbers
of distinct half-list denominators, and let \(Z\) be the number of reported
bounded candidates. The join with the right list indexed has cost

\[
O\bigl((A+B)\log(A+B)+A D_R\log(B+1)+Z\bigr) \tag{7}
\]

integer operations, plus modular-inverse construction and relation processing.
This bound includes sorting, visiting every right denominator for every left
entry, endpoint divisions and bucket searches; it does not charge an entire
bucket when only a short interval is reported. Choosing the better orientation
replaces the query term by

\[
\min\{A D_R\log(B+1),\; B D_L\log(A+1)\}.
\]

One inverse per left numerator can be reused across all right denominators.
The ratio index as implemented also computes an inverse for every right entry,
so the prototype uses \(A+B\) inversions; caching by right denominator could
reduce this to \(A+D_R\). Inverses use the extended Euclidean algorithm. A deterministic
implementation can use sorted grouping rather than assuming constant-time
hashing. A bound for witness copying/reconstruction adds \(O(mZ)\) when every
reported assignment is materialized as an \(m\)-entry exponent vector. The
prototype additionally canonicalizes its output by exponent-vector sorting,
which can cost \(O(mZ\log(Z+1))\) coordinate comparisons. This shared
postprocessing is outside the raw join bound (7) and is included in timings.

For \(h\) active primes in the right half and a uniform bound \(E\),

\[
B=(2E+1)^h,\qquad D_R=(E+1)^h. \tag{8}
\]

The second equality holds because each prime independently has either no
negative exponent or one of the \(E\) negative exponent choices, and prime
factorization gives distinct denominators. Different positive exponent choices
share the same denominator but remain distinct list entries.

For a balanced split with even \(m\) and fixed \(E\geq1\), put
\(T=(2E+1)^m\), the full exponent-box size. Ignoring logarithmic factors and
output cost, the denominator-visit upper bound is

\[
T^{\gamma_E},\qquad
\gamma_E=\frac12+\frac{\log(E+1)}{2\log(2E+1)}. \tag{9}
\]

For example, \(\gamma_1\approx0.8155\). The join is not generically a
square-root-time algorithm in \(T\); denominators are an essential cost.
The exponent approaches one as \(E\) grows. If \(Z\) is large, simply reporting
the candidates can dominate (7).

Let

\[
\beta=O\!\left(1+\log N+\log(KQ+1)+E\sum_{p\in\mathcal A}\log p\right)
\]

bound the bit lengths of the exact integers used. Schoolbook arithmetic gives
a conservative \(O(\beta^2)\) cost per multiplication or division. Inverse
computation adds the extended-Euclidean cost for at most \(A+B\) inputs of
\(O(\log(Q+1))\) bits. Half-list storage is \(O((A+B)\beta)\) bits for arithmetic
pairs and indexes, plus reconstruction data; materialized exponent vectors add
\(O((A+B)m\log(E+2))\) bits, and stored outputs add their own space.

Exact trial division of each remaining cofactor is additional work. A coarse
bound is \(O(Z(|\mathcal F|+\log(K+1)))\) integer remainder/division operations:
there is at most one unsuccessful trial per factor-base prime and at most
\(\log_2 K\) successful divisions per cofactor. Dividing out \(Q\), recording
its known exponents, and reconstructing parity must also be counted. Faster
batch smoothness algorithms are legitimate matched alternatives. The initial
prototype factors the entire residual rather than removing known \(Q\) first;
its successful divisions are therefore bounded by \(\log_2(KQ)\) per
nonempty candidate, and its counters include those extra divisions.

The arithmetic bounds above assume that the prime inputs and reserved
factorization are already validated. The prototype trial-tests primality by
divisors up to each prime's square root, and the independent relation verifier
revalidates the problem. These validation costs are additional; their local
timing cost is included, but they are not represented by the join counters.
For unrestricted prime inputs they cannot be silently treated as polynomial
work in their bit lengths. Caching validated immutable inputs or using a
primality algorithm/certificate would be separate implementation choices.

Neither (7) nor (9) is a general factoring bound in \(N\). Such a bound needs a
rule choosing \(\mathcal A,E,Q,K\), a bound on the number of queries, enough
independent and useful relations, and the cost of parity processing and recovery.
Even a zero-parity dependency may yield only a trivial square congruence.

## 6. Relation parity and checking

For every accepted relation, retain \(U,V,R\), the signed exponent assignment,
and the exact factorization of \(|R|\). Independent checks recompute
\(U-NV=R\), normalization, the exponent bounds, divisibility, residual size and
factorization. Include a sign coordinate for negative \(R\).

The exponent-parity vector of \(UR\) is a convenient relation signature because
\(U\equiv R\pmod N\). For a collection whose signatures sum to zero, the
integer \(\prod UR\) is a positive square \(Y^2\), and

\[
\left(\prod U\right)^2\equiv\prod UR=Y^2\pmod N.
\]

The square root can be reconstructed from the accumulated prime exponents.
Taking gcds of the difference and sum of these square roots with \(N\) may
recover a factor. The nontriviality test is required. Equivalent square-scaled
relations and duplicates must not be counted as independent progress.

### 6.1 A full dependency basis suffices for fixed-collection factor existence

The following standard algebraic observation clarifies what the implemented
parity processing can guarantee. It is not a novelty claim.

**Proposition.** Let \(N>1\) be odd and fix a finite collection of validated
relations with a factor base consisting entirely of units modulo \(N\). Form
the parity matrix with one column per relation, using the sign and exponent
differences between \(U_i\) and \(|R_i|\). If any dependency of this matrix gives a nontrivial factor by the
square-congruence gcd method, then at least one vector in **any basis of its
kernel** gives a nontrivial factor. Thus processing every basis dependency
suffices to decide factor existence by this method for this fixed collection.

*Proof.* Write \(\epsilon_i=\operatorname{sign}(R_i)=(-1)^{s_i}\) and let
\(d_{ij}\) be the exponent of prime \(p_j\) in \(U_i\) minus its exponent in
\(|R_i|\). Since \(U_i\equiv R_i\pmod N\) and the relevant integers are
units,

\[
\prod_j p_j^{d_{ij}}\equiv\epsilon_i\pmod N. \tag{10}
\]

Negative exponents denote inverses modulo \(N\). A binary dependency
\(\alpha\) has even \(\sum_i\alpha_i s_i\) and even
\(\sum_i\alpha_i d_{ij}\) for every \(j\). Consequently

\[
z(\alpha)=\prod_jp_j^{\frac12\sum_i\alpha_i d_{ij}}\pmod N
\]

is defined and satisfies \(z(\alpha)^2=1\). For two dependencies,

\[
z(\alpha\mathbin\oplus\beta)
=z(\alpha)z(\beta)
 \prod_j p_j^{-\sum_{i:\alpha_i=\beta_i=1}d_{ij}}
\equiv z(\alpha)z(\beta)
 \prod_{i:\alpha_i=\beta_i=1}\epsilon_i\pmod N. \tag{11}
\]

The last product is a global sign. Thus \(\alpha\mapsto[z(\alpha)]\) is a
group homomorphism from the binary kernel to the square roots of one modulo
\(N\), quotiented by the subgroup \(\{1,-1\}\).

For odd \(N\), a square root \(z\) yields a nontrivial gcd exactly when
\(z\not\equiv\pm1\pmod N\). Indeed, \(N\mid(z-1)(z+1)\), while the two
factors have no common prime divisor of \(N\), since their difference is two.
If neither residue is zero modulo \(N\), each gcd is a proper nontrivial divisor.
If \(z=1\) or \(z=-1\) modulo \(N\), the two gcds are \(N\) and one.
The prototype's two square roots \(x,y\) are units with \(z=xy^{-1}\), so
\(\gcd(x\pm y,N)=\gcd(z\pm1,N)\).

If every vector in a kernel basis maps to the identity class \(\{1,-1\}\),
then every kernel vector does by (11). Contrapositively, any nontrivial image
forces a nontrivial image among the basis vectors. QED.

Standard incremental elimination provides such a basis without enumerating all
dependencies. Each dependent input signature yields a null vector whose newest relation
coordinate is one. These null vectors are linearly independent, and their number
is the number of relations minus the matrix rank, so they form a kernel basis. This
requires retaining provenance and processing every resulting modular witness;
merely ignoring rows that do not increase the parity rank is unsound.

The guarantee concerns **existence of some nontrivial factor from this fixed
collection**. It does not promise every factor, enumerate every dependency,
produce a complete prime factorization, or prove that the bounded search contains
sufficient relations. Different kernel combinations may produce other factors
after one factor is already available. The claim also requires a full dependency
basis; an implementation that stops early or imposes a dependency-attempt budget
must state that narrower scope. Trivial outcomes and any such budget belong in
the empirical record.

## 7. Prior-art boundary and next proof obligation

Schnorr-style relation collection searches for smooth arithmetic relations and
uses exponent dependencies to recover factors. Vera gives an effective analysis
of this formulation and its lattice variants:

- Antonio Vera, *A note on Integer Factorization Using Lattices* (2010),
  [primary text](https://arxiv.org/html/1003.5461v1).

Prescribing small-prime divisibility while keeping the remaining cofactor small
also has close prior art. Hittmeir's Smooth Subsum Search constructs candidates
for the quadratic-sieve polynomial using CRT-selected roots and collisions of
affine transforms, thereby guaranteeing several small-prime divisors before
smoothness testing. Its search space and polynomial differ from the signed
exponent box here, but the objective itself is established:

- Markus Hittmeir, *Smooth Subsum Search: A heuristic for practical integer
  factorization* (2023), Sections 2 and 3,
  [primary text](https://arxiv.org/html/2301.10529v2).

No performance claim from those papers is adopted as a result of this project.
The present join must be compared with direct residue-aware meet-in-the-middle
search, equally bounded lattice search when applicable, and appropriate existing
relation collectors before claiming practical value. It must not be advertised
as a new algorithm merely because it replaces a complete exponent-box scan.

The remaining structural target is a representation that preserves useful
completed relations or their sufficient parity information while being smaller
than these arithmetic half-lists. Universal scalar dominance cannot supply it;
a restricted arithmetic family, exact completion-equivalence theorem, or a
proved output-sensitive representation is needed.
