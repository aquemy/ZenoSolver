# Curvature restrictions for exact curve certificates

Status: informal proofs, independently reviewed. The statements below concern
one certificate format and an explicitly defined cost estimate. They supply no
factoring algorithm lower bound or novelty claim. Exact rational controls are
separate from the proofs.

## 1. Domain and range contract

Let N and M be positive integers, and let r,y0,lambda be integers. On a
nonempty finite set U of distinct integer coordinates, suppose x(u)=r+M u is
positive and define

    v(u)=[N/x(u)-y0-M lambda u]/M²,
    h(u)=[a+b u+c u²+d v(u)]/M.                              (1)

The coefficients a,b,c,d are integers. The algebra below holds without the
coefficient congruences, so it also holds for every admissible certificate in
[the exact-curve format](factoring-hyperbola-closure.md). Let

    L=min_{u in U} h(u),       H=max_{u in U} h(u),
    R=H-L,                    K=#([L,H] intersect Z).        (2)

This contract ranges over **every coordinate in U**. The implemented interval
format takes U={lo,...,hi}. A smaller domain must still cover every candidate
assigned to the certificate; a proof that other candidates can be excluded is
a separate requirement. Section 3 allows arbitrary finite domains, provided
their physical images cover the required candidate set.

A closed real interval of width at least K+1 contains at least K+1 integers.
Consequently (2) always gives

    R<K+1.                                                   (3)

The inequality is strict even when endpoints are integers and remains valid
when K=0. The charged level count includes **every integer between the minimum
and maximum**, even when h takes none of those integer values on U. Counting
only occupied integer values defines a different certificate model outside
this proof. A certificate listing more than these K levels also satisfies (3)
with its larger level count.

## 2. Four points restrict every nonlinear coefficient vector

**Theorem 1.** Suppose four integer coordinates

    u_j=m+j V,       j=0,1,2,3,       V>=1

belong to U. Put x_j=r+M u_j and Xbar=(x_0+x_3)/2. Then

    R >= 3|c| V³/(2 Xbar).                                  (4)

In particular, a certificate with at most K levels must satisfy

    3|c| V³ < 2(K+1) Xbar.                                  (5)

**Proof.** Multiplying (1) by x(u) gives

    x(u)h(u) = x(u)(a+b u+c u²)/M
               +dN/M³-d x(u)(y0+M lambda u)/M³.

This is a cubic polynomial with leading coefficient c. Its third finite
difference on the four points is therefore

    -x_0 h(u_0)+3x_1 h(u_1)-3x_2 h(u_2)+x_3 h(u_3)
       =6c V³.                                              (6)

The positive weights in (6) have sum 3x_1+x_3=4Xbar. The absolute values of the
negative weights have sum x_0+3x_2=4Xbar. Each h(u_j) lies in [L,H], so the
absolute value of the left side is at most 4Xbar(H-L). This proves (4).
Equation (3) then proves (5).

The constant in (4) is attained. Take N=945, M=2, r=y0=lambda=1 and
(a,b,c,d)=(476,-188,24,-4). At u=1,2,3,4 the physical x values are 3,5,7,9,
v is 78,46,32,24, and h is 0,6,0,6. Therefore R=6 and
3|c|V³/(2Xbar)=3*24/(2*6)=6. All coefficients are even, so the M=2
coefficient congruences hold. These four physical x are proper divisors of N
below sqrt(N).

No bound on d was used. Increasing d cannot defeat this range restriction.
When c is a nonzero integer and U is the interval {lo,...,hi}, |c|>=1 supplies
an exact screening rule:

    V=floor((hi-lo)/3),       m=lo,
    3 V³ >= (K+1)(x_0+x_3)                                  (7)

rules out every c!=0 certificate with at most K levels, provided V>=1.
The rule uses a constant number of integer operations. It leaves c=0
certificates available and does not establish whether any admissible
certificate exists below the threshold.

For an integer interval U={lo,...,hi}, fixed M and a balanced band
x=Theta(sqrt(N)), a fixed level cap forces hi-lo=O_K(N^(1/6)) for every c!=0
certificate. The extra constant in converting coordinate width to physical
width is M. If M varies, that factor must be
retained.

## 3. Covering many physical candidates limits the batching estimate

The aggregate bound does not require interval domains. The following finite
set argument is the reason.

**Finite-domain range bound.** Let U contain n distinct integer coordinates,
with 0<x(u)<=Xmax throughout U. More generally, consider

    h(u)=[a+sum_{j=1}^q b_j u^j+d v(u)]/M,
    q>=2,       b_q an integer different from zero,
    k=q+1,      V=floor((n-1)/k).

When n>=k+1, the range width over U satisfies

    R >= k! |b_q| V^k/(2^(k-1) Xmax).                       (FD)

**Proof.** Sort U in increasing order and choose the entries of zero-based
ranks 0,V,2V,...,kV, denoting them u_0,...,u_k. Distinct integer coordinates
satisfy

    |u_j-u_l| >= |j-l| V.

The polynomial x(u)h(u) has degree k and leading coefficient b_q. Its leading
coefficient from Lagrange interpolation is

    b_q=sum_j w_j h(u_j),
    w_j=x(u_j)/prod_{l!=j}(u_j-u_l).

The weights have sign (-1)^(k-j), since every x(u_j) is positive. Their sum is
zero: it is the k-th divided difference of the affine polynomial x(u), with
k>=3. Also

    |w_j| <= Xmax/[V^k j!(k-j)!].

The total positive weight and the absolute total negative weight are equal.
Each is at most

    A=2^(k-1) Xmax/(k! V^k),

by the even/odd binomial coefficient sums. Since every h(u_j) lies between
the minimum and maximum on U, |sum_j w_j h(u_j)|<=A R. Rearranging proves (FD).
The proof does not require U to be explicitly enumerated by an algorithm; it
also applies to compact representations of finite domains. Integer spacing
and positive x are essential assumptions.

Now fix a balanced physical band [a0 sqrt(N),b0 sqrt(N)] with constants
0<a0<b0. Let C be a nonempty set of T>=1 distinct required candidate integers
in that band. For example, C may contain every odd integer in the band when
factoring odd N. Cover C by certificates of form (1), each with an integer
c_i!=0 and an arbitrary finite integer-coordinate domain U_i. These domains
may be disconnected, their images may overlap, and each certificate may have
its own positive integer modulus M_i and residue r_i.

Restrict each U_i to physical coordinates in the band and discard empty sets.
There are P remaining certificates. Let n_i be the cardinality of the retained
U_i. Its physical map u -> r_i+M_i u is injective. Because the union of these
images covers C,

    sum_i n_i >= T.                                         (8)

Let K_i be the level count in the certificate on its original domain, and set

    S=sum_i K_i,       F=P+sqrt(S),       Xmax=b0 sqrt(N).     (9)

The original range contains the restricted range, so K_i+1>R_i for the
restricted range width R_i. F is the declared batching estimate: a
per-certificate term plus a square-root term in the total number of levels.
The following theorem bounds this estimate, without asserting that every
factoring algorithm must pay it.

**Theorem 2.** With these definitions,

    S+P > (max(T-3P,0))³/(18 Xmax P²),                       (10)

and

    F >= min(T/6, [T³/(288 Xmax)]^(1/4)).                    (11)

For a fixed balanced band with T=Theta(sqrt(N)) required candidates and
sufficiently large N, equation (11) implies

    F=Omega(N^(1/4)).                                      (12)

**Proof.** For each retained domain with n_i>=4, put

    V_i=floor((n_i-1)/3).

Since V_i>=(n_i-3)/3, the finite-domain bound (FD) with q=2 gives

    R_i >= (n_i-3)³/(18 Xmax).

Set t_i=max(n_i-3,0). For smaller domains the bound R_i>=0 still applies.
Every certificate satisfies K_i+1>t_i³/(18Xmax). Equation (8) gives

    sum_i t_i >= max(T-3P,0).

Convexity of t³ on nonnegative reals gives

    sum_i t_i³ >= (sum_i t_i)³/P².

Summing the strict level inequalities proves (10). If P<=T/6, then T-3P>=T/2,
so

    (S+P)P² > T³/(144 Xmax).

Because P>=1 and F=P+sqrt(S), we have F>=1 and

    (S+P)P²=P²S+P³ <= F⁴+F³ <= 2F⁴.

This proves the second expression in the minimum in (11). If P>T/6, then
F>T/6 instead. Finally, T=Theta(sqrt(N)) and Xmax=Theta(sqrt(N)) give (12).

The P term in S+P accounts for small and zero-level domains. Omitting it would
make the argument fail on singleton covers. Disconnected supports, overlap
and different moduli do not evade the count: their combined physical images
still have to cover T distinct required candidates. Certificates with empty
restricted domains can only add to the original batching estimate, so
discarding them is harmless.

**Quantitative candidate requirement.** If T=N^(tau+o(1)), with
0<=tau<=1/2, and Xmax=Theta(sqrt(N)), equation (11) gives

    F >= N^[min(tau,(3tau-1/2)/4)-o(1)].

For 1/6<tau<=1/2, the second exponent is positive and smaller. Below that
range the formula supplies no positive exponent beyond the trivial F>=1.
Equivalently, (10) and P²(S+P)<=2F⁴ imply the useful finite bound

    T < 3P+[18 Xmax P²(S+P)]^(1/3)
      <= 3F+(36 Xmax F⁴)^(1/3).

Thus making F<=N^(1/5+o(1)) possible requires

    T <= N^(13/30+o(1)).

If F<=N^(gamma+o(1)) for a fixed 0<=gamma<1/5, the candidate exponent must be
at most (1/2+4gamma)/3. In particular, a fixed improvement gamma=1/5-delta,
with 0<delta<=1/5, requires

    tau <= 13/30-4delta/3 < 13/30.

At tau=13/30 the bound rules out a fixed power improvement; matching exponent
1/5 remains unresolved. Any candidate set of size sqrt(N)/polylog(N) still
forces F>=N^(1/4-o(1)). These are necessary conditions only. They provide
neither a way to obtain the smaller set nor a bound on the work needed to
construct and verify exclusions.

This conclusion applies when **every** covering certificate uses a nonzero
quadratic coefficient. Mixed covers containing c=0, independently established
exclusions that reduce the required set C, and arithmetic sharing whose cost
is smaller than the specified estimate remain outside its scope. Merely
fragmenting a domain, increasing its modulus or keeping a constant-density
subset does not remove the bound. Restricting to true divisor support would
lower T, but a valid method would still have to establish its coverage without
assuming the factorization sought.

The earlier N^(2/9) sufficient bound in
[the global-batching analysis](factoring-global-batching.md) allows its lattice
reduction routine to return c=0. Therefore it is consistent with (12). That
upper bound cannot establish a gain from genuinely quadratic certificates
alone. The viable directions left by this theorem include useful mixed
covers, cheap verified exclusions reducing C, or arithmetic sharing beyond
(9).

## 4. Three points locate the necessary coefficient ratio

The next result is more specific about the coefficients on panels small enough
to pass Theorem 1. Set M=2 and choose three integer coordinates m-V,m,m+V in U,
where V>=1. Let

    X=r+2m > 2V,       beta=N/[X(X²-4V²)].                   (13)

**Proposition 3.** Every coefficient vector in (1) satisfies

    h(m-V)-2h(m)+h(m+V)=V²(c+d beta).                        (14)

A certificate with at most K levels must therefore satisfy

    |c+d beta| < epsilon,       epsilon=2(K+1)/V².          (15)

If c!=0 and epsilon<|c|, then c and d have opposite signs and

    (|c|-epsilon)/beta < |d| < (|c|+epsilon)/beta.           (16)

**Proof.** The constant and linear terms in h cancel. Its quadratic term is
c u²/2, whose second difference is cV². Its reciprocal term is dN/(8x), and

    1/(X-2V)+1/(X+2V)-2/X = 8V²/[X(X²-4V²)].

This proves (14). Three values in an interval of width R have second
difference of absolute value at most 2R. Combining this fact with (3) proves
(15). Because beta>0, (15) forces d beta to have the opposite sign from c
when epsilon<|c|, and the two triangle inequalities give (16).

For integer c!=0 and V²>=4(K+1), equation (16) gives

    |d| > 1/(2 beta).                                      (17)

If X=Theta(sqrt(N)) and 2V<=eta X for a fixed eta<1, then
beta=Theta(N^(-1/2)), so (17) requires |d|=Omega(sqrt(N)). A magnitude on the
order of sqrt(N) requires only O(log N) bits. This is a coefficient-magnitude
requirement, not a bit-complexity lower bound. It also gives no sufficiency theorem: the linear
residual and the rest of the curve range still have to be controlled.

For completeness, differentiation gives h''(u)=c+dN/x(u)³. Let
x_min=min_{u in U} x(u). If |d|<=D, c is a nonzero integer, and x_min³>2DN, then h'' has constant sign and absolute
value greater than 1/2. The three equally spaced samples have second
difference of magnitude greater than V²/2 and hence R>V²/4. At cap K=52,
V>=15 is already impossible. This corollary needs a bound on d; Theorem 1 does
not.

The c=0 case has no nonzero-quadratic conclusion. The d=0 case cannot satisfy
(15) when epsilon<=|c|. Signed coefficients and K=0 need no separate analytic
argument.

## 5. Fixed higher degree has the same finite-difference obstruction

The four-point proof extends to

    h(u)=[a+sum_{j=1}^q b_j u^j+d v(u)]/M,
    q>=2,       b_q an integer different from zero.

Then x(u)h(u) has degree q+1 and leading coefficient b_q. On q+2 equally
spaced integer coordinates m,m+V,...,m+(q+1)V, let Xbar be the mean of the
first and last physical x. Its (q+1)-st finite difference gives

    R >= (q+1)! |b_q| V^(q+1)/(2^q Xbar).                  (18)

Indeed, the signed binomial weights applied to x h have total positive and
negative mass 2^q Xbar. The signed sum annihilates the linear function x.
Their weighted polynomial difference is
(q+1)! b_q V^(q+1). The same range argument proves (18).

For an integer interval domain, fixed q,M,K and balanced x, a fixed-cap
certificate with nonzero highest coefficient therefore has coordinate width
O_{q,K}(N^(1/(2(q+1)))). For arbitrary finite domains, bound (FD) supplies the
corresponding cardinality restriction using Xmax. Both statements concern a
specified polynomial degree; they do not exclude a generator that returns a
polynomial of lower degree. The restriction q>=2 is essential: for q=1,
the shear term involving d v also contributes to the quadratic coefficient
of x h.

The covering argument extends to arbitrary finite domains as well. For a
cover using exact degree q>=2 in every certificate, put t_i=max(n_i-q-1,0).
The finite-domain bound (FD) with V_i=floor((n_i-1)/(q+1)) gives

    S+P > A_q [max(T-(q+1)P,0)]^(q+1)/(Xmax P^q),
    A_q=(q+1)!/[2^q (q+1)^(q+1)].

Splitting at P=T/[2(q+1)] as above and using
P^q S+P^(q+1)<=2F^(q+2), with F=P+sqrt(S), proves for fixed q and
T=Theta(sqrt(N)) that

    F=Omega_q(N^[q/(2(q+2))]).                              (19)

The exponents are 1/4 for q=2 and 3/10 for q=3. This applies to covers of one
specified exact degree. A method that is free to choose a lower degree does
not satisfy that premise.
