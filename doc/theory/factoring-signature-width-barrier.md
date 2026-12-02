# Arithmetic interval barrier for low-degree failure-signature certificates

Status: informal arithmetic theorem. No priority claim, no general factoring
lower bound, and no measured factoring speedup. Primary analytic ingredient: Salié's
quadratic-discriminant/Kloosterman identity and the Weil bound as stated in Keith
Conrad, [*On Weil's Proof of the Bound for Kloosterman Sums*](https://kconrad.math.uconn.edu/articles/kloosterman.pdf), p. 1.

Let N>1, k>=1 and P>=3, and let p_1,...,p_k be distinct odd primes at most P, none dividing N.
Write χ_i for the Legendre symbol modulo p_i, with χ_i(0)=0. All logarithms
are natural. Write
b_i(s)=1 when s²−4N is a nonzero quadratic nonresidue modulo p_i, and zero
otherwise. Let I be any consecutive W≥1 integers, let d≥1 be an integer, and let f be any real polynomial
of total degree at most d in the Boolean variables b_i, normalized by f(0)=1.
Reduction modulo b_i²=b_i does not increase its degree. Define

    q_i=(p_i−χ_i(N))/(2p_i),
    σ_i=sqrt(q_i(1−q_i)),
    φ_i=(b_i−q_i)/σ_i,
    D=Σ_{j=0}^{min(d,k)} binom(k,j),
    Z_d=Σ_{|A|≤d} ∏_{i∈A} q_i/(1−q_i),
    E_d(P)=32^d P^d (1+2d log P).

Then

    Σ_{s∈I} f(b(s))² ≥ max(0, (W−D E_d(P))/Z_d).

In particular, W≥D E_d(P)+Z_d forbids an exclusion certificate with U<1.
The bound is deliberately loose and applies to every N and interval origin;
it does not assume independence of arithmetic signatures.

## Proof

1. Local density. The standard complete sum Σ_s χ_i(s²−4N)=−1, while the
   discriminant has 1+χ_i(N) roots. Thus #bad=(p_i−χ_i(N))/2, as above.
   Consequently q_i∈[1/3,2/3], σ_i≥sqrt(2)/3, and the uniform complete
   p_i-period mean of φ_i is zero with mean square one.

2. Nonzero local Fourier modes. Let e_p(t)=exp(2πit/p). For t≠0 modulo p,

       Σ_s χ(s²−4N)e_p(ts)=Σ_{x≠0}e_p(t(x+N/x)).

   This follows directly by counting the preimages of s=x+N/x: they number
   1+χ(s²−4N), and the constant Fourier contribution vanishes. Changing
   x to tx makes the right side a Kloosterman sum with nonzero parameter
   Nt², so its absolute value is at most 2sqrt(p). Also

       b(s)=(1−χ(s²−4N)−1_{s²=4N})/2.

   The zero-discriminant term has at most two entries. Hence for t≠0,

       |Σ_s φ(s)e_p(ts)| ≤ (sqrt(p)+1)/σ < 4sqrt(p).

   The Fourier mode t=0 is exactly zero.

3. Incomplete mixed moments. For nonempty T, let M_T=∏_{i∈T}p_i and
   h_T(s)=∏_{i∈T}φ_i(s). By CRT, the complete Fourier transform factors
   into local transforms. Every coefficient has absolute value at most
   4^{|T|}sqrt(M_T), and the zero coefficient is zero. Full periods cancel.
   For a remainder interval R<M_T, the geometric-series bound gives

       Σ_{t=1}^{M_T−1}|Σ_{s∈R}e_{M_T}(ts)|
          ≤ M_T H_floor(M_T/2)
          ≤ M_T(1+log M_T).

   Here H_n=Σ_{j=1}^n 1/j is the nth harmonic number. Fourier inversion gives

       |Σ_{s∈I}h_T(s)|
         ≤ 4^{|T|}sqrt(M_T)(1+log M_T).

4. Near-orthogonality. Write φ_A=∏_{i∈A}φ_i, including φ_∅=1. The identity

       φ_i²=1+c_i φ_i,
       c_i=(1−2q_i)/σ_i,
       |c_i|=2/sqrt(p_i²−1)≤1/sqrt(2)

   expands φ_Aφ_B as φ_{A△B}∏_{i∈A∩B}(1+c_iφ_i). Its constant coefficient
   is δ_AB. The sum of absolute values of its coefficients is at most
   (1+1/sqrt(2))^d≤2^d. All nonconstant terms have support at most 2d.
   Applying step 3 shows that every entry of the Gram matrix

       H_AB=Σ_I φ_A(s)φ_B(s),  |A|,|B|≤d,

   differs from Wδ_AB by at most

       2^d 4^{2d} P^d(1+2d log P)=E_d(P).

   The spectral norm of H−WI is at most D E_d(P), for example by the
   maximum absolute row-sum bound for a real symmetric matrix.

5. Evaluation at zero. Expand f=Σ_A a_Aφ_A, and put v_A=φ_A(0).
   Normalization says a·v=1, while ||v||²=Z_d. Cauchy–Schwarz gives
   ||a||²≥1/Z_d. If W≥D E_d(P), then

       Σ_I f²=aᵀHa≥(W−D E_d(P))||a||²≥(W−D E_d(P))/Z_d.

   If W<D E_d(P), nonnegativity proves the stated maximum-with-zero bound.

## A limited cost consequence, not a lower bound for all algorithms

Fix d≥2 and use k=Θ(P/log P) primes in [P/2,P]. Consider a **single-query
dense engine** which computes all moments of
support at most 2d by independently constructing and scanning CRT
meet-in-the-middle lists for every support. All construction belongs to this
query; no previously built lists or counts are supplied for free. Every support
of size 2d needs Ω_d(P^d) generated entries, since each local bad set has
Ω(P) elements and the two-list size sum is at least twice the square root
of their product. There are Θ_d(k^{2d}) such supports. This stipulated engine
therefore uses Ω_d(k^{2d}P^d) list-entry work even
before the Gram solve. This is a lower bound on that explicit loop structure,
not on the mathematical problem of determining the moments.

An exclusion is possible only if W=O_d(k^d P^d log P), since Z_d≤2^dD.
A literal interval sieve uses O(kW+kP)=O_d(k^{d+1}P^d log P) elementary
local table operations including support construction: construct the quadratic
square set modulo each prime in O(p) operations, then scan its discriminant
residues. This does not require a separate exponentiation for every s. The ratio of the
engine's list work to this baseline upper bound grows as

    Ω_d(k^{d−1}/log P),

and tends to infinity on the chosen family, already for d=2. Thus merely
replacing Cartesian moment enumeration with independent
per-support CRT meet-in-the-middle does not produce an asymptotic advantage
in these operation counts for this single-query dense degree-d engine. The
comparison is against deciding the same modular survivor question by direct
interval membership tests, not against producing the same polynomial
certificate. This comparison counts arithmetic operations;
bit costs must also be tracked before converting it to a full bit bound.

The cost conclusion does not cover amortized preprocessing across queries,
shared or implicit moment computation, adaptive or sparse feature families,
early-aborting engines, arithmetic classes with special support structure,
constant k, or productive relation generation. The arithmetic inequality
itself still holds whenever its stated assumptions hold. In particular, the
cost comparison must not be extended to these other strategies without a
separate analysis. It does not establish a lower bound on integer factorization.

## Standard exact moment counting lemma

For one support S, put B_i={r modulo p_i:b_i(r)=1}, M=∏_{i∈S}p_i and
e_i=(M/p_i)·inv_{p_i}(M/p_i), reduced modulo M. Here inv_p denotes the
multiplicative inverse modulo p; e_i is the CRT idempotent for coordinate i.
Split S into L,R and list partial sums Σ_{i∈L}e_i r_i mod M over r_i∈B_i,
and likewise for R, retaining multiplicities. These lists have A=∏_{L}|B_i| and B=∏_{R}|B_i|
entries. Sort them. Let F(t)=#{(a,b):a+b<t}, computed in O(A+B) by a
monotone two-pointer scan. Then for 0≤t≤M,

    #{(a,b):(a+b mod M)<t}=F(t)+F(M+t)−F(M).

Any consecutive interval is a number of full periods plus a cyclic
remainder. Its count follows from at most four such prefix queries.
Preprocessing O((A+B)log(A+B)), space O(A+B); each interval query O(A+B),
all exact and independent of interval width. This is a standard
meet-in-the-middle/counting construction, not asserted to be novel.

The existing empirical diagnostic remains in [the signature results](factoring-signature-results.md).
This note adds a theorem and an operation-count comparison, not a new timing
cohort or a claimed practical advantage. The polynomial-certificate definition
and independent-model benchmark are in [the certificate note](factoring-signature-certificate.md).
