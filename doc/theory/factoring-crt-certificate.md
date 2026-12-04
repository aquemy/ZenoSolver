# Group-aware certificates for CRT factor-sum intervals

Status: informal proof and exact research prototype. The certificate preserves
one choice from each CRT group, and checks combinations of modular constraints.
Its generator is a rounded multiple-choice sum dynamic program. This is not a
new MZT price theorem, a novelty claim, or an established factoring speedup.

## Arithmetic question and transfer

Let G_1,...,G_k be finite groups of nonnegative integers, M>=1, and L<=U integer
bounds. Ask whether one can choose a_i in G_i so that

    sum_i a_i is congruent modulo M to some S in [L,U].

An empty group makes this impossible; with zero groups the only sum is zero.
The interval may cross a modular boundary or span several full periods.

For factoring, take pairwise coprime moduli m_i with gcd(N,m_i)=1, let M be their
product, and form the local allowed factor-sum residues

    A_i = {x + N*x^(-1) mod m_i : x is a unit modulo m_i}.

Let e_i=(M/m_i)*inv_(m_i)(M/m_i), reduced modulo M, be a CRT
idempotent; here inv_(m_i) denotes the multiplicative inverse modulo m_i. Set G_i={e_i*a mod M : a in A_i}. If xy=N then S=x+y has an allowed residue
at every modulus, so its CRT reconstruction supplies one choice per group.
Consequently, excluding the grouped modular-sum query excludes factors whose
sum is in [L,U]. This necessary-condition transfer is unconditional. It makes
no uniqueness or random-residue assumption. A surviving modular sum is not
itself a factor witness; the discriminant S^2-4N and parity must still be
checked to recover integer factors.

For 2<=a<=b<=floor(sqrt(N)), the function x+N/x is nonincreasing on [a,b]. Thus

    ceil(b+N/b) <= x+y <= floor(a+N/a)

for every integer factor x in that region. Empty integer intervals can be
rejected before building a certificate. Non-coprime moduli require an explicit
GCD branch and are outside the CRT construction above.

This arithmetic formulation and its multiple-choice subset-sum connection are
prior work: Hittmeir, *Integer Factorization as Subset-Sum Problem*, sections 5
and 6, <https://arxiv.org/html/2205.10074v2>. Its additional heuristic about
isolation of a factor sum is not needed for this negative-certificate transfer.

There is also a simple limitation before any DP is run. Each A_i is nonempty,
so CRT supplies at least one allowed residue modulo M. Every interval of at
least M consecutive integers contains that residue. Thus a CRT-only exclusion
of [L,U] requires M>U-L+1. Smaller products cannot exclude a whole such interval,
even with an exact solver; this is a limitation of the modular relaxation.

Scaling for multiple-choice knapsack is also established background: Lawler,
*Fast Approximation Algorithms for Knapsack Problems* (1979),
<https://doi.org/10.1287/moor.4.4.339>. That paper is not asserted to contain
this exact residual-envelope verifier. Neither the CRT formulation nor using
rounding in grouped dynamic programming is claimed as novel here.

## Rounded coordinates with exact residual envelopes

Choose a scale Delta>=1 and write each choice exactly as

    a = Delta*q(a) + r(a),  q(a)=floor(a/Delta),  0<=r(a)<Delta.

After the first i groups, let h be the sum of the selected q values. Store an
envelope [l_i(h),u_i(h)] that contains every possible residual sum at h. The
initial layer contains only h=0 with envelope [0,0]. For each group choice a,
the transition from a preceding bucket h must go to h+q(a), and the successor
must contain

    [l_(i-1)(h)+r(a), u_(i-1)(h)+r(a)].

The generator takes the minimum of all incoming lower endpoints and the
maximum of all incoming upper endpoints. These endpoints are the exact minimum
and maximum residual sums for that rounded bucket; values between them need
not be attainable. The verifier only needs containment, so a wider valid
envelope also gives a sound, potentially weaker certificate.

**Theorem (group-aware exclusion).** If every final bucket h has

    [Delta*h+l_k(h), Delta*h+u_k(h)]

disjoint from every interval [L+tM,U+tM], t an integer, then the modular-sum
query has no solution.

**Proof.** Induct on the number of groups. Initially the sole choice is the
empty sum. The checked transition for every predecessor and every next choice
retains the successor bucket and encloses its residual sum. Thus every complete
selection appears in a final envelope. Any feasible selection would place its
sum both in that envelope and in [L+tM,U+tM] for some integer t, contradicting
the stated disjointness. QED.

No wrap enumeration is required. For an envelope [z_lo,z_hi], an intersection
exists exactly when

    ceil((z_lo-U)/M) <= floor((z_hi-L)/M).

This uses two integer divisions and also handles negative L or intervals longer
than M. Exclusion is derived from the verified envelopes, never trusted as a
reported flag.

## Budget, cost, and completeness

Let n=sum_i |G_i|, W=sum_i max(G_i), treating empty-group maxima as zero. For a
requested bucket budget b>=0 choose

    Delta=floor(W/(b+1))+1.

The sum of all per-group maximum q values is at most floor(W/Delta)<=b, so each
layer has at most b+1 buckets. Every attempted generator run uses
O((n+k+1)(b+1)) integer operations and O(b+1) working DP words. Keeping the full
checkable certificate costs O((k+1)(b+1)) triples. Independent checking visits
all predecessor-bucket/choice transitions, hence also takes
O((n+k+1)(b+1)) arithmetic operations. It checks each final target intersection
once and does not scan the original numeric sum range.

Starting from the supplied groups, if input integers have at most beta bits,
a conservative schoolbook bound for certificate generation and checking is

    O((n+k+1)(b+1)(beta+log(k+b+2))^2) bit operations.

The serialized certificate uses O((k+1)(b+1)(beta+log(k+b+2))) bits. This includes
coefficient-size effects and divisions rather than treating large integers as
unit-cost values. Input validation and storage still cost O(n+k). Repeated
budgets must charge every attempt, including failed ones.

At Delta=1 residuals are all zero and the computation is exact: it excludes
if and only if the modular-sum query is infeasible. This may require b>=W. For
CRT contributions in [0,M), W<kM; the resulting pseudo-polynomial bound is in
M and the numeric group weights. It is polynomial in N only under an explicit
bound M<=N^c with fixed c and suitably bounded group generation. It does not by
itself supply a complete or faster factoring algorithm.

For coarse scales the test is incomplete. Increasing b does not always
strengthen an individual attempt, because floor partitions at arbitrary new
scales are not nested. For example, the groups

    (35,30,34), (43,19,45), (19,27,46),
    M=53, [L,U]=[36,36]

are excluded at b=2 (Delta=43), but unresolved at b=3 (Delta=32). Soundness is
unaffected. This also occurs for a genuine CRT factor region: N=143,
x in [5,6], S in [30,33], M=105 and groups (0), (21,84), (0,45,60).
Budget b=5 (Delta=25) excludes, whereas b=6 (Delta=21) is unresolved.
A schedule of probes must not assume monotone outcomes.

## Independent checker and comparison boundary

The implementation is [factoring_crt_certificate.py](checks/factoring_crt_certificate.py).
Its public operations are `generate(groups, M, L, U, max_ticks=b)` and
`verify(groups, M, L, U, certificate)`. The latter validates integer types,
strictly ordered bucket keys, residual bounds, the exact initial layer, and
**every** local transition. It rejects a missing successor, an envelope that
fails to contain a predecessor transition, extraneous buckets, and inconsistent
transition-count reporting. Boolean values are not accepted as integers.

This is a direct arithmetic certificate inspired by the role of potentials in
checking a bounded search. No transfer to Proposition 3.8 has been proved here.
In particular, preserving the group index changes the relaxation: a valid
layered arithmetic certificate is not automatically a valid certificate for
the existing unrestricted MZT flight graph.

The identical rounded multiple-choice DP is the mandatory direct baseline. A
MZT encoding or potential wrapper cannot claim extra pruning when it computes
the same envelopes. Comparisons must additionally include individual and paired
modular checks, interval scanning, CRT enumeration and meet-in-the-middle with
the same input groups and output contract. CRT group construction, failed probes,
proof storage and proof checking are part of the cost ledger.

One illustrative nontrivial combination is N=187=11*17, x in [5,6], hence
S in [38,42], with moduli 3,5,7. Their allowed residues are respectively
{1,2}, {2,3}, and {0,1,6}. Every pair of moduli leaves a possible S in that
interval, while all three leave none. The CRT groups are

    (70,35), (42,63), (0,15,90),  M=105.

The budget b=16 gives Delta=14 and a verified exclusion using 18 transitions
and 17 stored envelopes. This is a combination-strength control, not evidence
of speed: there are only two x candidates and 12 raw CRT combinations. A useful
result still requires a defined family where total generation and checking
avoid more arithmetic work than they cost.

## Query-independent diagnostic

Project every final integer envelope modulo M and merge the resulting inclusive
residue intervals. If the union is all of {0,...,M-1}, then this certificate
cannot exclude **any nonempty integer interval**, regardless of placement.
Indeed, choose any integer S in the query. Its residue belongs to the projected
union, so some final envelope contains an integer congruent to S; the verifier
therefore finds an intersection with a translate of the query.

The projection and merging need O((b+1) log(b+2)) arithmetic/comparison
operations, not M residue visits. The independent implementation is
[factoring_crt_coverage.py](checks/factoring_crt_coverage.py). This diagnostic
concerns the particular envelope representation and scale. It does not assert
that the true CRT support fills the residue space.

The certificate checker accepts groups as the problem input. To verify a
factor-region claim, reconstruct the local supports and CRT groups from the
stated N, moduli, shift and interval; do not trust an externally supplied list
that could have omitted allowed choices. `build_system` performs that
construction. Its local residue loops, gcds, inverses and contribution products
are reported separately in the experiment record and are additional to the DP
bounds above.

See [the recorded outcome](factoring-crt-results.md) for the separation control,
matched rolling DP, all exploratory attempts and the decision to stop this
candidate as a proposed factoring acceleration.
