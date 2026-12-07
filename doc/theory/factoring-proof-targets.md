# Factoring: proof targets and evaluation protocol

**Research question.** Can an efficiently constructed, independently checkable
certificate derived from MZT eliminate arithmetic search regions cheaply enough
to produce a useful new deterministic factorization algorithm?

**Goal.** Establish a correct algorithm with explicit total bit complexity,
a proved advantage on a specified input class or a reproducible practical
advantage, and a precise account of which MZT theorem supplies that advantage.
Merely being pseudo-polynomial, producing valid factors, or beating our own
unoptimized ablation does not meet this goal.

This specification is dated 2026-12-02 and audits implementation commit
`c34fcdae66cc5b18a90cc5d40b7a76374e70743d`. Targets below are open unless marked
established. No new performance run is reported here. Existing mathematical
results are informal proofs; the arithmetic search is not Lean-formalized.

## Latest bounded probes

The subsequent [relation-search milestone](factoring-relations-results.md) and
[nonlinear-certificate diagnostic](factoring-signature-certificate.md) execute
separately frozen small protocols. Their records do not constitute the broader
factorization evaluation proposed in section 7. Scalar relation dominance is
refuted; exact relation joins and joint modular exclusions are validated. Neither
prototype beats its stronger matched direct arithmetic comparator locally.

The next theorem target is now narrower: identify an explicit growing family
where productive relation blocks or low-degree modular correlations can be
computed cheaply enough that total saved work exceeds construction and checking.
Preserve relation dependencies, charge failed probes, and compare with the same
arithmetic information available to the baseline. The certificate's independent-
bit model rules out assuming exponential sieve savings from fixed polynomial
degree alone. No new general factoring bound follows from these probes.

## 1. Problem and cost model

Let N >= 2 and L = floor(log2 N)+1. Keep three output contracts separate:

1. **Divisor search:** return 1 < d < N with d dividing N, or establish that N
   is prime.
2. **Complete factorization:** return every prime factor with multiplicity,
   including the work needed to establish the primality of the leaves.
3. **Restricted query:** for odd N, given 2<=a<=b<=floor(sqrt(N)), a power
   of two M>=2 and odd residue r, return a divisor in [a,b] with that residue
   or a checkable proof that none exists there. This initial protocol follows
   the existing node representation. Other moduli and intervals above sqrt(N)
   require a separately specified domain and are outside this statement.

For contract 3, charge the full input bit length when a,b,M,r are not bounded
by fixed powers of N. A restricted negative answer is not a primality proof.
A failed randomized search is not a negative certificate.

All complexity claims count bit operations, coefficient sizes and memory.
The cost ledger includes preprocessing, representation construction, all bound
and moment queries, unsuccessful certificate attempts, discarded lookahead,
policy selection, recovery and recursive factorization calls. Report proof
serialization, certificate size and checking separately, and also include them
in the end-to-end time when a checkable proof is the requested output.

A positive divisor needs only a divisibility check. The potential contribution
of a negative certificate is excluding many possible divisors at once. A cheap
verifier alone does not imply a cheap certificate generator.

## 2. Established starting point and expected complexity

The [moment algorithm](factoring-moment-search.md) is a complete deterministic
search, using O(N^(1/3) L^2) arithmetic operations on O(L)-bit integers,
hence conservatively O(N^(1/3) L^4) schoolbook bit operations for divisor search.
The existing full-factorization wrapper has a conservative additional L factor;
both are soft-O(N^(1/3)). Trace-free depth-first search uses polynomial space
in L; retaining the entire proof tree does not.

| Target | Required result | Status / expectation |
|---|---|---|
| Preserve correctness and the current worst case | Total cost soft-O(N^(1/3)), including all new probes; a bound on certificate size and checking | Baseline proved; must reprove after adding a new generator |
| Improve a specified input class | An explicit infinite family and proved lower total cost than a named baseline, with no hidden factor oracle | Primary theoretical target; no family theorem yet |
| Improve practical factoring | Reproducible end-to-end wins against suitable optimized methods under matching output contracts | Primary empirical target; no such evidence yet |
| Improve our general exponent | O(N^(1/3-delta) L^c) for a fixed delta > 0, uniformly in N | Stretch target; current rank argument supplies no delta |
| Improve established general bounds | Compare against known deterministic N^(1/5+o(1)) bit algorithms [2], and refresh the literature before claiming a record | Much stronger target than improving our one-third exponent |
| Quasi-polynomial in input length | exp((log L)^O(1)), including encoding, search and recovery | Breakthrough target; unsupported by the present construction |

Our working expectation is an unchanged worst-case one-third exponent with
possible useful savings on identifiable classes. This is a research direction,
not a forecast of a speedup. N^(1/3) polylog(N) is exponential in L. Polynomial
in numeric N is already achieved by trial division, so pseudo-polynomial alone
is not a novelty or cryptanalytic result.

## 3. Exact obligations for a direct MZT transfer

A search node v denotes the true factor set

    F_v = {(x,y): xy=N, a<=x<=b, x=r mod M, 2<=x<=sqrt(N)}.

The current lattice triangle is a relaxation S_v containing F_v. Its moment
closure follows arithmetic and linear algebra; it does not invoke the named
MZT work or price bounds.

**T1: sound transfer.** Construct an MZT instance I_v and thresholds H_v,C_v
from N and the node description, without its factors, such that

    F_v nonempty => I_v has a plan of makespan <= H_v and cost <= C_v.

This implication suffices for pruning by infeasibility. Solving MZT to recover
factors additionally requires the reverse implication and an effective decoder;
objective values alone are not a witness.

**T2: checked exclusion.** Supply actual admissible potentials/prices and prove
that the applicable MZT hypotheses hold. The work inequality is

    t*Phi <= p*floor((H_v+Phi)/2).

For the price bound, a valid walk bound V, route bound rho, denominator q>=1,
and v0<=V(H_v,G) imply

    p*v0+t*rho(G) <= q*C.

Thus p*v0+t*rho(G)>q*C_v certifies F_v empty. Keep integer rounding, hub
conditions when used, zero-duration flights, and the finite time horizon in the
statement. Cite Proposition 3.7 or 3.8, rather than only an analogy to planning.

**T3: affordable construction and verification.** Bound the size of I_v, all
numeric values, certificate generation, certificate checking and failed probes.
The desired local bound is poly(L), or an explicit amortized alternative.
A polynomial number of coefficient bits is insufficient if the algorithm scans
an exponentially large horizon or state table.

**T4: useful strength.** Exhibit regions unresolved by the declared cheaper
arithmetic tests that the new certificate resolves, then prove a family-level
benefit. The strongest discriminator would be a rank-two S_v containing no true
factor: collinearity cannot close it, but a price certificate might. A one-off
witness establishes strict strength, not a runtime or asymptotic improvement.

**T5: complete coverage and recovery.** Every true factor survives refinement
until recovered. Every negative answer checks a complete cover. Successful
pruning, malformed certificates, unavailable certificates and timeouts must
have explicit behavior; inability to find a certificate leaves the node open.

The [price obstruction](factoring-price-obstruction.md) now strengthens the
earlier work-bound result: whenever the current transition compiler has a
nonempty initial-state set, no Proposition 3.8 price certificate can reject
its query. Four fractional plane walks meet its cost threshold even for empty
transition languages. Changing prices alone cannot suffice; the encoding or
the relaxation must change. This does not rule out price certificates for a
different encoding.

## 4. Compact verification proved; useful generation remains open

A raw price certificate contains V(tau,x) for 0<=tau<=H and n+2 locations.
It has (H+1)(n+2) entries; checking its flight and wait inequalities takes
O(H n^2) arithmetic operations on the complete flight graph. This is too large
when H is the huge horizon generated by the existing compiler.

The following restricted verification rule is now proved informally and
implemented in the [compact verification note](factoring-compact-price-verification.md):

> Suppose each finite-valued V_x(tau) is integer-affine on at most J integer
> intervals partitioning 0..H in sorted order, with bounded coefficients. Every walk-bound inequality
> can be checked using O(n^2 J) endpoint tests, independent of the numeric H.

For a flight of duration delta, refine the breakpoints of V_a(tau) and
V_b(tau+delta). Their difference is affine on each resulting integer interval,
so its extrema occur at endpoints. Include all breakpoint crossings, waiting
inequalities, the initial condition and route-price inequalities. This counts arithmetic tests;
bit cost still depends on the horizon, breakpoint and coefficient bit lengths.
Infinite-valued pieces are outside this first lemma.

The prototype checks every boundary and route inequality with exact integers;
independent dense and malformed controls reproduce under Python -O. It is not
Lean-formalized or integrated into the production checker. This establishes
only verification. The hard subsequent target is
to construct useful certificates with n,J and coefficient sizes polynomial in
L, within the same budget, for regions surviving the declared cheaper tests.
The bounded shared-scalar construction below supplies attempts of this size,
but no useful exclusion on such regions is established. If J must grow like H,
compression fails.

A useful counter-test is the corresponding fractional relaxation: if feasible
mixtures of plane walks and passenger routes satisfy its aggregate capacities
within C_v, weak duality prevents every price certificate of that relaxation
from excluding the region. Specify and verify this relaxation before using
such a witness. For the current compiler with nonempty initial states, a feasible fractional
witness at the threshold is now proved; see the obstruction above. The later
[direct arithmetic compiler](factoring-direct-encoding.md) proves exact
factor-region transfer to the tight-fill family with polynomial description
size, but its numeric horizon can be 2^{O(L^2 log L)}. The
[shared scalar generator](factoring-direct-price-generation.md) gives bounded
attempts with O(nb) integer operations and O(n+b) certificate words for tick
cap b, and independently checks the original durations. This is the same
rounded-packing calculation available as a direct arithmetic baseline. A
[modulo-eight integration control](factoring-modular-price-control.md) excludes
an actual region, but its four-pair modular baseline already rejects. The
full direct encodings produce no exclusions in 15 negative probes across five
regions. Useful additional pruning and a savings theorem remain open; see the
[complete milestone record](factoring-direct-research-results.md).

## 5. What a speedup theorem must say

First expose accounting. If K(N) counts every analyzed node, including rejected
lookahead, the present moment kernel yields

    T(N) = O((K(N)+1) L^3) schoolbook bit operations,
    K(N) = O(N^(1/3) L).

This is an accounting bound, not a new speedup theorem. Adding price queries
requires adding their construction and checking costs explicitly.

Then fix a baseline B and a refinement policy independent of the stronger
closure rule. On a complete negative cover, additional sound closures remove
disjoint subtrees. Let S be the baseline work in those removed subtrees, and E
the extra work across ALL new probes, scheduling and recovery. The cost ledger
is T_A <= T_B-S+E under the matched computation model. A proof of acceleration
must derive S>E from input structure, not assume it or measure only S.

The desired family theorem is: give an explicit infinite family F, a fully
specified algorithm A and baseline B, and prove T_A(N)=o(T_B(N)) for N in F,
while retaining soft-O(N^(1/3)) for every N. State any family promise and charge
its recognition when the algorithm needs it. Supply a lower bound for that
specific baseline, not just two incomparable upper bounds. A weaker constant
factor theorem may also be useful if its cost model and scope are explicit.

For a general exponent gain, prove that the TOTAL weighted unresolved work is
O(N^(1/3-delta) L^c), including certificate failures. Earlier closure of one
large region cannot establish this. An average-case theorem must first define
a distribution; average over a convenient finite benchmark is not a theorem.
A budgeted fallback can protect baseline cost up to a constant, but that
standard scheduling device alone is not an MZT contribution.

## 6. Baselines and experiments that isolate the cause

Use the following sequence before claiming practical usefulness:

1. Freeze cells and split decisions. Compare moment closure to area closure.
   The existing adaptive ablation changes split choices as well because its
   score uses the closure predicate; retain it as a whole-system ablation.
2. Compare moments to **count plus line** on the same cells: count all candidates,
   find two distinct contacts, and count the lattice points on their line by
   clipping its primitive lattice direction against the triangle. Equality of
   the two counts is exactly the same collinearity test. Handle empty and
   singleton sets separately. Implement and independently validate this control
   before attributing a practical advantage to six moments. Generic binary
   selection may add a logarithmic factor, while sampling can be cheap.
3. Compare complete optimized searches: geometric area/counting, count plus
   line, moment closure, and the proposed MZT certificate. Give all methods
   the same permitted cheap preprocessing and arithmetic backend. Charge every
   discarded lookahead, unsuccessful probe and discriminant test.
4. Compare the best candidate with suitable compiled incumbents. FLINT/PARI,
   Pollard-Brent and ECM are relevant at modest sizes or for small factors;
   QS and eventually NFS are relevant for larger general inputs [3,4]. Verify
   the selected API's primality guarantee and match output contracts. Do not
   use NFS startup on tiny integers as evidence of superiority.

Report first-divisor search, complete proven factorization and restricted
absence separately. For restricted absence also compare direct testing of the
eligible integers, a Hiary-style interval method [1], and full factorization
followed by exact checking of the requested divisor range/residue. Proper
checking may require composite divisors, not just testing prime factors.

## 7. Frozen evaluation design and decision gates

The following is a proposed protocol, to be committed before its held-out run.
The pilot may set resource budgets, but any change must be recorded before
opening the held-out results.

- Begin at 16,24,32,40 bits, 20 independent instances per size/family. Separate
  balanced semiprimes, unbalanced semiprimes with the smaller factor near N^1/4,
  factors near N^1/3, close factors, and uniform odd integers. Prime powers and
  smooth p-1 cases are controls. Proven primes stress complete negative covers;
  they do not justify bypassing efficient primality tests in practical runs.
- Freeze generators and independent development/test seeds. Solvers receive N
  and legitimate query parameters only, never generating factors. Keep the
  existing hand-picked witnesses as diagnostics outside aggregate results.
- For restricted queries vary bit length, interval width/location and modulus
  independently, including 32..1024-bit N with affordable query ranges. Include
  empty sets, vertical lines, rank-two failures, and areas above/below M^3/2.
  Label factor-conditioned queries separately from randomly chosen queries.
- Fix time and memory limits after the pilot; do not expand a size range after
  seeing a favorable held-out result. Publish completion rates and timeouts.
  Never drop timeouts from a pooled speedup calculation. Permit the timing-ratio
  success claim below only if every paired run in the declared family/cohort
  completes; otherwise report fixed-budget completion rates without that claim.
  Do not impute the timeout limit as a completed runtime.
- Randomize method order in blocks. Batch sub-millisecond calls, use repeated
  timings, and treat independent instances as the statistical units. Bootstrap
  paired time ratios across instances, not repetitions. Report each family,
  median/tail times, peak memory, certificate bytes and verification time.
- Pin versions, commits, compiler flags, machine, threads and seed schedules.
  Separate cold CLI time from warm library time. Prevent factor-cache learning
  across trials. Run detailed instrumentation separately from production timing.

The proposed engineering success threshold is at least 20% lower end-to-end
time than the strongest applicable baseline on a declared held-out family,
with the upper 95% confidence bound on its paired geometric-mean time ratio
below 0.8, sustained in two adjacent size bins and an independent seed cohort.
This threshold is a decision rule, not a predicted effect or a mathematical
proof. Report regressions on other families; do not generalize a niche win.

First gate: if count-plus-line dominates moments on the frozen cell workload,
retain the stronger closure concept but stop attributing its benefit to moments.
Second gate: if certificate generation and checking exceed avoided search cost,
reject that proposed acceleration even if node counts fall. Third gate: if only
our unoptimized ablation loses, no practical factoring advantage is established.

The current local record remains: on N=1,000,000,007, median divisor search was
0.573 s for moments, 0.917 s for the moment-based area ablation and 0.00890 s for
the geometric baseline. These are three repetitions on one of two recorded
inputs, not a general benchmark [5]. The larger example's adaptive complete
factorization and fixed-baseline single divisor call are not comparable totals.

## 8. Practical scope and order of work

The most plausible initial application is an exact restricted divisor query
or a reusable checkable exclusion of a specified interval/residue region.
A possible later use is a selective component of a general factorization
portfolio. Neither application is established, and partial-information factoring
already has relevant methods, including [1]; a certificate alone is not novel.
No cryptographic-size capability follows from the current exponent or timings.

The subsequent [CRT investigation](factoring-crt-results.md) has now tested a
group-aware rounded recurrence. It produces real combined exclusions, but its
identical direct DP has the same pruning power without proof overhead, and
many tested coarse representations cannot exclude any interval. Do not repeat
this candidate by increasing its budget. Any successor must state a distinct
source of arithmetic compression or an explicit reuse benefit before integration.
The broader targets below remain obligations, not achieved results.

Proceed in this order:

1. Build on the direct arithmetic-to-tight-fill transfer and shared scalar
   verifier. Compact description and bounded attempts are established; useful
   exclusions are not. Single-piece affine potentials are also ruled out once
   the elementary interval test passes; see the
   [affine obstruction](factoring-affine-price-obstruction.md).
2. Seek a useful rank-two arithmetic exclusion with affordable generation,
   charging construction and comparing against the declared cheaper tests.
3. Prove completeness, all local costs and a bounded-overhead fallback. Seek
   an explicit family whose savings exceed those costs.
4. Implement the count-plus-line control and instrument all cost terms before
   attributing any practical gain to the moment or MZT mechanisms.
5. Freeze and run the protocol. Write the conclusion at the strongest level
   actually supported: local lemma, family theorem, measured niche gain, or a
   general bound. Review literature priority independently of correctness.

## Sources

1. Hiary, *A deterministic algorithm for integer factorization*, Theorem 2.1
   and interval-query discussion: https://arxiv.org/html/1408.2608v3
2. Harvey, *An exponent one-fifth algorithm for deterministic integer
   factorisation*: https://arxiv.org/abs/2010.05450
   This is an established comparator, not a claim to have audited every later record.
3. FLINT, official integer-factoring algorithms and output guarantees:
   https://flintlib.org/doc/algorithms/number-theory/integer-factoring.html
   and https://flintlib.org/doc/guide/correctness/guarantees.html
4. CADO-NFS upstream documentation, mirrored by the project:
   https://github.com/cado-nfs/cado-nfs
5. [Committed local timing record](checks/factoring_search_local_timings.json)
   and [exact search records](checks/factoring_search_results.json).

MZT theorem statements and checker conditions are in [exact-front.md](exact-front.md),
Propositions 3.7 and 3.8 and the price-certificate section. The transition
compiler and moment algorithm are linked above. All external sources were
checked on 2026-12-02; version-specific benchmarking remains future work.
