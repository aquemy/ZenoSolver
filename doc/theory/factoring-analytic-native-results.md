# Analytic covers and native ECM scheduling: complete development gates

The continued-fraction construction supplies a directly generated fine cover
with a paid acquisition bound. Its complete implementation fails the practical
comparison: raw and merged covers take 11.46 and 13.46 times the screened
native coarse method on the fresh workload. Even the optimistic diagnostic
that makes preparation free remains 66.02 times slower than FLINT.

Both native ECM scheduling candidates also fail their predefined complete-
call gate. Candidate A wins all six base-two medians, but its speedup ratios
are only 1.009 and 1.014 at the two sizes. This experiment measures complete-
work cost on prime moduli, not factor-discovery performance.
All proofs in this cycle are informal and have independent finite controls.
No new factoring exponent, mathematical priority, or competitive general
factorer is established. The broader research goal remains open.

## 1. Direct acquisition without searching endpoints

The [construction and proof](factoring-fine-cover-acquisition.md) replace an
endpoint grid and repeated minimum-width queries with a single continued
fraction and an integer square root per panel. With J=ceil(N^(1/5)), each
high-region panel has projected width at most J. Each untruncated panel
advances by at least floor(L/J)+1 integer positions from its left endpoint L;
the final clipped panel completes the cover. This yields

- P=O(J log N) panels;
- S=O(J^2 log N) retained levels, including the coordinate prefix;
- O(P poly(log N)) bit-operation acquisition cost;
- N^(1/5) poly(log N) planned shared-list size and, with the stated suitable-base
  arithmetic, the existing fifth-root complexity bound.

This is a complete cost bound for this acquisition policy, not a better known
factoring exponent. The fixed-base implementation can need its existing
complete fallback. The theoretical unconditional large-order composition
uses cited prior work and has not been implemented in this cycle.

A separate rational-geometry checker reconstructs projections and coverage.
Policy replay checks the selected convergent and counters separately. A valid
cover alone does not exclude factors: complete negative certification also
needs the arithmetic exclusion evidence. The controls include 5,600 convergent
checks, 2,500 signed-radius checks, 10,000 enclosure checks, 272 complete covers,
large local panels through 257-bit inputs, and rejected corruptions. These
finite checks support the implementation; the stated asymptotics follow from
the proof.

## 2. Complete native comparison

The [prospective protocol](factoring-fine-cover-native-protocol.md) fixes
24 fresh semiprimes at 24, 28, 32, 36, 40 and 44 bits, with two balanced and
two unbalanced inputs at each size. Five repetitions and seven fixed methods
produce 840 checked queries: 600 complete-method queries and 240 optimistic
diagnostics. All completed, with no fallback on this cohort. Method source
was committed at `87be743ed90e794f9fb71d504c2bcb2b5a885395`; the separate
[source and build freeze](checks/factoring_fine_cover_native_freeze.json)
was captured before the first query.

| Complete method | Median whole-workload time, ms |
| --- | ---: |
| CF raw | 47.778 |
| CF with exact form merging | 56.150 |
| Screened native coarse | 4.170 |
| Screened native coarse with exact form merging | 4.723 |
| FLINT Pollard-Brent | 0.171 |

The statistic is the **median of five complete 24-input workload totals**,
not the sum of input medians. Each query includes acquisition, merging where
applicable, native transport, search, fallback if needed, and strict factor
verification. The backend is FLINT 3.3.1 from python-flint 0.8.0, with the
fixed bounded Pollard-Brent settings in the protocol. This run uses CPython
3.12.8. It must not be compared by absolute time with earlier cohorts that
used other inputs or Python versions.

Both complete CF variants lose all 24 input medians to FLINT as well as to
native coarse search. Their whole-workload costs are respectively 279.27 and
328.20 times FLINT. The practical and competitive gates both fail.

The separate optimistic diagnostic omits all acquisition and merging but
retains the existing native interface, arithmetic, fallback and verification.
Raw CF takes 13.621 ms and merged CF 11.296 ms, respectively 79.62 and 66.02
times FLINT. These are not complete algorithms. They rule out closing this
observed gap by moving only geometry into native code while retaining the
same interface and kernel. They do not rule out a different fused algorithm
or a new arithmetic primitive.

[Full results](checks/factoring_fine_cover_native_results.json),
[query journal](checks/factoring_fine_cover_native_raw.jsonl),
[full outcomes](checks/factoring_fine_cover_native_raw.outcomes.jsonl), and
[independent audit](checks/factoring_fine_cover_native_audit_results.json)
retain every result and timing. The audit checks all 840 ordered rows,
120 unique outcomes, 72 positive preparation certificates, 27 source files,
112 historical artifacts containing 704 identifiable prior inputs, and
13 corrupted-record rejections. Normal and optimized Python outputs agree.
Original-host dependency hashes were also checked separately. Positive
preparation checks are outside the timing boundary; timed positive checks
verify proper divisibility. All timing-cohort outcomes are positive, while
separate wrapper controls exercise 174 negative queries and four actual
fallbacks. Saved-record audits cannot reconstruct historical elapsed time.

## 3. A precise limit on periodic band filtering

The [periodic-support proof](factoring-periodic-cover-gate.md) distinguishes
an easily acquired projected band from the actual triangle or hyperbola
support. For a primitive normal (a,b) with b>0, K consecutive projected levels allow
all integer first coordinates once K>=b. Below that threshold they select
exactly K residues modulo b.

For J>=256, every full-radius, nonterminal high-region CF panel has real
width W>J/13. Consequently its entire integer band has K>=b for J>=256, and K>=3b for
J>=4096. The band-only periodic filter is therefore saturated in this regime.
This says nothing equivalent about exact triangle support or the clipped
last panel, and it is not a lower bound for factoring.

For fixed slope and thickness, phase-shifted floor-difference masks also
share at most two base patterns. The derived product cost charges pattern
acquisition, full-period blocks and boundaries separately. It remains a
conditional construction, not an observed factoring improvement. Ordinary
CRT unit wheels and fast factorial products already occur in
[Costa and Harvey](https://arxiv.org/abs/1201.2116), so those ingredients do
not establish novelty. The exact controls include 1,290 band cases, 4,356
phase cases, 10,692 shared products, and 241 nonterminal panels in one full
40-bit cover, all saturated as predicted.

## 4. Native ECM scheduling

The [fixed protocol](factoring-ecm-native-protocol.md) tests two source-derived
changes against an untouched build of pinned GMP-ECM commit
`8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e`. Both use the public `ecm_factor`
API, identical build flags and GMP 6.3.0. This is a comparison for the pinned
build, not a claim about the latest upstream or its best production build.

- Cell A changes the baby-generator divisor from 30 to 210. Its finite-
  difference point count grows from 8 to 48.
- Cell B changes giant progressions from 24 to 12 in base-two arithmetic.
  Its finite-difference point count falls from 168 to 84. Ordinary arithmetic
  already uses 12, so that ordinary control applies no effective override.

Before timing, all 24 prime configurations have literally equal canonical
baby and giant arrays under the original and changed schedules. Forty
composite configurations check complete outcomes. Four synthetic whole-
modulus/error controls exercise the complete original-schedule retry. The
prime timing cohort contains N=2^521-1 and N=2^1279-1, with three fixed sigma
values, two cells and both base-two and ordinary representations. Lucas-
Lehmer certificates are checked outside timing.

The profile has 72 samples. On base-two inputs, the affected generator takes
2.26–2.62% of complete time in A and 7.29–9.72% in B. Both pass the fixed 2%
headroom rule, which is a development heuristic rather than a guaranteed
speedup bound. The paired complete comparison follows this gate.

### Complete paired measurements

All 336 timed samples and 48 untimed warmups complete, with no errors,
censoring or retry on these prime inputs. Each configuration has seven
repeats, with alternating baseline/candidate order. The table gives geometric
means of the three curve-specific median ratios at each size. Ratios above
one favor the candidate. CPU ratios use process CPU time, separately from
wall time.

| Cell | Representation | Bits | Wall ratio | CPU ratio | Wall-median wins |
| --- | --- | ---: | ---: | ---: | ---: |
| A | base two | 521 | 1.00917 | 1.00945 | 3/3 |
| A | base two | 1279 | 1.01392 | 1.01396 | 3/3 |
| A | ordinary | 521 | 1.00353 | 1.00380 | 3/3 |
| A | ordinary | 1279 | 1.00704 | 1.00736 | 3/3 |
| B | base two | 521 | 1.00116 | 1.00276 | 2/3 |
| B | base two | 1279 | 1.00205 | 1.00197 | 1/3 |
| B | ordinary | 521 | 0.99637 | 0.99622 | 2/3 |
| B | ordinary | 1279 | 1.00797 | 1.00638 | 2/3 |

A fails the required 1.02 ratio at both sizes despite winning all six base-two
medians. B fails that requirement and the five-of-six wins requirement. The
unchanged B ordinary control shifts more than B's treatment, so its small
aggregate difference is not persuasive evidence of a scheduling benefit.
A's consistent small differences remain development evidence from two prime
moduli, not an independently replicated efficacy result or a factor-yield gain.
Neither candidate is promoted by this protocol.

The distinct ratio of sums of configuration medians is 1.01262 for A base two
and 1.00182 for B base two; corresponding ordinary controls are 1.00616 and
1.00533. These are not the geometric means used by the gate.
[The detailed report](checks/factoring_ecm_native_report_results.json) includes
all individual wall/CPU medians and seven-sample minimum/maximum ranges.

Finite-difference point dimensions are exact, but they do not measure bytes.
Across all A samples, process peak RSS ranges from 3,670,016 to 12,894,208 bytes
for the pristine binary and 3,637,248 to 12,648,448 for the candidate. For B,
the ranges are 29,245,440 to 108,314,624 and 33,046,528 to 107,659,264 bytes.
This is the process high-water mark, including loader/runtime/input overhead,
not isolated ECM allocation. The data do not establish an RSS improvement.

Every natural composite control exits before stage two: none reaches the
changed root generator. A returns five proper factors and five whole-modulus
outcomes per representation; B returns ten whole-modulus outcomes per
representation. These agree across all variants. Consequently natural
composite correctness coverage does not establish changed-path behavior.
Only the four explicitly injected whole-modulus/error cases exercise the
complete retry, once each, matching the untouched outcome. They are excluded
from timing. No claim about improved factor-discovery probability follows.

The fixed source-derived lookup is charged online. Offline rediscovery of
those settings was not timed, and no amortization break-even count is claimed.
The build disables shared libraries, OpenMP and assembly REDC in both variants;
its exact configuration, compiler and dependencies are in the freeze.

Evidence: [prospective freeze](checks/factoring_ecm_native_freeze.json),
[exact controls](checks/factoring_ecm_native_controls_results.json),
[profile](checks/factoring_ecm_native_profile_results.json),
[paired measurements](checks/factoring_ecm_native_comparison_results.json),
[frozen-harness audit](checks/factoring_ecm_native_audit_results.json), and
[independent journal/report audit](checks/factoring_ecm_native_report.py).
Each measurement artifact retains its adjacent `.json.jsonl` journal. The
independent reporter checks journal equality, source/build hashes, schedules,
all aggregation and fixed gates; seven corruption cases are rejected.
Both audits agree under normal and optimized Python. They do not retime the
historical measurements or reopen temporary full root arrays.

## 5. Evidence and research decision

The continued-fraction constructor is retained as a checked structural
primitive. Its complete implementation is not promoted, and the prescribed
geometry-only native port is closed for this cycle. The periodic result
removes one proposed cheap source of sparsity from the full-band representation.
A future proposal must change the shared arithmetic, acquire genuinely
stronger support at a paid cost, or demonstrate a distinct useful workload.

Both ECM candidates are parked under their fixed complete-cost gate. The
small A effect is preserved, with its storage tradeoff and narrow scope,
instead of being promoted into a useful-factorer claim. Repeating this
parameter search or changing thresholds after these results would be a new
development experiment, not confirmation of this one.

The remaining substantive target is cheaper arithmetic over a complete cover,
or a different workload with a separately specified advantage. A proposal
must explain how it changes the dominant work before another implementation
cycle. All fixed-method files remain unchanged after their prospective freezes.
