# Global batching and exact-curve certificates: results

This cycle establishes a stronger local certificate, a complete global arithmetic
implementation, and a controlled comparison that exposes the cost of stronger
geometry. Sharing arithmetic over the original dyadic panels helps. The finer
partition and the nonlinear hybrid both lose at the measured sizes. None of
these results establishes a competitive general-purpose factoring algorithm
or literature priority.

## Structural results

The [exact-curve certificate](factoring-hyperbola-closure.md) bounds
P(u)/(r+Mu) on integer suffix coordinates along xy=N. Exact finite-difference
signs find the extrema without scanning the interval. The independent checker
reconstructs a different physical expression; each listed integer level gives
a nonzero cubic whose integer roots include every represented proper divisor.
The contract covers actual factor pairs, not every point of the surrounding
modular triangle.

For P=64U³+1 and N=P(P²+8), a proved polynomial needs exactly one curve level.
Every nonconstant polynomial in the same four-monomial coefficient class needs
at least 2U levels if its certificate includes every integer between its real
triangle extrema. This holds for all coefficients in that class, not merely
the thirteen generated candidates. At U=262144, the gap is one versus at least
524288 levels, on a 181-bit constructed input. This is a certificate-format
separation. The integer cube root of N gives P directly, so it is not evidence
of difficult factoring performance. The bound also does not count occupied
levels of discrete modular support.

The [global arithmetic construction](factoring-global-batching.md) prepares
all panels, uses one baby table and one giant-root polynomial, and independently
verifies negative results with one global exclusion. With J subdivisions per
dyadic interval, exact minimum width gives

    panels = O(J log N),
    total levels = O((J+sqrt(N/J)) log N).

Choosing J=ceil(N^(1/5)) yields a conditional N^(1/5) polylog(N) bit bound with
fast arithmetic. Fixed alpha=2 can fail an order test, so the implemented
wrapper retains the previous N^(1/3) polylog(N) width fallback. Python packed
integer multiplication is not assumed quasi-linear.

A separate theoretical variant uses the known Harvey-Hittmeir large-order
routine with target 4s. Its N^(1/10) polylog(N) preprocessing rules out the
unresolved order case, yielding an unconditional fifth-exponent construction.
The note gives the composition and an independently checkable negative proof.
This routine is not implemented or included in the timing policies. The
fifth exponent and the principle of sharing arithmetic are established prior
art, as are closely related quadratic lattice batching methods. The sources
and their exact scope are linked in the proof note.

The analogous uniform quadratic estimate gives exponent 2/9, worse than 1/5.
Actual curve ranges can be much smaller than that estimate, but their generation
cost must still be paid. A constant-size local certificate alone does not
establish a cheap full search.

## Prospectively frozen complete-search comparison

[Protocol](factoring-global-protocol.md) commit `0f242ec` fixed sixteen fresh
22- to 39-bit inputs in four families, six complete research methods, three
unchanged elementary references, five repetitions, cyclic method order, and
a five-second per-query deadline. Method code was committed as `7e5126a`
before timing. No compared method changed during or after the timing run.
There were no protocol deviations, timeouts, failed queries or reruns.

All 660 queries completed and verified. Time includes generation, failed
closure attempts, modular arithmetic, recovery, any fallback, and final
certificate checking. Imports, input construction, labels, fingerprints and
serialization are excluded. Algorithms receive N alone. References are run on
the twelve predetermined composites; research methods also produce and check
complete negative results for the four primes.

Each table entry is the median of five complete workload totals, not the sum
of per-input medians. These are small Python experiments on the machine
identified in the raw record, not cryptographic-size or production-package
benchmarks.

| Method | All 16, checked seconds | Fixed 12 composites, checked seconds |
|---|---:|---:|
| Previous local batching | 0.045485 | 0.016178 |
| Global batching, original dyadic panels | **0.026381** | **0.011197** |
| Global batching, fifth-root partition, minimum width | 0.772185 | 0.517710 |
| Same fifth-root partition, coordinate direction | 0.401589 | 0.233943 |
| Width52 | 0.708680 | 0.447286 |
| Width52 then exact-curve closure | 5.690826 | 3.755092 |
| Odd trial division | — | 0.024979 |
| Bounded Fermat then trial fallback | — | 0.012985 |
| Bounded Pollard rho then trial fallback | — | 0.000423 |

### Sharing helps, but does not establish practical superiority

Global batching on the original dyadic panels is 1.724 times faster than local
batching over the all-input workload and wins 12 of 16 per-input medians. It
loses on all four unbalanced inputs. Preparing all panels up front costs work
that an early local factor discovery can avoid. The five workload totals range
from 0.024468 to 0.026493 seconds, compared with 0.042932 to 0.045912 locally.

On composites, global dyadic batching is 26.49 times slower than elementary
rho and loses every per-input comparison. Its aggregate total beats trial and
bounded Fermat, but it wins only four and one per-input comparisons,
respectively. Those aggregate comparisons do not establish a uniform practical
advantage. No BSGS variant invokes width fallback in this timing cohort; seven
real fallback queries are covered separately by deterministic controls.

### Fewer layers do not make the finer partition faster here

The fifth-root width method is 29.27 times slower than global dyadic batching
in aggregate and loses all sixteen per-input comparisons. Over one deterministic
workload, it prepares 13698 nonsingleton panels and checks 2724 singletons,
compared with 232 nonsingleton dyadic panels. The unconditional theoretical
variant has the stronger asymptotic bound, but this fixed implementation and
small cohort do not measure an asymptotic crossover.

The matched direction ablation isolates a second issue. On identical fifth-root
panels, minimum width reduces the total prepared layer count from 1228784 to
136909, about 8.98-fold. It nevertheless runs 1.923 times slower than coordinate
direction and loses all sixteen per-input medians. Its 39282 Gauss-reduction
steps and 219168 direction tests are paid before batching. Smaller arithmetic
lists do not offset the extra geometric work at these sizes.

### Curve closure shrinks the tree but makes full search slower

The exact-curve hybrid visits 5370 nodes instead of 8072, a 33.47% reduction.
It attempts curve closure 3708 times and closes 1118 of those panels. Those
attempts evaluate 48204 candidate polynomials and incur 24538 LLL size
reductions and 12461 swaps. Failed attempts are included.

The hybrid is 8.030 times slower than width52 on the full workload and loses
every per-input median. Verification also costs more on the prime negatives.
Its five workload totals range from 5.426886 to 5.768717 seconds. The tested
policy therefore has no practical advantage despite its stronger certificates
and smaller tree. The result should be retained as a negative integration
result, not presented as a speedup based on node counts.

## Correctness, review and reproducibility

The new global kernel controls cover 5000 signed union queries, duplicate
groups, exact and padded collisions, full-modulus GCD localization, 1060 complete
policy searches, 2046 partition checks and 2013 exact fifth-root checks. The
curve primitive covers 4750 exact ratio ranges, large coordinates through
513 bits, 1801 physical panels, 503 recovered divisors and 14035 rejected
corruptions. Complete integration covers 2295 small searches, 72 additional
research queries, 90 invalid inputs and 160 corrupted results, including
nonlinear leaves inside complete negative trees. Normal and optimized Python
produce byte-identical deterministic records.

Independent review checked the proofs, full coverage, negative verification,
protocol faithfulness and prior-art scope. The timing audit matched all raw
JSONL rows to the summary, checked exact frozen ordering and labels, verified
factor products, recomputed every repetition total and median, and regenerated
all 132 distinct method/input outcomes with identical hashes and diagnostics.
This is informal proof plus exact bounded checking, not Lean formalization.

- [Complete timing summary and all queries](checks/factoring_global_search_timings.json).
- [Original append-only raw timing rows](checks/factoring_global_search_timings.raw.jsonl).
- [Independent audit record](checks/factoring_global_timing_audit_results.json).
- [Global arithmetic controls](checks/factoring_global_batching_results.json).
- [Exact-curve controls and separation family](checks/factoring_hyperbola_closure_results.json).
- [Complete integration controls](checks/factoring_global_search_results.json).

The previous CI failure came from a control script ignoring `--output`, rather
than an arithmetic discrepancy. Commit `5c63dd0` repairs that reporting path;
its outputs match the old committed record. The new deterministic controls
are part of the branch's normal and optimized CI checks. Timings themselves
are not recollected by CI.

## Focus after this cycle

Retain global dyadic batching as the stronger complete research comparator.
Do not deploy the measured finer partition or nonlinear hybrid as a speed
improvement. Do not infer novelty from the fifth exponent, LLL, shared baby
steps, or polynomial-level collisions.

The next precise target is to choose a cover using total cost, including the
cost of discovering the cover. For a common baby length s, the arithmetic
list cost is s+sum ceil(K_i/s), with panel preparation and certificate checking
added. Reducing sum K_i while multiplying the number of panels can lose, as
this experiment demonstrates. A useful selective curve method needs a cheap
predictor of exceptional range compression, a bounded allowance for failed
attempts, and a new untouched comparison cohort. Optimizing the cover after
computing every expensive candidate is not a solution to generation cost.

The more ambitious mathematical question remains whether actual polynomial
levels can be compressed across many intervals beyond the uniform estimate,
with a complete count of groups and independently checked exclusions. That
question is open here. The present positive result is a strict certificate
separation and an internal batching improvement, with a measured explanation
of why their naive combination does not yet yield a useful new factorer.

A subsequent [fixed-degree calculation](factoring-degree-model.md) shows that
merely increasing degree does not improve the exponent certified by this same
uniform Taylor/determinant batching estimate. It changes no timed method and
is not a lower bound on factoring or actual curve-certificate sizes.
