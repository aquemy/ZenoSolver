# Direct cover, implicit product, and ECM planning results

The completed bounded cycle establishes useful exact constructions and sharper
cost limits, but **no new competitive complete factorer**. Both direct-cover
implementations fail their declared construction-cost promotion gates. The
implicit product has a paid-pattern bound, while the ECM source model shows
little ordinary-arithmetic headroom.

All mathematical statements here are informal proofs with separate finite
controls. No Lean formalization, factoring exponent improvement, or literature
priority is claimed. Work continues on the dedicated `research/factoring`
branch and [draft PR 157](https://github.com/aquemy/ZenoSolver/pull/157).

## 1. Direct complete-cover optimization

The [theory note](factoring-global-cover-theory.md) defines a common endpoint
grid, normal family D and baby length H. Before coalescing, each panel contributes one raw step-4 physical row.
The modulo-three mask splits it into zero, one or two nonempty step-12
progressions; the proxy charges one raw row plus their giant counts. Restricting an interval cannot
increase that cost. Therefore reach is monotone and supports binary search.

Two algorithms are checked:

- An exact shortest-path DP minimizes the additive panel proxy on the fixed
  grid and D. It does not optimize globally coalesced rows or wall time.
- At a fixed per-panel cost cap, farthest-reach greedy minimizes the number of
  panels. It need not minimize their sum of actual costs. Trying several caps
  costs every query in every trial, including failed trials.

Actual arithmetic examples violate both Monge quadrangle inequalities, so
interval geometry alone does not justify the hoped-for generic DP shortcut.
An independent checker reconstructs the supplied physical cover and its rows.
A separate deterministic replay checks the declared policy and work counters.
A valid geometric cover is not an arithmetic certificate excluding factors.

### First fixed development cohort

The [protocol](factoring-global-cover-protocol.md) fixes 18 public-seed integers,
three each at 16,20,24,28,32,36 bits, with only divisibility by 2,3,5 and perfect
squares rejected. These are not a semiprime or application benchmark. Three
repetitions give 216 timed construction runs and 54 timed complete incumbent runs.
Every timed construction includes checking; every incumbent result is checked.

| Method | Total proxy | Construction plus checking, ms | Inputs with construction faster than complete incumbent |
| --- | ---: | ---: | ---: |
| Coarse cover | 3123 | 5.199 | 8/18 |
| Coalesced coarse | 2738 | 5.517 | 7/18 |
| Exact grid DP | 2662 | 852.480 | 0/18 |
| Reach portfolio | 2826 | 147.013 | 0/18 |
| Complete screened incumbent | not this diagnostic | 9.551 | not applicable |

Times are **sums of per-input medians**, not a median of workload totals.
The proxy counts raw physical families and baby/giant list entries at fixed H;
it is not a calibrated time model. Coalescing still pays for and checks its
original panels. It can discard empty rows; the DP's additive cost retains its
unit panel charge even when a row is empty.

The exact proxy falls 14.761%, but cheap coarse union supplies 83.514% of that
reduction. For one pass over the 18 inputs, the DP evaluates 48,295 interval-direction
combinations; reach still evaluates 8,036. Both lose even before charging their downstream
factoring arithmetic. The first promotion gate fails.

Data and source pins: [saved first cohort](checks/factoring_global_cover_results.json).
Its original audit pins a named subset of sources. The supplemental
[cycle manifest](checks/factoring_cover_cycle_manifest.json) and
[auditor](checks/factoring_cover_cycle_audit.py) add a complete static
local-import closure after the runs,
check all pre-existing dependencies against the starting commit, and replay
both negative and positive incumbent outcomes. This additional provenance was
not captured prospectively and is not described as if it were.

### A separately specified inexpensive-query follow-up

The initial implementation reconstructs rational vertices for every direction.
An exact integer formula removes that overhead. Signed floor/ceiling divisions
at the same three vertices give identical bounds, including singleton panels.
The fixed-policy variant preserves all original choices and counters. A second
variant tries powers-of-two caps through the whole-interval cost, plus that
cost, charging this initial query and all candidate attempts.

The [follow-up protocol](factoring-global-cover-fast-protocol.md) was fixed
before its fresh seed-2026120402 cohort. The bit grid and exclusions are the
same; these are new inputs and a separate development experiment.

| Method | Total proxy | Construction plus checking, ms | Inputs with construction faster than complete incumbent |
| --- | ---: | ---: | ---: |
| Original reach | 2802 | 136.456 | 0/18 |
| Integer reach, fixed caps | 2802 | 19.492 | 1/18 |
| Integer reach, adaptive caps | 2691 | 21.405 | 1/18 |
| Coalesced coarse | 2729 | 5.043 | 11/18 |
| Complete screened incumbent | not this diagnostic | 8.953 | not applicable |

The exact implementation ablation gives a 7.0007-fold construction improvement.
The adaptive proxy is only 1.3925% below cheap coalescing and wins that proxy
on 7/18 inputs. Its construction alone costs 2.3907 times the complete
incumbent workload and is faster on only one input. It therefore fails both
conditions of the follow-up promotion gate. No kernel integration or native
port is justified by this test. The integer projection routine is retained
as an exact research primitive.

Data: [saved follow-up](checks/factoring_global_cover_fast_experiment_results.json).
The two cohorts must not be combined as a performance trend. All timings are
small local Python development measurements, not comparison with FLINT,
GMP-ECM or a state-of-the-art general factorer.

### Why this grid cannot produce a better exponent

The current grid has only dyadic boundaries and their midpoints. A mandatory
unsplit atom has its left endpoint between sqrt(N)/8 and sqrt(N)/4 and real
lattice width proportional to sqrt(N).
After endpoint rounding and the modulo-three mask, one covering certificate
still retains more than sqrt(N)/96-1 levels. Thus, for every H,

    H + sum ceil(K_i/H) >= H + S/H >= 2 sqrt(S) = Omega(N^(1/4)).

The [proof](factoring-global-cover-theory.md#7-a-quarter-exponent-floor-for-the-current-endpoint-grid)
allows every primitive direction, not only the tested finite D, and survives
exact row union. It applies to full scheduled lists for these triangle-range
certificates. It is not a factoring lower bound, a wall-time bound, or a
bound on early successful exits. A mesh whose refinement grows with N,
stronger cheaply acquired support, or different shared arithmetic can escape
its assumptions. Existing fifth-root partition work remains the comparator.

## 2. A product recurrence with acquisition and recovery charged

The [periodic-strip note](factoring-implicit-product-gate.md) gives a concrete
positive construction. For

    e(i)=floor((a*i+b+w)/m)-floor((a*i+b)/m),  0<=w<=m,

the support repeats with period p=m/gcd(a,m). After acquiring R occupied
positions in a period, q repetitions can be handled by polynomial blocks in
soft-O(R+sqrt(R*q)) arithmetic work, with bit costs stated separately. The
pattern acquisition and localization of a whole-modulus GCD are included.
For an unrepeated prefix the stated method retains its explicit-support cost.

This uses established polynomial blocking. It must beat both explicit
selected products and the stronger whole-progression product comparator,
which can find a useful factor outside the strip as well. No complete family
of factoring panels satisfying that stronger gate was established here.
The tempting direct replacement of floor sums by products fails to close on
fixed-degree states and can create invalid modular division; the note gives
an explicit numerator=denominator=0 modulo 15 example. This is a limit of
that proposed recurrence, not a lower bound on all product algorithms.

## 3. Reusable ECM planning has a narrow remaining target

The [source audit](factoring-ecm-planning-gate.md) pins the accessible GMP-ECM
7.0.6 source import and verifies actual parameter selection against compiled
upstream code. Access to the official development endpoint was blocked, so
no equivalence to its current tip is assumed.

The existing stage already shares the baby polynomial and final evaluation
across all giant blocks. Permuting equal blocks does not change its
polynomial call dimensions or counts. That proposed optimizer has no saving
in the declared arithmetic-call model.

A narrower bounded search preserves exact retained root labels while changing
the finite-difference progressions used to generate them. Across twenty
parameter/mode configurations for each source inversion price:

- Ordinary price M+6I: maximum 1.6089% reduction in combined root-generation
  counters, requiring more finite-difference storage. No improvement remains
  if each generator's storage cannot grow.
- Base-two price M+18I: maximum 11.2320% reduction; maximum 0.9061% without
  additional finite-difference storage.

These are **source-counter model reductions**, not ECM speedups. They omit
unchanged polynomial work and stage one, and do not calibrate the inversion
price. Changed initialization can have different intermediate GCD failures;
a future implementation would need localization or fallback and complete
cost accounting. This supports at most a narrow native base-two validation,
starting by measuring the root generator's share of complete time. It does
not justify another broad planning layer.

## 4. Validation and decision

All new controls pass normally and with Python assertions disabled:

- Cover: 79 small inputs, 316 verified covers, 2,609 enumerated partitions,
  215 budget-frontier cases, 395 capped-greedy cases, 11,213 literal lattice
  points, and 15 malformed/corrupt covers rejected.
- Integer query: 10,296 independent rational/integer comparisons, including
  2,952 singleton and 1,872 above-64-bit cases; 87 fixed-policy equivalences
  and 87 independently reconstructed adaptive policies.
- Product: 37,740 decompositions, 32,040 polynomial checks, and 5,124
  whole-modulus localizations, including composite-ring/nonunit cases.
- ECM: 1,916 mathematical/stream checks plus 20 comparisons with compiled
  pinned upstream parameter selection.
- Both saved construction cohorts replay exactly. The supplemental cycle
  audit also checks the full static Python dependency closure and regenerates
  36 incumbent outcomes, including negative results. No timings are rerun by
  the audits. Its manifest is explicitly retrospective.

The bounded cycle is complete. Retain the exact integer projection primitive,
the paid periodic-product construction and the precise coverage/cost limits.
Do not promote the tested direct-cover planners. General ECM block planning
is also parked; only the stated narrow source-counter candidate survives as
a proposal requiring native validation.

The unresolved standalone target is now more specific: generate useful fine
breakpoints or small repeated supports without paying for the large family
one hoped to compress. A future proposal must change that acquisition cost
or the arithmetic list model. Re-running this fixed-grid DP, enlarging its
constant normal box, or porting it alone does not address the proved grid
limit. The original goal of a novel useful complete factorer remains open.
