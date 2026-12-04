# Native ECM scheduling validation protocol

Status: prospective bounded development protocol, 2026-12-04. No timings for
this cohort have been collected when this protocol is written. It follows the
[source-counter gate](factoring-ecm-planning-gate.md). This is a component cost
experiment, not a factoring-success benchmark or a novelty claim.

## Question and fixed variants

Does either of the two surviving source-model changes reduce complete native
ECM call time, with exact retained roots, allocation and failed-path recovery
included? Pin upstream GMP-ECM to commit
`8ea5e214fdf2f0ddf9415141b8dc039ed6f5874e` and archive SHA256
`32339eaedca0664e20049894821d030d04d3265703d262ab38dfe6e0e6af1494`.

Use the public `ecm_factor` API with parametrization 0, explicit sigma,
explicit B1/B2/S/k/NTT, and either forced base-two representation `-e` or
ordinary representation `-1`. The two fixed cells are:

| Cell | B1 | B2 requested | S | k | NTT | Candidate override |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| A | 11000 | 1900000 | 1 | 2 | off | baby sieve divisor 210 instead of its default |
| B | 1000000 | 1000000000 | -6 | 6 | on | giant progression count 12 instead of its default |

The candidate applies only to these exact parameter cells. All other root
choices and polynomial parameters stay at their incumbent values. Both
representations run the same prescribed change; ordinary arithmetic is a
counterfactual control, not a policy chosen from new timing outcomes. Record
actual d1,d2,i0,d,k,S and default/overridden root parameters.

The primary complete-time baseline links an unmodified upstream library. A
separate patched library provides phase profiling, root tracing and the
candidate override. The profiled baseline is not substituted for the untouched
primary baseline in performance ratios. Build flags and all source/configuration
hashes are frozen before timing.

## Fixed input and curve manifest

Complete-work moduli are `N=2^e-1` for e in {521,1279}. Certify both with the
Lucas-Lehmer recurrence outside timing. For each use sigma in {6,17,37}, both
cells and both representations: 24 configurations. Prime moduli deliberately
prevent proper-factor early exits; they measure the cost of completed work,
not practical factor discovery. Retain and report any errors or whole-modulus
outcomes rather than replacing the input or curve.

Separate untimed composite controls use `2^e-1` for e in {11,23,29,37,41} and
sigma in {6,17}. Record whether a control actually reaches an overridden path.
These controls may end in stage one. Untimed-only fault injection must therefore
exercise changed-path whole-modulus and error fallback if natural controls do
not. Synthetic controls are labelled and never included in measured results.

Before any timed run, compare every canonical baby/giant root array from the
profiled incumbent and candidate for all completed cohort configurations.
Use exact array comparison, retaining cryptographic digests and counts in the
record; temporary full arrays need not be committed. Also compare complete
outcomes from the unmodified and profiled incumbents. Every returned proper
factor must independently divide N and lie strictly between 1 and N.

## Cost boundary, planning and recovery

Whole-call time encloses initialization, parameter setup, factor search,
proper-factor validation, ECM-state and result-integer cleanup and any fallback.
Returned-GCD conversion to decimal is charged before its integer is cleared.
Input parsing, cohort construction, JSON output, and the lifetime of the parsed
inputs and returned decimal string are outside this common boundary. Record monotonic wall time and
process CPU time. Allocation and curve setup are included. Do not time root
tracing or record a successful-looking value after an error.

After an override has applied, a candidate error or a reported factor equal
to the whole modulus triggers a complete unchanged-baseline retry with the
original N, sigma and parameters. The retry uses the instrumented library with
the override disabled, so its instrumentation overhead is also charged. Charge
both attempts, including repeated stage one. A valid proper factor may be returned immediately. A normal no-factor
outcome remains a no-factor outcome. Report all branches and factors.

These are two fixed source-derived table entries, so online selection is a
constant-time predicate and lookup charged in the candidate. No optimizer is
run per curve. Separately measure the original bounded source-model enumeration
for these parameters if reporting the cost of rediscovering a reusable plan;
state that as optional offline acquisition, not hidden per-curve work. For a
reused acquired plan, report the break-even count only when the measured net
per-curve saving is positive. No planning cost can be amortized over unrelated
parameter cells.

Record finite-difference point storage from exact dimensions. These counts are
not peak process memory; report measured process peak RSS separately with its
platform units and limitations.

## Measurement sequence and stopping rules

1. Finish deterministic controls and freeze the full local build/harness/import
   closure, patch, input manifest, compiler and GMP configuration. Do not change
   frozen code or inputs after observing timings. Repairs require a new labelled
   freeze and explanation; original results remain intact.
2. Run three profiled incumbent repetitions per configuration. Measure baby
   initialization/generation, giant initialization/advancement, stage two and
   the complete call. Do not add nested phase times twice. Record failures.
3. A cell proceeds to paired comparison if at least one base-two configuration
   spends at least 2% of its median complete time in the root generator that
   changes. Otherwise park it under this headroom rule. This is a development
   decision heuristic, not a rigorous wall-time upper bound on possible gains.
4. For each eligible cell, run seven complete repetitions of the unmodified
   incumbent and candidate for every configuration, including its ordinary
   controls. Alternate AB/BA by configuration and repetition index. Run serially
   with no concurrent benchmark or build. Include one untimed warmup per variant
   and configuration, then retain every timed sample.
5. A practical lead survives only if an eligible base-two cell has at least a
   1.02 geometric-mean speedup in complete wall time, separately at both modulus
   sizes, and wins at least five of its six input/curve medians. Report CPU
   ratios, all ordinary controls, individual ratios and dispersion as well.
   Seven repeats and two moduli are a development gate, not a general efficacy
   study or a statistical population claim.

A complete call has a 60-second limit and each timed phase a 20-minute aggregate
budget. Report censored work and stop the affected cell on a limit; no timeout
is scored as zero or a completed loss/win. These are resource guards, not
additional tuning variables. Finish all uncensored predeclared configurations
unless a correctness failure stops the experiment. No post-hoc input replacement,
parameter enlargement, faster-only reporting or repeated retiming for a preferred
outcome is allowed.

## Deliverables and interpretation

Retain the immutable protocol, source and input freeze, deterministic control
results, every timing/failure record, aggregation script and untimed audit.
Compare sums of per-configuration medians and geometric means with their exact
definitions; do not mix those statistics. CI checks hashes, control results and
saved-record arithmetic without retiming or rebuilding host-specific timing
claims. A surviving lead would justify a separate composite/cofactor workload
study; this experiment alone does not establish a useful factoring algorithm.
