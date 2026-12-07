# Resident arithmetic diagnostic: prospective bounded protocol

This is a development diagnostic, not a complete factoring algorithm or a new
confirmation cohort. It tests whether removing preparation and transport alone
could plausibly close the measured gap while the existing arithmetic stays
unchanged. The input sets are the saved 80-input native coarse cohort and the
saved 24-input analytic-CF cohort. Their outcomes have already been examined.
No historical source, input, timing, or result is modified.

## Fixed inputs and arithmetic

The 80 coarse cases use `native_screen`'s exact selected physical rows. A checker
reconstructs these from the saved panel certificates and literal modulo-three
unit-pair masks. The 24 CF cases use the saved `cf_coalesced` preparations, checked
by the existing independent geometry and union checker. This is the variant
whose previous zero-preparation diagnostic cost 66.02 times FLINT. Every
historical factor, kernel status, reason and logical counter must agree with
the resident call. Factor labels are not passed to the native query.

The generated `factoring_resident_manifest.json` retains all 104 distinct
integers, rows, row hashes, exact expected kernel/FLINT outcomes and historical
artifact hashes. No case is selected or removed based on this diagnostic.

The resident method calls the unchanged C++ `zf::batch` with step 12 and alpha 2.
It retains all `Work` map allocation and counter increments. The comparison
uses the unchanged pinned FLINT 3.3.1 adapter, with eight tries, max_iters=2^20,
and seeds 1234567 and 89101112. There is no alternative word-arithmetic kernel,
GCD-batching policy, tuned baby budget, changed row order, or complete fallback
added to this diagnostic. An unresolved kernel remains unresolved, never a
successful factor search. All saved study kernels are expected to find factors.

## Clock boundary

Before either phase, parse and validate all rows and create persistent native
handles containing N and `vector<Row>`. Library loading, compilation, input
checking, row acquisition and storage, handle parsing/destruction, and output
JSON transport are excluded from the resident primary clock. This excludes
real work and therefore cannot establish a complete factoring win.

The resident wall/CPU clock encloses the unchanged kernel, all its temporary
allocations, its logical counters, strict proper-factor division, copying the
result into a fixed-capacity POD receipt, and destruction of the returned
factor/strings/Work map. Snapshot zero-initialization and storage, native input
handle lifetime, retained POD lifetime, and JSON/Python result construction are
outside. Returned factors fit unsigned long because this diagnostic rejects
non-64-bit Unix ABIs and N>=2^64. The wall interval includes the CPU-clock reads.
The result receipt is serialized after the clock stops.

FLINT's primary wall/CPU clock encloses the existing Python adapter call and
strict proper-factor verification, including per-query native random-state
allocation, seed initialization, arithmetic, cleanup and Python result creation.
Library loading is excluded. This asymmetry deliberately favors the resident
research kernel. It is an optimistic headroom comparison, not a matched
complete implementation comparison. Outer observed wrapper time is retained
as a diagnostic, including on failures, but is not the resident endpoint.

## Order, limits, and retention

There are exactly 5 repetitions x 104 inputs x 2 methods = 1,040 primary calls.
Within each repetition, inputs follow the saved manifest order: 80 coarse then
24 CF. Method order alternates by input index plus repetition. There are no
unrecorded warm-up query calls. Untimed correctness controls are recorded
separately and do not enter the endpoint.

The primary phase has a 30-second wall budget beginning immediately before its
first query. The phase budget includes journal/loop overhead conservatively.
Each call has a two-second limit, reduced to the phase time remaining. Native
calls have soft Python signal deadlines: cancellation may be delivered only
after C returns. Any over-limit sample is marked timeout even if it returns a
factor. An interruption after a native return may lack its inner duration;
outer observed time and the failure are retained. Once the phase budget is
exhausted, every unstarted planned query is retained as `budget_exhausted`.
Errors, timeouts, invalid factors, changed results/counters and unavailable
runtime dependencies must not become zero-time successes. A hard native crash
may end the process; the flushed journal prefix survives and no complete final
summary may be claimed from it. No discarded rerun is permitted.

After primary measurements, one separate instrumented resident call per input
forms a 104-call profile phase. It has its own 30-second budget and two-second
call limits. Thus planned counts are 1,040 primary and 104 profile calls, with
at most 60 seconds across their separate phase budgets, subject to the stated
soft native deadline. Profile results never enter primary ratios or gates.

## Profile integrity

The profiler inserts phase boundaries into a source-derived copy of the exact
frozen `batch` function. Helpers and arithmetic operations are unchanged. The
build records a hash of this deterministic generated source. The phases are
precheck, order/table generation, lookup preparation, giant traversal including
row powers, polynomial product/evaluation, and GCD/localization. A residual
phase contains receipt copying, factor verification, cleanup and outer clock
overhead. Its phase sum must equal its profiled total exactly.

The instrumented and ordinary functions must return identical complete kernel
outcomes and counters, first in untimed controls and then against each saved
expected outcome. The profile retains timer and dispatch overhead; its shares
are diagnostic, not valid overhead-free Amdahl bounds. In the earlier coarse
cohort, 40 exact-line exits, 39 order-GCD exits and one polynomial-GCD exit show
why late polynomial optimization alone may miss factor-discovery costs.

## Fixed endpoints and stop gates

Report each cohort separately, as well as the combined workload and fixed
size/balance strata. The main statistic is the ratio

    median of five complete resident workload totals
    / median of five complete FLINT workload totals.

It is not a sum of per-input medians. Also report per-input medians, ranges,
CPU totals, success/failure census and exit mechanisms. Any failed/missing query
makes that complete workload's ratio and gate unavailable; no failed query is
removed. Fresh geometric preprocessing is deliberately absent.

The predeclared development gate justifying a future fused N-only prototype
requires a resident/FLINT ratio <=0.5 and resident wins on at least 75% of input
medians, on the relevant complete cohort. The combined result does not override
a failed individual cohort. This reserves budget for acquisition and is a
heuristic research gate, not proof of future performance. A ratio >0.9 means
removing only interface/preparation cannot yield a 10% complete saving with this
unchanged arithmetic under comparable execution conditions. It does not rule
out a counter-free, batched-GCD, fused-arithmetic or otherwise different kernel.
Neither a diagnostic gate pass nor a restricted-stratum win is confirmation.

Any subsequent prototype needs a new prospective complete-cost experiment on
fresh factor-blind inputs. Discovery work, all failed probes, fallback, returned
result construction and checking must be charged. No such prototype or timing
is included in this cycle.

## Prospective evidence and independent audit

Before timing, commit this protocol, the new source, generated manifest and
untimed control record. Then capture an exclusive freeze artifact containing
the method commit, transitive local Python import closure, C++ kernel/common
headers, protocol and input hashes, generated profile hash, compiled binary,
compiler flags, GMP headers/libraries, pinned FLINT metadata and runtime version.
The primary run validates this freeze and refuses output overwrites. Every
primary/profile record is flushed to an append-only JSONL journal before final
JSON summarization. A separate post-run saved-record audit reconstructs input
order, retained outcomes, hashes, all totals and gates without retiming.
