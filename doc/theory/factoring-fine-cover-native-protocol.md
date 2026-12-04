# Prospective full-cost gate for the analytic continued-fraction cover

Status: protocol and implementation preparation. No measurements belong to this document. The method source, this protocol, native build metadata and the input manifest must be committed and checked before the first query on this cohort. Timing requires a separate explicit authorization after that freeze.

The question is whether the cheaper endpoint acquisition in [the CF cover](factoring-fine-cover-acquisition.md) survives complete factoring costs. This is a bounded practical gate, not a new exponent or novelty claim. Existing CF source and earlier evidence remain unchanged.

## Fixed methods and verification boundary

Every method receives only the integer N. Methods are fixed before measurement:

1. `cf_raw`: the frozen CF preparation, including its initial mask, followed by the existing native step-12 batch kernel.
2. `cf_coalesced`: the same paid preparation, then exact union of repeated step-4 physical forms, a newly paid modulo-3 unit-hyperbola mask, and the same native kernel.
3. `coarse_native`: unchanged `factoring_native_search.factor(N, screen=True)`.
4. `coarse_coalesced`: unchanged native screened preparation, including its original mask, followed by paid exact physical-form union, a new paid mask, and the native batch kernel.
5. `flint_brent`: the existing FLINT 3.3.1 `n_factor_pollard_brent` adapter, eight tries, cycle-doubling cap 2^20, seeds 1234567 and 89101112, no fallback.

CF wrappers use the existing prechecks for 2, 3, 5 and squares. Any unresolved research kernel invokes the unchanged complete `width_52`, `rank` fallback, fully inside the clock. The native coarse method retains its existing identical fallback. A failed bounded FLINT search remains unresolved. No method sees factors, bit-size strata, family names or sample indices.

Each complete query records search time and then verification time, with the sum as the primary complete time. Search includes acquisition, initial and repeated masks, merging, allocation, serialization into the native bridge, parsing its response, collision work, exact recovery, and fallback. Verification accepts a positive result only by strict integer bounds and exact multiplication/division. A negative result requires independent complete-certificate verification: CF physical coverage with `verify_cover`, independent endpoint-sweep union where applicable, literal modulo-3 unit-pair masks, then `verify_layer_union_exclusion`; fallback negatives use the existing independent width checker. The unchanged native coarse result uses its existing independent checker. The semiprime cohort should return positives, but the negative boundary is still defined and tested separately.

Full outcomes and all work counters are retained outside the timed region. An additional structural audit of positive preparations, if performed, is reported as an external diagnostic and is not represented as part of the timed positive check. There is no timing subtraction.

## Optimistic diagnostic, reported separately

Two extra rows per input, `cf_raw_zero_prep` and `cf_coalesced_zero_prep`, reuse one previously prepared CF record. Their clock begins before `finish_prepared`, includes the existing native bridge, native batching, fallback and the same result check, and excludes all preparation and merging. This is deliberately optimistic. It is not a complete algorithm, cannot enter the complete-method ranking, and must not be called a speedup over a complete factorer.

If even this diagnostic loses to FLINT, moving only CF geometry to native code while retaining this batch interface cannot close the observed gap. It does not rule out a different fused native algorithm that also removes transport, or a new arithmetic kernel. Any diagnostic preparation error is retained as a failed diagnostic; it cannot erase the complete-method query.

## Cohort fixed before search

`factoring_fine_cover_native_cohort.py` uses the fixed seed `zenosolver-cf-native-v1-2026-12-04` and SHA-256 counter draws. The manifest contains exactly 24 distinct products of distinct odd primes, at actual N bit lengths 24, 28, 32, 36, 40 and 44. Each size has two balanced and two unbalanced samples. Balanced prime bit lengths are size/2 and size-size/2; unbalanced lengths are size/4 and size-size/4. Draws whose product has the wrong bit length, repeated products, or equal primes are rejected. Trial division certifies the small generated primes independently of all tested methods. No closeness constraint, success screen or solver call is used to select inputs.

The manifest includes p and q solely as audit labels. They are stripped before dispatch. Before timing, regeneration, primality, multiplication and exact bit lengths must agree. Fresh inputs must be disjoint from every N identified by an integer or decimal-string `n`/`number` field, or the first integer of an eight-entry `panel` field, in previously committed factoring JSON artifacts at the recorded method commit; all such artifact hashes and the resulting old-input set digest are recorded. This conservative check includes result/control companions of old timing files. It does not claim every historical interactive input is known. Any collision rejects this fixed cohort rather than silently selecting a replacement seed after search.

## Execution, failures and summaries

Five repetitions are paired over the same 24 inputs. In repetition r, cyclically rotate the fixed five-entry complete-method order by r, then run the two diagnostics in their fixed order rotated by r modulo two; within each method use manifest order. Run serially in one process, with no concurrent research experiment. Imports, dependency setup, manifest validation, hashing and diagnostic preparation occur outside query clocks. No warm-up search on fresh inputs occurs. The diagnostic preparation is performed after all complete queries in each repetition, before the first diagnostic that needs it, and reused only within that repetition.

Each checked query has a 30-second wall deadline. Python uses a signal alarm; a native call may return late before Python handles it, so measured elapsed time above the deadline is still a timeout. While the process remains alive, every planned row is saved, including unavailable dependencies, timeouts, caught exceptions, unresolved outcomes and failed checks. An uncaught native process crash leaves an interrupted run: the recorded prefix remains evidence, unstarted rows are aborted, and no complete-workload ranking is issued. Missing dependencies have null times and are not ranked as zero. All serializable outcomes returned before a caught failure are retained with exact hashes in a separate outcome journal, flushed outside the query clock before that query record. An abrupt process crash can lose the currently unfinished query but not already flushed query/outcome records. There is no retry, hidden fallback, rerun after an error, selective omission or replacement of a slow input.

Primary totals are medians of the five whole-cohort workload totals. A method receives a total only when every planned query for that workload completed and verified. Also report per-input medians, paired wins, search/check decomposition, all failures, family/size strata, and charged acquisition/list/kernel/fallback counters. Diagnostic totals are under a separate key. Do not infer a general performance law or large-input exponent from these 24 inputs.

A positive practical gate requires the complete CF raw or coalesced method to beat the unchanged native coarse method in whole-cohort median time and in at least 13 of 24 per-input medians. A competitive gate additionally requires beating FLINT by both criteria. An internal raw-to-coalesced gain alone is insufficient. Failure against native coarse ends native-CF integration in this cycle. The optimistic diagnostics decide only whether a geometry-only port merits another proposal; they do not override failure of the complete method or authorize another measurement cycle.

## Source and build provenance

The driver records the method HEAD, exact local Python AST import closure (including lazy imports), all four native C++ source hashes, protocol and manifest hashes, both backend setup records and their digest, binary hashes, GMP and FLINT dependency/build information, Python and platform. All method sources, protocol and manifest must be tracked, equal to the recorded HEAD blobs, and have no staged or unstaged changes. Recheck the closure, HEAD, protocol, manifest and dependency metadata after the run. Auditors are not imported by the driver and do not form the method closure. The no-search `--freeze-only` command captures this metadata after the method commit. The subsequent run requires that artifact via `--freeze-input`, exact metadata agreement, and an unchanged HEAD through completion. The freeze artifact may be committed with the results afterward; it is already durable before the first query. Raw query and deduplicated full-outcome journals are append-only and flushed after every query; all artifacts refuse overwrite.

The existing native library and FLINT wheel are loaded before timing. No build, package installation or parameter tuning occurs during the run. Cross-platform replays require their own build metadata and cannot be represented as the original binary run.
