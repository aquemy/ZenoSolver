# Inexpensive curve screening and progressive batching: frozen comparison

Fixed on 2026-12-03 before comparative timing. The prior global experiment is
development evidence, not the evaluation cohort for this follow-up. The new
methods and controls must be committed before timing. No policy is selected or
changed using the new timings.

## Complete policies

In this order, rotated cyclically across five repetitions:

1. `local_bsgs`: unchanged per-dyadic-panel shared search and width52 fallback.
2. `global_dyadic_width`: unchanged global minimum-width sharing on dyadic panels.
3. `progressive_dyadic`: consecutive dyadic panels in chunks of 1, 2, 4, 8, ...;
   prepare only the current chunk, share its arithmetic, stop on a proper factor.
   Fixed base two. Any unresolved order/base case restarts unchanged full width52.
4. `width_52`: unchanged complete width52 search.
5. `width_hyperbola`: unchanged thirteen-candidate LLL curve hybrid.
6. `width_cheap_hyperbola`: same width-first search, then four direct coefficient
   candidates with d in {1,2,4,8}. Round c to the closest coefficient in its
   required residue to cancel curvature; then round b likewise to cancel the
   slope. Center a within its residue. Intersect exact Taylor and rational cubic
   Bernstein enclosures. Rank candidates by enclosure integer-level count, width,
   coefficient bit size and coefficient tuple. Evaluate exactly one integer-curve
   range only if the best enclosure contains at most 52 integer levels. Otherwise
   bisect normally. No LLL, factor-aware dispatch or count oracle.
7. `odd_trial`: unchanged elementary reference.
8. `bounded_fermat_trial`: unchanged 4096 steps then trial.
9. `bounded_rho_trial`: unchanged constants 1..8, 4096 Floyd steps each, then trial.

Research methods 1..6 run on every input. References run on the twelve
predetermined composites. Every search receives only N. All positive results
use the same strict multiplication check. Research negatives require independent
complete-cover checking. Singleton, even and square handling stays explicit.
The candidate policy is heuristic and may miss certificates found by LLL.

## Fresh inputs

For e in {10,13,16,19}, let p=nextprime(2^e+1597), q=nextprime(2^e+2371),
where nextprime returns the least prime at least its argument. Families are
p*q, p*nextprime(3*2^(e-1)+1733), nextprime(p*q+2819), and
nextprime(2^(e//2)+263)*nextprime(2^(3*e//2)+947), in the order below.
The manifest is disjoint from all five preceding complete-search cohorts.
Generating it invokes no compared search.

| e | Family | N |
|---:|---|---:|
|10|close_balanced|8929747|
|10|separated_balanced|8573291|
|10|prime|8932589|
|10|unbalanced|10352347|
|13|close_balanced|103461497|
|13|separated_balanced|137357939|
|13|prime|103464323|
|13|unbalanced|173854771|
|16|close_balanced|4560550853|
|16|separated_balanced|6716786977|
|16|prime|4560553693|
|16|unbalanced|8741428133|
|19|close_balanced|276967328629|
|19|separated_balanced|414486779129|
|19|prime|276967331453|
|19|unbalanced|211259452309|

## Gates and measurement

Before timing, check the new enclosure against exact ranges and literal rational
values, candidate congruences, actual divisor recovery, complete search versus
trial division, actual low-order fallback and corrupted negative proofs. Require
normal and optimized Python deterministic records to agree.

Run five repetitions with a five-second deadline per search plus final check.
There are 660 queries. Include all preparation, screening, failed attempts,
modular and polynomial arithmetic, recovery, fallback and final verification.
Exclude imports, cohort labels, serialization, fingerprints and diagnostics.
Retain every original JSONL row, including failures/timeouts; incomplete workload
totals and their medians are null. Do not run concurrent CPU-heavy experiments.
No rerun or method repair based on speed. If correctness/accounting requires a
repair, retain the original evidence and document it before a new run.

Report medians of complete repetition totals, per-input wins and losses,
preparation and chunk counts, certificate attempts/closures and curve ranges.
Compare cheap curves with both width52 and the old curve policy, and progressive
sharing with both local and global sharing. Rho remains the practical reference.
Do not infer new complexity bounds, novelty, or large-input competitiveness from
small Python measurements. Preserve any null result.
