# Frozen small-prime sieve comparison

Status: fixed before implementation completion and before timings. The sieve
uses established discriminant tests; the experiment tests complete implementation
cost, not novelty or a new exponent.

## Question and fixed methods

Does filtering linear levels modulo small primes reduce shared arithmetic enough
to pay for subgroup construction, order checks and independent verification?

Research methods, in canonical order:
1. `global_dyadic_width`: unchanged existing global dyadic width implementation.
2. `sieve_q1`: new wrapper with no level filtering, to measure wrapper overhead.
3. `sieve_q3`: same wrapper, filter discriminant modulo 3, common level step 12.
4. `sieve_q15`: same wrapper, filter modulo 3 and 5, common level step 60.

All new wrappers first test small primes3 and 5 in the same order, regardless of Q.
All use the same dyadic panels and width directions, base2, original shared
kernel, and complete width52 fallback on unresolved order conditions. Enumerate
all allowed residues per panel. No adaptive Q selection or tuning after seeing
results. Preserve all zero-length and failed work in diagnostics.

References on the predetermined composites: existing `odd_trial`,
`bounded_fermat_trial` (4096 steps then trial), and `bounded_rho_trial`
(constants 1 through 8,4096 steps each then trial). These elementary references are
not state-of-the-art large-input factorers.

## Fresh fixed cohort

For e in (10,13,16,19), p=nextprime(2^e+3623), q=nextprime(2^e+4561):
- close_balanced: p*q;
- separated_balanced: p*nextprime(3*2^(e-1)+3911);
- prime: nextprime(p*q+5381);
- unbalanced: nextprime(2^(e//2)+587)*nextprime(2^(3e//2)+1699).

Here nextprime returns the first prime >= its argument. Frozen identities:

| e | close | separated | prime | unbalanced |
|---|---:|---:|---:|---:|
|10|25992559|25332401|25997941|21336311|
|13|150800497|191701157|150805883|343495631|
|16|4848257137|7069634371|4848262541|14312416201|
|19|279197883823|417242890271|279197889241|296086188583|

Confirm labels by independent trial division before timing and check disjointness
from the prior complete-comparison cohorts. Algorithms receive N alone.

## Measurement and audit

Commit methods and correctness controls before running timings. Use five complete
repetitions, rotating canonical method order left by repetition index. Within a
method preserve cohort order. All four research methods receive all 16 inputs;
references receive the fixed 12 composites: 500 queries in total.

A 5 second per-query deadline covers search plus final verification. Report search,
verification and total separately. Include small-prime tests, geometry, every
mask trial, subgroup construction, failed probes, order tests, polynomial work,
factor recovery, fallback and verification. Exclude imports, cohort generation,
labels, diagnostics, hashing and output serialization. No warmup, discarded
repetition, silent rerun or timeout exclusion. Write append-only raw JSONL and
refuse to overwrite timing outputs. On failure retain the row and suppress its
incomplete workload median; repair/retest requires a separately disclosed round.

Primary summary: median of five summed complete-workload totals, both all-input
certification and fixed-composite practical workloads. Also report per-input
wins, fallback frequencies, and subgroup/level/list sizes. All positive products
must check; all negative outcomes use the corresponding independent checker.
Audit raw order, labels, counts, arithmetic totals and medians independently,
then regenerate each distinct completed outcome and diagnostics without retiming.
No benchmark interpretation before this audit passes. CI reproduces controls
and audits saved evidence; it never collects replacement timings.
