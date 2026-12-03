# Arithmetic batching: verified results and remaining limits

The geometric search now has a substantially faster complete implementation on
one frozen cohort. Its main arithmetic mechanism is established linear-form
baby-step/giant-step search. This result does not establish a new factoring
exponent, literature novelty, or competitiveness with modern factoring software.

## The complete algorithm and its guarantee

The [layer kernel](factoring-layer-bsgs.md) converts K parallel width layers into
a modular collision problem of square-root list size. Product trees and exact
geometric polynomial evaluation avoid testing every pair. It checks the order
condition needed for safe collision handling, handles signed physical lines,
and can recover a proper factor even when N has repeated or more than two prime
factors. Negative certificates exclude **prime-divisor rows**, rather than all
possible composite-divisor rows.

The [complete wrapper](checks/factoring_batching_search.py) visits every original
dyadic interval through floor(sqrt(N)). It receives only N. A failed base/order
check restarts the existing complete width52 search, retaining all earlier work
in the cost. A negative result is checked by complete interval coverage and
independently recomputed arithmetic exclusions, or by the old complete width
certificate if fallback was used.

With fast integer arithmetic, successful order checks give a conditional
N^(1/4+o(1)) whole-search bit bound: each original panel has at most O(sqrt(N))
width levels. Packed polynomial operands are large and are charged by their bit
lengths. Python's integer multiplication is not assumed quasi-linear. The
fixed-base implementation retains the conservative general bound of its width
fallback, N^(1/3) times logarithmic factors. The quarter exponent is itself an
established factoring bound, and stronger deterministic bounds are known.

The concrete control N=2147483647 triggers the order failure at base two. Its
panel [2048,4095] has 1,024 levels, requiring 32 baby values, whereas beta=16
has order 31 modulo N. The wrapper correctly invokes width fallback and its
complete negative certificate verifies. No frozen timing input triggers this
fallback, so its cost is tested for correctness but not represented in the
reported timing medians.

## Frozen complete-cost measurement

The [protocol](factoring-batching-protocol.md) was committed as `ba65cd2` before
any comparative timing. It fixes sixteen new integers through 45 bits, four
input families, base two, the complete fallback, five repetitions, three
unchanged elementary references, and a deadline covering search plus checking.
The inputs are disjoint from the previous three complete-search cohorts.
An implementation correction replaced hash lookup by sorted comparison lookup
so the deterministic cost bound applies to the implementation. Inputs, methods,
base, budgets, fallback and timing rules stayed fixed. Both runs are retained;
the table below is the corrected run. All 340 corrected queries completed and
verified.

| Workload and method | Median checked total, seconds |
|---|---:|
| All 16: layer batching | 0.124441 |
| All 16: width52 | 2.905477 |
| Fixed 12 composites: layer batching | 0.047416 |
| Fixed 12 composites: width52 | 1.836828 |
| Fixed 12 composites: odd trial division | 0.180700 |
| Fixed 12 composites: bounded Fermat plus trial fallback | 0.091989 |
| Fixed 12 composites: bounded Pollard rho plus trial fallback | 0.001405 |

Each number is the median of five complete workload totals, not the sum of
per-input medians. Search and verification are timed separately in the raw
records. Imports, input construction, labels, fingerprints and serialization
are excluded. Every positive result uses the same proper-factor multiplication
check. Negative research results receive complete certificate verification.

On the all-input workload, batching is 23.35 times faster than width52; it wins
all sixteen per-input medians. The five totals range from 0.122521 to 0.128402
seconds for batching and 2.887639 to 2.925245 seconds for width52. On the twelve
composites, the aggregate gain over width is 38.74-fold.

Batching is 3.81 times faster than trial division and 1.94 times faster than the
bounded-Fermat reference in aggregate. These aggregate wins are concentrated:
it wins only four of twelve per-input medians against trial and two against
Fermat. The latter uses its complete trial fallback on six inputs in every
repetition, including the larger separated composites. This does not support
a claim of uniformly beating either method on the represented families.

Elementary Pollard rho is 33.75 times faster in aggregate and wins all twelve
per-input medians; it never invokes trial fallback on this cohort. A broader
practical factoring advantage therefore remains unestablished. These are small
Python controls, not a comparison with production factoring packages or a
performance extrapolation to cryptographic sizes.

These timings bundle exact width selection, modular batching and the narrower
prime-only exclusion contract. Auxiliary polynomial GCDs can find a factor
before its physical row enters the current panel. Therefore the measured gain
cannot be attributed solely to geometric pruning without a matched ablation.

The original hash-lookup run took 0.120201 seconds versus 2.874489 for width.
Review found no correctness problem, but Python dictionaries do not guarantee
worst-case lookup bounds for integer keys. Sorted arrays and binary search
replace them in both generator and verifier. All old deterministic results,
fingerprints and operation counters are unchanged. An additional 514-key
adversarial-hash control checks the new lookup. The corrected run preserves the
conclusion; it is reported instead of selecting the faster original run.

Retained evidence:

- [All timed queries and aggregate summaries](checks/factoring_batching_timings_sorted.json).
- [Original append-only timing rows](checks/factoring_batching_timings_sorted.raw.jsonl).
- [Original hash-lookup run, retained unchanged](checks/factoring_batching_timings.json)
  and [its raw rows](checks/factoring_batching_timings.raw.jsonl).
- [Complete-search deterministic controls](checks/factoring_batching_results.json).
- [Kernel arithmetic and certificate controls](checks/factoring_layer_bsgs_results.json).

## Correctness and independent review

The complete-search harness checks 5,183 searches, including every N=2..1024
and the frozen workload. Separate controls exercise the Mersenne fallback,
corrupt fallback proof, prime powers and composite cofactors. It rejects 50
invalid input calls and 65 corrupted complete-result cases. Normal and optimized
Python produce byte-identical records. The original and corrected timing records
were independently audited against those deterministic fingerprints and all
per-repetition totals were recomputed.

The local kernel controls include 8,925 signed layer queries and 27,720 suffix
panels, with independent literal prime-divisor oracles. Three thousand literal
polynomial convolutions, three thousand product-tree checks and 1,822 direct
geometric-evaluation comparisons exercise the shared fast arithmetic. The
proof checker does not trust the width optimizer or invoke the generator.
It still shares polynomial arithmetic with the generator, so this is not a
formally verified arithmetic library.

Independent review checked the prime-only contract, exact and padded collision
removal, full-modulus GCD localization and packed-coefficient carry bounds. It
caught a missing sqrt(2) constant in a draft area-to-width estimate; the corrected
bound is sqrt(8 area(T)/sqrt(3)), with no exponent or timing consequence. The
mathematical guarantees remain informal proofs plus exact bounded controls.

## Decision

Retain batching as the faster complete research comparator. Compact quadratic
root progressions are a useful [counting primitive](factoring-quadratic-layers.md),
but checking the same layers one by one cannot improve the factoring route.
The more promising structural question is whether nonlinear modular level
certificates can close large regions at low total cost, including all residue
contexts needed by a complete search. A local certificate or a constructed
separation family alone does not answer that global question.
