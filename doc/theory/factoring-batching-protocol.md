# Geometric-layer batching: frozen complete-search comparison

Fixed on 2026-12-03 before any comparative timings of these inputs. The question
is whether the exact width projection, followed by a checked baby-step/giant-step
prime-divisor search, improves complete factoring over the existing width52
search. Established linear-form factoring and fast polynomial arithmetic are
prior art. This experiment cannot establish novelty or a better general exponent.

## Inputs

For e in {10,14,18,22}, let p=nextprime(2^e+233) and
q=nextprime(2^e+617), where nextprime is the least prime at least its argument.
Use, in order:

- close_balanced: p*q;
- separated_balanced: p*nextprime(3*2^(e-1)+311);
- prime: nextprime(p*q+887);
- unbalanced: nextprime(2^(e//2)+109)*nextprime(2^(3*e//2)+227).

The manifest was generated without invoking any compared search. It has sixteen
distinct integers and is disjoint from the earlier peeling, selection and larger
confirmation cohorts. Every search receives N alone. Labels and construction
factors are for the independent evaluator only.

| e | Family | N |
|---:|---|---:|
| 10 | close_balanced | 2086163 |
| 10 | separated_balanced | 2325373 |
| 10 | prime | 2087051 |
| 10 | unbalanced | 4916851 |
| 14 | close_balanced | 282705809 |
| 14 | separated_balanced | 413630291 |
| 14 | prime | 282706727 |
| 14 | unbalanced | 501274537 |
| 18 | close_balanced | 68950318247 |
| 18 | separated_balanced | 103259517593 |
| 18 | prime | 68950319167 |
| 18 | unbalanced | 84691540963 |
| 22 | close_balanced | 17596011417199 |
| 22 | separated_balanced | 26391187895753 |
| 22 | prime | 17596011418099 |
| 22 | unbalanced | 18562849152503 |

## Algorithms and correctness

1. `layer_bsgs`: handle even numbers and squares, then visit the existing dyadic
   x intervals from 2 to floor(sqrt(N)), using modulus 2 and odd residue 1. For
   each non-singleton interval compute exact minimum width and invoke the
   checked-order layer BSGS kernel with the fixed base alpha=2. A proper factor
   is returned immediately. A checked exclusion rules out prime divisors in
   that panel. At the first unresolved base/order case, run the existing
   complete width52 search on the entire N, retaining and charging all earlier
   work. There is no tuned base schedule, label-dependent dispatch, or supplied
   factor. A singleton is checked by divisibility. All-negative coverage checks
   every dyadic interval and every prime-exclusion certificate.
2. `width_52`: unchanged complete left-first interval search and checker,
   default rank selector and fixed 52-layer cap.
3. `odd_trial`: existing exact odd trial division.
4. `bounded_fermat_trial`: existing 4,096-step Fermat search, then complete trial.
5. `bounded_rho_trial`: existing constants 1..8, 4,096 Floyd steps per constant,
   then complete trial.

The last three are imported unchanged from the confirmation experiment and are
measured only on the twelve predetermined composites. Both research searches
are measured on all sixteen inputs. References are elementary implementations,
not optimized modern factoring software.

Before timing, independently check all five searches on N=2..1024 against dense
trial division; check the frozen cohort; exercise low-order fallback, prime
powers, composite cofactors, full-modulus gcd collisions, signed exponents,
padded final blocks, malformed inputs, and corrupted certificates. Require
byte-identical deterministic records under normal and optimized Python. Negative
claims from the new kernel concern prime divisors only. No absence claim may
rely on a positive-result multiplication checker.

## Measurement

Use the confirmation harness's accounting with the fixed method order above:
five repetitions, cyclic method rotation by repetition, fixed input order,
and a 30-second deadline covering search plus final verification. Preload all
modules and generate/check labels before timing. Include all width computation,
order checks, powers, polynomial construction/evaluation, gcd localization,
internal checking, recovery, fallback and final verification. Record search,
final verification and their sum. All positive results use the same strict
proper-factor multiplication checker. Negative research results use their
complete certificate checker. Imports, cohort construction, labels, fingerprints,
diagnostics and serialization remain outside timing.

This produces 340 timed queries: 160 research and 180 elementary-reference rows.
Reuse the research rows in the twelve-composite comparison. Report per-repetition
sums and medians. Any failed or timed-out query makes its aggregate repetition
and median null; no failed row is dropped. Keep every raw row in an exclusively
created JSONL file and preserve diagnostic work, fallback usage and per-input
results. Do not run another CPU-intensive experiment concurrently.

The outcome must distinguish a conditional local square-root bound, a complete
fallback guarantee, and measured end-to-end performance. A speedup against
width52 does not by itself establish an advantage against factoring references.

## Reproduction

    python3 doc/theory/checks/factoring_batching_controls.py --output /tmp/batching-normal.json
    python3 -O doc/theory/checks/factoring_batching_controls.py --output /tmp/batching-optimized.json
    cmp /tmp/batching-normal.json /tmp/batching-optimized.json

After this protocol is committed and the correctness gates pass:

    python3 doc/theory/checks/factoring_batching_controls.py --timings --output doc/theory/checks/factoring_batching_timings.json

No comparative timing has been inspected at the time of registration. If an
implementation or accounting error requires a rerun, retain the original raw
records and disclose the correction without changing this cohort or method
choices in response to performance.

## Recorded implementation correction

The first run used Python dictionaries to recognize exact baby/giant matches.
Independent review after timing identified that worst-case dictionary lookup
was incompatible with the claimed deterministic cost bound. No correctness
failure was found. Sorted residue/index arrays with binary search replace the
lookup in both generator and verifier. Every original deterministic result,
fingerprint and work counter is unchanged; 514 adversarial-hash lookups are
added to kernel controls.

The unchanged cohort and five-repetition procedure were rerun into
`checks/factoring_batching_timings_sorted.json` and its corresponding raw JSONL.
The original timing files named above remain unchanged. The results report
uses the corrected run, explicitly retains the original, and does not choose
between them based on speed. There are no input, method-policy, base, budget,
fallback or measurement-accounting changes.
