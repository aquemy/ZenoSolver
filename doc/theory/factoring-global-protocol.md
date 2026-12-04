# Global batching and hyperbola closure: frozen comparison

Fixed on 2026-12-03 before comparative timing. Test complete algorithms, not
only successful local certificates. Separate the effect of sharing arithmetic,
the panel partition, and minimum-width geometry. A separate curve hybrid tests
whether bounding the actual hyperbola helps after all failed attempts are paid.
Known global BSGS and small-root techniques remain the comparison; this protocol
cannot establish novelty or a new general factoring record.

## Inputs

For e in {10,13,16,19}, let p=nextprime(2^e+347), q=nextprime(2^e+811), where
nextprime returns the least prime at least its argument. The four ordered
families are p*q; p*nextprime(3*2^(e-1)+503); nextprime(p*q+1297); and
nextprime(2^(e//2)+157)*nextprime(2^(3*e//2)+389). They are called close_balanced,
separated_balanced, prime and unbalanced. The sixteen inputs have at most
39 bits and must be disjoint from all earlier complete-search cohorts.
They were generated without invoking any compared search. Every algorithm
receives N alone; labels and construction factors belong only to the evaluator.

| e | Family | N |
|---:|---|---:|
| 10 | close_balanced | 2535931 |
| 10 | separated_balanced | 2799547 |
| 10 | prime | 2537237 |
| 10 | unbalanced | 6333751 |
| 13 | close_balanced | 76910773 |
| 13 | separated_balanced | 109222349 |
| 13 | prime | 76912091 |
| 13 | unbalanced | 117003863 |
| 16 | close_balanced | 4372200953 |
| 16 | separated_balanced | 6511282493 |
| 16 | prime | 4372202287 |
| 16 | unbalanced | 7029822361 |
| 19 | close_balanced | 275504216569 |
| 19 | separated_balanced | 412881448853 |
| 19 | prime | 275504217883 |
| 19 | unbalanced | 180657342529 |

## Fixed algorithms

Use this order, with cyclic rotation by repetition:

1. `local_bsgs`: unchanged complete per-dyadic-panel layer batching with fixed
   base two and unchanged width52 fallback.
2. `global_dyadic_width`: one common baby table and giant polynomial across the
   same dyadic panels, each using exact minimum width. Set s=ceil(sqrt(S)),
   where S is the sum of layer counts. All geometry and setup precede batching
   and are charged. An order/base failure restarts width52 on the full N.
3. `global_fifth_width`: split each original dyadic interval of integer length L
   into P=min(ceil(N^(1/5)),L) bins with endpoints from floor(iL/P). Use the
   same global kernel and exact minimum width. Compute the fifth root exactly.
4. `global_fifth_coordinate`: identical partition and kernel, but use coordinate
   direction (1,0) throughout. This isolates the contribution of geometry.
5. `width_52`: unchanged complete left-first interval search and checker.
6. `width_hyperbola`: use the same M=2 residue, dyadic roots, left-first traversal
   and width52 closure first. After an unresolved width test, try the new
   fixed-dimensional quadratic Taylor-shear generator, with thirteen signed
   reduced-basis combinations and level cap 52, bounding integer coordinates
   on the actual hyperbola. Recover all factors along accepted curves. If it
   remains unresolved, bisect the interval exactly as width52. All failed LLL,
   range and recovery work is charged. No policy is tuned using these timings.
7. `odd_trial`: unchanged elementary odd trial division.
8. `bounded_fermat_trial`: unchanged 4,096-step Fermat plus complete trial fallback.
9. `bounded_rho_trial`: unchanged constants 1..8, 4,096 Floyd steps each, then trial.

Research algorithms 1..6 run on all sixteen inputs; references 7..9 run on the
twelve fixed composites. No supplied suffix, factor neighborhood, primality
label or factor-aware dispatch is allowed. The nonlinear algorithm may return
any proper factor. Negative results require full coverage and independent
certificate verification, not only a positive multiplication checker.

## Correctness gates and measurement

Before timing, require all research policies to agree with literal trial
factorization on N=2..256, along with prime powers, composite cofactors,
malformed inputs, corrupted negative covers, signed kernel lines, padded
collisions, and a real low-order fallback. Check the new local curve primitive
against literal divisibility and rational evaluation. Normal and optimized
Python must yield identical deterministic records. A bounded selected control
cohort checks complete integration without using timing results for policy choice.

Use five repetitions and a five-second deadline for each search plus its final
verification. Preload all modules and check evaluator labels before timing.
Time construction, geometry, all modular powers, order checks, polynomial
arithmetic, failed closure attempts, recovery, fallbacks and final verification.
Record search and verification separately. Imports, input construction,
fingerprints, diagnostic extraction and serialization are excluded. Positive
outcomes all use the same strict proper-factor multiplication check.

There are 660 timed queries: 480 research rows and 180 reference rows. Preserve
every raw JSONL row in an exclusively created file, including timeouts and
failures. A missing or failed query makes that method's aggregate repetition
and median null; never sum only successful inputs. Report per-input medians,
per-repetition workload totals, fallback use, layers, baby/giant sizes, geometry
and curve work. Do not run another CPU-heavy experiment concurrently.

Retain an original run if correctness or accounting requires a repair, disclose
the correction, and rerun the same cohort and policy. Do not change partitions,
constants, input families or budgets based on comparative timing.

## Decision criteria

A new bound must include all panels, residues, generation and negative checking.
The conditional fifth-exponent route is a geometric realization of established
global batching; an unresolved fixed base preserves the older fallback bound.
A speedup over our previous code is separate from a gain over rho or modern
factoring. Smaller certificates or fewer nodes do not establish faster search.
If hyperbola closure reduces nodes but loses total time, retain that negative
result and do not claim practical advantage. A broader novelty claim requires
an independent prior-art review beyond this experiment.
