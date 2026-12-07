# Frozen small-prime sieve results

The sieve reduces the number of retained levels, but its residue subgroups
increase the planned giant-step count. Modulo 3 gives no convincing improvement
on the complete certification workload. Its modest composite-workload gain comes
from one input recovered by an earlier order gcd. Modulo 15 is slower on both
complete workloads. These results do not establish a general practical advantage,
a new exponent, or novelty.

## 1. Fixed experiment and evidence

The protocol was committed as
`94058a1aa5ca2978f4b5863ca1e099efc106efa5`. The measured methods and correctness
controls were committed as `4d6e8cab90557c2acda01cd98f08ad9f90d57d16` before
the single timing run. See [the frozen protocol](factoring-sieved-protocol.md).

The fresh cohort has 16 integers of 25 to 39 bits: four exponents, each with
close balanced, separated balanced, prime, and unbalanced cases. Every research
method receives all 16 inputs. Three elementary references receive the fixed
12 composites. Algorithms receive N alone. Five complete repetitions rotate
method order and retain cohort order, producing 500 rows and 100 distinct
method/input queries.

All 500 queries completed. The independent audit checked the frozen manifest,
literal trial labels, raw ordering, full-workload totals and medians, and
regenerated all 100 distinct outcomes with matching fingerprints and diagnostics.
Its saved record matches the separate reviewer's audit byte for byte. The
5-second deadline included search and final verification. No timeout, failure,
rerun, discarded repetition, or width fallback occurred.

Search includes small-prime prechecks, geometry, all mask trials, subgroup
construction, order checks, polynomial operations, factor recovery, and any
fallback. Positive results receive the same proper-factor multiplication check.
Prime exclusions receive the corresponding independent coverage checker.
Imports, input construction, labels, diagnostics, hashing, and serialization
are outside the clock. The elementary references are not state-of-the-art
large-input factoring implementations.

Evidence files:

- [Raw records](checks/factoring_sieved_timings.raw.jsonl), SHA-256
  `a5cdc31792465a8cdf1e66e44ea20095547b6f423604613522efd3d9b7bee40d`.
- [Timing summary](checks/factoring_sieved_timings.json), SHA-256
  `7d3979693ab02062152ac64043ad5fa2d06cfa453d4ba28939baadf0c4c1ea6b`.
- [Independent audit](checks/factoring_sieved_timing_audit_results.json), SHA-256
  `5a0c2670be33f1b01553fcc659d7df6f1e94c199e3d7fe6d2a5fc29a32938525`.
  Its regenerated-outcome digest is
  `e3b6cfe2d6911b81af0a029098ca986f4a59008a0e7b538ab08d7a3495f1dfaf`.

## 2. Complete-workload times

Each entry below is the median of five sums over all 16 inputs, in milliseconds.
Stage medians are taken separately, so their sum need not equal the total median.
The range is the minimum and maximum complete-workload total among the five
repetitions, not an estimated confidence interval.

| Method | Search | Verification | Total | Total range |
|---|---:|---:|---:|---:|
| original global dyadic width | 20.3385 | 6.3011 | 26.7126 | 26.2562–27.5704 |
| sieve Q=1, matched wrapper | 20.1549 | 6.2834 | 26.3775 | 25.8338–27.0133 |
| sieve Q=3 | 19.5366 | 6.6321 | 26.1828 | 25.9148–26.6030 |
| sieve Q=15 | 25.2773 | 9.4443 | 34.7707 | 34.5168–34.8791 |

The Q=1 wrapper is the matched comparison for sieve effects. Its total divided
by Q=3's is 1.00744, less than a one-percent difference. Q=3 wins only two of
the five paired complete repetitions. Its verification workload is larger,
which offsets its smaller median search workload. The original-versus-wrapper
ratio is 1.01270; differences this small on these short workloads should not be
interpreted as a reliable implementation improvement. Q=15 takes 1.31819 times
the Q=1 total.

The fixed 12-composite workload includes final multiplication checks:

| Method | Median total, ms | Five-repetition range, ms |
|---|---:|---:|
| original global dyadic width | 11.7998 | 11.6375–12.6017 |
| sieve Q=1 | 11.7581 | 11.3502–12.0520 |
| sieve Q=3 | 10.7027 | 10.5110–10.9866 |
| sieve Q=15 | 13.5218 | 13.4063–13.6475 |
| odd trial division | 25.0319 | 24.9065–25.1726 |
| bounded Fermat, then trial | 12.4852 | 12.2702–12.7209 |
| bounded rho, then trial | 0.4656 | 0.4405–0.4824 |

Here Q=1/Q=3 is 1.09862, and Q=3 wins all five paired composite repetitions.
Q=15 takes 1.14999 times Q=1's total. Q=3 still takes 22.9856 times the bounded
rho reference's total. This aggregate gain must be read with the per-input
mechanism below.

## 3. Per-input results and the sole win

Ratios are Q=1's per-input median total divided by the indicated method's
per-input median. A ratio above one favors the sieve. The exponents and family
names identify the frozen inputs in the protocol.

| Exponent | Family | Q=1 / Q=3 | Q=1 / Q=15 |
|---:|---|---:|---:|
| 10 | close balanced | 0.9172 | 0.7930 |
| 10 | separated balanced | 0.9488 | 0.7936 |
| 10 | prime | 0.8430 | 0.5609 |
| 10 | unbalanced | 0.8952 | 0.6366 |
| 13 | close balanced | 0.9768 | 0.7891 |
| 13 | separated balanced | 0.9782 | 0.7824 |
| 13 | prime | 0.9449 | 0.5367 |
| 13 | unbalanced | 0.8754 | 0.6359 |
| 16 | close balanced | 0.9433 | 0.7267 |
| 16 | separated balanced | 0.9328 | 0.7447 |
| 16 | prime | 0.8862 | 0.6353 |
| 16 | unbalanced | 3.0623 | 2.7125 |
| 19 | close balanced | 0.9779 | 0.7642 |
| 19 | separated balanced | 0.9564 | 0.7485 |
| 19 | prime | 0.9840 | 0.7728 |
| 19 | unbalanced | 0.9803 | 0.8536 |

Both sieves win only one of the 16 per-input medians. On that input,
N=14312416201, Q=1 recovers the factor 853 through the polynomial-gcd stage.
Q=3 and Q=15 recover it while constructing the baby powers, after 72 gcd calls
including the initial base gcd. They therefore avoid the later polynomial work.

The changed exponent step explains this early exit. The order of 2^4 modulo
853 is 213, beyond Q=1's baby indices 1 through 209. The order of 2^12 modulo
853 is 71, within Q=3's indices 1 through 200, and

    gcd(2^(12*71)-1, 14312416201) = 853.

These are exact post-run arithmetic checks using the recovered factor, not
information supplied to an algorithm. This input demonstrates an incidental
order-gcd benefit of the changed step. It does not isolate a benefit from
removing inadmissible linear levels.

Across the 12 composites, Q=1's exit mechanisms are eight exact line collisions,
three polynomial gcds, and one order gcd. Q=3 and Q=15 have eight exact line
collisions, two polynomial gcds, and two order gcds. All four prime inputs use
complete prime exclusion. No policy used width fallback.

## 4. Where the expected saving went

The following deterministic counters sum once over each of the 16 inputs.
The baby and giant columns describe the planned per-query lists before early
exits. They are not a substitute for total runtime or for actual executed steps.

| Policy | Retained levels | Nonempty groups | Baby lengths | Giant bounds | Baby + giant |
|---|---:|---:|---:|---:|---:|
| Q=1 | 961173 | 241 | 2955 | 3106 | 6061 |
| Q=3 | 878725 | 646 | 2834 | 3311 | 6145 |
| Q=15 | 739384 | 2590 | 2600 | 4472 | 7072 |

Q=3 removes 8.58% of levels and Q=15 removes 23.07%. Splitting each accepted
residue into a separate progression raises the number of groups. The sum of
ceilings in the giant bound then outweighs the smaller baby lists: planned
baby-plus-giant entries rise by 1.39% and 16.68%, respectively.

The complete mask work is also charged. Q=3 performs 723 residue trials and
723 prime tests, admits 694 residues, and builds 646 nonempty groups. Q=15
performs 3615 residue trials and 7230 prime tests, admits 3316 residues, and
builds 2590 nonempty groups. The admitted-minus-nonempty differences retain
the work spent on empty short-row residues.

A separate exact replay of the physical rows explains the weak selectivity.
For Q=3, 220 of 241 rows admit every residue, representing 724452 of the
original 961173 levels. For Q=15, 211 rows admit every residue, representing
622576 levels. Even these unrestricted rows are split to enforce one common
step 4Q. The cheap mask is therefore followed by expensive representation
fragmentation on much of the workload.

## 5. Next proposal and proof obligations

A useful next target is a shared collision representation that keeps an
unrestricted row as one progression and represents filtered rows without
one independent subgroup per residue. Mixed exponent steps or translated
residue masks are candidate representations. Neither has been implemented
or measured by this experiment.

Simply running separate dense and filtered batches is not automatically an
improvement. It can pay for two baby tables and two polynomial searches.
A new construction must prove its total list and arithmetic costs, rather
than replace the fragmented group count by the unsplit row count on paper.
The required argument includes:

- complete coverage of all true factor levels, including boundary and carry terms;
- one explicit shared representation and its construction, memory, and mask costs;
- the actual baby and giant objects, with no independently rebuilt work hidden;
- prime-order conditions for every used step, with all failed probes and fallback charged;
- factor recovery and an independent negative-answer checker.

A separately frozen control should also isolate a bounded early order probe
from level filtering. That would test the mechanism responsible for the sole
current win without crediting it to the sieve. Its budgets and new cohort must
be chosen before measurement, not fitted to factor 853 or to this cohort.

The current outcome is useful as a falsification of the simple expansion
strategy: fewer retained levels do not ensure a cheaper shared search. It
supports investigating representation and fully charged acquisition costs.
It does not justify tuning Q on these results, changing the saved run, or
claiming a faster general factorer.
