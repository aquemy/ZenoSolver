# E20, the price bound on the instance's central flights: what zeno certifies with it, and what it costs

## The question

E18 classified the 6,718 fastest points and gaps that `zeno` left uncertified on 4,680 crossed
instances. For 539 of them (class b2, 8%) the linear program of Proposition 3.8 proves the bound on
the instance's own central table and not on the least table that the hub triangles (T) allow, which
is the table on which both checkers verify the kind `price`: 290 are fastest points (37% of the
uncertified fastest points) and 445 are in the cells with t = p + 1. E18's forecast: with those
items closed, whole fronts certified would go from 75% to 83%, and from 76% to 91% on the map family.

`zeno` now solves the linear program of the prices on the instance's table for the gaps and the
fastest point that the least table leaves open (switch `price-central`), keeps the central flights
that the bounds rely on, and writes them in the certificate. Both checkers verify a bound of the
new kind `price-central` on the listed flights: the listed duration for a listed pair of cities,
the least duration that (T) allows for the others. By Theorem 8.13 of `doc/theory/exact-front.md`
(in Lean, `CentralCert.checkPrice_sound_listed`), an accepted certificate states the front for
every central table that agrees with the listed flights and satisfies the listed assumptions.

E20 measures the solver before and after on the same instances: how many items of class b2 are
certified now, how many whole fronts against E18's forecast, which central flights the certificates
list and how large they get, whether anything certified now contradicts the flow model of all
plans, and what the change costs in run time.

## Design

Written after two pilots (2 and 12 draws per cell, n ≤ 4) and before the run. `run.py` holds the
same constants.

**The two arms.** *Before*: E15's command with `--switches price-central=off`, the solver as it
was: the price bound on the least table only. *After*: E15's command, `zeno -n N -t T -p P -d FILE
--threads 1 --refine-seconds 10 --stats-json STATS --certificate CERT`. Both arms run on every
instance, one after the other in the same worker process, so that they see the same load. An *item*
is the fastest point or a gap of a front, as in E18; it is *certified* when `zeno` says so in its
statistics.

**A. E18's instances.** Its cells, seeds and draws (`E18_gap_diagnosis/run.py`, imported,
unchanged): 3,000 random tables (`ns-crossed`, n = 2 to 6) and 1,680 maps
(`asymmetric-between-hubs`, n = 2 to 4), p in 2, 3, 4 and t − p in 1 to 4. The class of every item
that is uncertified before is read from E18's committed `items.csv` (nothing of E18 is run again or
changed). The *before* arm is the solver of E19, which certifies every item of class b1: it must
leave uncertified exactly E18's items of the other classes. Reported: the items of each class
certified after; for class b2 by family, by position, by t − p and by n; the items of class b2 that
remain and why; the whole fronts certified by family, beside E18's forecast; the central flights
that the certificates list.

**B. E15's crossed cells.** Both crossed families, the 224 cells of E15's grid (n in 2, 3, 4, 5, 6,
8, 12; p in 1, 2, 3, 4, 6; t = p + r for r in 0, 1, 2, 3, 4, 6, and t = 2p, 3p), 100 draws per cell:
44,800 instances. Reported, before and after: the fronts, the fastest points and the gaps
certified, overall and by family, n, p and t − p; the wall-clock seconds of one run per instance
(median and 95% quantile); the time spent in the programs on the instance's table. E15's to E19's
committed results are not touched.

**The central flights listed.** A certificate that uses the kind lists the flights its plans fly
and those its bounds rely on. The solver finds the latter by dropping, pair after pair in their
order, every pair of cities without which all the bounds of the kind still verify
(`zeno::evaluatePrice` on the remaining flights). The alternative is to list the whole table: n(n −
1)/2 lines whatever the bounds use, and a statement about the instance's table alone. Reported, on
the certificates that use the kind: the flights listed against the pairs of cities, those listed for
the bounds alone, the certificates that list every pair, the size of the certificates in bytes
beside the others, and the time of both checkers on them.

**C. Mutants.** 300 certificates drawn (seed 0) among those of part A that use the kind
`price-central` and that both checkers accept. On each:

- E8's seven mutations (`E8_certificates/run.py`, imported), and the token `T` removed;
- three on the prices of one use of the kind, drawn at random: all its prices removed, its
  denominator doubled, every price halved;
- one use of the kind renamed `price` (the same prices, verified on the least table);
- four on the listed flights: an entry removed, a listed duration lowered to the least one that
  (T) allows, lowered below it, the block removed.

A mutant of the prices or of the kind must be rejected exactly when `zeno::evaluatePrice` on the
mutated certificate (`price_verify_listed.cpp`, which is linked to the solver's library and
searches nothing) no longer reaches the cost of the point before the gap, or no longer rules out
the level. A mutant of the listed flights must be rejected when a plan flies the changed pair, when
the duration is below what (T) allows, or when a use of the kind no longer reaches its target on
the mutated flights; without the block, always. A mutant that need not be rejected (the bound still
holds for the table the mutant states) may be accepted.

**Checkers.** `zeno check` and the Lean `zeno-check` on every certificate of the *after* arm, in
parts A and B (E15's rule: a checker that does not finish within 120 s is counted apart, and is
not a rejection), and on every mutant. The two must give the same verdict.

**Pass.** On every instance where neither run reached `--refine-seconds`, the two arms have the
same points and no item certified before is uncertified after (the instances that reached the
limit are counted apart, as in E19). No item certified after is in E18's class a (the flow model of
all plans has a better plan: a contradiction), and none is in a class where E18's program on the
instance's table does not prove the bound (c, d). `zeno` writes a certificate whenever it reports a
front exact, and no checker rejects one. The checkers agree on every certificate and every mutant,
and none accepts a mutant that must be rejected. No instance fails. The shares, the sizes and the
times are measurements.

**Limits.** 4 worker processes, one `zeno` thread, `--refine-seconds 10`, 300 s per run. Every
finished cell is kept in `build/experiments/E20_price_central/`, so an interrupted run resumes.
The times are those of a shared machine.

**Added after a first full run**, which is not the committed one. It failed its criterion: on 42
instances of part B, all with 12 cities, `zeno` reported the front exact and wrote a certificate
that both checkers rejected ("the price-central bound needs a central block"). There the program of
the least table had stopped at its work limit on a gap, and the program of the instance's table
found prices that verify on the least table as well; the search for the flights to list then
dropped every pair, and the certificate had a bound of the kind `price-central` and no block.
The solver now evaluates the prices of the second program on the least table first, and states
such a bound as `price` (`src/zeno/ns.cpp`). The checkers needed no change: they had rejected the
42 certificates. The whole experiment was run again on the corrected binary, on 3 processes; the
numbers below are those of that second run. On part A the two runs agree on every count.

## Results

The tables are in `../results/E20_price_central/tables.md`, the items of part A in `items.csv` and the cells of part B in `cells.csv`, all written by `run.py`; the numbers below are theirs.

The run passed: 0 contradictions, 0 problems, 0 certificates rejected, 0 mutants accepted that must be rejected, 0 mutants on which the checkers disagree, no instance failed.

**A. E18's instances.** The *before* arm leaves uncertified exactly E18's 3,031 items of the classes other than b1 (0 differences with its `items.csv`).

| E18's class of the item | Items | Certified after |
|---|---|---|
| b2: prices on the instance's table only | 539 | 539 (100%) |
| a: a plan is missing | 344 | 0 |
| c: beyond the fractional model | 2,112 | 0 |
| d: undecided | 36 | 0 |

Every item of class b2 is certified: 290 fastest points, 103 first gaps and 146 later gaps; 445 of them at t = p + 1. Nothing is certified in a class where E18's program on the instance's table does not prove the bound, and nothing where the flow model has a better plan.

| Whole fronts certified | `ns-crossed` (3,000) | `asymmetric-between-hubs` (1,680) | both (4,680) |
|---|---|---|---|
| before (E19's result) | 2,218 (74%) | 1,284 (76%) | 3,502 (75%) |
| E18's forecast: the best prices, also on the instance's central table | 2,355 (78%) | 1,521 (91%) | 3,876 (83%) |
| after | 2,355 (78%) | 1,521 (91%) | 3,876 (83%) |

The fastest point is certified on 4,494 (96%) of these instances (90% before) and 87% of the gaps are (85% before).

**The central flights listed.** 374 certificates of part A use the kind, for 486 bounds (1 per certificate at the median, 7 at most). They list 737 central flights of the 1,992 pairs of cities of their instances (37%), 285 of them for the bounds alone; 84 certificates list every pair.

| n | Certificates with `price-central` | Flights listed | Pairs of cities | Listed for the bounds alone | Certificates that list every pair | Flights per certificate, largest |
|---|---|---|---|---|---|---|
| 2 | 66 | 66 | 66 | 13 | 66 | 1 |
| 3 | 121 | 207 | 363 | 68 | 17 | 3 |
| 4 | 118 | 296 | 708 | 84 | 1 | 6 |
| 5 | 36 | 81 | 360 | 50 | 0 | 6 |
| 6 | 33 | 87 | 495 | 70 | 0 | 7 |

On E15's cells, 2,373 certificates use the kind and list 11,542 flights of 59,357 pairs (19%); n = 2: 143 of 143, 1 at most; n = 3: 439 of 777, 3 at most; n = 4: 786 of 1860, 6 at most; n = 5: 1198 of 3520, 9 at most; n = 6: 1582 of 5625, 12 at most; n = 8: 2200 of 10472, 19 at most; n = 12: 5194 of 36960, 36 at most. 183 of them list every pair.
A certificate with the kind has 1,046 bytes at the median in part A (566 for the others) and 2,341 in part B (594; largest 28,938 and 54,077): a listed flight is one line of three numbers. The Lean checker takes 41.6 ms at the median on such a certificate of part B, 68.2 at the 95% quantile and 0.4 s at most (the others: 39.9, 55.2 ms and 0.7 s); `zeno check` 4.5 ms and 162.8 ms at most.

**B. E15's crossed cells.** 44,800 instances.

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after |
|---|---|---|---|---|---|---|---|
| all | 44,800 | 34,040 (76%) | 36,455 (81%) | 91% | 94% | 79% | 83% |
| two planes or more | 36,400 | 25,640 (70%) | 28,055 (77%) | 88% | 93% | 71% | 76% |
| `ns-crossed` | 22,400 | 17,849 (80%) | 18,499 (83%) | 95% | 97% | 82% | 83% |
| `asymmetric-between-hubs` | 22,400 | 16,191 (72%) | 17,956 (80%) | 86% | 92% | 77% | 83% |
| t − p = 0 | 7,000 | 7,000 (100%) | 7,000 (100%) | 100% | 100% | 100% | 100% |
| t − p = 1 | 7,000 | 4,828 (69%) | 6,554 (94%) | 83% | 100% | 86% | 98% |
| t − p = 2 | 7,000 | 4,714 (67%) | 4,935 (70%) | 78% | 80% | 88% | 90% |
| t − p = 3 | 7,000 | 4,875 (70%) | 5,092 (73%) | 89% | 92% | 84% | 87% |
| t − p = 4 | 7,000 | 5,268 (75%) | 5,455 (78%) | 92% | 94% | 86% | 89% |
| t − p = 6 | 7,000 | 5,451 (78%) | 5,509 (79%) | 97% | 97% | 78% | 79% |
| t − p = 8 | 1,400 | 976 (70%) | 979 (70%) | 100% | 100% | 46% | 47% |
| t − p = 12 | 1,400 | 928 (66%) | 931 (66%) | 100% | 100% | 29% | 29% |
| n = 2 | 6,400 | 5,726 (89%) | 5,869 (92%) | 94% | 96% | 93% | 93% |
| n = 3 | 6,400 | 5,323 (83%) | 5,582 (87%) | 92% | 96% | 89% | 90% |
| n = 4 | 6,400 | 4,959 (77%) | 5,270 (82%) | 91% | 95% | 86% | 87% |
| n = 5 | 6,400 | 4,786 (75%) | 5,138 (80%) | 91% | 95% | 84% | 85% |
| n = 6 | 6,400 | 4,696 (73%) | 5,071 (79%) | 90% | 94% | 83% | 85% |
| n = 8 | 6,400 | 4,490 (70%) | 4,864 (76%) | 89% | 93% | 78% | 80% |
| n = 12 | 6,400 | 4,060 (63%) | 4,661 (73%) | 86% | 91% | 65% | 75% |
| `asymmetric-between-hubs`, t − p = 1 | 3,500 | 2,087 (60%) | 3,344 (96%) | 76% | 100% | 80% | 98% |
| `ns-crossed`, t − p = 1 | 3,500 | 2,741 (78%) | 3,210 (92%) | 90% | 100% | 93% | 97% |

**Time.** One run per arm, 3 processes, a shared machine.

| ms per instance | Median, before | after | 95% quantile, before | after |
|---|---|---|---|---|
| E18's instances | 6.6 | 6.7 | 17 | 17 |
| E15's crossed cells | 5.0 | 5.0 | 659 | 724 |
| n = 12 | 12.9 | 13.8 | 10012 | 10013 |
| n = 8 | 6.7 | 7.0 | 1829 | 1834 |

The programs on the instance's table ran on 8,191 of the 44,800 instances of part B, for 27,146 gaps and 3,731 fastest points, and certified 5,872 and 1,640 with the kind `price-central` (9,804,638 pivots, 16,543 verified evaluations, and 256,036 more to choose the flights). They took 473 s in all, of 13368 s for the runs of the arm (12891 s before): 6.5 ms per instance at the 95% quantile and 1.76 s at most. In part A they took 0.30 s in all.

**Checkers and mutants.** `zeno check` and the Lean `zeno-check` accept all 3,876 certificates of part A; of the 36,455 of part B, `zeno check` accepts 36,455 (rejected: 0, unfinished: 0) and the Lean checker 36,455 (rejected: 0, unfinished within 120 s: 0). No front is reported exact without a certificate. Of 3,958 mutants of 300 certificates that use the kind, the 3,470 that must be rejected are rejected by both checkers, and the checkers agree on every mutant.

| Mutation | Mutants | Must be rejected | Rejected by `zeno check` | Rejected by Lean `zeno-check` |
|---|---|---|---|---|
| as-price | 300 | 300 | 300 | 300 |
| block-removed | 300 | 300 | 300 | 300 |
| change-passenger | 83 | 83 | 83 | 83 |
| double-denominator | 300 | 96 | 96 | 96 |
| drop-T | 300 | 300 | 300 | 300 |
| drop-assumption | 0 | 0 | 0 | 0 |
| drop-point | 273 | 273 | 273 | 273 |
| drop-prices | 300 | 300 | 300 | 300 |
| duration-below-T | 300 | 300 | 300 | 300 |
| duration-lowered | 273 | 273 | 273 | 273 |
| entry-removed | 300 | 300 | 300 | 300 |
| halve-prices | 300 | 299 | 299 | 299 |
| lower-cost | 273 | 273 | 273 | 273 |
| lower-makespan | 300 | 300 | 300 | 300 |
| shift-leg | 83 | 73 | 73 | 73 |
| weaken-gap | 273 | 0 | 273 | 273 |

**The time limit.** 925 instances reached `--refine-seconds` in an arm; 16 of them have different points in the two arms and 1 item is certified before only, which is the wall clock and not the change (E19 met the same).
 13 fronts are reported exact although the bracket's own bounds leave a gap open that prices certify; each has its certificate.

**Reading.** The forecast of E18 is met exactly: every item of its class b2 is certified, and whole
fronts certified go from 75% to 83% on its instances, from 76% to 91% on the map. On E15's grid the
gain is where E18 placed it: at t = p + 1, where the fastest point is now certified on all but 12 of
7,000 instances and 94% of the fronts are exact (69% before), and on the map. A certificate lists
few flights: a fifth of the pairs of cities on E15's grid, 9 of 66 on average with 12 cities, so
listing the flights the bound relies on is preferred to listing the whole table; it also keeps the
statement of the certificate as wide as its bounds allow. The cost is in the programs of the
instances with 12 cities, and is small beside the refinement.

**What stays uncertified.** On E18's instances, its classes a (344 items, a plan is missing), c
(2,112, beyond the fractional model: no price bound closes them, on any table) and d (36,
undecided). On E15's grid 8,345 fronts of 44,800, most of them for t ≥ p + 2: the fronts are
certified on 70% to 79% of the instances with t − p from 2 to 6.

**What E20 does not show.** The classes are E18's, with its sizes (n ≤ 6, p ≤ 4, t ≤ 8). A front
certified with the kind is exact for the central tables that agree with the listed flights, not
for every table under (T). Both families satisfy the triangle inequality. The times are those of a
shared machine, on 3 processes.
