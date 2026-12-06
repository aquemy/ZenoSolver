# E19, the linear program of the prices: what zeno certifies with it, and what it costs

## The question

E18 classified the 6,718 fastest points and gaps that `zeno` left uncertified on 4,680 crossed
instances. For 3,687 of them (class b1, 55%) prices of Proposition 3.8 that close the item exist:
read from the dual of a linear program, they pass `zeno::evaluatePrice` every time. `zeno`'s own
search, a supergradient ascent of 1,000 iterations, missed them.

The price search of `zeno` now solves that linear program itself, first, and runs the ascent only
where the program stops without a verdict (`zeno::solvePriceProgram`, switch `price-program`;
`include/zeno/flights.hpp`). Every set of prices still goes through `zeno::evaluatePrice` before it
is used, the certificate format and both checkers are unchanged, and no library is added.

E19 measures the solver before and after on the same instances: how many of the items of class b1
are certified now, how many whole fronts, what remains and why, whether anything certified now
contradicts the flow model of all plans, and what the change costs in run time.

## Why the ascent missed them (a study made before the change)

On the 3,687 items of class b1, with E18's instances and the prices of its linear program as the
reference (a copy of `searchPrices` with a trace; the counts at 5,000 and 20,000 iterations are
E18's):

| The ascent, at the items of class b1 | Found | The real value never reached the target | Reached, and no denominator gave a proof |
|---|---|---|---|
| 1,000 iterations (the default) | 0 | 3,475 (94%) | 212 (6%) |
| 1,000 iterations, 23 denominators up to 360 | 212 (6%) | 3,475 | 0 |
| 1,000 iterations, a lower aim of the step (the target, the target − 0.5) | 36, 38 (1%) | 3,523, 3,538 | 128, 111 |
| 5,000 iterations | 3,042 (83%) | 521 | 124 |
| 5,000 iterations, 23 denominators up to 360 | 3,166 (86%) | 521 | 0 |
| 5,000 iterations, a lower aim (the target, − 0.5, − 0.9) | 2,927, 2,584, 546 | 611, 858, 1,517 | 149, 245, 1,624 |
| 20,000 iterations | 3,523 (96%) | 85 | 79 |
| the linear program (column generation from no prices, 37 pivots at the median, 215 at most) | 3,687 (100%) | 0 | 0 |

- **The budget and the method, not the start or the targets.** In 94% of the misses the real
  (floating-point) value of the prices had not reached the target minus one after 1,000 iterations.
  The ascent moves along one supergradient at a time (one walk and one route) and zigzags; the
  program needs 37 pivots at the median from the same start (no prices), each of the cost of one
  iteration. The targets are right: each is the cost of the point before the gap, and prices that
  reach it exist at every item of the class.
- **The step rule.** The step aims at the target plus 0.5, which is above the optimum of the
  program, so the ascent need not converge: when the optimum exceeds the target minus one by a
  quarter or less (122 items), it finds 20 with 5,000 iterations and 21 with 20,000. Aiming lower
  does not help: the steps get shorter and fewer items are found at every budget tried.
- **The denominators.** In 6% of the misses the real value did reach the target and none of the
  denominators 1, 2, 3, 4, 6, 8, 12 gave integer prices that `evaluatePrice` accepts; a longer list
  finds all of those. At 20,000 iterations this is half of what is still missed (79 of 164).
- **The size of the prices and the limits** play no part on these instances: no search was skipped
  for its size and none ran out of time.

So more iterations and more denominators buy 86% at five times the time of the search (3.3 ms per
search at 1,000 iterations on these instances), and the program finds everything in 0.3 ms per
search. The solver therefore runs the program
first; the ascent is kept as it was, for the searches that the program leaves without a verdict.

## Design

Written after the study above and a pilot of two draws per cell, and before the run. `run.py` holds
the same constants.

**The two arms.** *Before*: E15's command with `--switches price-program=off`, which is the price
search as it was (the ascent alone). *After*: E15's command, `zeno -n N -t T -p P -d FILE --threads 1
--refine-seconds 10 --stats-json STATS --certificate CERT`. Both arms run on every instance, one
after the other in the same worker process, so that they see the same load. An *item* is the
fastest point or a gap of a front, as in E18; it is *certified* when `zeno` says so in its
statistics.

**A. E18's instances.** Its cells, seeds and draws (`E18_gap_diagnosis/run.py`, imported,
unchanged): 3,000 random tables (`ns-crossed`, n = 2 to 6) and 1,680 maps
(`asymmetric-between-hubs`, n = 2 to 4), p in 2, 3, 4 and t − p in 1 to 4. The class of every item
that is uncertified before is read from E18's committed `items.csv` (nothing of E18 is run again or
changed). Reported: the items of each class certified after; for class b1 by family, by position,
by what E18's rerun of the ascent needed, and by the denominator of E18's prices; the items of
class b1 that remain and why (`zeno`'s statistics: out of time, beyond the size caps, a program
that stopped without a verdict); the whole fronts certified by family, beside E18's forecasts (the
ascent with 5,000 iterations: 71%; the best prices: 75%); the denominators that the certificates
now state.

**B. E15's crossed cells.** Both crossed families, the 224 cells of E15's grid (n in 2, 3, 4, 5, 6,
8, 12; p in 1, 2, 3, 4, 6; t = p + r for r in 0, 1, 2, 3, 4, 6, and t = 2p, 3p), 100 draws per cell:
44,800 instances. Reported, before and after: the fronts, the fastest points and the gaps
certified, overall and by family, n, p and t − p; the wall-clock seconds of one run per instance
(median and 95% quantile); the statistics of the price searches. E15's committed results are not
touched: its sweep predates the run configurations (E17), so the *before* arm is not E15's table.

**C. Mutants.** 300 certificates drawn (seed 0) among those of part A that exist only with the
program (the front is not certified before) and that both checkers accept. On each, E8's seven
mutations (`E8_certificates/run.py`, imported) and three on the prices of one use of the price
bound, drawn at random: all its prices removed, its denominator doubled, every price halved. A
mutant of the last three must be rejected exactly when `zeno::evaluatePrice` on the mutated prices
(E18's `price_verify.cpp`, which searches nothing) no longer reaches the cost of the point before
the gap, or no longer rules out the level.

**Checkers.** `zeno check` and the Lean `zeno-check` on every certificate of the *after* arm, in
parts A and B (E15's rule: a checker that does not finish within 120 s is counted apart, and is
not a rejection). The certificates of the *before* arm are those of the solver as it was, which
E15 and E17 checked.

**Pass.** The two arms have the same points on every instance. No item certified before is
uncertified after. No item certified after is in E18's class a (the flow model of all plans has a
better plan: a contradiction), and none is in a class where E18's program found no prices (b2, c,
d). No checker rejects a certificate. No checker accepts a mutant that must be rejected. No
instance fails. The shares and the times are measurements.

**Limits.** 4 worker processes, one `zeno` thread, `--refine-seconds 10`, 300 s per run. Every
finished cell is kept in `build/experiments/E19_price_program/`, so an interrupted run resumes.
The times are those of a shared machine.

**Added after a first full run**, which is not the committed one. (1) It failed its criterion on 17
instances whose two arms had different points and on one with two items certified before only. All
18 had reached `--refine-seconds`: there `zeno` stops refining and starts no further price search
by the wall clock, so two runs of the same command differ too. The comparison of the arms is now
made on the instances where neither run reached the limit, and the differences on the others are
counted and listed. (2) On 7 instances the default command reported the front exact and wrote no
certificate: `zeno --certificate` refused any front with a gap that the bracket's own bounds left
open, also when prices certify that gap. This was a fault of the command line that the ascent
alone never met on these instances; it is fixed (`src/zeno/main.cpp`), "a certificate is written
whenever the front is reported exact" is now a criterion, and the whole experiment was run again
on the corrected binary. The numbers below are those of that second run.

## Results

The tables are in `../results/E19_price_program/tables.md`, the items of part A in `items.csv` and
the cells of part B in `cells.csv`, all written by `run.py`; the numbers below are theirs.

The run passed: 0 contradictions, 0 problems, 0 certificates rejected, 0 mutants accepted that
must be rejected, no instance failed. It took 2 h 10 min on 4 processes.

**A. E18's instances.** The *before* arm leaves exactly E18's 6,718 items uncertified (0
differences with its `items.csv`).

| E18's class of the item | Items | Certified after |
|---|---|---|
| b1: prices of Proposition 3.8 exist | 3,687 | 3,687 (100%) |
| b2: prices on the instance's table only | 539 | 0 |
| a: a plan is missing | 344 | 0 |
| c: beyond the fractional model | 2,112 | 0 |
| d: undecided | 36 | 0 |

Every item of class b1 is certified, whatever E18's rerun of the ascent needed (3,042 found with
5,000 iterations, 481 with 20,000, 37 with 100,000, 127 not found) and whatever the denominator of
E18's prices (354 outside the ascent's list). Nothing remains of the class, so no item is left for
the denominators, the size of the prices or the work limit to explain: no program stopped without
a verdict on these instances (19,873 programs: 16,842 certified, 3,031 finished without prices,
223,861 pivots, 11 per program), and the ascent no longer runs (10.3 million iterations before, 0
after). The program's verdicts agree with E18's linear program at every item: prices where E18
found some, none where it found none.

| Whole fronts certified | `ns-crossed` (3,000) | `asymmetric-between-hubs` (1,680) | both (4,680) |
|---|---|---|---|
| before | 1,761 (59%) | 984 (59%) | 2,745 (59%) |
| E18's forecast, the ascent with 5,000 iterations | 2,102 (70%) | 1,204 (72%) | 3,306 (71%) |
| E18's forecast, the best prices | 2,218 (74%) | 1,284 (76%) | 3,502 (75%) |
| after | 2,218 (74%) | 1,284 (76%) | 3,502 (75%) |

The fastest point is certified on 90% of the instances (83% before) and 85% of the gaps are (66%
before). The 16,842 uses of the price bound in the certificates have the denominator 1 at 11,945
(71%), one of the ascent's seven at 15,346 (91%), a denominator above 12 at 112, and 75 at most.
All 3,502 certificates are accepted by `zeno check` and by the Lean `zeno-check`.

**B. E15's crossed cells** (44,800 instances; 8,400 have one plane and are exact by Corollary 5.18
in both arms).

| | Instances | Fronts certified, before | after | Fastest points, before | after | Gaps, before | after |
|---|---|---|---|---|---|---|---|
| all | 44,800 | 26,769 (60%) | 34,042 (76%) | 82% | 91% | 53% | 79% |
| two planes or more | 36,400 | 18,369 (50%) | 25,642 (70%) | 77% | 88% | 34% | 71% |
| `ns-crossed` | 22,400 | 14,648 (65%) | 17,849 (80%) | 89% | 95% | 59% | 82% |
| `asymmetric-between-hubs` | 22,400 | 12,121 (54%) | 16,193 (72%) | 75% | 86% | 46% | 77% |
| n = 2 | 6,400 | 5,078 (79%) | 5,726 (89%) | | | | |
| n = 3 | 6,400 | 4,352 (68%) | 5,323 (83%) | | | | |
| n = 4 | 6,400 | 3,887 (61%) | 4,960 (78%) | | | | |
| n = 5 | 6,400 | 3,657 (57%) | 4,786 (75%) | | | | |
| n = 6 | 6,400 | 3,469 (54%) | 4,697 (73%) | | | | |
| n = 8 | 6,400 | 3,273 (51%) | 4,490 (70%) | | | | |
| n = 12 | 6,400 | 3,053 (48%) | 4,060 (63%) | | | | |
| p = 2 | 8,400 | 4,523 (54%) | 6,449 (77%) | | | | |
| p = 3 | 8,400 | 4,344 (52%) | 5,849 (70%) | | | | |
| p = 4 | 9,800 | 4,653 (47%) | 6,835 (70%) | | | | |
| p = 6 | 9,800 | 4,849 (49%) | 6,509 (66%) | | | | |

All 34,042 certificates of the default command are accepted by both checkers, and one is written
for every front reported exact. `tables.md` has t − p and the family by n.

**The time.** Wall-clock seconds of one run per instance and arm, 4 processes on a shared machine:

| ms per instance | Median, before | after | 95% quantile, before | after |
|---|---|---|---|---|
| E18's instances | 4.0 | 2.9 | 34.7 | 7.9 |
| E15's crossed cells, all | 3.4 | 3.0 | 451 | 486 |
| two planes or more | 5.2 | 3.3 | 521 | 654 |
| n = 2 | 3.0 | 2.8 | 15 | 5 |
| n = 4 | 3.4 | 2.9 | 95 | 25 |
| n = 6 | 4.4 | 3.2 | 437 | 359 |
| n = 8 | 5.9 | 3.7 | 1,762 | 1,615 |
| n = 12, `ns-crossed` | 8.1 | 6.2 | 10,009 | 10,009 |
| n = 12, `asymmetric-between-hubs` | 39 | 61 | 10,011 | 10,011 |

The price search itself takes 1,108 s summed over the 44,800 instances before and 1,016 s after
(24.9 s and 1.1 s on E18's instances). It is faster in every group but one: on the map with 12
cities the median run is 21 ms slower, because the programs there reach their work limit (5,311
of 15,470 programs stopped without a verdict, against 13 of 164,432 everywhere else) and the
ascent then runs as before. The 95% quantile of all instances rises by 8%: it lies among the
instances of 8 and 12 cities, where the programs use up to their limit of about 1 s. Beyond it the
time is that of the refinement, which stops at 10 s in both arms.

**What is still missed, and why.** On E18's instances, nothing of class b1. On E15's cells the
program gave no verdict in 5,324 of 179,902 searches (3%), all but 13 on the map with 12 cities:
the work limit. A further 20,454 searches were not started in either arm because the run had
reached `--refine-seconds` (20,448 before). No level was beyond the size caps. The denominators
stay small: 100,210 of the 144,121 uses of the price bound have the denominator 1, 131,185 one of
the ascent's seven, 1,896 one above 12, and the largest is 806. What the price bound cannot
certify at all (E18's classes a, b2 and c) is untouched: 24% of the crossed fronts stay uncertified.

**At the time limit.** 905 of the 44,800 instances reached `--refine-seconds` in an arm. On 7 of
them the two arms have different points, and on one (`ns-crossed`, n = 8, p = 6, t = 18, draw 37)
nine gaps are certified before and not after: there the refinement ended just before the limit,
the ascent of the *before* arm still started its searches, and in the *after* arm the programs,
which run first and one after the other, were still running when the limit passed, so the
remaining searches were not started. On every other instance nothing certified before is lost.

**C. Mutants.** 300 certificates that exist only with the program, 2,566 mutants, 2,208 that must
be rejected, all rejected by both checkers: every dropped point, lowered cost or makespan and
changed passenger, 276 of 279 shifted legs, the 300 uses of the price bound without their prices,
222 of 300 with the denominator doubled (the other 78 still reach the cost, by
`zeno::evaluatePrice`, and both checkers accept them) and 290 of 300 with the prices halved. E8's
`drop-assumption` does not apply (it knows the tokens `S`, `A1` and `A1-NS`, and these certificates
list `T`); its `weaken-gap` mutants need not be rejected and all are.

**Reading.** The linear program finds, inside the default command and with the certificates as
they were, every price that E18 showed to exist on its sample, and whole fronts certified go from
59% to 75% there, E18's forecast for the best prices. On E15's crossed cells they go from 60% to
76% (50% to 70% with two planes or more), for a median run that is shorter and a 95% quantile that
is 8% longer.

**What E19 does not show.** The same limits as E15 and E18: two families that satisfy the triangle
inequality, n ≤ 12, p ≤ 6, t ≤ 18, and the classes of part A only for n ≤ 6 (random tables) and
n ≤ 4 (map). The times are single runs on a shared machine. "The program finished without prices"
is the verdict of a simplex in floating point: it stops the search, and it agrees with E18's
program on all 3,031 items where both ran, but it proves nothing about an instance. The work limit
of the programs was chosen on a pilot of two draws per cell and is not tuned.
