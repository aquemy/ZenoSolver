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
