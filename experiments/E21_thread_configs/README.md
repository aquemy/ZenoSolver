# E21, thread configurations: the fronts of t ≥ p + 2 before and after zeno flies central flights there

## The question

E18 classified the 6,718 fastest points and gaps that `zeno` left uncertified on 4,680 crossed
instances. At 344 of them (its class a, 5%) a plan was missing: the flow model of all plans has a
plan that is faster than `zeno`'s fastest point or cheaper than its point. All have t ≥ p + 2 (260
with t = p + 2), every better plan flies between central cities, and they are a quarter of the
uncertified fastest points. For t = p + 1 `zeno` builds the run configurations (E17); for t ≥ p + 2
it had only plans without central flight.

Theorem 5.24 and Corollary 5.25 of `doc/theory/exact-front.md` (machine-checked) say what the
missing plans are: under the triangle inequality, with flights of at least 1 between different
places, for t = p + r the front of all plans is the front of the *thread configurations*
(Definition 5.23): r return routes from C_G to C_I through distinct cities, their flights dealt to
the planes in ordered blocks, and a city for every connection C_I → z → C_G. The run configurations
are the case r = 1.

`zeno` now searches the thread configurations for r ≥ 2 (switch `thread-configs`,
`include/zeno/thread_configs.hpp`), on non-symmetric instances whose central table violates
(A1-NS), after its bounds and only where something is still uncertified, within a work limit that
reads no clock. Each plan is simulated. They add points and no bound: a front is exact only through
the existing certificates, which list the central flights the plans fly.

E21 measures what this changes, and what it costs. It is a measurement. The solver's verdicts do
not rest on Theorem 5.24, and a search that finds nothing certifies nothing.

## Design

Written after pilots (3 draws per cell with n ≤ 3; 6 draws per cell with n in 4, 6, 8, 12, in which
the work limits were chosen) and before the run. `run.py` holds the same constants.

**The two arms.** *Before*: E15's command with `--switches thread-configs=off`, the solver as it
was. *After*: E15's command, `zeno -n N -t T -p P -d FILE --threads 1 --refine-seconds 10
--stats-json STATS --certificate CERT`. Both arms run on every instance, one after the other in the
same worker process, so that they see the same load (E20's convention). An *item* is the fastest
point or a gap of a front, as in E18; it is *certified* when `zeno` says so in its statistics.

**B. E15's crossed cells with t ≥ p + 2.** Both crossed families (`asymmetric-between-hubs`, a map;
`ns-crossed`, random tables under (AΔ)), n in 2, 3, 4, 5, 6, 8, 12, p in 1, 2, 3, 4, 6, t = p + r
for r in 2, 3, 4, 6 and t = 2p, 3p where that is at least p + 2 (so r also takes the values 8 and
12): 154 cells per family, 100 draws per cell, 30,800 instances, by E15's code and seeds (imported,
unchanged). With one plane the front is that of Corollary 5.18 and nothing is searched; those cells
are kept, and the totals are also given for two planes or more. Reported, before and after, overall
and by family, t − p, n and p: the fronts and the fastest points certified, the fronts that change,
the wall-clock seconds of one run (median and 95% quantile); and for the search: how often it runs,
finishes, stops at its work limit or leaves sets of routes unfinished, by n and by t − p, and its
time.

**A. E18's instances.** E18's instances with t ≥ p + 2 are the first 50 draws (random tables,
n = 2 to 6) and 80 draws (maps, n = 2 to 4) of the same cells with p in 2, 3, 4 and t − p in 2 to
4: 3,210 of the instances of part B, which are not run twice. E18's committed `items.csv` gives the
344 items of class a with what the flow model found: the least makespan of a plan (a fastest
point) or the least cost of a plan within the level (a gap). Nothing of E18 is run again. An item
*gets its plan* when the after arm has a point within the item's level that is as fast (a fastest
point) or as cheap (a gap) as the plan of the flow model. It is *then certified* when the fastest
point and every gap of the after arm whose level the item covered are certified. For the items
that do not get their plan, the search is run again with 10 and with 100 times both work limits,
through `thread_probe.cpp`, which is linked to the solver's library and changes nothing else: an
item found there is out of reach of the default limits only; an item not found with 100 times the
limits is out of reach by its size.

**T. The flow model on a sample.** E15's flow cells with t ≥ p + 2 (n in 2, 3, 4; (p, t) in (2, 4),
(2, 5), (3, 5) on the random tables, (2, 4), (3, 5) on the map), the first 50 and 30 draws of each
cell, the fronts of both arms: E15's `truth_instance` (CP-SAT, one thread, 300 s per model),
imported. Reported: how many fronts are the front of all plans, before and after. A bound that
`zeno` counts as certified and the model contradicts is a contradiction.

**Second runs.** On the first 3 draws of every cell the default command runs a second time with
`--plans`. The two runs must give the same front and the same search (the same counters), and
every plan must pass E17's simulator (imported), which shares no code with the solver and knows the
flights between central cities.

**Checkers.** `zeno check` and the Lean `zeno-check` on every certificate of the *after* arm
(E15's rule: a checker that does not finish within 120 s is counted apart, and is not a rejection).

**C. Mutants.** The first 2 certificates of every cell whose plans include a thread configuration
that flies between central cities and that both checkers accept. On each, E17's ten mutations
(imported): four of E8's (a point dropped, a cost or a makespan lowered, a gap weakened), a central
leg lengthened, a listed flight removed, changed, lowered below what (T) allows, listed twice, and
a passenger put on two planes. Since E20 a certificate may also list flights that only its price
bounds rely on, so the two mutations that remove or change a listed flight are applied to a flight
that a plan flies, where the mutant must be rejected.

**The fixed case.** Example 4.4 of `doc/theory/guarantees.md` (five cities, t = 4, p = 2, within
the triangle inequality): the front of all plans is (54, 12), (45, 14), (36, 16), (27, 18),
(18, 20), (15, 22), (0, 24), and the point (15, 22) needs a central flight. The after arm must
have that front, exact, with a certificate that both checkers accept; the before arm the same
without (15, 22), not exact.

**The before arm and E20.** The before arm is the solver of E20's after arm. Its counts of
certified fronts and fastest points are compared, cell by cell, with E20's committed `cells.csv`
(nothing of E20 is run again or changed). The cells that differ are reported with whether one of
their runs reached the time limit.

**Pass.** On every instance where neither run reached `--refine-seconds` (those are counted apart,
as in E19 and E20): every point of the before arm is weakly dominated by a point of the after arm;
a front certified before is the same front, certified, after; no fastest point or gap certified
before, whose two ends are still consecutive points of the front, is uncertified after. `zeno`
writes a certificate exactly when it reports a front exact, and no checker rejects one. `zeno`
drops no plan of a thread configuration, a second run repeats the first, and every plan passes the
experiment's simulator. No point of the after arm is better than the plan that E18's flow model
found at an item of class a, and a front certified after has every such plan. The flow model
contradicts nothing certified on the sample. The checkers agree on every mutant, and none accepts
a mutant that must be rejected. The fixed case is as stated. No instance fails. The shares and the
times are measurements.

**Limits.** 3 worker processes (4 by default), one `zeno` thread, `--refine-seconds 10`, 300 s per
run; the search's own limits are the solver's defaults, 3,000,000 units of work in all and 100,000
for the blocks of one set of routes. Every finished cell is kept in
`build/experiments/E21_thread_configs/`, so an interrupted run resumes. The times are those of a
shared machine.

**Added after a first full run**, which is not the committed one. It failed its criterion: on 3 of
the 30,800 instances (12 cities, the map family), 20 gaps that were certified by prices without the
thread configurations were uncertified with them, although their two ends had not changed. When
the search adds points the price steps run again, and their linear programs share a work limit of
which each takes half of what remains: with more gaps, a program that had found prices stopped at
its share. The solver now keeps the price proofs of the first pass and states them again for the
gaps whose level and cost are unchanged (`src/zeno/ns.cpp`). The whole experiment was run again on
the corrected binary; the numbers below are those of that second run. The other counts of the two
runs agree to within the instances that reach the time limit (fronts certified after: 25,219 and
25,218).

## Results

The tables are in `../results/E21_thread_configs/tables.md`, the items of part A in `items.csv` and
the cells of part B in `cells.csv`, all written by `run.py`; the numbers below are theirs.

The run passed: 0 problems, 0 contradictions with the flow model, 0 certificates rejected, 0
mutants accepted that must be rejected, 0 mutants on which the checkers disagree, no instance
failed. It took 13,107 s of `zeno` for the after arm and 11,702 s for the before arm, about 3 hours
on 3 processes with the checkers.

**A. E18's items of class a.** The before arm has E18's front at each of the 344 items.

| | Items | Plan found | Of which certified | Found only with 10 times the limits |
|---|---|---|---|---|
| all | 344 | 337 (98.0%) | 286 (84.9%) | 7 |
| `asymmetric-between-hubs` | 166 | 166 (100%) | 142 (85.5%) | 0 |
| `ns-crossed` | 178 | 171 (96.1%) | 144 (84.2%) | 7 |
| t − p = 2 | 260 | 260 (100%) | 221 (85.0%) | 0 |
| t − p = 3 | 55 | 48 (87.3%) | 39 (81.2%) | 7 |
| t − p = 4 | 29 | 29 (100%) | 26 (89.7%) | 0 |
| fastest point | 185 | 185 (100%) | 179 (96.8%) | 0 |
| first gap | 44 | 44 (100%) | 31 (70.5%) | 0 |
| later gaps | 115 | 108 (93.9%) | 76 (70.4%) | 7 |

Of the 250 fronts that lacked a plan, 249 have every plan of the flow model and 207 are certified
(none before). The 7 items that stay without their plan are gaps of one front (random tables, 6
cities, p = 4, t = 7, 17 uncertified gaps): the search stops at its work limit after the sets of
routes through 3 cities in total; with 10 times both limits it finds all 7. No item is out of reach
at 100 times the limits. The 51 items that have their plan and are not certified lack a bound, not
a plan. On E18's 3,210 instances with t ≥ p + 2 the fronts certified go from 2,484 (77.4%) to
2,691 (83.8%), from 84.7% to 95.8% on the map and from 74.3% to 78.7% on the random tables, and the
fastest point is certified on all but one (94.2% before).

**B. E15's crossed cells with t ≥ p + 2.**

| | Instances | Fronts certified: before | after | Fastest point certified: before | after | Fronts that change |
|---|---|---|---|---|---|---|
| all | 30,800 | 22,905 (74.4%) | 25,218 (81.9%) | 28,216 (91.6%) | 30,294 (98.4%) | 3,106 (10.1%) |
| two planes or more | 25,200 | 17,305 (68.7%) | 19,618 (77.8%) | 22,616 (89.8%) | 24,694 (98.0%) | 3,106 (12.3%) |
| `asymmetric-between-hubs` | 15,400 | 11,116 (72.2%) | 12,629 (82.0%) | 13,517 (87.8%) | 14,973 (97.2%) | 2,105 (13.7%) |
| `ns-crossed` | 15,400 | 11,789 (76.5%) | 12,589 (81.8%) | 14,699 (95.5%) | 15,321 (99.5%) | 1,001 (6.5%) |
| t − p = 2 | 7,000 | 4,935 (70.5%) | 6,469 (92.4%) | 5,607 (80.1%) | 6,973 (99.6%) | 1,716 (24.5%) |
| t − p = 3 | 7,000 | 5,092 (72.7%) | 5,600 (80.0%) | 6,412 (91.6%) | 6,898 (98.5%) | 847 (12.1%) |
| t − p = 4 | 7,000 | 5,455 (77.9%) | 5,719 (81.7%) | 6,584 (94.1%) | 6,802 (97.2%) | 466 (6.7%) |
| t − p = 6 | 7,000 | 5,511 (78.7%) | 5,519 (78.8%) | 6,813 (97.3%) | 6,821 (97.4%) | 42 (0.6%) |
| t − p = 8 | 1,400 | 981 (70.1%) | 981 (70.1%) | 1,400 | 1,400 | 18 (1.3%) |
| t − p = 12 | 1,400 | 931 (66.5%) | 930 (66.4%) | 1,400 | 1,400 | 17 (1.2%) |

By family and t − p, fronts certified: the map 66.8% → 95.1% (t − p = 2), 69.6% → 79.7% (3), 76.6% →
81.2% (4), 77.5% → 77.6% (6); the random tables 74.2% → 89.7%, 75.9% → 80.3%, 79.3% → 82.2%, 79.9% →
80.1%. By p: 73.1% → 74.1% with 2 planes, 68.2% → 73.7% with 3, 69.4% → 77.9% with 4, 64.8% → 84.1%
with 6. The one front fewer at t − p = 12 is an instance whose runs reach the time limit.

7,090 points of 3,101 fronts are plans of thread configurations, 6,989 of them with flights between
central cities. All 25,218 certificates are accepted by both checkers; 2,314 state such a plan and
list its central flights. The 7,616 plans of the 924 second runs pass E17's simulator, and every
second run repeats the first where no run reached the time limit.

**The search.** It runs on 7,896 instances (25.6%: those with something uncertified), finishes on
2,101 of them (26.6%), stops at its work limit on 5,688 (72.0%) and leaves sets of routes unfinished
on 3,123 (39.6%).

| t − p | Searched | Finished | Stopped at the work limit | Sets of routes left unfinished | Fronts with a thread configuration |
|---|---|---|---|---|---|
| 2 | 2,065 | 1,364 (66.0%) | 698 (33.8%) | 4 | 1,716 |
| 3 | 1,908 | 630 (33.0%) | 1,263 (66.2%) | 40 | 847 |
| 4 | 1,545 | 107 (6.9%) | 1,363 (88.2%) | 703 | 466 |
| 6 | 1,489 | 0 | 1,475 (99.1%) | 1,487 | 38 |
| 8 | 419 | 0 | 419 | 419 | 17 |
| 12 | 470 | 0 | 470 | 470 | 17 |

| n | Searched | Finished | Stopped at the work limit |
|---|---|---|---|
| 2 | 529 | 351 (66.3%) | 117 (22.1%) |
| 3 | 792 | 410 (51.8%) | 360 (45.5%) |
| 4 | 1,067 | 412 (38.6%) | 642 (60.2%) |
| 5 | 1,203 | 359 (29.8%) | 838 (69.7%) |
| 6 | 1,262 | 272 (21.6%) | 988 (78.3%) |
| 8 | 1,426 | 167 (11.7%) | 1,259 (88.3%) |
| 12 | 1,617 | 130 (8.0%) | 1,484 (91.8%) |

With t − p = 2 it finishes on every searched instance with 2 or 3 cities, 99% with 4, 90% with 5,
68% with 6, 34% with 8 and 20% with 12; with t − p = 3 on all with 2 cities, 80% with 3, 45% with 4
and under 30% beyond; with t − p = 4 on 42% with 2 cities and under 15% beyond; with t − p ≥ 6
never (`tables.md`, by (n, t − p)). A search that is cut still finds plans: 351 of the 414 searched
fronts with 12 cities and t − p = 2 gain a point, and 84 of those searches finish.

**Time.** Per instance, before → after: the median is 3.4 ms → 3.2 ms and the 95% quantile 1.08 s →
1.39 s (10.0 s → 10.3 s with 8 or 12 cities, where the time limit of 10 s is reached). The search,
with the bounds computed again when it adds points, takes 1,404 s of the 13,107 s of the after
arm; where it runs, 0.17 s at the median, 0.39 s at the 95% quantile and 4.9 s at most (12 cities,
where the price steps run a second time). The sum of the run times grows by 12%.

**T. The flow model.** 630 fronts per arm (660 distinct models). The points are the front of all
plans on 164 of 180 fronts of the map before and 180 after; on 436 of 450 fronts of the random
tables before and 450 after (288 → 300 of 300 with t − p = 2, 148 → 150 of 150 with t − p = 3). The
30 fronts that lacked a plan all have it now. No certified item is contradicted, and no front of
the sample has a finished search and a plan missing.

**C. Mutants.** 2,230 mutants of 226 certificates, 2,006 that must be rejected: both checkers
reject every one and agree on all 2,230.

**The before arm and E20.** Its counts of certified fronts and fastest points are those of E20's
committed after arm on 305 of the 308 cells; the 3 others (one or two fronts more, 6, 8 and 12
cities) have runs that reached the time limit.

**The time limit.** 906 instances have a run that reached `--refine-seconds`; 28 differences
between the arms there are counted apart (a point of the before arm that the after arm, cut
earlier by the clock, does not have; a front certified in one run and not in the other).

**Reading.** The plans that E18 found missing are thread configurations, and a bounded search finds
98% of them on its instances, all of them for t = p + 2. Five fronts in six that lacked a plan
are then certified by the bounds the solver already had. The gain is where E18 placed the missing
plans: t − p = 2 (fronts certified 70% → 92%, fastest points 80% → 99.6%), less at 3 and 4, nothing
from 6 on, where the search never finishes and almost never finds a plan; there the open items
lack bounds (E18's classes b and c). What limits the search is its size, through the work limit:
the number of sets of routes grows with n and the number of ways to deal their flights with t − p.

**What E21 does not show.** Whether a plan is still missing beyond the flow-model sample (n ≤ 4,
t − p ≤ 3) and E18's instances (n ≤ 6, t − p ≤ 4): a search that stops at its limit says nothing,
and no theorem is used to conclude. The work limits were chosen on pilots of the same families.
Both families satisfy the triangle inequality. The times are those of a shared machine, and the
Lean checker is the binary built from the same Lean sources in another checkout.
