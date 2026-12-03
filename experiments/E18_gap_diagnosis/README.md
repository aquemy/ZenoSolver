# E18, gap diagnosis: what is missing where zeno does not certify

## The question

On an instance with a crossed pair of cities whose central flights violate (A1-NS), `zeno`
certifies its fastest point and a gap of its front only by a proved bound: lemma R, the work bound
(Propositions 3.7 and 3.9) and the price bound (Proposition 3.8), whose prices its own search finds
(`zeno::searchPrices`). E15 measured that the whole front is certified on 44% of the instances of
the map family and 55% of the random tables, and E17 that plans with central flights help for
t = p + 1. Both bounds hold for fractional plans (`doc/theory/general-crossed.md`, §11 and §15),
and the fractional relaxation can be below the truth (Example 15.8).

E18 asks, for every item that `zeno` leaves uncertified, what is missing: a plan, prices, or a
bound of another kind. It is a diagnosis. Nothing in the solver, the Lean development, the ledger
or the checkers is changed, and E15's, E16's and E17's results are not touched.

## Design

Written after two pilots (4 to 6 draws per cell, to choose the sizes and the limits) and before the
run. `run.py` holds the same constants.

**Items.** A front with the points (C_1, M_1), …, (C_m, M_m), by increasing makespan, has m items:
the *fastest point* (the bound needed: no plan has makespan at most M_1 − 1) and the gaps k = 1 …
m − 1 (every plan of makespan at most M_{k+1} − 1 costs at least C_k). The *level* of an item is
M_1 − 1 or M_{k+1} − 1.

**Instances.** E15's cells, seeds and draws (`E15_coverage/run.py`, imported, unchanged), the first
draws of each cell, on its two crossed families:

| Family | n | (p, t) | Draws per cell | Instances |
|---|---|---|---|---|
| `ns-crossed` (random tables under (AΔ)) | 2, 3, 4, 5, 6 | (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (4, 8) | 50 | 3,000 |
| `asymmetric-between-hubs` (a map) | 2, 3, 4 | (2, 3), (2, 4), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6) | 80 | 1,680 |

So r = t − p is 1, 2, 3, 4 on the tables (three cells each) and 1, 2, 3 on the map (r = 0 has one
passenger per plane and is left out), p is 2, 3, 4, and p divides t in four cells of the tables and
two of the map. These are the sizes where the models finish. The pilot (CP-SAT, 60 s per model, 4
draws per cell): on the tables every model finished up to n = 6, the costliest cell being (2, 5) at
n = 6 (160 s for one instance); on the map, whose durations are three times longer, every model
finished at n = 4 except in the cells (2, 5) and (2, 6) (5 models unresolved in each, on 4 and 3
instances), and (2, 4) at n = 6 was unresolved: the map stops at n = 4 and leaves those two cells
out. The linear programs finished everywhere (58 s at most, map, n = 6, (2, 6)).

**zeno.** E15's command, `--threads 1 --refine-seconds 10 --stats-json`. An item is *certified*
when `zeno` says so in its statistics. No certificate is written or checked here (E15 and E17 did).

**The classes.** Every uncertified item is in exactly one:

- **a, plan missing**: the flow model of all plans (`doc/theory/checks/flowplan.py`, with the
  instance's central flights, CP-SAT on one thread, every plan re-simulated) has a plan within the
  item's level that is faster than `zeno`'s fastest point, or cheaper than C_k.
- **b, a linear bound**: not a, and the linear program of the fractional flow model at the item's
  level proves the bound: its least cost, rounded up, is at least C_k; or it has no fractional plan
  (for the fastest point). Then `zeno`'s point is right whatever CP-SAT says.
- **c, beyond the fractional model**: CP-SAT finds no better plan, and the fractional model has a
  fractional plan below the bound. No bound that holds for fractional plans closes the item.
- **d, undecided**: CP-SAT (120 s per model) or a linear program (300 s) did not finish.

**Three linear programs** (HiGHS, one thread, two values within 10⁻⁶ equal). Class b is split by
the weakest one that proves the bound:

- **b1, prices of Proposition 3.8**: planes flow in the time-expanded network, passengers on the
  flights without time, and each flight carries at most as many passengers as planes over all its
  departures, on the least central table that (T) allows, max(|d_i − d_j|, |d̄_i − d̄_j|). The dual of
  this program is Proposition 3.8 as both checkers evaluate it: the prices are the duals of the
  coupling rows, the walk bound is the planes' side, the route bound the passengers'. Its optimum,
  rounded up, is the best bound that a certificate of the kind `price` can state. Prices that close
  the item exist, and `zeno` did not find them.
- **b2, the same on the instance's central table**: the price bound would close the item if it were
  evaluated on the instance's central flights (a certificate would have to state them, as the block
  `central` now does for the flights that plans fly).
- **b3, the fractional flow model only**: passengers flow in time too, one coupling row per flight
  and departure (the relaxation of `flowplan.py`). The dual prices depend on the time.

The values are ordered, b1's ≤ b2's ≤ b3's ≤ the least cost of a plan; the run checks it.

**Prices (b1).** The duals μ of the program are scaled by a denominator q and rounded, for q in 1,
2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 60, 120, 360, 1,000, 10,000, 1,000,000 in turn, and
given to `zeno::evaluatePrice` (the evaluation of both checkers) through `price_verify.cpp`, which
is linked to the solver's library and searches nothing. The extraction *succeeds* at the first q
whose verified bound reaches C_k, or proves that no plan is within the level. Reported: how often,
the denominator, the largest price, the number of flights priced. `zeno`'s own search is run again
at each such item without its work limits (E14's probe, unchanged) with 1,000 (its default), 5,000,
20,000 and 100,000 iterations.

**Class c.** For a gap, C_k minus the fractional value; for a fastest point, M_1 minus the least
level with a fractional plan. Then one case split: for a quantity X that is an integer in every
plan and a threshold k, the two programs with X ≤ k and with X ≥ k + 1 must both prove the bound.
Four kinds of X: the number of departures from C_I by a time τ; the number of arrivals in C_G by a
time τ; whether a given flight between two cities is flown (X = 0 or X ≥ 1); the number of
landings in a given city. The search is complete for a kind unless it meets the limit of 80
programs: a program that fails to prove the bound is a fractional plan that rules out every split
on which it is not strictly between two integers. The splits are tried twice: with the fractional
flow model in both cases, and with the program of b1 in both cases (then prices of Proposition 3.8
close each case, on the plans of that case).

**Class a.** Whether the plan found flies between two cities, whether a better plan exists with hub
flights only (the same model without central flights), how much faster or cheaper the truth is,
and whether `zeno` built run configurations (t = p + 1).

**Groups.** By family, n, p, r, whether p divides t, position (fastest point, first gap, later
gaps), and number of points of the front, with 95% Wilson intervals. The items of one front are
not independent, so the table of fronts counts instances: fronts that would be certified with the
prices extracted, with every existing price, with any bound of the fractional model, and with
`zeno`'s own search at more iterations.

**Safety.** The certified items of the first 5 draws of every cell also go to CP-SAT. Every item
certified by the work or the price bound must be proved by the fractional model, and every item
certified by prices by the program of b1 (this tests the programs written here against the solver).

**The fixed case.** Example 15.8 of `general-crossed.md` (d = (4, 5, 7, 7), d̄ = (8, 7, 5, 3), the
L¹ central table, t = 3, p = 2, unit costs): the least makespan is 24 and a fractional plan exists
at 22. Its fastest point must come out in class c.

**Pass.** The shares are not a criterion. The run fails if the flow model contradicts a bound that
`zeno` counts as certified (a plan faster than a certified fastest point, cheaper than a certified
gap, or below `zeno`'s proved lower bound on the makespan); if the flow model lacks a plan of
`zeno`; if the programs are not ordered or exceed the least cost of a plan; if a bound certified by
the work or the price bound is not proved by the fractional model, or one certified by prices by
the program of b1; if prices that `zeno::evaluatePrice` accepts exceed the truth; if Example 15.8
is not in class c; or if an instance fails.

**Added during the run.** The run was stopped when its CP-SAT stage had finished and resumed from
its cache with two additions, decided on the pilots' results and before the full results were read:
the splits with the program of b1 in both cases; and, after the first tables, the table of fronts
by what would certify them (`LADDER` in `run.py`), which only counts items already classified.
The classes, the sizes and the limits did not change.

**Limits.** 4 worker processes; CP-SAT and HiGHS in different processes, one thread per solve;
CP-SAT 120 s per model, HiGHS 300 s per program. Every finished instance of every stage is kept in
`build/experiments/E18_gap_diagnosis/`, so an interrupted run resumes.

## Results

The tables are in `../results/E18_gap_diagnosis/tables.md` and the items in `items.csv`, both
written by `run.py`; the numbers below are theirs. Shares are given with 95% Wilson intervals in
the tables.

The run passed: 0 contradictions, 0 problems, no instance failed. 4,680 instances; `zeno` certifies
the whole front on 1,761 of the 3,000 random tables and 984 of the 1,680 maps (59% each). The
other 1,935 fronts have 6,718 uncertified items, of 21,967. The stages took 44 s (`zeno`), 14
minutes (linear programs), 5 hours (CP-SAT) and 8 minutes (splits) of processor time, about 90
minutes on 4 processes.

**The classes.**

| | Items | a: plan missing | b1: prices of Prop. 3.8 exist | b2: prices on the instance's table | b3: fractional flow model only | c: beyond the fractional model | d: undecided |
|---|---|---|---|---|---|---|---|
| all | 6,718 | 344 (5%) | 3,687 (55%) | 539 (8%) | 0 | 2,112 (31%) | 36 (1%) |
| `ns-crossed` | 5,140 | 178 (3%) | 2,680 (52%) | 206 (4%) | 0 | 2,040 (40%) | 36 (1%) |
| `asymmetric-between-hubs` | 1,578 | 166 (11%) | 1,007 (64%) | 333 (21%) | 0 | 72 (5%) | 0 |
| fastest point | 777 | 185 (24%) | 301 (39%) | 290 (37%) | 0 | 1 | 0 |
| first gap | 967 | 44 (5%) | 657 (68%) | 103 (11%) | 0 | 163 (17%) | 0 |
| later gaps | 4,974 | 115 (2%) | 2,729 (55%) | 146 (3%) | 0 | 1,948 (39%) | 36 (1%) |
| r = 1 | 787 | 0 | 236 (30%) | 445 (57%) | 0 | 106 (13%) | 0 |
| r = 2 | 1,465 | 260 (18%) | 913 (62%) | 66 (5%) | 0 | 226 (15%) | 0 |
| r = 3 | 2,258 | 55 (2%) | 1,305 (58%) | 14 (1%) | 0 | 883 (39%) | 1 |
| r = 4 | 2,208 | 29 (1%) | 1,233 (56%) | 14 (1%) | 0 | 897 (41%) | 35 (2%) |
| p = 2 | 2,826 | 9 (0%) | 1,551 (55%) | 85 (3%) | 0 | 1,151 (41%) | 30 (1%) |
| p = 3 | 2,385 | 107 (4%) | 1,349 (57%) | 230 (10%) | 0 | 693 (29%) | 6 |
| p = 4 | 1,507 | 228 (15%) | 787 (52%) | 224 (15%) | 0 | 268 (18%) | 0 |
| p divides t | 2,630 | 8 (0%) | 1,689 (64%) | 5 (0%) | 0 | 899 (34%) | 29 (1%) |
| p does not divide t | 4,088 | 336 (8%) | 1,998 (49%) | 534 (13%) | 0 | 1,213 (30%) | 7 |
| fronts of 1 or 2 points | 387 | 116 (30%) | 151 (39%) | 118 (30%) | 0 | 2 | 0 |
| fronts of 9 points or more | 4,240 | 66 (2%) | 2,230 (53%) | 94 (2%) | 0 | 1,814 (43%) | 36 (1%) |

By n the shares move little: class c is 30%, 52%, 50%, 38% and 32% of the items of the random
tables for n = 2 to 6, and 6%, 5% and 4% of the map's for n = 2 to 4 (`tables.md` has every group,
per family too).

**b: prices.** At 3,687 items (301 fastest points and 3,386 gaps) prices of Proposition 3.8 that
close the item exist, and `zeno` did not find them. The extraction from the dual succeeds at all
3,687: `zeno::evaluatePrice` accepts the prices and its bound closes the item. The denominator is
1 at 2,716 items (74%), one of `zeno`'s (1, 2, 3, 4, 6, 8, 12) at 3,333 (90%), and at most 360; the
largest price is 36 at the median, 184 at the 90% quantile and 4,680 at most (26, 168 and 1,074
once divided by the denominator); 15 flights have a price at the median, 32 at most. `zeno`'s own
search, at the same items and without its work limits, finds prices with 5,000 iterations at 3,042
of them (83%), with 20,000 at 481 more, with 100,000 at 37 more, and not at 127 (3%). Its default
is 1,000. No instance of the run exhausted the time limit of the price search.

At 539 more items (b2) the program of Proposition 3.8 proves the bound on the instance's central
table and not on the least table that (T) allows, which is the table of the checkers: 290 of them
are fastest points (37% of the uncertified fastest points) and 445 are in the cells with t = p + 1.
No item needs the fractional flow model itself (b3 is empty): on the 6,718 items its value differs
from that of the program of Proposition 3.8 on the same table at 8 items, and never enough to
change the rounded bound. Timing the passengers adds nothing here.

**c: beyond the fractional model.** 2,112 items, all gaps but one, 2,040 of them on the random
tables, where they are 45% of the uncertified later gaps. The fractional value is close: the cost
to prove minus the fractional optimum is 1.67 at the median and 3.5 at the 90% quantile (1 and 3
once the optimum is rounded up; 5% and 13% of the cost), and the three programs have the same
value at 2,101 of these items. One case split closes 1,642 of them (78%): on the number of
landings in a city at 1,548 (73%), on the arrivals in C_G by a time at 373, on the departures from
C_I by a time at 365, on whether a central flight is flown at 36. With the program of Proposition
3.8 in both cases, so that prices close each case, one split closes 1,630 (77%), 1,540 of them on
the landings in a city. No search met its limit. The one fastest point of this class (a random
table) is closed by none of the four; on Example 15.8 the fastest point is closed by a split on the
departures from C_I by time 9 (at most 2, or at least 3) or on the arrivals in C_G by time 11, and
not by the two others. There the least makespan is 24 and a fractional plan exists at 22.

**a: plans.** 344 items on 250 fronts. None has t = p + 1: with the run configurations `zeno` has
every plan there, as E17 found. They are at r = 2 (260 items; 22% of the map's uncertified items
at r = 2 and 13% of the tables'), r = 3 (55) and r = 4 (29); with 4 planes (228), 3 (107), 2 (9);
at the fastest point (185, a quarter of the uncertified fastest points), the first gap (44) and
later gaps (115). Every one of the 344 better plans flies between two cities, and none exists with
hub flights only. The true fastest makespan is below `zeno`'s by 4 at the median on the map (14 at
most) and by 2 on the tables (4 at most).

**d.** 36 items on 15 fronts of the random tables, 33 of them with n = 5 or 6 and 35 at r = 4:
CP-SAT did not finish within 120 s and the fractional model does not prove the bound.

**The fronts.** Of all instances, certified if every uncertified item of the front were closed by:

| | `ns-crossed` (3,000) | `asymmetric-between-hubs` (1,680) | both (4,680) |
|---|---|---|---|
| nothing more (`zeno` now) | 1,761 (59%) | 984 (59%) | 2,745 (59%) |
| `zeno`'s search with 5,000 iterations | 2,102 (70%) | 1,204 (72%) | 3,306 (71%) |
| `zeno`'s search with 20,000 iterations | 2,185 (73%) | 1,274 (76%) | 3,459 (74%) |
| the best prices of Proposition 3.8 (extracted, verified by `zeno::evaluatePrice`) | 2,218 (74%) | 1,284 (76%) | 3,502 (75%) |
| the best prices, also on the instance's central table | 2,355 (78%) | 1,521 (91%) | 3,876 (83%) |
| the best prices of Proposition 3.8, and one split closed by such prices | 2,531 (84%) | 1,321 (79%) | 3,852 (82%) |
| any bound of the fractional model, and one split | 2,682 (89%) | 1,566 (93%) | 4,248 (91%) |

Of the 1,935 fronts that `zeno` does not certify, 757 (39%) lack only prices that exist, 374 (19%)
lack a bound that the fractional model has on every item but not always on the least table, 540
(28%) have an item beyond the fractional model and no plan missing, 250 (13%) lack a plan, and 14
are undecided.

**Safety.** CP-SAT agrees with all 1,511 certified items it was given and has every plan of
`zeno`. The fractional model proves all 14,915 items that `zeno` certified by the work or the price
bound, and the program of b1 all 13,155 that it certified by prices, so the programs written here
agree with the solver where both speak. No prices accepted by `zeno::evaluatePrice` exceed the
least cost of a plan. Of the CP-SAT models at uncertified items, 38 did not finish: 36 are class d
and 2 are in class b by the linear program.

**Reading.** Three things are missing, in this order of size. Prices: more than half of what
`zeno` leaves open is closed by prices that exist. A linear program finds them all, the present
search finds five in six with five times its iterations, and both stay within the present
certificate. Then bounds that no price can give: on the random tables two uncertified gaps in five
need integrality, and one split on the landings of a city, with prices in each case, closes three
quarters of those; on the map this class is small, and the bound that is missing is the price bound
on the instance's own central flights, above all at the fastest point and for t = p + 1. Plans are
the smallest part: missing only for t ≥ p + 2, always with a central flight, mostly at r = 2 and
with 4 planes.

**What E18 does not show.** The sizes stop at n = 6 (random tables) and n = 4 (map), p ≤ 4 and
t ≤ 8; beyond, the flow model does not finish. The items of one front are not independent. The
classes b2 and c rest on the optimum of a linear program in floating point, compared with a
tolerance of 10⁻⁶; only the prices of b1 are checked in exact arithmetic, by `zeno`'s evaluation. A
split that closes an item is two linear programs, not a certificate: stating it, checking it and
proving its soundness are not done here, and a front may need a different split for each of its
gaps. The search at more iterations was run through E14's probe, without the work limits of the
default command. Both families satisfy the triangle inequality.
