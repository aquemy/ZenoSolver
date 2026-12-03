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

Not run yet.
