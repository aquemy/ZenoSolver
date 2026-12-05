# E22, case splits on the landings: the gaps beyond the fractional model that the kind `split` closes

## The question

E18 classified what `zeno` leaves uncertified on crossed instances. In its class c (2,112 items, all
gaps but one) no plan is missing and no price exists: the fractional flow model has a fractional plan
below the cost to prove, and the price bound of Proposition 3.8 holds for fractional plans. E18
measured that one case split on the number of landings in a city, with the program of Proposition 3.8
in both cases, closes 1,540 of them (73%). A split was then two linear programs: nothing stated it,
checked it or proved it sound.

The kind `split` of a certificate does (`doc/theory/exact-front.md`, Proposition 8.14 and Theorem
8.15, machine-checked). A gap is closed by a **tree**: a branch names a city x and a number k and
splits the plans by their number of landings in x, at most k or at least k + 1; a leaf closes its
case by a price bound with *charges* on the landings. Both checkers verify it (`zeno check`,
`zeno-check`), on the least central table that (T) allows, or on the central flights that the
certificate lists. The two cases of a branch cover every plan, so a tree may be as deep as its gap
needs: more than one split, on more than one city.

`zeno` does not search for trees. `zeno --splits FILE` reads them, verifies each with the checker's
own evaluation, and writes the kind for a gap that nothing else certifies.

E22 measures how many gaps of E18's class c a tree closes, with today's solver, and whether the
certificates hold: it is a measurement of the kind and of one search for trees, not of the solver.

## Design

Written after a pilot (8 fronts, to choose the limits) and before the run. `run.py` holds the same
constants.

**Items.** The gaps of class c of E18's committed `items.csv`, on its two crossed families: 2,111
gaps on 583 fronts (its one fastest point of class c is left out: `split` is a kind of the gaps).
Each front is drawn again (E15's cells, seeds and draws, through E18's code) and solved by E15's
command, `--threads 1 --refine-seconds 10 --stats-json`. A gap of E18 is then in one state:

- **points changed**: today's front has no gap with E18's level and cost (the solver has gained
  plans since: the thread configurations);
- **certified without a tree**: today's default command certifies it;
- **tree** or **no tree**: it is still uncertified with the same two points, and is searched.

**The search** (`splits.py`; HiGHS, one thread). A branch and bound on the numbers of landings in
the cities. A node is the linear program of Proposition 3.8 on the least central table that (T)
allows (planes in the time-expanded network, passengers on the flights without time), with one row
per city for its number of landings, bounded by the node's box. Two things differ from E18's
program, both to match the checkers' network: a city may be landed in from itself at its cost and no
time (the flight of duration 0 from a city to itself, Definition 1.1), and a passenger may be left
behind at a price above every bound, so that a node is never infeasible and always has duals. A node
whose optimum, rounded up, reaches the cost is tried as a leaf: its duals are scaled by a
denominator q (1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 60, 120, 360, 1,000, 10,000, 1,000,000
in turn) and rounded, into prices on the flights and charges on the cities, and the leaf is kept at
the first q for which `splits.leaf_bound`, an evaluation in exact integers written here, reaches the
cost. Otherwise the node is split on the city whose number of landings is the most fractional, at
the integers around it. The search fails at a node whose plan has whole numbers of landings in every
city it may split on, or whose duals give no verified leaf, and at its limits: 60 programs per gap
and per set of cities, 120 s per program. It is run with one city at a time, then with all cities,
and the first tree found is kept.

**zeno with the trees.** The trees of a front go to `zeno --splits FILE --certificate`. A gap is
*closed* when `zeno` certifies it with the kind `split`. A certificate is written when the front is
exact; every certificate goes to `zeno check` and to the Lean `zeno-check`.

**Mutants.** On 300 certificates that use the kind (all of them if fewer): E8's seven mutations, the
token `T` removed, and seven mutations of the tree of one gap: the charges of a leaf dropped, its
prices halved, its denominator doubled, the two cases of a branch swapped, the number of a branch
moved by one, a branch replaced by one of its cases, the level lowered by one. A mutation of a tree
must be rejected exactly when the mutated tree no longer reaches the cost of its gap, by
`splits.tree_bound` on the certificate's own table (a third evaluation, in Python, beside the two
checkers').

**The fixed case.** `fixed/asymmetric-between-hubs.M.d2.c1k-0000.dat` (n = 4, t = 12, p = 4; a map
with durations in the hundreds, levels near 1,700): 47 points, the fastest point certified by the
work bound, 34 of 46 gaps by prices, and 12 gaps open. `fixed/….splits` holds 12 trees found by the
same search with longer limits (up to 3,000 s per program on a loaded machine; the search of a gap
takes 1 to 10 minutes). The run checks that `zeno` certifies the 12 gaps with them, writes a
certificate, and that both checkers accept it.

**Pass.** The shares are not a criterion. The run fails if an instance fails; if a tree that the
search returns is not accepted by `zeno` for its gap (the evaluation written here and `zeno`'s would
disagree); if `zeno` reports a front exact and writes no certificate, or the reverse; if a checker
rejects a certificate; if the two checkers disagree on a mutant, or one accepts a mutant that must be
rejected; or if the fixed case is not certified.

**Limits.** 3 worker processes by default (`ZS_EXPERIMENT_WORKERS`); HiGHS on one thread per
program; CP-SAT is not used. Every finished front is kept in `build/experiments/E22_split/`, so an
interrupted run resumes.

## Results

The tables are in `../results/E22_split/tables.md` and the items in `items.csv`, both written by
`run.py`; the numbers below are theirs. Shares are given with 95% Wilson intervals in
`summary.json`.

The run passed: 0 problems, no instance failed. It took 240 s on 3 processes, on a machine loaded by
other work (load average 25 at the start): the times are indicative only.

**The gaps.** All 2,111 gaps of E18's class c are still uncertified today, with the same two
points, on the 583 fronts: none is certified by the default command, as expected of a gap that no
price closes. A tree closes 1,967 of them (93%; 95% interval 92% to 94%), and `zeno` accepts every
tree that the search returns.

| | Gaps | Closed by a tree |
|---|---|---|
| all | 2,111 | 1,967 (93%) |
| `ns-crossed` | 2,039 | 1,907 (94%) |
| `asymmetric-between-hubs` | 72 | 60 (83%) |
| r = 1 | 106 | 90 (85%) |
| r = 2 | 226 | 194 (86%) |
| r = 3 | 883 | 819 (93%) |
| r = 4 | 896 | 864 (96%) |
| p = 2 | 1,151 | 1,085 (94%) |
| p = 3 | 692 | 646 (93%) |
| p = 4 | 268 | 236 (88%) |
| n = 2, 3, 4, 5, 6 | 87, 378, 543, 542, 561 | 97%, 95%, 94%, 92%, 91% |

**Against E18's forecast.** E18 found one split on the landings of a city, with prices in both
cases, at 1,540 of these gaps (73%). A tree closes 1,535 of those, and 432 of the 571 others (76%):
the gain is the depth. Of the 481 gaps that none of E18's four kinds of single split closes with
prices, a tree closes 371. Five gaps of E18's 1,540 have no tree here. The program here has the flight from a city to itself,
which E18's did not have and the checkers' network has (a floor on the landings of a city then costs
at most the cost of the city per landing); whether that is the cause at these five was not checked.

**The trees.** 1,219 trees (62%) have one branch, on one city: E18's single split. The 748 others
split on 2 to 6 cities, with up to 12 branches on a chain and 30 leaves (2 leaves at the median, 8 at
the 90% quantile). The largest denominator of a tree is 1 in 690 trees, one of `zeno`'s (1, 2, 3, 4,
6, 8, 12) in 1,521 (77%), and at most 360. A gap takes 7 linear programs at the median, 70 at most,
and 0.04 s (0.28 s at the 90% quantile, 6.3 s at most): the levels of these instances are below 200.

**Without a tree: 144 gaps.** At all of them the search ends at a fractional plan whose numbers of
landings are whole in every city: no further split on the landings separates it (19 of them also
met the limit of 60 programs with one of the sets of cities). They are 7% of the class. At 34 of them E18 found a single split with prices, at 29 on another
quantity only (the departures from C_I or the arrivals in C_G by a time, or whether a central
flight is flown): the kind has no branch on those.

**The fronts.** None of the 583 fronts is exact before. With the trees 462 are (79%): 425 of 534
random tables and 37 of 49 maps. `zeno` writes 462 certificates, each with the kind `split`, 39 of
them with listed central flights (the kind is then verified on them); both checkers accept all 462.
A certificate has 4.6 kB at the median and 38 kB at most. Of the 121 other fronts, 106 have a gap of the
class without a tree, and 15 have another item uncertified (a fastest point, or a gap of another of
E18's classes).

**Mutants.** 300 certificates, 4,157 mutants, 3,790 that must be rejected: both checkers reject all
of them, and give the same verdict on every mutant.

| Mutation | Mutants | Must be rejected | Rejected by both |
|---|---|---|---|
| E8's seven (a point dropped, a cost or a makespan lowered, a leg shifted, a passenger changed, an assumption dropped, a gap weakened to `relaxed`) | 1,765 | 1,460 | 1,760 |
| the token `T` removed | 300 | 300 | 300 |
| the charges of a leaf dropped | 300 | 300 | 300 |
| the prices of a leaf halved | 292 | 258 | 258 |
| the denominator of a leaf doubled | 300 | 282 | 282 |
| the two cases of a branch swapped | 300 | 300 | 300 |
| the number of a branch moved by one | 300 | 296 | 296 |
| a branch replaced by one of its cases | 300 | 294 | 294 |
| the level lowered by one | 300 | 300 | 300 |

The mutants that need not be rejected are those whose tree still reaches the cost (a leaf with
slack, a branch whose other case was not needed), 5 shifted legs that leave the plan valid, which
both checkers accept, and the 300 gaps weakened to `relaxed`, which both reject. Dropping the charges of a leaf or swapping the cases of a branch is
never harmless on these certificates.

**The fixed case.** `asymmetric-between-hubs.M.d2.c1k-0000`: without the trees, 47 points, the
fastest point certified, 34 of 46 gaps certified (by prices), 12 not. With the 12 trees, 46 of 46:
the front is exact, assuming `T`. Seven trees have one branch (six on city 2, the most expensive
and the one on the shortest route between the hubs; one on city 1), four have two branches on two
cities, one has four branches on cities 2 and 4; 31 leaves in all, denominators 1, 5, 60 and 120. The
certificate has 41 kB; `zeno check` accepts it in 0.01 s and the Lean `zeno-check` in 0.16 s. At
these 12 gaps the program of Proposition 3.8 is 0.2% to 3.1% below the cost to prove, on the least
table and on the instance's own table alike.

**Reading.** A gap beyond the fractional model is, 13 times in 14 on these families, closed by
cases on the numbers of landings in the cities, with prices in each case; the certificate is a few
kilobytes and both checkers verify it in the time of a price bound per leaf. One split is the
common case and a third of the trees need more, which is why the kind is a tree. What stays open
needs a quantity other than the landings.

## What E22 does not show

The sizes are E18's: n ≤ 6 on the random tables, n ≤ 4 on the map, p ≤ 4, t ≤ 8; the fixed case is
one instance beyond them. The trees come from one search, which stops at a plan with whole numbers
of landings in every city: a gap without a tree is not a gap that no tree closes, and it may need a
split on another quantity (E18: the departures from C_I or the arrivals in C_G by a time), which the
kind does not have. The search is outside the solver, in floating point; only its output is checked,
in exact integers, three times. The items of one front are not independent. Both families satisfy
the triangle inequality.
