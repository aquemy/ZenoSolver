# ZenoBench v1.0

222 instances of the bi-objective MultiZenoTravel planning problem (cost and makespan), chosen by one fixed rule
from a seeded pool: 3 per cell of map family × size band × front shape, spread by maximin. 75 small, 75 medium, 72
large. All 222 have a certified exact Pareto front, accepted by both certificate checkers.

| Family | Instances | Certified by |
|---|---|---|
| symmetric-line | 45 | the first build (3 Dec) |
| symmetric-clusters | 45 | the first build |
| asymmetric-beyond-goal | 45 | the first build |
| asymmetric-off-centre-line | 45 | the first build |
| asymmetric-between-hubs | 42 | a later solver (6 Dec, below); 14 cells, concave large has no candidate |

Every instance has `part` core. Two changes came after the first build, both below: the trap pairs selected with it
were removed, and the crossed family between the hubs, first an open part of 9 brackets, was selected by the cells
like the others once a later solver certified most of its pool.

## Files

| Path | Content |
|---|---|
| `index.tsv` | one row per instance: id, family (`regime`), seed and parameters of its draw, n, t, p, data and coordinates files with their sha256, `part`, and `pair` (empty since the trap pairs were removed) |
| `instances/STRATUM/ID.dat` | the data file: durations from C_I, durations from C_G (non-symmetric families), costs, then the central flights' durations |
| `instances/STRATUM/ID.coords` | the map: C_I, C_G and the cities, integer coordinates, one unit of length per unit of time |
| `describe/ID.json` | the solver's run: front, verdict, assumptions, statistics, the certificate with both checkers' verdicts, the descriptors |
| `statsjson/ID.json` | the solver's statistics: each gap of the front with the bound that closes it |
| `certificates/ID.cert` | the certificate of a certified front: the instance, the front, one plan per point |
| `splits/ID.splits` | for the one instance whose gaps a case split closes: the trees zeno verified, read with `--splits` (describe's `zeno_args`); the certificate holds them too, so checking needs only the certificate |
| `plans/ID.txt` | the front, then one plan per point, readable: one line per plane, legs as `from->to[depart,arrive]` with the passenger carried |
| `nh/ID.front` | the front of the plans without hand-over (no passenger changes plane), for the 180 certified instances of the four families whose front a theorem certifies; not established for the crossed family |
| `pddl/ID.pddl` | the PDDL problem for the domain `multi-zeno-travel.pddl`, without the front |
| `descriptors.tsv`, `extra.tsv`, `extra/ID.json`, `nh.tsv` | the descriptors, one row per instance; `extra.tsv`'s `lean_theorem`, `assumption` and `covered_by` say how each front is established |
| `nh-check.json` | the fronts without hand-over compared with the verified front program: 180 of 180 equal |
| `records.json` | the comparison with the records the selection read: no difference; `second_pass`, the 9 instances run again |
| `limits.json`, `build.json` | limits per run (300 s, 1.5 GiB, 30 s of refinement, one thread); the sha256 of the binaries and tools, the machine, the date; `second_pass`, those of the second pass |
| `MANIFEST.sha256` | the sha256 of every file above |

The solver's commit is written "anonymised" in `statsjson/` for the anonymous review; the camera-ready version
restores it.

## Second pass (5 Dec 2026)

The suite was built on 3 Dec. On 5 Dec, before its release, the 9 instances of the open part were described again
by a later version of the solver, under the same limits, the others keeping every file of the first build. That
version proves the bounds these crossed instances need (plans with flights between central cities, and the price
bounds on them), and certifies all 9; both certificate checkers accept each certificate. For one instance the
bounds alone leave 12 of its 46 gaps open: it closes them by a case split on the landings of the cities, whose trees
a search outside the solver found and the solver verifies (the certificate holds them, so the checkers need nothing
else). Every point the first build found is still achieved, and the 4 new points (3 instances) all lie where the
first build had left the front open, faster than a fastest point it had not certified. The PDDL problems are
unchanged. With no instance left open, the open part became the part `between-hubs`, and the suite was named
ZenoBench. `records.json` lists each instance (verdicts, points, new points, open gaps) and `build.json` the
binaries, tools and split trees of the second pass. The fronts without hand-over are not computed for the 9: they
are established for the four theorem-certified families only.

## Trap pairs removed (6 Dec 2026)

The selection also chose 8 trap pairs: an instance with a structural trap (needs a hand-over, a relaxation gap, a
greedy miss) and a control matched to it without the trap. The owner removed them on 6 Dec for simplicity, after the
planners' evaluation of 4-5 Dec and not on its results: 15 instances (7 trap instances and the 8 controls) and every
file of theirs. The trap instance that the core grid had also picked stays, as a core instance. No other file
changed. `build.json`'s `removed` entry lists them; the selection's `frozen.tsv` keeps the 204 selected.

## Between the hubs by the grid's cells (6 Dec 2026)

When the suite was selected, the solver certified 144 of the 440 pool instances of the family between the hubs, too
few to fill its cells, so 3 brackets per band were taken instead (the open part, certified by the second pass above).
The later solver certifies 331 of the 440 under the same limits. The owner decided on 6 Dec to select the family like
the other four: 42 instances in 14 cells, built and checked by that solver. 7 of the 9 instances of the open part are
among them and keep their files; the other 2 were removed (one the spreading passed over, and the instance whose
split trees were found outside the solver: without them it is not certified under the pool's limits). Only certified
instances are eligible, as in every family; for this one that leaves out pool instances the solver does not certify
(73 of 213 medium, 35 of 70 large), so its medium and large cells hold instances the solver proves. `build.json`'s
`between_hubs_cells` entry lists the instances added, kept and removed. The 35 added instances are evaluated on a
rental of their own with the same planners and budgets.

## Checking

`shasum -a 256 -c MANIFEST.sha256` checks every file. `check.py SUITE --zeno ZENO --check ZENO_CHECK` (with the
build tools, and the binaries of `build.json`'s `second_pass` entry, which also accept every certificate of the first
build) also re-runs both certificate checkers (on macOS the Lean one under the memory limit) and checks that each
certificate's instance is its data file's: a checker checks the instance written in the certificate, so a
certificate of another instance would pass it.

## Licence

Data and documentation: CC BY 4.0.
