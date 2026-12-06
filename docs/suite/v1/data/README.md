# ZenoBench v1.0

222 instances of the bi-objective MultiZenoTravel planning problem (cost and makespan), chosen by one fixed rule
from a seeded pool: 3 per cell of map family × size band × front shape, spread by maximin. 75 small, 75 medium, 72
large. All 222 have a certified exact Pareto front, accepted by both certificate checkers.

| Family | Instances | Cells |
|---|---|---|
| symmetric-line | 45 | 15 |
| symmetric-clusters | 45 | 15 |
| asymmetric-beyond-goal | 45 | 15 |
| asymmetric-off-centre-line | 45 | 15 |
| asymmetric-between-hubs | 42 | 14 (concave large has no candidate) |

Only instances the solver certifies under the pool's limits are eligible. For the four first families that is
nearly every pool instance; for asymmetric-between-hubs, whose maps cross, it is 331 of 440 (small 156 of 157,
medium 140 of 213, large 35 of 70), so its medium and large cells hold instances whose fronts the solver proves.

## Files

| Path | Content |
|---|---|
| `index.tsv` | one row per instance: id, family (`regime`), seed and parameters of its draw, n, t, p, data and coordinates files with their sha256, `part` (core) and `pair` (empty) |
| `instances/STRATUM/ID.dat` | the data file: durations from C_I, durations from C_G (non-symmetric families), costs, then the central flights' durations |
| `instances/STRATUM/ID.coords` | the map: C_I, C_G and the cities, integer coordinates, one unit of length per unit of time |
| `describe/ID.json` | the solver's run: front, verdict, assumptions, statistics, the certificate with both checkers' verdicts, the descriptors |
| `statsjson/ID.json` | the solver's statistics: each gap of the front with the bound that closes it |
| `certificates/ID.cert` | the certificate of the front: the instance, the front, one plan per point |
| `plans/ID.txt` | the front, then one plan per point, readable: one line per plane, legs as `from->to[depart,arrive]` with the passenger carried |
| `nh/ID.front` | the front of the plans without hand-over (no passenger changes plane), for the 180 instances of the four families whose front a theorem certifies; not established for asymmetric-between-hubs |
| `pddl/ID.pddl` | the PDDL problem for the domain `multi-zeno-travel.pddl`, without the front |
| `descriptors.tsv`, `extra.tsv`, `extra/ID.json`, `nh.tsv` | the descriptors, one row per instance; `extra.tsv`'s `lean_theorem`, `assumption` and `covered_by` say how each front is established |
| `nh-check.json` | the fronts without hand-over compared with the verified front program: 180 of 180 equal |
| `records.json` | each instance's run compared with the record the selection read: no difference |
| `limits.json`, `build.json` | limits per run (300 s, 1.5 GiB, 30 s of refinement, one thread); the sha256 of the solver's binaries and of the tools, the machine, the date |
| `MANIFEST.sha256` | the sha256 of every file above |

`statsjson/` writes the solver's commit as "anonymised"; `build.json` identifies the binaries by their sha256.

## Checking

`shasum -a 256 -c MANIFEST.sha256` checks every file. `check.py SUITE --zeno ZENO --check ZENO_CHECK` (with the
build tools and the most recent binaries of `build.json`, which accept every certificate of the suite) also re-runs
both certificate checkers (on macOS the Lean one under the memory limit) and checks that each certificate's instance
is its data file's: a checker checks the instance written in the certificate, so a certificate of another instance
would pass it.

## Licence

Data and documentation: CC BY 4.0.
