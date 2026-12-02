# E15, the coverage map: how many fronts zeno certifies exactly, by (n, p, t)

## The question

The exact front of MultiZenoTravel is a theorem for symmetric instances, under (A1-NS), for aligned
instances and for one plane (`doc/theory/exact-front.md`, Theorems 4.5 and 5.12, Corollaries 5.6 and
5.18). For an instance with a crossed pair of cities (d_x < d_y and d̄_y < d̄_x) whose central flights
violate (A1-NS), no theorem gives the front of two planes or more. `zeno` then reports achieved
points, and calls them the front only when bounds that hold for these central flights close every
gap: lemma R, the work bound for the fastest point (Proposition 3.7) and the price bound
(Proposition 3.8). E13 and E14 give totals on tiny instances (122 of 150 crossed fronts exact).

E15 measures where zeno certifies: the share of instances whose whole front is exact, cell by cell
over the number of central cities n, of planes p and of passengers t. It is a measurement. It proves
nothing about the instances it did not draw.

## Design

This section was written before the run. `run.py` holds the same constants.

**Families.** Every instance is a draw of `bench/tools/pool.py` (`draw_one`, imported, unchanged), so
it meets its regime's conditions by the tool's Python test and by zeno's own report.

| Family | Role | Durations | Pool spec | Instances per cell |
|---|---|---|---|---|
| `asymmetric-between-hubs` | crossed | a map: cities between the hubs | `durations` [5, 30], `hub_distance` 30, `detour` 1.25, `costs` [0, 40] | 100 |
| `ns-crossed` | crossed | random tables under (AΔ) | `durations` [1, 9], `costs` [0, 9], `tight` 0.5 | 100 |
| `asymmetric-beyond-goal` | control, aligned | a map: cities beyond C_G | `durations` [5, 30], `hub_distance` 12, `slope` 1, `costs` [0, 40] | 20 |
| `ns-aligned` | control, aligned | random tables under (AΔ) | `durations` [1, 9], `costs` [0, 9], `tight` 0.5 | 20 |
| `symmetric-line` | control, symmetric | a map: cities on the bisector | `durations` [10, 30], `costs` [0, 40] | 20 |
| `sym-metric` | control, symmetric | random points | `side` 30, `costs` [0, 40] | 20 |

The values are those of `bench/pool-example.json`; the random tables are the construction of E12 to
E14. The two crossed families violate (A1-NS), satisfy (AΔ) and have at least one crossed pair. The
controls are exact by Theorem 5.12 (aligned) and Theorem 4.5 (symmetric), so their coverage should be
100% wherever zeno's refinement finishes within the time limit.

**Cost structure.** As the pool tool draws it: n integers uniform in `costs`, then the association of
draw i is entry i mod 3 of `anti`, `independent`, `correlated`. `independent` keeps the values in the
order drawn; `correlated` gives the dearer values to the cities with the larger d + d̄; `anti` gives
them to the cities with the smaller d + d̄. A cell of 100 instances holds 34, 33 and 33 of them.

**Grid.** n in 2, 3, 4, 5, 6, 8, 12; p in 1, 2, 3, 4, 6; t = p + r for r in 0, 1, 2, 3, 4, 6, and
t = 2p and t = 3p. That is 6 values of t for p ≤ 3 and 7 for p = 4 and p = 6: 32 pairs (p, t), 224
cells per family.

**Seeds.** The experiment's seed is 0. The cell (n, p, t) of a family is the pool spec above with
`n` = [n, n], `t` = [t, t], `p` = [p, p], `associations` = [anti, independent, correlated] and
`seed` = 10000 n + 100 p + t; its instances are the draws 0 to N − 1. The pool tool seeds draw i of
family F with the first 8 bytes of sha256("K/seed/i"), K the family's seed key. So every cell and
every family draws its own instances, and `pool.py draw` on the same spec writes the same data files.
The truth sample and the time-limit sample are drawn with `random.Random("0/<family>/<n>/<p>/<t>/truth")`
and `random.Random("0/<family>/time")`.

**The sweep.** For every instance, one run:

    zeno -n N -t T -p P -d FILE --threads 1 --refine-seconds 10 --stats-json STATS --certificate CERT

then `zeno check CERT` and the Lean `zeno-check CERT` on every certificate written (all of them, no
sample), and for p = 1 `zeno --no-handover`, whose front is the front of all plans (Corollary 5.18).

**Limits.** One thread per run. `--refine-seconds 10` is the time limit of an instance: zeno stops
refining its bracket and starts no price search after 10 s (its default is 30 s, on every core). A
pilot on other seeds (8 instances in each of 14 cells per crossed family) set it: of its 160
instances with t ≤ 9, one ran out of time, and of its 64 with t ≥ 12, 17 did. A run killed after
300 s counts as failed, a checker that takes more than 120 s on a certificate is counted apart. 4
processes. The sweep starts no cell after 6 hours; a cell it did not start, or where an instance
failed, is listed as not filled.

**Measures per cell**, with 95% Wilson intervals for the shares:

- *whole front exact*: zeno reports the front exact, writes a certificate, and `zeno check` and the
  Lean `zeno-check` both accept it;
- *fastest point certified*, and by which bound: `work`, `price`, or the bracket's own bound
  (lemma R; any kind for the controls);
- for the fronts that are not exact: the number of uncertified gaps; the makespan ratio at the fast
  end, M_1 over the best lower bound on the fastest makespan, when the fastest point is not
  certified; the cost ratio in each uncertified gap, C_k over the best lower bound that holds for
  these flights on the cost of a plan of makespan below M_{k+1} (lemma R at the gap's level, the
  cost of the next certified gap, and (2t − p) c_min);
- the closed-form bracket of the fastest makespan, ⌈(2t − p) Φ₀ / p⌉ ≤ fastest ≤ (2⌈t/p⌉ − 1) Φ₀ with
  Φ₀ = min_x (d_x + d̄_x), whose two sides are equal when p divides t: how often zeno's fastest point
  is the lower side, the upper side, and whether p | t always certifies it;
- zeno's wall time. The machine is shared (load average above 15 on 16 cores before the run), so
  the timings are indicative only, and so is every verdict that depends on the time limit. An
  instance *ran out of time* when its price search skipped a target because the 10 s had passed, or
  when a gap is open because the balanced program did not finish and the bracket took 9.5 s or more.

**The truth on a sample.** The time-expanded integer flow model of `doc/theory/checks/flowplan.py`
with the instance's central flights, solved by CP-SAT on one thread (300 s per model, every plan
found re-simulated by `flowplan.simulate`), as in E14. Per crossed family and cell with n in 2, 3, 4
and (p, t) in (1, 1), (1, 2), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5) for `ns-crossed`
and (1, 1), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (3, 5) for `asymmetric-between-hubs` (its
durations are three times longer; a pilot on other seeds found its models of (1, 2) and (2, 5) too
slow): up to 10 instances that are not exact and up to 5 exact ones. For every gap k, the least cost
of a plan of makespan at most M_{k+1} − 1; for the fastest point, whether a plan of makespan at most
M_1 − 1 exists, and if one does, the fastest makespan of all plans, by bisection down to the work
bound (the same model without its objective, as in E13).

- An uncertified gap whose least cost is C_k, or an uncertified fastest point with no faster plan:
  zeno's value is the true one and *only the bound is missing*.
- A least cost below C_k, or a faster plan: *a plan is missing*. The same model without central
  flights then says whether hub flights alone give that plan.
- An instance has only the bound missing when all its uncertified gaps and its fastest point do:
  zeno's points are then the front of all plans.

For p = 1 the truth is known for every instance, not a sample: Corollary 5.18.

**The time limit.** Up to 30 instances per crossed family that are not exact and ran out of time are
run again with `--refine-seconds 60`.

**Pass.** The coverage is not a criterion. The run fails if a bound that zeno counts as certified is
contradicted by the flow model on the sample (a certified gap with a cheaper plan, a certified
fastest point with a faster plan) or, for one plane, if a front it reports exact is not the front of
Corollary 5.18; if a checker rejects a certificate that zeno wrote; if zeno writes a certificate
without reporting the front exact, or the reverse; if a fastest point, or a plan of the flow model,
is below the work bound; if a symmetric front is not exact; or if an instance of the sample fails
(a model that reaches its time limit is counted as unresolved, not as a failure). A contradiction is
reported first.

## Running

```sh
cmake --preset release && cmake --build --preset release -j
(cd lean && lake build zeno-check zeno-front)
cd experiments && uv sync
uv run python E15_coverage/run.py            # the whole experiment; exit code 0 = pass
uv run python E15_coverage/run.py --tables   # the tables again, from summary.json
```

Finished cells are kept under `build/experiments/E15_coverage/` per commit, binary and design, so an
interrupted run resumes. `ZS_E15_INSTANCES` caps the instances per cell and `ZS_E15_NS` restricts n,
for a quick run. Results, in `experiments/results/E15_coverage/`: `summary.json` (the families, the
map as counts under `coverage`, the margins, the sample, the criteria), `cells.csv` (every measure of
every cell), `truth.csv` (every level solved by the flow model), `manifest.json` (commit, machine,
load, limits, binaries) and `tables.md` (the tables below).

## Results

<!-- tables: begin (generated by run.py) -->
<!-- tables: end -->

## Reading

To be written from the results.
