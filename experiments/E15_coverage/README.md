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

## The rule on checkers (changed after the run)

The design above says that a checker that takes more than 120 s is counted apart and that a
rejection fails the run. The first run (commit `3adb944`) called *rejected* every exit status other
than 0, and kept neither the status nor the output. That is wrong: a checker that crashes or is
killed has not rejected anything. The rule is now, in `verdict` of `run.py`:

- *accepted*: the checker exits with 0;
- *rejected*: it runs to its end and says no (a positive exit status and `certificate rejected`
  from `zeno check`, `rejected: ...` from the Lean checker, or `zeno check`'s parse error);
- *unfinished*: anything else, that is the time limit, a signal (killed, out of memory), or a
  non-zero exit with no verdict printed.

Only a rejection fails the run. Unfinished checks are counted and listed with their exit status and
their last lines of output (`certificates.checker_unfinished_list` in `summary.json`; the column
`checker_timeouts` of `cells.csv` keeps its name and counts them). An instance whose check is
unfinished is not counted as exact, as before.

Why, and on what evidence. In the first run the Lean checker's exit status was not 0 on one of
40,010 certificates (`ns-aligned`, n = 12, p = 6, t = 18, draw 13, an aligned control), within its
120 s, and the run failed for it. Solved again three times, the instance gave one and the same
certificate each time; `zeno check` accepts it; and the Lean checker, left to finish, accepts it
after 50 minutes with 32.7 GB of memory at its peak. The first run's exit is therefore not a
verdict on the certificate; a process killed for memory is the likely cause, which the first run
cannot establish since it kept no trace.

The results were then written again from the first run's cache (`ZS_E15_REUSE`, the rows solved at
`3adb944`, same binaries and design): no instance is drawn or solved again, except the one whose
outcome the first run could not classify. For that one the instance is solved again as in the
sweep and both checkers run on its certificate with a limit of 3 hours; an acceptance that needs
more than the sweep's 120 s is recorded (`certificates.checked_again`) and the instance stays
*unfinished* in the sweep's measure, so that every instance is judged with the same limit.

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

Generated by `run.py` from `summary.json` and `cells.csv` in `experiments/results/E15_coverage/` (commit `3adb944`); never typed by hand. A share reads: percent [95% Wilson interval]. The cells of the crossed families hold 100 instances unless they say otherwise.

### By family

| Family | Role | Instances | Whole front exact | Fastest point certified | Fronts of one point | Exact among fronts of two points or more | Ran out of time |
|---|---|---|---|---|---|---|---|
| `asymmetric-between-hubs` | crossed, map | 22400 | 44% [43, 45] | 71% [70, 72] | 8117 | 21% [20, 21] | 536 |
| `ns-crossed` | crossed, random table | 22400 | 55% [54, 56] | 86% [85, 86] | 9596 | 30% [29, 31] | 371 |
| `asymmetric-beyond-goal` | aligned, map | 4480 | 98% [98, 98] | 100% [100, 100] | 1757 | 97% [96, 97] | 78 |
| `ns-aligned` | aligned, random table | 4480 | 99% [99, 99] | 100% [100, 100] | 1857 | 99% [98, 99] | 26 |
| `symmetric-line` | symmetric, map | 4480 | 100% [100, 100] | 100% [100, 100] | 1850 | 100% [100, 100] | 0 |
| `sym-metric` | symmetric, random points | 4480 | 100% [100, 100] | 100% [100, 100] | 1766 | 100% [100, 100] | 0 |

### The crossed families by n (pooled over p and t)

| Family | n | Instances | Whole front exact | Fronts of two points or more | Exact among them | Fastest point certified | Ran out of time |
|---|---|---|---|---|---|---|---|
| `asymmetric-between-hubs` | 2 | 3200 | 66% [65, 68] | 1599 | 44% [41, 46] | 86% [85, 87] | 0 |
| `asymmetric-between-hubs` | 3 | 3200 | 52% [50, 53] | 1925 | 28% [26, 30] | 77% [76, 78] | 0 |
| `asymmetric-between-hubs` | 4 | 3200 | 43% [41, 44] | 2054 | 20% [18, 21] | 70% [68, 71] | 29 |
| `asymmetric-between-hubs` | 5 | 3200 | 39% [38, 41] | 2116 | 17% [16, 19] | 67% [65, 69] | 45 |
| `asymmetric-between-hubs` | 6 | 3200 | 37% [35, 38] | 2164 | 16% [14, 17] | 65% [63, 67] | 72 |
| `asymmetric-between-hubs` | 8 | 3200 | 36% [34, 38] | 2172 | 14% [12, 15] | 65% [63, 67] | 172 |
| `asymmetric-between-hubs` | 12 | 3200 | 35% [34, 37] | 2253 | 13% [12, 15] | 67% [65, 68] | 218 |
| `ns-crossed` | 2 | 3200 | 75% [73, 76] | 1356 | 52% [50, 55] | 90% [89, 91] | 0 |
| `ns-crossed` | 3 | 3200 | 63% [62, 65] | 1769 | 40% [38, 43] | 91% [90, 92] | 1 |
| `ns-crossed` | 4 | 3200 | 57% [55, 59] | 1863 | 32% [30, 34] | 89% [88, 90] | 17 |
| `ns-crossed` | 5 | 3200 | 54% [52, 55] | 1908 | 29% [27, 31] | 88% [87, 89] | 37 |
| `ns-crossed` | 6 | 3200 | 50% [49, 52] | 1949 | 26% [24, 28] | 86% [85, 87] | 47 |
| `ns-crossed` | 8 | 3200 | 46% [44, 48] | 1957 | 21% [19, 23] | 82% [81, 84] | 100 |
| `ns-crossed` | 12 | 3200 | 41% [39, 42] | 2002 | 18% [16, 20] | 75% [73, 76] | 169 |

### `asymmetric-between-hubs`: whole front exact, by n and p (pooled over t)

| n | p = 1 | p = 2 | p = 3 | p = 4 | p = 6 |
|---|---|---|---|---|---|
| 2 | 70% [66, 73] | 69% [65, 72] | 64% [60, 68] | 63% [60, 67] | 67% [63, 70] |
| 3 | 60% [56, 64] | 53% [49, 57] | 50% [46, 54] | 45% [41, 49] | 51% [47, 55] |
| 4 | 56% [52, 59] | 48% [44, 52] | 40% [37, 44] | 34% [31, 38] | 38% [34, 41] |
| 5 | 55% [51, 59] | 43% [39, 47] | 36% [32, 40] | 33% [30, 37] | 33% [29, 36] |
| 6 | 53% [49, 57] | 40% [36, 43] | 33% [29, 37] | 29% [26, 32] | 31% [28, 35] |
| 8 | 51% [47, 55] | 40% [36, 44] | 34% [30, 38] | 28% [25, 31] | 29% [26, 33] |
| 12 | 52% [48, 56] | 40% [36, 44] | 32% [28, 35] | 27% [24, 30] | 29% [26, 33] |

### `ns-crossed`: whole front exact, by n and p (pooled over t)

| n | p = 1 | p = 2 | p = 3 | p = 4 | p = 6 |
|---|---|---|---|---|---|
| 2 | 76% [73, 79] | 78% [75, 81] | 76% [72, 79] | 70% [67, 74] | 73% [70, 77] |
| 3 | 60% [56, 64] | 68% [64, 71] | 63% [59, 66] | 60% [56, 63] | 67% [63, 70] |
| 4 | 59% [55, 63] | 58% [54, 62] | 55% [51, 59] | 57% [53, 60] | 57% [53, 60] |
| 5 | 54% [49, 57] | 58% [54, 62] | 53% [49, 57] | 52% [48, 55] | 52% [49, 56] |
| 6 | 53% [49, 57] | 54% [49, 57] | 49% [45, 53] | 47% [44, 51] | 49% [45, 53] |
| 8 | 50% [46, 54] | 50% [47, 54] | 46% [42, 50] | 41% [38, 45] | 43% [39, 46] |
| 12 | 51% [47, 55] | 44% [40, 48] | 42% [38, 46] | 34% [30, 37] | 35% [32, 39] |

### `asymmetric-between-hubs`: share of instances whose whole front is exact

p = 1:

| n | t = 1 (r = 0, p divides t) | t = 2 (r = 1, p divides t) | t = 3 (r = 2, p divides t) | t = 4 (r = 3, p divides t) | t = 5 (r = 4, p divides t) | t = 7 (r = 6, p divides t) |
|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 81% [72, 87] | 57% [47, 66] | 62% [52, 71] | 57% [47, 66] | 62% [52, 71] |
| 3 | 100% [96, 100] | 63% [53, 72] | 52% [42, 62] | 46% [37, 56] | 47% [38, 57] | 54% [44, 63] |
| 4 | 100% [96, 100] | 55% [45, 64] | 39% [30, 49] | 44% [35, 54] | 50% [40, 60] | 45% [36, 55] |
| 5 | 100% [96, 100] | 45% [36, 55] | 45% [36, 55] | 46% [37, 56] | 47% [38, 57] | 46% [37, 56] |
| 6 | 100% [96, 100] | 45% [36, 55] | 41% [32, 51] | 49% [39, 59] | 38% [29, 48] | 44% [35, 54] |
| 8 | 100% [96, 100] | 45% [36, 55] | 38% [29, 48] | 43% [34, 53] | 39% [30, 49] | 43% [34, 53] |
| 12 | 100% [96, 100] | 43% [34, 53] | 41% [32, 51] | 43% [34, 53] | 45% [36, 55] | 41% [32, 51] |

p = 2:

| n | t = 2 (r = 0, p divides t) | t = 3 (r = 1) | t = 4 (r = 2, p divides t) | t = 5 (r = 3) | t = 6 (r = 4, p divides t) | t = 8 (r = 6, p divides t) |
|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 78% [69, 85] | 82% [73, 88] | 37% [28, 47] | 58% [48, 67] | 58% [48, 67] |
| 3 | 100% [96, 100] | 54% [44, 63] | 59% [49, 68] | 8% [4, 15] | 50% [40, 60] | 45% [36, 55] |
| 4 | 100% [96, 100] | 37% [28, 47] | 52% [42, 62] | 4% [2, 10] | 46% [37, 56] | 47% [38, 57] |
| 5 | 100% [96, 100] | 25% [18, 34] | 48% [38, 58] | 1% [0, 5] | 44% [35, 54] | 42% [33, 52] |
| 6 | 100% [96, 100] | 13% [8, 21] | 41% [32, 51] | 2% [1, 7] | 41% [32, 51] | 40% [31, 50] |
| 8 | 100% [96, 100] | 7% [3, 14] | 44% [35, 54] | 6% [3, 12] | 43% [34, 53] | 41% [32, 51] |
| 12 | 100% [96, 100] | 7% [3, 14] | 45% [36, 55] | 5% [2, 11] | 45% [36, 55] | 40% [31, 50] |

p = 3:

| n | t = 3 (r = 0, p divides t) | t = 4 (r = 1) | t = 5 (r = 2) | t = 6 (r = 3, p divides t) | t = 7 (r = 4) | t = 9 (r = 6, p divides t) |
|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 45% [36, 55] | 80% [71, 87] | 74% [65, 82] | 22% [15, 31] | 63% [53, 72] |
| 3 | 100% [96, 100] | 27% [19, 36] | 46% [37, 56] | 57% [47, 66] | 18% [12, 27] | 52% [42, 62] |
| 4 | 100% [96, 100] | 12% [7, 20] | 22% [15, 31] | 52% [42, 62] | 9% [5, 16] | 48% [38, 58] |
| 5 | 100% [96, 100] | 5% [2, 11] | 13% [8, 21] | 45% [36, 55] | 7% [3, 14] | 44% [35, 54] |
| 6 | 100% [96, 100] | 3% [1, 8] | 4% [2, 10] | 42% [33, 52] | 8% [4, 15] | 41% [32, 51] |
| 8 | 100% [96, 100] | 1% [0, 5] | 3% [1, 8] | 48% [38, 58] | 5% [2, 11] | 46% [37, 56] |
| 12 | 100% [96, 100] | 0% [0, 4] | 6% [3, 12] | 39% [30, 49] | 2% [1, 7] | 42% [33, 52] |

p = 4:

| n | t = 4 (r = 0, p divides t) | t = 5 (r = 1) | t = 6 (r = 2) | t = 7 (r = 3) | t = 8 (r = 4, p divides t) | t = 10 (r = 6) | t = 12 (r = 8, p divides t) |
|---|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 53% [43, 62] | 77% [68, 84] | 39% [30, 49] | 82% [73, 88] | 34% [25, 44] | 57% [47, 66] |
| 3 | 100% [96, 100] | 24% [17, 33] | 53% [43, 62] | 15% [9, 23] | 61% [51, 70] | 8% [4, 15] | 53% [43, 62] |
| 4 | 100% [96, 100] | 13% [8, 21] | 31% [23, 41] | 2% [1, 7] | 44% [35, 54] | 3% [1, 8] | 45% [36, 55] |
| 5 | 100% [96, 100] | 9% [5, 16] | 21% [14, 30] | 1% [0, 5] | 46% [37, 56] | 7% [3, 14] | 47% [38, 57] |
| 6 | 100% [96, 100] | 1% [0, 5] | 11% [6, 19] | 0% [0, 4] | 45% [36, 55] | 1% [0, 5] | 45% [36, 55] |
| 8 | 100% [96, 100] | 0% [0, 4] | 2% [1, 7] | 0% [0, 4] | 46% [37, 56] | 6% [3, 12] | 40% [31, 50] |
| 12 | 100% [96, 100] | 0% [0, 4] | 5% [2, 11] | 0% [0, 4] | 41% [32, 51] | 2% [1, 7] | 39% [30, 49] |

p = 6:

| n | t = 6 (r = 0, p divides t) | t = 7 (r = 1) | t = 8 (r = 2) | t = 9 (r = 3) | t = 10 (r = 4) | t = 12 (r = 6, p divides t) | t = 18 (r = 12, p divides t) |
|---|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 43% [34, 53] | 47% [38, 57] | 78% [69, 85] | 72% [63, 80] | 71% [61, 79] | 56% [46, 65] |
| 3 | 100% [96, 100] | 28% [20, 37] | 24% [17, 33] | 55% [45, 64] | 44% [35, 54] | 57% [47, 66] | 48% [38, 58] |
| 4 | 100% [96, 100] | 11% [6, 19] | 14% [9, 22] | 33% [25, 43] | 10% [6, 17] | 48% [38, 58] | 47% [38, 57] |
| 5 | 100% [96, 100] | 7% [3, 14] | 10% [6, 17] | 11% [6, 19] | 7% [3, 14] | 47% [38, 57] | 46% [37, 56] |
| 6 | 100% [96, 100] | 3% [1, 8] | 3% [1, 8] | 13% [8, 21] | 5% [2, 11] | 48% [38, 58] | 45% [36, 55] |
| 8 | 100% [96, 100] | 0% [0, 4] | 2% [1, 7] | 3% [1, 8] | 7% [3, 14] | 50% [40, 60] | 44% [35, 54] |
| 12 | 100% [96, 100] | 0% [0, 4] | 0% [0, 4] | 13% [8, 21] | 5% [2, 11] | 42% [33, 52] | 44% [35, 54] |

### `ns-crossed`: share of instances whose whole front is exact

p = 1:

| n | t = 1 (r = 0, p divides t) | t = 2 (r = 1, p divides t) | t = 3 (r = 2, p divides t) | t = 4 (r = 3, p divides t) | t = 5 (r = 4, p divides t) | t = 7 (r = 6, p divides t) |
|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 91% [84, 95] | 78% [69, 85] | 61% [51, 70] | 60% [50, 69] | 67% [57, 75] |
| 3 | 100% [96, 100] | 63% [53, 72] | 58% [48, 67] | 51% [41, 61] | 44% [35, 54] | 46% [37, 56] |
| 4 | 100% [96, 100] | 64% [54, 73] | 55% [45, 64] | 48% [38, 58] | 40% [31, 50] | 47% [38, 57] |
| 5 | 100% [96, 100] | 55% [45, 64] | 38% [29, 48] | 42% [33, 52] | 44% [35, 54] | 42% [33, 52] |
| 6 | 100% [96, 100] | 55% [45, 64] | 42% [33, 52] | 39% [30, 49] | 39% [30, 49] | 45% [36, 55] |
| 8 | 100% [96, 100] | 45% [36, 55] | 39% [30, 49] | 39% [30, 49] | 39% [30, 49] | 40% [31, 50] |
| 12 | 100% [96, 100] | 45% [36, 55] | 41% [32, 51] | 40% [31, 50] | 38% [29, 48] | 41% [32, 51] |

p = 2:

| n | t = 2 (r = 0, p divides t) | t = 3 (r = 1) | t = 4 (r = 2, p divides t) | t = 5 (r = 3) | t = 6 (r = 4, p divides t) | t = 8 (r = 6, p divides t) |
|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 84% [76, 90] | 91% [84, 95] | 63% [53, 72] | 70% [60, 78] | 61% [51, 70] |
| 3 | 100% [96, 100] | 67% [57, 75] | 80% [71, 87] | 46% [37, 56] | 55% [45, 64] | 57% [47, 66] |
| 4 | 100% [96, 100] | 62% [52, 71] | 60% [50, 69] | 34% [25, 44] | 49% [39, 59] | 45% [36, 55] |
| 5 | 100% [96, 100] | 61% [51, 70] | 60% [50, 69] | 37% [28, 47] | 48% [38, 58] | 42% [33, 52] |
| 6 | 100% [96, 100] | 61% [51, 70] | 51% [41, 61] | 29% [21, 39] | 38% [29, 48] | 42% [33, 52] |
| 8 | 100% [96, 100] | 43% [34, 53] | 49% [39, 59] | 23% [16, 32] | 45% [36, 55] | 43% [34, 53] |
| 12 | 100% [96, 100] | 26% [18, 35] | 45% [36, 55] | 17% [11, 26] | 38% [29, 48] | 38% [29, 48] |

p = 3:

| n | t = 3 (r = 0, p divides t) | t = 4 (r = 1) | t = 5 (r = 2) | t = 6 (r = 3, p divides t) | t = 7 (r = 4) | t = 9 (r = 6, p divides t) |
|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 50% [40, 60] | 92% [85, 96] | 82% [73, 88] | 57% [47, 66] | 74% [65, 82] |
| 3 | 100% [96, 100] | 47% [38, 57] | 74% [65, 82] | 62% [52, 71] | 37% [28, 47] | 56% [46, 65] |
| 4 | 100% [96, 100] | 40% [31, 50] | 56% [46, 65] | 54% [44, 63] | 29% [21, 39] | 50% [40, 60] |
| 5 | 100% [96, 100] | 40% [31, 50] | 44% [35, 54] | 59% [49, 68] | 35% [26, 45] | 41% [32, 51] |
| 6 | 100% [96, 100] | 23% [16, 32] | 45% [36, 55] | 48% [38, 58] | 36% [27, 46] | 42% [33, 52] |
| 8 | 100% [96, 100] | 28% [20, 37] | 34% [25, 44] | 50% [40, 60] | 22% [15, 31] | 43% [34, 53] |
| 12 | 100% [96, 100] | 21% [14, 30] | 26% [18, 35] | 47% [38, 57] | 18% [12, 27] | 39% [30, 49] |

p = 4:

| n | t = 4 (r = 0, p divides t) | t = 5 (r = 1) | t = 6 (r = 2) | t = 7 (r = 3) | t = 8 (r = 4, p divides t) | t = 10 (r = 6) | t = 12 (r = 8, p divides t) |
|---|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 48% [38, 58] | 66% [56, 75] | 66% [56, 75] | 91% [84, 95] | 55% [45, 64] | 67% [57, 75] |
| 3 | 100% [96, 100] | 45% [36, 55] | 75% [66, 82] | 47% [38, 57] | 69% [59, 77] | 39% [30, 49] | 43% [34, 53] |
| 4 | 100% [96, 100] | 38% [29, 48] | 73% [64, 81] | 35% [26, 45] | 66% [56, 75] | 37% [28, 47] | 47% [38, 57] |
| 5 | 100% [96, 100] | 43% [34, 53] | 56% [46, 65] | 30% [22, 40] | 56% [46, 65] | 30% [22, 40] | 47% [38, 57] |
| 6 | 100% [96, 100] | 37% [28, 47] | 56% [46, 65] | 27% [19, 36] | 48% [38, 58] | 24% [17, 33] | 39% [30, 49] |
| 8 | 100% [96, 100] | 24% [17, 33] | 38% [29, 48] | 19% [13, 28] | 49% [39, 59] | 16% [10, 24] | 43% [34, 53] |
| 12 | 100% [96, 100] | 7% [3, 14] | 17% [11, 26] | 17% [11, 26] | 39% [30, 49] | 14% [9, 22] | 41% [32, 51] |

p = 6:

| n | t = 6 (r = 0, p divides t) | t = 7 (r = 1) | t = 8 (r = 2) | t = 9 (r = 3) | t = 10 (r = 4) | t = 12 (r = 6, p divides t) | t = 18 (r = 12, p divides t) |
|---|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 40% [31, 50] | 42% [33, 52] | 86% [78, 91] | 85% [77, 91] | 91% [84, 95] | 70% [60, 78] |
| 3 | 100% [96, 100] | 54% [44, 63] | 58% [48, 67] | 72% [63, 80] | 65% [55, 74] | 70% [60, 78] | 48% [38, 58] |
| 4 | 100% [96, 100] | 40% [31, 50] | 44% [35, 54] | 55% [45, 64] | 56% [46, 65] | 56% [46, 65] | 46% [37, 56] |
| 5 | 100% [96, 100] | 38% [29, 48] | 39% [30, 49] | 56% [46, 65] | 43% [34, 53] | 50% [40, 60] | 40% [31, 50] |
| 6 | 100% [96, 100] | 34% [25, 44] | 41% [32, 51] | 40% [31, 50] | 44% [35, 54] | 42% [33, 52] | 42% [33, 52] |
| 8 | 100% [96, 100] | 22% [15, 31] | 24% [17, 33] | 37% [28, 47] | 26% [18, 35] | 49% [39, 59] | 40% [31, 50] |
| 12 | 100% [96, 100] | 10% [6, 17] | 12% [7, 20] | 19% [13, 28] | 24% [17, 33] | 43% [34, 53] | 40% [31, 50] |

### `asymmetric-between-hubs`: share of instances whose fastest point is certified

p = 1:

| n | t = 1 (r = 0, p divides t) | t = 2 (r = 1, p divides t) | t = 3 (r = 2, p divides t) | t = 4 (r = 3, p divides t) | t = 5 (r = 4, p divides t) | t = 7 (r = 6, p divides t) |
|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] |
| 3 | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] |
| 4 | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] |
| 5 | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] |
| 6 | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] |
| 8 | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] |
| 12 | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] |

p = 2:

| n | t = 2 (r = 0, p divides t) | t = 3 (r = 1) | t = 4 (r = 2, p divides t) | t = 5 (r = 3) | t = 6 (r = 4, p divides t) | t = 8 (r = 6, p divides t) |
|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 79% [70, 86] | 100% [96, 100] | 71% [61, 79] | 100% [96, 100] | 100% [96, 100] |
| 3 | 100% [96, 100] | 61% [51, 70] | 100% [96, 100] | 34% [25, 44] | 100% [96, 100] | 100% [96, 100] |
| 4 | 100% [96, 100] | 48% [38, 58] | 100% [96, 100] | 15% [9, 23] | 100% [96, 100] | 100% [96, 100] |
| 5 | 100% [96, 100] | 37% [28, 47] | 100% [96, 100] | 17% [11, 26] | 100% [96, 100] | 100% [96, 100] |
| 6 | 100% [96, 100] | 17% [11, 26] | 100% [96, 100] | 22% [15, 31] | 100% [96, 100] | 100% [96, 100] |
| 8 | 100% [96, 100] | 15% [9, 23] | 100% [96, 100] | 32% [24, 42] | 100% [96, 100] | 100% [96, 100] |
| 12 | 100% [96, 100] | 17% [11, 26] | 100% [96, 100] | 54% [44, 63] | 100% [96, 100] | 100% [96, 100] |

p = 3:

| n | t = 3 (r = 0, p divides t) | t = 4 (r = 1) | t = 5 (r = 2) | t = 6 (r = 3, p divides t) | t = 7 (r = 4) | t = 9 (r = 6, p divides t) |
|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 47% [38, 57] | 81% [72, 87] | 100% [96, 100] | 59% [49, 68] | 100% [96, 100] |
| 3 | 100% [96, 100] | 32% [24, 42] | 63% [53, 72] | 100% [96, 100] | 42% [33, 52] | 100% [96, 100] |
| 4 | 100% [96, 100] | 13% [8, 21] | 39% [30, 49] | 100% [96, 100] | 19% [13, 28] | 100% [96, 100] |
| 5 | 100% [96, 100] | 8% [4, 15] | 25% [18, 34] | 100% [96, 100] | 21% [14, 30] | 100% [96, 100] |
| 6 | 100% [96, 100] | 7% [3, 14] | 18% [12, 27] | 100% [96, 100] | 22% [15, 31] | 100% [96, 100] |
| 8 | 100% [96, 100] | 1% [0, 5] | 17% [11, 26] | 100% [96, 100] | 32% [24, 42] | 100% [96, 100] |
| 12 | 100% [96, 100] | 0% [0, 4] | 17% [11, 26] | 100% [96, 100] | 46% [37, 56] | 100% [96, 100] |

p = 4:

| n | t = 4 (r = 0, p divides t) | t = 5 (r = 1) | t = 6 (r = 2) | t = 7 (r = 3) | t = 8 (r = 4, p divides t) | t = 10 (r = 6) | t = 12 (r = 8, p divides t) |
|---|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 54% [44, 63] | 79% [70, 86] | 80% [71, 87] | 100% [96, 100] | 60% [50, 69] | 100% [96, 100] |
| 3 | 100% [96, 100] | 26% [18, 35] | 65% [55, 74] | 46% [37, 56] | 100% [96, 100] | 21% [14, 30] | 100% [96, 100] |
| 4 | 100% [96, 100] | 14% [9, 22] | 42% [33, 52] | 15% [9, 23] | 100% [96, 100] | 14% [9, 22] | 100% [96, 100] |
| 5 | 100% [96, 100] | 13% [8, 21] | 30% [22, 40] | 3% [1, 8] | 100% [96, 100] | 21% [14, 30] | 100% [96, 100] |
| 6 | 100% [96, 100] | 3% [1, 8] | 18% [12, 27] | 0% [0, 4] | 100% [96, 100] | 17% [11, 26] | 100% [96, 100] |
| 8 | 100% [96, 100] | 0% [0, 4] | 12% [7, 20] | 0% [0, 4] | 100% [96, 100] | 30% [22, 40] | 100% [96, 100] |
| 12 | 100% [96, 100] | 0% [0, 4] | 15% [9, 23] | 0% [0, 4] | 100% [96, 100] | 32% [24, 42] | 100% [96, 100] |

p = 6:

| n | t = 6 (r = 0, p divides t) | t = 7 (r = 1) | t = 8 (r = 2) | t = 9 (r = 3) | t = 10 (r = 4) | t = 12 (r = 6, p divides t) | t = 18 (r = 12, p divides t) |
|---|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 43% [34, 53] | 49% [39, 59] | 78% [69, 85] | 77% [68, 84] | 100% [96, 100] | 100% [96, 100] |
| 3 | 100% [96, 100] | 30% [22, 40] | 26% [18, 35] | 63% [53, 72] | 57% [47, 66] | 100% [96, 100] | 100% [96, 100] |
| 4 | 100% [96, 100] | 12% [7, 20] | 18% [12, 27] | 48% [38, 58] | 29% [21, 39] | 100% [96, 100] | 100% [96, 100] |
| 5 | 100% [96, 100] | 11% [6, 19] | 11% [6, 19] | 21% [14, 30] | 23% [16, 32] | 100% [96, 100] | 100% [96, 100] |
| 6 | 100% [96, 100] | 5% [2, 11] | 7% [3, 14] | 31% [23, 41] | 14% [9, 22] | 100% [96, 100] | 100% [96, 100] |
| 8 | 100% [96, 100] | 0% [0, 4] | 3% [1, 8] | 10% [6, 17] | 28% [20, 37] | 100% [96, 100] | 100% [96, 100] |
| 12 | 100% [96, 100] | 0% [0, 4] | 1% [0, 5] | 26% [18, 35] | 30% [22, 40] | 100% [96, 100] | 100% [96, 100] |

### `ns-crossed`: share of instances whose fastest point is certified

p = 1:

| n | t = 1 (r = 0, p divides t) | t = 2 (r = 1, p divides t) | t = 3 (r = 2, p divides t) | t = 4 (r = 3, p divides t) | t = 5 (r = 4, p divides t) | t = 7 (r = 6, p divides t) |
|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] |
| 3 | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] |
| 4 | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] |
| 5 | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] |
| 6 | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] |
| 8 | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] |
| 12 | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] | 100% [96, 100] |

p = 2:

| n | t = 2 (r = 0, p divides t) | t = 3 (r = 1) | t = 4 (r = 2, p divides t) | t = 5 (r = 3) | t = 6 (r = 4, p divides t) | t = 8 (r = 6, p divides t) |
|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 89% [81, 94] | 100% [96, 100] | 88% [80, 93] | 100% [96, 100] | 100% [96, 100] |
| 3 | 100% [96, 100] | 79% [70, 86] | 100% [96, 100] | 86% [78, 91] | 100% [96, 100] | 100% [96, 100] |
| 4 | 100% [96, 100] | 84% [76, 90] | 100% [96, 100] | 82% [73, 88] | 100% [96, 100] | 100% [96, 100] |
| 5 | 100% [96, 100] | 77% [68, 84] | 100% [96, 100] | 79% [70, 86] | 100% [96, 100] | 100% [96, 100] |
| 6 | 100% [96, 100] | 74% [65, 82] | 100% [96, 100] | 69% [59, 77] | 100% [96, 100] | 100% [96, 100] |
| 8 | 100% [96, 100] | 66% [56, 75] | 100% [96, 100] | 66% [56, 75] | 100% [96, 100] | 100% [96, 100] |
| 12 | 100% [96, 100] | 47% [38, 57] | 100% [96, 100] | 44% [35, 54] | 100% [96, 100] | 100% [96, 100] |

p = 3:

| n | t = 3 (r = 0, p divides t) | t = 4 (r = 1) | t = 5 (r = 2) | t = 6 (r = 3, p divides t) | t = 7 (r = 4) | t = 9 (r = 6, p divides t) |
|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 56% [46, 65] | 94% [88, 97] | 100% [96, 100] | 79% [70, 86] | 100% [96, 100] |
| 3 | 100% [96, 100] | 62% [52, 71] | 90% [83, 94] | 100% [96, 100] | 74% [65, 82] | 100% [96, 100] |
| 4 | 100% [96, 100] | 62% [52, 71] | 85% [77, 91] | 100% [96, 100] | 68% [58, 76] | 100% [96, 100] |
| 5 | 100% [96, 100] | 53% [43, 62] | 86% [78, 91] | 100% [96, 100] | 73% [64, 81] | 100% [96, 100] |
| 6 | 100% [96, 100] | 49% [39, 59] | 79% [70, 86] | 100% [96, 100] | 75% [66, 82] | 100% [96, 100] |
| 8 | 100% [96, 100] | 57% [47, 66] | 73% [64, 81] | 100% [96, 100] | 56% [46, 65] | 100% [96, 100] |
| 12 | 100% [96, 100] | 31% [23, 41] | 57% [47, 66] | 100% [96, 100] | 44% [35, 54] | 100% [96, 100] |

p = 4:

| n | t = 4 (r = 0, p divides t) | t = 5 (r = 1) | t = 6 (r = 2) | t = 7 (r = 3) | t = 8 (r = 4, p divides t) | t = 10 (r = 6) | t = 12 (r = 8, p divides t) |
|---|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 52% [42, 62] | 73% [64, 81] | 87% [79, 92] | 100% [96, 100] | 84% [76, 90] | 100% [96, 100] |
| 3 | 100% [96, 100] | 60% [50, 69] | 86% [78, 91] | 83% [74, 89] | 100% [96, 100] | 82% [73, 88] | 100% [96, 100] |
| 4 | 100% [96, 100] | 54% [44, 63] | 89% [81, 94] | 79% [70, 86] | 100% [96, 100] | 73% [64, 81] | 100% [96, 100] |
| 5 | 100% [96, 100] | 56% [46, 65] | 74% [65, 82] | 70% [60, 78] | 100% [96, 100] | 75% [66, 82] | 100% [96, 100] |
| 6 | 100% [96, 100] | 52% [42, 62] | 73% [64, 81] | 64% [54, 73] | 100% [96, 100] | 56% [46, 65] | 100% [96, 100] |
| 8 | 100% [96, 100] | 47% [38, 57] | 63% [53, 72] | 52% [42, 62] | 100% [96, 100] | 45% [36, 55] | 100% [96, 100] |
| 12 | 100% [96, 100] | 23% [16, 32] | 43% [34, 53] | 34% [25, 44] | 100% [96, 100] | 29% [21, 39] | 100% [96, 100] |

p = 6:

| n | t = 6 (r = 0, p divides t) | t = 7 (r = 1) | t = 8 (r = 2) | t = 9 (r = 3) | t = 10 (r = 4) | t = 12 (r = 6, p divides t) | t = 18 (r = 12, p divides t) |
|---|---|---|---|---|---|---|---|
| 2 | 100% [96, 100] | 41% [32, 51] | 47% [38, 57] | 91% [84, 95] | 90% [83, 94] | 100% [96, 100] | 100% [96, 100] |
| 3 | 100% [96, 100] | 67% [57, 75] | 63% [53, 72] | 83% [74, 89] | 86% [78, 91] | 100% [96, 100] | 100% [96, 100] |
| 4 | 100% [96, 100] | 59% [49, 68] | 55% [45, 64] | 81% [72, 87] | 85% [77, 91] | 100% [96, 100] | 100% [96, 100] |
| 5 | 100% [96, 100] | 63% [53, 72] | 59% [49, 68] | 82% [73, 88] | 78% [69, 85] | 100% [96, 100] | 100% [96, 100] |
| 6 | 100% [96, 100] | 50% [40, 60] | 65% [55, 74] | 66% [56, 75] | 82% [73, 88] | 100% [96, 100] | 100% [96, 100] |
| 8 | 100% [96, 100] | 39% [30, 49] | 47% [38, 57] | 55% [45, 64] | 66% [56, 75] | 100% [96, 100] | 100% [96, 100] |
| 12 | 100% [96, 100] | 18% [12, 27] | 31% [23, 41] | 40% [31, 50] | 56% [46, 65] | 100% [96, 100] | 100% [96, 100] |

### Controls: the cells below 100%

| Family | n | p | t | Exact | Instances | Ran out of time | Checker timeouts | Open gaps: balanced program not finished | Open gaps: no schedule found |
|---|---|---|---|---|---|---|---|---|---|
| `asymmetric-beyond-goal` | 3 | 6 | 18 | 19 | 20 | 0 | 0 | 0 | 1 |
| `asymmetric-beyond-goal` | 4 | 6 | 18 | 18 | 20 | 2 | 0 | 8 | 0 |
| `asymmetric-beyond-goal` | 5 | 4 | 12 | 19 | 20 | 1 | 0 | 11 | 1 |
| `asymmetric-beyond-goal` | 5 | 6 | 18 | 12 | 20 | 7 | 0 | 169 | 1 |
| `asymmetric-beyond-goal` | 6 | 4 | 12 | 15 | 20 | 5 | 0 | 157 | 0 |
| `asymmetric-beyond-goal` | 6 | 6 | 18 | 12 | 20 | 8 | 0 | 328 | 0 |
| `asymmetric-beyond-goal` | 8 | 3 | 9 | 18 | 20 | 2 | 0 | 75 | 0 |
| `asymmetric-beyond-goal` | 8 | 4 | 10 | 19 | 20 | 0 | 1 | 0 | 0 |
| `asymmetric-beyond-goal` | 8 | 4 | 12 | 14 | 20 | 6 | 0 | 277 | 0 |
| `asymmetric-beyond-goal` | 8 | 6 | 12 | 17 | 20 | 3 | 0 | 20 | 0 |
| `asymmetric-beyond-goal` | 8 | 6 | 18 | 12 | 20 | 8 | 0 | 379 | 0 |
| `asymmetric-beyond-goal` | 12 | 3 | 9 | 14 | 20 | 6 | 0 | 287 | 0 |
| `asymmetric-beyond-goal` | 12 | 4 | 10 | 14 | 20 | 6 | 0 | 389 | 0 |
| `asymmetric-beyond-goal` | 12 | 4 | 12 | 12 | 20 | 7 | 1 | 383 | 0 |
| `asymmetric-beyond-goal` | 12 | 6 | 12 | 14 | 20 | 6 | 0 | 163 | 0 |
| `asymmetric-beyond-goal` | 12 | 6 | 18 | 6 | 20 | 11 | 3 | 529 | 0 |
| `ns-aligned` | 4 | 6 | 18 | 19 | 20 | 1 | 0 | 6 | 2 |
| `ns-aligned` | 5 | 6 | 18 | 16 | 20 | 3 | 1 | 55 | 0 |
| `ns-aligned` | 6 | 6 | 18 | 15 | 20 | 4 | 1 | 66 | 0 |
| `ns-aligned` | 8 | 4 | 12 | 18 | 20 | 2 | 0 | 29 | 0 |
| `ns-aligned` | 8 | 6 | 12 | 19 | 20 | 1 | 0 | 5 | 0 |
| `ns-aligned` | 8 | 6 | 18 | 13 | 20 | 6 | 1 | 177 | 0 |
| `ns-aligned` | 12 | 3 | 9 | 19 | 20 | 0 | 1 | 0 | 0 |
| `ns-aligned` | 12 | 4 | 12 | 16 | 20 | 2 | 2 | 27 | 0 |
| `ns-aligned` | 12 | 6 | 18 | 9 | 20 | 7 | 3 | 163 | 0 |

### The fastest point: which bound, and the closed-form bracket

| Family | Certified | by `work` | by `price` | by the bracket's bound | by `closed` (symmetric) | Fastest = lower side | Fastest = upper side | Above the upper side | p divides t: instances | of which fastest = lower side | of which certified |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `asymmetric-between-hubs` | 71% [70, 72] | 14136 | 1750 | 3 | 0 | 63% [62, 64] | 59% [59, 60] | 0 | 13300 | 13300 | 13300 |
| `ns-crossed` | 86% [85, 86] | 14265 | 4502 | 469 | 0 | 65% [65, 66] | 61% [60, 61] | 0 | 13300 | 13300 | 13300 |
| `asymmetric-beyond-goal` | 100% [100, 100] | 0 | 0 | 4475 | 0 | 61% [60, 62] | 60% [59, 61] | 0 | 2660 | 2660 | 2660 |
| `ns-aligned` | 100% [100, 100] | 0 | 0 | 4480 | 0 | 71% [69, 72] | 63% [62, 64] | 0 | 2660 | 2660 | 2660 |
| `symmetric-line` | 100% [100, 100] | 0 | 0 | 0 | 4480 | 75% [74, 76] | 69% [67, 70] | 0 | 2660 | 2660 | 2660 |
| `sym-metric` | 100% [100, 100] | 0 | 0 | 0 | 4480 | 75% [74, 77] | 69% [67, 70] | 0 | 2660 | 2660 | 2660 |

### The gaps: which bound

| Family | Gaps | Certified | by lemma R (`relaxed`) | by `price` | by the other bounds | Uncertified, by the bound of the bracket that closed them without holding for these flights |
|---|---|---|---|---|---|---|
| `asymmetric-between-hubs` | 121998 | 16% [16, 17] | 375 | 19570 | 0 | balanced 27762, lagrangian 14608, open 5801, roles 53858, search 24 |
| `ns-crossed` | 134077 | 38% [38, 39] | 1893 | 49416 | 0 | balanced 21427, lagrangian 4396, open 4289, roles 52649, search 7 |
| `asymmetric-beyond-goal` | 47468 | 93% [93, 94] | 0 | 0 | 44290 | open 3178 |
| `ns-aligned` | 37793 | 99% [98, 99] | 3119 | 0 | 34144 | open 530 |
| `symmetric-line` | 38431 | 100% [100, 100] | 38083 | 0 | 348 | none |
| `sym-metric` | 44434 | 100% [100, 100] | 44034 | 0 | 400 | none |

### The fronts that are not exact

| Family | Instances | Ran out of time | Fastest point open | Only the fastest point open | With uncertified gaps | of which they are the first gaps of the front | Gaps | Uncertified gaps | per instance: median, 90%, max | Makespan ratio at the fast end: median, max | Cost ratio in the gaps: median, 90%, max | Gaps with lower bound 0 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `asymmetric-between-hubs` | 12543 | 536 | 6511 | 2572 | 9971 | 9555 | 115053 | 102053 | 5, 21, 91 | 1.10, 1.95 | 2.77, 154.00, inf | 10146 |
| `ns-crossed` | 10061 | 371 | 3164 | 1809 | 8252 | 3723 | 121178 | 82768 | 5, 21, 101 | 1.22, 2.08 | 1.89, inf, inf | 12200 |
| `asymmetric-beyond-goal` | 85 | 78 | 5 | 5 | 80 | 2 | 4439 | 3178 | 41, 63, 85 | 1.13, 1.13 | 1.49, 9.75, inf | 218 |
| `ns-aligned` | 36 | 26 | 0 | 10 | 26 | 0 | 1568 | 530 | 18, 31, 35 | none | 1.18, 1.61, inf | 18 |
| `symmetric-line` | 0 | | | | | | | | | | | |
| `sym-metric` | 0 | | | | | | | | | | | |

### What drives the coverage (crossed families, margins over the grid)

| n | `asymmetric-between-hubs`: whole front | fastest point | instances | `ns-crossed`: whole front | fastest point | instances |
|---|---|---|---|---|---|---|
| 2 | 66% [65, 68] | 86% [85, 87] | 3200 | 75% [73, 76] | 90% [89, 91] | 3200 |
| 3 | 52% [50, 53] | 77% [76, 78] | 3200 | 63% [62, 65] | 91% [90, 92] | 3200 |
| 4 | 43% [41, 44] | 70% [68, 71] | 3200 | 57% [55, 59] | 89% [88, 90] | 3200 |
| 5 | 39% [38, 41] | 67% [65, 69] | 3200 | 54% [52, 55] | 88% [87, 89] | 3200 |
| 6 | 37% [35, 38] | 65% [63, 67] | 3200 | 50% [49, 52] | 86% [85, 87] | 3200 |
| 8 | 36% [34, 38] | 65% [63, 67] | 3200 | 46% [44, 48] | 82% [81, 84] | 3200 |
| 12 | 35% [34, 37] | 67% [65, 68] | 3200 | 41% [39, 42] | 75% [73, 76] | 3200 |

| p | `asymmetric-between-hubs`: whole front | fastest point | instances | `ns-crossed`: whole front | fastest point | instances |
|---|---|---|---|---|---|---|
| 1 | 57% [55, 58] | 100% [100, 100] | 4200 | 58% [56, 59] | 100% [100, 100] | 4200 |
| 2 | 48% [46, 49] | 79% [78, 80] | 4200 | 59% [57, 60] | 91% [90, 92] | 4200 |
| 3 | 41% [40, 43] | 64% [63, 66] | 4200 | 55% [53, 56] | 83% [82, 84] | 4200 |
| 4 | 37% [36, 38] | 57% [56, 59] | 4900 | 52% [50, 53] | 79% [78, 80] | 4900 |
| 6 | 40% [38, 41] | 58% [57, 60] | 4900 | 54% [52, 55] | 78% [77, 80] | 4900 |

| r = t - p | `asymmetric-between-hubs`: whole front | fastest point | instances | `ns-crossed`: whole front | fastest point | instances |
|---|---|---|---|---|---|---|
| 0 | 100% [100, 100] | 100% [100, 100] | 3500 | 100% [100, 100] | 100% [100, 100] | 3500 |
| 1 | 25% [24, 27] | 37% [35, 39] | 3500 | 44% [43, 46] | 65% [63, 66] | 3500 |
| 2 | 33% [32, 35] | 58% [57, 60] | 3500 | 51% [50, 53] | 81% [80, 82] | 3500 |
| 3 | 29% [28, 31] | 59% [57, 61] | 3500 | 45% [43, 47] | 82% [81, 84] | 3500 |
| 4 | 35% [34, 37] | 74% [73, 76] | 3500 | 47% [45, 49] | 89% [88, 90] | 3500 |
| 6 | 40% [39, 42] | 86% [84, 87] | 3500 | 46% [45, 48] | 93% [92, 94] | 3500 |
| 8 | 47% [43, 50] | 100% [99, 100] | 700 | 47% [43, 50] | 100% [99, 100] | 700 |
| 12 | 47% [43, 51] | 100% [99, 100] | 700 | 47% [43, 50] | 100% [99, 100] | 700 |

| p divides t | `asymmetric-between-hubs`: whole front | fastest point | instances | `ns-crossed`: whole front | fastest point | instances |
|---|---|---|---|---|---|---|
| no | 17% [17, 18] | 28% [28, 29] | 9100 | 42% [41, 43] | 65% [64, 66] | 9100 |
| yes | 62% [61, 63] | 100% [100, 100] | 13300 | 64% [63, 65] | 100% [100, 100] | 13300 |

| t / p | `asymmetric-between-hubs`: whole front | fastest point | instances | `ns-crossed`: whole front | fastest point | instances |
|---|---|---|---|---|---|---|
| 1 | 100% [100, 100] | 100% [100, 100] | 3500 | 100% [100, 100] | 100% [100, 100] | 3500 |
| between 1 and 2 | 20% [19, 21] | 27% [26, 28] | 7000 | 44% [43, 45] | 64% [63, 66] | 7000 |
| 2 | 52% [51, 54] | 100% [100, 100] | 3500 | 59% [58, 61] | 100% [100, 100] | 3500 |
| between 2 and 3 | 9% [8, 11] | 32% [30, 34] | 2100 | 33% [31, 35] | 68% [66, 70] | 2100 |
| 3 | 47% [45, 48] | 100% [100, 100] | 3500 | 48% [47, 50] | 100% [100, 100] | 3500 |
| 4 or more (p divides t) | 47% [45, 48] | 100% [100, 100] | 2800 | 46% [44, 48] | 100% [100, 100] | 2800 |

| cost association | `asymmetric-between-hubs`: whole front | fastest point | instances | `ns-crossed`: whole front | fastest point | instances |
|---|---|---|---|---|---|---|
| anti | 23% [22, 24] | 71% [70, 72] | 7616 | 30% [29, 31] | 86% [85, 86] | 7616 |
| correlated | 69% [68, 70] | 71% [70, 72] | 7392 | 86% [85, 87] | 86% [86, 87] | 7392 |
| independent | 40% [39, 42] | 71% [70, 72] | 7392 | 50% [49, 51] | 86% [85, 86] | 7392 |

| crossed pairs | `asymmetric-between-hubs`: whole front | fastest point | instances | `ns-crossed`: whole front | fastest point | instances |
|---|---|---|---|---|---|---|
| 1 | 66% [65, 68] | 86% [85, 88] | 3317 | 71% [69, 72] | 93% [92, 93] | 5687 |
| 2 | 56% [53, 59] | 82% [80, 85] | 1145 | 60% [59, 62] | 91% [90, 92] | 2967 |
| 3-4 | 48% [46, 50] | 74% [72, 76] | 2584 | 55% [54, 57] | 89% [88, 90] | 3659 |
| 5-8 | 41% [40, 43] | 68% [67, 70] | 4005 | 48% [47, 50] | 84% [83, 85] | 3904 |
| 9-16 | 37% [36, 38] | 65% [64, 66] | 4963 | 44% [42, 46] | 79% [78, 81] | 2968 |
| 17-32 | 36% [34, 38] | 65% [63, 67] | 3186 | 42% [40, 44] | 75% [73, 77] | 2398 |
| 33+ | 35% [34, 37] | 67% [65, 68] | 3200 | 38% [34, 41] | 68% [65, 72] | 817 |

| crossed pairs, within n | `asymmetric-between-hubs`: whole front | fastest point | instances | `ns-crossed`: whole front | fastest point | instances |
|---|---|---|---|---|---|---|
| n = 2, at or above the median | 66% [65, 68] | 86% [85, 87] | 3200 | 75% [73, 76] | 90% [89, 91] | 3200 |
| n = 3, below the median | 57% [54, 60] | 83% [81, 85] | 1235 | 67% [65, 70] | 96% [95, 97] | 1459 |
| n = 3, at or above the median | 48% [46, 50] | 73% [71, 75] | 1965 | 60% [58, 62] | 86% [84, 88] | 1741 |
| n = 4, below the median | 50% [46, 54] | 77% [74, 80] | 626 | 61% [58, 63] | 94% [93, 95] | 1508 |
| n = 4, at or above the median | 41% [39, 43] | 68% [66, 69] | 2574 | 54% [51, 56] | 85% [83, 87] | 1692 |
| n = 5, below the median | 41% [39, 44] | 70% [67, 72] | 1416 | 60% [57, 62] | 96% [94, 97] | 1225 |
| n = 5, at or above the median | 38% [36, 40] | 65% [62, 67] | 1784 | 50% [48, 52] | 84% [82, 85] | 1975 |
| n = 6, below the median | 39% [37, 42] | 67% [65, 70] | 1279 | 55% [52, 57] | 93% [92, 94] | 1388 |
| n = 6, at or above the median | 35% [33, 37] | 64% [61, 66] | 1921 | 47% [45, 49] | 81% [79, 82] | 1812 |
| n = 8, below the median | 36% [33, 38] | 66% [63, 68] | 1253 | 49% [47, 52] | 90% [88, 91] | 1405 |
| n = 8, at or above the median | 36% [34, 38] | 65% [63, 67] | 1947 | 43% [41, 46] | 76% [74, 78] | 1795 |
| n = 12, below the median | 35% [32, 38] | 65% [62, 68] | 1227 | 42% [40, 44] | 79% [77, 81] | 1572 |
| n = 12, at or above the median | 36% [34, 38] | 68% [66, 70] | 1973 | 39% [37, 42] | 71% [69, 73] | 1628 |

| points of the front | `asymmetric-between-hubs`: whole front | fastest point | instances | `ns-crossed`: whole front | fastest point | instances |
|---|---|---|---|---|---|---|
| 1 | 85% [84, 86] | 85% [84, 86] | 8117 | 89% [88, 89] | 89% [88, 89] | 9596 |
| 2 | 45% [43, 47] | 49% [47, 51] | 2585 | 70% [68, 72] | 72% [70, 74] | 1776 |
| 3-4 | 39% [37, 41] | 61% [59, 63] | 3176 | 61% [59, 63] | 84% [82, 85] | 2201 |
| 5-8 | 16% [15, 18] | 62% [61, 64] | 3245 | 32% [30, 34] | 84% [83, 85] | 2935 |
| 9-16 | 1% [0, 1] | 63% [62, 65] | 3105 | 9% [8, 10] | 84% [82, 85] | 3271 |
| 17-32 | 0% [0, 0] | 76% [74, 78] | 1666 | 1% [1, 2] | 90% [88, 91] | 1856 |
| 33+ | 0% [0, 1] | 100% [99, 100] | 506 | 0% [0, 1] | 97% [95, 98] | 765 |

### One plane (p = 1): Corollary 5.18 gives the front

| Family | Instances | zeno's points are the front of Corollary 5.18 | zeno certifies the front |
|---|---|---|---|
| `asymmetric-between-hubs` | 4200 | 4200 | 57% [55, 58] |
| `ns-crossed` | 4200 | 4200 | 58% [56, 59] |
| `asymmetric-beyond-goal` | 840 | 840 | 100% [100, 100] |
| `ns-aligned` | 840 | 840 | 100% [100, 100] |
| `symmetric-line` | 840 | 840 | 100% [100, 100] |
| `sym-metric` | 840 | 840 | 100% [100, 100] |

### The truth on a sample (flow model of all plans, CP-SAT)

| Family | n | p | t | Instances that are not exact | Only the bound is missing | A plan is missing | at the fastest point | in a gap | Unresolved | Exact instances | Certified bounds checked | Contradictions |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `asymmetric-between-hubs` | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 7 | 0 |
| `asymmetric-between-hubs` | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 7 | 0 |
| `asymmetric-between-hubs` | 2 | 2 | 3 | 10 | 0 | 10 | 10 | 0 | 0 | 5 | 24 | 0 |
| `asymmetric-between-hubs` | 2 | 2 | 4 | 10 | 10 | 0 | 0 | 0 | 0 | 5 | 32 | 0 |
| `asymmetric-between-hubs` | 2 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 8 | 0 |
| `asymmetric-between-hubs` | 2 | 3 | 4 | 10 | 0 | 10 | 10 | 1 | 0 | 5 | 14 | 0 |
| `asymmetric-between-hubs` | 2 | 3 | 5 | 10 | 8 | 2 | 2 | 0 | 0 | 5 | 31 | 0 |
| `asymmetric-between-hubs` | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 10 | 0 |
| `asymmetric-between-hubs` | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 12 | 0 |
| `asymmetric-between-hubs` | 3 | 2 | 3 | 10 | 5 | 5 | 5 | 0 | 0 | 5 | 33 | 0 |
| `asymmetric-between-hubs` | 3 | 2 | 4 | 10 | 10 | 0 | 0 | 0 | 0 | 5 | 32 | 0 |
| `asymmetric-between-hubs` | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 8 | 0 |
| `asymmetric-between-hubs` | 3 | 3 | 4 | 10 | 0 | 10 | 9 | 2 | 0 | 5 | 28 | 0 |
| `asymmetric-between-hubs` | 3 | 3 | 5 | 10 | 6 | 4 | 3 | 1 | 0 | 5 | 47 | 0 |
| `asymmetric-between-hubs` | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 12 | 0 |
| `asymmetric-between-hubs` | 4 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 10 | 0 |
| `asymmetric-between-hubs` | 4 | 2 | 3 | 10 | 5 | 5 | 5 | 2 | 0 | 5 | 32 | 0 |
| `asymmetric-between-hubs` | 4 | 2 | 4 | 10 | 10 | 0 | 0 | 0 | 0 | 5 | 36 | 0 |
| `asymmetric-between-hubs` | 4 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 11 | 0 |
| `asymmetric-between-hubs` | 4 | 3 | 4 | 10 | 0 | 10 | 10 | 4 | 0 | 5 | 30 | 0 |
| `asymmetric-between-hubs` | 4 | 3 | 5 | 10 | 7 | 3 | 3 | 0 | 0 | 5 | 24 | 0 |
| `ns-crossed` | 2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 7 | 0 |
| `ns-crossed` | 2 | 1 | 2 | 9 | 9 | 0 | 0 | 0 | 0 | 5 | 26 | 0 |
| `ns-crossed` | 2 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 7 | 0 |
| `ns-crossed` | 2 | 2 | 3 | 10 | 1 | 9 | 7 | 2 | 0 | 5 | 22 | 0 |
| `ns-crossed` | 2 | 2 | 4 | 9 | 9 | 0 | 0 | 0 | 0 | 5 | 44 | 0 |
| `ns-crossed` | 2 | 2 | 5 | 10 | 10 | 0 | 0 | 0 | 0 | 5 | 30 | 0 |
| `ns-crossed` | 2 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 8 | 0 |
| `ns-crossed` | 2 | 3 | 4 | 10 | 3 | 7 | 7 | 1 | 0 | 5 | 14 | 0 |
| `ns-crossed` | 2 | 3 | 5 | 8 | 4 | 4 | 4 | 0 | 0 | 5 | 21 | 0 |
| `ns-crossed` | 3 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 7 | 0 |
| `ns-crossed` | 3 | 1 | 2 | 10 | 10 | 0 | 0 | 0 | 0 | 5 | 42 | 0 |
| `ns-crossed` | 3 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 9 | 0 |
| `ns-crossed` | 3 | 2 | 3 | 10 | 4 | 6 | 3 | 3 | 0 | 5 | 44 | 0 |
| `ns-crossed` | 3 | 2 | 4 | 10 | 10 | 0 | 0 | 0 | 0 | 5 | 70 | 0 |
| `ns-crossed` | 3 | 2 | 5 | 10 | 10 | 0 | 0 | 0 | 0 | 5 | 44 | 0 |
| `ns-crossed` | 3 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 7 | 0 |
| `ns-crossed` | 3 | 3 | 4 | 10 | 2 | 8 | 6 | 2 | 0 | 5 | 29 | 0 |
| `ns-crossed` | 3 | 3 | 5 | 10 | 7 | 3 | 3 | 0 | 0 | 5 | 64 | 0 |
| `ns-crossed` | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 9 | 0 |
| `ns-crossed` | 4 | 1 | 2 | 10 | 10 | 0 | 0 | 0 | 0 | 5 | 37 | 0 |
| `ns-crossed` | 4 | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 10 | 0 |
| `ns-crossed` | 4 | 2 | 3 | 10 | 8 | 2 | 1 | 1 | 0 | 5 | 45 | 0 |
| `ns-crossed` | 4 | 2 | 4 | 10 | 9 | 1 | 0 | 1 | 0 | 5 | 60 | 0 |
| `ns-crossed` | 4 | 2 | 5 | 10 | 10 | 0 | 0 | 0 | 0 | 5 | 56 | 0 |
| `ns-crossed` | 4 | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 5 | 10 | 0 |
| `ns-crossed` | 4 | 3 | 4 | 10 | 0 | 10 | 8 | 2 | 0 | 5 | 44 | 0 |
| `ns-crossed` | 4 | 3 | 5 | 10 | 8 | 2 | 1 | 1 | 0 | 5 | 78 | 0 |
| **`asymmetric-between-hubs`** | | | | 120 | 51% [42, 60] | 49% [40, 58] | 57 | 10 | 0 | 105 | 448 | 0 |
| **`ns-crossed`** | | | | 176 | 70% [63, 77] | 30% [23, 37] | 40 | 13 | 0 | 135 | 844 | 0 |
| **both families** | | | | 296 | 62% [57, 68] | 38% [32, 43] | 97 | 23 | 0 | 240 | 1292 | 0 |

### The sample: uncertified fastest points

| Family | Uncertified fastest points | No faster plan (the bound is missing) | A faster plan exists (zeno's plan is missing) | of which the fastest plan takes the work bound | Fastest of all plans unresolved |
|---|---|---|---|---|---|
| `asymmetric-between-hubs` | 82 | 25 | 57 | 0 | 0 |
| `ns-crossed` | 57 | 17 | 40 | 4 | 0 |
| **both families** | 139 | 42 | 97 | 4 | 0 |

### The time limit

| Family | Not exact and out of time at 10 s | Run again with 60 s | Exact then | Still out of time |
|---|---|---|---|---|
| `asymmetric-between-hubs` | 536 | 30 | 0 | 20 |
| `ns-crossed` | 371 | 30 | 0 | 22 |

### Solver time (wall clock, one thread, shared machine: indicative only)

| Family | n | Median (s) | 90% (s) | Max (s) | Ran out of time |
|---|---|---|---|---|---|
| `asymmetric-between-hubs` | 2 | 0.003 | 0.019 | 2.38 | 0 of 3200 |
| `asymmetric-between-hubs` | 3 | 0.005 | 0.056 | 1.54 | 0 of 3200 |
| `asymmetric-between-hubs` | 4 | 0.008 | 0.127 | 10.02 | 29 of 3200 |
| `asymmetric-between-hubs` | 5 | 0.011 | 0.228 | 10.58 | 45 of 3200 |
| `asymmetric-between-hubs` | 6 | 0.015 | 0.367 | 10.71 | 72 of 3200 |
| `asymmetric-between-hubs` | 8 | 0.025 | 0.873 | 11.24 | 172 of 3200 |
| `asymmetric-between-hubs` | 12 | 0.060 | 3.358 | 12.72 | 218 of 3200 |
| `ns-crossed` | 2 | 0.003 | 0.008 | 2.44 | 0 of 3200 |
| `ns-crossed` | 3 | 0.003 | 0.024 | 10.02 | 1 of 3200 |
| `ns-crossed` | 4 | 0.004 | 0.047 | 10.47 | 17 of 3200 |
| `ns-crossed` | 5 | 0.005 | 0.086 | 10.61 | 37 of 3200 |
| `ns-crossed` | 6 | 0.006 | 0.131 | 10.66 | 47 of 3200 |
| `ns-crossed` | 8 | 0.008 | 0.270 | 11.40 | 100 of 3200 |
| `ns-crossed` | 12 | 0.015 | 0.726 | 13.95 | 169 of 3200 |
| `asymmetric-beyond-goal` | 2 | 0.003 | 0.006 | 0.10 | 0 of 640 |
| `asymmetric-beyond-goal` | 3 | 0.003 | 0.012 | 2.04 | 0 of 640 |
| `asymmetric-beyond-goal` | 4 | 0.003 | 0.018 | 10.02 | 2 of 640 |
| `asymmetric-beyond-goal` | 5 | 0.003 | 0.038 | 10.49 | 8 of 640 |
| `asymmetric-beyond-goal` | 6 | 0.003 | 0.054 | 10.84 | 13 of 640 |
| `asymmetric-beyond-goal` | 8 | 0.003 | 0.103 | 10.80 | 19 of 640 |
| `asymmetric-beyond-goal` | 12 | 0.004 | 0.281 | 11.75 | 36 of 640 |
| `ns-aligned` | 2 | 0.003 | 0.005 | 0.05 | 0 of 640 |
| `ns-aligned` | 3 | 0.003 | 0.006 | 1.55 | 0 of 640 |
| `ns-aligned` | 4 | 0.003 | 0.009 | 10.04 | 1 of 640 |
| `ns-aligned` | 5 | 0.003 | 0.012 | 10.21 | 3 of 640 |
| `ns-aligned` | 6 | 0.003 | 0.012 | 10.38 | 4 of 640 |
| `ns-aligned` | 8 | 0.003 | 0.017 | 10.72 | 9 of 640 |
| `ns-aligned` | 12 | 0.003 | 0.022 | 10.87 | 9 of 640 |
| `symmetric-line` | 2 | 0.003 | 0.004 | 0.01 | 0 of 640 |
| `symmetric-line` | 3 | 0.003 | 0.004 | 0.01 | 0 of 640 |
| `symmetric-line` | 4 | 0.003 | 0.004 | 0.01 | 0 of 640 |
| `symmetric-line` | 5 | 0.003 | 0.004 | 0.01 | 0 of 640 |
| `symmetric-line` | 6 | 0.003 | 0.004 | 0.01 | 0 of 640 |
| `symmetric-line` | 8 | 0.003 | 0.004 | 0.01 | 0 of 640 |
| `symmetric-line` | 12 | 0.003 | 0.005 | 0.20 | 0 of 640 |
| `sym-metric` | 2 | 0.003 | 0.004 | 0.01 | 0 of 640 |
| `sym-metric` | 3 | 0.003 | 0.004 | 0.01 | 0 of 640 |
| `sym-metric` | 4 | 0.003 | 0.004 | 0.02 | 0 of 640 |
| `sym-metric` | 5 | 0.003 | 0.004 | 0.01 | 0 of 640 |
| `sym-metric` | 6 | 0.003 | 0.004 | 0.02 | 0 of 640 |
| `sym-metric` | 8 | 0.003 | 0.005 | 0.01 | 0 of 640 |
| `sym-metric` | 12 | 0.004 | 0.005 | 0.01 | 0 of 640 |

### Cells not filled

None: every cell has its planned number of instances.

<!-- tables: end -->

## Reading

Every figure below is in the tables above, in `cells.csv` or in `summary.json`. The shares are over
this grid and these two families; they are not rates for crossed instances in general. The run is
from commit `3adb944` (clean tree; a restart of the machine interrupted it, and it resumed from its
cache with 1341 of the 1344 cells done). The tables were rendered again afterwards with two pooled
tables added and one ordering fixed; the data did not change.

**The run fails its criterion on one certificate.** Of 40,010 certificates, `zeno check` accepts all,
the Lean `zeno-check` accepts 39,995, exceeds 120 s on 14 (all aligned controls with t ≥ 9) and
exited with an error on one: `ns-aligned`, n = 12, p = 6, t = 18, draw 13, an aligned control, not a
crossed instance. `run.py` counts any non-zero exit as a rejection and did not keep the checker's
output. Run again three times, this instance gives one and the same certificate, which `zeno check`
accepts. Left to finish, the Lean checker accepts it too, after 50 minutes and with 32.7 GB of
memory at its peak (11 `balanced` and 18 `roles` gaps). So the rejection is not reproduced. A
checker killed for memory before its 120 s, while others ran beside it, is the likely cause; the
run kept no trace that would establish it. `summary.json` says `passed: false` for this reason
alone, and it is left as the run wrote it.

**What zeno certifies is true, on everything checked.** The flow model contradicts none of the 1,292
certified bounds it checked on 536 sampled instances, and for one plane zeno's points are the front
of Corollary 5.18 on all 11,760 instances with p = 1. No fastest point is below the work bound.

**Controls.** Both symmetric families: 8,960 of 8,960 fronts exact. Aligned: 98% and 99%. The 121
exceptions sit at t ≥ 9, most at (p, t) = (6, 18) and (4, 12): 104 ran out of time in the refinement,
14 are the checker timeouts above, one is the certificate above, and two have a gap for which
zeno found no schedule. None is a missing theorem. For the controls the cost ratios of the table
"fronts that are not exact" use the bounds that hold without alignment, so they overstate the width.

**Crossed families: 44% (map) and 55% (random tables) of whole fronts exact**, but 36% and 43% of
the instances have a front of one point (the cheapest city is also the one with the least
d + d̄). Among the fronts of two points or more: 21% and 30%. On the cells of the size of E14 (n ≤ 4,
p ≤ 3, t ≤ 5) `ns-crossed` gives 76% (2,064 of 2,700), against 81% in E14.

**What drives the loss**, in this order.

1. *The number of points of the front.* Each gap needs its own price proof, and the price bound
   closes 16% (map) and 38% (random tables) of the gaps; lemma R closes almost none. Coverage by
   points of the front: 85% and 89% for one point, 45% and 70% for two, 39% and 61% for three or
   four, 16% and 32% for five to eight, 1% and 9% for nine to sixteen, 0 to 1% beyond. In the map
   family the uncertified gaps are nearly always the first gaps of the front, the fast end (9,555 of
   9,971 fronts); in the random tables, in 45% of them.
2. *The cost association*, through the number of points: `correlated` 69% and 86%, `independent` 40%
   and 50%, `anti` 23% and 30%. The fastest point does not depend on it (71% and 86% in all three).
3. *Whether p divides t.* Then the two sides of the closed-form bracket agree, zeno's fastest plan
   takes them, and the work bound certifies the fastest point: 26,600 of 26,600 crossed instances,
   in every cell. Otherwise the fastest point is certified on 28% (map) and 65% (random tables), by
   cell from 0 to 94 of 100, lowest at t = p + 1 and for large n. zeno's fastest point is then almost
   never the upper side of the bracket (its plans are faster), and rarely the lower side. Whole
   fronts: 62% and 64% exact when p divides t, 17% and 42% when it does not.
4. *t = p* (r = 0): every front exact, 7,000 of 7,000, in every cell.
5. *n*: 66% to 35% (map) and 75% to 41% (random tables) from n = 2 to n = 12; the map family is flat
   from n = 6. Among fronts of two points or more, 44% to 13% and 52% to 18%.
6. *p*: for p = 1 the fastest point is always certified (p divides t) and the whole front in 57% and
   58%; for p ≥ 3 the map family is at 37% to 41%.
7. *Crossed pairs.* The pooled margin falls with their number, but they grow with n. Within a given
   n, the instances with fewer crossed pairs than the median are certified more often in the random
   tables (by 3 to 10 points) and for small n in the map family; from n = 8 the map family shows no
   difference.
8. *The time limit* is not a driver. 907 of 44,800 crossed instances ran out of time (2%), at
   t ≥ 12 mostly. Of 60 of them run again with 60 s, none became exact and 42 were still out of
   time: the refinement spends its time on bounds that do not hold for these flights, and the price
   search then does not start.

**Bound missing or plan missing (sample of 296 fronts that are not exact, n ≤ 4, p ≤ 3, t ≤ 5).** 185
(62%, [57, 68]) lack only the bound: zeno's points are the front of all plans. 111 (38%, [32, 43])
lack a plan: 97 at the fastest point and 23 in a gap. The split follows p | t. In the cells where p
divides t, 87 of 88 sampled fronts lack only the bound. Where it does not, an uncertified fastest
point has a faster plan in 97 of 139 cases, and in none of the 133 levels with a better plan do hub
flights alone give it: central flights do. The fastest plan of all then takes the work bound in 4
of 97 cases, so the truth lies strictly inside the closed-form bracket in the others. In the map
family at t = p + 1 (cells (2, 3) with n = 2 and (3, 4)), all 40 sampled fronts lack a plan.

**One plane.** zeno's points are the front on all 8,400 crossed instances with p = 1 (Corollary
5.18), and it certifies 57% and 58% of them: the price bound does not reach the others, and the
certificate does not use the corollary.

**For closed-form guarantees.** Three cases are certified in every cell of this grid: t = p; a front
of one point when p divides t; and the fastest point when p divides t. One plane is exact by
theorem but not by certificate. When p does not divide t, neither side of the closed-form bracket
is the fastest makespan in general, and zeno's fastest point is often not the true one.

**Not done here.** The conventions of E13 and E14 record an experiment as a claim of `claims.toml`
closed by its `experiment` commit, and show it on the results page of the site. Neither is in this
pull request: the ledger and the site were out of its scope.
