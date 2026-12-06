# Solver statistics as JSON (`zeno --stats-json`), schema version 1

`zeno [front] [instance options] --stats-json FILE` writes one JSON object to `FILE`: the counters
that `--stats` prints, the front, whether it is certified, and one record per gap of the front with
the bound that closed it and the bounds computed for it. Standard output carries the front, so the
option needs a file (`-` is refused). It changes nothing else: standard output, standard error, the
certificate and every verdict are byte-identical with and without it (`tests/stats` checks this on
the golden instances). The library entry points are `zeno::writeStatsJson` (`zeno/stats_json.hpp`).

`version` changes when a field changes meaning or disappears, not when one is added.

## Conventions

- Costs are integers, or the string `"inf"` for $+\infty$ (no configuration fits). In Python,
  `float(x)` reads both.
- Makespans are integers in the instance's time unit. A *level* $T$ is a load bound in units of
  `levels.makespan_per_level`: half makespans divided by the gcd $g$ of the durations for symmetric
  instances ($2g$ per level), full loads divided by $g$ for non-symmetric ones ($g$ per level), as in
  the certificates.
- `front` lists the points by increasing makespan, the certificate's order (standard output lists
  them by increasing cost). `gaps[k]` is the gap between `front[k]` and `front[k + 1]`, which is line
  `k + 1` of the certificate's `lower-bounds` list.
- `null` means "not computed".

## Top level

| Field | Meaning |
|---|---|
| `version` | `1`. |
| `solver` | `{commit, dirty}`: the git commit of the sources when `zeno` was built, and whether tracked files differed from it. Absent when git or the repository was not available at build time. |
| `instance` | `n` (cities as given), `t`, `p`, `s` $= 2t - p$, `symmetric`, `central_table` (a central-flight table was given: `--metric` or a `central` block). |
| `levels` | `lowest`, `highest`, `count`, `gcd`, `makespan_per_level`: the `levels lo..hi (xg, N levels)` part of `--stats`. |
| `cities` | Cities left after the dominance reduction (`cities` of `--stats`). |
| `q_max` | $\min(p, t - p + 1)$, the largest useful link tree (`max tree`). |
| `settled` | `bracket`, `pairs`, `chains`, `monotone`, `exact`: the `settled:` line. |
| `work` | `states`, `relaxations`: the `work:` line. |
| `seconds` | `table`, `bracket`, `chains`, `exact`, `plans`: the `seconds:` line (non-symmetric: `exact` is the whole bracket). |
| `gap_proofs` | Gaps per kind. Symmetric: `relaxed`, `forest`. Non-symmetric: `open`, `relaxed`, `roles`, `lagrangian`, `balanced`, `search`, `odd` (the `gap proofs:` line, with zeros). `odd`: one plane under the hub triangles through $C_I$ (Corollary 5.18); every gap then has this kind, and the front is exact. |
| `flights` | The assumptions on the flights, computed exactly (`checkFlights`), below. |
| `front` | `[{cost, makespan}, ...]`. |
| `certified` | The front is exact: the verdict of standard error. Since certificates list central flights, it is true exactly when the bounds close (`closed_by_bounds`) and a certificate can state the front. |
| `closed_by_bounds` | Non-symmetric only: the fastest point is certified and every gap is, for this instance's central flights. It differs from `certified` in one case: the fastest point certified by the work bound of a central table that violates (T), which no certificate can state. |
| `uncertified_gaps` | Indices `k` of the gaps that are not certified. |
| `fastest` | `{makespan, lower_bound, kind, certified, bracket_bound, lemma_r, work_bound, price}`: the bounds that rule out plans faster than the first point. Symmetric: `{makespan, lower_bound, kind, certified}` only, with `kind` `closed` ($2 d_{\min} \lceil s/p \rceil$). Non-symmetric, as zeno's stderr report decides it: `certified` when the bracket's bound reaches the first point's makespan and holds for these flights, when the work bound $W$ of Proposition 3.7 (no assumption on the central flights beyond the symmetry zeno requires of every table) reaches it, or when prices prove that no plan is faster (Proposition 3.8, searched only when the first two fail); `kind` is the bracket bound's kind in the first case, `work` in the second only, `price` in the third (`price-central` when the prices are verified on the listed central flights, `price_central` below), and `open` otherwise, as in the certificate; `price` is `null` unless `kind` is `price` or `price-central`, and then `{level, denominator, prices, bound, central}` with `level` $M_1 - 1$, the denominator $q$, the number of priced flights, `bound` `null`, and `central` true exactly when `kind` is `price-central`; `lower_bound` is the larger of `bracket_bound` (the bracket's bound if it holds for these flights, else lemma R's) and $W$; `lemma_r` is lemma R's bound; `work_bound` is `{phi, hub_phi, bound, hub_bound, certifies, needed}`: $\Phi$ (shortest route from $C_I$ to $C_G$ in the table), $\min_i (d_i + \bar d_i)$, $W$, the one-city $W$ that a certificate can state, whether $W$ certifies the first point, and whether only $W$ does. |
| `price_search` | Non-symmetric only: `{searched, gaps_tried, gaps_certified, gaps_skipped, fastest_tried, fastest_certified, fastest_skipped, out_of_time, iterations, evaluations, program_searches, program_certified, program_without_prices, program_unfinished, pivots, seconds}`, the `price bound:` and `price program:` lines of `--stats`. `searched`: the central flights satisfy (T) and the switch `price-bound` is on. `iterations`: those of the supergradient ascent. The `program_` fields count the searches (gaps and the fastest point) on which the linear program of the prices ran (switch `price-program`): `program_certified` those whose prices are the program's, `program_without_prices` those it solved to an optimum below the target, after which the ascent is not run (a statistic of a floating-point program, not a statement about the instance), `program_unfinished` those it left without a verdict (its work limit, or prices that no denominator rounds to a proof), which go to the ascent; `pivots`: its simplex pivots. |
| `price_central` | Non-symmetric only: `{searched, gaps_tried, gaps_certified, fastest_tried, fastest_certified, pivots, evaluations, list_evaluations, pairs, listed_for_bounds, flights, seconds}`, the `price central:` line of `--stats`: the linear programs of the prices on the instance's own central table (switch `price-central`), for the gaps and the fastest point that the price search on the least table left uncertified. `searched`: such a gap or fastest point remained, the instance's table is not the least one that (T) allows, and the switches `price-bound`, `price-program` and `price-central` are on. `gaps_tried`, `fastest_tried`: the programs that ran; `gaps_certified`, `fastest_certified`: those whose prices certify on the instance's table and not on the least table, which have the kind `price-central`; prices of such a program that verify on the least table as well (its own program had stopped at its work limit) give the kind `price`, and are counted in `price_search`. `pivots`, `evaluations`: of these programs. `flights`: `[[i, j, duration], ...]`, the central flights on which those prices are verified (cities `1`..`n`, $i < j$, the durations of the instance's table), which the certificate lists in its block `central`: the flights the plans fly, and the flights without which one of the bounds no longer verifies; empty when no bound has the kind. `listed_for_bounds`: those of `flights` that no plan flies. `pairs`: the pairs of central cities, $n(n-1)/2$. `list_evaluations`: the evaluations (`evaluatePrice`) run to choose the flights. `seconds`: the time of the programs and of that choice, not counted in `price_search.seconds`. A front certified with such a bound is exact for the central tables that agree with `flights` and satisfy (T) (Theorem 8.13 of the theory note). |
| `run_configurations` | Non-symmetric only: `{applied, timetables, complete, route_cities, rejected, points, central_points}`, the `run configurations:` line of `--stats`. `applied`: $t = p + 1$ with two planes or more, the central flights violate (A1-NS), and the switch `run-configs` is on; `zeno` then also builds the run configurations of `doc/theory/guarantees.md` (Definition 7.5), plans that may fly between central cities. `timetables`: configurations whose timetable was solved. `complete`: the enumeration finished within its work limit; if not, every return route through at most `route_cities` cities was enumerated. `rejected`: plans dropped because the simulation did not give their point (expected 0). `points`: indices in `front` of the points whose plan is a run configuration; `central_points`: those whose plan flies between two central cities, the plans of thread configurations (`thread_configurations` below) included. These plans add points and no bound. When `central_points` is not empty the certificate lists the central flights the plans fly (`doc/certificate-format.md`). |
| `thread_configurations` | Non-symmetric only: `{applied, searched, fastest_searched, gaps_searched, route_sets, timetables, work, complete, route_cities, sets_cut, work_cut, rejected, points, seconds}`, the `thread configurations:` line of `--stats`. `applied`: $t \ge p + 2$, the central flights violate (A1-NS), and the switch `thread-configs` is on; `zeno` then searches the thread configurations of the theory note (Definition 5.23), plans that may fly between central cities, after its bounds. `searched`: the fastest point or a gap was left uncertified by the bounds that hold for these central flights, so the search ran; `fastest_searched`: plans faster than the first point were looked for; `gaps_searched`: the number of uncertified gaps in which plans were looked for. `route_sets`: the sets of $t - p$ return routes whose blocks were searched; `timetables`: the timetables solved, those of the pruning and the exact ones; `work`: the units of the work limit used (route extensions and sets of routes tried, and timetables). `complete`: the search finished within its limits; if not, every set of return routes through at most `route_cities` cities in total was searched to its end, `sets_cut` sets of routes were left unfinished at the work limit of one set, and `work_cut` tells whether the search stopped at its overall work limit. The limits count work and read no clock. `rejected`: plans dropped because the simulation did not give their point (expected 0). `points`: indices in `front` of the points whose plan is a thread configuration; those that fly between two central cities are in `run_configurations.central_points`, and the certificate then lists the central flights they fly. `seconds`: the search, and the bounds computed again when it added points. These plans add points and no bound: a search that finds nothing certifies nothing. |
| `refinement` | Non-symmetric only: `{rounds, lagrangian_runs, lagrangian_iterations, balanced_runs, balanced_incomplete, balanced_timed_out, schedules, searches, seconds}`, the `refinement:` line of `--stats`: what the refinement of the open gaps (the bounds after the role relaxation) did. `rounds`: its rounds; `lagrangian_runs`, `balanced_runs`: the levels at which the Lagrangian bound and the balanced program ran, `lagrangian_iterations` the subgradient steps of the first in all, `balanced_incomplete` the programs that gave up (state or work limit, or the time limit) and `balanced_timed_out` those that gave up at `--refine-seconds`; `schedules`: the balanced optima scheduled; `searches`: the gap searches. `seconds`: `{lagrangian, balanced, schedule, search, total}`, the time of each step summed over the threads (wall time with `--threads 1`) and the wall time of the whole refinement. |
| `relaxation_below_front` | Symmetric only: `{gaps, levels}`, the number of gaps and of levels where the relaxation $L$ lies below the front (sums of the gap records). |
| `gaps` | One record per gap, below. |

`flights`:

- symmetric: `{central_table, a1, triangle, route}`: whether the central flights satisfy (A1) and
  (AΔ), and `route` `"A1"`, `"AD"` (only (AΔ)) or `"none"`, what `forest` gaps rely on. The
  default table (no `central_table`) satisfies (A1).
- non-symmetric: `{central_table, a1_ns, hub_triangles, aligned, crossed_pairs, route}`: the
  `flights:` line of `--stats`, with `route` `"A1-NS"`, `"T+AL"` or `"none"`.

`certified`:

- symmetric: true unless the central flights satisfy neither (A1) nor (AΔ) and some gap is
  `forest`; those gaps are then the `uncertified_gaps` (the `unproved gap` lines of standard error).
- non-symmetric: the fastest point is certified and every gap is, and a certificate can state the front (`closed_by_bounds`, above). A gap is certified when its kind
  is `relaxed`, `price`, `price-central`, `split` or `odd`, or any other kind but `open` while `route` is not `"none"`. With
  one plane and central flights that satisfy the hub triangles through $C_I$, the fastest point and
  every gap have the kind `odd` and the front is certified (Corollary 5.18).

## Gap records, symmetric instances

| Field | Meaning |
|---|---|
| `makespan_interval` | $[M_k, M_{k+1}]$: the gap is about the plans of makespan in $[M_k, M_{k+1})$. |
| `cost_to_beat` | $C_k$: every such plan must cost at least this. |
| `level` | $T_{k+1} - 1 = (M_{k+1} - 1)/(2g)$, the level the certificate checks. |
| `kind` | `relaxed` or `forest`, as in the certificate. |
| `certified` | As above. |
| `relaxation` | $L(\texttt{level})$, the relaxation of lemma R (partitions of the $s$ landings into $p$ groups of load at most the level, with no admissibility). |
| `relaxation_below_front` | $L(\texttt{level}) < C_k$. Equal to `kind == "forest"`. |
| `levels` | $T_{k+1} - T_k$, the levels of the gap, on which $E = C_k$. |
| `levels_relaxation_below` | The levels $T$ of the gap with $L(T) < C_k$. |

**How it is computed, and why it is exact.** After the solve, $L$ is recomputed from the instance
by the dynamic program and table that the certificate's `relaxed` kind uses (`symmetricGapStats`).
The program is pruned at the gap's cost, which leaves its value exact because $L \le E = C_k$ on
every level of the gap (`ForestTuning`), and it falls back to the unpruned program otherwise. The
solver's own bracket is not read: its `bisect()` step tightens the stored lower bounds with the
monotonicity of $E$, so they no longer hold $L$.
`relaxation_below_front` is the certificate's test itself. $L$ is non-increasing in $T$ (a larger
level allows more partitions), so the levels of a gap with $L < C_k$ form a suffix of the gap, which
a bisection finds. `ut-stats` checks `relaxation` and `levels_relaxation_below` against an
independent enumeration oracle on random instances.

**What it says.** `relaxation_below_front` true: the relaxation does not certify the gap, and the
certificate needs the forest bound, which holds under (A1) or (AΔ). The admissibility of the
partition matters at this gap. It does not say that a plan with central flights beats the front:
that needs flights that violate both (A1) and (AΔ) (Example 4.7).

## Gap records, non-symmetric instances

| Field | Meaning |
|---|---|
| `makespan_interval`, `cost_to_beat` | As above. |
| `level` | $(M_{k+1} - 1)/g$. |
| `kind` | The bound that closed the gap: `relaxed`, `roles`, `lagrangian`, `balanced`, `search`, `price`, `price-central`, `split`, `odd`, or `open`. The certificate's kind when there is a certificate. `split`: no bound that holds for these central flights and no price certifies the gap, and a tree of case splits read from `--splits` does. `odd`: one plane, and the central flights satisfy the hub triangles through $C_I$ (H): the points are the front of the odd multisets of $2t - 1$ landings, exact by Corollary 5.18, whatever `route` is; no bracket ran, `bounds.relaxed` and `bounds.roles` are recorded for the statistics and the other bounds are `null`. `price`: no bound that holds for these flights closed the gap (the others need `route`) and prices of Proposition 3.8, verified on the least central table that (T) allows, reach `cost_to_beat`; `gap_proofs` still counts the bracket's own kind. `price-central`: the same, with prices that reach `cost_to_beat` on the listed central flights (`price_central.flights`) and not on the least table. |
| `certified` | As above. |
| `lower_bound` | The best lower bound the bracket kept (`BracketResult::gapLower`; the `costs at least` of an open gap on standard error). Beyond `bounds.relaxed`, it holds only under `route`. |
| `bounds` | Every bound computed, below. |
| `balanced_below_front` | `true`, `false` or `null`, below. |
| `price` | `null` unless `kind` is `price` or `price-central`; then `{level, denominator, prices, bound, central}`: the level $M_{k+1} - 1$ in time units, the denominator $q$, the number of priced flights, the bound $\lceil (p V + t \rho)/q \rceil$ that the certificate's checkers recompute, and `central`, true exactly when `kind` is `price-central`: the bound is then evaluated on the listed central flights (`price_central.flights`), not on the least table. |
| `split` | `null` unless a tree of case splits given with `--splits` certifies the gap (`kind` is then `split`); then `{level, cases, depth, bound}`: the level $M_{k+1} - 1$ in time units, the number of leaves of the tree, its longest chain of branches, and the least bound of its leaves, which the certificate's checkers recompute (Theorem 8.15). |
| `open_reason` | `null` unless the gap is open (`kind` `open`). `"incomplete"`: the exact balanced program gave up or did not run (a limit, or the refinement time ran out). `"unscheduled"`: it finished below the cost, but no schedule found fits the gap. The reasons of standard error. |

`bounds` (values at `level`):

- `relaxed`: lemma R, always computed. Holds without assumption.
- `roles`: the role relaxation, always computed.
- `lagrangian`: `null` when not attempted at this level; otherwise `{target, value}`. `value` is
  the best bound of a subgradient search of at most 60 steps that stops as soon as it reaches
  `target`: a lower bound, not the optimum of the Lagrangian dual. `value` is `null` when the dense
  knapsack exceeds its cell limit (no bound).
- `balanced`: `null` when the exact balanced role program did not run at this level; otherwise
  `{target, complete, exact, value, schedule_makespan}`. `complete` false: it gave up (state or
  work limit) and `value` is `null`. `exact` true: `value` is the cost of the cheapest balanced role
  configuration whose loads all fit the level. Complete but not exact: the program was pruned at
  `target`, `value` equals `target`, and the optimum is at least `target`. `schedule_makespan`: the
  makespan of the heuristic schedule (`scheduleRoles`) of that optimal configuration, when its value
  is exact and finite and a schedule was found.
- `search`: `null` when the exhaustive search did not run for this gap; otherwise
  `{outcome, configurations}`. `closed`: no role configuration of cost below `cost_to_beat` has a
  schedule that finishes before $M_{k+1}$ (exact schedules: every order of drop-offs, matching and
  pick-up order). `found`: one has (a new point then usually splits the gap). `incomplete`: its work
  limit or the deadline stopped it.

The bracket tries the bounds in this order: `relaxed` and `roles` on every gap; on the gaps they
leave open, while the refinement time lasts (`--refine-seconds`, 30 s), the balanced program, then
the Lagrangian bound if the program gave up (switch `balanced-first`; off, the Lagrangian bound
first and the balanced program if it did not reach its target); then, in a round that found
no new point, the search on the gaps still open. A `null` bound was not attempted, mostly because an
earlier bound closed the gap: it never means that the bound would fail. The Lagrangian and balanced
results are kept per level, so they may have been computed for an earlier left end of the gap, with
a higher cost: `target` is the cost they were computed against.

`balanced_below_front` is whether the cheapest balanced role configuration whose loads fit the
level costs less than `cost_to_beat`:

- `true`: `balanced.exact` and `balanced.value < cost_to_beat`;
- `false`: `relaxed`, `roles` or a Lagrangian `value` reaches `cost_to_beat` (each is a lower bound
  on that optimum), or the balanced program proved the optimum at least `target` with
  `target >= cost_to_beat`;
- `null`: not established (the program did not run, gave up, or was pruned at a lower target).

## What can be concluded

- **`kind == "search"` is not the same as "waiting changes the front".** The search runs on every
  gap that the Lagrangian bound and the balanced program leave open, including the gaps where the
  balanced program only gave up on a limit. The sign of harmful waiting is
  `kind == "search"` with `balanced_below_front == true` on a certified gap: a balanced role
  configuration cheaper than the front fits the level by its loads, so it would finish before
  $M_{k+1}$ if no plane waited, and yet the search proves that no configuration of that cost has a
  schedule finishing before $M_{k+1}$ (Proposition 5.7: in the instance $d = (3, 19)$,
  $\bar d = (3, 11)$, $c = (5, 1)$, $t = 7$, $p = 4$, gaps 4 and 7). The front then lies strictly above
  the relaxation without waiting at that gap. With `balanced_below_front` `null`, nothing is known
  about waiting there.
- A gap closed by `roles`, `lagrangian` or `balanced` has `balanced_below_front` false: no role
  configuration cheaper than the front fits the level, so waiting played no part in closing it.
- `kind` is the first bound that closed the gap in the order above, not the weakest bound that
  would close it.
- A Lagrangian `value` depends on its `target` and on the 60-step limit; it says nothing about how
  tight the Lagrangian dual is.
- Without a certificate route (`route == "none"`), a `kind` other than `relaxed` is not a proof, and
  only `bounds.relaxed` is a valid lower bound.
- `balanced_below_front` true on an open gap: the front may hold a point in the gap; the schedule
  found (`schedule_makespan`) does not fit, but a better one may exist.
- The refinement stops at a wall-clock deadline, so on a slower machine a gap may stay open, and its
  later bounds stay `null`. When the refinement ends before the deadline, the records do not
  depend on the machine's speed.
- Symmetric `relaxation_below_front` and `levels_relaxation_below` are exact for every instance,
  whatever its central flights.

## Example

The fourth gap of Proposition 5.7 (`zeno -n 2 -t 7 -p 4 -d lean/test/instances/v2p65.dat`):

```json
{
  "makespan_interval": [42, 52],
  "cost_to_beat": 34,
  "level": 51,
  "kind": "search",
  "certified": true,
  "lower_bound": 34,
  "bounds": {
    "relaxed": 18,
    "roles": 26,
    "lagrangian": {"target": 34, "value": 22},
    "balanced": {"target": 34, "complete": true, "exact": true, "value": 30, "schedule_makespan": 52},
    "search": {"outcome": "closed", "configurations": 5}
  },
  "balanced_below_front": true,
  "open_reason": null
}
```

A configuration of cost 30 fits the level 51 by its loads, but its schedule ends at 52 and the
search shows that no configuration of cost below 34 finishes before 52.
