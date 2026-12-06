# ZenoFront: Lean formalisation of the exact MultiZenoTravel front

`ZenoFront` is a Lean 4 / Mathlib library about the exact Pareto front of symmetric
MultiZenoTravel. The informal proofs are in
[`doc/theory/exact-front.md`](../doc/theory/exact-front.md); the statements follow the IDs of
the proof review and of the note (Claim A, Claim B′, G, R, Theorem 4.4).

It has three parts:

* **the combinatorial core** (no time, no plans): admissibility, role configurations, the
  support bound, the one-plane table, shrinking and merging partitions;
* **the plan theory**: plan semantics with arbitrary central flights, counting, Lemma R, and the
  converse under (S) and the triangles through a hub (Theorem 4.4, which covers (A1) and (AΔ)):
  every feasible plan is weakly dominated by an admissible partition;
* **a verified checker for front certificates** (format v1 of
  [`doc/certificate-format.md`](../doc/certificate-format.md)), for `relaxed` and `forest` gaps.
  The soundness theorem `Cert.check_sound_hub` says that if `check` accepts, the listed points
  are exactly the Pareto front of the instance. The front is over *every* feasible plan: with any
  central flights when all gaps are `relaxed`, and with any central flights satisfying the
  triangles through a hub otherwise, in particular (A1) (`Cert.check_sound_A1`) or (AΔ)
  (`Cert.check_sound_ATri`) (format v1 plans fly none of them).

Section [TODO](#todo) lists the rest.

## Build

Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lakefile.toml` and `lake-manifest.json`).

```sh
cd lean
lake exe cache get        # download the Mathlib build cache (never build Mathlib from source)
lake build --wfail        # build ZenoFront; warnings, including `sorry`, are errors
lake env lean scripts/CheckAxioms.lean   # axiom audit
lake build zeno-check     # the compiled checker (first build compiles Mathlib's C code, ~1.5 min)
lake exe zeno-check FILE  # check a certificate
lake build zeno-front     # the verified solver
lake exe zeno-front FILE  # the front of the instance in FILE's header (a certificate)
lake exe zeno-front --no-handover FILE  # the front of its plans without hand-over
bash test/run.sh          # check the test certificates against their expected verdicts
```

End to end, from the repository root, with the C++ solver built (`cmake --preset release`):

```sh
bash lean/test/e2e.sh build/release/zeno lean/.lake/build/bin/zeno-check
```

It solves every golden instance (`tests/golden/instances.txt`) and the random instances of
`lean/test/instances/` with the C++ solver, writes their certificates, and requires both
`zeno check` and `zeno-check` to accept every one. Five of the random instances have a `forest`
gap.

The verified solver against the C++ one: on the golden instances, the quick suite
(`bench/instances/quick.txt`) and three regimes of the suite (`test/front-regimes.list`), the
front of `zeno-front` must equal that of `zeno front`.

```sh
bash lean/test/front.sh build/release/zeno lean/.lake/build/bin/zeno-front "$(mktemp -d)" \
  "tests/golden/instances.txt|tests/golden/data" "bench/instances/quick.txt|bench/instances/data" \
  "lean/test/front-regimes.list|bench/instances/data"
```

The front without hand-over against the C++ one, on the same instances and on 200 seeded random
ones, symmetric and not:

```sh
bash lean/test/front-nh.sh build/release/zeno lean/.lake/build/bin/zeno-front "$(mktemp -d)" 200 \
  "tests/golden/instances.txt|tests/golden/data" "bench/instances/quick.txt|bench/instances/data" \
  "lean/test/front-regimes.list|bench/instances/data"
```

The axiom audit fails if any declaration of a `ZenoFront` module uses an axiom other than
`propext`, `Classical.choice` and `Quot.sound`. It rejects `sorryAx` and `native_decide`.
CI (`.github/workflows/lean.yml`) runs all of this, end to end included, on every push and pull
request that touches `lean/**` or the C++ solver, plus a `grep` for `sorry` and `admit`.

`zeno-check FILE` prints one of two verdicts:

* `accepted` (exit code 0): `Cert.check` returned `true`;
* `rejected: <reason>` (exit code 1): the file is malformed, or an obligation fails.

Only `accepted` is backed by the theorem. The reasons are diagnostics, recomputed outside the
verified function.

Timings on an Apple-silicon laptop (M4 Max), for the compiled checker
(`bench/baselines/lean/apple-m4-max/`):
* The 51 certificates of `test/certificates/`: 28 ms at the median, 2.7 s at most
  (`v2-search-zero-city.cert`, an exhaustive `search` gap).
* Version 2 certificates of small random non-symmetric instances (`n ≤ 4`, `t ≤ 6`; the pool
  `bench/pool-v2-random.json`, with `e1w2` and the Proposition 5.7 instance): all 152 accepted,
  31 ms at the median, 0.24 s at most (the Proposition 5.7 instance's `search` gaps), and 81 ms
  for `e1w2` (19 `balanced` gaps), which took 2.3 s before the balanced bound was pruned at the
  gap's target and its states packed (#115).
* The 66 certificates the C++ solver writes for the benchmark suite (`bench/instances/*.txt`):
  4.9 s in total, 26 ms at the median. The largest, `regimes/r5` (`n = 100`, `t = 60`, `p = 10`,
  3.9 MB, 240,000 legs), takes 2.1 s and 136 MiB. Before this phase's changes the same
  certificates took 478 s, 295 s of them for `r5`.
* The end-to-end run, 35 certificates: about 1.3 s, solver included.
* The solver `zeno-front` (`zeno-front.json`), on the 27 golden instances and the 5 of the quick
  suite: 24 ms at the median, 27 ms at most. It finds the breakpoints by splitting
  intervals: `-n 10 -t 8 -p 3 -C 2 -D 2 -r 100` takes 0.16 s (41 s when it scanned every level).
  On the benchmark suite (`zeno-front-suite.json`, 60 s per instance), all 66 instances finish,
  0.04 s at the median and 10 s at most (`regimes/r5`, `n = 100`, `t = 60`, `p = 10`), all with
  `zeno front`'s front: 17 s in total. As in the C++ solver, every level is first bracketed between
  the relaxation `L(T)` and the pairs bound `U₂(T)`, and an exact DP runs only where they differ.
  On the large regimes every level closes this way.
* **Many non-dominated cities.** The σ-DP is exponential in the number of cities that survive
  the dominance merge, and the tree DP is pseudo-polynomial in the level `T`. The checker runs
  whichever `useTreeDP` estimates cheaper. Every suite certificate keeps the σ-DP. Three
  certificates of `zeno <args> -C 2 -D 2 -r 100` took more than 120 s with the σ-DP alone. With
  the tree DP they take:

  | `<args>` | cities after the merge | forest gaps | `zeno-check` |
  |---|---|---|---|
  | `-n 20 -t 12 -p 6` | 20 | 6 | 5 s |
  | `-n 20 -t 16 -p 4` | 20 | 5 | 7 s |
  | `-n 40 -t 20 -p 8` | 40 | 2 | 13 s |

  The C++ checker, whose tree DP uses Pareto staircases over `τ`, takes 0.04 s at most.

`test/certificates/` holds two groups:

* `accepted/`: certificates written by the C++ solver, with `relaxed` and `forest` gaps (and
  version 2 certificates, below; `v2-central-*` list central flights, and `v2-price-central-*`
  verify a price bound on them);
* `rejected/`: corrupted copies, each with a comment saying what was broken:
  * a wrong cost, a wrong duration, a broken passenger route;
  * asymmetric durations, a missing `S`, non-monotone points;
  * a missing point closed by neither bound;
  * a `forest` gap relabelled `relaxed`, a `forest` gap without `A1`;
  * a missing point on `tree12`, rejected by the tree DP with the C++ checker's bound (5230);
  * a truncated file;
  * version 2: `roles` gaps without `A1-NS`, `S` listed for non-symmetric durations, a missing
    point closed by no `roles` bound, `lagrangian` multipliers at which the bound is too weak,
    the Proposition 5.7 instance without its point (14, 74), where the search finds a cheaper
    schedule, an unknown assumption (`EO`);
  * version 2, `T+AL`: three accepted certificates with `T+AL` in place of `A1-NS`, whose
    durations have a crossed pair of cities (`v2-aligned-crossed-*`), one of them with `relaxed`
    bounds only, and half of the token (`T`), which is an unknown assumption;
  * version 2, one plane (`v2-odd-*`): the one-plane certificate of `accepted/v2-odd-crossed.cert`
    without `H`, with `T` in its place, with a cost or the first makespan lowered, without one of
    its points, with a gap or the fastest point as `relaxed`, and a certificate of two planes whose
    bounds were replaced by `odd`;
  * version 2, central flights (`v2-central-*`): the certificate of Example 5.10 that `zeno` writes
    (`accepted/v2-central-ex510.cert`, whose first plan flies from city 2 to city 1) without its
    block `central` (`v2-central-leg.cert`), with the central leg one longer, with the entry
    changed, below what the listed `T` allows, with its cities out of order, listed twice, with a
    passenger of another plane on the central leg, with `fastest odd`, and under version 1;
  * version 2, the kind `price-central` (`v2-price-central-*`): a certificate whose fastest point
    rests on prices verified on two listed central flights that no plan flies
    (`accepted/v2-price-central-n4.cert`) without its block, with one entry removed, with a
    listed duration lowered to the least one that (T) allows, or below it, with a pair listed
    twice, with the kind renamed `price`, without `T`, at the wrong level, with `q = 0`, without
    its prices; and one with two `price-central` gaps (`accepted/v2-price-central-gaps.cert`)
    without the entry that no plan flies, with the prices of a gap halved, with a gap renamed
    `price`.

The `v2-*` certificates are version 2 certificates of non-symmetric instances (`relaxed`,
`roles`, `lagrangian`, `balanced` and `search` bounds; `v2-search-prop65.cert` is the
Proposition 5.7 instance, whose two `search` gaps close harmful waiting, and
`v2-search-zero-city.cert` an instance with a city of `d = d̄ = 0`, accepted since Theorem 5.3
holds for every plan; `rejected/v2-unknown-assumption.cert` is the same certificate listing
`EO`, an assumption the format does not know). The C++ checker agrees with every verdict.

The `v3-graph-*` certificates are version 3 certificates of instances on a flight graph
(`doc/graph-format.md`), checked by `GraphCert.check` (Theorem 8.17, no assumption): the four of
Example 8.18 (`ZenoFront/Examples/GraphCerts.lean`: a path, a one-way flight, a flight between
the hubs, a gap closed by a case split) and that of Example 8.21 (`v3-graph-flightsplit.cert`, a
gap closed by a split on the flights `C_I → 1`, `fbranch` and `fleaf`), 31 variants of them that
both checkers accept (`v3-graph-variant-*`: prices, denominators and charges that still reach the
bounds, a denominator `0` where the bound needed is `0`, a flight that no plan flies changed), and
168 mutants in `rejected/` (a point, a leg, a duration, a flight removed, listed twice or out of
range, a price, a denominator, a charge, a branch, a split or a charge on the flights, the header,
a missing gap). `v2-split-fbranch.cert`, `v2-split-fleaf*.cert` and their rejected companions use
the splits on the flights in a version 2 tree. The C++ checker (`tests/ut-graph.cpp`,
`tests/ut-price.cpp`) agrees with every verdict.

## Contents

The files of `ZenoFront/` are grouped by directory. `ZenoFront.lean` imports all of them, so
`import ZenoFront` and every declaration name are the same as before the grouping.

| Directory | Content |
|---|---|
| `Mathlib/` | Lemmas with no project import: partial injections, the link count, the breakpoints of a non-increasing function |
| `Model/` | Instances, plans, feasibility, Pareto fronts |
| `Symmetric/` | §2 to §4: admissible partitions, the symmetric converse (Theorem 4.4), planes ending anywhere, achievability, `E(T)` |
| `Scheduled/` | §5: scheduled configurations, Theorem 5.3 and its corollaries, (A1-NS) |
| `Aligned/` | §5: aligned instances, Theorem 5.12, two planes |
| `NoHandover/` | Plans without hand-over |
| `Bounds/` | The lower bounds and the dynamic programs behind the certificates and the solver; the guarantees |
| `Solver/` | The verified solver; §7 |
| `Checker/` | The plan simulator, the certificate checkers and their soundness, the parser |
| `Extensions/` | General flight graphs, rational and real times |
| `Threads/` | §5: thread configurations (Definition 5.23 to Example 5.33), and on a flight graph (Definition 5.34 to Corollary 5.38, Definition 5.40 to Theorem 5.42); the sizes of the families (Theorems 5.44 and 5.45) |
| `Examples/` | The kernel-checked examples and counterexamples |

The grouping moves whole files. A directory imports only the directories above it in this table,
with four exceptions: `Symmetric/Achievability` imports `Scheduled/NonSymmetric`,
`NoHandover/NoHandover` imports `Solver/Solver`, `Bounds/PriceBound` imports `Extensions/Graph`
(these three go when the files concerned are split), and `Threads/NonVacuity` imports
`Examples/Shuttle`, the only import of an example from outside `Examples/`.

| File | Content | Main declarations |
|---|---|---|
| `ZenoFront/Model/Model.lean` | Instance (`n` cities, `d c : Fin n → ℕ`, `t` passengers, `p` planes, `1 ≤ p ≤ t`), `s = 2t − p`, groupings `X : Fin p → Multiset (Fin n)`, load `δ`, cost | `Instance`, `Instance.s`, `Groups`, `load`, `cost`, `size`, `totalCost`, `maxLoad` |
| `ZenoFront/Symmetric/Admissible.lean` | Admissibility as Claim A (parity witnesses), decision procedure, Lemma 2.4, examples | `IsParityWitness`, `Admissible`, `witnessCandidates` |
| `ZenoFront/Symmetric/Roles.lean` | Role configurations | `RoleConfig`, `RoleConfig.groups` |
| `ZenoFront/Symmetric/SupportBound.lean` | Claim B′, `t − p` part | `touched`, `edgeCount` |
| `ZenoFront/Symmetric/MinimalWitness.lean` | Claim B′, `p − 1` part, and the combined `min(p − 1, t − p)` bound | `edgeVec`, `coordSum` |
| `ZenoFront/Bounds/OnePlane.lean` | One-plane table `G[m][T]`: specification and memoised table | `oneplane`, `oneplaneTable` |
| `ZenoFront/Model/Plan.lean` | Locations, legs, plans, flight network (with arbitrary central flights `dc`), feasibility, cost, makespan | `Loc`, `Leg`, `Plan`, `Network`, `Flies`, `IsRoute`, `Feasible`, `planCost`, `planMakespan` |
| `ZenoFront/Symmetric/PlanBounds.lean` | Counting, segments, trimming, Lemma R | `hubArrivals`, `ciDepartures`, `cgArrivals` |
| `ZenoFront/Bounds/WorkBound.lean` | The work bound (Proposition 3.7): a lower bound on the makespan of every feasible plan from a potential on the flight network, for any central table; the potentials given by the hub triangles through `C_I` or through `C_G` | `Network.IsPotential`, `Feasible.work_bound`, `Feasible.work_bound_div`, `Feasible.work_bound_ceil`, `Network.ATriHub.isPotential`, `Network.ATriHubGoal.isPotential`, `workBound`, `Feasible.workBound_le_makespan`, `FeasibleAnywhere.work_bound`, `WorkBounded`, `SchedDominated.workBounded` |
| `ZenoFront/Bounds/PriceBound.lean` | The price bound (Proposition 3.8): a lower bound on the cost of every feasible plan of makespan at most `M` from prices on the flights, through a walk bound (time-expanded, `WithTop ℤ`) and a route bound checked by local inequalities, for any central table; monotonicity in the durations and the least table that (T) allows; infeasibility from prices or from reachability | `Network.IsWalkBound`, `Network.IsRouteBound`, `Feasible.price_bound`, `Feasible.price_bound_ceil`, `Network.IsWalkBound.mono`, `Network.triLower`, `Feasible.price_bound_hub2`, `Feasible.lt_makespan_of_price`, `Feasible.lt_makespan_of_top` |
| `ZenoFront/Bounds/Relaxation.lean` | The relaxation `L(T)`, memoised, and gcd scaling | `relaxCost`, `relaxRow`, `relaxedBoundAt`, `durationScale`, `scaledDurations` |
| `ZenoFront/Symmetric/Shrink.lean` | Shrinking an admissible partition to `s` landings (SH, partition form); merging cities | `Admissible.exists_shrink`, `Admissible.map` |
| `ZenoFront/Symmetric/AddPlane.lean` | Adding a plane (Lemma 4.2, AP) | `Admissible.addPlane`, `Admissible.addPlanes` |
| `ZenoFront/Symmetric/Converse.lean` | (A1), the central landings of a route and of a plan (a multiset of cities) and their cost; what a sub-multiset of the landings of a plan gives (Corollaries 4.9 and 5.11) | `Network.A1`, `routeLandings`, `landCostSum_eq_cost`, `planLandings`, `planCost_eq_cost_planLandings`, `cost_le_planCost_of_le_planLandings`, `count_le_of_le_planLandings`, `sup_le_of_le_planLandings` |
| `ZenoFront/Symmetric/TriSegments.lean` | (AΔ) and its triangles through a hub; the segment bound (Lemma 3.4(b) under (S)); Lemma 4.3 | `Network.ATri`, `Network.ATriHub`, `Network.A1.hub`, `Network.ATri.hub`, `segment_bound`, `PlaneFeasible.exists_segments_tri`, `Admissible.exists_remove_two` |
| `ZenoFront/Symmetric/TriCore.lean` | Theorem 4.4, Steps 2–5 on abstract data: the `T`-join of the plane–city graph, re-pairing ends with their payments, the selection and its parity witness | `TriCore.Data`, `TriCore.exists_tjoin`, `TriCore.Inv.step`, `TriCore.exists_selection`, `exists_admissible_of_blocks` |
| `ZenoFront/Symmetric/ConverseTri.lean` | Theorem 4.4, the one symmetric converse (under (S) and the triangles through a hub, so under (A1) and under (AΔ)): passengers' chains, counting per sharing class, merging segments, the per-plane bound `ℓ(X_k) ≤ F_k`, the landings of the partition among those of the plan; Corollary 4.9 | `ToGoal`, `Feasible.exists_chains`, `exists_merge`, `exists_admissible_of_chains`, `Feasible.exists_admissible_hub`, `Feasible.exists_admissible_hub_family` |
| `ZenoFront/Symmetric/Bridge.lean` | Planes ending anywhere (bridge B3, Theorem 4.5): the variant's plans, cutting routes after their last chain leg, the converse | `FeasibleAnywhere`, `cutTri`, `FeasibleAnywhere.exists_admissible_hub`, `minimal_iff_of_subset_of_dominated` |
| `ZenoFront/Symmetric/MinCost.lean` | `E(T)`, the least cost of an admissible partition with loads `≤ T` | `minCost`, `minCost_antitone`, `minCost_attained` |
| `ZenoFront/Bounds/TreeExact.lean` | Lemma 2.6 "if" and the iff; the link-forest DP is exact | `admissible_iff_exists_linkForest`, `admissible_forestPartition`, `treeBoundAt_eq_minCost` |
| `ZenoFront/Bounds/PairBound.lean` | The bracket `L(T) ≤ E(T) ≤ U₂(T)`: the pairs bound (forests of single planes and linked pairs), attained | `pairsBoundAt`, `minCost_le_pairsBoundAt`, `minCost_eq_of_bracket` |
| `ZenoFront/Mathlib/Breakpoints.lean` | The breakpoints of a non-increasing function: the scan of every level, and interval splitting, proved equal | `scanFront`, `splitFront`, `breakpoints_eq_scanFront` |
| `ZenoFront/Solver/Solver.lean` | `E(T)`, the exactness of the σ-DP, the front from the breakpoints of `E` (Proposition 6.3), the verified solver | `minCost`, `sigmaBoundAt_eq_minCost`, `minimal_achievable_iff_minCost_hub`, `solveFront`, `solveFront_isParetoFront_hub` |
| `ZenoFront/NoHandover/NoHandover.lean` | Plans without hand-over (§5, Definition 5.14 to Corollary 5.18; §6, Proposition 6.10 and Theorem 6.11): the crossing bound and the returns (Lemma 5.15), the converse to odd partitions under (H) or (A1-NS), for the variant too, achievability by crossings, the front, one plane, `E_odd` and its DP over odd groups, the verified solver `solveFrontNH` | `NoHandover`, `Network.wcross`, `oddPoints`, `exists_cross_landing`, `exists_returns`, `FeasibleAnywhere.exists_oddPartition_hub`, `exists_noHandover_plan`, `minimal_achievableNH_iff_oddPoints_hub`, `minCostOdd`, `oddCost_eq_minCostOdd`, `solveFrontNH`, `solveFrontNH_isParetoFront_hub` |
| `ZenoFront/Bounds/Guarantees.lean` | Guarantees for every central table under the hub triangles, crossed pairs of cities included (§5, Theorems 5.21 and 5.22; §3, Proposition 3.9): with as many planes as passengers, under (H), the front is that of the points `(t · c x, w x)` of the cities; when `p` divides `t`, under (T) and with hub durations at least 1, the fastest point of the front, by the case of equality of the work bound; the work bound rounded per plane | `Feasible.exists_cross_city_mul_cost_le`, `crossPoints`, `minimal_achievable_iff_crossPoints_of_eq`, `fastest_makespan_of_dvd`, `Feasible.fastest_cost_of_dvd`, `fastest_point_of_dvd`, `workBoundPlus`, `Feasible.workBoundPlus_le_makespan` |
| `ZenoFront/Threads/` | Thread configurations (§5, Definition 5.23, Theorem 5.24, Corollary 5.25): the front for `p` planes and `p + r` passengers under (AΔ) with flights of at least 1 between different locations. `Config` (the definition), `ConfigPlan`, `ConfigPax` (a configuration is flown by a plan), `Shortest` (a way is a shortest route under (AΔ)), `System`, `OfPlan`, `Moves`, `Normal` (thread systems on legs, the threads of a plan, their normal form), `Extract`, `Front` (the configuration of a plan, the front), `Examples`, `NonVacuity` (kernel-checked instances) | `ThreadConfig`, `ThreadConfig.Valid`, `ThreadConfig.IsTimetable`, `threadPoints`, `ThreadConfig.exists_plan`, `Network.Positive`, `ThreadSys`, `Feasible.exists_threadSys`, `ThreadSys.OK.exists_normal`, `ThreadSys.OK.flown_spec`, `Feasible.exists_threadConfig`, `minimal_achievable_iff_threadPoints`, `isParetoFront_achievable_iff_threadPoints`, `Shuttle.minimal_threadPoints` |
| `ZenoFront/Threads/LongestPath.lean`, `Precedence.lean`, `Finite.lean`, `FiniteExamples.lean` | The makespan of a thread configuration as a longest walk, and the finite family (§5, Definition 5.26 to Example 5.29): difference constraints given by a list of arcs and the Bellman–Ford table (a self-contained file); the precedence graph of a configuration, whose solutions are the timetables; the computable makespan; the list of the configurations for `n`, `p`, `r` and the computed front; a front evaluated by the kernel | `LongestPath.Feasible`, `LongestPath.dist`, `LongestPath.feasible_iff_noPosCycle`, `LongestPath.dist_eq_coe_iff_isGreatest`, `ThreadConfig.arcs`, `ThreadConfig.makespanLP`, `ThreadConfig.Valid.makespan_eq_makespanLP`, `ThreadConfig.enum`, `ThreadConfig.Valid.exists_mem_enum`, `threadFront`, `isParetoFront_achievable_threadFront`, `ThreadExamples.Shuttle.isParetoFront_one` |
| `ZenoFront/Threads/GraphConfig.lean`, `GraphPlan.lean`, `GraphPax.lean` | Thread configurations on a flight graph (§5, Definition 5.34, Theorem 5.35; `doc/theory/general-graphs.md`, Definition 4.1 and Theorem 4.2(a)): the routes, the blocks and the ways, a way being a simple path of the graph given by its landings; the legs of a plane; the passengers, by the argument of `ConfigPax` with ways of any length. No hypothesis on the graph | `FlightGraph.IsWay`, `GThreadConfig`, `GThreadConfig.Valid`, `GThreadConfig.IsTimetable`, `gThreadPoints`, `pathLegs`, `GThreadConfig.plan`, `GThreadConfig.Valid.pax_plan`, `GThreadConfig.exists_plan`, `gThreadPoints_subset_gAchievable` |
| `ZenoFront/Threads/GraphExtract.lean`, `GraphFront.lean`, `GraphClique.lean`, `ZenoFront/Examples/GraphThreads.lean` | The front of a flight graph for `p` planes and `p + r` passengers (§5, Theorem 5.36 to Example 5.39; `doc/theory/general-graphs.md`, Theorem 4.2(b), Corollaries 4.3 and 4.4): a route of flights contains a simple path with the same ends, no later; the configuration on the graph of a normal thread system; every plan is dominated by a thread configuration on the graph when the flights of duration 0 form no closed walk (`FlightGraph.ZeroAcyclic`), with no triangle inequality, on directed graphs, with missing flights and flights between the hubs; the front; a network without triangle inequality (the family with simple paths as ways, not that of Theorem 5.24); the clique theorem from the graph theorem under `Network.WayShortest`; two instances decided by the kernel | `exists_isWay_of_isRoute`, `ThreadSys.OK.exists_gThreadConfig`, `GFeasible.exists_gThreadConfig`, `minimal_gAchievable_iff_gThreadPoints`, `isParetoFront_gAchievable_iff_gThreadPoints`, `gAchievable_le_iff_gThreadPoints`, `minimal_achievable_iff_gThreadPoints`, `GThreadConfig.exists_threadConfig`, `Feasible.exists_threadConfig_of_gThreadConfig`, `GraphThreads.Path.mem_gThreadPoints`, `GraphThreads.HubFlight.mem_gThreadPoints` |
| `ZenoFront/Threads/BlockSystem.lean`, `GraphPrecedence.lean`, `GraphFinite.lean`, `ZenoFront/Examples/GraphFronts.lean` | The front of a flight graph, computed (§5, Definition 5.40 to Example 5.43): block systems, what the timetables of a configuration read, with the precedence graph, the longest-walk formula and the computable makespan proved once for the two families (`Precedence.lean` reads them for a network, `GraphPrecedence.lean` for a flight graph, the duration of a way being the flight time of its simple path); `simplePaths` is sound and complete; the list of the configurations on a flight graph and the computed front, which is the front of all the feasible plans when the flights of duration 0 form no closed walk; fronts of three graphs evaluated by the kernel | `BlockSys`, `BlockSys.arcs`, `BlockSys.Covered.makespan_eq_makespanLP`, `ThreadConfig.arcs_sys`, `GThreadConfig.arcs`, `GThreadConfig.makespanLP`, `GThreadConfig.Valid.makespan_eq_makespanLP`, `mem_simplePaths`, `GThreadConfig.enum`, `GThreadConfig.Valid.exists_mem_enum`, `gThreadFront`, `isParetoFront_gAchievable_gThreadFront`, `isParetoFront_achievable_gThreadFront`, `GraphThreads.Path.isParetoFront_two` |
| `ZenoFront/Threads/Count.lean`, `ZenoFront/Examples/ThreadCounts.lean` | The number of thread configurations (§5, Theorem 5.44 to Example 5.46; Corollary 3.3 of `doc/theory/thread-configurations.md`, made explicit): the number `ρ_n` of return routes, the number of cuts of a list into blocks, the exact length of the list of the configurations as a sum computed without the list, the bound `ρ_n ^ r · F! · C(F + p - 1, p - 1) · n ^ (F + p)` with `F = r (n + 1)`; on a flight graph, a return route is a simple path from `C_G` to `C_I`, and the same bound with the numbers of return routes and of simple paths; the computed fronts have at most as many points; sizes decided by the kernel | `numSplits`, `length_splits`, `length_nodupLists`, `ThreadConfig.numRoutes`, `ThreadConfig.length_routeLists`, `ThreadConfig.numConfigs`, `ThreadConfig.length_enum`, `ThreadConfig.length_enum_le`, `GThreadConfig.maxWays`, `GThreadConfig.isWay_of_mem_routeLists`, `GThreadConfig.length_enum_le`, `GThreadConfig.length_enum_le_maxWays`, `length_threadFront_le`, `ThreadCounts.length_enum_212` |
| `ZenoFront/Symmetric/Achievability.lean` | Theorem 4.1 (achievability): the plan of an admissible partition, built on a rooted link forest; the fronts (Theorem 4.5, for planes ending in `C_G` and anywhere) | `Admissible.exists_plan`, `minimal_achievable_iff_anywhere_hub`, `minimal_achievable_iff_multisetPoints_hub` |
| `ZenoFront/Bounds/AdmissibleBound.lean` | The σ-DP lower bound on admissible partitions, memoised, with dominance merging and states of size `≤ min(p − 1, t − p)` | `groupOption`, `sigmaDP`, `domRep`, `smallSubsetList`, `sigmaLayer`, `sigmaBoundAt` |
| `ZenoFront/Symmetric/LinkForest.lean` | Rooted link trees, Lemma 2.6 ("only if") by leaf removal | `LTree`, `LKids`, `LTree.groups`, `LTree.WF`, `Admissible.exists_linkForest` |
| `ZenoFront/Bounds/TreeBound.lean` | The link-forest DP (Theorem 6.7, lower-bound direction), memoised by layers; the checker's `forest` gap bound, choosing it or the σ-DP | `buildLayers`, `TreeData`, `TreeData.value`, `treeBoundAt`, `useTreeDP`, `forestBoundAt` |
| `ZenoFront/Solver/Complexity.lean` | §7: Lemma 2.3 for disjoint groups, the 3-Partition and Partition reductions for `M(X)`, the link-forest DP and the scan of every level with a step counter (Theorem 7.3) | `admissible_iff_odd_of_disjoint`, `threePartition_iff`, `partition_iff`, `treeBoundSteps`, `treeBoundSteps_le`, `scanSteps_le` |
| `ZenoFront/Checker/Simulate.lean` | Computable plan check (mirrors `src/zeno/plan.cpp`) | `legOK`, `planeOK`, `pickLeg`, `follow`, `paxOK`, `planOK` |
| `ZenoFront/Model/Front.lean` | Pareto fronts: the points of the feasible plans, the front of a set, the closed forms of its first and last point | `achievable`, `IsParetoFront`, `IsParetoFront.mem_iff_minimal`, `minOf`, `exists_ceil_le_card` |
| `ZenoFront/Checker/Checker.lean` | Certificates (format v1), `check`, soundness | `Cert`, `Cert.check`, `Cert.check_sound_hub` |
| `ZenoFront/Checker/CheckerAnywhere.lean` | The checker of format v1 for planes ending anywhere (Theorem 4.5 on certified instances) | `Cert.exists_le_of_admissible`, `Cert.check_sound_anywhere_hub`, `Cert.minimal_achievable_iff_anywhere_hub` |
| `ZenoFront/Extensions/RationalPlans.lean` | Plans with times in any `FloorRing` (`ℚ`, `ℝ`), rounding down (Lemma 1.3), soundness against them | `QPlan`, `QFeasible`, `floorPlan`, `Cert.check_sound_rat_hub` |
| `ZenoFront/Checker/PriceCheck.lean` | Checking the price bound in a certificate: the dynamic programs (untrusted) on the least table that (T) allows, the Boolean checks proved to imply a walk bound and a route bound, the cost bound and the infeasibility check of a use, and the tables on which they hold (Theorem 8.10(b)) | `Network.PriceBounded`, `Network.ATriHub2.priceBounded`, `SchedDominated.priceBounded`, `walkBoundOK_spec`, `routeBoundOK_spec`, `priceRun`, `priceCostBound_le`, `lt_makespan_of_priceFastOK` |
| `ZenoFront/Checker/CheckerV2.lean` | Format v2 (non-symmetric): certificates, `check` and its test of alignment, soundness under schedulable domination and under (A1-NS), with `fastest work` under the hub triangles (Theorem 8.9), and with `price` (Theorem 8.10) | `Kind2`, `Cert2`, `Cert2.check`, `Cert2.aligned`, `Cert2.check_sound_of_workBounded`, `Cert2.check_sound_of_schedDominated`, `Cert2.check_sound_A1NS`, `Cert2.check_sound`, `Cert2.check_sound_work`, `Cert2.priceWith_le`, `Cert2.price_of_check` |
| `ZenoFront/Checker/CheckerOnePlane.lean` | Format v2 one-plane certificates (Theorem 8.11): the kind `odd` under `H`, the hub triangles through `C_I`, for any `d̄`; the checker tests that there is one plane | `Cert2.checkOdd`, `Cert2.oddBound_le`, `Cert2.checkOdd_sound`, `Cert2.checkOdd_sound_A1NS`, `Cert2.one_of_checkOdd`, `Cert2.checkOdd_eq_false_of_two_planes` |
| `ZenoFront/Checker/CheckerCentral.lean` | Format v2 certificates that list central flights (Theorem 8.12): the simulation with legs between central cities of the listed durations, the test of the entries against the listed assumptions, soundness for the tables that agree with the entries, and a table that does | `CentralCert`, `CentralAgrees`, `planOKC`, `planOKC_feasible`, `CentralCert.check`, `CentralCert.check_sound_listed`, `CentralCert.check_sound_tri`, `CentralCert.exists_table` |
| `ZenoFront/Checker/CheckerCentralPrice.lean` | The price bound verified on the listed central flights (Theorem 8.13): where the walk and route bounds of another network hold, the table of a certificate against the tables that agree with its entries, the checker with the kind `price-central`, its soundness, and that it is `CentralCert.check` on a certificate without the kind | `Network.PriceBoundedBy`, `Network.PriceBoundedBy.of_dc_le`, `SchedDominated.priceBoundedBy`, `CentralCert.table_le_of_agrees`, `CentralCert.checkPrice`, `CentralCert.checkPrice_sound_listed`, `CentralCert.checkPrice_sound_tri`, `CentralCert.checkPrice_eq_check`, `CentralCert.exists_table_of_checkPrice` |
| `ZenoFront/Bounds/LandingBound.lean` | The price bound with charges on the numbers of landings in the cities (Proposition 8.14): the count of landings of a plan in a city, the charged weights, the inequality for every plan, and its use on the plans whose landings are in a box; with charges on the numbers of flights as well (Proposition 8.19), of which the charges on the landings alone are the case without charged flights, and boxes on the flights | `landCount`, `landWeight`, `Feasible.price_bound_landings`, `LandBox`, `InBox`, `Feasible.price_bound_landings_of_mem`, `Feasible.price_bound_landings_tri`, `flightCount`, `flightWeight`, `GFeasible.price_bound_flights`, `FlightBox`, `GFeasible.price_bound_flights_of_mem` |
| `ZenoFront/Bounds/GraphBound.lean` | Bounds on flight graphs (Proposition 8.16), each a case of the price bound, which `PriceBound.lean` and `LandingBound.lean` now prove for the plans of a flight graph (`GFeasible`): the cost floor from a walk bound without time, the shortest-route bounds on a directed graph, the work bound for a potential that changes by at most the duration along every flight in both directions | `FlightGraph.IsWalkBound`, `GFeasible.price_bound`, `GFeasible.price_bound_landings_of_mem`, `GFeasible.price_floor_landings_of_mem`, `GFeasible.dist_le_makespan`, `GFeasible.carry_bound`, `GFeasible.work_bound_div` |
| `ZenoFront/Checker/CheckerSplit.lean` | Case splits on the landings (Theorem 8.15): the bound of a leaf and of a tree in a box, proved to be lower bounds for the plans of the box, the checker with the kind `split`, its soundness for the tables that agree with the listed entries, if any, and satisfy the listed assumptions; trees that also branch on the number of flights from one location to another and leaves with charged flights (Theorem 8.20), with a box on the flights | `leafBound`, `treeBound`, `treeBound_le`, `gTreeBoundF`, `gTreeBoundF_le`, `CentralCert.checkSplit`, `CentralCert.checkSplit_sound_listed`, `CentralCert.split_of_checkSplit`, `CentralCert.checkSplit_eq_checkPrice` |
| `ZenoFront/Checker/CheckerGraph.lean` | Certificates of graph instances (Theorem 8.17): the flights, the costs, a plan per point, and a tree of case splits for the fastest point, for every gap and for the cost floor, all verified on the graph itself, with no assumption; soundness for all the feasible plans of the graph. The checks, the dynamic programs and the bounds of a leaf and of a tree are those of `PriceCheck.lean` and `CheckerSplit.lean`, now written for flight graphs (`gWalkBoundOK`, `gWalkTable`, `gLeafBound`, `gTreeBound`), with a level without time | `GraphCert`, `GraphCert.check`, `GraphCert.check_sound`, `gTreeBound_le` |
| `ZenoFront/Examples/GraphCerts.lean` | Five certificates of graph instances evaluated by the kernel: the path of Example 5.9, a one-way flight, a flight between the hubs, a gap closed by a case split (Example 8.18), and a gap closed by a case split on a flight (Example 8.21) | `GraphCerts.Path.front`, `GraphCerts.OneWay.front`, `GraphCerts.HubFlight.front`, `GraphCerts.Split.front`, `GraphCerts.FlightSplit.front` |
| `ZenoFront/Checker/CheckerAligned.lean` | Format v2 certificates that list `T+AL` (Theorem 8.8): soundness under the hub triangles (T); every certificate, in particular one that uses `price`, under (T) (Theorem 8.10(c)) | `Cert2.check_sound_aligned`, `Cert2.check_sound_aligned_ATri`, `Cert2.check_sound_listed`, `Cert2.check_sound_price` |
| `ZenoFront/Scheduled/NonSymmetric.lean` | (A1-NS), splitting central flights, role loads | `Network.A1NS`, `Feasible.split`, `RoleConfig.roleLoad` |
| `ZenoFront/Bounds/RoleBound.lean` | The `roles` bound (role relaxation), memoised | `roleLayers`, `rolesBoundAt`, `rolesBoundAt_le_totalCost` |
| `ZenoFront/Bounds/LagrangianBound.lean` | The `lagrangian` bound at given multipliers; representatives of cities | `LagData`, `LagData.value_le_totalCost`, `domRep3`, `RoleConfig.map` |
| `ZenoFront/Bounds/BalancedBound.lean` | The `balanced` program (DP over planes on the imbalance vector), lower-bound direction | `BalData`, `BalData.layers_dominate`, `BalData.value_le_totalCost` |
| `ZenoFront/Scheduled/SearchGap.lean` | Scheduled configurations, the closed form of Lemma 5.5, the exhaustive `search` and the completeness of its enumeration | `Sched`, `Sched.tmpl`, `SearchData.closed`, `SearchData.closed_sound` |
| `ZenoFront/Scheduled/Visits.lean` | Theorem 5.3, Steps 2–6: the visits of the planes, their legs, the visits that carry their passenger through | `KLeg`, `Visit`, `legsOf`, `allK`, `isThrough`, `throughCount` |
| `ZenoFront/Mathlib/LinkCount.lean` | Theorem 5.3, Steps 3–4: links along the hand-offs, the passenger count | `exists_links` |
| `ZenoFront/Scheduled/SchedBuild.lean` | Theorem 5.3, Steps 4–6: the scheduled configuration of the links, its landings among those of the legs, its closed form, shrinking | `toSched`, `toSched_valid`, `toSched_landings_le`, `toSched_tmpl_le`, `exists_sched_of` |
| `ZenoFront/Scheduled/Rewire.lean` | Theorem 5.3, Step 2 for every plan: visits by time, exchanges, cuts into zero-time loops, splices | `TRoute`, `TLoop`, `tExchange_step`, `tCut_step`, `tSplice_step`, `exists_rewired` |
| `ZenoFront/Scheduled/DominationAll.lean` | Theorem 5.3 for every plan: Step 1, zero-time visits and loops attached to one plane, Steps 3–6 | `exists_transfer_pw`, `withZero`, `planesOK_withZero`, `withLoops`, `planesOK_withLoops`, `schedulableDomination_all` |
| `ZenoFront/Aligned/Aligned.lean` | The hub triangles (T) and aligned instances (Definition 1.8, Lemma 1.9) | `Network.ATriHub2`, `Network.Aligned`, `Network.ATri.hub2`, `Network.aligned_of_sym`, `Network.aligned_iff_no_crossed` |
| `ZenoFront/Mathlib/PartialInj.lean` | Partial injections of a finite type (`PEquiv`): tracks as lists, cycles, products of cycles on disjoint lists | `pequivOfRel`, `Reach`, `OnTrack`, `walk`, `OnTrack.not_reach_of_step`, `sum_not_onTrack` |
| `ZenoFront/Aligned/LegSystem.lean` | Theorem 5.12: leg systems, and the leg system of a feasible plan on its legs with plane and position | `LegSys`, `LegSys.OK`, `PlanIdx`, `planLeg`, `Feasible.exists_legSys` |
| `ZenoFront/Aligned/NormalForm.lean` | Theorem 5.12: the normal form of a leg system (no stop both brings and takes a passenger), by two moves | `LegSys.Normal`, `LegSys.OK.swap_step`, `LegSys.OK.exchange_step`, `LegSys.OK.exists_normal` |
| `ZenoFront/Aligned/HubTimes.lean` | Theorem 5.12: hub times under (T), segments, the passengers' chains | `hub_times`, `LegSys.seg`, `LegSys.OK.seg_bound`, `LegSys.last`, `LegSys.OK.chain_bound` |
| `ZenoFront/Aligned/FullPaths.lean` | Theorem 5.12: the arrows between segments, the first and last hand-offs, full paths | `LegSys.OK.arrow`, `LegSys.OK.linkR_spec`, `LegSys.OK.linkF_spec`, `LegSys.OK.FullHead` |
| `ZenoFront/Aligned/Repair.lean` | Theorem 5.12: the re-pairing of the hub departures and arrivals, (R) or (F) on every full path | `LegSys.OK.ModeR`, `LegSys.OK.shift`, `LegSys.OK.mate`, `LegSys.OK.d_le_of_not_modeR` |
| `ZenoFront/Aligned/Payment.lean` | Theorem 5.12: every pair is flown through a city or idle, the pairs are paid by distinct legs, every passenger has a crossing or a link | `LegSys.OK.role`, `LegSys.OK.pair_flown`, `LegSys.OK.freeStop_spec`, `LegSys.OK.pay_inj`, `LegSys.OK.exists_pax_pair` |
| `ZenoFront/Aligned/PairSched.lean` | Theorem 5.12, Steps 3–5: from pairs to a scheduled configuration (planes as tracks, zero-time cycles) | `PairSys`, `PairSys.OK`, `PairSys.OK.exists_sched` |
| `ZenoFront/Aligned/AlignedDomination.lean` | Theorem 5.12 (schedulable domination for aligned instances) and Corollary 5.13 | `schedulableDomination_aligned`, `schedDominated_of_aligned`, `minimal_achievable_iff_schedPoints_aligned`, `minimal_achievable_congr_aligned` |
| `ZenoFront/Scheduled/SchedMap.lean` | Scheduled configurations on representatives, rescaled | `Sched.map`, `Sched.tmpl_map_le`, `Sched.mul_tmpl_map_le` |
| `ZenoFront/Checker/Parse.lean` | Parser for both versions of the text format (untrusted) | `parseAnyCert`, `parseCert` |
| `ZenoFront/Examples/Examples.lean` | Two certificates checked by the kernel alone | `Examples.lptCounterexample_front` |
| `ZenoFront/Examples/Counterexamples.lean` | The index of the kernel-checked counterexamples: it imports the six files of `ZenoFront/Examples/`, which no file of the theory and neither executable imports | |
| `ZenoFront/Examples/Greedy.lean` | Proposition 4.8: the per-PPP greedy of both papers is not exact | `Greedy.evocop_misses_lpt`, `Greedy.arxiv_misses_lpt`, `Greedy.arxiv_misses_p3First`, `Greedy.evocop_reaches_p3First` |
| `ZenoFront/Examples/Ex413.lean` | Example 4.7: the triangles through a hub cannot be dropped | `Ex413.plan_feasible`, `Ex413.not_admissible_le`, `Ex413.not_isParetoFront` |
| `ZenoFront/Examples/Prop65.lean` | Proposition 5.7: harmful waiting | `Prop65.prop65`, `Prop65.harmful_waiting`, `Prop65.front_ne_loadPoints` |
| `ZenoFront/Examples/Prop65/Search.lean`, `SearchOpts.lean`, `Search0.lean`, `Search29.lean`, `Search58.lean`, `Roles.lean` | Proposition 5.7: the instance and its search; the kernel checks, in files that import only what they need so that they are built in parallel (the options, the eight pieces of the search, the role-load bound) | `Prop65.search73`, `Prop65.opts73_eq`, `Prop65.search73_0` to `Prop65.search73_83`, `Prop65.rolesBound_73`, `Prop65.cheapest_roleConfig` |
| `ZenoFront/Examples/Ex611.lean` | Example 5.9: the reduction of arXiv §2.4 misses the front | `Ex611.reduced_front`, `Ex611.fronts_differ` |
| `ZenoFront/Examples/PropI.lean` | Example 4.6: a Pareto-optimal plan with more than `2t − p` landings | `PropI.plan9_pareto` |
| `ZenoFront/Examples/Shuttle.lean` | Example 5.10: the shuttle construction of arXiv §3.3 misses the front; the work bound and the price bound on its instance; the instance is not aligned and the conclusion of Theorem 5.12 fails on it | `Shuttle.shuttle_misses`, `Shuttle.shuttleCorr_misses`, `Shuttle.fastest_makespan`, `Shuttle.front_point`, `Shuttle.net_not_aligned`, `Shuttle.not_schedDominated` |
| `ZenoCheck.lean` | The `zeno-check` executable (untrusted wrapper) | `main` |

### Theorems

All of these are proved without `sorry`, and the kernel checks every one of them.

**Admissibility (`Admissible.lean`)**

* `IsParityWitness.card_add_one_le`: Lemma 2.4, `|h k| + 1 ≤ |X_k|` for every witness (forest
  or not).
* `IsParityWitness.sum_card_add_le`: `Σ_k |h k| + p ≤ Σ_k |X_k|`.
* `Admissible.card_pos`: every group of an admissible grouping is non-empty.
* `Admissible.p_le_size`: an admissible grouping has at least `p` landings.
* `admissible_iff_exists_mem_witnessCandidates`: the decision procedure is correct.
* Examples, checked by `decide`:
  * a lone even plane is inadmissible;
  * two even planes with disjoint supports are inadmissible (the situation of the hardness
    proofs of §7), while the same landings split into odd groups are admissible;
  * two even planes sharing a city are admissible;
  * an even plane linked only to an odd plane is inadmissible;
  * an empty group is inadmissible;
  * the partition `{6,6} | {4,7} | {4,2,6}` (revision 2 used it to show that pairs are not
    enough) is admissible.

**Role configurations (`Roles.lean`)**

* `RoleConfig`: per plane, drop-offs `D_k`, pick-ups `P_k` and an odd number of crossings `Cr_k`,
  with `Σ_k D_k = Σ_k P_k`; `RoleConfig.groups` is `X_k = D_k + P_k + Cr_k`.

**Claim B′ (`SupportBound.lean`, `MinimalWitness.lean`)**

* `edgeCount_eq_sum_degree`: double counting, `Σ_k |h k| = Σ_i #{k | i ∈ h k}`.
* `IsParityWitness.two_mul_card_touched_le_edgeCount`: `2 · #touched ≤ #edges`.
* `IsParityWitness.edgeCount_le`: with `Σ_k |X_k| = s`, `#edges ≤ 2(t − p)`.
* `IsParityWitness.card_touched_le` (**Claim B′, `t − p` part**): with `Σ_k |X_k| = s`, every
  witness touches at most `t − p` cities.
* `IsParityWitness.card_le_min`: with `Σ_k |X_k| = s`, `|h k| ≤ min(|X_k| − 1, t − p)`.
* `IsParityWitness.exists_edgeCount_lt`: if the edge vectors `e_k + e_i` are linearly
  dependent over `ZMod 2`, removing an even subgraph gives a witness with fewer edges, contained
  in the original.
* `edgeCount_add_one_le_of_linearIndependent`: independent edge vectors satisfy
  `#edges + 1 ≤ p + #touched`.
* `IsParityWitness.card_touched_le_of_minimal` (**Claim B′, `p − 1` part**): a witness with the
  fewest edges touches at most `p − 1` cities.
* `IsParityWitness.card_touched_le_of_minimal_subset`: the same for a witness that contains no
  other witness.
* `Admissible.exists_minimal`: an admissible grouping has a witness with the fewest edges.
* `Admissible.exists_card_touched_le_sub_one`: an admissible grouping has a witness touching at
  most `p − 1` cities.
* `Admissible.exists_card_touched_le` (**Claim B′**): with `Σ_k |X_k| = s`, an admissible
  grouping has a witness touching at most `min(p − 1, t − p)` cities.

**One-plane table (`OnePlane.lean`)**

* `oneplane_le_cost`: `G[m][T] ≤ c(Y)` for every `m`-multiset `Y` with `δ(Y) ≤ T`.
* `exists_cost_eq_oneplane`: if `G[m][T] < ∞`, some `m`-multiset with `δ ≤ T` costs exactly
  `G[m][T]`.
* `oneplane_eq_top_iff`: `G[m][T] = ∞` iff every `m`-multiset has `δ > T`.
* `isLeast_oneplane`: `G[m][T]` is the least cost of an `m`-multiset with `δ ≤ T`, when one
  exists.
* `oneplaneRow_getD`, `oneplaneTable_getD`: the memoised table (`O(mMax · Tmax · n)`) agrees
  with `G` for `m ≤ mMax`, `T ≤ Tmax`.

**Plans and lower bounds (`PlanBounds.lean`)**

Every statement holds for every feasible plan, for any table `dc` of central flight durations.

* `ciDepartures_add_cgArrivals`: along a route,
  `#departures from C_I + #arrivals at C_G + [ends at C_I] = #hub arrivals + [starts at C_I]`.
* `Feasible.le_ciDepartures`, `Feasible.le_cgArrivals`: every passenger leaves `C_I` and
  reaches `C_G` on its own leg (capacity one), so each count is at least `t`.
* `Feasible.le_sum_hubArrivals` (**counting**, Lemma 3.3): `2t ≤ Σ_k #segments_k + p`.
* `PlaneFeasible.exists_segments`: under (S), one landing per segment gives a multiset `Z` with
  `|Z| = #segments`, `2 δ(Z) ≤` the plane's end time, and `c(Z) ≤` its landing cost.
* `exists_trim`: groups that are all non-empty, with total size at least `s ≥ p`, can be trimmed
  to total size exactly `s` and stay non-empty.
* `Feasible.exists_relaxation` (**Lemma R**): under (S), with `p ≤ t`, a feasible plan yields
  `p` non-empty groups of total size `s = 2t − p`. Each satisfies `2 δ(Y_k) ≤ makespan`, and
  `Σ c(Y_k) ≤ cost`.

**The work bound (`WorkBound.lean`, Proposition 3.7)**

A potential of a network (`Network.IsPotential N φ Φ`) gives `0` to `C_I`, `φ i` to city `i` and
`Φ` to `C_G`, and changes by at most a flight's duration along every flight, in both directions:
`φ i ≤ d i`, `Φ ≤ φ i + d̄ i`, `φ i ≤ Φ + d̄ i`, and `φ i ≤ φ j + dc i j` and `φ j ≤ φ i + dc i j`
for every ordered pair (the table `dc` is directed). Nothing else is assumed on `dc`.

* `locPot_add_riseSum`: along a route from `x`, the potential of `x` plus the rises of the legs
  is the potential of the route's end plus their falls.
* `Network.IsPotential.legRise_add_legFall_le`: a flight lasts at least the change of the
  potential between its ends.
* `sum_paxLegs_le`: summed over the passengers, a quantity on the legs carrying each of them is
  at most its sum over all legs (a leg carries one passenger).
* `Feasible.work_bound_div`: `t · Φ ≤ p · ⌊(M + Φ) / 2⌋` for every feasible plan of makespan `M`.
  The passengers need a total rise of `t · Φ`, and a plane, which ends in `C_G` within `M`, rises
  by at most `⌊(M + Φ) / 2⌋`.
* `Feasible.work_bound` (**Proposition 3.7**): `2 t Φ ≤ p (M + Φ)`, that is `p M ≥ (2t − p) Φ`;
  `Feasible.work_bound_ceil`: `⌈(2t − p) Φ / p⌉ ≤ M`, as `((2 * t - p) * Φ + p - 1) / p`.
* `Network.ATriHub.isPotential`: under the hub triangles through `C_I` (the note's (H)),
  `φ i = min(d i, Φ)` is a potential for every `Φ` that is at most every `d i + d̄ i`.
  `Network.ATriHubGoal.isPotential`: under the triangles through `C_G` (`Network.ATriHubGoal`, the
  second half of (T)), `φ i = Φ − min(d̄ i, Φ)` is one. So `Feasible.work_bound_hub`,
  `Feasible.work_bound_goal` and, under (T), `Feasible.work_bound_hub2`.
  `Network.isPotential_of_symm`: on a symmetric table, `min(δ i, Φ)` is a potential when
  `δ i ≤ d i`, `δ j ≤ δ i + dc i j` and `Φ ≤ δ i + d̄ i`, the inequalities of the lengths of the
  shortest routes (no shortest route is defined in Lean).
* `workBound d dbar t p = ⌈(2t − p) · min_i (d i + d̄ i) / p⌉`, the bound computed from the hub
  durations, and `Feasible.workBound_le_makespan`: it is at most the makespan of every feasible
  plan under the hub triangles through `C_I` or through `C_G`.
* `FeasibleAnywhere.work_bound`, `FeasibleAnywhere.work_bound_div`,
  `FeasibleAnywhere.work_bound_ceil`: the same for planes that may end anywhere, for a potential
  with `φ i ≤ Φ` for every city; `FeasibleAnywhere.work_bound_hub`,
  `FeasibleAnywhere.work_bound_goal`, `FeasibleAnywhere.workBound_le_makespan`.
* `Shuttle.makespan_ge`, `Shuttle.fastest_makespan` (`Examples/Shuttle.lean`): on the instance of
  Example 5.10 the bound is 8, the makespan of the example's plan, so 8 is its fastest makespan.
* `WorkBounded N t p`: every feasible plan has makespan at least `workBound`. It holds under the
  hub triangles through either hub (`workBounded_of_hub`, `Network.ATriHub2.workBounded`), and
  under schedulable domination (`SchedDominated.workBounded`, Theorem 8.9(c)): the role loads of
  the configuration of Corollary 5.4 add up to the crossing weights `d + d̄` of its `2t − p`
  landings, each at least `min_i (d i + d̄ i)`, and each load is at most the makespan. This is
  what the certificate kind `fastest work` uses (`CheckerV2.lean`).

**The price bound (`PriceBound.lean`, Proposition 3.8)**

Prices `μ a b ∈ ℕ` on the flights and a denominator `q` give the weight `q · c(b) − μ a b ∈ ℤ` of a
flight `a → b` (`priceWeight`; `c(b)` is `locCost`, `0` at a hub). A walk bound up to `M`
(`Network.IsWalkBound N M w V`, `V : ℕ → Loc n → WithTop ℤ`) has `V 0 C_I ≤ 0`,
`V (τ + 1) x ≤ V τ x` for `τ < M`, and `V (τ + δ) b ≤ V τ a + w a b` for every flight `a → b` of
duration `δ` with `τ + δ ≤ M`. A route bound (`Network.IsRouteBound N μ ρ`) has `ρ C_I ≤ 0` and
`ρ b ≤ ρ a + μ a b` for every flight. These are local inequalities: a checker may compute `V` and
`ρ` by any method and verify them. Nothing is assumed on `dc`; flights may last `0`.

* `Network.IsWalkBound.route_le`, `Network.IsWalkBound.le_planeSum`: along a route the walk bound at
  the end is at most the walk bound at the start plus the weights; the legs of a feasible plane that
  ends by `M` weigh at least `V M C_G`.
* `Network.IsRouteBound.route_le`, `Feasible.route_bound_le`: the prices of all the legs of a
  feasible plan are at least `t · ρ C_G` (with `sum_paxLegs_le`).
* `Feasible.price_bound` (**Proposition 3.8**): for every `v ≤ V M C_G`, every feasible plan of
  makespan at most `M` has `p · v + t · ρ C_G ≤ q · cost`; `Feasible.price_bound_ceil`:
  `(p · v + t · ρ C_G + q − 1) / q ≤ cost` in `ℤ` for `q ≥ 1`.
* `Network.IsWalkBound.mono`, `Network.IsWalkBound.of_dc_le`: a walk bound of a network with
  shorter flights is a walk bound; `Network.IsRouteBound.of_network`: route bounds depend only on
  which pairs are flights. `Network.triLower`, `Network.aTriHub2_iff_triLower_le`,
  `Network.triLower_aTriHub2`: the least table that (T) allows, `max(|d i − d j|, |d̄ i − d̄ j|)`;
  `Feasible.price_bound_hub2`: bounds verified on it hold for every table under (T).
* `Feasible.lt_makespan_of_price`: with the weights `−μ`, `p · v + t · ρ C_G > 0` proves that every
  feasible plan has makespan above `M`; `Feasible.walkBound_ne_top`, `Feasible.lt_makespan_of_top`:
  if `p ≥ 1` and `V M C_G = ⊤`, likewise.
* `PriceCheck.lean` (**the price bound in certificates**, Theorem 8.10(b)): a certificate gives a
  level, a denominator and prices; the checker computes `V` and `ρ` on `Network.triLower` by dynamic
  programs that are not proved (`walkTable`, `routeTable`), and checks their output one inequality at
  a time with `walkBoundOK` and `routeBoundOK`, proved to imply `IsWalkBound` and `IsRouteBound`
  (`walkBoundOK_spec`, `routeBoundOK_spec`, `priceRun_spec`). `Network.PriceBounded N t p`: bounds of
  `N.triLower` bound the cost of every feasible plan of `N`; it holds under (T)
  (`Network.ATriHub2.priceBounded`) and under schedulable domination
  (`SchedDominated.priceBounded`, through the template plan, which flies hub flights only).
  `priceCostBound_le`: the cost bound of a use is a lower bound there; `lt_makespan_of_priceFastOK`:
  an accepted infeasibility check rules out every plan of makespan at most the level.
* `Shuttle.cost_ge_of_makespan_le`, `Shuttle.front_point` (`Examples/Shuttle.lean`): on the instance
  of Example 5.10, every plan of makespan at most 9 costs at least 15 for every table under (T), and
  `(15, 8)` is a point of the front.

**Relaxation (`Relaxation.lean`)**

* `relaxCost_oneplane_le_totalCost`: `L(T) = relaxCost (G[·][T]) p s` is at most `Σ_k c(Y_k)`
  for every grouping into `p` non-empty groups of total size `s` with loads `≤ T`.
* `relaxRow_getD`: the memoised rows agree with `relaxCost`.
* `relaxedBoundAt_le_totalCost`: the bound the checker reads from its tables is a lower bound.
* `load_eq_scale_mul`, `load_scaled_le_of_load_le`: loads in original units are `g ×` loads in
  scaled units, and `δ ≤ h` implies `δ/g ≤ ⌊h/g⌋`.

**Shrinking and merging (`Shrink.lean`)**

* `Admissible.exists_shrink` (SH, partition form): an admissible grouping with at least
  `s ≥ p` landings and `s ≡ p (mod 2)` contains an admissible grouping with exactly `s`
  landings.
* `IsParityWitness.size_mod_two`: an admissible grouping has `Σ_k |X_k| ≡ p (mod 2)`.
* `Admissible.map`: relabelling the cities by any map keeps a grouping admissible.

**Adding a plane (`AddPlane.lean`)**

* `Admissible.addPlane`, `Admissible.addPlane_of_size` (**Lemma 4.2, AP**): an admissible
  grouping of `q` planes with `2t − q` landings, `t ≥ q + 1`, gives an admissible grouping of
  `q + 1` planes with `2t − q − 1` landings among the old ones (`landings Y ≤ landings X`, so no
  larger cost for every cost function), and loads within every bound on the old ones. One
  shrinking step removes two landings, and one of them becomes the new plane's group.
* `Admissible.addPlanes`: AP applied `m` times, from `q` to `q + m ≤ t` planes (step 4 of
  bridge B3).

**Landings (`Converse.lean`)**

* `routeLandings`, `landCostSum_eq_cost`: the central landings of a route, and its landing cost
  as their cost.
* `planLandings`, `planCost_eq_cost_planLandings`: the central landings of a plan, a multiset of
  cities with one copy of a city per leg that lands in it (`count_planLandings`), and the plan's
  cost as their cost.
* `cost_le_planCost_of_le_planLandings`, `count_le_of_le_planLandings`, `mem_planLandings_of_le`,
  `sup_le_of_le_planLandings`: what a multiset `Y ≤ planLandings P` gives (Corollaries 4.9 and
  5.11): it costs at most the plan for every cost function, uses every city at most as often,
  and has no larger supremum of any weight of the cities. The first is an equivalence
  (`le_planLandings_iff_forall_cost_le`, from `le_iff_forall_cost_le` in `Model.lean`).

**(AΔ) and the segment bound (`TriSegments.lean`)**

* `Network.ATri` (**(AΔ)**, §1.4): `dur(a, b) ≤ dur(a, x) + dur(x, b)` whenever the three flights
  exist and `a ≠ b` (the note has no flight `i → i`; the Lean network's `dc i i` is left free).
  `Network.ATriHub`: its triangles through a hub, `d_j ≤ d_i + dc i j` and
  `d_i ≤ dc i j + d_j`. Both (AΔ) (`Network.ATri.hub`) and (A1) (`Network.A1.hub`) imply it.
* `segment_bound` (**the segment bound**, Lemma 3.4(b) under (S)): under (S) and `ATriHub`, a
  segment (a route from a hub whose only hub arrival is its last leg) flies at least `2 d_x` for
  every central city `x` it lands in.
* `PlaneFeasible.exists_segments_tri`: a feasible plane's route is the concatenation of its
  segments, one per hub arrival, each landing at least once and satisfying the segment bound.
* `Admissible.exists_remove_two` (**Lemma 4.3**): an admissible partition with `|X| ≥ p + 2`
  stays admissible after removing two landings, each group a sub-multiset of the old one.

**Theorem 4.4, Steps 2–5 (`TriCore.lean`)**

The data: landings in cities and in blocks (segments), blocks in planes, and in each block a
landing `z γ` of largest duration `R(γ)`. An end of a block is recorded by the landing that pays
it.

* `TriCore.exists_tjoin` (**Step 2, links**): if every class of planes connected by shared cities
  has an even number of planes of `T`, some edge vector of the plane–city graph (over `ZMod 2`) has
  odd degree exactly at `T` and even degree at every city. It is a sum of paths
  (`TriCore.exists_path`).
* `TriCore.Inv.step` (**Step 3, re-pairing**): a block `γ` with two ends `e₁, e₂`, `d(e₁) ≤ d(e₂)`,
  `e₁ ≠ z γ`, and another end `e₃` at `e₂`'s city: delete `e₂, e₃` and move `e₁` to `e₃`'s block (or
  delete `e₂, e₃` if they are both `γ`'s). Every end stays within `R`, every city keeps an even
  number of ends, every plane its number of ends mod 2, and no `z γ` pays another block's end (the
  note's claim). `TriCore.Inv.exists_final`: until every block has at most one end.
* `TriCore.exists_selection` (**Step 5, Lemma 2.2**): a block takes its end's city and landing, or
  `z γ`; the landings are distinct, and the cities with an odd number of ends at a plane form a
  parity witness.
* `exists_admissible_of_blocks`: the same with blocks as lists of cities. If every class has an
  even number of planes with an even number of blocks, some admissible partition has one city per
  block, `δ(X_k) ≤ Σ_γ max_{x ∈ γ} d_x`, and landings at most the blocks' landings.

**Theorem 4.4, the one symmetric converse (`ConverseTri.lean`)**

Every symmetric result rests on this converse. Each is stated once, under (S) and the triangles
through a hub (`Network.ATriHub`, name suffix `_hub`); its forms under (A1) and under (AΔ) are
one-line corollaries through `Network.A1.hub` and `Network.ATri.hub`, under the names the ledger
cites (`_ATri` for (AΔ)).

* `Feasible.exists_chains`: every passenger rides a *chain* (`ToGoal`), its last departure from
  `C_I` and its legs up to the next arrival in `C_G`, which meet in central cities. So a chain stays
  in one class of planes connected by shared cities.
* `exists_merge` (**Step 1**): counting (Lemma 3.3) in each class `K` gives `2 t_K ≤ σ_K + q_K`.
  Merging two segments of one plane in each class with `σ_K + q_K` odd leaves an even number of
  planes with an even number of blocks in every class, and at least `2t − p` blocks. A merged block
  still flies at least `2 d_x` for each of its landings.
* `exists_admissible_of_chains`: Theorem 4.4 for planes that end in `C_G` and passengers that
  ride chains, with `2 δ(X_k) ≤ F_k` (`durSum`, the flight time).
* `Feasible.exists_admissible_hub` (**Theorem 4.4**): under (S) and `ATriHub`, with `p ≤ t` (a
  plan on any number `p ≤ t` of planes, the note's set `Q` with `t ≥ |Q|`), every feasible plan
  gives an admissible partition with `Σ_k |X_k| = 2t − p`, `ℓ(X_k) = 2 δ(X_k) ≤ F_k ≤ M` for every
  plane, and `landings X ≤ planLandings P`: the partition uses every city at most as often as the
  plan lands there (`planLandings`, the multiset of the plan's central landings, `Converse.lean`).
  So `X` is chosen before the cost function, and `c(X) ≤ C` for every `c`.
  `Feasible.exists_admissible_ATri`: the same under (AΔ).
* `Feasible.exists_admissible_A1_flightTime` (**Theorem 4.4**): the same under (A1).
* `Feasible.exists_admissible_hub_family` (**Corollary 4.9**): the same partition serves every
  additive cost, every quota on the cities (`Multiset.count`) and every max-type objective
  (`Multiset.sup` of a weight of the cities). A sub-multiset is exactly a multiset that costs no
  more for every cost function (`le_iff_forall_cost_le`, `Model.lean`). For planes ending
  anywhere: `FeasibleAnywhere.exists_admissible_hub_family` (`Bridge.lean`).

**Planes ending anywhere (`Bridge.lean`)**

* `Feasible.anywhere`, `achievable_subset_achievableAnywhere`: a feasible plan is a plan of the
  variant (`FeasibleAnywhere`: planes may end anywhere, the makespan is the last arrival), with
  the same cost and makespan.
* `FeasibleAnywhere.exists_admissible_hub` (**Theorem 4.5, converse direction**): under (S) and
  `ATriHub`, with `p ≤ t`, every plan whose planes may end anywhere gives an admissible partition
  with `Σ_k |X_k| = 2t − p`, `2 δ(X_k) ≤ M′`, `landings X ≤ planLandings P`, and so `c(X) ≤ C` for
  every cost function. Every route is cut after its last leg
  on a passenger's chain, and an empty flight `b → C_G` is appended when that leg lands in `b`
  (`cutTri`). The rest of the chain from `b` lasts at least `d̄_b` (`ToGoal.arr_add_d_le`, the
  second use of the triangles through a hub), so the flight arrives by `M′`. Theorem 4.4 from
  chains then applies to the planes that are not idle, and AP to the idle ones
  (`Admissible.addPlanes_le`). Under (A1): `FeasibleAnywhere.exists_admissible`; under (AΔ):
  `FeasibleAnywhere.exists_admissible_ATri`.
* `Cert.check_sound_anywhere_hub` (`CheckerAnywhere.lean`): if `check` accepts, the listed points
  are the Pareto front of
  the variant, for every `dc` satisfying `ATriHub` (`Cert.check_sound_anywhere`,
  `Cert.check_sound_anywhere_ATri`). So the two fronts are equal on every certified instance
  (`Cert.minimal_achievable_iff_anywhere_hub`, `Cert.minimal_achievable_iff_anywhere`,
  `Cert.minimal_achievable_iff_anywhere_ATri`).

**Achievability and the fronts (`Achievability.lean`)**

* `Admissible.exists_plan` (**Theorem 4.1**): under (S), with `p ≤ t`, every admissible
  partition of `2t − p` landings is achieved by a feasible plan. Its planes land exactly at the
  groups (up to relabelling the planes), so it costs `c(X)`, and its makespan is
  `max_k 2 δ(X_k)`. On a rooted link forest, each plane drops off its children's passengers,
  crosses its free landings, then picks up its parent's passenger (`LTree.routes`).
* `minimal_achievable_iff_anywhere_hub` (**Theorem 4.5**): under (S) and `ATriHub`, the two
  fronts are equal on every instance (`minimal_achievable_iff_anywhere_of_A1`,
  `minimal_achievable_iff_anywhere_of_ATri`).
* `minimal_achievable_iff_admissiblePoints_hub`, `minimal_achievable_iff_multisetPoints_hub`
  (**Theorem 4.5**): under (S) and `ATriHub`, the front is `Min 𝒳`, with `𝒳` the points
  `(c(X), M(X))` of the multisets of `2t − p` landings that have an admissible partition
  (`minimal_achievable_iff_multisetPoints` under (A1), `minimal_achievable_iff_multisetPoints_ATri`
  under (AΔ)). `minimal_achievableAnywhere_iff_admissiblePoints_hub` is the same for planes ending
  anywhere.

**The verified solver (`Solver.lean`, `ZenoFrontMain.lean`)**

* `minCost` (`E(T)`), `minCost_antitone`, `minCost_attained`: the least cost of an admissible
  partition of `2t − p` landings with loads `≤ T` is non-increasing in `T`, and attained when
  finite.
* `sigmaBoundAt_eq_minCost` (**the σ-DP is exact**): with `1 ≤ p ≤ t` and `T ≤ Tmax`, the
  checker's σ-DP is `E(T)`. Every finite value is the cost of the groups the DP chooses
  (`sigmaDP_attained`), whose witness sets form a parity witness. No link forest is needed.
* `treeBoundAt_eq_minCost` (**the tree DP is exact**): with `1 ≤ p` and `T ≤ Tmax`, the
  link-forest DP is `E(T)`. Every finite entry of `Ch`, `Sub`, `Root` and `For` is attained by
  child items, a subtree, a tree or a forest (`TreeData.attained_ch_sub`, `attained_for`), and a
  forest's groups are admissible (`admissible_forestPartition`).
* `admissible_iff_exists_linkForest` (**Lemma 2.6**): a grouping is admissible iff its groups are
  those of a forest of rooted link trees satisfying (F2). The witness of a plane is the set of
  cities with an odd number of links there (`isParityWitness_of_links`).
* `minCost_le_pairsBoundAt`, `relaxedBoundAt_le_minCost`, `minCost_eq_of_bracket` (**the
  bracket**): `L(T) ≤ E(T) ≤ U₂(T)`, the pairs bound `U₂` being the cheapest forest of single
  planes and linked pairs, attained by an admissible partition (`pairRows_attained`). Where the
  two meet, both are `E(T)`.
* `minimal_admissiblePoints_iff`: `(C, 2T)` is a minimal admissible point iff `E(T) = C` and
  `E(T') > C` for every `T' < T`. `breakpoint_le`: then `T ≤ (2t − p) · d_max`.
* `minimal_achievable_iff_minCost_hub` (**Proposition 6.3**, integer levels): under (S) and
  `ATriHub`, `(C, M)` is on the front iff `M = 2T`, `E(T) = C` and `E(T') > C` for every `T' < T`
  (`minimal_achievable_iff_minCost_ATri` under (AΔ)).
* `solveFront_isParetoFront_hub` (**the solver is correct**): under (S) and `ATriHub`, with
  `1 ≤ p ≤ t`, `solveFront` is the Pareto front of the feasible plans (`IsParetoFront`);
  `solveFront_isParetoFront` under (A1), `solveFront_isParetoFront_ATri` under (AΔ). It finds the levels
  where `E` drops by splitting intervals between `d_min · ⌈s/p⌉` (`minCost_eq_top_of_lt`) and
  `(2t − p) · d_max` (`breakpoints`), which lists the same points as the scan of every level
  (`solveFront_eq`, `breakpoints_eq_scanFront`). At each level it takes `L(T)` if the bracket
  closes, and otherwise runs the tree DP or the σ-DP, whichever `useTreeDP` estimates cheaper. `mem_solveFront_iff`: its points are exactly the
  minimal admissible points. `lake exe zeno-front FILE` prints it by increasing cost, as
  `zeno front` does. CI requires the two to agree on the golden instances, the quick suite and
  three regimes (`test/front.sh`).

**Plans without hand-over (`NoHandover.lean`)**

* `NoHandover P`: no passenger is carried by legs of two planes. `Network.wcross`: `w x = d x + d̄ x`.
  `oddPoints`: the points `(c(X), max_k w(X_k))` of the partitions into `p` groups of odd sizes with
  `2t − p` landings; `achievableNH`, `achievableAnywhereNH`: the points of the feasible plans, and of
  the plans of the variant, without hand-over.
* `exists_cross_landing_half` (**Lemma 5.15(a)**): a route from `C_I` reaching `C_G`, whose central
  legs satisfy the first half of (H), lands in some `y` with `w y` at most its flight time
  (`exists_cross_landing`: the same under both halves, `HubLegs`).
  `exists_returns` (**Lemma 5.15(b)**): a multiset of legs with at most as many departures as
  arrivals at every central city and `k` more arrivals than departures at `C_I`, whose central legs
  satisfy the second half of (H), lands in `k` cities of total weight at most its flight time
  (strong induction, with virtual legs to `C_I`).
* `FeasibleAnywhere.exists_oddPartition_hub`, `FeasibleAnywhere.exists_oddPartition_A1NS`
  (**Theorem 5.16**, and `Feasible.*` for feasible plans): with `p ≤ t`, a plan without hand-over
  gives an odd partition of `2t − p` of its landings with every weight at most its makespan. Per
  plane (`exists_plane_group`): one landing per passenger, `m − 1` returns among the empty legs;
  then `exists_odd_fill` gives the planes that carry nobody a landing. Under (A1-NS) the central
  flights are split first (`FeasibleAnywhere.split`, `NoHandover.split`).
* `exists_noHandover_plan` (**Theorem 5.17(a)**): the template of Lemma 5.5 with crossings only
  (`oddSched`) flies every odd partition without hand-over, with its landings and makespan
  `max_k w(X_k)`; `exists_noHandover_plan_crossings` adds the shape: every plane flies
  `tCrossLegs` on a list of its group, from time `0`, with distinct passengers.
  `minimal_achievableNH_iff_oddPoints_hub` and the `Anywhere`, `A1NS` variants
  (**Theorem 5.17(b)**); `minimal_achievable_iff_oddPoints_one_hub` (**Corollary 5.18**).
* `minCostOdd` (`E_odd`), `oddCost_eq_minCostOdd`, `oddBoundAt_eq_minCostOdd`, `minimal_oddPoints_iff`
  (**Proposition 6.10**); `solveFrontNH`, `solveFrontNH_isParetoFront_odd` (no assumption),
  `solveFrontNH_isParetoFront_hub` and its variants (**Theorem 6.11**). `lake exe zeno-front
  --no-handover FILE` prints it; CI compares it with `zeno front --no-handover` (`test/front-nh.sh`).

**Guarantees for every instance (`Guarantees.lean`)**

* `Feasible.exists_pax_cross_landing`: under (H), the legs that carry a passenger land in a city `y`
  with `w y` at most the makespan (`exists_cross_landing` on the passenger's route).
  `Feasible.exists_cross_city_mul_cost_le` (**Theorem 5.21(a)**): for every number of planes, a
  feasible plan of `t ≥ 1` passengers costs at least `t · c x` for a city `x` with `w x` at most its
  makespan; the legs of different passengers are different legs (`sum_paxLegs_le`).
* `exists_plan_cross_one` (**Theorem 5.21(b)**, the plan): with `p = t ≥ 1`, a feasible plan of cost
  `t · c x` and makespan `w x` in which every plane flies `C_I → x → C_G` with one passenger.
* `exists_plan_replicate`: with `p · m = 2t − p`, `m` odd and `p ≥ 1`, the plan in which every plane
  crosses city `x` `m` times costs `(2t − p) · c x` and has makespan `m · w x` (from
  `exists_noHandover_plan`). `crossPoints`: the points `(t · c x, w x)`;
  `crossPoints_subset_achievable`, `achievable_dominated_crossPoints`,
  `minimal_achievable_iff_crossPoints_of_eq` (**Theorem 5.21(b)**): with `t = p ≥ 1` and (H), the
  front of all the feasible plans is the set of the minimal points of `crossPoints`.
* `workBound_of_dvd`: `workBound d d̄ (q · p) p = (2q − 1) · min_i (d i + d̄ i)` for `p ≥ 1`.
  `fastest_makespan_of_dvd` (**Theorem 5.22(a)**): under the hub triangles through either hub, with
  `x₀` a city of least `w`, the point `((2t − p) · c x₀, (2q − 1) · w x₀)` is that of a feasible plan
  of `t = q · p` passengers, and no feasible plan is faster.
* `Feasible.legRise_add_legFall_eq_of_makespan_le`: the case of equality of the work bound. In a
  feasible plan of `q · p` passengers and makespan at most `(2q − 1) · Φ`, every leg changes a
  potential `φ`, `Φ` by exactly its duration (`Network.IsPotential.legRise_add_legFall_eq`: if the
  rises and falls of a list of flights add up to its flight time, each leg is tight).
  `Feasible.wcross_eq_of_src_isHub`: under (T) with hub durations at least 1, every leg that leaves a
  hub then lands in a city with `w x = Φ`. `hubDepartures`, `Feasible.le_sum_hubDepartures`: at
  least `2t − p` legs leave a hub. `Feasible.fastest_cost_of_dvd`, `fastest_point_of_dvd`,
  `minimal_achievable_fastest_of_dvd` (**Theorem 5.22(b)**): the plan costs at least
  `(2t − p) · c₀`, and the fastest point is a minimal point of `achievable`.
* `workBoundPlus d d̄ t p = 2 ⌈t · Φ₀ / p⌉ − Φ₀`, `Φ₀ = min_i (d i + d̄ i)`.
  `Feasible.workBoundPlus_le_makespan` (**Proposition 3.9(a)**): under the hub triangles through
  either hub, every feasible plan has makespan at least `workBoundPlus` (from
  `Feasible.work_bound_div`). `workBound_le_workBoundPlus`, `workBoundPlus_le_workBound_succ`
  (**Proposition 3.9(b)**): for `p ≥ 1`, `workBound ≤ workBoundPlus ≤ workBound + 1`.

**Thread configurations (`Threads/`)**

* `ThreadConfig`, `ThreadConfig.Valid`, `ThreadConfig.IsTimetable`, `ThreadConfig.arrival`,
  `ThreadConfig.makespan`, `ThreadConfig.landings`, `threadPoints` (**Definition 5.23**): `r` return
  routes `C_G → y₁ → … → C_I` through distinct cities, the block of every plane (the flights of the
  routes that it flies, in order), a city for every connection; a timetable; the latest arrival; the
  makespan, least over the timetables and attained (`exists_isTimetable_of_makespan_eq`).
* `ThreadConfig.exists_plan`, `threadPoints_subset_achievable` (**Theorem 5.24(a)**): a valid
  configuration with a timetable is flown by a feasible plan with `p` planes and `p + r`
  passengers, its landings and the latest arrival as makespan, for every network. The passengers
  are the tracks of a partial injection on the ways of the planes (`ThreadConfig.Valid.next`).
* `Feasible.exists_threadConfig`, `achievable_dominated_threadPoints` (**Theorem 5.24(b)**): under
  `Network.ATri` and `Network.Positive` (at least 1 between two different locations), every
  feasible plan gives a valid configuration with a timetable, no later, with landings among the
  plan's. The proof is on legs: `Feasible.dropLoops` (no leg from a location to itself),
  `Feasible.exists_threadSys` (the threads of a plan, a `ThreadSys` on its legs),
  `ThreadSys.OK.shortcut`, `ThreadSys.OK.loop`, `ThreadSys.OK.delay` (three moves),
  `ThreadSys.OK.exists_normal`, `ThreadSys.OK.flown_spec` (the normal form),
  `Network.ATri.hop_add_le_endTime` (a way is a shortest route) and
  `ThreadSys.OK.exists_threadConfig` (the configuration).
* `ThreadSys.Base`, `ThreadSys.OK` are stated for a flight graph (`FlightGraph`), so the three
  moves and the normal form hold on every flight graph; a network is the case `N.toGraph`
  (`ThreadSys.OK.flies_network`). `FlightGraph.Positive`, `FlightGraph.ZeroAcyclic`,
  `exists_chain_idx_of_route` (the chain of a passenger for any flights),
  `GFeasible.dropLoops`, `GFeasible.exists_threadSys`: the threads of a plan of a flight graph,
  directed or not, with or without flights between the hubs (`doc/theory/general-graphs.md`,
  §10).
* `GThreadConfig`, `GThreadConfig.Valid`, `GThreadConfig.IsTimetable`, `GThreadConfig.arrival`,
  `GThreadConfig.makespan`, `GThreadConfig.landings`, `gThreadPoints` (**Definition 5.34**,
  `Threads/GraphConfig.lean`): thread configurations on a flight graph. A way of a plane is a
  simple path of the graph (`FlightGraph.IsWay`), given by the list of its landings; a route may
  be the single flight `C_G → C_I`.
* `GThreadConfig.exists_plan`, `gThreadPoints_subset_gAchievable` (**Theorem 5.35**,
  `Threads/GraphPlan.lean`, `Threads/GraphPax.lean`): a valid configuration on a flight graph
  with a timetable is flown by a feasible plan of the graph (`GFeasible`) with its landings and
  the latest arrival of the timetable as makespan; nothing is assumed on the graph. The planes
  fly `GThreadConfig.plan` (`pathLegs` for a way), and the passengers are the tracks of
  `GThreadConfig.Valid.next`.
* `GFeasible.exists_gThreadConfig`, `gAchievable_dominated_gThreadPoints` (**Theorem 5.36**,
  `Threads/GraphExtract.lean`, `Threads/GraphFront.lean`): on a flight graph whose flights of
  duration 0 between different locations form no closed walk (`FlightGraph.ZeroAcyclic`; in
  particular under `FlightGraph.Positive`), every feasible plan with `p` planes and `p + r`
  passengers gives a valid configuration on the graph with a timetable, no later, with landings
  among the plan's. The proof is that of Theorem 5.24(b) up to the normal form
  (`GFeasible.exists_threadSys`, `ThreadSys.OK.exists_normal`, `ThreadSys.OK.flown_spec`); then
  `exists_isWay_of_isRoute` (a route of flights contains a simple path with the same ends, no
  later, landing among its landings) replaces the triangle inequality, and
  `ThreadSys.OK.exists_gThreadConfig` reads the configuration.
* `minimal_gAchievable_iff_gThreadPoints`, `isParetoFront_gAchievable_iff_gThreadPoints`,
  `gAchievable_le_iff_gThreadPoints`, `minimal_gAchievable_iff_gThreadMakespanPoints`,
  `minimal_achievable_iff_gThreadPoints`, `isParetoFront_achievable_iff_gThreadPoints`
  (**Corollary 5.37**): the front of a flight graph is that of its thread configurations; for a
  network, without triangle inequality, with the family whose ways are simple paths of the
  complete network (this is not Theorem 5.24 without (AΔ)).
* `GThreadConfig.exists_threadConfig`, `Feasible.exists_threadConfig_of_gThreadConfig`
  (**Corollary 5.38**, `Threads/GraphClique.lean`): under `Network.WayShortest` a configuration
  on the flight graph of a network gives a `ThreadConfig` with direct ways, no later, landing
  among its landings; Theorem 5.24(b) follows from Theorem 5.36.
* `GraphThreads.Path.mem_gThreadPoints`, `GraphThreads.Path.minimal_gAchievable_iff`,
  `GraphThreads.Path.exists_gThreadConfig`, `GraphThreads.HubFlight.mem_gThreadPoints`,
  `GraphThreads.HubFlight.minimal_gAchievable_iff` (**Example 5.39**,
  `Examples/GraphThreads.lean`): the path of Example 5.9 and a graph with a flight between the
  hubs, decided by the kernel.
* `BlockSys`, `BlockSys.IsTimetable`, `BlockSys.makespan`, `BlockSys.Covered`, `BlockSys.arcs`,
  `BlockSys.makespanLP`, `ThreadConfig.sys`, `GThreadConfig.sys`, `GThreadConfig.arcs`,
  `GThreadConfig.makespanLP` (**Definition 5.40**, `Threads/BlockSystem.lean`,
  `Threads/GraphPrecedence.lean`): a block system keeps what the timetables of a configuration
  read (the lengths of the routes, the blocks, the origins, destinations and durations of the
  flights, and the duration of every way), with its precedence graph. The system of a
  `ThreadConfig` has the way durations `h` (`ThreadConfig.arcs_sys`: its graph is
  `ThreadConfig.arcs`), that of a `GThreadConfig` the flight times of its ways.
* `BlockSys.feasible_pot_iff`, `BlockSys.Covered.exists_isTimetable_iff_noPosCycle`,
  `BlockSys.Covered.makespan_eq_makespanLP`, `BlockSys.Covered.isGreatest_weight_of_makespan_eq`,
  and the same four for `GThreadConfig` and `GThreadConfig.Valid` (**Theorem 5.41**): the
  timetables are the solutions of the precedence graph, a covered system has one iff no closed
  walk is positive, and its makespan is the computable `makespanLP`, the largest weight of a walk
  from the source to the sink. The theorems of `Threads/Precedence.lean` (Theorem 5.27) are read
  from these; `Threads/LongestPath.lean` is unchanged.
* `mem_simplePaths`, `GThreadConfig.enum`, `GThreadConfig.valid_of_mem_enum`,
  `GThreadConfig.Valid.exists_mem_enum`, `gThreadPoints_eq_enum`, `gThreadFront`,
  `isParetoFront_gThreadPoints_gThreadFront`, `isParetoFront_gAchievable_gThreadFront`,
  `isParetoFront_achievable_gThreadFront` (**Theorem 5.42**, `Threads/GraphFinite.lean`):
  `simplePaths U a b` lists exactly the simple paths of the graph from `a` to `b`; the
  computable list of the configurations on a flight graph (the return routes of the graph, every
  order of their flights, every cut into blocks, a simple path for every way) contains every
  valid configuration up to the ways that no plane flies (`GThreadConfig.Agree`); `gThreadFront`
  is the Pareto front of the thread configurations on every flight graph, and of the feasible
  plans with `p` planes and `p + r` passengers under `FlightGraph.ZeroAcyclic`, in particular
  for a network without triangle inequality.
* `GraphThreads.Path.isParetoFront_one`, `GraphThreads.Path.isParetoFront_two`,
  `GraphThreads.Path.isParetoFront_three`, `GraphThreads.HubFlight.isParetoFront_one`,
  `GraphThreads.HubFlight.isParetoFront_two`, `GraphThreads.OneWay.isParetoFront_one`,
  `GraphThreads.OneWay.isParetoFront_two` (**Example 5.43**, `Examples/GraphFronts.lean`): the
  whole fronts of the path of Example 5.9 (`[(8, 8)]` for two planes and three passengers), of
  the graph with a flight between the hubs and of a directed graph, for one route, evaluated by
  the kernel. With two routes the table of `LongestPath.dist`, a function evaluated again at
  every use, is slow: the compiled code needs about five minutes for the path with one plane
  (`#eval`, not a theorem), and the kernel was not asked.
* `ThreadConfig.numRoutes`, `ThreadConfig.length_routeLists`, `length_splits`,
  `ThreadConfig.numConfigs`, `ThreadConfig.length_enum`, `ThreadConfig.length_enum_le`,
  `length_threadFront_le` (**Theorem 5.44**, `Threads/Count.lean`): there are
  `ρ_n = ∑_{k=1}^{n} n!/(n-k)!` return routes; a list of length `L` is cut into `p + 1` blocks in
  `C(L + p, p)` ways; `ThreadConfig.enum n p r` has `numConfigs n p r` configurations, a sum over
  the lists of routes that is computed without the list; for `p + 1` planes it has at most
  `ρ_n ^ r · F! · C(F + p, p) · n ^ (F + p + 1)` of them, `F = r (n + 1)`; `threadFront` has at
  most as many points.
* `GThreadConfig.isWay_of_mem_routeLists`, `GThreadConfig.length_routeLists_le_maxWays`,
  `GThreadConfig.length_enum_le`, `GThreadConfig.length_enum_le_maxWays`, `length_gThreadFront_le`
  (**Theorem 5.45**): on a flight graph a return route is a simple path from `C_G` to `C_I`, and
  with `σ` return routes and at most `ω = GThreadConfig.maxWays U` simple paths between two
  locations the list has at most `σ ^ r · F! · C(F + p, p) · ω ^ (F + p + 1)` configurations
  for `p + 1` planes, where `σ ≤ ω`.
* `ThreadCounts.length_enum_211`, `ThreadCounts.length_enum_221`, `ThreadCounts.length_enum_212`,
  `ThreadCounts.length_enum_311`, `ThreadCounts.Path.bound_eq` (**Example 5.46**,
  `Examples/ThreadCounts.lean`): `224`, `1728`, `433152` and `38070` configurations, decided by
  the kernel from the sum; on the path of Example 5.9 the bound is attained.
* `minimal_achievable_iff_threadPoints`, `isParetoFront_achievable_iff_threadPoints`,
  `minimal_achievable_iff_threadMakespanPoints`, `achievable_le_iff_threadPoints`
  (**Corollary 5.25**): the front is that of the thread configurations.
* `Shuttle.exists_threadConfig`, `Shuttle.minimal_threadPoints`, `Shuttle.threadConfig_makespan`
  (`Threads/NonVacuity.lean`): on Example 5.10, whose two cities are crossed and whose plan flies a
  central flight, the theorem gives a configuration, `(15, 8)` is a minimal point of the thread
  configurations, and the configuration of the plan has makespan `8`.
  `ThreadExamples.TwoThreads.mem_achievable`: Example 2.2 of the working paper, two routes.
* `LongestPath.Feasible`, `LongestPath.IsWalk`, `LongestPath.NoPosCycle`, `LongestPath.dist`,
  `LongestPath.Closed` (`Threads/LongestPath.lean`, which uses nothing of the library): difference
  constraints `x u + w ≤ x v` given by a list of arcs, and the Bellman–Ford table.
  `LongestPath.Feasible.noPosCycle`, `LongestPath.closed_dist_of_noPosCycle`,
  `LongestPath.Closed.feasible`, `LongestPath.feasible_iff_noPosCycle`,
  `LongestPath.feasible_iff_closed`, `LongestPath.dist_eq_coe_iff_isGreatest`: a solution exists
  iff no closed walk has a positive weight, iff the table after `|A|` rounds is closed (decidable),
  and the table is then the largest weight of a walk from the origin.
* `ThreadConfig.arcs`, `ThreadConfig.makespanLP` (**Definition 5.26**) and
  `ThreadConfig.feasible_pot_iff`, `ThreadConfig.Valid.exists_isTimetable_iff_noPosCycle`,
  `ThreadConfig.Valid.makespan_eq_makespanLP`,
  `ThreadConfig.Valid.isGreatest_weight_of_makespan_eq` (**Theorem 5.27**,
  `Threads/Precedence.lean`): the timetables are the solutions of the precedence graph, a valid
  configuration has one iff no closed walk is positive, and its makespan is the computable
  `makespanLP`, the largest weight of a walk from the source to the sink.
* `ThreadConfig.enum`, `ThreadConfig.valid_of_mem_enum`, `ThreadConfig.Valid.exists_mem_enum`,
  `threadPoints_eq_enum`, `threadFront`, `isParetoFront_threadPoints_threadFront`,
  `isParetoFront_achievable_threadFront` (**Theorem 5.28**, `Threads/Finite.lean`): a computable
  list that contains every valid configuration up to the cities that no way uses
  (`ThreadConfig.Agree`), and the computable list `threadFront`, which is the Pareto front of the
  thread configurations for every network, and of the feasible plans under the hypotheses of
  Theorem 5.24(b).
* `ThreadExamples.Shuttle.config_makespan`, `ThreadExamples.TwoThreads.config_makespan`,
  `ThreadExamples.Shuttle.threadFront_one`, `ThreadExamples.Shuttle.isParetoFront_one`
  (**Example 5.29**, `Threads/FiniteExamples.lean`): the kernel computes the makespans `8` and `22`
  of the two example configurations and, on Example 5.10 with one plane and two passengers, the
  front `[(3, 12)]` from the `224` listed configurations. With two planes the list has `1728`
  configurations; the kernel evaluates the front `[(4, 10), (15, 8)]` in about 95 s with 21 GB of
  memory, which is not in the library.
* `Network.ZeroAcyclic`, `Feasible.exists_threadConfig_of_zeroAcyclic`,
  `minimal_achievable_iff_threadPoints_of_zeroAcyclic`,
  `isParetoFront_achievable_iff_threadPoints_of_zeroAcyclic`,
  `isParetoFront_achievable_threadFront_of_zeroAcyclic` (**Theorem 5.30**): Theorem 5.24(b),
  Corollary 5.25 and Theorem 5.28(c) with `Network.Positive` weakened to "the flights of duration
  `0` between different locations form no closed walk" (a rank of the locations increases along
  them). The thread systems carry the rank (`ThreadSys.Base.pos`), and the key
  `arr · (B + 1) + rank of the destination` increases along the next leg
  (`ThreadSys.OK.exists_key`). The statements with `Network.Positive` are corollaries
  (`Network.Positive.zeroAcyclic`). Closed walks of flights of duration `0` (for example `d x = 0`)
  are not covered. `ThreadExamples.ZeroFlight.isParetoFront_one` (**Example 5.31**,
  `Threads/ZeroDuration.lean`): an instance with a flight of duration `0`, its front by the kernel.
* `Network.WayShortest`, `Feasible.exists_threadConfig_of_wayShortest`,
  `minimal_achievable_iff_threadPoints_of_wayShortest`,
  `isParetoFront_achievable_iff_threadPoints_of_wayShortest`,
  `isParetoFront_achievable_threadFront_of_wayShortest` (**Theorem 5.32**): the same results under
  what the proof uses of (AΔ), "every route from `a ≠ C_G` to `b ≠ C_I` lasts at least the way of
  a configuration". `Network.ATri.wayShortest`; `Network.WayShortest.le_add`,
  `Network.WayShortest.hub_half` (the triangles it implies); `Network.WayShortest.aTri_of_symm`
  (with a symmetric central table it is (AΔ)); `Network.wayShortest_of_potential` (a certificate).
  `ThreadExamples.AsymWays.net_wayShortest`, `net_not_aTri`, `net_not_aTriHub2`,
  `isParetoFront_achievable` (**Example 5.33**, `Threads/WayShortest.lean`): a network with a
  central table that is not symmetric where it holds and (AΔ) and (T) fail. Under (T) alone
  Theorem 5.24(b) is not proved; no counterexample is known.
* Not formalised: the flow lemmas of the working paper as written, and its counts. The plan of
  the formalisation is `doc/theory/thread-configurations-lean.md`.

**Forest bound (`AdmissibleBound.lean`)**

* `groupOption_le_cost`: a group with witness set `H` costs at least
  `c(H) + G[m − |H|][T − δ(H)]`.
* `sigmaDP_le_totalCost`: the σ-DP over planes, with state the odd-degree city set `σ`, is at
  most the cost of every admissible grouping whose witness lies in `R`.
* `domRep_le`: cities are merged into non-dominated representatives (no slower, no more
  expensive). This keeps the bound valid and makes the city set small: at most 4 cities on the
  samples.
* `Admissible.map_dominated` (**Proposition 6.5**): relabelling an admissible grouping by any map
  to no slower and no more expensive cities keeps it admissible, with the same group sizes, no
  larger cost and no larger load on any plane.
* `mem_smallSubsetList`: the σ-DP's states are the subsets of the non-dominated cities of size
  `≤ min(p − 1, t − p)`. Claim B′ (`Admissible.exists_card_touched_le`) gives every admissible
  grouping a witness whose odd-degree sets all stay in that family.
* `sigmaLayer_getD`, `sigmaValue_eq`: the memoised σ-DP agrees with `sigmaDP`.
* `sigmaBoundAt_le_totalCost`: the σ-DP bound is at most the cost of every admissible partition
  into `p` groups of total size `s` with loads `≤ T`.

**Link forests (`LinkForest.lean`)**

* `Admissible.exists_linkForest` (**Lemma 2.6, "only if"**): the groups of an admissible
  grouping are, as a multiset, the groups of a list of rooted link trees in which every plane
  keeps an odd number of free landings. The proof removes a leaf and recurses on the planes:
  * a plane with an empty witness set is an isolated vertex;
  * otherwise a witness with the fewest edges has a plane with exactly one city
    (`IsParityWitness.exists_card_eq_one_of_minimal`, from the rank bound of
    `MinimalWitness.lean`);
  * that plane is hung back by a link (`attachForest`).

**Tree DP (`TreeBound.lean`)**

* `buildLayers_getD`: a table built layer by layer, each layer read from the earlier ones,
  unfolds to its defining formula.
* `TreeData.chM_le`, `subM_le`, `rootM_le`, `forM_le`: one step of each table `Ch`, `Sub`,
  `Root`, `For` (§6).
* `LKids.chM_le`, `LTree.subM_le`, `LTree.rootM_le`, `forM_le_forest`: by induction on the
  rooted link trees, child items, subtrees, trees and forests cost at least their table entry.
  The free landings of a plane, of odd size, cost at least the one-plane entry for the budget
  the links leave.
* `TreeData.value_le_totalCost`, `treeBoundAt_le_totalCost` (**Theorem 6.7, `For ≤ E`**): the
  tree DP is at most the cost of every admissible partition into `p` groups of total size `s`
  with loads `≤ T`. The converse (`For ≥ E`) is in `TreeExact.lean` (`treeBoundAt_eq_minCost`).
* `forestBoundAt_le_totalCost`: the bound the checker computes (tree DP or σ-DP, chosen by
  `useTreeDP`) is such a lower bound.

**Complexity (`Complexity.lean`)**

The hardness of 3-Partition (Garey–Johnson) and of Partition is cited, not formalised.

* `admissible_iff_odd_of_disjoint` (**Lemma 2.3, disjoint groups**): if no city lies in two
  groups, a partition is admissible iff every group has an odd number of landings.
* `minMakespan_le_iff`: `M(Y) ≤ 2T` iff some admissible partition of `Y` has all loads `≤ T`,
  when `Y` has an admissible partition.
* `threePartition_iff` (**Theorem 7.1**): for `a_1, …, a_{3m}`, `B` with `Σ a_i = mB` and
  `B/4 < a_i < B/2`, the instance with durations `a_i` and `p = m` planes has `M(X) ≤ 2B`, for
  `X` every city once, iff the `a_i` split into `m` triples of sum `B`.
* `partition_iff` (**Proposition 7.2**, the reduction from Partition): for `a_1, …, a_m` with sum `2B`, `r ≥ m`
  odd and `K = B + 1`, the instance with `2r` cities of durations `a_i + K` (`i ≤ m`) and `K`
  (`partitionDur`, all positive) and `p = 2` has `M(X) ≤ 2(B + rK)` iff some sub-multiset of
  the `a_i` sums to `B`.
* `treeBoundSteps_value`, `treeBoundSteps_eq_minCost`, `treeBoundSteps_le` (**Theorem 7.3 (a)**):
  the link-forest DP with a step counter (`treeBoundSteps`: the functions of `TreeBound.lean` with
  counted loops) returns `treeBoundAt`, so `E(T)` for `T ≤ Tmax`, in at most
  `P(n, t, p, T) = 30 (n + 1)² (p + 1)² (t + 1)² (T + 1)` steps (`stepBound`). A step is an
  iteration of a minimum loop or a table cell; the cost model is in the module docstring.
* `scanSteps_fst`, `scanSteps_le`, `scanSteps_isParetoFront` (**Theorem 7.3 (b)**): the one-plane
  table and the DP at every level `0, …, Tmax = (2t − p) · d_max` give `solveFront` (the Pareto
  front under (S) and (A1)) in at most `(Tmax + 1) · P(n, t, p, Tmax)` steps.

**Checker (`Simulate.lean`, `Front.lean`, `Checker.lean`, `Examples.lean`)**

* `planOK_feasible`: a plan accepted by the simulation is feasible, for every `dc`.
* `follow_sound`: the greedy passenger walk, when it uses all the passenger's legs, orders them
  into a route.
* `Feasible.minOf_le_makespan` (**obligation 2**): under (S), every feasible plan has makespan
  `≥ 2 · d_min · ⌈s/p⌉`.
* `Feasible.minOf_le_cost` (**obligation 4**): under (S), every feasible plan costs
  `≥ s · c_min`.
* `Cert.gapBound_le` (**obligation 3**, `relaxed`): a feasible plan with makespan below `M`
  costs at least the relaxed bound at the gap level of `M`, for every `dc`.
* `Cert.forestGapBound_le_hub` (**obligation 3**, `forest`): under `ATriHub`, a feasible plan
  with makespan below `M` costs at least the forest bound at the gap level of `M`. The proof
  chains Theorem 4.4 and `forestBoundAt_le_totalCost` (`Cert.forestGapBound_le` under (A1),
  `Cert.forestGapBound_le_ATri` under (AΔ)).
* `exists_le_of_gapsOK`: the domination argument along the front.
* `Cert.check_sound_hub` (**soundness**): `C.check = true` implies
  `IsParetoFront (achievable (C.network dc) C.c C.t C.p) C.front`. That is, every point is
  achieved by a feasible plan, every feasible plan is weakly dominated by a point, and the points
  are pairwise incomparable. It holds for every `dc` satisfying `ATriHub`, or for every `dc` if
  all gaps are `relaxed`.
* `Cert.check_sound` (for every `dc` satisfying (A1), or every `dc` if all gaps are `relaxed`),
  `Cert.check_sound_A1`, `Cert.check_sound_ATri` (under (AΔ)), `Cert.check_sound_relaxed`: its
  cases.
* `IsParetoFront.mem_iff_minimal`, `Cert.check_sound_minimal`, `Cert.check_sound_minimal_ATri`:
  equivalently, a pair is listed iff it is a minimal achievable (cost, makespan) pair.

**Non-symmetric instances (`PlanBounds.lean`, `NonSymmetric.lean`, `RoleBound.lean`,
`LagrangianBound.lean`, `CheckerV2.lean`)**

* `Feasible.exists_relaxation_emin` (**Lemma R, any durations**): a segment starts and ends with
  hub flights, so its kept landing weighs `2 min(d, d̄)`. No assumption.
* `Feasible.split`: under (A1-NS), splitting every central flight `a → b` into `a → h → b`
  (`h` the hub of the shorter detour) keeps a plan feasible, with the same cost, no larger
  makespan and no central flight.
* `Feasible.exists_roleConfig_of_domination` (**Corollary 5.4**, `NSFront.lean`): under (A1-NS),
  every feasible plan gives a role configuration on the `p` planes with passenger count `t`,
  landings among the central landings of the plan (so cost at most the plan's, for every cost
  function) and every role load at most its makespan. It is a corollary of Theorem 5.3: every role
  load is at most the closed form `M_tmpl` (`Sched.load_le_tmpl`).
* `rolesBoundAt_le_totalCost`: the role relaxation is a lower bound on such configurations. It
  takes the larger of two bounds. Per plane: an odd number of crossings, other landings at
  `2 min(d, d̄)`. All planes: the role loads add up to the crossing weight of all landings, by the
  balance (`sum_roleLoad_eq_load_fill`).
* `LagData.value_le_totalCost`: for every integer multiplier, the decoupled per-plane bound
  (drop-off `c + μ`, pick-up `c − μ`) is a lower bound on every balanced configuration.
* `domRep3`, `RoleConfig.map`: configurations are mapped to representatives no slower to either
  hub and no more expensive. These are cities the C++ reduction keeps, and the level scale is
  their gcd, as in the C++ checker.
* `Cert2.check_sound` (**soundness, format v2**, Theorem 8.7): if `Cert2.check` accepts a
  certificate that does not list `T+AL`, the listed points are exactly the Pareto front of every
  feasible plan. This holds for every table of central flights satisfying (A1-NS) when the
  certificate lists `A1-NS` and the hub triangles (T) when it lists `T`, and for every table if
  it lists neither (`Cert2.check_sound_of_not_A1NS`), with or without a city of `d = d̄ = 0`.
  `Cert2.check_sound_A1NS`: for every table satisfying (A1-NS), whatever the certificate lists.
* `Cert2.check_sound_of_workBounded`: the same conclusion for every table under which every
  feasible plan is dominated by a scheduled configuration (`SchedDominated`) when the certificate
  lists `A1-NS` or `T+AL`, under which the work bound holds (`WorkBounded`) when its
  `fastest` kind is `work` and it lists `T` or `T+AL` (`Cert2.triAssumed`), and on which the price
  bound of the least table holds (`Network.PriceBounded`) when it uses `price` (`Cert2.usesPrice`)
  and lists `T` or `T+AL`. The `roles`,
  `lagrangian`, `balanced` and `search` bounds (`Cert2.rolesWith_le`, `Cert2.lagWith_le`,
  `Cert2.balWith_le`, `Cert2.searchWith_le`) are stated once, under `SchedDominated`; the
  theorems above and below are instances. `Cert2.check_sound_of_schedDominated`: the same with
  (T) in place of the work bound when the certificate lists `T`.
* `Cert2.check_sound_work` (**the work bound in certificates**, Theorem 8.9): if `Cert2.check`
  accepts a certificate that lists neither `A1-NS` nor `T+AL`, the listed points are exactly the
  Pareto front of every feasible plan for every table satisfying the hub triangles through `C_I`
  or through `C_G`, and (T) if the certificate uses `price` (`Cert2.check_sound_work_hub2`: in
  particular (T)). The only bounds of such a certificate that read the table are `fastest work`,
  whose first makespan is `workBound d d̄ t p`, with `T` or `T+AL` listed (`Cert2.work_of_check`),
  and `price`.
* `Cert2.check_sound_price` (**the price bound in certificates**, Theorem 8.10, `CheckerAligned.lean`):
  if `Cert2.check` accepts a certificate, the listed points are exactly the Pareto front of every
  feasible plan for every table satisfying (T), and (A1-NS) if `A1-NS` is listed. A `price` gap
  needs `T` or `T+AL` (`Cert2.price_of_check`), and so does `fastest price` with a first makespan
  other than 0, whose level is then `M_1 − 1` (`Cert2.fastest_price_of_check`); its bound is a lower
  bound on every `Network.PriceBounded` table (`Cert2.priceWith_le`).
* `CentralCert.check_sound_listed` (**soundness on certificates that list central flights**,
  Theorem 8.12, `CheckerCentral.lean`): if `CentralCert.check` accepts a certificate with a block
  `central`, its points are the Pareto front of the feasible plans for every central table that
  agrees with the listed entries (`CentralAgrees`: `dc i j = dc j i = δ` for each) and satisfies
  the listed assumptions. The plans may fly between central cities: `planOKC_feasible` proves an
  accepted plan feasible for every table that agrees with the entries. The bounds are those of
  `Cert2.check`, through `Cert2.sound_of_obligations`, the obligations of the checker with the
  plans' feasibility as a hypothesis. `CentralCert.exists_table`: under `T` or `T+AL` some table
  agrees with the entries and satisfies (T), since the checker rejects an entry below what a
  listed assumption allows.
* `CentralCert.checkPrice_sound_listed` (**the price bound on listed central flights**, Theorem
  8.13, `CheckerCentralPrice.lean`): if `CentralCert.checkPrice` accepts a certificate with a block
  `central`, its points are the Pareto front of the feasible plans for every central table that
  agrees with the listed entries and satisfies the listed assumptions: the statement of
  `CentralCert.check_sound_listed`. `checkPrice` is `CentralCert.check` with one more kind of
  bound, `price-central` (`Kind2.priceCentral`), the price bound of Proposition 3.8 computed and
  checked on `CentralCert.priceNet`: the hub durations of the certificate and its table
  (`CentralCert.table`), the listed duration for a listed pair of cities and the least duration
  that (T) allows for the others. `Network.PriceBoundedBy N' N t p` says that walk and route
  bounds of `N'` bound the plans of `N` (`Network.PriceBounded N` is the case `N' = N.triLower`);
  it holds when `N'` has the hub durations of `N` and a central table that is nowhere longer
  (`Network.PriceBoundedBy.of_dc_le`, Proposition 3.8(b)), and a table that agrees with the entries
  and satisfies (T) is nowhere below the certificate's table (`CentralCert.table_le_of_agrees`).
  A `price-central` gap needs `T` or `T+AL` (`CentralCert.priceCentral_of_checkPrice`), and so does
  `fastest price-central` with a first makespan other than 0
  (`CentralCert.fastest_priceCentral_of_checkPrice`). `Cert2.check` and `CentralCert.check` give
  the kind no bound, and their theorems are unchanged in statement:
  `Cert2.sound_of_obligations` is now proved from `Cert2.bound_le` (every bound of the checker is
  a lower bound), `Cert2.le_makespan_of_fastestOK` (obligation 2) and `Cert2.front_of_bounds` (the
  obligations imply the front, for any family of gap bounds), which `checkPrice` shares.
  `CentralCert.checkPrice_eq_check`: on a certificate that does not use the kind, `checkPrice` is
  `check`. `CentralCert.exists_table_of_checkPrice`: under `T` or `T+AL` the certificate's table
  agrees with the entries and satisfies (T).
* `CentralCert.checkSplit_sound_listed` (**case splits on the landings**, Theorem 8.15,
  `CheckerSplit.lean`): if `CentralCert.checkSplit` accepts a certificate, its points are the
  Pareto front of the feasible plans for every central table that agrees with the listed entries
  and satisfies the listed assumptions; a certificate without a block `central` is a
  `CentralCert` with no entry, and the statement is then for every table under the assumptions
  (`CentralCert.checkSplit_sound_tri` under (T)). `checkSplit` is `CentralCert.checkPrice` with
  one more kind of bound for the gaps, `split` (`Kind2.split`): a tree of case splits
  (`SplitTree`) on the numbers of landings of a plan in the cities (`landCount`). A branch names
  a city and a number `k`, and restricts the box of its two subtrees (`LandBox.atMost`,
  `LandBox.atLeast`); a leaf is a price bound with charges on the landings, computed by the
  dynamic programs of `PriceCheck.lean` on the charged weights (`landWeight`) and checked by
  `walkBoundOK` and `routeBoundOK` (`leafBound`). `Feasible.price_bound_landings` (Proposition
  8.14(a), `LandingBound.lean`) is the inequality `p · v + t · ρ C_G ≤ q · cost + ∑ x, ch x ·
  landCount x P` for every feasible plan of makespan at most the level, with no restriction in
  the network or in the walks; `Feasible.price_bound_landings_of_mem` bounds the last term for
  the plans of a box. `treeBound_le`: the bound of a tree in a box is at most the cost of every
  feasible plan of makespan at most the level whose landings are in the box, by induction on the
  tree: a plan has at most `k` landings in the city of a branch, or at least `k + 1`, so the
  cover needs no test. A `split` gap needs `T` or `T+AL` (`CentralCert.split_of_checkSplit`);
  under `T+AL` the bound is used with (T), which the token states, never through schedulable
  domination alone, whose template plans do not keep the landings of a plan.
  `CentralCert.checkSplit_eq_checkPrice`: on a certificate that does not use the kind,
  `checkSplit` is `checkPrice`.
* `gTreeBoundF_le` (**case splits on the flights**, Theorem 8.20, `CheckerSplit.lean`): a tree may
  also branch on the number of flights from one location to another (`SplitTree.fbranch`,
  `flightCount`) and close a case by a leaf with charges on the flights (`SplitTree.fleaf`,
  `gLeafBoundF`). `GFeasible.price_bound_flights` (Proposition 8.19, `LandingBound.lean`) is the
  inequality with one more term, `∑ (a, b, κ), κ · flightCount a b P`;
  `GFeasible.price_bound_landings` is its case without charged flights. The bound of a tree is
  taken in a box on the landings and a box on the flights (`gTreeBoundF`); `gTreeBound` is the
  bound in the box on the flights of all plans, with the equations of before on the leaves and the
  branches on the cities (`gTreeBound_leaf`, `gTreeBound_branch`), so `treeBound_le`,
  `CentralCert.checkSplit_sound_listed` and `GraphCert.check_sound` cover the new trees with
  unchanged statements, and old trees have the same bounds. The file readers do not read the two
  new kinds of node yet.
* `Cert2.checkOdd_sound` (**soundness on one-plane certificates**, Theorem 8.11,
  `CheckerOnePlane.lean`): a one-plane certificate has the kind `odd` for its fastest point and
  every gap, and lists `H`. `Cert2.checkOdd` tests that there is one plane
  (`Cert2.one_of_checkOdd`, `Cert2.checkOdd_eq_false_of_two_planes`) and that `H` is listed, checks
  the plans and the last cost as `Cert2.check` does, and reads the bound below a point of makespan
  `M` in the one-plane table for the weights `(d + d̄)/g` at level `⌊(M − 1)/g⌋`
  (`Cert2.oddBound`). If it accepts, the listed points are exactly the Pareto front of every
  feasible plan for every table satisfying the hub triangles through `C_I` (H), whatever `d̄`,
  aligned or crossed: with one plane no passenger changes plane, and the converse of Theorem 5.17
  gives an odd multiset of the plan's landings (`Feasible.exists_oddPartition_hub`, Corollary
  5.18). Also for every table satisfying (T) or (AΔ) (`Cert2.checkOdd_sound_hub2`,
  `Cert2.checkOdd_sound_ATri`), and for every table satisfying (A1-NS)
  (`Cert2.checkOdd_sound_A1NS`). `Cert2.check` gives the kind `odd` no bound, so its soundness
  theorems are unchanged; `zeno-check` runs `Cert2.checkOdd` on a certificate that uses `odd`.
* `Cert2.check_sound_aligned` (**soundness on aligned certificates**, Theorem 8.8,
  `CheckerAligned.lean`): if `Cert2.check` accepts a certificate that lists `T+AL`, the listed
  points are exactly the Pareto front of every feasible plan, for every table of central flights
  satisfying the hub triangles (T) (`Network.ATriHub2`), in particular (AΔ)
  (`Cert2.check_sound_aligned_ATri`). The table may violate (A1-NS). Alignment is not assumed:
  `Cert2.check` computes it from the durations (`Cert2.aligned`, `Cert2.aligned_iff`), and a
  certificate that lists `T+AL` with a crossed pair of cities is rejected
  (`Cert2.aligned_of_check`, `Cert2.check_eq_false_of_crossed`). `Cert2.check_sound_listed`: for
  any accepted certificate, the points are the front for every table that satisfies (A1-NS) if
  `A1-NS` is listed and (T) if `T+AL` or `T` is listed.

  The kinds it verifies:
  * gaps: `relaxed`, `roles`, `lagrangian`, `balanced`, `search` and `price`;
  * fastest point: `closed`, `relaxed`, `roles`, `balanced`, `search`, `work` and `price`, and any
    first point of makespan 0.

  It rejects `forest`.
* `schedulableDomination_all` (**Theorem 5.3**): under (A1-NS), with `p ≤ t`, every feasible
  plan gives a valid scheduled configuration with `2t − p` landings, closed form at most its
  makespan, and `S.landings ≤ planLandings P`: its drop-offs, pick-ups and crossings use every
  city at most as often as the plan lands there. So `S` is chosen before the cost function and
  costs at most the plan for every `c`. No event order and no hypothesis on zero durations is
  needed. The template of `S` has exactly the landings of `S` (`Sched.planLandings_tmplPlan`,
  `schedulableDomination_template`), and `schedulableDomination_family` (**Corollary 5.11**)
  states what the sub-multiset gives: every additive cost, quotas, max-type objectives.
  Step 1 splits central flights (`Feasible.split`) and finds every passenger's two flights
  (`exists_transfer_pw`). Step 2 works on visits by time (`exists_rewired`): it exchanges
  futures, cuts a backward hand-off on one plane into a loop of zero-time visits and splices such
  a loop back into a route. Steps 3–6 select links along the hand-offs (`exists_links`), bound
  the closed form and shrink, with the remaining loops attached to one plane (`withLoops`,
  `planesOK_withLoops`, `exists_sched_of`).
* `schedulableDomination_aligned` (**Theorem 5.12**, `AlignedDomination.lean`): the same
  conclusion under the hub triangles through both hubs (T) (`Network.ATriHub2`, which (AΔ)
  implies) for an *aligned* instance (`Network.Aligned`: no cities `x`, `y` with `d_x < d_y` and
  `d̄_y < d̄_x`), with `p ≤ t`. This was the aligned conjecture. The plan is not modified leg by
  leg: its legs are kept in a *leg system* (`LegSys`: the next leg of the plane and the next leg
  of the passenger as partial injections, `Feasible.exists_legSys`), brought to a normal form in
  which no stop both brings and takes a passenger (`LegSys.OK.exists_normal`). Under (T), a
  segment from a hub to a hub and a passenger's chain last at least the two hub flights of every
  city they land in (`hub_times`). The hub departures and arrivals are then paired again, by (R)
  or (F) on every full path of arrows, which alignment chooses (`LegSys.OK.mate`,
  `LegSys.OK.pair_flown`); the pairs are paid by distinct legs of the plan (`LegSys.OK.pay_inj`),
  every passenger has a crossing or a link (`LegSys.OK.exists_pax_pair`), and the pairs give the
  configuration (`PairSys.OK.exists_sched`). The corollaries of Theorem 5.3 are stated once under
  its conclusion, `SchedDominated` (`NSFront.lean`), so they hold for aligned instances too
  (**Corollary 5.13**): `schedulableDomination_template_aligned`,
  `Feasible.exists_roleConfig_aligned`, `minimal_achievable_iff_schedPoints_aligned`,
  `isParetoFront_achievable_iff_schedPoints_aligned`,
  `minimal_achievable_iff_configPoints_aligned`, `schedulableDomination_family_aligned`, and
  `minimal_achievable_congr_aligned`: the front of an aligned instance does not depend on its
  central table, among those that satisfy (T). Alignment cannot be dropped: the instance of
  Example 5.10 satisfies (AΔ), is not aligned (`Shuttle.net_not_aligned`), and its plan of
  makespan 8 is dominated by no scheduled configuration (`Shuttle.not_schedDominated`, `Examples/Shuttle.lean`). The
  checker accepts the assumption (T) for aligned durations: `Cert2.check_sound_aligned` above.
* `Cert2.searchWith_le` (**`search`**): Theorem 5.3, the configuration mapped to representatives
  (`Sched.map`, `Sched.mul_tmpl_map_le`), and the completeness of the search
  (`SearchData.closed_sound`): a closed search below `M` with cost bound `C'` rules out every
  feasible plan faster than `M` and cheaper than `C'` (`schedulableDomination_all`).
* `BalData.value_le_totalCost` (**`balanced`**): the program of `BalancedRoles` (a DP over the
  planes, on states made of the imbalance vector and the landings so far) is at most the cost of
  every balanced configuration with `s` landings and role loads `≤ T`. A drop-off and a pick-up
  at the same city of one plane count as two crossings. Every plane's imbalance and every
  prefix's then have norm at most `t − p` (`norm_delta_le`, `norm_prefix_le`), so the program's
  restriction to such options and states loses nothing.

**Rational and real times (`RationalPlans.lean`)**

Times lie in any ordered ring with a floor function `𝕂` (`QLeg 𝕂`, `QPlan 𝕂`), `ℚ` and `ℝ`
among them.

* `QFeasible.floor`: a feasible plan with departure and arrival times in `𝕂`, every time
  rounded down, is a feasible plan with integer times. Durations are integers, so
  `arr = dep + d` gives `⌊arr⌋ = ⌊dep⌋ + d`, and every `arrival ≤ next departure` survives.
* `planMakespan_floor_le`, `qPlanCost_eq`: the rounded plan has the same cost and no larger
  makespan. `Feasible.toRat`: an integer plan is a plan with times in `𝕂`, with the same cost
  and makespan.
* `Cert.check_sound_rat_hub` (and `Cert.check_sound_rat`, `Cert.check_sound_rat_ATri`): if
  `check` accepts, the listed points are exactly the Pareto front of the (cost, makespan) pairs
  of the feasible plans **with times in `𝕂`**, under the same hypotheses on `dc` as
  `check_sound_hub`.
* `Examples.lptCounterexample_front`: checked by the kernel alone (`decide +kernel`, about
  1.5 s). For every `dc`, the Pareto front of `d = (6, 10)`, `c = (40, 20)`, `t = 5`, `p = 2` is
  `(320, 48), (280, 56), (260, 60), (240, 64), (200, 72), (160, 80)`. This includes the point
  the papers' greedy misses.

## Conventions shared with the C++ side

* **Indices.** Cities are `Fin n`, planes `Fin p`, passengers `Fin t`, all numbered from `0`.
  The certificate format numbers them from `1`.
* **Durations and costs.** Durations and costs are natural numbers. `d i` is the *one-way*
  duration between a hub and city `i`.
* **Load and makespan.** The load of a group is `δ(Y) = Σ_{w ∈ Y} d w`. The makespan of the
  plan built from it is `2 δ`. Every `T` in the DP and the table is a **half-makespan** (a bound
  on `δ`), as in §6 of the note.
* **Grouping (partition).** A grouping is one multiset of city indices per plane. Order within a
  group is irrelevant; a group may repeat a city. Groups are not required to be non-empty:
  admissibility implies it (`Admissible.card_pos`). Nothing in the definition ties the grouping
  to `s`; the theorems that need `Σ_k |X_k| = s` take it as a hypothesis (`size X = I.s`).
* **Parity witness `h`.** One *set* of city indices per plane (no repeats), with:
  * `h k ⊆ supp X_k`;
  * `|h k| ≡ |X_k| + 1 (mod 2)`;
  * every city in an even number of the `h k`.

  It is the parity matrix of Definition 2.1, a `T`-join of the plane–city graph. It need not be a forest. A witness found by
  the σ-DP is fine as a certificate of admissibility, but Theorem 4.1's plan construction needs
  a forest. A certificate that wants the `min(p − 1, t − p)` bound on touched cities should send
  an inclusion-minimal witness (`card_touched_le_of_minimal_subset`).
* **Role configuration.** Three multisets per plane: drop-offs `D_k`, pick-ups `P_k` and
  crossings `Cr_k`, with `|Cr_k|` odd and `Σ_k D_k = Σ_k P_k` as multisets (per-city balance).
* **Infinity.** The tables use `WithTop ℕ`, with `⊤ = ∞`. `ℕ∞` is not used because its lattice
  instance is not computable. The C++ table must agree on `G[0][T] = 0` and
  `G[m + 1][T] = min_{i : d_i ≤ T} (c_i + G[m][T − d_i])`, the minimum over no city being `∞`.

### Certificate format v1

`Cert.check` mirrors `checkCertificate` in `src/zeno/certificate.cpp` and `checkPlan` in
`src/zeno/plan.cpp`:

* **Header.** It requires `1 ≤ n`, `1 ≤ p ≤ t`, `d = dbar` (checked, not trusted) and `S` among
  the assumptions.
* **Indices.** The format numbers cities `1..n` (location `0` is `C_I`, `n + 1` is `C_G`) and
  planes and passengers from `1`; passenger `0` means none. `Fin` counts from `0`, so the parser
  subtracts one.
* **Front.** There must be at least one point. Points are strictly increasing in makespan and
  strictly decreasing in cost, with one plan per point and one gap kind per gap.
* **Plans (obligation 1).** The checker simulates each plan:
  * legs must be hub–central flights of exact duration;
  * planes must chain from `C_I` at time `0` and end in `C_G`;
  * passengers are followed greedily, by earliest (departure, arrival) and the first leg on a
    tie, and every leg of a passenger must be used.

  The cost is the sum of `c` over central landings. The makespan is the maximum over planes of
  the last arrival.
* **Closed forms (obligations 2 and 4).** `M_1 = 2 · d_min · ⌈s/p⌉`, with
  `⌈s/p⌉ = (s + p − 1)/p`, and `C_r = s · c_min`.
* **Gaps (obligation 3).** The level below `M_{i+1}` is `⌊⌊(M_{i+1} − 1)/2⌋ / g⌋`, with `g`
  the gcd of `d` (or `1` if `g = 0`), and the durations are divided by `g`. The C++ checker also
  removes dominated cities before computing `L`, which does not change `L`; the Lean checker
  keeps every city. A `relaxed` gap passes iff `C_i ≤ L(level)`, with `L = ∞` when no grouping
  fits.
* **`forest` gaps.** These need `A1` among the assumptions. A gap passes iff `C_i ≤ E(level)`,
  where `E` is the least cost of an admissible partition. The C++ solver computes `E` with the
  link-forest DP. The Lean checker computes it with the σ-DP over the non-dominated cities.
  Both are exact, and they agree on every sample. The Lean side proves only the lower-bound
  direction, which is all soundness needs.

## Trust assumptions

* **Theorems.** Every theorem is checked by the Lean kernel and depends only on `propext`,
  `Classical.choice` and `Quot.sound`. The axiom audit enforces this. The examples use `decide`,
  which the kernel evaluates; `native_decide` is not used anywhere.
* **Statements.** The definitions are the trusted interface: a theorem is only as good as the
  match between them and the intended mathematics. For the checker these are `Feasible`,
  `planCost`, `planMakespan`, `achievable` and `IsParetoFront`. The docstrings tie each
  definition to the note and the format.
* **Plan semantics.** The certificate's plans have natural-number times, as in format v1.
  `Cert.check_sound` quantifies over every plan with integer times, and `Cert.check_sound_rat`
  over every plan with times in `ℚ`, `ℝ` or any other `FloorRing`; the fronts coincide. Durations are the instance's
  integers in both.
  * Plans may fly central–central legs of any duration `dc`, may wait anywhere and may hand
    passengers over anywhere.
  * Planes must end in `C_G` in `Cert.check_sound` (the format's semantics).
    `Cert.check_sound_anywhere` lets them end anywhere, with the last arrival as makespan (the
    reading of a PDDL problem without plane goals; nothing is proved about PDDL plans themselves),
    for every `dc` satisfying (A1) (bridge B3).
  * With `forest` gaps, the theorem assumes (A1) on `dc` (`dc i j ≥ d i + d j`, including
    `i = j`). Every PDDL file the generator emits satisfies it. `Cert.check_sound_ATri` assumes
    (AΔ) instead (`dur(a, b) ≤ dur(a, x) + dur(x, b)` for `a ≠ b`).
  * Version 2: with `roles`, `lagrangian`, `balanced` or `search` bounds, which need `A1-NS` or
    `T+AL` listed, `Cert2.check_sound` assumes (A1-NS) on `dc`
    (`dc i j ≥ min(d_i + d_j, d̄_i + d̄_j)`), and `Cert2.check_sound_aligned` the hub triangles
    (T) on `dc` (`d_j ≤ d_i + dc i j`, `d_i ≤ dc i j + d_j`, and the same with `d̄`, for all `i`,
    `j`), the durations being aligned, which is tested. With `fastest work`, which needs `T` or
    `T+AL` listed, the theorems assume (T) on `dc` (`Cert2.check_sound_work`: the triangles
    through one hub suffice); with `price`, which needs `T` or `T+AL` too, they assume (T)
    (`Cert2.check_sound_price`, or (A1-NS) by `Cert2.check_sound_A1NS`); nothing about the
    durations is tested for `T`. With none of the
    three tokens the soundness holds for every `dc`. Plans must end in `C_G` here: bridge B3 is done for format v1 only, and
    Theorem 5.12 does not cover planes that end anywhere.
* **Parser.** `parseAnyCert` and `ZenoCheck.lean` are **outside the verified statement**.
  `Cert.check_sound` and `Cert2.check_sound` are about the parsed values, so a parser bug could make the checker verify a
  different front than the file's. The parser only translates numbers and `1`-based indices; it
  mirrors `readCertificate` in `src/zeno/certificate.cpp`.
* **Compiled checker.** `lake exe zeno-check` runs `Cert.check` as compiled code. Its verdict
  therefore also trusts the Lean compiler and runtime, not only the kernel. Only the soundness
  theorem is kernel-checked. To avoid that trust, a certificate can be checked by the kernel
  with `decide +kernel`, as `Examples.lean` does. That is practical for small certificates only.

## TODO

Remaining items of the formalisation plan (proof review, §4). Theorem 4.1 (achievability) is not
needed for soundness: the plan of every listed point is checked by simulation.

**P1, combinatorial core (rest).**

- [x] SH in partition form (`Admissible.exists_shrink`); the role-configuration form is not
      needed.
- [x] AP (add a plane, Lemma 4.2; `Admissible.addPlane`, `Admissible.addPlanes`).
- [x] The σ-DP as a lower bound on `E(T)` (`sigmaBoundAt_le_totalCost`).
- [x] The σ-DP's state bound `|σ| ≤ min(p − 1, t − p)` from Claim B′ (`smallSubsetList`).
- [x] The σ-DP's other direction (`DP ≥ E`, so the DP is exact; `sigmaBoundAt_eq_minCost`).
- [x] `E(T)` as a definition and its monotonicity (`minCost`, `minCost_antitone`).
- [x] Pairs upper bound `U₂(T)` with `L ≤ E ≤ U₂` (`minCost_eq_of_bracket`).
- [ ] Bellman-potential soundness: potentials with `φ(src) ≤ 0` and `φ(v) ≤ φ(u) + w(u, v)` on
      every arc bound `E(T)` from below (sparse certificates).
- [ ] Executable admissibility check (union–find on the plane–city graph) proved equal to
      `Admissible`. This needs the component form of admissibility, which revision 3 of the
      note no longer states (Lemma 2.3 keeps disjoint groups only).

**P2, plan semantics and the relaxation.**

- [x] Route-based plans with `ℕ` times (`Plan.lean`), matching format v1, with arbitrary
      central flights.
- [x] Counting (Lemma 3.3) by leg counting (`Feasible.le_sum_hubArrivals`).
- [x] Segments and the endpoint bound under (S) (`PlaneFeasible.exists_segments`).
- [x] Lemma R (`Feasible.exists_relaxation`), and `L` as a DP proved a lower bound.
- [x] Primal checker (`planOK_feasible`) and the end-to-end checker, with a parser and
      `zeno-check`.
- [x] Rational times for the competitor plans (`Cert.check_sound_rat`).
- [ ] Completeness of the simulation: the greedy passenger walk finds a route whenever the
      C++ one does. Only soundness is proved.

**P3, Theorem 4.4 (the converse under (S) + the triangles through a hub).**

- [x] (AΔ), the segment bound `F(γ) ≥ 2 d_x` (`segment_bound`) and Lemma 4.3
      (`Admissible.exists_remove_two`).
- [x] Theorem 4.4: sharing components, links, re-pairing, Lemma 2.2, with `ℓ(X_k) ≤ F_k`
      (`Feasible.exists_admissible_hub`). Theorem 4.4 under (A1)
      (`Feasible.exists_admissible_A1_flightTime`) and Theorem 4.4 under (AΔ)
      (`Feasible.exists_admissible_ATri`) are corollaries; the first route to Theorem 4.4 (Step 1,
      cleaning, PAR) is removed.
- [x] Fronts: Theorem 4.5 (both variants), Proposition 6.3 and the solver, each stated once under
      the triangles through a hub (`minimal_achievable_iff_multisetPoints_hub`,
      `minimal_achievable_iff_anywhere_hub`, `minimal_achievable_iff_minCost_hub`,
      `solveFront_isParetoFront_hub`), with their (A1) and (AΔ) forms as corollaries.
- [x] Front theorem X3 for `forest` gaps: the checker is sound for every `dc` satisfying the
      triangles through a hub (`Cert.check_sound_hub`; `Cert.check_sound_A1`,
      `Cert.check_sound_ATri`).

**P4.**

- [x] Checker performance at suite scale: the 66 suite certificates in 4.9 s (478 s before).
- [x] Bridge B3: the variant in which planes end anywhere, with the last arrival as makespan
      (the reading of a PDDL problem without plane goals; no statement is about PDDL), has the same
      front under (S) + the triangles through a hub (`FeasibleAnywhere.exists_admissible_hub`,
      `Cert.check_sound_anywhere_hub`). On every instance, with Theorem 4.1:
      `minimal_achievable_iff_anywhere_hub`.
- [x] Theorem 4.1: links, schedule with drop-offs first and at most one pick-up per plane,
      makespan = largest load (`Admissible.exists_plan`), and Theorem 4.5. Not needed by the
      checker.
- [x] Link-forest lemma (2.6, both directions; `admissible_iff_exists_linkForest`) and the
      tree DP (Theorem 6.7), exact (`treeBoundAt_le_totalCost`, `treeBoundAt_eq_minCost`).
- [ ] Pareto staircases over `τ` in the tree DP, as in `src/zeno/forest.cpp`. The dense tables
      take seconds when many cities survive the merge (table above); the C++ checker takes
      milliseconds.
- [ ] Pareto-semiring DP (PS); closed-form ends of the front.

**P5, non-symmetric.**

- [x] Format v2: parser, non-symmetric Lemma R (`relaxed`), and soundness for every table of
      central flights (`Cert2.check_sound`).
- [x] Role model with role loads; N1 (Corollary 5.4, `Feasible.exists_roleConfig_of_domination`); the
      `roles` and `lagrangian` bounds.
- [x] `balanced` (`BalData.value_le_totalCost`). The Lean checker accepts all 150
      certificates of random small non-symmetric instances, with the C++ checker's verdicts and
      bound values.
- [x] `search`, layer 1: the exhaustive search and the completeness of its enumeration
      (`SearchData.closed_sound`). It closes both `search` gaps of the Proposition 5.7 instance.
- [x] Theorem 5.3 for every plan, for `p ≤ t` (`schedulableDomination_all`), including plans
      that are not event-ordered on instances with a city of `d = d̄ = 0` (the case revision 2 of
      the note left open). Lemma 5.5's optimality is not needed for soundness:
      Theorem 5.3 bounds the closed form directly.
- [x] `search` gaps and `fastest search` in `Cert2.check_sound` (`Cert2.searchWith_le`), over
      every feasible plan.
- [x] The aligned conjecture: Theorem 5.3 and Corollaries 5.4, 5.6 and 5.11 under the hub
      triangles (T), in particular (AΔ), for instances without a crossed pair of cities
      (`schedulableDomination_aligned`, Theorem 5.12 and Corollary 5.13).
- [x] Format v2 for aligned instances: alignment is a property of the hub durations, which a
      certificate contains, so `Cert2.check` tests it, and a certificate may list `T+AL`, the
      assumption (T) on the central table, instead of `A1-NS` (`Cert2.check_sound_aligned`,
      Theorem 8.8).
- [x] `fastest work`: the work bound of Proposition 3.7 on the fastest point, under the token
      `T` (the hub triangles (T), without alignment) or `T+AL` (`Cert2.check_sound_work`,
      Theorem 8.9), also for instances with a crossed pair of cities.
- [x] `price`: the price bound of Proposition 3.8 on gaps and on the fastest point, checked on the
      least table that (T) allows, under `T` or `T+AL` (`Cert2.check_sound_price`, Theorem 8.10),
      also for instances with a crossed pair of cities.
- [x] `price-central`: the same bound checked on the central flights that the certificate lists,
      for the tables that agree with them (`CentralCert.checkPrice_sound_listed`, Theorem 8.13).
- [x] `split`: a gap closed by a tree of case splits on the numbers of landings in the cities,
      each case by a price bound with charges on the landings (`CentralCert.checkSplit_sound_listed`,
      Theorem 8.15).
- [x] Certificates of graph instances: the bounds verified on the flight graph itself, with a bound without time for
      the last cost (`GraphCert.check_sound`, Theorem 8.17). No reader of a file yet: the certificates are Lean terms.
- [x] Case splits on the numbers of flights, with leaves charged on the flights, in both checkers
      (`gTreeBoundF_le`, Theorem 8.20). No reader of a file yet: the trees are Lean terms.
- [ ] Simulation with waiting.
