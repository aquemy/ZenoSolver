ZenoSolver
==========

Exact Pareto fronts (total cost, makespan) of MultiZenoTravel planning instances.

    zeno -n 50 -t 30 -p 5            # 50 central cities, 30 passengers, 5 planes
    zeno -n 10 -t 8 -p 3 -C 2 -D 2 -r 100 --stats
    zeno -n 2 -t 5 -p 2 -d durations-and-costs.dat
    zeno -n 8 -t 6 -p 3 --metric sphere --seed 4 -r 0.01   # random cities on the Earth, units of 100 km

`zeno` prints the front as `cost makespan` lines by increasing cost. It takes the instance options of the 2016 solvers (`zeno --help`) and builds the same instances, so their fronts can be compared. For instances with symmetric durations, the front is exact when the central flights satisfy (A1), no faster than through a hub, or the triangle inequality (AΔ) (Theorems 4.4 and 4.5 of the theory note, under the hub triangles (H), which both imply). Every instance of the 2016 generator satisfies (A1), and every metric instance (`--metric`, below) with `--hubs same` satisfies (AΔ). For a data file with a central-flight table, `zeno` reports on stderr which holds, or warns that the front may not be exact if neither does (Example 4.7). For non-symmetric instances (`-E`/`-W`, 3-line data files, or `--metric --hubs apart`) `zeno` prints points achieved by simulated plans and reports on stderr which gaps between them a lower bound certifies, and whether the whole front is therefore exact. With one plane the front of a non-symmetric instance is exact whenever the central flights satisfy the hub triangles through C_I (H), d_ij ≥ |d_i − d_j|, as the default table and every table within the triangle inequality do, crossed durations included (Corollary 5.18): `zeno` then computes the front of the odd multisets of 2t − 1 landings instead of a bracket, and certifies it.

How it works (`doc/theory/exact-front.md`): the front is the set of breakpoints of E(T), the cheapest admissible partition of the 2t − p landings into p groups whose durations each sum to at most T. `zeno` brackets E between a relaxation L and the pairs and chains bounds U and U3 on every level, and runs the exact link-forest dynamic program only on the levels that the bracket and the monotonicity of E leave open. The 2016 solvers (`zenoSolver`, `zenoSolver_naive`, `zenoSolver_noDuplicate`) scheduled each PPP greedily, which is not optimal; they were removed (last in commit 84ca92a), and their timings are kept in `bench/baselines/legacy` for comparison.

# Results

**Correctness.**

- `zeno` reproduces all 27 golden fronts of the brute-force oracle, including the five on which the 2016 solvers were still wrong after their bookkeeping fixes (their greedy schedule is not optimal: `doc/theory/exact-front.md` §4).
- Every level of thousands of random instances matches an independent enumeration oracle.
- On 1,800 tiny non-symmetric instances, every bracket closes and equals the oracle's front.

**Speed** (`bench/README.md`; Apple M4 Max):

| Suite instance | 2016 `zenoSolver` | `zeno` |
|---|---|---|
| EvoCOP Table 1, n = t = 8, p = 2 | 17.8 s | 3 ms |
| n = 50, t = 30, p = 5 | > 30 s | 8 ms |
| n = 100, t = 60, p = 10 | > 30 s | 61 ms |
| sqrt family with durations × 10⁴ (10⁵ levels) | > 30 s | 9 ms |

The 2016 solvers finish 21 of the 66 suite instances within 30 s; `zeno` finishes all 66. Time grows with the logarithm of the level range: 10⁸ levels take about 4 ms.

**Proofs and certificates.**

- The theory note gives a complete written proof of every statement the symmetric solver relies on.
- The front theorem itself is proved in Lean for every instance with symmetric durations and central flights either no faster than through a hub (S and A1) or obeying the triangle inequality (S and AΔ, Theorem 4.5, `minimal_achievable_iff_multisetPoints_ATri`). The Pareto front of all feasible plans is the set of minimal points (c(X), M(X)) over multisets X of 2t − p landings, with M(X) the least makespan of an admissible partition of X (Theorem 4.5, `minimal_achievable_iff_multisetPoints`). This needs both directions:
  - Theorem 4.1 (`Admissible.exists_plan`): every admissible partition is flown by a plan with exactly its cost and makespan.
  - Theorem 4.4 (under the hub triangles (H), so under A1, `Feasible.exists_admissible_A1_flightTime`, and under AΔ, `Feasible.exists_admissible_ATri`): every plan is dominated by an admissible partition, with each plane's load at most its flight time. The partition takes its landings among the plan's, each city at most as often, so the same partition costs no more for every cost function (Corollary 4.9, `Feasible.exists_admissible_hub_family`).

  The same front holds when planes may end anywhere (Theorem 4.5, `minimal_achievable_iff_anywhere_of_A1`, and `minimal_achievable_iff_anywhere_of_ATri` under AΔ). Without both (A1) and (AΔ), a plan can beat the front of admissible partitions (Example 4.7).
- The algorithm is also in Lean. `lake exe zeno-front FILE` computes the front of a symmetric instance without any certificate. Its theorem `solveFront_isParetoFront` states that, under (S) and (A1), the output is exactly the Pareto front of all feasible plans; `solveFront_isParetoFront_ATri` states the same under (S) and (AΔ).
  - It runs the link-forest DP or the σ-DP at each level, both proved equal to E(T) (`treeBoundAt_eq_minCost`, `sigmaBoundAt_eq_minCost`), and finds the breakpoints by bisection.
  - It finishes all 66 benchmark-suite instances (40 ms median, 10 s at most for n = 100, t = 60, p = 10; 17 s in total), always with the same front as `zeno front`. Where the relaxation L meets the pairs bound U₂, it settles a level without the exact DP, with a proof (`minCost_eq_of_bracket`). CI compares the two on the golden, quick and five regime instances.
- The front of the plans without hand-over, in which no passenger changes plane, is proved in Lean for any durations, under the hub triangles through C_I (H) alone or under (A1-NS): it is the front of the partitions of 2t − p landings into p groups of odd sizes, a landing at x weighing d_x + d̄_x (Theorem 5.17, `minimal_achievableNH_iff_oddPoints_hub`). With one plane it is the whole front, crossed instances included (Corollary 5.18): the default command `zeno` reports this front for a non-symmetric instance with one plane under (H), and its certificate, of the kind `odd` under the assumption `H`, is verified by both checkers (`Cert2.checkOdd_sound`, Theorem 8.11). `lake exe zeno-front --no-handover FILE` computes it (`solveFrontNH_isParetoFront_hub`, Theorem 6.11), and `zeno front --no-handover` computes the same front in C++; CI compares the two on the golden, quick and regime instances and on 200 random ones. Comparing it with the full front tells whether an instance needs a hand-over.
- Each front can come with a certificate (`doc/certificate-format.md`), checked by `zeno check` and by the Lean-verified checker in `lean/` (`lake exe zeno-check FILE`).
- The Lean soundness theorem (`Cert.check_sound`, and `Cert.check_sound_rat` for rational times) states: if the checker accepts, the listed points are exactly the Pareto front among all feasible plans.
  - When every gap is closed by the relaxation L, this holds for any central-flight durations. That covers 386 of 400 random fronts and every front of the default generator.
  - When some gap uses the forest bound, it holds whenever central flights are no faster than through a hub (A1), and whenever they obey the triangle inequality (AΔ), both through the converse theorem (Theorem 4.4) under the hub triangles (H) that each implies (`Cert.check_sound_hub`, with `Cert.check_sound_A1` and `Cert.check_sound_ATri`). This is proved in Lean. Such certificates list the assumption `A1`, the token both checkers read for forest gaps; `zeno check` reports `A1|AD`, i.e. (A1) or (AΔ), and also accepts that token (`doc/certificate-format.md`).
  - It also holds for the variant in which planes may end anywhere, the reading of a PDDL problem without plane goals (`Cert.check_sound_anywhere`, Theorem 4.5). Nothing is proved about PDDL plans themselves.
- For non-symmetric instances (version 2), `Cert2.check_sound` states the same for the proof kinds `relaxed` (no assumption), `roles`, `lagrangian` and `balanced` (all three under A1-NS, through Corollary 5.4, proved in Lean), and `search` (under A1-NS, through Theorem 5.3, proved in Lean). Theorem 5.3 holds for every plan, also with a city of d = d̄ = 0 (`schedulableDomination_all`), so no event-order assumption is needed; both checkers reject a certificate that lists an assumption they do not know.
  - A version 2 certificate may list `T+AL` in place of `A1-NS`: the hub triangles (T) for aligned durations (Theorem 5.12). Both checkers **test** alignment on the durations of the certificate and reject a certificate that lists `T+AL` with a crossed pair of cities; (T) is an assumption on the central flights, which a certificate does not contain. `Cert2.check_sound_aligned` (Theorem 8.8) states that an accepted certificate that lists `T+AL` gives the Pareto front for every central table that satisfies (T), in particular (AΔ); `Cert2.check_sound` is the statement for the certificates that do not list it. The Lean checker accepts all 150 certificates of a random non-symmetric test set, and agrees with `zeno check` on every verdict. It accepts the Proposition 5.7 instance, whose two gaps only the `search` kind closes.
  - The fastest point of a version 2 certificate may rest on the work bound (kind `fastest work`): its makespan must be W = ⌈(2t − p)·min_i(d_i + d̄_i)/p⌉, which both checkers recompute from the durations. W is a lower bound when the central flights satisfy the hub triangles (T) (Proposition 3.7), so the certificate lists the assumption `T`, (T) without alignment, or `T+AL`. `Cert2.check_sound_work` (Theorem 8.9) states that an accepted certificate that lists neither `A1-NS` nor `T+AL` gives the Pareto front for every central table satisfying the hub triangles through C_I or through C_G, in particular (T), also when two cities are crossed. `Cert2.check_sound` now asks (T) of the table when a certificate lists `T`.
  - Gaps and the fastest point of a version 2 certificate may rest on the price bound (kind `price`, Proposition 3.8): the certificate gives a level, a denominator q and prices on the flights, and both checkers compute a walk bound and a route bound on the least central table that (T) allows, max(|d_i − d_j|, |d̄_i − d̄_j|), by dynamic programming, check every one of their inequalities, and require ⌈(p·V + t·ρ)/q⌉ ≥ C_i for a gap (an infeasibility proof for the fastest point). The dynamic programs are not proved in Lean; the checks are, and they imply the hypotheses of Proposition 3.8. The certificate lists `T` or `T+AL`. `Cert2.check_sound_price` (Theorem 8.10) states that an accepted certificate gives the Pareto front for every central table that satisfies (T) (and (A1-NS) if it lists `A1-NS`), also when two cities are crossed; `Cert2.check_sound_work` now asks (T) of the table when a certificate uses `price`.
- CI writes certificates for the golden and random instances with `zeno` and checks them with both checkers. The compiled Lean checker verifies the certificates of all 66 benchmark-suite instances in 4.9 s in total (2.1 s for n = 100, t = 60, p = 10).

**Non-symmetric instances.**

- Fronts are exact wherever the certified bracket closes. The lower bounds other than lemma R rest on Corollary 5.4: every plan is weakly dominated by a role configuration. Two assumptions on the central flights give it, and `zeno` tests both on the instance:
  - **(A1-NS)**: central flights are useless, d_ij ≥ min(d_i + d_j, d̄_i + d̄_j) (Theorem 5.3). The default table satisfies it.
  - **(T) and aligned**: the central flights satisfy the hub triangles (T), d_ij ≥ |d_i − d_j| and d_ij ≥ |d̄_i − d̄_j|, which the triangle inequality (AΔ) implies, and the instance is *aligned*: no two cities are ranked in opposite orders by the two hubs (no x, y with d_x < d_y and d̄_y < d̄_x). Then Theorem 5.3 and its corollaries hold, so central flights do not change the front (Theorem 5.12 and Corollary 5.13 of the note, `schedulableDomination_aligned` in Lean). `zeno` uses this route when the table violates (A1-NS), as `--metric --hubs apart` tables with short central flights do; its certificate then lists `T+AL`. On 185 random aligned instances whose tables satisfy the triangle inequality and violate (A1-NS), the front certified this way is the front of all plans, central flights included, computed by an independent flow model (`experiments/E12_aligned_fronts`).
  - A version 2 certificate of an instance with one plane may rest on Corollary 5.18: it has the kind `odd` for its fastest point and every gap and lists `H`, the hub triangles through C_I. Both checkers **test** that there is one plane and reject an `odd` bound otherwise; (H) is an assumption on the central flights. `Cert2.checkOdd_sound` (Theorem 8.11) states that an accepted one-plane certificate gives the Pareto front for every central table that satisfies (H), whatever the durations to C_G, aligned or crossed.
  - For a non-symmetric instance, stderr always says whether the durations are aligned and, if not, how many pairs of cities are crossed, with one of them. With one plane and central flights that satisfy (H), it says that the front is that of Corollary 5.18, exact, assuming `H`. Otherwise, with a central-flight table it says which route applies. When neither does, it says which part fails, (T) or alignment, only lemma R, the work bound and (under (T)) the price bound count, `zeno` reports the other gaps as unproved and writes no certificate that needs one of the two. (AΔ) alone does not suffice: with a crossed pair, a short central flight can link a drop-off in one city to a pick-up in another and beat every role configuration (Example 5.10); a combinatorial description of that front is open.
- The fastest makespan has one more lower bound: the **work bound** W = ⌈(2t − p)·Φ/p⌉ of Proposition 3.7, with Φ the shortest route from C_I to C_G in the instance's central table, which `zeno` requires to be symmetric. Lean proves the bound for every potential (`Feasible.work_bound_ceil`) and, under the hub triangles through either hub, with Φ = min_i(d_i + d̄_i) (`Feasible.workBound_le_makespan`). For a symmetric table it proves that route lengths capped at Φ form a potential once they satisfy the inequalities of shortest routes (`Network.isPotential_of_symm`); that the shortest routes satisfy them is not formalised, and `zeno` tests the inequalities of a potential on the values it uses. Every passenger must climb from C_I to C_G, and each plane, which ends in C_G, climbs at most Φ more than it descends within the makespan. `zeno` reports W and the Φ it used on stderr (and in `--stats`), and the fastest point is certified when the fastest plan takes W. On 300 random instances within the triangle inequality, W never exceeds the fastest makespan of all plans computed by an independent flow model, and it is attained on 71% of them; on the 150 with a crossed pair, the fastest point is now certified on 101 instead of 7, and 55 fronts become exact (`experiments/E13_work_bound`). Under (T), Φ = min_i(d_i + d̄_i), which a certificate can state; with a table that violates (T), `zeno` writes no certificate whose fastest point needs W.
- Under (T), the gaps and the fastest point that no other bound certifies get the **price bound** of Proposition 3.8 (proved in Lean): prices μ on the flights and a denominator q; each plane pays the landing costs of its walk minus the prices of its flights, within the makespan, and each passenger the prices of a route, which gives cost ≥ ⌈(p·V + t·ρ)/q⌉. `zeno` finds the prices on the least table that (T) allows by solving the linear program whose optimum is the best price bound at the gap's level (`solvePriceProgram`: column generation in floating point, a walk of a plane or a route of a passenger entering at each pivot; its prices are fractions, stated with the least denominator up to 1000 that makes them integers), one gap after the other, each program starting from the basis of the gap before it, within a work limit that does not read the clock (about 1 s per instance at most); where a program stops at that limit it searches the prices by supergradient ascent (1000 iterations at most, integer prices with q up to 12). It evaluates every set of prices exactly as the checkers do before using it, so a gap it certifies this way yields a `price` certificate that both accept, and the arithmetic of the program decides only which prices are tried. `--switches price-program=off` restores the ascent alone. On the 4,680 crossed instances of E18 the program certifies all 3,687 fastest points and gaps for which E18 showed that prices exist and that the ascent had missed, and whole fronts certified go from 59% to 75%; on the 44,800 crossed instances of E15's cells, from 60% to 76% (50% to 70% with two planes or more), with every certificate accepted by both checkers, a median run of 3.0 ms (3.4 ms before) and a 95% quantile of 0.49 s (0.45 s before) (`experiments/E19_price_program`). stderr names each gap and fastest point the price bound certifies; `--stats` and `--stats-json` count the searches, the programs and their pivots; `--switches price-bound=off` turns it off. On 150 random crossed instances within (T) it certifies 165 of the 211 gaps the other bounds left uncertified and 33 of 42 fastest points, and 55 more fronts become exact (67 to 122); the bound never exceeds the least cost of all plans computed by an independent flow model; of the gaps still open, 6 are open because zeno's plans are worse than the truth, 40 because the bound falls short; the price phase adds under 2 ms per instance (`experiments/E14_price_bound`). It does not see harmful waiting: on Proposition 5.7's instance it stays below the cost of the gap that only `search` closes.
- With one passenger more than planes (t = p + 1, two planes or more) and a central table that violates (A1-NS), `zeno` also flies between central cities: it builds the **run configurations** of `doc/theory/guarantees.md` (Definition 7.5): a return route C_G → y_1 → … → y_k → C_I flown empty in pieces, its flights shared among the planes, and crossings. Each plan is built with its legs and passengers and kept only if the simulator accepts it with exactly its point. They add achieved points and no bound: a gap or a fastest point is certified by lemma R, the work bound or the price bound, or not at all, and the theorem that these plans are the whole front under the triangle inequality (Theorem 7.7 of that paper, proved on paper only) is not used. The enumeration is exponential in n and has a work limit (complete up to 5 cities in the runs below). The certificate of a front whose plan flies between central cities **lists those flights** (a block `central` of lines `i j duration`): both checkers then accept a leg between two central cities that lasts its listed duration, reject an entry that a listed assumption forbids, and the accepted certificate states the front for every central table that satisfies the listed assumptions and agrees with the listed flights (Theorem 8.12, `CentralCert.check_sound_listed`). `zeno` calls a front exact only when a certificate can state it. `--switches run-configs=off` turns the plans off. On E15's 5,600 crossed instances with t = p + 1 and p ≥ 2 the plans change 59% of the fronts; on the 780 small ones compared with the flow model of all plans, the achieved points are the front on all 780 (502 before); the fastest point is certified on 64% (39% before), and 47% of the fronts are certified exact, with certificates that both checkers accept (29% before; 975 of them list central flights). 1,375 mutants of such certificates that must be rejected are rejected by both checkers (`experiments/E17_run_configs`).
- With two passengers or more beyond the planes (t ≥ p + 2) and a central table that violates (A1-NS), `zeno` searches the **thread configurations** of the note (Definition 5.23): t − p return routes from C_G to C_I through distinct cities, flown empty in pieces, their flights dealt to the planes in ordered blocks, and a city for every connection C_I → z → C_G; the run configurations are the case t = p + 1. Under the triangle inequality, with flights of at least 1, their front is the front of all plans (Theorem 5.24 and Corollary 5.25, proved in Lean); `zeno` does not use that theorem. It searches after its bounds and only where they leave something uncertified, below the fastest point and inside the uncertified gaps: it tries the sets of routes by increasing number of cities, places their flights one by one into the blocks, and drops a partial placement when a relaxed timetable or its landings show that no completion improves the front. The search has a work limit that reads no clock, so a run is reproducible, and stderr says when it was reached. Each plan found is built with its legs and passengers and kept only if the simulator accepts it with exactly its point. The plans add achieved points and no bound: the bounds are computed again on the new gaps, a front is exact only when a certificate states it, with the central flights its plans fly listed as above, and a search that finds nothing certifies nothing. `--switches thread-configs=off` turns the plans off. Of the 344 fastest points and gaps where E18 found a plan missing, 337 get their plan (all 260 with t = p + 2; the 7 others with ten times the work limit) and 286 are then certified. On the 30,800 crossed instances of E15's cells with t ≥ p + 2, fronts certified go from 74% to 82% (70% to 92% for t = p + 2, 73% to 80% for t = p + 3, 78% to 82% for t = p + 4, unchanged from t = p + 6 on, where the search does not finish) and fastest points certified from 92% to 98%; on 630 small fronts compared with the flow model of all plans, the achieved points are the front on all 630 (600 before); both checkers accept all 25,218 certificates, 2,314 of which state such a plan, and reject the 2,006 mutants that must be rejected. The search runs on a quarter of the instances and finishes on a quarter of those (two thirds for t = p + 2); the median run is unchanged (3 ms) and the 95% quantile is 1.39 s (1.08 s before) (`experiments/E21_thread_configs`).
- Under (T), a gap or a fastest point that the price bound leaves open on the least table is tried on **the instance's own central flights**: `zeno` solves the same linear program on the instance's table, where the central flights last as long as they really do, and a walk bound of that table is a walk bound of the instance (Proposition 3.8(b)). A certificate holds no central table, so it lists the central flights that the bound relies on, in the block `central` that already lists the flights its plans fly, and states the bound with the kind `price-central`: both checkers verify it on the listed flights, with the least duration that (T) allows for the pairs of cities that are not listed. `zeno` keeps the list short: it drops, pair after pair, every flight without which all those bounds still verify. An accepted certificate states the front for every central table that satisfies the listed assumptions and agrees with the listed flights (Theorem 8.13, `CentralCert.checkPrice_sound_listed`), not for every table under (T) as a `price` certificate does; stderr says so and names the flights, and `--switches price-central=off` keeps the price bound on the least table only. On the 4,680 crossed instances of E18 this certifies all 539 fastest points and gaps of its class b2, and whole fronts certified go from 75% to 83%, from 76% to 91% on the map family, as E18 forecast; on the 44,800 crossed instances of E15's cells, from 76% to 81% (70% to 77% with two planes or more), and from 69% to 94% for t = p + 1, where the fastest point is certified on all but 12 of 7,000 instances. The 2,373 certificates with the kind list 19% of the pairs of cities of their instances (9 of 66 on average with 12 cities), both checkers accept every certificate, and reject the 3,470 mutants that must be rejected (a listed duration lowered, an entry or the block removed, the prices changed, the kind renamed `price`). The second programs take 473 s of the 13,368 s of the runs, 6.5 ms per instance at the 95% quantile; the median run is unchanged (5.0 ms) and the 95% quantile is 0.72 s (0.66 s before) (`experiments/E20_price_central`).
- Waiting can be genuinely harmful (Proposition 5.7 refutes the papers' no-waiting assumption). The note proves *schedulable domination* (Theorem 5.3): every plan is dominated by a role configuration whose template schedule is no later, and whose landings are taken among the plan's (Corollary 5.11, `schedulableDomination_family`). So an exhaustive search over role configurations with exact schedules closes such gaps (proof kind `search`). Where that search exceeds its limits, `zeno` reports the open gaps and their lower bounds instead of a front it cannot prove.

# Requirements

- CMake >= 3.21
- A C++23 compiler: GCC >= 13, Clang >= 16 or Apple Clang >= 15
- (optional) Doxygen for the documentation

# How to compile

    cmake --preset release
    cmake --build --preset release
    ctest --preset release

The binaries are written to `build/release`. Without presets:

    cmake -S . -B build/default && cmake --build build/default -j

# Build & Compilation Options

Presets (`CMakePresets.json`):

| Preset | Purpose |
| --- | --- |
| `release` | Optimised build with link-time optimisation (the default build type). |
| `dev` | Debug build, exports `compile_commands.json`. |
| `asan` | AddressSanitizer and UndefinedBehaviorSanitizer. Any report fails the test. |
| `bench` | Release build of the benchmarks and the solvers, without the tests. |

Options (`-D<option>=<value>`):

| Option | Default | Meaning |
| --- | --- | --- |
| `ZS_BUILD_TESTS` | `ON` | Build the tests, the brute-force oracle and the golden suite. |
| `ZS_BUILD_FUZZERS` | `OFF` | Build the libFuzzer targets (clang only; combine with `ZS_SANITIZERS`). |
| `ZS_BUILD_BENCHMARKS` | `OFF` | Build the component benchmarks; fetches Google Benchmark v1.9.1 (`bench` preset). |
| `ZS_BUILD_DOC` | `OFF` | Add the `doc` target (requires Doxygen). |
| `ZS_ENABLE_IPO` | `ON` | Link-time optimisation in Release builds, when supported. |
| `ZS_NATIVE` | `OFF` | Tune for the build machine (`-march=native`). Binaries are not portable. |
| `ZS_SANITIZERS` | empty | Sanitizers to enable, e.g. `address;undefined`. |
| `ZS_WARNINGS_AS_ERRORS` | `OFF` | Treat compiler warnings as errors. |

# Testing

    ctest --preset release

The golden tests compare the front of `zeno` to fronts computed by a brute-force oracle (`tests/oracle/bruteForce.hpp`), and check that `zeno check` accepts the certificate of each. The oracle enumerates every PPP, every beta set, and every assignment and order of flights to planes, and simulates the waiting in pattern P3 exactly. It is exponential, so the golden instances (`tests/golden/instances.txt`) are tiny. Regenerate the fronts with `tests/golden/regenerate.sh build/release/zenoOracle`.

Pairs that are known to fail go in `tests/golden/known-bugs.txt` (currently none). They are expected to fail, and they must be removed from that list when fixed.

`ut-zeno-core` checks the exact solver against a second, independent oracle (`tests/oracle/partitionEnum.hpp`), which enumerates every landing multiset and every admissible partition: the value of every level, the bracket order L ≤ E ≤ U3 ≤ U, and the front, on random instances. `ut-zeno-core <trials> <maxN> <maxT> <maxP> <maxS>` runs a larger sweep. It also checks metamorphic properties: permuting cities, adding dominated or duplicate cities change nothing; scaling durations or costs scales the front; adding a to every cost adds s·a to every front cost.

The certificate reader and checker are fuzzed (`tests/fuzz/fuzz_certificate.cpp`): CTest replays the seed corpus on every platform, and CI runs libFuzzer with ASan and UBSan for two minutes on every pull request (`-DZS_BUILD_FUZZERS=ON`, clang). The reader refuses values above 2^36, n, t or p above 10^5 and more than 10^7 legs, so no sum in the checker can overflow.

Benchmarks: `cmake --preset bench && cmake --build --preset bench` builds the component benchmarks (Google Benchmark) and `zeno`; `bench/tools/run_suite.py` times a solver over the instance suites in `bench/instances`. See `bench/README.md`.

Every pull request is built and tested on Linux (GCC, Clang) and macOS, and once more under the sanitizers.

# Commands

    zeno [front] [instance options] [--threads N] [--plans] [--certificate FILE] [--stats] [--stats-json FILE] [--no-handover]
    zeno check CERTIFICATE
    zeno pddl [instance options] [-O FILE] [--no-front]
    zeno generate [instance options] [-O FILE]

- `front` (the default) prints the front; `--plans` adds a plan for every point, checked by simulation; `--certificate` writes a certificate (`doc/certificate-format.md`): version 1 for symmetric instances, version 2 for exact non-symmetric brackets and for one plane under (H). With a central-flight table (`--metric`, or a data file with a `central` block), stderr says whether it satisfies (A1) or (AΔ), so that the front is exact (Theorem 4.5). If it satisfies neither, stderr warns that the front may not be exact (Example 4.7) and lists the gaps that the relaxation L does not certify.
- `--no-handover` prints instead the front of the plans without hand-over (no passenger changes plane), for any durations: the breakpoints of E_odd(T), the least cost of p groups of odd sizes with 2t − p landings and every group weighing at most T, a landing at x weighing d_x + d̄_x (Theorems 5.17 and 6.11). It is exact when the central flights satisfy (H) or (A1-NS), which stderr reports for a central-flight table; with `--plans` every point comes with a checked plan in which every plane flies crossings only. It writes no certificate. With one plane under (H) it is the front of all plans, which the default command prints and certifies without the option.
- `--stats` prints the solver's counters on stderr; `--stats-json FILE` writes them to a file as one JSON object, with the front, whether it is certified, and one record per gap: the bound that closed it and every bound computed for it, including, for symmetric instances, whether the relaxation L lies below the front there (`doc/stats-json.md`). Neither changes the front, the certificate or any verdict.
- Non-symmetric instances get a certified bracket (`zeno/ns.hpp`). Upper points come from link forests in which every plane picks up at most once, or drops off at most once, and from the cheapest balanced role configurations found in the gaps, all scheduled and simulated with their waiting; with one passenger more than planes (t = p + 1, two planes or more) and a central table that violates (A1-NS), also from the run configurations (`zeno/run_configs.hpp`, below), and with t ≥ p + 2 from the thread configurations (`zeno/thread_configs.hpp`), which fly between central cities. Lower bounds: lemma R (no assumption) and, on the fastest makespan, the work bound of Proposition 3.7 (no assumption), then, under (A1-NS) or under (T) for aligned durations (Corollary 5.4, Theorem 5.12), a role relaxation, a Lagrangian relaxation of the per-city balance, and the exact balanced role program (`zeno/roles.hpp`, exponential in t − p, with state, work and time limits in `SolveOptions`), and last, under (T), the price bound of Proposition 3.8 on what remains (`zeno/flights.hpp`: `searchPrices`, `solvePriceProgram`, `evaluatePrice`; iteration, work and size caps in `PriceSearchOptions`). On 1,800 random tiny instances checked against the brute-force oracle every bracket is exact; on larger ones the open gaps are listed with their lower bounds and the reason they stay open.
- `check` verifies a certificate and prints the assumptions it relied on (`S`: symmetric durations; `A1|AD`: central flights satisfy (A1) or (AΔ), needed by `forest` gaps, by Theorems 4.4 and 4.5; `A1-NS`: the non-symmetric bounds; `T+AL`: the same bounds under the hub triangles (T), for aligned durations, which `check` tests; `T`: the hub triangles (T) alone, for `fastest work`, the work bound on the fastest point, and for `price`, the price bound; `H`: the hub triangles through C_I, for the kind `odd` of one plane, which `check` tests). For `forest` gaps, `zeno --certificate` lists the token `A1`, which both checkers read and are proved sound for under (A1) or (AΔ), as long as the central flights satisfy one of them. `zeno check` also accepts the spelled-out synonym `A1|AD`.
- `pddl` writes a PDDL problem (below); `generate` writes the instance as a data file for `-d`.

Costs and durations are integers. Generated values are multiplied by `-r` and truncated, as in 2016: `-r 100` avoids equal values for slowly growing functions such as log. Each option means what it says (`-C` costs, `-D` durations, `-E` C_I-side and `-W` C_G-side durations), and data files are read as written, so `zeno generate` output reads back as the same instance. The 2016 solvers instead swapped the duration and cost vectors, and reversed the C_G-side durations, whenever the first duration exceeded the second, which their generator always produced. So a 2016 or paper instance `-C a -D b` is `-C b -D a` here (and `-j`/`-k` with `-l`/`-m`), and `-C c -E a -W b` is `-C a -E c -W b`, up to the order of the cities, which does not change the front. There are two exceptions:

- The 2016 code swapped only when the first duration exceeded the second. When truncation ties them, the 2016 flags already mean the same as here and must not be translated: `-n 10 -D 1 -r 1` starts with d = (2, 2, …). Running `zeno generate` on both forms shows which case applies.
- zeno scales both duration sides of `-E`/`-W` with `-l`/`-m`. So the `-E`/`-W` translation is exact only when the 2016 instance had the same `-j`/`-k` as `-l`/`-m` (the defaults qualify). Otherwise, write the 2016 instance as a data file.

The benchmark suites and golden instances are written in the current meaning; the golden names keep the 2016 flags.

Data files (`-d`, written by `zeno generate`) hold the durations, then the costs (2 lines), or the C_I-side durations, the C_G-side durations and the costs (3 lines), with n values per line. An optional block follows: a line `central`, then n lines of n central-flight durations, symmetric with a zero diagonal. `-r` multiplies it like the other values. Without the block, a central flight i–j lasts max(d_i, dbar_i) + max(d_j, dbar_j) + 100, which satisfies (A1).

    2 3 9 11
    50 44 17 0
    central
    0 1 5 6
    1 0 3 6
    5 3 0 1
    6 6 1 0

# Metric instances

`--metric plane|sphere` builds an instance whose cities are points and whose flights last the distance between their ends: a real central-flight table, with fast central flights.

    zeno generate -n 6 -t 5 -p 3 --metric plane --seed 7 -r 0.2
    zeno -n 3 -t 4 -p 2 --metric sphere --coords airports.csv -r 0.01 --random-costs 1,20
    zeno pddl -n 10 -t 8 -p 3 --metric sphere --seed 1 -r 0.01 --random-costs 1,50

- `--metric plane`: C_I and the central cities are uniform random points in the square [0, 100]²; `--metric sphere`: uniform random points on a sphere of radius 6371 km, with great-circle (haversine) distances in km.
- `--seed S` (default 1) seeds the points and `--random-costs` (a `std::mt19937_64` read without the standard distributions, so a seed gives the same points on every platform).
- `--hubs same` (default): C_G is the same point as C_I, so d = dbar exactly and (S) holds. `--hubs apart`: C_G is one more random point, and the instance is non-symmetric (the same seed keeps C_I and the cities).
- `--coords FILE` reads the points instead: one `x,y` (plane) or `lat,lon` in degrees (sphere) per line, separated by commas or spaces, optionally after a label (`CDG,49.0097,2.5479`); `#` lines are comments. The first point is the hub (C_I, then C_G with `--hubs apart`), the others the n central cities, so `-n` must match the file.
- Durations: every distance is multiplied by `-r` (which may be fractional, e.g. `-r 0.01` for units of 100 km) and rounded to the nearest integer. Rounding can break the triangle inequality, so every duration is then replaced by its shortest path over the flights (every pair of points but C_I–C_G). The table therefore satisfies (AΔ) exactly, and no duration exceeds its rounded distance. With `--hubs same` the front is exact by Theorems 4.4 and 4.5, although (A1) fails.
- Costs come from `-C -j -k -x -y` as for the 2016 generator, truncated but not scaled by `-r`, or with `--random-costs LO,HI` they are uniform random integers in [LO, HI].
- `-d`, `-D`, `-E`, `-W`, `-l` and `-m` do not apply. `zeno generate` writes the table as the `central` block, `zeno pddl` writes it as the central `timeTerre` values, and `zeno -d` reads it back.

The certificate of a metric instance with `--hubs same` lists `A1` for its `forest` gaps, like any other. `zeno check` accepts it, relying on `A1|AD`. The Lean checker accepts it too, and `Cert.check_sound_ATri` proves it sound for every central-flight table that satisfies (AΔ), metric tables included.

# PDDL

`zeno pddl` writes the instance as a PDDL problem (`-O` sets the path) for the domain in `pddl/multi-zeno-travel.pddl`.

- `city0` is the initial city C_I, `city1`…`cityN` are the central cities, `city(N+1)` is the goal city C_G.
- Every person and every plane starts in C_I, and must end in C_G.
- `fly` takes `timeTerre` time units; landing in a city adds its `citythreat` to the total cost (0 for C_I and C_G).
- `fly` requires `(route ?from ?to)`. The problem has one `route` fact for every pair of cities with a `timeTerre` value, and no other: there is no flight between C_I and C_G, nor from a city to itself. Without it, a planner that reads an undefined `timeTerre` as 0 could fly such a pair in no time.
- C_I–i flights last d_i, i–C_G flights last dbar_i (equal to d_i for symmetric instances). A flight between two central cities i and j lasts as the instance's central-flight table says (`--metric`, or the `central` block of a data file). Without a table, it lasts max(d_i, dbar_i) + max(d_j, dbar_j) + 100, so it is never faster than going through C_I or C_G (A1).
- A plane carries one person at a time. `board` and `debark` are instantaneous: with the ε-separation of PDDL 2.1 a planner's makespan exceeds ZenoSolver's by at most ε per action on the critical path.
- The trailing comments list the durations, the costs, the central-flight table if there is one and, for symmetric instances, the Pareto front (makespan, cost). The front is left out, with a warning, when the table satisfies neither (A1) nor (AΔ) and the relaxation L does not certify every gap.

# References

- **True Pareto Fronts for Multi-Objective AI Planning Instances**. *Alexandre Quemy, Marc Schoenauer.* Francesco Chicano and Gabriela Ochoa. European Conference on Combinatorial Optimization - EvoCOP, Apr 2015, Copenhague, Denmark. LNCS 9026, Springer Verlag, pp.197-208, 2015. <hal-01109777>
- **Solving Large MultiZenoTravel Benchmarks with Divide-and-Evolve.** *Alexandre Quemy, Marc Schoenauer, Vincent Vidal, Johann Dréo, Pierre Savéant.* Learning and Intelligent OptimizatioN - LION 9, Jan 2015, Lille, France. LNCS 8994, Springer Verlag, pp.262-267, 2015. <hal-01109776>

# Licence

Copyright Hother. Each part of the repository is under one licence:

| What | Where | Licence |
|---|---|---|
| Source code: the C++ solver and checker, the tools and scripts, the build, the tests' code, the Lean development | `src/`, `include/`, `tests/`, `bench/tools/`, `experiments/` (code), `doc/theory/checks/`, `site/*.py` and `site/js/`, `pddl/`, `cmake/`, `lean/` | [Apache License 2.0](LICENSE) |
| Documentation, the theory note, the website content, and data: instances, fronts, certificates and experiment results | `doc/` (text), `site/` (text and figures), `docs/`, `bench/instances/`, `tests/golden/`, `lean/test/`, `experiments/results/` | [CC BY 4.0](LICENSES/CC-BY-4.0.txt) |
| Files derived from OpenFlights | `bench/instances/data/airports/` | [ODbL 1.0](bench/instances/data/airports/README.md), as its source requires |

Third-party files bundled in the website (in `docs/` and `site/graph/`) keep the licences stated in the files themselves. [`NOTICE`](NOTICE) repeats this summary.
