# Benchmarks

Every algorithm component has its own benchmark, and every solver is timed end to end on fixed instance suites. A component is not done until its benchmark exists, its baseline is committed, and its measured scaling matches the complexity stated in `doc/theory/exact-front.md`.

## Build and run

```sh
cmake --preset bench                     # Release + Google Benchmark (fetched, v1.9.1)
cmake --build --preset bench --parallel  # all benchmarks and the solvers

build/bench/bm-core                                          # one component benchmark
build/bench/bm-core --benchmark_filter=Forest --benchmark_out=out.json --benchmark_out_format=json
```

End to end, over suites:

```sh
bench/tools/run_suite.py --exe build/bench/zeno \
    --suite bench/instances/regimes.txt --suite bench/instances/families.txt \
    --timeout 30 --repetitions 3 --machine apple-m4-max --out zeno.json
```

Ablation of the algorithmic optimisations: each one alone against all of them off, over the one-parameter sweeps, with the optimality of every variant checked:

```sh
bench/tools/ablation.py --exe build/release/zeno \
    --suite bench/instances/sweep-sym-t.txt --suite bench/instances/sweep-sym-p.txt --suite bench/instances/sweep-sym-n.txt \
    --item <switch> --item <switch> --repetitions 3 --timeout 120 --out ablation.json --summary ablation.md
```

Compare two result files, failing on a regression above 10% in time or memory, or on a changed front size:

```sh
bench/tools/check_regression.py baseline.json current.json [--threshold 0.10]
```

Both tools read and write the JSON schema of Google Benchmark, so `tools/compare.py` from Google Benchmark also works on them.

## Layout

| Path | Content |
|---|---|
| `components/` | One Google Benchmark executable per component (`bm-<component>`). |
| `support/zs_bench.hpp` | Shared helpers: peak RSS counter, per-iteration counters. |
| `instances/*.txt` | Suites, one `name\|arguments` line per instance (`zeno` instance options; `@DATA@` is `instances/data`). |
| `instances/data/` | Data files: line 1 durations, line 2 costs. |
| `instances/data/airports/` | A non-symmetric instance from real data, Atlanta to Beijing through 11 large airports (OpenFlights, ODbL); in no suite. Its README gives the source and the commands that regenerate it. |
| `tools/run_suite.py` | Times an executable over suites: median wall and CPU time, peak RSS of the child, front size, status (`ok`, `timeout`, `error`). |
| `tools/check_regression.py` | Regression gate between two result files. |
| `tools/score_front.py` | Scores a planner's runs (`cost makespan` lines or IPC plans) against an exact front (a `zeno pddl` problem with its front comments, or `cost makespan` lines with `--problem`): points found, hypervolume ratio, additive epsilon, IGD+, impossible points. Tests: `tests/score`. See the website's *Plans and scoring* page. |
| `tools/retime_plan.py` | Re-times a plan's printed starts in exact arithmetic before VAL: starts rounded to their integer instant, actions of one instant reordered only when the printed order cannot execute, each start raised to 0.001 after the last action of its plane and person. For planners that print times in single precision, whose plans VAL rejects above about 8192 time units. Tests: `tests/retime`. |
| `tools/describe_front.py` | Describes an instance and its exact front with the descriptors defined in [Front and instance descriptors](#front-and-instance-descriptors), as JSON, in exact arithmetic. Tests: `tests/describe`. |
| `tools/pool.py` | Draws a seeded pool of instances in five regimes and five map families from a written spec, checking each against its regime with zeno's own tests, then runs zeno on each and describes it (`describe_front.py`). See [Instance pools](#instance-pools); example spec `pool-example.json`. Tests: `tests/pool`. |
| `tools/ablation.py` | Times each algorithmic optimisation (`zeno --switches`, `include/zeno/switches.hpp`) alone against all of them off, over suites, with repetitions (median, minimum, maximum wall time, CPU time, peak RSS, the `--stats` counters). Checks every variant: the same front as the reference (symmetric), or brackets that never contradict each other (non-symmetric, when not both exact), and a certificate that `zeno check` accepts. Writes JSON with a manifest and a Markdown summary with speed-ups. |
| `tools/time_checker.py` | Times a certificate checker (`zeno check`, or the Lean `zeno-check`) over `*.cert` files: time, peak RSS, size, verdict. |
| `certificates/` | Certificates too slow for the Lean tests, timed by `tools/time_checker.py`; each name gives the `zeno` arguments that write it (`n5t10p3C2E1W3r100`: `-n 5 -t 10 -p 3 -C 2 -E 1 -W 3 -r 100 --certificate FILE`). |
| `baselines/<solver>/<machine>/*.json` | Committed reference results. |
| `ablation/<machine>/` | Ablation runs of the optimisation switches (`tools/ablation.py`), with their summaries; `ablation/README.md` reads them. |

## Component benchmarks

| Executable | Components | Notes |
|---|---|---|
| `bm-core` | one-plane table (dense and staircase), relaxation L, forest programs U, U3 and exact at one level, end-to-end solve (regimes, families, random, large durations) | complexity fits; states and relaxations per iteration |
| `bm-plan` | dominance reduction, plan simulation per front point, solve with and without plans, certificates (make, write, read, check), PDDL writer, instance builder | plan checking is linear in legs, the PDDL writer quadratic in n |
| `bm-ns` | non-symmetric bracket end to end, Lagrangian balance bound, exact balanced role program, role scheduling | sweeps over n and t − p (the number of links) |

The Lean checker is timed with `tools/time_checker.py` over `lean/test/certificates` (`baselines/lean/apple-m4-max/zeno-check.json`; the C++ reference checker on the same files is in `baselines/zeno/apple-m4-max/zeno-check-cpp.json`). On those 51 certificates, including 26 of format v2, the compiled Lean checker takes 28 ms at the median and 2.7 s at most (`v2-search-zero-city`, an exhaustive `search` gap). `v2-balanced-e1w2` (19 `balanced` gaps) took 2.4 s before the balanced program was pruned at the gap's target and its states packed into one number (#115), and takes 96 ms now. The certificate of `zeno -n 5 -t 10 -p 3 -C 2 -E 1 -W 3 -r 100` (89 `balanced` gaps, too slow for the tests) is `certificates/n5t10p3C2E1W3r100.cert`: the Lean checker accepts it in 71 s (`baselines/lean/apple-m4-max/zeno-check-balanced.json`, median of 3), the C++ checker in 12 s (`baselines/zeno/apple-m4-max/zeno-check-cpp-balanced.json`). Before the balanced program read its last plane by lookup it took 189 s, and with the pruning at the target alone more than 60 minutes (#115). `baselines/lean/apple-m4-max/zeno-check-v2.json` times it on 152 version 2 certificates of small non-symmetric instances: the 150 instances of the pool `pool-v2-random.json` (regime `ns-a1ns`, `n ≤ 4`, `t ≤ 6`, seed 2026) and two from `lean/test/instances`, `e1w2` and the Proposition 5.7 instance (`prop57`). All are accepted, at 31 ms at the median and 0.24 s at most (`prop57`, whose `search` gaps close harmful waiting); `e1w2` takes 81 ms. The certificates are not committed: the pool and the solver write them again.

```sh
bench/tools/pool.py draw --spec bench/pool-v2-random.json --out v2pool --zeno build/release/zeno
bench/tools/pool.py describe v2pool --zeno build/release/zeno --threads 1     # writes v2pool/certificates/*.cert
mkdir -p certs/v2-random && cp v2pool/certificates/*.cert certs/v2-random/
build/release/zeno -n 4 -t 6 -p 2 -d lean/test/instances/v2e1w2.dat --certificate certs/v2-random/e1w2.cert
build/release/zeno -n 2 -t 7 -p 4 -d lean/test/instances/v2p65.dat --certificate certs/v2-random/prop57.cert
bench/tools/time_checker.py --checker lean/.lake/build/bin/zeno-check --certs certs --repetitions 3 --out zeno-check-v2.json
```


`baselines/lean/apple-m4-max/zeno-check-suite.json` times it on the certificates the C++ solver writes for every suite instance (`zeno <args> --certificate FILE` over `instances/*.txt`; 66 certificates, up to 3.9 MB and 240,000 legs for `regimes/r5-n100t60p10`). Every certificate is accepted, at 33 ms at the median and 2.3 s at most (`r5`, 135 MiB peak RSS). Before the checker hoisted the gcd scaling, the one-plane table and the plan's leg list out of its inner loops, and before it restricted the forest bound's state space with Claim B′, the same certificates took 478 s in total: 295 s for `r5` and 48 s for `families/sqrt`. They now take 5.8 s in total.

`baselines/lean/apple-m4-max/zeno-check-many-cities.json` times it on certificates whose cities all survive the dominance merge, written by `zeno -n N -t T -p P -C 2 -D 2 -r 100 --certificate FILE` (the names encode the arguments). There the σ-DP is exponential, and the checker switches to the tree DP. `n20t12p6` (6 forest gaps), `n20t16p4` (5) and `n40t20p8` (2) took more than 120 s with the σ-DP alone. They now take 4.9 s, 6.8 s and 12.5 s; the C++ checker takes 0.04 s at most.

## Counters

Each component benchmark reports what explains its time, as Google Benchmark counters:

- `peak_rss_mib`: peak resident set size of the process;
- states visited and pruned, gap levels, Pareto-set sizes, certificate bytes, where they apply;
- a `Complexity()` fit over the swept parameter, to compare with the stated bound.

The suite runner reports `peak_rss_mib` and `front_size` per instance.

## Suites

| Suite | Content |
|---|---|
| `quick` | Five small instances for pull-request CI. |
| `regimes` | The five regimes of the plan: n=200 t=3 p=2; n=20 t=6 p=2; n=8 t=26 p=25; n=50 t=30 p=5; n=100 t=60 p=10. |
| `paper-table1` | Table 1 of the EvoCOP 2015 paper: n = t = 3…10, p = 2. |
| `families` | The generator families (log, sqrt, identity, power of two, staircase, mixed) on n=10 t=8 p=3. |
| `adversarial` | The LPT counterexample, clustered, near-equal and multiple durations, a 3-Partition gadget. |
| `scaling-n`, `-t`, `-p`, `-D`, `-distinct` | One parameter swept at a time: cities, passengers, planes, duration magnitude, number of distinct durations. |
| `sweep-sym-t`, `-p`, `-n` | Ablation sweeps where the exact link-forest DP runs: family F (the EvoCOP 2015 generator with `-j 2.9 -l 2.9 -r 100`; centre n=10 t=40 p=6, about 1 s) and family G (log costs, square-root durations, `-r 1000`; centre n=20 t=60 p=8). The largest points take 6 to 16 s with every switch off. |
| `sweep-ns-t`, `-p`, `-n` | Ablation sweeps of the non-symmetric bracket (square-root costs, log and identity durations, `-r 100`; centre n=5 t=8 p=3, exact in 0.4 s). Larger points reach the refinement limit with open gaps, so the measure there is the number of gaps certified within `--refine-seconds`. |

## Baselines

`baselines/legacy/apple-m4-max/` holds the three 2016 solver variants (`zenoSolver`, `zenoSolver_naive`, `zenoSolver_noDuplicate`) on every suite: Apple M4 Max, 16 cores, macOS, Release build, 30 s timeout per run, median of 3 runs. These are the reference for the speed-up claims of the new solver. The 2016 solvers have since been removed from the code; to rerun them, build commit 84ca92a. Their fronts are those of the legacy solvers, which are wrong on some instances (`tests/golden/known-bugs.txt`), so `front_size` there is not a correctness reference.

`baselines/zeno/apple-m4-max/bm-*.json` are the component benchmarks (median of 3 repetitions; recorded while other builds ran, so treat differences below 20% as noise). `baselines/zeno/apple-m4-max/zeno.json` holds the exact solver (`zeno`, all cores) under the same conditions. It solves all 66 instances, the slowest in 61 ms (`regimes/r5-n100t60p10`); on the 21 that the 2016 solvers also finish it is up to 5,600 times faster. Its front sizes match the 2016 ones except on the LPT counterexample, where the 2016 solvers miss a point. Process start-up is about 3 ms, the floor of every timing. `BM_SolveLargeDurations` in `bm-core` shows the time growing with the logarithm of the level range (3.9 ms for 10^8 levels).

`baselines/zeno/apple-m4-max/zeno-ns-sweeps.json` times the non-symmetric bracket over `sweep-ns-t`, `-p` and `-n` (`--threads 1 --refine-seconds 30`, median of 3, 120 s per run), and `zeno-ns-sweeps-290066c.json` the same runs with the solver of commit 290066c, before the balanced program ran first (#219), joined two half layers and cut its options (#223). The same front sizes, except NS-t12, a bracket at the time limit with either solver (35 of 113 gaps certified before, 38 of 111 after). Wall time before -> after: NS-t4 28 -> 3.5 ms, NS-t6 191 -> 7.1 ms, NS-t8 1.77 -> 0.27 s, NS-t10 18.4 -> 6.8 s; NS-p2 7.2 -> 0.25 s, NS-p3 18.0 -> 6.8 s, NS-p4 6.6 -> 0.70 s, NS-p6 6.7 -> 6.5 s; NS-n3 250 -> 14 ms, NS-n4 649 -> 59 ms, NS-n5 1.73 -> 0.27 s, NS-n6 4.4 -> 0.98 s, NS-n8 19.5 -> 6.4 s. On the 204 instances of the benchmark suite (v1), the same options take 36.4 s before and 3.6 s after in total, with the same fronts and verdicts. Recorded on a shared machine (load 7 to 10, and a Lean checker running on one core).

## CI

`.github/workflows/bench.yml`:

- **Pull requests**: builds the `bench` preset, runs every component benchmark and the `quick` suite, and writes the comparison with `baselines/*/ci-ubuntu-24.04/` to the job summary. It never blocks: shared runners are noisy.
- **Nightly**: runs everything on the runner named by the repository variable `ZS_BENCH_RUNNER` (default `ubuntu-24.04`; set it to a self-hosted machine for stable numbers) and fails on a regression above `ZS_BENCH_THRESHOLD` (default 25%, with a 5 ms noise floor `ZS_BENCH_MIN_DELTA_MS`; use 10% on a dedicated runner). `ZS_BENCH_MACHINE` names the baseline directory to compare with; `baselines/zeno/ci-ubuntu-24.04` holds the baselines of GitHub's runner.

To create or refresh the CI baselines, download the `benchmarks` artifact of a run on `master` and commit its files under `baselines/<solver>/<machine>/`.

## Front and instance descriptors

`tools/describe_front.py` writes, for an instance and its exact Pareto front, the descriptors below as one JSON object. Python 3.11 or later, standard library only.

```sh
# zeno builds the instance and computes the front
bench/tools/describe_front.py --zeno build/release/zeno -n 3 -t 3 -p 2 -d site/problem/example.dat
# a front already computed: `cost makespan` lines, or a `zeno pddl` problem file
bench/tools/describe_front.py --front example.front -- -n 3 -t 3 -p 2 -d site/problem/example.dat
```

The instance is given by zeno's instance options. With `--zeno`, it is the data file that `zeno generate` writes from them, so generator options work too; without, only `-n -t -p -d` are read (zeno's defaults n = 3, t = 3, p = 2). Without `--front`, the tool runs `zeno --stats` and records in `source.verdict` whether zeno reports the front as `exact`, a `bracket` (non-symmetric, gaps not all certified) or `unproved` (symmetric, central flights satisfying neither (A1) nor (AΔ)); on a bracket the descriptors describe the achieved points, and a warning says so.

**Arithmetic.** Everything that classifies or compares points is exact, in integers and rationals (`fractions.Fraction`). Exact rationals are JSON strings `"p/q"`; a key ending in `_float` is the float of the exact value beside it. Spearman's rho is a float and decides nothing.

### The front (`front`)

The input F is a set of k points (cost, makespan), pairwise incomparable: a point weakly dominated by another is an input error, and repeated lines count once. f₁, …, f_k are its points by increasing cost, hence decreasing makespan (`points`).

| Key | Definition |
|---|---|
| `cardinality` | k. |
| `ideal`, `nadir` | The componentwise minimum and maximum over F: ideal = (cost of f₁, makespan of f_k), nadir = (cost of f_k, makespan of f₁). |
| `range` | nadir − ideal, per objective. |

**Supported points** (`front.supported`, and `front.classes` per point). A point f ∈ F is *supported* iff some strictly positive weights w₁, w₂ > 0 make f a minimiser of w₁·cost + w₂·makespan over F; equivalently, f lies on the boundary of the lower-left convex hull conv(F) + ℝ²₊. Each point falls in exactly one class:

| Class | Definition |
|---|---|
| `extreme` | Supported and a vertex of conv(F) + ℝ²₊: the unique minimiser of some strictly positive weighted sum. f₁ and f_k are extreme. |
| `non_extreme` | Supported, not a vertex: it lies inside a hull edge and minimises only the weighted sum normal to that edge, as do the edge's two ends. |
| `unsupported` | Not supported: strictly above the hull; no positive weighted sum finds it. |

`supported` = `extreme` + `non_extreme`; `unsupported_share` = `unsupported` / k. The hull is Andrew's monotone chain over F by increasing cost, keeping strict turns only, with exact cross products; each of its edges has a negative slope, so its normal is strictly positive. The tests compare the classes with two brute-force computations on random small fronts: a grid of rational weights large enough to contain every hull normal and a weight inside every vertex's cone, and the segments between the other points.

**Shape class** (`front.shape_class`). Each front falls in exactly one class. The interior points are f₂, …, f_{k−1}; f₁ and f_k are always extreme, so whether every point is supported is decided on the interior points.

| Class | Definition |
|---|---|
| `single` | k = 1. |
| `pair` | k = 2. |
| `linear` | k ≥ 3 and every point lies on the straight line through f₁ and f_k (exact cross products); equivalently, every interior point is `non_extreme`. |
| `convex` | k ≥ 3, not `linear`, and every point is supported (no `unsupported` point). |
| `concave` | k ≥ 3 and only f₁ and f_k are supported: every interior point is `unsupported`. |
| `mixed` | k ≥ 3 otherwise: some interior point is supported and some is unsupported. |

For k ≥ 3, with u the number of unsupported interior points, u = 0 gives `linear` or `convex`, u = k − 2 gives `concave`, and 0 < u < k − 2 gives `mixed`, so the classes partition the fronts. A `linear` front has no unsupported point but is not `convex`, by definition. With k = 3 the middle point decides: `non_extreme` (`linear`), `extreme` (`convex`) or `unsupported` (`concave`). Everything is computed exactly, from the supported classification above. **Gapped** (`front.gapped`): `large_gaps` > 0 under the gap rule of the shape below (with `--gap-factor`); false when k = 1. The tests check each class on hand-made fronts, and on random small fronts against the definition evaluated independently (support from the segments between the other points, collinearity from equal slopes).

### The shape (`shape`)

Null when k = 1 or a range is 0. The points are normalised by the ideal and the nadir, x = (cost − ideal cost) / cost range, y = (makespan − ideal makespan) / makespan range, so f₁ = (0, 1), f_k = (1, 0) and x₁ < … < x_k.

| Key | Definition |
|---|---|
| `hypervolume` | The area of the part of [0, 1]² that some normalised point weakly dominates (reference point (1, 1)): Σ_{i<k} (x_{i+1} − x_i)(1 − y_i). |
| `convexity_index` | κ = A − ½, where A = Σ_{i<k} (x_{i+1} − x_i)(1 − (y_i + y_{i+1})/2) is the hypervolume (reference (1, 1)) of the polyline joining consecutive normalised points. Convention: the straight segment from (0, 1) to (1, 0) has A = ½, so collinear points give κ = 0; κ > 0 when the polyline bulges toward the ideal (0, 0) (a convex front), κ < 0 when it bulges toward the nadir (a concave front); −½ < κ < ½. It uses the polyline, not the point set: the staircase of the points (`hypervolume`) is lower than A by ½ Σ_{i<k} (x_{i+1} − x_i)(y_i − y_{i+1}), which would put collinear points below 0. |
| `hull_convexity_index` | κ_H = A_H − ½, the same for the polyline through the extreme points only, the boundary of the lower-left hull. κ_H ≥ max(κ, 0), with κ_H = κ iff every point is supported; κ_H − κ is the area between the hull and the front's polyline, the size of the front's non-convex parts. |
| `knee_strength` | max_i (1 − x_i − y_i): the largest distance of a normalised point to the chord x + y = 1 through f₁ and f_k, on the ideal's side, divided by the ideal's distance 1/√2 (the knee measure of Das, *Structural Optimization* 18, 1999). In [0, 1); 0 when no point lies on the ideal's side of the chord (a straight or concave front). `knee_point` is the point attaining it (the cheapest if several), null when the strength is 0. |
| `largest_gap_squared`, `largest_gap_float`, `largest_gap_at` | The largest Euclidean distance between consecutive normalised points, √((x_{i+1} − x_i)² + (y_{i+1} − y_i)²): its exact square, its float, and its two points. |
| `large_gaps` | The number of i < k whose distance exceeds τ = G·√2/(k − 1), where √2/(k − 1) is the distance between consecutive points of k points evenly spaced on the chord and G is `--gap-factor` (default 2, recorded in `gap_factor`; τ in `gap_threshold_float`). Compared exactly: squared distance > 2G²/(k − 1)². |

### The instance (`instance`)

Over the n central cities, with durations d to C_I and d̄ to C_G and landing costs c, as zeno builds them.

| Key | Definition |
|---|---|
| `n`, `t`, `p`, `s` | As given; s = 2t − p, the least number of landings of a plan. |
| `symmetric` | d = d̄ (zeno's test, `Instance::symmetric`). |
| `central_table` | Whether the data file has a `central` block; without one, zeno's default table satisfies (A1) and (A1-NS). |
| `kendall_tau_b`, `kendall` | Kendall's τ_b between c and d + d̄ over the n cities (Kendall, *Biometrika* 33, 1945): (n_c − n_d)/√((n₀ − n₁)(n₀ − n₂)), with n₀ = n(n − 1)/2 pairs, n_c concordant and n_d discordant pairs (tied in neither variable), n₁ the pairs tied in c, n₂ the pairs tied in d + d̄. Negative when the dearer cities are the faster ones, as in zeno's generator. Null when n < 2 or a variable is constant. τ_b is irrational in general: `kendall` holds the integers, so its sign and every comparison are exact through `kendall.numerator` = n_c − n_d and `kendall.denominator_squared` = (n₀ − n₁)(n₀ − n₂). |
| `spearman_rho` | Spearman's ρ between c and d + d̄: Pearson's correlation of their ranks, with average ranks for ties. A float, for information. Null as above. |
| `crossed_pairs` | The pairs {x, y} of cities with d_x < d_y and d̄_y < d̄_x (Definition 1.8 of `doc/theory/exact-front.md`); 0 when symmetric. zeno's `flights:` line reports the same count. |
| `dominated_cities` | The cities x for which another city y is no slower to either hub and no dearer (d_y ≤ d_x, d̄_y ≤ d̄_x, c_y ≤ c_x) and either differs from x or is identical to x with a smaller index. Counted, not dropped. The count is n minus zeno's `cities` statistic, since zeno's dominance reduction keeps the other cities. |
| `duplicate_cities` | Among those, the cities identical (same d, d̄ and c) to a city of smaller index. |

## Instance pools

`tools/pool.py` draws instances from a written distribution, with seeds, in five regimes and five map families, and describes them. Python 3.11 or later, standard library only; the module docstring is the reference.

```sh
bench/tools/pool.py draw --spec bench/pool-example.json --out pool --zeno build/release/zeno
bench/tools/pool.py describe pool --zeno build/release/zeno --refine-seconds 5 [--check lean/.lake/build/bin/zeno-check]
```

**Regimes.** Each is a set of conditions on the durations and the central flights (Definitions 1.4 and 1.8 of `doc/theory/exact-front.md`). A drawn instance that fails one is drawn again.

| Regime | Conditions | Established by |
|---|---|---|
| `sym-a1` | Symmetric; no central block, so zeno's default table satisfies (A1): central flights are useless. | Python: (A1) on the default table. |
| `sym-metric` | Symmetric; a central table within the triangle inequality (AΔ) that violates (A1). The table is built from integer points in the plane: rounded distances, closed under shortest paths. | Python: (AΔ) holds and (A1) fails. At `describe`, also zeno's report. |
| `ns-a1ns` | Non-symmetric; no central block, so the default table satisfies (A1-NS). Crossed pairs are allowed. | Python, and zeno's `flights:` line: `A1-NS yes`, route `A1-NS`. |
| `ns-aligned` | Non-symmetric and aligned; central flights within (AΔ), hence (T), that violate (A1-NS). Only Theorem 5.12 (route `T+AL`) applies. The construction is E12's `draw()`. | Python, and zeno's `flights:` line: `A1-NS no, T yes, aligned yes`, route `T+AL`. |
| `ns-crossed` | Non-symmetric, with at least one crossed pair; central flights within (AΔ) that violate (A1-NS). No theorem applies: these are the open instances, published as brackets. | Python, and zeno's `flights:` line: `A1-NS no, T yes, aligned no`, the same number of crossed pairs, route `none`. |

**Map families.** Every instance is a map: C_I, C_G and the n ≥ 2 central cities are distinct points with integer coordinates, and one unit of length is one unit of time (scale 1, zeno's `-r 1`). Every pair of points but C_I–C_G is a flight lasting its Euclidean length rounded to the nearest integer (computed exactly), then every duration becomes its shortest path over the flights. This is what `zeno generate --metric plane --hubs apart --coords FILE -r 1` computes, and every draw checks that zeno, given the instance's coordinates file, builds the same durations and central table. Shortest paths satisfy the triangle inequality (AΔ) exactly, hence the hub triangles (H) and (T). The cities are drawn uniformly without repetition among the integer points of the family's region (the cluster model for `symmetric-clusters`). `durations` = [lo, hi], lo < hi, bounds every hub duration: each city lies between lo and hi from both hubs, and the shortest paths keep it so.

| Family | Map (G = `hub_distance`) | Kept when (Python, zeno's report and zeno's `--stats-json`) |
|---|---|---|
| `symmetric-line` | C_I = (−lo, 0), C_G = (lo, 0); cities at (0, y), \|y\| ≤ Y = ⌊√(hi² − lo²)⌋, on the perpendicular bisector. d_i = d̄_i = round(√(lo² + y_i²)): the mirror x ↦ −x swaps the hubs and fixes the cities, so the instance is symmetric after rounding and shortest paths. Central flights are the distances along the line, \|y_i − y_j\| < d_i + d_j. | Symmetric, (AΔ), not (A1) (route `AD`). Exact by Theorem 4.5. |
| `symmetric-clusters` | The same line and hubs. `clusters` = [a, b], `cluster_width` = w: m clusters, m uniform in [min(a, n), min(b, n)]; the intervals [c_k − w, c_k + w] are uniform among the placements of m disjoint intervals of 2w + 1 integers in [−Y, Y]; one city in each cluster, the others in uniform clusters; distinct offsets uniform in [−w, w]. | As `symmetric-line`. An attempt putting more than 2w + 1 cities in a cluster is drawn again (`capacity`). |
| `asymmetric-beyond-goal` | C_I = (0, 0), C_G = (G, 0), 1 ≤ G ≤ hi − lo; cities at (G + u, v) with u ≥ 1, \|v\| ≤ `slope`·u (a sector of half-angle atan(slope) at C_G, pointing away from C_I) and lo ≤ √(u² + v²) ≤ hi − G. | Non-symmetric, aligned, (AΔ), not (A1-NS), route `T+AL`. Exact by Theorem 5.12. Crossed draws are drawn again (`crossed`). |
| `asymmetric-off-centre-line` | C_I = (0, 0), C_G = (G, 0); cities at (a, y), a = `line_x`, lo ≤ a ≤ G − lo, 2a ≠ G, \|y\| ≤ ⌊√(hi² − max(a, G − a)²)⌋: a line across the route, nearer one hub. Both hub durations grow with \|y\|, so the hubs rank the cities alike by construction; central flights are the distances along the line. The case 2a = G is `symmetric-line`. | As `asymmetric-beyond-goal`. Exact by Theorem 5.12. A pair crossed by the shortest paths is drawn again (`crossed`). |
| `asymmetric-between-hubs` | C_I = (0, 0), C_G = (G, 0), G ≥ 2; cities P with 1 ≤ x ≤ G − 1, lo ≤ \|P − C_I\|, \|P − C_G\| ≤ hi, and \|P − C_I\| + \|P − C_G\| ≤ `detour`·G (inside the ellipse with foci at the hubs), tested exactly. | Non-symmetric, at least one crossed pair, (AΔ), not (A1-NS), route `none`. Open: certified only when zeno closes every gap. Aligned draws are drawn again (`aligned`). |

Each failed attempt is counted by reason in the instance's `parameters.rejected` (`capacity`, `crossed`, `aligned`, `symmetric`, `A1-NS`, `A1`, `triangle`, and `zeno` when zeno's report or record disagrees with the Python test, with a warning), and `attempts` is one more than their sum.

**Spec.** A JSON object `{"regimes": {NAME: {...}}}`, NAME a regime or a map family. Each has these keys:

- `seed`, a base seed, and `draws`, the number of instances;
- `n`, `t`, `p`, inclusive ranges `[lo, hi]`, with p ≤ t enforced;
- `durations` `[lo, hi]` for every regime but `sym-metric`, which has `side` instead, the square the points are drawn in; for a map family, the range of every hub duration, with lo < hi;
- `costs` `[lo, hi]`;
- `associations`, a list of `anti`, `independent` and `correlated`, used in turn;
- `tight` (`ns-aligned`, `ns-crossed`): the probability that every central flight starts at its least value. The default is 0.5, as in E12;
- `clusters` and `cluster_width` (`symmetric-clusters`), `hub_distance` and `slope` (`asymmetric-beyond-goal`), `hub_distance` and `line_x` (`asymmetric-off-centre-line`), `hub_distance` and `detour` (`asymmetric-between-hubs`), as in the table above. `slope` and `detour` are JSON numbers read exactly as written (0.35 is 7/20), or strings `"p/q"`.

A spec is refused when a family's region holds fewer than n_hi points, or its clusters cannot hold n_hi cities.

**Costs.** n uniform integers are drawn in `costs`, then assigned according to the association:

- `independent`: as drawn;
- `correlated`: sorted increasingly and given to the cities by increasing d + d̄, so the dearer cities are the slower ones;
- `anti`: sorted decreasingly, so the dearer cities are the faster ones. This is the only association that zeno's built-in generator produces.

The realised association is a descriptor (Kendall's τ_b).

**Seeds.** Draw i of regime R uses `random.Random(S)`, with S taken from the first 8 bytes of sha256(`K/seed/i`), where K is R's seed key: its name, or, for a map family renamed since its first release, the name it was released under (`SEED_KEY`: `midway-line`, `midway-clusters`, `beyond-hubs`, `between-hubs`). Renaming a family thus changes none of its draws. So every instance depends only on its regime's spec and on (R, i), and drawing a spec twice gives identical files. zeno only accepts or rejects an instance. A rejection after the Python test accepted it is reported, because one of the two tests is then wrong.

**Output of `draw`.**

- One data file per instance (`REGIME/REGIME-iiii.dat`).
- For a map family, one coordinates file per instance (`REGIME/REGIME-iiii.coords`), in the format of zeno's `--coords` with `--hubs apart`: `#` comment lines, then one point per line as `label,x,y` with integer x and y, in the order `CI` (C_I), `CG` (C_G), `c1`, …, `cn` (central city i of the data file, named as in zeno's plans). One unit of length is one unit of time. `zeno generate -n N -t T -p P --metric plane --hubs apart --coords FILE -r 1` rebuilds the durations and the central table of the data file (zeno draws its own costs).
- `index.tsv`, with the columns `id`, `regime`, `index`, `seed`, `n`, `t`, `p`, `parameters` (compact JSON; for a map family also `rejected`, `scale`, `C_I`, `C_G` and the drawn values of the family), `check` (the tests that established the regime), `path` and `sha256`. A pool with a map family has two more columns, `coords` (the coordinates file, empty for the other regimes) and `coords_sha256`; a pool without one keeps the columns it always had, and its bytes.
- `pool.json`, with the spec and the hashes of the spec and of the zeno binary that checked the instances.

**`describe`.** For each instance, `describe` first checks its hash, and that of its coordinates file, which `describe/ID.json` then carries as `coordinates` (`path`, `sha256`, `scale`, `C_I`, `C_G`, `cities`). It then:

- runs `zeno --stats`, timed: wall time, CPU time and peak RSS;
- records the front, the verdict (`exact`, `bracket` or `unproved`), the assumptions, the statistics parsed from stderr, and whether the report confirms the regime;
- for an exact front, writes the certificate, checks it with `zeno check`, and with `--check` also with the Lean `zeno-check`;
- runs `describe_front.py`.

It writes `describe/ID.json` and `descriptors.tsv` with one row per instance. The statistics come from zeno's text report. The parser is marked `STATS-JSON` and should switch to a machine-readable `--stats-json` once zeno has one.

**Hard to draw.** In `ns-crossed`, every pair of cities needs room for a central flight between the hub triangles and the shorter hub detour, so most attempts are rejected as n grows. With durations in [1, 9], about 5 attempts are needed at n = 10, 300 to 800 at n = 30, and several thousand at n = 40. With durations in [1, 50], n = 30 sometimes needs more than 20,000 attempts, and n = 40 did not succeed in 20,000. `index.tsv` records the attempts, and a draw gives up after 100,000. `ns-aligned` needs a few attempts at most up to n = 40.

The map families are cheap to draw. On 200 draws each (durations [10, 30], n ≤ 10, clusters [2, 4] of width 2 for the symmetric families; durations [5, 30], n ≤ 6, G = 12 and slope 1 for `asymmetric-beyond-goal`, G = 30 and detour 1.25 for `asymmetric-between-hubs`), `symmetric-line` rejected no attempt, `symmetric-clusters` 11% (`capacity`), `asymmetric-beyond-goal` 7% (`crossed`) and `asymmetric-between-hubs` 2% (`aligned` 1.5%, `symmetric` 0.5%); zeno never disagreed with the Python test. Crossed draws beyond the hubs grow with the sector's angle and with n. In 500 maps for each n of 2, 4, 6 and 8, with durations [5, 30] and G = 12 or durations [10, 40] and G = 20: with slope ½ or ¼, none was crossed; with slope 1, 0.8 to 3.6% at n = 2 and 27 to 51% at n = 8; with slope 2, up to 86%.

## Profiling

For a hot component, record a profile and keep the conclusion here, per release:

```sh
# macOS
xcrun xctrace record --template 'Time Profiler' --launch -- build/bench/bm-<component> --benchmark_filter=<name>
# Linux
perf record -g build/bench/bm-<component> --benchmark_filter=<name> && perf report
```
