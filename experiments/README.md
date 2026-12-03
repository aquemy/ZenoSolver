# Seeded validation campaign

Seventeen experiments. E1 to E14 test the statements of `doc/theory/exact-front.md` against references written independently of the solver; E15 measures how many fronts `zeno` certifies, E16 the one-plane fronts before and after Corollary 5.18 entered the default command, and E17 the fronts of t = p + 1 before and after `zeno` flies central flights (the run configurations). Each `EN_name/run.py` is deterministic (`SEED = 0`), calls the repository's binaries and the research programs of `doc/theory/checks` (read-only), and writes to `results/EN_name/`:

- `summary.json`: the verdict (`passed`, `criterion`, `metrics`, `sizes`, `hypothesis`, `explanation`), the claim slugs it `tests` and `refutes`, and the figures;
- `manifest.json`: provenance (git sha, time, runtime, host, versions, sha256 of every binary used);
- `*.png`, `*.svg`: the figures.

Shared code is in `common.py`: instances and data files, running `zeno`, `zenoOracle`, `truth`, an independent plan simulator, Wilson intervals, the figure style and the verdict writer.

## Running

```sh
cmake --preset release && cmake --build --preset release -j   # zeno, zenoOracle (built on demand if missing)
(cd lean && lake build zeno-check zeno-front)                  # Lean checker and solver (E3, E8, E12 to E17)
cd experiments
uv sync
uv run python E1_achievability/run.py                          # any experiment; exit code 0 = pass
```

The programs of `doc/theory/checks` are compiled into `build/checks/bin`, and E10's greedy and E14's probe (against `build/release/libzeno_core.a`) into `build/experiments/bin`. `ZS_EXPERIMENT_WORKERS` sets the parallelism (default: cores - 2). E7 times single runs that use all cores, so run it alone.

## Experiments

| Experiment | Tests | Reference | Pass criterion |
|---|---|---|---|
| E1 achievability | `thm-4-1` | independent simulator of `zeno --plans` | every plan reaches exactly its front point |
| E2 symmetric front | `thm-4-10`, `cor-4-8` | `truth` (all plans; central flights none or useless), `zenoOracle` | equal fronts wherever the reference finishes |
| E3 forest DP | `thm-7-5` | CP-SAT model of E(T) (`checks/cpsat_check.py`); Lean `zeno-front` | E(T) equal at every front level and the level below the next point; same Lean front |
| E4 non-symmetric front | `thm-6-1`, `thm-6-9`, `cor-6-10` | `truth`, `simple_plans` (all simple plans, s+1 landings), `config_front` | role-configuration front = all-plans front; zeno equal whenever it closes its bracket |
| E5 harmful waiting | `prop-6-5`; refutes `paper-no-harmful-waiting` | `simple_plans ... nowait`, `config_front`, `zenoOracle`, `waiting_search` | on Prop 5.7's instance: 14 within makespan 73 when waiting is ignored, 18 with waiting |
| E6 converse without (A1), search | `thm-4-10` (formerly `conj-4-10`) | `truth ... tight` on instances whose certificate has a `forest` gap | 0 plans cheaper than E inside a forest gap (a targeted search, not a proof) |
| E7 scaling | `cor-8-3` | wall time, `--stats` | sweeps finish; time grows at most as levels^2 with the duration scale; frontier of (n, t, p) with timeouts |
| E8 certificates | `thm-9-1` | corpus, fresh certificates, 7 kinds of mutants; `zeno check` and Lean `zeno-check` | no checker accepts a false front, a plan the simulator rejects, or a missing assumption |
| E9 linear family (archived: revision 3 removed §10) | `thm-10-1` | closed form of Theorem 10.1 of revision 2 | zeno's front = the closed form; no certificate needs the forest bound |
| E10 greedy density | `paper-greedy-optimal` (refuted), `claim-5` | EvoCOP 2015 Algorithm 1 reimplemented (`E10_greedy_density/greedy.cpp`), validated on the golden instances | the reimplementation fails exactly on `lpt-counterexample` and `n3t5p2-C1D4r10`; reports the share of exact fronts by n, t, p, and the linear family separately |
| E11 aligned conjecture | `conj-aligned` | flow model of `checks/flowplan.py`, solved by HiGHS and again by CP-SAT, with and without central flights; crossed instances and two fixed counterexamples as controls | 0 aligned instances whose front central flights change; both fixed controls and some crossed instance flagged |
| E12 aligned fronts | `thm-checker-v2-aligned`, `conj-aligned`, `cor-aligned-front` | flow model of `checks/flowplan.py` (CP-SAT) with central flights; `zeno check` and Lean `zeno-check`; Example 5.10 as a control | on aligned instances whose central flights satisfy the triangle inequality and violate (A1-NS): `zeno` reports the front exact assuming `T+AL`, both checkers accept its certificate and reject it without its token or with two cities crossed, and the front equals the front of all plans; on Example 5.10 `zeno` certifies nothing and the flow model finds the point of makespan 8 |
| E13 work bound | `prop-work-bound`, `thm-checker-v2-work` | flow model of `checks/flowplan.py` (CP-SAT, feasibility) with central flights; `zeno check` and Lean `zeno-check`; Example 5.10 as a fixed case | on instances within the triangle inequality, half aligned and half crossed: the work bound W that `zeno` reports never exceeds the fastest makespan of all plans; every certificate with `fastest work` lists `T` or `T+AL` and both checkers accept it; on Example 5.10, W = 8, `zeno` 10, flow model 8. Reports how often W is attained, how often it certifies a fastest point the other bounds did not, and the bracket on the fastest makespan of crossed instances before and after |
| E14 price bound | `prop-price-bound`, `thm-checker-v2-price` | flow model of `checks/flowplan.py` (CP-SAT, least cost within a level) with central flights; the price search itself (`price_probe.cpp`, linked to the solver's library); `zeno check` and Lean `zeno-check`; Example 5.10 and Proposition 5.7 as fixed cases | on instances whose central tables satisfy (T), half aligned and half crossed: no price bound that `zeno` reports, and none that the search finds at the least cost plus one, exceeds the least cost within the level; no fastest point is certified by prices where a faster plan exists; every certificate that uses `price` lists `T` or `T+AL` and both checkers accept it. Reports the gaps, fastest points and fronts certified before and after (switch `price-bound`), why the others stay open (zeno's plans or the bound), and the run time before and after |

| E15 coverage | `prop-work-bound`, `prop-price-bound`, `thm-checker-v2-work`, `thm-checker-v2-price` (what is certified is true); the coverage is a measurement | instances drawn by `bench/tools/pool.py` in two crossed families (a map, random tables) and four control families, over n, p and t; `zeno check` and Lean `zeno-check` on every certificate; flow model of `checks/flowplan.py` (CP-SAT) on a sample of small instances; Corollary 5.18 for one plane | no bound that `zeno` counts as certified is contradicted by the flow model or by Corollary 5.18; no checker rejects a certificate; every symmetric front is exact. Reports, cell by cell over (n, p, t), the share of instances whose whole front is exact and whose fastest point is certified, with 95% Wilson intervals, and on the sample whether a front that is not exact lacks a bound or a plan. Design, tables and reading: `E15_coverage/README.md` |
| E16 one plane | `thm-checker-v2-one-plane`, `cor-one-plane-front`, `thm-verified-solver-nh` | E15's one-plane cells and code, with the switch `one-plane` off (the bracket) and on; `zeno check` and Lean `zeno-check` on every certificate; `zeno --no-handover`; E8's mutants and four for the kind `odd`; flow model of `checks/flowplan.py` (CP-SAT) on E15's small one-plane cells | with the default command every one-plane instance is exact, with a certificate of the kind `odd` under `H` that both checkers accept, and the front of the bracket and of `zeno --no-handover`; no mutant that must be rejected is accepted; the flow model contradicts nothing. The certified shares before and after are measurements |

| E17 run configurations | no claim of the ledger: a measurement of the solver's plans for t = p + 1 (`doc/theory/guarantees.md`, Definition 7.5 and Theorem 7.7, proved on paper only) | E15's cells with t = p + 1 and p ≥ 2 and its code, with the switch `run-configs` off (the plans without central flight) and on; `zeno check` and Lean `zeno-check` on every certificate; a simulator with central flights written in the experiment, on every plan; flow model of `checks/flowplan.py` (CP-SAT) on E15's small cells, both arms | no front is worse with the run configurations and none that was certified stops being so; every certificate written is accepted by both checkers, and one is written exactly when the front is exact and no plan flies between central cities; every plan passes the experiment's simulator; the aligned controls keep their fronts; the flow model contradicts nothing certified. Reports, before and after: the share of fronts that are the front of all plans (sample), certified exact, exact by the bounds without certificate, the fastest points certified, the width at the fast end, and how often the fastest makespan is the return-route value B of Theorem 7.2. Design and reading: `E17_run_configs/README.md` |

E12 to E14 run `zeno` with `--switches run-configs=off`: they measure the bounds on the points of the plans without central flight, as the solver was when they were run, and E17 measures the plans it has gained since. E15's and E16's code is unchanged; on the cells with t = p + 1 and two planes or more, E15 run again on the present solver would count the run configurations (E17's *before* arm repeats E15's committed counts on those cells).

A pass on a search (E6, E11, and E10 on the linear family) or on a sample of fronts (E12 to E17) is evidence on the sampled instances, not a proof.
