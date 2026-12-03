# E17, run configurations: the fronts of t = p + 1 before and after zeno flies central flights

## The question

E15 measured where `zeno` certifies a front. In its cells with one passenger more than planes
(t = p + 1) on the two crossed families, the whole front was exact on 25% of the instances of the
map family and 44% of the random tables, and on its flow-model sample a better plan with central
flights existed for most of the fronts that were not exact: the plans were the weak side, not the
bounds. `zeno`'s plans were templates of scheduled configurations, which fly no central flight.

`doc/theory/guarantees.md` §7 (proved on paper, not machine-checked) describes the plans for
t = p + 1: p routes and one return thread, and, under the triangle inequality, a finite list of
*run configurations* whose Pareto set is the front (Definition 7.5, Theorem 7.7). `zeno` now builds
them when t = p + 1, p ≥ 2 and the central table violates (A1-NS), simulates each, and keeps those
that no achieved point weakly dominates (`include/zeno/run_configs.hpp`). They add points and no
bound: a front is certified by lemma R, the work bound and the price bound, as before.

E17 measures what this changes, on E15's instances. It is a measurement. The solver's verdicts do
not rest on Theorem 7.7, and E17 does not prove it.

## Design

Written after a pilot on 4 instances per cell with n ≤ 4, and before the run. `run.py` holds the
same constants.

**Instances.** E15's, by E15's code (imported, unchanged): the cells with t = p + 1 and p ≥ 2, that
is n in 2, 3, 4, 5, 6, 8, 12 and p in 2, 3, 4, 6 (28 cells), with E15's seeds and draws.

| Family | Role | Instances per cell | Instances |
|---|---|---|---|
| `asymmetric-between-hubs` | crossed, a map | 100 | 2,800 |
| `ns-crossed` | crossed, random tables under (AΔ) | 100 | 2,800 |
| `asymmetric-beyond-goal` | control, aligned, a map | 20 | 560 |
| `ns-aligned` | control, aligned, random tables under (AΔ) | 20 | 560 |

The tables of all four families violate (A1-NS), so the run configurations are built on every
instance. On the aligned controls Theorem 5.12 gives the front without central flight: nothing
should change there. The symmetric controls of E15 are not run (the change does not reach them).

**Arms.** *Before*: `--switches run-configs=off`, the points of the plans without central flight,
as in E15. *After*: the default command. Both by E15's `run_instance`: one run with
`--threads 1 --refine-seconds 10 --stats-json --certificate`, then `zeno check` and the Lean
`zeno-check` on every certificate written.

**More, in the after arm.** A second run with `--plans --stats-json`. Every plan is re-simulated
by a simulator written in `run.py`, which shares no code with `zeno` and knows the flights between
central cities (their duration is the table's). The statistics say which points are run
configurations, which fly between central cities, and whether the enumeration finished within its
work limit.

**The return-route value B.** Theorem 7.2 of `guarantees.md`: under (T), every plan with t > p has
makespan at least B, the least over the return routes C_G → y_1 → … → y_k → C_I of the largest of
Φ₀ + 2 d̄_y (out of C_G), d_y + d_c(y, x) + d̄_x (between two cities) and 2 d_y + Φ₀ (into C_I), with
Φ₀ = min_x (d_x + d̄_x). `run.py` computes it from the instance (a bottleneck shortest path) and
reports how often the fastest achieved makespan equals it. It is a number in this experiment:
`zeno` does not compute it, and nothing is certified by it. The theorem is not formalised.

**Measures**, before and after, per family and by n and by p:

- *whole front certified exact*: `zeno` reports the front exact, writes a certificate, and both
  checkers accept it (E15's measure);
- *front exact by zeno's bounds*: `zeno` reports the front exact, with or without a certificate. A
  certificate holds no central flights, so a front whose plan flies one has none
  (`doc/certificate-format.md`); those fronts are counted here and not above;
- *fastest point certified*;
- *width at the fast end*: the fastest achieved makespan M_1 minus the best lower bound that holds
  for these flights (0 when the fastest point is certified), and their ratio on the fronts whose
  fastest point is not certified;
- *fastest = B* and *fastest = W* (the work bound);
- where each front stands: certified; exact without certificate; a bracket with every gap
  certified and the fastest point not; a bracket with the fastest point certified and some gap
  not; a bracket with neither. And, for the fronts that are brackets only for lack of a bound at
  the fast end, how many have their fastest point at B: those are the fronts that Theorem 7.2, as
  a bound, would close.

**The truth on a sample.** E15's flow model (`truth_instance`: CP-SAT on one thread, 300 s per
model, the instance's central flights, every plan found re-simulated) on E15's flow cells with
t = p + 1 and p ≥ 2: n in 2, 3, 4 and (p, t) in (2, 3), (3, 4). E15 took up to 15 instances per
cell; E17 takes the first 100 draws of each cell of `ns-crossed` (600 instances) and the first 30
of `asymmetric-between-hubs` (180 instances; its durations are three times longer), for the fronts
of both arms (one set of models when the two arms have the same front). A front is *the front of
all plans* when no plan is faster than its first point, the least cost of a plan faster than each
next point is the cost of the point before it, and its last point costs (2t − p) c_min, the least
cost of any plan (Proposition 3.6; a plan that lands 2t − p times in a cheapest city reaches it).

**Pass.** The shares are not a criterion. The run fails if a point of the before arm is not weakly
dominated by a point of the after arm; if a front certified before is not exact after, or changes;
if a checker rejects a certificate; if `zeno` writes a certificate without reporting the front
exact, or reports it exact without certificate while no plan flies between central cities, or
writes one while a plan does; if a plan fails the experiment's simulator, or `zeno` dropped a plan
of a run configuration; if the front of an aligned control changes; if the flow model contradicts
a certified gap or fastest point of either arm; or if an instance fails.

## Results

The tables are in `../results/E17_run_configs/tables.md`, written by `run.py`; the numbers below
are theirs.

RESULTS_PLACEHOLDER
