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
bound: a front is certified by lemma R, the work bound and the price bound, as before. The
certificate of a front whose plans fly between central cities lists those flights (a block
`central`), and both checkers accept it for the central tables that agree with them (Theorem 8.12
of `doc/theory/exact-front.md`).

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

**Two runs.** The *after* arm was first run on the solver that built the plans and wrote no
certificate for a front with a central flight (commit `9c42615`). The results below are those of a
second run, on the solver that writes those certificates; the *after* arm is replaced, the
*before* arm repeats itself, and the counts of the first run are kept in `run.py` (`PREVIOUS`) and
in the last section. The design is otherwise unchanged; the mutants and the rule on certificates
were added for the second run.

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
- *front exact by zeno's bounds*: `zeno` reports the front exact, with or without a certificate.
  In the first run a front whose plan flies between central cities had no certificate, and this
  count was above the one before; since certificates list central flights the two are equal;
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

**Mutants.** On the certificates with a block `central` of the default command: the first three
such instances of every cell of the two crossed families, and the two of the corpus. Four of E8's
mutations (a point dropped, a cost or a makespan lowered, a gap weakened to `relaxed`, which need
not be rejected) and six for the block: a central leg one longer; an entry removed; an entry
changed; an entry below what (T) allows, in a certificate that lists `T`; an entry listed twice;
a passenger put on a leg of another plane of the same plan.

**Pass.** The shares are not a criterion. The run fails if a point of the before arm is not weakly
dominated by a point of the after arm; if a front certified before is not exact after, or changes;
if `zeno` reports a front exact without writing a certificate, or writes one without reporting the
front exact (E15's rule), or a checker does not accept a certificate; if a plan fails the
experiment's simulator, or `zeno` dropped a plan of a run configuration; if the front of an aligned
control changes; if a checker accepts a mutant that must be rejected; if the flow model contradicts
a certified gap or fastest point of either arm; or if an instance fails.

## Results

The tables are in `../results/E17_run_configs/tables.md`, written by `run.py`; the numbers below
are theirs.

The run passed: 0 problems, 0 contradictions, 0 mutants wrongly accepted, 6,720 instances in each
arm, none failed. It took 13 minutes on 4 processes. The *before* arm repeats E15's committed
counts on these cells (506 and 1,133 exact fronts, 593 and 1,567 fastest points certified).

| | `asymmetric-between-hubs` before | after | `ns-crossed` before | after |
|---|---|---|---|---|
| points are the front of all plans (flow model; 180 and 600 fronts) | 86 (47.8%) | 180 (100%) | 416 (69.3%) | 600 (100%) |
| fastest point is the fastest of all plans (the same sample) | 89 (49.4%) | 180 (100%) | 458 (76.3%) | 600 (100%) |
| whole front certified exact, of 2,800 | 506 (18.1%) | 951 (34.0%) | 1,133 (40.5%) | 1,663 (59.4%) |
| — of which with a certificate that lists central flights | 0 | 445 | 0 | 530 |
| front reported exact without certificate | 0 | 0 | 0 | 0 |
| fastest point certified | 593 (21.2%) | 1,418 (50.6%) | 1,567 (56.0%) | 2,193 (78.3%) |
| fastest achieved makespan = B | 443 (15.8%) | 1,813 (64.8%) | 1,637 (58.5%) | 2,511 (89.7%) |
| width at the fast end, mean over all fronts | 16.56 | 9.72 | 4.82 | 4.04 |
| M_1 over the lower bound where the fastest point is not certified: median, 90% | 1.38, 1.65 | 1.13, 1.38 | 1.50, 1.78 | 1.38, 1.73 |
| zeno's wall time: median, 90%, max (s) | 0.012, 0.06, 0.32 | 0.014, 0.45, 0.71 | 0.007, 0.02, 0.11 | 0.004, 0.21, 0.51 |

**The plans.** On the sample (n ≤ 4, where the enumeration is complete) the achieved points are the
front of all plans on every instance, 780 of 780; before, on 502. No case was found where the run
configurations miss a point of the flow model's front. This agrees with Theorem 7.7 of
`guarantees.md` and does not prove it. Over all cells the run configurations change 2,061 of the
2,800 fronts of the map family (73.6%) and 1,247 of the random tables (44.5%), with 8,000 and 2,391
new points; the fastest point is faster on 1,975 and 948 of them. Every front they change has a
plan that flies between central cities. Each of the 29,858 plans of the two crossed families passes
the experiment's simulator, and `zeno`'s own simulator dropped none.

**The aligned controls.** 560 and 560 instances, all certified exact in both arms, no front
changed, no run configuration kept: as Theorem 5.12 says.

**Certificates.** Certified fronts go from 506 to 951 (18.1% to 34.0%) on the map family and from
1,133 to 1,663 (40.5% to 59.4%) on the random tables. The 975 new ones, 445 and 530, are exactly
the fronts that the first run found exact by the bounds without a certificate: each now has a
certificate that lists the central flights its plans fly, and `zeno check` and the Lean
`zeno-check` accept all 2,614 certificates of the after arm. No front is reported exact without a
certificate, in either arm: E15's rule, exact implies a certificate, holds again.

| Family | Certified, first run | Exact without certificate, first run | Certified now | With central flights | Exact without certificate now |
|---|---|---|---|---|---|
| `asymmetric-between-hubs` | 506 | 445 | 951 | 445 | 0 |
| `ns-crossed` | 1,133 | 530 | 1,663 | 530 | 0 |

**Mutants.** 1,524 mutants of 156 certificates that list central flights (154 from the cells, 2
from the corpus); 1,375 must be rejected, and both checkers reject every one of them. The two
checkers give the same verdict on all 1,524.

| Mutation | Mutants | Must be rejected | Rejected by `zeno check` | Rejected by the Lean checker |
|---|---|---|---|---|
| a point dropped | 149 | 149 | 149 | 149 |
| a cost lowered | 134 | 134 | 134 | 134 |
| a makespan lowered | 156 | 156 | 156 | 156 |
| a gap weakened to `relaxed` | 149 | 0 | 149 | 149 |
| a central leg one longer | 156 | 156 | 156 | 156 |
| an entry removed | 156 | 156 | 156 | 156 |
| an entry changed | 156 | 156 | 156 | 156 |
| an entry below what (T) allows | 156 | 156 | 156 | 156 |
| an entry listed twice | 156 | 156 | 156 | 156 |
| a passenger on a leg of another plane | 156 | 156 | 156 | 156 |

**Where the bounds are missing now.** Of the 3,308 fronts that changed:

| After the change | `asymmetric-between-hubs` | `ns-crossed` | Both |
|---|---|---|---|
| certified exact | 445 | 530 | 975 |
| bracket only for lack of a bound at the fast end (every gap certified) | 336 | 153 | 489 |
| — of which the fastest point is B | 208 | 127 | 335 |
| — of which the fastest point is above B | 128 | 26 | 154 |
| bracket: the fastest point certified, some gap not | 428 | 310 | 738 |
| bracket: neither | 852 | 254 | 1,106 |
| — of which the fastest point is B | 397 | 212 | 609 |

Over all 5,600 fronts of the after arm, 749 are brackets only for lack of a bound at the fast end;
the fastest point is B on 450 of them. The fastest point is not certified on 1,989 fronts, and is B
on 1,083 of them.

So the return bound of Theorem 7.2, as a bound that `zeno` could use, would certify 1,083 more
fastest points (from 3,611 to 4,694 of 5,600) and make 450 more fronts exact, 335 of them among the
fronts that the run configurations changed; with the block `central` each of them could have a
certificate. The fronts whose fastest point is above B (299 of the 749) need the makespans of the
run configurations themselves as a bound, that is Theorem 7.7, or better prices.

**By n and p** (`tables.md`). The share of fastest points at B grows with p: 21%, 58%, 82%, 98% for
p = 2, 3, 4, 6 on the map family, as Corollary 7.4 says it should (with enough planes every flight
of a best return route has its own plane). It falls with n, from 88% at n = 2 to 35% at n = 12 on
the map family, where two things mix: more cities give longer best routes, and the enumeration is
cut.

**The limit of the enumeration.** It is complete on every instance with n ≤ 5, on 89% and 99% at
n = 6, 31% and 82% at n = 8, and 8% and 55% at n = 12 (map family, random tables). Beyond n = 5 the
after arm is therefore a lower estimate of what the run configurations give: the routes through
many cities are not all tried. The work limit costs up to 0.7 s per instance.

**What E17 does not show.** Instances with more than four cities have no flow-model truth here.
Both crossed families satisfy the triangle inequality, hence (T); Theorem 7.7 needs the first, and
the one bracket that still has no certificate (the work bound of a table that violates (T)) does
not occur in them. Durations are at least 1.
