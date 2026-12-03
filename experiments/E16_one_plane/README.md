# E16, one plane: the share of one-plane fronts zeno certifies, before and after Corollary 5.18

## The question

With one plane no passenger changes plane. Under the hub triangles through C_I, (H): d_ij ≥ |d_i − d_j|
for every central flight, the front of all plans is then the front of the odd multisets of 2t − 1
landings, a landing at x weighing d_x + d̄_x, whatever the durations to C_G (Corollary 5.18 of
`doc/theory/exact-front.md`; in Lean, `solveFrontNH_isParetoFront_one_hub`). E15 measured that zeno's
points were that front on each of its 11,760 one-plane instances, and that zeno certified 57% and 58%
of the crossed ones: its default command bracketed the front, and only `zeno --no-handover` used the
corollary.

`zeno` now takes the corollary's route for one plane when the central flights satisfy (H): it reports
the front of the odd multisets, and its certificate has the kind `odd` under the assumption `H`, which
`zeno check` and the Lean `zeno-check` verify (Theorem 8.11, `Cert2.checkOdd_sound`). E16 measures
the share certified before and after on E15's one-plane cells, and tests the new certificates.

## Design

This section was written before the run. `run.py` holds the same constants, and imports E15's and
E8's code: nothing of E15 or E8 is changed, and their committed results are not touched.

**Instances.** E15's cells with p = 1 (n in 2, 3, 4, 5, 6, 8, 12; t in 1, 2, 3, 4, 5, 7: 42 cells per
family), E15's draws (`cell_spec`, seed 10000 n + 100 p + t, draws 0 to N − 1), for its four
non-symmetric families: the crossed families `asymmetric-between-hubs` and `ns-crossed` (100 per
cell, 4,200 each) and the aligned controls `asymmetric-beyond-goal` and `ns-aligned` (20 per cell,
840 each). Symmetric instances go to the symmetric solver, which this change does not touch.

**Two arms**, each E15's `run_instance` (one thread, `--refine-seconds 10`, `zeno check` and the Lean
`zeno-check` on every certificate, `zeno --no-handover` for the front of Corollary 5.18):

- *before*: the same binary with `--switches one-plane=off`, which brackets the front as zeno did;
- *after*: the default command.

*Certified* is E15's measure: zeno reports the front exact, writes a certificate, and both checkers
accept it. For the crossed families the *before* arm repeats E15's committed measure of the same
instances (2,381 and 2,421 of 4,200); the summary says whether the counts are the same.

**Mutants.** The certificates of the default command for the first 5 draws of every cell of the
crossed families (420), and the three `v2-odd-*` certificates of `lean/test/certificates/accepted`.
E8's mutations (`drop-point`, `lower-cost`, `lower-makespan`, `shift-leg`, `change-passenger`,
`weaken-gap`), with E8's rule for what must be rejected, and four for the new kind:

- `drop-H`: the assumption `H` removed; must be rejected;
- `other-token`: `T` or `A1-NS` in place of `H`; must be rejected;
- `two-planes`: the header says two planes; must be rejected;
- `fastest-relaxed`: the fastest bound as `relaxed`; either verdict is allowed (lemma R may rule out
  faster plans, and nothing is faster than a first makespan of 0).

**The truth on a sample.** E15's `truth_instance` (the flow model of `doc/theory/checks/flowplan.py`
with the instance's central flights, CP-SAT on one thread, 300 s per model) on E15's flow cells with
p = 1: n in 2, 3, 4 and t in 1, 2 for `ns-crossed`, t = 1 for `asymmetric-between-hubs`; the first 15
draws of each of these 9 cells. For every gap the least cost of a plan of makespan at most
M_{k+1} − 1, and for the fastest point whether a plan of makespan at most M_1 − 1 exists.

**Limits.** 3 processes, one thread per run and per model.

**Pass.** In the *after* arm every instance is reported exact, with a certificate that both checkers
accept, whose fastest bound and gaps are all `odd` and whose assumptions are `H` alone; its front is
the front of the *before* arm and of `zeno --no-handover`, which reports (H). No checker rejects a
certificate of either arm. No checker accepts a mutant that must be rejected. On the sample, the flow
model contradicts no gap and no fastest point, and leaves none unresolved. The shares are
measurements.

## Results

Run from commit `a4fb930` (seed 0, 3 processes); `experiments/results/E16_one_plane/summary.json` holds
every number. The run passes.

**Certified share, one plane** (E15's measure: zeno reports the front exact, writes a certificate, and
`zeno check` and the Lean `zeno-check` accept it), with 95% Wilson intervals:

| Family | Role | Instances | Before (bracket) | After (default command) |
|---|---|---|---|---|
| `asymmetric-between-hubs` | crossed, map | 4200 | 2381, 57% [55, 58] | 4200, 100% [99.9, 100] |
| `ns-crossed` | crossed, random table | 4200 | 2421, 58% [56, 59] | 4200, 100% [99.9, 100] |
| `asymmetric-beyond-goal` | aligned, map | 840 | 840, 100% | 840, 100% |
| `ns-aligned` | aligned, random table | 840 | 840, 100% | 840, 100% |

The *before* arm repeats E15's committed counts for the crossed families exactly (2381 and 2421 of
4200). Over the two crossed families: 4802 of 8400 before (57%, [56, 58]), 8400 of 8400 after.

Before, the share fell with n and with t; after, it is 100% in every cell:

| | n = 2 | 3 | 4 | 5 | 6 | 8 | 12 | t = 1 | 2 | 3 | 4 | 5 | 7 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `asymmetric-between-hubs`, before | 70% | 60% | 56% | 55% | 53% | 51% | 52% | 100% | 54% | 45% | 48% | 46% | 48% |
| `ns-crossed`, before | 76% | 60% | 59% | 54% | 53% | 50% | 51% | 100% | 60% | 50% | 46% | 43% | 47% |

- Every certificate of the *after* arm (10,080) lists `H` alone, with `fastest odd` and `odd` gaps
  (36,560 and 36,957 gaps in the crossed families), and both checkers accept every one. In the
  *before* arm the crossed certificates listed `T` (work and price bounds) and the aligned ones
  `T+AL`; 34,683 and 27,684 gaps of the crossed families were closed only by the role bound, which
  does not hold for their central flights.
- On every instance the two arms print the same points, which are the front of `zeno --no-handover`,
  and that command reports (H). No instance of these families violates (H): their central flights
  are within the triangle inequality.
- zeno's wall time: median 3 ms in both arms; at most 8.8 s and 3.7 s before (the refinement and the
  price search), 8 ms and 14 ms after. The machine was shared.

**Mutants.** 423 certificates (420 fresh, 3 of the corpus), 3,830 mutants, 3,128 that must be
rejected: none accepted by either checker.

| Mutation | Mutants | Must be rejected | Rejected by `zeno check` | by the Lean checker |
|---|---|---|---|---|
| `drop-point` | 279 | 279 | 279 | 279 |
| `lower-cost` | 384 | 384 | 384 | 384 |
| `lower-makespan` | 422 | 422 | 422 | 422 |
| `shift-leg` | 422 | 422 | 422 | 422 |
| `change-passenger` | 352 | 352 | 352 | 352 |
| `drop-H` | 423 | 423 | 423 | 423 |
| `other-token` | 423 | 423 | 423 | 423 |
| `two-planes` | 423 | 423 | 423 | 423 |
| `weaken-gap` | 279 | 0 | 275 | 279 |
| `fastest-relaxed` | 423 | 0 | 420 | 421 |

The checkers disagree on 5 mutants, all where either verdict is allowed: 4 `weaken-gap` and 1
`fastest-relaxed` mutants whose `relaxed` bound holds, which `zeno check` accepts and the Lean
checker rejects because it takes the kind `odd` for the fastest point and every gap or not at all.
Two `fastest-relaxed` mutants are accepted by both: the corpus's certificate with a first makespan of 0,
below which nothing is faster whatever the kind, and a front of one point, which has no `odd` bound left
and whose `relaxed` bound `Cert2.check` verifies.

**The flow model.** 135 instances of the 9 small cells (295 items: 160 gaps and 135 fastest points):
on every item the least cost of a plan within the level is the cost zeno reports, and no plan is
faster than the first point. No contradiction, no model unresolved.

**What this does not show.** The 100% is the theorem (Corollary 5.18, Theorem 8.11), not a finding of
the sample: the run checks the implementation, on instances that all satisfy (H). For an instance
with one plane whose central flights violate (H), zeno brackets the front as before
(`tests/aligned/one-plane-short.dat`: the fastest point is not certified and no certificate is
written).
