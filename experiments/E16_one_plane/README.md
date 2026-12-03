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
