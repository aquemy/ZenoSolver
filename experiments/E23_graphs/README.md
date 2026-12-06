# E23, fronts of instances on a flight graph: how many `zeno graph` certifies, and how big

## The question

An instance on a flight graph lists its flights: they may be one-way, join the two hubs, or join a
location to itself (`doc/graph-format.md`). Theorem 8.17 of the theory note (`GraphCert.check_sound`)
says that a certificate of format v3 that the checker accepts states the Pareto front of all the
feasible plans of the graph, with no assumption; Theorem 8.20 adds the splits on the flights. Both
checkers read the format (`zeno check`, `zeno-check`). `zeno graph FILE` now computes such fronts:
plans from the thread configurations on the graph and from the metric closure, each simulated on the
graph, and bounds that are trees of case splits on the landings and on the flights, each case closed
by the price bound on the graph (Proposition 8.16), found by a linear program and kept only when the
checker's own computation reaches the cost to prove (`README.md`, Commands).

E23 measures how many fronts it certifies, whether they are the true fronts, how long it takes, and
how large an instance it certifies within 10 s and within 60 s.

## Design

Written before the run; nothing was tuned on its data. `run.py` holds the same constants.

**A. The two samples** of `doc/theory/graph-certificates.md`, §6, copied in `data/` as drawn there:
`sample1.jsonl`, 200 random sparse graphs (3 to 5 cities, p = 1, 2, t − p = 1 to 3; 123 undirected,
77 with a one-way flight, 32 with a flight between the hubs), and `sample2.jsonl`, 150 graphs built
for trade-offs, kept when the true front has at least 3 points. Each holds the true front, computed by
the flow model of `doc/theory/checks/graph_checks.py` (CP-SAT, each front proved complete by the cost
floor of integer flows without time). Each instance is solved by `zeno graph FILE --certificate CERT
--stats` with its default limits, with a time limit of 600 s. A front is *certified* when zeno reports
it exact, writes its certificate, and both checkers accept it. It is compared with the true front.

**B. A size sweep.** The generator of sample 1 (`draw` in `run.py`, the same procedure for any n), seed
20261207: n ∈ {4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256}, p ∈ {1, 2}, t − p ∈ {0, 1, 2, 3,
4}, three graphs per cell (one undirected, one with one-way flights, one with a flight between the
hubs): 390 instances, no true front. Each run has a time limit of 60 s; an instance is *certified
within 10 s* when it is certified and the run took at most 10 s. The table gives, per (p, t − p), the
largest n at which all three graphs are certified within 10 s and within 60 s. No true front is known
there: a certified front is exact by the theorem, a bracket is not.

**C. The same sweep with the generator of sample 2** (`draw_tradeoff`, seed 20261208, without its
filter on the true front), whose fast cities are dear, so that fronts have more points. (B and C up to
n = 64 were designed first; after B showed no run above 2.1 s, n = 96 to 256 and C were added, with the
same rules, before C was run.)

**Pass.** The counts are not a criterion. The run fails if an instance fails (a crash, or an output
that cannot be read), if zeno writes a certificate without reporting the front exact or the reverse,
if a checker rejects a certificate, or if a front of A that zeno reports exact differs from the true
front.

**Limits.** 3 worker processes (`ZS_EXPERIMENT_WORKERS`), each `zeno graph` on one thread; no CP-SAT,
no HiGHS. Every finished run is kept in `build/experiments/E23_graphs/`, so an interrupted run resumes.

## Results

The tables are in `../results/E23_graphs/tables.md`, written by `run.py` from `summary.json`; the
numbers below are theirs.

The run passed: 0 problems, no instance failed. Run on 3 processes, on a machine shared with other
work (load average 5 to 8): the times are indicative only.

**A. The samples: 350 of 350 fronts certified, all equal to the true fronts.**

| | sample 1 | sample 2 |
|---|---|---|
| fronts exact, certificate accepted by both checkers | 200 of 200 | 150 of 150 |
| … equal to the true front of the flow model | 200 | 150 |
| points (true points) | 278 (278) | 700 (700) |
| gaps, open | 78, 0 | 550, 0 |
| exact fronts with a split on the landings / on the flights | 2 / 0 | 57 / 1 |
| thread search run to its end | 183 | 133 |
| seconds per instance: median, 90%, max | 0.003, 0.35, 0.71 | 0.004, 0.58, 0.78 |
| Lean checker per certificate, seconds: median, max | 0.027, 0.030 | 0.027, 0.031 |

Every fastest point and every floor is certified; the one gap that the previous search left open
(sample 2, instance 20, Example 8.21) is closed by a split on the flights. Where the thread search
stopped at its work limit (17 + 17 instances), it had already found every point of the true front.

**B and C. How big: no run reached the time limit.** The longest run took 2.6 s (n = 48); the Lean
checker took at most 2.2 s on a certificate (n = 256). So "within 10 s" and "within 60 s" are the same
counts, and what limits the certified fronts is not time but the search.

| | B (sample 1's generator) | C (sample 2's generator) |
|---|---|---|
| instances | 390 | 390 |
| certified, within 10 s and within 60 s | 373 | 362 |
| brackets | 17 | 28 |
| … with the thread search stopped at its work limit | 17 | 28 |
| … with the fastest point uncertified | 13 | 20 |
| fronts of one point | 333 | 299 |

Every bracket comes from a run whose thread search stopped at its work limit; in most the fastest
point is not certified, which points to a faster plan that the search did not reach (no true front is
known there to say so). The brackets concentrate at p = 2, t − p ≥ 3, and at the largest n. The largest n
at which all three graphs of a cell are certified (within 10 s, so within 60 s) is 256, the largest
tried, in 6 of the 10 cells of B and 7 of C; 192 in the others but p = 2, t − p = 4, where it is 96 in B
and 32 in C (a "largest n" over cells with single brackets, not a threshold: C certifies all three at
n = 32 and two of three at most larger n). At least one of three is certified at n = 256 in every cell
but p = 2, t − p = 4 in B (192). Most fronts of these generators have one point at these sizes (333 and 299 of 390):
the sweeps say how large a graph the solver handles, not how large a front.

Evidence on these generators and sizes. A certified front is exact by Theorem 8.17; a bracket is not a
front that no certificate states.
