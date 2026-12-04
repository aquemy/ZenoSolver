# E20, the price bound on the instance's central flights: what zeno certifies with it, and what it costs

## The question

E18 classified the 6,718 fastest points and gaps that `zeno` left uncertified on 4,680 crossed
instances. For 539 of them (class b2, 8%) the linear program of Proposition 3.8 proves the bound on
the instance's own central table and not on the least table that the hub triangles (T) allow, which
is the table on which both checkers verify the kind `price`: 290 are fastest points (37% of the
uncertified fastest points) and 445 are in the cells with t = p + 1. E18's forecast: with those
items closed, whole fronts certified would go from 75% to 83%, and from 76% to 91% on the map family.

`zeno` now solves the linear program of the prices on the instance's table for the gaps and the
fastest point that the least table leaves open (switch `price-central`), keeps the central flights
that the bounds rely on, and writes them in the certificate. Both checkers verify a bound of the
new kind `price-central` on the listed flights: the listed duration for a listed pair of cities,
the least duration that (T) allows for the others. By Theorem 8.13 of `doc/theory/exact-front.md`
(in Lean, `CentralCert.checkPrice_sound_listed`), an accepted certificate states the front for
every central table that agrees with the listed flights and satisfies the listed assumptions.

E20 measures the solver before and after on the same instances: how many items of class b2 are
certified now, how many whole fronts against E18's forecast, which central flights the certificates
list and how large they get, whether anything certified now contradicts the flow model of all
plans, and what the change costs in run time.

## Design

Written after two pilots (2 and 12 draws per cell, n ≤ 4) and before the run. `run.py` holds the
same constants.

**The two arms.** *Before*: E15's command with `--switches price-central=off`, the solver as it
was: the price bound on the least table only. *After*: E15's command, `zeno -n N -t T -p P -d FILE
--threads 1 --refine-seconds 10 --stats-json STATS --certificate CERT`. Both arms run on every
instance, one after the other in the same worker process, so that they see the same load. An *item*
is the fastest point or a gap of a front, as in E18; it is *certified* when `zeno` says so in its
statistics.

**A. E18's instances.** Its cells, seeds and draws (`E18_gap_diagnosis/run.py`, imported,
unchanged): 3,000 random tables (`ns-crossed`, n = 2 to 6) and 1,680 maps
(`asymmetric-between-hubs`, n = 2 to 4), p in 2, 3, 4 and t − p in 1 to 4. The class of every item
that is uncertified before is read from E18's committed `items.csv` (nothing of E18 is run again or
changed). The *before* arm is the solver of E19, which certifies every item of class b1: it must
leave uncertified exactly E18's items of the other classes. Reported: the items of each class
certified after; for class b2 by family, by position, by t − p and by n; the items of class b2 that
remain and why; the whole fronts certified by family, beside E18's forecast; the central flights
that the certificates list.

**B. E15's crossed cells.** Both crossed families, the 224 cells of E15's grid (n in 2, 3, 4, 5, 6,
8, 12; p in 1, 2, 3, 4, 6; t = p + r for r in 0, 1, 2, 3, 4, 6, and t = 2p, 3p), 100 draws per cell:
44,800 instances. Reported, before and after: the fronts, the fastest points and the gaps
certified, overall and by family, n, p and t − p; the wall-clock seconds of one run per instance
(median and 95% quantile); the time spent in the programs on the instance's table. E15's to E19's
committed results are not touched.

**The central flights listed.** A certificate that uses the kind lists the flights its plans fly
and those its bounds rely on. The solver finds the latter by dropping, pair after pair in their
order, every pair of cities without which all the bounds of the kind still verify
(`zeno::evaluatePrice` on the remaining flights). The alternative is to list the whole table: n(n −
1)/2 lines whatever the bounds use, and a statement about the instance's table alone. Reported, on
the certificates that use the kind: the flights listed against the pairs of cities, those listed for
the bounds alone, the certificates that list every pair, the size of the certificates in bytes
beside the others, and the time of both checkers on them.

**C. Mutants.** 300 certificates drawn (seed 0) among those of part A that use the kind
`price-central` and that both checkers accept. On each:

- E8's seven mutations (`E8_certificates/run.py`, imported), and the token `T` removed;
- three on the prices of one use of the kind, drawn at random: all its prices removed, its
  denominator doubled, every price halved;
- one use of the kind renamed `price` (the same prices, verified on the least table);
- four on the listed flights: an entry removed, a listed duration lowered to the least one that
  (T) allows, lowered below it, the block removed.

A mutant of the prices or of the kind must be rejected exactly when `zeno::evaluatePrice` on the
mutated certificate (`price_verify_listed.cpp`, which is linked to the solver's library and
searches nothing) no longer reaches the cost of the point before the gap, or no longer rules out
the level. A mutant of the listed flights must be rejected when a plan flies the changed pair, when
the duration is below what (T) allows, or when a use of the kind no longer reaches its target on
the mutated flights; without the block, always. A mutant that need not be rejected (the bound still
holds for the table the mutant states) may be accepted.

**Checkers.** `zeno check` and the Lean `zeno-check` on every certificate of the *after* arm, in
parts A and B (E15's rule: a checker that does not finish within 120 s is counted apart, and is
not a rejection), and on every mutant. The two must give the same verdict.

**Pass.** On every instance where neither run reached `--refine-seconds`, the two arms have the
same points and no item certified before is uncertified after (the instances that reached the
limit are counted apart, as in E19). No item certified after is in E18's class a (the flow model of
all plans has a better plan: a contradiction), and none is in a class where E18's program on the
instance's table does not prove the bound (c, d). `zeno` writes a certificate whenever it reports a
front exact, and no checker rejects one. The checkers agree on every certificate and every mutant,
and none accepts a mutant that must be rejected. No instance fails. The shares, the sizes and the
times are measurements.

**Limits.** 4 worker processes, one `zeno` thread, `--refine-seconds 10`, 300 s per run. Every
finished cell is kept in `build/experiments/E20_price_central/`, so an interrupted run resumes.
The times are those of a shared machine.
