# Frozen sparse-baby complete comparison

Status: fixed before complete wrapper completion and before any timing of the
new methods. The earlier sieve cohort was used for explicitly exploratory
structural diagnostics only. The new inputs below are disjoint from all prior
complete-comparison cohorts. Known modular-hyperbola and polynomial ingredients
are being tested, with no novelty or new exponent claim.

## Question and methods

Does the stronger modular-hyperbola filter and a shared sparse baby table pay
for its complete preparation, separation, search and verification costs?
Compare four methods in this canonical order:

1. `global_dyadic_width`: unchanged existing complete global implementation.
2. `sparse_dense`: new generic sparse kernel given the ordinary dense table,
   with baby length ceil(sqrt(sum K)), original rows and no mask filtering.
3. `sparse_hyperbola`: exact modulo-three hyperbola masks, translated into
   nested common baby subsets by the deterministic finite layout selector.
4. `split_hyperbola`: the same stronger masks, represented as residue subrows
   of common step12 and searched with the existing geometric union kernel.

The three new wrappers have identical even, 3, 5 and square prechecks, original
dyadic panels, minimum-width geometry, base2, and complete width52 fallback on
unresolved collision conditions. The dense generic control isolates the cost
of changing the evaluator and separation checks. The split control distinguishes
the stronger filter from sparse sharing. All failed and unused preparation is
charged. No policy tuning after viewing this experiment.

References on the fixed composites: existing odd trial, bounded Fermat4096
then trial, and bounded rho with constants1 through8 and4096 steps each then
trial. These are elementary references, not modern large-input implementations.

## Fresh inputs

For e in (10,13,16,19), let p=nextprime(2^e+5851), q=nextprime(2^e+6373),
where nextprime is inclusive. Use p*q, p*nextprime(3*2^(e-1)+7591),
nextprime(p*q+8219), and
nextprime(2^(e//2)+683)*nextprime(2^(3e//2)+1877), respectively:

| e | close balanced | separated balanced | prime | unbalanced |
|---|---:|---:|---:|---:|
|10|51009913|62821141|51018133|24912631|
|13|205018141|279460339|205026403|395167939|
|16|5133367783|7559811913|5133376019|15789181091|
|19|281330455667|420945735289|281330463893|322393248943|

Confirm labels by independent trial division before timing. Each algorithm
receives N alone. All four research methods receive all16 inputs, while the
three references receive the predetermined12 composites.

## Procedure and audit

Commit the implementation and controls before running timings. Five complete
repetitions rotate the canonical seven-method order, retaining cohort order
within each method:500 queries. Use a5second combined search-plus-verification
deadline per query. No warmup, replacement run, discarded repetition or silent
repair. Write raw records append-only and refuse overwrite. Retain any failure;
suppress a workload median if a required query is incomplete.

Include all masks, layout candidate scoring, table construction, generic
subproduct/remainder work, derivative separation, duplicate detection, all
modular powers and GCDs, exact recovery, unsuccessful probes, fallback and
final independent checking. Exclude imports, input generation, trial labels,
diagnostic serialization and hashes. Record search, verification and total
separately. Positive results use the same proper-factor multiplication check.
Negative results require independently reconstructed coverage and collision
exclusion.

Primary endpoint: median of five summed complete-workload total times. Report
both all-input certification and fixed-composite workloads, per-input wins,
exit mechanisms, fallbacks, planned list sizes and actual arithmetic counters.
An independent audit checks manifest, raw order, labels, totals, medians and
reproduces all distinct completed results and diagnostics without retiming.
CI reproduces controls and audits saved evidence only.
