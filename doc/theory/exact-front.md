# Exact Pareto fronts for MultiZenoTravel: proofs, algorithm, complexity

This note proves the exact Pareto front of MultiZenoTravel, the benchmark of Quemy & Schoenauer
(EvoCOP 2015) and of Quemy, Schoenauer & Dréo (arXiv:2304.14659, 2023), under the hypotheses each
result states. It specifies the exact algorithm and the certificates, and it refutes several claims of
the two papers. Every numbered result is meant to be proved in Lean 4 (`lean/`). Each one names the
declarations that prove it, and each written proof follows the route of its Lean proof. The model of
§1 is the one that Lean encodes.

The only goal is the exact Pareto front: weak dominance is enough throughout, and one plan per front
point is sufficient.

*Revision 3.* This revision keeps a result only if it lies on the proof path of a headline theorem of
§0, justifies a certificate kind or a step of the verified solver, or refutes a claim of the 2015 and
2023 papers. Every statement says exactly what its Lean proof gives. Remarks explain; they assert
nothing that a numbered result does not prove. The results are numbered consecutively, one counter per
section. The last section maps the numbers of revision 2 to the new ones and lists what was removed.

*Added to revision 3.* Theorems 4.4 and 5.3 now state what their proofs establish beyond one cost
function: the landings of the partition, or of the scheduled configuration, form a sub-multiset of the
central landings of the plan. Corollaries 4.9 and 5.11, at the end of §4 and §5, state what this gives
for a family of objectives. Definition 1.8 and Lemma 1.9, at the end of §1, and Theorem 5.12 and
Corollary 5.13, at the end of §5, prove the aligned conjecture, which revision 2 left as an open
question: Theorem 5.3 and its corollaries hold for an aligned instance under the hub triangles (T), in
particular under (AΔ). Theorem 8.8, at the end of §8, states what the v2 checker accepts for aligned
instances: a certificate may list the assumption `T+AL` in place of `A1-NS`, and Theorem 8.7 is now
stated for the certificates that do not list it. Propositions 3.7 and 3.8, at the end of §3, are two
bounds for every central table. Proposition 3.7 is the work bound: a lower bound on the makespan of
every plan from a potential on the flights, and, under the hub triangles through either hub, the bound
$\lceil s \min_i (d_i + \bar d_i)/p\rceil$. Theorem 8.9, at the end of §8, states what the v2 checker
accepts with it: the kind `fastest work` under the new assumption `T`, the hub triangles (T) without
alignment; Theorems 8.7 and 8.8 now say what they ask of a table when a certificate lists `T`.
Proposition 3.8 is the price bound: a lower bound on the cost of every plan of makespan at most $M$ from
prices on the flights, by inequalities that a checker verifies one flight at a time. Theorem 8.10, at
the end of §8, states what the v2 checker accepts with it: the kind `price`, for gaps and for the
fastest point, under `T` or `T+AL`, checked on the least central table that (T) allows; Theorem 8.9 now
says what it asks of a table when a certificate uses `price`. Definition 5.14 to Corollary 5.18, at
the end of §5, give the front of the plans without hand-over, in which no passenger changes plane: for
any durations, under the hub triangles through $C_I$ (H) alone or under (A1-NS), it is the front of the
partitions into groups of odd sizes, with the weight $d_x + \bar d_x$ per landing; with one plane it is
the whole front. Proposition 6.10 and Theorem 6.11, at the end of §6, compute it with a verified
function. Corollary 5.19 and Example 5.20, at the end of §5, come from the working paper
`doc/theory/flow-configurations.md` (its Corollary 5.5 and Example 6.1): with at most two planes no
pick-up waits harmfully, on every instance, so under (A1-NS), or under (T) for an aligned instance, the
front is that of the points (cost, largest role load) of the role configurations; with five planes
harmful waiting occurs within the triangle inequality, which refutes Conjecture 6.5 of revision 2 under
its own hypothesis. Theorems 5.21 and 5.22, at the end of §5, come from the working paper
`doc/theory/guarantees.md` (its Theorems 3.1 and 3.2) and hold for every central table, crossed pairs
of cities included: with as many planes as passengers, under (H) alone, the front is the set of the
minimal points $(t\,c_x, d_x + \bar d_x)$ of the central cities; and when $p$ divides $t$, under (T)
and with hub durations at least 1, the fastest point of the front is $(s\,c_0, (2t/p - 1)\,\Phi_0)$,
with $\Phi_0 = \min_x (d_x + \bar d_x)$ and $c_0$ the least cost of a city that attains it.
Proposition 3.9, at the end of §3, is Proposition 2.1 of the same working paper: the work bound rounded
per plane, $2\lceil t\,\Phi_0/p\rceil - \Phi_0$, which is the bound $W$ of Proposition 3.7(b) or one
more. Theorem 8.11, at the end of §8, states what the v2 checker accepts for one plane by
Corollary 5.18: the kind `odd`, for the fastest point and for every gap, under the new assumption `H`,
the hub triangles through $C_I$, for any durations to $C_G$; the checker tests that there is one plane.
Theorem 8.12, at the end of §8, states what the v2 checker accepts for a certificate that lists central
flights, whose plans may fly them: the front, for the central tables that agree with the listed flights.
Theorem 8.13, after it, states what the checker accepts when such a certificate verifies the price bound
on the listed flights: the kind `price-central`, with the statement of Theorem 8.12. Proposition 8.14
and Theorem 8.15, at the end of §8, are the price bound with charges on the numbers of landings in the
cities, and what the checker accepts for a gap closed by a tree of case splits on those numbers, the kind
`split`. No result is renumbered.

## 0. Status

| | Result | Hypotheses | Lean |
|---|---|---|---|
| H1, symmetric front | Theorem 4.5 | (S), (H), $p \le t$ | `minimal_achievable_iff_multisetPoints_hub`, `minimal_achievable_iff_admissiblePoints_hub`, `minimal_achievableAnywhere_iff_admissiblePoints_hub` |
| H2, verified solver | Theorem 6.9 | (S), (H), $1 \le p \le t$ | `solveFront_isParetoFront_hub` |
| H3, sound checkers | Theorems 8.2 and 8.7 | (H) for `forest` gaps (v1); (A1-NS) when listed (v2) | `Cert.check_sound_hub`, `Cert2.check_sound` |
| H4, non-symmetric front | Corollary 5.6 | (A1-NS), $p \le t$ | `minimal_achievable_iff_schedPoints`, `minimal_achievable_iff_configPoints` |
| H4 for aligned instances | Theorem 5.12, Corollary 5.13 | (T), aligned, $p \le t$ | `schedulableDomination_aligned`, `minimal_achievable_iff_schedPoints_aligned`, `minimal_achievable_iff_configPoints_aligned` |
| H3 for aligned instances | Theorem 8.8 | (T) when `T+AL` is listed (v2); the checker tests alignment | `Cert2.check_sound_aligned`, `Cert2.aligned_of_check` |
| H3 with the work bound | Theorem 8.9 | (T) when `T` is listed (v2); with neither `A1-NS` nor `T+AL`, (H) for the durations to $C_I$ or to $C_G$ | `Cert2.check_sound_work`, `Cert2.work_of_check` |
| Work bound on the makespan | Proposition 3.7 | a potential on the flights, for every central table; (H) for the durations to $C_I$ or to $C_G$ for the bound $\lceil s \min_i (d_i + \bar d_i)/p\rceil$ | `Feasible.work_bound`, `Feasible.workBound_le_makespan` |
| H3 with the price bound | Theorem 8.10 | (T), and (A1-NS) when `A1-NS` is listed (v2); a certificate that uses `price` lists `T` or `T+AL` | `Cert2.check_sound_price`, `Cert2.price_of_check` |
| Price bound on the cost | Proposition 3.8 | a walk bound and a route bound from prices on the flights, for every central table; (T) to verify them on the least table it allows | `Feasible.price_bound`, `Feasible.price_bound_hub2` |
| Work bound rounded per plane | Proposition 3.9 | (H) for the durations to $C_I$ or to $C_G$; $p \ge 1$ for the comparison with $W$ | `Feasible.workBoundPlus_le_makespan`, `workBound_le_workBoundPlus`, `workBoundPlus_le_workBound_succ` |
| H3 for one plane | Theorem 8.11 | (H) when `H` is listed (v2), any $\bar d$; the checker tests $p = 1$ | `Cert2.checkOdd_sound`, `Cert2.one_of_checkOdd` |
| H3 for plans with central flights | Theorem 8.12 | the listed assumptions, for the central tables that agree with the central flights the certificate lists (v2) | `CentralCert.check_sound_listed`, `CentralCert.exists_table` |
| H3 with the price bound on listed central flights | Theorem 8.13 | the listed assumptions, for the central tables that agree with the central flights the certificate lists (v2); a certificate that uses `price-central` lists `T` or `T+AL` | `CentralCert.checkPrice_sound_listed`, `CentralCert.priceCentral_of_checkPrice` |
| Price bound with charges on the landings | Proposition 8.14 | a walk bound for the charged weights and a route bound, for every central table; a box of numbers of landings for (b) | `Feasible.price_bound_landings`, `Feasible.price_bound_landings_of_mem` |
| H3 with case splits on the landings | Theorem 8.15 | the listed assumptions, for the central tables that agree with the central flights the certificate lists, if any (v2); a certificate that uses `split` lists `T` or `T+AL` | `CentralCert.checkSplit_sound_listed`, `treeBound_le`, `CentralCert.split_of_checkSplit` |
| Front without hand-over | Theorem 5.17, Theorem 6.11 | (H) or (A1-NS), $p \le t$; any durations | `minimal_achievableNH_iff_oddPoints_hub`, `minimal_achievableNH_iff_oddPoints_A1NS`, `solveFrontNH_isParetoFront_hub` |
| No harmful waiting with two planes | Corollary 5.19 | $p \le 2$, any instance; for the front, (A1-NS), or (T) and aligned, and $p \le t$ | `RoleConfig.exists_sched_tmpl_eq_maxRoleLoad`, `minimal_achievable_iff_loadPoints`, `minimal_achievable_iff_loadPoints_aligned` |
| Front with as many planes as passengers | Theorem 5.21 | (H), $t = p \ge 1$; any central table, crossed pairs included | `minimal_achievable_iff_crossPoints_of_eq`, `Feasible.exists_cross_city_mul_cost_le` |
| Fastest point when $p$ divides $t$ | Theorem 5.22 | (T), every hub duration at least 1, $t = qp$; for the makespan alone, (H) for the durations to $C_I$ or to $C_G$ | `fastest_point_of_dvd`, `fastest_makespan_of_dvd` |
| Front for $t = p + r$, crossed pairs included | Theorem 5.24, Corollary 5.25 | (AΔ), every flight between two different locations lasts at least 1; (a) of the theorem: any durations and central table | `ThreadConfig.exists_plan`, `Feasible.exists_threadConfig`, `minimal_achievable_iff_threadPoints`, `isParetoFront_achievable_iff_threadPoints` |

Every result of this note is meant to be machine-checked: Lean proves every assertion of its
statement, with no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`
(`lean/scripts/CheckAxioms.lean`). Concrete examples are decided by the Lean kernel
(`decide +kernel`), never by `native_decide`. Declarations live in the namespace `ZenoFront`, in
`lean/ZenoFront/`; `lean/README.md` maps the file names cited here to their directories.

* §1 Model: instances, plans, the rounding of rational and real times, the assumptions on central
  flights, fronts, aligned instances.
* §2 Admissible partitions: parity matrices, and their integer, disjoint and link-forest forms.
* §3 Counting and bounds: chains, counting, segment durations, the relaxation $L$, two lower bounds, the
  work bound and the price bound; the work bound rounded per plane.
* §4 Symmetric front: achievability, the converse under (S) and (H), the front (H1); an optimal plan
  with extra landings, why (H) is needed, and why the papers' greedies are not exact; one partition for
  a family of objectives.
* §5 Non-symmetric front: role and scheduled configurations, schedulable domination, template plans,
  the front (H4); harmful waiting, and two constructions of arXiv:2304.14659 that miss the front; one
  scheduled configuration for a family of objectives; aligned instances; the front of the plans without
  hand-over; no harmful waiting with two planes, and harmful waiting within the triangle inequality;
  guarantees for every instance: the front with as many planes as passengers, and the fastest point
  when $p$ divides $t$; thread configurations: the front for $t = p + r$ under (AΔ).
* §6 Algorithm: the function $E$, the front as its breakpoints, the bracket, dominance, two exact
  dynamic programs, the verified solver (H2); the function $E_{\rm odd}$ and a verified solver for the
  front without hand-over.
* §7 Complexity: two reductions to $M(X) \le 2T$ and the step count of the link-forest DP.
* §8 Certificates: formats v1 and v2 and their checkers (H3).

## 1. Model

### 1.1 Instances

**Definition 1.1 (instance).** An instance has two *hubs*, $C_I$ (initial) and $C_G$ (goal), and
central cities $1, \dots, n$. Durations are natural numbers. The flight between $C_I$ and $i$ lasts
$d_i$ in either direction, the flight between $i$ and $C_G$ lasts $\bar d_i$, and for every ordered
pair $(i, j)$ of central cities, $i = j$ included, the central flight from $i$ to $j$ lasts
$d_c(i, j)$. No flight joins the two hubs. $\mathrm{dur}(a, b)$ is the duration of the flight from $a$
to $b$. Landing in central city $i$ costs $c_i \in \mathbb N$; landing in a hub is free. There are
$p$ planes and $t$ passengers, all in $C_I$ at time 0. A plane carries at most one passenger. Results
assume $1 \le p \le t$ where they use it.

*Lean:* `Network`, `Network.duration` (Plan.lean). The costs $c$ and the numbers $t$ and $p$ are
separate arguments of every statement.

The table $d_c$ is complete and directed. An instance without central flights is therefore not an
instance of Definition 1.1: the results that need one quantify over the central tables that satisfy their
hypotheses (Proposition 5.7), or use the flight graphs of Definition 5.8 (Example 5.9).

### 1.2 Plans

**Definition 1.2 (plan).** A *leg* is a tuple (origin, destination, departure, arrival, passenger or
none), with natural-number times. A *plan* gives each plane a list of legs. A list of legs is a
*route from $x$ at time $\tau$* if its first leg leaves $x$ no earlier than $\tau$ and each later leg
leaves where the previous one arrived, no earlier than that arrival. The plan is *feasible* if

1. every leg is a flight: its origin and destination are joined by a flight, and its arrival is its
   departure plus the flight's duration;
2. the legs of each plane form a route from $C_I$ at time 0 whose last leg arrives in $C_G$;
3. for every passenger, the legs that carry it form, in some order, a route from $C_I$ at time 0 whose
   last leg arrives in $C_G$.

The *cost* $C$ of a plan is the sum of the landing costs of all its legs that land in a central city.
Its *makespan* $M$ is the latest end of a route, the arrival of its last leg. The *flight time* $F_k$
of plane $k$ is the sum of the durations of its legs. $\mathcal A$ is the set of points $(C, M)$ of
the feasible plans.

*Planes ending anywhere.* In this variant (PDDL problems without plane goals), item 2 only asks for a
route from $C_I$ at time 0, possibly empty; item 3 is unchanged. The makespan is the latest arrival of
a leg (0 for a plane without legs). $\mathcal A'$ is the set of points of the plans of the variant.

*Lean:* `Leg`, `Plan`, `Flies`, `IsRoute`, `PlaneFeasible`, `Feasible`, `planCost`, `planMakespan`
(Plan.lean); `durSum` (PlanBounds.lean); `achievable` (Model/Front.lean); `PlaneFeasibleAnywhere`,
`FeasibleAnywhere`, `achievableAnywhere` (Bridge.lean).

Waiting is implicit: a departure may be later than the preceding arrival, for planes and for
passengers. A leg names at most one passenger, which is the capacity constraint. Boarding and
debarking take no time, several planes may be in a city at once, and a passenger may change planes in
any city.

**Lemma 1.3 (rounding times).** Let $\mathbb K$ be an ordered ring with a floor function, such as
$\mathbb Q$ or $\mathbb R$, and let a plan have departures and arrivals in $\mathbb K$ (and the
instance's integer durations) and satisfy items 1–3 of Definition 1.2. Rounding every time down gives
a feasible plan with natural-number times, the same cost and a makespan at most the original one.
Conversely, a feasible plan with natural-number times, read in $\mathbb K$, satisfies items 1–3 with
the same cost and makespan.

*Lean:* `QFeasible`, `QFeasible.floor`, `qPlanCost_eq`, `planMakespan_floor_le`, `Feasible.toRat`
(RationalPlans.lean, for every `FloorRing` $\mathbb K$).

*Proof.* A leg with arrival $a = e + \tau$, $\tau \in \mathbb N$, has $\lfloor a\rfloor = \lfloor e
\rfloor + \tau$, so it stays a flight. Rounding down is monotone, so an inequality $a \le e'$ between
an arrival and the next departure survives it, for planes and for passengers, in the same orders, and
so does $0 \le e$ for the first departure. Locations and passengers do not change, so neither does the
cost, and $\lfloor x\rfloor \le x$ bounds the new makespan by the old one. The converse holds because
$\mathbb N \to \mathbb K$ preserves sums and order. $\square$

### 1.3 PDDL semantics

The domain file `pddl/multi-zeno-travel.pddl` (PDDL 2.1, level 3) has a durative action `fly`, lasting
`(timeTerre ?from ?to)`, whose conditions are that, at its start, the plane is at `?from` and the
static predicate `(route ?from ?to)` holds, and which
adds `(citythreat ?to)` to `total-cost` at its end; instantaneous actions `board` and `debark`, with
the predicate `libre` for capacity one. The problem writer (`src/zeno/io.cpp`) gives `timeTerre` for
both directions of every hub flight ($d_i$ via $C_I$, $\bar d_i$ via $C_G$) and the instance's central
table for every ordered pair of distinct central cities, gives `route` for exactly the pairs that have a
`timeTerre` value, gives `citythreat` the landing costs, and writes
goals that put every person and every plane in $C_G$ and the metric that minimises `total-time` and
`total-cost`.

The model of §1.2 abstracts this domain: the `fly` actions of a plane are its legs, the flights a person
takes between a `board` and a `debark` carry it, and `libre` is the capacity constraint. The makespan of
§1.2 ignores the ε-separation of PDDL 2.1 between dependent actions; the header of the domain file states
this convention. Problem files without plane goals are read in the variant of planes ending anywhere.
This note proves nothing about PDDL plans themselves.

### 1.4 Assumptions

**Definition 1.4 (assumptions).** Each is used only where a result states it.

* (S) symmetry: $\bar d_i = d_i$ for all $i$.
* (A1) central flights are useless: $d_i + d_j \le d_c(i, j)$ for all central $i, j$. This is the
  EvoCOP 2015 assumption (stated there with $>$, under (S)).
* (A1-NS) $\min(d_i + d_j,\ \bar d_i + \bar d_j) \le d_c(i, j)$ for all central $i, j$.
* (AΔ) $\mathrm{dur}(a, b) \le \mathrm{dur}(a, x) + \mathrm{dur}(x, b)$ whenever $a \ne b$ and the
  three flights exist.
* (H) the hub triangles: $d_j \le d_i + d_c(i, j)$ and $d_i \le d_c(i, j) + d_j$ for all central $i, j$.

*Lean:* the hypothesis `N.dbar = N.d`; `Network.A1` (Converse.lean); `Network.A1NS`
(NonSymmetric.lean); `Network.ATri`, `Network.ATriHub` (TriSegments.lean).

(H) is (AΔ) on the triangles through $C_I$: $C_I \to i \to j$ against $C_I \to j$, and $i \to j \to
C_I$ against $i \to C_I$. Under (S) these are also the triangles through $C_G$. In (AΔ), the
condition $a \ne b$ leaves the flights $d_c(i, i)$ free.

**Lemma 1.5 (hub triangles).** (A1) implies (H), and (AΔ) implies (H).

*Lean:* `Network.A1.hub`, `Network.ATri.hub` (TriSegments.lean).

*Proof.* Under (A1), $d_j \le d_i + d_j \le d_i + d_c(i, j)$ and $d_i \le d_i + d_j \le d_c(i, j) +
d_j$. Under (AΔ), take $(a, x, b) = (C_I, i, j)$ and $(a, x, b) = (i, j, C_I)$; in both $a \ne b$ and
the three flights exist. $\square$

### 1.5 Fronts

**Definition 1.6 (fronts).** Points (cost, makespan) of $\mathbb N^2$ are ordered componentwise, and
$y$ *weakly dominates* $z$ if $y \le z$. For $\mathcal S \subseteq \mathbb N^2$, $\mathrm{Min}\,\mathcal
S$ is the set of the minimal points of $\mathcal S$: the $z \in \mathcal S$ such that every $y \in
\mathcal S$ with $y \le z$ is $z$. The *front* is $\mathcal F = \mathrm{Min}\,\mathcal A$. A list is the
*Pareto front* of $\mathcal S$ if its points lie in $\mathcal S$, every point of $\mathcal S$ is weakly
dominated by a listed point, and the listed points are pairwise incomparable.

*Lean:* `achievable`, `IsParetoFront` (Checker.lean); `achievableAnywhere` (Bridge.lean); Mathlib's
`Minimal`.

**Lemma 1.7 (dominating sets).** (a) If every point of $\mathcal A$ is weakly dominated by a point of
$\mathcal B$ and every point of $\mathcal B$ by a point of $\mathcal A$, then $\mathrm{Min}\,\mathcal A =
\mathrm{Min}\,\mathcal B$; in particular when $\mathcal B \subseteq \mathcal A$ and every point of
$\mathcal A$ is weakly dominated by a point of $\mathcal B$. (b) A list that is the Pareto front of
$\mathcal S$ lists exactly the points of $\mathrm{Min}\,\mathcal S$.

*Lean:* `minimal_iff_of_dominated` (Achievability.lean); `minimal_iff_of_subset_of_dominated`
(Bridge.lean); `IsParetoFront.mem_iff_minimal` (Checker.lean).

*Proof.* (a) Let $z \in \mathrm{Min}\,\mathcal A$. Some $b \in \mathcal B$ has $b \le z$, and some $a
\in \mathcal A$ has $a \le b$; then $a = z$, so $b = z \in \mathcal B$. If $y \in \mathcal B$ and $y
\le z$, some $a' \in \mathcal A$ has $a' \le y \le z$, so $a' = z$ and $y = z$. Hence $z \in
\mathrm{Min}\,\mathcal B$, and the other inclusion is symmetric. If $\mathcal B \subseteq \mathcal A$,
every point of $\mathcal B$ is dominated by itself in $\mathcal A$. (b) A listed point $x$ lies in
$\mathcal S$; if $y \in \mathcal S$ and $y \le x$, a listed $x' \le y \le x$ exists, so $x' = x$ by
incomparability, and $y = x$. Conversely, for $z \in \mathrm{Min}\,\mathcal S$ some listed $x \le z$ lies
in $\mathcal S$, so $x = z$. $\square$

**Notation.** $s = 2t - p$. For multisets of central cities: $Y(i)$ is the multiplicity of $i$, $|Y|$
the size, $\mathrm{supp}\,Y$ the support, $Y + Z$ the sum and $Z \le Y$ inclusion; $c(Y) = \sum_{w \in
Y} c_w$, $\delta(Y) = \sum_{w\in Y} d_w$, $\bar\delta(Y) = \sum_{w \in Y} \bar d_w$, and with $e_i =
\min(d_i, \bar d_i)$, $e(Y) = \sum_{w \in Y} e_w$. A *partition* of $X$ over the $p$ planes is a
family $X_1, \dots, X_p$ of groups, possibly empty, with $\sum_k X_k = X$; its *loads* are the
$\delta(X_k)$. For a weight $w$ on the cities, $G_w[m][T]$ is the least $c(Y)$ over the multisets $Y$
with $|Y| = m$ and $w(Y) \le T$ ($\infty$ if there is none), and $G = G_d$. $d_{\min}$, $d_{\max}$ and
$c_{\min}$ are the least and largest durations and the least cost.

### 1.6 Aligned instances

**Definition 1.8 (the hub triangles (T), aligned instances).** (T) is the conjunction, for all central
cities $i, j$, of
$$d_j \le d_i + d_c(i, j),\qquad d_i \le d_c(i, j) + d_j,\qquad \bar d_j \le \bar d_i + d_c(i, j),\qquad
\bar d_i \le d_c(i, j) + \bar d_j,$$
that is, (H) for the durations to $C_I$ and for the durations to $C_G$. Central cities $x, y$ are
*crossed* if $d_x < d_y$ and $\bar d_y < \bar d_x$: the two hubs rank them in opposite orders. An
instance is *aligned* if, for all central cities $x, y$,
$$\bar d_x \le \bar d_y \quad\text{or}\quad d_y \le d_x.$$

*Lean:* `Network.ATriHub2`, `Network.Aligned` (Aligned.lean).

(T) says nothing on the triangles between three central cities, on $d_c(i, j) \le d_i + d_j$, or on the
symmetry of $d_c$. It is used in §5 only (Theorem 5.12).

**Lemma 1.9 (aligned instances and (T)).** (a) (AΔ) implies (T). (b) Under (S), (H) implies (T), and
every instance is aligned. (c) An instance is aligned iff no pair of central cities is crossed.

*Lean:* `Network.ATri.hub2`, `Network.ATriHub.hub2`, `Network.aligned_of_sym`,
`Network.aligned_iff_no_crossed` (Aligned.lean).

*Proof.* (a) The first two inequalities are (H), by Lemma 1.5. The last two are (AΔ) for $(a, x, b) =
(C_G, i, j)$ and $(a, x, b) = (i, j, C_G)$; in both $a \ne b$ and the three flights exist. (b) Under (S)
the last two inequalities are the first two, and for all $x, y$ one of $d_x \le d_y$ and $d_y \le d_x$
holds. (c) "$\bar d_x \le \bar d_y$ or $d_y \le d_x$" is the negation of "$d_x < d_y$ and $\bar d_y <
\bar d_x$". $\square$

## 2. Admissible partitions

**Definition 2.1 (admissible partition).** Let $X_1, \dots, X_p$ be a partition of $X$. A *parity
matrix* for it gives every plane $k$ a set $\eta_k$ of central cities such that

* (h1) $\eta_k \subseteq \mathrm{supp}\,X_k$;
* (h2) $|\eta_k| \equiv |X_k| + 1 \pmod 2$;
* (h3) every city lies in an even number of the sets $\eta_k$.

The partition is *admissible* if it has a parity matrix. The matrix *touches* the cities of $Z(\eta) =
\bigcup_k \eta_k$, and its *entries* are the pairs $(k, i)$ with $i \in \eta_k$.

*Lean:* `IsParityWitness`, `Admissible` (Admissible.lean).

In graph terms, the entries of a parity matrix form a $\mathcal T$-join of the bipartite graph joining
plane $k$ to city $i$ when $i \in X_k$, for the set $\mathcal T$ of planes with $|X_k|$ even.

**Lemma 2.2 (integer form).** A partition is admissible iff some $\tilde h \in \mathbb N^{p \times n}$
has $\tilde h_{k,i} \le X_k(i)$ for all $k, i$, $\sum_i \tilde h_{k,i} \equiv |X_k| + 1 \pmod 2$ for every
plane $k$, and $\sum_k \tilde h_{k,i}$ even for every city $i$.

*Lean:* `admissible_iff_exists_natWitness`, `card_filter_odd_mod_two` (Admissible.lean).

*Proof.* The indicator matrix of a parity matrix is such an $\tilde h$, by (h1). Conversely, let
$\eta_k = \{i : \tilde h_{k,i} \text{ odd}\}$. An odd $\tilde h_{k,i}$ is at least 1, so $X_k(i) \ge
1$: (h1). $|\eta_k| \equiv \sum_i \tilde h_{k,i}$ gives (h2), and $\#\{k : i \in \eta_k\} \equiv
\sum_k \tilde h_{k,i}$ gives (h3). $\square$

**Lemma 2.3 (disjoint groups).** If no city lies in two groups, the partition is admissible iff every
group has odd size.

*Lean:* `admissible_iff_odd_of_disjoint` (Complexity.lean).

*Proof.* If every $|X_k|$ is odd, the empty sets $\eta_k = \emptyset$ form a parity matrix. Conversely,
take a parity matrix. A city lies in at most one group, hence by (h1) in at most one $\eta_k$, hence by
(h3) in none. So every $\eta_k$ is empty, and (h2) makes $|X_k|$ odd. $\square$

**Lemma 2.4 (row bound).** For every parity matrix and plane $k$, $|\eta_k| + 1 \le |X_k|$. Hence the
groups of an admissible partition are non-empty, and $|X| \equiv p \pmod 2$.

*Lean:* `IsParityWitness.card_add_one_le`, `Admissible.card_pos` (Admissible.lean);
`IsParityWitness.size_mod_two` (Shrink.lean).

*Proof.* $|\eta_k| \le |\mathrm{supp}\,X_k| \le |X_k|$ by (h1), and $|\eta_k| \ne |X_k|$ by (h2). By
(h2), $|X| = \sum_k |X_k| \equiv \sum_k |\eta_k| + p$, and $\sum_k |\eta_k| = \sum_i \#\{k : i \in
\eta_k\}$ is even by (h3). $\square$

**Definition 2.5 (link forest).** A *rooted link tree* is a plane with a multiset of *free landings*
and a list of *children*, each a rooted link tree hung from the plane by a *link* labelled with a
central city. The group of a plane consists of its free landings, one copy of the label of each of its
child links, and one copy of the label of its parent link (none for a root). (F2): every plane has an
odd number of free landings. A *link forest* of a partition is a list of rooted link trees satisfying
(F2) whose groups are the groups of the partition, up to relabelling the planes.

*Lean:* `LTree`, `LKids`, `LTree.groups`, `LTree.WF`, `forestGroups` (LinkForest.lean).

Each link uses one copy of its label in each of the two groups it joins, so the links at a plane use
distinct landings of its group by construction.

**Lemma 2.6 (link forests).** A partition is admissible iff it has a link forest.

*Lean:* `admissible_iff_exists_linkForest`, `admissible_forestPartition`, `linkWitness`
(TreeExact.lean); `Admissible.exists_linkForest`, `IsParityWitness.exists_card_eq_one_of_minimal`,
`attachForest` (LinkForest.lean); `Admissible.exists_minimal`, `IsParityWitness.exists_edgeCount_lt`
(MinimalWitness.lean).

*Proof.* (If.) Let $\eta_u$ be the set of cities that label an odd number of links at plane $u$ (child
and parent links together). Such a city labels a link at $u$, whose copy lies in $X_u$: (h1). The links
at $u$ number $|X_u|$ minus the free landings of $u$, which is $\equiv |X_u| + 1$ by (F2), and $|\eta_u|$
has the parity of that number: (h2). Every link counts at both its planes, so for every city the
numbers of links at the planes sum to an even number: (h3).

(Only if.) By induction on the number of planes; with none, the empty list works. Let $\eta$ be a
parity matrix with the fewest entries.

*A minimal matrix has no cycle.* View each entry $(k, i)$ as the vector $e_k + e_i$ over $\mathbb Z/2$,
indexed by the planes and the touched cities. If these vectors were linearly dependent, a non-empty set
of entries would meet every plane and every city an even number of times; deleting it would keep
(h1)–(h3) with fewer entries. So they are independent. They lie in the hyperplane of vectors whose
coordinates sum to 0, which does not contain the unit vector of a plane, so
$\#\text{entries} + 1 \le p + |Z(\eta)|$. By (h3) every touched city carries at least two entries, so
$2|Z(\eta)| \le \#\text{entries}$.

*Removing a leaf.* If some $\eta_u = \emptyset$, then $|X_u|$ is odd by (h2). The other planes, with the
same sets $\eta_k$, are admissible; by induction they have a link forest, and $u$ is added as a tree of
its own, with free landings $X_u$. Otherwise some $|\eta_u| = 1$: if every $|\eta_k| \ge 2$, then
$\#\text{entries} \ge 2p$, while the two inequalities above give $\#\text{entries} \le 2p - 2$. Let
$\eta_u = \{i\}$. By (h3) another plane $v$ has $i \in \eta_v$. Remove plane $u$, and remove one copy
of $i$ from $X_v$ and from $\eta_v$. This is a parity matrix of the smaller partition: (h1) holds for
the other cities of $\eta_v$, the size and the row of $v$ both drop by one, and the column of $i$ drops
by two. By induction the smaller partition has a link forest. Hang $u$, with free landings $X_u - \{i\}$,
from the plane whose group is $X_v - \{i\}$, by a link labelled $i$. That plane's group becomes $X_v$, the
group of $u$ is $X_u$, and $|X_u| - 1$ is odd because $|\eta_u| = 1$ and (h2) make $|X_u|$ even.
$\square$

**Lemma 2.7 (few touched cities).** Let $1 \le p \le t$. An admissible partition with $|X| = s$ has a
parity matrix that touches at most $\min(p - 1,\ t - p)$ cities.

*Lean:* `Admissible.exists_card_touched_le`, `IsParityWitness.card_touched_le_of_minimal`
(MinimalWitness.lean); `IsParityWitness.card_touched_le`, `IsParityWitness.edgeCount_le`
(SupportBound.lean).

*Proof.* Take a parity matrix with the fewest entries. By the two inequalities of the proof of Lemma
2.6, $|Z(\eta)| + 1 \le p$. By Lemma 2.4, $\#\text{entries} = \sum_k |\eta_k| \le \sum_k (|X_k| - 1) = s
- p = 2(t - p)$, and $2|Z(\eta)| \le \#\text{entries}$ gives $|Z(\eta)| \le t - p$. $\square$

## 3. Counting and bounds

*Segments.* The *segments* of a route are its parts between consecutive arrivals in a hub, the first
starting at the route's start, so a route that ends in a hub has one segment per hub arrival. By its end
hubs a segment has type $A$ ($C_I$ to $C_G$), $\bar A$ ($C_G$ to $C_I$), $B$ ($C_I$ to $C_I$) or $\bar B$
($C_G$ to $C_G$). On a route without central flights, every segment is a *visit*: a leg into a central
city $x$ followed by the next leg, out of $x$ into a hub. A visit at $x$ is a crossing ($A$ or $\bar A$),
a drop-off ($B$) or a pick-up ($\bar B$), and its *role weight* is $d_x + \bar d_x$, $2d_x$ or $2\bar d_x$
respectively.

*Lean:* `hubArrivals` (PlanBounds.lean); `Visit`, `KLeg` (Visits.lean); `Visit.isA`, `Visit.isAbar`,
`Visit.w` (SchedBuild.lean); `Visit.isB` (DominationAll.lean).

**Lemma 3.1 (crossings outnumber returns).** On a route from $C_I$ to $C_G$ without central flights, the
visits of type $A$ number one more than those of type $\bar A$. On a closed walk of visits, from a hub
back to it, they are equally many.

*Lean:* `TChain.countP_isA`, `TRoute.countP_isA`, `TChain.countP_isA_of_closed`, `TLoop.countP_isA`
(Rewire.lean); the last is the case of a closed walk flown at one time.

*Proof.* Along a sequence of visits from a hub, $\#A + [\text{it ends in } C_I] = \#\bar A + [\text{it
starts in } C_I]$, by induction on the visits: a visit of type $A$ moves the walk from $C_I$ to $C_G$,
one of type $\bar A$ back, and the others keep its hub. $\square$

**Lemma 3.2 (chains).** (a) In a feasible plan, and in a plan whose planes end anywhere, every passenger
rides a *chain*: legs of the plan that carry it, the first leaving $C_I$, each later one leaving where
the previous one arrived and no earlier, all landing in central cities except the last, which arrives in
$C_G$. (b) If the plan has no central flight, every passenger rides a leg $C_I \to x$ and then a leg $x
\to C_G$ that leaves no earlier than the first one arrives.

*Lean:* `ToGoal`, `exists_chain`, `Feasible.exists_chains` (ConverseTri.lean);
`FeasibleAnywhere.exists_chains`, `ToGoal.dst_ne_ci` (Bridge.lean); `exists_transfer_pw` (a route),
`FeasibleAnywhere.exists_transfer`, `Feasible.exists_transfer` (a plan) (DominationAll.lean).

*Proof.* (a) By item 3 of Definition 1.2, which the variant keeps, the legs carrying the passenger form
a route from $C_I$ that ends in $C_G$. It leaves $C_I$ at least once. Take its last departure from $C_I$
and the legs after it up to the first arrival in $C_G$. None of them arrives in $C_I$, since the route
would then leave $C_I$ again, so all but the last land in central cities. (b) Without central flights,
the leg after the first leg $C_I \to x$ of the chain of (a) leaves $x$ for a hub, which by (a) is
$C_G$. $\square$

**Lemma 3.3 (counting).** In a feasible plan, $2t \le \sum_k h_k + p$, where $h_k$ is the number of hub
arrivals (segments) of plane $k$.

*Lean:* `ciDepartures_add_cgArrivals`, `PlaneFeasible.ciDepartures_add_cgArrivals`,
`Feasible.le_ciDepartures`, `Feasible.le_cgArrivals`, `Feasible.le_sum_hubArrivals` (PlanBounds.lean).

*Proof.* Along a route from $x$, $\#\{\text{departures from } C_I\} + \#\{\text{arrivals in } C_G\} +
[\text{it ends in } C_I] = \#\{\text{hub arrivals}\} + [x = C_I]$, by induction on the legs: a leg from
$a$ to $b$ adds $[a = C_I] + [b = C_G]$ to the left side and changes the indicator by $[b = C_I] - [a =
C_I]$, a total of $[b \text{ is a hub}]$. For a feasible plane this reads $\#\text{dep}_{C_I} +
\#\text{arr}_{C_G} = h_k + 1$. The route of each passenger starts with a departure from $C_I$ and ends
with an arrival in $C_G$, and a leg carries one passenger, so the plan has at least $t$ departures from
$C_I$ and at least $t$ arrivals in $C_G$. Summing over the planes, $2t \le \sum_k (h_k + 1)$. $\square$

**Lemma 3.4 (segment durations).** (a) A feasible plane has a multiset $Z$ of central cities with $|Z|$
equal to its number of hub arrivals, $2e(Z)$ at most its end time, and $c(Z)$ at most its landing cost.

(b) Assume (S) and (H). The route of a feasible plane is the concatenation of its segments, one per hub
arrival; each lands in at least one central city and flies at least $2d_y$ for every central city $y$ it
lands in. A chain (Lemma 3.2(a)) ends at least $d_y$ after any of its legs arrives in a central city
$y$.

(c) On a route without central flights, every visit lasts its role weight, and the visits of a route
from a hub whose legs all arrive by $M$ last at most $M$ in total.

*Lean:* (a) `PlaneFeasible.exists_segments_emin` (PlanBounds.lean); (b) `segment_bound`,
`PlaneFeasible.exists_segments_tri` (TriSegments.lean), `ToGoal.add_d_le_endTime`, `ToGoal.arr_add_d_le`
(Bridge.lean); (c) `Node.w_eq` (SchedBuild.lean), `TChain.sum_w_le` (Rewire.lean).

*Proof.* (a) No flight joins the hubs, so a segment starts with a leg from a hub into a central city $a$
and ends with a leg from a central city $b$ into a hub. These last at least $e_a$ and $e_b$, so the
segment flies at least $e_a + e_b \ge 2\min(e_a, e_b)$. Put into $Z$ the one of $a, b$ with the smaller
$e$, one per segment. Different segments have different legs, so these are distinct landings of the
plane, and $c(Z)$ is at most its landing cost. The legs follow one another from time 0, so their
durations sum to at most the end time.

(b) Cut the route after every hub arrival. Along a segment from a hub, let $w$ be the current central
city. The part flown so far lasts at least $d_w$, and adding $d_w$ to it gives at least $2d_x$ for every
central city $x$ visited so far. Both hold after the first leg, which lasts $d_w$ under (S). A central
leg from $i$ to $j$ keeps them: the first since $d_j \le d_i + d_c(i, j)$, the second since $d_i \le
d_c(i, j) + d_j$, by (H). The last leg, from $w$ to a hub, lasts $d_w$ under (S). For the chain, by
induction from its end: its last leg, from $y$ to $C_G$, lasts $\bar d_y = d_y$; a central leg from $y$ to
$y'$ followed by a part lasting at least $d_{y'}$ lasts at least $d_c(y, y') + d_{y'} \ge d_y$, by (H).
Every leg of the chain departs no earlier than the previous one arrives.

(c) A visit at $x$ flies a hub leg into $x$, of duration $d_x$ from $C_I$ and $\bar d_x$ from $C_G$, and
one out of $x$, of duration $d_x$ to $C_I$ and $\bar d_x$ to $C_G$. The legs of a route follow one
another, so their durations sum to at most the last arrival. $\square$

**Lemma 3.5 (relaxation).** Let $p \le t$. Every feasible plan with cost $C$ and makespan $M$ has
non-empty multisets $Y_1, \dots, Y_p$ with $\sum_k |Y_k| = s$, $c(Y_1 + \dots + Y_p) \le C$ and
$2e(Y_k) \le M$ for every $k$; under (S), $e = d$. Hence $C \ge L_e(\lfloor M/2\rfloor)$, where
$L_e(T)$ is the least $\sum_k G_e[m_k][T]$ over $m_1, \dots, m_p \ge 1$ with $\sum_k m_k = s$ ($\infty$ if
none). Nothing is assumed on central flights.

*Lean:* `Network.emin`, `Network.emin_eq_of_sym`, `exists_trim`, `Feasible.exists_relaxation_emin`,
`Feasible.exists_relaxation` (PlanBounds.lean); `relaxCost`, `relaxCost_oneplane_le_totalCost`,
`Feasible.relaxCost_le_planCost` (Relaxation.lean).

*Proof.* Lemma 3.4(a) gives each plane $k$ a multiset $Z_k$ with $|Z_k| = h_k \ge 1$ (a feasible plane
ends in $C_G$), $2e(Z_k)$ at most its end time, hence at most $M$, and $c(Z_k)$ at most its landing
cost. By Lemma 3.3, $\sum_k |Z_k| \ge s \ge p$. Remove landings from groups with at least two until
$s$ remain; the groups $Y_k \le Z_k$ stay non-empty, $2e(Y_k) \le M$, and $\sum_k c(Y_k) \le \sum_k
c(Z_k) \le C$. The integer $e(Y_k)$ is at most $\lfloor M/2\rfloor$, so $c(Y_k) \ge G_e[|Y_k|][\lfloor
M/2\rfloor]$, and the sizes $|Y_k|$ are among those $L_e$ minimises over. $\square$

**Proposition 3.6 (lower bounds).** Let $p \le t$. Every feasible plan costs at least $s\,c_{\min}$.
Under (S) and $1 \le p$, every feasible plan has makespan at least $2d_{\min}\lceil s/p\rceil$.

*Lean:* `minOf`, `exists_ceil_le_card`, `Feasible.minOf_le_cost_emin`, `Feasible.minOf_le_cost`,
`Feasible.minOf_le_makespan` (Checker.lean).

*Proof.* The groups of Lemma 3.5 have $s$ landings in all, each costing at least $c_{\min}$. Under
(S), some $Y_k$ has at least $\lceil s/p\rceil$ landings, each of duration at least $d_{\min}$, and
$2\delta(Y_k) \le M$. $\square$

**Proposition 3.7 (work bound).** A *potential* is a family of natural numbers $\varphi_1, \dots,
\varphi_n$ and $\Phi$ such that, for all central cities $i, j$,
$$\varphi_i \le d_i,\qquad \Phi \le \varphi_i + \bar d_i,\qquad \varphi_i \le \Phi + \bar d_i,\qquad
\varphi_i \le \varphi_j + d_c(i, j),\qquad \varphi_j \le \varphi_i + d_c(i, j).$$
With the value $0$ in $C_I$, $\varphi_i$ in $i$ and $\Phi$ in $C_G$, it changes by at most the duration of
the flight along every flight, in both directions. Nothing else is assumed on central flights.

(a) For every potential, every feasible plan with makespan $M$ satisfies $t\,\Phi \le p\,\lfloor (M +
\Phi)/2\rfloor$. Hence $2t\,\Phi \le p\,(M + \Phi)$ and, if $1 \le p \le t$, $M \ge \lceil s\,\Phi/p\rceil$.
The same holds for every plan whose planes end anywhere if moreover $\varphi_i \le \Phi$ for all $i$.
For every potential, $\Phi$ is at most the total duration of every list of flights that forms a route
from $C_I$ ending in $C_G$.

(b) Let $\Phi \le d_i + \bar d_i$ for all $i$. Under (H), $\varphi_i = \min(d_i, \Phi)$ and $\Phi$ form a
potential. Under (H) for the durations to $C_G$, that is $\bar d_j \le \bar d_i + d_c(i, j)$ and $\bar d_i
\le d_c(i, j) + \bar d_j$ for all central $i, j$, so do $\varphi_i = \Phi - \min(\bar d_i, \Phi)$ and
$\Phi$. Both have $\varphi_i \le \Phi$. So under either assumption, in particular under (T), every
feasible plan and every plan whose planes end anywhere satisfies $2t\,\Phi \le p\,(M + \Phi)$, and, if
$1 \le p \le t$, has makespan at least
$$W = \Big\lceil \frac{s\,\min_i (d_i + \bar d_i)}{p} \Big\rceil .$$

(c) On the instance of Example 5.10, $W = 8$, the makespan of the plan of that example: no feasible plan
of that instance is faster than 8.

*Lean:* `Network.IsPotential`, `locPot`, `legRise`, `legFall`, `locPot_add_riseSum`,
`Network.IsPotential.legRise_add_legFall_le`, `Network.IsPotential.le_durSum`, `sum_paxLegs_le`,
`work_bound_div_of_routes`,
`Feasible.work_bound_div`, `Feasible.work_bound`, `Feasible.work_bound_ceil`,
`FeasibleAnywhere.work_bound_div`, `FeasibleAnywhere.work_bound`, `FeasibleAnywhere.work_bound_ceil`,
`Network.ATriHubGoal`, `Network.ATriHub.isPotential`, `Network.ATriHubGoal.isPotential`,
`Feasible.work_bound_hub`, `Feasible.work_bound_goal`, `Feasible.work_bound_hub2`,
`FeasibleAnywhere.work_bound_hub`, `FeasibleAnywhere.work_bound_goal`, `workBound`,
`Feasible.workBound_le_makespan`, `FeasibleAnywhere.workBound_le_makespan` (WorkBound.lean);
`Shuttle.makespan_ge`, `Shuttle.fastest_makespan` (Counterexamples.lean).

*Proof.* (a) Write $\psi$ for the potential of a location. Along a leg from $a$ to $b$ it *rises* by
$\max(\psi(b) - \psi(a), 0)$ and *falls* by $\max(\psi(a) - \psi(b), 0)$. One of the two is $0$, and
their sum is at most the duration of the leg: the leg is a flight, no flight joins the two hubs, and the
five inequalities bound the change of $\psi$ along the flights between $C_I$ and $i$, between $i$ and
$C_G$, and from $i$ to $j$. Along a route from $x$ that ends in $y$, $\psi(x)$ plus the rises is $\psi(y)$
plus the falls, by induction on the legs. The legs that carry a passenger form, in some order, a route
from $C_I$ that ends in $C_G$, so they rise by at least $\Phi$ in all. A leg carries at most one
passenger, so the legs of the plan rise by at least $t\,\Phi$ in all. The legs of plane $k$ form a route
from $C_I$ that ends in $C_G$, or, in the variant, in a location of potential at most $\Phi$: their
rises $R_k$ and falls $B_k$ satisfy $R_k \le \Phi + B_k$. They are flown one after the other from time
0, so $R_k + B_k \le F_k \le M$. Hence $2R_k \le M + \Phi$, $R_k \le \lfloor (M + \Phi)/2\rfloor$, and
$t\,\Phi \le \sum_k R_k \le p\,\lfloor (M + \Phi)/2\rfloor$. Doubling gives $2t\,\Phi \le p\,(M + \Phi)$,
that is $s\,\Phi \le p\,M$, so $M \ge \lceil s\,\Phi/p\rceil$ when $p \ge 1$. Last, a route of flights
from $C_I$ that ends in $C_G$ rises by at least $\Phi$, and its rises are at most its durations.

(b) Let $\varphi_i = \min(d_i, \Phi)$. Then $\varphi_i \le d_i$, $\varphi_i \le \Phi$, and $\Phi \le
\varphi_i + \bar d_i$ since $\Phi \le d_i + \bar d_i$. For $\varphi_i \le \varphi_j + d_c(i, j)$: if $\Phi
\le d_j$ the right side is at least $\Phi$; otherwise it is $d_j + d_c(i, j) \ge d_i$, by (H). The last
inequality is symmetric, with the other half of (H). Let now $\varphi_i = \Phi - \min(\bar d_i, \Phi)$.
Then $\varphi_i \le \Phi$, $\Phi \le \varphi_i + \bar d_i$, and $\varphi_i \le d_i$ since $\Phi \le d_i +
\bar d_i$; and $\varphi_i$ and $\varphi_j$ differ by at most $|\bar d_i - \bar d_j| \le d_c(i, j)$, by (H)
for the durations to $C_G$. (T) is the conjunction of the two assumptions (Definition 1.8). Then (a)
applies with $\Phi = \min_i (d_i + \bar d_i)$.

(c) The instance satisfies (AΔ), hence (H) (Lemma 1.5); $\min_i (d_i + \bar d_i) = 4$, $s = 4$ and $p =
2$, so $W = 8$, and the plan of Example 5.10 is feasible with makespan 8. $\square$

In (a), a larger $\Phi$ gives a stronger bound, and no potential has a $\Phi$ above the length of the
shortest route from $C_I$ to $C_G$. The first inequality of (a) rounds down per plane, before the sum
over the planes. Under (A1-NS), or under (T) for aligned durations, the bounds of §5 hold as well; (b)
needs neither, and applies to the instance of Example 5.10, whose two cities are crossed. The solver
knows the central table, which it requires to be symmetric ($d_c(i, j) = d_c(j, i)$), so it takes
$\Phi$ the length of the shortest route from $C_I$ to $C_G$ and $\varphi_i$ that of the shortest route
from $C_I$ to $i$, capped at $\Phi$, and tests the inequalities of (a) on them before it uses the bound.
Lean proves (a) for every potential, and (b); for a symmetric table it also proves that $\varphi_i =
\min(\delta_i, \Phi)$ is a potential whenever $\delta_i \le d_i$, $\delta_j \le \delta_i + d_c(i, j)$
and $\Phi \le \delta_i + \bar d_i$ for all $i$ and $j$ (`Network.isPotential_of_symm`, WorkBound.lean).
These are the inequalities that the lengths of the shortest routes satisfy; no shortest route is
defined in Lean, so that step is not formalised. Nothing is claimed here for a table that is not
symmetric: a potential must satisfy $|\varphi_i - \varphi_j| \le d_c(i, j)$ for both orders of every
pair. A certificate does not hold the table, so its kind `work` uses (b) (Theorem 8.9). Under the hub
triangles, through $C_I$ or through $C_G$, the largest value $\Phi$ of a potential is $\Phi_0 = \min_x (d_x +
\bar d_x)$, the symbol of Proposition 3.9 and Theorem 5.22: (b) gives a potential with that value, and the
route $C_I \to x \to C_G$ bounds every $\Phi$ by $d_x + \bar d_x$.

**Proposition 3.8 (price bound).** Fix a level $M$, *prices* $\mu(a, b) \in \mathbb N$ on the flights
and a denominator $q \in \mathbb N$. The *weight* of a flight $a \to b$ is $w(a, b) = q\,c(b) - \mu(a,
b) \in \mathbb Z$, where $c(b)$ is the landing cost at $b$, $0$ at a hub. A *walk bound* up to $M$ for
the weights $w$ is a family $V(\tau, x) \in \mathbb Z \cup \{+\infty\}$, over the times $\tau$ and the
locations $x$, such that
$$V(0, C_I) \le 0,\qquad V(\tau + 1, x) \le V(\tau, x)\ \text{ if } \tau < M,\qquad V(\tau + \delta, b)
\le V(\tau, a) + w(a, b)$$
for every flight $a \to b$, of duration $\delta$, and every $\tau$ with $\tau + \delta \le M$. A *route
bound* for the prices is a family $\rho(x) \in \mathbb Z$ such that $\rho(C_I) \le 0$ and $\rho(b) \le
\rho(a) + \mu(a, b)$ for every flight $a \to b$. Nothing is assumed on central flights, and flights may
last 0.

(a) Let $V$ be a walk bound up to $M$ for the weights $w$, $\rho$ a route bound for $\mu$, and $v$ an
integer with $v \le V(M, C_G)$. Every feasible plan with cost $C$ and makespan at most $M$ satisfies
$$p\,v + t\,\rho(C_G) \le q\,C,$$
and so, if $q \ge 1$, $C \ge \lceil (p\,v + t\,\rho(C_G))/q\rceil$.

(b) If every flight of a network $N$ is a flight of a network $N'$ that lasts at most as long, every
walk bound of $N'$ is a walk bound of $N$; in particular if $N'$ has the hub durations of $N$ and a
central table $d'_c \le d_c$. Every network on the same cities has the same flights, hence the same
route bounds. (T) holds iff $d_c(i, j) \ge \max(|d_i - d_j|, |\bar d_i - \bar d_j|)$ for all central $i,
j$, and this least table satisfies (T). So a walk bound and a route bound of the network with the
least table give the bound of (a) for every central table under (T).

(c) Let $V$ be a walk bound up to $M$ for the weights $-\mu$ (no landing cost) and $\rho$ a route bound
for $\mu$. If $p\,v + t\,\rho(C_G) > 0$ for an integer $v \le V(M, C_G)$, every feasible plan has
makespan above $M$. If $p \ge 1$ and a walk bound up to $M$, for any weights, has $V(M, C_G) = +\infty$,
every feasible plan has makespan above $M$.

(d) On the instance of Example 5.10, for every central table under (T), every feasible plan of
makespan at most 9 costs at least 15. If moreover the flight $2 \to 1$ lasts 2, $(15, 8)$ is a point of
the front.

*Lean:* `priceWeight`, `legWeight`, `legPrice`, `landCost_eq_locCost`, `sum_legWeight_priceWeight`,
`Network.IsWalkBound`, `Network.IsWalkBound.wait_le`, `Network.IsWalkBound.route_le`,
`Network.IsWalkBound.le_planeSum`, `Network.IsRouteBound`, `Network.IsRouteBound.route_le`,
`Feasible.route_bound_le`, `Feasible.price_bound`, `int_ceil_div_le_of_le_mul`,
`Feasible.price_bound_ceil`, `Network.IsWalkBound.mono`, `Network.IsWalkBound.of_dc_le`,
`Network.duration_isSome`, `Network.IsRouteBound.of_network`, `Network.triLower`,
`Network.aTriHub2_iff_triLower_le`, `Network.triLower_aTriHub2`, `Feasible.price_bound_hub2`,
`Feasible.walkBound_ne_top`, `Feasible.lt_makespan_of_top`, `Feasible.lt_makespan_of_price`
(PriceBound.lean); `locCost` (Graph.lean); `Shuttle.prices9`, `Shuttle.walkBound9`,
`Shuttle.routeBound9`, `Shuttle.walkBound9_isWalkBound`, `Shuttle.routeBound9_isRouteBound`,
`Shuttle.cost_ge_of_makespan_le`, `Shuttle.front_point` (Counterexamples.lean).

*Proof.* (a) By induction on $\sigma$, $V(\sigma, x) \le V(\tau, x)$ whenever $\tau \le \sigma \le M$.
Along a route of flights from $x$ at time $\tau$ that ends by $M$, $V$ at its end time and end location
is at most $V(\tau, x)$ plus the weights of its legs, by induction on the legs: a leg from $a$ to $b$
leaves at $\tau' \ge \tau$ and arrives at $\tau' + \delta \le M$, so $V(\tau' + \delta, b) \le V(\tau', a)
+ w(a, b) \le V(\tau, x) + w(a, b)$ when $a = x$. The legs of plane $k$ form a route from $C_I$ at time
0 that ends in $C_G$ at its end time $F_k \le M$, so $v \le V(M, C_G) \le V(F_k, C_G) \le V(0, C_I) +
\sum w \le \sum w$, the sum over its legs, and $\sum w$ is $q$ times its landing cost minus the prices of
its legs. Summing over the planes, $p\,v \le q\,C - \Pi$, where $\Pi$ is the sum of the prices of all
the legs of the plan. In the same way, along a route $\rho$ at its end is at most $\rho$ at its start
plus the prices of its legs. The legs that carry a passenger form, in some order, a route from $C_I$
that ends in $C_G$, so their prices sum to at least $\rho(C_G) - \rho(C_I) \ge \rho(C_G)$. A leg carries
at most one passenger and the prices are natural numbers, so $\Pi \ge t\,\rho(C_G)$. Hence $p\,v +
t\,\rho(C_G) \le q\,C$. If $q \ge 1$, the integer $C$ is at least $\lceil (p\,v + t\,\rho(C_G))/q\rceil$.

(b) The first two conditions on a walk bound do not involve the flights. For a flight $a \to b$ of $N$
of duration $\delta$, let $\delta' \le \delta$ be its duration in $N'$; if $\tau + \delta \le M$, then
$V(\tau + \delta, b) \le V(\tau + \delta', b) \le V(\tau, a) + w(a, b)$, by waiting and by the condition in
$N'$. With the same hub durations, the hub flights last as long in both networks and the central ones
at most as long. A route bound involves only which ordered pairs of locations are flights: all but the
pairs of hubs, in every network. (T) is the four inequalities $d_c(i, j) \ge d_j - d_i$, $d_i - d_j$,
$\bar d_j - \bar d_i$ and $\bar d_i - \bar d_j$ (Definition 1.8), that is $d_c(i, j) \ge \max(|d_i - d_j|,
|\bar d_i - \bar d_j|)$. The network with the least table has the hub durations of the instance, so it
satisfies (T), and (a) applies to the instance with its walk and route bounds.

(c) The weights $-\mu$ are those of (a) with $q = 0$, so (a) gives $p\,v + t\,\rho(C_G) \le 0$ for every
feasible plan of makespan at most $M$. For the last claim, the legs of the first plane give $V(M, C_G)
\le \sum w < +\infty$, as in (a).

(d) The prices are 6 on $C_I \to 1$, 12 on $C_I \to 2$, 7 on $1 \to 2$, 7 on $1 \to C_G$, 1 on $2 \to C_G$,
and 0 on the other flights, with $q = 1$. The least table that (T) allows is $d'_c(1, 2) = d'_c(2, 1) =
2$ and $d'_c(i, i) = 0$; on it the kernel checks every inequality of a walk bound up to 9 with $V(9, C_G)
= -12$, and of the route bound $\rho = 0, 6, 12, 13$ at $C_I$, 1, 2 and $C_G$. By (a) and (b), every
feasible plan of makespan at most 9 costs at least $2 \cdot (-12) + 3 \cdot 13 = 15$. The plan of Example
5.10 has cost 15 and makespan 8 when the flight $2 \to 1$ lasts 2. A feasible plan of cost at most 15 and
makespan at most 8 has makespan at least $W = 8$ by Proposition 3.7(b), since (T) implies (H), so its
makespan is 8 and its cost at least 15. $\square$

The inequalities are verified, not computed: $V$ and $\rho$ may come from any method, for instance a
dynamic program over the times with Bellman–Ford rounds inside a time for the flights of duration 0,
and shortest routes for the prices. The bound of (a) is a Lagrangian bound: each plane pays the
landing costs of its walk minus the prices of its flights, and each passenger the prices of a route.
The walk bound keeps the times of the planes, the route bound drops those of the passengers, so it
does not see a passenger that waits for its plane. Lemma 3.5 keeps one landing per segment of a plane
and does not use the central table; at level 9 on the instance of Example 5.10, it gives $L_e(4) = 4$:
at least $s\,c_{\min} = 4$, and two landings in city 2 per plane have $2e(Y_k) = 4 \le 9$ and cost 2.
The prices of (d) are the duals of a linear relaxation; `doc/theory/checks/price_bound.py` computes
such prices and checks the bound against the least cost of a plan. The solver finds prices by a linear
program, whose optimum is the best bound of (a) at the level, and by supergradient ascent where the
program stops at its work limit; a certificate states them in the kind `price` (Theorem 8.10).

**Proposition 3.9 (the work bound rounded per plane).** Let $\Phi_0 = \min_i (d_i + \bar d_i)$ and
$$W^+ = 2\Big\lceil \frac{t\,\Phi_0}{p} \Big\rceil - \Phi_0 .$$
(a) Assume (H), or (H) for the durations to $C_G$, as in Proposition 3.7(b), and $p \ge 1$. Every
feasible plan has makespan at least $W^+$. (b) Let $1 \le p \le t$, and let $W = \lceil s\,\Phi_0/p
\rceil$ be the bound of Proposition 3.7(b). Then $W \le W^+ \le W + 1$.

*Lean:* `le_ceil_div_mul`, `ceil_div_mul_lt`, `workBoundPlus`, `Feasible.workBoundPlus_le_makespan`,
`workBound_le_workBoundPlus`, `workBoundPlus_le_workBound_succ` (Guarantees.lean).

*Proof.* (a) By Proposition 3.7(a) for a potential of Proposition 3.7(b) with $\Phi = \Phi_0$, a
feasible plan with makespan $M$ has $t\,\Phi_0 \le p\,\lfloor (M + \Phi_0)/2\rfloor$. So the integer
$\lfloor (M + \Phi_0)/2\rfloor$ is at least $u = \lceil t\,\Phi_0/p\rceil$, and $M + \Phi_0 \ge 2u$.

(b) $u$ is the integer with $t\,\Phi_0 \le u\,p < t\,\Phi_0 + p$, and $W$ the one with $s\,\Phi_0 \le
W\,p < s\,\Phi_0 + p$. As $s\,\Phi_0 = 2t\,\Phi_0 - p\,\Phi_0 \le (2u - \Phi_0)\,p$, $W \le 2u - \Phi_0
= W^+$. As $W\,p + p\,\Phi_0 \ge 2t\,\Phi_0 > (2u - 2)\,p$, $W + \Phi_0 + 2 > 2u$, that is $W^+ \le W +
1$. $\square$

$W$ rounds once, after the sum over the planes; $W^+$ rounds the rise of each plane, which is a whole
number, before the sum. The kind `work` of a certificate checks $W$ (Theorem 8.9), not $W^+$. In Lean,
(a) holds for every $p$ and (b) for every $p \ge 1$, with $W$ written $\lceil (2t - p)\,\Phi_0/p\rceil$
and the subtractions truncated at 0.

## 4. Symmetric front

**Theorem 4.1 (achievability).** Assume (S) and $p \le t$. For every central table, every admissible
partition $X_1, \dots, X_p$ with $|X| = 2t - p$ is flown by a feasible plan whose planes land exactly at
the groups (up to relabelling the planes), of cost $c(X)$ and makespan $2\max_k \delta(X_k)$.

*Lean:* `Admissible.exists_plan`, `admissiblePoints_subset_achievable` (Achievability.lean).

*Proof.* Take a link forest (Lemma 2.6) and label the planes by its trees. A link at $i$ from a parent
$u$ to a child $v$ will carry a passenger: $u$ drops it in $i$ (a visit $B$), and $v$ picks it up (a
visit $\bar B$). Every plane $k$ flies, from time 0:

1. its drop-offs, one per child link: $C_I \to b \to C_I$, carrying a new passenger from $C_I$ and
   leaving it in $b$;
2. its free landings, an odd number by (F2), as crossings $A, \bar A, \dots, A$: each $A$ carries a new
   passenger from $C_I$ to $C_G$, each $\bar A$ flies empty;
3. if it has a parent link at $i$: $C_G \to i \to C_G$, leaving $i$ once the passenger dropped there
   by its parent has arrived, and carrying it to $C_G$.

Every leg departs as soon as the plane arrives, except the last leg of a pick-up. Under (S) every visit
at $x$ lasts $2d_x$ (Lemma 3.4(c)), so plane $k$ flies exactly $2\delta(X_k)$. Plane $u$'s drop-off at
$i$ reaches $i$ by $2\delta(X_u) - d_i$, since it comes before $u$'s crossings. Its child $v$ reaches
$C_G$ after its drop-offs and crossings, at $2\delta(X_v) - 2d_i$, and $i$ at $2\delta(X_v) - d_i$; it
leaves $i$ at the later of that time and the drop-off's arrival, and is back by $\max(2\delta(X_v),
2\delta(X_u))$. So every plane ends by $2\max_k \delta(X_k)$, and the plane of largest load ends exactly
then.

*Passengers.* Let the forest have $N$ links. The free landings number $s - 2N$, and each plane makes one
more $A$ than $\bar A$, so there are $(s - 2N + p)/2 = t - N$ crossings $A$. These and the $N$
drop-offs carry $t$ distinct passengers out of $C_I$, each delivered to $C_G$ by its $A$ or by the
pick-up linked to its drop-off, which leaves no earlier than the drop-off arrives. The plan flies no
central flight, every route ends in $C_G$, and the central landings of plane $k$ are its group. $\square$

**Lemma 4.2 (adding a plane).** An admissible partition of $q$ planes with $2t - q$ landings, $t \ge q +
1$, gives an admissible partition of $q + 1$ planes with $2t - q - 1$ landings, taken among the old
ones (a sub-multiset, so of no larger cost for every cost function), and loads bounded by every bound
on the old loads. Repeating, it gives one of $p$ planes for every $q \le p \le t$.

*Lean:* `Admissible.addPlane`, `Admissible.addPlane_of_size`, `Admissible.addPlanes` (AddPlane.lean);
`Admissible.addPlanes_le` (Bridge.lean).

*Proof.* Here $|X| = 2t - q \ge q + 2$. Fix a parity matrix. By Lemma 2.4, $f_k := |X_k| - |\eta_k|$
is odd and at least 1. Call *free* the $f_k$ copies in $X_k$ beyond one copy of each city of $\eta_k$.

*Some $f_k \ge 3$.* Remove two free landings $y, y'$ from $X_k$ and give the new plane the group $\{y\}$
with $\eta = \emptyset$. (h1)–(h3) still hold, $|X_k| - 2 \ge |\eta_k| + 1$, $d_y \le \delta(X_k)$, and
the cost drops by $c_{y'}$.

*Every $f_k = 1$.* Then $\sum_k |\eta_k| = |X| - q \ge 2$, so some city $i$ lies in $\eta_u$ and $\eta_v$
for planes $u \ne v$, by (h3). Remove one copy of $i$ from $X_u$ and from $X_v$ and remove $i$ from
$\eta_u$ and $\eta_v$, and give the new plane $\{i\}$ with $\eta = \emptyset$. The rows and the sizes of
$u$ and $v$ drop by one, the column of $i$ by two, $d_i \le \delta(X_u)$, and the cost drops by $c_i$.
In both cases the new plane takes one of the two removed landings, so the new landings are among the
old ones. $\square$

**Lemma 4.3 (shrinking).** If $X$ is admissible with at least $s$ landings, $p \le s$ and $s \equiv p
\pmod 2$, some admissible $Y$ with $Y_k \le X_k$ for every $k$ has exactly $s$ landings. In particular two
landings can be removed when $|X| \ge p + 2$.

*Lean:* `Admissible.exists_shrink`, `IsParityWitness.exists_shrink_step` (Shrink.lean);
`Admissible.exists_remove_two` (TriSegments.lean).

*Proof.* By Lemma 2.4, $|X| \equiv p \equiv s$. While $|X| > s$, so $|X| \ge p + 2$, remove two
landings as in the two cases of the proof of Lemma 4.2, without creating a plane: two free landings of
a plane with $f_k \ge 3$, or one copy of a city $i$ from two planes whose sets $\eta$ contain it. Both
keep a parity matrix. $\square$

**Theorem 4.4 (converse under (S) and (H)).** Assume (S), (H) and $p \le t$. If every plane flies a
route from $C_I$ at time 0 to $C_G$ (items 1 and 2 of Definition 1.2) and every passenger rides a chain
(Lemma 3.2(a)) of legs of the plan, then some admissible partition $X_1, \dots, X_p$ has $|X| = 2t - p$,
$c(X)$ at most the plan's cost and $2\delta(X_k) \le F_k$ for every plane. Moreover $X \le \mathcal L$,
where $\mathcal L$ is the multiset of the plan's *central landings*, with one copy of city $i$ for every
leg that lands in $i$: the partition uses every city at most as often as the plan lands there. So $X$
does not depend on the costs, and $c(X) \le c(\mathcal L)$, the plan's cost, for every cost function
$c$. In particular every feasible plan of makespan $M$ gives such a partition, with $2\delta(X_k) \le
F_k \le M$.

*Lean:* `exists_admissible_of_chains`, `exists_merge`, `PlaneFeasible.durSum_le_planMakespan`,
`Feasible.exists_admissible_hub` (ConverseTri.lean); `TriCore.exists_tjoin`, `TriCore.exists_init`,
`TriCore.Inv.step`, `TriCore.Inv.exists_final`, `TriCore.exists_selection`, `exists_admissible_of_blocks`
(TriCore.lean); `planLandings`, `planCost_eq_cost_planLandings` (Converse.lean). Corollaries:
`Feasible.exists_admissible_ATri` under (AΔ) and `Feasible.exists_admissible_A1_flightTime` under (A1)
(ConverseTri.lean).

*Proof.* By Lemma 3.4(b), the route of plane $k$ is the concatenation of its $\sigma_k \ge 1$ segments,
each landing at least once and flying at least $2d_x$ for each central city $x$ it lands in. A *block*
will be a segment, or two segments of one plane merged; $R(\gamma)$ is the largest $d_x$ over the
landings $x$ of block $\gamma$, and $\gamma$ flies at least $2R(\gamma)$. Fix in every block a landing
$z(\gamma)$ in a city of duration $R(\gamma)$.

*Step 1: classes and merges.* Two planes *share* if they land in a common central city; the *classes*
are the classes of the equivalence relation this generates. Assign every passenger to the plane of the
first leg of its chain. The chain stays in the class of that plane: two consecutive legs of the chain
meet in a central city $y$, the plane of the first lands in $y$, and the plane of the second leaves $y$,
so its route, which starts in $C_I$, has landed in $y$ before. Let a class $K$ have $q_K$ planes,
$\sigma_K$ segments and $t_K$ passengers. The first legs of their chains are distinct departures from
$C_I$ of planes of $K$, and their last legs distinct arrivals in $C_G$ of planes of $K$. By the identity
of the proof of Lemma 3.3, a plane has $\sigma_k + 1$ such departures and arrivals in all, so $2t_K \le
\sigma_K + q_K$. In every class with $\sigma_K + q_K$ odd, some plane has $\sigma_k \ge 2$ (otherwise
$\sigma_K + q_K = 2q_K$): merge two of its segments into one block. Let $m_k \ge 1$ be the number of
blocks of plane $k$. In every class, $m_K + q_K$ is now even, and so is the number of planes of $K$ with
$m_k$ even, which has the parity of $\sum_{k \in K} (m_k + 1)$. A class loses a block only if $\sigma_K
+ q_K \ge 2t_K + 1$, so $\sum_k m_k + p \ge 2t$.

*Step 2: ends from a $\mathcal T$-join.* Let $\mathcal T$ be the set of planes with an even number of
blocks; every class contains an even number of them. Pair them up within each class, and join each pair
by a path: a sequence of planes from one to the other, consecutive ones landing in a common city, with
one landing of each taken at that city. Add up these paths over $\mathbb Z/2$: the landings taken an odd
number of times form a set $J$ in which every plane of $\mathcal T$ has an odd number of landings, every
other plane an even number, and every city an even number. Each landing of $J$ *pays an end* of its own
block, at its city. These ends satisfy the invariant:

* (i) every end of a block $\gamma$ is at a city of duration at most $R(\gamma)$;
* (ii) every city has an even number of ends;
* (iii) a plane has an odd number of ends iff it has an even number of blocks;
* (iv) no landing $z(\gamma)$ pays an end of a block other than $\gamma$.

*Step 3: re-pairing.* While some block $\gamma$ has two ends, choose two of them, $e_1$ and $e_2$, with
$e_1 \ne z(\gamma)$ and $d(e_1) \le d(e_2)$ (if one of them is $z(\gamma)$, it is $e_2$, and (i) gives
the inequality). By (ii) the city of $e_2$ has another end $e_3$, of a block $\gamma_3$. If $\gamma_3 =
\gamma$, delete the ends $e_2$ and $e_3$. Otherwise delete $e_2$ and $e_3$, and let $e_1$ pay an end of
$\gamma_3$ instead of $\gamma$, at its own city. (i) holds, as $d(e_1) \le d(e_2) = d(e_3) \le
R(\gamma_3)$. (ii) holds: the city of $e_2$ loses two ends, the city of $e_1$ none. (iii) holds: the
plane of $\gamma$ loses two ends and the plane of $\gamma_3$ trades $e_3$ for $e_1$ (or, if it is the
same plane, loses two). (iv) holds: if $e_1 = z(\gamma')$, then $\gamma' = \gamma$ by (iv), which the
choice of $e_1$ excludes. Each step removes two ends, so eventually every block has at most one end.

*Step 4: selection.* A block with an end takes the city of its end and the end's landing; a block
without one takes the city of $z(\gamma)$ and $z(\gamma)$ itself. These landings are distinct: a
landing pays at most one end, different blocks have different landings, and by (iv) a $z(\gamma)$ taken
by $\gamma$ pays no end of another block. Plane
$k$'s group $X_k$ consists of the cities taken by its blocks, so $|X_k| = m_k$. By (i), $\delta(X_k)
\le \sum_\gamma R(\gamma)$ over the blocks of $k$, hence $2\delta(X_k) \le F_k$. The taken landings are
distinct central landings of the plan, each in the city its block takes, so $X \le \mathcal L$, and
$c(X) \le c(\mathcal L)$, the plan's cost, for every $c$. Let $\tilde h_{k,y}$ be the number
of ends of plane $k$ at city $y$. Each such end is the end of a block of $k$ that takes $y$, so $\tilde
h_{k,y} \le X_k(y)$; $\sum_y \tilde h_{k,y} \equiv |X_k| + 1$ by (iii); and $\sum_k \tilde h_{k,y}$ is
even by (ii). By Lemma 2.2 the partition is admissible.

*Step 5: size.* $|X| = \sum_k m_k \ge 2t - p$, and $|X| \equiv p$ by Lemma 2.4. Lemma 4.3 removes
landings down to exactly $2t - p$; the groups shrink, so $X \le \mathcal L$ and the load bounds remain.
In a feasible
plan, the legs of plane $k$ follow one another from time 0 and end by $M$, so $F_k \le M$. $\square$

By Lemma 1.5 the converse holds under (A1) and under (AΔ). The proof uses no timing: only the
segments, their landings and which planes share which cities.

**Theorem 4.5 (symmetric front, H1).** Assume (S), (H) and $p \le t$. Let $\mathcal P$ be the set of the
points $(c(X), 2\max_k \delta(X_k))$ of the admissible partitions $X$ with $|X| = 2t - p$. For a multiset
$X$, let $M(X)$ be the least $2\max_k \delta(X_k)$ over the admissible partitions of $X$ into $p$ groups
(0 if there is none), and let $\mathcal X$ be the set of the points $(c(X), M(X))$ of the multisets of
$2t - p$ landings that have an admissible partition. Then
$$\mathcal F = \mathrm{Min}\,\mathcal A' = \mathrm{Min}\,\mathcal P = \mathrm{Min}\,\mathcal X.$$

*Lean:* `admissiblePoints`, `multisetPoints`, `minMakespan`, `admissiblePoint_le`,
`minimal_achievable_iff_admissiblePoints_hub`, `minimal_achievableAnywhere_iff_admissiblePoints_hub`,
`minimal_admissiblePoints_iff_multisetPoints`, `minimal_achievable_iff_multisetPoints_hub`,
`FeasibleAnywhere.exists_feasible_le_hub`, `minimal_achievable_iff_anywhere_hub` (Achievability.lean); `FeasibleAnywhere.exists_admissible_hub`,
`cutTri`, `closeTri` (Bridge.lean). Corollaries under (A1) and (AΔ):
`minimal_achievable_iff_multisetPoints`, `minimal_achievable_iff_multisetPoints_ATri`,
`minimal_achievable_iff_anywhere_of_A1`, `minimal_achievable_iff_anywhere_of_ATri` (Achievability.lean).

*Proof.* *$\mathcal F = \mathrm{Min}\,\mathcal P$.* $\mathcal P \subseteq \mathcal A$ by Theorem 4.1,
and every point of $\mathcal A$ is weakly dominated by a point of $\mathcal P$ by Theorem 4.4. Lemma
1.7(a) applies.

*$\mathrm{Min}\,\mathcal A' = \mathcal F$.* A feasible plan is a plan of the variant with the same cost
and makespan, so $\mathcal A \subseteq \mathcal A'$. Take a plan of
the variant, with cost $C$ and makespan $M'$, and a chain for every passenger (Lemma 3.2(a)). Cut every
route after its last leg that belongs to a chain; if that leg lands in a central city $b$ at time $a$,
append an empty leg $b \to C_G$ leaving at $a$. By Lemma 3.4(b) the chain through that leg ends at least
$d_b$ after $a$, by $M'$, so the new leg, which lasts $\bar d_b = d_b$, arrives by $M'$. A route with no
chain leg becomes empty. The chains are kept, the cost does not grow ($C_G$ is free), and the $q \le p
\le t$ planes with a non-empty route now end in $C_G$, with flight times at most $M'$. Theorem 4.4 on
these planes gives an admissible partition over them with $2t - q$ landings, cost at most $C$ and every
$2\delta(X_k) \le M'$, and Lemma 4.2 adds the $p - q$ other planes. Theorem 4.1 flies this partition
with cost at most $C$ and makespan at most $M'$. So every point of $\mathcal A'$ is weakly dominated by a
point of $\mathcal A$, and Lemma 1.7(a) applies.

*$\mathrm{Min}\,\mathcal P = \mathrm{Min}\,\mathcal X$.* A multiset of $\mathcal X$ has finitely many
partitions, so its point is the point of a partition that attains $M(X)$: $\mathcal X \subseteq
\mathcal P$. The point of a partition is weakly dominated by the point of its multiset. Lemma 1.7(a)
applies. $\square$

**Example 4.6 (an optimal plan with extra landings).** Take $n = 1$, $d_1 = \bar d_1 = 1$, $c_1 = 0$,
$t = 5$ and $p = 3$, so $s = 7$, with any central table. The front is $\{(0, 6)\}$, and a feasible plan
with 9 central landings attains $(0, 6)$: every plane flies $C_I \to 1 \to C_G \to 1 \to C_I \to 1 \to
C_G$ from time 0, without waiting; planes 2 and 3 carry a passenger on both crossings $A$, plane 1 on
its first only.

*Lean:* `PropI.cert`, `PropI.cert_check`, `PropI.front`, `PropI.plan9`, `PropI.centralLandings`,
`PropI.plan9_pareto` (Counterexamples.lean).

*Proof.* A certificate of format v1 (§8) lists the single point $(0, 6)$ with a plan and no gap; the
kernel accepts it, so by Theorem 8.2 (all gaps `relaxed`, vacuously) $\{(0, 6)\}$ is the Pareto front for
every central table. The plan above is accepted by the simulator of the checker, hence feasible
(`planOK_feasible`), and the kernel computes its cost 0, its makespan 6 and its 9 central landings.
$\square$

Both papers' Proposition I says that Pareto-optimal plans land exactly $2t - p$ times. By Example 4.6
it holds only in the sense of Theorem 4.5: under (S) and (H), every front point is the point of an
admissible partition of $2t - p$ landings, flown by Theorem 4.1, but other plans may attain it too.

**Example 4.7 ((H) cannot be dropped).** Take $d = \bar d = (2, 3, 9, 11)$, $c = (50, 44, 17, 0)$, $t = 6$
and $p = 3$, so $s = 9$, and the symmetric central table $d_c(1, 2) = 1$, $d_c(1, 3) = 5$, $d_c(1, 4) =
6$, $d_c(2, 3) = 3$, $d_c(2, 4) = 6$, $d_c(3, 4) = 1$, $d_c(i, i) = 0$. (S) holds and (H) fails: $d_4 = 11
> d_3 + d_c(3, 4) = 10$. The following plan is feasible, of cost 260 and makespan 39, for every central
table in which the flight $4 \to 3$ lasts 1 (legs as from → to [departure, arrival]):

* plane 1: $C_I \to 1$ [0, 2] and $1 \to C_G$ [2, 4] carrying passenger 1; $C_G \to 4$ [4, 15]; $4 \to C_G$
  [15, 26] carrying passenger 2, dropped in 4 by plane 3; $C_G \to 2$ [26, 29], $2 \to C_I$ [29, 32];
  $C_I \to 2$ [32, 35] and $2 \to C_G$ [35, 38] carrying passenger 3;
* plane 2: $C_I \to 2$ [0, 3] and $2 \to C_G$ [3, 6] carrying passenger 4; $C_G \to 2$ [6, 9], $2 \to
  C_I$ [9, 12]; $C_I \to 4$ [12, 23] and $4 \to C_G$ [23, 34] carrying passenger 5;
* plane 3: $C_I \to 4$ [0, 11] carrying passenger 2; $4 \to 3$ [11, 12] and $3 \to C_I$ [12, 21];
  $C_I \to 3$ [21, 30] and $3 \to C_G$ [30, 39] carrying passenger 6.

Every admissible partition of 9 landings with every $\delta(X_k) \le 19$ costs at least 264. So no
admissible partition has cost at most 260 and $2\max_k \delta(X_k) \le 39$: the conclusion of Theorem
4.4 fails for this plan, no point of $\mathcal P$ weakly dominates $(260, 39)$, and $\mathrm{Min}\,
\mathcal P$, which `solveFront` lists, is not the Pareto front of the feasible plans.

*Lean:* `Ex413.net`, `Ex413.plan`, `Ex413.usedGraph`, `Ex413.plan_feasible`, `Ex413.plan_cost`,
`Ex413.plan_makespan`, `Ex413.not_ATriHub`, `Ex413.minCost_19`, `Ex413.admissible_cost_ge`,
`Ex413.no_admissible_partition`, `Ex413.not_admissible_le`, `Ex413.not_isParetoFront`
(Counterexamples.lean); `planOKDur`, `gFeasible_of_planOKDur`, `feasible_iff_gFeasible`,
`GFeasible.mono` (Graph.lean).

*Proof.* The plan flies a central leg, which the simulator of format v1 rejects. A second simulator,
for any table of optional durations and proved sound, accepts it in the kernel on the flights it uses;
adding flights keeps a plan feasible, so it is feasible in every network whose flight $4 \to 3$ lasts 1.
The kernel computes its cost and makespan, and $E(19) = 264$ by the link-forest DP (Theorem 6.7). An
admissible partition with cost at most 260 and $2\max_k\delta(X_k) \le 39$ would have every
$\delta(X_k) \le 19$, hence cost at least 264. By the proof of Theorem 6.9 (`mem_solveFront_iff`),
`solveFront` lists $\mathrm{Min}\,\mathcal P$, and none of its points weakly dominates the point $(260,
39)$ of $\mathcal A$. $\square$

Plane 3's first segment, $C_I \to 4 \to 3 \to C_I$, lasts $21 < 2d_4$: it drops a passenger in 4 and
comes back through 3, which is what the segment bound of Lemma 3.4(b) excludes under (H).

### The per-PPP greedy of both papers

Both papers fix a *possibly Pareto-optimal plan* (PPP), a multiset of central landings, and assert that a
greedy that gives the longest durations first to the least-loaded plane schedules it with the least
makespan (EvoCOP 2015, Algorithm 1; arXiv:2304.14659, §3.2). The papers state the greedy in two forms.
For symmetric durations:

* *EvoCOP's greedy* $G_E$, on a PPP $(e, w)$ of $t$ eastbound and $t - p$ westbound landings and a set
  $\beta \le e \cap w$ of P3 patterns. Loop 1: while westbound landings of $w - \beta$ remain, the
  least-loaded plane flies the longest remaining eastbound landing of $e - \beta$ if it is in $C_I$,
  and the longest remaining westbound one otherwise. Loop 2: each remaining eastbound landing, longest
  first, goes to the least-loaded plane in $C_I$. Step 2: each P3 pattern at $i$, longest first, adds
  $2d_i$ to each of the two least-loaded planes. Each landing adds $2d$ to its plane, and the makespan of
  the PPP is the largest load, the least over the sets $\beta$.
* *arXiv's greedy* $G_A$, on a PPP $(a, \bar a, b)$ of $k + p$ crossings $A$, $k$ crossings $\bar A$
  and $t - p - k$ drop-off/pick-up pairs, of cost $c(a) + c(\bar a) + 2c(b)$. Step 1: each pair, longest
  first, adds $2d$ to the least-loaded plane. Step 2: the $p$ largest crossings $A$, in decreasing order,
  each to the least-loaded plane that has none yet. Step 3: while crossings remain, the least-loaded
  plane whose next pattern ($\bar A$ after $A$, $A$ after $\bar A$) is still available takes the longest
  remaining crossing of that type. Step 4: the pairs again, as in Step 1.

The papers do not say how ties of "least-loaded" are broken; the results below hold for every
tie-breaking. The two other open choices (for $p = 1$, both halves of a P3 go to the single plane;
Steps 2 and 3 of $G_A$ as read above) are fixed as stated.

**Proposition 4.8 (the papers' greedies are not exact).** (a) For $d = \bar d = (6, 10)$, $c = (40,
20)$, $t = 5$, $p = 2$ and every central table, $(260, 60) \in \mathcal F$, yet for every PPP of cost at
most 260, $G_E$ (for every set $\beta$ and every tie-breaking) and $G_A$ (for every tie-breaking) give a
makespan above 60. On the landings of $(260, 60)$ ($e = (1, 1, 1, 2, 2)$, $w = (1, 1, 2)$), loop 1 and
loop 2 without P3 patterns end with the loads 52 and 68, and every $\beta$ gives at least 64.

(b) For $d = \bar d = (1, 3)$, $c = (9, 5)$, $t = 4$, $p = 2$ and every central table, $(42, 12) \in
\mathcal F$, and for every PPP of cost at most 42, $G_A$ gives a makespan above 12 for every tie-breaking.
$G_E$ reaches $(42, 12)$: the PPP $e = (1, 1, 2, 2)$, $w = (1, 2)$, of cost 42, with one P3 pattern at
city 2, gets makespan 12 for every tie-breaking.

*Lean:* `Greedy.minIdxs`, `Greedy.evocopLoadsAll`, `Greedy.evocopMakespansAll`, `Greedy.arxivLoadsAll`,
`Greedy.arxivMakespansAll`, `Greedy.evocop_misses_lpt`, `Greedy.arxiv_misses_lpt`,
`Greedy.evocop_lpt_noP3`, `Greedy.evocop_lpt_ppp`, `Greedy.p3First_front`, `Greedy.arxiv_misses_p3First`,
`Greedy.evocop_reaches_p3First` (Counterexamples.lean); `Examples.lptCounterexample_front`
(Examples.lean).

*Proof.* The fronts come from certificates of format v1 whose gaps are all `relaxed`, accepted by the
kernel, so by Theorem 8.2 they hold for every central table: in (a) the front is $(320, 48), (280, 56),
(260, 60), (240, 64), (200, 72), (160, 80)$, and in (b) it is $(54, 6), (50, 8), (46, 10), (42, 12), (38,
14), (30, 18)$. The greedies are defined in Lean as above, each returning the list of its outcomes over
every sequence of tie-breaking choices. The statements about them are finite computations over the PPPs
of the stated cost and their sets $\beta$, decided by the kernel. $\square$

### One partition for a family of objectives

**Corollary 4.9 (family of objectives).** Assume (S), (H) and $p \le t$. Let a feasible plan have
makespan $M$, flight times $F_k$ and central landings $\mathcal L$ (the multiset of Theorem 4.4). Then
one admissible partition $X_1, \dots, X_p$ with $|X| = 2t - p$ and $2\delta(X_k) \le F_k \le M$ for
every plane satisfies all of the following.

1. *Additive costs.* $c(X) \le c(\mathcal L)$ for every cost function $c$ on the cities.
2. *Quotas.* $X(i) \le \mathcal L(i)$ for every city $i$: the partition uses $i$ at most as often as
   the plan lands in $i$.
3. *Max-type objectives.* Every city of $X$ is a city the plan lands in, so $\max_{i \in X} w_i \le
   \max_{i \in \mathcal L} w_i$ for every weight $w$ on the cities with values in $\mathbb N$ (a maximum
   over no city is 0).

For multisets $Y$ and $Z$ of central cities, $Y \le Z$ iff $c(Y) \le c(Z)$ for every cost function
$c$; so (1), which holds for one $X$ and every $c$, says exactly that $X \le \mathcal L$. The same
holds for a plan whose planes end anywhere, of makespan $M'$, with $2\delta(X_k) \le M'$ in place of
$2\delta(X_k) \le F_k \le M$.

*Lean:* `Feasible.exists_admissible_hub_family` (ConverseTri.lean);
`FeasibleAnywhere.exists_admissible_hub_family` (Bridge.lean); `planLandings`, `mem_planLandings`,
`count_planLandings`, `cost_le_planCost_of_le_planLandings`, `le_planLandings_iff_forall_cost_le`,
`count_le_of_le_planLandings`, `mem_planLandings_of_le`, `sup_le_of_le_planLandings` (Converse.lean);
`count_eq_cost`, `le_iff_forall_cost_le`, `sup_map_le_of_le` (Model.lean).

*Proof.* Take the partition of Theorem 4.4, so $X \le \mathcal L$. For multisets $Y \le Z$: $c(Y) \le
c(Z)$, since $Z = Y + W$ for some $W$ and costs are natural numbers; $Y(i) \le Z(i)$; and a city of $Y$
is a city of $Z$, so a maximum over the cities of $Y$ is one over some cities of $Z$. Conversely, if
$c(Y) \le c(Z)$ for every $c$, take for $c$ the indicator of a city $i$: then $c(Y) = Y(i)$ and $c(Z) =
Z(i)$, so $Y(i) \le Z(i)$ for every $i$, that is $Y \le Z$. For a plan of the variant, the proof of
Theorem 4.5 cuts every route after a leg and may append a leg to $C_G$, which adds no central landing;
Theorem 4.4 gives a partition of landings of the cut plan, and Lemma 4.2 adds the other planes without
adding a landing. $\square$

By Theorem 4.1, this $X$ is flown by a feasible plan whose central landings are exactly $X$ and whose
makespan is $2\max_k \delta(X_k) \le M$. So the given plan is matched by a plan of Theorem 4.1 that is
no later and no worse for every objective of (1)–(3). The front of Theorem 4.5 is for one cost function;
no front for several objectives at once is defined here.

## 5. Non-symmetric front

**Definition 5.1 (role configuration).** A *role configuration* on $p$ planes gives every plane $k$
multisets $\mathrm{Dr}_k$ (drop-offs), $\mathrm{Pk}_k$ (pick-ups) and $\mathrm{Cr}_k$ (crossings) of
central cities, with $|\mathrm{Cr}_k|$ odd and $\sum_k \mathrm{Dr}_k = \sum_k \mathrm{Pk}_k$ (the
*balance*). Its groups are $X_k = \mathrm{Dr}_k + \mathrm{Pk}_k + \mathrm{Cr}_k$, its cost is $c(X)$,
and the *role load* of plane $k$ is
$$\lambda_k = 2\delta(\mathrm{Dr}_k) + 2\bar\delta(\mathrm{Pk}_k) + \delta(\mathrm{Cr}_k) +
\bar\delta(\mathrm{Cr}_k).$$
Passengers are counted through the landings: the configurations for $t$ passengers are those with $|X|
= 2t - p$.

*Lean:* `RoleConfig`, `RoleConfig.groups` (Roles.lean); `RoleConfig.roleLoad` (NonSymmetric.lean).

A drop-off and the pick-up of the same passenger form a *link*; with $N$ links, $|X| = 2N +
\sum_k |\mathrm{Cr}_k|$, and the passengers are the $N$ linked ones and one per crossing $A$, $(|\mathrm
{Cr}_k| + 1)/2$ per plane.

**Definition 5.2 (scheduled configuration, template value).** A *scheduled configuration* $S$ gives
every plane $k$ an ordered list $\mathrm{Dr}_k = (\mathrm{Dr}_k[0], \mathrm{Dr}_k[1], \dots)$ of
drop-offs, an ordered list $\mathrm{Pk}_k$ of pick-ups and a multiset $\mathrm{Cr}_k$ of crossings, and
maps every pick-up slot $(v, l)$ to a drop-off slot $\mathrm{mate}(v, l) = (u, j)$. It is *valid* if
every $|\mathrm{Cr}_k|$ is odd, the drop-off $\mathrm{Dr}_u[j]$ of $\mathrm{mate}(v, l)$ is at the city
of $\mathrm{Pk}_v[l]$, $\mathrm{mate}$ is injective, and there are as many drop-offs as pick-ups in all.
Its size $|S|$, cost $c(S)$ and role loads $\lambda_k$ are those of Definition 5.1, read on the lists. A
*link* $(u, j;\, v, l)$ at $x$ is a pick-up slot $(v, l)$ at $x$ with $\mathrm{mate}(v, l) = (u, j)$.
The *template value* of $S$ is
$$M_{\rm tmpl}(S) = \max\Big(\max_k \lambda_k,\ \max_{(u, j;\, v, l) \text{ at } x}\ \mathrm{Pre}_u(j) +
d_x + \bar d_x + \mathrm{Suf}_v(l)\Big),$$
with $\mathrm{Pre}_u(j) = 2\sum_{j' < j} d(\mathrm{Dr}_u[j'])$ and $\mathrm{Suf}_v(l) = 2\sum_{l' > l}
\bar d(\mathrm{Pk}_v[l'])$. $S$ *schedules* a role configuration if its lists and multisets are that
configuration's drop-offs, pick-ups and crossings.

*Lean:* `Sched`, `Sched.Valid`, `Sched.size`, `Sched.cost`, `Sched.load`, `Sched.pre`, `Sched.suf`,
`Sched.term`, `Sched.tmpl` (SearchGap.lean); `Sched.Schedules` (NSFront.lean).

**Theorem 5.3 (schedulable domination).** Assume (A1-NS) and $p \le t$. Every feasible plan with cost
$C$ and makespan $M$ gives a valid scheduled configuration $S$ with $|S| = 2t - p$, $c(S) \le C$ and
$M_{\rm tmpl}(S) \le M$. Moreover the landings of $S$ (the cities of its drop-offs, pick-ups and
crossings, as a multiset) form a sub-multiset of the multiset $\mathcal L$ of the plan's *central
landings*, which has one copy of city $i$ for every leg that lands in $i$: $S$ uses every city at most
as often as the plan lands there. So $S$ does not depend on the costs, and $c(S) \le c(\mathcal L)$,
the plan's cost, for every cost function $c$. The template of $S$ (Lemma 5.5) is then a feasible plan
with exactly the landings of $S$, of cost $c(S)$ and makespan $M_{\rm tmpl}(S) \le M$.

*Lean:* `schedulableDomination_all` (DominationAll.lean); `schedulableDomination_template`
(NSFront.lean); `Feasible.split`, `Feasible.planLandings_split` (NonSymmetric.lean);
`exists_transfer_pw`, `withLoops`, `planesOK_withLoops` (DominationAll.lean); `tExchange_step`,
`tCut_step`, `tSplice_step`, `ordered_of_stuck`, `exists_rewired` (Rewire.lean); `exists_links`
(LinkCount.lean); `toSched`, `toSched_valid`, `toSched_cost_le`, `toSched_landings_le`,
`toSched_tmpl_le`, `exists_sched_of` (SchedBuild.lean); `Sched.landings`,
`Sched.cost_eq_cost_landings` (SearchGap.lean); `planLandings`, `planCost_eq_cost_planLandings`
(Converse.lean); `le_iff_forall_cost_le` (Model.lean).

*Proof.* *Step 1: no central flights.* Replace every central leg $a \to b$ by $a \to h \to b$ through
the hub $h$ with $\mathrm{dur}(a, h) + \mathrm{dur}(h, b) \le d_c(a, b)$, which (A1-NS) provides, leaving
at the same time. The plane reaches $b$ no later and waits there; a passenger on board stays on board
through $h$. The plan stays feasible, its central landings are the same ($h$ is a hub), so its cost is,
and its makespan does not grow. Every route is now a sequence of visits (§3). By Lemma 3.2(b), every
passenger $\pi$ rides a leg $\alpha_\pi : C_I \to x$ followed by a leg $\beta_\pi : x \to C_G$ that
leaves no earlier than $\alpha_\pi$ arrives. For a visit $\gamma$ at $x$, $a(\gamma)$ is the time its
first leg arrives in $x$ and $e(\gamma)$ the time its second leg leaves, so $a(\gamma) \le e(\gamma)$.
From now on only the visits of the planes and the legs $\alpha_\pi$, $\beta_\pi$ are used.

*Step 2: rewiring.* Next to the routes, keep a set of *loops*, empty at first: closed sequences of
visits whose legs all depart and arrive at one time $\tau$, so they last 0. A passenger is *carried
through* if $\alpha_\pi$ and $\beta_\pi$ are the two legs of one visit, of a route or of a loop.
Otherwise it is a *hand-off*, from the visit $\gamma$ of $\alpha_\pi$ to the visit $\gamma'$ of
$\beta_\pi$, both at its city $x$. While one of these moves applies, apply it.

* *Exchange.* $\gamma$ is on the route of $u$, $\gamma'$ on the route of $v \ne u$, and $a(\gamma') \le
  e(\gamma)$. Give $u$ the legs of $v$ from $\beta_\pi$ on, and $v$ the legs of $u$ after $\alpha_\pi$.
  Both routes stay valid: $\beta_\pi$ leaves after $\alpha_\pi$ arrives, and the second leg of $\gamma$
  leaves after the first leg of $\gamma'$ arrives.
* *Cut.* $\gamma$ and $\gamma'$ are on one route, $\gamma'$ before $\gamma$. The route gives
  $e(\gamma') \le a(\gamma)$ and the passenger $a(\gamma) \le e(\gamma')$, so every leg from $\beta_\pi$
  to $\alpha_\pi$ departs and arrives at $\tau = e(\gamma')$. These legs form a closed walk at $x$. Remove
  it from the route, which keeps the first leg of $\gamma'$ and the second leg of $\gamma$, a visit at $x$
  since $a(\gamma') \le \tau \le e(\gamma)$. The walk becomes a loop, made of the visit
  $(\alpha_\pi, \beta_\pi)$ and the visits strictly between $\gamma'$ and $\gamma$.
* *Splice.* One of $\gamma, \gamma'$ is a visit $F$ of a loop at time $\tau$, the other a visit
  $\delta$ of a route, and $e(\gamma) > a(\gamma')$. Then $a(\delta) \le \tau \le e(\delta)$: if $F =
  \gamma$, then $e(\gamma) = \tau > a(\delta)$, and $\tau \le e(\delta)$ by the passenger; if $F =
  \gamma'$, then $a(\delta) \le \tau$ by the passenger, and $e(\delta) > \tau$. Insert the loop into
  the route at $\delta$: the first leg of $\delta$, the second leg of $F$, the loop around to $F$, the
  first leg of $F$, the second leg of $\delta$. The route stays valid, and $\pi$ is carried through by
  the new visit of $\alpha_\pi$ and $\beta_\pi$.

Every move keeps the multiset of legs, so the central landings and the cost, and keeps every route's
last leg or exchanges two of them, so the makespan bound. It carries one more passenger through and
none fewer: the only visits it breaks are $\gamma$ and $\gamma'$, and a visit that carries another
passenger through holds both of its legs, so it is neither. So the moves stop. Then every hand-off from
$\gamma$
to $\gamma'$ has $e(\gamma) \le a(\gamma')$: between two routes since the exchange does not apply; on
one route since the cut does not apply, so $\gamma'$ comes after $\gamma$; between a loop and a route
since the splice does not apply; between two loops at times $\tau$ and $\tau'$, since $e(\gamma) = \tau$
is when $\alpha_\pi$ arrives and $a(\gamma') = \tau'$ when $\beta_\pi$ leaves.

*Step 3: links.* Draw an arrow $\gamma \to \gamma'$ for every passenger, from the visit of $\alpha_\pi$
to the visit of $\beta_\pi$ (an arrow $\gamma \to \gamma$ if it is carried through). A leg carries one
passenger, so a visit has at most one outgoing and one incoming arrow; an arrow leaves a visit entered
from $C_I$ and enters a visit left towards $C_G$; and $e(\gamma) \le a(\gamma')$ when $\gamma \ne
\gamma'$. Then there is a set $\Lambda$ of *links*, pairs of a drop-off visit and a pick-up visit at the
same city with $a(B) \le e(\bar B)$, each visit in at most one link, such that $t \le |\Lambda| +
\#A$. By induction on $\#A$, the number of visits of type $A$: if there is none, an arrow leaves a
visit entered from $C_I$ and not of type $A$, a $B$, and enters a visit left towards $C_G$, a $\bar B$;
so $\gamma \ne \gamma'$, $a(\gamma) \le e(\gamma) \le a(\gamma') \le e(\gamma')$, and the arrows are the
links. Otherwise remove a visit $w$ of type $A$, and replace two arrows $s \to w \to d$ by one arrow $s
\to d$; for $s \ne d$, still $e(s) \le a(w) \le e(w) \le a(d)$. This loses at most one arrow, and
$\#A$ drops by one.

*Step 4: the configuration.* Attach every loop to some plane: its drop-off visits come first, its other
visits last; they last 0. A plane's linked $B$ visits, in this order, are its drop-offs; its linked
$\bar B$ visits, in this order, are its pick-ups; each pick-up is matched to the drop-off of its link;
and its $A$ and $\bar A$ visits are its crossings, $2a_k + 1$ of them, with $a_k$ its number of $\bar A$
visits (Lemma 3.1, on the route and on the loops). The configuration is valid. Distinct visits have
distinct first legs, each a leg of the plan of Step 1 landing in the visit's city, so the landings of
the configuration form a sub-multiset of $\mathcal L$, and its cost is at most $c(\mathcal L)$ for
every cost function $c$. (In Lean the cost bound is proved for every $c$, by summing over the visits of
each plane, and the sub-multiset is read off it: for multisets, $Y \le Z$ iff $c(Y) \le c(Z)$ for every
$c$, as stated in Corollary 4.9.)

*Step 5: the template value.* By Lemma 3.4(c), every visit of a route lasts its role weight, a visit of
a loop lasts 0, and the visits of plane $k$ last at most $M$ in all, so $\lambda_k \le M$. Take a link
from the $j$-th drop-off $\gamma$ of $u$ to the $l$-th pick-up $\gamma'$ of $v$, at $x$. If $\gamma$ is
on the route, $u$ flies its earlier drop-offs before it, so $\mathrm{Pre}_u(j) + d_x \le a(\gamma)$; if
$\gamma$ is in a loop, $\mathrm{Pre}_u(j) = d_x = 0$ (a loop's legs last 0, and its drop-offs come
first). If $\gamma'$ is on the route, $v$ flies $\bar d_x$ to $C_G$ after $e(\gamma')$ and then its later
pick-ups, all by $M$, so $e(\gamma') + \bar d_x + \mathrm{Suf}_v(l) \le M$; if $\gamma'$ is in a loop at
time $\tau$, then $\bar d_x = \mathrm{Suf}_v(l) = 0$ and $e(\gamma') = \tau \le M$. As $a(\gamma) \le
e(\gamma')$, the term of the link is at most $M$. So $M_{\rm tmpl} \le M$.

*Step 6: shrinking.* With all of $\Lambda$ and all crossings, the configuration has $|\Lambda| + \sum_k
(a_k + 1) = |\Lambda| + \#A \ge t$ passengers, and $D = |\Lambda| + \#A - t$ too many. If $D \le
|\Lambda|$, keep $|\Lambda| - D$ of the links and all crossings. Otherwise keep no link, and $2(a_k -
b_k) + 1$ of the crossings of plane $k$, with $b_k \le a_k$ and $\sum_k b_k = \#A - t$. Either way the
configuration has $t$ passengers, so $2t - p$ landings. Dropping links and crossings, with the same
orders, keeps it valid and its landings a sub-multiset of $\mathcal L$, and does not raise its role
loads, the $\mathrm{Pre}$ and $\mathrm{Suf}$ or the link terms, so $M_{\rm tmpl} \le M$ still.

By Lemma 5.5, the template of $S$ is a feasible plan with the landings of $S$, of cost $c(S)$ and
makespan $M_{\rm tmpl}(S)$. $\square$

No order of the legs beyond the routes and the passengers' chains is used. The cut and the loops
handle a passenger handed backwards on one plane; by the cut, the legs between its two flights then all
happen at one instant.

**Corollary 5.4 (role-load bound).** Assume (A1-NS) and $p \le t$. Every feasible plan with cost $C$
and makespan $M$ gives a role configuration with $2t - p$ landings, cost at most $C$ and every
$\lambda_k \le M$.

*Lean:* `Feasible.exists_roleConfig_of_domination`, `Sched.load_le_tmpl` (NSFront.lean).

*Proof.* Take the $S$ of Theorem 5.3 and the role configuration it schedules: $\mathrm{mate}$ pairs
every pick-up with a drop-off of the same city, injectively, and there are as many of each, so the
balance holds. Its cost is $c(S) \le C$, and every $\lambda_k$ is one of the terms of the maximum
$M_{\rm tmpl}(S) \le M$. $\square$

**Lemma 5.5 (template plans).** Let $S$ be a valid scheduled configuration with $|S| = 2t - p$. Then $p
\le t$, and for every network with these durations, whatever its central table, the *template* of $S$ is
a feasible plan whose central landings are exactly the landings of $S$ (the cities of its drop-offs,
pick-ups and crossings, as a multiset), so of cost $c(S)$, and of makespan exactly $M_{\rm tmpl}(S)$. In
the template every plane $k$, from time 0,

1. flies its drop-offs in order, $C_I \to x \to C_I$, the first leg carrying a new passenger, which it
   leaves in $x$;
2. flies its crossings, $C_I \to x \to C_G$ carrying a new passenger and $C_G \to x \to C_I$ empty,
   alternately, beginning and ending with the former;
3. flies its pick-ups in order, $C_G \to y \to C_G$, leaving $y$ at the later of its arrival and the
   arrival of the passenger dropped by the matched drop-off, and carrying that passenger to $C_G$.

Every other leg leaves as soon as the plane arrives. Nothing is assumed on the durations; zero
durations are allowed.

*Lean:* `Sched.tmplPlan`, `Sched.tmplPlan_spec`, `Sched.exists_plan`, `Sched.Valid.count_eq`,
`Sched.Valid.slot_bijective`, `Sched.slack_succ`, `Sched.pickTime_length_eq`, `Sched.tmplPlan_chain`,
`Sched.planLandings_tmplPlan` (Template.lean); `Sched.landings` (SearchGap.lean); `planLandings`
(Converse.lean).

*Proof.* *Count.* Let $N$ be the number of drop-offs and $Q = \sum_k (|\mathrm{Cr}_k| + 1)/2$ the number
of crossings $A$. As every $|\mathrm{Cr}_k|$ is odd, $|S| = 2N + 2Q - p$, so $N + Q = t$, and $Q \ge p$
gives $p \le t$. The passengers are numbered by the drop-off slots and the crossings $A$.

*Routes.* Each phase of a route starts where and when the previous one ends: the drop-offs start and
end in $C_I$; an odd number of crossings leads from $C_I$ to $C_G$; the pick-ups start and end in
$C_G$. Every leg is a hub flight of its duration, so every plane flies a route from $C_I$ at time 0 to
$C_G$. Drop-offs never wait, so the $j$-th drop-off of $u$, at $x$, reaches $x$ at $\mathrm{Pre}_u(j) +
d_x$.

*Makespan.* Let $\varphi_k(l)$ be the time plane $k$ leaves $C_G$ for its $l$-th pick-up, so
$\varphi_k(0) = 2\delta(\mathrm{Dr}_k) + \delta(\mathrm{Cr}_k) + \bar\delta(\mathrm{Cr}_k)$. If that
pick-up is at $y$ and its link comes from $(u, j)$, the plane is back in $C_G$ at
$\varphi_k(l+1) = \max(\varphi_k(l) + 2\bar d_y,\ \mathrm{Pre}_u(j) + d_y + \bar d_y)$. Since
$\mathrm{Suf}_k(l-1) = 2\bar d_y + \mathrm{Suf}_k(l)$, this reads $\varphi_k(l+1) + \mathrm{Suf}_k(l) =
\max(\varphi_k(l) + \mathrm{Suf}_k(l-1),\ \text{the term of the link})$, and $\varphi_k(0) +
\mathrm{Suf}_k(-1) = \lambda_k$. Unrolling, plane $k$ ends at the maximum of $\lambda_k$ and of the
terms of the links into it, and the makespan is $M_{\rm tmpl}(S)$.

*Passengers.* $\mathrm{mate}$ is injective and there are as many drop-off slots as pick-up slots, so
it is a bijection, each pick-up slot at the city of its drop-off slot. The passenger of a drop-off slot
rides the drop-off's first leg $C_I \to x$ and then the second leg $x \to C_G$ of the matched pick-up,
which leaves no earlier than the first arrives; the passenger of a crossing rides its two legs. These
are routes from $C_I$ at time 0 to $C_G$, and every other leg is empty, so the legs that carry a
passenger are exactly its two. Every drop-off, pick-up and crossing lands once in its city and then in
a hub, so the central landings are the landings of $S$, and the cost is $c(S)$. $\square$

**Corollary 5.6 (non-symmetric front, H4).** Assume (A1-NS) and $p \le t$. Let $\mathcal K_S$ be the set
of the points $(c(S), M_{\rm tmpl}(S))$ of the valid scheduled configurations $S$ with $|S| = 2t - p$,
and $\mathcal K$ the set of the points $(c(\mathrm{cfg}), m(\mathrm{cfg}))$ of the role configurations
with $2t - p$ landings, where $m(\mathrm{cfg})$ is the least $M_{\rm tmpl}(S)$ over the valid $S$ that
schedule $\mathrm{cfg}$; every role configuration has one, so $m(\mathrm{cfg})$ is attained. Then
$$\mathcal F = \mathrm{Min}\,\mathcal K_S = \mathrm{Min}\,\mathcal K,$$
and a list is the Pareto front of the feasible plans iff it is the Pareto front of $\mathcal K_S$.

*Lean:* `schedPoints`, `schedPoints_subset_achievable`, `achievable_dominated_schedPoints`,
`minimal_achievable_iff_schedPoints`, `isParetoFront_iff_of_subset_of_dominated`,
`isParetoFront_achievable_iff_schedPoints`, `RoleConfig.exists_sched`, `RoleConfig.leastTmpl`,
`RoleConfig.exists_leastTmpl`, `configPoints`, `minimal_schedPoints_iff_configPoints`,
`minimal_achievable_iff_configPoints` (NSFront.lean).

*Proof.* $\mathcal K_S \subseteq \mathcal A$ by Lemma 5.5, and every point of $\mathcal A$ is weakly
dominated by a point of $\mathcal K_S$ by Theorem 5.3; Lemma 1.7(a) gives $\mathcal F = \mathrm{Min}\,
\mathcal K_S$. A Pareto front of $\mathcal A$ lists points of $\mathrm{Min}\,\mathcal A = \mathrm{Min}\,
\mathcal K_S \subseteq \mathcal K_S$ (Lemma 1.7(b)) and dominates $\mathcal K_S \subseteq \mathcal A$;
a Pareto front of $\mathcal K_S$ lies in $\mathcal A$ and dominates $\mathcal A$ through $\mathcal K_S$;
incomparability is the same condition. Every role configuration is scheduled by a valid $S$: order its
drop-offs and pick-ups in any way and match them city by city, which the balance allows. So
$m(\mathrm{cfg})$ is a least element of a non-empty set of natural numbers, attained by some $S$, and
$\mathcal K \subseteq \mathcal K_S$. The point of a valid $S$ is weakly dominated by the point of the
configuration it schedules, which has the same cost and $m(\mathrm{cfg}) \le M_{\rm tmpl}(S)$. Lemma
1.7(a) gives $\mathrm{Min}\,\mathcal K_S = \mathrm{Min}\,\mathcal K$. $\square$

**Proposition 5.7 (harmful waiting).** Take $n = 2$, $d = (3, 19)$, $\bar d = (3, 11)$, $c = (5, 1)$, $t
= 7$ and $p = 4$, so $s = 10$, with any central table satisfying (A1-NS).

(a) Some role configuration with 10 landings has cost 14 and every $\lambda_k \le 72$, and every role
configuration with 10 landings and every $\lambda_k \le 73$ costs at least 14.

(b) Every valid scheduled configuration with 10 landings and cost below 18 has $M_{\rm tmpl} > 73$.

(c) Every feasible plan of makespan at most 73 costs at least 18.

So some role configuration with 10 landings has cost at most 14 and every $\lambda_k \le 73$, but no
feasible plan has cost at most 14 and makespan at most 73.

*Lean:* `Prop65.cfg14`, `Prop65.cfg14_load`, `Prop65.rolesBound_73`, `Prop65.cheapest_roleConfig`,
`Prop65.search73`, `Prop65.search73_closed`, `Prop65.tmpl_gt_of_cost_lt`,
`Prop65.cost_ge_of_makespan_le`, `Prop65.prop65`, `Prop65.harmful_waiting`,
`Prop65.front_ne_loadPoints` (Counterexamples.lean).

*Proof.* (a) Plane 1 crosses at city 1 and picks up three times at city 2: $\lambda_1 = 6 + 3 \cdot 22
= 72$. Planes 2, 3 and 4 cross at city 2 and drop off once at city 2: $\lambda_k = 30 + 38 = 68$. The
cost is $5 + 9 = 14$. The lower bound is the `roles` bound of Proposition 8.3 at level 73, which the
kernel computes to be 14. (b) The exhaustive search of Proposition 8.6 at level 73, for configurations of
cost below 18, is closed; the kernel decides it in eight parts, by the option of the first plane. (c)
Theorem 5.3 turns a plan of cost $C$ and makespan at most 73 into a valid $S$ with 10 landings, $c(S)
\le C$ and $M_{\rm tmpl}(S) \le 73$; by (b), $c(S) \ge 18$. $\square$

arXiv:2304.14659 notes that a plane may have to wait (its §2.1 and §3.2), but states that its algorithm
stays optimal when only the total duration of each pattern counts (§3.3, p. 14; §4.2, item 1, p. 16), so
that the front follows from the role loads. Harmful waiting, a pick-up that must wait for the passenger it
collects, makes this false: by (b) and Lemma 5.5, every template of the configuration of (a) ends after 73,
above its largest role load 72: its pick-up plane waits. In front form, the front of the instance is
not the set of the minimal points of (cost, largest role load) over the role configurations with 10
landings (`Prop65.front_ne_loadPoints`): a minimal such point below that of the configuration of (a)
has cost at most 14 and largest role load at most 72.

**Definition 5.8 (flight graphs, the reduction).** A *flight graph* $U$ has the hubs $C_I$, $C_G$,
central vertices $1, \dots, n$, an optional duration $\mathrm{dur}_U(a, b) \in \mathbb N$ for every
ordered pair of locations, and landing costs $c_i$. Its plans, feasibility, cost and makespan are those
of Definition 1.2 with the flights of $U$; $\mathcal A_U$ is the set of the points of its feasible plans
and $\mathcal F_U = \mathrm{Min}\,\mathcal A_U$. A network of Definition 1.1 is the flight graph of all
its flights; the *clique instance without central flights* with hub durations $d, \bar d$ is the flight
graph of its hub flights only.

For a walk $x_0, \dots, x_m$ of $U$, $\varphi$ is the sum of its durations and $\omega = \sum_{j \ge 1}
c(x_j)$ the cost of its landings after the first vertex (hubs free). The *reduction* $f(U)$ of
arXiv:2304.14659 §2.4 is the clique instance without central flights, with the same $t$ and $p$, that
has one city $v = (i, w, e)$ for every central vertex $i$, every simple path $w$ from $C_I$ to $i$ and
every simple path $e$ from $i$ to $C_G$ (the paths may pass through a hub), with $d_v = \varphi(w)$,
$\bar d_v = \varphi(e)$ and $c_v = \omega(w) + \omega(e)$. The paper claims $\mathcal F_U = \mathcal
F_{f(U)}$. The paper's §2.4 says "all the paths"; *simple* is the reading of this note, under which
$f(U)$ has finitely many cities, and Example 5.9 refutes the claim in that reading only. With walks that
repeat a vertex the reduction has infinitely many cities and is not an instance of Definition 1.1:
nothing is proved about it here. The paper then keeps the non-dominated paths only; in the graph of
Example 5.9 every central vertex has one simple path from $C_I$ and one to $C_G$, so this changes
nothing there.

*Lean:* `FlightGraph`, `GFlies`, `GFeasible`, `gAchievable`, `Network.toGraph`, `cliqueGraph`,
`simplePaths`, `pathDur`, `pathCost`, `VCity`, `vcities`, `Reduced.graph`, `Reduced.c` (Graph.lean).

**Example 5.9 (the reduction misses the front).** Let $U$ be the path $C_I$–$a$–$b$–$C_G$, with
durations 1, 2 and 1 in both directions and no other flight, $c_a = c_b = 1$, $t = 3$ and $p = 2$. Then
$f(U)$ has the two cities $(a,\ C_I a,\ a b C_G)$ and $(b,\ C_I a b,\ b C_G)$, with $(d, \bar d, c) = (1,
3, 2)$ and $(3, 1, 2)$. Its front is $\{(8, 10)\}$, as a flight graph, and also as an instance of
Definition 1.1 for every central table satisfying (A1-NS). $U$ has a feasible plan of cost 8 and
makespan 8 (legs as from → to [departure, arrival]):

* plane 1: $C_I \to a$ [0, 1] and $a \to b$ [1, 3] carrying passenger 2; $b \to a$ [3, 5]; $a \to b$ [5,
  7] and $b \to C_G$ [7, 8] carrying passenger 3;
* plane 2: $C_I \to a$ [0, 1] carrying passenger 3; $a \to C_I$ [1, 2]; $C_I \to a$ [2, 3], $a \to b$
  [3, 5] and $b \to C_G$ [5, 6] carrying passenger 1; $C_G \to b$ [6, 7]; $b \to C_G$ [7, 8] carrying
  passenger 2.

So $(8, 10) \notin \mathcal F_U$, and $\mathcal F_U \ne \mathcal F_{f(U)}$.

*Lean:* `Ex611.U`, `Ex611.U_undirected`, `Ex611.U_noHubFlight`, `Ex611.vcities_U`,
`Ex611.vcities_data`, `Ex611.reduced_graph`, `Ex611.reduced_c`, `Ex611.reducedCert`,
`Ex611.reducedCert_check`, `Ex611.reduced_front`, `Ex611.reduced_front_network`, `Ex611.plan`,
`Ex611.plan_feasible`, `Ex611.mem_gAchievable_U`, `Ex611.fronts_differ` (Counterexamples.lean);
`feasible_iff_gFeasible`, `GFeasible.feasible_of_clique`, `gFeasible_of_planOKDur` (Graph.lean).

*Proof.* The kernel enumerates the simple paths and computes the two cities. A certificate of format v2
for the two-city instance lists the single point $(8, 10)$, its plan, and the `search` kind for the
fastest point; the kernel accepts it, so by Theorem 8.7 its front is $\{(8, 10)\}$ for every central
table satisfying (A1-NS). A feasible plan of the flight graph $f(U)$ flies hub flights only, so it is a
feasible plan of every network with the same hub durations, for instance the one whose central flights
all last 100, which satisfies (A1-NS); so it is weakly dominated by $(8, 10)$, which the certificate's
plan attains in $f(U)$. The plan of $U$ is accepted in the kernel by the sound simulator for optional
durations. $(8, 8) \le (8, 10)$ and $(8, 8) \ne (8, 10)$, so $(8, 10)$ is not minimal in $\mathcal A_U$.
$\square$

Plane 1 flies the segment $C_I\,a\,b\,a\,b\,C_G$: it drops passenger 2 in $b$ at time 3, flies the central
edge back to $a$ and picks passenger 3 up there at time 5. $f(U)$ has no central flights; between its two
cities a plane passes through a hub, which takes $\bar d_1 + \bar d_2 = d_1 + d_2 = 4$, twice the edge
$a$–$b$.

**Example 5.10 (the shuttle construction misses the front).** Take $n = 2$, $d = (1, 3)$, $\bar d = (3,
1)$, $c = (6, 1)$, $t = 3$, $p = 2$, and the central table $d_c(1, 2) = d_c(2, 1) = 2$, $d_c(1, 1) = d_c(2,
2) = 0$. (AΔ) holds and (A1-NS) fails. The instance has a feasible plan of cost 15 and makespan 8, so
its front has a point that weakly dominates $(15, 8)$; the plan is feasible for every central table in
which the flight $2 \to 1$ lasts 2:

* plane 1: $C_I \to 1$ [0, 1] carrying passenger 1, left in 1; $1 \to C_I$ [1, 2]; $C_I \to 2$ [2, 5]
  and $2 \to C_G$ [5, 6] carrying passenger 2; $C_G \to 2$ [6, 7]; $2 \to C_G$ [7, 8] carrying
  passenger 3;
* plane 2: $C_I \to 2$ [0, 3] carrying passenger 3, left in 2; $2 \to 1$ [3, 5]; $1 \to C_G$ [5, 8]
  carrying passenger 1.

arXiv:2304.14659 §3.3 handles the "$B\bar A\bar B$ situation" (a drop-off at $i$, a shuttle $C_G \to i
\to j \to C_I$ carrying the passenger to $j$, a pick-up at $j$) by an augmented instance without central
flights. Its cities have one duration and one cost per pattern $A$, $\bar A$, $B$, $\bar B$: a central
city $i$ keeps $d_i + \bar d_i$, $d_i + \bar d_i$, $2d_i$, $2\bar d_i$ and the cost $c_i$ for each; every
ordered pair $i \ne j$ adds a virtual city with durations $\min(d_i + \bar d_i,\ d_j + \bar d_j)$, $\bar
d_i + d_c(i, j) + d_j$, $2d_i$, $2d_j$ and costs $c_i + c_j$, $c_i + c_j$, $c_i$, $c_j$ (equations
(3)–(6) and Figure 10, as printed). A configuration of the augmented instance gives every plane a number
of patterns of each type at every city, with one more $A$ than $\bar A$ per plane, as many $B$ as $\bar B$
at every city, and $\#A + \#B = t$ passengers. Its points are its cost, for $2t - p$ landings, with any
makespan at least its loads. The paper's "a $\bar A$ with a null multiplicity" has two readings: the
shuttle is not counted, or every $B$ at a virtual city needs an $\bar A$ there. In both readings, every
configuration has a plane whose patterns last at least 10, whatever its number of landings; so every point
of the construction has makespan at least 10, and $(4, 10)$ is one. So the front of the construction is
not the front of the instance.

*Lean:* `Shuttle.TCity`, `Shuttle.plainCity`, `Shuttle.shuttleCity`, `Shuttle.augment`,
`Shuttle.TConfig`, `Shuttle.TConfig.Valid`, `Shuttle.points`, `Shuttle.net_ATri`,
`Shuttle.not_net_A1NS`, `Shuttle.plan`, `Shuttle.plan_feasible`, `Shuttle.plan_cost`,
`Shuttle.plan_makespan`, `Shuttle.front_le`, `Shuttle.load_ge`, `Shuttle.points_ge`, `Shuttle.mem_points`,
`Shuttle.shuttle_misses`; for the pick-up read as $2\bar d_j$, `Shuttle.shuttleCityCorr`,
`Shuttle.augmentCorr`, `Shuttle.citiesCorr`, `Shuttle.mem_pointsCorr`, `Shuttle.loadCorr_ge`,
`Shuttle.pointsCorr_ge`, `Shuttle.shuttleCorr_misses` (Counterexamples.lean).

*Proof.* (AΔ) is a finite check, decided by the kernel; (A1-NS) fails as $2 < \min(d_1 + d_2,\ \bar d_1 +
\bar d_2) = 4$. The plan is checked by the sound simulator for optional durations, with cost 15 and
makespan 8. The points of the plans below $(15, 8)$ form a non-empty subset of the well quasi-ordered
$\mathbb N^2$, so it has a minimal point, which is minimal in $\mathcal A$. The augmented instance has
four cities, whose patterns last $(4, 4, 2, 6)$, $(4, 4, 6, 2)$, $(4, 8, 2, 6)$ and $(4, 4, 6, 2)$ (the
two central cities, then the virtual cities of $(1, 2)$ and $(2, 1)$). With 3 passengers on 2 planes,
each plane flies an $A$, which lasts 4, so there is at most one $B\bar B$ pair. Without a pair, some
plane flies $A\bar A A$, at least 12. With a pair at one city, its $B$ and $\bar B$ last $2$ and $6$ or $6$
and $2$, so the plane flying the longer one, or both, reaches at least 10. Both planes crossing at city
2, plane 1 dropping a passenger there and plane 2 picking it up, gives cost 4 and loads 10 and 6, valid
in both readings. Since every point of the construction has makespan at least 10 and the front of the
instance has a point of makespan at most 8, the two fronts differ. $\square$

Plane 2 of the plan flies a *split crossing* $C_I \to 2 \to 1 \to C_G$: it leaves a passenger in 2 and
takes another from 1, a link between two cities, which neither role configurations nor the shuttle
construction contain. The construction above is the one printed. Revision 2 proposed to read the
pick-up at the virtual city as lasting $2\bar d_j$ instead of $2d_j$. That construction misses the front
of the same instance too (`Shuttle.shuttleCityCorr`, `Shuttle.shuttleCorr_misses`, with the cities
`Shuttle.citiesCorr`): its virtual cities last $(4, 8, 2, 2)$ and $(4, 4, 6, 6)$. With the shuttle
counted, a pair at a virtual city needs an $\bar A$ there, so every configuration still has a plane
whose patterns last at least 10 (`Shuttle.pointsCorr_ge`). With the shuttle not counted, both planes
crossing at city 2 and a pair at the virtual city of $(1, 2)$ give the point $(9, 6)$
(`Shuttle.mem_pointsCorr`), faster than every plan of the instance, whose fastest makespan is 8
(Proposition 3.7(c)); this case reads the makespan of a configuration as its largest load, which is
the least makespan that the set of points above allows. So four readings are refuted: the pick-up as
printed or corrected, the shuttle counted or not. Nothing is proved about a reading that schedules the
patterns of the corrected construction with waiting when the shuttle is not counted.

### One scheduled configuration for a family of objectives

**Corollary 5.11 (family of objectives).** Assume (A1-NS) and $p \le t$. Let a feasible plan have
makespan $M$ and central landings $\mathcal L$ (the multiset of Theorem 5.3). Then one valid scheduled
configuration $S$ with $|S| = 2t - p$ and $M_{\rm tmpl}(S) \le M$, with landings $X$ (the cities of its
drop-offs, pick-ups and crossings, as a multiset), satisfies all of the following.

1. *Additive costs.* $c(S) = c(X) \le c(\mathcal L)$ for every cost function $c$ on the cities.
2. *Quotas.* $X(i) \le \mathcal L(i)$ for every city $i$: the configuration uses $i$ at most as often as
   the plan lands in $i$.
3. *Max-type objectives.* Every city of $X$ is a city the plan lands in, so $\max_{i \in X} w_i \le
   \max_{i \in \mathcal L} w_i$ for every weight $w$ on the cities with values in $\mathbb N$ (a maximum
   over no city is 0).

The template of $S$ is a feasible plan whose central landings are exactly $X$ and whose makespan is
$M_{\rm tmpl}(S) \le M$.

*Lean:* `schedulableDomination_family` (NSFront.lean); `Sched.landings`,
`Sched.cost_eq_cost_landings` (SearchGap.lean); `planLandings`,
`cost_le_planCost_of_le_planLandings`, `count_le_of_le_planLandings`, `mem_planLandings_of_le`,
`sup_le_of_le_planLandings` (Converse.lean); `Sched.cost_le_planCost_of_landings_le` (SchedBuild.lean).

*Proof.* Take the configuration of Theorem 5.3, so $X \le \mathcal L$; (1)–(3) hold for every
sub-multiset, as in the proof of Corollary 4.9. By Lemma 5.5 its template is a feasible plan with
central landings $X$ and makespan $M_{\rm tmpl}(S)$. $\square$

So the given plan is matched by a template plan that is no later and no worse for every objective of
(1)–(3). The front of Corollary 5.6 is for one cost function; no front for several objectives at once is
defined here.

### Aligned instances

**Theorem 5.12 (schedulable domination, aligned instances).** Assume (T), an aligned instance
(Definition 1.8) and $p \le t$. Every feasible plan with cost $C$ and makespan $M$ gives a valid
scheduled configuration $S$ with $|S| = 2t - p$, $c(S) \le C$ and $M_{\rm tmpl}(S) \le M$, whose
landings form a sub-multiset of the multiset $\mathcal L$ of the plan's central landings (as in Theorem
5.3). So $S$ does not depend on the costs, and $c(S) \le c(\mathcal L)$, the plan's cost, for every cost
function $c$. The template of $S$ (Lemma 5.5) is then a feasible plan with exactly the landings of $S$,
of cost $c(S)$ and makespan $M_{\rm tmpl}(S) \le M$. With a crossed pair the conclusion can fail under
(AΔ): the instance of Example 5.10 satisfies (AΔ), its two cities are crossed, and for $t = 3$, $p = 2$
no valid scheduled configuration with 4 landings has $M_{\rm tmpl} \le 8$, the makespan of the plan of
Example 5.10.

*Lean:* `schedulableDomination_aligned`, `schedulableDomination_template_aligned`,
`Shuttle.net_not_aligned`, `Shuttle.lt_tmpl`, `Shuttle.not_schedDominated` (AlignedDomination.lean);
`LegSys`, `LegSys.OK`, `Feasible.exists_legSys` (LegSystem.lean); `LegSys.Normal`,
`LegSys.OK.exists_normal` (NormalForm.lean); `hub_times`, `LegSys.OK.seg_bound`,
`LegSys.OK.chain_bound` (HubTimes.lean); `LegSys.OK.FullHead`, `LegSys.OK.linkR_spec`,
`LegSys.OK.linkF_spec` (FullPaths.lean); `LegSys.OK.mate` (Repair.lean); `LegSys.OK.pair_flown`,
`LegSys.OK.pay_inj`, `LegSys.OK.exists_pax_pair` (Payment.lean); `PairSys.OK.exists_sched`
(PairSched.lean). The tracks and cycles of partial injections are in PartialInj.lean.

This is Theorem 5.3 with "(T) and aligned" in place of (A1-NS). By Lemma 1.9 it holds for an aligned
instance under (AΔ), and under (S) and (H). The central table may be directed, may violate the triangle
inequality between three central cities, and may have flights longer than both hub detours.

*Proof.* The long form is `doc/theory/aligned-conjecture.md`; this proof follows the Lean route, and
the lemma numbers below are those of the long form. The plan is not modified leg by leg, as in Theorem
5.3: its legs are kept, and who follows whom is rearranged. If $t = 0$ then $p = 0$ and the empty
configuration works. Let $t \ge 1$; then $p \ge 1$, as a passenger rides a leg.

*Partial injections.* For a partial injection $f$ of a finite set, the elements reached from an element
without predecessor form its *track*: a list without repetition that ends at an element without
successor. A track has no cycle, the tracks of two elements without predecessor do not meet, and $f$
permutes the elements that are on no track (the *cycles*), so a sum over them does not change when $f$
is applied.

*Leg systems (Lemma 1.2).* A *leg system* consists of a finite family of legs, each a flight; a partial
injection $\mathrm{succ}$ of the legs, the *succession*, such that $\mathrm{succ}(\ell)$ leaves where
$\ell$ arrives, no earlier, a leg without successor arrives in $C_G$, and the legs without predecessor
are $p$ legs that leave $C_I$; a partial injection $\mathrm{next}$ of the legs, the *chains*, such that
$\mathrm{next}(\ell)$ leaves the central city where $\ell$ lands, no earlier; and for every passenger
$\pi$ a first leg $\alpha_\pi$ that leaves $C_I$, different passengers having different first legs, such
that a leg that is some $\alpha_\pi$ or some $\mathrm{next}(\ell)$ and has no next leg arrives in $C_G$.
The *chain* of $\pi$ is the track of $\mathrm{next}$ from $\alpha_\pi$; it ends with a leg $\beta_\pi$
that arrives in $C_G$, and a leg lies in the chain of at most one passenger. The plan gives a leg system
on its legs, each taken with its plane and its position, so that two legs equal as flights stay
different: $\mathrm{succ}$ is the next leg of the plane, and the chain of $\pi$ is its last departure
from $C_I$ and the legs up to its next arrival in $C_G$ (Lemma 3.2(a)), read along the route of $\pi$
on the legs with plane and position; a leg carries at most one passenger.

*Normal form (Lemma 1.4).* A leg $i$ is a *hand-off* if $\mathrm{next}(i) = k$ and $\mathrm{succ}(i)
\ne k$. For a leg $i$ with $\mathrm{succ}(i) = j$, the stop of $i$ *brings* if $\mathrm{next}(i) = k
\ne j$, and *takes* if $\mathrm{next}(l) = j$ for some $l \ne i$. A leg system is *normal* if no stop
brings and takes. Suppose the stop of $i$ does both; $i$ and $l$ land in a city $x$, and $j$ and $k$
leave it. If $\mathrm{arr}(l) \le \mathrm{dep}(k)$, exchange the two values of $\mathrm{next}$:
$\mathrm{next}(i) = j$ and $\mathrm{next}(l) = k$; the first pair is in order at $x$ by the succession
and the second by the hypothesis. Otherwise let $\tau$ be the leg before $k$, which exists as $k$ leaves
a central city, and exchange two values of $\mathrm{succ}$: $\mathrm{succ}(i) = k$ and
$\mathrm{succ}(\tau) = j$; here $\mathrm{arr}(i) \le \mathrm{dep}(k)$ by the chain, and
$\mathrm{arr}(\tau) \le \mathrm{dep}(k) < \mathrm{arr}(l) \le \mathrm{dep}(j)$. Each move gives a leg
system on the same legs with the same first legs, since the legs with a successor, a predecessor, a
next leg or a previous leg are the same. After it $i$ is no hand-off, and no leg becomes one: in the
second move $\tau$ was a hand-off if it is one, as $\mathrm{next}(\tau) \ne k = \mathrm{next}(i)$. So
the number of hand-offs decreases, and by induction on it some normal leg system has the legs of the
plan, hence its landings and its arrival times. The first move may leave legs of $\mathrm{next}$ that
no passenger rides; this is why the chains are a partial injection and not one list per passenger, and
it replaces the shortcut of the long form.

*Hub times (Lemma 2.1).* Let legs follow one another through central cities, each leaving the city
where the previous one lands, no earlier, the first leaving a hub $h$ at $\sigma$ and the last arriving
in a hub $h'$ at $\varphi$. Then $\sigma + \mathrm{dur}(h, x) + \mathrm{dur}(x, h') \le \varphi$ for
every city $x$ they land in: by induction along the legs and the first and third inequalities of (T), a
leg that lands in $x$ arrives no earlier than $\sigma + \mathrm{dur}(h, x)$; by the second and fourth, a
leg that leaves $x$ does so no later than $\varphi - \mathrm{dur}(x, h')$. A *segment* is the track,
for the succession through central cities, from a leg $s$ that leaves a hub, its *start*, to the next
leg $e = \mathrm{seg}(s)$ that arrives in a hub, its *end*; $\mathrm{seg}$ is a bijection from the
starts to the ends. So (a) $\sigma(s) + \mathrm{dur}(h, x) + \mathrm{dur}(x, h') \le \varphi(e)$ for
every city $x$ a segment lands in, and (b) $\sigma(\alpha_\pi) + d_x + \bar d_x \le \varphi(\beta_\pi)$
for every city $x$ the chain of $\pi$ lands in.

*Full paths (Lemma 3.1).* Fix a normal leg system. Draw an *arrow* from the segment of $\alpha_\pi$ to
the segment that $\beta_\pi$ ends; with segments named by their starts, the arrows are a partial
injection. A *full path* is a track of arrows $\gamma_0 \to \dots \to \gamma_{m+1}$, $m \ge 0$, from a
segment $\gamma_0$ from $C_I$ to $C_I$ up to a segment $\gamma_{m+1}$ that starts in $C_G$; then
$\gamma_1, \dots, \gamma_m$ go from $C_I$ to $C_G$ and $\gamma_{m+1}$ from $C_G$ to $C_G$. Write $s_i$,
$e_i$, $\sigma_i$, $\varphi_i$ for the start, the end and the hub times of $\gamma_i$, and $\pi_i$ for
the passenger of the arrow $\gamma_i \to \gamma_{i+1}$, whose chain goes from $s_i$ to $e_{i+1}$. A
chain follows the plane up to a hand-off. So if $\beta_\pi$ is not the end of the segment of
$\alpha_\pi$, the chain of $\pi$ has a hand-off whose first leg lies in the segment of $\alpha_\pi$,
and a hand-off whose second leg lies in the segment that $\beta_\pi$ ends, after a leg of that segment.
On a full path let $u$ be the city of the former for $\pi_0$ and $v$ the city of the latter for
$\pi_m$: $\gamma_0$ and the chain of $\pi_0$ land in $u$, and $\gamma_{m+1}$ and the chain of $\pi_m$
land in $v$.

*Re-pairing (Lemma 4.1).* Pair every start with an end. Off the full paths, $s$ keeps
$\mathrm{seg}(s)$. On a full path:

* **(R)**, if $\bar d_u \le \bar d_v$. Let $j' \in \{1, \dots, m+1\}$ have the largest $\varphi_{j'}$.
  The pairs are $(s_i, e_i)$ for $i < j'$, $(s_i, e_{i+1})$ for $j' \le i \le m$, and $(s_{m+1},
  e_{j'})$. The *drop-off* $(s_0, e_0)$ and the *pick-up* $(s_{m+1}, e_{j'})$ are at $u$: $\sigma_0 +
  2d_u \le \varphi_0$ by (a); $\sigma_{m+1} + 2\bar d_u \le \sigma_{m+1} + 2\bar d_v \le \varphi_{m+1}
  \le \varphi_{j'}$ by (a); and $\sigma_0 + d_u + \bar d_u \le \varphi_1 \le \varphi_{j'}$ by (b), the
  inequality (L) of their *link*. For $1 \le i \le m$ the pair of $s_i$ is at the city $y_i$ where
  $s_i$ lands: $\sigma_i + d_{y_i} + \bar d_{y_i}$ is at most $\varphi_i$ by (a) and at most
  $\varphi_{i+1}$ by (b).
* **(F)**, otherwise; then $d_v \le d_u$, by alignment for $(u, v)$. Let $j \in \{0, \dots, m\}$ have
  the least $\sigma_j$. The pairs are $(s_i, e_{i+1})$ for $i < j$, $(s_j, e_0)$, and $(s_i, e_i)$ for
  $j < i \le m + 1$. The drop-off $(s_j, e_0)$ and the pick-up $(s_{m+1}, e_{m+1})$ are at $v$:
  $\sigma_j + 2d_v \le \sigma_0 + 2d_u \le \varphi_0$; $\sigma_{m+1} + 2\bar d_v \le \varphi_{m+1}$;
  and $\sigma_j + d_v + \bar d_v \le \sigma_m + d_v + \bar d_v \le \varphi_{m+1}$, which is (L). For
  $1 \le i \le m$ the pair with end $e_i$ is at the city $z_i$ that $e_i$ leaves, by (b) for $(s_{i-1},
  e_i)$ and by (a) for $(s_i, e_i)$.

In both cases the starts of the path are permuted cyclically before $\mathrm{seg}$ is applied ($s_{j'}
\to \dots \to s_{m+1} \to s_{j'}$, or $s_0 \to \dots \to s_j \to s_0$), and different full paths have
different starts, so the pairs form a bijection from the starts to the ends. Off the full paths, a
segment between the two hubs takes the city of one of its legs, chosen below, by (a), and a segment
from a hub to itself is *idle*, without a city. So every pair from a hub $h$ to a hub $h'$ has a city
$x$ with $\sigma + \mathrm{dur}(h, x) + \mathrm{dur}(x, h') \le \varphi$, or is idle with $h = h'$ and
$\sigma \le \varphi$.

*Payment (Lemma 5.1).* Every pair with a city is paid by a leg of the plan that lands in that city. On
a full path, let $(b, b')$ be the hand-off of its link: the one at $u$ for (R), at $v$ for (F). The
drop-off is paid by $b$, the *bringing stop*, and the pick-up by the leg before $b'$, the *taking
stop*; for (R) the pair of $s_i$ is paid by $s_i$, and for (F) the pair with end $e_i$ by the leg
before $e_i$. A segment $\rho$ between the two hubs, off the full paths, is paid by one of its legs
that is no stop of a link. Its first leg is one, unless it is the taking stop of the link of an (R)
path: it is a start, and $\rho$ is none of $\gamma_0$, $\gamma_m$ and $\gamma_{m+1}$. In that case
$\pi_0$ rides $\rho$ after its first hand-off, and not to the end of $\rho$, as $\rho \ne \gamma_1$; so
it leaves $\rho$ by a later hand-off. The first leg of that hand-off lies in $\rho$, which is the
first segment of no full path, and in the chain of $\pi_0$, which is the last passenger of no (F) path:
it is the bringing stop of no link. And it brings, so by normality it takes nothing. The paying legs are pairwise distinct. The hand-off of a link determines its passenger, hence
its path, and its two stops differ by normality. A stop of a link pays for no other pair: $s_i$ lies in
the chain of $\pi_i$, so it has a next leg and by normality takes nothing, and $\pi_i$ is the link's
passenger of no path; the leg before $e_i$ is followed by a leg of the chain of $\pi_{i-1}$, so by
normality it brings nothing, and $\pi_{i-1}$ is the link's passenger of no path. The other paying legs
lie in the segment of their pair's start, for (R) and off the full paths, or in the segment that their
pair's end ends, and a leg lies in one segment.

*Passengers.* Every passenger gets a link, or a pair from $C_I$ to $C_G$ with a city (a *crossing*),
different passengers getting different ones. On an (R) path $\pi_0$ gets the link and $\pi_i$ the pair
of $s_i$; on an (F) path $\pi_m$ gets the link and $\pi_{i-1}$ the pair with end $e_i$. Off the full
paths, $\pi$ gets the segment of $\alpha_\pi$ if the arrows from it lead to a segment that starts in
$C_G$; that segment arrives in $C_G$, as its path is not full. Otherwise $\pi$ gets the segment that
$\beta_\pi$ ends, which then starts in $C_I$. The count $t \le \#A + \Lambda$ of Lemma 3.2 of the long
form is not needed.

*Planes and loops (Steps 3–5).* Let $\mathrm{nxt}$ send a pair to the pair whose start is the successor
of its end. That pair leaves the hub where the first one arrives, no earlier; $\mathrm{nxt}$ is a
partial injection of the pairs, and the pairs without predecessor are those of the $p$ legs without
predecessor. A track of $\mathrm{nxt}$ is a *plane*: along it $0 \le \sigma \le \varphi \le \sigma \le
\dots \le M$, and its last pair arrives in $C_G$. On the cycles, summing $\sigma \le \varphi \le \sigma
\circ \mathrm{nxt}$ gives $\sigma = \varphi$ for each of their pairs, so their pairs with a city
weigh nothing, and summing the hubs gives as many pairs from $C_I$ to $C_G$ as from $C_G$ to $C_I$. Fly
every pair with a city as a visit of its city: a drop-off leaves at $\sigma$ and leaves its city on
arrival; every other pair arrives at $\varphi$ and reaches its city as late as it can. The visits of
every plane, in order, with those of the cycles attached to one plane, their drop-offs first and the
others last, satisfy what Steps 3–6 of the proof of Theorem 5.3 need: flight times at most $M$, one
more crossing from $C_I$ to $C_G$ than back on every plane, the prefix bound of the drop-offs and the
suffix bound of the pick-ups. A crossing's passenger rides through its visit, and by (L) the passenger
of a link leaves the drop-off's city no later than the pick-up enters it. Those steps, with the
shrinking, which uses $p \le t$, give a valid $S$ with $|S| = 2t - p$ and $M_{\rm tmpl}(S) \le M$ whose
landings are taken among the cities of distinct pairs. These are paid by distinct legs of the plan that
land in the same cities, so the landings of $S$ form a sub-multiset of $\mathcal L$. Lemma 5.5 gives
the template.

*Example 5.10.* There $d = (1, 3)$ and $\bar d = (3, 1)$, so $d_1 < d_2$ and $\bar d_2 < \bar d_1$. Let
$S$ be valid with 4 landings and $M_{\rm tmpl}(S) \le 8$; its role loads are at most 8. A crossing
weighs 4 in either city and every plane has an odd number of them, so every plane has one, and $S$ has
one drop-off and one pick-up, at one city. They weigh 2 and 6 in some order, and the plane with the
heavier one has role load at least 10, a contradiction. $\square$

(T) is used in the hub times only, alignment only to choose between (R) and (F) on a full path,
normality only in the payment, and $p \le t$ only in the shrinking. The exchange of two values of
$\mathrm{succ}$ is the exchange of futures of Step 2 of Theorem 5.3, at a city instead of a hub; on one
route it can close a loop of zero-time legs, which is why the succession is a partial injection and not
one list per plane.

**Corollary 5.13 (aligned instances: role loads, the front, a family of objectives).** Assume (T), an
aligned instance and $p \le t$.

* (a) Every feasible plan with makespan $M$ gives a role configuration with $2t - p$ landings, taken
  among the central landings of the plan (so of cost at most the plan's, for every cost function), and
  every $\lambda_k \le M$.
* (b) With $\mathcal K_S$ and $\mathcal K$ as in Corollary 5.6, $\mathcal F = \mathrm{Min}\,\mathcal
  K_S = \mathrm{Min}\,\mathcal K$, and a list is the Pareto front of the feasible plans iff it is the
  Pareto front of $\mathcal K_S$. Hence two central tables that satisfy (T), for the same hub durations
  and costs, give the same front.
* (c) Every feasible plan gives one valid scheduled configuration with the properties (1)–(3) of
  Corollary 5.11, whose template is a feasible plan with its landings and makespan $M_{\rm tmpl}(S)$.

*Lean:* `SchedDominated`, `schedDominated_of_A1NS`, `SchedDominated.exists_roleConfig`,
`SchedDominated.minimal_achievable_iff_schedPoints`, `SchedDominated.family` (NSFront.lean);
`schedDominated_of_aligned`, `Feasible.exists_roleConfig_aligned`,
`minimal_achievable_iff_schedPoints_aligned`, `isParetoFront_achievable_iff_schedPoints_aligned`,
`minimal_achievable_iff_configPoints_aligned`, `minimal_achievable_congr_aligned`,
`schedulableDomination_family_aligned` (AlignedDomination.lean).

*Proof.* The proofs of Corollaries 5.4, 5.6 and 5.11 use (A1-NS) only through the conclusion of Theorem
5.3, and Theorem 5.12 gives that conclusion. For the last claim of (b): $\mathcal K_S$ reads the hub
durations and the costs only, and alignment is a property of the hub durations. $\square$

So in an aligned instance whose central table satisfies (T), in particular (AΔ), central flights do not
change the front: it is the front of the scheduled configurations, which read the hub durations only.
For certificates, Theorem 8.8 is the counterpart of Theorem 8.7: the v2 checker accepts the assumption
(T) in place of (A1-NS) when the durations are aligned, which it tests.

### Plans without hand-over

A passenger *changes plane* if two different planes carry it. The results below give the front of the
plans in which no passenger does, for any durations, under (H) alone or under (A1-NS): it is the front
of the partitions into groups of odd sizes, and §6 computes it (Proposition 6.10, Theorem 6.11).

**Definition 5.14 (plans without hand-over, odd partitions).** A plan has *no hand-over* if no
passenger is carried by legs of two different planes: whenever a leg of plane $k$ and a leg of plane
$k'$ carry the same passenger, $k = k'$. The *crossing weight* of a central city $x$ is $w_x = d_x +
\bar d_x$, and $w(Y) = \sum_{x \in Y} w_x$. An *odd partition* is a partition $X_1, \dots, X_p$ (§1.5)
in which every $|X_k|$ is odd; its *point* is $(c(X), \max_k w(X_k))$. $\mathcal O$ is the set of the
points of the odd partitions with $|X| = 2t - p$. $\mathcal A_{\rm nh}$ and $\mathcal A'_{\rm nh}$ are
the sets of the points of the feasible plans without hand-over and of the plans of the variant
(Definition 1.2) without hand-over, and $\mathcal F_{\rm nh} = \mathrm{Min}\,\mathcal A_{\rm nh}$.

*Lean:* `NoHandover`, `Network.wcross`, `oddPoints`, `achievableNH`, `achievableAnywhereNH`,
`noHandover_of_one`, `achievableNH_one`, `Network.wcross_of_sym` (NoHandover.lean).

With one plane, every plan has no hand-over (`noHandover_of_one`). Under (S), $w = 2d$
(`Network.wcross_of_sym`), so the point of an odd partition is its point in $\mathcal P$ (Theorem 4.5);
an odd partition is admissible, with the empty parity matrix, and a partition whose groups share no
city is admissible iff it is odd (Lemma 2.3).

**Lemma 5.15 (crossing bound, returns).** Nothing is assumed on the durations, which may be 0.

(a) Let a list of legs, each a flight, form a route from $C_I$ that arrives in $C_G$ at some leg, and
let every central leg $i \to j$ of it satisfy $d_j \le d_i + d_c(i, j)$. Then it lands in a central
city $y$ with $w_y$ at most the sum of the durations of its legs.

(b) Let $E$ be a finite multiset of legs, each a flight, such that every central leg $i \to j$ of $E$
satisfies $d_i \le d_c(i, j) + d_j$, every central city has at most as many departures as arrivals
among the legs of $E$, and $C_I$ has at least $k$ more arrivals than departures. Then some sub-multiset
$Y$ of the central landings of $E$ (one copy of city $i$ for every leg of $E$ that lands in $i$) has
$|Y| = k$ and $w(Y)$ at most the sum of the durations of the legs of $E$.

*Lean:* `exists_cross_landing_half`, `exists_cross_landing_half_aux`, `exists_returns`,
`exists_returns_aux`, `legLand`, `mLand`, `mDur`, `routeLandings_eq_mLand`, `durSum_eq_mDur`
(NoHandover.lean); `exists_cross_landing` and `exists_cross_landing_aux` are (a) under both halves of
(H) on the central legs.

*Proof.* (a) Generalise to a route from a location $a$ that is $C_I$, or a central city $x$ with
$d_x \le B$ for a budget $B$: some $y$, a landing of the route or $a$ itself, has $w_y \le B$ plus the
durations of its legs. By induction on the legs; let the first leg go from $a$ to $b$. If $b = C_G$,
then $a$ is a central city $x$, as no flight joins the hubs, and the leg lasts $\bar d_x$: take $y = x$.
If $b = C_I$, restart from $C_I$ with budget 0 on the rest of the route, which still arrives in $C_G$.
If $b$ is a central city $z$, continue from $z$ with budget $B$ plus the duration of the leg, which is
at least $d_z$: it is $d_z$ from $C_I$, and $d_c(x, z) \ge d_z - d_x$ from a central $x$. The lemma is
the case $a = C_I$, $B = 0$.

(b) Generalise with a multiset $V$ of *virtual legs* $(z, D)$ from a central city $z$ to $C_I$, of
duration $D \ge d_z$: if every central city has at most as many departures, the virtual legs from it
included, as arrivals, and $C_I$ at least $k$ more arrivals, the virtual legs included, than departures,
some $Y$ with $|Y| = k$ among the central landings of $E$ has $w(Y)$ at most the durations of $E$ plus
those of $V$. By strong induction on $|E|$. If $k = 0$, take $Y = \emptyset$. If $V$ is empty, some leg
of $E$ arrives in $C_I$, from a central city $z$, and lasts $d_z$: remove it and add the virtual leg
$(z, d_z)$. Otherwise take a virtual leg $(z, D)$; some leg $e$ of $E$ arrives in $z$, and we remove it.
If $e$ comes from $C_G$, it lasts $\bar d_z$ and lands in $z$: drop $(z, D)$, apply the induction with
$k - 1$ and add $z$ to $Y$, as $w_z \le \bar d_z + D$. If $e$ comes from $C_I$, drop $(z, D)$ and keep $k$.
If $e$ comes from a central city $z'$, replace $(z, D)$ by $(z', D + d_c(z', z))$, a virtual leg since
$d_{z'} \le d_c(z', z) + d_z$. In every case the counts of departures and arrivals keep their
inequalities. The lemma is the case $V = \emptyset$. $\square$

In (a) the chosen city is the last landing before the first arrival in $C_G$; in (b) it is the first
landing of a sequence of legs from $C_G$ to $C_I$. The two parts use the two halves of (H).

**Theorem 5.16 (converse without hand-over).** Assume $p \le t$, and (H) or (A1-NS). Every plan of the
variant without hand-over, in particular every feasible plan without hand-over, with makespan $M$, gives
an odd partition $X_1, \dots, X_p$ with $|X| = 2t - p$, $X \le \mathcal L$, the multiset of the plan's
central landings (so $c(X)$ is at most the plan's cost for every cost function $c$), and $w(X_k) \le M$
for every plane $k$.

*Lean:* `FeasibleAnywhere.exists_oddPartition_hub`, `Feasible.exists_oddPartition_hub`,
`FeasibleAnywhere.exists_oddPartition_A1NS`, `Feasible.exists_oddPartition_A1NS`,
`FeasibleAnywhere.exists_oddPartition_of_hubLegs`, `HubLegs`, `exists_plane_group`, `carried`,
`sum_card_carried`, `coe_paxLegs_of_noHandover`, `eq_filter_none_add_sum_carried`,
`countP_src_add_final`, `exists_odd_fill`, `NoHandover.split`, `hubLegs_split`,
`FeasibleAnywhere.split` (NoHandover.lean).

*Proof.* Under (A1-NS), first split every central leg $a \to b$ into $a \to h \to b$ through a hub, as in
Step 1 of Theorem 5.3. Each new leg carries the passenger of the leg it replaces, on the same plane, so
the plan keeps no hand-over; it stays a plan of the variant (feasible if it was), with the same central
landings and a makespan no larger, and it has no central leg. So from now on every central leg of the
plan satisfies (H).

*One plane.* Let plane $k$ carry the $m_k$ passengers of a set $S_k$. Without hand-over, the legs
carrying a passenger $\pi \in S_k$ are legs of plane $k$; let $E$ be the legs of plane $k$ that carry
nobody. Along a route from $a$ that ends at $b$, every location $v$ has $\#\{\text{departures}\} + [v =
b] = \#\{\text{arrivals}\} + [v = a]$, by induction on the legs. Applied to the route of plane $k$, from
$C_I$ to its last location $f$, and to the legs of each $\pi \in S_k$, a route from $C_I$ to $C_G$ in
some order, it gives: every central city has at most as many departures as arrivals in $E$ (one more
arrival at $f$ if $f$ is central), and $C_I$ has $m_k - 1 + [f = C_I]$ more arrivals than departures in
$E$. If $m_k \ge 1$, Lemma 5.15(a) on the legs of each $\pi \in S_k$ gives a landing $y_\pi$ with $w_{y_\pi}$
at most their durations, and Lemma 5.15(b) on $E$ gives $m_k - 1$ landings with weights at most the
durations of $E$. These $2m_k - 1$ landings are distinct landings of plane $k$, and their weights sum to
at most its flight time, which is at most its end time, hence at most $M$. If $m_k = 0$, the group is
empty. Every passenger rides at least one leg, so exactly one plane, and $\sum_k m_k = t$.

*Planes carrying nobody.* While some $m_j = 0$: as $\sum_k m_k = t \ge p$, some $m_i \ge 2$, so plane $i$
has at least 3 landings; remove two of them, $a$ and $b$, give $\{a\}$ to plane $j$, and set $m_i := m_i
- 1$, $m_j := 1$. The sum of the $m_k$ stays $t$, the groups stay among the old landings, and every new
group is a sub-multiset of an old one, so its weight stays at most $M$. At the end every group has $2m_k
- 1$ landings, an odd number, and $|X| = 2t - p$. $\square$

The landings of plane $k$ are those of its legs, so the per-plane bound $w(X_k) \le F_k$ holds for the
planes that keep their group; a plane that received a landing has only $w(X_k) \le M$.

**Theorem 5.17 (front without hand-over).** (a) For every central table and all durations, every odd
partition $X$ with $|X| = 2t - p$ is flown by a feasible plan without hand-over whose central landings
are exactly $X$, of cost $c(X)$ and makespan $\max_k w(X_k)$: every plane flies its group as crossings,
$C_I \to x \to C_G$ carrying a new passenger and $C_G \to x \to C_I$ empty, alternately, from time 0
without waiting. (b) Assume $p \le t$, and (H) or (A1-NS). Then
$$\mathcal F_{\rm nh} = \mathrm{Min}\,\mathcal A'_{\rm nh} = \mathrm{Min}\,\mathcal O.$$

*Lean:* `exists_noHandover_plan`, `exists_noHandover_plan_crossings`, `oddSched`, `oddSched_valid`, `oddSched_size`, `oddSched_landings`,
`oddSched_tmpl`, `noHandover_tmplPlan_oddSched`, `oddPoints_subset_achievableNH`,
`achievableNH_subset_anywhere`, `minimal_achievableNH_iff_oddPoints_hub`,
`minimal_achievableAnywhereNH_iff_oddPoints_hub`, `minimal_achievableNH_iff_oddPoints_A1NS`,
`minimal_achievableAnywhereNH_iff_oddPoints_A1NS` (NoHandover.lean).

*Proof.* (a) The plan is the template of Lemma 5.5 for the scheduled configuration with no drop-off,
no pick-up and the crossings $\mathrm{Cr}_k = X_k$. It is valid, as every $|X_k|$ is odd, and has $2t -
p$ landings. Its role loads are $\delta(X_k) + \bar\delta(X_k) = w(X_k)$ and it has no link, so its
template value is $\max_k w(X_k)$. Every passenger rides the two legs of one crossing, which are legs of
one plane. (b) By (a), $\mathcal O \subseteq \mathcal A_{\rm nh} \subseteq \mathcal A'_{\rm nh}$, a
feasible plan being a plan of the variant; by Theorem 5.16, every point of $\mathcal A'_{\rm nh}$ is
weakly dominated by a point of $\mathcal O$. Lemma 1.7(a) applies to both inclusions. $\square$

So without hand-over the front reads the hub durations through $w$ only: neither alignment, nor (T),
nor symmetry is needed, and central flights do not change it under (H) or (A1-NS).

**Corollary 5.18 (one plane).** Assume (H) and $p = 1 \le t$. Then $\mathcal F = \mathrm{Min}\,\mathcal
O$: the front of all the feasible plans is the set of the minimal points of $(c(X), w(X))$ over the
multisets $X$ of $2t - 1$ central landings. This holds whether the instance is aligned or not.

*Lean:* `minimal_achievable_iff_oddPoints_one_hub`, `achievableNH_one`, `noHandover_of_one`
(NoHandover.lean).

*Proof.* With one plane every plan has no hand-over, so $\mathcal A = \mathcal A_{\rm nh}$, and Theorem
5.17(b) applies. $\square$

Corollaries 5.6 and 5.13 give the front of one plane under (A1-NS), or under (T) for aligned
durations. Corollary 5.18 needs neither: the instance of Example 5.10 satisfies (AΔ), hence (H)
(Lemma 1.5), and its two cities are crossed.

### Harmful waiting with two planes and with five

Proposition 5.7 shows that a pick-up may have to wait for the passenger it collects, so that the role
loads alone do not give the front. The two results below delimit this. With at most two planes it never
happens, on every instance: the front is read off the role loads (Corollary 5.19). With five planes it
happens within the triangle inequality, on an aligned instance that also satisfies (A1-NS) (Example
5.20). Both come from the working paper `doc/theory/flow-configurations.md` (its Corollary 5.5 and
Example 6.1), whose proofs are written but not machine-checked; here they are proved in Lean, by the
routes described below. For a role configuration, $\max_k \lambda_k$ is its largest role load (0 if
$p = 0$), and $\mathcal K_\lambda$ is the set of the points $(c(\mathrm{cfg}), \max_k
\lambda_k(\mathrm{cfg}))$ of the role configurations with $2t - p$ landings.

**Corollary 5.19 (no harmful waiting with two planes).** Let $p \le 2$. On every instance (any
durations, zero allowed, any central table), every role configuration is scheduled by a valid scheduled
configuration $S$ with $M_{\rm tmpl}(S) = \max_k \lambda_k$; so $m(\mathrm{cfg}) = \max_k \lambda_k$
(Corollary 5.6). Under (A1-NS), or under (T) for an aligned instance, with $p \le t$, $\mathcal F =
\mathrm{Min}\,\mathcal K_\lambda$, and a list is the Pareto front of the feasible plans iff it is the
Pareto front of $\mathcal K_\lambda$.

*Lean:* `sum_take_add_add_sum_drop`, `block_le`, `Sched.Valid.term_le`,
`Sched.Valid.term_le_load_of_self`, `Sched.tmpl_eq_of_term_le`, `RoleConfig.maxRoleLoad`,
`TwoPlanes.epsLe`, `TwoPlanes.crossList`, `TwoPlanes.selfList`, `TwoPlanes.pick_sub_drop`,
`TwoPlanes.sched`, `TwoPlanes.sched_schedules`, `TwoPlanes.sched_valid`, `TwoPlanes.sched_term_le`,
`TwoPlanes.sched_tmpl`, `RoleConfig.exists_sched_tmpl_eq_maxRoleLoad`,
`RoleConfig.maxRoleLoad_le_tmpl`, `RoleConfig.leastTmpl_eq_maxRoleLoad`, `loadPoints`,
`configPoints_eq_loadPoints`, `loadPoints_subset_schedPoints`, `schedPoints_dominated_loadPoints`,
`SchedDominated.minimal_achievable_iff_loadPoints`,
`SchedDominated.isParetoFront_achievable_iff_loadPoints`, `minimal_achievable_iff_loadPoints`,
`isParetoFront_achievable_iff_loadPoints`, `minimal_achievable_iff_loadPoints_aligned`,
`isParetoFront_achievable_iff_loadPoints_aligned` (TwoPlanes.lean).

*Proof.* Every $\lambda_k$ is at most $M_{\rm tmpl}(S)$ for every $S$ that schedules the configuration,
so it suffices to build one valid $S$ whose link terms are all at most $\max_k \lambda_k$.

*Self links.* Let a link $(v, j;\, v, l)$ at $x$ join a drop-off and a pick-up of the same plane $v$. As
$\mathrm{Dr}_v[j] = \mathrm{Pk}_v[l] = x$, $\mathrm{Pre}_v(j) + 2d_x \le 2\delta(\mathrm{Dr}_v)$ and
$2\bar d_x + \mathrm{Suf}_v(l) \le 2\bar\delta(\mathrm{Pk}_v)$, so its term is at most $2\delta(\mathrm
{Dr}_v) + 2\bar\delta(\mathrm{Pk}_v) \le \lambda_v$, whatever the orders. If $p \le 1$, every link is a
self link, and any valid $S$ that schedules the configuration will do (Corollary 5.6).

*One block (Lemma 5.1 of the working paper).* Let $L = (x_0, \dots, x_{m-1})$ list cities in
nondecreasing order of $\varepsilon_x = d_x - \bar d_x$, and let $f(j) = 2\sum_{i < j} d_{x_i} + d_{x_j}
+ \bar d_{x_j} + 2\sum_{i > j} \bar d_{x_i}$. If $\varepsilon_{x_j} \ge 0$, every $x_i$ with $i > j$ has
$\bar d_{x_i} \le d_{x_i}$, and $\bar d_{x_j} \le d_{x_j}$, so $f(j) \le 2\delta(L)$. Otherwise every
$x_i$ with $i < j$ has $d_{x_i} \le \bar d_{x_i}$, and $d_{x_j} \le \bar d_{x_j}$, so $f(j) \le
2\bar\delta(L)$. In both cases $f(j) \le \max(2\delta(L), 2\bar\delta(L))$. (The working paper shows
that $f$ is convex and bounds its two ends; the case split is shorter.)

*Two planes.* Let $p = 2$, and write $\bar k$ for the plane other than $k$. Plane $k$ links the drop-offs
$\mathrm{Dr}_k \cap \mathrm{Pk}_k$ (the multiset of the smaller counts, city by city) to its own
pick-ups. Its other drop-offs, $\mathrm{Dr}_k - \mathrm{Pk}_k$, are the other pick-ups of $\bar k$: by
the balance $\mathrm{Dr}_1 + \mathrm{Dr}_2 = \mathrm{Pk}_1 + \mathrm{Pk}_2$, $\mathrm{Pk}_{\bar k} -
\mathrm{Dr}_{\bar k} = \mathrm{Dr}_k - \mathrm{Pk}_k$. Let $L_k$ list $\mathrm{Dr}_k - \mathrm{Pk}_k$
in nondecreasing order of $\varepsilon$, and $\Sigma_k$ list $\mathrm{Dr}_k \cap \mathrm{Pk}_k$ in any
order. Let $S$ have the drop-offs $L_k$ then $\Sigma_k$ and the pick-ups $\Sigma_k$ then $L_{\bar k}$,
the $l$-th pick-up of $\Sigma_k$ linked to the $l$-th drop-off of $\Sigma_k$ and the $j$-th pick-up of
$L_{\bar k}$ in $\mathrm{Pk}_k$ to the $j$-th drop-off of $L_{\bar k}$ in $\mathrm{Dr}_{\bar k}$. It is
valid and schedules the configuration. A link of the second kind, at the $j$-th city of $L = L_{\bar
k}$, has $\mathrm{Pre} = 2\sum_{i < j} d(L[i])$, as $L$ begins $\mathrm{Dr}_{\bar k}$, and $\mathrm{Suf}
= 2\sum_{i > j} \bar d(L[i])$, as $L$ ends $\mathrm{Pk}_k$: its term is $f(j) \le \max(2\delta(L),
2\bar\delta(L)) \le \max(\lambda_{\bar k}, \lambda_k)$ by the block bound, since $L$ is part of the
drop-offs of $\bar k$ and of the pick-ups of $k$. The links of the first kind are self links.

*The front.* Under (A1-NS), Theorem 5.3, and under (T) for an aligned instance, Theorem 5.12, give the
conclusion of Theorem 5.3. Then $\mathcal K_\lambda \subseteq \mathcal K_S \subseteq \mathcal A$, by
the schedules above and Lemma 5.5, and every point of $\mathcal A$ is weakly dominated by a point of
$\mathcal K_S$, which is weakly dominated by the point of the role configuration it schedules, in
$\mathcal K_\lambda$, of the same cost and with $\max_k \lambda_k \le M_{\rm tmpl}(S)$. Lemma 1.7 gives
both claims, as in the proof of Corollary 5.6. $\square$

So with at most two planes the role-load bound of Corollary 5.4 is exact, and no pick-up waits
harmfully. The proof uses $p \le 2$ twice: a plane's cross drop-offs all go to one plane, and its cross
pick-ups all come from one plane, so that one sorted block serves both.

**Example 5.20 (harmful waiting within the triangle inequality).** Take $n = 2$, $d = (2, 1)$, $\bar d =
(3, 1)$, $c = (0, 1)$, $t = 11$ and $p = 5$, so $s = 17$. The central table $d_c(1, 2) = d_c(2, 1) = 3$,
$d_c(1, 1) = 4$, $d_c(2, 2) = 2$ satisfies (AΔ), hence (T), and (A1-NS); the instance is aligned, and
$\bar d_x \le d_x + d_y + \bar d_y$ and $d_x \le \bar d_x + d_y + \bar d_y$ for all cities $x$, $y$.
For every central table satisfying (A1-NS) or (T):

(a) Some role configuration with 17 landings has cost 5 and every $\lambda_k = 14$, and every role
configuration with 17 landings and every $\lambda_k \le 14$ costs at least 5.

(b) Every valid scheduled configuration with 17 landings and cost at most 5 has $M_{\rm tmpl} > 14$. In
particular the configuration of (a) has $m(\mathrm{cfg}) > 14 = \max_k \lambda_k$.

(c) Every feasible plan of makespan at most 14 costs at least 6, and some feasible plan has cost 6 and
makespan 14.

So $(5, 14)$ is a minimal point of $\mathcal K_\lambda$, but no feasible plan has cost at most 5 and
makespan at most 14: the conclusion of Corollary 5.19 fails for $p = 5$.

*Lean:* `Sched.Valid.sum_load_eq` (TriWaiting.lean); `TriWaiting.net`, `TriWaiting.net_ATri`,
`TriWaiting.net_ATriHub2`, `TriWaiting.net_A1NS`, `TriWaiting.aligned`, `TriWaiting.net_aligned`,
`TriWaiting.net_phi`, `TriWaiting.schedDominated`, `TriWaiting.cfg5`, `TriWaiting.cfg5_load`,
`TriWaiting.sum_load_add_three_mul_cost`, `TriWaiting.sum_roleLoad_add_three_mul_cost`,
`TriWaiting.cheapest_roleConfig`, `TriWaiting.loads_eq_of_cost_le`, `TriWaiting.plane_cases`,
`TriWaiting.tmpl_gt_of_cost_le`, `TriWaiting.cfg5_maxRoleLoad`, `TriWaiting.maxRoleLoad_lt_leastTmpl`,
`TriWaiting.cost_ge_of_makespan_le`, `TriWaiting.sched6`, `TriWaiting.sched6_valid`,
`TriWaiting.sched6_tmpl`, `TriWaiting.mem_achievable_6_14`, `TriWaiting.leastCost_14`,
`TriWaiting.harmful_waiting`, `TriWaiting.front_ne_loadPoints` (TriWaiting.lean).

*Proof.* The kernel decides the hypotheses on the table. (a) Planes 1 and 2 drop off three times at city
1 and cross at city 2 ($\lambda_k = 12 + 2$), planes 3, 4 and 5 cross at city 2 and pick up twice at
city 1 ($\lambda_k = 2 + 12$); the cost is 5, one per crossing. For the lower bound, the role loads of
a valid $S$ sum to $\sum (d_x + \bar d_x)$ over its landings: by the balance, $2\delta(\sum_k
\mathrm{Dr}_k) + 2\bar\delta(\sum_k \mathrm{Pk}_k) = (\delta + \bar\delta)(\sum_k \mathrm{Dr}_k) +
(\delta + \bar\delta)(\sum_k \mathrm{Pk}_k)$. Here $d_x + \bar d_x$ is 5 at city 1 and 2 at city 2, and
the cost counts the landings at city 2, so $\sum_k \lambda_k + 3c(S) = 85$ for 17 landings. Loads at
most 14 on five planes give $c(S) \ge 5$. A role configuration is scheduled by some $S$ with its loads
and cost (Corollary 5.6).

(b) Let $c(S) \le 5$ and, against the claim, $M_{\rm tmpl}(S) \le 14$; then every $\lambda_k \le 14$,
so by the identity every $\lambda_k = 14$ and $c(S) = 5$. A plane with $a$ drop-offs and $b$ pick-ups
at city 1, $x$ crossings at city 1 and $y$ landings at city 2 has $\lambda_k = 4a + 6b + 5x + 2y$ and an
odd number of crossings. If $y = 0$, $x$ is odd and $\lambda_k$ is odd; so every plane costs at least 1,
hence exactly 1. If its landing at city 2 is not a crossing, $x$ is odd again; so it is a crossing, $x$
is even, $4a + 6b + 5x = 12$, and $(a, b, x) = (3, 0, 0)$ or $(0, 2, 0)$: every plane is a *dropper*
(drop-offs at 1, 1, 1 and a crossing at 2) or a *picker* (a crossing at 2 and pick-ups at 1, 1). The
balance at city 1 gives $3D = 2P$ with $D + P = 5$: two droppers and three pickers. The first pick-up
of a picker has $\mathrm{Suf} = 6$, at city 1, and is linked to the $j$-th drop-off of a dropper (a
picker has no drop-off), with $\mathrm{Pre} = 4j$: its term $4j + 11 \le 14$ forces $j = 0$. So the
matching sends the first pick-ups of the three pickers injectively to the first drop-offs of the two
droppers, which is impossible.

(c) Theorem 5.3 under (A1-NS), or Theorem 5.12 under (T) (the instance is aligned for every table),
turns a feasible plan of cost $C$ and makespan at most 14 into a valid $S$ with 17 landings, $c(S) \le
C$ and $M_{\rm tmpl}(S) \le 14$; by (b), $C \ge c(S) \ge 6$. For the plan, let plane 1 cross once at
city 1 and four times at city 2 ($\lambda_1 = 13$, cost 4), planes 2 and 3 cross at city 2 and pick up
twice at city 1 (14, cost 1 each), planes 4 and 5 drop off twice at city 1 and cross at city 1 (13,
cost 0), the pick-ups of plane 2 linked in order to the drop-offs of plane 4, those of plane 3 to those
of plane 5. The link terms are 11 and 9, so $M_{\rm tmpl} = 14$, and the template is a feasible plan of
cost 6 and makespan 14 (Lemma 5.5).

For the last sentence: a point of $\mathcal K_\lambda$ below $(5, 14)$ has every $\lambda_k \le 14$, so
cost at least 5 by (a), and then $\sum_k \lambda_k \ge 70$, so its largest load is 14. $\square$

The search of Proposition 8.6, which proves Proposition 5.7(b), would enumerate 31,152,324 tuples of
plane options here, against 10,139 for Proposition 5.7; the counting argument above replaces it. The
inequalities on $d$ and $\bar d$ in the statement are the hypothesis (AΔ-path) of revision 2 of this
note, under which its Conjecture 6.5 excluded harmful waiting; revision 3 dropped that conjecture, as
the instance of Proposition 5.7 violates $d_x \le \bar d_x + d_y + \bar d_y$ ($19 > 11 + 3 + 3$).
Example 5.20 refutes it under its own hypothesis, with (AΔ), (A1-NS) and alignment besides. The working
paper reports, as evidence only, that an exhaustive search over two cities under (AΔ-path) found no
harmful waiting with three or four planes, and records the case $p \in \{3, 4\}$ as open.

### Guarantees for every instance

Corollaries 5.6 and 5.13 give the front under (A1-NS), or under (T) for an aligned instance. For an
instance with a crossed pair of cities whose central flights violate (A1-NS), only the fronts of the
plans without hand-over and of one plane are known (Theorem 5.17, Corollary 5.18). The two results
below hold for every central table under the hub triangles, crossed pairs included. They come from the
working paper `doc/theory/guarantees.md` (its Theorems 3.1 and 3.2), whose proofs are written but not
machine-checked; here they are proved in Lean, by the routes described below. $w_x = d_x + \bar d_x$
is the crossing weight of Definition 5.14.

**Theorem 5.21 (as many planes as passengers).** Assume (H) and $t \ge 1$. Nothing else is assumed on
the durations or on the central table.

(a) For every number of planes, every feasible plan with cost $C$ and makespan $M$ has a central city
$x$ with $w_x \le M$ and $t\,c_x \le C$. So a feasible plan of makespan at most $M$ costs at least $t
\min\{c_x : w_x \le M\}$.

(b) Let $p = t$. For every central city $x$, and without (H), $(t\,c_x, w_x)$ is the point of a
feasible plan, in which every plane carries one passenger through $x$. Under (H),
$$\mathcal F = \mathrm{Min}\,\{(t\,c_x,\ w_x) : x \text{ a central city}\}.$$

*Lean:* `endTime_le_of_forall_arr_le`, `Feasible.arr_le_planMakespan`, `exists_plan_replicate`,
`exists_plan_cross_one`, `Feasible.exists_pax_cross_landing`, `Feasible.exists_cross_city_mul_cost_le`, `crossPoints`,
`crossPoints_subset_achievable`, `achievable_dominated_crossPoints`,
`minimal_achievable_iff_crossPoints_of_eq` (Guarantees.lean).

*Proof.* (a) Fix a passenger. The legs that carry it form, in some order, a route from $C_I$ at time
0 that ends in $C_G$ (Definition 1.2). On a route each leg leaves no earlier than the previous one
arrives, so the durations of its legs add up to at most its last arrival, and every leg of the plan
arrives by $M$. By Lemma 5.15(a), whose hypothesis on central legs is the first half of (H), one of
these legs lands in a central city $y$ with $w_y \le M$. A leg carries at most one passenger, so the
legs chosen for the $t$ passengers are $t$ different legs, landing in cities $y_1, \dots, y_t$, and $C
\ge \sum_\pi c_{y_\pi} \ge t \min_\pi c_{y_\pi}$. Take for $x$ a city $y_\pi$ of least cost; this
needs $t \ge 1$.

(b) The partition with $X_k = \{x\}$ for every plane has $p = t$ groups of size one and $t = 2t - p$
landings, so by Theorem 5.17(a) it is flown by a feasible plan of cost $t\,c_x$ and makespan $w_x$.
Under (H), by (a), every point of $\mathcal A$ is weakly dominated by one of these points, and Lemma
1.7(a) applies. $\square$

So with as many planes as passengers the front reads the hub durations through $w$ only: neither (T),
nor alignment, nor symmetry is needed, the number of cities plays no role, and central flights do not
change the front. (a) is a lower bound for every $p$; (b) gives the front for $p = t$ only.

**Theorem 5.22 (the fastest point when $p$ divides $t$).** Let $t = qp$ with $q \ge 1$ and $p \ge 1$,
let $\Phi_0 = \min_x w_x$, and let $x_0$ be a central city with $w_{x_0} = \Phi_0$. Nothing is assumed
on the central table beyond what each part states.

(a) For all durations and every central table, some feasible plan has makespan $(2q - 1)\,\Phi_0$ and
cost $s\,c_{x_0}$. Under (H), or under (H) for the durations to $C_G$ (Proposition 3.7(b)), every
feasible plan has makespan at least $(2q - 1)\,\Phi_0$, which is the bound $W$ of Proposition 3.7(b).

(b) Assume (T), and $d_x \ge 1$ and $\bar d_x \ge 1$ for every central city. Let $c_0 = \min\{c_x :
w_x = \Phi_0\}$. Every feasible plan of makespan at most $(2q - 1)\,\Phi_0$ costs at least $s\,c_0$,
and every leg of it that leaves a hub lands in a city $x$ with $w_x = \Phi_0$. So
$$\big(s\,c_0,\ (2q - 1)\,\Phi_0\big)$$
is the point of a feasible plan, no feasible plan is faster, and no feasible plan with this makespan
is cheaper: it is the point of $\mathcal F$ with the least makespan.

*Lean:* `workBound_of_dvd`, `Feasible.fastest_le_makespan_of_dvd`, `minOf_wcross_eq`,
`fastest_makespan_of_dvd`, `Network.IsPotential.legRise_add_legFall_eq`,
`Feasible.mul_le_sum_riseSum`, `Feasible.legRise_add_legFall_eq_of_makespan_le`,
`Feasible.wcross_eq_of_src_isHub`, `hubDepartures`, `hubDepartures_add_final`,
`PlaneFeasible.hubDepartures_eq`, `Feasible.le_sum_hubDepartures`,
`hubDepartures_mul_le_landCostSum`, `Feasible.fastest_cost_of_dvd`, `fastest_point_of_dvd`,
`minimal_achievable_fastest_of_dvd`, and `exists_plan_replicate` of Theorem 5.21 (Guarantees.lean).

*Proof.* (a) The partition in which every plane has $2q - 1$ landings at $x_0$ has groups of odd size
and $p\,(2q - 1) = s$ landings; by Theorem 5.17(a) it is flown by a feasible plan of cost $s\,c_{x_0}$
and makespan $(2q - 1)\,w_{x_0}$. As $s\,\Phi_0 = p\,(2q - 1)\,\Phi_0$, the bound of Proposition 3.7(b)
is $W = (2q - 1)\,\Phi_0$.

(b) Let $M \le (2q - 1)\,\Phi_0$ be the makespan of a feasible plan, and take a potential with $\Phi =
\Phi_0$. As in the proof of Proposition 3.7, let $R_k$ and $B_k$ be the sums of the rises and of the
falls of the potential along the legs of plane $k$. The route of the plane goes from $C_I$ to $C_G$,
so $R_k = \Phi_0 + B_k$; a leg rises or falls by at most its duration, and the durations of the legs of
a plane add up to at most $M$, so $R_k + B_k \le M$. Hence $2R_k \le M + \Phi_0 \le 2q\,\Phi_0$, that
is $R_k \le q\,\Phi_0$ for every plane. The passengers need $\sum_k R_k \ge t\,\Phi_0 = p\,q\,\Phi_0$.
So every $R_k$ is $q\,\Phi_0$, every $B_k$ is $(q - 1)\,\Phi_0$, and $R_k + B_k = (2q - 1)\,\Phi_0 \ge M$
is at most the sum of the durations of the legs of plane $k$: the inequalities between the rise plus
the fall of a leg and its duration, which add up to an equality, are equalities. So every leg of the
plan changes the potential by exactly its duration, for every potential with $\Phi = \Phi_0$.

Apply this to the two potentials of Proposition 3.7(b), which exist under (T). A leg $C_I \to x$ lasts
$d_x$ and rises by $\Phi_0 - \min(\bar d_x, \Phi_0)$ for the second one; as $d_x \ge 1$, this gives
$\bar d_x < \Phi_0$ and $d_x + \bar d_x = \Phi_0$. A leg $C_G \to x$ lasts $\bar d_x$ and falls by
$\Phi_0 - \min(d_x, \Phi_0)$ for the first one; as $\bar d_x \ge 1$, again $w_x = \Phi_0$. No flight
joins two hubs, so every leg that leaves a hub lands in a central city $x$ with $w_x = \Phi_0$, at a
cost of at least $c_0$.

Along a route, the number of legs that leave a hub plus the indicator that it ends in a hub is the
number of hub arrivals plus the indicator that it starts in a hub, by induction on the legs. A
feasible plane starts and ends in a hub, so it leaves a hub $h_k$ times, and by Lemma 3.3 the plan has
at least $s$ legs that leave a hub. It costs at least $s\,c_0$. With (a) for a city $x_0$ of cost
$c_0$, the three assertions on the point follow; a point of $\mathcal A$ below it has the same
makespan by the second and the same cost by the third, so the point is minimal. $\square$

The hub durations at least 1 are used in (b) only, where a leg of duration 0 would change no
potential; the working paper reports an argument without this hypothesis, which is not formalised.
When $p$ does not divide $t$ the theorem says nothing: it gives neither the least makespan nor the
cost at that makespan.

### Thread configurations: the front for $t = p + r$ under (AΔ)

The results below describe the front of all plans under (AΔ) for an instance with crossed pairs of
cities, by a family of plans indexed by $r = t - p$. They come from the working paper
`doc/theory/thread-configurations.md` (its Definition 2.1, Theorem 3.2 and Corollary 3.3; the case $r
= 1$ is Theorem 7.7 of `doc/theory/guarantees.md`). The working paper proves them on integral flows
in a time-expanded network; that model and its lemmas (its Lemmas 1.2 and 3.1) are not
machine-checked. Lean proves the statements below directly on the plans of Definition 1.2, by another
route: the legs of a plan keep their identity, and no flow is used. The proof of Theorem 5.24 written
below is the proof that Lean checks, step for step, with the declarations of every step; the working
paper's proof on flows is an earlier proof of the same statements, and its §3 says how the two
correspond.

**Definition 5.23 (thread configurations).** Let $p, r \ge 0$. A *thread configuration* for $p$ planes
and $r$ *return routes* consists of

* for every route $k < r$, a list of cities $y^k_1, \dots, y^k_{m_k - 1}$: the route is $C_G = y^k_0
  \to y^k_1 \to \dots \to y^k_{m_k - 1} \to y^k_{m_k} = C_I$, and its *flights* are $e^k_i = (y^k_{i-1}
  \to y^k_i)$, $1 \le i \le m_k$, of durations $\ell^k_i$;
* for every plane, its *block*: a list of flights, those it flies, in order;
* for every plane and every $j \ge 0$, a city $z$, used when the way of the plane to its $(j +
  1)$-th flight (to $C_G$, after its last one) goes from $C_I$ to $C_G$ (a *connection*).

It is *valid* if every route has at least one city, the cities of a route are distinct, and every
flight of every route is in exactly one block, once. The *way* from $a$ to $b$ through $z$ lasts $h_z(a,
b)$: $0$ if $a = b$, the duration of the flight $a \to b$ if there is one, and $w_z = d_z + \bar d_z$
otherwise (from $C_I$ to $C_G$, through $z$). A *timetable* gives every flight $f$ a departure
$\mathrm{dep}(f)$ such that, for every block $(f_1, \dots, f_j)$, with $o(f)$ and $v(f)$ the origin and
the destination of $f$ and $z_i$ the city of the plane for its $i$-th way,
$$h_{z_1}(C_I, o(f_1)) \le \mathrm{dep}(f_1),\qquad \mathrm{dep}(f_i) + \ell(f_i) + h_{z_{i+1}}(v(f_i),
o(f_{i+1})) \le \mathrm{dep}(f_{i+1}),$$
and, for every route, $\mathrm{dep}(e^k_{i+1}) \le \mathrm{dep}(e^k_i) + \ell^k_i$ for $1 \le i <
m_k$. The plane of the block arrives in $C_G$ at $\mathrm{dep}(f_j) + \ell(f_j) + h_{z_{j+1}}(v(f_j),
C_G)$, and a plane with an empty block at $w_{z_1}$. The *latest arrival* of a timetable is the latest
of these; the *makespan* of the configuration is the least latest arrival over its timetables ($\infty$
if it has none), and it is attained when finite. The *landings* of the configuration are the cities
$y^k_i$, $1 \le i < m_k$, of its routes, the city $b$ of every way from $a \ne b$ to a city $b$, and
the city $z$ of every way from $C_I$ to $C_G$; its *cost* is their cost. $\mathcal T$ is the set of
the points (cost, latest arrival) of the valid thread configurations with a timetable.

*Lean:* `ThreadConfig`, `ThreadConfig.orig`, `ThreadConfig.dest`, `ThreadConfig.flights`,
`ThreadConfig.Valid`, `Network.hop`, `hopLandings`, `ThreadConfig.len`, `ThreadConfig.BlockOK`,
`ThreadConfig.blockArr`, `ThreadConfig.IsTimetable`, `ThreadConfig.arrival`, `ThreadConfig.makespan`,
`ThreadConfig.blockLandings`, `ThreadConfig.landings`, `ThreadConfig.cost`, `threadPoints`,
`ThreadConfig.IsTimetable.makespan_le`, `ThreadConfig.exists_isTimetable_of_makespan_eq`,
`ThreadConfig.IsTimetable.min` (Threads/Config.lean).

A flight of a route never starts in $C_I$ and never ends in $C_G$, so a way goes from $C_I$ or a city
to a city or $C_G$, and the only pair without flight is $(C_I, C_G)$. A route may occur several times,
two routes may share cities, and the flights of two routes are different flights even with the same
origin and destination. The flight-by-flight minimum of two timetables is a timetable
(`ThreadConfig.IsTimetable.min`). The working paper describes the makespan as the largest weight of a
path of a precedence graph: Definition 5.26 and Theorem 5.27. For $p = 0$ there is no plane and the
latest arrival is 0 (`ThreadConfig.arrival` is a supremum over the planes). The Lean definitions agree
with this definition on the valid configurations, which are the only ones in $\mathcal T$; for a
configuration that is not valid, `ThreadConfig.len` gives the duration 0 to a flight that does not
exist, and `Network.hop` is $w_z$ for every pair of different locations without a flight.

*On the word "thread".* A thread, here, is not a thread of execution (the option `--threads` of `zeno`
counts those). It is the path of an empty seat through a plan: it rides a flight that is flown empty,
and where the plane then takes a passenger it goes back to the flight that brought that passenger
(steps B1 and B2 of the proof of Theorem 5.24). In the terms of network flows a thread is an
alternating path: a path of the residual graph of the passengers' flow in the time-expanded network
(`doc/theory/thread-configurations.md`, §1). In the terms of vehicle scheduling the flights it rides
are deadhead legs; read in the order of the thread they form a *return route* from $C_G$ to $C_I$,
and the flights of the routes that one plane flies, in order, are its *block*. A thread configuration
keeps the return routes and the blocks, and forgets the rest of the plan. A block, here, is the list
of the flights of the routes that one plane flies; it is not the *vehicle block* of transit
scheduling, which is the whole sequence of the trips of one vehicle. In the parametrization of the
earlier papers (EvoCOP 2015 and arXiv:2304.14659; "The per-PPP greedy of both papers", §4) a plan has
$t$ eastbound and $t - p$ westbound landings, $2t - p$ in all, and a westbound landing is a return
route through one city: flown by one plane it is a crossing $\bar A$, and shared by two planes at the
city it is a drop-off $B$ and a pick-up $\bar B$ there (the types of §3). A thread configuration
differs by its return routes through several cities and its ways between two cities, and by its
timetable in place of a sum of durations for each plane: a plane may have to wait (harmful waiting,
Proposition 5.7 and Example 5.20).

**Theorem 5.24 (thread configurations and plans).** Let $p, r \ge 0$ and $t = p + r$.

(a) For all durations and every central table, a valid thread configuration with a timetable is flown
by a feasible plan with $p$ planes and $t$ passengers whose central landings are the landings of the
configuration, so that its cost is that of the configuration, and whose makespan is the latest arrival
of the timetable. So $\mathcal T \subseteq \mathcal A$.

(b) Assume (AΔ), and that every flight between two different locations lasts at least 1. Every
feasible plan with $p$ planes and $t$ passengers, of makespan $M$, has a valid thread configuration
with a timetable of latest arrival at most $M$ whose landings form a sub-multiset of the central
landings of the plan. So every point of $\mathcal A$ is weakly dominated by a point of $\mathcal T$.

*Lean:* `hopLegs`, `ThreadConfig.blockLegs`, `ThreadConfig.plan`,
`ThreadConfig.Valid.planeFeasible_plan`, `ThreadConfig.Valid.planLandings_plan`,
`ThreadConfig.planMakespan_plan` (Threads/ConfigPlan.lean); `ThreadConfig.Valid.next`,
`ThreadConfig.Valid.paxOf`, `ThreadConfig.Valid.pax_plan`, `ThreadConfig.exists_plan`
(Threads/ConfigPax.lean); `Network.Positive`, `Network.ATri.hop_add_le_endTime`,
`hopLandings_le_routeLandings` (Threads/Shortest.lean); `ThreadSys`, `ThreadSys.Step`,
`ThreadSys.Base`, `ThreadSys.OK`, `ThreadSys.OK.onTrack`, `ThreadSys.OK.isRoute_track`
(Threads/System.lean); `dropLoops`, `Feasible.dropLoops`, `threadNext`, `exists_threads_of_chains`,
`Feasible.exists_threadSys` (Threads/OfPlan.lean); `ThreadSys.OK.shortcut`, `ThreadSys.contract`,
`ThreadSys.Base.contract`, `ThreadSys.Base.contract_loop`, `ThreadSys.OK.loop`, `ThreadSys.OK.delay`
(Threads/Moves.lean); `ThreadSys.Normal`, `ThreadSys.OK.exists_normal`, `ThreadSys.flown`,
`ThreadSys.Flown`, `ThreadSys.OK.flown_spec` (Threads/Normal.lean); `exists_via_of_isRoute`,
`ThreadSys.OK.exists_threadConfig` (Threads/Extract.lean); `threadPoints_subset_achievable`,
`Feasible.exists_threadConfig`, `achievable_dominated_threadPoints` (Threads/Front.lean).

*Proof.* The proof is the one that the Lean files of `lean/ZenoFront/Threads/` check: steps A1 to A3
are part (a), steps B0 to B7 part (b). Each step names its declarations; the facts left to Lean without
a written argument are listed after step B7. The proof works on the legs of a plan: no flow and no
time-expanded network is used. (The working paper proves the same statements on flows; how the two
proofs correspond is in its §3.)

*Conventions.* For a leg $x$, $\mathrm{src}(x)$, $\mathrm{dst}(x)$, $\mathrm{dep}(x)$ and
$\mathrm{arr}(x)$ are its origin, its destination, its departure and its arrival. Routes are those of
Definition 1.2; the *end* of a route from $a$ at $\tau$ is the destination and the arrival of its last
leg, and $a$ and $\tau$ if it has no leg. A *partial injection* on a finite set is an injective map $f$
defined on a part of the set. A *source* of $f$ is an element that is not a value of $f$, a *sink* an
element where $f$ is not defined, and the *track* of a source $s$ is the list $s, f(s), f(f(s)),
\dots$ It has no repetition and ends at a sink, and the tracks of two different sources have no
common element.

*Lean:* `Leg`, `Flies`, `IsRoute`, `finalLoc`, `endTime` (Plan.lean); `walk`, `walk_isChain`,
`walk_nodup`, `walk_getLast?`, `mem_walk`, `source_eq_of_mem_walk`, `OnTrack.exists_sink`
(PartialInj.lean).

*Part (a).* Let $K$ be a valid configuration and $\mathrm{dep}$ a timetable. No hypothesis is made on
the durations.

*Step A1 (the legs of a plane).* Let $(f_1, \dots, f_j)$ be the block of a plane, $j \ge 0$. The plane
has $j + 1$ ways: way $i$ goes from $a_i$ to $b_i$ through $z_i$ and starts at $\sigma_i$, where $a_1 =
C_I$, $\sigma_1 = 0$, $a_i = v(f_{i-1})$ and $\sigma_i = \mathrm{dep}(f_{i-1}) + \ell(f_{i-1})$ for $i
\ge 2$, $b_i = o(f_i)$ for $i \le j$, and $b_{j+1} = C_G$. The legs of a way from $a$ to $b$ through
$z$ that starts at $\sigma$ are: none if $a = b$; the leg $a \to b$ that leaves at $\sigma$, if this
flight exists; and otherwise the legs $a \to z$, leaving at $\sigma$, and $z \to b$, leaving at $\sigma
+ d_z$ and arriving at $\sigma + d_z + \bar d_z$. In each case they are a route from $a$ at $\sigma$
that ends in $b$ at $\sigma + h_z(a, b)$. The plane flies way 1, the leg of $f_1$ from
$\mathrm{dep}(f_1)$ to $\mathrm{dep}(f_1) + \ell(f_1)$, way 2, and so on, and way $j + 1$ at the end.
Validity is used here: a flight of a block is a flight $e^k_i$ of a route, so it does not leave $C_I$
and does not arrive in $C_G$, and it is a flight of the instance, because the route has a city and
therefore does not fly from $C_G$ to $C_I$. So every way goes from $a \ne C_G$ to $b \ne C_I$, and
when it has no direct flight and $a \ne b$ it goes from $C_I$ to $C_G$: its two legs are the flights
$C_I \to z$ and $z \to C_G$. Hence every leg of the plane is a flight. The block inequalities of
Definition 5.23 say $\sigma_i + h_{z_i}(a_i, b_i) \le \mathrm{dep}(f_i)$ for $i \le j$: the legs of the
plane are a route from $C_I$ at time 0, it ends in $C_G$ at $\sigma_{j+1} + h_{z_{j+1}}(a_{j+1}, C_G)$,
the arrival of the plane in Definition 5.23, and it lands in the cities that the definition lists: the
city $b$ of a way to a city $b \ne a$, the city $z$ of a way from $C_I$ to $C_G$, and the destination
of every flight that arrives in a city.

*Lean:* `hopLegs`, `isRoute_hopLegs`, `finalLoc_hopLegs`, `endTime_hopLegs`, `flies_of_mem_hopLegs`,
`routeLandings_hopLegs`, `ThreadConfig.blockLegs`, `ThreadConfig.plan`,
`ThreadConfig.Valid.flies_of_mem_blockLegs`, `ThreadConfig.isRoute_blockLegs`,
`ThreadConfig.finalLoc_blockLegs`, `ThreadConfig.endTime_blockLegs`,
`ThreadConfig.Valid.routeLandings_blockLegs`, `ThreadConfig.Valid.planeFeasible_plan`,
`ThreadConfig.Valid.planLandings_plan`, `ThreadConfig.planMakespan_plan` (ConfigPlan.lean);
`ThreadConfig.orig_ne_ci`, `ThreadConfig.dest_ne_cg`, `ThreadConfig.Valid.duration_eq` (Config.lean).

*Step A2 (the next way of a passenger).* The legs of the flights carry no passenger. Way $i$ of a plane
is *due* at $\mathrm{dep}(f_i)$ if $i \le j$, and at its end if $i = j + 1$; by the block inequalities
every way is over when it is due. Define a partial map $\nu$ on the ways of all the planes: if the
flight that a plane flies after its way $W$ is $e^k_{i+1}$ with $i \ge 1$, then $\nu(W)$ is the way
that follows the flight $e^k_i$ in the block that contains it. By validity every flight is at one place
of one block, so $\nu$ is well defined and injective. If $\nu(W) = W'$, then $W$ ends at the origin of
$e^k_{i+1}$, which is the destination of $e^k_i$, where $W'$ begins; and $W$ is due at
$\mathrm{dep}(e^k_{i+1}) \le \mathrm{dep}(e^k_i) + \ell^k_i$, which is when $W'$ starts: this is the
inequality of the routes in Definition 5.23, and its only use. A way where $\nu$ is not defined ends in
$C_G$: it is the last way of a plane, or the flight after it is the first flight of a route, which
leaves $C_G$ (if the flight after $W$ is $e^k_{i+1}$ with $i \ge 1$, the flight $e^k_i$ is in a block
by validity, so $\nu(W)$ is defined). The first way of every plane and, for every route $k$, the way
that follows its last flight $e^k_{m_k}$ are $p + r$ different ways (a first way follows no flight, and
two ways that follow last flights follow different flights, each at one place of one block); each is a
source of $\nu$ (no flight comes before a first way, and a route has no flight after its last one) and
each begins in $C_I$.

*Lean:* `ThreadConfig.Seg`, `ThreadConfig.wayFrom`, `ThreadConfig.wayStart`, `ThreadConfig.wayTo`,
`ThreadConfig.wayDue`, `ThreadConfig.wayLegs`, `ThreadConfig.IsTimetable.blockOK_drop`,
`ThreadConfig.IsTimetable.wayStart_add_hop_le`, `ThreadConfig.Valid.next`,
`ThreadConfig.Valid.next_eq_some`, `ThreadConfig.Valid.wayTo_eq_of_next`,
`ThreadConfig.Valid.wayTo_eq_cg_of_next_eq_none`, `ThreadConfig.Valid.lastSeg`,
`ThreadConfig.Valid.lastSeg_spec`, `ThreadConfig.Valid.srcSeg`, `ThreadConfig.Valid.srcSeg_injective`,
`ThreadConfig.Valid.next_symm_srcSeg`, `ThreadConfig.Valid.wayFrom_srcSeg` (ConfigPax.lean);
`ThreadConfig.Valid.getElem?_inj`, `ThreadConfig.Valid.exists_getElem?` (Config.lean).

*Step A3 (the passengers).* Number the $p + r$ sources of step A2 by the passengers. The legs of a
way carry passenger $\pi$ if the way is on the track of the source of $\pi$, and nobody if the way is
on none of these tracks; a way is on at most one of them. The legs that carry $\pi$ are then the legs
of the ways of its track. In the order of the track they are a route from $C_I$ at time 0: each way
is a route from its beginning that is over when it is due, and the next way of the track begins where
it ends, no earlier than it is due (step A2). The track ends at a sink of $\nu$, so the route ends in
$C_G$. With step A1 the plan is feasible, its central landings are the landings of $K$, and its
makespan is the latest arrival of the timetable. So the point of $K$ and its timetable is in
$\mathcal A$. The cities of a route need not be distinct for this.

*Lean:* `ThreadConfig.Valid.paxOf`, `ThreadConfig.Valid.paxOf_eq_some`, `ThreadConfig.Valid.paxAt`,
`ThreadConfig.Valid.segLegs`, `isRoute_flatMap_of_isChain`, `ThreadConfig.blockLegs_drop`,
`ThreadConfig.filter_blockLegs_drop`, `ThreadConfig.Valid.pax_plan`, `ThreadConfig.exists_plan`
(ConfigPax.lean); `threadPoints_subset_achievable` (Front.lean).

*Part (b).* Assume (AΔ) and that every flight between two different locations lasts at least 1. Let
$P$ be a feasible plan with $p$ planes and $p + r$ passengers.

*Step B0 (no leg from a location to itself).* Delete from the list of every plane the legs $x$ with
$\mathrm{src}(x) = \mathrm{dst}(x)$. A route stays a route with the same end location and an end time
that is no later: the legs after a deleted leg leave from its origin, no earlier than it left. This
holds for the planes and for the legs of every passenger, so the plan stays feasible; its makespan
does not increase and its landings form a sub-multiset of the old ones. So it is enough to prove (b)
for a plan without such a leg. From now on $P$ is one, $M$ is its makespan and $\Lambda$ the multiset
of its central landings; every leg of $P$, being a flight between two different locations, has
$\mathrm{dep} < \mathrm{arr}$. This is how the flights from a city to itself, whose durations are not
constrained, leave the proof.

*Lean:* `dropLoops`, `isRoute_filter_loops`, `routeLandings_filter_le`, `Feasible.dropLoops`
(OfPlan.lean); `Network.Positive` (Shortest.lean).

*Step B1 (thread systems on legs).* A *system* consists of a finite family of legs, some of them
*live*; a partial injection $\nu$ on the family, *the next leg* (of the plane); $p$ legs $s_1, \dots,
s_p$, the *first legs*; and $r$ lists of legs, the *threads*. A *stop* is a leg that has a next leg:
a plane arrives by the leg and leaves by the next one. A *step* from a stop $x$, with next leg $o$, to
a stop $y$ is a *flight step*, $y = o$, or a *wait back*, $\mathrm{dst}(y) = \mathrm{src}(o)$ and
$\mathrm{arr}(y) \le \mathrm{dep}(o)$. The system is *sound for $M$* if

* (P1) every live leg is a flight with $\mathrm{dep} < \mathrm{arr} \le M$;
* (P2) $\nu$ is defined on live legs only and its values are live; a live leg without next leg
  arrives in $C_G$; the live legs that are sources of $\nu$ are exactly $s_1, \dots, s_p$, which are
  live, different from one another, and leave $C_I$;
* (T) every element of a thread is a stop; two consecutive elements of a thread are joined by a step;
  the first element of every thread arrives in $C_G$, and the next leg of its last element leaves
  $C_I$; no leg occurs twice in the $r$ threads together;
* (L) for every leg $x$ with next leg $o$: $\mathrm{dst}(x) = \mathrm{src}(o)$ and $\mathrm{arr}(x)
  \le \mathrm{dep}(o)$.

(P1), (P2) and (T) together are the conditions that every move below keeps at every leg; (L) is
stated apart because a contraction breaks it at one leg for a while. In a sound system
$\mathrm{arr}(x) \le \mathrm{dep}(o) < \mathrm{arr}(o)$ along $\nu$, so $\nu$ has no cycle of live
legs: by induction on its arrival, every live leg is on the track of a source, hence of exactly one
$s_k$. The track of $s_k$ is a route of flights from $C_I$ at time 0 that ends in $C_G$ by $M$: the
*route of plane $k$*. The *landings* of the system are the destinations of its live legs that are
central cities, a multiset; it is the sum of the landings of the routes of the planes. The *flown
legs* of a thread are its elements that are the next leg of the element before them. A system does not
say who rides which leg: once the threads are found, the passengers are forgotten, and step A3 gives
them back at the end.

*Lean:* `ThreadSys`, `ThreadSys.Step`, `ThreadSys.LinkedAt`, `ThreadSys.Base`, `ThreadSys.OK`,
`ThreadSys.landings`, `ThreadSys.track`, `ThreadSys.Base.live_of_mem_thread`,
`ThreadSys.Base.thread_nodup`, `ThreadSys.Base.thread_inj`, `ThreadSys.OK.exists_key`,
`ThreadSys.OK.onTrack`, `ThreadSys.OK.onTrack_start`, `ThreadSys.OK.live_of_mem_track`,
`ThreadSys.OK.exists_mem_track`, `ThreadSys.OK.track_inj`, `ThreadSys.OK.track_nodup`,
`isRoute_map_of_isChain`, `ThreadSys.OK.isRoute_track`, `ThreadSys.OK.finalLoc_track`,
`ThreadSys.OK.flies_of_mem_track` (System.lean); `ThreadSys.OK.landings_eq_sum_track` (Extract.lean);
`ThreadSys.flown` (Normal.lean).

*Step B2 (the threads of a plan).* Claim: the legs of $P$, taken with their plane and their position,
all live, with $\nu(x)$ the leg after $x$ in the list of its plane and $s_k$ the first leg of plane
$k$, carry $r$ threads that make a system sound for $M$, with landings $\Lambda$. Every plane has a
leg, since it ends in $C_G$. (P1) is step B0, and an arrival is at most the end of its plane's route.
(P2) and (L) say that the list of every plane is a route from $C_I$ that ends in $C_G$. For the
threads, every passenger $\pi$ has a *chain* (Lemma 3.2(a)): a list without repetition of legs that
carry $\pi$, the first leaving $C_I$, the last, $z_\pi$, arriving in $C_G$, and each other leg $y$
followed by a leg $o$ with $\mathrm{dst}(y) = \mathrm{src}(o)$, a central city, and $\mathrm{arr}(y)
\le \mathrm{dep}(o)$. A leg carries at most one passenger, so two chains have no common leg. Define
$\psi$ on the legs: for a leg $x$ with next leg $o$, $\psi(x) = o$ if $o$ is in no chain; $\psi(x)$ is
the leg before $o$ in its chain if $o$ is in a chain and is not its first leg; and $\psi(x)$ is not
defined otherwise, nor when $x$ has no next leg.

* $\psi$ is a partial injection. If $\psi(x) = y$, then the next leg $o$ of $x$ is $y$ itself when
  $y$ is in no chain and the leg after $y$ in its chain otherwise, so $y$ determines $o$, and $o$
  determines $x$.
* If $\psi(x) = y$, there is a step from $x$ to $y$: a flight step if $y = o$, and a wait back
  otherwise, by the property of the chains.
* Every $z_\pi$ is a source of $\psi$: it is in a chain, and it arrives in $C_G$, while a leg that
  is followed by another one in a chain arrives in a central city.
* If $\psi$ is not defined at a leg $x$ that has a next leg $o$, then $o$ is the first leg of a chain,
  so $o$ leaves $C_I$.

The legs $z_\pi$ are $p + r$ different sources, so their tracks have no common element and end at
$p + r$ different sinks of $\psi$. A sink of $\psi$ without next leg is the last leg of a plane: there
are at most $p$ of them. So at least $r$ tracks end at a leg whose next leg leaves $C_I$; take $r$ of
them as the threads. Their elements are stops (an element where $\psi$ is defined has a next leg, and
so has the end), consecutive elements are joined by steps, the first one, $z_\pi$, arrives in $C_G$,
and no leg occurs twice. This is the only place where the number of passengers is used.

*Lean:* `Feasible.exists_chain_idx`, `Hop`, `chainNext`, `planSucc`, `planLeg` (LegSystem.lean);
`threadNext`, `threadNext_eq_some`, `hop_of_chainNext`, `step_of_threadNext`,
`src_of_threadNext_eq_none`, `threadNext_symm_last`, `exists_threads_of_chains`,
`routeLandings_eq_sum_map`, `Feasible.exists_threadSys` (OfPlan.lean).

*Step B3 (three moves).* Each move turns a system that is sound for $M$ into one that is sound for
$M$, with $r$ threads, whose landings form a sub-multiset of the landings before. Write a thread as
$A, x, Q, y, B$ when it passes the stop $x$, then the stops of the list $Q$, then the stop $y$; $A$,
$Q$ and $B$ may be empty.

(i) *Shortcut back.* Let a thread be $A, x, Q, y, B$, with $o$ the next leg of $x$, $\mathrm{dst}(y)
= \mathrm{src}(o)$ and $\mathrm{arr}(y) \le \mathrm{dep}(o)$. Replace it by $A, x, y, B$. The new
step from $x$ to $y$ is a wait back, the other steps are old ones, the first and the last element are
the same, and a list that loses elements gets no repetition. The legs, the live legs and $\nu$ do not
change, so neither do (P1), (P2), (L) and the landings.

(ii) *Contraction and forward loop.* Let $x, y$ be consecutive in a thread $A, x, y, B$, with next legs
$o$ and $o'$; $x \ne y$, as a thread has no repetition. The *contraction* of the step from $x$ to $y$
makes $o'$ the next leg of $x$; if $y = o$ (a flight step), $y$ gets no next leg and is no longer live;
if $y \ne o$ (the step is then a wait back), $o$ becomes the next leg of $y$. The other next legs stay,
and $y$ is removed from its thread, which becomes $A, x, B$. Then (P1), (P2) and (T) hold again. (P1)
is clear, as no leg changes and no leg becomes live. For (P2): the new map is a partial injection,
since $x$ and $y$ exchange their next legs or $y$ gives its own to $x$; its live sources are the old
ones, since the only leg that loses its previous leg is $y$ in the first case, where it is not live any
more, and $y$ was then no first leg; $x$ has a next leg, and so has $y$ when it stays live. For (T):
every remaining element of a thread is a stop, and whether there is a step from a stop $u$ to a stop
$v$ depends on the next leg of $u$ and on the legs $v$ and that next leg, and not on the next leg of
$v$. So the steps from the stops other than $x$ and $y$ are unchanged, in every thread, and the step
from $x$ to the first element of $B$ is the old step from $y$, because the next leg of $x$ is now $o'$.
If $y$ was the last element, $x$ is, and its next leg $o'$ leaves $C_I$. No other thread contains $x$
or $y$. For (L): if (L) held at every leg other than $x$ before the contraction, it does after it; the
only new case is the leg $y$ when $y \ne o$, whose next leg is now $o$, and the wait back says
$\mathrm{dst}(y) = \mathrm{src}(o)$ and $\mathrm{arr}(y) \le \mathrm{dep}(o)$. (L) may fail at $x$.

Now let a thread be $A, x, Q, y, B$, with $o'$ the next leg of $y$, and suppose (P1), (P2), (T), and
(L) at every leg other than $x$. Contract the step from $x$ to the first element of $Q$, then the step
from $x$ to the next one, and so on, and at last the step from $x$ to $y$. By induction on the length
of $Q$, the result satisfies (P1), (P2), (T), and (L) at every leg other than $x$; the thread is $A,
x, B$ and the other threads are the same; the next leg of $x$ is $o'$, because the contractions before
the last one do not change the next leg of $y$; the legs are the same and the live legs are among the
old ones. *Forward loop:* if moreover the system was sound, $\mathrm{dst}(y) = \mathrm{dst}(x)$ and
$\mathrm{arr}(x) \le \mathrm{dep}(o')$, then (L) holds at $x$ too, as $\mathrm{src}(o') =
\mathrm{dst}(y) = \mathrm{dst}(x)$: the new system is sound. Its landings are those of a part of the
old live legs. The planes of the stops $x, \dots, y$ have exchanged the rest of their routes, and the
legs that the thread flew between $x$ and $y$ are flown by no plane.

(iii) *Delay.* Let a thread be $A, a, b, c, B$ with $b$ the next leg of $a$ and $c$ the next leg of $b$
(the thread flies $b$ and then $c$, on one plane), and $\mathrm{arr}(b) < \mathrm{dep}(c)$. Replace the
leg $b$ by the same flight arriving at $\mathrm{dep}(c)$. It is a flight of the same duration, it
arrives before $c$ does, hence by $M$, and it leaves later than before, so (L) holds at $a$; (L) holds
at $b$ with equality, the leg $c$ being another leg than $b$ and unchanged. A wait back from $u$, with
next leg $o$, to $v$ asks $\mathrm{arr}(v) \le \mathrm{dep}(o)$: no departure has decreased, and the
only arrival that has changed is that of $b$, which is entered by the flight step from $a$ and occurs
nowhere else in the threads. Origins and destinations are the same, so the landings are.

*Lean:* `ThreadSys.setThread`, `ThreadSys.Base.setThread`, `ThreadSys.OK.shortcut`,
`ThreadSys.ContractRel`, `ThreadSys.contractSucc`, `ThreadSys.contract`,
`ThreadSys.contract_succ_eq_some`, `ThreadSys.contract_succ_left`, `ThreadSys.contract_succ_right`,
`ThreadSys.contract_succ_of_ne`, `ThreadSys.contract_live_subset`, `ThreadSys.mem_contract_live`,
`ThreadSys.step_contract_of_ne`, `ThreadSys.step_contract_left`, `ThreadSys.Base.contract`,
`ThreadSys.linkedAt_contract`, `ThreadSys.Base.ne_of_thread_eq`, `ThreadSys.Base.contract_thread`,
`ThreadSys.Base.contract_thread_of_ne`, `ThreadSys.Base.contract_loop`, `ThreadSys.OK.loop`,
`ThreadSys.delayLeg`, `ThreadSys.delay`, `ThreadSys.delay_leg_of_ne`, `ThreadSys.delay_leg_self`,
`ThreadSys.delay_dst`, `ThreadSys.delay_src`, `ThreadSys.OK.delay` (Moves.lean);
`ThreadSys.landings_le_of_subset`, `ThreadSys.landings_delay` (Normal.lean).

*Step B4 (the moves stop).* Call a system *normal* if

* (N1) whenever a thread is $A, x, Q, y, B$ with $Q$ not empty, $o$ the next leg of $x$ and
  $\mathrm{dst}(y) = \mathrm{src}(o)$: $\mathrm{dep}(o) < \mathrm{arr}(y)$;
* (N2) whenever a thread is $A, x, Q, y, B$, with $o'$ the next leg of $y$ and $\mathrm{dst}(y) =
  \mathrm{dst}(x)$: $\mathrm{dep}(o') < \mathrm{arr}(x)$;
* (N3) whenever a thread is $A, a, b, c, B$ with $b$ the next leg of $a$ and $c$ the next leg of $b$:
  $\mathrm{dep}(c) \le \mathrm{arr}(b)$.

Claim: every system that is sound for $M$ leads to a system that is normal and sound for $M$, with $r$
threads and landings among its own. Take the triple (number of live legs, total number of elements of
the threads, $\sum (M - \mathrm{dep}(x))$ over the live legs $x$), in the lexicographic order. If (N1)
fails, move (i) applies with $Q$ not empty: the first number is the same and the second is smaller. If
(N2) fails, the forward loop applies: the first number does not increase and the second is smaller,
since the thread loses $y$. If (N3) fails, the delay applies: the first two are the same, and the third
is smaller, since $\mathrm{dep}(b)$ increases and stays below $M$. The claim follows by induction on
the triple.

*Lean:* `ThreadSys.Normal`, `ThreadSys.size`, `ThreadSys.slack`, `ThreadSys.size_setThread_lt`,
`ThreadSys.OK.exists_normal` (Normal.lean, System.lean).

*Step B5 (the flown legs of a normal system).* Let the system be sound and normal.

*Two stops at one location.* Let a thread be $A, x, Q, y, B$ with $\mathrm{dst}(y) = \mathrm{dst}(x)$,
and let $o$, $o'$ be the next legs of $x$, $y$. Then $Q$ is empty, the step from $x$ to $y$ is a wait
back, and $\mathrm{dep}(o') < \mathrm{arr}(x)$. Indeed (N2) gives $\mathrm{dep}(o') < \mathrm{arr}(x)$.
If $Q$ were not empty, (N1) would apply, as $\mathrm{src}(o) = \mathrm{dst}(x) = \mathrm{dst}(y)$, and
with (L) at $y$ and at $x$
$$\mathrm{arr}(y) \le \mathrm{dep}(o') < \mathrm{arr}(x) \le \mathrm{dep}(o) < \mathrm{arr}(y).$$
If the step were a flight step, $y = o$, then $\mathrm{arr}(x) \le \mathrm{dep}(y) < \mathrm{arr}(y)
\le \mathrm{dep}(o') < \mathrm{arr}(x)$, by (L) at $x$, (P1) and (L) at $y$. So a flight step never
joins two stops of a thread at one location.

*The flown legs.* A wait back from $x$ to $y$ keeps the location: $\mathrm{dst}(y) = \mathrm{src}(o)
= \mathrm{dst}(x)$, by (L). Let $f_1, \dots, f_q$ be the flown legs of a thread, in its order.

* If $q \ge 1$, $f_1$ leaves $C_G$: the steps before it are waits back from the first element, which
  arrives in   $C_G$, and $f_1$ leaves where the element before it arrives, by (L).
* $q \ge 1$ and $f_q$ arrives in $C_I$: the last element $z$ arrives where its next leg leaves, in
  $C_I$; the steps after $f_q$ are waits back, so $\mathrm{dst}(f_q) = \mathrm{dst}(z)$; and if the
  thread had no flight step, $z$ would arrive in $C_G$ like the first element.
* $\mathrm{dst}(f_i) = \mathrm{src}(f_{i+1})$ and $\mathrm{dep}(f_{i+1}) \le \mathrm{arr}(f_i)$.
  The steps between $f_i$ and the element $u$ before $f_{i+1}$ are waits back, so the elements from
  $f_i$ to $u$ arrive at one location; by the fact above there is at most one such step. If there is
  none, $u = f_i$, the thread contains $a, f_i, f_{i+1}$ with $f_i$ the next leg of $a$ and $f_{i+1}$
  the next leg of $f_i$, and (N3) and (L) give the two claims. If there is one, the fact above for
  $f_i$ and $u$ gives $\mathrm{dep}(f_{i+1}) < \mathrm{arr}(f_i)$, and $\mathrm{src}(f_{i+1}) =
  \mathrm{dst}(u) = \mathrm{dst}(f_i)$.
* The locations $C_G, \mathrm{dst}(f_1), \dots, \mathrm{dst}(f_q)$ are different. If two elements
  of the thread arrive at one location, the second follows the first by a wait back, by the fact
  above; so the second is not a flown leg. This applies to two flown legs, and to the first element,
  which arrives in $C_G$, and a flown leg.
* The flown legs are live, and no leg is flown twice in the $r$ threads together, as they are
  elements of the threads.

*Lean:* `ThreadSys.OK.dst_eq_of_step`, `ThreadSys.OK.adjacent_of_dst_eq`,
`ThreadSys.flown_cons_cons_of_eq`, `ThreadSys.flown_cons_cons_of_ne`, `ThreadSys.exists_of_mem_flown`,
`ThreadSys.flown_sublist_tail`, `ThreadSys.flown_sublist`, `ThreadSys.OK.src_head_flown`,
`ThreadSys.OK.dst_getLast_flown`, `ThreadSys.OK.isChain_cons_flown`, `ThreadSys.OK.isChain_flown`,
`ThreadSys.OK.eq_of_mem_flown_of_dst_eq`, `ThreadSys.Flown`, `ThreadSys.OK.flown_spec` (Normal.lean).

*Step B6 (a way is a shortest route).* This step is the only one that uses (AΔ). Let $G$ be a route
of flights from $a$ at $\tau$ that ends in $b$ at $E$, with $a \ne C_G$ and $b \ne C_I$. If $a = C_I$
and $b = C_G$, then $G$ has a leg and its first leg lands in a central city, since no flight joins the
hubs; let $z$ be that city. In the other cases let $z$ be any city. Then
$$\tau + h_z(a, b) \le E,$$
and the landings of the way from $a$ to $b$ through $z$ (the city $b$ if $b \ne a$ is a city, the
city $z$ if $a = C_I$ and $b = C_G$, none otherwise) are landings of legs of $G$. For a central city
$y$ let $\theta_y(x) = \mathrm{dur}(x, y)$ for $x \ne y$ and $\theta_y(y) = 0$, and let
$\theta'_y(x) = \mathrm{dur}(y, x)$ for $x \ne y$ and $\theta'_y(y) = 0$. Under (AΔ), for every flight
$x \to x'$ of duration $\delta$,
$$\theta_y(x) \le \delta + \theta_y(x'), \qquad \theta'_y(x') \le \theta'_y(x) + \delta:$$
the first is clear if $x = y$ or $x' = y$, and is (AΔ) for $x \to x' \to y$ otherwise; the second is
clear if $x' = y$ or $x = y$, and is (AΔ) for $y \to x \to x'$ otherwise. So along a route of flights,
whose legs may wait, the time plus $\theta_y$ does not decrease, and the time minus $\theta'_y$ does
not decrease. If $a = b$, the claim is $\tau \le E$. If $b$ is a city other than $a$, the first
potential gives $\tau + \mathrm{dur}(a, b) = \tau + \theta_b(a) \le E + \theta_b(b) = E$, and a route
that ends in $b$ and does not start there has a leg that lands in $b$. If $b = C_G$ and $a$ is a
city, the second potential gives $\tau + \mathrm{dur}(a, C_G) \le E$. If $a = C_I$ and $b = C_G$, the
first leg arrives in $z$ at $\tau' \ge \tau + d_z$, and the second potential on the rest of $G$ gives
$\tau' + \bar d_z \le E$, so $\tau + w_z \le E$.

*Lean:* `Network.toward`, `Network.away`, `Network.toward_eq_duration`, `Network.away_eq_duration`,
`Network.ATri.toward_le`, `Network.ATri.away_le`, `Network.ATri.toward_add_le_endTime`,
`Network.ATri.away_add_le_endTime`, `Network.ATri.hop_add_le_endTime`,
`mem_routeLandings_of_finalLoc`, `hopLandings_le_routeLandings` (Shortest.lean); `firstCity`,
`exists_cons_of_ci_cg` (Extract.lean).

*Step B7 (the configuration).* Let a system be sound for $M$ and normal, with landings $\Lambda'$,
and let $f^k_1, \dots, f^k_{q_k}$ be the flown legs of thread $k$. (Only the five properties of step
B5 are used, not normality itself.)

*Routes.* By step B5 the destinations of $f^k_1, \dots, f^k_{q_k}$ are different, none is $C_G$ and
the last is $C_I$: they are distinct central cities $y^k_1, \dots, y^k_{q_k - 1}$ followed by $C_I$.
This is route $k$, with $m_k = q_k$. It has a city: with $q_k = 1$ the leg $f^k_1$ would go from $C_G$
to $C_I$, and it is a flight. By step B5 the leg $f^k_i$ goes from $y^k_{i-1}$ to $y^k_i$: it is the
flight $e^k_i$, flown from $\mathrm{dep}(f^k_i)$ to $\mathrm{arr}(f^k_i) = \mathrm{dep}(f^k_i) +
\ell^k_i$. Let $\mathrm{dep}(e^k_i) = \mathrm{dep}(f^k_i)$. No leg is flown twice, so the flights
of the routes correspond one to one to the flown legs.

*Blocks.* The block of plane $k$ lists the flights of the flown legs on the route of plane $k$, in
the order of that route. A flown leg is live, so it is on the route of exactly one plane, once (step
B1): every flight is in exactly one block, once. The configuration is valid.

*Timetable.* The inequality of the routes is $\mathrm{dep}(f^k_{i+1}) \le \mathrm{arr}(f^k_i)$, from
step B5. For a plane, let $g_1, \dots, g_j$ be the flown legs on its route. They cut the route into $j
+ 1$ routes of flights $G_1, \dots, G_{j+1}$, possibly empty: $G_i$ starts in $a_i$ at $\sigma_i$ and
ends in $b_i$, with $a_i$, $\sigma_i$, $b_i$ as in step A1, no later than $\mathrm{dep}(g_i)$ if $i \le
j$ and no later than $M$ if $i = j + 1$. The origin of a flown leg is $C_G$ or a city and its
destination is a city or $C_I$, so $a_i \ne C_G$ and $b_i \ne C_I$. Let $z_i$ be the city where the
first leg of $G_i$ lands, if $G_i$ has a leg and it lands in a city, and any city otherwise (there is a
city: the first leg of the plane lands in one). Step B6 gives $\sigma_i + h_{z_i}(a_i, b_i) \le
\mathrm{dep}(g_i)$ for $i \le j$, the block inequalities, and $\sigma_{j+1} + h_{z_{j+1}}(a_{j+1}, C_G)
\le M$. So $\mathrm{dep}$ is a timetable and its latest arrival is at most $M$.

*Landings.* The landings of plane $k$ in the configuration are those of its ways and the destinations
of its flights that are cities. By step B6 the landings of way $i$ are landings of legs of $G_i$, at
most one leg; the destination of the flight of $g_i$ is that of the leg $g_i$. These are different
legs of the route of the plane. Summing over the planes, the landings of the configuration form a
sub-multiset of $\Lambda'$ (step B1).

*Lean:* `Loc.city?`, `map_city_filterMap`, `exists_route_of_nodup`,
`exists_via_of_isRoute`, `dest_eq_of_getElem?`, `ThreadSys.OK.exists_threadConfig` (Extract.lean);
`routeLandings_cons`, `getElem?_inj_of_nodup_flatMap`, `ThreadConfig.mem_flights`,
`ThreadConfig.nodup_flights` (Config.lean).

*End of (b).* By step B0 we may assume that $P$ has no leg from a location to itself. Step B2 gives a
system that is sound for $M$ with landings $\Lambda$, step B4 a normal one that is sound for $M$ with
landings among $\Lambda$, and steps B5 and B7 a valid configuration with a timetable of latest arrival
at most $M$ and landings among $\Lambda$. Costs are nonnegative, so the cost of the configuration is
at most that of the plan: every point of $\mathcal A$ is weakly dominated by a point of $\mathcal T$.

*Lean:* `Feasible.exists_threadConfig`, `cost_le_planCost_of_le_planLandings`,
`achievable_dominated_threadPoints` (Front.lean, Converse.lean).

*Where the hypotheses are used.* The triangle inequality: in step B6 only, for the routes that the
planes fly between two flown legs, before the first and after the last; never on a thread, and no part
of a thread is replaced by a direct flight. Flights of at least 1 between different locations: through
$\mathrm{dep} < \mathrm{arr}$ in (P1), set in step B2. The strict inequality is needed in step B1,
where it gives that the live legs are the routes of $p$ planes. Steps B3 (iii) and B5 quote (P1) too,
as Lean does, but $\mathrm{dep} \le \mathrm{arr}$ would be enough there. The number $p + r$ of
passengers: in the count of step B2. The validity of the configuration: in steps A1 and A2. Why the
landings only decrease: step B0 deletes legs, a shortcut and a delay keep the live legs and their
destinations, a forward loop keeps the legs and makes some of them not live, and in step B7 every
landing of the configuration is the landing of a live leg of its own.

*Left to Lean.* The following are used above without a written argument; they are statements about
lists, indices and finite sums, with no content on plans: the properties of the tracks of a partial
injection quoted in the conventions; that the legs of a plane of step A1 are its ways and its flights
in turn, and the count that turns "the ways of the track of $\pi$" into "the legs of the plan that
carry $\pi$" (`ThreadConfig.blockLegs_drop`, `ThreadConfig.filter_blockLegs_drop`, `filter_hopLegs`,
`coe_flatMap_eq_sum_map`, `ThreadConfig.Valid.paxAt_val`, `ThreadConfig.Seg.ext'`); the values of the
new next-leg map of a contraction and of the delayed family of legs (the `contract_succ_*`,
`mem_contract_live`, `delay_*` lemmas); the recursion that defines the flown legs
(`flown_cons_cons_*`, `flown_sublist*`, `exists_of_mem_flown`); the passage between a list of
locations and a list of cities, and between the flights $(k, i)$ and the positions of the flown legs
(`map_city_filterMap`, `dest_eq_of_getElem?`, `getElem?_inj_of_nodup_flatMap`); and the equality of
the two ways of summing landings (`routeLandings_eq_sum_map`, `routeLandings_cons`,
`ThreadSys.OK.landings_eq_sum_track`); the elementary facts on the flights of a configuration and on
the passenger of the legs of a way (`ThreadConfig.dest_eq_ci`, `ThreadConfig.dest_eq_city`,
`ThreadConfig.Valid.nodup_blocks`, `ThreadConfig.Valid.mem_flights_of_getElem?`,
`pax_of_mem_hopLegs`); and the decidability of validity and of the timetable conditions, which the
examples use (`ThreadConfig.decidableBlockOK`), with the rewriting lemmas `ThreadConfig.orig_zero`,
`ThreadConfig.orig_succ`, `ThreadConfig.Valid.srcSeg_castAdd`, `ThreadConfig.Valid.srcSeg_natAdd` and
`ThreadConfig.BlockOK.min`, the step of `ThreadConfig.IsTimetable.min` (Definition 5.23); `Loc.cities`
is the central city of a location, as a multiset, in the definitions of the landings. $\square$

**Corollary 5.25 (the front for $t = p + r$).** Assume (AΔ), and that every flight between two
different locations lasts at least 1. For $p$ planes and $t = p + r$ passengers,
$$\mathcal F = \mathrm{Min}\,\mathcal T,$$
a list of points is the Pareto front of $\mathcal A$ iff it is the Pareto front of $\mathcal T$, and
$\mathcal F$ is also the set of the minimal points (cost, makespan) of the valid thread configurations
with a finite makespan. For every $C$ and $M$, some feasible plan has cost at most $C$ and makespan
at most $M$ iff some valid thread configuration has cost at most $C$ and a timetable of latest arrival
at most $M$.

*Lean:* `minimal_achievable_iff_threadPoints`, `isParetoFront_achievable_iff_threadPoints`,
`threadMakespanPoints`, `minimal_achievable_iff_threadMakespanPoints`,
`achievable_le_iff_threadPoints` (Threads/Front.lean); `Shuttle.net_positive`,
`Shuttle.exists_threadConfig`, `Shuttle.minimal_threadPoints`, `Shuttle.threadConfig`,
`Shuttle.threadConfig_makespan` (Threads/NonVacuity.lean); `ThreadExamples.TwoThreads.mem_achievable`
(Threads/Examples.lean).

*Proof.* By Theorem 5.24(a), $\mathcal T \subseteq \mathcal A$, and by Theorem 5.24(b) every point of
$\mathcal A$ is weakly dominated by a point of $\mathcal T$. Lemma 1.7(a) gives $\mathrm{Min}\,\mathcal
A = \mathrm{Min}\,\mathcal T$; the same two facts give the statement on Pareto fronts
(`isParetoFront_iff_of_subset_of_dominated`) and the last statement, in which a point of $\mathcal T$
below $(C, M)$ is a point of $\mathcal A$, and a point of $\mathcal A$ below $(C, M)$ is above a point
of $\mathcal T$. For the makespans, let $\mathcal T'$ be the set of the points (cost, makespan) of the
valid thread configurations with a finite makespan. The makespan is attained (Definition 5.23), so
$\mathcal T' \subseteq \mathcal T$ (`threadMakespanPoints_subset`); and the point of a configuration
with a timetable is weakly dominated by the point of the same configuration with its makespan, which
is at most the latest arrival of the timetable (`threadPoints_dominated`). Lemma 1.7(a) gives
$\mathrm{Min}\,\mathcal T' = \mathrm{Min}\,\mathcal T$. $\square$

What is and is not covered. The hypotheses are (AΔ) and durations at least 1 between different
locations; flights of duration 0 between two different locations are the subject of Theorem 5.30,
and (T) alone is not covered, where a direct flight need not be a shortest route (Theorem 5.32 says
what the proof uses). The flights from a
city to itself are not constrained. The statements hold for every $p$ and $r$: with $r = 0$ the configurations are $p$ planes
that each cross one city (Theorem 5.21), and with $r = 1$ they are the run configurations of the
guarantees paper. On the instance of Example 5.10, which satisfies the hypotheses and has a crossed
pair, the plan of that example gives by (b) a configuration with one route, the point $(15, 8)$ of the
front is a minimal point of $\mathcal T$, and the configuration with the route $C_G \to 2 \to 1 \to
C_I$, the blocks $(e_3, e_1)$ and $(e_2)$ and the connection through city 2 has makespan 8 and cost
15, as the kernel decides. The corollary describes the front by a finite family for given $n$, $p$
and $r$ only up to the choice of the timetable; Theorems 5.27 and 5.28 below remove that choice and
list the family, and Theorem 5.44 counts it. No algorithm for the solver is derived here.

**Definition 5.26 (the precedence graph).** Let a thread configuration and durations be given. Its
*precedence graph* has a source $s$, a sink $s'$ and the flights as vertices, and the arcs

* $e^k_{i+1} \to e^k_i$ of weight $-\ell^k_i$, for every route $k$ and $1 \le i < m_k$;
* for every plane with the block $(f_1, \dots, f_j)$, $j \ge 1$: $s \to f_1$ of weight $h_{z_1}(C_I,
  o(f_1))$, $f_i \to f_{i+1}$ of weight $\ell(f_i) + h_{z_{i+1}}(v(f_i), o(f_{i+1}))$, and $f_j \to s'$ of
  weight $\ell(f_j) + h_{z_{j+1}}(v(f_j), C_G)$;
* for every plane with an empty block: $s \to s'$ of weight $w_{z_1}$.

Two arcs may join the same vertices. A *walk* from $u$ to $v$ is a list of arcs, each leaving the
vertex where the previous one arrives, the first leaving $u$ and the last arriving at $v$ (the empty
list if $u = v$); its *weight* is the sum of the weights of its arcs. For a list $A$ of arcs on any
set of vertices and a vertex $s$, the *table* $D_k$ is defined by $D_0(s) = 0$, $D_0(v) = -\infty$ for
$v \ne s$, and $D_{k+1}(v) = \max\bigl(D_k(v), \max\{D_k(u) + w : (u, v, w) \in A\}\bigr)$ (the
Bellman–Ford iteration); a table $D$ is *closed* if $D(u) + w \le D(v)$ for every arc $(u, v, w)$.

*Lean:* `LongestPath.Arc`, `LongestPath.Feasible`, `LongestPath.IsWalk`, `LongestPath.weight`,
`LongestPath.NoPosCycle`, `LongestPath.relax`, `LongestPath.dist`, `LongestPath.Closed`
(Threads/LongestPath.lean); `PNode` (Threads/BlockSystem.lean); `ThreadConfig.threadArcs`,
`ThreadConfig.blockArcs`, `ThreadConfig.arcs`, `ThreadConfig.pot`, `ThreadConfig.lpTable`,
`ThreadConfig.makespanLP` (Threads/Precedence.lean).

**Theorem 5.27 (the makespan is a longest walk).** Let $A$ be the list of the arcs of the precedence
graph of a thread configuration, for given durations, and $D = D_{|A|}$ its table from $s$ after
$|A|$ rounds.

(a) Departures $\mathrm{dep}$ are a timetable with every plane in $C_G$ by $M$ iff the values $x(s) =
0$, $x(f) = \mathrm{dep}(f)$, $x(s') = M$ satisfy $x(u) + w \le x(v)$ for every arc $(u, v, w)$.

Let the configuration be valid.

(b) It has a timetable iff no closed walk of the graph has a positive weight, iff $D$ is closed.

(c) Its makespan is $D(s')$ if $D$ is closed (0 if moreover $p = 0$, where $D(s') = -\infty$), and
$\infty$ otherwise. So the makespan is computed by $|A|$ rounds of the iteration.

(d) If it has a timetable and $p \ge 1$, its makespan is the largest weight of a walk from $s$ to
$s'$.

*Lean:* `LongestPath.Feasible.weight_le`, `LongestPath.Feasible.noPosCycle`,
`LongestPath.NoPosCycle.exists_short`, `LongestPath.exists_isWalk_of_dist_eq`,
`LongestPath.IsWalk.weight_le_dist`, `LongestPath.Feasible.dist_le`,
`LongestPath.closed_dist_of_noPosCycle`, `LongestPath.Closed.feasible`,
`LongestPath.feasible_iff_closed`, `LongestPath.feasible_iff_noPosCycle`,
`LongestPath.dist_eq_coe_iff_isGreatest` (Threads/LongestPath.lean);
`ThreadConfig.feasible_pot_iff`, `ThreadConfig.Valid.exists_isTimetable_of_feasible`,
`ThreadConfig.Valid.exists_isTimetable_iff_noPosCycle`,
`ThreadConfig.Valid.exists_isTimetable_iff_closed`, `ThreadConfig.Valid.makespan_eq_makespanLP`,
`ThreadConfig.Valid.isGreatest_weight_of_makespan_eq` (Threads/Precedence.lean).

*Proof.* (a) The arcs of a route are its inequalities, and along a block the arcs are the block
inequalities, the last one saying that the plane is in $C_G$ by $x(s')$. *Difference constraints.*
Let $A$ be any list of arcs and call $x$ a *solution* if $x(u) + w \le x(v)$ for every arc. Along a
walk from $u$ to $v$ a solution rises by at least the weight, so a closed walk has weight at most 0.
By induction on $k$, $D_k(v)$ is the weight of a walk from $s$ to $v$ with at most $k$ arcs when it is
finite, and it is at least the weight of every such walk. Suppose that no closed walk is positive. A
walk with more than $|A|$ arcs has two arcs that arrive at one vertex; the part between them is a
closed walk, and removing it gives a shorter walk from the same vertex to the same vertex, of weight
no smaller. So every walk from $s$ to $v$ has weight at most $D(v)$, which is then the largest weight
of a walk from $s$ to $v$, and $D$ is closed: a walk to $u$ of weight $D(u)$ followed by an arc $(u,
v, w)$ is a walk to $v$. A closed table that is finite at the origin of every arc is a solution.
(b), (c), (d) A timetable is a solution by (a), so no closed walk is positive and $D$ is closed. No
arc enters $s$, so $D(s) = 0$. If $D$ is closed it is finite along every block, from $s$ on, hence at
every flight, as the configuration is valid, and at $s'$ if there is a plane; it is nonnegative at
the flights, and by (a) it is a timetable with every plane in $C_G$ by $D(s')$. By (a) again, for
every timetable the latest arrival $M$ gives a solution with $x(s) = 0$ and $x(s') = M$, and $D(s')
\le M$. $\square$

Statements (b) and (d) are about *walks*, which may pass several times through a vertex, where the
working paper says cycles and paths. This is enough. A closed walk of positive weight contains a cycle
of positive weight, since it splits into cycles. And when no closed walk is positive, a walk of the
largest weight may be taken without repeated vertex: the part between two visits of a vertex is a
closed walk, of weight at most 0, and removing it does not lower the weight; so the largest weight of
a walk from $s$ to $s'$ is the largest weight of a path. Lean proves the statements for walks, and
that the largest weight is that of a walk with at most $|A|$ arcs (`LongestPath.NoPosCycle.exists_short`,
by this removal); the two sentences about cycles and paths are not formalised as such.

**Theorem 5.28 (the thread configurations form a finite family).** For $n$ cities, $p$ planes and
$r$ routes let $\mathcal L$ be the list of the configurations obtained from: a list of $r$ lists of
distinct cities, none empty; an order of all their flights; a cut of this order into $p$ consecutive
blocks, in the order of the planes; and, for every plane with a block of $j$ flights, $j + 1$ cities
for its ways (without city, the only configuration is the empty one, for $p = r = 0$).

(a) Every configuration of $\mathcal L$ is valid, and every valid configuration has the routes, the
blocks and, for every plane with a block of $j$ flights, the first $j + 1$ cities of a configuration
of $\mathcal L$. Two such configurations have the same timetables, latest arrivals, makespan,
landings and cost.

(b) For all durations and every central table, $\mathcal T$ is the set of the points of the
configurations of $\mathcal L$, and the list $\mathcal F_{\mathcal L}$ of the minimal points among the
points (cost, makespan) of the configurations of $\mathcal L$ that have a timetable, the makespan
being computed by Theorem 5.27(c), is the Pareto front of $\mathcal T$.

(c) Under the hypotheses of Theorem 5.24(b), $\mathcal F_{\mathcal L}$ is the Pareto front of
$\mathcal A$ for $p$ planes and $t = p + r$ passengers.

*Lean:* `listsOfLength`, `nodupLists`, `splits`, `prodLists`, `insertMinimal`, `minimalList`,
`isParetoFront_minimalList`, `ThreadConfig.Agree`, `ThreadConfig.Agree.isTimetable_iff`,
`ThreadConfig.Agree.arrival_eq`, `ThreadConfig.Agree.landings_eq`, `ThreadConfig.Agree.makespan_eq`,
`ThreadConfig.ofLists`, `ThreadConfig.routeLists`, `ThreadConfig.enumFrom`, `ThreadConfig.enum`,
`ThreadConfig.valid_of_mem_enum`, `ThreadConfig.Valid.exists_mem_enum`, `threadPoints_eq_enum`,
`threadPointList`, `mem_threadPointList`, `threadFront`,
`isParetoFront_threadMakespanPoints_threadFront`, `isParetoFront_threadPoints_threadFront`,
`isParetoFront_achievable_threadFront` (Threads/Finite.lean).

*Proof.* (a) A list of distinct cities has at most $n$ of them. The blocks of a valid configuration,
one after the other, are an order of all the flights, cut into $p$ pieces. The timetables, the
arrivals and the landings of a plane read the city of its $i$-th way only for $i$ at most the length
of its block plus one. (b) By (a), Theorem 5.27(c) and the fact that the makespan is attained
(Definition 5.23); the minimal points of a finite list are obtained by adding its points one by one
to a list of pairwise incomparable points. (c) Corollary 5.25. $\square$

The numbers of the working paper (its Corollary 3.3: $\rho_n = \sum_{k=1}^{n} n!/(n-k)!$ routes, at
most $\binom{\rho_n + r - 1}{r}$ lists of routes up to their order) are the subject of Theorem 5.44,
which gives the length of $\mathcal L$ and an explicit bound; $\mathcal L$ has $\rho_n^r$ lists of
routes, in every order.

**Example 5.29 (a front computed from the family).** On the instance of Example 5.10 ($n = 2$, $d =
(1, 3)$, $\bar d = (3, 1)$, $c = (6, 1)$, central flights of duration 2), whose two cities are
crossed:

(a) the configuration of the plan of Example 5.10 (the route $C_G \to 2 \to 1 \to C_I$, the blocks
$(e_3, e_1)$ and $(e_2)$, the connection through city 2) has makespan 8, and the configuration of
Example 2.2 of the working paper (two routes, two planes, five cities) has makespan 22, by Theorem
5.27(c);

(b) for one plane and two passengers, $\mathcal L$ has 224 configurations and $\mathcal F_{\mathcal
L} = [(3, 12)]$, which by Theorem 5.28(c) is the Pareto front of all feasible plans.

*Lean:* `ThreadExamples.Shuttle.config_makespanLP`, `ThreadExamples.Shuttle.config_makespan`,
`ThreadExamples.TwoThreads.config_makespanLP`, `ThreadExamples.TwoThreads.config_makespan`,
`ThreadExamples.Shuttle.threadFront_one`, `ThreadExamples.Shuttle.isParetoFront_one`
(Threads/FiniteExamples.lean).

*Proof.* The kernel evaluates the list, the tables and the minimal points (`decide +kernel`, no
compiled evaluation). $\square$

The lists grow fast. For two planes and three passengers, the case of Example 5.10, $\mathcal L$ has
1,728 configurations and the compiled evaluation of $\mathcal F_{\mathcal L}$ (`#eval threadFront net
c 2 1`) returns $[(4, 10), (15, 8)]$. This is a computation, not machine-checked: the kernel check
of that equality needs about 95 s and 21 GB of memory and is not in the library, so the front of
Example 5.10 with two planes is not a theorem here. For two cities, one plane and two routes
$\mathcal L$ has 433,152 configurations.

**Theorem 5.30 (flights of duration 0).** Call *zero flight* a flight of duration 0 between two
different locations. Assume (AΔ), and that the zero flights form no closed walk: some $\rho$ from the
locations to $\mathbb N$ has $\rho(a) < \rho(b)$ for every zero flight $a \to b$. Then the conclusions
of Theorem 5.24(b), of Corollary 5.25 and of Theorem 5.28(c) hold for $p$ planes and $t = p + r$
passengers: every feasible plan of makespan $M$ has a valid thread configuration with a timetable of
latest arrival at most $M$ whose landings form a sub-multiset of the central landings of the plan;
$\mathcal F = \mathrm{Min}\,\mathcal T$, with the three other forms of Corollary 5.25; and $\mathcal
F_{\mathcal L}$ is the Pareto front of $\mathcal A$.

*Lean:* `Network.ZeroAcyclic`, `Network.Positive.zeroAcyclic` (Threads/Shortest.lean);
`ThreadSys.Base.dep_le_arr`, `ThreadSys.OK.exists_key`, `ThreadSys.OK.succ_ne`,
`ThreadSys.OK.onTrack` (Threads/System.lean); `Feasible.exists_threadSys` (Threads/OfPlan.lean);
`Feasible.exists_threadConfig_of_zeroAcyclic`, `achievable_dominated_threadPoints_of_zeroAcyclic`,
`minimal_achievable_iff_threadPoints_of_zeroAcyclic`,
`isParetoFront_achievable_iff_threadPoints_of_zeroAcyclic`,
`achievable_le_iff_threadPoints_of_zeroAcyclic`,
`minimal_achievable_iff_threadMakespanPoints_of_zeroAcyclic` (Threads/Front.lean);
`isParetoFront_achievable_threadFront_of_zeroAcyclic` (Threads/Finite.lean).

*Proof.* The proof of Theorem 5.24(b) is followed, with one change: in the definition of a sound
system (step B1), (P1) is replaced by

* (P1′) every live leg is a flight that arrives by $M$, and for some $\rho$ from the locations to
  $\mathbb N$, every live leg $x$ has $\mathrm{dep}(x) < \mathrm{arr}(x)$ or $\rho(\mathrm{src}(x)) <
  \rho(\mathrm{dst}(x))$.

A flight has $\mathrm{dep} \le \mathrm{arr}$. *Step B2.* After step B0 a leg of the plan joins two
different locations, so a leg of duration 0 is a zero flight and $\rho$ increases along it: the
system of the plan satisfies (P1′) with the $\rho$ of the hypothesis. *Step B1.* Let $B$ be a bound
of $\rho$ and $\kappa(x) = \mathrm{arr}(x) \cdot (B + 1) + \rho(\mathrm{dst}(x))$. If $o$ is the next
leg of $x$, then $\mathrm{arr}(x) \le \mathrm{dep}(o) \le \mathrm{arr}(o)$ and $\mathrm{dst}(x) =
\mathrm{src}(o)$ by (L); either $\mathrm{dep}(o) < \mathrm{arr}(o)$, or $\rho(\mathrm{dst}(x)) <
\rho(\mathrm{dst}(o))$; in both cases $\kappa(x) < \kappa(o)$. So $\nu$ has no cycle of live legs,
and by induction on $\kappa$ every live leg is on the track of a source. *Step B3.* A shortcut and a
contraction keep the legs, so they keep (P1′) with the same $\rho$. The delay changes the times of
one leg $b$ and keeps its origin, its destination and its duration, so it keeps (P1′); that $b$ is
neither its previous leg nor its next leg is given by $\kappa$; and the new arrival of $b$ is
$\mathrm{dep}(c) \le \mathrm{arr}(c) \le M$. *Step B5.* If the step from $x$ to $y$ were a flight
step, $\mathrm{arr}(x) \le \mathrm{dep}(y) \le \mathrm{arr}(y) \le \mathrm{dep}(o') <
\mathrm{arr}(x)$: the strict inequality is the one of (N2). The other steps do not use (P1). $\square$

The Lean files state the systems with (P1′) (`ThreadSys.Base.pos`); the proof written under Theorem
5.24 is the case where no leg lasts 0.
With durations at least 1 there is no zero flight, so Theorem 5.24(b), Corollary 5.25 and Theorem
5.28(c) are particular cases, and their statements are unchanged. The hub flights are symmetric, so
the hypothesis implies $d_x \ge 1$ and $\bar d_x \ge 1$ for every city, and it allows a central
flight $x \to y$ of duration 0 when no route of zero flights returns from $y$ to $x$.

*Not covered: closed walks of zero flights* (for example $d_x = 0$, or $x \to y$ and $y \to x$ of
duration 0). There the proof above fails at one step: a plane may fly a closed tour in no time, a
passenger may ride a leg of the tour and then an earlier leg of it, and the contraction of the move
(ii) at such a wait detaches the tour from the plane, so that the next legs no longer form $p$
routes. Whether the theorem holds there is not decided. An exhaustive search of the plans of
Definition 1.2 (`doc/theory/checks/zero_duration_search.py`; the flow model of the working paper is
not a model of these plans) found no plan that the thread configurations do not weakly dominate, on
600 instances that satisfy (AΔ) and have a zero flight, 557 of them with a closed walk of zero flights:
two cities with one plane and two passengers (300 instances) and with two planes and three passengers
(150), three cities with one plane and two passengers (150); durations at most 3, costs from 1 to 3;
every plan cheaper than the fastest thread configuration was searched, and the plans up to one or two
units of cost above it.
This is a computation on a sample; it is not machine-checked and proves nothing.

**Example 5.31 (an instance with a zero flight).** Let $n = 2$, $d = \bar d = (2, 2)$, $c = (1, 2)$,
and let the central flight $1 \to 2$ last 0 and the flight $2 \to 1$ last 1. The instance satisfies
(AΔ), it has a zero flight, and its zero flights form no closed walk ($\rho = 1$ at city 2 and 0
elsewhere). For one plane and two passengers $\mathcal F_{\mathcal L} = [(3, 12)]$, which by Theorem
5.30 is the Pareto front of all feasible plans.

*Lean:* `ThreadExamples.zeroAcyclic_of_forall_mem`, `ThreadExamples.ZeroFlight.net_aTri`,
`ThreadExamples.ZeroFlight.net_not_positive`, `ThreadExamples.ZeroFlight.net_zeroAcyclic`,
`ThreadExamples.ZeroFlight.threadFront_one`, `ThreadExamples.ZeroFlight.isParetoFront_one`
(Threads/ZeroDuration.lean).

*Proof.* The kernel decides (AΔ) and the rank, and evaluates $\mathcal F_{\mathcal L}$ from the 224
configurations. $\square$

**Theorem 5.32 (what the proof uses of the triangle inequality).** Say that *every way is a shortest
route*, (W), if every route of flights from a location $a \ne C_G$ to a location $b \ne C_I$ lasts at
least $h_z(a, b)$, where $z$ is the city of its first landing: nothing if $a = b$, the duration of
the flight $a \to b$ if there is one, and $w_z$ from $C_I$ to $C_G$.

(a) Assume (W), and that the zero flights form no closed walk. Then the conclusions of Theorem
5.24(b), of Corollary 5.25 and of Theorem 5.28(c) hold for $p$ planes and $t = p + r$ passengers.

(b) (AΔ) implies (W).

(c) (W) implies $\mathrm{dur}(a, b) \le \mathrm{dur}(a, x) + \mathrm{dur}(x, b)$ for all flights with
$a \ne b$, $a \ne C_G$ and $b \ne C_I$; in particular $d_j \le d_i + \mathrm{dc}(i, j)$ and $\bar d_i
\le \mathrm{dc}(i, j) + \bar d_j$ for all cities $i$, $j$. If the central table is symmetric, (W)
implies (AΔ).

(d) (W) holds if, for every location $b$, some $\psi_b$ from the locations to $\mathbb N$ has
$\psi_b(b) = 0$, $\psi_b(x) \le \mathrm{dur}(x, y) + \psi_b(y)$ for every flight $x \to y$, and
$\mathrm{dur}(a, b) \le \psi_b(a)$ for every flight $a \to b$ with $a \ne C_G$ and $b \ne C_I$.

*Lean:* `Network.WayShortest`, `Network.ATri.wayShortest`, `Network.WayShortest.le_add`,
`Network.WayShortest.hub_half`, `Network.duration_comm`, `Network.WayShortest.aTri_of_symm`,
`add_le_endTime_of_potential`, `Network.wayShortest_of_potential` (Threads/Shortest.lean);
`exists_via_of_isRoute`, `ThreadSys.OK.exists_threadConfig` (Threads/Extract.lean);
`Feasible.exists_threadConfig_of_wayShortest`, `achievable_dominated_threadPoints_of_wayShortest`,
`minimal_achievable_iff_threadPoints_of_wayShortest`,
`isParetoFront_achievable_iff_threadPoints_of_wayShortest`,
`achievable_le_iff_threadPoints_of_wayShortest`,
`minimal_achievable_iff_threadMakespanPoints_of_wayShortest` (Threads/Front.lean);
`isParetoFront_achievable_threadFront_of_wayShortest` (Threads/Finite.lean).

*Proof.* (a) The proof of Theorem 5.24(b), with the change of Theorem 5.30, uses (AΔ) in step B6
only, and step B6 is the statement (W) for the routes that the planes fly between two flown legs,
before the first and after the last: these start in $C_I$ or in the destination of a flown leg, which
is not $C_G$, and end in the origin of a flown leg, which is not $C_I$, or in $C_G$. (b) Step B6. (c)
The route $a \to x \to b$ flown without waiting. With a symmetric table the triangles left are those
with $a = C_G$ or $b = C_I$, and the inequality for $a \to x \to b$ is the one for $b \to x \to a$.
(d) Along a route $\psi_b$ decreases by at most the duration, so a route from $a$ to $b$ lasts at
least $\psi_b(a)$; from $C_I$ to $C_G$ the first leg lands in $z$ and the rest lasts at least
$\psi_{C_G}(z) \ge \bar d_z$. $\square$

In plain words. Under (T) alone, Theorem 5.24(b) is neither proved nor refuted. (W) is stated
because it is what the proof uses, not because it reaches (T). With a symmetric central table (W) is
(AΔ), so for the instances of the solver, whose central tables are symmetric, nothing is gained.

Theorem 5.24(b) uses of (AΔ) the triangles whose long side neither enters $C_I$ nor leaves
$C_G$, through routes of any length. With a symmetric central table this is all of (AΔ), and
nothing is gained. With a table that is not symmetric (W) is weaker (Example 5.33), and it is not
between (T) and (AΔ): the instance of Example 5.33 satisfies (W) and violates (T), and with a
symmetric table (T) does not imply (AΔ), hence not (W).

*Under (T) alone Theorem 5.24(b) is not proved and not refuted: no counterexample is known.* The proof fails in
step B6: under (T) a route of a plane between two flown legs may be shorter than the direct flight,
between two cities, and from $C_I$ to a city through $C_G$. A wider family, in which a way is any
route without repeated location, does not need step B6: it gives the front under no triangle
hypothesis (Theorem 5.36 and Corollary 5.37, on flight graphs). Computations on
samples (the flow model of the working paper with CP-SAT against a search of the thread
configurations, `doc/theory/checks/thread_checks.py` and `thread_wild.py`; not machine-checked,
proving nothing): on tables with (T) only, three or four cities, hub durations at most 5, the excess
of a central flight over the least value that (T) allows at most 5 (240 cases, 677 points) or 0 with
probability 0.4 and up to 15 otherwise (520 cases, 879 points), with $r = 1, 2, 3$ and $p \le 3$: a
thread configuration at the least makespan of the flow model in each of the 760 cases and none one
below, and one within the level and the cost at each of the 1,556 points of the fronts. On 256 plans
of the scaling test of the working paper (the fractional plan with the fewest planes per passenger,
made exact and scaled, $r$ up to 5) the reduction of the working paper fails on two, where a run of a
thread is shorter than its direct flight ($d = (1, 5, 2, 2)$, $\bar d = (5, 4, 5, 5)$, central
durations $8, 1, 1, 3, 10, 7$ for the pairs $12, 13, 14, 23, 24, 34$, $t = 13$, $p = 9$, levels 14 and
15); the search finds a thread configuration at level 14 there, the least makespan of the flow model.

**Example 5.33 (every way is a shortest route, (AΔ) and (T) fail).** Let $n = 2$, $d = (3, 1)$,
$\bar d = (2, 2)$, and let the central flight $1 \to 2$ last 1 and the flight $2 \to 1$ last 2. Every
flight between different locations lasts at least 1. (AΔ) fails, and so does (T): the flight from
city 1 to $C_I$ lasts 3 and the route $1 \to 2 \to C_I$ lasts 2. (W) holds. So for every $c$, $p$ and
$r$, $\mathcal F_{\mathcal L}$ is the Pareto front of all feasible plans with $p$ planes and $p + r$
passengers, by Theorem 5.32(a).

*Lean:* `ThreadExamples.wayShortest_of_forall_mem`, `ThreadExamples.AsymWays.net_wayShortest`,
`ThreadExamples.AsymWays.net_positive`, `ThreadExamples.AsymWays.net_not_aTri`,
`ThreadExamples.AsymWays.net_not_aTriHub2`, `ThreadExamples.AsymWays.isParetoFront_achievable`
(Threads/WayShortest.lean).

*Proof.* Theorem 5.32(d) with the durations of the shortest routes for $\psi$, which the kernel
checks. $\square$

**Definition 5.34 (thread configurations on a flight graph).** Let $U$ be a flight graph (Definition
5.8) and $p, r \ge 0$. A *walk* of $U$ from a location $a$ with the *landings* $x_1, \dots, x_m$, $m
\ge 0$, is made of the flights $a \to x_1$, $x_1 \to x_2$, …, $x_{m-1} \to x_m$ of $U$; it *ends* in
$x_m$ (in $a$ if $m = 0$), its duration $|W|$ is the sum of the durations of its flights, and it is a
*simple path* if $a, x_1, \dots, x_m$ are distinct. A *thread configuration on $U$* for $p$ planes and
$r$ *return routes* consists of

* for every route $k < r$, a list of cities $y^k_1, \dots, y^k_{m_k - 1}$, $m_k \ge 1$: the route is
  $C_G = y^k_0 \to y^k_1 \to \dots \to y^k_{m_k - 1} \to y^k_{m_k} = C_I$, and its *flights* are $e^k_i
  = (y^k_{i-1} \to y^k_i)$, $1 \le i \le m_k$, of durations $\ell^k_i$;
* for every plane, its *block*: a list of flights, those it flies, in order;
* for every plane and every $j \ge 0$, a list of locations: the landings of the *way* of the plane to
  its $(j + 1)$-th flight (to $C_G$, after its last one).

It is *valid on $U$* if the cities of every route are distinct, every flight of every route is a flight
of $U$, every flight of every route is in exactly one block, once, and, for every plane, with the block
$(f_1, \dots, f_j)$, its way $W_i$, $1 \le i \le j + 1$, is a simple path of $U$ from $a_i$ that ends in
$b_i$, where $a_1 = C_I$, $a_i = v(f_{i-1})$ for $i \ge 2$, $b_i = o(f_i)$ for $i \le j$ and $b_{j+1} =
C_G$ ($o(f)$ and $v(f)$ are the origin and the destination of $f$). A *timetable* gives every flight
$f$ a departure $\mathrm{dep}(f)$ such that, for every block,
$$|W_1| \le \mathrm{dep}(f_1),\qquad \mathrm{dep}(f_i) + \ell(f_i) + |W_{i+1}| \le
\mathrm{dep}(f_{i+1}) \quad (1 \le i < j),$$
and, for every route, $\mathrm{dep}(e^k_{i+1}) \le \mathrm{dep}(e^k_i) + \ell^k_i$ for $1 \le i <
m_k$. The plane of the block arrives in $C_G$ at $\mathrm{dep}(f_j) + \ell(f_j) + |W_{j+1}|$, and a
plane with an empty block at $|W_1|$. The *latest arrival* of a timetable is the latest of these; the
*makespan* of the configuration is the least latest arrival over its timetables ($\infty$ if it has
none), and it is attained when finite. The *landings* of the configuration are the cities $y^k_i$, $1
\le i < m_k$, of its routes and the cities among the landings of its ways; its *cost* is their cost.
$\mathcal T_U$ is the set of the points (cost, latest arrival) of the thread configurations that are
valid on $U$ and have a timetable.

*Lean:* `FlightGraph.IsWalk`, `walkEnd`, `FlightGraph.IsWay`, `wayCities`, `GThreadConfig`,
`GThreadConfig.skel`, `GThreadConfig.orig`, `GThreadConfig.dest`, `GThreadConfig.flights`,
`GThreadConfig.len`, `GThreadConfig.WaysOK`, `GThreadConfig.Valid`, `GThreadConfig.BlockOK`,
`GThreadConfig.blockArr`, `GThreadConfig.IsTimetable`, `GThreadConfig.arrival`,
`GThreadConfig.makespan`, `GThreadConfig.blockLandings`, `GThreadConfig.landings`,
`GThreadConfig.cost`, `gThreadPoints`, `GThreadConfig.IsTimetable.makespan_le`,
`GThreadConfig.exists_isTimetable_of_makespan_eq`, `GThreadConfig.IsTimetable.min`
(Threads/GraphConfig.lean).

Against Definition 5.23. A way is a simple path of $U$, of any length, in place of a direct flight or
of the two flights through a city, and all its landings are counted. A way may pass through a hub. A
route may have no city: it is then the single flight $C_G \to C_I$, which must be a flight of $U$ (a
network has no such flight, and Definition 5.23 asks for a city). A way without flight has no landing:
it goes from a location to itself. In Lean a way is the list of its landings, and the flights of the
routes, their origins and their destinations are read on the routes as in Definition 5.23
(`GThreadConfig.skel`). The definition is that of the working paper `doc/theory/general-graphs.md`
(its Definition 4.1).

**Theorem 5.35 (a thread configuration on a flight graph is flown by a plan).** Let $U$ be a flight
graph, $p, r \ge 0$ and $t = p + r$. A thread configuration that is valid on $U$, with a timetable, is
flown by a feasible plan of $U$ with $p$ planes and $t$ passengers whose central landings are the
landings of the configuration, so that its cost is that of the configuration, and whose makespan is
the latest arrival of the timetable. So $\mathcal T_U \subseteq \mathcal A_U$. Nothing is assumed on
$U$: it may be directed, lack any flight, have flights between the hubs and flights of duration 0.

*Lean:* `pathLegs`, `GThreadConfig.blockLegs`, `GThreadConfig.plan`,
`GThreadConfig.Valid.gPlaneFeasible_plan`, `GThreadConfig.planLandings_plan`,
`GThreadConfig.planMakespan_plan` (Threads/GraphPlan.lean); `GThreadConfig.Valid.next`,
`GThreadConfig.Valid.paxOf`, `GThreadConfig.Valid.pax_plan`, `GThreadConfig.exists_plan`,
`gThreadPoints_subset_gAchievable` (Threads/GraphPax.lean).

*Proof.* The proof is part (a) of the proof of Theorem 5.24, steps A1 to A3, with ways of any length;
it is the one that the Lean files check, and each step names its declarations. Let $K$ be a
configuration valid on $U$ and $\mathrm{dep}$ a timetable.

*Step A1′ (the legs of a plane).* The legs of a walk from $a$ with the landings $x_1, \dots, x_m$ that
starts at $\sigma$ are the legs $a \to x_1$, $x_1 \to x_2$, …, each leaving when the previous one
arrives, the first at $\sigma$, and each lasting the duration of its flight. They are a route from $a$
at $\sigma$ that ends where the walk ends, at $\sigma + |W|$; they are flights of $U$; and their
central landings are the cities among $x_1, \dots, x_m$. Let $(f_1, \dots, f_j)$ be the block of a
plane and $a_i$, $b_i$ as in Definition 5.34; let $\sigma_1 = 0$ and $\sigma_i = \mathrm{dep}(f_{i-1})
+ \ell(f_{i-1})$ for $i \ge 2$. The plane flies the legs of its way $W_1$ from $\sigma_1$, the leg of
$f_1$ from $\mathrm{dep}(f_1)$ to $\mathrm{dep}(f_1) + \ell(f_1)$, the legs of $W_2$ from $\sigma_2$,
and so on, and the legs of $W_{j+1}$ at the end. By validity $W_i$ is a walk of $U$ from $a_i$ that
ends in $b_i$, and every flight of a block is a flight of a route, hence of $U$: every leg of the plane
is a flight of $U$. The block inequalities say $\sigma_i + |W_i| \le \mathrm{dep}(f_i)$ for $i \le j$:
the legs of the plane are a route from $C_I$ at time 0, it ends in $C_G$ at $\sigma_{j+1} +
|W_{j+1}|$, the arrival of the plane in Definition 5.34, and it lands in the cities that the definition
lists. That the ways and the routes repeat no location is not used.

*Lean:* `pathLegs`, `isRoute_pathLegs`, `finalLoc_pathLegs`, `endTime_pathLegs`,
`flies_of_mem_pathLegs`, `routeLandings_pathLegs`, `GThreadConfig.blockLegs`, `GThreadConfig.plan`,
`GThreadConfig.flies_of_mem_blockLegs`, `GThreadConfig.isRoute_blockLegs`,
`GThreadConfig.finalLoc_blockLegs`, `GThreadConfig.endTime_blockLegs`,
`GThreadConfig.routeLandings_blockLegs`, `GThreadConfig.Valid.gPlaneFeasible_plan`,
`GThreadConfig.planLandings_plan`, `GThreadConfig.planMakespan_plan` (GraphPlan.lean);
`GThreadConfig.Valid.dur_eq` (GraphConfig.lean).

*Step A2′ (the next way of a passenger).* As step A2. The legs of the flights carry no passenger. Way
$i$ of a plane is *due* at $\mathrm{dep}(f_i)$ if $i \le j$ and at its end if $i = j + 1$; it is over
when it is due. The partial map $\nu$ on the ways of all the planes sends a way $W$ that is followed
by the flight $e^k_{i+1}$, $i \ge 1$, to the way that follows the flight $e^k_i$ in its block. Every
flight is at one place of one block, so $\nu$ is a partial injection. If $\nu(W) = W'$, then $W$ ends
at the origin of $e^k_{i+1}$, which is the destination of $e^k_i$, where $W'$ begins, and $W$ is due at
$\mathrm{dep}(e^k_{i+1}) \le \mathrm{dep}(e^k_i) + \ell^k_i$, when $W'$ starts. A way where $\nu$ is not
defined ends in $C_G$: it is the last way of a plane, or the flight after it is the first flight of a
route, which leaves $C_G$. The first way of every plane and the way that follows the last flight
$e^k_{m_k}$ of every route are $p + r$ different ways; each is a source of $\nu$ and begins in $C_I$
(the last flight of a route arrives in $C_I$, also when the route is the single flight $C_G \to
C_I$).

*Lean:* `GThreadConfig.Seg`, `GThreadConfig.wayFrom`, `GThreadConfig.wayStart`, `GThreadConfig.wayTo`,
`GThreadConfig.wayDue`, `GThreadConfig.wayLegs`, `GThreadConfig.IsTimetable.blockOK_drop`,
`GThreadConfig.IsTimetable.wayStart_add_pathDur_le`, `GThreadConfig.Valid.waysOK_drop`,
`GThreadConfig.Valid.isWay_way`, `GThreadConfig.Valid.next`, `GThreadConfig.Valid.next_eq_some`,
`GThreadConfig.Valid.wayTo_eq_of_next`, `GThreadConfig.Valid.wayTo_eq_cg_of_next_eq_none`,
`GThreadConfig.Valid.lastSeg`, `GThreadConfig.Valid.lastSeg_spec`, `GThreadConfig.Valid.srcSeg`,
`GThreadConfig.Valid.srcSeg_injective`, `GThreadConfig.Valid.next_symm_srcSeg`,
`GThreadConfig.Valid.wayFrom_srcSeg` (GraphPax.lean); `GThreadConfig.Valid.getElem?_inj`,
`GThreadConfig.Valid.exists_getElem?` (GraphConfig.lean).

*Step A3′ (the passengers).* As step A3. Number the $p + r$ sources by the passengers. The legs of a
way carry passenger $\pi$ if the way is on the track of the source of $\pi$, and nobody if it is on
none of these tracks. The legs that carry $\pi$ are the legs of the ways of its track; in the order of
the track they are a route from $C_I$ at time 0, because each way is a route from its beginning to its
end that is over when it is due, and the next way of the track begins where it ends, no earlier. A way
without flight has no leg, and the route goes on with the next way of the track: several such ways may
follow one another. The track ends at a sink of $\nu$, so the route ends in $C_G$. With step A1′ the
plan is feasible on $U$, its central landings are those of $K$ and its makespan is the latest arrival
of the timetable. $\square$

*Lean:* `GThreadConfig.Valid.paxOf`, `GThreadConfig.Valid.paxOf_eq_some`, `GThreadConfig.Valid.paxAt`,
`GThreadConfig.Valid.segLegs`, `GThreadConfig.Valid.segLegs_spec`, `GThreadConfig.blockLegs_drop`,
`GThreadConfig.filter_blockLegs_drop`, `GThreadConfig.Valid.pax_plan`, `GThreadConfig.exists_plan`,
`gThreadPoints_subset_gAchievable` (GraphPax.lean); `isRoute_flatMap_of_isChain` (ConfigPax.lean).

**Theorem 5.36 (every plan of a flight graph is dominated by a thread configuration on the graph).**
Let $U$ be a flight graph whose flights of duration 0 between two different locations form no closed
walk (some rank of the locations increases along each of them); in particular, let every flight
between two different locations last at least 1. Let $p, r \ge 0$ and $t = p + r$. Every feasible plan
of $U$ with $p$ planes and $t$ passengers, of makespan $M$, has a thread configuration that is valid
on $U$ (Definition 5.34) with a timetable of latest arrival at most $M$, whose landings form a
sub-multiset of the central landings of the plan. So every point of $\mathcal A_U$ is weakly dominated
by a point of $\mathcal T_U$. Nothing else is assumed: $U$ may be directed, any flight may be missing,
the hubs may be joined by a flight, and no triangle inequality is asked.

*Lean:* `FlightGraph.Positive`, `FlightGraph.ZeroAcyclic`, `FlightGraph.Positive.zeroAcyclic`
(Extensions/Graph.lean); `exists_chain_sublist`, `exists_chain_idx_of_route` (Aligned/LegSystem.lean);
`GFeasible.dropLoops`, `GFeasible.exists_threadSys` (Threads/OfPlan.lean); `ThreadSys.Base`,
`ThreadSys.OK` (Threads/System.lean); `ThreadSys.OK.exists_normal`, `ThreadSys.OK.flown_spec`
(Threads/Normal.lean); `FlightGraph.IsWalk.of_append`, `walkEnd_append`, `pathDur_le_append`,
`wayCities_append`, `exists_isWay_of_isRoute`, `exists_ways_of_isRoute`,
`ThreadSys.OK.exists_gThreadConfig` (Threads/GraphExtract.lean); `GFeasible.exists_gThreadConfig`,
`GFeasible.exists_gThreadConfig_of_positive`, `gAchievable_dominated_gThreadPoints`
(Threads/GraphFront.lean).

*Proof.* The proof is part (b) of the proof of Theorem 5.24, with the change of Theorem 5.30, up to
its step B5; steps B6 and B7 are replaced. The Lean files check it, and each step names its
declarations.

*Steps B0 to B5 on a flight graph.* A system of step B1 is *sound for $M$* on $U$ if its live legs are
flights of $U$ and the other conditions of step B1 hold: in Lean the conditions `ThreadSys.Base` and
`ThreadSys.OK` are stated for a flight graph, and a network is the case of its flight graph. Steps B1,
B3, B4 and B5 use of the instance only that a live leg is a flight, which gives $\mathrm{dep} \le
\mathrm{arr}$, and (P1) in the form of Theorem 5.30; they are the same Lean theorems for $U$ and for a
network. Step B0 deletes the legs from a location to itself; it uses that a leg does not arrive before
it leaves. In step B2 one argument changes. The chain of a passenger is read on its route: the last
leg that leaves $C_I$ and the legs after it up to the first that arrives in $C_G$. On a network the
first of these lands in a city because it is a flight. On $U$ it does not land in $C_I$, since step B0
left no leg from $C_I$ to $C_I$; if it lands in $C_G$ the chain is that single leg (a flight $C_I \to
C_G$, which $U$ may have); otherwise it lands in a city and the argument goes on as before. The rest
of step B2 (the partial injection $\psi$, its tracks, the count that leaves at least $r$ threads) does
not look at the flights. So a feasible plan of $U$ without leg from a location to itself has a system
that is sound for $M$ on $U$ with the landings of the plan, hence a normal one with landings among
them, and its flown legs have the five properties of step B5.

*Lean:* `GFeasible.dropLoops`, `exists_chain_sublist`, `exists_chain_idx_of_route`,
`GFeasible.exists_threadSys`, `ThreadSys.OK.exists_normal`, `ThreadSys.OK.flown_spec`.

*Step G6 (a route contains a simple path).* Let $G$ be a route of flights of $U$ from $a$ at $\tau$
that ends in $b$ at $E$. Then there is a simple path $W$ of $U$ from $a$ that ends in $b$ with $\tau +
|W| \le E$ whose landings in cities form a sub-multiset of the central landings of $G$. By induction
on the number of legs of $G$. If $G$ has no leg, $W$ has no flight. Otherwise let $x$ be the first leg
of $G$, from $a$ to $a'$, and $G'$ the rest, a route from $a'$ at $\mathrm{arr}(x)$; let $W'$ be a
simple path for $G'$, from $a'$ to $b$, with $\mathrm{arr}(x) + |W'| \le E$. If $a$ is not a location
of $W'$, let $W$ be the flight $a \to a'$ followed by $W'$: it is a simple path, $\tau + |W| \le
\mathrm{dep}(x) + \mathrm{dur}(a, a') + |W'| = \mathrm{arr}(x) + |W'| \le E$, and its landings are $a'$,
where $x$ lands, and those of $W'$. If $a$ is a location of $W'$, let $W$ be the part of $W'$ after
$a$: a simple path from $a$ to $b$ that lasts at most $|W'|$, durations being nonnegative, so $\tau +
|W| \le \mathrm{arr}(x) + |W'| \le E$, with landings among those of $W'$. No hypothesis on the
durations is used; this step replaces step B6, the only use of the triangle inequality.

*Lean:* `FlightGraph.IsWalk.of_append`, `walkEnd_append`, `pathDur_le_append`, `wayCities_append`,
`exists_isWay_of_isRoute` (GraphExtract.lean).

*Step G7 (the configuration).* As step B7. *Routes:* the destinations of the flown legs of thread $k$
are different, none is $C_G$ and the last is $C_I$: distinct cities followed by $C_I$; there may be no
city, when the thread flies one leg from $C_G$ to $C_I$. The flown legs are live, hence flights of
$U$. *Blocks:* as in step B7. *Ways and timetable:* the flown legs $g_1, \dots, g_j$ on the route of a
plane cut it into $j + 1$ routes of flights $G_1, \dots, G_{j+1}$; $G_i$ starts in $a_i$ at $\sigma_i$
and ends in $b_i$, no later than $\mathrm{dep}(g_i)$ if $i \le j$ and no later than $M$ if $i = j +
1$. Step G6 gives a simple path $W_i$ from $a_i$ to $b_i$ with $\sigma_i + |W_i| \le \mathrm{dep}(g_i)$
($\le M$ for $i = j + 1$): the configuration is valid on $U$, $\mathrm{dep}$ is a timetable, and its
latest arrival is at most $M$. *Landings:* those of $W_i$ are among the landings of the legs of $G_i$,
and the destination of the flight of $g_i$ is that of the leg $g_i$; these are different legs of the
route of the plane, so the landings of the configuration form a sub-multiset of those of the live
legs. With steps B0 to B5 this is the theorem; costs are nonnegative, so the point of the plan is
weakly dominated. $\square$

*Lean:* `exists_ways_of_isRoute`, `ThreadSys.OK.exists_gThreadConfig` (GraphExtract.lean);
`exists_route_of_nodup`, `dest_eq_of_getElem?`, `ThreadSys.OK.landings_eq_sum_track`
(Extract.lean); `GFeasible.exists_gThreadConfig`, `gAchievable_dominated_gThreadPoints`
(GraphFront.lean).

Not in Lean: that the flights of the configuration are, with their origins and destinations, different
legs of the plan (which the proof shows, and which gives the theorem for a cost per flight); Lean
states the consequence for the landings. The case $t < p$ is not covered, as for Theorem 5.24. With a
closed walk of flights of duration 0 the statement is open, as on a network (Theorem 5.30).

**Corollary 5.37 (the front of a flight graph for $t = p + r$).** Let $U$ be a flight graph whose
flights of duration 0 between different locations form no closed walk, $p, r \ge 0$ and $t = p + r$.
Then $\mathcal F_U = \mathrm{Min}\,\mathcal T_U$; a list of points is the Pareto front of $\mathcal
A_U$ iff it is the Pareto front of $\mathcal T_U$; for every $C$ and $M$ some feasible plan of $U$ has
cost at most $C$ and makespan at most $M$ iff some thread configuration valid on $U$ has cost at most
$C$ and a timetable of latest arrival at most $M$; and $\mathcal F_U$ is the set of the minimal points
(cost, makespan) of the valid thread configurations with a finite makespan. In particular, for a
network $N$ whose flights of duration 0 between different locations form no closed walk, without
(AΔ) and without (T), $\mathcal F$ is the set of the minimal points of the thread configurations on
the flight graph of $N$.

*Lean:* `minimal_gAchievable_iff_gThreadPoints`, `isParetoFront_gAchievable_iff_gThreadPoints`,
`gAchievable_le_iff_gThreadPoints`, `gThreadMakespanPoints`,
`minimal_gAchievable_iff_gThreadMakespanPoints`, `minimal_gAchievable_iff_gThreadPoints_of_positive`,
`isParetoFront_gAchievable_iff_gThreadPoints_of_positive`, `minimal_achievable_iff_gThreadPoints`,
`isParetoFront_achievable_iff_gThreadPoints` (Threads/GraphFront.lean).

*Proof.* As Corollary 5.25, from Theorems 5.35 and 5.36 and Lemma 1.7(a); the makespan of a
configuration is attained (Definition 5.34). A network is the flight graph of its flights, with the
same plans (`achievable_eq_gAchievable`). $\square$

*The hypothesis in Lean* is `FlightGraph.ZeroAcyclic U` in Theorem 5.36 and in every form of this
corollary (`Network.ZeroAcyclic N`, the same condition, for a network); the forms with the suffix
`_of_positive` take `FlightGraph.Positive U`, which implies it. Theorem 5.35 has no hypothesis.

*What the statement on networks is about.* It is **not** Theorem 5.24 without (AΔ). The family is that
of Definition 5.34 on the complete network: a way of a plane is any simple path of the network, through
as many cities as it likes, and through a hub; all its landings are paid. The family of Definition
5.23, in which a way is one direct flight (or $C_I \to z \to C_G$), is smaller, and Theorem 5.24(b)
for it still needs (W). So, for the wider family, the question left after Theorem 5.32 is answered:
under (T) alone, or with no triangle hypothesis, the front of a network for $t = p + r$ is that of the
thread configurations whose ways are simple paths. Whether the smaller family of Definition 5.23 gives
the front under (T) alone stays open. The family of Definition 5.34 is finite for given $U$, $p$ and $r$ (a simple path has at
most $n + 1$ flights): Theorem 5.42 lists it and computes the front of a flight graph from the list,
as Theorem 5.28 does for a network, and Example 5.43 evaluates three fronts by the kernel. Theorem
5.45 bounds the size of the list.

**Corollary 5.38 (the clique theorem from the graph theorem).** Let $N$ be a network in which every
way is a shortest route ((W) of Theorem 5.32, which (AΔ) implies). A thread configuration that is
valid on the flight graph of $N$, with a timetable, gives a valid thread configuration of Definition
5.23 with the same routes, blocks and departures, which is a timetable for it, with a latest arrival
that is no later and landings among its own: every way $W$ from $a$ to $b$ is replaced by the way of
Definition 5.23 from $a$ to $b$ through the city of the first landing of $W$. So Theorem 5.24(b), in
the form of Theorem 5.32(a), follows from Theorem 5.36.

*Lean:* `wayVia`, `exists_cons_of_isWalk_ci`, `Network.WayShortest.hop_le_pathDur`,
`GThreadConfig.toClique`, `GThreadConfig.toClique_block`, `GThreadConfig.toClique_spec`,
`GThreadConfig.exists_threadConfig`, `Feasible.exists_threadConfig_of_gThreadConfig`
(Threads/GraphClique.lean).

*Proof.* A flight of a route does not leave $C_I$ and does not arrive in $C_G$, so a way goes from $a
\ne C_G$ to $b \ne C_I$. The legs of $W$, flown one after the other from time 0, are a route of
flights of $N$ from $a$ that ends in $b$ at $|W|$; if $a = C_I$ and $b = C_G$ its first leg lands in a
city $z$, a network having no flight between the hubs. By (W), $h_z(a, b) \le |W|$, and by step B6 the
landings of the way through $z$ are landings of $W$. So the block inequalities hold with the new ways,
every plane arrives no later, and the landings are among the old ones. A route has a city, because $N$
has no flight from $C_G$ to $C_I$; the cities of a route are distinct and the blocks are the same: the
new configuration is valid. If $N$ has no city there is no plane, a first way from $C_I$ having
nowhere to land. For the last sentence, a feasible plan of $N$ is a feasible plan of its flight graph;
Theorem 5.36 gives a configuration on the flight graph, and the first part a configuration of
Definition 5.23. $\square$

The two proofs of Theorem 5.24(b) share steps B0 to B5. The proof of the note goes from the normal
system to a configuration of Definition 5.23 in one step (B6 and B7); this one goes through a
configuration on the flight graph (G6 and G7) and then makes its ways direct, which is where (W)
enters.

**Example 5.39 (two flight graphs).** (a) Let $U$ be the path $C_I$–$a$–$b$–$C_G$ of Example 5.9,
with durations 1, 2, 1 and $c_a = c_b = 1$. Every flight lasts at least 1, so by Corollary 5.37 its
front for two planes and three passengers is $\mathrm{Min}\,\mathcal T_U$ with one return route. The
point $(8, 8)$ of Example 5.9, which the reduction of arXiv:2304.14659 misses, is the point of a
thread configuration on $U$: the route $C_G \to b \to a \to C_I$; the first plane flies the way $C_I\,
a\, b$, the flight $b \to a$ at 3 and the way $a\, b\, C_G$; the second flies the way $C_I\, a$, the
flight $a \to C_I$ at 1, the way $C_I\, a\, b\, C_G$, the flight $C_G \to b$ at 6 and the way $b\,
C_G$. The plan of Example 5.9 itself, whose second plane flies $C_G \to b \to C_G$, gives by Theorem
5.36 a configuration on $U$ of cost at most 8 that ends by 8. (b) Let $U$ have one city, of cost 4,
the flights $C_I$–1 and 1–$C_G$ of duration 1 and the flight $C_I$–$C_G$ of duration 3, in both
directions. For one plane and two passengers $(0, 9)$ is the point of the thread configuration whose
return route is the flight $C_G \to C_I$, without city, and whose two ways are the flight $C_I \to
C_G$; the front is $\mathrm{Min}\,\mathcal T_U$ by Corollary 5.37. A network has no such route.

*Lean:* `GraphThreads.positive_of_forall_mem`, `GraphThreads.Path.config`,
`GraphThreads.Path.U_positive`, `GraphThreads.Path.config_valid`,
`GraphThreads.Path.dep_isTimetable`, `GraphThreads.Path.mem_gThreadPoints`,
`GraphThreads.Path.minimal_gAchievable_iff`, `GraphThreads.Path.exists_gThreadConfig`,
`GraphThreads.HubFlight.U`, `GraphThreads.HubFlight.config`, `GraphThreads.HubFlight.U_positive`,
`GraphThreads.HubFlight.mem_gThreadPoints`, `GraphThreads.HubFlight.mem_gAchievable`,
`GraphThreads.HubFlight.minimal_gAchievable_iff` (Examples/GraphThreads.lean).

*Proof.* The kernel decides that the configurations are valid, that the departures are timetables, and
their costs and latest arrivals. $\square$

**Definition 5.40 (block systems; the precedence graph on a flight graph).** A *block system* for
$p$ planes and $r$ routes consists of: for every route $k$, a number $m_k \ge 1$, the route having the
flights $e^k_1, \dots, e^k_{m_k}$; for every plane, its *block*, a list of flights; for every flight
$f$ an origin $o(f)$, a destination $v(f)$ and a duration $\ell(f)$; and, for every plane, every $i
\ge 1$ and all locations $a$ and $b$, a number $g_i(a, b)$, the duration of the $i$-th way of the plane
when it goes from $a$ to $b$. A *timetable* of the system gives every flight a departure such that,
for every plane, with the block $(f_1, \dots, f_j)$,
$$g_1(C_I, o(f_1)) \le \mathrm{dep}(f_1),\qquad \mathrm{dep}(f_i) + \ell(f_i) + g_{i+1}(v(f_i),
o(f_{i+1})) \le \mathrm{dep}(f_{i+1}) \quad (1 \le i < j),$$
and $\mathrm{dep}(e^k_{i+1}) \le \mathrm{dep}(e^k_i) + \ell^k_i$ for every route $k$ and $1 \le i <
m_k$; the plane arrives in $C_G$ at $\mathrm{dep}(f_j) + \ell(f_j) + g_{j+1}(v(f_j), C_G)$, and at
$g_1(C_I, C_G)$ if its block is empty; the latest arrival and the makespan are defined as in
Definition 5.23. The *precedence graph* of the system has a source $s$, a sink $s'$ and the flights as
vertices, and the arcs

* $e^k_{i+1} \to e^k_i$ of weight $-\ell^k_i$, for every route $k$ and $1 \le i < m_k$;
* for every plane with the block $(f_1, \dots, f_j)$, $j \ge 1$: $s \to f_1$ of weight $g_1(C_I,
  o(f_1))$, $f_i \to f_{i+1}$ of weight $\ell(f_i) + g_{i+1}(v(f_i), o(f_{i+1}))$, and $f_j \to s'$ of
  weight $\ell(f_j) + g_{j+1}(v(f_j), C_G)$;
* for every plane with an empty block: $s \to s'$ of weight $g_1(C_I, C_G)$.

The system is *covered* if every flight of every route is in a block. The block system of a thread
configuration of Definition 5.23, for given durations, has its routes, blocks, origins, destinations
and durations, and $g_i(a, b) = h_{z_i}(a, b)$; its timetables and its precedence graph are those of
Definitions 5.23 and 5.26. The block system of a thread configuration on a flight graph $U$
(Definition 5.34) has its routes, blocks, origins, destinations and durations, and $g_i(a, b) =
|W_i|$, the duration of the walk from $a$ with the landings of the way $W_i$; its timetables are those
of Definition 5.34, and its precedence graph is *the precedence graph of the configuration on $U$*:
the arcs of the routes, and for a plane with the block $(f_1, \dots, f_j)$ and the ways $W_1, \dots,
W_{j+1}$ the arcs $s \to f_1$ of weight $|W_1|$, $f_i \to f_{i+1}$ of weight $\ell(f_i) + |W_{i+1}|$
and $f_j \to s'$ of weight $\ell(f_j) + |W_{j+1}|$ (the arc $s \to s'$ of weight $|W_1|$ if the block
is empty). Both systems are covered when the configuration is valid.

*Lean:* `PNode.pot`, `BlockSys`, `BlockSys.BlockOK`, `BlockSys.blockArr`, `BlockSys.IsTimetable`,
`BlockSys.arrival`, `BlockSys.makespan`, `BlockSys.Covered`, `BlockSys.threadArcs`,
`BlockSys.blockArcs`, `BlockSys.arcs`, `BlockSys.lpTable`, `BlockSys.makespanLP`
(Threads/BlockSystem.lean); `ThreadConfig.sys`, `ThreadConfig.isTimetable_sys`,
`ThreadConfig.arrival_sys`, `ThreadConfig.makespan_sys`, `ThreadConfig.arcs_sys`,
`ThreadConfig.makespanLP_sys`, `ThreadConfig.Valid.covered` (Threads/Precedence.lean);
`GThreadConfig.sys`, `GThreadConfig.isTimetable_sys`, `GThreadConfig.arrival_sys`,
`GThreadConfig.makespan_sys`, `GThreadConfig.Valid.covered`, `GThreadConfig.arcs`,
`GThreadConfig.lpTable`, `GThreadConfig.makespanLP` (Threads/GraphPrecedence.lean).

In Lean the ways of a plane are numbered from 0, a block system reads the locations of a network
(`Loc n`), and the number of cities $m_k - 1$ of a route is the field `rlen`. The duration $|W|$ of a
way is read on the list of its landings (`pathDur`), a pair of locations without flight counting for
0; a valid configuration has no such pair. On a flight graph the function $g_i$ does not depend on
$b$.

**Theorem 5.41 (the makespan on a flight graph is a longest walk).** Let $A$ be the list of the arcs
of the precedence graph of a block system and $D = D_{|A|}$ its table from $s$ after $|A|$ rounds
(Definition 5.26).

(a) Departures $\mathrm{dep}$ are a timetable of the system with every plane in $C_G$ by $M$ iff the
values $x(s) = 0$, $x(f) = \mathrm{dep}(f)$, $x(s') = M$ satisfy $x(u) + w \le x(v)$ for every arc $(u,
v, w)$.

Let the system be covered.

(b) It has a timetable iff no closed walk of the graph has a positive weight, iff $D$ is closed.

(c) Its makespan is $D(s')$ if $D$ is closed (0 if moreover $p = 0$), and $\infty$ otherwise.

(d) If it has a timetable and $p \ge 1$, its makespan is the largest weight of a walk from $s$ to
$s'$.

In particular (a) holds for every thread configuration on a flight graph $U$ and (b), (c), (d) for
every configuration that is valid on $U$, with the precedence graph of Definition 5.40: its makespan
is computed by $|A|$ rounds of the Bellman–Ford iteration. Theorem 5.27 is the same statement for the
block system of a configuration of Definition 5.23.

*Lean:* `BlockSys.feasible_pot_iff`, `BlockSys.Covered.exists_isTimetable_of_feasible`,
`BlockSys.Covered.exists_isTimetable_iff_noPosCycle`,
`BlockSys.Covered.exists_isTimetable_iff_closed`, `BlockSys.Covered.makespan_eq_makespanLP`,
`BlockSys.Covered.isGreatest_weight_of_makespan_eq` (Threads/BlockSystem.lean);
`GThreadConfig.feasible_pot_iff`, `GThreadConfig.Valid.exists_isTimetable_of_feasible`,
`GThreadConfig.Valid.exists_isTimetable_iff_noPosCycle`,
`GThreadConfig.Valid.exists_isTimetable_iff_closed`, `GThreadConfig.Valid.makespan_eq_makespanLP`,
`GThreadConfig.Valid.isGreatest_weight_of_makespan_eq` (Threads/GraphPrecedence.lean).

*Proof.* The proof of Theorem 5.27 reads the configuration only through its block system. (a) The
arcs of a route are its inequalities, and along a block the arcs are the block inequalities with $g$,
the last one saying that the plane is in $C_G$ by $x(s')$ (`BlockSys.blockArcs_iff`). (b), (c), (d) As
in Theorem 5.27, with the facts on difference constraints proved there (Threads/LongestPath.lean,
unchanged): a timetable is a solution, so no closed walk is positive and $D$ is closed; no arc enters
$s$, so $D(s) = 0$; a closed $D$ is finite along every block, hence at every flight because the system
is covered, and at $s'$ if there is a plane; it is nonnegative at the flights, and by (a) it is a
timetable with every plane in $C_G$ by $D(s')$; and $D(s') \le M$ for the latest arrival $M$ of every
timetable. For a configuration on $U$: its timetables, latest arrivals and makespan are those of its
block system, by induction along the blocks (`GThreadConfig.blockOK_sys`,
`GThreadConfig.blockArr_sys`), and a valid configuration is covered since its blocks partition the
flights. $\square$

The proofs of Theorem 5.27 in Threads/Precedence.lean are now these: the precedence graph of
Definition 5.26 is the graph of the block system of the configuration (`ThreadConfig.arcs_sys`), and
each statement of Theorem 5.27 is read from the one above. Its statements and the definitions
`ThreadConfig.arcs` and `ThreadConfig.makespanLP` are unchanged. As for Theorem 5.27, (b) and (d) are
about walks.

**Theorem 5.42 (the thread configurations on a flight graph form a finite family).** Let $U$ be a
flight graph with $n$ central vertices, and $p, r \ge 0$.

(a) For two locations $a$ and $b$, the list of simple paths of Definition 5.8, computed by a search
from $a$ that never returns to a visited location and stops at $b$, contains exactly the simple paths
of $U$ from $a$ to $b$: every list of it is $a$ followed by the landings of a simple path of $U$ from
$a$ that ends in $b$, and every such simple path is in it. A simple path has at most $n + 1$ flights.

Let $\mathcal L_U$ be the list of the configurations obtained from: a list of $r$ *return routes of
$U$*, lists of distinct cities $y_1, \dots, y_{m-1}$, $m \ge 1$, such that $C_G \to y_1$, …, $y_{m-1}
\to C_I$ are flights of $U$; an order of all their flights; a cut of this order into $p$ consecutive
blocks, in the order of the planes; and, for every plane, with the block $(f_1, \dots, f_j)$, a
simple path of $U$ for each of its ways $W_1, \dots, W_{j+1}$, taken in the lists of (a) between the
ends that Definition 5.34 prescribes.

(b) Every configuration of $\mathcal L_U$ is valid on $U$, and every configuration that is valid on
$U$ has the routes, the blocks and, for every plane with a block of $j$ flights, the first $j + 1$ ways
of a configuration of $\mathcal L_U$. Two such configurations have the same timetables, latest
arrivals, makespan, landings and cost, and one is valid on $U$ iff the other is.

(c) $\mathcal T_U$ is the set of the points of the configurations of $\mathcal L_U$, and the list
$\mathcal F_{\mathcal L_U}$ of the minimal points among the points (cost, makespan) of the
configurations of $\mathcal L_U$ that have a timetable, the makespan being computed by Theorem
5.41(c), is the Pareto front of $\mathcal T_U$.

(d) If the flights of duration 0 between different locations of $U$ form no closed walk, $\mathcal
F_{\mathcal L_U}$ is the Pareto front of $\mathcal A_U$ for $p$ planes and $t = p + r$ passengers. In
particular, for a network $N$ whose flights of duration 0 between different locations form no closed
walk, without (AΔ) and without (T), the front of $N$ for $t = p + r$ is the list $\mathcal
F_{\mathcal L_U}$ of its flight graph $U$.

*Lean:* `walkEnd_mem`, `FlightGraph.IsWay.eq_nil`, `mem_simplePathsFrom`,
`FlightGraph.IsWay.length_lt`, `mem_simplePaths`, `wayLists`, `mem_wayLists`, `mem_prodLists`,
`GThreadConfig.Agree`, `GThreadConfig.Agree.valid_iff`, `GThreadConfig.Agree.isTimetable_iff`,
`GThreadConfig.Agree.arrival_eq`, `GThreadConfig.Agree.landings_eq`,
`GThreadConfig.Agree.makespan_eq`, `GThreadConfig.skelOf`, `GThreadConfig.ofLists`,
`GThreadConfig.RouteOK`, `GThreadConfig.routeLists`, `GThreadConfig.mem_routeLists`,
`GThreadConfig.flight_iff_routeOK`, `GThreadConfig.wayChoices`,
`GThreadConfig.waysOK_of_mem_wayChoices`, `GThreadConfig.mem_wayChoices_of_waysOK`,
`GThreadConfig.enum`, `GThreadConfig.valid_of_mem_enum`, `GThreadConfig.Valid.exists_mem_enum`,
`gThreadPoints_eq_enum`, `gThreadPointList`, `mem_gThreadPointList`, `gThreadFront`,
`isParetoFront_gThreadMakespanPoints_gThreadFront`, `isParetoFront_gThreadPoints_gThreadFront`,
`isParetoFront_gAchievable_gThreadFront`, `isParetoFront_gAchievable_gThreadFront_of_positive`,
`isParetoFront_achievable_gThreadFront` (Threads/GraphFinite.lean).

*Proof.* (a) The search from $x$ with the visited locations $S$ and a bound $f$ on the number of
vertices lists the paths $x, x_1, \dots, x_m$ from $x$ to $b$ with $m < f$ whose landings avoid $S$,
by induction on $f$. If $x = b$ the only simple path from $b$ to $b$ has no flight, since a walk with a
flight ends at one of its landings, which differ from $b$. If $x \ne b$ a simple path has a first
flight $x \to y$, with $y \notin S$ and $y \ne x$, and the rest is a simple path from $y$ whose landings
avoid $S$ and $x$; conversely a listed path from $y$ avoiding $S \cup \{x\}$, after the flight $x \to
y$, is a simple path from $x$. The locations of a simple path are distinct and there are $n + 2$
locations, so the bound $f = n + 2$ of Definition 5.8 loses no path. (b) A route of a valid
configuration is a return route of $U$: its cities are distinct, at most $n$ of them, and its flights
are flights of $U$. The blocks, one after the other, are an order of all the flights, cut into $p$
pieces. By (a) the ways of a plane of a valid configuration are in the lists, and a choice in the
lists is made of simple paths between the right ends, by induction along the block. The validity of
the ways, the timetables, the arrivals and the landings of a plane read its $i$-th way only for $i$ at
most the length of its block plus one. (c) By (b), Theorem 5.41(c) and the fact that the makespan is
attained (Definition 5.34); the minimal points of a finite list are computed as in Theorem 5.28. (d)
Corollary 5.37. $\square$

A return route of $U$ is a simple path of $U$ from $C_G$ to $C_I$: such a path passes through distinct
cities, the two hubs being its ends. Lean lists the routes as the lists of distinct cities whose
flights are flights of $U$ (`GThreadConfig.routeLists`), and the ways from `simplePaths`; Theorem
5.45(a) proves that a listed route is such a simple path. No route and no way needs a city where a list
is too short, so, unlike $\mathcal L$ of Theorem 5.28, $\mathcal L_U$ is defined for $n = 0$ too. The
list $\mathcal L_U$ depends on the flights of $U$ and not on their durations, which enter with the
makespans. Theorem 5.45 bounds its size.

**Example 5.43 (fronts of three flight graphs, computed from the family).** (a) Let $U$ be the path
$C_I$–$a$–$b$–$C_G$ of Example 5.9 (durations 1, 2, 1, $c_a = c_b = 1$). It has one return route, $C_G
\to b \to a \to C_I$, and one simple path between two locations. With one route, $\mathcal L_U$ has 6,
24 and 60 configurations for one, two and three planes, and $\mathcal F_{\mathcal L_U}$ is $[(6,
12)]$, $[(8, 8)]$ and $[(10, 8)]$. So, by Theorem 5.42(d), the front of all the feasible plans of the
path is $\{(6, 12)\}$ for one plane and two passengers, $\{(8, 8)\}$ for two planes and three
passengers, the point of Example 5.9, and $\{(10, 8)\}$ for three planes and four passengers.

(b) Let $U$ be the graph of Example 5.39(b): one city of cost 4, the flights $C_I$–1 and 1–$C_G$ of
duration 1 and the flight $C_I$–$C_G$ of duration 3, in both directions. It has two return routes, the
flight $C_G \to C_I$ and $C_G \to 1 \to C_I$. With one route, $\mathcal L_U$ has 16 configurations for
one plane and 96 for two, and the front of all the feasible plans is $\{(0, 9), (4, 8), (8, 7), (12,
6)\}$ for one plane and two passengers and $\{(0, 9), (4, 8), (8, 5), (16, 4)\}$ for two planes and
three passengers.

(c) Let $U$ be the directed graph on two cities with the flights $C_I \to 1$, $C_G \to 2$, $2 \to C_I$
and $2 \to 1$ of duration 1, $1 \to C_G$ of duration 2 and $C_G \to C_I$ of duration 4, and $c = (2,
3)$. No flight has a return flight. It has two return routes, the flight $C_G \to C_I$ and $C_G \to 2
\to C_I$. With one route, $\mathcal L_U$ has 4 configurations for one plane and 12 for two, and the
front of all the feasible plans is $\{(4, 10), (7, 8)\}$ for one plane and two passengers and $\{(6,
10), (9, 8)\}$ for two planes and three passengers.

*Lean:* `GraphThreads.Path.length_enum_one`, `GraphThreads.Path.length_enum_two`,
`GraphThreads.Path.length_enum_three`, `GraphThreads.Path.gThreadFront_one`, `GraphThreads.Path.gThreadFront_two`,
`GraphThreads.Path.gThreadFront_three`, `GraphThreads.Path.isParetoFront_one`,
`GraphThreads.Path.isParetoFront_two`, `GraphThreads.Path.isParetoFront_three`,
`GraphThreads.HubFlight.length_enum_one`, `GraphThreads.HubFlight.length_enum_two`,
`GraphThreads.HubFlight.gThreadFront_one`,
`GraphThreads.HubFlight.gThreadFront_two`, `GraphThreads.HubFlight.isParetoFront_one`,
`GraphThreads.HubFlight.isParetoFront_two`, `GraphThreads.OneWay.U`, `GraphThreads.OneWay.c`,
`GraphThreads.OneWay.U_positive`, `GraphThreads.OneWay.U_oneWay`,
`GraphThreads.OneWay.routeLists_eq`, `GraphThreads.OneWay.length_enum_one`,
`GraphThreads.OneWay.length_enum_two`, `GraphThreads.OneWay.gThreadFront_one`, `GraphThreads.OneWay.gThreadFront_two`,
`GraphThreads.OneWay.isParetoFront_one`, `GraphThreads.OneWay.isParetoFront_two`
(Examples/GraphFronts.lean).

*Proof.* Every flight of the three graphs between two different locations lasts at least 1. The
kernel evaluates the lists, the tables and the minimal points (`decide +kernel`, no compiled
evaluation), and Theorem 5.42(d) applies. $\square$

The lists are written in the order in which the computation returns them: $[(0, 9), (4, 8), (12, 6),
(8, 7)]$ and $[(0, 9), (4, 8), (16, 4), (8, 5)]$ in (b). The sizes of the lists are decided by the
kernel too.

*What the kernel does not evaluate.* The same computation, compiled, returns $[(12, 8)]$ for four
planes and five passengers on the path (120 configurations) and $[(0, 9), (4, 8), (16, 4), (8, 5)]$
for three planes and four passengers on the graph of (b) (384 configurations): these two values are
evaluations (`#eval gThreadFront U c p 1`), not machine-checked. With two return routes the list of
the path has 720 configurations for one plane and 5,040 for two, by the same evaluation. For one
plane and three passengers the compiled code returns $[(10, 20)]$ after about five minutes; this is
an evaluation too. It was not run for two planes, and the kernel was not asked for either. The time
goes into the tables: the table $D_k$ of Definition 5.26 is defined as a function of the vertex,
evaluated again at every use, so its cost grows exponentially with the number of rounds, which is the
number of arcs of the precedence graph: 11 for one plane and the two routes of the path, against 7
for two planes and one route. A table kept as a list, proved equal to $D_k$, would remove this limit;
it is not written.

**Theorem 5.44 (the number of thread configurations).** Let $n, r \ge 0$ and $p \ge 1$, and let
$\mathcal L$ be the list of Theorem 5.28 for $n$ cities, $p$ planes and $r$ routes.

(a) There are $\rho_n = \sum_{k=1}^{n} n!/(n-k)!$ return routes, the nonempty lists of distinct
cities; a route has at most $n + 1$ flights. A list of $L$ flights is cut into $p$ consecutive blocks
in $\binom{L + p - 1}{p - 1}$ ways.

(b) For a list $R$ of $r$ routes let $F(R)$ be its number of flights, the sum over its routes of the
number of cities plus one. Then
$$|\mathcal L| \;=\; \sum_{R} F(R)!\,\binom{F(R) + p - 1}{p - 1}\,n^{F(R) + p},$$
the sum being over the $\rho_n^r$ lists of $r$ routes.

(c) With $F = r(n + 1)$,
$$|\mathcal L| \;\le\; \rho_n^{\,r}\; F!\,\binom{F + p - 1}{p - 1}\, n^{F + p}.$$

(d) The front $\mathcal F_{\mathcal L}$ of Theorem 5.28 has at most $|\mathcal L|$ points, for all
durations and every central table.

Without plane, $\mathcal L$ is empty if $r \ge 1$, and has one configuration if $r = 0$.

*Lean:* `length_listsOfLength`, `length_prodLists`, `numSplits`, `length_splits`,
`filter_notMem_nodupLists`, `numNodup`, `length_nodupLists`, `nodup_nodupLists`, `configCount`,
`configCount_mono`, `ThreadConfig.numRoutes`, `ThreadConfig.length_routeLists`,
`ThreadConfig.length_flights`, `ThreadConfig.length_enumFrom`, `ThreadConfig.length_flights_le`,
`ThreadConfig.numConfigs`, `ThreadConfig.length_enum`, `ThreadConfig.length_enum_le`,
`ThreadConfig.enum_zero_planes`, `length_minimalList_le`, `length_threadFront_le`
(Threads/Count.lean).

*Proof.* (a) Let $A(s, m)$ be the number of lists of at most $m$ distinct elements among $s$. Such a
list is empty or has a first element $a$ and a rest that is a list of at most $m - 1$ distinct elements
among the $s - 1$ others: the listed lists that avoid $a$ are the lists listed for the other elements
(`filter_notMem_nodupLists`). So $A(s, m + 1) = 1 + s\,A(s - 1, m)$ and $A(s, 0) = 1$, which gives
$A(s, m) = \sum_{k=0}^{m} s!/(s-k)!$; the routes are the lists counted by $A(n, n)$ but the empty one.
A cut of a list of length $L$ into $p + 1$ pieces is a first piece of length $i \le L$ and a cut of the
rest into $p$ pieces, so the number $S(p, L)$ of cuts satisfies $S(p + 1, L) = \sum_{i \le L} S(p, L -
i)$, with $S(0, 0) = 1$ and $S(0, L) = 0$ for $L \ge 1$; hence $S(1, L) = 1$ and, by the identity
$\sum_{i \le L} \binom{L - i + q}{q} = \binom{L + q + 1}{q + 1}$, $S(q + 2, L) = \binom{L + q +
1}{q + 1}$. (b) The list is built by four nested choices: a list $R$ of $r$ routes; one of the
$F(R)!$ orders of its flights; a cut of the order into $p$ blocks; and, for a block of $j$ flights, $j
+ 1$ cities, that is $n^{j+1}$ choices. The numbers of cities over the blocks of a cut add up to $F(R)
+ p$, whatever the cut. (c) A route has at most $n$ cities, so $F(R) \le r(n + 1)$, and each of the
three factors of (b) does not decrease with $F(R)$, for $n \ge 1$; without city $\mathcal L$ is empty,
as $p \ge 1$. (d) The minimal points of a list are obtained by adding its points one by one, each
addition adding at most one point; and the points are those of the configurations of $\mathcal L$
that have a timetable. Without plane the blocks of a valid configuration are empty, so it has no
flight and no route. $\square$

This is Corollary 3.3 of the working paper with its count made explicit. The working paper counts
the lists of routes up to their order, $\binom{\rho_n + r - 1}{r}$ of them, and does not count the
dealings of the flights into blocks; $\mathcal L$ takes the lists of routes in every order and the
blocks in the order of the planes, and gives a city to every way, used or not, so it is longer than
the family of the working paper and (c) bounds both. In Lean the statements for $p \ge 1$ are stated
for $p + 1$ planes, and (b) for every $p$ with `numSplits`. The sum of (b) is the function
`ThreadConfig.numConfigs`, computed without building the list. Grouping the lists of routes by the
numbers $k_1, \dots, k_r$ of their cities, (b) reads $\sum_{k \in \{1..n\}^r} \prod_i n!/(n-k_i)!
\cdot F!\binom{F + p - 1}{p - 1} n^{F + p}$ with $F = r + \sum_i k_i$; this grouping is not a Lean
theorem.

**Theorem 5.45 (the number of thread configurations on a flight graph).** Let $U$ be a flight graph
with $n$ central vertices, $\sigma$ the number of its return routes (Theorem 5.42), and $\omega$ the
largest number of simple paths of $U$ from a location to a location; let $r \ge 0$, $p \ge 1$ and
$\mathcal L_U$ the list of Theorem 5.42.

(a) A return route of $U$ through the cities $y_1, \dots, y_{m-1}$ is the simple path of $U$ from
$C_G$ with the landings $y_1, \dots, y_{m-1}, C_I$. So $\sigma$ is at most the number of simple paths
from $C_G$ to $C_I$, and $\sigma \le \omega$. Also $\sigma \le \rho_n + 1$, and $\omega \ge 1$.

(b) With $F = r(n + 1)$,
$$|\mathcal L_U| \;\le\; \sigma^{\,r}\; F!\,\binom{F + p - 1}{p - 1}\, \omega^{F + p} \;\le\;
\omega^{\,r}\; F!\,\binom{F + p - 1}{p - 1}\, \omega^{F + p}.$$

(c) The front $\mathcal F_{\mathcal L_U}$ of Theorem 5.42 has at most $|\mathcal L_U|$ points.

*Lean:* `GThreadConfig.maxWays`, `GThreadConfig.length_wayLists_le`,
`GThreadConfig.one_le_maxWays`, `GThreadConfig.length_wayChoices_le`,
`GThreadConfig.length_prodLists_wayChoices_le`, `GThreadConfig.routeLoc`,
`GThreadConfig.isWalk_route_iff`, `GThreadConfig.routeOK_iff_isWalk`,
`GThreadConfig.isWay_of_mem_routeLists`, `GThreadConfig.length_routeLists_le_wayLists`,
`GThreadConfig.length_routeLists_le_maxWays`, `GThreadConfig.length_routeLists_le`,
`GThreadConfig.length_flights_skelOf_le`, `GThreadConfig.length_enum_le`,
`GThreadConfig.length_enum_le_numRoutes`, `GThreadConfig.length_enum_le_maxWays`,
`length_gThreadFront_le` (Threads/Count.lean).

*Proof.* (a) The flights of the route are flights of $U$, one after the other from $C_G$, and they end
in $C_I$; the cities are distinct and are not hubs. Different routes are different paths and the list
of the routes has no repetition (`nodup_nodupLists`), so the routes are at most as many as the simple
paths from $C_G$ to $C_I$, which Theorem 5.42(a) lists. The routes are lists of distinct cities, of
which there are $\rho_n + 1$ with the empty one. A location is joined to itself by one simple path.
(b) As Theorem 5.44(b) and (c), with inequalities: a plane with a block of $j$ flights has at most
$\omega$ simple paths for each of its $j + 1$ ways, by induction along the block, so a cut of an order
of $F'$ flights has at most $\omega^{F' + p}$ choices of ways; $F' \le F$ since a route has at most $n$
cities, and $\omega \ge 1$. (c) As Theorem 5.44(d). $\square$

The numbers $\sigma$ and $\omega$ are computable (`GThreadConfig.routeLists`, `GThreadConfig.maxWays`)
and depend on the flights of $U$, not on their durations. The working paper `general-graphs.md`
bounds both by $\sigma_n = \rho_n + 1$ (its Corollary 4.3); Lean proves $\sigma \le \rho_n + 1$, and
not $\omega \le \rho_n + 1$, which stays on paper (the inner locations of a simple path between two
different locations are distinct and are among the $n$ others). No exact count of $\mathcal L_U$ is
proved: the number of simple paths depends on the ends. That every simple path from $C_G$ to $C_I$
is a listed route, the converse of (a), is not a Lean theorem; the bound does not need it.

**Example 5.46 (sizes of the lists).** (a) $\rho_2 = 4$, $\rho_3 = 15$, $\rho_4 = 64$. (b) For $(n,
p, r) = (2, 1, 1)$, $(2, 2, 1)$, $(2, 1, 2)$ and $(3, 1, 1)$ the list $\mathcal L$ has 224, 1,728,
433,152 and 38,070 configurations; for $(2, 1, 1)$ the bound of Theorem 5.44(c) is 384. (c) On the
path of Example 5.9, $\sigma = \omega = 1$, and for one route and one, two and three planes the bound
of Theorem 5.45(b) is 6, 24 and 60, the lengths of $\mathcal L_U$ (Example 5.43): the bound is
attained.

*Lean:* `ThreadCounts.numRoutes_two`, `ThreadCounts.numRoutes_three`, `ThreadCounts.numRoutes_four`,
`ThreadCounts.length_enum_211`, `ThreadCounts.length_enum_221`, `ThreadCounts.length_enum_212`,
`ThreadCounts.length_enum_311`, `ThreadCounts.bound_211`, `ThreadCounts.Path.maxWays_eq`,
`ThreadCounts.Path.length_routeLists`, `ThreadCounts.Path.bound_eq` (Examples/ThreadCounts.lean).

*Proof.* The kernel evaluates the sum of Theorem 5.44(b) and the bounds (`decide +kernel`); the lists
of (b) are not built. $\square$

*How long the lists are.* The table gives $|\mathcal L|$ for $n = 2, 3, 4$ cities, $p = 1, 2, 3$
planes and $r = 1, 2, 3$ routes. These numbers are **evaluations**, by the compiled code, of the
function `ThreadConfig.numConfigs`, which Theorem 5.44(b) proves equal to the length of the list
(`#eval ThreadConfig.numConfigs n p r`); only the four values of Example 5.46(b) are decided by the
kernel. For the eight cases $(2, p, 1)$, $(2, 1, 2)$, $(2, 2, 2)$ and $(3, p, 1)$ the list itself was
built by the compiled code and has the length of the table (`#eval (ThreadConfig.enum n p r).length`).

| $n$ | $r$ | $p = 1$ | $p = 2$ | $p = 3$ |
|---|---|---|---|---|
| 2 | 1 | 224 | 1,728 | 8,448 |
| 2 | 2 | 433,152 | 5,928,960 | 46,632,960 |
| 2 | 3 | 3,499,868,160 | 68,878,172,160 | 747,719,884,800 |
| 3 | 1 | 38,070 | 561,330 | 4,995,108 |
| 3 | 2 | 31,067,699,688 | 830,976,106,680 | 12,371,528,413,080 |
| 3 | 3 | $1.79 \times 10^{17}$ | $6.95 \times 10^{18}$ | $1.45 \times 10^{20}$ |
| 4 | 1 | 12,405,248 | 295,213,056 | 4,108,173,312 |
| 4 | 2 | $9.22 \times 10^{15}$ | $4.04 \times 10^{17}$ | $9.65 \times 10^{18}$ |
| 4 | 3 | $8.16 \times 10^{25}$ | $5.21 \times 10^{27}$ | $1.77 \times 10^{29}$ |

The exact values of the rounded entries are, for $(3, 3)$: 179,345,621,089,018,800;
6,949,320,004,109,765,520; 145,128,998,822,671,644,480; for $(4, 2)$: 9,217,665,521,811,456;
403,723,387,223,408,640; 9,652,490,762,736,107,520; for $(4, 3)$:
81,629,454,038,176,672,272,875,520; 5,207,900,427,174,814,153,325,936,640;
176,578,838,263,034,177,790,777,753,600. The bound of Theorem 5.44(c) is larger by a factor between
1.7 and 18.2 on this table (384 against 224 for $(2, 1, 1)$; $1.47 \times 10^{27}$ against $8.16 \times
10^{25}$ for $(4, 1, 3)$): it counts every route as if it had $n + 1$ flights. The list is redundant:
it has every order of the routes, every order of the planes, and a city for every way, of which only
the connections count. On the flight graphs of Example 5.43, by evaluation of the lists
(`#eval (GThreadConfig.enum U p r).length`), for $p = 1, 2, 3$: the path has 6, 24, 60 configurations
with one route and 720, 5,040, 20,160 with two, and the bound of Theorem 5.45(b) is attained in the
six cases; the graph with a flight between the hubs ($\sigma = \omega = 2$) has 16, 96, 384 and 592,
6,240, 38,784, against the bounds 32, 192, 768 and 3,072, 30,720, 184,320; the directed graph
($\sigma = 2$, $\omega = 3$) has 4, 12, 24 and 74, 390, 1,212, against 972, 11,664, 87,480 and about
$6.3 \times 10^{6}$, $1.3 \times 10^{8}$, $1.6 \times 10^{9}$.

## 6. Algorithm

The solver and the checkers work at *levels* $T \in \mathbb N$, bounds on the loads $\delta(X_k)$, with
tables computed for the levels $0, \dots, T_{\max}$.

**Lemma 6.1 (one-plane table).** Let $G[0][T] = 0$ and $G[m + 1][T] = \min_{i :\, d_i \le T} (c_i +
G[m][T - d_i])$ ($\infty$ over the empty set). Then $G[m][T]$ is the least cost of a multiset of $m$
cities with $\delta \le T$, and it is $\infty$ iff there is none. The memoised table, with rows $0,
\dots, m_{\max}$ and columns $0, \dots, T_{\max}$, agrees with it.

*Lean:* `oneplane`, `oneplane_le_cost`, `exists_cost_eq_oneplane`, `isLeast_oneplane`,
`oneplane_eq_top_iff`, `oneplaneTable`, `oneplaneTable_getD` (OnePlane.lean).

*Proof.* By induction on $m$. A multiset $Y$ of $m + 1$ cities with $\delta(Y) \le T$ contains some $i$,
with $d_i \le T$, and $Y - \{i\}$ has $m$ cities within $T - d_i$, so $c(Y) \ge c_i + G[m][T - d_i]$.
Adding $i$ to a cheapest $m$-multiset within $T - d_i$ attains the minimum. The memoised table
computes the same recursion row by row. $\square$

Lemma 6.1 holds for any durations $d$; with a weight $w$ in their place it gives $G_w$ (Notation,
§1.5).

**Lemma 6.2 (the function $E$).** Let $E(T)$ be the least cost of an admissible partition of $2t - p$
landings into $p$ groups with every $\delta(X_k) \le T$ ($\infty$ if there is none). $E$ is
non-increasing and attained when finite. With $1 \le p$, $E(T) = \infty$ for $T < d_{\min}\lceil
s/p\rceil$. A level $T$ at which $E$ drops ($E(T) = C$ and $E(T') > C$ for every $T' < T$) has $T \le
(2t - p)\,d_{\max}$.

*Lean:* `minCost`, `minCost_le`, `minCost_attained`, `minCost_antitone` (MinCost.lean);
`minCost_eq_top_of_lt`, `breakpoint_le` (Solver.lean).

*Proof.* A larger level allows more partitions, and there are finitely many partitions of $2t - p$
landings. Some group of every partition has at least $\lceil s/p\rceil$ landings, each of duration at
least $d_{\min}$, so its load is at least $d_{\min}\lceil s/p\rceil$. A partition attaining $E(T)$ has every load at most $(2t - p)\,d_{\max}$, so if $T$ were larger, $E((2t -
p)\,d_{\max}) \le C$. $\square$

**Proposition 6.3 (front = breakpoints of $E$).** Assume (S), (H) and $p \le t$. Then $(C, M) \in
\mathcal F$ iff $M = 2T$ for some $T$ with $E(T) = C$ and $E(T') > C$ for every $T' < T$.

*Lean:* `minimal_admissiblePoints_iff`, `minimal_achievable_iff_minCost_hub` (Solver.lean); corollary
under (AΔ): `minimal_achievable_iff_minCost_ATri` (Solver.lean).

*Proof.* By Theorem 4.5, $\mathcal F = \mathrm{Min}\,\mathcal P$. Let $(C, M) \in \mathrm{Min}\,
\mathcal P$, the point of an admissible $X$ with $T = \max_k \delta(X_k)$, so $M = 2T$ and $E(T) \le C$.
A partition attaining $E(T)$ has a point $\le (C, M)$, so $E(T) = C$; and $E(T') \le C$ for some $T' <
T$ would give a point $\le (C, 2T')$, below $(C, M)$. Conversely, let $E(T) = C < E(T')$ for all $T' <
T$, and let $X$ attain $E(T)$. Then $T' = \max_k \delta(X_k) \le T$ and $E(T') \le C$, so $T' = T$ and
$(C, 2T) \in \mathcal P$. A point $(C', 2T'') \in \mathcal P$ below it has $T'' \le T$ and $E(T'') \le C'
\le C$, so $T'' = T$ and $C' = C$. $\square$

**Proposition 6.4 (bracket).** Let $U_2(T) \in \mathbb N \cup \{+\infty\}$ be the value of the *pairs
program* at level $T$, a dynamic program over the partitions of $2t - p$ landings, with every load at
most $T$, whose link forest has trees of one or two planes: a single plane with an odd number of
landings, or two planes linked at a city $b$ in the image of $\mathrm{domRep}$ (Proposition 6.5), each
with one copy of $b$ and an odd number of free landings; the free landings come from the table of
Lemma 6.1. Every finite value of $U_2(T)$ is the cost of such a partition. At every level $T \le
T_{\max}$,
$L(T) \le E(T) \le U_2(T)$, where $L = L_d$ is the relaxation of Lemma 3.5 computed from the table of
Lemma 6.1, and where $L(T) = U_2(T)$, $E(T) = L(T)$.

*Lean:* `relaxedBoundAt`, `relaxRow_getD`, `relaxedBoundAt_le_totalCost` (Relaxation.lean);
`pairsBoundAt`, `pairRows_attained`, `relaxedBoundAt_le_minCost`, `minCost_le_pairsBoundAt`,
`minCost_eq_of_bracket` (PairBound.lean). That no such partition is cheaper than $U_2(T)$ is neither
used nor proved.

*Proof.* The groups of an admissible partition are non-empty (Lemma 2.4), so the partition is among the
groupings over which $L$ minimises: $L \le E$. Every finite value of $U_2$ is the cost of such a forest
with loads at most $T$, whose groups are admissible by Lemma 2.6: $E \le U_2$. $\square$

**Proposition 6.5 (dominance, symmetric).** For every map $\mathrm{rep}$ from cities to cities,
replacing every landing of an admissible partition by its image gives an admissible partition with the
same group sizes. The map $\mathrm{domRep}$, which scans the cities in index order from $i$ and moves to
a city that dominates $i$ whenever its $(d, c)$ is lexicographically smaller than the current one's, has
$d_{\mathrm{domRep}(i)} \le d_i$ and $c_{\mathrm{domRep}(i)} \le c_i$; replacing every landing by its
image under $\mathrm{domRep}$ does not raise the cost or the loads.

*Lean:* `Admissible.map` (Shrink.lean); `domRep`, `domRep_le`, and the replacement inside
`sigmaBoundAt_le_totalCost` (AdmissibleBound.lean) and `treeBoundAt_le_totalCost` (TreeBound.lean).

*Proof.* Let $\eta'_k$ be the set of cities $j$ such that an odd number of cities of $\eta_k$ are sent
to $j$. Such a $j$ is the image of a city of $\eta_k \subseteq \mathrm{supp}\,X_k$: (h1). $|\eta'_k|
\equiv |\eta_k|$: (h2). For every $j$, $\#\{k : j \in \eta'_k\} \equiv \sum_{i : \mathrm{rep}(i) = j}
\#\{k : i \in \eta_k\}$, which is even: (h3). The scan that defines $\mathrm{domRep}(i)$ starts at
$i$ and moves only to cities that dominate $i$. Costs and loads are sums over the landings. $\square$

**Proposition 6.6 (dominance, non-symmetric).** Let $\mathrm{rep}$ satisfy $d_{\mathrm{rep}(i)} \le
d_i$, $\bar d_{\mathrm{rep}(i)} \le \bar d_i$ and $c_{\mathrm{rep}(i)} \le c_i$ for every $i$
($\mathrm{domRep3}$, the first city in the order $(d, \bar d, c, \text{index})$ among those that dominate
$i$, is one). Replacing every city by its image maps a role configuration to one with the same number of
landings, no larger cost and no larger role loads, and a valid scheduled configuration to a valid one
with the same number of landings, no larger cost and no larger $M_{\rm tmpl}$.

*Lean:* `domRep3`, `domRep3_le`, `RoleConfig.map`, `RoleConfig.size_map`, `RoleConfig.totalCost_map_le`,
`RoleConfig.roleLoad_map_le` (LagrangianBound.lean); `Sched.map`, `Sched.Valid.map`, `Sched.size_map`,
`Sched.cost_map_le`, `Sched.tmpl_map_le` (SchedMap.lean).

*Proof.* The image of the balance is a balance, oddness is kept, and a matched drop-off and pick-up at
one city are sent to one city, with the matching unchanged. Costs, role loads, $\mathrm{Pre}$,
$\mathrm{Suf}$ and the link terms are sums of $d$, $\bar d$ and $c$ over the cities, termwise no larger.
$\square$

**Theorem 6.7 (link-forest DP).** Fix $1 \le p$ and a level $T \le T_{\max}$. The *link labels* are the
cities in the image of $\mathrm{domRep}$. The tables, for $\tau \in [0, T]$ and odd $r \ge 1$, are:

* $\mathrm{Ch}_q[\tau][j]$: the least cost of a multiset of *child items*, each a link label $b$, with
  one copy of $b$ in the parent's group, and a subtree hanging from it; the labels' durations sum to
  $\tau$, the subtrees have $q$ planes, and $j$ counts one landing per item plus the subtrees'
  landings. $\mathrm{Ch}_0[0][0] = 0$ and the other entries of $\mathrm{Ch}_0$ are $\infty$; for $q \ge
  1$, $\mathrm{Ch}_q[\tau][j] = \min_{b,\ 1 \le q' \le q,\ j'} \big(\mathrm{Ch}_{q-q'}[\tau - d_b][j - 1
  - j'] + c_b + \mathrm{Sub}_b[q'][j']\big)$;
* $\mathrm{Sub}_b[q][j]$: the least cost of a subtree with $q$ planes and $j$ landings whose root holds
  one copy of $b$ for its parent link, $\mathrm{Sub}_b[q][j] = \min_{\tau,\ j' + 1 + r = j}\big(c_b +
  \mathrm{Ch}_{q-1}[\tau][j'] + G[r][T - d_b - \tau]\big)$;
* $\mathrm{Root}[q][j] = \min_{\tau,\ j' + r = j}\big(\mathrm{Ch}_{q-1}[\tau][j'] + G[r][T - \tau]\big)$,
  the least cost of a tree with $q$ planes and $j$ landings;
* $\mathrm{For}[0][0] = 0$ and $\mathrm{For}[P][J] = \min_{1 \le q \le P,\ j}\big(\mathrm{For}[P -
  q][J - j] + \mathrm{Root}[q][j]\big)$, the least cost of a forest with $P$ planes and $J$ landings.

Then $\mathrm{For}[p][s] = E(T)$.

*Lean:* `TreeData`, `TreeData.chEntry`, `TreeData.subEntry`, `TreeData.rootEntry`, `TreeData.forEntry`,
`TreeData.value`, `repList`, `treeBoundAt`, `treeBoundAt_le_totalCost` (TreeBound.lean);
`TreeData.attained_ch_sub`, `TreeData.attained_root`, `TreeData.attained_for`, `treeBoundAt_eq_minCost`
(TreeExact.lean).

*Proof.* ($\ge$) By induction on the number of planes, every finite entry is the cost of child items, a
subtree, a tree or a forest with these parameters, whose groups have loads at most $T$ and whose free
landings are cheapest multisets of Lemma 6.1. The forest behind $\mathrm{For}[p][s]$ satisfies (F2) and
has $p$ planes and $s$ landings, so its groups form an admissible partition by Lemma 2.6, and
$\mathrm{For}[p][s] \ge E(T)$.

($\le$) Take $X$ attaining $E(T)$. By Proposition 6.5 its image under $\mathrm{domRep}$ is admissible,
with the same sizes, no larger cost and no larger loads. Take a link forest of the image (Lemma 2.6); its
labels are link labels. By induction on the subtrees: the child items of a plane $u$ cost at least
$\mathrm{Ch}_{q}[\tau_u][j']$, with $\tau_u$ the duration of its child labels (remove one item and bound
its subtree by $\mathrm{Sub}_b$); the free landings of $u$, an odd number $r_u$, have duration at most
$T - \tau_u$, less $d_b$ for a hanging root, so they cost at least the matching entry of $G$. So the
forest costs at least $\mathrm{For}[p][s]$. $\square$

**Theorem 6.8 (σ-DP).** Let $1 \le p \le t$, $w = \min(p - 1,\ t - p)$ and $T \le T_{\max}$. Process the
planes in order, with states $(k, j, \sigma)$: $k$ planes processed, $j$ landings used, $\sigma$ a set of
at most $w$ cities in the image of $\mathrm{domRep}$. A plane option $(m, H)$, with $H$ such a set,
$|H| + 1 \le m$, $|H| \equiv m + 1 \pmod 2$ and $\delta(H) \le T$, costs $c(H) + G[m - |H|][T -
\delta(H)]$; it adds $m$ to $j$ and replaces $\sigma$ by $\sigma \triangle H$, which must have at most $w$
cities. The least cost of a path from $(0, 0, \emptyset)$ to $(p, s, \emptyset)$ is $E(T)$.

*Lean:* `groupOption`, `groupOption_le_cost`, `sigmaDP`, `sigmaDP_le`, `sigmaBoundAt`,
`sigmaBoundAt_le_totalCost` (AdmissibleBound.lean); `sigmaDP_attained`, `groupOption_attained`,
`isParityWitness_of_list`, `sigmaBoundAt_eq_minCost` (Solver.lean).

*Proof.* ($\ge$) Along a path, let plane $k$ take its set $H_k$ and a cheapest multiset of $m_k - |H_k|$
cities within $T - \delta(H_k)$. Its group $X_k$ contains $H_k$ and $|H_k| \equiv |X_k| + 1$; the path
ends at $\sigma = H_1 \triangle \dots \triangle H_p = \emptyset$, so every city lies in an even number of
the $H_k$. So the sets $H_k$ form a parity matrix, and the path's cost is that of an admissible partition
with loads at most $T$.

($\le$) Take $X$ attaining $E(T)$ and its image under $\mathrm{domRep}$, admissible with $|X| = s$ and
no larger cost or loads (Proposition 6.5). By Lemma 2.7 it has a parity matrix $\eta$ touching at most
$w$ cities, all in the image of $\mathrm{domRep}$. Every prefix $\eta_1 \triangle \dots \triangle \eta_k$
lies in $Z(\eta)$, and so does every $\eta_k$, so all have at most $w$ cities. By Lemma 2.4, $|\eta_k| +
1 \le |X_k|$, and $X_k - \eta_k$ costs at least $G[|X_k| - |\eta_k|][T - \delta(\eta_k)]$. So the options
$(|X_k|, \eta_k)$ form a path of cost at most $c(X)$. $\square$

**Theorem 6.9 (verified solver, H2).** Assume (S), (H) and $1 \le p \le t$. The list
`solveFront d c t p` is the Pareto front of the feasible plans. The solver lists, by increasing
makespan, the points $(E(T), 2T)$ at which $E$ drops, found by splitting intervals of the levels
$d_{\min}\lceil s/p\rceil, \dots, (2t - p)\,d_{\max}$; at each level it evaluates $E(T)$ as $L(T)$ where
$L(T) = U_2(T)$, and otherwise by the link-forest DP or the σ-DP, whichever its cost estimate prefers.

*Lean:* `solveFront`, `solveFront_eq`, `mem_solveFront_iff`, `solveFront_isParetoFront_hub`, `useTreeDP`
(Solver.lean, TreeBound.lean); `scanFront`, `mem_scanFront`, `scanFront_pairwise`, `splitFront_eq`,
`breakpoints_eq_scanFront` (Breakpoints.lean). Corollaries: `solveFront_isParetoFront` under (A1) and
`solveFront_isParetoFront_ATri` under (AΔ) (Solver.lean).

*Proof.* At every level the value the solver uses is $E(T)$, by Proposition 6.4 and Theorems 6.7 and
6.8. $E$ is non-increasing (Lemma 6.2), so if it takes the same value at the ends of an interval it is
constant on it, and splitting intervals finds the same points as scanning every level from 0 to $(2t -
p)\,d_{\max}$; by Lemma 6.2 no point is lost below $d_{\min}\lceil s/p\rceil$ or above $(2t - p)\,
d_{\max}$. The scan keeps $(E(T), 2T)$ whenever $E(T)$ is below every earlier value, so its points are
those of Proposition 6.3, the points of $\mathrm{Min}\,\mathcal P = \mathcal F$ (Theorem 4.5), and they
increase in makespan and decrease in cost, so they are pairwise incomparable. Every listed point is
achieved (Theorems 4.5 and 4.1). A feasible plan of cost $C$ and makespan $M$ gives, by Theorem 4.4, an
admissible partition with loads at most $T = \lfloor M/2 \rfloor$, so $E(T) \le C$. Let $T_1 \le T$ be
the least level with $E(T_1) \le E(T)$; then $E(T_1) = E(T)$ and $E$ drops at $T_1$, so $(E(T), 2T_1)$
is listed, and it weakly dominates $(C, M)$. $\square$

`lake exe zeno-front` runs this solver. The C++ solver `zeno` is not verified; its fronts are checked
through certificates (§8).

**Proposition 6.10 (the function $E_{\rm odd}$).** Let $E_{\rm odd}(T)$ be the least cost of an
odd partition of $2t - p$ landings into $p$ groups with every $w(X_k) \le T$ ($\infty$ if there is
none), and $G_w$ the one-plane table of Lemma 6.1 for the weight $w$. Let $\mathrm{Odd}_0(u) = 0$ if
$u = 0$ and $\infty$ otherwise, and $\mathrm{Odd}_{j+1}(u) = \min_r \big(G_w[r][T] + \mathrm{Odd}_j(u
- r)\big)$ over the odd $r \le u$ ($\infty$ over none).

(a) $\mathrm{Odd}_p(2t - p) = E_{\rm odd}(T)$, and the memoised rows over the table of Lemma 6.1 with
columns $0, \dots, T_{\max}$ agree with it at every level $T \le T_{\max}$.

(b) $E_{\rm odd}$ is non-increasing and attained when finite; a level $T$ at which it drops has $T \le
(2t - p) \max_x w_x$.

(c) $(C, M) \in \mathrm{Min}\,\mathcal O$ iff $E_{\rm odd}(M) = C$ and $E_{\rm odd}(T') > C$ for every
$T' < M$. Hence, under (H) or (A1-NS) with $p \le t$, $(C, M) \in \mathcal F_{\rm nh}$ iff $E_{\rm
odd}(M) = C$ and $E_{\rm odd}(T') > C$ for every $T' < M$. The levels are makespans: there is no factor
2.

*Lean:* `oddCost`, `oddCost_congr`, `oddCost_le`, `oddCost_attained`, `oddCost_eq_minCostOdd`,
`minCostOdd`, `minCostOdd_le`, `minCostOdd_attained`, `minCostOdd_antitone`, `minCostOdd_le_coe_iff`,
`oddNextRow`, `oddRow`, `oddRow_getD`, `oddBoundAt`, `oddBoundAt_eq_minCostOdd`, `breakpoint_le_odd`,
`minimal_oddPoints_iff`, `minimal_achievableNH_iff_minCostOdd_hub`,
`minimal_achievableNH_iff_minCostOdd_A1NS` (NoHandover.lean).

*Proof.* (a) The groups of an odd partition are independent: the parity matrix is empty. A group of
$r$ landings with weight at most $T$ costs at least $G_w[r][T]$ (Lemma 6.1), and the sizes of the groups
are odd and sum to $2t - p$, so the partition costs at least $\mathrm{Odd}_p(2t - p)$. Conversely, a
finite value of the DP is a sum of entries $G_w[r_k][T]$ over odd $r_k$ summing to $2t - p$, each
attained by a multiset of $r_k$ cities of weight at most $T$ (Lemma 6.1): an odd partition. The rows
compute the same recursion. (b) As in Lemma 6.2, with $w$ in place of $d$. (c) As in Proposition 6.3,
with the level $M$ in place of $2T$; then Theorem 5.17(b). $\square$

**Theorem 6.11 (verified solver without hand-over).** For all durations, `solveFrontNH (d + d̄) c t p`
is the Pareto front of $\mathcal O$. If $p \le t$, and (H) or (A1-NS), it is the Pareto front of the
feasible plans without hand-over and of the plans of the variant without hand-over; if (H) holds and $p =
1 \le t$, it is the Pareto front of all the feasible plans. The solver lists, by increasing makespan,
the points $(E_{\rm odd}(T), T)$ at which $E_{\rm odd}$ drops, found by splitting intervals of the levels
$0, \dots, (2t - p) \max_x w_x$; at each level it evaluates $E_{\rm odd}$ by the DP of Proposition 6.10
on the one-plane table for $w$, computed once.

*Lean:* `solveFrontNH`, `solveFrontNH_eq`, `mem_solveFrontNH_iff`, `solveFrontNH_isParetoFront_odd`,
`solveFrontNH_isParetoFront_hub`, `solveFrontNH_isParetoFront_anywhere_hub`,
`solveFrontNH_isParetoFront_A1NS`, `solveFrontNH_isParetoFront_anywhere_A1NS`,
`solveFrontNH_isParetoFront_one_hub` (NoHandover.lean); `breakpoints_eq_scanFront`, `mem_scanFront`,
`scanFront_pairwise` (Breakpoints.lean).

*Proof.* As in Theorem 6.9: splitting intervals finds the breakpoints of $E_{\rm odd}$, by (a) and (b) of
Proposition 6.10, which are the points of $\mathrm{Min}\,\mathcal O$ by (c); they increase in makespan
and decrease in cost. A point of $\mathcal O$ with weights at most $T$ is dominated by the breakpoint at
the least level $T_1 \le T$ with $E_{\rm odd}(T_1) \le E_{\rm odd}(T)$. A Pareto front of $\mathcal O$ is
one of $\mathcal A_{\rm nh}$ and of $\mathcal A'_{\rm nh}$, since $\mathcal O$ is included in both and
dominates both (Theorems 5.16 and 5.17). With one plane, $\mathcal A = \mathcal A_{\rm nh}$. $\square$

`lake exe zeno-front --no-handover` runs this solver, and `zeno front --no-handover` computes the same
front in C++. Under (S) and (H) with $1 \le p \le t$, Theorems 6.9 and 6.11 list $\mathcal F$ and
$\mathcal F_{\rm nh}$ exactly (Lemma 1.7(b)), so comparing the two lists decides whether the front
needs a hand-over.

## 7. Complexity

$M(X)$ is the least $2\max_k \delta(X_k)$ over the admissible partitions of $X$ into $p$ groups, as in
Theorem 4.5.

**Theorem 7.1 (3-Partition reduction).** Let $a_1, \dots, a_{3m}$ and $B$ be natural numbers with
$\sum_i a_i = mB$ and $B/4 < a_i < B/2$ for every $i$. In the symmetric instance with one city of
duration $a_i$ for each $i$, $p = m$ planes and $t = 2m$ passengers (so $s = 3m$), the multiset $X$ that
lands once at every city has $M(X) \le 2B$ iff the $a_i$ split into $m$ triples of sum $B$.

*Lean:* `threePartition_iff`, `admissible_iff_odd_of_disjoint` (Complexity.lean); `minMakespan`
(Achievability.lean).

*Proof.* Every city lies in one group, so by Lemma 2.3 a partition of $X$ is admissible iff all its groups
are odd. A split into triples of sum $B$ is a partition into odd groups of load $B$, so $M(X) \le 2B$.
Conversely, $X$ has an admissible partition (any $m$ groups of three cities), so $M(X) \le 2B$ is
attained by an admissible partition with every load at most $B$. The loads
sum to $mB$, so each is $B$. A group of one or two cities has load below $B$, as $a_i < B/2$, and a
group of four or more has load above $B$, as $a_i > B/4$. So every group is a triple of sum $B$.
$\square$

**Proposition 7.2 (Partition reduction, $p = 2$).** Let $a_1, \dots, a_m$ be natural numbers with sum
$2B$, $r \ge m$ odd and $K = B + 1$. In the symmetric instance with $2r$ cities, of durations $a_i + K$
for $i \le m$ and $K$ for the other $2r - m$, $p = 2$ and $t = r + 1$ (so $s = 2r$), the multiset $X$
that lands once at every city has $M(X) \le 2(B + rK)$ iff some sub-multiset of the $a_i$ sums to $B$.
All durations are positive.

*Lean:* `partitionDur`, `partitionDur_pos`, `partition_iff` (Complexity.lean).

*Proof.* By Lemma 2.3, a partition of $X$ is admissible iff both groups are odd. The loads sum to $2B +
2rK$. If the $a_i$ with $i \in S$ sum to $B$, put the cities of $S$ and $r - |S|$ cities of duration $K$
in one group and the other $r$ cities in the other ($|S| \le m \le r$, and there are $2r - m \ge r - |S|$
cities of duration $K$): two odd groups of load $B + rK$. Conversely, an admissible partition with both
loads at most $B + rK$ has both loads equal to $B + rK$. A group of $r + 1$ cities or more has load at
least $(r + 1)K > B + rK$, so both groups have $r$ cities, and the $a_i$ of the first sum to $B$.
$\square$

**Theorem 7.3 (step count).** In the cost model below:

(a) at every level $T$, the link-forest DP of Theorem 6.7 with a step counter returns the value of the
DP, which is $E(T)$ when $1 \le p$, $T \le T_{\max}$ and the table is that of Lemma 6.1, in at most
$P(n, t, p, T) = 30\,(n + 1)^2(p + 1)^2(t + 1)^2(T + 1)$ steps, whatever table it reads;

(b) with $1 \le p \le t$, building the one-plane table once for the levels $0, \dots, T_{\rm top} = (2t -
p)\,d_{\max}$ and running the counted DP at each of them returns `solveFront d c t p`, the list of
Theorem 6.9, in at most $(T_{\rm top} + 1)\,P(n, t, p, T_{\rm top})$ steps, the table included.

A step is one iteration of a minimum loop, one cell of a table, one element scanned by a membership
test, or one level of the scan; computing the $n$ link labels costs $n^2$ steps, and testing them $n^2$
more; constant-time work outside loops is free.

*Lean:* `treeBoundSteps`, `treeBoundSteps_value`, `treeBoundSteps_eq_minCost`,
`treeBoundSteps_le_levelBound`, `treeBoundSteps_le`, `stepBound`, `scanSteps`, `scanSteps_fst`,
`scanSteps_le` (Complexity.lean).

*Proof.* The counted functions are those of Lemma 6.1 and Theorem 6.7 line for line, with every loop
counting its iterations; each returns its value and its number of steps, and the value equals the
uncounted one, by induction on the tables. With $R \le n$ labels, $S$ landings, $P$ planes and level $T$,
one level, the link labels included, takes at most $7\,(P + 1)^2(n + 1)^2(T + 1)(S + 2)^2$ steps, by
counting the cells of $\mathrm{Ch}$, $\mathrm{Sub}$, $\mathrm{Root}$ and $\mathrm{For}$ and the iterations
of their minima; with $S = 2t - p$ this is at most $P(n, t, p, T)$, which gives (a). For (b), the scan returns the breakpoints of $E$ on the levels $0, \dots, T_{\rm top}$, which is
`solveFront d c t p` (proof of Theorem 6.9). The one-plane table takes at most $(s + 1)(T_{\rm top} +
1)(n + 1)$ steps; each level takes at most the per-level bound at $T_{\rm top}$, which grows with $T$,
plus one step; and the sum is at most $(T_{\rm top} + 1)\,P(n, t, p, T_{\rm top})$. $\square$

*Remark (hardness, from the literature).* 3-Partition is strongly NP-complete and Partition is
NP-complete (Garey & Johnson, *Computers and Intractability*, 1979). The instance of Theorem 7.1 has the
numbers $a_i$, $B$ and $m$ of the 3-Partition instance, and both instances are written down in polynomial
time; granted these cited results, deciding $M(X) \le 2T$ is therefore strongly NP-hard when $p$ is part
of the input, by Theorem 7.1, and stays NP-hard for $p = 2$, by Proposition 7.2. By Theorem 7.3, by contrast,
$E(T)$ and the front take a number of steps polynomial in $n$, $t$, $p$ and the largest level $(2t -
p)\,d_{\max}$: pseudo-polynomial in the durations. In particular, unless P = NP, no polynomial algorithm,
such as a greedy, computes $M(X)$ for every multiset $X$. The hardness results are cited, not
formalised.

## 8. Certificates

`zeno --certificate FILE` writes, next to a front, a certificate that a checker verifies without
trusting the solver. The format is `doc/certificate-format.md`. Two checkers read it: `zeno check` (C++,
the reference reader) and the Lean checker `lake exe zeno-check`, whose soundness is proved below. A
certificate lists the assumptions it is claimed under; both checkers reject one that lists an
assumption other than `S`, `A1`, `A1|AD`, `A1-NS`, `T+AL`, `T` and `H` (in Lean in the parser,
`Parse.knownAssumptions`, outside the verified `check`). A central table is not part of a certificate, so
no checker tests it: the soundness theorems quantify over the tables.

**Theorem 8.1 (obligations imply the front).** Let $\mathcal S \subseteq \mathbb N^2$ and $(C_1, M_1),
\dots, (C_r, M_r)$, $r \ge 1$, with $M_1 < \dots < M_r$ and $C_1 > \dots > C_r$. If (1) every listed point
is in $\mathcal S$, (2) every point of $\mathcal S$ has makespan at least $M_1$, (3) for $i < r$ every
point of $\mathcal S$ with makespan below $M_{i+1}$ has cost at least $C_i$, and (4) every point of
$\mathcal S$ has cost at least $C_r$, then the list is the Pareto front of $\mathcal S$.

*Lean:* `isParetoFront_of_obligations`, `exists_le_of_chain` (Checker.lean).

*Proof.* Let $y \in \mathcal S$. By (2), $M_1 \le y_2$. Along the list, if $y_2 < M_{i+1}$ for the first
$i$ such that this holds, then $(C_i, M_i) \le y$ by (3) and since $M_i \le y_2$; if no such $i$ exists,
$(C_r, M_r) \le y$ by (4). The listed points lie in $\mathcal S$ by (1), and the strict monotonicity
makes them pairwise incomparable. $\square$

*Format v1* (symmetric instances). The header gives $n, t, p$, $d$, $\bar d$ and $c$; the checker requires
$1 \le n$, $1 \le p \le t$, $d = \bar d$ and the assumption `S`. The points are strictly increasing in
makespan and strictly decreasing in cost, each with a plan, and each gap $i < r$ names a kind. The checker
verifies:

1. each plan by simulation: every leg a hub flight of the right duration (no central legs), every
   plane's legs a route from $C_I$ at time 0 ending in $C_G$, every passenger followed from $C_I$ along
   the earliest legs that carry it, using all of them and ending in $C_G$; and its cost and makespan;
2. $M_1 = 2d_{\min}\lceil s/p\rceil$;
3. for each gap $i$, a bound at least $C_i$ at the level $T^\star_i = \lfloor\lfloor(M_{i+1} -
   1)/2\rfloor/g\rfloor$ of the instance with durations divided by their gcd $g$: for `relaxed`, the
   relaxation $L(T^\star_i)$; for `forest`, $E(T^\star_i)$ by the link-forest DP or the σ-DP, whichever
   its estimate prefers, only if the assumption `A1` is listed (`zeno check` also accepts `A1|AD`);
4. $C_r = s\,c_{\min}$.

**Theorem 8.2 (v1 checker, H3).** If `Cert.check` accepts a certificate of format v1, its points are the
Pareto front of the feasible plans of its instance for every central table satisfying (H), and for every
central table if all its gaps are `relaxed`. The same holds for the plans with times in any ordered ring
with a floor function, such as $\mathbb Q$ or $\mathbb R$ (Lemma 1.3), and, for every table satisfying
(H), for the plans whose planes end anywhere.

*Lean:* `Cert`, `Cert.check`, `Cert.gapLevel`, `Cert.gapBound_le`, `Cert.forestGapBound_le_hub`,
`Cert.check_sound_hub`, `Cert.check_sound_relaxed` (Checker.lean); `planOK`, `planOK_feasible`
(Simulate.lean); `load_eq_scale_mul` (Relaxation.lean); `forestBoundAt`, `forestBoundAt_le_totalCost`
(TreeBound.lean); `Cert.check_sound_rat_hub` (RationalPlans.lean); `Cert.exists_le_of_admissible`,
`Cert.check_sound_anywhere_hub` (Bridge.lean). Corollaries: `Cert.check_sound`, `Cert.check_sound_A1` under (A1) and
`Cert.check_sound_ATri` under (AΔ) (Checker.lean).

*Proof.* A plan that the simulation accepts is feasible for every central table: it flies hub flights
only, and following each passenger along the earliest legs exhibits the route of item 3 of Definition
1.2. This is obligation (1) of Theorem 8.1 for $\mathcal S = \mathcal A$. Obligations (2) and (4) are
Proposition 3.6. For (3), let a feasible plan have makespan $M < M_{i+1}$. For a `relaxed` gap, Lemma 3.5
(under (S)) gives groups with $2\delta(Y_k) \le M$; for a `forest` gap under (H), Theorem 4.4 gives an
admissible partition with $2\delta(X_k) \le M$. Durations are multiples of $g$, so the loads in units of
$g$ are at most $\lfloor\lfloor (M_{i+1} - 1)/2\rfloor / g\rfloor = T^\star_i$, and the bound at that level
(Lemma 3.5, Proposition 6.4, Theorems 6.7 and 6.8) is at most the plan's cost. Theorem 8.1 concludes;
the Lean proof runs its argument along the gaps (`exists_le_of_gapsOK`). For times in $\mathbb K$:
rounding down maps a plan to an integer plan of the same cost and no larger makespan, and integer plans
are plans with times in $\mathbb K$ (Lemma 1.3). For planes ending anywhere: a feasible plan is a plan
of the variant, and every plan of the variant gives an admissible partition of $s$ landings with cost at
most its cost and loads $2\delta(X_k)$ at most its makespan (proof of Theorem 4.5). The obligations bound
such a partition directly: some group has at least $\lceil s/p\rceil$ landings, its $s$ landings cost at
least $s\,c_{\min}$, and the gap bounds are lower bounds on admissible partitions. So a listed point
weakly dominates the plan's point. $\square$

*Format v2* (non-symmetric instances). The header is `zeno-certificate 2`, and $\bar d$ may differ from
$d$; `S` may be listed only if $d = \bar d$, and `T+AL` only if the durations are aligned (Definition
1.8). Levels are full loads in units of the gcd $g$ of the weights:
a plan of makespan below $M$ fits in level $\lfloor (M - 1)/g\rfloor$. A line `fastest <kind>` names the
bound that rules out plans faster than $M_1$: the checker accepts $M_1 = 0$ (whatever the kind), the
closed form of v1 (`closed`, symmetric instances only), a bound of kind `relaxed`, `roles`, `balanced`
or `search` that is $\infty$ at the level of $M_1$, for `work`, $M_1 = W = \lceil s \min_i (d_i +
\bar d_i)/p\rceil$, or, for `price`, an infeasibility proof of Proposition 3.8(c) at the level $M_1 -
1$. Obligations 1 and 4 are those of v1. The kinds:

* `relaxed`: the relaxation $L_e$ with the weight $2e_i = 2\min(d_i, \bar d_i)$ per landing (Lemma 3.5),
  under no assumption;
* `roles`, `lagrangian` $\mu_1 \dots \mu_n$, `balanced` and `search`, only if the certificate lists
  `A1-NS` or `T+AL`: under (A1-NS) (Theorem 8.7), or under (T) for aligned durations (Theorem 8.8).
  They are computed on the representatives of $\mathrm{domRep3}$ (Proposition
  6.6), with durations divided by the gcd of their $d$ and $\bar d$; a city that is not a representative
  is given a weight above every budget;
* `work`, for the fastest point only, if the certificate lists `T` or `T+AL`: the work bound $W$ of
  Proposition 3.7(b), which holds under (T), the hub triangles that both tokens state (Theorem 8.9).
  `T` is (T) without alignment, so no checker tests anything for it, and it gives no bound to the four
  kinds above;
* `price` $M$ $q$ and prices on flights, for gaps and for the fastest point, if the certificate lists
  `T` or `T+AL`: the price bound of Proposition 3.8 at the level $M$, which must be $M_{i+1} - 1$ for a
  gap and $M_1 - 1$ for the fastest point, computed and checked on the least central table that (T)
  allows (Theorem 8.10);
* `odd`, for gaps and for the fastest point, if the certificate has one plane and lists `H`: the least
  cost of a multiset of $2t - 1$ landings of weight $d + \bar d$ within the level (Corollary 5.18). It is
  the bound of the one-plane certificates, which a separate function, `Cert2.checkOdd`, verifies
  (Theorem 8.11); `Cert2.check` gives it no bound;
* `forest` is read, but the Lean v2 checker gives it no bound, so it never accepts a `forest` gap.

**Proposition 8.3 (`roles` bound).** At level $T$, the `roles` bound is the larger of (A) the plane-by-plane
relaxation in which a plane's $m$ landings contain an odd number of crossings, of weight $d + \bar d$,
the others weighing $2\min(d, \bar d)$, all within $T$, combined over the planes as in Lemma 3.5, and (B)
$G_{d + \bar d}[s][pT]$, the least cost of $s$ landings of weight $d + \bar d$ within $pT$. It is at most
the cost of every role configuration with $s$ landings and every $\lambda_k \le T$.

*Lean:* `fillW`, `lowW`, `roleM`, `roleM_le`, `rolesBoundAt`, `sum_roleLoad_eq_load_fill`,
`rolesBoundAt_le_totalCost` (RoleBound.lean); `Cert2.exists_repConfig`, `Cert2.rolesWith_le`
(CheckerV2.lean).

*Proof.* (A) In plane $k$'s group, the $|\mathrm{Cr}_k|$ crossings, an odd number, weigh $d + \bar d$
each in $\lambda_k$, and a drop-off or a pick-up weighs $2d$ or $2\bar d$, at least $2\min(d, \bar d)$. So
the group is one of the multisets over which the per-plane table minimises, and the planes combine as in
Lemma 3.5. (B) By the balance, $2\delta(\sum_k \mathrm{Dr}_k) + 2\bar\delta(\sum_k \mathrm{Pk}_k) =
(\delta + \bar\delta)(\sum_k \mathrm{Dr}_k + \sum_k \mathrm{Pk}_k)$, so $\sum_k \lambda_k = (\delta +
\bar\delta)(X) \le pT$, and $c(X) \ge G_{d + \bar d}[s][pT]$. $\square$

**Proposition 8.4 (`lagrangian` bound).** For every integer vector $\mu$, the Lagrangian value at level
$T$ (the plane-by-plane relaxation in which a drop-off at $i$ costs $c_i + \mu_i$, a pick-up $c_i -
\mu_i$, a crossing $c_i$, and every plane has an odd number of crossings and weighs at most $T$, combined
over the planes by a program over group sizes, for a given number $\ell$ of landings) is at most the cost
of every role configuration with $\ell$ landings, all in the allowed cities, whose planes weigh at most $T$, a crossing at $i$ weighing
$\mathrm{fill}_i$, a drop-off $\mathrm{drop}_i$ and a pick-up $\mathrm{pick}_i$ ($d_i + \bar d_i$, $2d_i$
and $2\bar d_i$ in the checker).

*Lean:* `LagData`, `LagData.lagM_le`, `LagData.value_le_totalCost` (LagrangianBound.lean);
`Cert2.lagWith_le` (CheckerV2.lean).

*Proof.* By the balance, $\sum_k \mu(\mathrm{Dr}_k) = \sum_k \mu(\mathrm{Pk}_k)$, so the cost of the
configuration is $\sum_k \big(c(\mathrm{Cr}_k) + \sum_{i \in \mathrm{Dr}_k}(c_i + \mu_i) + \sum_{i \in
\mathrm{Pk}_k}(c_i - \mu_i)\big)$. Each plane's term is at least the per-plane minimum for its number of
landings, and the planes combine as in Lemma 3.5. $\square$

**Proposition 8.5 (`balanced` bound).** At level $T$, the imbalance-vector program (planes in order;
state: the landings used and the imbalance vector $\sum (\mathrm{Dr} - \mathrm{Pk})$ of the planes so
far, of $\ell^1$-norm at most $t - p$; a plane's option is its imbalance and an odd number of crossings,
a drop-off and a pick-up at one city of one plane counting as two crossings there) has value at most the
cost of every role configuration with $s$ landings and every $\lambda_k \le T$, for the weights and the
crossing table that the checker builds.

*Lean:* `BalData`, `RoleConfig.planeOpts`, `BalData.layers_dominate`, `RoleConfig.norm_prefix_le`,
`BalData.value_le_totalCost` (BalancedBound.lean); `Cert2.balWith_le` (CheckerV2.lean).

*Proof.* A drop-off and a pick-up at $x$ on one plane weigh $2d_x + 2\bar d_x$ and cost $2c_x$, as two
crossings at $x$, so a plane's roles are an option of the program with no larger cost; the crossings
stay odd. Let $N$ be the number of remaining links; $2N + p \le s$, so $N \le t - p$. For a prefix of
planes and a city $i$, the imbalance is $D^{\le}(i) - P^{\le}(i) = P^{>}(i) - D^{>}(i)$ by the balance,
so its absolute value is at most the drop-offs at $i$ of the prefix or of the other planes, and the norm
of the prefix's imbalance is at most $N$. So every prefix of the configuration is a state of the
program, and by induction over the planes each layer holds it at a cost no larger than the prefix's.
$\square$

**Proposition 8.6 (`search` bound).** If the exhaustive search over the scheduled configurations of cost
below $C$ (every ordered list of drop-offs, ordered list of pick-ups and multiset of crossings per plane,
with an odd number of crossings and a role load at most $T$, and every matching of the pick-ups to
drop-offs of the same city, self links included) reports the gap closed at level $T$, then every valid
scheduled configuration with $s$ landings and cost below $C$ has $M_{\rm tmpl} > T$.

*Lean:* `SearchData`, `SearchData.opts`, `SearchData.tuples`, `SearchData.assignments`,
`SearchData.closed`, `SearchData.closed_sound` (SearchGap.lean); `Sched.mul_tmpl_map_le` (SchedMap.lean);
`Cert2.searchWith_le` (CheckerV2.lean).

*Proof.* Let $S$ be valid with $s$ landings, cost below $C$ and $M_{\rm tmpl}(S) \le T$. Then every role
load is at most $T$, so every plane of $S$ is one of the enumerated options, the tuple of these options
has $s$ landings and as many drop-offs as pick-ups, and the matching of $S$ is one of the enumerated
assignments. The closed form of that tuple and assignment is $M_{\rm tmpl}(S) \le T$, so the search would
not report the gap closed. $\square$

**Theorem 8.7 (v2 checker, H3).** If `Cert2.check` accepts a certificate of format v2 that does not list
`T+AL`, its points are the Pareto front of the feasible plans of its instance, for every central table
that satisfies (A1-NS) if the certificate lists `A1-NS` and (T) if it lists `T`, and for every central
table if it lists neither.

*Lean:* `Cert2`, `Cert2.check`, `Cert2.fastestOK`, `Cert2.relaxedWith_le`, `Cert2.exists_repConfig`,
`Cert2.rolesWith_le`, `Cert2.lagWith_le`, `Cert2.balWith_le`, `Cert2.searchWith_le`,
`Cert2.check_sound` (CheckerV2.lean).

*Proof.* Obligation (1) of Theorem 8.1 is the simulation, as in Theorem 8.2, and (4) is Proposition 3.6,
which needs no assumption. For (2) and (3), let a feasible plan have makespan below $M$ and cost $C'$;
every kind's bound at the level of $M$ is at most $C'$. For `relaxed`, by Lemma 3.5. The other kinds have
a bound only if `A1-NS` or `T+AL` is listed, so (A1-NS) is listed, hence holds for the table. Corollary 5.4 gives a role configuration with $2t - p$
landings, cost at most $C'$ and role loads at most the makespan; by Proposition 6.6 its image on the
representatives keeps these properties, and it fits in the level once the durations are divided by their
gcd; Propositions 8.3, 8.4 and 8.5 bound `roles`, `lagrangian` and `balanced`. For `search`, Theorem 5.3
gives a valid scheduled configuration with cost at most $C'$ and $M_{\rm tmpl}$ at most the makespan,
mapped to the representatives by Proposition 6.6 and to the scaled durations by `Sched.mul_tmpl_map_le`;
by Proposition 8.6 its cost, hence $C'$, is at least the cost of the previous point, which is the bound
of a closed search. A first point with $M_1 = 0$ needs no bound, and `closed` is Proposition 3.6. For
`work`, `T` is listed (Theorem 8.9(a); `T+AL` is not), so (T) holds for the table and Proposition 3.7(b)
bounds the makespan by $W = M_1$. For `price`, `T` is listed as well (Theorem 8.10(a)), so (T) holds
and Theorem 8.10(b) gives the bound. Theorem 8.1 concludes. $\square$

The proof covers instances with a city of $d_x = \bar d_x = 0$, as Theorem 5.3 does.

*Aligned certificates.* A certificate of format v2 may list `T+AL` in place of `A1-NS`: the hub triangles
(T) for aligned durations, the hypotheses of Theorem 5.12. The two halves are not treated alike, because a
certificate holds the durations to the hubs and not the central table. Alignment is a property of the
durations, so the checker tests it: `Cert2.check` computes whether a pair of cities is crossed
(`Cert2.aligned`) and rejects a certificate that lists `T+AL` with one. (T) is a property of the central
table, so it is assumed, as (A1-NS) is in Theorem 8.7: the soundness theorem quantifies over the tables
that satisfy it. `zeno` lists `A1-NS` when the central table of its instance satisfies (A1-NS), and
`T+AL` when the table violates (A1-NS), satisfies (T), and the durations are aligned; with neither, it
writes no certificate that needs one of the four kinds. `zeno check` reads `T+AL` as `Cert2.check` does.

**Theorem 8.8 (v2 checker, aligned certificates, H3).** Let `Cert2.check` accept a certificate of format
v2.

* (a) If the certificate lists `T+AL`, its durations are aligned. So a certificate that lists `T+AL` and
  has a crossed pair of cities is rejected.
* (b) If the certificate lists `T+AL`, its points are the Pareto front of the feasible plans of its
  instance for every central table that satisfies (T), in particular for every central table that
  satisfies (AΔ).
* (c) Whatever the certificate lists, its points are the Pareto front of the feasible plans of its
  instance for every central table under which the conclusion of Theorem 5.3 holds for the instance if
  the certificate lists `A1-NS` or `T+AL`, and which satisfies (T) if it lists `T`: every feasible plan
  gives a valid scheduled configuration $S$ with $|S| = 2t - p$, landings that form a sub-multiset of the
  central landings of the plan, and $M_{\rm tmpl}(S)$ at most the plan's makespan. In particular they
  are the front for every central table that satisfies (A1-NS); and for every central table that
  satisfies (A1-NS) if the certificate lists `A1-NS`, and (T) if it lists `T+AL` or `T`.

*Lean:* `Cert2.aligned`, `Cert2.aligned_iff`, `Cert2.schedAssumed`, `Cert2.aligned_of_check`,
`Cert2.check_eq_false_of_crossed`, `Cert2.check_sound_of_schedDominated`, `Cert2.check_sound_A1NS`
(CheckerV2.lean); `Cert2.network_aligned_of_check`, `Cert2.check_sound_aligned`,
`Cert2.check_sound_aligned_ATri`, `Cert2.check_sound_listed` (CheckerAligned.lean).

*Proof.* (a) The header test of `check` requires the durations to be aligned when `T+AL` is listed, and
`aligned` decides the condition of Definition 1.8 on the durations of the certificate, which are those of
the network for every central table. (c) The proof of Theorem 8.7 uses (A1-NS) twice, and only through
the conclusion of Theorem 5.3: for Corollary 5.4, which bounds `roles`, `lagrangian` and `balanced`, and
for the scheduled configuration that `search` rules out. So it gives the front under that conclusion,
which is needed only when a bound of these kinds exists, that is, when `A1-NS` or `T+AL` is listed.
`fastest work` needs the work bound, which holds under (T) by Proposition 3.7(b) and under the
conclusion of Theorem 5.3 by Theorem 8.9(c); so if `T` is not listed, `T+AL` is, and the conclusion of
Theorem 5.3 holds. `price` needs the price bound of the least table that (T) allows, which holds under
(T) and under the conclusion of Theorem 5.3 (Theorem 8.10(b)), and `T` or `T+AL` is listed (Theorem
8.10(a)). Theorem 5.3 gives the conclusion under (A1-NS), as $p \le t$ by the header test.
(b) By (a) the instance is aligned for every central table, so Theorem 5.12 gives the conclusion of
Theorem 5.3 under (T), and (c) applies; (AΔ) implies (T) by Lemma 1.9; (T) gives the work bound if `T`
is listed too. For the last claim of (c): if `T+AL` is listed, (T) holds and (b) applies; otherwise this
is Theorem 8.7. $\square$

The test of (a) cannot be dropped: with a crossed pair the conclusion of Theorem 5.3 can fail under (T)
(Theorem 5.12, on the instance of Example 5.10). If a certificate lists both `A1-NS` and `T+AL`, either
assumption on the central table suffices, by (b) and (c).

*The work bound in certificates.* A certificate may name `work` for its fastest point: its first makespan
is the work bound $W = \lceil s \min_i (d_i + \bar d_i)/p\rceil$ of Proposition 3.7(b), which the checker
recomputes from the durations to the hubs (`workBound`). The bound holds under the hub triangles through
$C_I$ or through $C_G$, a property of the central table, so it is assumed: the certificate lists `T`, the
hub triangles (T) without alignment, or `T+AL`, which states (T) as well. Nothing about the durations is
tested for `T`. `zeno` takes $\Phi$ the shortest route from $C_I$ to $C_G$ in its own table, which can be
shorter than $\min_i (d_i + \bar d_i)$; under (T) the two are equal. So it writes `fastest work` only when
the bound of its other kinds does not certify the fastest point, its table satisfies (T), and then $W$ is
the first makespan; it lists `T` unless it lists `T+AL`. With a table that violates (T) it writes no
certificate whose fastest point needs $W$. `zeno check` reads `T` and `work` as `Cert2.check` does.

**Theorem 8.9 (v2 checker, the work bound, H3).** Let `Cert2.check` accept a certificate of format v2.

* (a) If its `fastest` kind is `work` and its first makespan $M_1$ is not $0$, the certificate lists `T`
  or `T+AL`, and $M_1 = W = \lceil s \min_i (d_i + \bar d_i)/p\rceil$.
* (b) If the certificate lists neither `A1-NS` nor `T+AL`, its points are the Pareto front of the feasible
  plans of its instance for every central table that satisfies (H) or (H) for the durations to $C_G$,
  and (T) if the certificate uses the kind `price`; in particular for every central table that
  satisfies (T).
* (c) Whatever the certificate lists, its points are the Pareto front of the feasible plans of its
  instance for every central table under which the conclusion of Theorem 5.3 holds for the instance if
  the certificate lists `A1-NS` or `T+AL`, under which every feasible plan has makespan at least $W$
  if its `fastest` kind is `work` and it lists `T` or `T+AL`, and under which the price bound of the
  least table that (T) allows holds (Theorem 8.10(b)) if it uses `price` and lists `T` or `T+AL`. Under
  the conclusion of Theorem 5.3, every feasible plan has makespan at least $W$.

*Lean:* `WorkBounded`, `workBounded_of_hub`, `Network.ATriHub2.workBounded`, `SchedDominated.workBounded`
(WorkBound.lean); `Cert2.triAssumed`, `Cert2.work_of_check`, `Cert2.check_sound_of_workBounded`,
`Cert2.check_sound_work`, `Cert2.check_sound_work_hub2` (CheckerV2.lean).

*Proof.* (a) Obligation (2) for `work` is that $M_1 = 0$, or that `T` or `T+AL` is listed and $M_1 =
W$. (c) As in the proof of Theorem 8.7: the bounds other than `relaxed`, `closed`, `work` and `price`
need the conclusion of Theorem 5.3, and they exist only if `A1-NS` or `T+AL` is listed. For `work`, a
feasible plan has makespan at least $W = M_1$ by the hypothesis, which (a) makes available when $M_1 \ne
0$, so obligation (2) holds; `price` is bounded by Theorem 8.10(b) under the hypothesis, which Theorem
8.10(a) makes available; Theorem 8.1 concludes. For the last claim: Corollary 5.4 gives a role
configuration with $s$ landings whose role loads are at most the makespan $M$; the loads add up to the
sum of $d_i + \bar d_i$ over the landings (Proposition 8.3, (B)), each at least $\min_i (d_i + \bar d_i)$,
so $s \min_i (d_i + \bar d_i) \le pM$ and $M \ge W$. (b) With neither `A1-NS` nor `T+AL` listed, (c) needs
only the work bound, which Proposition 3.7(b) gives under either family of hub triangles, and the price
bound if `price` is used, which holds under (T) (Theorem 8.10(b)); (T) contains both families
(Definition 1.8). $\square$

So a certificate that lists `T` and neither `A1-NS` nor `T+AL` holds for every table that satisfies (T),
and one that lists `A1-NS` and `T` for every table that satisfies (A1-NS) (Theorem 8.8(c)). The token is
an assumption, not a test: with a table that violates both families of hub triangles, a route through
central flights can be shorter than every route through one city, and $W$ can then exceed the makespan
of a feasible plan; Proposition 3.7(a) still holds, with the shorter $\Phi$.

*The price bound in certificates.* A gap may name `price` $M$ $q$ with prices on flights: the
certificate claims that every feasible plan of makespan at most $M = M_{i+1} - 1$ costs at least $C_i$
by Proposition 3.8(a), with the denominator $q \ge 1$ and the listed prices (0 on the flights not
listed). The fastest point may name `price` too, with the weights $-\mu$ of Proposition 3.8(c) at the
level $M_1 - 1$. A certificate holds no central table, so the checker computes on the least table that
(T) allows, $\max(|d_i - d_j|, |\bar d_i - \bar d_j|)$, which the hub durations determine: it computes
$V$ by dynamic programming over the times $0, \dots, M$ (waiting, the flights of positive duration,
then $n + 2$ rounds of Bellman–Ford over the flights of duration 0 inside each time) and $\rho$ by $n + 2$
rounds of Bellman–Ford, then checks every inequality of a walk bound and of a route bound one at a time,
and finally the bound: $\lceil (p\,V(M, C_G) + t\,\rho(C_G))/q\rceil \ge C_i$ for a gap ($V(M, C_G) =
+\infty$ closes it), $V(M, C_G) = +\infty$ or $p\,V(M, C_G) + t\,\rho(C_G) > 0$ for the fastest point.
The dynamic programs are not trusted: only the checks are proved, and a table that fails one (for
instance when a cycle of flights of duration 0 has negative weight) rejects the certificate. (T) is a
property of the central table, so it is assumed: the certificate lists `T` or `T+AL`, as for `work`.
`zeno` searches prices on the gaps and the fastest point that no other bound holding for its table
certifies, only when its table satisfies (T), and runs exactly this computation, so a certified gap
yields an accepted certificate. `zeno check` reads `price` as `Cert2.check` does.

**Theorem 8.10 (v2 checker, the price bound, H3).** Let `Cert2.check` accept a certificate of format v2.

* (a) If a gap of the certificate has the kind `price`, the certificate lists `T` or `T+AL`. If its
  `fastest` kind is `price` and its first makespan $M_1$ is not $0$, the certificate lists `T` or
  `T+AL`, and the level is $M_1 - 1$.
* (b) Call a central table *price-bounded* if, for every cost function, denominator $q$, level $M$ and
  prices, every walk bound up to $M$ and every route bound of the network with the least table that
  (T) allows bound every feasible plan of makespan at most $M$ as in Proposition 3.8(a). Every table
  that satisfies (T) is price-bounded, and so is every table under which the conclusion of Theorem 5.3
  holds for the instance. On a price-bounded table, the bound that the checker computes for a `price`
  gap below a point of makespan $M_{i+1}$ (0 unless `T` or `T+AL` is listed and the level is $M_{i+1} -
  1$) is at most the cost of every feasible plan of makespan below $M_{i+1}$, and an accepted `fastest
  price` at the level $M_1 - 1$ shows that every feasible plan has makespan at least $M_1$.
* (c) Whatever the certificate lists, its points are the Pareto front of the feasible plans of its
  instance for every central table that satisfies (T), and (A1-NS) if the certificate lists `A1-NS`.

*Lean:* `Network.PriceBounded`, `Network.ATriHub2.priceBounded`, `SchedDominated.priceBounded`,
`walkBoundOK`, `walkBoundOK_spec`, `routeBoundOK`, `routeBoundOK_spec`, `walkTable`, `routeTable`,
`priceRun`, `priceRun_spec`, `priceCostBound`, `priceCostBound_le`, `priceFastOK`,
`lt_makespan_of_priceFastOK` (PriceCheck.lean); `Cert2.priceWith`, `Cert2.usesPrice`,
`Cert2.priceWith_le`, `Cert2.pos_of_gapsOK`, `Cert2.price_of_check`, `Cert2.fastest_price_of_check`,
`Cert2.check_sound_of_workBounded`, `Cert2.check_sound_work` (CheckerV2.lean);
`Cert2.check_sound_price` (CheckerAligned.lean).

*Proof.* (a) The bound of a `price` gap is 0 unless `T` or `T+AL` is listed. Obligation (3) needs it
to be at least $C_i$, and $C_i > C_{i+1} \ge 0$ along the strictly decreasing costs, so it is positive
and `T` or `T+AL` is listed. Obligation (2) for `price` is that $M_1 = 0$, or that `T` or `T+AL` is listed,
the level is $M_1 - 1$ and the infeasibility check passes. (b) The checks of a walk bound and of a route
bound imply the hypotheses of Proposition 3.8 for the tables the dynamic programs return, on the network
with the least table; nothing about the programs is used. On a price-bounded table, a feasible plan of
makespan at most $M$ then satisfies $p\,v + t\,\rho(C_G) \le q\,C$ for every integer $v \le V(M,
C_G)$. If $V(M, C_G) = +\infty$, taking $v$ large contradicts it, since $p \ge 1$ by the header test, so
there is no such plan. Otherwise $C \ge \lceil (p\,V(M, C_G) + t\,\rho(C_G))/q\rceil$, as $q \ge 1$; for
a gap, a plan of makespan below $M_{i+1}$ has makespan at most $M = M_{i+1} - 1$. For the fastest point,
with no landing cost every plan costs 0, so $p\,V(M, C_G) + t\,\rho(C_G) \le 0$ for a plan of makespan
at most $M_1 - 1$, against the check. A table under (T) is price-bounded by Proposition 3.8(b). Under
the conclusion of Theorem 5.3, a feasible plan gives a valid scheduled configuration with $2t - p$
landings, cost at most the plan's and $M_{\rm tmpl}$ at most its makespan; its template plan (Lemma 5.5)
flies hub flights only, so it is a feasible plan of the network with the least table, with that cost and
makespan $M_{\rm tmpl}$, and Proposition 3.8(a) on that network bounds its cost, hence the plan's. (c)
This is the last claim of Theorem 8.8(c), whose hypotheses hold: (T), which it asks when `T+AL` or `T`
is listed, and (A1-NS) when `A1-NS` is listed. Its proof covers `price` through (b): if `T` is listed,
(T) makes the table price-bounded; if only `T+AL` is, the conclusion of Theorem 5.3 does. $\square$

So a certificate that uses `price` holds for every table that satisfies (T), and, by Theorem 8.8(c) and
(b), one that lists `A1-NS` and `T` also for every table that satisfies (A1-NS). Theorem 8.9(b) needs
(T) for such a certificate: the least table that (T) allows is not below a table that satisfies only
one family of hub triangles.

*One plane.* Corollary 5.18 gives the front of one plane under (H) alone, whatever $\bar d$: for an
instance with a crossed pair of cities whose central flights violate (A1-NS), none of the bounds above
on role configurations holds, and lemma R, the work bound and the price bound need not close every gap.
The kind `odd` states the corollary as a bound. Let $w_x = d_x + \bar d_x$, $g$ the gcd of the $w_x$ (1
if they are all 0) and $s = 2t - 1$. Below a point of makespan $M$, the `odd` bound is $G_{w/g}[s][\lfloor
(M - 1)/g \rfloor]$, the least cost of a multiset of $s$ landings with $w(X) \le M - 1$ (Lemma 6.1), and
$+\infty$ if there is none; it is $E_{\rm odd}(M - 1)$ of Proposition 6.10 for $p = 1$. A *one-plane
certificate* has the kind `odd` for its fastest point and for every gap, and lists the assumption `H`:
the hub triangles through $C_I$, $d_{ij} \ge |d_i - d_j|$ for every central flight, a property of the
central table, which the certificate does not contain. That there is one plane is a property of the
certificate, so it is tested. The function `Cert2.checkOdd` accepts a certificate of format v2 when its
header passes as for `Cert2.check`, $p = 1$, `H` is listed, the points are strictly monotone,
obligations (1) and (4) hold as for `Cert2.check`, the `fastest` kind is `odd` and the `odd` bound below
$M_1$ is $+\infty$ (or $M_1 = 0$), and every gap has the kind `odd` with a bound at least $C_i$ below
$M_{i+1}$. `Cert2.check` gives the kind `odd` no bound, so the statements of Theorems 8.7 to 8.10 are
unchanged; the Lean program runs `Cert2.checkOdd` on a certificate that uses `odd`, and `Cert2.check`
on the others. `zeno` writes a one-plane certificate for an instance with one plane whose central table
satisfies (H), with the front of the function of Theorem 6.11, and `zeno check` reads `odd` as
`Cert2.checkOdd` does.

**Theorem 8.11 (v2 checker, one-plane certificates, H3).** Let `Cert2.checkOdd` accept a certificate of
format v2.

* (a) The certificate has one plane, and it lists `H`; so a certificate with two planes or more is
  rejected.
* (b) Its points are the Pareto front of the feasible plans of its instance for every central table that
  satisfies (H), whatever $\bar d$: aligned or crossed durations, with or without (A1-NS). In particular
  for every central table that satisfies (T), or (AΔ).
* (c) They are also the Pareto front for every central table that satisfies (A1-NS). More generally, for
  every central table under which every feasible plan gives a multiset of $2t - 1$ of its landings with
  $w(X)$ at most its makespan, the `odd` bound below a point of makespan $M$ is at most the cost of every
  feasible plan of makespan below $M$, and the points are the Pareto front.

*Lean:* `Cert2.checkOdd`, `Cert2.oddBound`, `Cert2.oddBoundsCheck_eq`, `Cert2.one_of_checkOdd`,
`Cert2.hub_of_checkOdd`, `Cert2.checkOdd_eq_false_of_two_planes`, `Cert2.oddBound_le`,
`Cert2.checkOdd_sound_of_oddPartition`, `Cert2.checkOdd_sound`, `Cert2.checkOdd_sound_hub2`,
`Cert2.checkOdd_sound_ATri`, `Cert2.checkOdd_sound_A1NS`, `Cert2.checkOdd_sound_minimal`,
`noHandover_of_eq_one` (CheckerOnePlane.lean).

*Proof.* (a) The tests of `Cert2.checkOdd`. (c) Let a feasible plan of makespan below $M$ give a multiset
$X$ of $s$ of its landings with $w(X)$ at most its makespan. Then $w(X) \le M - 1$, so in units of $g$
its weight is at most $\lfloor (M - 1)/g \rfloor$, and $c(X)$ is at least the `odd` bound (Lemma 6.1; the
checker reads the table through the combination of Lemma 3.5 for one group of $s \ge 1$ landings). As $X$
is taken among the plan's landings, the plan costs at least $c(X)$. So obligation (3) holds for every
gap, all of the kind `odd`, and obligation (2) holds: a plan faster than $M_1 > 0$ would cost at least
$+\infty$. Obligation (1) is the simulation of the plans, and obligation (4) is Lemma 3.2, as in Theorem
8.7. Theorem 8.1 concludes. Under (A1-NS), the plan has no hand-over since $p = 1$, and the converse of
Theorem 5.17 under (A1-NS) gives $X$, as $p \le t$ by the header test. (b) Under (H), the converse of
Theorem 5.17 under (H) gives $X$ (this is Corollary 5.18), and (c) applies. (T) contains (H), and (AΔ)
implies (T) (Lemma 1.5). $\square$

So for one plane a certificate exists whenever the central table satisfies (H): the front of Theorem
6.11 passes the checker, since each of its points $(C_i, M_i)$ has $E_{\rm odd}(M_i) = C_i$ and
$E_{\rm odd}(M_{i+1} - 1) = C_i$, and $E_{\rm odd}(M_1 - 1) = +\infty$. No bracket is involved.

*Plans that fly between central cities.* The plans of the certificates above fly hub flights only, which
is why their statements hold for every central table under an assumption: obligation (1) does not read
the table. A plan with a leg between two central cities is feasible only for the tables that give that
flight its duration. A certificate of format v2 may therefore *list central flights*: a block of entries
$(i, j, \delta)$ with $i < j$, which says that the flights $i \to j$ and $j \to i$ last $\delta$. A
central table $d_c$ *agrees* with the entries when $d_c(i, j) = d_c(j, i) = \delta$ for each. The
function `CentralCert.check` accepts such a certificate when the header, the monotone points, obligation
(4) and the bounds pass as for `Cert2.check`, with the same bounds, which do not read the entries; every
plan passes the simulation in which a leg between two different central cities $i$ and $j$ must be
listed and last the listed duration (`planOKC`), with the point's cost and makespan; and the entries are
well formed and contradict no listed assumption: each names two cities $i < j$, no pair is listed twice,
$\delta \ge \max(|d_i - d_j|, |\bar d_i - \bar d_j|)$ if `T` or `T+AL` is listed, $\delta \ge \min(d_i +
d_j, \bar d_i + \bar d_j)$ if `A1-NS` is listed, $\delta \ge |d_i - d_j|$ if `H` is listed, and no kind is
`odd`. The Lean program runs `CentralCert.check` on a certificate that has the block, and `Cert2.check`
or `Cert2.checkOdd` on the others, as before, so Theorems 8.7 to 8.11 apply to those as they did. `zeno`
writes the block for a front whose plans fly central flights (for $t = p + 1$: the run configurations of
`doc/theory/guarantees.md`), with the durations of the instance's table, and `zeno check` reads it as
`CentralCert.check` does.

**Theorem 8.12 (v2 checker, certificates that list central flights, H3).** Let `CentralCert.check` accept
a certificate of format v2 that lists central flights.

* (a) Every plan it accepts is feasible for every central table that agrees with the listed entries.
* (b) Its points are the Pareto front of the feasible plans of its instance for every central table that
  agrees with the listed entries and satisfies the assumptions the certificate lists: (A1-NS) for
  `A1-NS`, the hub triangles (T) for `T+AL` and for `T`; so for every table that agrees with the entries
  if it lists none of them.
* (c) If it lists `T` or `T+AL`, some central table agrees with the entries and satisfies (T): the
  statement (b) is not empty.

*Lean:* `CentralCert`, `CentralAgrees`, `centralLookup`, `legOKC`, `planOKC`, `planOKC_feasible`,
`CentralCert.entriesOK`, `CentralCert.check`, `CentralCert.check_sound_of_workBounded`,
`CentralCert.check_sound_listed`, `CentralCert.check_sound_listed_minimal`, `CentralCert.check_sound_tri`,
`CentralCert.table`, `CentralCert.table_agrees`, `CentralCert.exists_table` (CheckerCentral.lean);
`Cert2.sound_of_obligations` (CheckerV2.lean).

*Proof.* (a) A leg that the simulation accepts is a hub flight of the right duration, or a leg between two
different central cities $i$, $j$ that lasts the duration $\delta$ listed for the pair; a table that
agrees with the entries has $d_c(i, j) = \delta$, so the leg is a flight of the network. The routes of
the planes and of the passengers are checked as in Theorem 8.2. (b) The proof of Theorems 8.7 to 8.10
uses the plans once, for obligation (1); the other obligations are bounds on every feasible plan of the
network, proved for every table under the listed assumptions, and they do not depend on the plans of the
certificate (`Cert2.sound_of_obligations` states this: the obligations of `Cert2.check` with the
feasibility of the plans as a hypothesis). With (a) for obligation (1), Theorem 8.1 concludes. Under
`T+AL` the header test gives aligned durations, and Theorem 5.12 schedulable domination; under `A1-NS`,
Theorem 5.3; under `T` or `T+AL`, (T) gives the work bound and the price bound of the least table. (c)
Take the listed duration for a listed pair and $\max(|d_i - d_j|, |\bar d_i - \bar d_j|)$ for the
others. It agrees with the entries, as no pair is listed twice and each entry names $i < j$; it satisfies
(T) on the listed pairs by the checker's test, and on the others by its definition. $\square$

The checker's test of the entries against the listed assumptions is not needed for (b), which is about
the tables that satisfy both; it is what makes (c) true, and it rejects a certificate that could be
accepted only because no table satisfies its hypotheses. The entries are part of what is assumed of the
central table, as the tokens are: a certificate with entries says less than one without, and is needed
exactly when a plan of the front flies between central cities.

*The price bound on listed central flights.* The kind `price` is verified on the least table that (T)
allows, so its bound holds for every table under (T): it is the bound of a network in which every
central flight is as short as (T) permits, and it can fall short of the cost of every plan of an
instance whose central flights last longer. A certificate that lists central flights states its front
for the tables that agree with its entries only, so a bound of such a certificate may read them. The
*table of the certificate* $d_L$ gives a listed pair of cities its listed duration $\delta$, and every
other pair $\max(|d_i - d_j|, |\bar d_i - \bar d_j|)$, the least duration that (T) allows ($0$ from a city
to itself). A gap, or the fastest point, may name `price-central` $M$ $q$ with prices on flights: the
claim, the dynamic programs and the checks are those of `price`, on the network with the hub durations of
the certificate and the table $d_L$ in place of the least table. The function `CentralCert.checkPrice`
accepts a certificate that lists central flights when the obligations of `CentralCert.check` pass with
one more kind of bound: `price-central` has the bound computed on $d_L$ if `T` or `T+AL` is listed and the
level is $M_{i+1} - 1$, and no bound otherwise; as the `fastest` kind it asks that $M_1 = 0$, or that `T`
or `T+AL` is listed, the level is $M_1 - 1$ and the infeasibility check passes on $d_L$. The other kinds
keep the bounds of `Cert2.check`: `price` is still verified on the least table. `Cert2.check` and
`CentralCert.check` give the kind `price-central` no bound, so the statements of Theorems 8.7 to 8.12 are
unchanged; the Lean program runs `CentralCert.checkPrice` on a certificate that has the block and uses
the kind, and the functions above on the others, as before. On a certificate that does not use the kind,
`CentralCert.checkPrice` is `CentralCert.check`. `zeno` uses the kind for the gaps and the fastest point
that the price bound of the least table leaves open: it solves the linear program of the prices on the
instance's own table, and the certificate then lists, with the durations of that table, the central
flights that its plans fly and those without which some bound of the kind no longer verifies; `zeno
check` reads the kind as `CentralCert.checkPrice` does.

**Theorem 8.13 (v2 checker, the price bound on listed central flights, H3).** Let `CentralCert.checkPrice`
accept a certificate of format v2 that lists central flights.

* (a) If a gap of the certificate has the kind `price-central`, the certificate lists `T` or `T+AL`. If
  its `fastest` kind is `price-central` and its first makespan $M_1$ is not $0$, the certificate lists `T`
  or `T+AL`, and the level is $M_1 - 1$.
* (b) Let a central table $d_c$ agree with the listed entries. If $d_c$ satisfies (T), then $d_L \le d_c$,
  and every walk bound up to $M$ and every route bound of the network with the table $d_L$ bound every
  feasible plan of makespan at most $M$ of the network with $d_c$ as in Proposition 3.8(a), for every cost
  function, denominator, level and prices. The same holds for every table $d_c$ under which the
  conclusion of Theorem 5.3 holds for the instance. When it holds, the bound that the checker computes
  for a `price-central` gap below a point of makespan $M_{i+1}$ is at most the cost of every feasible plan
  of makespan below $M_{i+1}$, and an accepted `fastest price-central` at the level $M_1 - 1$ shows that
  every feasible plan has makespan at least $M_1$.
* (c) Its points are the Pareto front of the feasible plans of its instance for every central table that
  agrees with the listed entries and satisfies the assumptions the certificate lists: (A1-NS) for
  `A1-NS`, the hub triangles (T) for `T+AL` and for `T`. This is the statement of Theorem 8.12(b), and
  every plan the checker accepts is feasible for these tables, as in Theorem 8.12(a).
* (d) If it lists `T` or `T+AL`, the table $d_L$ agrees with the entries and satisfies (T): the statement
  (c) is not empty, and it covers the table on which the bounds of the kind were verified.

*Lean:* `Network.PriceBoundedBy`, `Network.priceBounded_iff`, `Network.PriceBoundedBy.of_dc_le`,
`SchedDominated.priceBoundedBy`, `priceCostBound_le_of_boundedBy`,
`lt_makespan_of_priceFastOK_of_boundedBy`, `Kind2.isPriceCentral`, `gapsOK_congr`, `CentralCert.priceNet`,
`CentralCert.table_le_of_agrees`, `CentralCert.priceBoundedBy_of_agrees`, `CentralCert.priceCentralWith`,
`CentralCert.usesPriceCentral`, `CentralCert.boundWithP`, `CentralCert.fastCentralOK`,
`CentralCert.fastestOKP`, `CentralCert.boundsCheckP`, `CentralCert.boundP`, `CentralCert.boundsCheckP_eq`,
`CentralCert.checkPrice`, `CentralCert.fastestOKP_eq`, `CentralCert.boundWithP_eq`,
`CentralCert.checkPrice_eq_check`, `CentralCert.priceCentralWith_le`,
`CentralCert.checkPrice_sound_of_workBounded`, `CentralCert.checkPrice_sound_listed`,
`CentralCert.checkPrice_sound_listed_minimal`, `CentralCert.checkPrice_sound_tri`,
`CentralCert.entriesOK_of_checkPrice`, `CentralCert.priceCentral_of_checkPrice`,
`CentralCert.fastest_priceCentral_of_checkPrice`, `CentralCert.exists_table_of_checkPrice`
(CheckerCentralPrice.lean); `CentralCert.lookup_of_entriesOK`, `CentralCert.table_agrees_of_entriesOK`,
`CentralCert.table_aTriHub2` (CheckerCentral.lean); `Cert2.bound_le`, `Cert2.le_makespan_of_fastestOK`,
`Cert2.front_of_bounds` (CheckerV2.lean).

*Proof.* (a) As Theorem 8.10(a). The bound of a `price-central` gap is 0 unless `T` or `T+AL` is listed;
obligation (3) needs it to be at least $C_i$, which is positive along the strictly decreasing costs.
Obligation (2) for the kind is the test stated above. (b) On a listed pair, $d_c(i, j)$ is the listed
duration, which is $d_L(i, j)$: the entry that gives $d_L(i, j)$ names the pair, in one order or the
other, and $d_c$ agrees with it in both directions. On every other pair $d_L(i, j)$ is the least duration
that (T) allows, at most $d_c(i, j)$ under (T), by Proposition 3.8(b). The two networks have the same hub
durations, so by Proposition 3.8(b) a walk bound of the network with $d_L$ is a walk bound of the network
with $d_c$, and the route bounds are the same; Proposition 3.8(a) on the network with $d_c$ gives the
inequality. Under the conclusion of Theorem 5.3, a feasible plan gives a valid scheduled configuration
with $2t - p$ landings, cost at most the plan's and $M_{\rm tmpl}$ at most its makespan; its template
plan (Lemma 5.5) flies hub flights only, so it is a feasible plan of the network with $d_L$, and
Proposition 3.8(a) on that network bounds its cost, hence the plan's, as in Theorem 8.10(b). The checks of
a walk bound and of a route bound imply the hypotheses of Proposition 3.8 for the tables the dynamic
programs return, on the network with $d_L$, and the two conclusions follow as in Theorem 8.10(b), with
$p \ge 1$ by the header test. (c) Obligation (1) is Theorem 8.12(a): the plans are simulated as by
`CentralCert.check`. Obligation (4) is Lemma 3.2. For the kinds other than `price-central`, obligations
(2) and (3) are those of `Cert2.check`, which hold for every table under the listed assumptions by the
proofs of Theorems 8.7 to 8.10; they do not depend on the plans of the certificate. For `price-central`
they are (b): by (a) the certificate lists `T` or `T+AL`, so the table satisfies (T), and it agrees with
the entries. Theorem 8.1 concludes. (d) As Theorem 8.12(c): no pair is listed twice and each entry names
$i < j$, so $d_L$ agrees with the entries; it satisfies (T) on the listed pairs by the checker's test, and
on the others by its definition. $\square$

A walk bound of a network is a walk bound of every network with the same hub durations and a longer
central table (Proposition 3.8(b)), so the best bound that prices can give grows with the durations of the
table: on $d_L$ it is at least that of the least table, and at most that of a table that agrees with the
entries and satisfies (T). The entries are assumptions on the central table, as in Theorem 8.12: a
certificate that lists fewer of them states its front for more tables, and one that uses `price` alone,
with no entry, for every table under (T). With this kind a certificate lists entries in a second case,
beside the plans that fly between central cities: when the bound of the least table falls short of a
gap, or of the fastest point, that the bound of the instance's table closes.

*Case splits on the landings.* The price bound holds for fractional plans (`doc/theory/general-crossed.md`,
§11 and §15), so on some instances it stays below the cost of every plan whatever the prices, on the least
table and on the instance's own (experiment E18, class c). The number of landings of a plan in a city is a
natural number, and a fractional plan need not have one. For a plan $P$ and a city $x$ let $L_x(P)$ be the
number of legs of $P$ that land in $x$, over all its planes; the cost of $P$ is $\sum_x c(x)\,L_x(P)$.

**Proposition 8.14 (price bound with charges on the landings).** Fix a level $M$, prices $\mu(a, b) \in
\mathbb N$ on the flights, a denominator $q \in \mathbb N$ and a *charge* $\lambda_x \in \mathbb Z$ for
every city $x$. The *charged weight* of a flight $a \to b$ is $w_\lambda(a, b) = q\,c(b) - \mu(a, b) +
\lambda_b$, with $c(b) = \lambda_b = 0$ at a hub. Walk bounds and route bounds are those of Proposition 3.8.
Nothing is assumed on central flights, and flights may last 0.

(a) Let $V$ be a walk bound up to $M$ for the weights $w_\lambda$, $\rho$ a route bound for $\mu$, and
$v$ an integer with $v \le V(M, C_G)$. Every feasible plan $P$ with cost $C$ and makespan at most $M$
satisfies
$$p\,v + t\,\rho(C_G) \le q\,C + \sum_x \lambda_x\,L_x(P).$$

(b) A *box* gives every city $x$ a range: a natural number $lo_x$ and, possibly, a natural number $hi_x$;
a plan is *in the box* if $lo_x \le L_x(P)$ for every $x$, and $L_x(P) \le hi_x$ for every $x$ that has a
$hi_x$. Let every city with $\lambda_x > 0$ have a $hi_x$, and let $k_x = hi_x$ if $\lambda_x > 0$, $k_x =
lo_x$ if $\lambda_x < 0$ (and any value if $\lambda_x = 0$). Under the hypotheses of (a), every feasible
plan in the box with cost $C$ and makespan at most $M$ satisfies
$$p\,v + t\,\rho(C_G) - \sum_x \lambda_x\,k_x \le q\,C,$$
and so, if $q \ge 1$, $C \ge \lceil (p\,v + t\,\rho(C_G) - \sum_x \lambda_x\,k_x)/q\rceil$. If $p \ge 1$ and
$V(M, C_G) = +\infty$, no feasible plan has makespan at most $M$.

(c) If a network $N'$ has the hub durations of a network $N$ and a central table $d'_c \le d_c$, (a) and (b)
hold for the feasible plans of $N$ with a walk bound and a route bound of $N'$; in particular, under (T),
with those of the least table that (T) allows.

*Lean:* `legLands`, `landCount`, `sum_legLands_eq_count`, `landCount_eq_count`, `locCharge`, `landWeight`,
`locCharge_dst`, `sum_legWeight_landWeight`,
`Feasible.price_bound_landings`, `LandBox`, `LandBox.all`, `InBox`, `inBox_all`, `boxEnd`, `chargeSideOK`,
`charge_mul_le`, `Feasible.price_bound_landings_of_mem`, `Feasible.price_bound_landings_tri`
(LandingBound.lean).

*Proof.* (a) The walk accounting of Proposition 3.8(a) does not read the weights: for every walk bound $V$
up to $M$ for weights $w$, the legs of plane $k$, a route from $C_I$ at time 0 that ends in $C_G$ by $M$,
satisfy $v \le V(M, C_G) \le \sum w$, the sum over its legs (`Network.IsWalkBound.le_planeSum`). With $w =
w_\lambda$ the sum over the legs of a plane is $q$ times its landing cost, minus the prices of its legs,
plus $\lambda_x$ for each of its legs that lands in a city $x$. Summing over the planes, $p\,v \le q\,C -
\Pi + \sum_x \lambda_x\,L_x(P)$, where $\Pi$ is the sum of the prices of all the legs of the plan. The route
accounting reads the prices only and is unchanged: $\Pi \ge t\,\rho(C_G)$, as in Proposition 3.8(a). (b)
For a plan in the box, $\lambda_x\,L_x(P) \le \lambda_x\,k_x$ for every city: if $\lambda_x > 0$ because
$L_x(P) \le hi_x$, if $\lambda_x < 0$ because $L_x(P) \ge lo_x$, and both sides are 0 if $\lambda_x = 0$.
Summing, and with (a), $p\,v + t\,\rho(C_G) - \sum_x \lambda_x\,k_x \le q\,C$. The last claim is
Proposition 3.8(c): it does not read the weights. (c) A walk bound of $N'$ is a walk bound of $N$, for any
weights, and the route bounds are the same (Proposition 3.8(b)); under (T) the least table is below the
table of the instance. $\square$

The restriction is not in the network and not in the walks: (a) is an inequality for every plan, with one
more term, and the restriction to a box is used once, to bound that term. No plane-by-plane restriction
would be sound: the landings in $x$ are counted over all the planes, and a plan in the box may give all of
them to one plane. The inequality (a) is the Lagrangian bound of Proposition 3.8 with one more multiplier
per city, on the row that counts its landings: for a box, the best bound of (b) over the prices and the
charges is the optimum of the linear program of Proposition 3.8 with the rows $lo_x \le L_x \le hi_x$. On
the least table, and on every table of the model, a city has a flight to itself that lasts 0 (Definition
1.1), which lands in it once more at its cost and at no time: so a charge below $-q\,c(x) + \mu(x, x)$
makes that flight negative, no walk bound exists, and a lower end $lo_x$ never raises the bound by more
than $c(x)$ per landing. With all charges 0 and the box of all plans, (b) is Proposition 3.8(a). $L_x(P)$ is the multiplicity
of $x$ in the central landings of $P$, the multiset of Theorems 4.4 and 5.24 (`landCount_eq_count`).

*Trees of case splits.* A *tree of case splits* is a *leaf*, which states a
denominator $q$, charges and prices, or a *branch*, which states a city $x$, a natural number $k$ and two
trees, the *low* one and the *high* one. The *bound of a tree in a box* $B$, at a level $M$ on a network
$N'$, is: for a leaf, the bound of Proposition 8.14(b) for $B$, with the walk bound and the route bound that
the dynamic programs of Theorem 8.10 return for the charged weights on $N'$, $+\infty$ if $V(M, C_G) =
+\infty$, and 0 if $q = 0$, if one of the inequalities of a walk bound or of a route bound fails, or if a
city with a positive charge has no $hi_x$ in $B$; for a branch, the smaller of the bound of the low tree in
the box $B$ with $hi_x$ replaced by $\min(hi_x, k)$ ($k$ if $x$ had none), and of the bound of the high tree
in the box $B$ with $lo_x$ replaced by $\max(lo_x, k + 1)$. The kind `split` of a certificate of format v2,
for a gap, states a level and a tree; its bound below a point of makespan $M_{i+1}$ is the bound of the tree
in the box of all plans ($lo_x = 0$, no $hi_x$) at the level, on the network $N_L$ with the hub durations of
the certificate and the table $d_L$ of Theorem 8.13 (the least table that (T) allows, when the certificate
lists no central flight), if the certificate lists `T` or `T+AL` and the level is $M_{i+1} - 1$, and 0
otherwise. The function `CentralCert.checkSplit` accepts a certificate when `CentralCert.checkPrice` would,
with this bound for the gaps of the kind `split`; a certificate without a block `central` is read with no
entry. `Cert2.check`, `CentralCert.check` and `CentralCert.checkPrice` give the kind no bound, so the
statements of Theorems 8.7 to 8.13 are unchanged. `split` is not a kind of the fastest point.

**Theorem 8.15 (v2 checker, case splits on the landings, H3).** Let `CentralCert.checkSplit` accept a
certificate of format v2.

* (a) Let a network $N$ have the hub durations of $N'$ and a central table nowhere below that of $N'$, and
  $p \ge 1$. For every tree, every box $B$ and every level $M$, the bound of the tree in $B$ at $M$ on $N'$
  is at most the cost of every feasible plan of $N$ of makespan at most $M$ that is in $B$. In particular
  the bound of the tree in the box of all plans is at most the cost of every feasible plan of $N$ of
  makespan at most $M$.
* (b) If a gap of the certificate has the kind `split`, the certificate lists `T` or `T+AL`.
* (c) Its points are the Pareto front of the feasible plans of its instance for every central table that
  agrees with the listed entries and satisfies the assumptions the certificate lists: (A1-NS) for `A1-NS`,
  the hub triangles (T) for `T+AL` and for `T`. This is the statement of Theorems 8.12(b) and 8.13(c); with
  no entry, it is for every table under the listed assumptions.
* (d) If it lists `T` or `T+AL`, the table $d_L$ agrees with the entries and satisfies (T), as in Theorem
  8.13(d). On a certificate that does not use the kind, `CentralCert.checkSplit` is
  `CentralCert.checkPrice`.

*Lean:* `SplitTree`, `Kind2.split` (CheckerV2.lean); `LandBox.atMost`, `LandBox.atLeast`, `InBox.atMost`,
`InBox.atLeast`, `chargeFn`, `leafBound`, `leafBound_le`, `treeBound`, `treeBound_le`, `Kind2.isSplit`,
`CentralCert.splitWith`, `CentralCert.usesSplit`, `CentralCert.boundWithS`, `CentralCert.boundsCheckS`,
`CentralCert.boundS`, `CentralCert.boundsCheckS_eq`, `CentralCert.checkSplit`, `CentralCert.boundWithS_eq`,
`CentralCert.checkSplit_eq_checkPrice`, `CentralCert.splitWith_le`, `CentralCert.checkSplit_sound_listed`,
`CentralCert.checkSplit_sound_listed_minimal`, `CentralCert.checkSplit_sound_tri`, `CentralCert.centralAgrees_nil`,
`CentralCert.checkSplit_sound_noEntries`, `CentralCert.entriesOK_of_checkSplit`, `CentralCert.split_of_checkSplit`,
`CentralCert.exists_table_of_checkSplit` (CheckerSplit.lean).

*Proof.* (a) By induction on the tree. For a leaf whose bound is not 0, the checks give a walk bound of
$N'$ for the charged weights and a route bound, $q \ge 1$, and a $hi_x$ for every city with a positive
charge; Proposition 8.14(b) and (c) give the bound for the plans of $N$ in $B$, and if $V(M, C_G) = +\infty$
there is no such plan, as $p \ge 1$. For a branch on the city $x$ at $k$, let $P$ be a feasible plan of
$N$ in $B$ of makespan at most $M$. $L_x(P)$ is a natural number, so $L_x(P) \le k$ or $L_x(P) \ge k + 1$.
In the first case $P$ is in the box of the low tree, whose bound is at most the cost of $P$ by induction,
and the bound of the branch is at most it; in the second case, the same with the high tree. Every plan is
in the box of all plans. (b) As Theorem 8.13(a): without `T` and `T+AL` the bound of the gap is 0, and
obligation (3) needs it to be at least $C_i > 0$. (c) Obligations (1), (2) and (4), and obligation (3) for
the kinds other than `split`, are those of `CentralCert.checkPrice` and hold for these tables by the proof
of Theorem 8.13(c). For a gap of the kind `split`, by (b) the certificate lists `T` or `T+AL`, so the table
satisfies (T); it agrees with the entries, so $d_L \le d_c$ (Theorem 8.13(b)), and (a) with $N' = N_L$, with
$p \ge 1$ by the header test, bounds the cost of every feasible plan of makespan at most $M_{i+1} - 1$.
Theorem 8.1 concludes. (d) As Theorem 8.13(d); the bound of a kind other than `split` is that of
`CentralCert.checkPrice`. $\square$

That the cases cover every plan is a property of the shape of a tree: the checker tests nothing for it, and
no tree is rejected for its shape. A branch may repeat a city, and a case may be empty (a box with $lo_x >
hi_x$): its leaf must still verify, which costs nothing sound. Under `T+AL` the bounds of `price` and
`price-central` hold as well when the conclusion of Theorem 5.3 holds without (T) (Theorems 8.10(b) and
8.13(b)); the bound of `split` is not claimed there: the template plan of a dominating scheduled
configuration does not have the landings of the plan, so it need not be in its box. Theorem 5.24 gives
another way to close a gap under (AΔ), an exhaustive search over the thread configurations, as the kind
`search` does over the scheduled configurations (Proposition 8.6), and Theorem 5.28 lists the family, with
the makespans of Theorem 5.27(c). No kind of certificate states such a search: the list has $\rho_n^r$
lists of routes in every order and no rule that prunes it is proved, a certificate holds no central table
on which a checker could test (AΔ), and the search of the solver stops at a work limit. A leaf of a tree
could be closed by such a search instead of prices: by Theorem 5.24(b) the landings of the configuration of
a plan are a sub-multiset of the plan's, so the configurations to list for a box are those with at most
$hi_x$ landings in every city $x$. This is not done. The solver does not search for trees: `zeno --splits` reads
trees found by a linear program outside it (experiment E22), verifies each as the checkers do, and writes
the kind for the gaps that nothing else certifies.

*Flight graphs.* The certificates above hold hub durations and no central table. A flight graph
(Definition 5.8) is given outright, so its bounds can be verified on the graph itself, with no
assumption. For a flight graph $U$, a *walk bound of $U$* up to $M$ for weights $w$ and a *route bound of
$U$* for prices $\mu$ are those of Proposition 3.8 with the flights of $U$: the third condition of a walk
bound and the second of a route bound are asked of every flight $a \to b$ of $U$, with its duration. A
network $N$ has the flights and the feasible plans of its flight graph $U_N$ (`Network.toGraph`,
`feasible_iff_gFeasible`), hence the same walk bounds and route bounds. `doc/theory/graph-certificates.md`
is the working paper of what follows.

**Proposition 8.16 (the price bound on a flight graph; the cost floor and the fastest point).** Let $U$ be a
flight graph with landing costs $c$, $t$ passengers and $p$ planes. Nothing is assumed on $U$: flights may
be one-way, a flight may join the two hubs or a location to itself, and flights may last 0.

(a) Propositions 3.8(a), 3.8(c), 8.14(a) and 8.14(b) hold for the feasible plans of $U$, with walk bounds
and route bounds of $U$. If every flight of $U$ is a flight of a flight graph $U'$ that lasts at most as
long, every walk bound of $U'$ is a walk bound of $U$; if every flight of $U$ is a flight of $U'$, every
route bound of $U'$ is a route bound of $U$. The statements of Propositions 3.8 and 8.14 for a network
$N$ are the case $U = U_N$.

(b) *Cost floor.* A *walk bound without time* for weights $w$ is a family $V(x) \in \mathbb Z \cup
\{+\infty\}$ over the locations with $V(C_I) \le 0$ and $V(b) \le V(a) + w(a, b)$ for every flight $a \to
b$. Let $V$ be one for the charged weights $w_\lambda$ of Proposition 8.14, $\rho$ a route bound for
$\mu$, and $v$ an integer with $v \le V(C_G)$. Every feasible plan of $U$ in a box $B$ in which every city
with a positive charge has a $hi_x$, with cost $C$ and **any makespan**, satisfies $p\,v + t\,\rho(C_G) -
\sum_x \lambda_x\,k_x \le q\,C$, with $k_x$ as in Proposition 8.14(b).

(c) *Shortest routes.* Let $D(x) \in \mathbb N$ over the locations with $D(C_I) = 0$ and $D(b) \le D(a) +
\delta$ for every flight $a \to b$ of duration $\delta$. If $p \ge 1$, every feasible plan has makespan at
least $D(C_G)$. Every feasible plan with makespan $M$ satisfies $t\,D(C_G) \le p\,M$.

(d) *Work bound.* A *potential* of $U$ is a family $\psi(x) \in \mathbb N$ over the locations with
$\psi(C_I) = 0$ and, for every flight $a \to b$ of duration $\delta$, both $\psi(b) \le \psi(a) + \delta$
and $\psi(a) \le \psi(b) + \delta$. For every potential, every feasible plan with makespan $M$ satisfies
$t\,\psi(C_G) \le p\,\lfloor (M + \psi(C_G))/2\rfloor$, hence $2t\,\psi(C_G) \le p\,(M + \psi(C_G))$. A
potential of a network (Proposition 3.7), with the value 0 in $C_I$, is a potential of its flight graph.

*Lean:* `GFlies.dep_le_arr`, `FlightGraph.IsWalkBound`, `FlightGraph.IsWalkBound.wait_le`,
`FlightGraph.IsWalkBound.of_le`, `FlightGraph.IsWalkBound.route_le`, `FlightGraph.IsWalkBound.le_planeSum`,
`FlightGraph.IsWalkBound.mono`, `FlightGraph.IsFreeWalkBound`, `FlightGraph.IsFreeWalkBound.isWalkBound`,
`FlightGraph.IsRouteBound`, `FlightGraph.IsRouteBound.route_le`, `FlightGraph.IsRouteBound.mono`,
`GFeasible.route_bound_le`, `GFeasible.walk_bound_le`, `GFeasible.price_bound`,
`GFeasible.walkBound_ne_top`, `GFeasible.lt_makespan_of_top`, `priceWeight_zero`,
`GFeasible.lt_makespan_of_price`, `Network.isWalkBound_iff_toGraph`, `Network.isRouteBound_iff_toGraph`,
`Network.toGraph_le_of_dc_le`, `GFeasible.price_bound_ceil` (PriceBound.lean); `GFeasible.price_bound_landings`,
`GFeasible.price_bound_landings_of_mem` (LandingBound.lean); `GFeasible.price_floor_landings_of_mem`,
`GFeasible.price_floor`, `FlightGraph.IsDistBound`, `GFeasible.dist_le_makespan`, `GFeasible.carry_bound`,
`FlightGraph.IsPotential`, `FlightGraph.IsPotential.isDistBound`, `GFeasible.work_bound_div`,
`GFeasible.work_bound`, `Network.IsPotential.toGraph` (GraphBound.lean).

*Proof.* (a) The proofs of Propositions 3.8(a), 3.8(c), 8.14(a) and 8.14(b) read a leg of a plan through
two facts only: it is a flight, and it lasts the duration of that flight. They hold word for word with
the flights of $U$: the induction along a route, the sum over the legs of a plane, the sum over the
passengers, and the bound of the charges by the ends of the box. The two monotonicity claims are
Proposition 3.8(b): for a flight of $U$ of duration $\delta$, of duration $\delta' \le \delta$ in $U'$,
$V(\tau + \delta, b) \le V(\tau + \delta', b) \le V(\tau, a) + w(a, b)$ by waiting; a route bound reads
only which pairs are flights. For a network, $U_N$ has the same flights with the same durations, so the
two notions of walk bound, of route bound and of feasible plan coincide.

(b) $V'(\tau, x) = V(x)$ is a walk bound of $U$ up to every $M$: the first condition is $V(C_I) \le 0$,
waiting changes nothing, and the third is the inequality of the flight. Apply (a), in the form of
Proposition 8.14(b), with $M$ the makespan of the plan.

(c) For the second claim take the prices $\mu(a, b) = \delta$, the duration of the flight, the route bound
$\rho = D$, and $V(\tau, x) = -\tau$, which is a walk bound up to every $M$ for the weights $-\mu$: $-(\tau
+ 1) \le -\tau$ and $-(\tau + \delta) = -\tau - \delta$. By Proposition 3.8(a) on $U$ with no landing
cost and $q = 0$, $p\,(-M) + t\,D(C_G) \le 0$ for a plan of makespan $M$. For the first claim let
$V(\tau, x) = 0$ if $D(x) \le \tau$ and $+\infty$ otherwise. It is a walk bound up to every $M$ for the
weights 0: $D(C_I) = 0$; if $D(x) \le \tau$ then $D(x) \le \tau + 1$; and if $D(a) \le \tau$ then $D(b)
\le \tau + \delta$. If a feasible plan had makespan $M < D(C_G)$, then $V(M, C_G) = +\infty$, against
Proposition 3.8(c) on $U$, as $p \ge 1$.

(d) Take the prices $\mu(a, b) = \max(\psi(b) - \psi(a), 0)$ and the route bound $\rho = \psi$: $\psi(C_I) =
0$ and $\psi(b) \le \psi(a) + \mu(a, b)$. Let $V(\tau, x) = -\lfloor (\tau + \psi(x))/2\rfloor$. It is a
walk bound up to every $M$ for the weights $-\mu$: $V(0, C_I) = 0$; it does not increase with $\tau$; and
for a flight $a \to b$ of duration $\delta$, if $\psi(b) \ge \psi(a)$ then $\tau + \delta + \psi(b) \ge
\tau + \psi(a) + 2(\psi(b) - \psi(a))$ since $\delta \ge \psi(b) - \psi(a)$, so $\lfloor (\tau + \delta +
\psi(b))/2\rfloor \ge \lfloor (\tau + \psi(a))/2\rfloor + \mu(a, b)$; otherwise $\mu(a, b) = 0$ and $\tau +
\delta + \psi(b) \ge \tau + \psi(a)$ since $\psi(a) \le \psi(b) + \delta$. By Proposition 3.8(a) on $U$
with no landing cost and $q = 0$, $-p\,\lfloor (M + \psi(C_G))/2\rfloor + t\,\psi(C_G) \le 0$. The five
inequalities of a potential of a network are those of (d) for its flights, one case per kind of flight.
$\square$

In (d) both inequalities are asked of every flight, also of a one-way flight: the second is the one that
bounds the fall of a leg, and the proof of Proposition 3.7(a) charges a plane for its falls. On a
directed graph the lengths of the shortest routes from $C_I$ satisfy the first only, and give (c), which
has no term for the returns of a plane. The largest value $\psi(C_G)$ of a potential is the length of the
shortest route from $C_I$ to $C_G$ in the graph whose flights are flown both ways; on a graph whose
flights are two-way with one duration it is the shortest route of $U$, as for the symmetric tables that
the solver requires (the remark after Proposition 3.7). (c) and (d) are cases of (a): a checker that
recomputes the walk bound of the weights $-\mu$ reaches their values with the prices of their proofs, so
a certificate needs no kind for them. A flight of duration 0 does not weaken any statement; it changes
whether a walk bound exists: a closed walk of flights of duration 0 of negative weight leaves no finite
walk bound at the locations it reaches. Without time the same holds for the closed walks of all the
flights. (d) is a second proof of Proposition 3.7(a) for feasible plans, through the price bound; the
proof by rises and falls of `WorkBound.lean` is kept, and also covers the planes that end anywhere.

*Certificates of graph instances.* A *level* is a natural number $M$ or *no time*; a makespan *fits* the
level $M$ if it is at most $M$, and every makespan fits the level no time. The *bound of a tree of case
splits in a box $B$ at a level on a flight graph $U'$* is that of Theorem 8.15, computed on the flights
of $U'$: at a leaf, the route bound is the table of $n + 2$ rounds of Bellman–Ford from $C_I$ for the
prices, with the largest value of the table at the locations that the program does not reach, and the
end $v$ of the walk bound is, at a level $M$, the value at $(M, C_G)$ of the table of the dynamic program
of Theorem 8.10 over the times $0, \dots, M$ and, at the level no time, the value at $C_G$ of the table of
$n + 2$ rounds of Bellman–Ford over all the flights for the charged weights; the bound of the leaf is
$\lceil (p\,v + t\,\rho(C_G) - \sum_x \lambda_x\,k_x)/q\rceil$, $+\infty$ if $v = +\infty$, and 0 if $q =
0$, if one of the inequalities of a route bound, of a walk bound (at a level $M$) or of a walk bound
without time (at the level no time) fails on the tables, or if a city with a positive charge has no
$hi_x$ in $B$. A *certificate of a graph instance* states $n$, $t$, $p$, the landing costs, the flights as
triples (from, to, duration) with the locations numbered 0 for $C_I$, $1, \dots, n$ for the cities and $n +
1$ for $C_G$, the points $(C_1, M_1), \dots, (C_r, M_r)$ each with a plan, a tree `fastest`, a tree for
each gap $i < r$ and a tree `floor`. Its flight graph has, from $a$ to $b$, the first flight listed for
the pair. The function `GraphCert.check` accepts it when: (0) $p \ge 1$, every flight joins two locations
of the instance, no ordered pair is listed twice, there are as many plans as points, and the points are
strictly increasing in makespan and strictly decreasing in cost; (1) every plan is feasible on the flight
graph, by simulation, with the cost and the makespan of its point; (2) $M_1 = 0$, or the bound of
`fastest` in the box of all plans at the level $M_1 - 1$, computed with all landing costs 0, is at least
1; (3) for every gap $i$, the bound of its tree in the box of all plans at the level $M_{i+1} - 1$ is at
least $C_i$; (4) the bound of `floor` in the box of all plans at the level no time is at least $C_r$.

**Theorem 8.17 (certificates of graph instances, H3).**

* (a) Let every flight of a flight graph $U$ be a flight of a flight graph $U'$ that lasts at most as
  long, and $p \ge 1$. For every tree, every box $B$ and every level, the bound of the tree in $B$ at the
  level on $U'$ is at most the cost of every feasible plan of $U$ in $B$ whose makespan fits the level.
  The bounds `leafBound` and `treeBound` of Theorem 8.15 are these bounds on the flight graph of the
  network, at a level $M$.
* (b) If `GraphCert.check` accepts a certificate, its points are the Pareto front of the feasible plans of
  its flight graph, for its landing costs, $t$ and $p$. Nothing is assumed on the graph, and $p \le t$ is
  not used.

*Lean:* `gWalkBoundOK`, `gWalkBoundOK_spec`, `gFreeBoundOK`, `gFreeBoundOK_spec`, `gRouteBoundOK`,
`gRouteBoundOK_spec`, `gFlightList`, `gWalkTable`, `gPotTable`, `potMax`, `gRouteTable` (PriceCheck.lean);
`FitsLevel`, `fitsLevel_none`, `fitsLevel_some`, `gWalkEnd`, `gWalkEnd_spec`, `gLeafBound`,
`gLeafBound_le`, `gTreeBound`, `gTreeBound_le` (CheckerSplit.lean); `graphOfFlights`,
`FlightGraph.dur_le_self`, `GraphCert`, `GraphCert.graph`, `GraphCert.priceMu`, `GraphCert.headerOK`,
`GraphCert.plansOK`, `GraphCert.gapBound`, `GraphCert.fastestOK`, `GraphCert.floorOK`, `GraphCert.check`,
`GraphCert.gapBound_le`, `GraphCert.le_makespan_of_fastestOK`, `GraphCert.le_cost_of_floorOK`,
`GraphCert.check_sound`, `GraphCert.check_sound_minimal` (CheckerGraph.lean).

*Proof.* (a) By induction on the tree, as Theorem 8.15(a). For a leaf whose bound is not 0, the tests
give a route bound of $U'$, hence of $U$, $q \ge 1$, a $hi_x$ for every city with a positive charge, and:
at a level $M$, a walk bound of $U'$ up to $M$ for the charged weights, whose value at $(M, C_G)$ is the
end $v$; it is a walk bound up to every $m \le M$, with $v \le V(m, C_G)$ by waiting; at the level no
time, a walk bound without time, which is a walk bound up to every $m$ with the value $v$ at $(m, C_G)$.
In both cases, for $m$ the makespan of a feasible plan of $U$ in $B$ that fits the level, this is a walk
bound of $U$ up to $m$ (Proposition 8.16(a)), and Proposition 8.14(b) on $U$ gives the bound; if $v =
+\infty$ no such plan exists, as $p \ge 1$. A branch is as in Theorem 8.15(a): the number of landings of
a plan in the city is at most $k$ or at least $k + 1$. The last claim is the definition of `leafBound`
and `treeBound`, with $U' = U_{N'}$ and Proposition 3.8(b) for the two networks.

(b) Theorem 8.1 for the points of the feasible plans of the flight graph $U$ of the certificate.
Obligation (1): a plan that the simulation accepts is feasible on $U$ (`gFeasible_of_planOKDur`), and
its cost and makespan are tested. Obligation (2): let a feasible plan have makespan below $M_1$; then
$M_1 \ge 1$ and the makespan fits the level $M_1 - 1$, so by (a), with the landing costs 0 and $U' = U$,
the bound of `fastest` is at most the cost of the plan for these costs, which is 0: it is not at least
1. Obligation (3): a feasible plan of makespan below $M_{i+1}$ fits the level $M_{i+1} - 1$, and by (a)
costs at least the bound of the tree of the gap, which is at least $C_i$. Obligation (4): every makespan
fits the level no time, so by (a) every feasible plan costs at least the bound of `floor`, which is at
least $C_r$. $p \ge 1$ is test (0). $\square$

A tree with one leaf and no charge is a price bound (Proposition 3.8), so a certificate of a graph
instance has one kind of bound. The two closed forms of the other formats are gone: on a flight graph a
plane may reach $C_G$ without landing in a city, so the last cost is not $s\,c_{\min}$, and the shortest
route may cross several cities, so the fastest point is not bounded by $W$. Completeness is not claimed:
the price bound drops the times of the passengers, and the level no time those of the planes too. The
dynamic programs are written with folds over lists, which the kernel evaluates. No reader of a file
exists for these certificates: `zeno-check` and `zeno check` read formats v1 and v2 only.

**Example 8.18 (four certificates of graph instances).** For each of the four instances below, the kernel
evaluates `GraphCert.check` on a certificate to `true`, so by Theorem 8.17(b) the list is the Pareto front
of all its feasible plans.

* (a) The path $C_I$–$a$–$b$–$C_G$ of Example 5.9 (durations 1, 2, 1 in both directions, $c_a = c_b =
  1$), $t = 3$, $p = 2$: the front is $\{(8, 8)\}$.
* (b) Two cities $a, b$ with the two-way flights $C_I$–$a$ (duration 1), $C_I$–$b$ (2), $b$–$C_G$ (1) and
  the one-way flight $a \to C_G$ (1), $c_a = 3$, $c_b = 1$, $t = 2$, $p = 1$: the front is $\{(7, 7), (5,
  8), (3, 9)\}$.
* (c) One city $a$ with the two-way flights $C_I$–$a$ (1), $a$–$C_G$ (1) and $C_I$–$C_G$ (3), $c_a = 2$, $t
  = 3$, $p = 2$: the front is $\{(8, 4), (4, 5), (2, 8), (0, 9)\}$.
* (d) Four cities with the two-way flights $C_I$–1 (1), $C_I$–2 (3), 1–2 (3), 1–4 (1), 1–$C_G$ (2),
  2–$C_G$ (3), 3–4 (3) and the one-way flight $C_I \to C_G$ (6), costs $(3, 5, 0, 1)$, $t = 2$, $p = 1$:
  the front is $\{(9, 9), (6, 12), (3, 15)\}$. The tree of its first gap has one branch, on the landings
  in city 1 (at most 2, or at least 3); the other bounds of the four certificates are trees with one leaf
  and no charge.

*Lean:* `GraphCerts.Path.cert`, `GraphCerts.Path.cert_check`, `GraphCerts.Path.front`,
`GraphCerts.Path.mem_front_iff`, `GraphCerts.OneWay.cert`, `GraphCerts.OneWay.cert_check`,
`GraphCerts.OneWay.front`, `GraphCerts.OneWay.mem_front_iff`, `GraphCerts.HubFlight.cert`,
`GraphCerts.HubFlight.cert_check`, `GraphCerts.HubFlight.front`, `GraphCerts.HubFlight.mem_front_iff`,
`GraphCerts.Split.cert`, `GraphCerts.Split.cert_check`, `GraphCerts.Split.front`,
`GraphCerts.Split.mem_front_iff` (GraphCerts.lean).

*Proof.* The kernel reduces `GraphCert.check` on each certificate to `true` (`decide +kernel`): it
simulates the plans and runs the dynamic programs of every leaf. Theorem 8.17(b) concludes. $\square$

The plans come from a flow model and the prices and the tree from a linear program, outside Lean; only
the certificates are verified. In (a) the path has one point: every way of a plane lands in both cities.
The metric closure of the path has a flight $C_I \to b$ and a plan of cost 5 and makespan 8
(`doc/theory/general-graphs.md`, Example 3.2), so its bounds do not certify $(8, 8)$: a certificate of a
graph instance is verified on the graph, not on a clique derived from it.

*Case splits on the flights.* On a flight graph the number of times a plan flies a given flight is
another natural number that every plan has. For a plan $P$ and locations $a, b$, let $F_{ab}(P)$ be the
number of legs of $P$, over all its planes, from $a$ to $b$. A list $E$ of *charged flights* is a list of
triples $(a, b, \kappa)$ with $a, b$ locations and $\kappa \in \mathbb Z$; a pair may be listed more than
once, and its charges then add up.

**Proposition 8.19 (price bound with charges on the flights).** Let $U$ be a flight graph with landing
costs $c$, $t$ passengers and $p$ planes, and fix a level $M$, prices $\mu(a, b) \in \mathbb N$, a
denominator $q \in \mathbb N$, a charge $\lambda_x \in \mathbb Z$ for every city $x$ and a list $E$ of
charged flights. The weight of a flight $a \to b$ is
$$w_{\lambda, E}(a, b) = q\,c(b) - \mu(a, b) + \lambda_b + \sum_{(a, b, \kappa) \in E} \kappa,$$
with $c(b) = \lambda_b = 0$ at a hub, the sum over the entries of $E$ that name the pair $(a, b)$.
Nothing is assumed on $U$, on the signs of the charges or on $E$.

(a) Let $V$ be a walk bound of $U$ up to $M$ for the weights $w_{\lambda, E}$, $\rho$ a route bound of $U$
for $\mu$, and $v$ an integer with $v \le V(M, C_G)$. Every feasible plan $P$ of $U$ with cost $C$ and
makespan at most $M$ satisfies
$$p\,v + t\,\rho(C_G) \le q\,C + \sum_x \lambda_x\,L_x(P) + \sum_{(a, b, \kappa) \in E} \kappa\,F_{ab}(P).$$

(b) A *box on the flights* gives every ordered pair of locations $(a, b)$ a range: a natural number
$lo_{ab}$ and, possibly, a natural number $hi_{ab}$; a plan is in it if $lo_{ab} \le F_{ab}(P)$ for every
pair, and $F_{ab}(P) \le hi_{ab}$ for every pair that has a $hi_{ab}$. Let $B$ be a box on the landings
as in Proposition 8.14(b), in which every city with $\lambda_x > 0$ has a $hi_x$, and $F$ a box on the
flights in which every entry $(a, b, \kappa)$ of $E$ with $\kappa > 0$ has a $hi_{ab}$. Let $k_x$ be as in
Proposition 8.14(b), and for an entry $e = (a, b, \kappa)$ let $k_e = hi_{ab}$ if $\kappa > 0$ and $k_e =
lo_{ab}$ if $\kappa < 0$ (any value if $\kappa = 0$). Under the hypotheses of (a), every feasible plan of
$U$ in $B$ and in $F$ with cost $C$ and makespan at most $M$ satisfies
$$p\,v + t\,\rho(C_G) - \sum_x \lambda_x\,k_x - \sum_{e = (a, b, \kappa) \in E} \kappa\,k_e \le q\,C.$$

(c) For a network $N$, (a) and (b) hold for its feasible plans with walk bounds and route bounds of $N$:
the case $U = U_N$. With $E$ empty, (a) and (b) are Propositions 8.14(a) and 8.14(b) on $U$ (Proposition
8.16(a)).

*Lean:* `legFlies`, `flightCount`, `flightCharge`, `flightWeight`, `flightWeight_nil`, `flightCharge_leg`,
`sum_legWeight_flightWeight`, `sum_list_sum_comm`, `GFeasible.price_bound_flights`,
`Feasible.price_bound_flights`, `FlightBox`, `FlightBox.all`, `InFBox`, `inFBox_all`, `fboxEnd`,
`fchargeSideOK`, `sum_fcharge_le`, `GFeasible.price_bound_flights_of_mem`,
`Feasible.price_bound_flights_of_mem` (LandingBound.lean).

*Proof.* (a) As Proposition 8.14(a). The walk accounting does not read the weights: the legs of every
plane, a route from $C_I$ at time 0 that ends in $C_G$ by $M$, weigh at least $V(M, C_G) \ge v$ in total
(Proposition 8.16(a)). The weight of a leg from $a$ to $b$ is $q$ times its landing cost, minus its price,
plus $\lambda_x$ if it lands in a city $x$, plus $\kappa$ for every entry $(a', b', \kappa)$ of $E$ with
$(a', b') = (a, b)$, that is, $\sum_{(a', b', \kappa) \in E} \kappa\,[a' = a,\ b' = b]$
(`flightCharge_leg`). Summing over the legs of a plane and then over the planes, and exchanging the sum
over the planes with the sum over $E$, $p\,v \le q\,C - \Pi + \sum_x \lambda_x\,L_x(P) + \sum_{(a, b, \kappa)
\in E} \kappa\,F_{ab}(P)$, where $\Pi$ is the sum of the prices of all the legs. The route accounting reads
the prices only: $\Pi \ge t\,\rho(C_G)$. (b) For a plan in the boxes, $\lambda_x\,L_x(P) \le \lambda_x\,k_x$
for every city, as in Proposition 8.14(b), and $\kappa\,F_{ab}(P) \le \kappa\,k_e$ for every entry, by the
same three cases on the sign of $\kappa$; summing, with (a). (c) A network has the flights, the walk
bounds, the route bounds and the feasible plans of its flight graph (Proposition 8.16(a)). With $E$ empty
the weights are those of Proposition 8.14 (`flightWeight_nil`) and the last sums are 0: in Lean,
`GFeasible.price_bound_landings` is derived from `GFeasible.price_bound_flights` this way. $\square$

The charges on the landings are a case of the charges on the flights: $L_x(P) = \sum_a F_{ax}(P)$, so
charging every flight into $x$ with $\lambda_x$ is charging the landings in $x$. They are kept apart
because a box on the landings is not a box on the flights. As for Proposition 8.14, (a) is the Lagrangian
bound of Proposition 3.8 with one more multiplier per charged flight, on the row that counts its legs:
for boxes, the best bound of (b) over the prices and the charges is the optimum of the linear program of
Proposition 3.8 with the rows $lo_x \le L_x \le hi_x$ and $lo_{ab} \le F_{ab} \le hi_{ab}$. A pair that is
not a flight of $U$ may be charged: no feasible plan flies it, so $F_{ab}(P) = 0$, and its charge changes
no weight of a flight.

*Trees with case splits on the flights.* The trees of Theorem 8.15 have two more kinds of node, numbered
by `Loc.code` (0 for $C_I$, $i$ for the city $i$, $n + 1$ for $C_G$): a *charged leaf*, which states a
denominator $q$, charges on the cities, a list of charged flights $(i, j, \kappa)$ and prices, and a
*branch on a flight*, which states two numbers $i, j$, a natural number $k$ and two trees, the low one and
the high one. The bound of a tree is now taken in a box $B$ on the landings and a box $F$ on the flights,
at a level, on a flight graph $U'$. A leaf and a branch on a city are as in Theorems 8.15 and 8.17 and do
not read $F$. A charged leaf whose list names a number that is no location has the bound 0; otherwise its
bound is that of a leaf of Theorem 8.17 with the weights $w_{\lambda, E}$, the term $\sum_{e \in E}
\kappa\,k_e$ subtracted as well, and the bound 0 also if an entry with a positive charge has no $hi_{ab}$
in $F$. A branch on a flight whose numbers name locations $a, b$ has the smaller of the bound of the low
tree in $B$ and in $F$ with $hi_{ab}$ replaced by $\min(hi_{ab}, k)$ ($k$ if the pair had none), and of the
bound of the high tree in $B$ and in $F$ with $lo_{ab}$ replaced by $\max(lo_{ab}, k + 1)$; if a number
names no location, the bound is 0. The bound of a tree in a box $B$, as Theorems 8.15 and 8.17 use it, is
its bound in $B$ and in the box on the flights of all plans ($lo_{ab} = 0$, no $hi_{ab}$). On a tree
without the two new kinds of node, the bound is the one of Theorems 8.15 and 8.17, computed by the same
expressions.

**Theorem 8.20 (trees with case splits on the flights, H3).**

* (a) Let every flight of a flight graph $U$ be a flight of a flight graph $U'$ that lasts at most as
  long, and $p \ge 1$. For every tree, with or without the two new kinds of node, every box $B$ on the
  landings, every box $F$ on the flights and every level, the bound of the tree in $B$ and $F$ at the
  level on $U'$ is at most the cost of every feasible plan of $U$ in $B$ and in $F$ whose makespan fits
  the level.
* (b) Theorems 8.15(a), 8.15(c), 8.17(a) and 8.17(b) hold, with the same statements, for the trees with
  the two new kinds of node: if `CentralCert.checkSplit` accepts a certificate of format v2, or
  `GraphCert.check` a certificate of a graph instance, whose trees use them, the conclusions of
  Theorem 8.15(c) and of Theorem 8.17(b) hold.
* (c) On a certificate whose trees do not use them, the bounds, and so the verdicts of both checkers, are
  those of Theorems 8.15 and 8.17.

*Lean:* `SplitTree.fleaf`, `SplitTree.fbranch` (CheckerV2.lean); `FlightBox.atMost`, `FlightBox.atLeast`,
`InFBox.atMost`, `InFBox.atLeast`, `Loc.ofCode?`, `fchargeLocs`, `gLeafBoundF`, `gLeafBoundF_le`,
`gTreeBoundF`, `gTreeBoundF_le`, `gTreeBound`, `gTreeBound_leaf`, `gTreeBound_branch`, `gTreeBound_le`,
`treeBound_le`,
`CentralCert.checkSplit_sound_listed` (CheckerSplit.lean); `GraphCert.check_sound` (CheckerGraph.lean).

*Proof.* (a) By induction on the tree. A leaf and a branch on a city are as in Theorem 8.17(a), and keep
$F$. For a charged leaf whose bound is not 0, the tests give a route bound of $U'$, hence of $U$, $q \ge 1$,
a $hi_x$ for every city and a $hi_{ab}$ for every entry with a positive charge, and a walk bound of $U'$
for the weights $w_{\lambda, E}$ (at a level $M$, up to $M$; at the level no time, without time), which is
a walk bound of $U$ up to the makespan of the plan, as in Theorem 8.17(a); Proposition 8.19(b) gives the
bound, rounded up as in Proposition 8.14(b), and if $v = +\infty$ no such plan exists, as $p \ge 1$. For a
branch on the flight $a \to b$ at $k$: $F_{ab}(P)$ is a natural number, so $F_{ab}(P) \le k$ or $F_{ab}(P)
\ge k + 1$, and $P$ is in the boxes of the low tree or in those of the high tree; by induction the bound
of that tree is at most the cost of $P$, and so is the smaller of the two. Nothing is used of the list
of charged flights but its decoding into locations, and nothing of $a, b$ but that they are locations: a
branch on a pair that is not a flight is sound, its low case holds every plan for $k \ge 0$. (b) Every plan
is in the box on the flights of all plans (`inFBox_all`), so (a) gives Theorems 8.15(a) and 8.17(a) for the
extended trees; the proofs of 8.15(c) and 8.17(b) use the trees only through them. (c) A leaf and a branch on
a city do not read $F$ and pass it unchanged to their subtrees, so the bound in $B$ and in the box on the
flights of all plans satisfies the two equations that define the bound of Theorems 8.15 and 8.17 on a
leaf and on a branch on a city (`gTreeBound_leaf`, `gTreeBound_branch`); by induction on the tree the two
bounds are equal on every tree without the new kinds. $\square$

The two new kinds of node are terms of `SplitTree` and the checkers evaluate them; the readers of
`zeno-check` do not read them yet. The proposed text is `fbranch <from> <to> <k> <tree> <tree>`, and
`fleaf <q> <m> (<city> <charge>)^m <f> (<from> <to> <charge>)^f <k> (<from> <to> <price>)^k`, a `leaf`
with the block of charged flights between the charges and the prices, the locations numbered as in the
prices. As for the cities, the checker tests nothing for the cover: a branch may repeat a flight, a case
may be empty, and its leaf must still verify.

**Example 8.21 (a gap that no case split on the landings closes).** Three cities with the two-way flights
$C_I$–1 (duration 4), $C_I$–3 (2), $C_I$–$C_G$ (6), 1–2 (4), 1–$C_G$ (3), 2–3 (2), 3–$C_G$ (1), costs
$(1, 9, 8)$, $t = 4$, $p = 2$. The kernel evaluates `GraphCert.check` on a certificate to `true`, so by
Theorem 8.17(b), with Theorem 8.20(b) for its trees, the Pareto front of all its feasible plans is
$\{(48, 9), (40, 11), (32, 12), (16, 15), (0, 18)\}$. The tree of the gap below $(16, 15)$, at the level
14 against the cost 32, branches on the number of flights $C_I \to 1$: at most 0, a charged leaf with the
charge $14$ on $C_I \to 1$ (its bound is 32); at least 1, a branch on the landings in city 1: at most 1, a
charged leaf with $\lambda_1 = 15$ and the charge $-16$ on $C_I \to 1$ (bound 33), at least 2, a leaf with
$\lambda_1 = -9$ (bound 34). Every leaf has $q = 1$. The other bounds of the certificate are trees with one
leaf and no charge.

*Lean:* `GraphCerts.FlightSplit.cert`, `GraphCerts.FlightSplit.cert_check`, `GraphCerts.FlightSplit.front`
(GraphCerts.lean).

*Proof.* The kernel reduces `GraphCert.check` on the certificate to `true` (`decide +kernel`). Theorem
8.17(b) concludes. $\square$

The instance is the one gap of sample 2 of `doc/theory/graph-certificates.md` (§6) that no tree of case
splits on the landings closed: the linear program of Proposition 3.8 gives 25 there, and the branch and
bound on the landings stops at a fractional plan with whole numbers of landings, still at 25. The plans,
the prices, the charges and the tree come from a flow model and from linear programs outside Lean; only
the certificate is verified.

## Changes from revision 2

*Model.* §1 now describes the model that Lean encodes: natural-number durations, times and costs, with
Lemma 1.3 for rational and real times; a complete, directed central table; and the passenger condition
of Definition 1.2, item 3, without the condition that consecutive legs on one plane come later on its
route. The assumption (AΔ-path), event-ordered plans and Statement 1.2 (the PDDL correspondence) are
gone; §1.3 describes the encoding and claims nothing. The hub triangles (H) are new (Definition 1.4,
Lemma 1.5): one converse, Theorem 4.4, replaces the converses under (A1) and under (AΔ).

*Old and new numbers.* Results not listed here were removed (next table).

| Revision 2 | Revision 3 |
|---|---|
| §1.1, §1.2 (Definition (plan)), §1.4, §1.5 | Definitions 1.1, 1.2, 1.4, 1.6 |
| — | Lemma 1.3 (rounding times), Lemma 1.5 (hub triangles) |
| Lemma 1.1 | Lemma 1.7 |
| Definition 2.2 | Definition 2.1 |
| Lemma 2.3 | Lemma 2.2 |
| Lemma 2.4 | Lemma 2.3 (disjoint groups only) |
| Lemma 2.5 | Lemma 2.4 |
| Definition (link forest) | Definition 2.5 |
| Lemma 2.6 | Lemma 2.6 |
| Lemma 2.8 | Lemma 2.7 |
| Lemma 2.1 | Lemma 3.1 (on visits) |
| Lemma 3.1 | Lemma 3.2 (chains) |
| Lemma 3.2 | Lemma 3.3 |
| Lemma 3.3 | Lemma 3.4 |
| Lemma 3.4, and the `relaxed` kind of format v2 | Lemma 3.5 (weight $\min(d, \bar d)$) |
| Proposition 7.10 (a), (b), lower halves | Proposition 3.6 |
| Theorem 4.1 | Theorem 4.1 |
| Lemma 4.6 | Lemma 4.2 |
| Lemma 4.11 | Lemma 4.3 |
| Theorems 4.7 and 4.10, Conjecture 4.10 | Theorem 4.4 (under (H)) |
| Corollaries 4.8 and 4.12, Theorem 4.9 | Theorem 4.5 |
| the remark on Proposition I after Corollary 4.8 | Example 4.6 |
| Example 4.13 | Example 4.7 |
| §5 | Proposition 4.8 |
| Definition 4.2 | Definition 5.1 |
| §6.2 (orders, link matching, the closed form of Lemma 6.3) | Definition 5.2 |
| Theorem 6.9 | Theorem 5.3 |
| Theorem 6.1 | Corollary 5.4 (from Theorem 5.3) |
| Lemma 6.3 | Lemma 5.5 |
| Corollary 6.10 | Corollary 5.6 |
| Proposition 6.5, Conjecture 6.5 | Proposition 5.7 |
| §6.6 (model, reduction) | Definition 5.8 |
| Example 6.11 | Example 5.9 |
| Proposition 6.7, Conjecture 6.7 | Example 5.10 |
| Lemma 7.2 | Lemma 6.1 |
| §7.1, Proposition 7.10 (c), first half | Lemma 6.2 |
| Proposition 7.1 | Proposition 6.3 |
| Proposition 7.3 | Proposition 6.4 (without $U_3$) |
| Proposition 7.9 | Proposition 6.5 |
| the argument of Proposition 6.14 | Proposition 6.6 |
| Theorem 7.5 | Theorem 6.7 |
| Theorem 7.6 | Theorem 6.8 |
| the verified solver | Theorem 6.9 |
| Theorem 8.1 | Theorem 7.1 |
| Proposition 8.2, NP-hard half | Proposition 7.2 |
| Corollary 8.3, and the bounds of Theorem 7.5 | Theorem 7.3 |
| Theorem 9.1 | Theorem 8.1 |
| `Cert.check_sound` | Theorem 8.2 |
| — | Propositions 8.3 (`roles`) and 8.4 (`lagrangian`) |
| Proposition 6.6 | Proposition 8.5 (`balanced`) |
| — | Proposition 8.6 (`search`) |
| the version 2 checker | Theorem 8.7 |
| — | Corollaries 4.9 and 5.11 (family of objectives), added to revision 3 |
| the open question at the end of §6.4 (aligned instances) | Definition 1.8, Lemma 1.9, Theorem 5.12 and Corollary 5.13, added to revision 3 |
| — | Theorem 8.8 (v2 checker, aligned certificates), added to revision 3 |
| — | Proposition 3.7 (work bound), added to revision 3 |
| — | Theorem 8.9 (v2 checker, the work bound), added to revision 3 |
| — | Proposition 3.8 (price bound), added to revision 3 |
| — | Theorem 8.10 (v2 checker, the price bound), added to revision 3 |
| — | Theorem 8.11 (v2 checker, one-plane certificates), added to revision 3 |
| — | Corollary 5.19 (two planes) and Example 5.20 (harmful waiting under (AΔ)), added to revision 3 |
| — | Theorem 5.21 (as many planes as passengers) and Theorem 5.22 (the fastest point when $p$ divides $t$), added to revision 3 |
| — | Proposition 3.9 (the work bound rounded per plane), added to revision 3 |
| — | Theorem 8.13 (v2 checker, the price bound on listed central flights), added to revision 3 |
| — | Proposition 8.14 (price bound with charges on the landings) and Theorem 8.15 (v2 checker, case splits on the landings), added to revision 3 |

Sections: §4.1–§4.6 and §5 of revision 2 are §4; §4.2, §6.1, §6.2 and §6.6 are §5; §7 is §6; §8 is §7;
§9 is §8.

*Removed.*

| Revision 2 | Reason |
|---|---|
| Statement 1.2 | argued, never proved; no theorem, certificate kind or solver step uses it |
| Corollary 2.7 | the link-forest DP allows trees of up to $p$ planes, so no proof needs the cap $q_{\max}$ |
| Lemma 2.9 | used only by removed parts of Proposition 7.10 and by Theorem 10.1 |
| Lemma 4.3 (direct selection) | Corollary 5.4 now follows from Theorem 5.3; no proof of this note uses it |
| Lemma 4.4 (shrinking role configurations) | the same; Theorem 5.3 shrinks inside its proof |
| Lemma 4.5 | used only by the role-route proof of Theorem 4.7, replaced by Theorem 4.4 |
| Lemma 6.2 ($L_{\rm NS}$) | implemented nowhere (revision 2's §6.5 said otherwise); no kept proof uses it |
| Corollary 6.4 | no code, certificate kind or kept proof uses it |
| Lemma 6.8 | event orders leave the model; Theorem 5.3 covers every plan |
| end of §6.2 (plans without an event order) | superseded: Theorem 5.3 holds for every plan |
| Definition 6.17, Proposition 6.18, its claim (d) | computed by search only; no kept result uses them; Example 5.10 defines what it needs |
| Lemma 6.19 | no code, certificate kind or kept proof uses it |
| Propositions 6.12–6.16 | general graphs are kept only for the refutation of Example 5.9, which needs none of them |
| Proposition 7.4 | $U$ and $U_3$ are optimisations of the C++ solver, checked by certificates; the `gadget` kind was never built |
| Lemma 7.7, Proposition 7.8 | the Pareto-set variant is used by no certificate kind, solver step or kept proof |
| Lemmas 9.2 and 9.3 | the `sigma-potential` kind was never built |
| Theorem 10.1, Conjecture 10.2 | no claims about generator families |
| Appendix A | superseded proof of Theorem 4.7 |
| §4.6, the remark on $d'$ | a remark that claimed an unused bound |
| §7.3, "Pairs are not enough" | an unnumbered claim about $U_3$ |
| §0 tables, §6.4, §6.5, §7.7, §10, §11 (evidence), §12 (next steps) | replaced by §0 above; claims outside numbered results; the experiments belong to the paper |

*Clauses dropped from kept results.* Theorem 4.1 no longer says that a plane picks up at most one
passenger. Lemma 2.3 keeps only disjoint groups, Lemma 2.6 drops "at most one edge of each label at each
plane", and Lemma 2.7 drops its parts (a) and (b). Lemma 3.2 extracts chains instead of cleaning
journeys. Lemma 3.3 drops "hence at least $s$ landings". Lemma 3.4 keeps the per-plane form with weight
$e$ and the forms under (S) and (H). Theorem 5.3 bounds the closed form $M_{\rm tmpl}$; Lemma 5.5 keeps
achievability, now exact, and drops the lower bound for other schedules; Corollary 5.6 drops the
event-ordered plans. Proposition 5.7 drops (AΔ-path) and the list of front points. Example 5.9 drops
$\mathcal F_U = \{(8, 8)\}$. Example 5.10 replaces the class bound on plans with shuttles by the
construction of arXiv:2304.14659 as printed. Proposition 6.4 drops $U_3$, Proposition 6.5 drops the
statements on $L$ and on the front, Theorem 6.7 drops the cap $q_{\max}$ and its time and memory bounds
(Theorem 7.3 now counts steps), Proposition 7.2 drops the algorithm for fixed $p$, Theorem 7.1 drops membership in NP,
and the complexity classes move to the remark after Theorem 7.3.

*Stale passages fixed.* Revision 2 placed the solver on the branch `feat/exact-front-solver` and the PDDL
writer in `src/utils.cpp`; the solver is on `master` and the writer is `src/zeno/io.cpp`. It said that
the σ-DP is a C++ method; it is the Lean solver's (Theorem 6.8). Its §6.5 said that the non-symmetric
algorithm uses $L_{\rm NS}$; no code does. Its §9 listed the kinds `gadget` and `sigma-potential`, which
were never built, and said that the checkers accept `forest` gaps under (A1) only; §8 describes the kinds
that exist, and the Lean checker is proved sound for `forest` gaps under (H), so under (A1) and under
(AΔ) (Theorem 8.2). The
`EO` assumption no longer exists, and an unknown assumption is rejected.
