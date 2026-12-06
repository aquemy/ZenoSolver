# MultiZenoTravel on a flight graph: the reduction to the clique, and a direct theorem

*Working paper.* MultiZenoTravel as the note formalises it (`doc/theory/exact-front.md`, "the note", §1) is a
clique: two hubs, $n$ cities, a flight between every hub and every city and between every two cities, no flight
between the hubs. For it, Theorem 5.24 and Corollary 5.25 of the note, which are machine-checked, give the front of
all plans under the triangle inequality (AΔ) when every flight between two different locations lasts at least 1: it
is the front of the *thread configurations* ($r = t - p$ return routes through distinct cities, their flights dealt
to the planes in ordered blocks). (Theorems 5.27 and 5.28 of the note compute the makespan of a configuration and
list the family, Theorem 5.30 allows flights of duration 0 that form no closed walk, and Theorem 5.32 replaces
(AΔ) by what the proof uses of it; they were added to the note while this paper was written, and §4 and §7 say
what they change here. Since then the direct theorem of §4 has been machine-checked: it is Definition 5.34 to
Example 5.39 of the note, and §10 says exactly what the kernel has checked. The family on a flight graph is now
listed and its front computed: Definition 5.40 to Example 5.43 of the note, §10.4.) The question of this paper is the
owner's:

> We have the proof for the clique instance in general; could we somehow prove the general instance for an
> arbitrary graph, either by a reduction as attempted in the original 2023 paper or directly?

A *general instance* is a flight graph (Definition 5.8 of the note): some flights only. The 2023 paper is
arXiv:2304.14659, whose §2.4 reduces a graph to a clique without central flights; Example 5.9 of the note refutes
that reduction.

**Answer.**

* **Directly: yes, and with fewer hypotheses than on the clique.** Every plan on a flight graph $U$ with at least
  as many passengers as planes ($t = p + r$, $r \ge 0$) is weakly dominated by a thread configuration *on $U$*: return routes that are simple paths of $U$ from $C_G$ to $C_I$,
  their flights dealt to the planes in blocks, and between two flights of its block a plane follows a simple path
  of $U$, whose landings are counted (Definition 4.1, Theorem 4.2, Corollary 4.3). The only hypothesis is that
  every flight between two different locations lasts at least 1. The triangle inequality disappears, and so do
  the symmetry of the hub flights and the absence of a flight between the hubs; $U$ may be directed. The proof is
  the proof of Theorem 5.24(b) up to its last step: where that proof replaces the way of a plane by one direct
  flight, which is the only place where it uses (AΔ), the way is kept and its closed parts are removed. The proof
  is written here (§4) and **is machine-checked** (§10; Theorems 5.35 and 5.36 and Corollary 5.37 of the note),
  for $t = p + r$, under the weaker hypothesis of Remark 4.6; the sentence on the existence of a plan in
  Corollary 4.3 is not, and its count is machine-checked in another form (Theorem 5.45 of the note, §10.5). Theorem 5.24(b) is the case of a clique under (AΔ) (Corollary
  4.4, machine-checked too).
* **By reduction, for the makespan: yes.** With costs 0, the least makespan of $U$, and the set of its makespans,
  are those of its *metric closure*, the clique on the same locations whose flight $a \to b$ lasts the
  shortest-route distance of $U$ (Proposition 2.2). If $U$ is undirected, connected and without hub flight, the
  closure is a network of the note that satisfies (AΔ), and the machine-checked Theorem 5.24 applies to it
  (Corollary 2.3).
* **By reduction, with landing costs: no, in the model of the note.** The closure is a relaxation (its front is
  weakly below that of $U$) and it is strict on the path with two cities, one plane and one passenger (Example
  3.2). It is exact when every closure flight has a shortest route whose inner landings are free (Proposition
  3.3). With a cost per flight, which the model of the note has not, a graph whose flights are shortest routes
  reduces to a metric clique on the same locations (Proposition 6.4), but the clique theorem does not hold there:
  its configurations with direct ways miss the front (Example 6.5). In general no clique with one flight per
  ordered pair is both exact and metric (Example 6.1). A clique on which the clique theorem holds needs several
  flights per pair with a cost per flight; the statement is then Theorem 4.2 in other words (Proposition 6.3),
  and the model of the note would change at its root.

**What is and is not proved.** §§2, 3 and 6 are proved on paper and not machine-checked. §4 is machine-checked
(Theorem 4.2, Corollary 4.3 without its count and its last sentence, Corollary 4.4, Remarks 4.6 and 4.7; §10).
No statement rests on a computation. The computations of §5 check the statements on small graphs (2 to 6 cities):
they found **no miss** — no least makespan and no point of a front of the flow model without a thread configuration
on the graph, and no configuration better than the flow model. They are evidence, not proofs.

## 0. Summary

| Result | Hypotheses | Status |
|---|---|---|
| Proposition 2.2: a plan of $U$ gives a plan of the closure with the same landings, no later; a plan of the closure gives a plan of $U$ with the same makespan and more landings | no hub flight | proved on paper; checked on 552 least makespans |
| Corollary 2.3: with costs 0, the least makespan of $U$ is that of the thread configurations of its closure (Theorem 5.24 of the note) | the same, $U$ undirected and connected | proved on paper from a machine-checked theorem |
| Proposition 3.1, Example 3.2: with costs the closure is a relaxation, strict on the path with two cities, $t = p = 1$ | no hub flight | proved; computed |
| Proposition 3.3: the closure is exact when every closure flight has a shortest route with free inner landings | no hub flight; $c \ge 0$ | proved on paper; checked on 60 cases |
| Definition 4.1: thread configurations on a flight graph | — | definition |
| Theorem 4.2(a): a configuration with a timetable is a plan | none | **machine-checked** (Theorem 5.35 of the note, `GThreadConfig.exists_plan`; §10); 1,000 random configurations simulated |
| Theorem 4.2(b): every plan with $t = p + r$ is weakly dominated by a configuration on $U$, whose flights are among the plan's legs | flights at least 1; $c \ge 0$ | **machine-checked** with "landings among the plan's landings" (Theorem 5.36 of the note, `GFeasible.exists_gThreadConfig`, under the weaker hypothesis of Remark 4.6); "flights among the plan's legs" is proved on paper only; checked on 670 least makespans, 698 points of fronts, 4,629 reduced plans |
| Corollary 4.3: the front of $U$ for $t = p + r$ is the Pareto set of a finite list | the same | **machine-checked**: $\mathcal F_U = \mathrm{Min}\,\mathcal T_U$ and its forms (Corollary 5.37 of the note), and the finite list with the front computed from it (Theorem 5.42 of the note, §10.4), and a bound on its length (Theorem 5.45 of the note, §10.5); "a plan exists iff" and the bound $\sigma_n$ on the simple paths are proved on paper only |
| Corollary 4.4: Theorem 5.24(b) of the note is the case of a network under (AΔ) | — | **machine-checked** (Corollary 5.38 of the note, `GThreadConfig.exists_threadConfig`), under (W) of Theorem 5.32 |
| The reduction $f$ of arXiv:2304.14659 §2.4 | — | false (Example 5.9 of the note); its front is above that of $U$ at 4 of 192 cases, never below |
| A clique with one flight per pair and a cost per flight, exact and metric | — | impossible on Example 6.1 (by hand and by enumeration of the 256 cliques) |
| Proposition 6.2: the clique of the cheapest paths is exact (and not metric) | no hub flight; $c \ge 0$ | proved on paper; checked on 129 cases |
| Proposition 6.4: the clique of the fastest paths, with a cost per flight, is exact and metric | no hub flight; $c \ge 0$; every flight of $U$ a shortest route | proved on paper; checked on 123 cases |
| on that clique the configurations with direct ways give the front | — | false (Example 6.5) |
| Proposition 6.3: the clique of all simple paths, with a cost per flight | flights at least 1 | exact, with direct ways; it is Theorem 4.2 in other words |

## 1. The problem on a flight graph

**Definition 1.1 (flight graphs; Definition 5.8 of the note).** A *flight graph* $U$ has the hubs $C_I$ and $C_G$,
the cities $1, \dots, n$, for every ordered pair $(a, b)$ of locations at most one *flight* $a \to b$, of duration
$\mathrm{dur}_U(a, b) \in \mathbb N$, and a landing cost $c_i \in \mathbb N$ for every city; landing in a hub is
free. There are $p$ planes of capacity one and $t$ passengers, all in $C_I$ at time 0. Plans, feasibility, cost and
makespan are those of Definition 1.2 of the note with the flights of $U$: a leg is a flight of $U$ and lasts its
duration; a plane flies a route from $C_I$ at time 0 that ends in $C_G$; the legs that carry a passenger form a
route from $C_I$ at time 0 that ends in $C_G$; waiting is free and implicit; the cost is that of the landings of
the planes. $\mathcal A_U$ is the set of the points (cost, makespan) of the feasible plans, $\mathcal F_U$ the set
of its minimal points, and $F_U(M)$ the least cost of a plan of makespan at most $M$.

*Lean:* `FlightGraph`, `GFlies`, `GFeasible`, `gAchievable` (`lean/ZenoFront/Extensions/Graph.lean`).

What the definition allows, and what this paper assumes:

| | Definition 1.1 | This paper |
|---|---|---|
| direction | a flight $a \to b$ without the flight $b \to a$, or with another duration | allowed. *Undirected*: $\mathrm{dur}_U(a, b) = \mathrm{dur}_U(b, a)$ whenever one exists (`FlightGraph.Undirected`) |
| flights between the hubs | allowed | allowed in §4. *No hub flight*: neither $C_I \to C_G$ nor $C_G \to C_I$ (`FlightGraph.NoHubFlight`), assumed in §§2, 3 |
| flights $a \to a$ | allowed | ignored: a leg from a location to itself can be deleted from a plan, which ends no later and loses a landing |
| durations | natural numbers, 0 included | **(P): every flight between two different locations lasts at least 1**, wherever a result says so. Zero durations are not tested; Remark 4.6 says what the proof gives for them |
| landing costs | natural numbers, on cities | the same; nonnegative costs are what makes "landings among the plan's" a domination |
| connectivity | none | none in §4. With $1 \le p \le t$, a plan exists iff $C_G$ can be reached from $C_I$ and, when $t > p$, $C_I$ from $C_G$ (Corollary 4.3). *Connected* (§2): every location can be reached from every other |

$\delta(a, b)$ is the least duration of a route of $U$ from $a$ to $b$ ($\infty$ if there is none, 0 if $a = b$).
A *simple path* is a route that visits no location twice; it may pass through a hub. For a path $W$, $|W|$ is its
duration. A plan $\pi'$ *weakly dominates* $\pi$ if its cost and its makespan are at most those of $\pi$.

A network of Definition 1.1 of the note ("a network") is the flight graph with every flight but those between the
hubs, in which $C_I \to x$ and $x \to C_I$ last $d_x$ and $x \to C_G$ and $C_G \to x$ last $\bar d_x$.

**What a reduction to the clique may change.** A *reduction* maps a flight graph $U$, with its costs, to a network
$N$ with costs, for the same $t$ and $p$, so that $\mathcal F_U = \mathcal F_N$ (or, for the makespan, so that the
least makespans are equal), with a translation of the plans in both directions. It may change the cities, the
durations and the costs. It may not change the model: one flight per ordered pair, costs on landings, hub flights
with one duration in both directions, no flight between the hubs. And it is useful only if $N$ satisfies the
hypotheses of a theorem on networks: (AΔ) and (P) for Theorem 5.24. §6 says what a reduction gains if the model
may change too.

## 2. Reduction by metric closure: the makespan

**Definition 2.1 (metric closure).** Let $U$ be a flight graph. Its *closure* $\bar U$ has the locations and the
costs of $U$ and, for all different locations $a, b$ with $\delta(a, b) < \infty$ that are not the two hubs, the
flight $a \to b$ of duration $\delta(a, b)$.

A flight of the closure stands for a shortest route of $U$, which may pass through a hub. The closure hides one
thing: the landings of that route (§3).

**Proposition 2.2 (the closure and the plans).** Let $U$ be a flight graph without hub flight.

* (a) Every feasible plan of $U$ without leg from a location to itself (such legs can be deleted, §1) gives a
  feasible plan of $\bar U$ with the same planes and passengers, the same legs as origins, destinations and
  departures, hence the same landings and the same cost, in which every leg arrives no later; its makespan is at
  most that of the plan.
* (b) Every feasible plan of $\bar U$ gives a feasible plan of $U$ with the same makespan, whose landings are those
  of the plan and, for every leg $a \to b$, the inner locations of one shortest route of $U$ from $a$ to $b$.
* (c) So $F_{\bar U}(M) \le F_U(M)$ for every $M$, and, **when every cost is 0, $U$ and $\bar U$ have the same
  least makespan and the same set of makespans.**

*Proof.* (a) A leg $a \to b$ of the plan has $a \ne b$, and $a$, $b$ are not the two hubs; $\delta(a, b)$ is at most its duration. Replace the leg by the flight $a \to b$ of
$\bar U$ with the same departure: it arrives no later. The legs of a plane, and the legs of a passenger in the
order of its route, leave where the previous one arrives, no earlier than it now arrives: they are routes with the
same ends. A leg carries the same passenger. (b) Choose a shortest route of $U$ for every flight of $\bar U$.
Replace a leg $a \to b$ of the plan by the legs of the chosen route, each leaving when the previous one arrives,
all carrying the passenger of the leg: they are flights of $U$, they start when the leg does and end when it does.
Routes stay routes with the same ends and the same end times. A passenger may pass through a hub inside such a
route: Definition 1.2 of the note asks only that its legs form a route from $C_I$ that ends in $C_G$. (c) The
inequality is (a). With costs 0, (a) and (b) say that $U$ has a plan of makespan at most $M$ iff $\bar U$ has one.
In a flight graph a plan of makespan $M$ gives a plan of makespan $M + 1$ (leave every leg one unit later), so the
set of the makespans is $\{M : M \ge M^*\}$ in both. $\square$

**Corollary 2.3 (the least makespan by Theorem 5.24).** Let $U$ be an undirected, connected flight graph without
hub flight that satisfies (P). Then $\bar U$ is the flight graph of the network $N_U$ with $d_x = \delta(C_I, x)$,
$\bar d_x = \delta(x, C_G)$ and $d_c(x, y) = \delta(x, y)$ (the flights $x \to x$ of the network apart), which
satisfies (AΔ) and (P). So, for $p$ planes and $t = p + r$ passengers, the least makespan of $U$ is the least
latest arrival of a thread configuration of $N_U$ with a timetable (Definition 5.23 of the note).

*Proof.* $\delta$ is finite and symmetric, at least 1 between different locations, and satisfies the triangle
inequality, which is (AΔ) for $N_U$ (in (AΔ) the flights $x \to x$ are free). A plan of $N_U$ without leg $x \to
x$ is a plan of $\bar U$, and such legs can be deleted. By Proposition 2.2(c) the least makespan of $U$ is that of
$N_U$; by Theorem 5.24 of the note it is the least latest arrival of a thread configuration of $N_U$: part (a)
makes a configuration a plan, part (b) gives every plan a configuration that ends no later. $\square$

The corollary rests on a machine-checked theorem and on Proposition 2.2, which is on paper.

**What breaks the corollary, and what does not.**

* *Directed graphs.* Proposition 2.2 holds, but $\delta(C_I, x) \ne \delta(x, C_I)$ in general: $\bar U$ is not a
  network of the note, whose hub flights have one duration, and Theorem 5.24 does not apply as stated. Theorem 4.2
  below does (Example 2.4).
* *A hub flight.* The closure has no flight between the hubs, and a network has none: a leg $C_I \to C_G$ of a
  plan of $U$ has no image, and Proposition 2.2(a) fails when the hub flight is shorter than every route through a
  city. Theorem 4.2 covers such a graph (Example 4.5).
* *A route through a hub.* Harmless: Proposition 2.2(b).
* *Zero durations.* The closure may then have a flight of duration 0 between two different locations, and (P)
  fails for $N_U$. Not covered.
* *A graph that is not connected.* A city that cannot be reached from $C_I$ is never visited and can be deleted.
  In an undirected graph where $C_G$ can be reached from $C_I$, the remaining graph is connected.

**Example 2.4 (a directed graph).** Cities 1, 2; flights $C_I \to 1$ (1), $1 \to C_G$ (1), $C_G \to 2$ (1), $2 \to
C_I$ (3), $1 \to 2$ and $2 \to 1$ (2). Here $\delta(C_I, 2) = 3 = \delta(2, C_I)$ but $\delta(C_I, 1) = 1$ and
$\delta(1, C_I) = 5$. For $(t, p) = (2, 1)$, $(3, 1)$, $(3, 2)$ the least makespans are 8, 14 and 8 in $U$ and in
$\bar U$ (as a flight graph), and each is the latest arrival of a thread configuration on $U$ with the return route
$C_G \to 2 \to C_I$, none being faster (`examples`).

## 3. With landing costs the closure is a relaxation

**Proposition 3.1.** For every flight graph $U$ without hub flight and every $M$, $F_{\bar U}(M) \le F_U(M)$: every
point of $\mathcal A_U$ is weakly dominated by a point of $\mathcal A_{\bar U}$. This is Proposition 2.2(a).

**Example 3.2 (the closure is strictly below; the smallest graph).** Let $U$ be the path $C_I$–$a$–$b$–$C_G$ of
Example 5.9 of the note: durations 1, 2, 1 in both directions, $c_a = c_b = 1$. With one plane and one passenger
the plane of $U$ lands in $a$ and in $b$: $\mathcal F_U = \{(2, 4)\}$. In $\bar U$ the flight $C_I \to b$ lasts 3
and lands in $b$ only: $\mathcal F_{\bar U} = \{(1, 4)\}$. For $t = 2$, $p = 1$: $(6, 12)$ against $(3, 12)$; for $t
= 3$, $p = 2$: $F_U(8) = 8$ and $F_{\bar U}(8) = 5$. No graph with one city does this: without hub flight,
every route between a hub and the only city is the direct flight, so the graph is its own closure. So two cities,
one plane and one passenger are the least.

**Proposition 3.3 (when the closure is exact).** Let $U$ be a flight graph without hub flight. Call a route
*free inside* if its inner locations are hubs or cities of cost 0. If every two different locations $a, b$, not the
two hubs, with $\delta(a, b) < \infty$ are joined by a shortest route that is free inside, then every feasible plan
of $\bar U$ gives a feasible plan of $U$ with the same cost and the same makespan, and $F_U = F_{\bar U}$,
$\mathcal F_U = \mathcal F_{\bar U}$.

*Proof.* In Proposition 2.2(b) choose the shortest routes free inside: the added landings cost nothing. With
Proposition 2.2(a), $\mathcal A_U$ and $\mathcal A_{\bar U}$ weakly dominate each other. $\square$

The condition says exactly that every flight of $\bar U$ is matched in $U$ by a route of the same duration and
the same cost. Its special cases:

* every cost is 0 (Proposition 2.2(c));
* every two locations joined by a route are joined by a shortest route without inner city: a direct flight, or a
  route through a hub. A network under (AΔ) is the case where $\bar U = U$;
* the costs are positive on a set $S$ of cities only, and every $\delta(a, b)$ is attained by a route that avoids
  $S$ inside: the cities that cost something are never needed to pass through.

Under the condition, if $U$ is also undirected and connected and satisfies (P), Corollary 5.25 of the note gives
the front of $U$ with its costs: it is the front of the thread configurations of $N_U$.

**The condition is sufficient, not necessary.** If it fails at a pair $(a, b)$, the flight $a \to b$ of $\bar U$
is cheaper than every route of $U$ of its duration; whether a front changes depends on whether a plan gains by that
flight.

**Example 3.4.** Let $U$ be $C_I$–$a$–$C_G$ with a pendant city $b$ joined to $a$, every flight lasting 1, $t =
2$, $p = 1$. With $c = (0, 5)$ the condition holds and $F_U = F_{\bar U}$. With $c = (5, 0)$ it fails (every route
from a hub to $b$ lands in $a$) and the fronts differ: $F_U(M) = 15$ for $M \ge 6$, while $F_{\bar U}(8) = 10$
(the plane crosses once through $b$, in 4). With $c = (5, 5)$ it fails too, and $F_U(M) = F_{\bar U}(M) = 15$ at
every level from 6 to 12: crossing through $b$ costs as much as through $a$ and lasts longer. §5.3 counts the
cases.

## 4. A direct theorem: thread configurations on a flight graph

**Definition 4.1 (thread configurations on a flight graph).** Let $U$ be a flight graph and $p, r \ge 0$. A *thread
configuration on $U$* for $p$ planes and $r$ *return routes* consists of

* for every route $k < r$, a simple path of $U$ from $C_G$ to $C_I$: $C_G = y^k_0 \to y^k_1 \to \dots \to
  y^k_{m_k} = C_I$, $m_k \ge 1$. Its *flights* are $e^k_i = (y^k_{i-1} \to y^k_i)$, $1 \le i \le m_k$, of durations
  $\ell^k_i$. The flights of two routes are different flights, even with the same origin and destination;
* for every plane, its *block*: a list of flights, those it flies, in order; every flight of every route is in
  exactly one block, once;
* for every plane, with the block $(f_1, \dots, f_j)$, its *ways* $W_0, \dots, W_j$: $W_i$ is a simple path of $U$
  from the destination of $f_i$ (from $C_I$ for $i = 0$) to the origin of $f_{i+1}$ (to $C_G$ for $i = j$); it has
  no flight if these are the same location.

With $o(f)$ and $v(f)$ the origin and the destination of a flight $f$, a *timetable* gives every flight a departure
$\mathrm{dep}(f) \in \mathbb N$ such that, for every block,
$$|W_0| \le \mathrm{dep}(f_1), \qquad \mathrm{dep}(f_i) + \ell(f_i) + |W_i| \le \mathrm{dep}(f_{i+1}) \quad (1 \le i
< j),$$
and, for every route, $\mathrm{dep}(e^k_{i+1}) \le \mathrm{dep}(e^k_i) + \ell^k_i$ for $1 \le i < m_k$. The plane
of the block arrives in $C_G$ at $\mathrm{dep}(f_j) + \ell(f_j) + |W_j|$, and a plane with an empty block at
$|W_0|$. The *latest arrival* of a timetable is the latest of these; the *makespan* of the configuration is the
least latest arrival over its timetables ($\infty$ if it has none). Its *flights* are those of its routes and of its
ways, its *landings* are their destinations that are cities, and its *cost* is that of its landings.
$\mathcal T_U$ is the set of the points (cost, latest arrival) of the thread configurations on $U$ with a
timetable.

The timetables are the solutions of a system of difference constraints, so the makespan, when finite, is attained
by the earliest timetable and is the largest weight of a walk of the precedence graph of Definition 5.26 of the
note, with $|W_i|$ in place of $h$. The part of Theorem 5.27 of the note that computes it is stated in Lean for any
list of arcs (`Threads/LongestPath.lean`) and applies as it is.

*Against Definition 5.23 of the note.* On a network, a thread configuration of the note is one of Definition 4.1
whose ways are: no flight, one direct flight, or the two flights $C_I \to z \to C_G$. Three things are new. A way is
any simple path of $U$, and its inner landings are counted. A route may be the single flight $C_G \to C_I$, if $U$
has it. A way may pass through a hub (a route cannot: its locations are distinct, so its inner ones are cities).

**Theorem 4.2 (thread configurations and plans on a flight graph).** Let $U$ be a flight graph, $p, r \ge 0$ and
$t = p + r$.

* (a) A thread configuration on $U$ with a timetable is flown by a feasible plan of $U$ with $p$ planes and $t$
  passengers whose legs are the flights of the configuration, so that it has its landings and its cost, and whose
  makespan is the latest arrival of the timetable. So $\mathcal T_U \subseteq \mathcal A_U$.
* (b) Assume (P). Every feasible plan of $U$ with $p$ planes and $t$ passengers, of makespan $M$, has a thread
  configuration on $U$ with a timetable of latest arrival at most $M$ whose flights are, with their origins and
  destinations, different legs of the plan. So its landings form a sub-multiset of the landings of the plan, and,
  the costs being nonnegative, every point of $\mathcal A_U$ is weakly dominated by a point of $\mathcal T_U$.

*Proof.* (a) As for Theorem 5.24(a) of the note. The plane of a block flies its ways and its flights at the times
of the timetable: each way as soon as it can, its flights one after the other, and each flight $f$ at
$\mathrm{dep}(f)$. The block inequalities make this a route from $C_I$ at time 0 that ends in $C_G$ at the arrival
of the plane, made of flights of $U$. The flights of the routes are flown empty. One passenger rides each way, from
its first flight to its last. The passenger of the way that ends at the origin of $e^k_{i+1}$ gets off there and
goes on with the way that begins at the destination of $e^k_i$, on the plane that lands with $e^k_i$; this is the
same location $y^k_i$, and $\mathrm{dep}(e^k_{i+1}) \le \mathrm{dep}(e^k_i) + \ell^k_i$ says that the first way is
over before the second begins. Every flight is at one place of one block, so "the next way" is a partial injection
on the ways. A way without previous way is the first way of a plane or the way after the last flight of a route:
$p + r$ ways, all starting in $C_I$, none without flight (a flight of a route does not start in $C_I$). A way
without next way ends in $C_G$: it is the last way of a plane, or it ends at the origin $C_G$ of a first flight.
So the ways on the track of each of these $p + r$ ways, in order, are a route from $C_I$ that ends in $C_G$ for one
passenger; the tracks do not meet, and a way on no track is flown empty. Nothing is assumed on $U$.

(b) The proof of Theorem 5.24(b) of the note has five steps: the legs, the threads of the plan, the three moves,
the normal form, the configuration. The first four use the network only through two facts about the legs: each is
a flight, and each lasts at least 1. We repeat them in that form, and change the fifth.

*Legs.* Delete the legs from a location to itself. Every leg is now a flight of $U$ between two different
locations and lasts at least 1 by (P). Take the legs with their plane and position; the *next leg* of a leg is the
next one of its plane. A *stop* is a leg $x$ with a next leg $o$. A *step* from a stop $x$ to a stop $y$ is a
*flight*, $y = o$, or a *wait back*: $y$ arrives where $o$ leaves, no later than $o$ leaves. A *thread* is a list
of stops, each followed by a step, the first arriving in $C_G$ and the next leg of the last leaving $C_I$. A
*thread system* is $r$ threads in which no stop occurs twice. A thread is not a thread of execution: it is an
alternating path of empty seats, and the legs it flies are deadhead legs that form a return route from $C_G$ to
$C_I$.

*The threads of the plan.* Every passenger has a *chain*: legs that carry it, the first leaving $C_I$, each
leaving the city where the previous one arrives, no earlier, the last arriving in $C_G$. (In the route of the
passenger take the last leg that leaves $C_I$ and, from it on, the legs up to the first that arrives in $C_G$.
The location where two consecutive legs of this list meet is not $C_I$, which no leg after the first leaves, nor
$C_G$, where no leg before the last arrives: it is a city. This is the argument of Lemma 3.2(a) of the note; with
a flight $C_I \to C_G$ the chain may be that single leg.)
The chains do not meet, a leg carrying one passenger. For a leg $x$ with next leg $o$ let $\psi(x) = o$ if $o$ is
in no chain, and the leg before $o$ in its chain if there is one; $\psi(x)$ is undefined if $o$ is the first leg
of a chain or if $x$ has no next leg. $\psi$ is a partial injection and $\psi(x) = y$ is a step from $x$ to $y$.
The last leg of a chain has no preimage. Follow $\psi$ from the last leg of each of the $p + r$ chains: the tracks
do not meet, each ends at a leg where $\psi$ is undefined, at most $p$ of them at the last leg of a plane, and the
others at a stop whose next leg leaves $C_I$. So at least $r$ of them are threads; keep $r$.

*Three moves.* Each keeps a thread system on legs that are flights of $U$ of at least 1 and arrive by $M$, whose
planes fly routes from $C_I$ that end in $C_G$; each deletes legs or changes the times of a leg, and adds none.
(i) If a thread passes $x$ (next leg $o$), then other stops, then a stop $y$ that arrives where $o$ leaves with
$\mathrm{arr}(y) \le \mathrm{dep}(o)$: delete the stops between them. (ii) If a thread passes $x$ and later $y$
(next leg $o'$), which arrives where $x$ does, with $\mathrm{arr}(x) \le \mathrm{dep}(o')$: contract the steps
from $x$ to $y$ one after the other. The contraction of a step $x \to y$ makes the next leg of $y$ the next leg of
$x$; if the step is a flight, the leg $y$ is deleted, and if it is a wait back the old next leg of $x$ becomes the
next leg of $y$, which leaves where $y$ arrives, no earlier. After the last contraction the next leg of $x$ is
$o'$, which leaves where $x$ arrives, no earlier. (iii) If a thread flies the leg $b$ and then the leg $c$ of one
plane, and $b$ arrives before $c$ leaves: fly $b$ later, so as to arrive when $c$ leaves. The triple (number of
legs, number of stops of the threads, sum over the legs of $M$ minus the departure) decreases in the lexicographic
order, so after finitely many moves none applies. (P) is used here and in the normal form: a leg lasts at least
1, so the time increases along the next legs, the legs of a plane form a route and not a closed part, and
$\mathrm{dep}(y) < \mathrm{arr}(y)$ below.

*The normal form.* Let $x$ and $y$ be two stops of a thread that arrive at one location, $x$ first, with next legs
$o$, $o'$. As (ii) does not apply, $\mathrm{dep}(o') < \mathrm{arr}(x)$. If a stop lay between them, (i) would
give $\mathrm{arr}(y) > \mathrm{dep}(o) \ge \mathrm{arr}(x) > \mathrm{dep}(o') \ge \mathrm{arr}(y)$; and if the
step from $x$ to $y$ were a flight, $\mathrm{arr}(x) \le \mathrm{dep}(y) < \mathrm{arr}(y) \le \mathrm{dep}(o')$.
So $y$ follows $x$ by a wait back. Hence the legs that a thread flies arrive at different locations, none at
$C_G$, where its first stop arrives; they form a walk from $C_G$ to $C_I$; and of two consecutive ones $f$, $g$,
either $g$ is the next leg of $f$ and $\mathrm{dep}(g) = \mathrm{arr}(f)$ by (iii), or one wait back separates them
and $\mathrm{dep}(g) < \mathrm{arr}(f)$.

*The configuration.* The routes are the walks of the flown legs: they visit different locations, so they are
simple paths of $U$ from $C_G$ to $C_I$. The block of a plane lists the flown legs of its route in order, and the
departure of a flight is that of its leg, which gives the inequalities of the routes. Between two flown legs of a
plane, before the first and after the last, the plane flies a route $S$ of $U$ from a location $a$, where it is at
a time $\tau$ (0, or the arrival of a flown leg), to a location $b$, which it reaches by the departure of its next
flown leg, or by $M$. **Remove the closed parts of $S$**: as long as $S$ visits a location twice, delete its legs
between the two visits. What is left is a simple path $W$ of $U$ from $a$ to $b$ (without flight if $a = b$),
made of legs of $S$. Durations being nonnegative, $\tau + |W| \le \tau + |S|$, which is at most the time at which
$S$ ends. So the departures are a timetable with these ways, and every plane is in $C_G$ by $M$. The flights of
the configuration are the flown legs and the legs kept in the ways: different legs of the system, which are legs
of the plan. $\square$

**Where the triangle inequality went.** The last step of the proof of Theorem 5.24(b) reads: "under (AΔ) $S$ lasts
at least $h_z(a, b)$", the duration of the direct flight, or of $C_I \to z \to C_G$. It is the only use of (AΔ),
and of the symmetry of the hub flights, in that proof; Theorem 5.32 of the note names it (W), "every way is a
shortest route", and proves the theorem of the clique under (W). On a graph there is no direct flight to compare
with; the plane keeps its own walk, and "a walk contains a simple path that is no longer" needs nothing.

**Remark 4.7 (a network without triangle inequality).** A network is a flight graph, so Theorem 4.2 applies to it
under (P) alone: under (T) only, or under no triangle hypothesis at all, the front of a network for $t = p + r$ is
the front of the thread configurations of Definition 4.1, whose ways are simple paths. This is the "wider family,
in which a way is any route without repeated location" that the note mentions after Theorem 5.32. *Machine-checked*
(`minimal_achievable_iff_gThreadPoints`, `isParetoFront_achievable_iff_gThreadPoints`, in Corollary 5.37 of the
note, under the hypothesis of Remark 4.6). *Still a remark, and open:* whether the smaller family of Definition
5.23 gives the front under (T) alone; nothing here says so.

**Corollary 4.3 (the front of a flight graph for $t = p + r$).** Let $U$ satisfy (P), $c \ge 0$, $p, r \ge 0$ and
$t = p + r$. Then $\mathcal F_U = \mathrm{Min}\,\mathcal T_U$, and for every $C$ and $M$ some feasible plan has
cost at most $C$ and makespan at most $M$ iff some thread configuration on $U$ has cost at most $C$ and a timetable
of latest arrival at most $M$. The list is finite: with $\sigma_n = \sum_{k=0}^{n} n!/(n - k)!$, an upper bound on
the number of simple paths between two locations, there are at most $\sigma_n$ routes, each with at most $n + 1$
flights, at most $\binom{\sigma_n + r - 1}{r}$ lists of routes, finitely many dealings of at most $r(n + 1)$
flights into $p$ ordered blocks, and at most $\sigma_n$ paths for each of the at most $r(n + 1) + p$ ways.
Explicitly, for $p \ge 1$ and $F = r(n + 1)$: $F$ flights have $F!$ orders and an order is cut into $p$ consecutive
blocks in $\binom{F + p - 1}{p - 1}$ ways, so, with $\sigma$ the number of return routes of $U$ and $\omega$ the
largest number of simple paths of $U$ between two locations, the list has at most $\sigma^{\,r}\, F!\,\binom{F
+ p - 1}{p - 1}\, \omega^{F + p}$ configurations, where $\sigma \le \omega \le \sigma_n$ (Theorem 5.45 of the
note). In
particular, for $p \ge 1$, $U$ has a plan iff it has a route from $C_I$ to $C_G$ and, when $r \ge 1$, one from $C_G$
to $C_I$.

*Proof.* Theorem 4.2 and Lemma 1.7(a) of the note. For the last sentence: a configuration needs a way from $C_I$
to $C_G$ for its first plane and $r$ return routes; conversely one plane can fly a route from
$C_I$ to $C_G$ and back as often as needed. $\square$

**Corollary 4.4 (the clique: Theorem 5.24(b) of the note).** Let $N$ be a network that satisfies (AΔ) and (P). A
thread configuration on the flight graph of $N$ with a timetable gives a thread configuration of Definition 5.23
with a timetable that ends no later, whose landings are among its own: replace every way $W$ from $a$ to $b \ne a$
by the direct flight $a \to b$, or by $C_I \to z \to C_G$, $z$ the first landing of $W$, if $a = C_I$ and $b =
C_G$.

*Proof.* A flight of a route does not start in $C_I$ nor end in $C_G$, so a way goes from $C_I$ or a city to a
city or $C_G$, and the direct flight exists unless $a = C_I$ and $b = C_G$. Under (AΔ) a route from $a$ to $b$
lasts at least the direct flight, and a route from $C_I$ to $C_G$ whose first landing is $z$ lasts at least $d_z +
\bar d_z$ (`Network.ATri.hop_add_le_endTime`). So the timetable inequalities hold with the shorter ways. The
landing of the direct flight is the last landing of $W$, and $z$ its first. $\square$

So the clique theorem is the graph theorem followed by one shortening, and the graph theorem is the more
elementary of the two.

**Example 4.5 (a hub flight).** One city of cost 4, flights $C_I$–1 and 1–$C_G$ of duration 1 and a hub flight
$C_I$–$C_G$ of duration 3, in both directions, $t = 2$, $p = 1$. The front is $\{(12, 6), (8, 7), (4, 8), (0,
9)\}$, and each point is a thread configuration on $U$: the route $C_G \to 1 \to C_I$ with the ways $C_I \to 1 \to
C_G$ twice (12), or once with the hub flight (8); the route $C_G \to C_I$ made of the hub flight, with one way
through the city (4) or none (0). Without the hub flight, which is what the closure of §2 keeps of this graph,
$F(M) = 12$ at every level: only the first point remains.

**Hypotheses that remain, and those that do not.**

| Hypothesis of Theorem 5.24(b) | On a flight graph |
|---|---|
| (AΔ) | not needed, and not meaningful: a flight may be missing |
| every flight exists | not needed |
| the hub flights have one duration in both directions; the central table may be directed | not needed: any directed graph |
| no flight between the hubs | not needed |
| (P), flights of at least 1 between different locations | used by the proof (the moves stop, the planes fly routes); it can be weakened as on the clique (Remark 4.6) |
| $c \ge 0$ | needed for "weakly dominated", not for "flights among the plan's legs" |

Because the flights of the configuration are legs of the plan, with their origins and destinations, Theorem 4.2
holds as it is for a nonnegative cost *per flight* in place of the landing costs.

**Remark 4.6 (flights of duration 0).** Theorem 5.30 of the note weakens (P), on a network, to: the flights of
duration 0 between different locations form no closed walk (some rank of the locations increases along each of
them). Its proof changes the first four steps of the proof of Theorem 5.24(b) and nothing else: a leg lasts at
least 1 *or climbs for the rank*, and the legs are ordered by their arrival and then by the rank of their
destination. These steps use the network through the same two facts as before, and the fifth step above needs
nonnegative durations only. So the same argument gives Theorem 4.2(b) and Corollary 4.3 for a flight graph whose
flights of duration 0 form no closed walk. This extension was written after the review of §9 and was not
reviewed. *Machine-checked:* it is the form in which Lean proves the theorem (`FlightGraph.ZeroAcyclic`;
Theorem 5.36 and Corollary 5.37 of the note), and (P) is its special case (`FlightGraph.Positive.zeroAcyclic`).
*Not tested by data:* the flow model of §5 needs (P), so no computation of this paper has a flight of duration
0. *Open:* with a closed walk of flights of duration 0, on a graph as on the clique (the note, after Theorem
5.30).

## 5. Data

Computations on small graphs; they check the statements and prove none. The script is
`doc/theory/checks/graph_checks.py` (commands in §8). **§4 was written before the data** (the proof is the Lean
proof with one step changed); the data were then run to refute it, and did not.

### 5.1 What is computed

Everything is code written for this paper; nothing is taken from the other scripts of `doc/theory/checks`.

* *The flow model on a graph.* Plans of makespan at most $M$ are the pairs of integral flows of the time-expanded
  network of $U$: $p$ plane units and $t$ passenger units from $(C_I, 0)$ to $(C_G, M)$, waiting everywhere, at
  most as many passengers as planes on a flight arc. A missing flight is a missing arc: no long duration stands
  for it. Passengers may ride any flight, into $C_I$ and out of $C_G$ included. Solved by CP-SAT with one worker;
  every solution is decomposed into routes and journeys and simulated against Definition 1.2 of the note on the
  flights of $U$ (`simulate`). It gives the least cost at a level, the least makespan (the latest arrival is
  minimised on a horizon at which a plan exists), and the least number of planes at a level.
* *Configurations.* `valid` checks Definition 4.1, `evaluate` computes the earliest timetable (a longest path;
  the route inequalities are checked again from the definition), `plan_of` builds the plan of Theorem 4.2(a) and
  `simulate` flies it. Every configuration that a run keeps goes through the four.
* *The search.* `search(U, p, r, M, C)` returns a configuration of cost at most $C$ with a timetable of latest
  arrival at most $M$, or says that there is none: every list of $r$ routes, every dealing of their flights into
  blocks (the flights are inserted one by one), every way among the simple paths that are minimal for duration and
  cost. It prunes a partial dealing with two bounds that hold for every completion: the earliest timetable of the
  flights dealt so far with every way a shortest route, and the cost of the landings of the dealt flights plus the
  cheapest ways. (Inserting a flight $u \to v$ in a way from $a$ to $b$ replaces $\delta(a, b)$ by $\delta(a, u) +
  \ell + \delta(v, b)$, which is no less, and the least cost of a way from $a$ to $b$ by that of two ways and the
  landing in $v$, which is no less either.) A search is cut after 20,000 nodes; the cuts are counted.
* *The reduction.* `reduce_plan` runs the proof of Theorem 4.2(b) on a plan: the chains of the passengers, the
  partial injection $\psi$ and its tracks, the three moves until none applies, with every condition of a thread
  system checked after each move (the legs are flights of $U$, the planes fly routes from $C_I$ to $C_G$, no stop
  twice, no new landing); then the claims of the normal form, the configuration read with the planes' walks made
  simple, the given departures checked as a timetable, the configuration evaluated and simulated, and its
  flights compared with the legs of the plan as pairs (origin, destination).

The graphs: `path` ($C_I$, the cities, $C_G$ in a line; Example 5.9 of the note is one), `cycle` (the hubs on a
cycle, cities on both sides), `star` (the hubs and the other cities joined to one city), `tree` (a random tree),
`grid` (two rows, the hubs at opposite corners), `sparse` (a random tree and one or two more flights),
`hubflight` (the same with a flight between the hubs), `directed` (a directed cycle through all the locations in
a random order and one to three more flights, each with its own duration; a hub flight may occur). The first seven
are undirected. Durations 1 to 3, costs 0 to 9 when there are costs, 3 to 6 cities (2 to 5 in `selftest`).

### 5.2 Least makespans (costs 0)

At each case $(U, p, r)$, $t = p + r$: the least makespan $M^*$ of the flow model; the reduction of the plan
found, which must give a configuration of makespan $M^*$; the search at $M^*$, which must find a configuration,
and at $M^* - 1$, which must find none (by Theorem 4.2(a) one would be a plan: this tests the evaluation and the
plan of a configuration, not the theorem); and, when $U$ has no hub flight, the least makespan of
the closure, by the flow model on $\bar U$, which must be $M^*$.

| Family | Graphs | Cases | Cities | Longest route read by the reduction (flights) | Largest $M^*$ |
|---|---|---|---|---|---|
| `path` | 15 | 80 | 3 to 6 | 7 | 72 |
| `cycle` | 16 | 80 | 3 to 6 | 4 | 37 |
| `star` | 16 | 80 | 3 to 6 | 2 | 25 |
| `tree` | 16 | 80 | 3 to 6 | 4 | 32 |
| `grid` | 12 | 78 | 4, 6 | 4 | 40 |
| `sparse` | 16 | 98 | 3 to 5 | 4 | 35 |
| `hubflight` | 12 | 84 | 3 to 6 | 3 | 15 |
| `directed` | 16 | 90 | 3 to 6 | 6 | 52 |

**670 cases** ($r = 1$: 239, $r = 2$: 239, $r = 3$: 192; $p = 1$: 94, $p = 2$: 288, $p = 3$: 288; one plane only
on at most four cities with $r \le 2$, where the solver is slow). At every case the reduction gives a
configuration at $M^*$. The search finds one at 659 and is cut at 11; it finds none below at 601 and is cut at
69. Of the 566 cases without hub flight, 70 of them on directed graphs, the closure has the least makespan $M^*$ at
the 552 where it was solved; 14 solves of the closure did not finish in 20 s (which ones depends on the machine). The configuration read by the reduction has two different routes at 19 cases.

### 5.3 Fronts with costs, and the closure

At each case, $M^*$ and the least cost $F_U(M)$ at every level of the window $M^* \le M \le M^* + 6$ (the scan
stops when the cost is 0). At each level where the cost drops (a *point*), the least-cost plan is reduced: the
configuration must cost at most $F_U(M)$ and end by $M$; and the search must find a configuration within
$(F_U(M), M)$, and none of cost $F_U(M) - 1$ at the level. The fronts are compared on the window only: a point of
the front beyond $M^* + 6$ is not looked at.

| Run | Cases | Points | Reduced | Search finds / cut | None cheaper / cut |
|---|---|---|---|---|---|
| `path`, `cycle`, `star`, `tree`; $p = 2, 3$; $r \le 3$ | 192 | 225 | 225 | 225 / 0 | 178 / 35 |
| `grid`, `sparse`, `hubflight`, `directed`; $p = 2, 3$; $r \le 3$ | 192 | 304 | 304 | 285 / 19 | 199 / 57 |
| `cycle`, `grid`, `sparse`, `directed`, 70% of the cities free; $p = 2, 3$; $r \le 2$ | 128 | 169 | 169 | 169 / 0 | 81 / 0 |

**512 cases, 698 points, no miss.** (The points of cost 0 have no "cheaper": 12, 48 and 88.) 71 fronts have
several points on the window, up to 7.

*The closure* (graphs without hub flight; $F_{\bar U}$ by the flow model at every level of the window):

| Run | Cases | $F_{\bar U} \le F_U$ at every level | Strictly below somewhere | Condition of Proposition 3.3 holds | of which equal | Equal without the condition |
|---|---|---|---|---|---|---|
| first | 192 | 192 | 145 | 12 | 12 | 35 |
| second | 138 | 138 | 124 | 0 | — | 14 |
| third (free cities) | 112 | 112 | 35 | 48 | 48 | 29 |

So the closure is a relaxation at all 442 cases, strict at 304, exact at the 60 where the condition holds, and
also exact on the window at 78 where it does not (the condition is not necessary, Example 3.4).

### 5.4 The proof as an algorithm

The reduction ran on every plan above (670 and 698, least-cost plans of the flow model) and on two more sets.

* *Plans drawn with random objectives* (`drawn`): on 80 graphs with costs (10 of each family, 3 to 6 cities), $p =
  2, 3$, $r \le 3$, at the levels $M^*$, $M^* + 2$, $M^* + 5$, the flow model is solved with a random weight
  between $-3$ and 3 on every flight arc of the planes: the plans fly useless legs and closed walks.
* *Plans with few planes* (`scale`, §5.5).

| Plans | Number | Shortcuts (i) | Forward loops (ii) | Delays (iii) | Legs deleted |
|---|---|---|---|---|---|
| least makespans (§5.2) | 670 | 885 | 39 | 26 | 487 |
| points of fronts (§5.3) | 698 | 816 | 13 | 6 | 211 |
| drawn with random objectives | 1,440 | 2,156 | 289 | 495 | 4,120 |
| least number of planes (§5.5) | 1,821 | 11,236 | 493 | 253 | 4,424 |

**All 4,629 plans are reduced**: the moves stop, the flown legs of each thread visit different locations, the
plane's walks made simple fit before the departures, the configuration ends by the level, and its flights are
among the legs of the plan. The least-cost plans seldom need the moves (ii) and (iii); the drawn plans exercise
them. ("Legs deleted" counts the legs of the plan that are not flights of the configuration: by the contractions
and by the closed parts of the ways.)

### 5.5 The scaling test

§15 of `doc/theory/general-crossed.md`: a family of plans that needs more planes per passenger than all plans, at
some level, fails at larger $(t, p)$ even if it passes every small case; the test there scales the fractional
plan with the least number of planes per passenger to integers. The thread configurations on a graph are not a
bounded family (Theorem 4.2 is stated for every $r$), so the test is run on the plans, in integers: at every
level $M$ from $\delta(C_I, C_G)$ to $3\,\delta(C_I, C_G)$ and for $t = 2, 4, \dots, 24$, the flow model gives the
**least number of planes** $p(t, M)$ that carry $t$ passengers by $M$, with a plan; when $p(t, M) < t$ the plan is
reduced, with $r = t - p(t, M)$ threads. This is the integer form of the test, not the scaled linear program: the
fractional optimum is not computed (this work used CP-SAT only), and whether $p(t, M)/t$ reaches it for some $t
\le 24$ is not known.

On 30 graphs without costs (5 of each of `path`, `cycle`, `grid`, `sparse`, `hubflight`, `directed`, 3 to 5
cities): 322 levels, 1,821 plans with fewer planes than passengers, $r \ge 2$ at 1,637, $r \ge 5$ at 1,007, $r$
up to 12. **Each is reduced to a thread configuration on the graph with the same $p$, $t$ and level.** So at
these levels and these $t$ the family reaches the least number of planes of all plans. What this is: the
reduction run on 1,821 more plans, with many threads, each result checked by the script's own evaluation, plan and
simulation. It is not an independent test of the family (the search is not run for $r \ge 4$), and it has no
costs.

### 5.6 Misses

**None** for Proposition 2.2, Proposition 3.3, Theorem 4.2 and Propositions 6.2 and 6.4. The statements that are
false, each with the smallest instance found:

| False statement | Smallest instance |
|---|---|
| the closure keeps the front with landing costs | Example 3.2: the path with two cities, $t = p = 1$ |
| the condition of Proposition 3.3 is necessary | Example 3.4: three flights, costs $(5, 5)$ |
| the reduction $f$ of arXiv:2304.14659 keeps the front | Example 5.9 of the note; §6 for the data |
| a clique with one flight per pair and a cost per flight can be exact and metric | Example 6.1: two cities, $t = p = 1$ |
| on an exact metric clique with a cost per flight, the configurations with direct ways give the front | Example 6.5: four cities, $t = p = 1$ |

## 6. The reduction of arXiv:2304.14659 revisited

The reduction $f$ of §2.4 of that paper (Definition 5.8 of the note) makes a city of every pair of simple paths
$C_I \rightsquigarrow i \rightsquigarrow C_G$ and keeps hub flights only. Example 5.9 of the note refutes it: a
plane of $U$ flies between two cities, and in $f(U)$ it must pass through a hub.

**What the data add** (`f2023`). On 192 cases (undirected graphs with 2 or 3 cities and at most 12 cities in
$f(U)$; $(t, p) = (2, 1), (2, 2), (3, 2), (4, 2)$), with $F$ compared at every level of a window: $F_{f(U)} = F_U$ at
188, $F_{f(U)}$ is above $F_U$ somewhere at 4, and never below. The 4 are paths with two cities and $(t, p) = (3,
2)$, the situation of Example 5.9; the smallest is the path with durations 1, 3, 1 and costs $(5, 2)$, where $U$
has a plan of makespan 11 and $f(U)$ none before 13. So on this sample $f$ loses plans and invents none. That $f$
never invents a plan is not proved here (a visit $C_G \to v \to C_G$ of $f(U)$ pays the landings of the path from
$C_I$, which the plane of $U$ does not fly).

**A clique with central flights, in the model of the note.** The natural correction keeps the locations of $U$
and adds the flights that $U$ lacks. Each added flight $a \to b$ must stand for a route of $U$, or the clique has
plans that $U$ has not; and its landing costs only $c_b$, whatever the route. This is the closure of §2 when the
routes are shortest ones: exact for the makespan, a relaxation with costs, strict on two cities (Example 3.2). In
the model of the note the missing cost cannot be put anywhere: a landing cost depends on the city where the plane
lands, not on where it comes from.

**A clique with a cost per flight.** Suppose now that the model has a cost $\kappa(a, b)$ for every flight in
place of the landing costs (a landing cost is the case $\kappa(a, b) = c_b$). A *clique of paths* of $U$ gives
every ordered pair $(a, b)$ of locations joined by a route, the two hubs excepted, one flight with the duration
and the cost of one simple path of $U$ from $a$ to $b$. Its plans expand into plans of $U$ with the same cost and
the same makespan (as in Proposition 2.2(b)), so it is never below $U$. Two choices are natural:

* the *fastest* path (the cheapest among the fastest): the durations are $\delta$, so the clique is metric. This
  is the closure with the hidden landings charged;
* the *cheapest* path (the fastest among the cheapest).

**Example 6.1 (one flight per pair cannot be exact and metric).** Cities $a$, $x$; flights $C_I$–$a$ (1), $a$–$x$
(1), $C_I$–$x$ (5), $x$–$C_G$ (1), in both directions; $c_a = 9$, $c_x = 1$; $t = p = 1$. The plane goes to $x$
through $a$, fast and expensive, or directly, slow and cheap: $\mathcal F_U = \{(10, 3), (1, 6)\}$.

* The clique of the fastest paths has the flight $C_I \to x$ of duration 2 and cost 10, and no plan of cost 1:
  $F(M) = 10$ for every $M \ge 3$.
* The clique of the cheapest paths is exact (Proposition 6.2) and has the flight $C_I \to x$ of duration 5 beside
  $C_I \to a$ and $a \to x$ of duration 1: it violates the triangle inequality.
* **No clique of paths of $U$ is both.** Let $K$ be one with $F_K = F_U$ for $t = p = 1$ that satisfies (AΔ). The
  point $(1, 6)$ needs a route of $K$ from $C_I$ to $C_G$ that expands into a walk of $U$ of cost 1; the only one
  is $C_I\,x\,C_G$, so the flight $C_I \to x$ of $K$ is the direct one, of duration 5. The point $(10, 3)$ needs a
  route that expands into the only walk of duration 3, $C_I\,a\,x\,C_G$; as the flight $C_I \to x$ is the direct
  one, it starts with the flight $C_I \to a$ of duration 1. By (AΔ), $5 \le 1 + \mathrm{dur}_K(a, x)$, so the
  flight $a \to x$ of $K$ is the path $a\,C_I\,x$ of duration 6, and the route of the point $(10, 3)$ goes on from
  $a$ by the flight $a \to C_G$, the path $a\,x\,C_G$ of duration 2. The flight $C_G \to x$ of $K$ is the only
  simple path, of duration 1. Then (AΔ) on $a \to C_G \to x$ asks $6 \le 2 + 1$. $\square$
  By enumeration (`examples`): of the 256 cliques of paths of this graph, 29 satisfy (AΔ), 48 have the $F$ of $U$
  for $t = p = 1$ on the levels 2 to 8, and none does both.

The flight $C_I$–$x$ of this graph is not a shortest route. That is the obstruction:

**Proposition 6.2 (the cheapest paths: exact, not metric).** Let $U$ be a flight graph without hub flight and
$c \ge 0$. The clique $K$ of the cheapest paths has the plans of $U$ up to domination: $F_K = F_U$.

*Proof.* $F_K \ge F_U$ by expansion. Conversely let $a \to b$ be a flight of $U$. Every path from $a$ to $b$ lands
in $b$, so its cost is at least $c_b$, the cost of the flight; hence the path of $K$ for $(a, b)$ costs $c_b$ and is
no longer than the flight. Replacing every leg of a plan of $U$ by the flight of $K$ with the same ends and the
same departure gives a plan of $K$ with the same cost that ends no later. $\square$

$K$ is $U$ with composite flights added, each as slow as the cheapest route. Its durations do not satisfy the
triangle inequality in general (Example 6.1).

**Proposition 6.4 (the fastest paths: metric, exact when the flights of $U$ are shortest routes).** Let $U$ be a
flight graph without hub flight, $c \ge 0$, in which every flight is a shortest route: $\mathrm{dur}_U(a, b) =
\delta(a, b)$. Then the clique $K$ of the fastest paths, whose flight $a \to b$ lasts $\delta(a, b)$ and costs
the least cost of a shortest route from $a$ to $b$, contains $U$ (a flight of $U$ is a flight of $K$ with the
same duration and the same cost), so $\mathcal A_U \subseteq \mathcal A_K$ and $F_K = F_U$; and its durations
satisfy the triangle inequality.

*Proof.* A flight $a \to b$ of $U$ is a shortest route and costs $c_b$, the least cost of any path from $a$ to
$b$: it is the cheapest among the fastest. So every plan of $U$ is a plan of $K$, and $F_K \ge F_U$ by expansion.
$\square$

So for a graph whose flights are shortest routes, which includes every graph with flights of one duration, **a
reduction to a metric clique on the same locations exists once the model has a cost per flight.** It does not
give the theorem of the clique, though:

**Example 6.5 (on an exact metric clique, direct ways are not enough).** Cities $b_1, b_2, a, a'$; flights
$C_I$–$b_1$ (2), $b_1$–$b_2$ (3), $b_2$–$C_G$ (2), $C_I$–$a$ (1), $a$–$b_2$ (1), $b_1$–$a'$ (1), $a'$–$C_G$ (1), in
both directions; $c_{b_1} = c_{b_2} = 1$, $c_a = c_{a'} = 9$; $t = p = 1$. Every flight is a shortest route, and
$\mathcal F_U = \{(10, 4), (2, 7)\}$: the cheap plan is $C_I\,b_1\,b_2\,C_G$. In the clique $K$ of the fastest
paths the flight $C_I \to b_2$ goes through $a$ and the flight $b_1 \to C_G$ through $a'$. A thread configuration
of the form of Definition 5.23 is here the plane $C_I \to z \to C_G$ on two flights of $K$: it costs 10 for each of
the four cities $z$. The point $(2, 7)$ is the configuration of Definition 4.1 whose way is the path
$C_I\,b_1\,b_2\,C_G$ of three flights (`examples`).

The last step of the proof of Theorem 5.24(b) replaces the way of a plane by the direct flight. With landing costs
under (AΔ) the direct flight is no longer *and* lands only where the way ends, so it costs no more. With a cost
per flight the direct flight is the fastest route and may cost more than the way: the step needs the triangle
inequality for the cost as well, and a clique with one flight per pair has it only if the fastest route is also
the cheapest.

**Proposition 6.3 (the clique of all simple paths).** Let $U$ satisfy (P) and let $K^*(U)$ have, for every ordered
pair of different locations, one flight for every simple path of $U$ between them (or for every path that is
minimal for duration and cost), with its duration and, as cost of the flight, the cost of its landings. Then:

* $K^*(U)$ has the plans of $U$ up to domination, hence its front;
* it satisfies the triangle inequality for the two criteria together: for flights $a \to x$ and $x \to b$, $a \ne
  b$, some flight $a \to b$ is no longer than the two and costs no more;
* every plan of $K^*(U)$ with $t = p + r$ is weakly dominated by a thread configuration of the form of Definition
  5.23 — return routes through distinct locations, blocks, and every way of a plane **one flight**, or none when
  it starts where it ends — whose flights are flights of $K^*(U)$.

*Proof.* A flight of $U$ is a simple path, and a flight of $K^*(U)$ expands into its path. Two flights that follow
one another expand into a walk of $U$ from $a$ to $b$, which contains a simple path, no longer and with landings
among its own. For the last point expand the plan into a plan of $U$, apply Theorem 4.2(b), and read every way,
a simple path of $U$, as one flight of $K^*(U)$; the routes are made of flights of $U$. If $K^*(U)$ keeps the
minimal paths only, replace the way by a minimal path that is no longer and costs no more: shorter ways keep a
timetable. $\square$

**What the model would need.** For a reduction to a clique that keeps the front with costs and on which the
configurations have direct ways:

1. a cost per flight instead of a cost per landing;
2. several flights for one ordered pair of locations, so a leg that names its flight and not only its ends;
3. flights between the hubs (a simple path from $C_I$ to $C_G$ is one flight of $K^*(U)$), or the connection
   through a city kept as a special case;
4. for a directed $U$, hub flights with a duration in each direction;
5. the triangle inequality read for duration and cost together.

With item 1 alone, a graph whose flights are shortest routes reduces to a metric clique (Proposition 6.4), but the
theorem to apply on that clique is Theorem 4.2, with ways of several flights, not Theorem 5.24 (Example 6.5).

In Lean, a leg is (origin, destination, departure, arrival, passenger) and the cost of a plan is a function of the
destinations of its legs (`Leg`, `planCost`, `Model/Plan.lean`): items 1 and 2 change the two definitions on which
every file of the library rests. And nothing is gained: Proposition 6.3 is Theorem 4.2 in other words, the list
of the configurations is the same, and Theorem 4.2 is proved on $U$ itself, where a flight graph is already
defined in Lean. **A reduction is the right tool for the makespan (Corollary 2.3, no new proof); with costs the
direct theorem is the right one.**

Encoding the cost of a flight by a new city in the middle of it (with the durations doubled) gives a flight
graph, not a clique: completing it to a clique meets the same question again.

## 7. Lean plan

This section is the plan as it was written before any Lean: its statements were not compiled. §10 is the design
that is being implemented, with the statements as Lean accepts them, and says what is done. The plan is for
Theorem 4.2 and Corollary 4.3; the closure (§2) comes last, because Theorem 4.2 makes it unnecessary for the front.

**What `Extensions/Graph.lean` already has.** The model: `FlightGraph` (a duration or `none` for every ordered
pair), `GFlies`, `GPlaneFeasible`, `GFeasible`, `gAchievable`, with the legs, plans, cost and makespan of
`Model/Plan.lean`; `FlightGraph.Undirected`, `FlightGraph.NoHubFlight`; `Network.toGraph` and
`feasible_iff_gFeasible`, `achievable_eq_gAchievable` (a network is its flight graph); `GFeasible.mono` (adding
flights); the simulator `planOKDur` with `gFeasible_of_planOKDur`, which proves a concrete plan feasible by
`decide`; `simplePaths`, `pathDur`, `pathCost` (the simple paths between two locations, as computable lists, with
their duration and their landing cost) and the reduction $f$. `Ex611` (`Counterexamples.lean`) has the path of
Example 5.9, its plan of makespan 8 and the front of $f(U)$.

**What `Threads/` has, and what a flight graph needs** (18 files, 5,516 lines, at the commit of master that this
branch contains).

| File (lines) | Content | For Theorem 4.2 |
|---|---|---|
| `System.lean` (299) | `ThreadSys`, `Step`, `Base`, `OK`, the tracks of the planes | reused. `Base.flies` asks `Flies N` of every live leg: state it with `GFlies U`. For a network, `Flies N ℓ` and `GFlies N.toGraph ℓ` are the same proposition (the proof of `feasible_iff_gFeasible` passes one for the other), so the present theorems follow from the general ones. `Base.pos` already has the form of Theorem 5.30 (a leg lasts at least 1 or climbs for a rank of the locations) and does not mention the network |
| `Moves.lean` (663), `Normal.lean` (438) | the three moves, the normal form (`ThreadSys.OK.exists_normal`, `flown_spec`) | reused as they are, up to the type of that hypothesis: they never open `Flies`, except to keep it for a leg whose times are shifted |
| `OfPlan.lean` (395) | `dropLoops`, the threads of a plan (`Feasible.exists_threadSys`) | restated for `GFeasible`. Needs the chain of a passenger on a flight graph: `Feasible.exists_chain_idx` and its helper `exists_chain_sublist` (`Aligned/LegSystem.lean`) are stated for a network and take "every leg is a flight of `N`" as a hypothesis. They start from the passenger's route (`hP.pax`), which `GFeasible` has too; the helper has to be restated for `GFlies U`, with one more case when `U` has the flight $C_I \to C_G$ (the chain is then that single leg) |
| `Config.lean` (340) | `ThreadConfig`, `Network.hop`, timetables, `makespan` | new `GThreadConfig`: the ways are lists of locations; `IsTimetable` and `arrival` with the duration of a list (`pathDur`); `IsTimetable.min` and "the makespan is attained" as now |
| `ConfigPlan.lean` (205), `ConfigPax.lean` (439) | Theorem 5.24(a): the legs of a block, the passengers | redone. A way is a list of legs of any length where `hopLegs` has at most two; the passengers (a partial injection on the ways and its tracks) are the same argument |
| `Shortest.lean` (348), `WayShortest.lean` (82) | the potentials under (AΔ) and the hypothesis (W) of Theorem 5.32; `Network.Positive`, `Network.ZeroAcyclic` | the potentials and (W) are not needed; the two hypotheses on the durations are restated for a `FlightGraph` |
| `Extract.lean` (382) | the configuration of a normal system (`exists_via_of_isRoute`, `ThreadSys.OK.exists_threadConfig`, under (W)) | redone. In place of "the route of the plane lasts at least `hop`": *a route of flights contains a route of flights with the same ends, through distinct locations, that ends no later, whose legs are among its own* (new; a recursion on the list) |
| `Front.lean` (242) | Corollary 5.25, and its forms under `ZeroAcyclic` and (W) | restated with `gAchievable` |
| `LongestPath.lean` (433) | the makespan as a longest walk, for any list of arcs (Theorem 5.27) | reused as it is: it does not mention the network |
| `Precedence.lean` (366) | the arcs of a `ThreadConfig`, `makespanLP` | redone for `GThreadConfig`: the same arcs, with `pathDur` of a way in place of `hop` |
| `Finite.lean` (515) | the list of the configurations and the front computed from it (Theorem 5.28) | redone: the routes and the ways are taken from `simplePaths`, which `Graph.lean` has as computable lists |
| `Examples.lean`, `NonVacuity.lean`, `FiniteExamples.lean`, `ZeroDuration.lean` | the instances | the path of Example 5.9: its plan gives a configuration on $U$, and $(8, 8)$ is its front |

**The statements.**

```lean
/-- A thread configuration on a flight graph (Definition 4.1): the inner cities of the `r` return
routes, the block of every plane, the locations of every way. -/
structure GThreadConfig (n p r : ℕ) where
  route : Fin r → List (Fin n)
  block : Fin p → List (Fin r × ℕ)
  way   : Fin p → ℕ → List (Loc n)

/-- Theorem 4.2(a). -/
theorem GThreadConfig.exists_plan {U : FlightGraph n} {K : GThreadConfig n p r} (hK : K.Valid U)
    {dep : Fin r × ℕ → ℕ} (hdep : K.IsTimetable U dep) :
    ∃ P : Plan n (p + r) p, GFeasible U P ∧ planLandings P = K.landings ∧
      planMakespan P = K.arrival U dep

/-- Theorem 4.2(b). -/
theorem GFeasible.exists_threadConfig {U : FlightGraph n} (hpos : U.ZeroAcyclic)
    {P : Plan n (p + r) p} (hP : GFeasible U P) :
    ∃ K : GThreadConfig n p r, K.Valid U ∧ ∃ dep, K.IsTimetable U dep ∧
      K.arrival U dep ≤ planMakespan P ∧ K.landings ≤ planLandings P

/-- Corollary 4.3. -/
theorem minimal_gAchievable_iff_gThreadPoints {U : FlightGraph n} (hpos : U.ZeroAcyclic)
    (c : Fin n → ℕ) (x : ℕ × ℕ) :
    Minimal (· ∈ gAchievable U c (p + r) p) x ↔ Minimal (· ∈ gThreadPoints U c p r) x
```

`K.Valid U` says that every route and every way is a list of flights of `U` through distinct locations with the
right ends, and that the blocks deal the flights. `U.ZeroAcyclic` is the hypothesis of Remark 4.6, which (P)
implies (`U.Positive`). "The flights of the configuration are legs
of the plan" (the stronger form of (b)) can be stated with a multiset of pairs of locations in place of
`planLandings`; the landings follow from it.

**Nodes and size.**

| Node | Content | Lines (estimate) |
|---|---|---|
| G0 | `ThreadSys.Base` with `GFlies U`; `System`, `Moves`, `Normal` follow; the network theorems as instances | about 100 changed, none new |
| G1 | the chain of a passenger and `dropLoops` for `GFeasible`; `GFeasible.exists_threadSys` | 200 to 300 |
| G2 | `GThreadConfig`, `Valid`, `IsTimetable`, `arrival`, `landings`, `cost`, `gThreadPoints`, the minimum of two timetables | 300 |
| G3 | Theorem 4.2(a): the legs of a block with ways of any length, the passengers | 650 to 800 |
| G4 | a route contains a route through distinct locations with the same ends, no later, legs among its own | 150 to 250 |
| G5 | Theorem 4.2(b): the configuration of a normal system, its timetable and its landings | 400 to 500 |
| G6 | Corollary 4.3; Example 5.9's path by `decide` | 200 |
| G7 | the precedence graph of a `GThreadConfig` and its makespan by `LongestPath.lean` | 250 to 350 |
| G8 | the list of the configurations from `simplePaths`, the front computed; Example 5.9's front by the kernel | 400 to 550 |
| G9 (optional) | Corollary 4.4: `Feasible.exists_threadConfig` from G5 and `Shortest.lean` | 150 |
| G10 (optional) | §2: $\delta$ as the least `pathDur` of `simplePaths`, the closure, Proposition 2.2, Corollary 2.3 | 500 to 700 |

G0 to G6 are 1,900 to 2,350 new lines for Theorem 4.2 and Corollary 4.3, in three pull requests (G0 and G1; G2
and G3; G4 to G6); G7 and G8, 650 to 900 lines more, make the front of a flight graph a list that the kernel
computes, as Theorems 5.27 and 5.28 do for the clique. Together this is about half of `Threads/`. The
order of risk is that of the thread development: G3 (indices of flights against positions in lists, now with ways
of unbounded length), G5, G1. The moves and the normal form, 1,100 lines that were the hardest part of the thread
development, and the longest walks, 430 lines, carry over without a new proof.

**What the kernel would then have checked.** Theorem 4.2 and Corollary 4.3 on `GFeasible`, for every flight graph
whose flights of duration 0 form no closed walk, every $p$ and $r$; with G7 and G8, the front as a computed list.
Not: the counts of Corollary 4.3; §2, §3 and §6 unless G10 is done.

## 8. Numerical checks

`doc/theory/checks/graph_checks.py` (usage in its docstring; `ortools` for every mode but `selftest`; CP-SAT with
one worker; it imports no other script). These are computations on samples: they check the statements and prove
none.

| Run (`python3 graph_checks.py …`) | Cases | Result |
|---|---|---|
| `selftest 40 1` | 1,420 random configurations on graphs with 2 to 5 cities, $p \le 3$, $r \le 3$; 36 (graph, $p$, $r$) with 2 or 3 cities, $p, r \le 2$ | the 1,000 with a timetable are plans with the configuration's cost and makespan (Theorem 4.2(a)); the fronts by enumeration of every configuration (215,688 with a timetable, every simple path for every way) are those the search answers, at 109 queries |
| `examples` | Example 5.9 of the note; Examples 2.4, 3.2, 3.4, 4.5, 6.1, 6.5 | as stated in the text |
| `least path,cycle,star,tree 12 11 3 6 3 3 2` | 288 cases, $p = 2, 3$ | §5.2; search found 286, cut 2; none below 248, cut 40; closure 286, 2 unfinished |
| `least grid,sparse,hubflight,directed 12 12 3 6 3 3` | 334 cases, $p \le 3$ | §5.2; search found 325, cut 9; none below 305, cut 29; closure 231, 3 unfinished |
| `least path,cycle,star,tree,sparse,directed 4 13 3 4 2 1 1` | 48 cases, $p = 1$, $r \le 2$, 3 or 4 cities | §5.2; search found 48; none below 48; closure 35, 9 unfinished |
| `fronts path,cycle,star,tree 8 21 3 5 3 3 6 2` | 192 cases, 225 points | §5.3, first row |
| `fronts grid,sparse,hubflight,directed 8 22 3 5 3 3 6 2` | 192 cases, 304 points | §5.3, second row |
| `fronts cycle,grid,sparse,directed 8 24 3 5 2 3 6 2 70` | 128 cases, 169 points | §5.3, third row |
| `drawn path,cycle,star,tree,grid,sparse,hubflight,directed 10 32 3 6 3 3 2` | 1,440 plans | all reduced (§5.4) |
| `scale path,cycle,grid,sparse,hubflight,directed 5 42 3 5 24` | 322 levels, 1,821 plans, $r$ up to 12 | all reduced (§5.5) |
| `flights path,cycle,tree,grid,sparse,directed 8 51 3 4 5` | 43 graphs with durations 1 to 5, $(t, p) = (1, 1), (3, 2), (4, 2)$: 129 cases | the clique of the cheapest paths has the $F$ of $U$ at all (Proposition 6.2); every flight is a shortest route at 123, and there the clique of the fastest paths has it too (Proposition 6.4); it has it at the 6 others as well |
| `f2023 12 1` | undirected graphs with 2 or 3 cities, 12 of each of `path`, `cycle`, `sparse`, `tree`, at most 12 cities in $f(U)$: 192 cases | $F_{f(U)} = F_U$ on the window at 188; above somewhere at 4; below nowhere |

No run reported a miss, and no solve of the flow model on $U$ was left unfinished; the unfinished solves are
those of the closure, counted above. The table of §5.2 and the counts of §5.2 and §5.3 are printed by the runs;
`tally FILE …` merges the records that the runs write with `out=FILE`.

*What the checks rest on.* (1) The flow model: "the plans of makespan at most $M$ are the pairs of integral
flows". A plan gives the two flows (times are natural numbers), and every pair of flows that the solver returns is
decomposed and simulated, so "a plan exists" is checked each time; "no plan exists" rests on the solver. (2) The
least makespan is found on a horizon at which a plan exists: $\delta(C_I, C_G) + r\,(\delta(C_I, C_G) +
\delta(C_G, C_I))$, or a smaller level at which a short search finds a configuration, which is simulated as a
plan. The horizon bounds the model only; the least makespan is the solver's. (3) The search prunes with the two
bounds of §5.1 and is compared with the enumeration on graphs with 2 or 3 cities only, and the enumeration shares
with it the dealing of the flights, the timetable and the ends of the ways; it is cut after 20,000
nodes, and a cut is counted, never read as "none". (4) "None below" and "none cheaper" test Theorem 4.2(a) and
the evaluation, since a configuration is a plan; the test of Theorem 4.2(b) is that the reduction and the search
find a configuration at every least makespan and every point.

*Not checked:* zero durations; more than 6 cities; $r \ge 4$ against the search (the reduction only, in `scale`);
one plane on more than four cities; the fronts beyond the window of 7 levels; the fractional form of the scaling
test; graphs with flights from a location to itself.

## 9. Review and open points

**Independent adversarial review.** A reviewer who had not taken part in the work was given this paper and the
script, with the statements of the note that the paper cites and the Lean files that §7 names, and asked to check
every proof line by line, to refute the statements with code of its own, and to check that the script tests what
the paper says. Its verdict: **no error in a statement or in a proof, and no counterexample**; Proposition 2.2,
Corollary 2.3, Proposition 3.3, Theorem 4.2(a) and (b), Corollaries 4.3 and 4.4, Propositions 6.2, 6.3, 6.4 and the
hand argument of Example 6.1 are correct, three of them with a hypothesis or a wording to repair. For Theorem
4.2(b) it checked each step for a hidden use of the clique: $\psi$ is a partial injection and at least $r$ tracks
are threads; a thread starts with a flown leg that leaves $C_G$, also when $U$ has the flight $C_I \to C_G$; the
moves only delete or retime legs, so no flight has to exist; the delay cannot break a wait back of another thread,
since no stop occurs twice; the normal form gives a simple path from $C_G$ to $C_I$, which may be the single hub
flight; the new last step needs nonnegative durations only. It read `Moves.lean`, `Normal.lean` and `System.lean`:
they name the network only as a parameter of `Base` and `OK`, `Flies` is opened once, in `OK.delay`, to keep the
duration of the shifted leg, and positivity enters as $\mathrm{dep} < \mathrm{arr}$; `exists_chain_sublist` does
take `Flies N` and needs the restatement of §7. This is a reading of the source, not a compilation with `GFlies`.
(The reviewer read the Lean files before Theorems 5.27, 5.28, 5.30 and 5.32 were merged; positivity is now
`Base.pos` in the form of Theorem 5.30. Remarks 4.6 and 4.7, the sentence on Theorem 5.27 under Definition 4.1 and
the rows of §7 on the new files were written after the review and were not reviewed.)

*Its own code* (no flow model and no solver: a dynamic programme over the joint states of the planes and the
passengers, in unit time; Definition 4.1 evaluated from the text, with every list of routes, every dealing and
every minimal way; nothing imported from `doc/theory/checks`). Examples 2.4, 3.2, 3.4, 4.5, 6.1 and 6.5 recomputed
as written, the census 256 / 29 / 48 / 0 included. Theorem 4.2 in both directions on 1,800 random cases with 1 to
4 cities, durations 1 to 3, costs 0 to 5, $(p, r)$ among $(1, 0), (2, 0), (1, 1), (2, 1), (3, 1), (1, 2), (2, 2),
(1, 3)$ — 1,444 on directed graphs, 990 with a hub flight, 315 where the cities see the hubs only, 450 with $r =
2$, 223 with $r = 3$: **no miss either way**; at the 1,682 cases that it enumerated in full, the least cost of a
configuration is the least cost of a plan at every level from 0 to $M^* + 3$. Propositions 2.2, 3.1, 3.3, 6.2 and
6.4 on 500 cases without hub flight, 438 of them directed: no miss (the condition of Proposition 3.3 held at 276,
every flight was a shortest route at 436). As a control, its comparison fails when the ways are restricted to
the direct flight: 7 misses in 150 cases. *Not finished:* 118 cases too large for its enumeration got existence
queries only, and 112 of these hit its cap; they are evidence neither way. It did not rerun the modes `least`,
`fronts`, `drawn`, `scale`, `flights` and `f2023`: it checked the tables of §5 for arithmetic only.

Its findings, all taken into account:

1. *Overclaim.* The answer said "every plan": Theorem 4.2 is for $t = p + r$, $r \ge 0$. Now said.
2. *Hypothesis.* "A plan exists iff …" in Corollary 4.3 and in §1 needs $p \ge 1$. Added.
3. *Wording.* Proposition 2.2(a) said "the same legs, the same landings" while its proof deleted the legs from a
   location to itself: the statement is now for a plan without such legs.
4. *Wording.* "No network has its closure" (§2, Example 4.5): the closure never has a hub flight; what fails is
   Proposition 2.2(a). Reworded, and Example 4.5 now gives the front without the hub flight.
5. *Wording.* The row of Proposition 3.1 in §0 lacked "no hub flight".
6. *Gap.* Proposition 6.3: a way from a location to itself has no flight; and with the minimal paths only, a way
   has to be replaced by a minimal path, which keeps a timetable. Both added.
7. *Overclaim.* §5.5 said that $p(t, M)/t$ decreases to the fractional optimum (neither computed nor true as
   stated) and that a wrong reduction would have failed the test. Removed; §5.5 now says what the run is: the
   reduction on more plans, checked by the script's own evaluation, without costs.
8. *Script.* The table of §5.2, the counts by $r$ and $p$, "two different routes" and "several points" were not
   printed by any run. The modes `least` and `fronts` now print them, and the mode `tally` merges the records of
   several runs.
9. *Script.* The least makespan of the closure was compared on undirected graphs only, although Proposition 2.2
   is stated for directed ones. `least` now compares it on every graph without hub flight (§5.2), and the
   reviewer's own run covers 438 directed graphs.
10. *Script.* The departures of the legs were checked as a timetable piecewise; `reduce_plan` now checks the
    inequalities of Definition 4.1 on them (`is_timetable`). Two solves whose "no plan" answer would have raised
    an error instead of being read are guarded. Examples 2.4, 3.4 and 4.5 are asserted, not only printed.
11. *Scope.* `selftest` compares the search with an enumeration that shares the dealing, the timetable and the
    ends of the ways with it; an error there is caught only by the flow model. §8 says so.
12. *No error found* in the two bounds of the search (§5.1) and in the restriction of the ways to the minimal
    paths.

*Where it says an error could still hide.* (1) The three moves on a flight graph rest on the Lean proof for
networks and on the reading that it never opens `Flies`: not a compilation. (2) Routes of five flights or more
with several threads on one plane are beyond its enumeration; only the script's reduction covers them. (3) The
passengers of Theorem 4.2(a) with several ways without flight in a row are checked by hand and by the script's
`plan_of`, not by a second builder.

**Open points.**

1. Theorem 4.2 in Lean: done (§10). Left on paper: the flights of the configuration as legs of the plan (Lean
   has the landings), the sentence of Corollary 4.3 on the existence of a plan, and $\omega \le \sigma_n$ in its
   count (the rest of the count is done, §10.5). The list of the
   family that the kernel evaluates (G7 and G8 of §7) is done (§10.4).
2. Zero durations: Remark 4.6 is machine-checked and not tested by data; with a closed walk of flights of
   duration 0 Theorem 4.2(b) is open, as on the clique.
3. $t < p$ is not covered (as for the clique).
4. A shorter list of configurations: bounds on the number of flights of a route, of a block or of a way are not
   known, and the search is cut on the larger cases (§5.2, §5.3).
5. Whether the reduction $f$ of arXiv:2304.14659 can have a point that no plan of $U$ reaches: not on 192 cases,
   not proved.
6. The fractional form of the scaling test on graphs, and graphs with more than 6 cities.

## 10. Lean: the design, and what is machine-checked

This section follows the Lean development of Theorem 4.2 and Corollary 4.3 (`lean/ZenoFront/Threads/`, on
`FlightGraph`, `GFeasible` and `gAchievable` of `Extensions/Graph.lean`). It is updated by each pull request;
the last paragraph says what the kernel has checked so far.

### 10.1 The thread systems are generalised, not copied

The proof of Theorem 5.24(b) of the note works on *thread systems on legs* (`ThreadSys`, `Threads/System.lean`):
the three moves (`Threads/Moves.lean`) and the normal form (`Threads/Normal.lean`), 1,100 lines. Their only
link to the network was the field `flies` of `ThreadSys.Base`, "every live leg is a flight of `N`".

* `ThreadSys.Base` and `ThreadSys.OK` now take a flight graph: `Base (U : FlightGraph n) (M : ℕ)`, with
  `flies : ∀ i ∈ S.live, GFlies U (S.leg i)`. `System.lean`, `Moves.lean` and `Normal.lean` **compile with this
  change and no other**: no proof was touched. This settles point (1) of the reviewer in §9: the three moves and
  the normal form (`ThreadSys.OK.shortcut`, `loop`, `delay`, `exists_normal`, `flown_spec`) are theorems about
  any flight graph, directed or not, with or without flights between the hubs.
* The clique keeps its names: for a network `N`, `Flies N ℓ` and `GFlies N.toGraph ℓ` are the same proposition
  by definition, so the thread system of a plan of a network is a system on `N.toGraph`
  (`Feasible.exists_threadSys` now concludes `S.OK N.toGraph _`), and `Extract.lean` and `Front.lean` read the
  network back (`ThreadSys.OK.flies_network`). Theorem 5.24 and its corollaries are unchanged statements.
* The hypotheses on the durations are stated for a flight graph: `FlightGraph.Positive` is (P),
  `FlightGraph.ZeroAcyclic` is the hypothesis of Remark 4.6, and `FlightGraph.Positive.zeroAcyclic` says that
  (P) implies it. `Network.ZeroAcyclic N` is `N.toGraph.ZeroAcyclic` by definition.
* The chain of a passenger (`exists_chain_sublist`, `Aligned/LegSystem.lean`) took "every leg is a flight of
  `N`" to know that a leg from `C_I` lands in a city. It now takes what it uses, "no leg goes from `C_I` to
  `C_I`", and has the case of §4: a leg from `C_I` to `C_G` is a chain by itself. `exists_chain_idx_of_route`
  is the chain on the legs of a plan for any flights; `Feasible.exists_chain_idx` is its case for a network.
* `GFeasible.dropLoops` and `GFeasible.exists_threadSys` are the first two steps of the proof of Theorem 4.2(b)
  on a flight graph (the legs from a location to itself are removed; a plan with `p` planes and `p + r`
  passengers has a sound thread system of size `r` on its legs, under `U.ZeroAcyclic`). The network forms
  `Feasible.dropLoops` and `Feasible.exists_threadSys` are their corollaries.

### 10.2 The statements

A thread configuration on a flight graph is a new structure (the configurations of Definition 5.23 have a city
for every connection; here a way is a list of locations):

```lean
structure GThreadConfig (n p r : ℕ) where
  route : Fin r → List (Fin n)       -- the inner cities of the return route C_G → … → C_I
  block : Fin p → List (Fin r × ℕ)   -- the flights that a plane flies, in order
  way   : Fin p → ℕ → List (Loc n)   -- the locations where the plane lands on its j-th way, in order
```

A way is given by its landings: the way of plane `k` before its `j`-th flight, from `a`, is the list `a ::
K.way k j` of locations; it has no flight if `K.way k j = []`. `K.Valid U` says: the cities of every route are
distinct; every flight of every route is a flight of `U` (a route may have no city: it is then the hub flight
$C_G \to C_I$, which must be a flight of `U`); every flight is in exactly one block, once; and every way is a
simple path of `U` between the right ends (consecutive locations are joined by a flight of `U`, the last one is
the origin of the next flight of the block, or `C_G`, and no location is repeated). `K.IsTimetable U dep`,
`K.arrival U dep`, `K.landings`, `K.cost c` are those of Definition 4.1, with `pathDur U (a :: K.way k j)` for
the duration of a way, and `gThreadPoints U c p r` is $\mathcal T_U$.

```lean
/-- Theorem 4.2(a). No hypothesis on `U`. -/
theorem GThreadConfig.exists_plan {U : FlightGraph n} {K : GThreadConfig n p r} (hK : K.Valid U)
    {dep : Fin r × ℕ → ℕ} (hdep : K.IsTimetable U dep) :
    ∃ P : Plan n (p + r) p, GFeasible U P ∧ planLandings P = K.landings ∧
      planMakespan P = K.arrival U dep

/-- Theorem 4.2(b), under the hypothesis of Remark 4.6, which (P) implies. -/
theorem GFeasible.exists_gThreadConfig {U : FlightGraph n} (hZ : U.ZeroAcyclic)
    {P : Plan n (p + r) p} (hP : GFeasible U P) :
    ∃ K : GThreadConfig n p r, K.Valid U ∧ ∃ dep, K.IsTimetable U dep ∧
      K.arrival U dep ≤ planMakespan P ∧ K.landings ≤ planLandings P

/-- Corollary 4.3. -/
theorem minimal_gAchievable_iff_gThreadPoints {U : FlightGraph n} (hZ : U.ZeroAcyclic)
    (c : Fin n → ℕ) (x : ℕ × ℕ) :
    Minimal (· ∈ gAchievable U c (p + r) p) x ↔ Minimal (· ∈ gThreadPoints U c p r) x
```

with the forms of `Threads/Front.lean`: `IsParetoFront`, "some plan within $(C, M)$ iff some configuration
within $(C, M)$", and the points with the makespan of a configuration. `K.landings ≤ planLandings P` is an
inequality of multisets of cities: the landings of the configuration are different landings of the plan.

**Against the statements of §4 and §7.**

* $t = p + r$ with $r \ge 0$ is in the types (`Plan n (p + r) p`); $t < p$ is not covered. No statement asks
  $p \ge 1$: with $p = 0$ there is no plan and no configuration unless $r = 0$. The sentence of Corollary 4.3 on
  the existence of a plan (which needs $p \ge 1$) is not formalised; the count of the family was not when the
  three pull requests were merged, and is now Theorem 5.45 of the note (§10.5).
* Flights from a location to itself are allowed in `U` and in a plan. A configuration uses none (its routes and
  its ways repeat no location); the proof of (b) deletes the legs from a location to itself first.
* (b) is proved under `U.ZeroAcyclic` (Remark 4.6), so Theorem 4.2(b) under (P) is a corollary.
* §7 proposed `way : Fin p → ℕ → List (Loc n)` as "the locations of every way"; the list kept is that of the
  landings, without the location where the way starts, so that a way without flight is the empty list.

### 10.3 Pull requests and status

1. *Thread systems on a flight graph* (§10.1): `ThreadSys.Base` on `FlightGraph`; `FlightGraph.Positive`,
   `FlightGraph.ZeroAcyclic`; `exists_chain_idx_of_route`; `GFeasible.dropLoops`, `GFeasible.exists_threadSys`.
2. *Theorem 4.2(a)*: `GThreadConfig` and its plan.
3. *Theorem 4.2(b), Corollary 4.3, Corollary 4.4*: the configuration of a normal thread system on a flight
   graph (`Threads/GraphExtract.lean`), the fronts (`Threads/GraphFront.lean`), the clique theorem read from
   the graph theorem (`Threads/GraphClique.lean`), two instances (`Examples/GraphThreads.lean`).

**Machine-checked: the three pull requests.** No `sorry`, no `native_decide`, the three standard axioms.

| Statement of this paper | Lean | In the note |
|---|---|---|
| Definition 4.1 | `GThreadConfig`, `GThreadConfig.Valid`, `GThreadConfig.IsTimetable`, `GThreadConfig.arrival`, `GThreadConfig.makespan`, `gThreadPoints` | Definition 5.34 |
| Theorem 4.2(a), no hypothesis | `GThreadConfig.exists_plan`, `gThreadPoints_subset_gAchievable` | Theorem 5.35 |
| Theorem 4.2(b), under `U.ZeroAcyclic` (Remark 4.6), hence under (P) | `GFeasible.exists_gThreadConfig`, `GFeasible.exists_gThreadConfig_of_positive`, `gAchievable_dominated_gThreadPoints` | Theorem 5.36 |
| Corollary 4.3: $\mathcal F_U = \mathrm{Min}\,\mathcal T_U$, the Pareto-front form, the level form, the makespans of the configurations | `minimal_gAchievable_iff_gThreadPoints`, `isParetoFront_gAchievable_iff_gThreadPoints`, `gAchievable_le_iff_gThreadPoints`, `minimal_gAchievable_iff_gThreadMakespanPoints` | Corollary 5.37 |
| Remark 4.7: a network without triangle inequality | `minimal_achievable_iff_gThreadPoints`, `isParetoFront_achievable_iff_gThreadPoints` | Corollary 5.37 |
| Corollary 4.4, under (W) of Theorem 5.32 (which (AΔ) implies) | `GThreadConfig.exists_threadConfig`, `Feasible.exists_threadConfig_of_gThreadConfig` | Corollary 5.38 |
| Example 5.9's path and Example 4.5 (one point each, and the front as $\mathrm{Min}\,\mathcal T_U$) | `GraphThreads.Path.mem_gThreadPoints`, `GraphThreads.Path.minimal_gAchievable_iff`, `GraphThreads.HubFlight.mem_gThreadPoints` | Example 5.39 |

**The proof of §4 went through as written.** No step had to be repaired and no statement was weakened. The
last step ("Remove the closed parts of $S$") is `exists_isWay_of_isRoute`: by induction on the route, the way
of the rest is kept after its visit of the starting location if it has one, and extended by the first flight
otherwise. The extraction (`exists_ways_of_isRoute`, `ThreadSys.OK.exists_gThreadConfig`) follows
`Extract.lean` and is shorter, having no case on the ends of a way.

**What stays on paper.**

* "The flights of the configuration are, with their origins and destinations, different legs of the plan"
  (Theorem 4.2(b)), and with it the sentence on a cost per flight after Example 4.5. Lean proves the
  consequence that the theorem uses: the landings of the configuration form a sub-multiset of the plan's.
* "For $p \ge 1$, $U$ has a plan iff …" (Corollary 4.3). Its count is now in Lean in an explicit form (§10.5).
* Finiteness as a computed list was on paper when the three pull requests were merged; it is now in Lean
  (§10.4: G7 and G8 of §7).
* §§2, 3 and 6 (the closure, the reductions).
* $t < p$, and a closed walk of flights of duration 0: open, as for the clique.

**Corollary 4.4 in Lean, and why Theorem 5.24(b) keeps its own proof.** `GThreadConfig.exists_threadConfig`
makes the ways of a configuration on the flight graph of a network direct, under (W), and
`Feasible.exists_threadConfig_of_gThreadConfig` is then the statement of
`Feasible.exists_threadConfig_of_wayShortest` (Theorem 5.24(b) in the form of Theorem 5.32(a)) proved through
the flight graph: nothing was lost. The proof of `Extract.lean` is kept: the note's proof of Theorem 5.24
(steps B6 and B7) is written on it and the ledger cites its declarations. The two share steps B0 to B5, which
are now one set of theorems on flight graphs.

**Sizes.** New Lean: `GraphConfig` 304, `GraphPlan` 184, `GraphPax` 459, `GraphExtract` 345, `GraphFront` 171,
`GraphClique` 194, `Examples/GraphThreads` 144 lines (1,801 in all), and about 100 changed lines in `System`, `Moves`,
`Normal`, `OfPlan`, `Extract`, `LegSystem`, `Extensions/Graph`. Reused without a new proof: `Moves.lean` (663),
`Normal.lean` (438), `System.lean` (299), the threads of a plan in `OfPlan.lean`, and the lemmas on routes,
tracks and partial injections.

*What part (a) reuses and what it repeats.* `Threads/GraphConfig.lean`, `GraphPlan.lean` and `GraphPax.lean`
(about 660 lines) follow `Config.lean`, `ConfigPlan.lean` and `ConfigPax.lean`. The flights of the routes are
read on a `ThreadConfig` without plane (`GThreadConfig.skel`), so their lemmas are those of `Config.lean`, and
the lemmas on lists of legs (`isRoute_flatMap_of_isChain`, the tracks of a partial injection) are shared. The
legs of a way (`pathLegs`, a walk of any length, in place of `hopLegs`, at most two flights) and the passengers
(`GThreadConfig.Valid.next`, the same partial injection on the ways) are written again for the new structure:
`ThreadConfig.Valid` asks a city in every route, which a route made of the hub flight has not, so the old
lemmas do not apply to the new configurations. The other direction would remove the repetition: a configuration
of Definition 5.23 is a configuration on the flight graph of the network (its ways have no flight, one, or
two), so `ThreadConfig.exists_plan` follows from `GThreadConfig.exists_plan`, and `ConfigPlan.lean` and
`ConfigPax.lean` could then be deleted. This is not done: their declarations are cited by the ledger for
Theorem 5.24.

*The reviewer's point (3)* (§9: several ways without flight in a row on the track of a passenger were checked
by hand and by the script only) is settled by `GThreadConfig.Valid.pax_plan`: a way without flight has no leg,
and the route of the passenger goes on with the next way of its track.

### 10.4 The computed front on a flight graph (G7 and G8)

A fourth pull request does steps G7 and G8 of §7. It is Definition 5.40 to Example 5.43 of the note.

**G7, shared and not copied.** §7 planned to redo `Precedence.lean` for `GThreadConfig`. Instead the
precedence graph and its theorems are proved once, for a *block system* (`BlockSys`,
`Threads/BlockSystem.lean`): the lengths of the routes, the blocks, the origins, destinations and durations of
the flights, and a function that gives the duration of every way of every plane. This is all that a timetable
reads. The block system of a `ThreadConfig` has the durations $h$ of Definition 5.23, that of a `GThreadConfig`
the flight time $|W|$ of each way, read on its list of landings (`pathDur`). `Threads/Precedence.lean` keeps
its definitions and its statements, and its proofs are now read from the block system
(`ThreadConfig.arcs_sys`); `Threads/GraphPrecedence.lean` reads the same theorems for a flight graph, in 170
lines without a new proof. `Threads/LongestPath.lean` is used as it is.

**G8.** `Threads/GraphFinite.lean` proves that `simplePaths` is sound and complete (`mem_simplePaths`: its
lists are exactly the simple paths between the two locations), lists the configurations on a flight graph
(`GThreadConfig.enum`: the return routes of the graph, every order of their flights, every cut into blocks, a
simple path for every way) and computes the front (`gThreadFront`).

| Statement | Lean | In the note |
|---|---|---|
| The precedence graph of a configuration on $U$; its solutions are the timetables; a valid configuration has a timetable iff no closed walk is positive; its makespan is computed, and is the largest weight of a walk from the source to the sink | `GThreadConfig.arcs`, `GThreadConfig.feasible_pot_iff`, `GThreadConfig.Valid.exists_isTimetable_iff_noPosCycle`, `GThreadConfig.Valid.makespan_eq_makespanLP`, `GThreadConfig.Valid.isGreatest_weight_of_makespan_eq` | Definition 5.40, Theorem 5.41 |
| `simplePaths` lists exactly the simple paths | `mem_simplePaths` | Theorem 5.42(a) |
| Corollary 4.3, "a finite list": every listed configuration is valid on $U$, every valid one agrees with a listed one | `GThreadConfig.valid_of_mem_enum`, `GThreadConfig.Valid.exists_mem_enum`, `gThreadPoints_eq_enum` | Theorem 5.42(b), (c) |
| The computed front is the Pareto front of $\mathcal T_U$ for every $U$, and of $\mathcal A_U$ under `U.ZeroAcyclic`; for a network, without triangle inequality | `isParetoFront_gThreadPoints_gThreadFront`, `isParetoFront_gAchievable_gThreadFront`, `isParetoFront_achievable_gThreadFront` | Theorem 5.42(c), (d) |
| Example 5.9's path: the fronts $\{(6, 12)\}$, $\{(8, 8)\}$, $\{(10, 8)\}$ for $(t, p) = (2, 1), (3, 2), (4, 3)$; Example 4.5's graph and a directed graph, for $(2, 1)$ and $(3, 2)$ | `GraphThreads.Path.isParetoFront_two`, `GraphThreads.HubFlight.isParetoFront_one`, `GraphThreads.OneWay.isParetoFront_one` and four more | Example 5.43 |

**What the kernel evaluates, and what it does not.** With one return route the kernel evaluates the whole
front on the three graphs (lists of 4 to 96 configurations, a few seconds). The compiled code (`#eval`) goes a
little further, to 120 and 384 configurations, and these values are evaluations, not theorems. With two routes
the compiled code returns the front $[(10, 20)]$ of the path for one plane and three passengers after about
five minutes (720 configurations); it was not run for two planes (5,040 configurations), and the kernel was not
asked for either. The Bellman–Ford table of `LongestPath.lean` is a function of the vertex, evaluated again at
every use, so its cost is exponential in the number of rounds, the number of arcs of the precedence graph. The
limit is in the way the table is defined more than in the size of the list. A table kept as a list and proved
equal to the function would remove it.

**What stays on paper** after this pull request: the count of Corollary 4.3 (done next, §10.5) and its
sentence on the existence of a plan; "the flights of the configuration are legs of the plan"; §§2, 3 and 6; $t
< p$; a closed walk of flights of duration 0.

### 10.5 The size of the family

A fifth pull request counts the lists (`Threads/Count.lean`; Theorems 5.44 and 5.45 and Example 5.46 of the
note).

| Statement | Lean | In the note |
|---|---|---|
| A return route of the list is a simple path of $U$ from $C_G$ to $C_I$; $\sigma \le \omega$; $\sigma \le \rho_n + 1 = \sigma_n$ | `GThreadConfig.isWay_of_mem_routeLists`, `GThreadConfig.length_routeLists_le_maxWays`, `GThreadConfig.length_routeLists_le` | Theorem 5.45(a) |
| The count of Corollary 4.3, explicit: $\lvert\mathcal L_U\rvert \le \sigma^r\, F!\,\binom{F + p - 1}{p - 1}\,\omega^{F + p}$, $F = r(n + 1)$, $p \ge 1$ | `GThreadConfig.length_enum_le`, `GThreadConfig.length_enum_le_maxWays` | Theorem 5.45(b) |
| The computed front has at most $\lvert\mathcal L_U\rvert$ points | `length_gThreadFront_le` | Theorem 5.45(c) |
| On the path of Example 5.9 the bound is the length of the list (6, 24, 60 for one route and one, two, three planes) | `ThreadCounts.Path.bound_eq` | Example 5.46(c) |

Here $\sigma$ is the number of return routes of $U$ and $\omega$ the largest number of simple paths of $U$
between two locations, both computable (`GThreadConfig.routeLists`, `GThreadConfig.maxWays`). The count of
Corollary 4.3 was right; it left the dealings into blocks uncounted, and the explicit bound is added to its
statement. Not in Lean: $\omega \le \sigma_n$ (the count of the corollary in terms of $n$ alone); that every
simple path from $C_G$ to $C_I$ is a listed route, which the bound does not need; an exact count of $\mathcal
L_U$, the number of simple paths depending on the ends. Sizes, by evaluation of the lists, for $p = 1, 2, 3$
and $r = 1$, then $r = 2$: the path, 6, 24, 60 and 720, 5,040, 20,160; Example 4.5's graph, 16, 96, 384 and
592, 6,240, 38,784; the directed graph of Example 5.43(c) of the note, 4, 12, 24 and 74, 390, 1,212.

**What stays on paper** after this one: the sentence of Corollary 4.3 on the existence of a plan; $\omega \le
\sigma_n$; "the flights of the configuration are legs of the plan"; §§2, 3 and 6; $t < p$; a closed walk of
flights of duration 0.
