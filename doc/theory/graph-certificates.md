# Certificates of fronts on flight graphs

Working paper, 6 December 2026. It states what a certificate of the Pareto front of a MultiZenoTravel
instance on a flight graph is, what its checker verifies, and what is proved in Lean. The numbered
results are in `doc/theory/exact-front.md`, §8: Proposition 8.16, Theorem 8.17, Example 8.18, and for the
case splits on the flights Proposition 8.19, Theorem 8.20 and Example 8.21. The
model is that of `doc/theory/general-graphs.md`, Definition 1.1 (Definition 5.8 of the note).

## 0. Summary

| Statement | Hypotheses | Status |
|---|---|---|
| Proposition 8.16(a): the price bound with charges on the landings (Propositions 3.8 and 8.14) for the plans of a flight graph, with walk and route bounds of the graph | none | **machine-checked** (`GFeasible.price_bound`, `GFeasible.price_bound_landings`, `GFeasible.price_bound_landings_of_mem`) |
| Proposition 8.16(b): the cost floor, from a walk bound without time | none | **machine-checked** (`GFeasible.price_floor`, `GFeasible.price_floor_landings_of_mem`) |
| Proposition 8.16(c): no plan is faster than the shortest route; $t\,D(C_G) \le p\,M$ | $p \ge 1$ for the first | **machine-checked** (`GFeasible.dist_le_makespan`, `GFeasible.carry_bound`) |
| Proposition 8.16(d): the work bound for a potential, $t\,\psi(C_G) \le p\,\lfloor (M + \psi(C_G))/2\rfloor$ | the potential changes by at most the duration along every flight, in both directions | **machine-checked** (`GFeasible.work_bound_div`) |
| Theorem 8.17(a): the bound of a tree of case splits is a lower bound on a flight graph, at a level and without time | $p \ge 1$ | **machine-checked** (`gTreeBound_le`) |
| Theorem 8.17(b): an accepted certificate of a graph instance lists the Pareto front of all the feasible plans of its graph | none (the checker tests $p \ge 1$) | **machine-checked** (`GraphCert.check_sound`) |
| Example 8.18: four complete certificates, evaluated by the kernel | — | **machine-checked** (`GraphCerts.Path.front`, `GraphCerts.OneWay.front`, `GraphCerts.HubFlight.front`, `GraphCerts.Split.front`) |
| Proposition 8.19: the price bound with charges on the numbers of flights as well, for every plan and in boxes on the landings and on the flights | none | **machine-checked** (`GFeasible.price_bound_flights`, `GFeasible.price_bound_flights_of_mem`; the landings alone are the case without charged flights) |
| Theorem 8.20: trees that also branch on the number of flights from one location to another, with leaves charged on the flights; both checkers sound for them, old trees unchanged | $p \ge 1$ | **machine-checked** (`gTreeBoundF_le`, `gTreeBound_leaf`, `gTreeBound_branch`) |
| Example 8.21: the open gap of §6 closed by a split on a flight, evaluated by the kernel | — | **machine-checked** (`GraphCerts.FlightSplit.front`) |
| a certificate exists for every front (completeness) | — | not claimed; §6: on 350 small graphs the Lean checker accepts the certificates of 349 fronts, and of the last with a split on a flight (Example 8.21) |
| the certificate as a file, read by `zeno-check` and `zeno check` | — | not done; §7 proposes the format |

No hypothesis on the graph is used anywhere: the flights may be one-way, a flight may join the two hubs,
a location may have a flight to itself, and flights may last 0. $p \le t$ is not used either.

## 1. What changes from the clique

A certificate of format v1 or v2 holds the hub durations and no central table. Its checkers verify
every bound for all the tables that satisfy an assumption ((H), (T), (A1-NS)), on the least table that
the assumption allows or on the central flights that the certificate lists (Theorems 8.10, 8.13 and
8.15 of the note). On a flight graph the instance is given outright: the certificate holds the flights
with their durations. So

* the plans are simulated on the graph itself (`planOKDur`, which already existed);
* every bound is verified on the graph itself, and no assumption is listed;
* the two closed forms of the clique are gone. The fastest point of a clique certificate is bounded
  by $W = \lceil s\,\min_i (d_i + \bar d_i)/p\rceil$ under (T), and the last cost is $s\,c_{\min}$. On
  a graph neither holds: a plane may fly between the hubs without landing in a city, and the
  shortest route may cross several cities. Both obligations become price bounds, verified like the
  gaps.

The method of the solver is kept: an untrusted search finds the plans, the prices and the trees; the
checker simulates each plan and recomputes each bound.

## 2. The bounds (Proposition 8.16)

Let $U$ be a flight graph on the locations $C_I$, the cities $1, \dots, n$ and $C_G$, with landing costs
$c$, $t$ passengers and $p$ planes. A *walk bound* of $U$ up to $M$ for weights $w$ on the flights, and
a *route bound* of $U$ for prices $\mu$, are those of Proposition 3.8 with the flights of $U$
(`FlightGraph.IsWalkBound`, `FlightGraph.IsRouteBound`).

**(a) The price bound with charges on the landings.** Let $V$ be a walk bound of $U$ up to $M$ for the
charged weights $w_\lambda(a, b) = q\,c(b) - \mu(a, b) + \lambda_b$, $\rho$ a route bound of $U$ for
$\mu$, and $v \le V(M, C_G)$. Every feasible plan $P$ of $U$ with cost $C$ and makespan at most $M$ has
$$p\,v + t\,\rho(C_G) \le q\,C + \sum_x \lambda_x\,L_x(P),$$
and, if its landings are in a box $B$ in which every city with a positive charge has an upper end,
$p\,v + t\,\rho(C_G) - \sum_x \lambda_x\,k_x \le q\,C$. With all charges 0 this is Proposition 3.8(a) on
$U$. If $p \ge 1$ and $V(M, C_G) = +\infty$, no feasible plan of $U$ has makespan at most $M$; with the
weights $-\mu$, if $p\,v + t\,\rho(C_G) > 0$, likewise. If every flight of $U$ is a flight of $U'$ that
lasts at most as long, a walk bound of $U'$ is a walk bound of $U$, and a route bound of $U'$ is a
route bound of $U$.

The proofs are those of Propositions 3.8 and 8.14 word for word: they never use that the network is a
clique. They read a leg only through "it is a flight, of its duration".

**(b) The cost floor.** A *walk bound without time* is a family $V(x) \in \mathbb Z \cup \{+\infty\}$
with $V(C_I) \le 0$ and $V(b) \le V(a) + w(a, b)$ for every flight $a \to b$
(`FlightGraph.IsFreeWalkBound`). It is a walk bound up to every $M$, constant in the time. So with such
a $V$ for the charged weights, the inequalities of (a) hold for **every** feasible plan of $U$,
whatever its makespan. This is what bounds the cost of the last point.

**(c) Shortest routes.** Let $D(x) \in \mathbb N$ with $D(C_I) = 0$ and $D(b) \le D(a) + \delta$ for
every flight $a \to b$ of duration $\delta$ (`FlightGraph.IsDistBound`); the lengths of the shortest
routes from $C_I$ are the largest such numbers. If $p \ge 1$, every feasible plan has makespan at least
$D(C_G)$. For every $p$, $t\,D(C_G) \le p\,M$: the legs that carry a passenger last $D(C_G)$ at least
in all, a leg carries one passenger, and a plane flies for $M$ at most. One inequality per flight is
asked: the graph may be directed.

**(d) The work bound.** A *potential* of $U$ is a family $\psi(x) \in \mathbb N$ with $\psi(C_I) = 0$
and, for every flight $a \to b$ of duration $\delta$, **both** $\psi(b) \le \psi(a) + \delta$ and
$\psi(a) \le \psi(b) + \delta$ (`FlightGraph.IsPotential`). Then every feasible plan with makespan $M$
has $t\,\psi(C_G) \le p\,\lfloor (M + \psi(C_G))/2\rfloor$, the inequality of Proposition 3.7(a). A
potential of a network is a potential of its flight graph (`Network.IsPotential.toGraph`).

**What replaces the symmetry that `zeno` requires.** On the clique the solver takes $\psi$ the lengths
of the shortest routes from $C_I$, capped at their value in $C_G$, and requires a symmetric central
table: the proof charges a plane for the *falls* of its legs as well as for their rises, so $\psi$ must
not fall by more than the duration along any flight. On a directed graph the lengths of the shortest
routes from $C_I$ satisfy the first inequality of (d) only: a one-way flight $a \to b$ may leave a
location far from $C_I$ and land next to it. The condition of (d) is the right one: it is asked of
every flight, in both directions, and it is tested on the graph, not assumed. The largest value
$\psi(C_G)$ of a potential is the length of the shortest route from $C_I$ to $C_G$ in the graph whose
flights are flown both ways (each with its duration); on an undirected graph it is the shortest route
of $U$. With the directed distances only (c) holds, which has no rounding and no term for the returns.

**The three are price bounds.** (c) and (d) are proved in Lean as cases of (a) with no landing cost
($q = 0$):

| bound | prices $\mu(a, b)$ | route bound $\rho$ | walk bound $V(\tau, x)$ |
|---|---|---|---|
| no plan is faster than $D(C_G)$ | 0 | 0 | $0$ if $D(x) \le \tau$, $+\infty$ otherwise |
| $t\,D(C_G) \le p\,M$ | the duration | $D$ | $-\tau$ |
| the work bound | $\max(\psi(b) - \psi(a), 0)$ | $\psi$ | $-\lfloor (\tau + \psi(x))/2\rfloor$ |

So a certificate needs no kind for them: the bound of the fastest point is a price bound with the
weights $-\mu$, and a checker that recomputes the walk bound by dynamic programming gets at least the
value of each line of the table.

**Flights of duration 0, and cycles.** The inequalities of a walk bound are asked of a flight of
duration 0 inside one time, $V(\tau, b) \le V(\tau, a) + w(a, b)$, and the statements hold as they are:
soundness needs no hypothesis. What a flight of duration 0 changes is whether a walk bound *exists*: a
closed walk of flights of duration 0 whose weights sum to less than 0 lets a plane lower its weight
without bound at no time, and then no finite walk bound exists at the locations it reaches. The
dynamic program of the checker runs $n + 2$ rounds of Bellman–Ford over the flights of duration 0
inside each time, and its table is then tested, one inequality at a time; if the test fails the bound
is 0 and the certificate is rejected. Under `FlightGraph.ZeroAcyclic` (no closed walk of flights of
duration 0 between different locations) with no flight of duration 0 from a location to itself, in
particular under `FlightGraph.Positive`, there is no such closed walk and the program returns a walk
bound for every weights. Without time, the same holds for the closed walks of **all** the flights:
the walk bound of (b) exists exactly when no closed walk of flights that $C_I$ reaches has a negative
weight, which is a condition on the prices and the charges, not on the graph.

**One development, not two.** The bounds are proved once, for `GFeasible U P`, in `PriceBound.lean` and
`LandingBound.lean`. A network is the flight graph `Network.toGraph`, with the same flights and the
same plans (`feasible_iff_gFeasible`), so `Network.IsWalkBound`, `Network.IsRouteBound`,
`Feasible.price_bound`, `Feasible.price_bound_landings` and the other declarations of Propositions 3.8
and 8.14 keep their names and statements, and their proofs are now one line each
(`Network.isWalkBound_iff_toGraph`, `Network.isRouteBound_iff_toGraph`). The same is done for the
Boolean checks and the dynamic programs of the checker (`gWalkBoundOK`, `gRouteBoundOK`,
`gWalkTable`, `gRouteTable`; `walkBoundOK` and the others are their values on `N.toGraph`) and for
the bounds of a leaf and of a tree (`gLeafBound`, `gTreeBound`; `leafBound` and `treeBound` are their
values on `N.toGraph` at a level). A parallel copy would have repeated every proof of the two bound
files and of the leaf and tree bounds; here each is written once, and the checkers of formats v1 and
v2 give the same verdicts on the 131 test certificates of `lean/test/certificates` (43 accepted, 88
rejected, `bash lean/test/run.sh`). The work bound of the clique
(`WorkBound.lean`) is left as it is: its proof by rises and falls is kept, and `GFeasible.work_bound_div`
is a second proof, through the price bound.

## 3. Trees of case splits on a flight graph (Theorem 8.17(a))

Trees are those of Theorem 8.15 (`SplitTree`): a leaf states a denominator, charges and prices; a
branch states a city, a number $k$ and two trees. A *level* is a makespan $M$ or "no time". The bound
of a tree in a box, at a level, on a flight graph $U'$ (`gTreeBound`) is computed as in Theorem 8.15,
with at a leaf (`gLeafBound`)

* the route bound of the Bellman–Ford program on $U'$, tested (`gRouteBoundOK`). A location that the
  program does not reach from $C_I$ gets the largest value of its table: on a directed graph a flight
  may leave such a location, and its inequality then holds. (With the value 0 that the clique used, 9
  of the 77 graphs with a one-way flight of the first sample of §6 had a fastest point or a floor that
  no prices verified.)
* the end of the walk bound for the charged weights (`gWalkEnd`): at a level $M$, the value at $(M,
  C_G)$ of the table of the dynamic program over the times $0, \dots, M$, tested (`gWalkBoundOK`);
  without time, the value at $C_G$ of the table of $n + 2$ rounds of Bellman–Ford over all the
  flights, tested (`gFreeBoundOK`).

**Statement.** Let every flight of $U$ be a flight of $U'$ that lasts at most as long (in particular
$U' = U$), and $p \ge 1$. For every tree, box and level, the bound of the tree on $U'$ is at most the
cost of every feasible plan of $U$ in the box whose makespan is at most the level (any makespan,
without time). Theorem 8.15(a) is the case of two networks with the same hub durations.

## 4. Certificates of graph instances (Theorem 8.17(b))

A certificate (`GraphCert`) states

* $n$, $t$, $p$, the landing costs, and the flights as triples (from, to, duration), locations
  numbered 0 for $C_I$, $1..n$ for the cities, $n + 1$ for $C_G$;
* the points $(C_1, M_1), \dots, (C_r, M_r)$ by increasing makespan, each with a plan;
* a tree `fastest`, a tree for each of the $r - 1$ gaps, and a tree `floor`.

The checker `GraphCert.check` accepts when

0. $p \ge 1$, every flight joins two locations of the instance, no ordered pair is listed twice, and
   there are as many plans as points; the points are strictly increasing in makespan and strictly
   decreasing in cost;
1. every plan is feasible on the graph, by simulation, with the cost and the makespan of its point;
2. $M_1 = 0$, or the bound of `fastest` at the level $M_1 - 1$, **with all landing costs 0**, is at
   least 1 (a plan of makespan at most $M_1 - 1$ would cost 0 with these costs);
3. for each gap $i$, the bound of its tree at the level $M_{i+1} - 1$ is at least $C_i$;
4. the bound of `floor`, without time, is at least $C_r$.

All bounds are in the box of all plans, on the graph of the certificate. A tree with one leaf and no
charge is a price bound (Proposition 3.8), so "price" and "split" are one kind.

**Theorem 8.17(b).** If `GraphCert.check` accepts a certificate, its points are the Pareto front of
the feasible plans of its flight graph: `IsParetoFront (gAchievable K.graph K.c K.t K.p) K.front`,
with the notion of the other checkers (`IsParetoFront`), and the form with `Minimal`
(`GraphCert.check_sound_minimal`).

Hypotheses: none on the graph. $p \ge 1$ is tested (with $p = 0$ and $t = 0$ the empty plan has cost 0
and makespan 0, and the bound $+\infty$ of an unreachable $C_G$ would be wrong). $p \le t$ is not
tested and not needed: with more planes than passengers the planes still fly to $C_G$, and the bounds
count them.

## 5. Examples (Example 8.18)

Four certificates are terms of Lean; the kernel evaluates the checker on each (`decide +kernel`), and
Theorem 8.17 gives the front of all the feasible plans. The plans come from the flow model of
`doc/theory/checks/graph_checks.py`, the prices and the tree from a linear program (§6); only the
certificate is trusted.

| instance | graph | $t, p$ | front | bounds |
|---|---|---|---|---|
| `GraphCerts.Path` | the path $C_I$–$a$–$b$–$C_G$ of Example 5.9: durations 1, 2, 1, costs 1, 1 | 3, 2 | $(8, 8)$ | prices |
| `GraphCerts.OneWay` | two cities; the flight $a \to C_G$ is one-way | 2, 1 | $(7, 7), (5, 8), (3, 9)$ | prices |
| `GraphCerts.HubFlight` | one city and a flight $C_I \leftrightarrow C_G$ of duration 3 | 3, 2 | $(8, 4), (4, 5), (2, 8), (0, 9)$ | prices |
| `GraphCerts.Split` | four cities and a one-way flight $C_I \to C_G$ | 2, 1 | $(9, 9), (6, 12), (3, 15)$ | prices, and one case split for the first gap |

**The path has one point.** The brief asked for the path with $t > p$ "so that the front has several
points". It has none of that: for $(t, p) = (1, 1), (2, 1), (3, 1), (2, 2), (3, 2), (4, 2), (4, 3)$ the
front of the path is a single point, $(2, 4)$, $(6, 12)$, $(10, 20)$, $(4, 4)$, $(8, 8)$, $(12, 12)$,
$(10, 8)$, and each is certified (the bound without time reaches the cost of the fastest plan). On a
path every way of a plane lands in both cities, so the cheapest plan is also the fastest. The
certificate of $(8, 8)$ is the one that shows the metric closure wrong: the closure of the path has a
flight $C_I \to b$ and $F_{\bar U}(8) = 5$ (Example 3.2 of `general-graphs.md`), and a checker that
verified the bounds on the closure would accept nothing above 5. The fronts with several points are
the three other instances.

## 6. Data: how many fronts does the route certify?

*Search.* For each bound (fastest point, gap, floor), the linear program of the price bound on the
graph (plane flows in the time-expanded graph, or without time for the floor; passenger flows without
time; a row per city for its landings), then a branch and bound on the fractional numbers of landings,
at most 40 programs; the duals are rounded to integers and each leaf is kept only if the exact integer
evaluation of the checker reaches the target (HiGHS, one thread, in another process).

**What is counted.** A front is *certified* only if `GraphCert.check` accepts its certificate: the
certificate is written as a Lean term and the checker is run on it by `#eval` (the compiled evaluation
of Lean, not the kernel; the kernel is used for the four certificates of Example 8.18). The script that
searches also evaluates every leaf in exact integers, but its verdict is not what the tables report.
The two samples were drawn once, with the generators and seeds below; nothing was tuned on them, except
one rule of the checker, stated after the first table.

**The truth.** For both samples, by the flow model of `doc/theory/checks/graph_checks.py` (integer
plane and passenger flows in the time-expanded graph, CP-SAT, one worker; every plan is decomposed
and simulated): the least makespan, then the least cost at every level above it, each solved to
optimality, until the cost reaches the least cost of integer flows *without time*, which is a lower
bound on the cost of every plan. So every front below is complete: its last cost is proved least by
that bound, independently of the certificates. An instance is *not settled* when the scan reaches its
cap of levels before the cost reaches that bound (the front may go on), and *unfinished* when a solve
passes its time limit; such instances are not in the samples, and are counted.

### Sample 1: random sparse graphs

200 flight graphs: 3 to 5 cities; a random spanning tree on the $n + 2$ locations plus 1 to 4 more
two-way flights, durations 1 to 3, costs 0 to 9 (not all 0); in one third of the draws 1 to 3 directed
flights are removed, in one sixth a flight between the hubs is added (one-way in half of them); $p \in
\{1, 2\}$, $t - p \in \{1, 2, 3\}$; kept when $C_I$ and $C_G$ reach each other and $D + (t - p)(D + D')
\le 26$, $D$ and $D'$ the lengths of the shortest routes between the hubs. Seed 20261206. 123 graphs are
undirected, 77 have a one-way flight, 32 a flight between the hubs. No instance was unfinished; 3 were
not settled at the first cap and were scanned further, to the bound.

| | count |
|---|---|
| fronts | 200, with 278 points: 169 fronts of one point, 11 of two, 7 of three, 8 of four, 3 of six, 2 of eight |
| fronts certified (accepted by the Lean checker) | **200 of 200** |
| … by prices alone | 198 |
| … with one case split in some gap | 2 |
| bounds of the fastest point | 200 of 200 by prices alone |
| bounds of the gaps | 78: 74 by prices alone, 4 with one case split |
| bounds of the cost floor | 200 of 200 by prices alone |
| open | 0 |

169 of the 200 fronts have a single point: on a sparse graph the fastest plan is usually also the
cheapest. This sample says that the fastest point and the floor are certified by prices on such
graphs, also with one-way flights; it says little about the gaps.

*One rule of the checker came from this sample.* With the value 0 at the locations that the route
program does not reach from $C_I$ (the rule of the clique, where every location is reached), 9 of the
77 graphs with a one-way flight had a fastest point or a floor that no prices verified: a flight
leaving an unreached location failed its inequality. The rule of §3 (the largest value of the table)
is sound for the same reason as any route bound, since the inequalities are tested, and these 9 fronts
are then certified.

### Sample 2: graphs built to have trade-offs

Every city has a speed $s \in \{1, 2, 3\}$; a flight lasts the larger speed of its two ends (a hub has
speed 1) plus 0 or 1; the landing cost is $3(3 - s) + 3 \pm 1$ for $s \in \{1, 2\}$ and 0 to 2 for $s
= 3$: the fast city is the dear one, and a slow cheap detour exists (at least one city of each of the
speeds 1 and 3). A spanning tree plus 2 to 5 more two-way flights; in one third of the draws 1 to 3
directed flights are removed, in one third a slow flight between the hubs (duration 4 to 7, one-way
in half of them) is added; 3 to 5 cities, $p \in \{1, 2\}$, $t - p \in \{1, 2, 3\}$. Seed 20261207.
**Kept only when the true front has at least 3 points.** Of 1,031 draws, 528 were dropped for a
horizon $D + (t - p)(D + D') > 22$, 320 for a front of fewer than 3 points, 30 were unfinished (a
solve passed 10 s) and 3 not settled (22 levels above the least makespan); 150 were kept: 76
undirected, 74 with a one-way flight, 89 with a flight between the hubs; $t$ from 2 to 5. Larger $t$
was not tried: the flow model already passes its limit on 30 draws.

| | count |
|---|---|
| fronts | 150, with 700 points: 36 of three points, 59 of four, 18 of five, 19 of six, 18 of seven to fifteen |
| fronts certified (accepted by the Lean checker) | **149 of 150** |
| … by prices alone | 93 |
| … whose worst gap needs one case split | 53 |
| … two case splits | 2 |
| … three or more (four) | 1 |
| fronts not certified | 1 (one gap open) |
| bounds of the fastest point | 150 of 150 by prices alone |
| bounds of the cost floor | 150 of 150 by prices alone |
| bounds of the gaps | 550: 417 by prices alone, 127 with one case split, 4 with two, 1 with four, **1 open** |

*The open gap.* Three cities, a flight between the hubs, $t = 4$, $p = 2$, five points; below the
point of makespan 15 the cost to prove is 32 and the linear program of the price bound gives 25, with
whole numbers of landings in every city, so no case split on the landings applies: the best bound is
25, a relative distance of $7/32 = 22\%$. As a probe only (linear programs, no certificate, nothing
verified by a checker), a branch and bound that may also split on the number of times a *flight* is
flown closes this gap with one split on a flight and one on a landing.

*Closed since.* With the case splits on the flights (Proposition 8.19, Theorem 8.20) the gap has a
certificate that the kernel accepts (Example 8.21): one split on the number of flights $C_I \to 1$
(at most 0, or at least 1), then one on the landings in city 1, three leaves, $q = 1$, two of them
charged on the flight $C_I \to 1$. Sample 2 is now **150 of 150**, and the two samples 350 of 350.

### Reading

On these sizes (3 to 5 cities, $t \le 5$, $p \le 2$) the route works: 349 of 350 fronts are certified
by certificates that the Lean checker accepts, 1,327 of 1,328 bounds. The fastest point and the cost
floor never needed a case split (350 of 350 each); a gap needs one in 136 of 628 cases (22%), and in
24% of the gaps of the sample built for trade-offs. The denominators stay small (at most 3), the
trees too (at most 4 branches). What this does not say: nothing about larger instances, where the
price bound of the clique is known to stay below the cost on some gaps whatever the prices (experiment
E18, class c), nor about the time of the search, which is here a linear program per node on tiny
graphs. The floor is the bound that the brief did not list; it closed everywhere, though it drops the
times of both the planes and the passengers.

*Files* (scratch folder of the session, not in the repository:
`.claude/session-tools/work/lean-graph-bounds/data/`): `truth.py` and `extend.py` (sample 1),
`truth3.py` (sample 2), `gsplit.py` (the search), `tolean.py` and `allcheck.py` (the Lean terms and
the run of the checker), `report.py`, `probe_flights.py`, and `results/` (the fronts with their plans,
the trees, the two reports). The splits on the flights: `.claude/session-tools/work/lean-flight-splits/data/`,
`fsplit.py` (the search with splits on the flights, and the exact evaluation of a leaf),
`tolean_f.py`, `e22_flights.py`, `e22_annotate.py`, `e22_tolean.py` and their outputs.

## 7. What the solver work needs

**A certificate format for graphs.** Proposed, not implemented (no reader in Lean or in C++):

```
zeno-certificate 3
graph <n> <t> <p>
c <c_1> ... <c_n>
flights <k>
<from> <to> <duration>          (k lines; each ordered pair at most once)
front <r>
<C_1> <M_1>
...
plan <i> <p>                    (as in formats 1 and 2)
...
fastest <tree>
lower-bounds <r - 1>
<i> <tree>
...
floor <tree>
end
```

with `<tree>` the trees of the kind `split` of format 2 (`leaf <q> <m> <x> <ch> ... <k> <from> <to>
<mu> ...` and `branch <x> <k> <tree> <tree>`), and the two nodes of Theorem 8.20, proposed for
format 2 as well: `fbranch <from> <to> <k> <tree> <tree>` (at most `k` flights from `<from>` to `<to>`,
or at least `k + 1`) and `fleaf <q> <m> <x> <ch> ... <f> <from> <to> <kappa> ... <k> <from> <to> <mu>
...`, a `leaf` with `f` charged flights between the charges and the prices; locations numbered as in
the prices. No line `assume`, no level (the levels are $M_1 - 1$,
$M_{i+1} - 1$ and "no time"), no kind.

**What `zeno check` must implement**, to agree with `GraphCert.check`:

1. the header tests of §4, item 0;
2. the simulation of a plan on a duration table with missing flights (the simulator of format 2 with
   listed central flights is close: a leg must be a listed flight, of its duration; hub–hub legs and
   legs from a location to itself are allowed when listed);
3. the evaluation of a leaf on the graph (`evaluateSplit` of the solver is the model): the walk
   program over the times $0..M$ with the flights of the graph, and its test; **the walk program
   without time** ($n + 2$ rounds of Bellman–Ford over all the flights, then the test of every flight)
   for `floor`; the route program, with the largest value of its table at the locations it does not
   reach; the formula $\lceil (p\,v + t\,\rho(C_G) - \sum_x \lambda_x k_x)/q\rceil$, $+\infty$ when
   $C_G$ is not reached, 0 when a test fails;
4. the three uses: `fastest` with all costs 0 against 1, the gaps against $C_i$, `floor` against $C_r$.

**What the solver must find**, by any means: the plans (a search on the graph: the flow model here; the
thread configurations of Theorem 5.36 for $t = p + r$); the prices, by the linear program of §6 on the
graph; the trees, by the branch and bound of experiment E22 with that program; and the program without
time for the floor.

## 8. What stays open

* **Completeness.** No theorem says that a front has a certificate. The price bound drops the times
  of the passengers, and the floor drops the times of the planes too; §6 counts what this loses on
  small graphs (one gap of 628, no fastest point and no floor of 350).
* **Other case splits.** Done for the number of times a flight is flown: Proposition 8.19 (one
  charge per flight in the accounting of Proposition 8.14) and Theorem 8.20 (a branch on a flight in
  the trees of both checkers). A count, untrusted (linear programs with HiGHS, integer leaves checked
  by an evaluation written in Python, then the trees evaluated by Lean's `treeBound` with `#eval`, the
  compiled evaluation, not the kernel), on the 144 gaps of experiment E22 that no tree on the landings
  closed, on the least table that (T) allows: a branch and bound on the landings and then on the
  flights, 200 programs at most per gap, closes **123**; `treeBound` reaches the cost at all 123. 106
  of the 123 trees branch on a flight at least once; the 17 others branch on the landings only and
  close because this search allows 200 programs where E22 allowed 60. 21 stay open: at 18 the search
  ends at a fractional plan with whole numbers of landings and of flights, and 3 meet the limit. The
  solver does not search for these trees, and no file reader reads them yet. Other natural numbers
  (the departures from $C_I$ or the arrivals in $C_G$ by a time, E18) are not done.
* **The reader.** `zeno-check` does not read a graph certificate from a file; the certificates of
  Examples 8.18 and 8.21 are Lean terms.
* **Cost of the checker.** The walk program takes time proportional to $M$ times the number of
  flights per leaf, as on the clique; nothing is measured here beyond the four examples, which the
  kernel evaluates in about 5 s together, and the 349 certificates of §6, which `#eval`
  runs through the checker in about 12 s together.
