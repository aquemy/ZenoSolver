# Certificates of fronts on flight graphs

Working paper, 6 December 2026. It states what a certificate of the Pareto front of a MultiZenoTravel
instance on a flight graph is, what its checker verifies, and what is proved in Lean. The numbered
results are in `doc/theory/exact-front.md`, §8: Proposition 8.16 (this pull request), and Theorem 8.17
and Example 8.18 (the next one, with the checker; §3 to §5 below are its design). The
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
| a certificate exists for every front (completeness) | — | not claimed; §6 gives counts on 200 small graphs |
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
  of the 200 graphs of §6 had a fastest point or a floor that no prices verified.)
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

## 5. Examples

Added with the checker (Example 8.18).

## 6. Data

Added with the checker.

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
<mu> ...` and `branch <x> <k> <tree> <tree>`). No line `assume`, no level (the levels are $M_1 - 1$,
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
  small graphs.
* **Other case splits.** The splits are on the numbers of landings in the cities. On a graph the
  number of times a flight is flown is another natural number that every plan has; a charge per flight
  and a split on it would follow the same proof (the accounting of Proposition 8.14 with one more term
  per flight). Not done: §6 does not show a need for it at this size.
* **The reader.** `zeno-check` does not read a graph certificate from a file; the certificates of
  Example 8.18 are Lean terms.
* **Cost of the checker.** The walk program takes time proportional to $M$ times the number of
  flights per leaf, as on the clique; nothing is measured here beyond the four examples, which the
  kernel evaluates in a few seconds.
