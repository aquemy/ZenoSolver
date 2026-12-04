# Thread configurations: the front for $t = p + r$

*Working paper.* For an instance with a crossed pair of cities no theorem of the note gives the front when $2 \le p <
t$. §7 of `doc/theory/guarantees.md` ("the guarantees paper") settled $t = p + 1$ on paper: a plan is $p$ routes and
one *return thread*, the thread can be taken through distinct cities (its Lemma 7.6), and under (AΔ) the front is the
Pareto set of a finite list, the *run configurations* (its Definition 7.5 and Theorem 7.7). Its last paragraph asks
what $r = t - p \ge 2$ adds. Experiment E18 found that 344 of the items that `zeno` does not certify lack a plan, all
with $t \ge p + 2$, each better plan flying between central cities.

The working conjecture was: **for $t = p + r$ every plan is dominated by a thread configuration, $p$ routes and $r$
simple return threads, whose makespan is the longest path of its precedence graph.** This paper

1. defines thread configurations for every $r$ (§2), and says what they have that run configurations had not: a
   plane on two threads, two threads through one city, two threads on one flight;
2. tests the conjecture on data before anything else (§4): the family against the flow model on least makespans and
   on fronts with costs, for $r = 2$ and $r = 3$, and the scaling test of §15 of `doc/theory/general-crossed.md` ("the
   general paper"). **There is no miss**;
3. tests the three candidates for the proof step. (i) *Each thread can be made simple with the other fixed* and
   (iii) *the landings of the configuration are among the plan's* hold on every plan tried; (ii) *two threads that
   meet can exchange their ends* is true at a common node of the time-expanded network, where it changes nothing,
   and false at a common city, where the two visits may be apart in time (Example 4.3). It is not needed;
4. observes that, with (i), the proof of the guarantees paper for $r = 1$ goes through for every $r$, once the
   condition that makes $r$ paths the empty flights of a plan is stated for the $r$ paths together (the *packing
   condition*, Definition 1.1). So the conjecture is proved on paper, by that argument: Lemma 3.1 and Theorem 3.2.
   The proof was written after the data and is run on them, step by step, as an algorithm (§4.2);
5. shows by the smallest examples met that none of the natural restrictions of the family holds (§4.5): threads
   without common city, without common flight, on different planes, with one flight per plane, or all equal.

**Nothing here is machine-checked.** §3 is proved on paper from the flow model of the general paper and §7 of the
guarantees paper, which are not machine-checked either. The computations of §4 and §6 check the statements on
samples with at most four cities (five in one example); they are not proofs, and no statement of §3 rests on one.
"The note" is `doc/theory/exact-front.md`.

## 0. Summary

Throughout $1 \le p$, $r = t - p \ge 1$, every flight between two different locations lasts at least 1, and flights
$x \to x$ are ignored.

| Result | Hypotheses | Status |
|---|---|---|
| Lemma 1.2: the plans with plane flow $Y$ and $p + r$ passengers are the thread systems of size $r$ for $Y$ | flights at least 1 | proved (Lemma 7.1 of the guarantees paper, restated) |
| Definition 2.1: thread configurations; the makespan is a longest path | — | definition |
| Lemma 3.1: a plan with $t = p + r$ gives one, with landings among its own, whose $r$ threads each visit every location once | flights at least 1 | proved on paper; the reduction ran on TBD plans (§4.2) |
| Theorem 3.2: (a) a thread configuration with a timetable is flown by a plan; (b) every plan with $t = p + r$ is weakly dominated by one, with landings among the plan's | (b): (AΔ) | proved on paper; checked on TBD least makespans and TBD fronts (§4.1), and the reduction on TBD plans (§4.2, §4.3) |
| Corollary 3.3: the front for $t = p + r$ is the Pareto set of a finite list of configurations | (AΔ) | proved on paper |
| Candidate (ii), exchange of ends at a common city | — | false (Example 4.3); not needed |
| Restricted families (no common city, no common flight, no plane on two threads, one flight per plane, equal routes) | — | each loses a least makespan (Examples 4.4 to 4.7) |

## 1. Setting

The model, the time-expanded network $N_M$ and the flow model are those of §7 of the guarantees paper: nodes $(a,
\tau)$, $0 \le \tau \le M$, waiting arcs $(a, \tau) \to (a, \tau + 1)$ and flight arcs $(a, \tau) \to (b, \tau +
\mathrm{dur}(a, b))$; the feasible plans of makespan at most $M$ are the pairs $(Y, C)$ of integral flows from $(C_I,
0)$ to $(C_G, M)$, $Y$ of value $p$ and $C$ of value $t$, with $C \le Y$ on every flight arc. The cost of a plan is
that of the landings of $Y$ and its makespan depends on $Y$ only. $H(Y)$ is the graph on the nodes of $N_M$ with the
flight arcs and the waiting arcs on which $Y \ge 1$, and the reverse $(a, \tau + 1) \to (a, \tau)$ of every waiting
arc. A path $P$ of $H(Y)$ *uses forward* its flight arcs and its waiting arcs, and *uses in reverse* the waiting
arcs whose reverse it takes; $\chi_P$ is $1$ on the former, $-1$ on the latter, 0 elsewhere. $w_x = d_x + \bar d_x$.
(AΔ) is the triangle inequality on all flights: every flight exists and is a shortest route (the flow paper,
Lemma 2.1). A plan $\pi'$ *weakly dominates* $\pi$ if its cost and its makespan are at most those of $\pi$.

**Definition 1.1 (thread systems).** Let $Y$ be an integral flow of value $p$ in $N_M$. A *thread system of size
$r$ for $Y$* is a list of $r$ paths $P_1, \dots, P_r$ of $H(Y)$ from $(C_G, M)$ to $(C_I, 0)$, each without repeated
node, such that every flight arc and every waiting arc $a$ of $N_M$ is used forward by at most $Y(a)$ of them (the
*packing condition*). The paths are the *threads*. A thread is *simple* if its nodes at each location are
consecutive on it.

For $r = 1$ the packing condition says that the path is in $H(Y)$, and a thread system is the path of Lemma 7.1 of
the guarantees paper. For $r \ge 2$ it is more than "each path is in $H(Y)$": two threads on one flight arc need two
planes on it, and two threads that wait forward on one waiting arc need two planes on the ground. Uses in reverse
are free: a thread that waits back is a passenger who waits without a plane.

**Lemma 1.2 (plans and thread systems).** Let $Y$ be an integral flow of value $p$ in $N_M$.

* (a) If $P_1, \dots, P_r$ is a thread system for $Y$, then $C = Y - \sum_k \chi_{P_k}$ makes $(Y, C)$ a plan with
  $p + r$ passengers.
* (b) If $(Y, C)$ is a plan with $p + r$ passengers, $Y$ has a thread system of size $r$.

*Proof.* (a) Each $\chi_{P_k}$ has divergence $-1$ at $(C_I, 0)$, $+1$ at $(C_G, M)$ and 0 elsewhere, so $C$ is an
integral flow of value $p + r$. On a flight arc used by $u$ threads, $u \le Y$ and $C = Y - u \in [0, Y]$. On a
waiting arc used forward by $u$ threads and in reverse by $b$, $C = Y - u + b \ge 0$. (b) By Lemma 7.1 of the
guarantees paper, $E = Y - C$, read as a nonnegative flow on $H(Y)$ ($E$ on the flight arcs and on the waiting arcs
where it is positive, $-E$ on the reverse of the waiting arcs where it is negative), is the sum of $r$ paths from
$(C_G, M)$ to $(C_I, 0)$ and of closed walks; the paths may be taken without repeated node, a closed part of a path
being counted with the closed walks. The number of paths that use an arc forward is at most the value of that flow
on it, which is $E \le Y$ on a flight arc and $\max(E, 0) \le Y$ on a waiting arc, as $C \ge 0$. $\square$

In (b) the closed walks of empty flights and waits are dropped: the plan of (a) for the thread system has the plane
flow $Y$, hence the cost and the makespan of $(Y, C)$, and other passengers.

*Rests on:* Lemma 7.1 of the guarantees paper. *New:* the packing condition, which is what Lemma 3.1 keeps.

## 2. Thread configurations

**Definition 2.1 (thread configurations).** A *thread configuration* for $p$ planes and $p + r$ passengers consists
of

* $r$ *return routes*, a list in which a route may occur several times: route $k$ is $C_G = y^k_0 \to y^k_1 \to
  \dots \to y^k_{m_k} = C_I$ through distinct cities, $m_k \ge 2$, with its *flights* $e^k_i = (y^k_{i-1} \to
  y^k_i)$, $1 \le i \le m_k$, of durations $\ell^k_i$. The flights of two routes are different flights, even when they
  have the same origin and the same destination;
* a partition of the set of all the flights $\{e^k_i\}$ into at most $p$ lists, the *blocks*: a block lists the
  flights that one plane flies, in the order in which it flies them, whatever their routes;
* a city for each time a block goes from $C_I$ to $C_G$ (a *connection*), and a city for each plane without block.

The plane of a block $(f_1, \dots, f_j)$ flies from $C_I$ to the origin of $f_1$, then $f_1$, then to the origin of
$f_2$, and so on, and after $f_j$ to $C_G$; "to" is nothing if it is already there, the direct flight if there is
one, and $C_I \to z \to C_G$ through the connection's city $z$ otherwise. A plane without block flies $C_I \to x \to
C_G$. A *timetable* gives every flight $e^k_i$ a departure $\mathrm{dep}^k_i$ such that the legs of every block
follow one another from time 0, and
$$\mathrm{dep}^k_{i+1} \;\le\; \mathrm{dep}^k_i + \ell^k_i \qquad (1 \le k \le r,\ 1 \le i < m_k).$$
The *makespan* of the configuration is the least latest arrival over its timetables ($\infty$ if it has none), and
its *cost* that of the landings of its planes.

For $r = 1$ this is Definition 7.5 of the guarantees paper. No direct flight is needed between the two hubs only:
a flight never ends in $C_G$ and never starts in $C_I$, so a plane goes from $C_I$ to $C_G$ at a connection, at the
start of its block or after a flight into $C_I$.

**The makespan is a longest path.** The timetables are the solutions of a system of difference constraints on the
departures. Let $h(a, b)$ be the duration of "to" from $a$ to $b$: 0 if $a = b$, $w_z$ at a connection through $z$,
the duration of the direct flight otherwise. The *precedence graph* has a source $s$, a sink $s'$, the flights as
nodes, and the arcs

* $e^k_{i+1} \to e^k_i$ of weight $-\ell^k_i$ (the thread: $\mathrm{dep}^k_i \ge \mathrm{dep}^k_{i+1} - \ell^k_i$);
* for a block $(f_1, \dots, f_j)$: $s \to f_1$ of weight $h(C_I, \text{origin of } f_1)$; $f_i \to f_{i+1}$ of weight
  $\ell(f_i) + h(\text{destination of } f_i, \text{origin of } f_{i+1})$; $f_j \to s'$ of weight $\ell(f_j) +
  h(\text{destination of } f_j, C_G)$.

The configuration has a timetable iff this graph has no cycle of positive weight; then the largest weights of the
paths from $s$ to the flights are a timetable (the earliest one), and the makespan is the larger of the largest
weight of a path from $s$ to $s'$ and of the $w_x$ of the planes without block: a maximum of finitely many sums of
durations. A cycle passes through arcs of threads and of blocks alternately; it is positive when the planes of the
blocks cannot fly their flights in the order of the blocks and also leave each flight of a thread before the
previous one arrives.

**What $r \ge 2$ has that $r = 1$ had not.**

* (F1) *A plane on two threads.* A block may list flights of several routes, in any order.
* (F2) *Two threads through one city.* Two routes may pass through the same city. Nothing links the two visits:
  each is a passenger who waits there, from the departure of the next flight of its route to the arrival of the
  previous one, and the two waits may overlap or not.
* (F3) *Two threads on one flight.* Two routes may have a flight with the same origin and the same destination.
  These are two flights of the configuration, each with its departure: one plane flies them at two times, or two
  planes fly them, possibly at the same time. A route may also occur twice: then all its flights do.
* (F4) *The threads of a plan are not unique.* Two threads of a plan that pass through one node of $N_M$ can exchange
  their ends there; the empty flow $\sum_k \chi_{P_k}$, hence the plan, does not change. So a plan may be the plan of
  several configurations, which differ by the routes to which the flights are given.
* (F5) *No closed walk.* The empty flow of a plan is $r$ threads and closed walks of empty flights and waits (Lemma
  7.1 of the guarantees paper). A configuration has none; Lemma 1.2(b) drops them without changing the planes.
* (F6) *No merging and no revisit.* Each flight of a configuration belongs to one route, and each route passes
  through a city once. Whether plans need threads that come back to a city is the question of Lemma 3.1.

**What "simple" means for $r$ threads.** Each thread is simple: its route passes through distinct cities. Nothing is
asked of two threads together. The stronger readings (routes without common city, without common flight, on
different planes) are restrictions of the family, and each loses plans (§4.5).

**Example 2.2 (Example 4.4 of the guarantees paper).** Five cities, $d = (5, 3, 4, 1, 5)$, $\bar d = (1, 5, 2, 3,
3)$, $c = (9, 0, 9, 9, 3)$, the table of that example, $t = 4$, $p = 2$. The point $(15, 22)$ of its front, which
no plan without central flight reaches, is the thread configuration with the routes $C_G \to 5 \to 2 \to C_I$ and
$C_G \to 2 \to C_I$ and the blocks $(2 \to C_I,\ 2 \to C_I,\ C_G \to 5)$, with a connection through city 4 before its
last flight, and $(5 \to 2,\ C_G \to 2)$. The two routes have the city 2 and the flight $2 \to C_I$ in common (F2,
F3), and both planes fly flights of both routes (F1).

## 3. The theorem

**Lemma 3.1 (threads that visit every location once).** Let $(Y, C)$ be a plan of makespan at most $M$ with $p$
planes and $p + r$ passengers. There are an integral flow $Y'$ of value $p$ in $N_M$, with $Y' \le Y$ on every flight
arc, and a thread system of size $r$ for $Y'$ all of whose threads are simple. So the flights of each thread, in
order, form a return route through distinct cities, and the plan of Lemma 1.2(a) has makespan at most $M$ and
landings that form a sub-multiset of those of $(Y, C)$.

*Proof.* Among the pairs of an integral flow $Y'$ of value $p$ with $Y' \le Y$ on the flight arcs and a thread system
$P_1, \dots, P_r$ for $Y'$, take one with the fewest flight arcs of $Y'$, counted with $Y'$, and then the fewest
flight arcs of the threads, counted with their uses; $Y$ with a thread system of Lemma 1.2(b) is one. Suppose that
a thread, say $P_1$, passes $(y, \tau_1)$ and later $(y, \tau_2)$, with a flight arc in the part $Q$ of $P_1$ between
them.

*Case $\tau_2 \le \tau_1$.* Replace $Q$ in $P_1$ by the reversed waiting arcs from $(y, \tau_1)$ to $(y, \tau_2)$.
The result is a walk of $H(Y')$ from $(C_G, M)$ to $(C_I, 0)$; it contains a path $P'_1$, obtained by deleting
closed parts. $P'_1$ uses forward only arcs that $P_1$ used forward, so $P'_1, P_2, \dots, P_r$ is a thread system
for $Y'$, with fewer flight arcs: a contradiction.

*Case $\tau_2 > \tau_1$.* Let $W$ be the path of waiting arcs from $(y, \tau_1)$ to $(y, \tau_2)$ and $Y'' = Y' -
\chi_Q + \chi_W$. $\chi_Q$ and $\chi_W$ have the same divergence, so $Y''$ is an integral flow of value $p$. It is
nonnegative: on an arc that $Q$ uses forward, $Y' \ge 1$ by the packing condition, and the other terms add. On the
flight arcs $Y'' \le Y'$, with fewer of them, as $Q$ has one. Let $P''_1$ be $P_1$ with $Q$ replaced by $W$, a walk.
For an arc $a$ let $u(a)$ be the number of uses forward of $a$ by $P_1, \dots, P_r$ and $u''(a)$ that by $P''_1, P_2,
\dots, P_r$, a walk counting as often as it passes. We claim $u'' \le Y''$ on every flight arc and every waiting
arc.

* $a$ not on $W$. If $Q$ uses $a$ forward, $u''(a) = u(a) - 1 \le Y'(a) - 1 = Y''(a)$ ($P_1$ is a path, so it uses
  $a$ once). If $Q$ uses $a$ in reverse, $u''(a) = u(a) \le Y'(a) < Y''(a)$. Otherwise nothing changes.
* $a$ on $W$. $P''_1$ uses $a$ forward on $W$, and elsewhere as often as the part of $P_1$ outside $Q$. If $Q$ uses
  $a$ forward, $u''(a) = u(a)$ and $Y''(a) = Y'(a)$. If $Q$ uses $a$ in reverse, $u''(a) = u(a) + 1$ and $Y''(a) =
  Y'(a) + 2$. Otherwise $u''(a) = u(a) + 1$ and $Y''(a) = Y'(a) + 1$.

So every arc that $P''_1, P_2, \dots, P_r$ use forward has $Y'' \ge 1$: they are a walk and paths of $H(Y'')$.
$P''_1$ contains a path, which uses forward at most what $P''_1$ does. This is a thread system for $Y''$, and $Y''$
has fewer flight arcs than $Y'$: a contradiction.

So the nodes of every thread at each location are consecutive: every thread is simple. A location is then left by
at most one flight of a thread, so its flights form a walk from $C_G$ to $C_I$ that repeats no location. The last
claim is Lemma 1.2(a); the landings of the plan are those of $Y'$. $\square$

In both cases only the thread $P_1$ changes: *each thread is made simple with the others fixed* (candidate (i)).
What changes for the others is the plane flow under them, and the packing condition is what survives: where $P_2$
shared a flight arc of $Q$ with $P_1$, two planes flew it, and one still does.

*Rests on:* Lemma 1.2. *New:* the packing condition as the invariant; the surgery is that of Lemma 7.6 of the
guarantees paper. The proof does not use the central table.

**Theorem 3.2 (thread configurations give the front for $t = p + r$).** Let $t = p + r$, $r \ge 1$.

* (a) A thread configuration with a timetable is flown by a feasible plan with its landings, hence its cost, and
  the latest arrival of the timetable as makespan.
* (b) Assume (AΔ). Every feasible plan of makespan at most $M$ is weakly dominated by the plan of a thread
  configuration that has a timetable of makespan at most $M$ and whose landings form a sub-multiset of the plan's.

*Proof.* (a) The routes of the planes and the timetable give a plane flow $Y$ (a plane waits wherever it is early,
and in $C_G$ at the end; $M$ is the latest arrival). For each route $k$ let $P_k$ be the path that waits back from
$(C_G, M)$ to $(C_G, \mathrm{dep}^k_1)$, flies $e^k_1$, waits back in $y^k_1$ from $\mathrm{dep}^k_1 + \ell^k_1$ to
$\mathrm{dep}^k_2$, flies $e^k_2$, and so on, and waits back in $C_I$ to time 0. It repeats no node, the cities of
the route being distinct. The threads use forward flight arcs only. Two flights of the configuration on one flight
arc leave at the same time, so they are in two blocks, and as many planes fly the arc as there are such flights:
the packing condition holds, and Lemma 1.2(a) gives the passengers.

(b) By Lemma 3.1 we may take the plan's $Y$ with a thread system $P_1, \dots, P_r$ of simple threads. The *runs* of
a thread are its maximal sub-paths of flight arcs and forward waiting arcs. As in the proof of Theorem 7.7(b) of the
guarantees paper, for each thread: every run contains a flight arc (a run of forward waits alone would lie between
two waits back at one location, and the thread repeats no node); the thread neither begins nor ends with a forward
arc; so its runs $R_1, \dots, R_q$, in its order, with $R_i$ from $(u_i, \mathrm{dep}_i)$ to $(v_i, \mathrm{arr}_i)$,
have $u_1 = C_G$, $v_q = C_I$, $v_i = u_{i+1}$, the locations $u_1, v_1, \dots, v_q$ distinct, and
$\mathrm{dep}_{i+1} < \mathrm{arr}_i$.

*Step 1: each run on one plane.* By the packing condition, $Y$ minus the sum of the $\chi$ of the runs of all the
threads is nonnegative. Add to it, for every run, one arc from its first node to its last: the result is a flow of
value $p$ on a graph without cycle, a sum of $p$ paths, and putting the runs back gives $p$ routes each of which
contains every run it meets. (Two runs of two threads may share arcs; they are then on two routes.)

*Step 2: direct flights.* Give every plane a new route, as in the guarantees paper. If its old route contains runs,
it flies from $C_I$ to the origin $u$ of the first of them and waits there; it flies the flight $u \to v$ of that
run so as to arrive when the run did; it leaves at once for the origin of its next run and waits there; and so on;
after its last run it flies to $C_G$. "Flies from $a$ to $b$" is nothing if $a = b$, the direct flight if there is
one, and $C_I \to z \to C_G$ if $a = C_I$ and $b = C_G$, through a city $z$ of a segment of the old route between
these two points that joins $C_I$ to $C_G$. A run from $C_G$ to $C_I$, which is then the only run of its thread, is
flown as $C_G \to z \to C_I$ through a city $z$ of the run, arriving when the run did. A plane without run flies
$C_I \to z \to C_G$ through a city $z$ of a segment of its old route that joins $C_I$ to $C_G$. *Times.* Under (AΔ)
a direct flight is a shortest route, and a route from one hub to the other through $z$ lasts at least $w_z$. So,
along its new route, the plane reaches the origin of each of its runs no later than on its old route, hence by the
time the run began; its new flight leaves no earlier than the run began, as the run lasted at least as long; and it
reaches $C_G$ by $M$. *Landings.* The landings of the new route are landings of different legs of the old one: the
leg by which the old route reached the origin of a run, the last leg of the run that lands in its end, a leg that
lands in $z$. *Threads.* Let $Y'$ be the new plane flow. For each thread follow the new flights of its runs in
order; from $(v_i, \mathrm{arr}_i)$ wait back to the departure of the new flight of $R_{i+1}$ if it is no later than
$\mathrm{arr}_i$, and forward to it otherwise. Each is a path whose nodes at each location are consecutive.
*Packing.* A flight arc is used once by each new flight on it, and as many planes fly it. A thread waits forward at
$u_{i+1}$ from $\mathrm{arr}_i$ to the new departure of $R_{i+1}$, and the plane of $R_{i+1}$ is on the ground there
from $\mathrm{dep}_{i+1} < \mathrm{arr}_i$ to that departure. If two threads wait forward on one waiting arc, their
two runs are on two planes: were they on one plane, which flies the run $R$ before the run $R'$, the wait before $R$
would end at the new departure of $R$, before $R$ arrives, hence before $R'$ began, and the wait before $R'$ begins
after $R'$ began. So as many planes are on the ground as threads wait forward. $Y'$ with the new threads is a thread
system of simple threads, of makespan at most $M$, with landings among the old ones.

*Step 3: iterate.* If no new thread waits forward, the plan is that of the thread configuration whose routes are
those of the new flights of the threads (a run $C_G \to z \to C_I$ giving two flights, which follow one another in
a block), with the blocks given by the planes and the departures as timetable: $\mathrm{dep}^k_{i+1} \le
\mathrm{dep}^k_i + \ell^k_i$ says that the thread does not wait forward. Otherwise two consecutive new flights of a
thread are in one run, the total number of runs has decreased, and Steps 1 and 2 are applied again; the cities of
each thread are among its old ones, so they stay distinct. This stops. $\square$

*Rests on:* the flow model, Lemma 1.2, Lemma 3.1. *New:* Steps 1 and 2 for several threads: runs that share arcs,
and the count of the planes on the ground under the threads that wait forward. The rest is the proof of Theorem 7.7
of the guarantees paper, which is the case $r = 1$. Like it, this proof is on paper only.

**Corollary 3.3 (the front).** Under (AΔ), for $t = p + r$, $F(M)$ is the least cost of a thread configuration with
$r$ routes and $p$ planes of makespan at most $M$. The front is the Pareto set of a finite list of configurations
with closed-form makespans: there are $\rho_n = \sum_{k=1}^{n} n!/(n - k)!$ return routes, at most $\binom{\rho_n + r -
1}{r}$ lists of routes, each with at most $r(n + 1)$ flights, finitely many partitions of these into ordered blocks,
and at most $n$ cities for each connection and each plane without block.

*Proof.* Theorem 3.2(a) gives $F(M)$ at most that cost, and (b) at least. $\square$

**What is proved, and what is not.** For every $r$, under (AΔ), the front is that of the thread configurations.
The list is finite and long (§5). Theorem 3.2 does not bound the number of flights that a plane flies, nor say
which routes occur; it does not say that the $r$ routes are equal, or disjoint (they need not be, §4.5). Under (T)
alone part (b) is not proved, as for $r = 1$: a direct flight need not be a shortest route. With $r = 0$ the family
is the $p$ planes without block, and Theorem 3.1 of the guarantees paper is the statement; with $p = 1$ there is one
block, and Corollary 5.18 of the note gives the front without (AΔ).

## 4. What the data say

Computations on samples, with 2 to 4 cities; they check the statements and prove none. The families are those of
§9 of the guarantees paper under (AΔ) with a crossed pair: `line`, `l1`, `metric`, `tree`, `chord`, `map`, and
`l1_total`, `metric_total`, `chord_total` (every two cities crossed). The oracle is the flow model of `flowplan.py`
by CP-SAT. The commands are in §6. The data came first; §3 was written after §4.1 showed no miss.

### 4.1 The family against the flow model

*Least makespans, $r = 2$.* On 360 instances (40 of each family, 2 to 4 cities), $p = 1, \dots, 4$ and $t = p + 2$
($p = 1$ on two cities only): 1,223 cases. At each, the family has a configuration at the least makespan of the flow
model, found by search and simulated, and none one below (the search is exhaustive). The least makespan is the work
bound $W^+$ at 930 cases, the segment bound at 208, the return bound $B$ at 254, and above the three at 148: there
the bracket of the guarantees paper does not close, and the family gives the value.

*Least makespans, $r = 3$.* L3TBD

*Fronts with costs.* F2TBD F3TBD

*The search against enumeration.* For $r = 1$, on 12 instances with 2 or 3 cities, costs, $p = 1, 2, 3$, the front of
the family computed by enumerating every configuration (STBD configurations with a timetable) is the front of the run
configurations of `guarantee_checks.py`, which is other code. For $r = 2$ and 3 on two cities and $r = 2$ on three
(STBD cases), the search used above answers as the enumeration at every point of the front and next to it (STBD
queries).

**No miss was found**: no least makespan and no point of a front of the flow model without a thread configuration,
and no configuration better than the flow model.

### 4.2 The proof as an algorithm

The reduction of §3 is run on plans (`normalise` in the script): the empty flow $Y - C$ is cut into $r$ threads and
closed walks (Lemma 1.2(b)); the loops of each thread are removed one at a time, the other threads untouched (Lemma
3.1), and the packing condition is checked after each removal; the runs are given to planes and flown directly
(Steps 1 and 2 of Theorem 3.2), with the three time claims of Step 2 checked on every plane and the packing condition
on the new threads; this is repeated while a thread waits forward (Step 3). The configuration read at the end is
evaluated by the longest path, its landings are compared with the plan's, and its plan is simulated.

| Plans | Number | Result |
|---|---|---|
| least-cost plans at the points of the fronts of the flow model and plans drawn with random objectives (extra flights, loops, closed walks), $r = 2$, 270 instances | N2TBD | N2RTBD |
| the same, $r = 3$, 135 instances | N3TBD | N3RTBD |
| plans drawn far from a configuration, without solver: return walks that come back to cities, flights dealt at random to 1 to 4 planes and delayed at random, threads that wait forward; $r = 1, \dots, 4$ (12,084, 5,918, 2,494 and 894 plans), 300 instances | 21,390 | all reduced; 1,089 loops removed by waiting back and 136 by planes left on the ground; Step 3 needed at 295 |
| the scaled fractional optima of §4.3, $r$ up to 27 | 2,119 | all reduced; 197 closed walks dropped, 22 loops removed |

So candidates (i) and (iii) hold on every plan tried: every loop of a thread was removed with the other threads
fixed, and the landings of every configuration obtained were among the plan's. The plans of the flow model seldom
need Step 3 or the second case of Lemma 3.1 (a loop that advances in time); the drawn plans exercise both.

### 4.3 The scaling test

§15 of the general paper: a class of plans that needs more planes per passenger than all plans in the fractional
model, at some level, fails for real at larger $(t, p)$ (its Corollary 15.2); small cases with few passengers per
plane cannot show it. The thread configurations are not a class of rides, so the test is run on the plans: at every
level $M$ from $\Phi_0$ to $3\Phi_0$ of 240 instances (40 of each of `line`, `l1`, `metric`, `tree`, `chord`, `map`),
the fractional plan with the least number of planes per passenger $\rho_{\rm all}(M)$ is computed (GLOP), made exact
in rationals, and multiplied by its common denominator $L$: a plan with $t = L$ passengers and $p = L\,\rho_{\rm
all}(M)$ planes at level $M$ (Proposition 15.1 of the general paper). It is then reduced as in §4.2.

Of 4,290 levels, 2,132 have $\rho_{\rm all} = 1$, all below the return bound $B$, and 2,158 have $\rho_{\rm all} <
1$, all at $B$ or above (Theorem 7.2 of the guarantees paper). At 2,119 of these the scaled plan has $t \le 60$ (39
are left out), with $r = t - p$ from 1 to 27: $r \ge 2$ at 1,358, $r \ge 5$ at 425, $r \ge 10$ at 132. **Each is
reduced to a thread configuration with the same $p$, $t$ and level.** So at each of these levels the family reaches
the number of planes per passenger of all plans: the test finds no gap, hence no counterexample at larger $(t, p)$.
This is what Theorem 3.2 predicts, since it is stated for every $r$ and the family grows with $r$; the test would
have caught a family with a bounded number of threads, or a wrong reduction.

### 4.4 The three candidates for the proof step

* **(i) Each thread can be made simple with the other fixed: holds.** It is Lemma 3.1, by the surgery of Lemma 7.6
  of the guarantees paper; what has to be carried is the packing condition, not "each path is in $H(Y)$". On data:
  every loop of §4.2, no failure.
* **(ii) Two threads that meet can exchange their ends without anyone arriving later: true at a common node, false
  at a common city, not needed.** At a common node of $N_M$ the exchange changes the names of the threads and
  nothing else (F4). At a common city the two threads are there at different times in general, and the exchanged
  system need not have a timetable: Example 4.3. On the configurations obtained in §4.2, with the planes kept: X2TBD.
  The proof of Theorem 3.2 never compares two threads; it only counts them on each arc.
* **(iii) The landings of the configuration are a sub-multiset of the plan's: holds.** It is part of Theorem
  3.2(b); on data, at every reduction of §4.2 and §4.3.

**Example 4.3 (no exchange at a common city).** $d = (4, 5)$, $\bar d = (4, 3)$, $d_c(1, 2) = 1$, $t = 4$, $p = 2$;
the least makespan is $24 = 3\Phi_0$. It is reached by the configuration with the routes $C_G \to 1 \to C_I$ and $C_G
\to 2 \to 1 \to C_I$: plane 1 flies $1 \to C_I$ for the second route at $[4, 8]$ and for the first at $[12, 16]$, with
passengers in between; plane 2 flies $2 \to 1$ at $[5, 6]$, $C_G \to 2$ at $[10, 13]$ and $C_G \to 1$ at $[16, 20]$.
The second thread is in city 1 from 4 to 6 and the first from 12 to 20. Exchanging their ends at city 1 asks the
flight $1 \to C_I$ at $[12, 16]$ to leave by 6, and the planes' routes do not allow it within 24.

### 4.5 The restricted families

At each least makespan of §4.1 the search was run again in five sub-families. Counts for $r = 2$, over the 1,080
cases with $p \ge 2$ and the 360 with $p = 4$:

| Sub-family | Reaches the least makespan, $p \ge 2$ | $p = 4$ | Smallest loss |
|---|---|---|---|
| the routes have no common city | 427 | 79 | Example 4.4 |
| the routes have no common flight | 449 | 97 | Example 4.4 |
| no plane flies flights of two routes | 734 | 360 | Example 4.5 |
| one flight per plane (the chain plans of Proposition 7.3 of the guarantees paper, for each route) | 297 | 297 | Example 4.6 |
| the routes are equal | 1,079 | 360 | Example 4.7 |

S3TBD

* **Example 4.4 (a common city, a common flight).** $d = (1, 3)$, $\bar d = (2, 1)$, $d_c = 3$, $t = 4$, $p = 2$: the
  least makespan is 9, with both routes $C_G \to 1 \to C_I$; each plane flies $1 \to C_I$, crosses through city 1 and
  flies $C_G \to 1$. With routes without common city, or without common flight, it is 10.
* **Example 4.5 (a plane on two threads).** $d = (1, 3)$, $\bar d = (3, 1)$, $d_c = 2$ (the durations of Example 5.10
  of the note), $t = 5$, $p = 3$: the least makespan is 10, with both routes $C_G \to 1 \to C_I$; one plane flies $1
  \to C_I$ twice, once for each route, and the two others fly $C_G \to 1$. If no plane flies flights of two routes
  it is 12.
* **Example 4.6 (several flights on a plane).** The same durations, $t = 6$, $p = 4$: the least makespan is 8, with
  both routes $C_G \to 2 \to 1 \to C_I$; two planes fly $1 \to C_I$ and then $C_G \to 2$, the two others fly $2 \to 1$.
  With one flight per plane it is 10.
* **Example 4.7 (two different routes).** $d = (2, 6, 5)$, $\bar d = (10, 5, 8)$, $d_c(1, 2) = 5$, $d_c(1, 3) =
  d_c(2, 3) = 3$, $t = 5$, $p = 3$: the least makespan is 28, with the routes $C_G \to 2 \to C_I$ and $C_G \to 3 \to 1
  \to C_I$. With two equal routes it is 29. With costs, Example 2.2 needs two different routes as well.

So "simple" cannot mean more than "each thread simple", and the family cannot be cut to copies of one route. Equal
routes reach the least makespan at all but one case here; this is a regularity of small cases with costs 0 and
nothing is claimed from it (the scaling trap of the general paper, and Example 4.7).

### 4.6 Under (T) alone

ATBD

## 5. What the solver would gain

* **The plans that E18 found missing.** E18 classifies the items that `zeno` does not certify on two families under
  (AΔ) (`ns-crossed`, random tables, and `asymmetric-between-hubs`, a map). At 344 of them, 5%, a plan is missing:
  the flow model has a plan that is faster than `zeno`'s fastest point or cheaper than its point. All have $t \ge p
  + 2$: 260 with $r = 2$, 55 with $r = 3$, 29 with $r = 4$, and every better plan flies between central cities.
  `zeno` builds the run configurations ($r = 1$, `src/zeno/run_configs.cpp`) and, for $r \ge 2$, only plans without
  central flight. By Theorem 3.2 each better plan of E18 is weakly dominated by a thread configuration with $r$
  routes, so a solver that builds them has these plans. This is a consequence of the theorem, which is on paper;
  E18's own instances were not run here (they are drawn through the solver, which this work does not build). The
  same situation on the samples of §4.1: G2TBD
* **No bound is gained.** A configuration is a plan. The other 95% of the uncertified items lack a bound; thread
  configurations do nothing for them.
* **The list is long.** For $r = 1$ the solver enumerates routes and partitions of at most $n + 1$ flights. For $r
  = 2$ there are up to $2(n + 1)$ flights and pairs of routes: with four cities, 64 routes, 2,080 pairs and up to 10
  flights. The script does not enumerate: `find_config` inserts the flights one by one into the blocks and prunes
  with the level (the timetable of the blocks built so far, a relaxation that only tightens under (AΔ)) and with the
  cost. Only the flights with $\omega \le M$ (Theorem 7.2 of the guarantees paper) can occur. In Python it finds a
  configuration at the least makespan in under 0.1 s on almost every case with 4 cities; on 27 cases with 5 cities
  ($r = 2$, $p = 3, 4$ and $r = 3$, $p = 3$) it took under 0.1 s at 24 and 3 s, 3 s and 34 s at the others. Proving
  that no configuration exists at a level is what costs.
* **What cannot be assumed** to shorten the list: §4.5. **What the samples suggest**, without proof: the routes
  are short (at the least makespans of §4.1 the configuration found has routes of 2 flights at 1,125 cases of 1,223,
  3 at 90, 4 at 7, 5 at 1) and a plane flies at most 4 flights of the routes.

## 6. Numerical checks

`doc/theory/checks/thread_checks.py` (usage in its docstring; from `doc/theory/checks`; `ortools` for every mode but
`selftest` and `stress`). The oracle is the flow model of `flowplan.py` by CP-SAT with one worker; every plan it
returns is decomposed and simulated by `flowplan.simulate`. The families and their draws are those of
`guarantee_checks.py`. Every configuration that a mode keeps is evaluated (`evaluate`, a longest path), its plan is
built from the timetable and Lemma 1.2(a), and simulated by `flowplan.simulate`, which shares no code with the
script. These are computations on samples: they check the statements and prove none.

CTBD

## 7. Review and open points

RTBD
