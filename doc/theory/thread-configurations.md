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
   The proof was written after the first data and is run on plans, step by step, as an algorithm (§4.2);
5. shows by the smallest examples met that none of the natural restrictions of the family holds (§4.5): threads
   without common city, without common flight, on different planes, with one flight per plane, or all equal.

**The proof of §3 is the first, exploratory proof, and it is not machine-checked.** It is written on the flow
model of the general paper and §7 of the guarantees paper, which are not machine-checked either. The statements
of Theorem 3.2 and Corollary 3.3 are machine-checked, by another proof: Theorem 5.24 and Corollary 5.25 of the
note, proved on the legs of a plan in `lean/ZenoFront/Threads/`. **The proof to read and to cite is the one of the
note** (its steps A1 to A3 and B0 to B7, each with its Lean declarations; `doc/theory/thread-proof-for-paper.md`
has it at two shorter lengths). The end of §3 says how the two proofs correspond and what the flow proof assumes
that the proof on legs does not. The computations of §4 and §6 check the statements on samples with at most four
cities (five in one example); they are not proofs, and no statement of §3 rests on one. "The note" is
`doc/theory/exact-front.md`.

## 0. Summary

*The word.* A *thread* is not a thread of execution: it is an alternating path of empty seats, that is,
a path of the residual graph of the passengers' flow (§1); the flights it rides are deadhead legs that
form a return route from $C_G$ to $C_I$.

Throughout $1 \le p$, $r = t - p \ge 1$, every flight between two different locations lasts at least 1, and flights
$x \to x$ are ignored. Definition 1.1 of the note allows flights of duration 0: **instances with a zero duration are
not covered** by any statement here, and not tested (the time-expanded network is then not a model of the plans: it
has cycles).

| Result | Hypotheses | Status |
|---|---|---|
| Lemma 1.2: a plane flow $Y$ has a plan with $p + r$ passengers iff it has a thread system of size $r$ | flights at least 1 | proved (Lemma 7.1 of the guarantees paper, restated) |
| Definition 2.1: thread configurations; the makespan is a longest path | — | definition |
| Lemma 3.1: a plan with $t = p + r$ gives one, with landings among its own, whose $r$ threads each visit every location once | flights at least 1 | proved on paper; the reduction ran on 31,234 plans (§4.2, §4.3) |
| Theorem 3.2: (a) a thread configuration with a timetable is flown by a plan; (b) every plan with $t = p + r$ is weakly dominated by one, with landings among the plan's | flights at least 1, $c \ge 0$; (b): (AΔ) | proved on paper; checked on 1,674 least makespans and 683 fronts, 1,593 points (§4.1), and the reduction on 31,234 plans (§4.2, §4.3); the statement is machine-checked, by the proof on legs (§3.1) |
| Corollary 3.3: the front for $t = p + r$ is the Pareto set of a finite list of configurations | (AΔ), flights at least 1, $c \ge 0$ | proved on paper; the statement is machine-checked, by the proof on legs (§3.1); the count is machine-checked in an explicit form (Theorem 5.44 of the note) |
| Candidate (ii), exchange of ends at a common city, the planes kept | — | false (Example 4.3); not needed |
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
The costs $c_x$ are nonnegative, and the hub flights are symmetric as in the note: $C_I \to x$ and $x \to C_I$ last
$d_x$, $x \to C_G$ and $C_G \to x$ last $\bar d_x$. The central table need not be symmetric in §3 (the script and the
samples of §4 have symmetric tables only).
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
one, and $C_I \to z \to C_G$ through the connection's city $z$ if it goes from $C_I$ to $C_G$. A list in which a
plane would need a flight between two cities that does not exist is not a configuration (under (AΔ) every flight
exists). A plane without block flies $C_I \to x \to C_G$. Let $h(a, b)$ be the duration of "to" from $a$ to $b$: 0 if
$a = b$, $w_z$ at a connection through $z$, the duration of the direct flight otherwise. A *timetable* gives every
flight $e^k_i$ a departure $\mathrm{dep}^k_i$ such that, for every block $(f_1, \dots, f_j)$, with $o(f)$ and $v(f)$
the origin and the destination of $f$,
$$\mathrm{dep}(f_1) \ge h(C_I, o(f_1)),\qquad \mathrm{dep}(f_{i+1}) \ge \mathrm{dep}(f_i) + \ell(f_i) + h(v(f_i),
o(f_{i+1}))$$
(the plane flies each "to" as soon as it can and waits at the origin of its next flight), and, for every route,
$$\mathrm{dep}^k_{i+1} \;\le\; \mathrm{dep}^k_i + \ell^k_i \qquad (1 \le k \le r,\ 1 \le i < m_k).$$
The plane of the block arrives in $C_G$ at $\mathrm{dep}(f_j) + \ell(f_j) + h(v(f_j), C_G)$, and a plane without
block at $w_x$.
The *makespan* of the configuration is the least latest arrival over its timetables ($\infty$ if it has none), and
its *cost* that of the landings of its planes.

For $r = 1$ this is Definition 7.5 of the guarantees paper. No direct flight is needed between the two hubs only:
a flight never ends in $C_G$ and never starts in $C_I$, so a plane goes from $C_I$ to $C_G$ at a connection, at the
start of its block or after a flight into $C_I$.

**The makespan is a longest path.** The timetables are the solutions of a system of difference constraints on the
departures. The *precedence graph* has a source $s$, a sink $s'$, the flights as
nodes, and the arcs

* $e^k_{i+1} \to e^k_i$ of weight $-\ell^k_i$ (the thread: $\mathrm{dep}^k_i \ge \mathrm{dep}^k_{i+1} - \ell^k_i$);
* for a block $(f_1, \dots, f_j)$: $s \to f_1$ of weight $h(C_I, \text{origin of } f_1)$; $f_i \to f_{i+1}$ of weight
  $\ell(f_i) + h(\text{destination of } f_i, \text{origin of } f_{i+1})$; $f_j \to s'$ of weight $\ell(f_j) +
  h(\text{destination of } f_j, C_G)$.

The configuration has a timetable iff this graph has no cycle of positive weight; then the largest weights of the
paths from $s$ to the flights are a timetable (the earliest one), and the makespan is the larger of the largest
weight of a path from $s$ to $s'$ and of the $w_x$ of the planes without block: a maximum of finitely many sums of
durations. A cycle has arcs of threads and arcs of blocks; it is positive when the planes of the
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
  their ends there; the empty flow $\sum_k \chi_{P_k}$, hence the plan, does not change (the two new threads are
  walks, which may repeat a node: up to closed walks). So a plan may be the plan of several configurations, which
  differ by the routes to which the flights are given.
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

**Theorem 3.2 (thread configurations give the front for $t = p + r$).** Let $t = p + r$, $r \ge 1$, $c \ge 0$, and let
every flight between two different locations last at least 1.

* (a) A thread configuration with a timetable is flown by a feasible plan with its landings, hence its cost, and
  the latest arrival of the timetable as makespan.
* (b) Assume (AΔ) (and, as above, every flight at least 1). Every feasible plan of makespan at most $M$ is weakly dominated by the plan of a thread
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
flown as $C_G \to z \to C_I$ through a city $z$ of the run, arriving when the run did and leaving $C_G$ at that
arrival minus $w_z$: the plane does not wait in $z$; it waits in $C_G$, where it is by the time the run began, and
the thread waits back there that much longer. A plane without run flies
$C_I \to z \to C_G$ through a city $z$ of a segment of its old route that joins $C_I$ to $C_G$. *Times.* Under (AΔ)
a direct flight is a shortest route, and a route from one hub to the other through $z$ lasts at least the two
flights through $z$, which last $w_z$ (the hub flights are symmetric). So,
along its new route, the plane reaches the origin of each of its runs no later than on its old route, hence by the
time the run began; its new flight leaves no earlier than the run began, as the run lasted at least as long; and it
reaches $C_G$ by $M$. *Landings.* The landings of the new route are landings of different legs of the old one: the
leg by which the old route reached the origin of a run, the last leg of the run that lands in its end, a leg that
lands in $z$. *Threads.* Let $Y'$ be the new plane flow. For each thread follow the new flights of its runs in
order; from $(v_i, \mathrm{arr}_i)$ wait back to the departure of the new flight of $R_{i+1}$ if it is no later than
$\mathrm{arr}_i$, and forward to it otherwise. Each is a path whose nodes at each location are consecutive.
*Packing.* A flight arc is used once by each new flight on it, and as many planes fly it. A new thread waits forward
only between the new flights of two consecutive runs: inside a run $C_G \to z \to C_I$ the plane does not wait. It
waits forward at
$u_{i+1}$ from $\mathrm{arr}_i$ to the new departure of $R_{i+1}$, and the plane of $R_{i+1}$ is on the ground there
from $\mathrm{dep}_{i+1} < \mathrm{arr}_i$ to that departure. If two threads wait forward on one waiting arc, their
two runs are on two planes: were they on one plane, which flies the run $R$ before the run $R'$, the wait before $R$
would end at the new departure of $R$, before $R$ arrives, hence before $R'$ began, and the wait before $R'$ begins
after $R'$ began. So as many planes are on the ground as threads wait forward. $Y'$ with the new threads is a thread
system of simple threads, of makespan at most $M$, with landings among the old ones.

*Step 3: iterate.* If no new thread waits forward, the plan is that of the thread configuration whose routes are
those of the new flights of the threads (a run $C_G \to z \to C_I$ giving two flights, which follow one another in
a block), with the blocks given by the planes and the departures as timetable: $\mathrm{dep}^k_{i+1} \le
\mathrm{dep}^k_i + \ell^k_i$ says that the thread does not wait forward. Otherwise some thread waits forward between
the new flights of two of its consecutive old runs, which are then in one run of the new thread; no old run gives
more than one new run (a run $C_G \to z \to C_I$ gives one, as its two flights follow one another without wait). So
the total number of runs has decreased, and Steps 1 and 2 are applied again; the cities of each thread are among
its old ones, so they stay distinct. The number of runs is at least $r$, so this stops. $\square$

*Rests on:* the flow model, Lemma 1.2, Lemma 3.1. *New:* Steps 1 and 2 for several threads: runs that share arcs,
and the count of the planes on the ground under the threads that wait forward. The rest is the proof of Theorem 7.7
of the guarantees paper, which is the case $r = 1$. Like it, this proof is on paper only.

**Corollary 3.3 (the front).** Assume (AΔ), every flight between two different locations at least 1, and $c \ge 0$.
For $t = p + r$, $F(M)$ is the least cost of a thread configuration with $r$ routes and $p$ planes of makespan at
most $M$. The front is the Pareto set of a finite list of configurations; the makespan of each is the least latest
arrival over its timetables, which is a longest path of its precedence graph, a maximum of finitely many sums of
durations, when it has a timetable, and $\infty$ otherwise (whether it has one depends on the durations: the graph
must have no cycle of positive weight). There are $\rho_n = \sum_{k=1}^{n} n!/(n - k)!$ return routes, at most $\binom{\rho_n + r -
1}{r}$ lists of routes, each with at most $r(n + 1)$ flights, finitely many partitions of these into ordered blocks,
and at most $n$ cities for each connection and each plane without block. Explicitly, for $p \ge 1$: $F$ flights
have $F!$ orders, an order is cut into $p$ consecutive blocks in $\binom{F + p - 1}{p - 1}$ ways, and every
partition into at most $p$ ordered blocks is such a cut; so, with $F = r(n + 1)$, the family has at most
$$\rho_n^{\,r}\; F!\,\binom{F + p - 1}{p - 1}\, n^{F + p}$$
configurations.

*Proof.* Theorem 3.2(a) gives $F(M)$ at most that cost, and (b) at least. $\square$

*The count, machine-checked (added 2026-12-06).* The counts above were right and left the partitions into
blocks uncounted; the explicit bound is added. It is Theorem 5.44 of the note, in Lean
(`ThreadConfig.length_enum_le`, `Threads/Count.lean`), for the list $\mathcal L$ of Theorem 5.28 of the note:
$\rho_n$ is proved to be the number of routes (`ThreadConfig.length_routeLists`), $\binom{L + p - 1}{p - 1}$ the
number of cuts (`length_splits`), and the length of $\mathcal L$ is proved equal to $\sum_R F(R)!\,\binom{F(R) +
p - 1}{p - 1}\,n^{F(R) + p}$, the sum being over the $\rho_n^r$ lists $R$ of $r$ routes and $F(R)$ their number
of flights (`ThreadConfig.length_enum`). The list $\mathcal L$ is longer than the family of Definition 2.1: it
takes the lists of routes in every order ($\rho_n^r$ of them, not $\binom{\rho_n + r - 1}{r}$), the blocks in
the order of the planes, and a city for every way of a plane, connection or not. So the bound holds for the
family too, and it is loose for it. Sizes: for two cities $\mathcal L$ has 224 configurations for $(p, r) = (1,
1)$, 1,728 for $(2, 1)$ and 433,152 for $(1, 2)$ (decided by the kernel); for four cities, 12,405,248 for $(1,
1)$ and about $9.2 \times 10^{15}$ for $(1, 2)$ (evaluations of the proved formula). The table for $n \le 4$,
$p \le 3$, $r \le 3$ is after Example 5.46 of the note.

**What is proved, and what is not.** For every $r$, under (AΔ), the front is that of the thread configurations.
The list is finite and long (§5). Theorem 3.2 does not bound the number of flights that a plane flies, nor say
which routes occur; it does not say that the $r$ routes are equal, or disjoint (they need not be, §4.5). Under (T)
alone part (b) is not proved, as for $r = 1$: a direct flight need not be a shortest route. With $r = 0$ the family
is the $p$ planes without block, and Theorem 3.1 of the guarantees paper is the statement; with $p = 1$ there is one
block, and Corollary 5.18 of the note gives the front without (AΔ).

### 3.1 The flow proof and the proof on legs

The proof above was the first one. The proof that is machine-checked is the proof of Theorem 5.24 of the note,
on legs: steps A1 to A3 for (a) and B0 to B7 for (b). It proves Theorem 3.2 and Corollary 3.3 as stated on the
plans of Definition 1.2 of the note, for every $p \ge 0$ and $r \ge 0$. It does not prove Lemma 1.2 and Lemma 3.1
as they are written, which are statements about flows; it proves their counterparts on legs. The two proofs have
the same plan, and correspond as follows.

**Objects.**

| Flow proof (this paper) | Proof on legs (the note) |
|---|---|
| a plan is a pair $(Y, C)$ of integral flows on $N_M$ | a plan is the lists of legs of Definition 1.2; each leg keeps its plane and its position, and "the next leg of the plane" is a partial injection (B1) |
| a node $(a, \tau)$ at which a thread turns | a *stop*: a leg $x$ that has a next leg $o$; the plane is in $\mathrm{dst}(x)$ from $\mathrm{arr}(x)$ to $\mathrm{dep}(o)$ |
| a thread: a path of $H(Y)$ from $(C_G, M)$ to $(C_I, 0)$ without repeated node | a thread: a list of stops without repetition, the first arriving in $C_G$, the next leg of the last leaving $C_I$ |
| a flight arc used forward, with the forward waiting arcs before it | a *flight step* from $x$ to $o$: the thread flies the leg $o$, after the wait of the plane from $\mathrm{arr}(x)$ to $\mathrm{dep}(o)$ |
| a sequence of reversed waiting arcs | a *wait back* from $x$ to a stop $y$ with $\mathrm{dst}(y) = \mathrm{src}(o)$ and $\mathrm{arr}(y) \le \mathrm{dep}(o)$ |
| the packing condition: an arc is used forward by at most $Y(a)$ threads | no stop occurs twice in the $r$ lists. This is stronger (two planes on one arc are two legs), it is what a plan gives, and a list that loses elements keeps it |
| a *simple* thread: its nodes at each location are consecutive | two stops of a thread that arrive at one location are consecutive and joined by a wait back (B5) |
| a *run*: a maximal sub-path of flight arcs and forward waits | consecutive flight steps: consecutive legs of one plane |

**Steps.**

| Flow proof | Proof on legs | Difference |
|---|---|---|
| Lemma 1.2(b): $Y - C$ is $r$ paths and closed walks (Lemma 7.1 of the guarantees paper) | B2: the tracks of a partial injection $\psi$ on the legs, from the last leg of every passenger's chain; a count of the tracks that end at the last leg of a plane | no flow is decomposed; the closed walks are the parts of $\psi$ on no chosen track, and are never formed |
| Lemma 1.2(a): $C = Y - \sum_k \chi_{P_k}$ is a passenger flow | not proved for a general thread system. Only the systems of configurations need passengers: A2, A3, a partial injection on the ways of the planes | — |
| Lemma 3.1, case $\tau_2 \le \tau_1$: replace the part $Q$ of the thread by reversed waiting arcs | B3 (i), *shortcut back*: delete the stops between $x$ and $y$ | the condition is on the plane of $x$: $y$ arrives where its next leg leaves, no later |
| Lemma 3.1, case $\tau_2 > \tau_1$: $Y'' = Y' - \chi_Q + \chi_W$, and the six arc cases of the packing condition | B3 (ii), *forward loop*: the steps from $x$ to $y$ are contracted one after the other; a contraction changes the next leg at two legs | the planes are re-routed explicitly; the packing condition needs no case |
| Lemma 3.1, the minimal pair (flight arcs of $Y'$, then of the threads) | B4: induction on (live legs, stops, $\sum (M - \mathrm{dep})$) | the third number is for the delay, which Lemma 3.1 does not have |
| Theorem 3.2(b), the properties of the runs | B5: the flown legs of a normal system | same statement, on legs |
| Step 1: each run on one plane, by a decomposition of a flow with contracted runs | nothing: consecutive flight steps are consecutive legs of one plane by definition | — |
| Step 2: every run is replaced by one direct flight, and every plane gets a new route; (AΔ) for the runs and for the ways | no run is replaced. B6, B7: (AΔ) for the ways of the planes between two flown legs only | the routes of the configuration obtained may have more flights than those of the flow proof; both are thread configurations |
| Step 3: if a new thread waits forward between two flights, two runs have merged; iterate Steps 1 and 2 | B3 (iii), *delay*: if a plane waits between two legs that a thread flies, the first is flown later; (N3) is "no thread waits forward", the inequality of the routes | one induction (B4) instead of an iteration around Steps 1 and 2 |
| Theorem 3.2(a): the paths $P_k$ of a configuration and Lemma 1.2(a) | A1 to A3 | — |

**What the flow proof assumes and the proof on legs does not.**

1. *The plan–flow correspondence*: that the feasible plans of makespan at most $M$ are the pairs $(Y, C)$ of
   integral flows on $N_M$ with $C \le Y$ on the flight arcs, with the same landings and makespan. Both
   directions are used (a plan gives flows in Lemma 1.2(b), flows give a plan in Lemma 1.2(a) and at the end of
   Theorem 3.2(b)), and each hides a decomposition of flows into routes of planes and of passengers. It is taken
   from the guarantees paper and is not machine-checked; §7 names it as the first place where an error could
   hide. The proof on legs starts from Definition 1.2 of the note and ends on it.
2. *Lemma 7.1 of the guarantees paper*, the decomposition of $Y - C$ into paths and closed walks.
3. *No flight from a city to itself*: the flow proof ignores them, since $N_M$ must have no cycle. The proof on
   legs allows them, with any duration, and deletes such legs first (B0).
4. *$p \ge 1$ and $r \ge 1$.* The proof on legs has $p, r \ge 0$.

Both proofs assume (AΔ) for (b), flights of at least 1 between different locations, and nonnegative costs. What
the proof on legs does not give: Lemma 1.2(a) for a general thread system, the longest-path formula of §2 for
the makespan, and the counts of Corollary 3.3. (The last two are machine-checked separately: Theorems 5.27 and
5.44 of the note.)

## 4. What the data say

Computations on samples, with 2 to 4 cities; they check the statements and prove none. The families are those of
§9 of the guarantees paper under (AΔ) with a crossed pair: `line`, `l1`, `metric`, `tree`, `chord`, `map`, and
`l1_total`, `metric_total`, `chord_total` (every two cities crossed). The oracle is the flow model of `flowplan.py`
by CP-SAT. The commands are in §6. §3 was written after the first runs of §4.1 showed no miss.

### 4.1 The family against the flow model

*Least makespans, $r = 2$.* On 360 instances (40 of each family, 2 to 4 cities), $p = 1, \dots, 4$ and $t = p + 2$
($p = 1$ on two cities only): 1,223 cases. At each, the family has a configuration at the least makespan of the flow
model, found by search and simulated, and none one below: the search goes through every list of routes and every
partition into blocks, and prunes only with bounds that hold for every completion (§6; its test against enumeration
is below, and the reviewer's against a search of its own in §7). The least makespan is the work
bound $W^+$ at 930 cases, the segment bound at 208, the return bound $B$ at 254, and above the three at 148: there
the bracket of the guarantees paper does not close, and the family gives the value.

*Least makespans, $r = 3$.* On 180 instances (20 of each family, 2 or 3 cities), $p = 1, 2, 3$ and $t = p + 3$ ($p
= 1$ on two cities only): 451 cases, and 6 left out (a solve of the flow model not finished in 150 s). At each, a
configuration at the least makespan and none one below. The least makespan is above the three bounds at 42.

*Fronts with costs.* For $r = 2$: 270 instances (30 of each family, 2 to 4 cities), costs 0 to 9, $p = 1, 2, 3$ ($p
= 1$ on two cities with $\Phi_0 \le 8$ only): 595 fronts (1 left out), 1,381 points. At each point the search finds a
thread configuration within its level and its cost, and its simulated plan has that cost. 29 of these fronts differ
from the front without central flight, at 35 points. For $r = 3$: 40 instances (8 of each of `line`, `l1`, `metric`,
`chord`, `map`, 2 or 3 cities), 88 fronts, 212 points, with the same result; 2 fronts differ from the front without
central flight.

*The search against enumeration.* For $r = 1$, on 12 instances with 2 or 3 cities, costs, $p = 1, 2, 3$, the front of
the family computed by enumerating every configuration (16,638 with a timetable, the connections and the planes
without block on the Pareto-minimal cities) is the front of the run configurations of `guarantee_checks.py`, which
is other code. The search used above answers as the enumeration at every point of the front and next to it (189
queries on 40 cases): for $r = 2$ on two cities with $p = 1, 2, 3$, and, with $p = 1$ only (one block, so the
pruning of the partitions is not exercised) and on 2 instances each, for $r = 3$ on two cities and $r = 2$ on three.
The enumeration and the search share the evaluation of a configuration; §7 reports the comparison with a search and
an evaluator written by the reviewer.

**No miss was found**: no least makespan and no point of a front of the flow model without a thread configuration,
and no configuration better than the flow model.

### 4.2 The proof as an algorithm

The reduction of §3 is run on plans (`normalise` in the script): the empty flow $Y - C$ is cut into $r$ threads and
closed walks (Lemma 1.2(b)); the loops of each thread are removed one at a time, the other threads untouched (Lemma
3.1), and the packing condition is checked after each removal; the runs are given to planes and flown directly
(Steps 1 and 2 of Theorem 3.2), with the three time claims of Step 2 checked on every plane and the packing condition
on the new threads; this is repeated while a thread waits forward (Step 3). The configuration read at the end is
evaluated by the longest path, its landings are compared with the plan's, and its plan is simulated. The landings
and $Y' \le Y$ are checked at the end, as counts per city, not after each step.

| Plans | Number | Result |
|---|---|---|
| least-cost plans at the points of the fronts of the flow model (2,192) and plans drawn with random objectives (4,106: extra flights, loops, closed walks), $r = 2$, 270 instances | 6,298 | all reduced; 541 loops removed by waiting back, 23 by planes left on the ground |
| the same, $r = 3$, 75 instances (15 of each of `line`, `l1`, `metric`, `chord`, `map`); one (instance, $p$) left out | 1,427 | all reduced; 202 and 5 loops removed |
| plans drawn far from a configuration, without solver: return walks that come back to cities, flights dealt at random to 1 to 4 planes and delayed at random, threads that wait forward; $r = 1, \dots, 4$ (12,084, 5,918, 2,494 and 894 plans), 300 instances | 21,390 | all reduced; 1,089 loops removed by waiting back and 136 by planes left on the ground; Step 3 needed at 295 |
| the scaled fractional optima of §4.3, $r$ up to 27 | 2,119 | all reduced; 22 loops removed |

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
are left out), with $r = t - p$ from 1 to 27: $r \ge 2$ at 1,358, $r \ge 5$ at 425, $r \ge 10$ at 132. The exact value $\rho$ of each scaled plan is
within $10^{-6}$ of the solver's, and at all 2,158 levels the dual prices of the linear program, rounded to
rationals, prove in exact arithmetic that no fractional plan has fewer planes per passenger. **Each scaled plan is
reduced to a thread configuration with the same $p$, $t$ and level.** So at each of these levels the family reaches
the number of planes per passenger of all plans: the test finds no gap.
This is what Theorem 3.2 predicts, since it is stated for every $r$ and the family grows with $r$; the test would
have caught a family with a bounded number of threads, or a wrong reduction.

### 4.4 The three candidates for the proof step

* **(i) Each thread can be made simple with the other fixed: holds.** It is Lemma 3.1, by the surgery of Lemma 7.6
  of the guarantees paper; what has to be carried is the packing condition, not "each path is in $H(Y)$". On data:
  every loop of §4.2, no failure.
* **(ii) Two threads that meet can exchange their ends without anyone arriving later: true at a common node, false
  at a common city, not needed.** At a common node of $N_M$ the exchange changes the names of the threads and
  nothing else, up to closed walks (F4). At a common city the two threads are there at different times in general, and the exchanged
  system need not have a timetable: Example 4.3. On the configurations obtained in §4.2, with the planes kept, the exchanged system keeps a timetable within the
  level at 6,773 of 6,979 exchanges for $r = 2$, 3,266 of 3,974 for $r = 3$, 8,097 of 9,075 on the drawn plans and
  29,701 of 33,120 on the scaled plans.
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
| one flight per plane (the chain plans of Proposition 7.3 of the guarantees paper, for each route); it needs at least 4 planes, so only $p = 4$ counts | — | 297 | Example 4.6 |
| the routes are equal | 1,079 | 360 | Example 4.7 |

For $r = 3$, over the 360 cases with $p = 2, 3$: no common city 56, no common flight 56, no plane on two routes 180,
equal routes 353 (one flight per plane needs 6 planes). At the points of the fronts with costs, on at most three
cities and $p \ge 2$: for $r = 2$ (906 points) 259, 259, 422 and 808; for $r = 3$ (204 points) 15, 15, 76 and 167.
With costs the routes differ more often: one thread through the cheap city and one through the fast one.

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
routes reach the least makespan at all but one case for $r = 2$ and all but 7 for $r = 3$; this is a regularity of small cases with costs 0 and
nothing is claimed from it (the scaling trap of the general paper, and Example 4.7).

### 4.6 Under (T) alone

Theorem 3.2(b) is not claimed without (AΔ). On 30 tables of the family `loose` ((T) only; 18 of them violate (AΔ)),
$r = 2$, $p = 1, 2, 3$: the reduction succeeded on each of the 257 least-cost plans of the fronts, and the search
found a configuration at each point. No failure was found, as for $r = 1$ (§11 of the guarantees paper); this is a
small sample and proves nothing.

## 5. What the solver would gain

* **The plans that E18 found missing.** E18 classifies the items that `zeno` does not certify on two families under
  (AΔ) (`ns-crossed`, random tables, and `asymmetric-between-hubs`, a map). At 344 of them, 5%, a plan is missing:
  the flow model has a plan that is faster than `zeno`'s fastest point or cheaper than its point. All have $t \ge p
  + 2$: 260 with $r = 2$, 55 with $r = 3$, 29 with $r = 4$, and every better plan flies between central cities.
  `zeno` builds the run configurations ($r = 1$, `src/zeno/run_configs.cpp`) and, for $r \ge 2$, only plans without
  central flight. By Theorem 3.2 each better plan of E18 is weakly dominated by a thread configuration with $r$
  routes, so a solver that builds them has these plans. This is a consequence of the theorem, which is on paper;
  E18's own instances were not run here (they are drawn through the solver, which this work does not build). The
  same situation on the samples of §4.1: 29 of the 595 fronts with $r = 2$ differ from the front without central
  flight, at 35 points, and each of these points is a thread configuration.
* **No bound is gained.** A configuration is a plan. The other 95% of the uncertified items lack a bound; thread
  configurations do nothing for them.
* **The list is long.** For $r = 1$ the solver enumerates routes and partitions of at most $n + 1$ flights. For $r
  = 2$ there are up to $2(n + 1)$ flights and pairs of routes: with four cities, 64 routes, 2,080 pairs and up to 10
  flights. The script does not enumerate: `find_config` inserts the flights one by one into the blocks and prunes
  with the level (the timetable of the blocks built so far, a relaxation that only tightens under (AΔ)) and with the
  cost. Only the flights with $\omega \le M$ (Theorem 7.2 of the guarantees paper) can occur. A timing made once, not a
  check of the script: in Python, on 27 cases with 5 cities ($r = 2$, $p = 3, 4$ and $r = 3$, $p = 3$), it found a
  configuration at the least makespan in under 0.1 s at 24, and in 3 s, 3 s and 34 s at the others. Proving
  that no configuration exists at a level is what costs.
* **What cannot be assumed** to shorten the list: §4.5. **What the samples suggest**, without proof: the routes
  are short (at the least makespans of §4.1 for $r = 2$ the longest route of the configuration found has 2 flights
  at 1,125 cases of 1,223, 3 at 90, 4 at 7, 5 at 1) and a plane flies at most 4 flights of the routes (6 for $r =
  3$).

## 6. Numerical checks

`doc/theory/checks/thread_checks.py` (usage in its docstring; from `doc/theory/checks`; `ortools` for every mode but
`selftest` and `stress`). The oracle is the flow model of `flowplan.py` by CP-SAT with one worker; every plan it
returns is decomposed and simulated by `flowplan.simulate`. The families and their draws are those of
`guarantee_checks.py`. Every configuration that a mode keeps is evaluated (`evaluate`, a longest path), its plan is
built from the timetable and Lemma 1.2(a), and simulated by `flowplan.simulate`, which shares no code with the
script. These are computations on samples: they check the statements and prove none.

| Run (`python3 thread_checks.py …`) | Cases | Result |
|---|---|---|
| `selftest 12 1` | 12 instances, $r = 1$; 40 (instance, $r$, $p$) for $r = 2, 3$ | the front by enumeration is that of `guarantee_checks.run_front` ($r = 1$); the search answers as the enumeration at 189 queries; 63 configurations simulated |
| `least F 40 21 2 3 2 4 5 1 4`, the nine families | 360 instances, $t = p + 2$, $p \le 4$: 1,223 cases | a configuration at the least makespan at each, none one below; least makespan $= W^+$ at 930, the segment bound at 208, $B$ at 254, above the three at 148; the sub-families of §4.5; 1,283 exchanges of ends on the configurations found, which keep a timetable (the search returns equal routes first) |
| `least F 20 22 3 3 2 3 5 1 3`, the nine families | 180 instances with 2 or 3 cities, $t = p + 3$, $p \le 3$: 451 cases, 6 left out | the same; above the three bounds at 42 |
| `fronts F 30 23 2 3 2 4 5 1 3`, the nine families | 270 instances with costs, $t = p + 2$, $p \le 3$: 595 fronts (1 left out), 1,381 points | a configuration within the level and the cost at each point; 29 fronts differ from the front without central flight; the sub-families on at most three cities |
| `fronts F 8 24 3 3 2 3 5 1 3`, F = `line`, `l1`, `metric`, `chord`, `map` | 40 instances, $t = p + 3$: 88 fronts, 212 points | the same; 2 fronts differ from the front without central flight |
| `normal F 30 25 2 3 2 4 5 1 4 2`, the nine families | 270 instances, $t = p + 2$: 6,298 plans, 4,106 of them drawn with random objectives | every plan reduced (§4.2) |
| `normal F 15 26 3 3 2 4 5 1 3 2`, F = `line`, `l1`, `metric`, `chord`, `map` | 75 instances, $t = p + 3$: 1,427 plans, 879 drawn | every plan reduced |
| `stress 300 28 3 200` | 60,000 draws, 21,390 plans, $r = 1$ to 4 | every plan reduced; 1,089 and 136 loops; Step 3 at 295 |
| `scale F 40 27 3 2 4 5 60`, F = `line`, `l1`, `metric`, `tree`, `chord`, `map` | 240 instances, 4,290 levels, 2,119 scaled plans, $r$ up to 27 | §4.3 |
| `ablate 30 29 3` | 30 tables with (T) only, 257 plans | §4.6 |
| `examples` | Examples 2.2, 4.3 to 4.7; Example 5.10 of the note with $(t, p) = (3, 1), (4, 2), (5, 3), (5, 2), (6, 3)$ | as stated; Example 2.2 against the flow model ($F(22) = 15$, $F(21) = 18$, 18 at 22 without central flight); for Example 5.10 the front of all plans is that of the family |

(The third argument after the family is $r$ and the next the number of processes, which does not change a result.
The counts that §4 quotes and a mode does not print, by $p$ and for $r = 3$, were read from the files of JSON lines
that the modes write.)

*What the checks rest on.* The search for the least makespan starts at the bounds $W^+$ and the segment bound of
the guarantees paper (Theorem 2.6), which are proved on paper and in part in Lean; nothing is looked for below them
in the modes `fronts` and `normal`. The oracle restricts the passengers to the flights that neither arrive in $C_I$
nor leave $C_G$, which loses no plan (the note), and reads the central table as symmetric. A solve of the flow
model that does not finish in 150 s leaves its case out; the count is given. The runs `least` with $r = 2$ and
most of the runs `normal` with $r = 2$ were made with a limit of 600 s, which none of their solves reached. The
plans drawn with random objectives are those CP-SAT holds after 0.3 s (1 s in the first of these runs), so their
number depends on the machine. In `find_config` the pruning uses, for the time, the blocks built so far with every
hop a shortest route and every connection at $\Phi_0$, and for the cost the landings of the flights of the routes
and those hops that no later insertion can remove; both are bounds for every completion, and the leaf is evaluated
exactly. `p = 1` is run on two cities only (with $\Phi_0 \le 8$ in `fronts` and `normal`): the one-plane front is
Corollary 5.18 of the note.

*Not checked by the script:* more than four cities, except Example 2.2 (five), and directed central tables (the
reviewer and the referee did both, §7);
zero durations; the family against the flow model for $r \ge 4$ (the reduction only: `stress` and `scale`); E18's
instances; Lemma 3.1 and the steps of Theorem 3.2 as statements about all plans (the reduction runs them on the
plans above).

## 7. Review and open points

**Independent adversarial review.** A reviewer who had not taken part in the work was given this paper and the
script (and the cited statements of the guarantees paper and of the general paper), asked to check every proof line
by line, to refute the statements with code of its own, and to check that the script tests what the paper says. It
was interrupted once and resumed. Its verdict: Lemma 1.2, Lemma 3.1, Theorem 3.2(a) and (b) and Corollary 3.3 are
correct, with three gaps of statement; no counterexample. It re-derived the six arc cases of the packing condition
in Lemma 3.1 and the well-foundedness of its order, the injection of the landings in Step 2, the count of the planes
under two threads that wait forward, and that no hop leaves $C_G$ or enters $C_I$; it found that the proofs use
neither the symmetry of $d_c$ nor $p \le t$.

With its own code (a flow model for directed tables without restriction on the passengers, an evaluator of
Definition 2.1 written from the text, a search that only appends flights to blocks): least makespans on 181 cases
($n = 2$, $r = 2, 3$, 160 of them on directed tables), a configuration at the least makespan and none below at
each; fronts with costs on 535 cases, 889 points, symmetric and directed, $n = 2$ ($r = 2, 3$) and $n = 3$ ($r =
2$), $p = 2, 3$, no miss and no configuration cheaper than the flow model; its evaluator against `evaluate` on
60,000 random configurations, no disagreement, and the 32,834 with a timetable are plans (Theorem 3.2(a)); its
search against `find_config` at 1,686 queries and 1,130 sub-family queries on 113 cases ($n \le 4$, $p \le 4$), no
disagreement; 47,403 random thread systems given to `normalise` (9,041 with a flight arc shared by two threads, 180
with a shared forward wait, 1,827 forward loops), all reduced; hand-made states, the two invalid ones rejected.
Examples 2.2 and 4.3 to 4.7 recomputed as written. One batch ($n = 3$, $r = 3$, its search against `find_config`)
did not finish and is not cross-checked.

Its findings, all taken into account:

1. *Overclaim.* "The search is exhaustive" rested on a self-test that compares the search with the enumeration for
   $r = 3$ and for three cities with one plane only, on two instances, and both share the evaluation. §4.1 now says
   so and points to the reviewer's independent comparison.
2. *Gap.* "Weakly dominated" from "landings a sub-multiset" needs $c \ge 0$: now in §1 and in Theorem 3.2.
3. *Gap.* Step 2 used the symmetry of the hub flights for a route through $z$ between the hubs: now in §1 and in
   the step.
4. *Gap.* Definition 2.1 did not say what a missing flight between two cities does: such a list is not a
   configuration.
5. *Wording.* The timetable of Definition 2.1 was not a formula: the inequalities are now in the definition.
6. *Overclaim.* §4.3 called the scaled plan the least number of planes per passenger on the word of a
   floating-point solver. The mode `scale` now compares the exact value with the solver's and proves it least from
   the duals in rationals (all 2,158 levels); "hence no counterexample at larger $(t, p)$" is removed. A check
   that could not fail was removed.
7. *Script.* The count printed as "closed walks dropped" counted closed parts cut from threads and plans with
   empty flow left over: renamed, and no longer quoted in §4.2.
8. *Script.* Counts quoted in §4 had no printed line: `least` now prints the cases above the three bounds, the
   column $p \ge r + 2$ and the lengths of the routes; §6 says which counts come from the files.
9. *Wording.* One flight per plane needs four planes for $r = 2$: the table of §4.5 gives $p = 4$ only.
10. *Script.* Example 2.2 was not compared with the flow model in `examples`: it is.
11. *Wording.* An exchange at a common node keeps the empty flow up to closed walks: (F4) and §4.4.
12. *Script.* `normalise` checks the landings and $Y' \le Y$ at the end, per city, not after each step: §4.2 says so.
13. *Script.* Three assertions of `evaluate` follow from the longest path and cannot fail (kept as guards); it
    does not check the number of planes, which the callers fix.
14. *Wording.* The enumeration puts connections and planes without block on the Pareto-minimal cities: said in
    §4.1.
15. *Script.* The oracle's restriction on the passengers' flights and the start of the search at proved bounds:
    §6.
16. *Wording.* The row of Lemma 1.2 in §0 (not a bijection), "alternately" in §2.

**Second review, a hostile referee.** A referee who had seen neither the first report nor the script's results
reviewed the paper at commit `0e84f50` with code of its own (a flow model for directed tables in which passengers
ride any flight, an integer program for the pairs of a plane flow and $r$ simple threads of flight arcs and waits
back, an evaluator of Definition 2.1 from the text; none of it uses the script or `flowplan.py`). It found **no
error in the statements and no counterexample**, re-derived Lemma 1.2, Lemma 3.1 and Theorem 3.2 by hand, and made
three findings, all taken into account:

1. *Gap in the proof.* Step 2 did not say when a plane leaves $C_G$ for a run $C_G \to z \to C_I$. If it left when
   the run began and waited in $z$, the thread would wait forward there with the number of runs unchanged, and Step
   3 would not stop as written. The sentence of the proof of Theorem 7.7 of the guarantees paper is restored (the
   plane leaves $C_G$ at the arrival minus $w_z$), Step 3 now says why the number of runs decreases, and that it is
   at least $r$. (The script's `normalise` already flew the run that way.)
2. *Hypothesis.* "Every flight at least 1" was only in the first line of §0. It is now in Theorem 3.2, Corollary
   3.3 and the table, and §0 says that zero durations, which the note allows, are neither covered nor tested.
3. *Wording.* "Closed-form makespans" in Corollary 3.3: the makespan is a maximum of sums only when the
   configuration has a timetable, which depends on the durations. Reworded.

*Its coverage* (CP-SAT, one worker; every instance under (AΔ)). The instances that refuted earlier conjectures (the
line of Proposition 1.1, Proposition 10.7, Examples 11.1, 14.5 and 15.8 and Proposition 15.3 of the general paper,
Example 4.4 of the guarantees paper) and Examples 4.4, 4.5, 4.7 here: 48 front points, $r = 1$ to 4. 99 instances
with 5 or 6 cities, $r = 2$ to 5, $p = 1$ to 5, directed and symmetric tables, ties, costs with zeros: 286 checks
pass. 48 instances with 3 or 4 cities: 289 pass. Scaling, on 37 instances, at integer $(t, p)$ up to $t = 24$ on
the multiples of the fractional optimum: 1,178 pass, $r$ up to 12. Lemma 3.1 arc by arc on 339 plans with extra
flights and loops. 30,805 random configurations with a timetable, up to 6 cities, are plans (Theorem 3.2(a)). No
miss anywhere. **Unfinished: 25 checks** (19 at 5 or 6 cities after one passed on a rerun, with $p \le 3$, $r = 4$
or 5; 6 in the scaling run, at $M = 3\Phi_0$ with $p/t = 1/2$) **and 11 flow solves** with one plane; they are
evidence neither way.

*Where it says an error could still hide.* (1) The flow model itself: every check, here and the referee's, takes
"plans are pairs of integral flows on $N_M$" as given, and it is not machine-checked; an exhaustive search over
plans on tiny instances with directed tables, $p \ge 2$, $r \ge 2$ would test it. (2) Large $r$ with few planes
at 5 cities and more, where its solves did not finish. (3) The iteration of Steps 1 to 3 on plans whose threads
wait forward several times on shared planes: the referee checked the conclusion, not the steps; the script and the
first reviewer run the steps, on at most 4 cities.

**From the Lean design** (PR #181, stacked on this paper; reported by its author, not checked here). Two remarks
on the proof: Step 2's replacement of a run by one direct flight is not needed for the statement to be formalised;
and the network of the Lean development has flights from a city to itself, which this paper ignores (§0), so a
formal statement has to delete them first or carry them.

**Open points.**

1. Theorem 3.2(b) under (T) alone (no failure on a small sample, §4.6). The statements of Theorem 3.2 and
   Corollary 3.3 are now in Lean (Theorem 5.24 and Corollary 5.25 of the note), by the proof on legs of §3.1;
   the flow proof of §3 is on paper and was reviewed once.
2. A shorter list. None of the five restrictions of §4.5 holds. Bounds on the number of flights of a route or of a
   block, as functions of $n$, $p$, $r$, are not known; the samples show short routes.
3. The family against the flow model for $r \ge 4$ and for more than four cities: only the reduction was run
   there. The reviewer's batch $n = 3$, $r = 3$ against the search is missing.
4. E18's instances were not run: that thread configurations supply its missing plans is Theorem 3.2, not a
   measurement.
5. A closed form for the least makespan when it is above $W^+$, the segment bound and $B$ (148 of 1,223 cases for
   $r = 2$): it is the least makespan of the family, and no formula simpler than the list is known.
