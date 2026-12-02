# Relay configurations on crossed instances: a normal form, the data, and the gap

*Working paper.* Gap (G2) of `doc/theory/flow-configurations.md` asks for a description of the front of
crossed instances under the triangle inequality (AΔ) at the level of configurations. There central flights
change the front (Example 5.10 of the note), and segments with one central flight are not enough (Example
6.7 of the flow paper). This paper

1. proves a **relay normal form** (Theorem 2.3): under (AΔ) every plan gives, landing by landing and no
   later, a leg system in which every stop of a segment with several landings either drops a passenger or
   picks one up, the two alternating along the segment, and in which no passenger lands twice in a city;
2. defines **relay configurations** and their **templates**, the earliest-start schedules, whose makespan is
   the heaviest path of the hand-over precedence graph; Lemma 5.5 of the note is the case without relays
   (§4);
3. reports a **computational study** on 2,798 crossed instances under (AΔ) with two to five cities
   (11,686 front points, 598 of them out of reach of plans without central flights). Among the
   segment classes tested, the smallest that reproduces every front is **R**: besides the four visits,
   relays with one central flight between any two cities, and *shuttles* that alternate between two crossed
   cities, any number of times; passengers on a central flight only from a city to a later one in the
   crossed order; every plane in template order (§5). Dropping any kind of relay of R loses front points:
   relays with several central flights (Example 5.1), relays that start and end at one hub (Example 5.2),
   relays with one central flight between cities that are not crossed (Example 5.3); and on a family
   checked up to $p = 9$ some segment needs at least $2k - 1$ central flights with $k + 1$ planes (a shuttle
   in the plans found; Example 5.4);
4. states the resulting **conjecture** (Conjecture 6.1) and says where the proof of the aligned theorem
   breaks and what a proof would need (§6).

**The domination statement is not proved**: the conjecture rests on computations. Nothing here is
machine-checked. Definitions, lemmas and numbers of `doc/theory/exact-front.md` (revision 3) are cited as
"the note", those of `doc/theory/aligned-conjecture.md` as "the aligned paper" and those of
`doc/theory/flow-configurations.md` as "the flow paper".

## 0. Statement and summary

The model is that of the note: instances (Definition 1.1, a complete directed central table with its
diagonal), plans, feasibility, cost and makespan (Definition 1.2), the assumption (AΔ) (Definition 1.4),
scheduled configurations and the template value $M_{\rm tmpl}$ (Definition 5.2), templates (Lemma 5.5).
Locations are $C_I$, the central cities $1, \dots, n$ and $C_G$; $\mathrm{dur}(a, b)$ is the duration of the
flight from $a$ to $b$. Leg systems, stops, hand-offs and normality are those of the aligned paper
(Definitions 1.1 and 1.3, Lemma 1.4).

**Definition 0.1 (crossed order).** For central cities $x, y$ write $x \prec y$ if $d_x < d_y$ and
$\bar d_y < \bar d_x$: $x$ is nearer to $C_I$ and $y$ nearer to $C_G$. Then $x, y$ are crossed in the
sense of Definition 1.8 of the note iff $x \prec y$ or $y \prec x$; $\prec$ is a strict partial order
(irreflexive and transitive), and an instance is aligned iff $\prec$ is empty.

**Definition 0.2 (segments, words, relays).** A *segment* of a plan is the list of legs of one plane from
a departure from a hub $h$ to the next arrival in a hub $h'$ (the aligned paper, §2). It lands in central
cities $x_1, \dots, x_m$, $m \ge 1$, in this order; its *word* is $h\,x_1 \cdots x_m\,h'$. A segment with
$m = 1$ is a *visit*, of type $B$ ($C_I$ to $C_I$), $A$ ($C_I$ to $C_G$), $\bar A$ ($C_G$ to $C_I$) or $\bar
B$ ($C_G$ to $C_G$), the four patterns of the note (§3). A segment with $m \ge 2$ is a *relay*; it flies
$m - 1$ central flights.

**Definition 0.3 (classes).** A *class* $\mathcal G$ is a set of words that contains every word with one
landing. A plan is *in* $\mathcal G$ if the word of each of its segments is. Two further restrictions may
be added:

* *forward passengers*: a leg that carries a passenger between two central cities goes from $x$ to $y$
  with $x \prec y$;
* *template order*: on every plane, every segment from $C_I$ to $C_I$ comes before every other segment,
  and every segment from $C_G$ to $C_G$ after every other segment.

$F_{\mathcal G}(M)$ is the least cost of a feasible plan in $\mathcal G$ (with the restrictions named) of
makespan at most $M$, $\infty$ if there is none, and $F(M)$ that of all feasible plans. So $F \le
F_{\mathcal G}$, and a class *reproduces the front* iff $F_{\mathcal G}(M) = F(M)$ at the makespan $M$ of
every front point, iff $F_{\mathcal G} = F$ at every level (both are non-increasing step functions).

The classes of the study, for an instance with $n$ cities:

| Name | Words | Restrictions |
|---|---|---|
| V | the visits only | — |
| W$_L$ | at most $L$ central flights | — |
| W$^{IG}$ | relays from $C_I$ to $C_G$ only, any word | — |
| W$^{IG,GI}$ | relays from one hub to the other only, any word | — |
| X (crossed walks) | relays whose every central flight joins two crossed cities | — |
| P | relays alternating between two crossed cities | — |
| S (shuttles) | relays alternating between $u \prec v$, entering $v$ from $C_I$ or from $u$ and $u$ from $C_G$ or from $v$: $C_I\,v\,u\,v \cdots u\,C_G$, $C_G\,u\,v \cdots u\,C_G$, $C_I\,v\,u \cdots v\,C_I$, $C_G\,u\,v \cdots v\,C_I$ | — |
| A2 | relays alternating between two cities, any two | — |
| R2 | as A2 | forward passengers, template order |
| **R** | relays with one central flight (any two cities, any two hubs), and the shuttles of S | forward passengers, template order |

Words never have the same city twice in a row (a flight $x \to x$ never helps: §1 of the flow paper).
R $\subseteq$ R2 $\subseteq$ A2, and S $\subseteq$ P $\subseteq$ X, P $\subseteq$ A2.

> **Refuted (1 December 2026).** Conjecture 6.1 is false, already at costs 0: on the line instance $L = 12$,
> cities at 1, 4, 8, 11, $p = 2$, $t = 3$, some plan has makespan 24, every plan of makespan at most 25 has a
> segment landing at four cities, and class R first has a plan at 26. See Proposition 1.1 of
> `doc/theory/general-crossed.md`. The Conjecture 2.1 stated there (class FW) is itself false as stated on
> instances with a pair of cities that is not crossed (§15 there); the statement now open is its Conjecture
> 15.5 (class NB: no passenger on a backward flight), which is Conjecture 2.1 on pairwise crossed instances.
> The study of §5 did not meet such an instance: its generator almost never draws line instances.

**Conjecture 6.1 (relays: split crossings and shuttles).** Assume (AΔ) and $1 \le p \le t$. Then $F(M) =
F_{\rm R}(M)$ for every $M$. With durations at least 1, equivalently (Proposition 4.3), the front is the
Pareto set of the relay configurations of class R with their least template value. As R $\subseteq$ R2,
the same holds for R2. *Tested range* (§5): symmetric central tables without diagonal, durations at least
1, $2 \le n \le 5$, $2 \le p \le 5$, $p + 1 \le t \le 10$; not $p = 1$, $p = t$, directed tables or zero
durations.

**Summary.**

| Result | Hypotheses | Status |
|---|---|---|
| Lemma 2.1: an idle relay stop can be removed | (AΔ) | proved |
| Lemma 2.2: journeys need not land twice in a city | — | proved |
| Theorem 2.3: relay normal form | (AΔ) | proved |
| Corollary 2.4: in a relay, drops and pick-ups alternate; a central ride is one leg | (AΔ) | proved |
| Lemma 3.1: hub times of words | (AΔ) | proved |
| Proposition 4.2: templates are plans with the configuration's landings, of makespan the heaviest path; Lemma 5.5 of the note is the case without relays | any instance | proved |
| Proposition 4.3: $F_{\mathcal G}$ in template order is the least cost of a configuration of $\mathcal G$ with template value at most $M$ | durations $\ge 1$ | proved (with zero durations a plan can have a cyclic precedence graph, of weight 0) |
| Example 4.4: putting a plan's own segments in template order can make its precedence graph cyclic (and, on random plans, later) | (AΔ) | exact (simulation and graph search) |
| Theorem 5.12 of the note for plans with a normal leg system (for instance the relay normal form) without a crossed full path | (T); (AΔ) for the relay normal form | proved in §6 by the aligned proof (its Remark 4 of §7) |
| Lemma 6.2: a crossed full path without central rides is a chain of relays; in relay normal form without central rides, of split crossings | (AΔ) | proved |
| Conjecture 6.1: R reproduces the front | (AΔ), $p \le t$ | **false** (Proposition 1.1 of `general-crossed.md`, a line instance, proved by hand); held at every front point of the study (CP-SAT) |
| its strong form, landing by landing | (AΔ), $p \le t$ | open; holds for every plan tested, for R and R2 (CP-SAT) |
| one or two central flights per segment suffice (W$_1$, W$_2$) | (AΔ) | false: Example 5.1 (two solvers) and the flow paper's Example 6.7 |
| relays between the two hubs suffice (W$^{IG,GI}$) | (AΔ) | false: Example 5.2 (two solvers) |
| relays along crossed cities suffice (X, P, S) | (AΔ) | false: Example 5.3 (two solvers) |
| a bound on the number of central flights per segment, independent of $p$ | (AΔ) | the family of Example 5.4 needs $2k - 1$ central flights with $k + 1$ planes, for $k \le 8$ (CP-SAT; HiGHS too for $k \le 4$); open beyond |

"Two solvers" means: the upper bound is a plan, simulated by `flowplan.simulate`; the lower bound (no plan of
the smaller class reaches the value) is the optimality or infeasibility proof of a CP-SAT solve, and HiGHS
without presolve gives the same answer on the same model; neither is an independent proof. "CP-SAT" alone
means one solver.

## 1. The exact model of a class

The study of §5 computes $F_{\mathcal G}$ with an integer flow model, a layered version of the model of
`flowplan.py` (which computes $F$). Durations are at least 1 and the central table is symmetric there.

*The model.* The passengers are $t$ units of integer flow in flowplan's time-expanded network, from $(C_I,
0)$ to $(C_G, M)$, waiting allowed everywhere, never on a flight into $C_I$ or out of $C_G$. The planes are
$p$ units of integer flow in a *layered* time-expanded network: a node $(h, \tau)$ for each hub $h$ and
time $\tau$, and a node $(q, \tau)$ for each state $q$ of a finite automaton that reads the word of a
segment; a state knows the hub left, the current city and what the class needs of the word so far (for
A2: the other city of the pair). A flight $h \to x$ enters the start state for $(h, x)$, a central flight
moves between states as the automaton allows, a flight $x \to h'$ leaves a state that accepts $h'$; each
state waits in its city. On every flight arc the passenger flow is at most the sum of the plane flow on the
layered arcs that fly it. Forward passengers forbid passenger flow on the central arcs $x \to y$ with $x
\not\prec y$. Template order is three copies of the layered network, one per phase (segments $C_I \to C_I$
so far; middle; segments $C_G \to C_G$ only), with the moves between them that the order allows.

*Why it is exact.* The plane flow lives on a network whose arcs go forward in time, so it decomposes into
$p$ paths from $(C_I, 0)$ to the end; each is a route whose segments are read by the automaton, hence in
the class, and in the right order of phases. The passenger flow decomposes into $t$ journeys as in
flowplan (on each flight arc, the carried passengers go to distinct planes flying it). Conversely a plan
of the class gives such flows (with clean journeys, which lose nothing by Lemma 3.2 of the note). So the
least cost is $F_{\mathcal G}(M)$. Whenever a plan is drawn from the model (in `relay_checks.py` always; in
the study for the plans described, for R and for the quota tests), it is decomposed this way, re-simulated by
`flowplan.simulate`, which shares with the model only the table of durations, and its segments are checked
against the class.

*Validation* (`relay_checks.py validate 150 1`, §7). On 1,800 levels of 150 random crossed instances, with
the class of all words the model returns $F(M)$ of flowplan's CP-SAT model; with the class V it returns
flowplan's $F(M)$ for the same instance without central flights; and with V in template order it returns
the same values as V, as Theorem 5.3 of the note (whose Steps 2–6 do not use (A1-NS) on plans without central
flights) says it must.

## 2. The relay normal form

Fix an instance and a leg system (the aligned paper, Definition 1.1); a feasible plan gives one on its
legs (Lemma 1.2 there). A stop $(\lambda, \mu)$ (Definition 1.3 there: $\lambda$ lands in a central city
$x$ and $\mu = \mathrm{succ}(\lambda)$) is a *visit stop* if $\lambda$ leaves a hub and $\mu$ arrives in a
hub, and a *relay stop* otherwise. The stops of a relay are relay stops, the stop of a visit is a visit
stop, and the stops of a loop of legs without a hub are relay stops. A stop is *idle* if it neither brings
nor takes. The *landings* of a leg system are the multiset of the central cities its legs land in.

**Lemma 2.1 (idle relay stops).** Assume (AΔ). Let a leg system have no leg $x \to x$, and let $(\lambda,
\mu)$ be an idle relay stop at $x$, with $\lambda$ from $a$ to $x$ and $\mu$ from $x$ to $b$.

* If $a \ne b$, replace $\lambda$ and $\mu$ by one leg $\nu$ from $a$ to $b$ that leaves when $\lambda$
  leaves.
* If $a = b$, delete $\lambda$ and $\mu$.

This gives a leg system with the same $p$ and $t$, whose landings are those of the given one less one copy
of $x$ (and, if $a = b$, one of $a$), in which every leg arrives no later than a leg of the given system.

*Proof.* As the stop is a relay stop, $a$ and $b$ are not both hubs, and $a \ne x \ne b$ as there is no
leg $x \to x$. The stop does not bring, so if $\lambda$ lies in a chain its next leg is $\mu$; it does not
take, so if $\mu$ lies in a chain its previous leg is $\lambda$ ($\mu$ leaves a central city, so it is not
the first leg of a chain). Hence $\lambda$ and $\mu$ lie in no chain, or are consecutive in one.

*Case $a \ne b$.* A flight joins $a$ and $b$: they are two central cities, or a hub and a central city.
(AΔ) for $(a, x, b)$ gives $\mathrm{dur}(a, b) \le \mathrm{dur}(a, x) + \mathrm{dur}(x, b)$, so
$$\mathrm{arr}(\nu) = \mathrm{dep}(\lambda) + \mathrm{dur}(a, b) \le \mathrm{arr}(\lambda) +
\mathrm{dur}(x, b) \le \mathrm{dep}(\mu) + \mathrm{dur}(x, b) = \mathrm{arr}(\mu).$$
Let $\nu$ take the predecessor of $\lambda$ (if any) and the successor of $\mu$ (if any): it leaves $a$
when $\lambda$ did, and $\mathrm{succ}(\mu)$ leaves $b$ no earlier than $\mathrm{arr}(\mu) \ge
\mathrm{arr}(\nu)$. The legs without predecessor, or without successor, are the same as before with
$\nu$ in the place of $\lambda$, or of $\mu$; so there are still $p$ of each, leaving $C_I$ and arriving in
$C_G$. In a chain containing $\lambda, \mu$, put $\nu$ in their place: it leaves $a$ when $\lambda$ did,
after the previous leg of the chain arrives, and arrives no later than $\mu$, before the next leg leaves;
if $\mu$ was the last leg, $\nu$ arrives in $b = C_G$. $\nu$ lands in $b$ as $\mu$ did, and the landing of
$\lambda$ in $x$ is gone.

*Case $a = b$.* Then $a$ is a central city ($a$ and $b$ are not both hubs), so $\lambda$ has a predecessor
$\kappa$ and $\mu$ a successor $\rho$. If $\kappa = \mu$ (and so $\rho = \lambda$), the two legs form a loop
by themselves; delete it, and delete $\lambda, \mu$ from the chain that contains them, if any, as below.
Otherwise set $\mathrm{succ}(\kappa) = \rho$: $\kappa$ arrives in $a$ no later
than $\mathrm{dep}(\lambda) \le \mathrm{arr}(\lambda) \le \mathrm{dep}(\mu) \le \mathrm{arr}(\mu) \le
\mathrm{dep}(\rho)$, and $\rho$ leaves $a$. In a chain containing $\lambda, \mu$, the leg before $\lambda$
(there is one: $\lambda$ leaves a central city) arrives in $a$ by $\mathrm{dep}(\lambda)$, and the leg after
$\mu$ (there is one: $\mu$ lands in a central city) leaves $a$ after $\mathrm{arr}(\mu)$; delete $\lambda,
\mu$ from it. The landings of $\lambda$ in $x$ and of $\mu$ in $a$ are gone. $\square$

The case $a = b$ is a plane that flies $a \to x \to a$ with no passenger getting on or off in $x$: it
waits in $a$ instead, and so does the passenger it carries, if any.

**Lemma 2.2 (simple journeys).** If the chain of a passenger has two legs $\ell_i, \ell_j$, $i < j$, that
land in the same central city $x$, deleting $\ell_{i+1}, \dots, \ell_j$ from the chain gives a leg system
on the same legs.

*Proof.* $\ell_{j+1}$ exists, as $\ell_j$ lands in a central city, and leaves $x$ no earlier than
$\mathrm{arr}(\ell_j) \ge \mathrm{arr}(\ell_i)$, as times do not decrease along a chain. The deleted legs
are in no chain any more; no leg is in two chains. $\square$

**Theorem 2.3 (relay normal form).** Assume (AΔ). Every leg system gives a leg system with the same $p$ and
$t$, whose landings form a sub-multiset of the given landings, in which every leg arrives no later than
some leg of the given system, and which

1. has no leg $x \to x$;
2. is normal (no stop brings and takes);
3. has no chain that lands twice in one city;
4. has no idle relay stop.

In particular a feasible plan with cost $C$ and makespan $M$ gives such a leg system with cost at most $C$
for every cost function and every leg arriving by $M$. If the durations are positive, the leg system has no
loop and is a feasible plan.

*Proof.* First delete every leg $x \to x$: such a leg leaves and lands in a central city, so it has a
predecessor and a successor, and the predecessor gets the successor (or it is a loop by itself); it is in a
chain neither first nor last, and its neighbours in the chain are in order at $x$ (§1 of the flow paper).
No later move creates such a leg: the moves of Lemma 1.4 and Lemma 2.2 keep the legs, and Lemma 2.1 adds a
leg $a \to b$ with $a \ne b$. Then apply the following moves while one applies: a move of the proof of
Lemma 1.4 of the aligned paper (shortcut, swap or exchange) at a stop that brings and takes; the move of
Lemma 2.2; the move of Lemma 2.1 at an idle relay stop. Each move
gives a leg system with the same $p$ and $t$, landings a sub-multiset and arrivals no later. The triple
(number of legs, total length of the chains, number of hand-offs) decreases lexicographically: deletions
and Lemma 2.1 remove legs; Lemma 2.2 and the shortcut of Lemma 1.4 keep the legs and shorten a chain; a
swap keeps the legs and the total length of the chains and removes a hand-off, and an exchange keeps the
legs and the chains and removes a hand-off (Lemma 1.4 of the aligned paper). So the moves stop, and when
none applies, 1–4 hold. With positive durations a loop of legs, which lasts 0, cannot exist, so every leg
lies on one of the $p$ routes (the tracks of $\mathrm{succ}$ from the legs without predecessor). Give each
route to a plane: it leaves $C_I$ at a time $\ge 0$, each leg leaves where the previous one arrives and no
earlier, and it ends in $C_G$ (items 1–2 of Definition 1.2 of the note). Let each chain's legs carry its
passenger: they form a route from $C_I$ to $C_G$, and no leg carries two passengers (item 3). The cost is
the landing cost of the legs, and the makespan the latest arrival. $\square$

A leg system with properties 1–4 is in *relay normal form*.

**Corollary 2.4 (the shape of relays).** In a leg system in relay normal form:

* (a) a relay stop brings iff the leg into it carries a passenger, iff the leg out of it is empty; it
  takes iff the leg out of it carries a passenger, iff the leg into it is empty;
* (b) along a relay, the stops alternate between *drops* (they bring) and *picks* (they take); the leg
  after a drop is empty and the leg after a pick carries a passenger;
* (c) a leg between two central cities that carries a passenger is a whole ride: its passenger boards at
  the pick where it starts and leaves at the drop where it ends;
* (d) a relay entered from $C_G$, or from $C_I$ by an empty leg, starts with a pick; one entered from $C_I$
  by a loaded leg starts with a drop; a relay that ends in $C_I$, or in $C_G$ by an empty leg, ends with a
  drop; one that ends in $C_G$ by a loaded leg ends with a pick;
* (e) a journey is $C_I \to x_1 \to \dots \to x_r \to C_G$ with $x_1, \dots, x_r$ distinct, and its legs
  between two central cities lie on relays or on loops of legs without a hub; with positive durations,
  on relays.

*Proof.* (a) Let $(\lambda, \mu)$ be a relay stop. If $\lambda$ lies in a chain, the stop does not take
(Lemma 1.4(a) of the aligned paper), so it brings, being not idle. If $\lambda$ lies in no chain the stop
does not bring, so it takes. If $\mu$ lies in a chain the stop does not bring (Lemma 1.4(a)), so it takes;
otherwise it does not take, so it brings. (b) Consecutive stops of a relay are relay stops and share a
leg, which leaves the first and enters the second; by (a), if it carries a passenger the first takes and
the second brings, and if it is empty the first brings and the second takes. (c) The stops at both ends
of such a leg are relay stops; by (a) the first takes and the second brings, so the passenger's previous
leg and next leg are on other planes, or not adjacent on this one. (d) is (a) at the first and the last
stop: a leg out of $C_G$ or into $C_I$ is empty (chains have no such leg), and a loaded leg into $C_G$ is
the last of its chain. (e) is property 3 with Lemma 3.2(a) of the note (a chain leaves $C_I$, lands in
central cities and ends in $C_G$); a leg between two central cities is never in a visit, and lies on a
segment (then a relay) or on a loop without a hub, which needs zero durations. $\square$

So a relay in relay normal form is a sequence of hand-overs: it drops at a city, flies empty to a city where
it picks a passenger up, flies it to a city where it drops it, and so on. The passengers it carries between
central cities ride one leg each on it. The relays of §5 that alternate between two cities $x, y$ drop
only in $x$ and pick only in $y$: their central legs $y \to x$ are loaded and $x \to y$ empty.

## 3. Hub times of words

**Lemma 3.1 (hub times).** Assume (AΔ). A segment that leaves a hub $h$ at $\sigma$, arrives in a hub
$h'$ at $\varphi$ and lands in $x_1, \dots, x_k$ in this order (not necessarily consecutively, $x_i \ne
x_{i+1}$) satisfies
$$\sigma + \mathrm{dur}(h, x_1) + \sum_{i < k} d_c(x_i, x_{i+1}) + \mathrm{dur}(x_k, h') \le \varphi,$$
and so does a chain, with $h = C_I$ and $h' = C_G$. In particular a relay that alternates between $x_1$ and
$x_2$ with $m - 1$ central flights lasts at least $\mathrm{dur}(h, x_1) + \lceil (m - 1)/2 \rceil\, d_c(x_1,
x_2) + \lfloor (m - 1)/2 \rfloor\, d_c(x_2, x_1) + \mathrm{dur}(x_m, h')$.

*Proof.* Under (AΔ) every flight between two different locations is a shortest route (Lemma 2.1 of the
flow paper). The legs of the segment between its landing in $x_i$ and its landing in $x_{i+1}$ form a walk
from $x_i$ to $x_{i+1}$, which lasts at least $d_c(x_i, x_{i+1})$; likewise from $h$ to $x_1$ and from
$x_k$ to $h'$; and the legs follow one another in time. $\square$

With $k = 1$ this is Lemma 2.1(a) and (b) of the aligned paper, which needs only (T).

## 4. Relay configurations and templates

**Definition 4.1 (relay configuration, template).** A *relay configuration* $S$ is an ordered configuration
in the sense of Proposition 7.1 of the flow paper: walks $W_1, \dots, W_p$ from $C_I$ to $C_G$, one per
plane, made of flights, and $t$ *journeys*, each a list of leg occurrences of the walks whose flights form
a walk from $C_I$ to $C_G$ on passenger arcs (flights that neither arrive in $C_I$ nor leave $C_G$), no
occurrence in two journeys or twice in one. Its segments, words, class, landings $L(S)$ (the multiset of
the central cities its walks land in) and cost $c(S) = c(L(S))$ are read on the walks; it is in *template
order* if every walk is (Definition 0.3). Its *precedence graph* has a node per leg occurrence, weighted by
the flight's duration, and an arc from each occurrence to the next one on its walk and to the next one in
its journey. Its *template* gives every occurrence, in an order compatible with the graph, the departure
time
$$\mathrm{dep}(\ell) = \max\big(\{0\} \cup \{\mathrm{dep}(\ell') + \mathrm{dur}(\ell') : \ell' \to \ell\}\big),$$
if the graph has no cycle; its *template value* $\tau(S)$ is then the latest arrival, and $\tau(S) =
\infty$ if the graph has a cycle.

**Proposition 4.2 (templates).** Let $S$ be a relay configuration with durations at least 1. If its
precedence graph has no cycle, its template is a feasible plan whose central landings are exactly $L(S)$,
of cost $c(S)$ and makespan $\tau(S)$, and $\tau(S)$ is the largest weight of a path of the precedence graph.
If $S$ is the configuration of the template of a valid scheduled configuration $S'$ with $|S'| = 2t - p$
(Lemma 5.5 of the note: no relay, template order, drop-offs then crossings then pick-ups, each pick-up after
its matched drop-off), then $\tau(S) = M_{\rm tmpl}(S')$.

*Proof.* The first part is the converse direction of Proposition 7.1 of the flow paper: each occurrence
leaves after its predecessors on its walk and in its journey arrive, the walks leave $C_I$ at time 0 and the
journeys are routes from $C_I$ at time 0 to $C_G$; the landings are those of the walks; by induction along
the order, $\mathrm{dep}(\ell)$ is the largest weight of a path ending just before $\ell$. For the second
part, the template of Lemma 5.5 of the note leaves every leg as soon as the plane is there and, for the
second leg of a pick-up, as soon as the matched passenger has arrived: it is the earliest-start schedule of
its own configuration, so its makespan, $M_{\rm tmpl}(S')$ by Lemma 5.5, is $\tau(S)$. $\square$

In the template of a scheduled configuration a path of the precedence graph changes planes at most once,
from the first leg of a drop-off to the second leg of its pick-up, since a pick-up is followed by
pick-ups only: its weight is a role load $\lambda_k$ or a link term $\mathrm{Pre}_u(j) + d_x + \bar d_x +
\mathrm{Suf}_v(l)$, which is the formula of Definition 5.2 of the note. With relays a path can change planes
several times: from a drop to the pick it is matched with, along a relay to its next drop, to another pick,
and so on (a *relay chain*); its weight is a prefix of the first plane, the stretches of the relays between
a pick and a later drop, and a suffix of the last plane. This is the formula that replaces $M_{\rm tmpl}$; it
has no closed form beyond the heaviest path. A journey that comes back to an earlier leg of a plane it
has left creates a cycle; with an acyclic graph the template's journeys are routes.

**Proposition 4.3 (classes in template order).** Let every duration be at least 1. For every class $\mathcal
G$ and level $M$, with or without forward passengers, the least cost of a plan in $\mathcal G$ in template
order with makespan at most $M$ equals the least cost of a relay configuration of class $\mathcal G$ in
template order with $\tau(S) \le M$ (and the same restriction on passengers).

*Proof.* A plan gives the configuration of its routes and journeys (Lemma 3.2(a) of the note orders the
legs of a journey); every leg leaves no earlier than its predecessors in the precedence graph arrive, so a
cycle would make a leg leave after its own arrival, which positive durations exclude; by induction along the
graph, every leg of the template leaves no later than in the plan, and $\tau(S) \le M$
(the first direction of Proposition 7.1 of the flow paper). Conversely the template of a configuration
with $\tau(S) \le M$ is a plan of the class in template order (Proposition 4.2) with makespan $\tau(S)$.
$\square$

So Conjecture 6.1 is a statement about configurations: the front is the Pareto set of the points $(c(S),
\tau(S))$ of the relay configurations of class R, and each such point is the cost and the heaviest path
of a template. For a given multiset of segments per plane the least $\tau$ is a minimum over orders and
matchings, as the least template value of a role configuration is (Corollary 5.6 of the note).

**Example 4.4 (template order needs more than reordering).** $n = 3$, $d = (1, 3, 3)$, $\bar d = (8, 8, 6)$,
$c = (9, 3, 6)$, every central flight lasting 2, $t = p = 1$; (AΔ) holds and $1 \prec 3$. The plane flies $C_I
\to 1$ [0, 1] with the passenger, whom it leaves in 1; $1 \to C_G$ [1, 9]; $C_G \to 3 \to C_I$ [10, 19]; $C_I
\to 1$ [19, 20], where it takes the passenger, $1 \to 2$ [20, 22], where it leaves it, $2 \to C_I$ [22, 25];
$C_I \to 2$ [26, 29], where it takes it again, and $2 \to C_G$ [29, 37]. The plan is feasible (cost 30,
makespan 37) and in relay normal form: its relay $C_I\,1\,2\,C_I$ picks in 1 and drops in 2. In template order
that relay comes first, so its pick in 1 precedes, on the same plane, the drop that brings the passenger to 1:
the precedence graph has a cycle. (The plan is far from optimal; the example only shows that the order of a
plan's own segments is not the tool.) On random plans in relay normal form, the template order of their own
segments is later than the plan or cyclic on a few per mille of the cases (§7, `template`).

## 5. The computations

### 5.1 Method

*Instances.* Crossed instances under (AΔ) with symmetric central tables, drawn as in experiment E11 (each
central flight between the least value the hub triangles allow and the shorter hub detour, the least one with
probability 0.6 (0.5 in the family big), then closed under shortest paths), with at least one crossed pair and
costs in $\{0, \dots, 9\}$:

| Family | $n$ | $p$ | $t$ | durations | instances |
|---|---|---|---|---|---|
| n2 | 2 | 2–4 | $p + 1$ to $\min(7, 2p + 1)$ | 1–12 | 400 |
| n3 | 3 | 2–4 | $p + 1$ to $\min(7, 2p + 1)$ | 1–12 | 1,500 |
| n4 | 4 | 2–3 | $p + 1$ to $\min(6, 2p + 1)$ | 1–10 | 500 |
| big | 3–5 | 2–5 | $p + 1$ to $\min(10, 2p + 2)$ | 1–15 | 399 |

The family big is the coordinator's batch 1 of the flow paper (§9 there), whose fronts were computed and
checked there ($F = R_{te}$ at every step); its fronts are reused.

*The front.* $F$ is a non-increasing step function, $\infty$ below the least makespan and equal to $(2t - p)
c_{\min}$ from the level where every passenger crosses at a cheapest city. Its steps are found by divide and
conquer on the level, with flowplan's CP-SAT model on one worker; every plan is simulated. The front points
are the first levels of the steps.

*Affected points.* At every front point $(F(M), M)$ the class V is solved; the point is *affected* if $F_{\rm
V}(M) > F(M)$ (by Theorem 5.3 of the note, whose Steps 2–6 do not use (A1-NS), $F_{\rm V}$ is also the front
of the scheduled configurations). Every class tested contains V, or, for R and R2, V in template order, which
has the same least costs (Theorem 5.3 of the note, Steps 2–6); so a class reproduces the front iff it reaches
$F$ at every affected point, and the classes are solved there only. All solves are CP-SAT on one worker with a
limit of 300 s (study of the classes) or 600 s (structure); a solve that does not finish is reported.

### 5.2 Which relays

Over the four families: 2,798 instances, 11,686 front points, 598 affected points
at 430 instances (the other instances need no central flight at all). One more instance of the family n4
is left out: flowplan's CP-SAT model did not finish within 300 s at one of its levels. Misses of each class
(front points where it stays above $F$, and the instances they belong to):

| Class | misses (points / instances) | |
|---|---|---|
| V (visits) | 598 / 430 | by definition of the affected points |
| W$_1$ (one central flight) | 29 / 24 | |
| W$_2$ | 17 / 15 | |
| W$_3$ | 4 / 3 | |
| W$_4$ | 4 / 3 | |
| W$^{IG}$ (relays from $C_I$ to $C_G$) | 6 / 6 | |
| W$^{IG,GI}$ (relays between the two hubs) | 6 / 6 | |
| X (crossed walks) | 8 / 7 | |
| P (crossed pairs) | 8 / 7 | |
| S (shuttles) | 8 / 7 | from $C_I$ to $C_G$ only: 14 / 13 |
| A2 with at most $L$ central flights, $L = 1, \dots, 5$ | 29 / 24, 17 / 15, 4 / 3, 4 / 3, 1 / 1 | the last needs a shuttle with seven central flights ($p = 5$) |
| A2 | 0 | from $C_I$ to $C_G$ only: 6 / 6 |
| A2 with forward passengers; in template order; both (R2) | 0; 0; 0 | |
| all words with forward passengers; in template order; both | 0; 0; 0 | |
| split crossings and shuttles | 0 | |
| **R** (the same with forward passengers and template order) | 0 | |

So the classes that reach every affected point are A2 and the split crossings with the shuttles, with or
without the two restrictions (with both, **R2** and **R**); no class with a bound on the number of central
flights per segment, among those tested, does. The smaller classes fail on the following instances.

**Example 5.1 (one or two central flights per segment are not enough).** $n = 3$, $d = (7, 9, 10)$, $\bar d =
(6, 9, 2)$, $c = (2, 8, 7)$, $d_c(1, 2) = 11$, $d_c(1, 3) = 4$, $d_c(2, 3) = 10$, $t = 5$, $p = 3$; $1 \prec
3$ and $2 \prec 3$. $F(30) = 50$, and no plan whose segments have at most two central flights has makespan 30
(two solvers). A plan of cost 50 and makespan 30: planes 1 and 2 drop off at 1 ($C_I\,1\,C_I$, [0, 14]), cross
at 3 ($C_I\,3\,C_G$, [14, 26]) and pick up at 3 ($C_G\,3\,C_G$, [26, 30]); plane 3 flies the shuttle $C_I \to
3 \to 1 \to 3 \to 1 \to C_G$: it leaves a passenger in 3 at 10, flies empty to 1, takes the passenger plane 1
left there to 3 (arriving at 18), flies empty to 1 and takes the passenger plane 2 left there to $C_G$
(leaving 1 at 24, arriving at 30). The two passengers left in 3 are picked up by planes 1 and 2.

**Example 5.2 (relays between the two hubs are not enough).** $n = 3$, $d = (1, 4, 12)$, $\bar d = (11, 12,
7)$, $c = (1, 0, 6)$, $d_c(1, 2) = 3$, $d_c(1, 3) = 11$, $d_c(2, 3) = 8$, $t = 7$, $p = 3$; $1 \prec 3$, $2
\prec 3$. $F(52) = 19$; neither the plans whose relays all go from $C_I$ to $C_G$ nor those whose relays go
from one hub to the other (any word) have a plan of makespan 52 (two solvers). A least plan has a shuttle
anchored at $C_G$: $C_G \to 2 \to 3 \to 2 \to C_G$, which picks a passenger in 2, drops it in 3 (for a pick-up
there), and picks another one in 2 for $C_G$.

**Example 5.3 (relays along crossed cities are not enough).** $n = 3$, $d = (3, 10, 11)$, $\bar d = (10, 5,
9)$, $c = (9, 2, 0)$, $d_c(1, 2) = 13$, $d_c(1, 3) = 9$, $d_c(2, 3) = 6$, $t = 4$, $p = 3$; $1 \prec 2$, $1
\prec 3$, and 2, 3 are not crossed. $F(30) = 31$, reached with one central flight per segment, while the
classes X, P and S have no plan of makespan 30 (two solvers). A least plan (cost 31, makespan 30): plane 1
flies $C_I\,1\,C_I$ (leaving a passenger in 1), $C_I\,1\,C_G$ (bringing a second passenger to 1, leaving it
there and taking the first to $C_G$) and $C_G\,2\,C_G$ (a pick-up); plane 2 flies $C_I \to 3 \to 1 \to C_G$,
leaving a passenger in 3 and taking the second one from 1; plane 3 flies $C_I \to 2 \to 3 \to C_G$, leaving a
passenger in 2 for plane 1 and taking the one plane 2 left in 3. This plan is not normal (the stop of
$C_I\,1\,C_G$ brings and takes); in its relay normal form the two passengers of plane 1 are swapped, and
the full path of Lemma 6.2 is the chain of split crossings $1 \leftarrow 3 \leftarrow 2$, whose second one
joins 2 and 3, which are not crossed.

**Example 5.4 (long relays: a family).** For $k \ge 1$ let $n = 2$, $d = (1, 4)$,
$\bar d = (3k + 2, 3k - 1)$, $d_c(1, 2) = 3$, $c = (8, 4)$, $p = k + 1$, $t = 2k + 1$; (AΔ) holds and $1 \prec
2$. At $M = 9k + 3$: planes $1, \dots, k$ each drop off at 1 ([0, 2]), cross at 2 ([2, $3k + 5$]) and pick up
at 2 ([$3k + 5$, $9k + 3$]); plane $k + 1$ flies the shuttle $C_I \to 2 \to (1 \to 2)^{k - 1} \to 1 \to C_G$
with $2k - 1$ central flights, $4 + 3(2k - 1) + 3k + 2 = 9k + 3$: it leaves a passenger in 2, carries the
passengers of the first $k - 1$ drop-offs from 1 to 2 and the last one to $C_G$; the $k$ pick-ups take the
passengers left in 2. The plan is simulated, its cost $28k$ equals $F(9k + 3)$, and no plan whose segments have
at most $2k - 2$ central flights has makespan $9k + 3$, for $k \le 8$ (CP-SAT; HiGHS agrees for $k \le 4$).
So four central flights per segment are not enough ($k = 3$), and, if the family continues, no bound
independent of $p$ exists; this is not proved.

### 5.3 The shape of the relays in least plans

At every affected point of the four families (598 points), a least plan of the full model with
the fewest central flights was put in relay normal form (Theorem 2.3) and described.

* *Relays.* 707 relays, every one alternating between two cities: 677 split crossings $C_I\,x\,y\,C_G$ (a
  drop, then a pick), 19 shuttles from $C_I$ to $C_G$ with 3, 5 or 7 central flights (15, 3 and 1 of them),
  7 shuttles $C_G\,u\,v\,u\,C_G$ (pick, drop, pick) and 4 shuttles $C_I\,v\,u\,v\,C_I$ (drop, pick, drop).
  No relay of another shape occurs, and none from $C_G$ to $C_I$.
* *Loaded and empty legs.* 35 central legs carry a passenger, all forward ($x \to y$ with $x \prec y$); 731
  are empty: 723 backward ($y \prec x$) and 8 between two cities that are not crossed (split crossings in
  chains such as Example 5.3).
* *Hand-overs.* 275 from a drop-off to a pick-up (the links of the note), 719 from a drop-off to a relay, 716
  from a relay to a pick-up, 19 from a relay to a relay (chains of relays); none involves a crossing $A$
  or a return $\bar A$. Passengers enter a relay from $C_I$ (its first leg) or from a drop-off or another
  relay, and leave it to $C_G$ (its last leg) or to a pick-up or another relay.

So the normal form one would guess holds on these plans: in a relay, loaded legs go
forward in the crossed order and empty legs go back (or between cities that are not crossed); and it costs
nothing to impose it (the class "all words with forward passengers" reaches every affected point).

### 5.4 Template order, forward passengers, landing quotas

* *Template order and forward passengers cost nothing on the data*: R2 and R reach $F$ at every affected point
  (the table above). Without them, A2 and the split crossings with the shuttles also do.
* *Reordering.* For every least plan of §5.3, its own segments put in template order give a template no later
  than $M$ (all 598). On random plans in relay normal form this is not so (Example 4.4 and the `template`
  run of §7: of 100,000 random plans in relay normal form, 211 give a later template and 180 a cyclic
  precedence graph).
* *Landing quotas (a strong form).* At the 337 affected levels of the family n3, and for each of its 238
  affected instances at the level three above its last affected one (575 levels), two plans of the full
  model were drawn with random weights on the flights (so that central flights are used: 846 of the 1,150
  plans have some). For every one of them, both R2 and R have a plan with makespan at most that of the drawn
  plan and at most as many landings in every city (CP-SAT, 2,300 solves, no failure). So the data are
  consistent with the strong form of Conjecture 6.1 (domination landing by landing, as in Theorem 5.3 of the
  note), which would give the front for every cost function at once.

## 6. The conjecture and the gap

> **Refuted (1 December 2026).** Conjecture 6.1 is false, already at costs 0: on the line instance $L = 12$,
> cities at 1, 4, 8, 11, $p = 2$, $t = 3$, some plan has makespan 24, every plan of makespan at most 25 has a
> segment landing at four cities, and class R first has a plan at 26. See Proposition 1.1 of
> `doc/theory/general-crossed.md`. The Conjecture 2.1 stated there (class FW) is itself false as stated on
> instances with a pair of cities that is not crossed (§15 there); the statement now open is its Conjecture
> 15.5 (class NB: no passenger on a backward flight), which is Conjecture 2.1 on pairwise crossed instances.
> The study of §5 did not meet such an instance: its generator almost never draws line instances.

**Conjecture 6.1** (restated). Assume (AΔ) and $1 \le p \le t$. Then $F(M) = F_{\rm R}(M)$ for every $M$:
every feasible plan of cost $C$ and makespan $M$ is weakly dominated by the template of a relay
configuration of class R in template order, of cost at most $C$ and template value at most $M$. *Strong
form*: with landings among those of the plan (so for every cost function at once).

By Proposition 4.3 the conclusion is a statement about configurations. The relays of R are of two kinds.
A relay with one central flight $x \to y$ is a split crossing $C_I\,x\,y\,C_G$ (it drops in $x$ and picks in
$y$, the central leg empty), or carries one passenger from $x$ to $y$ with $x \prec y$. A shuttle between
$u \prec v$ picks in $u$ and drops in $v$, flies $u \to v$ loaded and $v \to u$ empty, and may start and end
at either hub. The data do not need any other relay, nor a relay in another place than its template phase.

**What is proved towards it.**

* $F \le F_{\rm R2} \le F_{\rm R}$: plans of a class are plans, and R $\subseteq$ R2.
* *Reduction to the relay normal form* (Theorem 2.3): it suffices to dominate leg systems in relay normal
  form, landing by landing and arrival by arrival.
* *Plans without a crossed full path.* The proof of Theorem A of the aligned paper uses alignment only in
  its Lemma 4.1, for the pair $(u, v)$ of each full path (Remark 4 of its §7), and it starts from any
  normal leg system whose legs arrive by $M$. So, under (T) and $p \le t$, a plan that has a normal leg
  system (for instance its relay normal form, under (AΔ)) in which no full path has $u \prec v$ is weakly
  dominated by the template of a valid scheduled configuration with landings among its own: a plan of the
  class V in template order, hence of R. This is the strong form of the conjecture for such plans.

So relays are needed only by plans every normal leg system of which has a *crossed* full path, one whose
first hand-off city $u$ comes before its last hand-off city $v$ (the converse is not claimed). The shape of
such a path is known when no passenger rides a central leg:

**Lemma 6.2 (crossed full paths without central rides).** In a normal leg system (the aligned paper, §3),
let $\gamma_0 \to \dots \to \gamma_{m+1}$ be a full path whose passengers $\pi_0, \dots, \pi_m$ have chains
without a leg between two central cities. Then the chain of $\pi_i$ is $C_I \to w_i \to C_G$ for a city
$w_i$, with $w_0 = u$ and $w_m = v$; each inner segment $\gamma_i$ ($1 \le i \le m$) starts with the leg
$C_I \to w_i$ of $\pi_i$, ends with the leg $w_{i-1} \to C_G$ of $\pi_{i-1}$, and is a relay. Under (AΔ),
$\sigma_i + d_{w_i} + d_c(w_i, w_{i-1}) + \bar d_{w_{i-1}} \le \varphi_i$ when $w_i \ne w_{i-1}$. If moreover
the leg system is in relay normal form and no passenger at all rides a leg between two central cities,
every relay of the system is $C_I \to x \to y \to C_G$ with $x \ne y$ (it drops in $x$ and picks in $y$),
and so $\gamma_i = C_I\, w_i\, w_{i-1}\, C_G$ with $w_i \ne w_{i-1}$: the full path is a *chain of split
crossings* from $v = w_m$ back to $u = w_0$.

*Proof.* A chain lands in central cities only between its first leg, which leaves $C_I$, and its last,
which arrives in $C_G$; without a leg between two central cities it has exactly these two legs, $C_I \to
w_i$ and $w_i \to C_G$. They lie on different segments ($\gamma_i \ne \gamma_{i+1}$ on a path), so they form
a hand-off at $w_i$, the first and last hand-off of $\pi_i$: $w_0 = u$ and $w_m = v$ (Lemma 3.1 of the
aligned paper). $\gamma_i$ starts with the first leg of $\pi_i$ and ends with the last leg of $\pi_{i-1}$,
by the definition of the arrows. Its first stop brings $\pi_i$ and its last stop takes $\pi_{i-1}$; by
normality no stop does both, so these are two different stops and $\gamma_i$ lands at least twice. The
inequality is Lemma 3.1, $\gamma_i$ landing in $w_i$ and later in $w_{i-1}$. In relay normal form without
central rides, take a relay: by Corollary 2.4(b) its stops alternate drops and picks, the leg after a pick
is loaded and the leg before a drop is loaded; such a leg between two stops would be a central ride, so
every pick is the last stop and every drop the first. With at least two stops this is a drop followed by a
pick, entered by a loaded leg from $C_I$ and left by a loaded leg to $C_G$ (Corollary 2.4(d)), in two
cities $x \ne y$ as there is no leg $x \to x$. $\square$

Example 5.10 of the note is the case $m = 1$: the chain $C_I\,2\,1\,C_G$ from $v = 2$ back to $u = 1$.
Example 5.3 above, once in relay normal form, is a chain of two split crossings through a third city $w_1$,
with $u \prec w_1$ but $w_1$ and $v$ not crossed: the second split crossing joins two cities that are not
crossed, which is why the classes X and P fail. (With $m = 0$ the path's only passenger is handed off once,
so $u = v$: a crossed full path without central rides has $m \ge 1$.)

**Where the aligned proof breaks, and what a proof needs.** On a crossed full path the aligned proof would
fly a drop-off and a pick-up at one city: at $u$ ((R): the pick-up then needs $\bar d_u \le \bar d_v$) or at
$v$ ((F): the drop-off needs $d_v \le d_u$). With $u \prec v$ both fail, and the plan's own chain of split
crossings, or its shuttles, are what reaches the front. Three things are missing.

* **(G-R1) Central rides.** When passengers of a crossed full path ride central legs, these legs lie on
  relays that serve several full paths at once (a shuttle $C_I\,v\,u\,v\,u\,C_G$ picks the passenger of
  one full path in $u$ and drops it in $v$, and is itself an inner segment of another). A re-pairing path
  by path, as in Lemma 4.1 of the aligned paper, does not see this. A proof must show that the relays of a
  plan in relay normal form can be replaced, with no more landings and no later hub times, by relays of R:
  relays with one central flight, and shuttles between two crossed cities with their rides forward.
  Lemma 3.1 bounds the duration of the replacements; what is missing is the choice of the two cities and of
  the passengers, so that the hand-overs stay in time.
* **(G-R2) Template order with relays.** For visits, the proof of Theorem 5.3 of the note (and Step 4 of the
  aligned paper) puts the drop-offs first and the pick-ups last: a drop-off can only get earlier and a
  pick-up later, and a crossing has no hand-over with another plane. A relay has hand-overs on both sides
  and sits in the middle of its plane; in template order it comes after all the drop-offs of its plane,
  which may come after it in the plan, so its hand-overs can be late. Example 4.4 shows that the plan's own
  segments, put in template order, can have a cyclic precedence graph, and the `template` run of §7 that
  they can be later than the plan; the data (§5) say that some other configuration of R in template order
  always does as well, but no rewiring that produces it is known.
* **(G-R3) Payment of the relays.** The aligned proof pays every pair with a stop of the plan (Lemma 5.1
  there), using normality. In relay normal form every relay stop is a drop or a pick of its own
  (Corollary 2.4), which is the property the payment needs; but the payment has not been redone for relays
  that are re-paired.

**The strong form.** Theorems 5.3 and 5.12 of the note are proved plan by plan, with the landings of the
configuration among those of the plan. The data are consistent with the same form here (§5.4: every random
plan tested is dominated by a plan of R2, and of R, with at most as many landings in every city). A proof
along the lines of the aligned paper would give this form; a counterexample to it would not refute
Conjecture 6.1, which is about the front for one cost function.

**Tempting statements that are false** (each is refuted by an instance of (AΔ); the lower bounds by two
solvers, as in the summary):

* one central flight per segment suffices (W$_1$; also W$_2$): Example 5.1, and Example 6.7 of the flow paper;
* relays between the two hubs suffice (W$^{IG}$, W$^{IG,GI}$, any word): Example 5.2;
* relays along crossed cities suffice (X, P, S): Example 5.3;
* four central flights per segment suffice (W$_4$): Example 5.4;
* the plan's own segments, put in template order, keep the makespan: Example 4.4 (exact, by simulation).

## 7. Numerical checks

`doc/theory/checks/relay_checks.py` checks the proved statements on many cases and reproduces the examples
and a sample of the study. It imports `aligned_checks.py` (leg systems, the moves of Lemma 1.4 of the aligned
paper, the generators of random leg systems) and `flowplan.py` (the simulator, and flowplan's CP-SAT model
for $F$); its layered model is the model of §1. Commands from `doc/theory/checks`:

| Run | Cases | Result |
|---|---|---|
| `python3 relay_checks.py rnf 100000 1` and `rnf 100000 2 0.3` | 200,000 leg systems of `aligned_checks.py`'s generators (80% on crossed instances, 20% aligned; tables within (AΔ); hub durations 0 with probability 0.3 in the second run, so loops of legs occur) | every claim of Theorem 2.3 and Corollary 2.4 holds; 4,709,970 legs before, 3,781,743 after; 398,968 legs $x \to x$ deleted, 43,441 journeys cut, 450,061 idle stops shortcut and 39,599 vanished, 134,763 moves of Lemma 1.4 of the aligned paper; 167,050 relay stops and 29,871 loaded central legs remain (5 of them on loops without a hub, with zero durations); 135,650 results simulated by `flowplan.simulate` (those without zero durations) |
| `python3 relay_checks.py rnfflow 400 5 2` (needs `ortools`) | 400 plans of the flow model with random weights on the flights (central flights often rewarded), on crossed (AΔ) instances with 2–4 cities, at a level where every passenger can cross at the fastest city; 242 with a central leg (the plans drawn depend on the solver's choice among optimal ones) | every claim of Theorem 2.3 and Corollary 2.4 holds; 963 idle stops shortcut, 284 vanished, 154 journeys cut, 538 moves of Lemma 1.4; the results simulated |
| `python3 relay_checks.py ablate 20000 4` | 20,000 leg systems on tables with (T) only (directed, flights up to 13 longer than the triangle allows) | 164 of 79,469 idle relay stops have a shortcut longer than their two legs: Lemma 2.1 needs (AΔ) |
| `python3 relay_checks.py template 100000 3` | 100,000 plans in relay normal form, and Example 4.4 | Example 4.4 as stated; every plan's earliest schedule is no later than the plan and equals the heaviest path; in template order 99,820 templates are simulated with the configuration's landings and makespan the heaviest path (211 later than the plan), 180 have a cyclic precedence graph |
| `python3 relay_checks.py validate 150 1` | 1,800 levels of 150 crossed instances | all words = flowplan's $F$; visits = $F$ without central flights = visits in template order |
| `python3 relay_checks.py examples` | Examples 5.1–5.3 | the values stated, plans simulated |
| `python3 relay_checks.py highs 4` (needs `highspy`, its own process) | Examples 5.1–5.3, Example 5.4 for $k \le 4$ | HiGHS without presolve gives the same values and the same infeasibilities: the lower bounds rest on two solvers |
| `python3 relay_checks.py family 8` | Example 5.4, $k = 1, \dots, 8$ | the plan simulated, of cost $28k = F(9k + 3)$; no plan with at most $2k - 2$ central flights per segment at $9k + 3$ |
| `python3 relay_checks.py front 60 6 3 1` and `front 40 7 2 1` | 100 crossed instances ($n = 3$, then $n = 2$), 320 front points, 25 affected | R and R2 reach every one; visits miss 25, one central flight 2, crossed walks, crossed pairs and shuttles 1 each |

The study of §5 itself ran from scratch scripts that use the same layered model, the same relay normal form
and the same templates (not in the repository; `front` is its sample in the repository). Its counts:
2,799 instances drawn (one of n4 unfinished), their fronts found by divide and conquer (the big family's
fronts reused), the class V at every one of the 11,686 front points, and at the 598 affected points the 14
classes of the first pass (W$_1$–W$_4$, W$^{IG}$, W$^{IG,GI}$, X with at most 1, 2 or 3 central flights and
without bound, P, the cliques of pairwise crossed cities, and the $C_I \to C_G$ versions of X and P), the 20
classes of the second pass (S and its versions by hubs, A2 with and without bounds and restrictions, the
restrictions on all words), the split crossings with the shuttles with and without the restrictions, and one
least plan per point described in relay normal form; the landing quotas of §5.4 (2,300 solves). The plans of
flowplan's model, the plans described, those of the split crossings with the shuttles and those of the
quota tests were simulated by `flowplan.simulate` and checked against their class; the other values are
CP-SAT optima without a simulated plan. No solve of a class failed to finish.

Not checked separately: Lemma 2.2 (it is part of `rnf`); Lemma 3.1 (Lemma 2.1 of the flow paper); Lemma 6.2
(the reviewer of §8 checked its conclusion on Example 5.3). The lower bounds of the study (§5.2) rest on
CP-SAT alone; those of Examples 5.1–5.4 on two solvers.

## 8. Review and open points

**Independent adversarial review.** A reviewer who had not taken part in the work checked the proofs step by
step against the note, the aligned paper and the flow paper, compared the automata of `relay_checks.py` with
Definition 0.3, re-checked the examples, ran the cheap modes of the script and wrote probes of its own. It
found the proofs of Lemma 2.2, Theorem 2.3 (its termination measure included), Corollary 2.4 (a)–(d),
Lemma 3.1, Propositions 4.2 and 4.3 and Lemma 6.2 correct, and confirmed the claim of §6 that the aligned
construction goes through on normal leg systems without a crossed full path (on 19,010 relay normal forms of
its probe; it stopped on a crossed pair on the 990 others). Its findings, all taken into account:

1. $F \le F_{\rm R} \le F_{\rm R2}$ was reversed; it is $F \le F_{\rm R2} \le F_{\rm R}$.
2. Corollary 2.4(e) is false with zero durations: a loop of legs without a hub can carry a passenger between
   two central cities (an explicit instance with $d_c = 0$). Now stated with that exception.
3. Proposition 4.3 needs durations at least 1 (with zero durations a feasible plan can have a cyclic
   precedence graph and $\tau = \infty$); now a hypothesis, also of the equivalence in Conjecture 6.1.
4. Lemma 2.1, case $a = b$ with a loop of the two legs: the loop can carry a passenger in a system that is
   not normal; the proof now deletes the two legs from its chain too (the code did).
5. Theorem 2.3: legs $x \to x$ are now deleted first (no later move creates one), and the passage from a leg
   system without loops to a plan is written out.
6. Lemma 3.1's "in particular" assumed a symmetric table; now with both directions.
7. A journey creates a cycle only if it returns to an *earlier* leg of a plane.
8. Proposition 4.2 needs $|S'| = 2t - p$ for Lemma 5.5.
9. "Relays are needed exactly for the crossed full paths" was an overclaim: only "only for" is proved.
10. The strong form was stated for R and tested for R2; it is now tested for both (§5.4).
11. The plans without a crossed full path: the extension from the plan's legs to its relay normal form is this
    paper's argument (§6), not Remark 4 of the aligned paper alone; the summary says so.
12. W$^{IG}$ drops the relays from $C_G$ to $C_I$ as well; Example 5.2 now also refutes the class of relays
    between the two hubs (W$^{IG,GI}$), which isolates the relays that start and end at one hub.
13. The class X (crossed walks) of §6 was not in the script; it is now, with Example 5.3.
14. §5.2 misdescribed W$_3$; the script lacked W$_3$ and the unrestricted split-and-shuttle class; fixed.
15. The lower bounds of the examples are now also computed by HiGHS (`highs`), and the paper says which
    claims rest on one solver and which on two.
16. §1: the classes exclude a city repeated twice in a row (now said); `flowplan.simulate` shares the table of
    durations with the model; the validation numbers now match the script's run.
17. The conjecture is stated for all (AΔ) instances, the data cover a smaller range; the tested range is now
    stated with it. (The reviewer's probes at $p = 1$, 105 front points, and $p = t$, 63, found no front
    point that needs a central flight.)
18. Example 5.3: the plan described is not normal, and the chain $1 \leftarrow 3 \leftarrow 2$ appears in its
    relay normal form (the reviewer checked it); now said.
19. Example 5.4 shows that some segment needs $2k - 1$ central flights, not that shuttles must be long;
    reworded.
20. Example 4.4 shows a cyclic graph only; "later" comes from the `template` run; reworded.
21. R and R2 contain V only in template order, which has the same least costs (Theorem 5.3 of the note);
    §5.1 now says so.

**Open points.**

* **The domination statement** (Conjecture 6.1) and its strong form: open. §6 names the three missing steps
  (G-R1 central rides, G-R2 template order with relays, G-R3 payment). The cases proved are the plans with a
  normal leg system without a crossed full path.
* **Tested range.** Symmetric central tables, durations at least 1, $n \le 5$, $2 \le p \le 5$, $t \ge p + 1$;
  the lower bounds of the study are CP-SAT results.
* **Length of relays.** Example 5.4 needs $2k - 1$ central flights with $k + 1$ planes up to $k = 8$; whether
  the length is bounded by a function of $p$ (for instance $2p - 3$) is open.
* **Machine-checked**: nothing. Theorem 2.3 would reuse `LegSys`, `LegSys.Normal` and
  `LegSys.OK.exists_normal` (LegSystem.lean, NormalForm.lean) with two new moves; Proposition 4.2 is the
  longest-path argument of Lemma 5.5 (Template.lean) without its closed form.
* **Ledger.** No entry is changed by this paper. Candidates: Conjecture 6.1 as an open conjecture; the
  refutations of the smaller classes (Examples 5.1–5.4) as solver-based results.
