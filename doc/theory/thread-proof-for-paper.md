# The proof of the thread theorem, at two lengths

Theorem 5.24 and Corollary 5.25 of `doc/theory/exact-front.md` ("the note"): under the triangle
inequality (AΔ), with flights of at least 1 between different locations, the front of an instance
with $p$ planes and $p + r$ passengers is the front of the thread configurations with $r$ return
routes. The note proves it on the legs of a plan, in steps A1 to A3 and B0 to B7, each with its Lean
declarations (`lean/ZenoFront/Threads/`); that proof is machine-checked. This file gives the same
proof at two lengths, for a paper:

* §2, about one and a half pages, self-contained, for a supplement;
* §3, about fifteen lines, for the body of an eight-page paper.

Both are LaTeX source in plain mathematics, without macros of a class; they use `\mathrm{src}`,
`\mathrm{dst}`, `\mathrm{dep}`, `\mathrm{arr}` for the origin, destination, departure and arrival of
a leg, $h_z(a, b)$ for the duration of a way and $w_z = d_z + \bar d_z$, as Definition 5.23 of the
note. Neither adds a statement: every sentence is a sentence of the proof of the note, and §4 gives,
for each paragraph, the step of the note and the Lean declarations. The statements are those of the
note, word for word; the proof of part (a) (a configuration is flown by a plan) is short in both.

## 1. The picture in words

For a reader who knows role configurations and templates.

**The word.** A thread is not a thread of execution. It is an alternating path of empty seats: in
the time-expanded flow of the passengers it is a path of the residual graph, and the flights it
rides are deadhead legs that form a return route from $C_G$ to $C_I$. Say so at the first use.

**Against the earlier parametrization.** In the parametrization of the earlier papers (EvoCOP 2015
and arXiv:2304.14659, as the note recalls them in "The per-PPP greedy of both papers", §4) a plan
has $t$ eastbound and $t - p$ westbound landings, $2t - p$ in all, and a westbound landing is a
return route through one city: flown by one plane it is a crossing $\bar A$, and shared by two
planes at the city it is a drop-off $B$ and a pick-up $\bar B$ there (the types of §3 of the note).
A thread configuration differs by its return routes through several cities and its ways between two
cities, and by its timetable in place of a sum of durations for each plane: a plane may have to wait
(harmful waiting, Proposition 5.7 and Example 5.20 of the note).

**What a thread is, on legs.** Take a plan and keep its legs, each with its plane and its place on
that plane. "The next leg of the plane" is a partial injection on the legs. A *stop* is a leg that
has a next leg: a plane lands by it and leaves by the next one. A *thread* is the path of an empty
seat from $C_G$ to $C_I$. It is a list
of stops. From a stop $x$, whose plane leaves by the leg $o$, the thread goes on in one of two
ways. Either $o$ is flown empty, and the thread *flies* $o$: the next stop is $o$. Or $o$ carries a
passenger, who was brought to that city by another leg $y$ and waited for $o$: the thread *waits
back* to the stop $y$. A thread is not read in one direction of time: it moves forward in time while
it flies a leg, and at a wait back it jumps back in time by the time the passenger waited, from the
departure of $o$ to the arrival of $y$. The legs that a thread flies, read in the order of the
thread, go from $C_G$ to $C_I$: this is a return route, flown piece by piece, by any planes, in any
order in time such that each piece leaves no later than the previous one arrives. When one plane
flies a whole return route (it lands in $C_G$, flies $C_G \to a \to C_I$ empty, and then carries
another passenger), the thread only moves forward in time. A plan with $p$ planes and $p + r$
passengers has $r$ threads without common stop: follow, from the last leg of each passenger, the leg before it in the passenger's
journey or the empty next leg of the plane; of the $p + r$ lists obtained, at most $p$ end at the
last leg of a plane, and the others end where a plane leaves $C_I$. A thread
configuration is what remains when one forgets everything except the return routes, which plane
flies which of their flights, and in which order.

**The three moves.** The threads of an arbitrary plan may pass twice through one city. Three moves
remove this.

1. *Shortcut back.* The thread is at a stop $x$, goes elsewhere, and comes back to a stop $y$ in the
   city where the plane of $x$ leaves, with $y$ arriving before that plane leaves. Then the thread can
   wait back from $x$ to $y$ at once: delete the stops between them. No plane changes.
2. *Forward loop.* The thread is at a stop $x$ and later at a stop $y$ in the same city, and the plane
   of $y$ leaves after $x$ arrives. Then the plane of $x$ can leave by the leg by which the plane of
   $y$ left: contract the steps from $x$ to $y$ one after the other. Each contraction gives the next
   leg of the second stop to the first, and either drops a leg that the thread flew or exchanges the
   continuations of two planes at a city where both are on the ground. The planes fly fewer legs or
   the same ones.
3. *Delay.* The thread flies two consecutive legs $b$, $c$ of one plane, and the plane waits between
   them. Fly $b$ later, so that it arrives when $c$ leaves.

**Why the measure decreases.** The triple (number of legs that the planes fly, number of stops of
the threads, total earliness of the departures $\sum (M - \mathrm{dep})$) decreases in the
lexicographic order: a shortcut keeps the legs and deletes stops; a forward loop loses legs or keeps
them, and deletes at least one stop; a delay keeps both and makes one leg leave later.

**Where the triangle inequality enters.** Nowhere on the threads. No part of a thread is replaced by
a direct flight: when no move applies, the legs that a thread flies already visit distinct cities.
The inequality is used once, when the configuration is read: between two flights of the routes, a
plane has flown some route from $a$ to $b$, and the configuration replaces it by the direct flight,
or by $C_I \to z \to C_G$ for the city $z$ of its first landing. Under (AΔ) this is no longer.

**Why the landings only decrease.** A shortcut and a delay keep the legs and their destinations. A
forward loop keeps the legs and stops flying some of them. In the configuration every landing is the
landing of a leg that a plane still flies, and different landings come from different legs.

**Flights of at least 1.** A plan may fly from a city to itself, and such a flight may last 0. These
legs are deleted first. Then every leg takes time, which is what excludes a closed chain of legs and
a flight between two stops of a thread in one city.

## 2. The proof for a supplement (about one and a half pages)

```latex
\paragraph{Notation.}
A leg $x$ has an origin $\mathrm{src}(x)$, a destination $\mathrm{dst}(x)$, a departure
$\mathrm{dep}(x)$ and an arrival $\mathrm{arr}(x)$. For a partial injection $f$ on a finite set, a
\emph{source} is an element that is not a value of $f$, a \emph{sink} an element where $f$ is not
defined; the \emph{track} $s, f(s), f(f(s)), \dots$ of a source $s$ has no repetition and ends at a
sink, and the tracks of two sources are disjoint.

\paragraph{Proof of (a).}
Let the plane of a block $(f_1, \dots, f_j)$ fly its ways and its flights at the times of the
timetable, each way as soon as it can; a way from $a$ to $b$ is no leg if $a = b$, the direct flight
if there is one, and $C_I \to z \to C_G$ otherwise. A flight of a route never leaves $C_I$ and never
arrives in $C_G$, so these are the only cases, and by the block inequalities the plane flies a route
of flights from $C_I$ at time $0$ to $C_G$, with the landings and the arrival of the configuration.
The flights of the routes are flown empty. Define $\nu$ on the ways: if the flight after a way $W$
is $e^k_{i+1}$ with $i \ge 1$, then $\nu(W)$ is the way after $e^k_i$. Every flight is at one place of
one block, so $\nu$ is a partial injection. If $\nu(W) = W'$, then $W'$ begins where $W$ ends, and
$\mathrm{dep}(e^k_{i+1}) \le \mathrm{dep}(e^k_i) + \ell^k_i$ says that it begins after $W$ is over. A
way that is a sink of $\nu$ ends in $C_G$. The first way of every plane and the way after the last
flight of every route are $p + r$ sources, all beginning in $C_I$: the ways on the track of the
$\pi$-th of them carry passenger $\pi$, from $C_I$ to $C_G$, and the other ways are flown empty.

\paragraph{Proof of (b).}
Let $P$ be a feasible plan with $p$ planes and $p + r$ passengers, of makespan $M$.

\emph{Step 0.} Deleting the legs from a location to itself leaves a feasible plan that ends no later
and lands among the landings of $P$. So we assume that $P$ has none; then every leg has
$\mathrm{dep} < \mathrm{arr}$.

\emph{Step 1: thread systems.} A \emph{system} is a finite family of legs, some of them \emph{live},
a partial injection $\nu$ on it (the \emph{next leg}), $p$ \emph{first legs}, and $r$ lists of legs
(the \emph{threads}). A \emph{stop} is a leg with a next leg. A \emph{step} from a stop $x$, with
next leg $o$, to a stop $y$ is a \emph{flight step}, $y = o$, or a \emph{wait back},
$\mathrm{dst}(y) = \mathrm{src}(o)$ and $\mathrm{arr}(y) \le \mathrm{dep}(o)$. The system is
\emph{sound} if: every live leg is a flight with $\mathrm{dep} < \mathrm{arr} \le M$; $\nu$ joins live
legs, a live leg without next leg arrives in $C_G$, and the live sources of $\nu$ are the first
legs, which leave $C_I$; a leg with next leg $o$ arrives where $o$ leaves, no later than $o$ leaves;
and each thread is a list of stops, consecutive ones joined by a step, the first arriving in $C_G$
and the next leg of the last leaving $C_I$, with no leg twice in the $r$ threads together. Arrivals
increase along $\nu$, so the live legs are exactly the legs of $p$ routes from $C_I$ to $C_G$, the
tracks of the first legs. The \emph{flown legs} of a thread are its elements that are the next leg
of the element before them.

\emph{Step 2: the threads of $P$.} The legs of $P$, all live, with $\nu$ the next leg on the plane,
carry $r$ threads that make a sound system. Every passenger has a chain of legs that carry it, from
$C_I$ to $C_G$, each leaving the central city where the previous one arrives, no earlier; the chains
are disjoint. For a leg $x$ with next leg $o$ let $\psi(x) = o$ if $o$ is in no chain, and let
$\psi(x)$ be the leg before $o$ in its chain if there is one. Then $\psi$ is a partial injection,
$\psi(x) = y$ is a step from $x$ to $y$, the last leg of every chain is a source, and a sink of $\psi$
is the last leg of a plane or a leg whose next leg is the first of a chain, hence leaves $C_I$. The
$p + r$ tracks from the last legs of the chains are disjoint and end at different sinks, at most $p$
of which are last legs of planes: $r$ of the tracks are threads.

\emph{Step 3: three moves.} Each keeps a sound system with $r$ threads and adds no landing. Write
a thread as $A, x, Q, y, B$, with $o$, $o'$ the next legs of $x$, $y$.
(i) \emph{Shortcut back.} If $\mathrm{dst}(y) = \mathrm{src}(o)$ and $\mathrm{arr}(y) \le
\mathrm{dep}(o)$, delete $Q$: the step from $x$ to $y$ is a wait back.
(ii) \emph{Forward loop.} The \emph{contraction} of a step from $x$ to $y$ makes $o'$ the next leg of
$x$; after a flight step, $y$ is no longer live; after a wait back, $o$ becomes the next leg of $y$;
and $y$ leaves its thread. Whether there is a step from $u$ to $v$ does not depend on the next leg of
$v$, so the threads remain threads, the step out of $x$ being the old step out of $y$; and a leg still
arrives where its next leg leaves, no later, except possibly $x$. If $\mathrm{dst}(y) =
\mathrm{dst}(x)$ and $\mathrm{arr}(x) \le \mathrm{dep}(o')$, contract the steps from $x$ to the
elements of $Q$ and then to $y$, one after the other: at the end the next leg of $x$ is $o'$, which
leaves where $x$ arrives, no earlier, and the system is sound.
(iii) \emph{Delay.} If the thread contains $a, b, c$ in a row with $b = \nu(a)$, $c = \nu(b)$ and
$\mathrm{arr}(b) < \mathrm{dep}(c)$, fly $b$ later, so as to arrive at $\mathrm{dep}(c)$. No wait
back looks at the arrival of $b$, which is entered by a flight step and is in no other thread.
The triple (number of live legs, number of elements of the threads, $\sum_x (M - \mathrm{dep}(x))$
over the live legs) decreases in the lexicographic order under (i) with $Q \ne \emptyset$, (ii) and
(iii), so we reach a sound system in which none of them applies.

\emph{Step 4: the normal form.} In such a system let $x$ come before $y$ in a thread, with
$\mathrm{dst}(x) = \mathrm{dst}(y)$. As (ii) does not apply, $\mathrm{dep}(o') < \mathrm{arr}(x)$.
If a stop lay between them, (i) would not apply either and
$\mathrm{arr}(y) \le \mathrm{dep}(o') < \mathrm{arr}(x) \le \mathrm{dep}(o) < \mathrm{arr}(y)$. If
$y = o$, then $\mathrm{arr}(x) \le \mathrm{dep}(y) < \mathrm{arr}(y) \le \mathrm{dep}(o') <
\mathrm{arr}(x)$. So $y$ follows $x$ by a wait back. A wait back keeps the location. Hence the flown
legs $f_1, \dots, f_q$ of a thread arrive at distinct locations, none at $C_G$; $f_1$ leaves $C_G$,
$f_q$ arrives in $C_I$, and $f_{i+1}$ leaves where $f_i$ arrives: they are the flights of a return
route through distinct cities, at least one since no flight joins the hubs. Between $f_i$ and
$f_{i+1}$ the thread makes no wait back, and $\mathrm{dep}(f_{i+1}) \le \mathrm{arr}(f_i)$ as (iii)
does not apply, or one, and $\mathrm{dep}(f_{i+1}) < \mathrm{arr}(f_i)$ by the above.

\emph{Step 5: a way is a shortest route.} Let $G$ be a route of flights from $a \ne C_G$ at time
$\tau$ that ends in $b \ne C_I$ at time $E$, and, if $a = C_I$ and $b = C_G$, let $z$ be the city
where its first leg lands. Under (A$\Delta$), $\tau + h_z(a, b) \le E$. Indeed, for a city $y$, the
duration $\theta_y(x)$ of the flight from $x$ to $y$ ($0$ at $y$) decreases by at most the duration
along a flight, and the duration $\theta'_y(x)$ of the flight from $y$ to $x$ increases by at most
it. Use $\theta_b$ if $b$ is a city, $\theta'_a$ if $a$ is a city and $b = C_G$, and $\theta'_z$ on
$G$ without its first leg if $a = C_I$ and $b = C_G$. Moreover $G$ has a leg that lands in $b$ if $b
\ne a$ is a city, and its first leg lands in $z$.

\emph{Step 6: the configuration.} The routes are those of Step 4, the flight $e^k_i$ being the
$i$-th flown leg of thread $k$, with its departure. The block of a plane lists the flown legs on its
route, in order; every flown leg is live, hence on one route, once, so the configuration is valid.
The inequalities of the routes are those of Step 4. The flown legs of a plane cut its route into
routes of flights from the end of one to the origin of the next (from $C_I$ before the first, to
$C_G$ after the last); Step 5 gives the block inequalities, with $z$ the first landing of each piece,
and the arrival in $C_G$ by $M$. The landings of the configuration are those of the flown legs and,
for each piece, of one of its legs: different live legs. This proves (b), and the corollary follows
from (a) and (b) since costs are nonnegative.
```

## 3. The sketch for the paper (about fifteen lines)

```latex
\begin{proof}[Proof sketch]
(a) Each plane flies the flights of its block at the times of the timetable and, between them, the
direct flight or $C_I \to z \to C_G$. The passenger who leaves a plane at the origin of $e^k_{i+1}$
boards the plane that lands there with $e^k_i$; the inequality of the routes says that it is there in
time. This is a partial injection on the pieces of the planes' routes between two flights; its
sources are the $p$ first pieces and the $r$ pieces after the last flight of a route, and their
tracks are the routes of $p + r$ passengers.
(b) Keep the legs of the plan, with ``the next leg of the plane'' as a partial injection; legs from a
location to itself are deleted first, so every leg takes time. A \emph{stop} is a leg $x$ with a next
leg $o$. A \emph{thread} (an alternating path of empty seats, whose flights are deadhead legs) is a
list of stops from $C_G$ to $C_I$ in which each stop $x$ is followed by
$o$ (the thread \emph{flies} $o$, which is empty) or by a stop $y$ that arrives where $o$ leaves, no
later (it \emph{waits back}: the passenger of $o$ came by $y$). Following, from the last leg of every
passenger, the leg before in its chain or the empty next leg of the plane gives $p + r$ disjoint
lists, of which at most $p$ end at the last leg of a plane: the other $r$ are threads without common
stop. Three moves keep such a system, its makespan and, up to deletions, its landings: if a thread
returns to the city of a stop $x$ early enough to wait for the plane of $x$, delete the stops in
between; if it returns to that city at a stop whose plane leaves after $x$ arrives, let the plane of
$x$ take over that departure, the planes in between exchanging their continuations; if a plane waits
between two legs that a thread flies, delay the first. The triple (legs flown, stops, total earliness
of departures) decreases lexicographically. When no move applies, two stops of a thread in one city
are joined by a single wait back, so the legs that a thread flies form a return route through
distinct cities, each leaving no later than the previous one arrives: the routes, blocks and
timetable of a thread configuration. The triangle inequality is used only now: what a plane flew
between two of these legs lasts at least the direct flight, or $w_z$ for its first landing $z$ from
$C_I$ to $C_G$, and contains the landing that replaces it.
\end{proof}
```

## 4. Paragraphs, steps of the note, Lean declarations

| §2 | §3 | Note (Theorem 5.24) | Lean (`lean/ZenoFront/Threads/`) |
|---|---|---|---|
| Proof of (a) | (a) | A1, A2, A3 | `ThreadConfig.Valid.planeFeasible_plan`, `ThreadConfig.Valid.next`, `ThreadConfig.Valid.pax_plan`, `ThreadConfig.exists_plan` |
| Step 0 | "deleted first" | B0 | `Feasible.dropLoops` |
| Step 1 | "stop", "thread" | B1 | `ThreadSys`, `ThreadSys.Step`, `ThreadSys.OK`, `ThreadSys.OK.onTrack`, `ThreadSys.OK.isRoute_track` |
| Step 2 | "$p + r$ disjoint lists" | B2 | `threadNext`, `exists_threads_of_chains`, `Feasible.exists_threadSys` |
| Step 3 (i) | first move | B3 (i) | `ThreadSys.OK.shortcut` |
| Step 3 (ii) | second move | B3 (ii) | `ThreadSys.contract`, `ThreadSys.Base.contract`, `ThreadSys.linkedAt_contract`, `ThreadSys.Base.contract_loop`, `ThreadSys.OK.loop` |
| Step 3 (iii) | third move | B3 (iii) | `ThreadSys.OK.delay` |
| Step 3, the triple | "decreases" | B4 | `ThreadSys.Normal`, `ThreadSys.OK.exists_normal` |
| Step 4 | "When no move applies" | B5 | `ThreadSys.OK.adjacent_of_dst_eq`, `ThreadSys.OK.flown_spec` |
| Step 5 | "The triangle inequality" | B6 | `Network.ATri.hop_add_le_endTime`, `hopLandings_le_routeLandings` |
| Step 6 | "routes, blocks and timetable" | B7, end of (b) | `exists_via_of_isRoute`, `ThreadSys.OK.exists_threadConfig`, `Feasible.exists_threadConfig` |
| last sentence | — | Corollary 5.25 | `minimal_achievable_iff_threadPoints`, `isParetoFront_achievable_iff_threadPoints` |

What the two versions leave out, and the note has: the check that a contraction keeps each condition
of a sound system (the note's B3 (ii)); the proof that the last flown leg arrives in $C_I$ and the
first leaves $C_G$ (B5); the correspondence between flights and flown legs (B7); the routine facts on
lists that the note lists under "Left to Lean".
