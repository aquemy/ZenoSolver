# Connected flow configurations: exact for one plane, and for two under (A1-NS); false in general

*Working paper.* It studies the relaxation $R_{te}$ that keeps the planes' walks and forgets when the
passengers travel, and the conjecture that $R_{te}(M) = F(M)$ on every non-symmetric clique within the
triangle inequality (AΔ). **The conjecture is false** (§6): on an instance with two cities, five planes and
eleven passengers that satisfies (AΔ), (A1-NS) and alignment, $R_{te}(14) = 5 < 6 = F(14)$
(Example 6.1); the timing study of 30 November 2026, whose instances had at most eight passengers, had
seen none. What is proved (§§2–5) is the conjecture for one plane on every instance, and for two planes
when the central flights are useless ((A1-NS)), together with "no harmful waiting" for two planes on every
instance. §7 gives an exact form of $F$ in the same terms, which says what $R_{te}$ forgets, and the precise
gap. Corollary 5.5 (with Lemma 5.1) and the scheduled-configuration part of Example 6.1 are
machine-checked, as Corollary 5.19 and Example 5.20 of the note; nothing else here is, and §10 is a
plan for the rest. Definitions, lemmas and numbers of
`doc/theory/exact-front.md` (revision 3) are cited as "the note", those of
`doc/theory/aligned-conjecture.md` as "the aligned paper".

## 0. Statement and summary

The model is that of the note: instances (Definition 1.1, a complete directed central table with its
diagonal), plans, feasibility, cost and makespan (Definition 1.2), role configurations, scheduled
configurations and the template value $M_{\rm tmpl}$ (Definitions 5.1 and 5.2), templates (Lemma 5.5).
Locations are $C_I$, the central cities $1, \dots, n$ and $C_G$; $\mathrm{dur}(a, b)$ is the duration of
the flight from $a$ to $b$. A *passenger arc* is a flight that neither arrives in $C_I$ nor leaves $C_G$.

**Definition 0.1 (connected flow configuration).** Fix $M \in \mathbb N$. A *connected flow configuration
within $M$* consists of

1. for every plane $k$, a multiset $Y_k$ of flights that is balanced from $C_I$ to $C_G$ (at $C_I$ one
   more flight leaves than arrives, at $C_G$ one more arrives than leaves, elsewhere as many arrive as
   leave), whose support is connected, and whose total duration $\mathrm{dur}(Y_k)$ is at most $M$ — so
   $Y_k$ is the multiset of flights of an Euler trail from $C_I$ to $C_G$;
2. a *passenger flow*: natural numbers $z(a)$ on the passenger arcs, with $t$ more units leaving $C_I$
   than arriving, $t$ more arriving in $C_G$ than leaving, conservation elsewhere, and $z(a) \le \sum_k
   Y_k(a)$ for every passenger arc $a$.

Its *cost* is $\sum_k \sum_{a \in Y_k} c(\text{head of } a)$, landings in hubs being free. $R_{te}(M)$ is
the least cost of a connected flow configuration within $M$ ($\infty$ if there is none), and $F(M)$ the
least cost of a feasible plan of makespan at most $M$.

**Lemma 0.2 (domination).** Every feasible plan of cost $C$ and makespan at most $M$ gives a connected
flow configuration within $M$ of cost $C$. Hence $R_{te}(M) \le F(M)$.

*Proof.* Let $Y_k$ be the multiset of the flights of the legs of plane $k$. They form a route from $C_I$
to $C_G$ (Definition 1.2, item 2), so $Y_k$ is balanced and its support connected; the legs follow one
another from time 0, so $\mathrm{dur}(Y_k)$ is at most the plane's end time, at most $M$. The cost is
$C$. By Lemma 3.2(a) of the note every passenger rides a chain: legs that carry it, the first leaving
$C_I$, each later one leaving where the previous one arrives, all landing in central cities but the last,
which arrives in $C_G$. No leg of a chain arrives in $C_I$, and none leaves $C_G$ (only the last arrives
there), so a chain uses passenger arcs only. Let $z(a)$ be the number of legs on flight $a$ that lie in a
chain. A chain is a walk from $C_I$ to $C_G$, so $z$ has the balances of item 2; a leg carries at most one
passenger and lies in at most one chain, so $z(a) \le \sum_k Y_k(a)$. $\square$

**Definition 0.3 (timetable).** A *timetable* of a connected flow configuration within $M$ is a feasible
plan of makespan at most $M$ in which plane $k$ flies exactly the multiset $Y_k$. It is *along $z$* if
moreover every flight $a$ carries at most $z(a)$ passengers. A configuration with a timetable has cost
$\ge F(M)$; so if every configuration of least cost has one, $F(M) = R_{te}(M)$.

**The conjecture.** (C): on a non-symmetric clique within (AΔ), with $1 \le p \le t$, $F(M) =
R_{te}(M)$ for every $M$. Its *strong forms*: (SF) every connected flow configuration within $M$ has a
timetable; (SF-z) it has one along $z$.

**Summary.** Hypotheses: (AΔ) the triangle inequality; (SH) every hub flight is a shortest route; (T) the
hub triangles (Definition 1.8 of the note); (Φ) $|d_x - \bar d_x| \le \min_y (d_y + \bar d_y)$ for every
city $x$; (A1-NS) of the note.

| Result | Hypotheses | Status |
|---|---|---|
| Lemma 2.1: (AΔ) iff every flight between two different locations is a shortest route | — | proved |
| Lemma 2.2: (SH) iff (T) and (Φ) | — | proved |
| Theorem 3.1: one plane, (SF-z) holds; $F = R_{te}$ | $p = 1 \le t$, any instance | proved |
| Lemma 4.1: central legs replaced by hub detours | (A1-NS) | proved |
| Theorem 5.2: two planes, hub flights only, (SF-z) holds | $p \le 2$, any instance | proved |
| Corollary 5.4: $F = R_{te}$ | (A1-NS), $p \le 2$, $p \le t$ | proved |
| Corollary 5.5: no harmful waiting with two planes | $p \le 2$, any instance | machine-checked (the note's Corollary 5.19) |
| Proposition 5.6: no harmful waiting with one pick-up (or one drop-off) per plane | (Φ) | proved (revision 2's Corollary 6.4) |
| Proposition 7.1: $F$ is $R_{te}$ with the hand-over precedences | any instance | proved |
| Proposition 7.2: under (A1-NS), $R_{te}$ is the role-load bound | (A1-NS), $p \le t$ | proved |
| (C), (SF), and "no harmful waiting" under (Φ) | (AΔ), (A1-NS), aligned, (Φ) | **false**: Example 6.1 ($p = 5$), proved by enumeration ("no harmful waiting" and $F(14) = 6$ machine-checked: the note's Example 5.20); Example 6.2 ($n = 6$) by two solvers |
| (SF) for two planes | (SH), (A1-NS), $p = 2$ | false: Example 6.4, by hand (central flights; (AΔ) violated; $F = R_{te}$ holds there by Corollary 5.4) |
| (SF-z) | (AΔ), $p = 3$ | false: Example 6.6, by CP-SAT only |
| (C) with (T) only, without (Φ) | (T), (A1-NS) | false: Example 6.3 ($p = 3$), proved by enumeration |
| (C) for $p = 2$ on every instance | — | open (Conjecture 7.3); no counterexample on 120 instances with arbitrary tables (3,776 levels) |
| one central flight per segment suffices under (AΔ) | (AΔ) | false: Example 6.7, by CP-SAT only |

## 1. Two facts about timetables

A timetable is a feasible plan, so Lemma 1.3 of the note (rounding) and its integrality apply. Two
observations are used throughout.

* *Planes that are as long as $M$ do not wait.* If $\mathrm{dur}(Y_k) = M$, plane $k$ flies its trail
  without waiting, from time 0.
* *A connected multiset is an Euler trail.* A balanced multiset with connected support is the multiset
  of the flights of a walk from $C_I$ to $C_G$ that uses every flight once (Euler); conversely every walk
  from $C_I$ to $C_G$ gives one.
* *Diagonal flights do not matter.* A leg $i \to i$ can be deleted from a feasible plan (its plane, and the
  passenger it carries if any, wait in $i$ instead; such a leg is never a first or a last leg), and a flight
  $i \to i$ from a connected flow configuration (balances are kept, connectedness too since a city of the
  support has another flight, and $z(i \to i)$ can be set to 0); both lower the cost by $c_i$. So $F$ and
  $R_{te}$ do not depend on the diagonal of the central table. In particular a result of the note that
  assumes (A1-NS), which includes $i = j$, applies to an instance whose off-diagonal table satisfies
  (A1-NS): change the diagonal to one that satisfies it, apply the result, and change it back. Likewise
  the solvers of `flowplan.py` and the script's model of $R_{te}$, which read symmetric tables with
  positive off-diagonal durations and no diagonal, compute $F$ and $R_{te}$ of such instances with any
  diagonal.

## 2. Shortest routes

**Lemma 2.1 (triangles and shortest routes).** On every instance, (AΔ) holds iff every flight between two
different locations is a shortest route between them: $\mathrm{dur}(a, b) \le$ the duration of every
walk from $a$ to $b$, for $a \ne b$.

*Proof.* If every such flight is a shortest route, (AΔ) holds: for $a \ne b$ and flights $a \to x$, $x
\to b$, $a \to b$, the walk $a, x, b$ lasts at least $\mathrm{dur}(a, b)$. Conversely assume (AΔ), let $a
\ne b$ be joined by a flight and $v_0 = a, v_1, \dots, v_m = b$ a walk; we show $\mathrm{dur}(a, b) \le$
its duration by induction on $m$. For $m = 1$ the walk is the flight. Let $m \ge 2$. If some $i \in \{1,
\dots, m-1\}$ has $\{v_{i-1}, v_{i+1}\} \ne \{C_I, C_G\}$, then either $v_{i-1} = v_{i+1}$, and deleting
$v_i, v_{i+1}$ gives a walk from $a$ to $b$ with two flights fewer and no longer (durations are natural
numbers), or $v_{i-1} \ne v_{i+1}$ are joined by a flight (only $C_I$ and $C_G$ are not), and (AΔ) for
$(v_{i-1}, v_i, v_{i+1})$ lets us replace the two flights by one, no longer. Either way the induction
hypothesis applies. Otherwise $\{v_{i-1}, v_{i+1}\} = \{C_I, C_G\}$ for every such $i$. For $m = 2$ this
says $\{a, b\} = \{C_I, C_G\}$, but $a$ and $b$ are joined by a flight. For $m \ge 3$, $i = 1$ and $i = 2$
give $v_0, v_1 \in \{C_I, C_G\}$, and the flight $v_0 \to v_1$ would join two hubs or a hub to itself,
which no flight does. $\square$

The diagonal flights $i \to i$ are not constrained by (AΔ) and need not be shortest routes (the empty walk
lasts 0). In particular (AΔ) implies (SH): *every hub flight is a shortest route, in both directions*:
$d_x$ is the least duration of a walk from $C_I$ to $x$ and of one from $x$ to $C_I$, $\bar d_x$ likewise
with $C_G$.

**Lemma 2.2 (the hub flights).** Let $\Phi = \min_y (d_y + \bar d_y)$ and let (Φ) be the condition
$$d_x \le \bar d_x + \Phi \quad\text{and}\quad \bar d_x \le d_x + \Phi \qquad\text{for every central city
} x. \tag{Φ}$$
Then (SH) holds iff (T) and (Φ) hold.

*Proof.* (SH) implies (T): each inequality of (T) compares a hub flight with a walk of two flights ($C_I
\to i \to j$ against $C_I \to j$, $i \to j \to C_I$ against $i \to C_I$, and the same with $C_G$). (SH)
implies (Φ): the walks $C_I \to y \to C_G \to x$ and $x \to C_I \to y \to C_G$ last $d_y + \bar d_y + \bar
d_x$ and $d_x + d_y + \bar d_y$. Conversely assume (T) and (Φ). Give $C_I$ the value 0, every city $y$ the
value $d_y$ and $C_G$ the value $\Phi$. Along every flight $a \to b$ the value at $b$ is at most the value
at $a$ plus $\mathrm{dur}(a, b)$: for $C_I \to y$ and $y \to C_I$ trivially; for $y \to y'$ by (T),
$d_{y'} \le d_y + d_c(y, y')$; for $y \to C_G$ because $\Phi \le d_y + \bar d_y$; for $C_G \to y$ by (Φ),
$d_y \le \Phi + \bar d_y$. Summing along a walk from $C_I$ to $x$, it lasts at least $d_x$. For walks from
$x$ to $C_I$ use the values $d_y$ at $y$, 0 at $C_I$, $\Phi$ at $C_G$ as a lower bound on the time still
needed: along $a \to b$, value at $a \le \mathrm{dur}(a, b) + $ value at $b$, by (T) ($d_y \le d_c(y, y')
+ d_{y'}$), by $\Phi \le \bar d_y + d_y$ for $C_G \to y$, and by (Φ) for $y \to C_G$ ($d_y \le \bar d_y +
\Phi$). The case of $C_G$ is the same with $d$ and $\bar d$ exchanged. $\square$

(Φ) is the hypothesis (AΔ-path) of revision 2 of the note (both of its inequalities), which revision 3
removed. It says that a hub flight is no longer than the detour through the other hub. Proposition 5.7 of
the note violates $d_x \le \bar d_x + \Phi$ ($19 > 11 + 6$) and satisfies $\bar d_x \le d_x + \Phi$; it
satisfies (T) when $d_c(1, 2), d_c(2, 1) \ge 16$ ((A1-NS) allows 14 and 15). (Φ) and (A1-NS) are
independent: Example 6.3 has (A1-NS) without (Φ), Example 6.6 (Φ) without (A1-NS).

## 3. One plane

**Theorem 3.1 (one plane).** Let $p = 1 \le t$. On every instance (any central table, zero durations
allowed), every connected flow configuration within $M$ has a timetable along $z$ in which every
passenger stays on the plane from $C_I$ to $C_G$, apart from waits in cities while the plane flies a closed
walk. Hence $F(M) = R_{te}(M)$ for $p = 1$.

*Proof.* Write $Y = Y_1$. Decompose $z$ into $t$ paths from $C_I$ to $C_G$ and closed walks, and drop the
closed walks; the paths $P_1, \dots, P_t$ use passenger arcs only, so their inner vertices are central
cities. Since $\sum_i P_i \le z \le Y$ as multisets of flights, $R = Y - \sum_i P_i$ is a multiset of
flights. At $C_I$ it has $1 - t$ more flights leaving than arriving, at $C_G$ $t - 1$ more leaving than
arriving, and it is balanced elsewhere; so it decomposes into $t - 1$ walks $Q_1, \dots, Q_{t-1}$ from
$C_G$ to $C_I$ and closed walks $K_1, \dots, K_r$. The walk $W = P_1 Q_1 P_2 Q_2 \cdots Q_{t-1} P_t$ goes
from $C_I$ to $C_G$ ($t \ge p = 1$). While closed walks remain, one of them shares a location with $W$:
otherwise the flights of $W$ and those of the remaining closed walks, which together are $Y$, would have
no location in common, against the connectedness of $Y$. Rotate it to start there and insert it into $W$
at an occurrence of that location. At the end $W$ is a walk from $C_I$ to $C_G$ that flies $Y$.

The plane flies $W$ from time 0 without waiting and ends at $\mathrm{dur}(Y) \le M$. Passenger $i$ waits in
$C_I$, boards the first flight of $P_i$ and rides the flights of $P_i$ in their order in $W$; between two of
them the plane may fly an inserted closed walk, during which the passenger waits in the city (a central
city, as it is inside $P_i$). The legs that carry passenger $i$ are those of $P_i$, a route from $C_I$ at
time 0 ending in $C_G$; different passengers use different legs. So the plan is feasible, its cost is the
landing cost of $Y$, its makespan at most $M$, and flight $a$ carries $\sum_i P_i(a) \le z(a)$
passengers. $\square$

The timing study also used the relaxation $R$ that drops the connectedness of item 1. For $p = 1$ it
changes nothing: a component of the support of $Y$ that does not contain $C_I$ is balanced, carries no
passenger and can be deleted. With several planes $R$ can be smaller than $R_{te}$ (the study's "plane"
class).

## 4. Central legs under (A1-NS)

**Lemma 4.1 (hub detours).** Assume (A1-NS) for $i \ne j$. In a connected flow configuration within $M$,
delete the diagonal flights (§1), then replace in every $Y_k$ each central flight $i \to j$, $i \ne j$, by
the two flights $i \to h \to j$, with $h = C_I$ if $d_i + d_j \le \bar d_i + \bar d_j$ and $h = C_G$
otherwise. With a suitable passenger flow, the result is a connected flow configuration within $M$, of no
larger cost, that uses hub flights only.

*Proof.* The deletion is §1. The detour lasts $\min(d_i + d_j, \bar d_i + \bar d_j) \le d_c(i, j)$ by
(A1-NS), so no duration increases. It lands in $h$, free, and in $j$, as the flight did: the cost is
unchanged. Balances are
unchanged, and $i$ and $j$ stay connected through $h$, which lies in the support (it is used). Passengers:
decompose $z$ into $t$ paths from $C_I$ to $C_G$ (dropping closed walks). Every central flight of a path is
replaced through $C_I$ (an *$I$-flight*) or through $C_G$ (a *$G$-flight*). If the path $C_I \to v_1 \to
\dots \to v_m \to C_G$ has a $G$-flight, let $v_k \to v_{k+1}$ be the first one and send the passenger
$C_I \to v_k \to C_G$: the first leg is the half $C_I \to v_k$ of the last $I$-flight before position $k$,
or the path's own first flight if there is none (then no central flight precedes position $k$, so $v_1 =
v_k$; likewise, after the last $I$-flight $v_{k_0} \to v_{k_0+1}$ no central flight precedes position $k$,
so $v_{k_0+1} = v_k$); the second leg is the half $v_k \to C_G$ of the $G$-flight. If the path has no
$G$-flight, send the passenger $C_I \to v_m \to C_G$, with the half $C_I \to v_m$ of its last $I$-flight
(or its own first flight) and its own last flight. Each passenger uses flights of its own path or halves of
its own central flights, so on every flight the new uses are at most the new capacity. $\square$

**Corollary 4.2.** Under (A1-NS), $R_{te}(M)$ is the least cost of a connected flow configuration within
$M$ that uses hub flights only. $\square$

## 5. Two planes

*Vocabulary.* A multiset $Y$ of hub flights that is balanced from $C_I$ to $C_G$ splits into *visits*: at
a city $x$, with $n_{Ix}, n_{xI}, n_{xG}, n_{Gx}$ the numbers of flights $C_I \to x$, $x \to C_I$, $x \to
C_G$, $C_G \to x$ (so $n_{Ix} + n_{Gx} = n_{xI} + n_{xG}$), take $b_x = \min(n_{Ix}, n_{xI})$ *drop-offs*
$C_I \to x \to C_I$, $n_{Ix} - b_x$ *crossings* $C_I \to x \to C_G$, $n_{xI} - b_x$ *returns* $C_G \to x \to
C_I$ and $n_{Gx} - n_{xI} + b_x \ge 0$ *pick-ups* $C_G \to x \to C_G$. Crossings outnumber returns by one
(balance at $C_I$), and the drop-offs, then crossings and returns alternately, then the pick-ups, form a
route from $C_I$ to $C_G$ that flies $Y$. A drop-off at $x$ weighs $2d_x$, a pick-up $2\bar d_x$, a crossing
or return $d_x + \bar d_x$, and $\mathrm{dur}(Y)$ is the sum of the weights. When every $Y_k$ uses hub
flights only, every passenger arc is $C_I \to x$ or $x \to C_G$, and $z(C_I \to x) = z(x \to C_G) =: z_x
\le \min(n_{Ix}, n_{xG})$, the counts taken over all planes. Write $\varepsilon_x = d_x - \bar d_x$.

**Lemma 5.1 (one block).** Let $x_1, \dots, x_m$ be cities (repetitions allowed) with $\varepsilon_{x_1}
\le \dots \le \varepsilon_{x_m}$, $\delta = \sum_i 2d_{x_i}$, $\pi = \sum_i 2\bar d_{x_i}$ and
$$f(j) = \sum_{i < j} 2d_{x_i} + d_{x_j} + \bar d_{x_j} + \sum_{i > j} 2\bar d_{x_i}.$$
Then $f(j) \le \max(\delta, \pi)$ for every $j$.

*Proof.* $f(j+1) - f(j) = \varepsilon_{x_j} + \varepsilon_{x_{j+1}}$, which does not decrease with $j$; so $f$
is convex and its maximum is $f(1) = \pi + \varepsilon_{x_1}$ or $f(m) = \delta - \varepsilon_{x_m}$, where
$\delta - \pi = 2\sum_i \varepsilon_{x_i}$. If $\varepsilon_{x_1} \le 0$, $f(1) \le \pi$. If
$\varepsilon_{x_1} > 0$, every $\varepsilon_{x_i} > 0$ and $f(1) = \delta - 2\sum_i \varepsilon_{x_i} +
\varepsilon_{x_1} \le \delta - \varepsilon_{x_1} < \delta$. Symmetrically $f(m) \le \delta$ if
$\varepsilon_{x_m} \ge 0$, and if $\varepsilon_{x_m} < 0$ every $\varepsilon_{x_i} < 0$ and $f(m) = \pi +
2\sum_i \varepsilon_{x_i} - \varepsilon_{x_m} \le \pi + \varepsilon_{x_m} < \pi$. $\square$

$f(j)$ is the time a passenger needs when one plane flies the drop-offs at $x_1, \dots, x_m$ back to back from
time 0 and another flies the pick-ups at $x_1, \dots, x_m$ back to back up to time $f$: the $j$-th passenger
is dropped at $\sum_{i<j} 2d_{x_i} + d_{x_j}$ and its pick-up leaves $x_j$ at $f - \sum_{i>j} 2\bar d_{x_i} -
\bar d_{x_j}$. The order by $\varepsilon$ makes the two sides meet; no hypothesis on the durations is needed.

**Theorem 5.2 (two planes, hub flights only).** Let $p \le 2$. On every instance (any durations, zero
allowed, any central table), every connected flow configuration within $M$ that uses hub flights only has a
timetable along $z$.

*Proof.* For $p = 1$ this is Theorem 3.1; let $p = 2$, with planes $k$ and $\bar k$. Split $Y_1, Y_2$ into
visits.

*Links.* At a city $x$, let plane $k$ have $B_k$ drop-offs and $\bar B_k$ pick-ups there. Plane $k$ gets
$s_k = \min(B_k, \bar B_k)$ *self links*; with $r_k = B_k - s_k$ and $q_k = \bar B_k - s_k$ (one of them
is 0), there are $\min(r_1, q_2)$ *cross links* from plane 1 to plane 2 and $\min(r_2, q_1)$ from plane 2 to
plane 1. In every case the number of links at $x$ is $\min(B_1 + B_2, \bar B_1 + \bar B_2)$ (if $r_1 > 0$,
then $q_1 = 0$; either $r_2 > 0$, $q_2 = 0$ and every pick-up is self-linked, or $r_2 = 0$ and $s_1 + s_2 +
\min(r_1, q_2) = \min(B_1 + B_2, \bar B_1 + \bar B_2)$; the other cases are symmetric). A link is a
drop-off and a pick-up at the same city, the crossings carry one passenger each, so the number of
passengers through $x$ is the number of crossings at $x$ plus the links, that is $\min(n_{Ix}, n_{xG}) \ge
z_x$.

*Routes and times.* Plane $k$ flies, from time 0 and without waiting, its *drop part* — first its cross
drop-offs (those linked to $\bar k$), in nondecreasing order of $(\varepsilon_x, x)$, then its self drop-offs,
then its other drop-offs — and then its crossings and returns alternately. It waits in $C_G$ and flies its
*pick part* — first its unlinked pick-ups, then its self pick-ups, then its cross pick-ups (those linked from
$\bar k$) in nondecreasing order of $(\varepsilon_x, x)$ — without waiting, ending at $M$. As
$\mathrm{dur}(Y_k) \le M$ the pick part starts after the crossings end. This is a route from $C_I$ at time 0
to $C_G$ that flies $Y_k$.

*Passengers.* A crossing carries its passenger $C_I \to x \to C_G$ without waiting. A self link of plane $k$
at $x$: the drop-off lands in $x$ before the drop part ends, which is before the pick part starts, which is
before the pick-up leaves $x$. Cross links from $k$ to $\bar k$: the cross drop-offs of $k$ are at cities
$x_1, \dots, x_m$ sorted by $(\varepsilon_x, x)$, and the cross pick-ups of $\bar k$ are at the same cities,
sorted the same way, so the $j$-th of each is at $x_j$; link them. Plane $k$'s drop part begins with these
drop-offs, so the $j$-th passenger lands in $x_j$ at $\sum_{i<j} 2d_{x_i} + d_{x_j}$; plane $\bar k$'s pick
part ends with these pick-ups, so the $j$-th leaves $x_j$ at $M - \sum_{i>j} 2\bar d_{x_i} - \bar d_{x_j}$.
The first is at most the second iff $f(j) \le M$, and $f(j) \le \max(\delta, \pi)$ by Lemma 5.1, where $\delta
\le \mathrm{dur}(Y_k) \le M$ and $\pi \le \mathrm{dur}(Y_{\bar k}) \le M$. Every passenger's legs form a route
from $C_I$ at time 0 to $C_G$, and different passengers use different legs. Keep $z_x$ of the passengers
through each $x$: $t$ in all, along $z$. $\square$

**Remark 5.3 (one partner).** The proof uses $p = 2$ twice: every plane's cross drop-offs go to a single plane
and its cross pick-ups come from a single plane, and every drop-off or every pick-up of a city is linked, so
that the timetable carries $\min(n_{Ix}, n_{xG})$ passengers through $x$. For any $p$, a configuration of hub
flights whose links can be chosen that way (a plane $k$'s cross links all go to a plane $\sigma(k)$, with
$\sigma$ injective) has a timetable carrying the crossings and those links: the cross block from $k$ to
$\sigma(k)$ starts $k$'s drop part and ends $\sigma(k)$'s pick part, and Lemma 5.1 applies to it.

**Corollary 5.4.** Assume (A1-NS) (for $i \ne j$ suffices, §1) and $1 \le p \le 2$, $p \le t$. Then $F(M) =
R_{te}(M)$ for every $M$. For $p = 1$ (A1-NS) is not needed (Theorem 3.1).

*Proof.* $R_{te} \le F$ by Lemma 0.2. A configuration of cost $R_{te}(M)$ becomes, by Lemma 4.1, one of
hub flights only and no larger cost, which has a timetable by Theorem 5.2. $\square$

**Corollary 5.5 (no harmful waiting with two planes).** On every instance, every role configuration on
$p \le 2$ planes is scheduled by a valid scheduled configuration $S$ with $M_{\rm tmpl}(S) = \max_k
\lambda_k$. Consequently, under (A1-NS), or under (T) on an aligned instance, with $p \le 2$ and $p \le t$,
the front is the Pareto set of $(c(\mathrm{cfg}), \max_k \lambda_k(\mathrm{cfg}))$ over the role
configurations with $2t - p$ landings.

*Proof.* Link the drop-offs and pick-ups as in Theorem 5.2: by balance every drop-off and every pick-up is
linked (if $r_1 > 0$ then $r_2 = 0$ and $r_1 = q_2$). Let $\mathrm{Dr}_k$ list the cross drop-offs of $k$
sorted by $(\varepsilon_x, x)$, then its self drop-offs; $\mathrm{Pk}_k$ its self pick-ups, then its cross
pick-ups sorted by $(\varepsilon_x, x)$; $\mathrm{mate}$ the links. $S$ is valid (Definition 5.2 of the note).
A self link at $x$ has $\mathrm{Pre}_k + d_x + \bar d_x + \mathrm{Suf}_k \le \lambda_k - d_x - \bar d_x$,
since $\mathrm{Pre}_k + 2d_x \le 2\delta(\mathrm{Dr}_k)$ and $\mathrm{Suf}_k + 2\bar d_x \le
2\bar\delta(\mathrm{Pk}_k)$. A cross link has $\mathrm{Pre} + d_x + \bar d_x + \mathrm{Suf} = f(j) \le
\max(\delta, \pi) \le \max(\lambda_k, \lambda_{\bar k})$ by Lemma 5.1. So $M_{\rm tmpl}(S) = \max_k
\lambda_k$, the least possible value. Corollary 5.6 of the note (under (A1-NS)) and Corollary 5.13 (under (T),
aligned) give $\mathcal F = \mathrm{Min}\,\mathcal K$, where the point of a role configuration is its cost and
the least $M_{\rm tmpl}$ of the valid $S$ scheduling it, here $\max_k \lambda_k$. $\square$

**Proposition 5.6 (one pick-up per plane; revision 2's Corollary 6.4).** Assume (Φ). If every plane has
at most one pick-up, or every plane at most one drop-off, every order and every matching of a role
configuration give $M_{\rm tmpl} = \max_k \lambda_k$.

*Proof.* A link from the $j$-th drop-off of $u$ to the only pick-up of $v$, at $x$, has $\mathrm{Suf} = 0$
and $\mathrm{Pre} + d_x + \bar d_x \le 2\delta(\mathrm{Dr}_u) - d_x + \bar d_x \le 2\delta(\mathrm{Dr}_u) +
\Phi \le \lambda_u$, since $u$ has a crossing, of weight at least $\Phi$. With one drop-off per plane,
$\mathrm{Pre} = 0$ and $d_x + \bar d_x + \mathrm{Suf} \le 2\bar\delta(\mathrm{Pk}_v) + d_x - \bar d_x \le
\lambda_v$. $\square$

## 6. Counterexamples

**Example 6.1 (the conjecture is false under (AΔ)).** Take $n = 2$, $d = (2, 1)$, $\bar d = (3, 1)$, $c =
(0, 1)$, $t = 11$, $p = 5$, central flights $d_c(1, 2) = d_c(2, 1) = 3$, $d_c(1, 1) = 4$, $d_c(2, 2) = 2$.
Every triangle holds, so every flight between two different locations is a shortest route (Lemma 2.1);
(A1-NS) holds; the instance is aligned (city 2 is closer to both hubs) and satisfies (Φ) ($\Phi = 2$,
$|\varepsilon_1| = 1$, $\varepsilon_2 = 0$). Then
$$R_{te}(14) = 5 < 6 = F(14).$$

*Proof.* *$R_{te}(14) = 5$.* It is at least 5 by Proposition 7.2: in a role configuration with 17
landings, every landing in city 1 adds 5 to the sum of the loads (a linked drop-off and pick-up weigh $4 +
6$, a crossing 5) and every landing in city 2 adds 2, so with $L_2$ landings in city 2 the loads sum to $85
- 3L_2$; loads at most 14 on five planes give $85 - 3L_2 \le 70$, so the cost $L_2$ is at least 5 (the
script's enumeration agrees). It is at most 5 by this
configuration within 14. Planes 1 and 2 fly three drop-offs at city 1 and a crossing
at city 2 ($12 + 2 = 14$, cost 1 each); planes 3, 4, 5 fly a crossing at city 2 and two pick-ups at city 1
($2 + 12 = 14$, cost 1 each). Passengers: five crossings, and six via city 1 ($C_I \to 1$ on the drop-offs,
$1 \to C_G$ on the pick-ups); every multiset is a route. Cost $2 + 3 = 5$.

*No timetable.* Every plane has duration 14, so none waits. A dropping plane must end with its crossing
(its only flight into $C_G$), so it lands in city 1 at 2, 6 and 10; a picking plane must begin with its
crossing (its only flight leaving $C_I$), so it leaves city 1 for $C_G$ at 5 and 11. The passenger arcs are
$C_I \to x$ and $x \to C_G$. Through city 2 pass at most five passengers (five flights $C_I \to 2$).
Through city 1: the four passengers landing at 6 or 10 need a departure at 11, of which there are three;
so at most $2 + 3 = 5$. In all at most $10 < 11$. The same count shows that the role configuration of
these planes has template value at least 15; the script finds an order with 15.

*$F(14) = 6$.* (A1-NS) holds, so Theorem 5.3 of the note turns every feasible plan of cost $C$ and makespan at
most 14 into a valid scheduled configuration $S$ with $|S| = 2t - p = 17$, $c(S) \le C$ and $M_{\rm tmpl}(S)
\le 14$; and by Lemma 5.5 every such $S$ is the template of a plan of cost $c(S)$ and makespan $M_{\rm
tmpl}(S)$. An exhaustive enumeration (`flow_checks.py examples`: every role configuration with loads at most
14 and cost at most 6, every order, the best matching) finds none of cost at most 5 and one of cost 6 (plane 1
crosses once at city 1 and four times at city 2; planes 2 and 3 cross at 2 and pick up twice at 1; planes 4
and 5 drop off twice at 1 and cross at 1). The exact flow models agree: CP-SAT (`flowplan._solve_cpsat`)
and HiGHS (`flowplan.min_cost`) give $F(13, 14, 15) = 7, 6, 4$, the script's CP-SAT model of $R_{te}$ gives
$7, 5, 4$, and they give the same values with $d_c(1, 2) = d_c(2, 1) = 2$, where (A1-NS) fails and (AΔ), (T)
and alignment hold. $\square$

So harmful waiting — a pick-up that must wait for the passenger it collects — occurs under (AΔ), (A1-NS) and
alignment. The note's Proposition 5.7 shows it on an instance that violates (Φ); revision 2 had conjectured
(Conjecture 6.5) that (Φ), its (AΔ-path), excludes it, and that conjecture was dropped, not refuted (the
instance of its refutation satisfied only the inequality $\bar d_x \le d_x + \Phi$). Example 6.1 refutes it
under its own hypothesis. It also refutes (SF) under (AΔ): the configuration above has no timetable.

**Example 6.2 (a crossed instance with six cities).** The coordinator's batch of 30 November (seed 12)
found $d = (1, 3, 4, 7, 10, 10)$, $\bar d = (5, 7, 4, 9, 6, 7)$, $c = (9, 9, 4, 4, 9, 1)$, $t = 11$, $p
= 5$, a symmetric central table satisfying every triangle (in the order of the cities: $2, 3, 6, 9, 9$;
$3, 4, 7, 7$; $5, 6, 6$; $3, 3$; $1$), with $F(50) = 35 > 32 = R_{te}(50)$ (and $F = R_{te}$ at 49 and
51). The optimal configuration has the same structure: three planes drop off twice in city 6 and cross at
city 3, two planes cross at city 3 and pick up three times in city 6. Re-solved here with HiGHS for $F$
($35$ at $M = 49$ and $50$, $29$ at 51, plans simulated) and CP-SAT for $R_{te}$ ($35, 32, 29$).

*The smallest* (`flow_checks.py waiting`). Among the configurations with $m_D$ planes dropping off $a$ times
in one city and crossing, and $m_P$ planes crossing and picking up $b$ times there ($m_D a = m_P b$), with two
cities, an (AΔ) central flight and durations up to 12, harmful waiting needs $p = 5$ (the least $t$ is 11;
Example 6.1 is the case $m_D = 2$, $a = 3$, $m_P = 3$, $b = 2$ with the least durations). An exhaustive search
of the role configurations over two cities under (Φ), each plane with one crossing at the city of least $d +
\bar d$ (extra or heavier crossings raise the loads and not the link terms, so this loses nothing), found
none with harmful waiting for $p = 3$ (up to three
drop-offs and three pick-ups per plane, durations up to 6: 6,196,068 configurations) and $p = 4$ (up to two,
durations up to 5: 1,892,440). With at most two planes there is none (Corollary 5.5).

**Example 6.3 (three planes, (T) without (Φ)).** $n = 2$, $d = (19, 3)$, $\bar d = (11, 3)$, $c = (1, 5)$,
$t = 5$, $p = 3$, $d_c(1, 2) = d_c(2, 1) = 16$, $d_c(1, 1) = 22$, $d_c(2, 2) = 6$. (T) and (A1-NS) hold, (Φ)
fails ($19 - 11 = 8 > 6$). $R_{te}(50) = 19$, by Proposition 7.2 and the enumeration of role
configurations, attained by: plane 1 crosses at 2 and picks up twice at 1 (load 50, cost 7), planes 2 and 3
drop off at 1 and cross at 2 (load 44, cost 6 each). The least template value of this role configuration is
52. $F(50) = 23$ by Theorem 5.3 of the note and the same enumeration (CP-SAT:
$R_{te}(50) = 19$, $F(50) = 23$). So with (T) alone the conjecture fails already with three planes;
Proposition 5.7 of the note is a four-plane instance of the same kind: with $d_c(1, 2) = d_c(2, 1) = 16$,
which satisfies (T), CP-SAT gives $R_{te}(50) = 30 < 34 = F(50)$ and HiGHS the same $F$ (`flow_checks.py
solvers`, `highs`).

**Example 6.4 ((SF) fails for two planes under (SH) and (A1-NS)).** $n = 3$, $d = (1, 3, 4)$, $\bar d = (1, 3,
2)$, symmetric central flights $d_c(1, 2) = 5$, $d_c(1, 3) = 3$, $d_c(2, 3) = 5$, diagonal $(2, 6, 4)$. Every
hub flight is a shortest route ((T) and (Φ) hold, $\Phi = 2$) and (A1-NS) holds ($5 \ge 4$, $3 \ge 3$, $5 \ge
5$), but (AΔ) fails: $d_c(1, 2) = 5 > d_1 + d_2$. Take $M = 12$, $Y_1 = \{C_I \to 1, C_I \to 1, 1 \to 2, 2 \to
C_I, 1 \to C_G\}$ (duration 11) and $Y_2 = \{C_I \to 1, 1 \to C_G, C_G \to 2, 2 \to 3, 3 \to C_G\}$ (duration
12); they carry 3 passengers statically ($C_I \to 1 \to C_G$ twice, $C_I \to 1 \to 2 \to 3 \to C_G$). There is
no timetable. Each multiset has one Euler trail ($Y_1$: $C_I\,1\,2\, C_I\,1\,C_G$, since $C_G$ has no flight
out; $Y_2$: $C_I\,1\,C_G\,2\,3\,C_G$). Plane 2 cannot wait, so its only flight $2 \to 3$ leaves at 5; plane 1
can wait one unit, so its only flight $1 \to 2$ lands in city 2 at 6 or 7. The only passenger flight into city
3 is $2 \to 3$ and the only one into city 2 is $1 \to 2$, so no passenger reaches $C_G$ through city 3, and at
most two through city 1. The script checks every trail and every wait. By Corollary 5.4, $F = R_{te}$ on this
instance for every cost vector, every $t \ge 2$ and every level: a configuration without timetable can coexist
with $F = R_{te}$, because Lemma 4.1 replaces it by one of no larger cost that has one. Under (AΔ) no
two-plane configuration without timetable has been found (§9).

**Example 6.5 (no fixed order works).** Under (Φ), with three planes and hub flights only, ordering every
plane's drop-offs and pick-ups by one key does not reach $\max_k \lambda_k$ in general, although some order
does: $d = (4, 1)$, $\bar d = (3, 1)$, drop-offs $\{1, 2\}, \{1, 2\}, \emptyset$, pick-ups $\{2\}, \{2\}, \{1,
1\}$, a crossing at city 2 each: by $\varepsilon$, template value 15 against $\max_k\lambda_k = 14$; and $d =
(2, 4)$, $\bar d = (1, 4)$, drop-offs $\emptyset, \{1, 2\}, \{1, 2\}$, pick-ups $\{2, 2\}, \emptyset, \{1,
1\}$, a crossing at city 1 each: by $d$, 20 against 19; and $d = (6, 1, 4)$, $\bar d = (6, 2, 2)$, drop-offs
$\{2, 2, 1\}, \emptyset, \{3\}$, pick-ups $\emptyset, \{1, 3\}, \{2, 2\}$, a crossing at city 2 each (plane 1
drops off for planes 2 and 3): by $\varepsilon$, 20 against 19. In each case another order reaches the largest
load.

**Example 6.6 ((SF-z) fails under (AΔ)).** $d = (1, 11)$, $\bar d = (11, 6)$, $d_c = 10$, $t = 6$, $p = 3$, $M
= 80$; $Y_1 = \{C_I \to 1 \times 3, C_I \to 2, 1 \to 2 \times 2, 1 \to C_G, 2 \to C_I \times 3\}$, $Y_2 =
\{C_I \to 1, C_I \to 2, 1 \to C_I, 1 \to 2 \times 2, 2 \to C_G \times 3, C_G \to 1 \times 2\}$, $Y_3 = \{C_I
\to 1 \times 2, C_I \to 2, 1 \to C_I \times 2, 1 \to 2 \times 2, 2 \to C_G \times 3, C_G \to 1 \times 2\}$,
and $z$ six units along $C_I \to 1 \to 2 \to C_G$. CP-SAT finds no timetable along $z$, and one when the
passengers may use other flights of the planes. Found by sampling (1 configuration in 1,797 on crossed
instances).

**Example 6.7 (one central flight per segment is not enough).** $d = (4, 8, 12)$, $\bar d = (12, 7, 7)$, $c
= (1, 1, 2)$, $t = 5$, $p = 3$, symmetric central table $5, 8, 4$ (pairs 12, 13, 23), satisfying every
triangle. $F(36)$ is infeasible and $F(37) = 10$, and every plan of makespan 37 has a segment with at least
three landings: restricted to segments that are visits, $C_I \to x \to y \to C_G$, $C_G \to x \to y \to C_I$,
or any segment with two landings, the flow model has no plan of makespan 37 or 38. An optimal plan flies the
segment $C_I \to 2 \to 1 \to 2 \to 1 \to C_G$, dropping a passenger in 2, fetching one from 1, bringing it to
2, and returning to 1 for a third.

## 7. What $R_{te}$ forgets, and the gap

**Proposition 7.1 ($F$ with the hand-over precedences).** Call an *ordered configuration* within $M$ a family
of walks $W_1, \dots, W_p$ from $C_I$ to $C_G$ (one per plane, on flights) and $t$ *journeys*, each a list of
leg occurrences of the walks whose flights form a walk from $C_I$ to $C_G$ on passenger arcs, no occurrence in
two journeys or twice in one. Its *precedence graph* has a node per leg occurrence, weighted by its duration,
and an arc from each occurrence to the next one on its walk and to the next one in its journey. Then $F(M)$ is
the least landing cost of an ordered configuration in which every walk of the precedence graph, nodes counted
with multiplicity, weighs at most $M$ (so every cycle weighs 0).

*Proof.* A feasible plan of makespan at most $M$ gives its routes and the passengers' chains (Lemma 3.2(a)
of the note, the legs in route order); every leg departs no earlier than its predecessors in the graph
arrive, so along a path the weights add up to at most the arrival of its last leg, at most $M$, and a cycle
can only consist of legs of duration 0. Conversely, give every occurrence the earliest start: the largest
weight of a walk ending at one of its predecessors, that predecessor included (0 if there is none), well
defined because cycles weigh 0. Then
each occurrence starts after its predecessors on its walk and in its journey arrive, the walks start at
time 0 and end by $M$, and the journeys are routes from $C_I$ at time 0 to $C_G$. $\square$

$R_{te}$ keeps only the walk arcs, whose paths weigh at most $\max_k \mathrm{dur}(Y_k)$; $F$ adds the
journey arcs, that is the hand-overs. For a template (Lemma 5.5 of the note) the heaviest paths are a
plane's own walk ($\lambda_k$) or a drop-off prefix, a link, and a pick-up suffix: $M_{\rm tmpl}$ is the
heaviest path. Theorem 3.1, Theorem 5.2 and Remark 5.3 are the cases where the journey arcs can be made
harmless.

**Proposition 7.2 ($R_{te}$ under (A1-NS)).** Assume (A1-NS) (for $i \ne j$ suffices, §1) and $p \le t$. Then
$R_{te}(M)$ is the least cost of a role configuration with $2t - p$ landings and every $\lambda_k \le M$.

*Proof.* A role configuration gives a connected flow configuration: each plane flies its visits as a route
(drop-offs, crossings, pick-ups), of duration $\lambda_k$; the passengers are the crossings $A$ and the
links. Conversely, by Lemma 4.1 a configuration of cost $R_{te}(M)$ may use hub flights only; split it into
visits, link $\min(B_x, \bar B_x)$ drop-offs and pick-ups at every city (any matching), and delete the
unlinked drop-offs and pick-ups (cost and loads decrease; each plane stays a route). This is a role
configuration ($|\mathrm{Cr}_k| = 2\#A_k - 1$ is odd, links balance) with $t' = \#A + \#\text{links} \ge
t$ passengers and $2t' - p$ landings; dropping links, then pairs of crossings of one plane, as in Step 5 of
the aligned paper's Theorem A, brings it to $2t - p$ landings without raising a cost or a load. $\square$

So under (A1-NS) the conjecture is exactly the front-level form of "no harmful waiting" (the
`paper-no-harmful-waiting` claim of the ledger, which Proposition 5.7 refutes without (Φ)), and Example 6.1
refutes it with (Φ) and (AΔ). The relaxation $R_{te}$ is the role-load bound extended to central flights.

**Conjecture 7.3 (two planes).** For $p \le 2$, $F(M) = R_{te}(M)$ on every instance.

Proved for $p = 1$ (Theorem 3.1) and under (A1-NS) (Corollary 5.4). The open case is that of central flights
shorter than the hub detours, with two planes. A proof cannot only schedule the given configuration: in
Example 6.4, where Corollary 5.4 gives $F = R_{te}$, a configuration under (SH) has no timetable, and the
proof of Corollary 5.4 changes it (Lemma 4.1). Under (AΔ) no failure of (SF) with two planes has been found
(§9). Evidence (scratch scripts, not in the repository): 120 random instances with two planes, $n \le 3$,
durations up to 10 and arbitrary symmetric tables (many violating (T) and (SH)): $F = R_{te}$ at all 3,776
levels (and at the 3,878 levels of 120 controls with (A1-NS) tables, which Corollary 5.4 covers); no
two-plane instance of the timing study or of the coordinator's batches has a gap.

**The gap.** What is not known:

* **(G1) Conjecture 7.3** with central flights.
* **(G2) The front under (AΔ) for $p \ge 3$.** $R_{te}$ is not it (Examples 6.1, 6.2). The exact form is
  Proposition 7.1, which has a precedence graph per ordered configuration and so no closed form. Under
  (A1-NS), or under (T) on aligned instances, the note's Theorems 5.3 and 5.12 reduce it to templates, whose
  heaviest path is $M_{\rm tmpl}$. On crossed instances central flights are needed (Example 5.10 of the note),
  and segments with one central flight are not enough (Example 6.7): a corrected configuration-level statement
  would need templates with *relays* of more than one central flight (no bound on their length is known), with
  their own heaviest-path formula generalising Lemma 5.5. No such statement is proposed here.
* **(G3) Harmful waiting under (Φ) with three or four planes.** None was found (Example 6.2's searches);
  Proposition 5.6 and Corollary 5.5 are the proved cases.

*Approaches that fail.* (i) A fixed order of every plane's drop-offs and pick-ups (by $d$, by $\bar d$, by
$\varepsilon$): Example 6.5. (ii) For a plane that drops off for several planes, its cross blocks one after
the other or all sorted by $\varepsilon$: the third instance of Example 6.5 defeats the sorted version. (iii)
Matching the earliest drop-off with the latest pick-up (nesting) fails already for one pair: with $d_x = \bar
d_x = 1$, $\Phi = 2$, a plane dropping off three times at $x$ and another picking up three times there ($M =
8$), the drop-offs land at 1, 3, 5 and the pick-ups leave at 3, 5, 7; nesting pairs 5 with 3. (iv) A
duration-free sufficient condition: under (Φ) a link is in time when, measured as fractions of the drop part
of its dropping plane and of the pick part of its picking plane, the drop-off starts no later than the pick-up
or ends no later than it (the computation in the proof of Lemma 5.1, with $\delta, \pi \le \max_k \lambda_k -
\Phi$). We could not show that the resulting matching problem always has a solution, so this does not settle
(G3).

## 8. Where the hypotheses are used

* **Theorem 3.1** uses nothing: one plane carries its passengers along its own trail.
* **Lemma 4.1** uses (A1-NS) once: the detour is no longer than the central flight. Its passenger
  re-routing uses nothing.
* **Theorem 5.2 and Corollary 5.5** use nothing on the durations: Lemma 5.1 is an identity and a case
  analysis. They use $p \le 2$ (or one partner per plane, Remark 5.3) and hub flights only.
* **Corollary 5.4 and Proposition 7.2** use (A1-NS), off the diagonal, through Lemma 4.1.
* **The second half of Corollary 5.5** uses (A1-NS), or (T) on an aligned instance, and $p \le t$, through
  the note's Corollaries 5.6 and 5.13; its first half uses nothing.
* **Proposition 5.6** uses (Φ) and at least one crossing per plane ($|\mathrm{Cr}_k|$ odd).
* **(AΔ)** is not used by any proved result. It implies (SH) (Lemma 2.1). Every failure of (SF) found
  with fewer than five planes violates (AΔ) (Examples 6.3, 6.4; Example 6.6 is about (SF-z)); Example
  6.1, with five planes, satisfies it.
* **$p \le t$** is used to call the note's Theorem 5.3, Lemma 5.5 and corollaries (Examples 6.1 and 6.3
  included), in the shrinking step of Proposition 7.2 ($t' - t
  \le \#\text{links} + \#A - p$), and, as $t \ge 1$, in Theorem 3.1.

## 9. Numerical checks

`doc/theory/checks/flow_checks.py` re-checks Lemmas 2.1, 2.2, 4.1 (with its passenger re-routing as written)
and 5.1, Theorems 3.1 and 5.2, Remark 5.3, Corollary 5.5 and Propositions 5.6 and 7.2 (both directions of its
construction) on random cases, builds and simulates every timetable these proofs construct (its own simulator,
which reads Definition 1.2 directly, and `flowplan.simulate` when the table allows), and runs ablations.
Proposition 7.1 and Corollaries 4.2 and 5.4 are not checked separately. Commands from `doc/theory/checks`:

| Run | Cases | Result |
|---|---|---|
| `python3 flow_checks.py paths 20000 1` | 20,000 (AΔ) tables and 60,000 others (`near`, `any`, `a1ns`, 20,000 each) | Lemma 2.1 on every (AΔ) table; each of the 43,801 others that violate (AΔ) has a flight that is not a shortest route; Lemma 2.2 on all 60,000 (27,896 with (SH), 32,104 without, 2,591 with (T) but not (Φ)) |
| `python3 flow_checks.py one 20000 1` | 20,000 one-plane configurations (100,789 central legs, 44,556 passengers) | every trail of Theorem 3.1 flies its multiset and is simulated (cost, makespan, each passenger on its path; 1,399 also by `flowplan.simulate`); ablation: an arbitrary Euler trail flown without waiting carries fewer than the static maximum on 2,562 |
| `python3 flow_checks.py removal 20000 1` | 24,089 configurations under (A1-NS), 15,911 without | Lemma 4.1 on all (91,043 central legs replaced): cost kept, support connected, no plane longer under (A1-NS), the re-routing of the proof within the new capacities (134,921 passengers); Proposition 7.2 on all 40,000 (the role configuration of the proof: valid, $2t - p$ landings, no cost or load larger; and back to a connected flow configuration carrying $t$); ablation: without (A1-NS) a plane gets longer on 8,144 |
| `python3 flow_checks.py two 20000 1` | 20,000 configurations of hub flights on at most two planes (4,479 violating (Φ); 64,190 passengers, 3,948 cross blocks), 20,000 role configurations on at most two planes, 20,000 configurations of three or four planes with one partner each (55,319 cross links), 15,521 role configurations with at most one pick-up (or at most one drop-off) per plane under (Φ) | every timetable of Theorem 5.2 and Remark 5.3 simulated (own simulator and `flowplan.simulate`), Lemma 5.1 on every cross block, $M_{\rm tmpl} = \max_k\lambda_k$ for Corollary 5.5 (templates simulated) and for Proposition 5.6 (random orders and matchings); ablations: an unsorted or a nested cross block makes a link late on 19 and 25, a reversed cross block or reversed drop lists raise $M_{\rm tmpl}$ above the largest load on 899 and 896, and without (Φ) a targeted configuration breaks Proposition 5.6 on 444 of 4,479 |
| `python3 flow_checks.py examples` | Examples 6.1, 6.3, 6.4, 6.5 | as stated: $F(14) = 6$ and $F(50) = 23$ by enumeration of scheduled configurations, $R_{te}(14) = 5$ and $R_{te}(50) = 19$ by enumeration of role configurations (Proposition 7.2), best templates 15 and 52; Example 6.4 over every trail and every wait; the three fixed orders |
| `python3 flow_checks.py waiting 3 3 6` and `waiting 4 2 5` | the family of Example 6.2, a control, then every role configuration over two cities under (Φ) | the family: 1,144 harmful configurations with $p \le 5$ and durations up to 12, the least with $p = 5$, $t = 11$ (Example 6.1); the control (Example 6.3's durations, (Φ) not required) finds harmful waiting with $p = 3$; exhaustive: 6,196,068 configurations with $p = 3$ (up to three drop-offs and three pick-ups per plane, durations up to 6) and 1,892,440 with $p = 4$ (up to two, durations up to 5), none with harmful waiting |
| `python3 flow_checks.py sf 30 2 2 4 atri` (needs `ortools`) | every pair of trails on 30 tiny (AΔ) instances (durations ≤ 4, trails ≤ 12) | 145,371 configurations with more passengers than planes, every one with a timetable |
| `python3 flow_checks.py sf 8 2 3 3 atri` | every triple of trails on 8 tiny (AΔ) instances (durations ≤ 3, trails ≤ 8) | 16,980 configurations, every one with a timetable |
| `python3 flow_checks.py sf 20 1 2 4 sh` | every pair of trails on 20 tiny (SH) instances | 15,491 of 15,492 with a timetable; the exception is Example 6.4 |
| `python3 flow_checks.py sf 6 1 3 3 sh` | every triple of trails on 6 tiny (SH) instances | 37,453 of 37,453 with a timetable |
| `python3 flow_checks.py sf 6 1 2 4 t` | every pair of trails on 6 tiny instances with (T) but not (SH) | 48,218 of 48,238 with a timetable: the control fails |
| `python3 flow_checks.py fixedz` | Example 6.6 | no timetable along $z$; a timetable with free passengers |
| `python3 flow_checks.py solvers` | Examples 6.1 (with $d_c = 3$ and with $d_c = 2$), 6.2, 6.3, 6.7, and the note's Proposition 5.7 with $d_c = 16$ | CP-SAT, one worker: $R_{te} = 7, 5, 4$ and $F = 7, 6, 4$ at 13, 14, 15 (6.1, both tables); $R_{te} = 35, 32, 29$ and $F = 35, 35, 29$ at 49, 50, 51 (6.2); $R_{te} = 19$, $F = 23$ at 50 (6.3); $R_{te} = F$ = none, 10, 10 at 36, 37, 38 and both segment classes infeasible at all three (6.7); $R_{te} = 30$, $F = 34$ at 50 (Proposition 5.7, (T) without (Φ)); hypotheses checked; every plan simulated |
| `python3 flow_checks.py highs` (needs `highspy`, its own process) | Examples 6.1 (both tables), 6.2, 6.3, Proposition 5.7 | HiGHS: the same values of $F$, plans simulated |

The evidence for and against the conjecture itself comes from the exact flow models (CP-SAT and HiGHS)
of the timing study (`models.py`, scratch, not in the repository) and from the coordinator's batches; they
are summarised here.

* *Timing study* (n ≤ 4, t ≤ 8, durations ≤ 20; 5,938 instances, 104,557 levels): $R_{te} < F$ only on
  instances violating (SH). Its explanation — that (SH) suffices — is false (Example 6.1).
* *Coordinator's batch 1* (400 crossed (AΔ) instances, n 3–5, p 2–5, t ≤ 10, durations ≤ 15; 399
  resolved): $F = R_{te}$ everywhere. *Batch 2* (300 instances, n 4–6, t ≤ 14, tight (AΔ) tables): one
  counterexample, Example 6.2.
* *Strong form.* Configurations of $R_{te}$ with random objectives on (AΔ) instances (E11's crossed and
  aligned generators and a wide one; 900 instances, n ≤ 4, t ≤ 8): 5,393 configurations, all with a
  timetable, 2 not along $z$ (Example 6.6). Exhaustive on tiny instances (`sf` rows above, and runs of the
  scratch study that verify a timetable by a time-expanded maximum flow: 107,338 pairs and 49,699 triples
  of trails on other (SH) instances, all with a timetable). The failures found under (AΔ) have five planes
  (Examples 6.1, 6.2); under (SH) one has two planes (Example 6.4).
* *Two planes* (Conjecture 7.3): 120 instances with arbitrary tables, 3,776 levels, no gap; 120 controls
  with (A1-NS) tables (3,878 levels), covered by Corollary 5.4, agree.
* *One central flight per segment.* On the 2,846 crossed (AΔ) instances of the timing study (9,058 front
  points), a layered flow model restricted to visits and segments $C_I \to x \to y \to C_G$, $C_G \to x
  \to y \to C_I$ misses a front point on 25 instances (Example 6.7 is one; most misses are at the fastest
  level, some are not, e.g. cost 26 at 33 where the class needs 32), while 766 front points need a central
  flight at all; on the 399 resolved instances of the coordinator's batch 1 (2,097 front points, 2 solves
  out of time), it misses a front point on 11 and 96 points need a central flight. (Scratch script
  `relay_test.py`, not in the repository; the model is `class_flow` of `flow_checks.py`.)

## 10. Lean plan

Done: Corollary 5.5 and Lemma 5.1 (`lean/ZenoFront/Aligned/TwoPlanes.lean`, the note's Corollary 5.19; Lemma
5.1 by a case split on the sign of $\varepsilon_{x_j}$ instead of convexity), and Example 6.1 for
scheduled configurations (`lean/ZenoFront/Examples/TriWaiting.lean`, the note's Example 5.20): (A1-NS), (AΔ),
alignment and (Φ) of its table; the role configuration of cost 5; every role configuration with loads at
most 14 costs at least 5; every valid scheduled configuration of cost at most 5 has $M_{\rm tmpl} > 14$;
and $F(14) = 6$ for every table under (A1-NS) or (T). The search of a `search` gap would visit
31,152,324 tuples of plane options there, so $M_{\rm tmpl} > 14$ is proved by a counting argument (the
note's proof of Example 5.20(b)). The statements about connected flow configurations ($R_{te}(14) = 5$,
no timetable) are not formalised. The parts that fit the existing development:

* **Corollary 5.5 and Proposition 5.6** are statements about `RoleConfig`, `Sched`, `Sched.Valid` and
  `Sched.tmpl` (Roles.lean, SearchGap.lean): for $p \le 2$, `∃ S, S.Schedules cfg ∧ S.Valid ∧ S.tmpl N.d
  N.dbar = cfg.maxLoad`. Lemma 5.1 is a finite sum inequality over a list sorted by `d - dbar` (in `ℤ`, or
  additively in `ℕ` as the aligned paper recommends). With `RoleConfig.leastTmpl` (NSFront.lean) this gives
  `RoleConfig.leastTmpl_eq_maxLoad_of_le_two`, and the front statements follow from
  `minimal_achievable_iff_configPoints` and its aligned form.
* **Definition 0.1, Lemma 0.2, Theorem 3.1, Lemma 4.1, Theorem 5.2.** A flow configuration would be per plane
  a function `Loc → Loc → ℕ` with balance, connectedness of the support and a duration bound, and a passenger
  flow with conservation and capacity. Lemma 0.2 reuses `Feasible.exists_chains` and `ToGoal`
  (ConverseTri.lean). Theorem 3.1 needs flow decomposition into paths and an Euler splicing argument on
  multigraphs, which Mathlib does not provide for directed multigraphs; this is the costly part. Lemma 4.1
  needs only the path decomposition. Theorem 5.2 can avoid trails altogether: its plan is a template (drop
  part, crossings, pick part), so `Sched.exists_plan` (Template.lean) builds it once the configuration is read
  as a role configuration with unlinked visits added to the crossings' part.
* **Example 6.1** fits the certificate machinery: $F(14) \ge 6$ is a `search` bound of format v2 at level 14
  for cost below 6 (Proposition 8.6 of the note, decided by `decide +kernel` as Proposition 5.7 is), and
  $R_{te}(14) \le 5$ is the explicit configuration; the refutation of `paper-no-harmful-waiting` under (Φ)
  would cite both.
* **Diagonal flights** (§1, third fact): `Network.A1NS` includes $i = j$, so the off-diagonal form of
  Corollary 5.4 needs the lemma that deleting legs $i \to i$ from a plan keeps it feasible and lowers its
  cost.
* **Proposition 7.1** is the longest-path characterisation of feasibility; Lemma 5.5's proof is its template
  case.

## 11. Review and open points

**Independent adversarial review.** A reviewer who had not taken part in the work, given only this paper
and its script, checked every proof step by step, re-implemented the enumerations of Examples 6.1 and 6.3
from Definitions 5.1 and 5.2 (with every matching tried by permutation), reviewed the CP-SAT models of the
script, and attacked the proved statements with generators of its own: 40,000 configurations for Theorem
5.2 (half with zero durations, most with a plane holding self and cross links at one city, random $z$),
40,000 for Corollary 5.5, 120,000 schedules for Proposition 5.6 (up to five planes; 13 failures without
(Φ), so the test can fail), 10,000 for Theorem 3.1 (diagonal legs, zero durations, circulations in $z$),
10,000 for Lemma 4.1's re-routing as written, and 5,426 two-plane configurations with central flights under
(AΔ). It found no error in a proof and no counterexample to a proved statement; it confirmed $F(14) = 6$
and $R_{te}(14) = 5$ (Example 6.1), $F(50) = 23$ and $R_{te}(50) = 19$ (Example 6.3), and $F(50) = 34$,
$R_{te}(50) = 30$ for Proposition 5.7 of the note with $d_c = 16$. Its findings, all taken into account:

1. *Example 6.4* satisfies (A1-NS) off the diagonal, so Corollary 5.4 proves $F = R_{te}$ there; an
   earlier version used it as evidence for Conjecture 7.3. It is now stated with (A1-NS) and read as what
   it shows: a configuration without timetable can coexist with $F = R_{te}$.
2. *Diagonal flights* never help (§1, third fact); this removes the diagonal from (A1-NS) and justifies
   reading the solvers' results, computed on tables without diagonal, as results on Definition 1.1.
3. *Where $p \le t$ is used* (§8) and $t \ge 1$ in Theorem 3.1.
4. *Remark 5.3* named only one of the two uses of $p = 2$.
5. *Which inequality of (Φ)* Proposition 5.7 violates, and when it satisfies (T); witnesses for the
   independence of (Φ) and (A1-NS).
6. *Overclaims*: the title (two planes only under (A1-NS) or for hub flights), $R_{te}(14) = 5$ (now
   proved by Proposition 7.2 and the enumeration of role configurations), a speculative sentence on the
   timing study; the summary table now says which refutations are proved and which rest on solvers, and
   lists $p \le t$ where it is used.
7. *Example 6.1's text*: the variant with $d_c = 2$ is now re-solved by the script; "least template value
   15" is now "at least 15 by the count, 15 by the search".
8. *Example 6.5* did not state the crossings of its second instance.
9. *Reproducibility*: the searches behind "the smallest" and (G3) are now the mode `waiting`, and
   approach (iii) has an explicit instance; approach (iv) no longer claims an unchecked abstract failure.
10. *Script against paper*: Lemma 4.1's re-routing, Propositions 5.6 and 7.2 are now checked; Example 6.7
    is asserted at all three levels; an ablation that never fired was replaced by one that does (nested
    matching); dead code removed; the paper says which statements are not checked.
11. *Proposition 7.1's wording* (walks counted with multiplicity), the clash with the note's $e_i$
    (now $\varepsilon_x$), and the undefined relaxation $R$ of §3 (now defined; for one plane it equals
    $R_{te}$, contrary to an earlier sentence).

**Second review.** A second reviewer checked the revised version (the diagonal fact, Example 6.1's
$R_{te}(14) = 5$, Example 6.4 with (A1-NS), Propositions 5.6 and 7.2, the new checks), reproduced every
number of §9 that needs no solver, re-ran the re-routing of Lemma 4.1 on 20,000 more cases, found again
by its own enumeration that the cost-5 configuration of Example 6.1 is the only one of cost at most 5 and
has template value 15, and found no error. It gave the hand proof of $R_{te}(14) \ge 5$ now in Example 6.1,
and asked for: Lemma 4.1 to delete the diagonal first rather than assume (A1-NS) on it, and §1 to say how the
note's results then apply; the precise conditions under which the solvers' tables represent an instance;
$R_{te}(50) = 19$ in Example 6.3 stated as proved; "every $t \ge 2$" in Example 6.4; §8 completed
(Proposition 7.2, the second half of Corollary 5.5, $p \le t$ in Examples 6.1 and 6.3); Example 6.2 counted
among the failures of (SF) under (AΔ); the two-plane evidence counted without the (A1-NS) controls;
Proposition 5.7 with $d_c = 16$ re-solved by the script; and in the script, planes without drop-offs in the
Proposition 5.6 test, the equality of $\#A + \#\text{links}$ with the static maximum, a positive control
for the harmful-waiting search, and no vacuous checks in the re-routing. All done.

**Open points.**

* **Machine-checked**: Corollary 5.5 and Lemma 5.1 (the note's Corollary 5.19), and Example 6.1 for
  scheduled configurations (the note's Example 5.20), which the ledger records as the refutation of
  revision 2's Conjecture 6.5 (`conj-6-5`). §10 lists what else fits the existing Lean development.
* **The gap** (§7): Conjecture 7.3 for two planes with central flights; the front under (AΔ) for three planes
  or more, which needs templates with relays of more than one central flight (Example 6.7; no bound is known);
  harmful waiting under (Φ) with three or four planes.
* **Ledger.** No entry is changed by this paper. Candidates: a refutation entry for (C); revision 2's
  Conjecture 6.5 refuted under its own hypothesis by Example 6.1; Corollary 5.5 and Corollary 5.4 as informal
  results.
