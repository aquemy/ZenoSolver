# Crossed instances in general: the relay conjecture fails, forward relays, and chain covers

*Working paper.* Conjecture 6.1 of `doc/theory/relay-configurations.md` proposed the front of every instance
under the triangle inequality (AΔ): the Pareto set of the relay configurations of class R (visits, relays
with one central flight, shuttles between two crossed cities; passengers forward on central flights;
template order). The plan of this paper was to prove it first when every cost is 0, as the general analogue
of the line paper's Theorem 12.4 (a plan of makespan $M$ gives an exact plan of makespan at most $M$), with a
global circulation argument in place of the path-by-path re-pairing of the aligned proof. This paper reports:

1. **Conjecture 6.1 is false, already for the makespan** (Proposition 1.1, by hand). On the line instance
   with $L = 12$, cities at 1, 4, 8, 11, two planes and three passengers, the least makespan is 24, and every
   plan of makespan at most 25 has a plane that flies one segment from $C_I$ to $C_G$ landing at 4, 1, 11, 8
   in this order. Plans of class R (and of R2, and every plan whose relays alternate between two cities)
   need makespan at least 26, and reach it (CP-SAT).
2. **No bound on relays** (Proposition 1.2, by hand, every $k \ge 2$). On a line instance with $k + 2$ planes,
   every plan of the least makespan has a segment that lands at $2k$ distinct cities and flies at least
   $2k - 1$ central flights. This proves what the relay paper's Example 5.4 suggested, that no bound
   independent of $p$ exists, and it rules out every class of segments with a bounded number of cities.
3. **The corrected conjecture** (Conjecture 2.1): the class **FW** of plans with forward passengers in
   template order, every word allowed. It holds at every point tested: the relay paper's 598 affected front
   points, the least makespan of 3,136 line instances, 150 near-line instances and 668 random crossed
   instances, and the 441 front points of 214 line instances with costs (§2). On line instances its makespan
   form (costs 0) without template order is proved (Corollary 2.3, from the line paper's Theorem 12.4):
   forward passengers, with every forward flight full.
4. **Chain covers** (Lemma 3.1, proved for every instance). The circulation half of the line paper's
   Theorem 12.4 generalises: $t$ chains of passengers can be flown by $p$ planes iff at most $p$ of them leave
   by a flight every region under a front $T$, a function that rises along no flight faster than the flight
   lasts. So the least makespan is a property of passenger flows alone (Corollary 3.2), and the makespan form
   of Conjecture 2.1 without template order is a question about chains only (Question 3.4).
5. **Where the line argument stops** (§4). Its other half, building forward chains from the passengers, uses the line
   twice: a passenger's position is continuous, so its last crossings of the gaps form a forward chain that its planes
   already fly; and the cut condition's raising step needs the only backward arc into the tail of a forward crossing
   to start at its head. Neither holds in general: a plan's own planes may be unable to carry its passengers forward
   (Example 4.2), so the planes must be rebuilt, which Lemma 3.1 does once forward chains are chosen; how to choose
   them is open (Question 3.4). The conclusion of Theorem 12.4 itself (passengers only on forward flights, every
   forward flight full) held at the least makespan of every instance where it was tested (Conjecture 2.4).

Phase 2 (the costs) was not attempted: phase 1 did not close. §5 says what the data say with costs.

Nothing here is machine-checked. Definitions, lemmas and numbers of `doc/theory/exact-front.md` (revision 3)
are cited as "the note", those of `doc/theory/aligned-conjecture.md` as "the aligned paper",
`doc/theory/flow-configurations.md` as "the flow paper", `doc/theory/relay-configurations.md` as "the relay
paper" and `doc/theory/line-instances.md` as "the line paper".

## 0. Statement and summary

The model is that of the note: instances (Definition 1.1), plans, feasibility, cost and makespan (Definition
1.2), (AΔ) (Definition 1.4). $F(M)$ is the least cost of a feasible plan of makespan at most $M$, $\infty$ if
there is none. Segments, words, classes $\mathcal G$, $F_{\mathcal G}$, forward passengers, template order and
the classes V, R2, A2, R are those of the relay paper (Definitions 0.1–0.3 and its table); $x \prec y$ means
$d_x < d_y$ and $\bar d_y < \bar d_x$. Line instances, points, gaps, pieces, line configurations, loads and
schedules are those of the line paper (Definitions 0.1–0.5).

**Definition 0.1 (forward flights; the class FW).** A flight is *forward* if it leaves $C_I$, or arrives in
$C_G$, or joins two central cities $x \to y$ with $x \prec y$. FW is the class of all words (every segment
allowed) with forward passengers and template order. So R $\subseteq$ R2 $\subseteq$ FW and $F \le F_{\rm FW}
\le F_{\rm R2} \le F_{\rm R}$.

On a line instance $x \prec y$ iff $a_x < a_y$: every two cities are crossed, and a flight is forward iff it
flies forward along the line.

**Conjecture 2.1 (forward relays).** Assume (AΔ) and $1 \le p \le t$. Then $F(M) = F_{\rm FW}(M)$ for every
$M$. With durations at least 1, equivalently (Proposition 4.3 of the relay paper), the front is the Pareto set
of the points $(c(S), \tau(S))$ of the relay configurations $S$ with forward passengers in template order.
*Tested range* (§2): symmetric central tables without diagonal, every flight at least 1; line instances ($2 \le n
\le 4$, $L \le 14$), near-line instances ($3 \le n \le 6$) and the relay paper's generator ($2 \le n \le 5$); $2 \le
p \le 5$ and $p < t \le 10$, with $p = 1$ and $t = p$ only in a scratch run of 71 instances; costs only on line
instances and at the relay paper's 598 affected points, elsewhere costs 0. Not tested: directed tables, zero
durations.

**Summary.**

| Result | Hypotheses | Status |
|---|---|---|
| Proposition 1.1: least makespan 24; every plan of makespan $\le 25$ has a segment landing at 4, 1, 11, 8 | the line instance $L = 12$, cities 1, 4, 8, 11, $p = 2$, $t = 3$ | proved (by hand; also enumeration and two solvers) |
| Corollary 1.3(a): Conjecture 6.1 is false, for R and R2, and at every cost vector | (AΔ), $p = 2 \le t$ | proved |
| Proposition 1.2: least makespan $L + 2k$; every plan within $L + 2k + 1$ has a segment landing at $2k$ distinct cities | the line instances $L = k(k+2)$, $p = k + 2$, $t = k + 3$, every $k \ge 2$ | proved (by hand; enumeration for $k \le 5$, two solvers for $k \le 3$) |
| Corollary 1.3(b): no class with a bounded number of cities (or of central flights) per segment reproduces the least makespan | (AΔ) | proved |
| Conjecture 2.1: FW reproduces the front | (AΔ), $p \le t$ | **open**; holds at every point tested (§2) |
| Corollary 2.3: on a line, some plan of the least makespan has forward passengers and every forward flight full | line instance, $p \le t$ | proved (the line paper's Theorem 12.4) |
| Conjecture 2.4: at every makespan, an exact plan (passengers on forward flights only, every forward flight full) in template order | (AΔ), $p \le t$ | **open**; holds at the least makespan of every instance where it was tested (2,482 instances, §2); on lines without template order it is Corollary 2.3; proved for $p = 1$ and for $t = p$ (Remark 2.5) |
| Lemma 3.1: $t$ chains are flown by $p$ planes iff at most $p$ leave every front region by a flight | any instance, durations $\ge 1$, $M \ge \Phi_0$ | proved (Hoffman's circulation theorem) |
| Corollary 3.2: the least makespan is a property of passenger flows | any instance, durations $\ge 1$, $M \ge \Phi_0$ | proved |
| Lemma 3.3: Lemma 3.1 with some flight arcs full (the form Theorem 12.4 uses) | any instance, durations $\ge 1$, $p \le t$ | proved |
| Question 3.4: does every passenger flow that satisfies the cut condition give a forward one? | (AΔ), durations $\ge 1$, $1 \le p \le t$ | **open**; equivalent to Conjecture 2.1 at costs 0 without template order |
| Lemma 4.1: the raising step of the line paper's Lemma 12.3 holds for a full flight $x \to y$ when every free flight $z \to x$ has a free flight $z \to y$ | (AΔ) | proved; with the forward flights full, the hypothesis fails on every instance with a crossed pair (§4.2) |
| A plan's own planes can carry its passengers forward | (AΔ) | false: Example 4.2 (by hand), and 66 of the 100 levels of the `own` run where a plan with a backward ride was found (§4.1) |

## 1. Conjecture 6.1 fails

Both counterexamples are line instances (the line paper, Definition 0.1): $C_I$ at 0, $C_G$ at $L$, the
cities at integer positions $0 < a_i < L$, $d_i = a_i$, $\bar d_i = L - a_i$, $d_c(i, j) = |a_i - a_j|$. They
satisfy (AΔ), every two cities are crossed, and every flight between two different locations lasts at least 1
(the diagonal $d_c(i, i)$ is arbitrary, and plays no role: §1 of the flow paper). Two facts of the line paper
are used, both proved there for every feasible plan of a line instance:

* (L1) (its Lemma 1.1) after the legs $x \to x$ are deleted, a plane whose route flies over the gap $j$
  backwards $b_j$ times flies at least $L + 2B$, with $B = \sum_j b_j \ell_j$, $\ell_j$ the length of the gap;
  its *pieces* are its backward sweeps $[u, v]$ (from a turn at $v$ down to a turn at $u$), and $b_j$ is the
  number of its pieces that contain gap $j$;
* (L2) (its Lemma 1.2) the planes together fly over every gap backwards at least $t - p$ times.

A turn of a route (a position where it changes direction) is the end of a leg, so it is a landing, at a hub or
at a city.

**Proposition 1.1 (two planes).** Let $L = 12$, cities at 1, 4, 8, 11 (so $d = (1, 4, 8, 11)$, $\bar d = (11,
8, 4, 1)$), $p = 2$, $t = 3$, any costs.

* (a) No feasible plan has makespan at most 23.
* (b) In every feasible plan of makespan at most 25, one plane flies, after its first leg leaves $C_I$ and
  until its last leg reaches $C_G$, no leg into a hub, and lands at 4, 1, 11 and 8 in this order (possibly with
  more landings in between): its route is one segment whose word contains $4, 1, 11, 8$ as a subsequence.
* (c) A feasible plan of makespan 24 exists, of cost $2(c_1 + c_2 + c_3 + c_4)$.

*Proof.* The gaps are $(0, 1), (1, 4), (4, 8), (8, 11), (11, 12)$, of lengths $1, 3, 4, 3, 1$; $t - p = 1$.
Take a feasible plan of makespan $M$ and delete its legs $x \to x$ (§1 of the flow paper: the plane, and the
passenger it carries, wait instead; the plan stays feasible with the same makespan). Such a leg joins a city to
itself and is never a first or a last leg, so the deletion keeps every leg into or out of a hub and every landing
at a turn; what (b) asserts of the new plan holds for the given one. By (L1) plane $k$ has
$12 + 2B_k \le M$, and by (L2) $B_1 + B_2 = \sum_j \ell_j (b^{(1)}_j + b^{(2)}_j) \ge 12$.

(a) If $M \le 23$, then $B_k \le 5$ and $B_1 + B_2 \le 10 < 12$.

(b) If $M \le 25$, then $B_k \le 6$, so $B_1 + B_2 \le 12 = \sum_j \ell_j$; as every gap is covered at least once,
$B_1 = B_2 = 6$ and every gap is covered exactly once. A piece that contains the gap $(4, 8)$ and has length at most 6
is $[4, 8]$ (the next points are 1 and 11, at distance 3). The plane that flies it has 2 more units, in pieces of
length at most 2, which are $[0, 1]$ and $[11, 12]$ only; as every gap is covered once, it flies exactly $[0, 1]$,
$[4, 8]$, $[11, 12]$. The other plane covers $(1, 4)$ and $(8, 11)$ once each and nothing else, so its pieces are $[1,
4]$ and $[8, 11]$. It has no piece with bottom 0, so after its first leg it never flies back into $C_I$ (a leg
arriving at $C_I$ ends a backward sweep at 0); and no piece with top 12, so it does not reach $C_G$ before its last
leg (from $C_G$ a route can only go back, which starts a piece with top 12). Its turns are the tops 4, 11 and the
bottoms 1, 8 of its pieces. Between two consecutive pieces the route rises from the bottom of the first to the top of
the second, so the bottom of a piece is below the top of the next; $[8, 11]$ before $[1, 4]$ would need $8 < 4$. So it
flies $[1, 4]$ first and turns at 4, 1, 11, 8 in this order.

(c) The line paper's template of the configuration of (b) in canonical order (its Theorem B): plane 1 flies
$C_I \to 1$ $[0, 1]$, $1 \to C_I$ $[1, 2]$, $C_I \to 8$ $[2, 10]$, $8 \to 4$ $[10, 14]$, $4 \to C_G$ $[14, 22]$,
$C_G \to 11$ $[22, 23]$, $11 \to C_G$ $[23, 24]$; plane 2 flies $C_I \to 4$ $[0, 4]$, $4 \to 1$ $[4, 7]$, $1 \to
11$ $[7, 17]$, $11 \to 8$ $[17, 20]$, $8 \to C_G$ $[20, 24]$ (cities named by their positions). Passenger 1
rides $C_I \to 1$ on plane 1, $1 \to 11$ on plane 2, $11 \to C_G$ on plane 1; passenger 2 rides $C_I \to 4$ on
plane 2 and $4 \to C_G$ on plane 1; passenger 3 rides $C_I \to 8$ on plane 1 and $8 \to C_G$ on plane 2. Every
hand-over is in time (at 1: 1 before 7; at 11: 17 before 23; at 4: 4 before 14; at 8: 10 before 20). The
planes land at 1, 8, 4, 11 and at 4, 1, 11, 8. $\square$

So the least makespan of this instance needs a segment whose word contains $4, 1, 11, 8$; in the template of (c) it is
the relay $C_I\,4\,1\,11\,8\,C_G$, which drops a passenger at 4, takes one at 1, carries it forward to 11, drops it,
flies back empty to 8 and takes one there: a *zigzag* through four distinct cities. Its other plane flies a drop-off,
a split crossing $C_I\,8\,4\,C_G$ and a pick-up, all of class R.

**Proposition 1.2 (relays through $2k$ cities).** Let $k \ge 2$, $L = k(k + 2)$, cities at $e_{2i-1} =
i(k + 1) - 1$ and $e_{2i} = i(k + 1)$ for $i = 1, \dots, k$, $p = k + 2$, $t = k + 3$, any costs. Then no
feasible plan has makespan at most $L + 2k - 1$, one has makespan $L + 2k$, and in every feasible plan of
makespan at most $L + 2k + 1$ one plane flies one segment from $C_I$ to $C_G$ that lands at $e_2, e_1, e_4,
e_3, \dots, e_{2k}, e_{2k-1}$ in this order (possibly with more landings in between).

*Proof.* The gaps alternate: the *long* ones $(0, e_1)$, $(e_{2i}, e_{2i+1})$ ($1 \le i < k$) and $(e_{2k}, L)$, of
length $k$ ($k + 1$ of them), and the *short* ones $(e_{2i-1}, e_{2i})$, of length 1 ($k$ of them); $L = (k + 1)k + k$
and $t - p = 1$. As in Proposition 1.1, a plan of makespan $M$ has $L + 2B_q \le M$ for every plane $q$ and $\sum_q
B_q \ge L = pk$. If $M \le L + 2k - 1$, every $B_q \le k - 1$ and the sum is at most $p(k - 1) < pk$. If $M \le L + 2k
+ 1$, every $B_q \le k$, so every $B_q = k$ and every gap is covered exactly once. A piece containing a long gap has
length at least $k$, and at least $k + 1$ if it also contains a neighbouring short gap; so each long gap is a piece of
its own, of length $k$, and its plane flies nothing else (its load is $k$). These are $k + 1$ distinct planes; the
last plane covers the $k$ short gaps once each and nothing else, so its pieces are $[e_{2i-1}, e_{2i}]$, $i = 1,
\dots, k$ (a piece over two short gaps contains the long gap between them). As in Proposition 1.1 it never returns to
a hub before its last leg, its turns are the ends of its pieces, and the bottom of a piece is below the top of the
next, so the pieces come in increasing order: it turns at $e_2, e_1, e_4, e_3, \dots$. A plan of makespan $L + 2k$:
the template of this configuration in canonical order. Its links (the line paper, Definition 0.5) are at $e_{2i-1}$,
from the drop of the long piece below (level 0) to the pick of the short plane (level $i$), and at $e_{2i}$, from the
drop of the short plane (level $i - 1$) to the pick of the long piece above (level $k$). None is late, so by the line
paper's Theorem B(b) the template is a feasible plan of makespan $L + 2k$. $\square$

For $k = 2$: $L = 8$, cities at 2, 3, 5, 6, $p = 4$, $t = 5$, least makespan 12, and the relay $C_I\,3\,2\,6\,5\,C_G$.

**Corollary 1.3.** (a) Conjecture 6.1 of the relay paper is false: on the instance of Proposition 1.1, for
every cost vector, $F(24) < \infty = F_{\rm R}(24) = F_{\rm R}(25)$, and the same for R2, A2, S, and every class
of words none of which, from $C_I$ to $C_G$, contains $4, 1, 11, 8$ as a subsequence. Its form at costs 0 (the
least makespan of all plans is that of class R) is false too. (b) Let a class $\mathcal G$ of words reproduce
the least makespan of every line instance. Then for every $k \ge 2$ it contains a word from $C_I$ to $C_G$ that
lands at $2k$ distinct cities, hence with at least $2k - 1$ central flights. So no class whose words land at a
bounded number of distinct cities, or fly a bounded number of central flights, reproduces the front of every
instance under (AΔ), whatever the bound; with $p \ge 4$ planes it needs a word through $2p - 4$ distinct cities,
with $2p - 5$ central flights.

*Proof.* (a) Proposition 1.1(b) and (c); the instance satisfies (AΔ) and $1 \le p \le t$. A word of R, R2, A2
or S from $C_I$ to $C_G$ lands at most at two distinct cities. (b) Proposition 1.2. $\square$

*Where the relay paper's evidence missed it.* Its instances (§5 there) draw $d$ and $\bar d$ independently;
a line instance needs $d_i + \bar d_i = L$ for every city and the least central table. The reviewer of §9
counted, with the relay paper's generator, line instances among about 9% of the draws with two cities, 0.3%
with three and $2 \cdot 10^{-4}$ with four; the counterexamples found have four cities, and no line instance
with two or three cities in our sweeps misses R. On a line every two cities are crossed and every gap must be
covered; when the loads force one plane to cover two gaps that are not adjacent and do not touch a hub, that
plane flies a zigzag through four cities. The relay paper's Example 5.4 needs, with $p$ planes, a segment
of $2p - 3$ central flights between two cities (CP-SAT, $p \le 9$); Proposition 1.2 needs, with $p \ge 4$ planes,
one of $2p - 5$ central flights through $2p - 4$ cities, and is proved for every $p$. Whether the number of central
flights per segment is bounded by a function of $p$, such as $2p - 3$, stays open.

*The least makespan of the smaller classes* (`general_checks.py refute`, CP-SAT): on the instance of
Proposition 1.1, R, R2 and A2 first have a plan at makespan 26, FW at 24; on those of Proposition 1.2 with
$k = 2, 3$, at $L + 2k + 2$ against $L + 2k$. In the sweeps of §2 (scratch runs), among the line
instances with $p = 2$, $n = 4$, $L \le 14$ and $t \le 4$ (2,072 instances), R misses the least makespan on 13,
all with $t = 3$ and $L \in \{12, 14\}$; with $p = 3$ and $L \le 11$ ($n \in \{3, 4\}$, $t \le 5$; 832
instances) on 2, both with $L = 11$ and $n = 4$ (cities 1, 3, 6, 8 and 3, 5, 6, 8, $t = 4$, least makespan 19).
None was found with three cities.

## 2. The corrected conjecture

Conjecture 2.1 is stated in §0. It keeps the two restrictions of R (forward passengers, template order) and
drops the restriction on the words. The templates of Propositions 1.1 and 1.2 are plans of FW: their passengers
ride forward only (every forward sweep carries one passenger, no backward sweep carries one), and the canonical
order of the line paper puts every plane in template order (its segments are a drop-off, then crossings and
relays, then a pick-up).

**Remark 2.2.** FW is the class "all words with forward passengers in template order" of the relay paper's
study, which reached its 598 affected front points (§5.2 there). The relay paper's normal-form study (§5.3
there) found, in least plans with the fewest central flights at those points, only relays alternating between
two cities; on line instances the least makespan needs relays through four cities and more (§1).

**Corollary 2.3 (lines: forward passengers at every makespan).** On a line instance with $p \le t$, if some
feasible plan has makespan at most $M$, then some feasible plan of makespan at most $M$ carries passengers on
forward flights only and a passenger on every forward flight.

*Proof.* The line paper's Theorem 12.4 gives a feasible plan of makespan at most $M$ whose planes fly over every
gap backwards exactly $t - p$ times. By its Lemma 3.1(a), in such a plan every leg that flies over a gap
forwards carries a passenger and no leg that flies over a gap backwards does. Every leg that is not $x \to x$
flies over a gap; a forward flight flies forwards and the others backwards; the plan of Theorem 12.4 has no leg
$x \to x$ (its legs join adjacent points). $\square$

So on lines what remains of Conjecture 2.1 at costs 0 is template order, in the same plan: a plan of the least
makespan with forward passengers whose planes fly every segment from $C_I$ to $C_I$ first and every segment from
$C_G$ to $C_G$ last. The line paper's canonical order (its Lemma 1.4) is such an order, but the canonical schedule of a
configuration can have a late link that another order avoids (the line paper's Example 7.1), so the plan of Theorem
12.4 does not give one directly. In our sweeps (§2) FW reaches the least makespan of every line instance tested; it
is not proved.

The conclusion of the line paper's Theorem 12.4 itself, and not only forward passengers, held at the least
makespan of every instance where it was tested (below):

**Conjecture 2.4 (exact plans).** Assume (AΔ) and $1 \le p \le t$. If some feasible plan has makespan at most
$M$, then some feasible plan of makespan at most $M$, in template order, carries passengers on forward flights
only and a passenger on every forward flight.

*Tested range*: the line instances of the two `sweep` runs (1,664), the near-line instances (150) and the random
crossed instances (299 in the repository's run, 369 in scratch runs) of §2, at costs 0; not the scratch line
sweeps nor the relay paper's points.

Both conjectures at costs 0 are monotone in $M$ (a plan within $M$ is within $M + 1$), so testing them at the
least makespan tests them at every $M$. In a plan as in Conjecture 2.4 every flight leaving $C_I$ and every flight
reaching $C_G$ carries a passenger, so the planes leave $C_I$ exactly $t$ times and fly back into it exactly $t - p$
times, and the same at $C_G$: the analogue, at the two hubs, of the line paper's exact cover. Conjecture 2.4 implies
Conjecture 2.1 at costs 0. On a line, without template order, it is Corollary 2.3.

**Remark 2.5 (one plane; as many planes as passengers).** Conjectures 2.4 and 2.1 at costs 0 hold when $p = 1$ or $t =
p$. Under (AΔ) the work bound of Proposition 3.7(b) of the note gives every feasible plan a makespan at least $\lceil
(2t - p)\Phi_0/p\rceil$, $\Phi_0 = \min_x (d_x + \bar d_x)$. With $x$ a city of $d_x + \bar d_x = \Phi_0$: for $p = 1$ the
plane flies $C_I \to x \to C_G$ with a passenger $t$ times and $C_G \to x \to C_I$ empty $t - 1$ times in between,
makespan $(2t - 1)\Phi_0$; for $t = p$ every plane flies $C_I \to x \to C_G$ with one passenger, makespan $\Phi_0$. Both
plans have no central flight, carry a passenger on every forward flight and on no other, and are in template order.

**Evidence** (CP-SAT, one worker per solve; every plan of a model is decomposed and simulated by
`flowplan.simulate`; `general_checks.py`, §7).

* *Least makespan, line instances* (costs 0; `sweep`): every line instance with $p = 2$, $n = 4$, $L \le 12$,
  $3 \le t \le 4$ (832; a mirror image counted once) and with $p = 3$, $n \in \{3, 4\}$, $L \le 11$, $4 \le t \le 5$
  (832): FW, forward passengers alone, template order alone, and the exact plans of Conjecture 2.4 with and
  without template order reach the least makespan on all; R misses it on 4 and 2. Scratch runs with the same
  model (FW, forward passengers alone, template order alone, R) over every line instance with $p = 2$, $2 \le n
  \le 4$, $L \le 9$, $t \le 4$ and with $p = 2$, $n = 4$, $L \le 14$, $t \le 4$, and the $p = 3$ range above
  (3,136 instances in all): no miss but R's 15 of §1. On lines the exact classes check Corollary 2.3 (without template
  order) and test it with template order.
* *Least makespan, random crossed instances under (AΔ)* (costs 0; `random`, the relay paper's generator): 300
  instances with $2 \le n \le 4$, $2 \le p \le 4$, $p < t \le \min(8, 2p + 1)$, hub flights from 1 to 12 long (central
  flights up to 24); 299 finished, and every class, R included, reaches the least makespan on all of them. Scratch:
  298 more in the same ranges with the same result, and 71 with $2 \le n \le 5$, $1 \le p \le 5$, $p \le t \le \min(9,
  2p + 1)$, durations up to 10, where the exact plans, FW and R reach it on all (the run was stopped there).
* *Least makespan, near-line instances* (costs 0; `near`): cities at points $(u, v)$ of the plane, $C_I$ at $(0,
  0)$ and $C_G$ at $(0, L)$, every duration the $L^1$ distance ($d = u + v$, $\bar d = u + L - v$; (AΔ) holds, and
  $u = 0$ for every city is a line instance): the line instances where R misses, with one or two cities added off
  the line (60%), and random sets of 3 to 5 points with $u \le 3$ (40%). Of 150 instances, R misses the least
  makespan on 98; FW, forward passengers alone, template order alone and the exact plans on none.
* *Fronts with costs* (`fronts`): 214 line instances (the seven instances where R misses the least makespan named in
  §1 and §7, with two random cost vectors each, and 200 random line instances with $3 \le n \le 5$, $6 \le L \le 12$,
  $2 \le p \le 3$, $t \le p + 2$, costs from 0 to 9), 441 front points: FW reaches $F$ at all of them; R costs
  more at 14, all at the least makespan of the seven instances.

## 3. Chain covers

Fix an instance with durations at least 1 (flowplan's convention: no flight $x \to x$; diagonal legs can be deleted
from every plan, §1 of the flow paper) and a level $M \ge \Phi_0 = \min_x (d_x + \bar d_x)$, the duration of the
shortest route from $C_I$ to $C_G$ under (AΔ) (Lemma 2.1 of the flow paper). The *time-expanded network* $N_M$ has the
nodes $(a, \tau)$, $a$ a location, $\tau \in \{0, \dots, M\}$, the *waiting arcs* $(a, \tau) \to (a, \tau + 1)$ and
the *flight arcs* $(a, s) \to (b, s + \mathrm{dur}(a, b))$ for every flight $a \to b$ and $s + \mathrm{dur}(a, b) \le
M$. A *passenger arc* is a flight arc whose flight neither arrives in $C_I$ nor leaves $C_G$. A *chain* is a path in
$N_M$ from $(C_I, 0)$ to $(C_G, M)$ of waiting arcs and passenger arcs; a *plane path* is a path from $(C_I, 0)$ to
$(C_G, M)$. A *passenger flow* is an integral flow $C$ of $t$ units from $(C_I, 0)$ to $(C_G, M)$ on waiting and
passenger arcs (a sum of $t$ chains, and conversely by decomposition, $N_M$ having no cycle); a *plane flow* is an
integral flow $Y$ of $p$ units from $(C_I, 0)$ to $(C_G, M)$. $C(a)$, $Y(a)$ are their values on the arc $a$.

The feasible plans of makespan at most $M$ correspond to the pairs $(Y, C)$ with $C(a) \le Y(a)$ on every flight
arc: this is the exactness of flowplan's model (the relay paper, §1, and `flowplan.py`): a plan gives
the flows of its routes and of its passengers' chains (Lemma 3.2(a) of the note, which are clean), and a pair
of flows decomposes into $p$ routes and $t$ journeys, the chains on a flight arc being given to distinct planes
flying it.

**Definition 3.0 (fronts).** A *front* is a map $T$ from the locations to $\{-1, 0, \dots, M\}$ with $T(b) \le
T(a) + \mathrm{dur}(a, b)$ for every flight $a \to b$. Its *region* is $U_T = \{(a, \tau) : \tau \le T(a)\}$. A
path *leaves $U_T$ by a flight* if one of its flight arcs goes from a node of $U_T$ to a node outside, and *waits
across $T$* if it uses a waiting arc $(a, T(a)) \to (a, T(a) + 1)$.

A front is a potential in time: it changes along every flight by at most the flight's duration (in both directions
when the table is symmetric). The potentials of Proposition 3.7 of the note, shifted by a time ($T(x) = \tau +
\varphi_x$, with $\varphi = 0$ at $C_I$ and $\Phi$ at $C_G$, wherever the values stay in $\{-1, \dots, M\}$), are
fronts; a front need not be of this form, and its regions are the cuts that Lemma 3.1 needs.

No arc enters a region: a waiting arc cannot, and a flight arc from $(a, s)$, $s > T(a)$, to $(b, s +
\mathrm{dur}(a, b))$ with $s + \mathrm{dur}(a, b) \le T(b) \le T(a) + \mathrm{dur}(a, b)$ would need $s \le T(a)$.
So a path from a node of $U_T$ to a node outside leaves it exactly once, by a flight or by waiting across $T$.
In the line paper (§12) the fronts are taken in the gap network and only the backward crossings constrain them,
because the forward crossings are fixed there (Lemma 3.3 below).

**Lemma 3.1 (chain covers).** Let $C$ be a passenger flow. The following are equivalent.

* (a) Some plane flow $Y$ has $Y(a) \ge C(a)$ on every flight arc: $p$ planes fly the chains.
* (b) For every front $T$ with $T(C_I) \ge 0$ and $T(C_G) \le M - 1$, the flight arcs leaving $U_T$ carry at most
  $p$ units of $C$.
* (b') For every such front, at least $t - p$ units of $C$ wait across $T$.

*Proof.* (b) $\Leftrightarrow$ (b'): $(C_I, 0) \in U_T$ and $(C_G, M) \notin U_T$, so each of the $t$ units leaves
$U_T$ exactly once, by a flight or by waiting across $T$.

(a) $\Rightarrow$ (b): each plane path leaves $U_T$ exactly once. A unit of $C$ that leaves by the flight arc $a$
has $Y(a) \ge C(a)$ planes leaving by $a$; summing over the arcs, at most $p$.

(b) $\Rightarrow$ (a): add the *return arc* $(C_G, M) \to (C_I, 0)$, and bounds: $[C(a), \infty)$ on every flight
arc, $[0, \infty)$ on every waiting arc, $[p, p]$ on the return arc. By Hoffman's circulation theorem (A. J.
Hoffman, 1960; with integral bounds the circulation can be taken integral) a circulation within the bounds
exists iff for every set $S$ of nodes the lower bounds of the arcs entering $S$ add up to at most the upper
bounds of the arcs leaving $S$. If a flight or waiting arc leaves $S$ this holds. Otherwise let $U$ be the
complement of $S$: no flight or waiting arc goes from $S$ to $U$, so $U$ contains, with a node $(b, r)$, every
$(b, r')$ with $r' \le r$ and every tail $(a, r - \mathrm{dur}(a, b))$ of a flight arc into $(b, r)$. Let $T(a)$
be the largest $\tau$ with $(a, \tau) \in U$, or $-1$. Then $U = U_T$, and $T$ is a front: if $T(b) \ge
\mathrm{dur}(a, b)$, the flight arc from $(a, T(b) - \mathrm{dur}(a, b))$ to $(b, T(b))$ gives $T(b) -
\mathrm{dur}(a, b) \le T(a)$; otherwise $T(b) \le \mathrm{dur}(a, b) - 1 \le T(a) + \mathrm{dur}(a, b)$. The
arcs entering $S$ are the arcs leaving $U_T$; the only arc that may enter $U_T$ is the return arc. The condition
reads
$$C(\text{flight arcs leaving } U_T) + p\,[(C_G, M) \in U_T \not\ni (C_I, 0)] \le p\,[(C_I, 0) \in U_T \not\ni
(C_G, M)].$$
If $(C_I, 0) \in U_T$ and $(C_G, M) \notin U_T$ this is (b). If both are in $U_T$ or both outside, no unit of $C$
leaves $U_T$ (a unit inside never leaves, as it would have to come back; a unit outside never enters), and the
condition is $0 \le 0$. If $(C_G, M) \in U_T$ and $(C_I, 0) \notin U_T$, then $T(C_G) = M$ and $T(C_I) = -1$, and
the front property along $C_I \to x \to C_G$ gives $M \le -1 + d_x + \bar d_x$ for every $x$, so $M < \Phi_0$,
which is excluded. So a circulation exists; drop the return arc: a flow of $p$ units with $Y(a) \ge C(a)$ on
every flight arc. $\square$

**Corollary 3.2 (the least makespan is a property of passenger flows).** With durations at least 1 and $M \ge
\Phi_0$, a feasible plan of makespan at most $M$ exists iff some passenger flow satisfies (b) of Lemma 3.1; with
$p$ given, a passenger flow is the passengers' part of a feasible plan iff it satisfies (b). The same holds for
the plans whose passengers ride only the flights of a set $A$ (for instance the forward flights), with the
passenger flows on $A$.

*Proof.* A plan is a pair $(Y, C)$ with $C \le Y$ on flight arcs; Lemma 3.1 gives $Y$ for $C$. $\square$

In the line paper, Theorem 12.4 used the circulation with some arcs *full*. The general form:

**Lemma 3.3 (chain covers with full arcs).** Let $p \le t$, $C$ a passenger flow and $A$ a set of flight arcs.
Some plane flow $Y$ has $Y(a) \ge C(a)$ on every flight arc and $Y(a) = C(a)$ on every arc of $A$ iff, for every set
$U$ of nodes that contains $(C_I, 0)$, not $(C_G, M)$, and with every node the tails of the waiting arcs and of the
flight arcs not in $A$ into it,
$$C(\text{flight arcs leaving } U) - C(\text{arcs of } A \text{ entering } U) \le p,$$
equivalently $C(\text{waiting arcs leaving } U) \ge t - p$.

*Proof.* Hoffman's theorem with the bounds of Lemma 3.1 and $[C(a), C(a)]$ on the arcs of $A$; the sets $S$ with
no arc of infinite capacity from $S$ to its complement $U$ are the complements of the sets $U$ described. The
count: no waiting arc and no flight arc outside $A$ enters $U$, so the flow $C$, which has $t$ more units leaving
$U$ than entering it, has $C(\text{flight arcs leaving } U) + C(\text{waiting arcs leaving } U) - C(\text{arcs of }
A \text{ entering } U) = t$ (a unit may now cross the boundary several times). If $U$ contains
both $(C_I, 0)$ and $(C_G, M)$, or neither, as much of $C$ enters $U$ as leaves it, and the condition is
$C(\text{flight arcs leaving } U) \le C(\text{arcs of } A \text{ entering } U)$, which holds. If $U$ contains
$(C_G, M)$ and not $(C_I, 0)$ (now possible, as flights into $C_G$ may be in $A$), $t$ more units enter than
leave, and the condition, $C(\text{flight arcs leaving } U) + p \le C(\text{arcs of } A \text{ entering } U)$,
reads $p \le t + C(\text{waiting arcs leaving } U)$, which holds as $p \le t$. Without $p \le t$ the lemma can
fail (the reviewer of §9 found such cases with $p > t$). $\square$

The same statement, with the same proof, holds on the line paper's gap network (crossings of single gaps in place
of flights). With $A$ its forward crossings, the sets $U$ are the regions under the line paper's fronts, the
condition is its Lemma 12.3, and the construction of its Theorem 12.4 is this lemma applied to greedy chains.

**Question 3.4 (forward chains).** Assume (AΔ), every flight between two different locations at least 1, $1 \le p
\le t$ and $M \ge \Phi_0$. If a passenger flow satisfies (b) of Lemma 3.1, does a passenger flow on the forward flights
(Definition 0.1) satisfy (b), at the same $M$?

By Corollary 3.2 (and since the chains of Lemma 3.2(a) of the note use only flights that the plan's passengers ride),
a positive answer at every $M$ is the statement that some plan of the least makespan has forward passengers, that is
Conjecture 2.1 at costs 0 without template order; on a line it is Corollary 2.3. The difficulty is that (b) is a
condition on all fronts at once, while a passenger's journey can be replaced by a forward chain only locally (§4.1).

## 4. Where the line argument stops

Theorem 12.4 of the line paper has two halves. The circulation half is Lemma 3.3 above and holds for every
instance. The chain half builds, from a plan, chains on the forward crossings that satisfy the cut condition of
Lemma 3.3. It uses the line twice.

### 4.1 Chains from passengers

On a line a passenger's position is a continuous function of time, so its last forward crossing of each gap is
a forward chain *flown by the planes that carry it* (the line paper, Lemma 12.2(a)): the chain is a re-labelling
of pieces of its own journey in the gap network. The cut condition then follows from the plane flow (Lemma
12.3's counting) after the greedy moves.

In general a journey such as $C_I \to y \to x \to C_G$ with $x \prec y$ (a backward ride) is not a re-labelling
of a forward chain: the forward chains near it ($C_I \to x \to C_G$, $C_I \to y \to C_G$, with any waiting) use
flights that no plane of the plan flies at those times. Lemma 3.1 says what they must satisfy, and the comparison
cannot be made journey by journey. On the line instance $L = 5$ with cities $x$ at 1 and $y$ at 3, let a passenger
fly $C_I \to y$ $[0, 3]$, wait at $y$, fly $y \to x$ $[5, 7]$ and $x \to C_G$ $[7, 11]$ ($M = 11$), and replace its
journey by $C_I \to x$ $[6, 7]$, $x \to C_G$ $[7, 11]$, which reaches $x$ when the journey does. The front $T(C_I) =
6$, $T(x) = 6$, $T(y) = 4$, $T(C_G) = 6$ (it changes by at most the duration along every flight) is crossed by the
journey waiting at $y$ (from 4 to 5) and by the replacement on its flight $C_I \to x$ (from 6, inside, to 7,
outside). So a forward replacement chosen journey by journey can turn a unit that waited across a front into one that
leaves it by a flight, and the count of Lemma 3.1(b) can grow; a proof has to choose the replacements together.
(This instance is a line, where the line paper's chain of last crossings, which leaves $C_I$ at 0 and waits at $x$,
does wait across this front: it is a part of the journey itself in the gap network, which has no analogue in
general.)

The planes of a plan need not be able to carry its passengers forward at all, so the chain half must rebuild the
planes, as the circulation of Theorem 12.4 does.

**Example 4.2 (planes that cannot carry the passengers forward).** $n = 2$, $d = (1, 4)$, $\bar d = (4, 3)$, $d_c(1, 2)
= 4$ ((AΔ) holds, $1 \prec 2$), $t = 3$, $p = 2$, $M = 14$. Plane A flies $C_I \to 1$ $[1,
2]$, $1 \to C_G$ $[2, 6]$, $C_G \to 1$ $[6, 10]$, $1 \to C_G$ $[10, 14]$; plane B flies $C_I \to 2$ $[0, 4]$, $2 \to 1$
$[4, 8]$, $1 \to C_I$ $[8, 9]$, $C_I \to 1$ $[9, 10]$, $1 \to C_G$ $[10, 14]$. Passenger 1 rides A's first two legs;
passenger 2 rides B's $C_I \to 1$ $[9, 10]$ and A's last leg; passenger 3 rides B's $C_I \to 2$, $2 \to 1$ (a backward
ride) and B's last leg. The plan is feasible. On forward flights only, its planes carry at most two passengers: a
passenger leaves $C_I$ on one of the three forward flights $C_I \to 1$ $[1, 2]$, $C_I \to 2$ $[0, 4]$, $C_I \to 1$ $[9,
10]$, each carries one, and no forward flight leaves city 2 (its only flight out is $2 \to 1$, backward). Its
least makespan, 13, and the fact that no plan of makespan 13 has a passenger's chain (Lemma 3.2(a) of the note) on a
central flight that is not forward, are CP-SAT results (proved optimal; `own`).

On random crossed instances (`own`: 60 instances, at the least makespan and the two levels above), a plan with
as many passengers as possible on central flights that are not forward (that number proved optimal) has such a
ride at 100 of the 180 levels;
at 66 of these its own planes cannot carry every passenger on forward flights (a max-flow), and at all 66 another
plan with forward passengers exists (CP-SAT).

### 4.2 The raising step

Lemma 12.3 of the line paper proves the cut condition for greedy chains by *raising* a front at the tail of a
forward crossing that has a free seat and enters the region. In general:

**Lemma 4.1 (raising).** Assume (AΔ). Let $A$ be a set of flights (the *full* ones; the others are *free*), $T$ a
map that satisfies $T(b) \le T(a) + \mathrm{dur}(a, b)$ for every free flight $a \to b$, and $x \to y \in A$ a
flight with an arc from $(x, s)$, $s > T(x)$, to $(y, s + \mathrm{dur}(x, y))$, $s + \mathrm{dur}(x, y) \le
T(y)$ (it enters $U_T$). Raise $T(x)$ to $s$. The result satisfies the same inequalities if, for every free flight
$z \to x$ with $z \ne x$, either $z = y$ or $z \to y$ is a free flight.

*Proof.* Only the inequalities of the free flights into $x$ can fail. For $z = y$: $T(y) + \mathrm{dur}(y, x) \ge
s + \mathrm{dur}(x, y) + \mathrm{dur}(y, x) > s$. Otherwise $T(z) \ge T(y) - \mathrm{dur}(z, y) \ge s + \mathrm{dur}(x, y) -
\mathrm{dur}(z, y) \ge s - \mathrm{dur}(z, x)$, by the free flight $z \to y$ and (AΔ) for $(z, x, y)$. $\square$

In the gap network of a line, the only backward crossing into the tail of a forward crossing starts at its head, so
the hypothesis holds, and the greedy condition (no chain waits at the tail while a forward crossing leaves it with a
free seat) keeps the number of chains waiting across the front from growing. With $A$ the forward flights, the
hypothesis fails for the flight $C_I \to y$ on every instance with a crossed pair $z \prec y$: $C_I \to y$ is full,
the flight $z \to C_I$ is free, and $z \to y$ is forward, hence full. The reviewer of §9 found fronts where the
raising step, applied to such a flight, does break the inequalities (1,014 of its random trials). The greedy move
fails too: in the gap network a chain that waits at the tail of a crossing with a free seat can always take it, since
every chain crosses every gap; in general a chain waiting at $C_I$ for its flight to $x$ has no use for a free seat to
$y \ne x$.

So the line paper's proof does not carry over with the forward flights full. With $A$ the flights leaving $C_I$ only,
the hypothesis of Lemma 4.1 holds (a free flight $z \to C_I$ comes from a city, and $z \to y$ is a free central
flight or $z = y$), but the greedy move fails as above; so this argument does not give even the hub half of Conjecture 2.4
(exactly $t - p$ flights into $C_I$). A proof of Conjecture 2.4, or of Question 3.4, needs another way to build the chains:
the data (§2) are consistent with the conclusion of Theorem 12.4 extending; its proof does not.

## 5. The costs

Phase 2 of the plan (the costs, with the landing caps of the line paper's §13 and the steps G-R2, G-R3 of the relay
paper) was not attempted, since the makespan form is open. The data with costs (§2): FW reaches every front point of
214 line instances, and R misses only the least makespan of the instances of §1; with the relay paper's 598 affected
points, this is all the evidence for Conjecture 2.1 with costs. The landing-quota form of the relay paper (§5.4 there)
and the city-wise form of the line paper (Conjecture 13.1) were not tested here.

## 6. Where the hypotheses are used

* **(AΔ)**: in §1 only as a property of line instances (the line paper's Lemmas 1.1 and 1.2 use the line metric
  itself); in Lemma 4.1 for the triangle $(z, x, y)$. Lemma 3.1, Corollary 3.2 and Lemma 3.3 need no assumption on
  the durations beyond durations at least 1 (no flight $x \to x$; flowplan's convention) and $M \ge \Phi_0$.
* **$p \le t$**: Propositions 1.1 and 1.2 have $t = p + 1$; Lemma 3.1 holds for all $p$ and $t$ (for $p > t$ the
  condition (b') is empty); Lemma 3.3 needs $p \le t$ (in its case where $U$ contains $(C_G, M)$ and not $(C_I,
  0)$), and fails without it.
* **$M \ge \Phi_0$** in Lemma 3.1 excludes, on every instance, regions that contain $(C_G, M)$ and not $(C_I, 0)$;
  under (AΔ), below $\Phi_0$ no plane path and no chain exists (Lemma 2.1 of the flow paper).
* **Costs**: none of §§1, 3, 4 uses them; Proposition 1.1 holds for every cost vector because its conclusion is
  about the makespan.
* **Line instances** in §1: integer positions (durations are natural numbers), cities strictly between the hubs
  and pairwise distinct (the line paper's Definition 0.1).

## 7. Numerical checks

`doc/theory/checks/general_checks.py` checks Propositions 1.1 and 1.2 (enumeration, simulation, solvers), Lemma 3.1
on random chain systems (two independent computations), and runs the evidence of §2 and §4. It imports
`flowplan.py` (simulator, CP-SAT model of $F$), `relay_checks.py` (the layered model of classes, extended here with
full flights) and `line_checks.py` (line configurations, canonical orders, templates). Commands from
`doc/theory/checks`:

| Run | Cases | Result |
|---|---|---|
| `python3 general_checks.py refute 5` | Proposition 1.1; Proposition 1.2 for $k = 2, \dots, 5$ | for each, one line configuration with loads at most the level's (all enumerated), with the forced plane, whose walk lands at the $2k$ cities in the order stated; its canonical template simulated, of makespan $L + 2K$; with `ortools`, for Proposition 1.1 and $k = 2, 3$: no plan one level below, a plan and a plan of FW at the level, no plan of R, R2 or A2 at the level and one above, whose least makespans are two above (26, 14, 23) |
| `python3 general_checks.py highs 3` (needs `highspy`, its own process) | the same three instances | HiGHS without presolve: no plan one level below, a plan at the level, no plan of R, R2 or A2 one level above |
| `python3 general_checks.py cover 2000 1` | 2,000 random chain systems on instances with one or two cities (durations up to 4, $M \le 14$, up to 6 chains), and 133 plans of the flow model | Lemma 3.1: the least number of planes (a minimum flow with lower bounds by a residual max-flow) equals the largest number of chains leaving a front by a flight (every front enumerated) on all; on the plans, at most $p$ |
| `python3 general_checks.py sweep 2 4 4 12 4 6` | every line instance with $p = 2$, $n = 4$, $L \le 12$, $3 \le t \le 4$ (832) | R misses the least makespan on 4 ($L = 12$, $t = 3$: cities 1, 4, 5, 8; 1, 4, 8, 11; 2, 3, 5, 10; 2, 5, 7, 10); FW, `fwd`, `tmpl`, `exact`, `exactFW` on none |
| `python3 general_checks.py sweep 3 3 4 11 5 6` | every line instance with $p = 3$, $n \in \{3, 4\}$, $L \le 11$, $4 \le t \le 5$ (832) | R misses 2 ($L = 11$, $t = 4$: cities 1, 3, 6, 8 and 3, 5, 6, 8); the others none |
| `python3 general_checks.py random 300 11 4 4 8 12 6` | 300 random crossed instances under (AΔ) ($n \le 4$, $p \le 4$, $t \le 8$, hub flights up to 12, central flights up to 24); one left out, a solve not finished | every class reaches the least makespan on the 299 others |
| `python3 general_checks.py near 150 3 6` | 150 near-line instances (§2) | R misses 98; the others none |
| `python3 general_checks.py fronts 200 3 6` | 214 line instances with costs, 441 front points | FW reaches $F$ at every front point; R costs more at 14, all at the least makespan |
| `python3 general_checks.py own 60 5 6` | Example 4.2; 60 random crossed instances, 180 levels | Example 4.2 as stated (the plan simulated, two passengers at most on forward flights by a max-flow, least makespan 13 where no plan has a ride that is not forward, CP-SAT optimal); a plan with a ride that is not forward at 100 levels, whose planes cannot carry every passenger forward at 66, where a plan with forward passengers exists |

Not checked separately: Lemma 3.3 (it is Hoffman's theorem as Lemma 3.1 is; Lemma 3.1 is checked); Lemma 4.1 (a
three-line computation).

## 8. Lean plan

Nothing here is formalised.

* **Proposition 1.1** is a statement about one instance. (a) and (b) need the line paper's Lemmas 1.1 and 1.2 in
  Lean: the coverage corollary `Feasible.coverage` (the gap potential of WorkBound.lean, the line paper's §10) and
  the pieces of a route (an inductive count of turns); then (b) is a finite case analysis on the pieces of two planes
  of load 6, decidable. (c) is a concrete plan, checked by `decide +kernel` against `Feasible` as Example 5.20 of
  the note is. The class R is not defined in Lean; "one segment landing at 4, 1, 11, 8" would be stated on the route
  of a plane directly.
* **Proposition 1.2** for every $k$ is an induction-free counting argument with the same ingredients; the template
  needs relay templates (the relay paper's Proposition 4.2), which are not formalised, or an explicit plan per $k$.
* **Lemma 3.1** needs Hoffman's circulation theorem, or max-flow min-cut for integral flows on a finite acyclic
  network, which Mathlib does not have in this form as far as we know; the rest is the counting of `sum_paxLegs_le`
  style.

## 9. Review and open points

**Independent adversarial review.** A reviewer who had not taken part in the work was given the paper and the
script, asked to check every proof step by step against the cited papers and to probe the claims with scripts of its
own (without solvers: the solver outputs were given to it). It found the proofs of Propositions 1.1 and 1.2,
Corollaries 1.3 and 2.3, Lemmas 3.1, 3.3 and 4.1 correct, and confirmed that Corollary 1.3(a) refutes Conjecture 6.1
of the relay paper as stated there, on an instance inside its stated tested range. It checked by hand every leg and
hand-over of the plan of Proposition 1.1(c), the levels of Proposition 1.2's template, the front of §4.1 and Example
4.2; compared, by brute force over every closed set, Hoffman's condition with the existence of a circulation (about
1,100 comparisons with $p \le t$, no mismatch) and with $p > t$ (124 cases where the condition holds and no plane flow
exists: Lemma 3.3 needs $p \le t$); ran Lemma 4.1 on 20,000 random instances under (AΔ) (no failure under its
hypothesis), and the raising step with the forward flights full (it breaks a front in 1,014 trials); and checked
`min_planes`, `fronts_max`, `forward_within`, the grammars and the equality constraints of the script. Its
findings, all taken into account:

1. The relay paper's generator draws line instances with positive probability (durations are integers), not zero:
   about 9%, 0.3% and $2 \cdot 10^{-4}$ of its draws with two, three and four cities; §1 now says so.
2. "Half of Conjecture 2.1 is proved on lines" claimed too much: Corollary 2.3 controls no cost. Now "its makespan
   form without template order".
3. "R needs makespan 26": the proof gives at least 26, the value 26 is CP-SAT's; now said.
4. Conjecture 2.4 was announced before the line-instance evidence reported the exact classes; the evidence now
   reports them, says that the exact class on lines checks Corollary 2.3, and that testing the least makespan tests
   every $M$ (monotonicity).
5. Lemma 3.3 counted "units that leave minus units that enter", which read literally is always $t$; now stated with
   the flight arcs and the waiting arcs, and with $p \le t$, which is necessary.
6. Example 4.2 rested on CP-SAT for its least makespan and for the absence of rides that are not forward at 13,
   without saying so, and no mode checked it; the text now says what is computed (chains on central flights), and
   `own` checks the example.
7. Question 3.4 lacked hypotheses (durations, $p \le t$, the same $M$); added, with why the equivalence holds.
8. The conjectures had no tested range; added (the relay paper's Conjecture 6.1 failed inside its own).
9. §2 cited the line paper's §§4, 6 for late canonical templates; it is its Example 7.1 (a late link that another order
   avoids), now cited for what it shows.
10. The proofs of §1 delete the legs $x \to x$; the transfer back to the given plan is now argued, and "every
    duration at least 1" is restricted to flights between two different locations.
11. Proposition 1.2 now says "possibly with more landings in between", and the remark after Proposition 1.1 says
    which part of the relay is forced (the word) and which is the template's (the drops and picks).
12. "Settles the open point of Example 5.4" became "proves that no bound independent of $p$ exists"; whether a bound
    such as $2p - 3$ holds stays open, and the comparison with Example 5.4 is now in terms of $p$.
13. §4.2: the hypothesis of Lemma 4.1 fails for the flight $C_I \to y$ (not for every flight); "$z \ne x$" added; "does
    not follow" became "this argument does not give".
14. Notation: $\Phi_0$ for $\min_x (d_x + \bar d_x)$, apart from the potentials' $\Phi$; "up to naming" became
    "correspond"; $M \ge \Phi_0$ in the summary rows; §6 lists the uses of $p \le t$ and $M \ge \Phi_0$.
15. §4.1's example is a line, where the line paper's own chain waits across the front; it now claims only that a
    replacement chosen journey by journey can raise the count.
16. *Script*: the equality-constrained solves did not re-check the grammar, the template order and the forbidden
    passengers on the decomposed plans; they do now.
17. *Script*: `check_forced` checked the walk globally; it now checks, per configuration, that the template has the
    forced walk, and that the forced pieces have only the increasing order (the step of the proof that applies to
    every plan), and fails cleanly on a cyclic template.
18. *Script*: `own` weighted the rides that are not forward against random tie-breaks in one objective (not
    lexicographic for large plans) and accepted solves stopped by the time limit; it now maximises the rides first,
    proved optimal, then breaks ties.
19. *Script*: `fronts` now checks that the front reaches $(2t - p)\,c_{\min}$; `refute` checks that R, R2 and A2 have
    a plan two levels above; docstrings corrected. Every run of §7 was repeated after these changes.

*Second round.* The same reviewer checked the fixes (re-running the forced-configuration check for Proposition 1.1
and $k = 2, \dots, 5$, Example 4.2 without its solver part, the instance counts, and the two plans of Remark 2.5 on
200 random instances, each at exactly the work bound) and found every finding addressed, with leftovers, now fixed:
the evidence for Conjecture 2.4 was claimed at "every instance tested", while the exact classes ran only in some of
the runs (now "where it was tested", with its own tested range); a tested range had been put under Corollary 2.3 by
mistake; the summary row of Question 3.4 lacked its hypotheses; §6 said that no plan exists below $\Phi_0$, which
needs (AΔ); three of the seven instances of the fronts run are named in §7, not §1; the random instances' central
flights reach 24, not 12; and two docstrings of the script.

**Open points.**

* **Conjecture 2.1** (FW reproduces the front) and its makespan form; on lines, the template-order half of its
  makespan form.
* **Question 3.4** (forward chains), equivalently Conjecture 2.1 at costs 0 without template order.
* **The relay paper's Conjecture 6.1** is refuted (Corollary 1.3); its ledger candidacy (the relay paper's §8)
  falls. The relay paper's statements about the data of its study stand: they concern the instances it drew.
* **Ledger.** No entry is changed. Candidates: Propositions 1.1 and 1.2 (proved by hand), Lemma 3.1.
