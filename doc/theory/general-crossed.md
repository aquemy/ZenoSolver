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

6. **One chain at a time** (§§10–13, a second round). Question 3.4 would follow from replacing one chain of a
   passenger flow at a time (Lemma 10.3, with the critical fronts of a chain, which form a lattice). This route fails:
   a chain with a ride that is not forward need not have a forward replacement (Proposition 10.4, by hand); a flow can
   have none for any of its chains, in any decomposition (Proposition 10.5, computed), where a swap of a forward chain
   made first opens the way; and from another flow no sequence of single swaps reaches a forward flow, while replacing
   two chains at once does (Proposition 10.7, computed). Fractional plans can need rides that are not forward (Example
   11.1: the bound by hand, the plan certified in exact arithmetic), so a proof must use integrality. Every failure
   found in the runs involves two cities that are not crossed; on pairwise crossed instances every forward swap tried
   there succeeded (Conjecture 12.1). Question 3.4 stays open.
7. **Pairwise crossed cities** (§14, a third round). Conjecture 12.1 is false: on two crossed cities ($d = (1, 2)$,
   $\bar d = (2, 1)$, $d_c(1, 2) = 2$), with $t = 7$, $p = 3$ and $M = 14$, a chain $C_I \to 2 \to 1 \to C_G$ of a
   flow that meets the cut condition has no forward swap (Proposition 14.6, computed; the plan by hand). When the
   central table is tight on one side ($d_c(x, y) = |d_x - d_y|$ for all cities, or $|\bar d_x - \bar d_y|$), every
   chain is dominated by a forward chain, the chain through its records (on the side of $C_G$, the time reversal of the
   record chain of the reversed chain)
   (Theorem 14.3, proved); so Question 3.4 holds there, also for real flows (Corollary 14.4), which gives the forward
   passengers of Corollary 2.3 on lines again, without the line paper's Theorem 12.4. Without tightness domination
   can fail (Example 14.5, by hand).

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
| Question 3.4: does every passenger flow that satisfies the cut condition give a forward one? | (AΔ), durations $\ge 1$, $1 \le p \le t$ | **open**; equivalent to Conjecture 2.1 at costs 0 without template order; holds on lines, aligned instances, $p = 1$, $t = p$ (§12), and pairwise crossed instances with a tight table (Corollary 14.4); a given chain need not have a forward swap, also when every two cities are crossed (Propositions 10.4, 14.6), and single swaps do not suffice (Propositions 10.5, 10.7); false for fractional flows (Example 11.1) |
| Lemma 4.1: the raising step of the line paper's Lemma 12.3 holds for a full flight $x \to y$ when every free flight $z \to x$ has a free flight $z \to y$ | (AΔ) | proved; with the forward flights full, the hypothesis fails on every instance with a crossed pair (§4.2) |
| A plan's own planes can carry its passengers forward | (AΔ) | false: Example 4.2 (by hand), and 66 of the 100 levels of the `own` run where a plan with a backward ride was found (§4.1) |
| Lemma 10.1: fronts form a lattice on which $W_C$ is modular; a chain's waiting fronts form a sublattice | any instance, durations $\ge 1$ | proved |
| Lemma 10.3: a swap keeps the cut condition iff the new chain waits across every critical front; forward swaps, possibly after neutral ones, from every flow would answer Question 3.4 | any instance, durations $\ge 1$, $M \ge \Phi_0$ | proved; both hypotheses are false in general (Propositions 10.5, 10.7) |
| Proposition 10.4: a chain with a ride that is not forward and no forward replacement; another decomposition, or a neutral swap first, gives one | an instance that satisfies (AΔ) (§10), $t = 4$, $p = 3$, $M = 18$ | proved (by hand; (d) and the side remarks computed) |
| Proposition 10.5: a passenger flow with no forward swap in any decomposition, at the least makespan; a neutral swap then a forward swap reach a forward flow | an instance that satisfies (AΔ) (§10), $t = 7$, $p = 3$, $M = 37$ | computed (minimum cuts and enumeration; CP-SAT); the plan by hand |
| Proposition 10.7: a passenger flow from which no sequence of single swaps that keep the cut condition reaches a forward flow (four flows are reachable), at the least makespan; a swap of two chains at once does | an instance that satisfies (AΔ) (§10), $t = 7$, $p = 3$, $M = 42$ | computed (minimum cuts and enumeration; CP-SAT for the least makespan); the plans by hand |
| Example 11.1: fractional plans need rides that are not forward ($51/23$ planes against at least $9/4$) | an instance that satisfies (AΔ) (§11), $t = 3$, $M = 22$ | the bound $9/4$ by hand; the plan with $51/23$ computed (HiGHS), checked in rational arithmetic |
| Conjecture 12.1: on pairwise crossed instances every chain with a ride that is not forward has a forward swap | (AΔ), every two cities crossed, durations $\ge 1$, $1 \le p \le t$, $M \ge \Phi_0$ | **false**: Proposition 14.6 |
| Theorem 14.3: the record chain of every chain (on the side of $C_G$, the reversal of the record chain of the reversed chain) is forward and dominates it (waits across every front the chain waits across) | (AΔ), every two cities crossed, durations $\ge 1$, $d_c(x, y) = \lvert d_x - d_y\rvert$ for all cities (or $\lvert \bar d_x - \bar d_y\rvert$, by time reversal) | proved |
| Corollary 14.4: Question 3.4 holds (also for real flows) and Conjecture 12.1 holds; some plan of the least makespan has forward passengers | the hypotheses of Theorem 14.3, $M \ge \Phi_0$, $1 \le p \le t$ | proved |
| Example 14.5: a chain that no forward chain dominates | two cities, $d = (1, 2)$, $\bar d = (2, 1)$, $d_c(1, 2) = 2$, $M = 8$ | proved (by hand) |
| Proposition 14.6: a chain of a flow that meets the cut condition, with no forward swap | the instance of Example 14.5, $t = 7$, $p = 3$, $M = 14$ | computed (minimum cuts, front enumeration, CP-SAT; a certificate of ten critical fronts); the plan by hand |
| Lemma 14.7: an excursion $x \to y \to x$ of a chain can be removed, keeping the cut condition and the forward chains that can replace it | any instance, durations $\ge 1$, $M \ge \Phi_0$ | proved |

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
| `python3 general_checks.py swap example` | Propositions 10.4, 10.5 and 10.7 | as stated in §10 (plans simulated, fronts enumerated, every forward chain against the critical fronts, the minimum-cut search, the swaps and sequences of swaps, CP-SAT) |
| `python3 general_checks.py lp example` (needs `highspy`, its own process) | Example 11.1 | as stated in §11: the four fronts against every forward chain, the fractional plan and the duals checked in rational arithmetic |
| `swap`, `every`, `q34`, `pairs`, `lp` on families | §12 | see the table of §12 |
| `fully example`, `fully dominate`, `fully relax`, `fully search` | §14 | see the table of §14.5 |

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
* **Question 3.4** (forward chains), equivalently Conjecture 2.1 at costs 0 without template order. §§10–12 reduce it
  to swaps of one chain (Lemma 10.3), show that single swaps do not suffice (Propositions 10.5, 10.7) and that real
  flows do not (Example 11.1); Conjecture 12.1, the next target there, is false (Proposition 14.6), while Question 3.4
  holds on pairwise crossed instances with a tight table (Corollary 14.4).
* **The relay paper's Conjecture 6.1** is refuted (Corollary 1.3); its ledger candidacy (the relay paper's §8)
  falls. The relay paper's statements about the data of its study stand: they concern the instances it drew.
* **Ledger.** No entry is changed. Candidates: Propositions 1.1 and 1.2 (proved by hand), Lemma 3.1.

## 10. Question 3.4, one chain at a time

*Added in a second round of work on Question 3.4 at costs 0.* It does not answer the question. It reduces it to
replacing one chain of a passenger flow at a time (Lemma 10.3), and shows that the direct form of this reduction
fails: a chain that rides a flight that is not forward need not have a forward replacement (Proposition 10.4), and
some passenger flows have no forward replacement of any of their chains, in any decomposition (Proposition 10.5);
in both examples a swap of a forward chain by another, made first, opens the way, but from a third flow no sequence
of single swaps reaches a forward flow, while replacing two chains at once does (Proposition 10.7). §11 shows that
no argument on
fractional flows answers the question either (Example 11.1). All the examples are lines with one shorter route
added, which makes a city dominate its neighbour; on instances whose cities are pairwise crossed, the runs of §12
met none of these failures.

Throughout §§10–11, every flight between two different locations lasts at least 1, $M \ge \Phi_0$, and *front*
means a front of Definition 3.0 with $T(C_I) \ge 0$ and $T(C_G) \le M - 1$. For a passenger flow $C$ and a front
$T$, $W_C(T) = \sum_a C(a, T(a))$ is the number of units of $C$ that wait across $T$, where $C(a, \tau)$ is the value
of $C$ on the waiting arc $(a, \tau) \to (a, \tau + 1)$, and $0$ if $\tau \in \{-1, M\}$. $C$ *meets the cut condition
with* $p$ if $W_C(T) \ge t - p$ for every front: condition (b') of Lemma 3.1. A *chain of* $C$ is a chain on all of
whose arcs $C \ge 1$; then $C - \kappa$ is a flow of $t - 1$ units, and $C - \kappa + \kappa'$ a passenger flow for
every chain $\kappa'$. A *decomposition* of $C$ is a list of $t$ chains whose sum is $C$; the chains of $C$ are
those of its decompositions. A chain is *forward* if all its flights are (Definition 0.1). A city $y$ *dominates* a
city $x$ if $d_y \le d_x$ and $\bar d_y \le \bar d_x$; two different cities are not crossed iff one of them
dominates the other.

**Lemma 10.1 (the lattice of fronts).** (a) The pointwise minimum $T \wedge T'$ and maximum $T \vee T'$ of two fronts
are fronts, with $U_{T \wedge T'} = U_T \cap U_{T'}$ and $U_{T \vee T'} = U_T \cup U_{T'}$.
(b) For every function $C \ge 0$ on the waiting arcs (a passenger flow, or $C - \kappa$), $W_C(T \wedge T') +
W_C(T \vee T') = W_C(T) + W_C(T')$. Hence the fronts at which $W_C$ is least form a sublattice.
(c) For a chain $\kappa$, the fronts that $\kappa$ waits across form a sublattice, and so do the fronts that it
leaves by a flight.

*Proof.* (a) If $T(b) \le T(a) + \mathrm{dur}(a, b)$ and $T'(b) \le T'(a) + \mathrm{dur}(a, b)$, the same holds for
the minima and for the maxima. The range $\{-1, \dots, M\}$ and the bounds at the hubs are kept, and the regions
compare node by node. (b) At each location, $T \wedge T'$ and $T \vee T'$ take the values $T(a)$ and $T'(a)$, in some
order. If $W_C(T) = W_C(T') = m$ is the least value, the two terms on the left are at least $m$ and add up to $2m$.
(c) A chain starts in every region, ends outside, and leaves each region at exactly one arc, after which it stays
outside (no arc enters a region, §3). So it leaves $U_T \cap U_{T'}$ at the earlier of the arcs at which it leaves
$U_T$ and $U_{T'}$, and $U_T \cup U_{T'}$ at the later one. If both are waiting arcs, so are these; the same for
flight arcs. $\square$

**Definition 10.2 (critical fronts, swaps).** Let $C$ meet the cut condition with $p$, and let $\kappa$ be a chain of
$C$. A front $T$ is *critical for* $\kappa$ if $W_{C - \kappa}(T) = t - p - 1$. A *swap* replaces $\kappa$ by a chain
$\kappa'$, giving $C - \kappa + \kappa'$. The swap is *forward* if $\kappa$ rides a flight that is not forward and
$\kappa'$ is forward, and *neutral* if both are forward.

As $W_C \ge t - p$ and $\kappa$ waits across a front at most once, $W_{C - \kappa} \ge t - p - 1$. The critical
fronts are the fronts across which $\kappa$ waits and exactly $t - p$ units of $C$ wait. When there are any, they are
the fronts at which $W_{C - \kappa}$ is least, so they form a sublattice (Lemma 10.1(b)). They depend on the path
$\kappa$, which $C$ does not determine: two chains of a decomposition that meet at a node can exchange their
suffixes there, and this gives other chains of $C$.

**Lemma 10.3 (swaps).** Let $C$ meet the cut condition with $p$, and let $\kappa$ be a chain of $C$. For a chain
$\kappa'$, the flow $C - \kappa + \kappa'$ meets the cut condition with $p$ iff $\kappa'$ waits across every front
critical for $\kappa$, iff no flight arc of $\kappa'$ leaves the region of a front critical for $\kappa$.
Consequently, for a fixed instance, $p$ and $M$: (a) if every passenger flow that meets the cut condition with $p$ and
has a unit on a flight that is not forward has a forward swap that keeps the cut condition, and more generally (b) if
from every such flow finitely many neutral swaps that keep the cut condition lead to a flow with such a forward swap,
then the answer to Question 3.4 is positive there.

*Proof.* $W_{C - \kappa + \kappa'}(T) = W_{C - \kappa}(T) + [\kappa' \text{ waits across } T]$, which is at least
$t - p$ at every front iff $\kappa'$ waits across every front where $W_{C - \kappa} = t - p - 1$. A chain crosses
each front once, by waiting or by a flight arc that leaves the region. For (a) and (b), start from the passenger flow
that Question 3.4 gives. A neutral swap keeps the number of units of the flow on flight arcs whose flight is not
forward; a forward swap removes a chain with at least one such unit and adds a chain with none, so the number drops.
So after finitely many swaps the flow lies on forward flights, and it still meets the cut condition. $\square$

Whether a forward swap exists is a finite question. By Lemma 10.3 the forward flight arcs that leave the region of a
critical front are forbidden, and a forward replacement exists iff a forward chain avoids them, which a search from
$(C_I, 0)$ decides. Whether a flight arc leaves the region of some critical front is a minimum cut in the closure
network of the proof of Lemma 3.1 (the regions are its closed sets). `general_checks.py swap` does this (§12).

Form (a) fails, in two steps. First, a given chain need not have a forward replacement.

**Proposition 10.4 (a chain without forward replacement).** Take the line $C_I, 1, 2, 3, C_G$ with gaps 3, 3, 3, 1,
add a direct route of length 6 from $C_I$ to city 3, and let every duration be the length of a shortest route:
$d = (3, 6, 6)$, $\bar d = (7, 4, 1)$, $d_c(1, 2) = d_c(2, 3) = 3$, $d_c(1, 3) = 6$. This instance satisfies (AΔ)
(durations of shortest routes); $1 \prec 2$ and $1 \prec 3$, while 2 and 3 are not crossed ($d_2 = d_3$). Let $t = 4$,
$p = 3$, $M = 18$, and let $C$ be the sum of the chains

* $\pi_1$: $C_I \to 1$ $[8, 11]$, $1 \to C_G$ $[11, 18]$;
* $\pi_2$: $C_I \to 1$ $[2, 5]$, $1 \to C_G$ $[11, 18]$;
* $\kappa$: $C_I \to 1$ $[0, 3]$, $1 \to 2$ $[4, 7]$, $2 \to 3$ $[12, 15]$, $3 \to C_G$ $[17, 18]$;
* $\pi_4$: $C_I \to 1$ $[0, 3]$, $1 \to 3$ $[3, 9]$, $3 \to C_G$ $[15, 16]$.

(a) $C$ is the passenger flow of a feasible plan with three planes and makespan 18. Of the four chains, only
$\kappa$ rides a flight that is not forward ($2 \to 3$).
(b) No forward chain $\kappa'$ makes $C - \kappa + \kappa'$ meet the cut condition with $p = 3$.
(c) Exchanging the suffixes of $\kappa$ and $\pi_4$ at the node $(3, 15)$ gives another decomposition of $C$, with
$\kappa^\circ$: $C_I \to 1$ $[0, 3]$, $1 \to 2$ $[4, 7]$, $2 \to 3$ $[12, 15]$, $3 \to C_G$ $[15, 16]$ and
$\pi_4^\circ$: $C_I \to 1$ $[0, 3]$, $1 \to 3$ $[3, 9]$, $3 \to C_G$ $[17, 18]$. In it, the forward swap of
$\kappa^\circ$ by $\kappa''$: $C_I \to 1$ $[0, 3]$, $1 \to 2$ $[4, 7]$, $2 \to C_G$ $[12, 16]$ keeps the cut
condition.
(d) In the first decomposition, the neutral swap of $\pi_4$ by $C_I \to 3$ $[0, 6]$, $3 \to C_G$ $[6, 7]$, then the
forward swap of $\kappa$ by $C_I \to 1$ $[0, 3]$, $1 \to 2$ $[3, 6]$, $2 \to C_G$ $[11, 15]$, keep the cut condition
(computed: minimum cuts).

*Proof.* (a) Plane A flies $C_I \to 1$ $[2, 5]$, $1 \to C_I$ $[5, 8]$, $C_I \to 1$ $[8, 11]$, $1 \to C_G$ $[11, 18]$;
plane B flies $C_I \to 1$ $[0, 3]$, $1 \to 2$ $[4, 7]$, $2 \to 1$ $[7, 10]$, $1 \to C_G$ $[11, 18]$; plane C flies
$C_I \to 1$ $[0, 3]$, $1 \to 3$ $[3, 9]$, $3 \to 2$ $[9, 12]$, $2 \to 3$ $[12, 15]$, $3 \to C_G$ $[15, 16]$,
$C_G \to 3$ $[16, 17]$, $3 \to C_G$ $[17, 18]$. $\pi_1$ rides A's last two legs; $\pi_2$ A's first leg and B's last;
$\kappa$ B's first two legs, then C's $2 \to 3$ and C's last leg; $\pi_4$ C's first two legs and its $3 \to C_G$
$[15, 16]$. Every leg lasts its duration and leaves where the previous leg of its plane arrived, no earlier; no leg
carries two passengers; the hand-overs are in time ($\pi_2$ at 1: arrives 5, leaves 11; $\kappa$ at 2: 7 and 12).
The only flight carrying a passenger that is not forward is C's $2 \to 3$ $[12, 15]$.

(b) Consider the three maps, given by their values at $C_I, 1, 2, 3, C_G$:
$$T_1 = (8, 11, 8, 5, 4), \qquad T_2 = (9, 11, 10, 7, 6), \qquad T_3 = (11, 11, 14, 15, 14).$$
Each is a front: the durations of the nine flights between different locations are 3, 6, 6 (from $C_I$ to 1, 2, 3),
3, 6, 3 (between 1 and 2, 1 and 3, 2 and 3) and 7, 4, 1 (from 1, 2, 3 to $C_G$), and the corresponding differences
are $(3, 0, 3, 3, 6, 3, 7, 4, 1)$, $(2, 1, 2, 1, 4, 3, 5, 4, 1)$ and $(0, 3, 4, 3, 4, 1, 3, 0, 1)$.
Only $\kappa$ waits across each of them:

* $\pi_1$ waits at $C_I$ until 8 and $\pi_2$ at 1 from 5 to 11; both are in the three regions until they reach
  $(1, 11)$ ($T(C_I) \ge 8$, $T(1) = 11$) and leave them by their flight $1 \to C_G$ $[11, 18]$, as $T(C_G) \le 14$;
* $\pi_4$ leaves $U_{T_1}$ and $U_{T_2}$ by its flight $1 \to 3$ $[3, 9]$ ($T(1) = 11$, $T(3) \le 7$); it waits at 3
  from 9 to 15 and leaves $U_{T_3}$ by its flight $3 \to C_G$ $[15, 16]$ ($T_3(3) = 15$, $T_3(C_G) = 14$);
* $\kappa$ waits at 2 from 7 to 12, so across $T_1$ (over $[8, 9]$) and $T_2$ (over $[10, 11]$); it stays in
  $U_{T_3}$ until it reaches 3 at 15 ($T_3(2) = 14 \ge 12$, $T_3(3) = 15$) and waits across $T_3$ over $[15, 16]$.

So $W_{C - \kappa}(T_i) = 0 = t - p - 1$: the three fronts are critical for $\kappa$. By Lemma 10.3 it suffices that
every forward chain leaves one of the three regions by a flight. A forward chain waits across $T$ iff it is on the
ground at some location $a$ over $[T(a), T(a) + 1]$. Here this means:

* for $T_1$: it leaves $C_I$ at 9 or later, or is at 1 over $[11, 12]$, at 2 over $[8, 9]$ or at 3 over $[5, 6]$;
* for $T_2$: it leaves $C_I$ at 10 or later, or is at 1 over $[11, 12]$, at 2 over $[10, 11]$ or at 3 over $[7, 8]$;
* for $T_3$: it leaves $C_I$ at 12 or later, or is at 1 over $[11, 12]$, at 2 over $[14, 15]$, at 3 over
  $[15, 16]$, or at $C_G$ by 14.

(No chain reaches $C_G$ by 6: $d_x + \bar d_x \ge 7$.) A forward chain lands at cities in increasing $\prec$ order,
and 2, 3 are not crossed, so its route is $C_I\,x\,C_G$ ($x = 1, 2, 3$), $C_I\,1\,2\,C_G$ or $C_I\,1\,3\,C_G$; it
reaches $C_G$ by 18.

* $C_I\,1\,C_G$ leaves 1 by $18 - 7 = 11$, so it is never at 1 over $[11, 12]$. For $T_3$ it must then reach $C_G$
  by 14 (leaving $C_I$ at 12 or later, it reaches 1 at 15), so it leaves 1 by 7. For $T_1$ it must then leave $C_I$
  at 9 or later, and reaches 1 at 12: a contradiction.
* $C_I\,2\,C_G$ leaves 2 by 14. For $T_3$ it must reach $C_G$ by 14 (leaving $C_I$ at 12 or later it reaches 2 at 18;
  being at 2 over $[14, 15]$ means leaving it at 15), so it leaves 2 by 10. For $T_2$ it must then leave $C_I$ at 10
  or later, and reaches 2 at 16: a contradiction.
* $C_I\,3\,C_G$ reaches 3 at 6 or later, so not over $[5, 6]$: for $T_1$ it leaves $C_I$ at 9 or later and reaches 3
  at 15 or later, so not over $[7, 8]$: for $T_2$ it leaves $C_I$ at 10 or later, reaches 3 at 16 or later and $C_G$
  at 17 or later. For $T_3$ it would have to leave $C_I$ at 12 or later (then it reaches $C_G$ at 19), or be at 3
  over $[15, 16]$, or at $C_G$ by 14: a contradiction.
* $C_I\,1\,2\,C_G$ leaves 2 by 14 and reaches 2 at least 3 after leaving 1. For $T_3$: leaving $C_I$ at 12 or later
  it reaches 2 at 18; being at 1 over $[11, 12]$ it reaches 2 at 15 or later; being at 2 over $[14, 15]$ it leaves 2
  at 15. So it reaches $C_G$ by 14, and leaves 2 by 10, 1 by 7 and $C_I$ by 4. Then it is neither at $C_I$ at 10,
  nor at 1 over $[11, 12]$, nor at 2 over $[10, 11]$, and leaves $T_2$ by a flight.
* $C_I\,1\,3\,C_G$ reaches 3 at least 6 after leaving 1, at 9 at the earliest, so not over $[5, 6]$; for $T_1$ it
  leaves $C_I$ at 9 or later or is at 1 over $[11, 12]$, and in both cases it leaves 1 at 12 or later, reaches 3 at
  18 or later and $C_G$ at 19 or later: a contradiction.

(c) The suffixes of $\kappa$ and $\pi_4$ from $(3, 15)$ are exchanged; both chains are at 3 at 15, so this is a
decomposition of $C$. The plan of (a) with C's legs $2 \to 3$ $[12, 15]$ and $3 \to C_G$ $[15, 16]$ replaced by
$2 \to C_G$ $[12, 16]$ (the route $2, 3, C_G$ is a shortest route, of length 4) is feasible: $\kappa''$ rides B's
first two legs and C's $2 \to C_G$; $\pi_4^\circ$ rides C's first two legs and its last; $\pi_1$, $\pi_2$ as before.
Its passenger flow is $C - \kappa^\circ + \kappa''$, and three planes fly it. (d) is a computation
(`general_checks.py swap example`), found by the first review. $\square$

In the decomposition $\kappa, \pi_4$, the shortcut $2 \to C_G$ of $\kappa$ removes its wait at 3 from 15 to 17, which
$T_3$ needs; in the decomposition $\kappa^\circ, \pi_4^\circ$ that wait belongs to $\pi_4^\circ$ and stays (the
aligned paper's normal form exchanges the futures of planes in an analogous way). In this instance the least makespan
is 16, for all plans and for plans with forward passengers, and at 18 replacing $\kappa$ together with any one of the
three other chains by two forward chains keeps the cut condition (CP-SAT).

Second, a flow can have no forward swap at all.

**Proposition 10.5 (a flow without forward swap; computed).** Take the line $C_I, 1, 2, 3, C_G$ with gaps 2, 6, 2, 1
and a direct route of length 8 from $C_I$ to city 3: $d = (2, 8, 8)$, $\bar d = (9, 3, 1)$, $d_c(1, 2) = 6$,
$d_c(2, 3) = 2$, $d_c(1, 3) = 8$. Again $1 \prec 2$, $1 \prec 3$, and 2, 3 are not crossed. Let $t = 7$, $p = 3$ and
$M = 37$, the least makespan of this instance, and let $C$ be the sum of the chains

* $C_I \to 1$ $[0, 2]$, $1 \to 2$ $[14, 20]$, $2 \to C_G$ $[26, 29]$;
* $C_I \to 2$ $[0, 8]$, $2 \to C_G$ $[12, 15]$;
* $C_I \to 3$ $[0, 8]$, $3 \to C_G$ $[8, 9]$;
* $C_I \to 2$ $[4, 12]$, $2 \to 3$ $[18, 20]$, $3 \to C_G$ $[36, 37]$;
* $C_I \to 2$ $[18, 26]$, $2 \to C_G$ $[32, 35]$;
* $C_I \to 3$ $[28, 36]$, $3 \to C_G$ $[36, 37]$, twice.

Three planes fly them: $C_I\,1\,C_I\,2\,C_G\,2\,3\,C_I\,3\,C_G$ (legs at 0, 2, 4, 12, 15, 18, 20, 28, 36),
$C_I\,2\,1\,2\,1\,C_I\,3\,C_G$ (at 0, 8, 14, 20, 26, 28, 36) and $C_I\,3\,C_G\,3\,C_I\,2\,C_G\,3\,2\,C_G\,3\,C_G$
(at 0, 8, 9, 10, 18, 26, 29, 30, 32, 35, 36), each leg leaving at the time given and lasting its duration. The
first chain rides the first plane's first leg, the second plane's $1 \to 2$ and the third plane's $2 \to C_G$
$[26, 29]$; the second rides the second plane's first leg and the first plane's $2 \to C_G$ $[12, 15]$; the third
rides the third plane's first two legs; the fourth the first plane's $C_I \to 2$, $2 \to 3$ and last leg; the fifth
the third plane's $C_I \to 2$ and $2 \to C_G$ $[32, 35]$; the last two the first plane's $C_I \to 3$ with the second
plane's last leg, and the second plane's $C_I \to 3$ with the third plane's last leg. $C$ has one unit on a flight
that is not forward, $2 \to 3$ $[18, 20]$, and two chains of $C$ ride it: the fourth chain above, and $C_I \to 2$
$[0, 8]$, $2 \to 3$ $[18, 20]$, $3 \to C_G$ $[36, 37]$ (the first legs of the second and of the fourth chain
exchanged at $(2, 12)$, where both are). For neither of them does a forward swap keep the cut condition with
$p = 3$: $C$ has no forward swap. A neutral swap and then a forward swap lead to a flow on forward flights that meets
the cut condition: exchange the last legs of the first and fifth chains at $(2, 26)$, replace the chain $C_I \to 2$
$[18, 26]$, $2 \to C_G$ $[26, 29]$ by $C_I \to 3$ $[20, 28]$, $3 \to C_G$ $[28, 29]$, then the fourth chain by
$C_I \to 3$ $[4, 12]$, $3 \to C_G$ $[16, 17]$.

*Status.* The plan is given in full and can be checked by hand. That no forward swap exists is a computation, by two
independent methods (`general_checks.py swap example`): the minimum cuts and the search of Lemma 10.3, and every
front enumerated with every forward chain checked against the critical fronts (32,108 fronts, 8,499 forward
chains); and CP-SAT with the six other chains fixed and the seventh a unit of flow on forward flights, infeasible for
both chains. The two swaps that follow are checked by minimum cuts, and the final flow is flown by three planes
(CP-SAT, simulated); this sequence was found by the first review (§13). The least makespan 37 is a CP-SAT result.

So form (a) of Lemma 10.3 fails, at the least makespan of an instance. In the `swap` runs of §12 two flows had no
forward swap; at one (this proposition comes from it) the search of the script found a neutral swap after which a
forward swap exists, at the other (Proposition 10.7 below comes from it) it found none.

**Remark 10.6 (the shortcut through the critical waits).** The natural forward replacement keeps the waits of
$\kappa$ that matter: the forward chain through the locations where $\kappa$ waits across a critical front, in the
order of $\kappa$, waiting at each from the first to the last such time and flying directly in between, as late as
possible. By (AΔ) the route of $\kappa$ between two of these locations is no shorter than the direct flight, so the
timing works, and the chain waits across every critical front whenever consecutive locations are joined by a forward
flight. (When they are $C_I$ and $C_G$, no flight joins them: the chain flies through the first city $x$ of $\kappa$,
and $d_x + \bar d_x$ is at most the duration of $\kappa$'s route from $C_I$ to $C_G$, again by (AΔ).) Consecutive
locations need not be joined by a forward flight, also on line instances; the search of Lemma 10.3 then looks for
another forward replacement, which waits elsewhere. The runs of §12 count these cases.

Third, single swaps may not reach a forward flow at all. A second flow found by the runs (§12), reduced to the three
cities it uses:

**Proposition 10.7 (no short sequence of swaps; computed).** Take the line $C_I, 1, 2, 3, C_G$ with gaps 1, 3, 6, 4
and a direct route of length 9 from city 1 to $C_G$: $d = (1, 4, 10)$, $\bar d = (9, 10, 4)$, $d_c(1, 2) = 3$,
$d_c(1, 3) = 9$, $d_c(2, 3) = 6$. It satisfies (AΔ); $1 \prec 3$ and $2 \prec 3$, while city 1 dominates city 2. Let
$t = 7$, $p = 3$ and $M = 42$, the least makespan of this instance, and let $C$ be the sum of the chains

* $C_I \to 1$ $[0, 1]$, $1 \to C_G$ $[1, 10]$;
* $C_I \to 1$ $[0, 1]$, $1 \to C_G$ $[3, 12]$;
* $C_I \to 2$ $[0, 4]$, $2 \to 3$ $[20, 26]$, $3 \to C_G$ $[38, 42]$;
* $C_I \to 1$ $[2, 3]$, $1 \to 2$ $[7, 10]$, $2 \to C_G$ $[32, 42]$;
* $C_I \to 1$ $[14, 15]$, $1 \to C_G$ $[15, 24]$;
* $C_I \to 1$ $[22, 23]$, $1 \to C_G$ $[25, 34]$;
* $C_I \to 1$ $[24, 25]$, $1 \to C_G$ $[33, 42]$.

Three planes fly them: $C_I\,1\,C_I\,1\,C_G\,1\,C_I\,1\,C_I\,1\,C_G\,3\,C_G$ (legs at 0, 1, 2, 3, 12, 21, 22, 23,
24, 25, 34, 38), $C_I\,1\,C_G\,3\,2\,3\,2\,C_G$ (at 0, 1, 10, 14, 20, 26, 32) and $C_I\,2\,1\,2\,1\,C_I\,1\,C_G\,1\,C_G$
(at 0, 4, 7, 10, 13, 14, 15, 24, 33); the first chain rides the second plane's first two legs, the second the first
plane's first and fourth legs, the third the third plane's first leg, the second plane's $2 \to 3$ and the first
plane's last leg, the fourth the first plane's third leg, the third plane's $1 \to 2$ and the second plane's last
leg, the fifth the third plane's $C_I \to 1$ and $1 \to C_G$ $[15, 24]$, the sixth the first plane's legs at 22 and
25, and the seventh the first plane's leg at 24 and the third plane's last leg. $C$ has one unit on a flight that is
not forward, $1 \to 2$ $[7, 10]$, from a city to one it dominates. Then:

* (a) no chain of $C$ that rides it (in any decomposition) has a forward swap that keeps the cut condition with
  $p = 3$;
* (b) the flows reachable from $C$ by single swaps that keep the cut condition at every step, each replacing any chain
  of the current flow (any decomposition) by any passenger chain, forward or not, are four: $C$; $C$ with the third
  chain's suffix replaced, $C_I \to 2$ $[0, 4]$, $2 \to 3$ $[32, 38]$, $3 \to C_G$ $[38, 42]$ for the chain $C_I \to 2$
  $[0, 4]$, $2 \to C_G$ $[32, 42]$ of another decomposition; and two flows with one more unit on $1 \to 2$ $[1, 4]$.
  None lies on forward flights;
* (c) replacing the fourth and fifth chains together by $C_I \to 1$ $[2, 3]$, $1 \to C_G$ $[7, 16]$ and $C_I \to 2$
  $[26, 30]$, $2 \to 3$ $[32, 38]$, $3 \to C_G$ $[38, 42]$ gives a flow on forward flights that meets the cut condition.

*Status.* The plan can be checked by hand. (a) is a computation by the two methods of Proposition 10.5 (88,848 fronts,
10,421 forward chains; the four chains that ride $1 \to 2$ $[7, 10]$ have 9,321, 9,170, 9,410 and 9,259 critical
fronts). (b) is a breadth-first search over flows: for each flow and each of its chains, the passenger flight arcs that
leave the region of a critical front are found by minimum cuts and every chain on the others is enumerated
(`swap_closure`). For (c) the cut condition is checked by a minimum cut and the flow is flown by three planes
(CP-SAT, simulated). The least makespan 42 is a CP-SAT result. A complete CP-SAT model of sequences of $q$ neutral
swaps followed by a forward swap (`sequence_cpsat`) is infeasible for $q = 0, 1, 2$, a cross-check of (b). The first
review found the flow, the second the closure and the pair of (c); `general_checks.py swap example` checks all.

So both forms of Lemma 10.3 are false: on this flow, at the least makespan, no sequence of single swaps of any kind
that keeps the cut condition reaches a flow on forward flights, while replacing two chains at once does. A proof by
swaps has to replace several chains together, as §4.1 anticipated, or to choose its starting flow.

## 11. The fractional relaxation

Hoffman's theorem holds for real bounds, so Lemma 3.1 holds for real flows: a real passenger flow $C$ of $t$ units is
flown by a real plane flow of value $p$ iff $W_C(T) \ge t - p$ at every front, for every real $p$. An argument that
uses only the polyhedral structure of the set of passenger flows that meet the cut condition (a polymatroid or a
submodular flow polytope, a forward point from its extreme points or from linear-programming duality), and not the
integrality of $p$ or of the flows, would prove the real version: for every real $p$, if some real passenger flow
meets the cut condition with $p$, some real flow on forward flights does. The real version is false.

**Example 11.1 (fractional plans need rides that are not forward).** Take the line $C_I, 1, 2, 3, C_G$ with gaps
5, 4, 3, 2 and a direct route of length 8 from $C_I$ to city 3: $d = (5, 9, 8)$, $\bar d = (9, 5, 2)$,
$d_c(1, 2) = 4$, $d_c(2, 3) = 3$, $d_c(1, 3) = 7$; it satisfies (AΔ), $1 \prec 2$, $1 \prec 3$, and city 3
dominates city 2 ($d_3 < d_2$, $\bar d_3 < \bar d_2$). Let $t = 3$ and $M = 22$. Then

* (a) some fractional plan with all passenger flights has $51/23 \approx 2.217$ planes;
* (b) every fractional plan whose passengers ride forward flights only has at least $9/4$ planes.

So for $p = 51/23$ a real passenger flow meets the cut condition and no real flow on forward flights does.

*Proof of (b).* Take the four fronts, given at $C_I, 1, 2, 3, C_G$,
$$F_1 = (6, 1, -1, -1, -1), \quad F_2 = (12, 7, 3, 4, 2), \quad F_3 = (12, 13, 10, 7, 5), \quad
F_4 = (12, 13, 17, 14, 12)$$
(the durations are 5, 9, 8 from $C_I$, 4, 7, 3 between 1 and 2, 1 and 3, 2 and 3, and 9, 5, 2 to $C_G$; every
difference is within them), and give each flight arc the weight $1/4$ times the number of these regions it leaves.
A route of a plane crosses each front once, so it weighs at most 1. A forward chain leaves $C_I$ by 12, since
$\Phi_0 = 10$; it waits across $F$ iff it is on the ground at some $a$ over $[F(a), F(a) + 1]$, and it never is at 1
over $[13, 14]$ (from 1 every forward route to $C_G$ lasts at least 9), nor at 2 over $[17, 18]$ ($\bar d_2 = 5$).
A location where a front takes the value $-1$ never counts (nothing waits over $[-1, 0]$). So it waits across $F_1$
iff it leaves $C_I$ at 7 or later (it reaches 1 at 5 at the earliest); across $F_2$ iff it is at 1 over $[7, 8]$ (it
cannot be at 2 by 3, at 3 by 4, at $C_G$ by 2, or still at $C_I$ at 13); across $F_3$ iff it is at 2 over $[10, 11]$
(it cannot be at 3 by 7, since $d_3 = 8$, nor at $C_G$ by 5, nor still at $C_I$ at 13); across $F_4$ iff it is at 3
over $[14, 15]$ or reaches $C_G$ by 12. It waits across at most one of them:
leaving $C_I$ at 7 or later it reaches 1 at 12, 2 at 16 and 3 at 15 at the earliest, and $C_G$ at 17; at 1 over
$[7, 8]$ it reaches 2 at 12, 3 at 15 and $C_G$ at 17 at the earliest; at 2 over $[10, 11]$ it cannot go to 3 (2
and 3 are not crossed) and reaches $C_G$ at 16. So every forward chain leaves at least three regions by a flight and
weighs at least $3/4$. For a fractional plan $(Y, C)$ with forward passengers, summing the weights over the flight
arcs, $3 \cdot 3/4 \le \sum w\,C \le \sum w\,Y \le p$ (decompose $C$ into $t$ units of forward chains and $Y$ into
$p$ units of routes). $\square$

*(a) is a computation, certified in exact arithmetic* (`general_checks.py lp example`). HiGHS solves the linear
program of the least number of planes of a fractional plan: $2.2174$ with all passenger flights, $2.25$ with forward
ones (the same when every forward flight must also be full). The script rounds HiGHS's first solution to fractions
(they come out with denominator 23) and checks in rational arithmetic that it is a fractional plan (flow
conservation, $C \le Y$ on flight arcs, no passenger into $C_I$ or out of $C_G$) with $51/23$ planes. It also checks
(b) twice: the four fronts against every forward chain, and HiGHS's duals of the rows $C \le Y$, rounded to
fractions, as weights. By (b), every such plan has a unit on a flight that is not forward; in the one HiGHS returned
it is $2 \to 3$, from a city to one that dominates it.

So a proof of Question 3.4 has to use integrality: of $p$, or of the flows. In the `lp` runs of §12 the relaxations
(all passenger flights, forward ones, exact ones) differed only on instances with two cities that are not crossed,
and never by enough to separate two integers. In scratch runs that are not in the script (350 random instances with
$p \in \{2, 3\}$, with and without such pairs) the least level at which the relaxation with $p$ planes is feasible was
the least makespan with $p$ planes, for all plans and for exact plans, on every instance.

## 12. Evidence and what remains

**Runs** (`general_checks.py`, commands from `doc/theory/checks`; CP-SAT one worker per solve, HiGHS in its own
process). Families of crossed instances under (AΔ), costs 0, $2 \le p \le 3$, $p < t \le 2p + 1$: `line` (line
instances), `l1` (cities at points of the plane with the $L^1$ durations, as `near`, offsets up to 4), `metric`
(shortest routes in random weighted graphs), `tree` (tree metrics), `chord` (a line with up to three shorter routes
added, as in §§10–11); the suffix `_total` keeps instances whose cities are pairwise crossed.

| Run | Cases | Result |
|---|---|---|
| `python3 general_checks.py swap line 300 4 2 3 5 8 3` | 300 line instances, $3 \le n \le 5$, $L \le 14$; 512 plans with as many rides that are not forward as possible (CP-SAT, proved optimal), at $M^*$, $M^* + 1$, $M^* + 2$ | 893 forward swaps; the shortcut of Remark 10.6 was not forward 30 times, and the search found another forward replacement each time; no other decomposition needed; every final forward system flown by $p(C)$ planes and simulated |
| `python3 general_checks.py swap l1_total 300 5 2 3 5 7 3` | 300 pairwise crossed $L^1$ instances, $3 \le n \le 5$; 396 plans | 571 forward swaps; shortcut not forward 14 times; no other decomposition needed; all flown and simulated |
| `python3 general_checks.py swap metric_total 300 6 2 3 4 8 3` | 300 pairwise crossed graph metrics, $3 \le n \le 4$; 399 plans | 614 forward swaps; shortcut not forward 11 times; no other decomposition needed; all flown and simulated |
| `python3 general_checks.py swap l1 400 7 2 3 6 7 3` | 400 $L^1$ instances, $3 \le n \le 6$; 692 plans | 1,091 forward swaps; shortcut not forward 12 times; another decomposition needed 4 times; no forward swap in any decomposition 2 times, both with $t = 7$, $p = 3$: at the first a neutral swap first gave one (Proposition 10.5, with the two cities the flow does not use deleted), at the second the search found none (Proposition 10.7, likewise reduced); a swap of two chains at both |
| `python3 general_checks.py every line 200 21 2 3 5 8 2` | 200 line instances, $3 \le n \le 5$; 174 flows of plans as above, at $M^*$ and $M^* + 1$ | 613 chains of these flows (any decomposition) that ride a flight that is not forward, 608 with critical fronts: each has a forward swap |
| `python3 general_checks.py every l1_total 200 22 2 3 5 7 2` | 200 pairwise crossed $L^1$ instances, $3 \le n \le 5$; 132 flows | 762 such chains, 753 with critical fronts: each has a forward swap |
| `python3 general_checks.py every metric_total 200 23 2 3 4 8 2` | 200 pairwise crossed graph metrics, $3 \le n \le 4$; 113 flows | 510 such chains, 482 with critical fronts: each has a forward swap |
| `python3 general_checks.py swap metric 400 3 2 3 5 8 3` | 400 graph metrics, $3 \le n \le 5$; 598 plans | 999 forward swaps; shortcut not forward 9 times; no other decomposition needed; all flown and simulated |
| `python3 general_checks.py swap chord 300 12 2 3 5 3 3` | 300 lines with chords, $3 \le n \le 5$, gaps up to 3; 548 plans | 928 forward swaps; shortcut not forward 5 times; another decomposition needed once; all flown and simulated |
| `python3 general_checks.py q34 metric 600 2 2 3 5 8` | 600 graph metrics, $3 \le n \le 5$ | forward passengers reach the least makespan on all |
| `python3 general_checks.py q34 l1 600 3 2 3 6 7` | 600 $L^1$ instances, $3 \le n \le 6$; 3 left out (a solve not finished) | the same on the 597 others |
| `python3 general_checks.py q34 tree 600 4 2 3 5 6` | 600 tree metrics, $3 \le n \le 5$; 4 left out | forward passengers reach the least makespan on the 596 others |
| `python3 general_checks.py q34 chord 500 11 2 3 6 3` | 500 lines with chords, $3 \le n \le 6$, gaps up to 3; 7 left out | the same on the 493 others |
| `python3 general_checks.py pairs 6 2` | every two-city crossed instance under (AΔ) with hub durations up to 6 (847), with $(p, t) \in \{(2, 3), (2, 4), (2, 5), (3, 4), (3, 5)\}$: 4,235 | forward passengers reach the least makespan on all |
| `python3 general_checks.py lp l1 300 5 2 2 5 6` (needs `highspy`) | 300 $L^1$ instances, $2 \le n \le 5$, $3 \le t \le 7$, about 13 sampled levels each between $\Phi_0$ and $3\Phi_0$ | pairwise crossed: 749 levels, the three relaxations agree at all; the others: 3,215 levels, forward above all at 3, exact above forward at none; the least integer above the two values never differs |
| `python3 general_checks.py lp metric 300 8 2 2 4 8` (needs `highspy`) | 300 graph metrics, $2 \le n \le 4$ | pairwise crossed: 1,175 levels, no difference; the others: 2,562 levels, forward above all at 1, exact above forward at none; the integers never differ |

**Hypotheses.** Lemmas 10.1 and 10.3 need no assumption on the durations beyond those of Lemma 3.1 (durations at least
1, $M \ge \Phi_0$); Remark 10.6 uses (AΔ) for its timing. The instances of Propositions 10.4, 10.5, 10.7 and Example
11.1 satisfy (AΔ), have a crossed pair and $p \le t$, so they lie within the hypotheses of Question 3.4 (Example 11.1
for real $p$).

**What is known about Question 3.4.** It holds on line instances (Corollary 2.3), on instances without a crossed pair
(aligned instances: Theorem 5.12 of the note, machine-checked there, gives a plan without central flights), and for
$p = 1$ or $t = p$ (Remark 2.5). In general it is open; it is Conjecture 2.1 at costs 0 without template order, and
Conjecture 2.4 is stronger (template order, every forward flight full). The new runs add 2,286 random instances of
four families and every two-city crossed instance with hub durations up to 6 (847 instances, five $(p, t)$ each),
without a counterexample.

**The precise gap.** By Lemma 10.3, Question 3.4 would follow from forward swaps of one chain at a time, possibly
after neutral ones. What is known about this route:

1. A given chain with a ride that is not forward need not have a forward swap (Proposition 10.4, proved by hand).
   Another decomposition of the flow, or a neutral swap of another chain made first, can provide one.
2. A flow can have no forward swap at all, at the least makespan of its instance (Proposition 10.5, computed), so form
   (a) of Lemma 10.3 is false; a neutral swap followed by a forward swap reaches a forward flow there. From another
   flow, also at the least makespan, no sequence of single swaps of any kind that keep the cut condition reaches a
   forward flow, while replacing two chains at once does (Proposition 10.7, computed), so form (b) is false too. A
   proof by swaps has to replace several chains together (§4.1 anticipated it), or to choose the flow it starts from;
   no rule for either is known, and whether a bounded number of chains always suffices is open.
3. Arguments on real flows cannot work (Example 11.1): the integrality of the flows or of $p$ must enter.

Every failure found in the runs involves two cities that are not crossed, and the four examples have the same shape:
a line with one shorter route added (from $C_I$ to its last city, or from its first city to $C_G$), which makes a city
dominate its neighbour. On instances whose cities
are pairwise crossed, the runs found a forward swap for every chain they tried, and the relaxations always agreed
(the `line`, `_total`, `every` and `lp` runs above: 1,307 plans and 2,078 forward swaps; 1,885 chains of 419 flows;
1,924 levels). This suggests the next target:

**Conjecture 12.1 (forward swaps, pairwise crossed cities).** Assume (AΔ), every two cities crossed, every flight
between two different locations at least 1, $1 \le p \le t$ and $M \ge \Phi_0$. If a passenger flow meets the cut
condition with $p$, every chain of it that rides a flight that is not forward has a forward swap that keeps the cut
condition.

*Refuted in §14* (Proposition 14.6, two cities, three levels above the least makespan). *Tested range* (the `line`,
`_total` and `every` runs above): plans with as many rides that are not forward as
possible, at the least makespan and above, $p = p(C)$ (the least number of planes of the flow; for a larger $p$ no
front is critical and every chain has a forward swap); in the `swap` runs, at every step, the first chain of the
current decomposition that rides a flight that is not forward; in the `every` runs, every chain of the flow (any
decomposition) that does; $3 \le n \le 5$, $2 \le p \le 3$, $t \le 2p + 1$, symmetric tables. Not tested: larger
instances, directed tables, flows that are not those of such plans.

By Lemma 10.3 it implies Question 3.4 on such instances, which contain the line instances (where Question 3.4 is
Corollary 2.3). It is stated for every chain, so that, there, the decomposition would not matter. On lines the line
paper's chain of last crossings is the natural replacement; in general a forward chain chosen from $\kappa$ alone can
leave a front that $\kappa$ waits across (§4.1), so the critical fronts, which depend on the other chains, have to
enter. Instances with pairs of cities that are not crossed need a separate idea: when no pair is crossed, the aligned
theorem makes central rides useless, but when both kinds of pairs are present a given flow can have a ride that is
not forward that no forward swap removes (Propositions 10.4, 10.5), or that no sequence of single swaps removes
(Proposition 10.7), and fractional plans can need such rides (Example 11.1).

Since Question 3.4 stays open, neither Conjecture 2.4 nor Conjecture 2.1 is proved at costs 0 here, and the costs
(§5) were not attempted in this round either.


## 13. Review of §§10–12

**Independent adversarial review.** A reviewer who had not taken part in the work was given the paper and the script,
asked to check every proof step by step and to probe the claims with scripts of its own in pure Python (the solver
outputs were given to it). It found Lemmas 10.1 and 10.3, the proof of Proposition 10.4 and the logic of the
certificate of Example 11.1 correct. It checked by hand every leg and hand-over of the plans of Propositions 10.4
and 10.5, the nine differences of each front, which chain crosses which front and how, and the five forward routes
of Proposition 10.4(b); with its own code it recounted the fronts (15,060 and 32,108), the forward chains (498 and
8,499), the critical fronts (1,038; 5,636 and 4,836) and the replacements of $\kappa^\circ$ (9, $\kappa''$ among them);
it solved the two linear programs of Example 11.1 exactly (fractions, its own minimum cut), getting $51/23$ and $9/4$;
and it tested Conjecture 12.1 on every chain of the flows of random plans (lines: 8,085 chains; pairwise crossed,
$n \le 4$: 4,819; no counterexample; one on 5,894 chains of lines with chords, as a calibration). Its findings, all
taken into account:

1. *Error.* The paper concluded from Proposition 10.5 that "some flows need two chains replaced at once". False: a
   neutral swap followed by a forward swap reaches a forward flow there (the sequence now in Proposition 10.5). Lemma
   10.3 now has two forms, (a) forward swaps only, which Proposition 10.5 refutes, and (b) with neutral swaps first,
   which no example refutes; §§0, 10 and 12 were rewritten accordingly.
2. *Overclaim.* "The chain has to be chosen with a decomposition" was too strong: in Proposition 10.4 a neutral swap
   of $\pi_4$ first also works; now part (d). The aligned paper's normal form exchanges the futures of planes, so it
   is called analogous; the critical fronts depend on the path $\kappa$, not on a decomposition of $C - \kappa$.
3. *Overclaim.* "A given flow can need [rides that are not forward]": both flows have forward flows at the same $p$
   and $M$; now "a ride that no forward swap removes".
4. *Overclaim.* Statements about the runs read as facts ("every failure involves…", "always worked"); now said of
   the runs of §12.
5. *Gap.* Conjecture 12.1 had no tested range, and the `swap` runs test only the first chain of the current
   decomposition at each step. A tested range was added, with $p = p(C)$ explained, and the mode `every` tests every
   chain of a flow (§12).
6. *Script.* The claim of Proposition 10.5 about replacing two chains was not checked by `swap example`; it now checks
   the sequence of swaps, the plan of the final flow and the swaps of two chains.
7. Conjecture 2.4 was called an equivalent form of Question 3.4; it is stronger.
8. "Dominate" was not defined (and $d_2 = d_3$ in Propositions 10.4 and 10.5); defined in §10, weakly.
9. Lemma 10.1(b) is used for $C - \kappa$; now stated for any nonnegative function on waiting arcs. Lemma 10.3's
   conclusion is now at a fixed instance, $p$ and $M$, and starts from the flow that Question 3.4 gives.
10. Remark 10.6 now says how the shortcut goes from $C_I$ to $C_G$ (through $\kappa$'s first city, by (AΔ)).
11. §11 described HiGHS's outputs (denominator 23, weights in quarters, the rider of $2 \to 3$) as if the script
    enforced them; reworded. The reviewer's four fronts of weight $1/4$ replace the dual certificate as the proof of
    (b), now by hand; the scratch observation is labelled as not in the script, and the relaxations compared are named.
12. *Script.* `q34 example` ran the LP example, `lp example` printed an empty summary line, a docstring cited Lemma
    10.2 for 10.3, and the `chord` family can draw a plain line (§12 now says "up to three shorter routes").
13. §0: hypotheses of the new rows completed; "(AΔ)" for a fixed instance now reads "satisfies (AΔ)".

*After the review.* Finding 1 led to Proposition 10.7: the second flow without forward swap of the runs, reduced to
three cities, was checked for sequences of neutral swaps followed by a forward swap (a complete CP-SAT model).

*Second round.* The same reviewer checked the revision (the plans of Propositions 10.5 and 10.7 again, the hand proof
of Example 11.1(b), the new code, the totals of §12, the completeness of the CP-SAT model of sequences) and found:

1. *Understatement.* Proposition 10.7 claimed only "no sequence of at most three neutral swaps"; the reviewer computed
   the closure of the flow under single swaps of any kind that keep the cut condition (four flows, none forward,
   cross-checked against the script's minimum cuts), which refutes form (b) of Lemma 10.3 and makes the round-one
   statement "some flows need two chains replaced at once" true for this flow. Proposition 10.7 now states it, the
   script computes the closure independently (`swap_closure`, the same four flows), and §§0, 9, 10, 12 were rewritten.
2. The forward flow of Proposition 10.7 can be given by hand: the swap of two chains now in (c).
3. Proposition 10.7(a) is now checked by front enumeration as well as by minimum cuts (the counts agree with the
   reviewer's).
4. Example 11.1(b): three exclusions were tacit (reaching $C_G$ by 2 or by 5, being at 3 over $[7, 8]$, the values
   $-1$); now stated.
5. *Script.* `every_chain` silently tested only the first 300 chains of a flow; it now fails above 3,000, and the `every`
   runs were repeated. The truncation in `neutral_then_forward`'s random search is documented.

## 14. Pairwise crossed cities: Conjecture 12.1 is false; domination on tight tables

*Added in a third round of work on Question 3.4 at costs 0.* It settles Conjecture 12.1, negatively, and proves
Question 3.4 on a family of pairwise crossed instances that contains the line instances.

1. **Domination on tight tables** (Theorem 14.3, proved). Call an instance whose cities are pairwise crossed *tight
   on the side of $C_I$* if $d_c(x, y) = |d_x - d_y|$ for every two cities, and *on the side of $C_G$* if $d_c(x, y)
   = |\bar d_x - \bar d_y|$. On such an instance every chain $\kappa$ is *dominated* by a forward chain, one that
   waits across every front that $\kappa$ waits across: the chain through the *records* of $\kappa$, the cities it
   never returns to nor goes below afterwards (on the side of $C_G$, the time reversal of this construction). So a
   passenger flow that meets the cut condition can be replaced, all its chains at
   once, by a flow on forward flights that meets it too, for real flows as well (Corollary 14.4). Line instances are
   tight on both sides: this proves the forward passengers of Corollary 2.3 a second time, without the line paper's
   Theorem 12.4.
2. **Without tightness, domination can fail** (Example 14.5, by hand). With two cities, $d = (1, 2)$, $\bar d = (2, 1)$,
   $d_c(1, 2) = 2$ and $M = 8$, the chain $C_I \to 2 \to 1 \to C_G$ leaving at 0, 3 and 6 is dominated by no forward
   chain: six of the fronts across which it waits block every forward chain.
3. **Conjecture 12.1 is false** (Proposition 14.6, computed; the plan by hand). On the instance of Example 14.5,
   with $t = 7$, $p = 3$ and $M = 14$, a passenger flow that meets the cut condition has a chain $C_I \to 2 \to 1 \to
   C_G$ (leaving at 3, 6 and 9) with no forward swap that keeps it. By a relaxation solved over every two-city
   instance with hub durations up to 4 and every $M \le 14$ (§14.3), up to the solver and for $t \le 1001$, this chain
   is the only chain $C_I \to 2 \to 1 \to C_G$ that can fail there, and every failure there reduces to it (Lemma
   14.7).
4. **What remains.** The flow of Proposition 14.6 has forward swaps: 22 of the 23 chains of it (in any
   decomposition) that ride a flight that is not forward have one, and after any forward swap of $\pi_1$ this chain
   has one. Question 3.4 on pairwise crossed instances stays open outside the tight tables, and Conjectures 2.1
   and 2.4 at costs 0 stay open on this class, tight or not (template order, full forward flights; Remark 2.5 covers
   $p = 1$ and $t = p$). A proof by swaps has to choose the chain, as on the instances of §10; Theorem 14.3 is what the
   choice of the replacement alone gives.

Throughout §14 the instance satisfies (AΔ), every two cities are crossed, every flight between two different
locations lasts at least 1, $M \ge \Phi_0$, and fronts are those of Definition 3.0 with $T(C_I) \ge 0$ and
$T(C_G) \le M - 1$. Then $\prec$ is a total order on the cities; number them $1 \prec 2 \prec \dots \prec n$, so that
$d_1 < \dots < d_n$ and $\bar d_1 > \dots > \bar d_n$, and put $C_I$ below and $C_G$ above every city. A flight is
forward iff it goes up in this order (Definition 0.1).

### 14.1 Stretches, records, time reversal

**Definition 14.1 (stretches, domination, records).** A chain $\kappa$ that lands at the cities $\ell_1, \dots,
\ell_k$ in this order is on the ground at $\ell_0 = C_I$ during $[\alpha_0, \beta_0] = [0, \beta_0]$, at $\ell_i$
during $[\alpha_i, \beta_i]$, and at $\ell_{k+1} = C_G$ during $[\alpha_{k+1}, \beta_{k+1}] = [\alpha_{k+1}, M]$, with
a leg $\ell_i \to \ell_{i+1}$ from $\beta_i$ to $\alpha_{i+1}$; these are its *stretches* $0, \dots, k + 1$. It waits
across a front $T$ iff $\alpha_i \le T(\ell_i) \le \beta_i - 1$ for some $i$, and then at that stretch only (a chain
leaves a region once, §3). A chain $\kappa'$ *dominates* $\kappa$ if it waits across every front that $\kappa$ waits
across. Stretch $i$ is a *record* if $\ell_i \prec \ell_j$ for every $j > i$; the records are $r_0 = 0 < r_1 < \dots <
r_m = k + 1$, at $x_j = \ell_{r_j}$, so $C_I = x_0 \prec x_1 \prec \dots \prec x_m = C_G$. The *record chain*
$\rho(\kappa)$ leaves $x_{j-1}$ at $\beta_{r_{j-1}}$, flies directly to $x_j$, arriving at $\sigma_j =
\beta_{r_{j-1}} + \mathrm{dur}(x_{j-1}, x_j)$, and waits there until $\beta_{r_j}$ ($j = 1, \dots, m$; it waits at
$C_I$ until $\beta_0$).

$\rho(\kappa)$ is a forward chain: its flights go up, none arrives in $C_I$ or leaves $C_G$, none joins $C_I$ to $C_G$
(the last city $\ell_k$ is a record, and $k \ge 1$ as no flight joins the hubs), and $\sigma_j \le
\alpha_{r_j}$, since $\kappa$ goes from $x_{j-1}$ (leaving at $\beta_{r_{j-1}}$) to $x_j$ (arriving at
$\alpha_{r_j}$) along a route that lasts at least $\mathrm{dur}(x_{j-1}, x_j)$, by (AΔ). For a stretch $i$, the first
record $r_J \ge i$ is at the lowest city of $\ell_i, \ell_{i+1}, \dots$: if $j^*$ is the last index $j \ge i$ with
$\ell_j$ lowest, $j^*$ is a record, and a record $r$ with $i \le r < j^*$ would have $\ell_r \prec \ell_{j^*}$. So
$x_J \preceq \ell_j$ for every $j \ge i$.

**Remark 14.2 (time reversal).** Exchanging $C_I$ and $C_G$, $d$ and $\bar d$, and the time $\tau$ with $M - \tau$
maps an instance under (AΔ) with pairwise crossed cities to another one (the crossed order is reversed), chains to
chains, forward chains to forward chains, and a front $T$ to the front $T^R(a) = M - 1 - T(a)$ (hubs exchanged): the
inequality $T(b) \le T(a) + \mathrm{dur}(a, b)$ becomes $T^R(a) \le T^R(b) + \mathrm{dur}(b, a)$, the bounds at the
hubs and the range $\{-1, \dots, M\}$ are kept, and the waiting arc $(a, T(a)) \to (a, T(a) + 1)$ becomes $(a,
T^R(a)) \to (a, T^R(a) + 1)$ traversed backwards. So a chain waits across $T$ iff its reversal waits across $T^R$,
domination is kept, and a table tight on the side of $C_G$ becomes tight on the side of $C_I$.

### 14.2 Domination on tight tables

**Theorem 14.3 (record chains dominate).** Assume (AΔ), every two cities crossed, every flight between two different
locations at least 1, and $d_c(x, y) = |d_x - d_y|$ for every two cities. Then for every $M$ and every chain
$\kappa$, the record chain $\rho(\kappa)$ is forward and dominates $\kappa$. If instead $d_c(x, y) = |\bar d_x - \bar
d_y|$ for every two cities, the reversal (Remark 14.2) of the record chain of the reversed chain is forward and
dominates $\kappa$.

*Proof.* Put $d_{C_I} = 0$. The hypothesis says $\mathrm{dur}(a, c) = d_c - d_a$ whenever $a \prec c$, $a$ is a city
or $C_I$ and $c$ is a city (for $a = C_I$ this is the definition of $d_c$).

Let $T$ be a front across which $\kappa$ waits, at stretch $i$. If $i$ is a record $r_J$, $\rho(\kappa)$ waits across
$T$ at $x_J$: it is on the ground there during $[\sigma_J, \beta_{r_J}] \supseteq [\alpha_{r_J}, \beta_{r_J}]$
(during $[0, \beta_0]$ if $J = 0$). Otherwise let $r_J$ be the first record after $i$, so $0 \le r_{J-1} < i < r_J$.
The node $(x_{J-1}, \beta_{r_{J-1}})$ is in $U_T$, since $\kappa$ passes it before stretch $i$, where it leaves
$U_T$. The node $(x_J, \beta_{r_J})$ is not: $\kappa$ arrives at $x_J$ at $\alpha_{r_J}$, after leaving $U_T$, so
$T(x_J) < \alpha_{r_J} \le \beta_{r_J}$. Between these two nodes $\rho(\kappa)$ flies $x_{J-1} \to x_J$ and then waits
at $x_J$, so it waits across $T$ iff $T(x_J) \ge \sigma_J$. By §14.1, $x_J \preceq \ell_i$, and $\kappa$ goes from
$x_{J-1}$ (leaving at $\beta_{r_{J-1}}$) to $\ell_i$ (arriving at $\alpha_i \le T(\ell_i)$), so by (AΔ) $T(\ell_i) \ge
\beta_{r_{J-1}} + \mathrm{dur}(x_{J-1}, \ell_i)$. If $\ell_i = x_J$ this is $T(x_J) \ge \sigma_J$. Otherwise $x_J
\prec \ell_i$ (both are cities), and the front inequality for the flight $x_J \to \ell_i$ gives
$$T(x_J) \ge T(\ell_i) - d_c(x_J, \ell_i) \ge \beta_{r_{J-1}} + (d_{\ell_i} - d_{x_{J-1}}) - (d_{\ell_i} - d_{x_J}) =
\beta_{r_{J-1}} + \mathrm{dur}(x_{J-1}, x_J) = \sigma_J.$$
The side of $C_G$ follows by Remark 14.2. $\square$

The proof uses tightness through $\mathrm{dur}(x_{J-1}, \ell_i) \ge \mathrm{dur}(x_{J-1}, x_J) + d_c(x_J, \ell_i)$
for $x_{J-1} \prec x_J \prec \ell_i$ (with (AΔ), equality): $x_J$ lies on a shortest route from $x_{J-1}$ to
$\ell_i$. As $x_{J-1} = C_I$ and any pair $x_J \prec \ell_i$ occur (in the chains $C_I \to \ell_i \to x_J \to C_G$),
the proof uses this inequality in exactly the strength of the tightness on the side of $C_I$; Example 14.5 shows that
without tightness no forward chain at all need dominate.

**Corollary 14.4 (Question 3.4 on tight tables).** Under the hypotheses of Theorem 14.3 (either side), with $M \ge
\Phi_0$ and $1 \le p \le t$:

* (a) if a passenger flow $C$ meets the cut condition with $p$, the flow obtained by replacing every chain of a
  decomposition of $C$ by its dominating chain lies on forward flights and waits across every front at least as often
  as $C$, so it meets the cut condition with $p$: Question 3.4 holds. The same holds for real flows and real $p$
  (decompose a real flow into weighted chains): the relaxations "all" and "forward" of §11 have the same value;
* (b) every chain of such a flow that rides a flight that is not forward has a forward swap that keeps the cut
  condition, its dominating chain: Conjecture 12.1 holds on these instances;
* (c) if some feasible plan has makespan at most $M$, so does a feasible plan whose passengers ride forward flights
  only: the makespan form of Conjecture 2.1 without template order.

*Proof.* (a) $W_C(T)$ is the sum over the chains of a decomposition of the indicator that the chain waits across
$T$, and a dominating chain waits across every front its chain waits across. (b) $W_{C - \kappa + \rho} = W_{C -
\kappa} + [\rho \text{ waits across}] \ge W_C$. (c) Corollary 3.2 and (a). $\square$

Line instances are tight on both sides ($d_c(x, y) = |a_x - a_y| = |d_x - d_y| = |\bar d_x - \bar d_y|$), so (c) on
lines is the forward-passenger part of Corollary 2.3, here without the line paper's Theorem 12.4 and without its
other part (every forward flight full). The family is larger than the lines: with the $L^1$ durations of `near`
(cities at points $(u, v)$, $d = u + v$, $\bar d = u + L - v$, pairwise crossed iff $|u_x - u_y| < |v_x - v_y|$), an
instance is tight on the side of $C_I$ when $u$ never decreases along the order, and on the side of $C_G$ when it never
increases.

*What it gives a solver.* On these instances the least makespan (costs 0) is computed by the flow model with the
passenger arcs restricted to forward flights (Corollary 3.2): every chain then goes up in the order of the cities and
visits each at most once, and the least number of planes of a fractional plan (the linear program of §11) is the same
with and without the restriction. A finite search for the fastest point is the least $M$ at which this restricted
model has a plan (at each level an integer program with two coupled flows, $C \le Y$, on a finite network). Template
order is not proved, so the least makespan is not shown to be a template value of class FW, even here (on lines this
is the open part of §2).

### 14.3 Where domination fails, and the counterexample

**Example 14.5 (a chain that no forward chain dominates).** Two cities, $d = (1, 2)$, $\bar d = (2, 1)$, $d_c(1, 2)
= 2$ (so $1 \prec 2$, (AΔ) holds, and the table is tight on neither side), $M = 8$, and $\kappa$: $C_I \to 2$ $[0,
2]$, $2 \to 1$ $[3, 5]$, $1 \to C_G$ $[6, 8]$. It waits across $T$ iff $T(2) = 2$ or $T(1) = 5$. Writing fronts as
$(T(C_I), T(1), T(2), T(C_G))$, the six maps
$$U_1 = (1, 0, 2, 2),\quad U_2 = (2, 1, 2, 3),\quad U_3 = (4, 3, 2, 2),\quad V_1 = (6, 5, 4, 3),\quad V_2 = (6, 5,
5, 4),\quad V_3 = (6, 5, 7, 6)$$
are fronts (along the flights $C_I\,1$, $C_I\,2$, $1\,2$, $1\,C_G$, $2\,C_G$ the differences are at most 1, 2, 2,
2, 1 in absolute value) across which $\kappa$ waits, and no forward chain waits across all six. A forward chain waits
across $T$ iff it is on the ground at some $a$ over $[T(a), T(a) + 1]$; it reaches 1 at 1, 2 at 2 and $C_G$ at 3 at
the earliest. Let it leave $C_I$ at $\sigma$.

* $C_I\,1\,C_G$, at 1 from $\sigma + 1$ to $\tau \le 6$: for $U_1$ it can be neither at 1 over $[0, 1]$ nor at $C_G$
  over $[2, 3]$, so $\sigma \ge 2$; then for $U_2$, $\sigma \ge 3$; then for $U_3$ (at 1 over $[3, 4]$ needs $\sigma
  \le 2$), $\sigma \ge 5$, so $\sigma = 5$ and it is at 1 at 6 only; it waits across $V_1$ neither at $C_I$ (from 6)
  nor at 1 (over $[5, 6]$) nor at $C_G$ (by 3).
* $C_I\,2\,C_G$, at 2 from $\sigma + 2$ to $\tau \le 7$ and at $C_G$ from $\tau + 1$: it leaves $C_I$ by 5, so
  never waits there across the $V_j$; for $V_3$ it cannot be at 2 over $[7, 8]$, so $\tau \le 5$; for $V_2$ then
  $\tau \le 3$; for $V_1$ then $\tau \le 2$, so $\sigma = 0$, $\tau = 2$, and it waits across $U_1$ neither at
  $C_I$ over $[1, 2]$, nor at 2 over $[2, 3]$, nor at $C_G$ over $[2, 3]$.
* $C_I\,1\,2\,C_G$, reaching 2 at $\sigma + 3$ and $C_G$ at $\sigma + 4$ at the earliest: for $U_1$, $U_2$, $U_3$
  in turn it must leave $C_I$ at 2, 3, 5 or later (at 1 it is too late for them, at 2 and $C_G$ too), and then it
  reaches $C_G$ after 8.

It is the first failure of domination found. Over every pairwise crossed instance with two cities and hub durations
up to 7 (levels up to $\Phi_0 + 6$) and with three cities and hub durations up to 5 (levels up to $\Phi_0 + 5$), and
every chain of at most five legs that rides a flight that is not forward (`fully dominate`): on the tight tables the
record chain, or on the side of $C_G$ the reversal of the record chain of the reversed chain, dominates each of the
25,465 and 24,770 chains (Theorem 14.3; the plain record chain fails on some chains of the tables tight on the side of
$C_G$ only); on the others 205 of
4,396 chains with two cities and 690 of 158,314 with three are dominated by no forward chain, the first of them at $M
= 8$ (this example) and $M = 9$. So domination can fail, on a minority of the chains tested. In Lemma 10.3 the
critical fronts, which depend on the other chains, are therefore needed; Conjecture
12.1 asked whether they always let a forward chain through.

**Proposition 14.6 (Conjecture 12.1 is false; computed).** On the instance of Example 14.5 let $t = 7$, $p = 3$ and
$M = 14$, and let $C$ be the sum of the chains

* $\kappa$: $C_I \to 2$ $[3, 5]$, $2 \to 1$ $[6, 8]$, $1 \to C_G$ $[9, 11]$;
* $\pi_1$: $C_I \to 1$ $[0, 1]$, $1 \to 2$ $[5, 7]$, $2 \to 1$ $[7, 9]$, $1 \to C_G$ $[12, 14]$;
* $\pi_2$: $C_I \to 2$ $[0, 2]$, $2 \to C_G$ $[5, 6]$;
* $\pi_3$: $C_I \to 1$ $[1, 2]$, $1 \to C_G$ $[8, 10]$;
* $\pi_4$: $C_I \to 1$ $[2, 3]$, $1 \to C_G$ $[8, 10]$;
* $\pi_5$: $C_I \to 1$ $[4, 5]$, $1 \to C_G$ $[12, 14]$;
* $\pi_6$: $C_I \to 2$ $[4, 6]$, $2 \to C_G$ $[12, 13]$.

Three planes fly them: $C_I\,1\,C_I\,2\,C_G\,1\,C_G\,1\,C_G$ (legs at 1, 2, 3, 5, 6, 8, 10, 12),
$C_I\,1\,C_I\,1\,C_I\,1\,2\,1\,C_G\,2\,C_G$ (at 0, 1, 2, 3, 4, 5, 7, 9, 11, 12) and $C_I\,2\,C_I\,2\,1\,C_G\,1\,C_G$
(at 0, 2, 4, 6, 8, 10, 12), each leg leaving at the time given and lasting its duration. $\kappa$ rides the first
plane's $C_I \to 2$, the third plane's $2 \to 1$ and the second plane's $1 \to C_G$ $[9, 11]$; $\pi_1$ the second
plane's first leg, $1 \to 2$ and $2 \to 1$, and the first plane's last leg; $\pi_2$ the third plane's first leg and
the first plane's $2 \to C_G$; $\pi_3$ the first plane's first leg and its $1 \to C_G$ $[8, 10]$; $\pi_4$ the second
plane's $C_I \to 1$ $[2, 3]$ and the third plane's $1 \to C_G$ $[8, 10]$; $\pi_5$ the second plane's $C_I \to 1$
$[4, 5]$ and the third plane's last leg; $\pi_6$ the third plane's $C_I \to 2$ $[4, 6]$ and the second plane's last
leg. Then:

* (a) $C$ is the passenger flow of a feasible plan with three planes and makespan 14; $\kappa$ and $\pi_1$ ride the
  flight $2 \to 1$, which is not forward ($1 \prec 2$);
* (b) no forward chain $\kappa'$ makes $C - \kappa + \kappa'$ meet the cut condition with $p = 3$.

So the chain $\kappa$ of a passenger flow that meets the cut condition, on an instance whose two cities are crossed,
has no forward swap: Conjecture 12.1 is false.

*Status.* The plan is given in full and can be checked by hand (hand-overs: $\pi_1$ at 1 from 1 to 5 and from 9 to
12, $\kappa$ at 2 from 5 to 6 and at 1 from 8 to 9, $\pi_2$ at 2 from 2 to 5, $\pi_3$ at 1 from 2 to 8, $\pi_4$ at
1 from 3 to 8, $\pi_5$ at 1 from 5 to 12, $\pi_6$ at 2 from 6 to 12). (b) is a computation by the three methods of
Proposition 10.5 (`general_checks.py fully example`): the minimum cuts and the search of Lemma 10.3; every front
enumerated (474), the 86 critical for $\kappa$, and each of the 442 forward chains leaving one of them by a flight;
and CP-SAT with the six other chains fixed and the seventh a unit of flow on forward flights, infeasible. A
certificate that can be checked without a solver: the ten fronts, at $(T(C_I), T(1), T(2), T(C_G))$,
$$(1, 0, -1, -1),\ (2, 1, 0, -1),\ (4, 3, 5, 4),\ (6, 5, 5, 4),\ (7, 7, 5, 5),\ (9, 8, 7, 6),\ (9, 8, 8, 7),\
(9, 8, 10, 9),\ (11, 12, 12, 11),\ (11, 12, 13, 12)$$
are critical for $\kappa$ (exactly $t - p - 1 = 3$ of the $\pi_j$ wait across each, and $\kappa$ does), and every
forward chain leaves one of them by a flight (checked by the script over the 442 forward chains; a case analysis by
route as in Example 14.5 is possible but long); no fewer than ten critical fronts do (CP-SAT). Moreover no chain at
all, forward or not, other than $\kappa$ itself can take its place (`all_replacements`, minimum cuts).

The least makespan of this instance with $t = 7$ and $p = 3$ is 11, for all plans and for plans with forward
passengers: 11 is the work bound $\lceil (2t - p)\Phi_0 / p \rceil$ of Remark 2.5 ($\Phi_0 = 3$), and the forward
chains $C_I \to 2$ $[4, 6]$, $2 \to C_G$ $[6, 7]$; $C_I \to 1$ $[6, 7]$, $1 \to C_G$ $[7, 9]$; $C_I \to 2$ $[2, 4]$,
$2 \to C_G$ $[10, 11]$; $C_I \to 2$ $[0, 2]$, $2 \to C_G$ $[2, 3]$; $C_I \to 2$ $[0, 2]$, $2 \to C_G$ $[4, 5]$; $C_I
\to 1$ $[0, 1]$, $1 \to C_G$ $[9, 11]$; $C_I \to 1$ $[8, 9]$, $1 \to C_G$ $[9, 11]$ meet the cut condition with three
planes at $M = 11$ (a minimum cut; Lemma 3.1); CP-SAT agrees. At 14, 22 of the 23 chains of $C$ (in any
decomposition) that ride a flight that is not forward have a forward swap, $\kappa$ alone has none, each of the 8
forward swaps of $\pi_1$ leaves $\kappa$ with one, and two swaps reach a flow on forward flights flown by three planes
(simulated).

*How it was found, and how small it is.* Every counterexample on two cities reduces to a chain of the shape of
$\kappa$:

**Lemma 14.7 (excursions).** Let $C$ meet the cut condition with $p$, and let a chain $\kappa$ of $C$ fly $x \to y$
and then $y \to x$ ($x \ne y$ cities) as two consecutive legs. The chain $\tilde\kappa$ that stays at $x$ instead
keeps the cut condition ($C - \kappa + \tilde\kappa$ meets it), and the chains $\kappa'$ for which $C - \kappa +
\kappa'$ meets the cut condition are the same whether they replace $\kappa$ in $C$ or $\tilde\kappa$ in $C - \kappa +
\tilde\kappa$.

*Proof.* The flight arcs of $\tilde\kappa$ are flight arcs of $\kappa$, and none of these leaves the region of a
front critical for $\kappa$ (Lemma 10.3, as $C$ meets the cut condition); so $\tilde\kappa$ waits across every such
front, and $C - \kappa + \tilde\kappa$ meets the cut condition (Lemma 10.3). The fronts critical for $\tilde\kappa$ in
$C - \kappa + \tilde\kappa$ are those critical for $\kappa$ in $C$ (both are defined by $C - \kappa$), and a chain can
replace either iff it waits across all of them (Lemma 10.3). $\square$

On two cities $1 \prec 2$ a chain that rides $2 \to 1$ loses, by Lemma 14.7, every leg $2 \to 1$ preceded by $1 \to 2$
or followed by $1 \to 2$; what is left either is forward (then it is a forward chain that can replace $\kappa$) or is
$C_I \to 2 \to 1 \to C_G$. For such a chain, a flow $C = \Pi + \kappa$ in which it has no forward swap gives a
function $w_a(\tau) \ge 0$, the number of units of $\Pi$ waiting at $a$ over $[\tau, \tau + 1]$, with: $w_a(\tau) = 0$
unless a chain can wait there ($\tau \le M - \Phi_0 - 1$ at $C_I$, $d_a \le \tau \le M - \bar d_a - 1$ at a city $a$,
$\tau \ge \Phi_0$ at $C_G$, by (AΔ)); $W = \sum_a w_a(T(a)) \ge q = t - p - 1$ at every front, and $\ge q + 1$ at the
fronts that $\kappa$ leaves by a flight; and every forward chain leaves by a flight some front with $W = q$. The
relaxation that keeps only these conditions on $w$ (any nonnegative values) is a mixed integer program (`fully relax`,
HiGHS, values of $w$ at most 1000; an actual flow has $W \le t - 1$, as each unit waits across a front at most once,
so it is a necessary condition for $t \le 1001$; the chains that some forward chain dominates, all but 1,091 of those
below, are decided without the integer program). Over every pairwise crossed instance with two cities and hub
durations up to 4, every $M \le 14$ and every chain $C_I \to 2 \to 1 \to C_G$ (12,618 chains at 1,168 pairs of an
instance and a level), it is feasible only for the chain $\kappa$ of Proposition 14.6 at $M = 14$. So, up to the
solver, no two-city instance with hub durations up to 4 has a counterexample to Conjecture 12.1 at a level below 14,
and at 14 every counterexample is on this instance and reduces by Lemma 14.7 to this chain, for any $t \le 1001$ and
any $p$. For this chain at $M = 14$, CP-SAT (`fully search`, a model whose blocking sets have at most twelve fronts,
each flow found checked by minimum cuts and front enumeration) finds flows without forward swap of $\kappa$ for $(t,
p) = (5, 3), (6, 3), (6, 4), (7, 3), (7, 4), (7, 5), (8, 4), (8, 5), (8, 6)$, and none for the other pairs with $t \le
8$: five passengers are the fewest it needs with this chain (within that model). The relaxation without the windows
($w$ allowed everywhere) is feasible already at $M = 10$, and not below, on two-city instances with hub durations up
to 3, for four other chains (`fully relax 3 10 nowin`): that the waiting counts come from a flow matters. Proposition
14.6 was found this way: the relaxation flagged its chain, and `counter_search` with that chain fixed found the flow.
It is three levels above the least makespan of its $t$ and $p$; the `every` runs of §12 drew flows at the least
makespan and one level above, with three to five cities.

### 14.4 What remains

* **Question 3.4 on pairwise crossed instances** is open outside the tight tables of Theorem 14.3. With Conjecture
  12.1 false, the route of Lemma 10.3 needs the choice of the chain (form (a)) or neutral swaps first (form (b)), as
  on the instances of §10; the flow of Proposition 14.6 has forward swaps of other chains. No pairwise crossed flow
  without any forward swap is known: the `swap` and `every` runs of §12 met none, and a CP-SAT search (`fully search
  2 5 12 pifwd`, the other chains on forward flights) for a flow in which $\kappa$ of Proposition 14.6 is the only unit
  on a flight that is not forward and has no forward swap finds none for $t \le 5$ at $M = 14$ (within that model,
  blocking sets of at most twelve fronts; larger $t$ was not run to the end).
* **What the record chain needs.** Theorem 14.3 uses $\mathrm{dur}(a, c) \ge \mathrm{dur}(a, b) + d_c(b, c)$ for $a
  \prec b \prec c$, which under (AΔ) is the tightness on the side of $C_I$ (or its mirror); whether some other forward
  chain dominates is a question about each chain, and Example 14.5 shows that the answer can be no. Example 14.5 and
  Proposition 14.6 have $d_c(1, 2) = 2 > |d_1 - d_2| = |\bar d_1 - \bar d_2| = 1$: the cities lie on a line of length 3
  from $C_I$ to $C_G$ but the central flight is slower than the line. Whether Question 3.4 holds on all pairwise
  crossed instances is the question that remains; on the evidence (§12, and here) it may, by a choice of the chain
  that Conjecture 12.1 tried to avoid.
* **Conjectures 2.1 and 2.4 at costs 0** on pairwise crossed instances are not proved (Corollary 14.4(c) gives the
  forward passengers on tight tables, not template order nor full forward flights).

### 14.5 Numerical checks

`general_checks.py fully ...` (commands from `doc/theory/checks`):

| Run | Cases | Result |
|---|---|---|
| `python3 general_checks.py fully example` (CP-SAT parts need `ortools`) | Example 14.5, Proposition 14.6 | as stated: the six fronts against the 77 forward chains; the plan simulated, minimum cuts, the 474 fronts and the 86 critical ones against the 442 forward chains, the ten listed fronts already blocking them; no other chain can replace $\kappa$; the work bound 11 reached by the listed forward flow (minimum cut); 22 of the 23 chains of the flow that ride a flight that is not forward with a forward swap, each of the 8 forward swaps of $\pi_1$ leaving one for $\kappa$; CP-SAT with the other chains fixed, the least blocking set (ten fronts), least makespans 11 and 11, two swaps reaching a forward flow flown by three planes |
| `python3 general_checks.py fully dominate 2 7 6 5` | every pairwise crossed two-city instance with hub durations up to 7, levels $\Phi_0$ to $\Phi_0 + 6$, every chain of at most five legs with a ride that is not forward | tight tables: 2,933 (instance, level) pairs, 25,465 chains, each dominated by its record chain (or, on the side of $C_G$, the reversal of the record chain of the reversed chain); the others: 9,604 pairs, 4,396 chains, 205 dominated by no forward chain, the first at $M = 8$ (Example 14.5) |
| `python3 general_checks.py fully dominate 3 5 5 5` | the same with three cities, hub durations up to 5, levels up to $\Phi_0 + 5$ | tight tables: 468 pairs, 24,770 chains, each dominated by its record chain (or, on the side of $C_G$, the reversal of the record chain of the reversed chain); the others: 24,144 pairs, 158,314 chains, 690 dominated by no forward chain, the first at $M = 9$ |
| `python3 general_checks.py fully dominate 4 5 2 4` | four cities, hub durations up to 5, levels up to $\Phi_0 + 2$, chains of at most four legs | tight tables: 57 pairs, 134 chains, each dominated by its record chain (or, on the side of $C_G$, the reversal of the record chain of the reversed chain); the others: 99,963 pairs, 22,229 chains, each dominated by some forward chain |
| `python3 general_checks.py fully relax 4 14` (needs `highspy`, its own process) | every two-city pairwise crossed instance with hub durations up to 4, levels $\Phi_0$ to 14, every chain $C_I \to 2 \to 1 \to C_G$: 1,168 pairs, 12,618 chains | 1,091 chains dominated by no forward chain go to the integer program; the windowed relaxation admits a block for one chain only: that of Proposition 14.6, at $M = 14$ |
| `python3 general_checks.py fully relax 3 10 nowin` (needs `highspy`) | the same with hub durations up to 3 and $M \le 10$, without the windows | blocks for four chains, all at $M = 10$ |
| `python3 general_checks.py fully search 2 8 12` (needs `ortools`) | the chain of Proposition 14.6 at $M = 14$, $2 \le t \le 8$, $1 \le p < t$, CP-SAT with twelve fronts | flows without forward swap for $(t, p) = (5, 3), (6, 3), (6, 4), (7, 3), (7, 4), (7, 5), (8, 4), (8, 5), (8, 6)$, each checked by minimum cuts and front enumeration; none for the other pairs |
| `python3 general_checks.py fully search 2 5 12 pifwd` (needs `ortools`) | the same with $t \le 5$ and the other chains on forward flights | none |

### 14.6 Review of §14

**Independent adversarial review.** A reviewer who had not taken part in the work was given the paper and the script
(the solver outputs given to it), asked to check every proof of §14 step by step and to probe the claims with scripts of
its own in pure Python. It found the proofs of Theorem 14.3 (both sides, including the case $J - 1 = 0$), Remark 14.2,
Corollary 14.4 (with real flows), Example 14.5 (every difference of the six fronts, the three routes by hand, 77
forward chains: 35, 21 and 21 by route), Lemma 14.7 and the necessity of the windowed relaxation correct; checked the
plan of Proposition 14.6 by hand (routes, rides, hand-overs, one passenger per leg); with its own code recounted the 474
fronts, the least value 4 of $W_C$ (the cut condition), the 86 critical fronts and the 442 forward chains, each blocked,
and the least blocking set (ten fronts, by its own branch and bound); recounted the `dominate` and `relax` totals; and
tested Theorem 14.3 on every chain of any length with two cities (hub durations up to 5, levels up to $\Phi_0 + 8$;
72,876 chains) and three cities (hub durations up to 4; 10,290 chains), and on 8,456 random chains of tight instances
with three to six cities (a front-existence check by Bellman-Ford, validated against enumeration), without failure.
Its findings, all taken into account:

1. *Overclaim.* "The record chain dominates" was said of every tight table; on a table tight on the side of $C_G$ only
   the plain record chain can fail (two cities, $d = (1, 2)$, $\bar d = (3, 1)$, $d_c(1, 2) = 2$, $M = 8$: 330 of the
   1,558 such chains with two cities and 54 of 5,193 with three); the reversal of the record chain of the reversed chain
   does not. Theorem 14.3 said so; the introduction, item 1 of §14, the summary row, §14.3, the table and the script's
   output now say so too.
2. *Error in a gloss.* The inequality used by the proof was described as "a detour through a higher city is no
   faster", which is the triangle inequality; it is that $x_J$ lies on a shortest route from $x_{J-1}$ to $\ell_i$,
   and, as $x_{J-1} = C_I$ and every pair occur, it is the tightness itself. Corrected in §14.2 and §14.4 (now "what
   the record chain needs").
3. *Overclaim.* "Domination fails otherwise" became "can fail", with the proportions of the runs.
4. *Overclaim.* Item 3 of §14 said "the only failure, for any $t$ and $p$"; the relaxation decides the chains $C_I \to 2
   \to 1 \to C_G$ for $t$ up to its bound, and many flows fail with this chain. Reworded; the bound is $t \le 1001$,
   since an actual flow has $W \le t - 1$ (each unit waits across a front at most once), not $t \le 250$.
5. *Error.* Lemma 14.7 said "$\kappa$ has a forward swap iff $\tilde\kappa$ has", false when $\tilde\kappa$ is forward
   (a forward swap replaces a chain that rides a flight that is not forward). It now says that the chains that can
   replace $\kappa$ and $\tilde\kappa$ are the same; the summary row too.
6. *Gap, closed.* Proposition 14.6(b) said that no hand proof was given because ten fronts are needed; the reviewer gave
   ten critical fronts as a certificate, now in the status with the check that each is critical and that they block
   every forward chain. The least makespan 11, a CP-SAT result, is now proved: the work bound of Remark 2.5 and a
   forward flow at 11 that meets the cut condition (a minimum cut), both from the reviewer.
7. The summary row of Corollary 14.4 claimed Conjecture 12.1 "for real flows", where it is not defined; now "Question
   3.4 holds (also for real flows) and Conjecture 12.1 holds".
8. "Form (a) of Lemma 10.3 holds there" was said of one flow; replaced by what is shown, stronger: 22 of the 23 chains
   of the flow that ride a flight that is not forward have a forward swap, $\kappa$ alone has none, each forward swap
   of $\pi_1$ leaves one for $\kappa$, and no chain at all other than $\kappa$ can take its place (all checked by the
   script now).
9. *Wording.* Conjectures 2.1 and 2.4 at costs 0 are proved for $p = 1$ and $t = p$ (Remark 2.5), so "open on all of
   them" became "open on this class"; a record is a city the chain never returns to nor goes below; the solver
   paragraph now names the linear program of §11 and says that a level is an integer program with two coupled flows;
   Definition 14.1 now says why the record chain has no flight $C_I \to C_G$ (the last city is a record).
10. *Script.* `record_chain` checked $\sigma_j \le \beta_{r_j}$ where the text claims $\sigma_j \le \alpha_{r_j}$; it now
    checks the latter. The CP-SAT search with the other chains on forward flights and the relaxation without windows,
    first run as scratch, are now options of the script (`fully search ... pifwd`, `fully relax ... nowin`), and the
    `relax` output counts the chains that reach the integer program.

*Second round.* The same reviewer checked the revision (recounting the `relax` runs with and without windows, the new
`dominate` row with four cities, the ten fronts, the chains that can replace $\kappa$, the level 11) and found every
finding addressed, with leftovers, now fixed: "its time reversal" read as the reversal of the record chain itself, while
the dominating chain is the reversal of the record chain of the reversed chain; item 4 of §14 claimed that $\kappa$ has a
forward swap after any forward swap of another chain, while in 222 of the 294 forward swaps of the other chains $\kappa$
is no longer a chain of the new flow (it now says "of $\pi_1$", what the script checks); the bullets of §14.4 had been
merged into one paragraph; the search with the other chains forward is complete only within its model and was not run
beyond $t = 5$; and, in the script, a flag of one `fully` mode was accepted by the other, the flow at level 11 was not
checked to be made of chains, and the count of 22 chains with a forward swap was printed, not asserted.
