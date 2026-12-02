# Crossed instances in general: the relay conjecture fails, forward relays, and chain covers

*Working paper.* Conjecture 6.1 of `doc/theory/relay-configurations.md` proposed the front of every instance
under the triangle inequality (AΔ): the Pareto set of the relay configurations of class R (visits, relays
with one central flight, shuttles between two crossed cities; passengers forward on central flights;
template order). The plan of this paper was to prove it first when every cost is 0, as the general analogue
of the line paper's Theorem 12.4 (a plan of makespan $M$ gives an exact plan of makespan at most $M$), with a
global circulation argument in place of the path-by-path re-pairing of the aligned proof. This paper reports:

> **Refuted as stated (2 December 2026).** Conjecture 2.1 is false, already at costs 0 and without template order:
> on the instance $d = (1, 3, 5)$, $\bar d = (5, 6, 3)$, $d_c = 2, 5, 3$, which satisfies (AΔ), with 7 passengers and
> 5 planes, some plan has makespan 14 and none has forward passengers (Proposition 15.3, by hand); so are Conjecture
> 2.4 and Question 3.4. Every counterexample found has two cities that are not crossed. On pairwise crossed instances
> the three statements stay open, and the corrected statement is Conjecture 15.5 (no passenger on a *backward*
> flight, class NB, which is FW on pairwise crossed instances). See §15.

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
   forward passengers, with every forward flight full. *False as stated on instances with a pair of cities that is
   not crossed (§15); open on pairwise crossed instances.*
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
   forward flight full) held at the least makespan of every instance where it was tested (Conjecture 2.4). *Both are
   false as stated (§15).*

6. **One chain at a time** (§§10–13, a second round). Question 3.4 would follow from replacing one chain of a
   passenger flow at a time (Lemma 10.3, with the critical fronts of a chain, which form a lattice). This route fails:
   a chain with a ride that is not forward need not have a forward replacement (Proposition 10.4, by hand); a flow can
   have none for any of its chains, in any decomposition (Proposition 10.5, computed), where a swap of a forward chain
   made first opens the way; and from another flow no sequence of single swaps reaches a forward flow, while replacing
   two chains at once does (Proposition 10.7, computed). Fractional plans can need rides that are not forward (Example
   11.1: the bound by hand, the plan certified in exact arithmetic), so a proof must use integrality. Every failure
   found in the runs involves two cities that are not crossed; on pairwise crossed instances every forward swap tried
   there succeeded (Conjecture 12.1). Question 3.4 stays open. *The conclusion drawn from Example 11.1 was wrong:
   multiplied by 23, its fractional plan is a plan with 23 passengers and 17 planes, so the example answers Question
   3.4 negatively (§15).*
7. **Pairwise crossed cities** (§14, a third round). Conjecture 12.1 is false: on two crossed cities ($d = (1, 2)$,
   $\bar d = (2, 1)$, $d_c(1, 2) = 2$), with $t = 7$, $p = 3$ and $M = 14$, a chain $C_I \to 2 \to 1 \to C_G$ of a
   flow that meets the cut condition has no forward swap (Proposition 14.6, computed; the plan by hand). When the
   central table is tight on one side ($d_c(x, y) = |d_x - d_y|$ for all cities, or $|\bar d_x - \bar d_y|$), every
   chain is dominated by a forward chain, the chain through its records (on the side of $C_G$, the time reversal of the
   record chain of the reversed chain)
   (Theorem 14.3, proved); so Question 3.4 holds there, also for real flows (Corollary 14.4), which gives the forward
   passengers of Corollary 2.3 on lines again, without the line paper's Theorem 12.4. Without tightness domination
   can fail (Example 14.5, by hand).
8. **Scaling, and no backward ride** (§15, a fourth round). A fractional plan with rational entries, multiplied by a
   common denominator, is a plan with more passengers and planes at the same level (Proposition 15.1); so a class of
   rides that needs more planes per passenger than all plans in the fractional relaxation fails at an explicit
   integer $(t, p)$ (Corollary 15.2). Hence Conjecture 2.1, Conjecture 2.4 and Question 3.4 are false as stated
   (Proposition 15.3, by hand: three cities, 7 passengers, 5 planes; and Example 11.1's instance with 23 passengers
   and 17 planes). The corrected statement forbids only *backward* rides, to a city no farther from $C_I$ and no
   closer to $C_G$ (Conjecture 15.5, class NB); on pairwise crossed instances it is Conjecture 2.1. Its fractional
   half has a dual form (Proposition 15.6), weaker than domination; the relaxation is not integral (Example 15.8).
   The tests of §15.5, made to kill it before any proof, did not.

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

> **Refuted as stated (2 December 2026).** Conjecture 2.1 is false, already at costs 0 and without template order:
> on the instance $d = (1, 3, 5)$, $\bar d = (5, 6, 3)$, $d_c = 2, 5, 3$, which satisfies (AΔ), with 7 passengers and
> 5 planes, some plan has makespan 14 and none has forward passengers (Proposition 15.3, by hand); so are Conjecture
> 2.4 and Question 3.4. Every counterexample found has two cities that are not crossed. On pairwise crossed instances
> the three statements stay open, and the corrected statement is Conjecture 15.5 (no passenger on a *backward*
> flight, class NB, which is FW on pairwise crossed instances). See §15.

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
| Conjecture 2.1: FW reproduces the front | (AΔ), $p \le t$ | **false as stated** (Proposition 15.3: an instance with a pair of cities that is not crossed, $t = 7$, $p = 5$); held at every point tested in §2 ($p \le 5$); **open** on pairwise crossed instances, where it is Conjecture 15.5 |
| Corollary 2.3: on a line, some plan of the least makespan has forward passengers and every forward flight full | line instance, $p \le t$ | proved (the line paper's Theorem 12.4) |
| Conjecture 2.4: at every makespan, an exact plan (passengers on forward flights only, every forward flight full) in template order | (AΔ), $p \le t$ | **false as stated** (Proposition 15.3); **open** on pairwise crossed instances; holds at the least makespan of every instance where it was tested (2,482 instances, §2); on lines without template order it is Corollary 2.3; proved for $p = 1$ and for $t = p$ (Remark 2.5) |
| Lemma 3.1: $t$ chains are flown by $p$ planes iff at most $p$ leave every front region by a flight | any instance, durations $\ge 1$, $M \ge \Phi_0$ | proved (Hoffman's circulation theorem) |
| Corollary 3.2: the least makespan is a property of passenger flows | any instance, durations $\ge 1$, $M \ge \Phi_0$ | proved |
| Lemma 3.3: Lemma 3.1 with some flight arcs full (the form Theorem 12.4 uses) | any instance, durations $\ge 1$, $p \le t$ | proved |
| Question 3.4: does every passenger flow that satisfies the cut condition give a forward one? | (AΔ), durations $\ge 1$, $1 \le p \le t$ | **no** (Proposition 15.3); **open** on pairwise crossed instances; equivalent to Conjecture 2.1 at costs 0 without template order; holds on lines, aligned instances, $p = 1$, $t = p$ (§12), and pairwise crossed instances with a tight table (Corollary 14.4); a given chain need not have a forward swap, also when every two cities are crossed (Propositions 10.4, 14.6), and single swaps do not suffice (Propositions 10.5, 10.7); false for fractional flows (Example 11.1), hence for integral ones (Corollary 15.2) |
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
| Proposition 15.1: a fractional plan with rational entries, times a common denominator, is a plan; the least number of planes per passenger of a class of rides in the fractional relaxation is the least $p/t$ over the integer $(t, p)$ with a plan of the class | any instance, durations $\ge 1$, $M \ge \Phi_0$ | proved |
| Corollary 15.2: a class of rides that needs more planes per passenger than another at some level has no plan at an explicit integer $(t, p)$ where the other has one | the same | proved |
| Proposition 15.3: a plan of makespan 14, and none with forward passengers; the same at $M = 22$ on the instance of Example 11.1 with $t = 23$, $p = 17$ | $d = (1, 3, 5)$, $\bar d = (5, 6, 3)$, $d_c = 2, 5, 3$ ((AΔ) holds, no ties, city 1 dominates city 2), $t = 7$, $p = 5$ | proved (by hand; also exact linear programming and CP-SAT) |
| Conjecture 15.5: NB (every word, no passenger on a backward flight, template order) reproduces the front | (AΔ), $p \le t$ | **open**; on pairwise crossed instances it is Conjecture 2.1; its makespan form holds on aligned instances, for $p = 1$, for $t = p$ and on tight pairwise crossed tables; not killed by the tests of §15.5 |
| Proposition 15.6: $1 - \rho_A(M)$ is the value of the game of chains against fronts; the fractional half of Conjecture 15.5 in dual form; domination implies it | any instance, durations $\ge 1$, $M \ge \Phi_0$ | proved (linear-programming duality); it does not imply domination: Example 14.5's instance (computed, in fractions) |
| Remark 15.7: the work bound holds for fractional plans; with one plane the least makespan is the least level of the relaxation | (AΔ) | proved |
| Example 15.8: the least makespan can exceed the least level of the fractional relaxation, and is not a function of $p/t$ | an instance that satisfies (AΔ) (§15.4), $t = 3$, $p = 2$ | computed (CP-SAT and HiGHS; the fractional plan and its bound exact) |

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

> **Refuted as stated (2 December 2026).** Conjecture 2.1 and Conjecture 2.4 below are false on instances with a
> pair of cities that is not crossed (Proposition 15.3, with $t = 7$ and $p = 5$: inside the tested range of
> Conjecture 2.1, where the runs of this section have $p \le 4$ apart from 71 instances and the relay paper's
> points). Their evidence stands for what it tested, and on pairwise crossed instances, lines among them, both stay
> open. The corrected statement is Conjecture 15.5.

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

*False as stated (Proposition 15.3: no plan with passengers on forward flights only); open on pairwise crossed
instances. No analogue with the rides of Conjecture 15.5 is proposed.*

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

> **Answered (2 December 2026).** The answer is no: Proposition 15.3 gives an instance under (AΔ) with a pair of
> cities that is not crossed, $t = 7$, $p = 5$ and $M = 14$, where a passenger flow satisfies (b) and none on the
> forward flights does. The question stays open when every two cities are crossed, and for the flights that are not
> backward in place of the forward ones (the makespan form of Conjecture 15.5).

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

**Open points.** *(Since §15: Conjecture 2.1 and Question 3.4 are false as stated, and open on pairwise crossed
instances; the open statement in general is Conjecture 15.5.)*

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
fractional flows answers the question either (Example 11.1) *(wrongly: scaled, Example 11.1 answers the question
itself, negatively; §15)*. All the examples are lines with one shorter route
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

So a proof of Question 3.4 has to use integrality: of $p$, or of the flows.

> **Corrected (2 December 2026).** This conclusion is wrong. The numbers $t$ and $p$ are parameters of Question 3.4,
> and 23 times the fractional plan of (a), taken with one unit of passengers, is a pair of integral flows: a feasible
> plan with 23 passengers and 17 planes at $M = 22$, while by (b) forward passengers need $4p \ge 3t$ (Proposition
> 15.3(c)). In general the real version of the question is implied by the integer one (Corollary 15.2): a class of
> rides that fails in the fractional relaxation fails at some integer $(t, p)$. So Example 11.1 does not say how
> Question 3.4 must be proved; it answers it, negatively. The remark below, that the gaps never separated two
> integers, holds for the small $t$ of those runs ($t \le 7$) only.

In the `lp` runs of §12 the relaxations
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
$p = 1$ or $t = p$ (Remark 2.5). In general it is open *(no longer: its answer is no, Proposition 15.3; it is open on
pairwise crossed instances)*; it is Conjecture 2.1 at costs 0 without template order, and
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
3. Arguments on real flows cannot work (Example 11.1): the integrality of the flows or of $p$ must enter. *(Wrong:
   by Corollary 15.2 a class that fails on real flows fails on integral ones, at a larger $(t, p)$; what Example 11.1
   shows is that the forward class is too small. See §15.)*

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
(§5) were not attempted in this round either. *(§15: on instances with a pair of cities that is not crossed all three
are false as stated.)*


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

## 15. Scaling: Conjecture 2.1 and Question 3.4 are false as stated; no backward ride

*Added in a fourth round of work (2 December 2026).* The numbers $t$ of passengers and $p$ of planes are parameters of
Conjecture 2.1 and of Question 3.4, and a fractional plan with rational entries, multiplied by a common denominator, is
a plan with more passengers and more planes, at the same level, in the same ratio. So the gap of Example 11.1 does not
constrain the proofs of Question 3.4, as §11 concluded: it answers the question, negatively. This section

1. proves the scaling principle (Proposition 15.1) and its corollary: a class of rides that needs more planes per
   passenger than all plans, at some level of the fractional relaxation, has no plan at an explicit integer $(t, p)$
   where a plan exists (Corollary 15.2);
2. refutes Conjecture 2.1, Conjecture 2.4 and Question 3.4 as stated (Proposition 15.3, by hand): on an instance with
   three cities, 7 passengers, 5 planes and $M = 14$, and on the instance of Example 11.1 with 23 passengers, 17 planes
   and $M = 22$; other instances are computed. Each has a pair of cities that is not crossed;
3. corrects §§0–14 accordingly (§15.3);
4. states what the data now support (Conjecture 15.5): passengers never ride a *backward* flight, one that takes them
   no farther from $C_I$ and no closer to $C_G$. On pairwise crossed instances this is Conjecture 2.1, which stays
   open there;
5. splits its makespan form into a fractional statement, given in dual form (Proposition 15.6), and an integer one,
   which the equality of the fractional values does not give by itself since the relaxation is not integral (Example
   15.8), and reports the tests made to kill either before any proof is attempted (§15.5). None did.

Throughout §15 every flight between two different locations lasts at least 1 and $M \ge \Phi_0$; (AΔ) is assumed
only where stated (every instance named below satisfies it).

### 15.1 Scaling

A *class of rides* is a set $A$ of flights that contains every flight out of $C_I$ and every flight into $C_G$, and no
flight into $C_I$ or out of $C_G$: the largest one, *all*, has every central flight; the *forward* one has the central
flights $x \to y$ with $x \prec y$ (Definition 0.1). A flow $C$ is *on* $A$ if it vanishes on the flight arcs of the
flights outside $A$. A plan is *of the class* if no leg that carries a passenger between two central cities is a
flight outside $A$; for the forward class this is the restriction "forward passengers" of the relay paper (its
Definition 0.3), which says nothing of the legs to or from a hub. The flow of the passengers' chains of such a plan
is on $A$: a chain of Lemma 3.2(a) of the note is made of legs that carry the passenger, none into $C_I$ or out of
$C_G$.

A *fractional plan* at level $M$ (§11) is a pair $(Y, C)$ of nonnegative real flows of $N_M$ from $(C_I, 0)$ to $(C_G,
M)$, $C$ on the waiting arcs and the passenger arcs, with $C(a) \le Y(a)$ on every flight arc; the value $t$ of $C$ and
the value $p$ of $Y$ are positive reals. Let
$$\rho_A(M) = \min\{\text{value of } Y : (Y, C) \text{ a fractional plan at level } M,\ C \text{ on } A \text{ of value }
1\},$$
the *least number of planes per passenger* of the class at level $M$. The minimum is that of a linear program with
integer coefficients, which is feasible (as $M \ge \Phi_0$, the chain $C_I \to x \to C_G$ through a city with $d_x +
\bar d_x = \Phi_0$ exists and is on $A$; take $Y = C$ equal to it) and bounded below; so $0 < \rho_A(M) \le 1$
($Y \ge C \ne 0$ on some flight arc), $\rho_A$ does not increase with $M$ (wait in $C_G$), and $\rho_B \le \rho_A$ when
$A \subseteq B$.

**Proposition 15.1 (scaling).** Let $A$ be a class of rides and $M \ge \Phi_0$.

* (a) If a feasible plan of the class with $t$ passengers and $p$ planes has makespan at most $M$, then $p \ge
  \rho_A(M)\,t$.
* (b) $\rho_A(M)$ is rational, and there is an integer $L \ge 1$ such that, for every integer $k \ge 1$ and every
  integer $p \ge kL\,\rho_A(M)$, a feasible plan of the class with $kL$ passengers and $p$ planes has makespan at most
  $M$.

So $\rho_A(M)$ is the least value of $p / t$ over the pairs of integers $(t, p)$ for which a feasible plan of the
class with $t$ passengers and $p$ planes has makespan at most $M$.

*Proof.* Both parts use the identification of §3 (the exactness of the flow model): the feasible plans of makespan at
most $M$ with $t$ passengers and $p$ planes correspond to the pairs $(Y, C)$ of *integral* flows of values $p$ and $t$
with $C \le Y$ on the flight arcs. A plan gives the flow $C$ of its passengers' chains, whose legs are legs that carry
them; a pair of flows gives a plan whose passengers ride exactly the flight arcs on which $C$ is positive.

(a) The pair $(Y, C)$ of the plan, divided by $t$, is a fractional plan with $C / t$ on $A$ of value 1 and $Y / t$ of
value $p / t$.

(b) The linear program has an optimal basic solution $(Y^*, C^*)$, whose entries are rational (its constraints have
integer coefficients). Let $L$ be a common denominator of the entries. Then $kLY^*$ and $kLC^*$ are integral flows
with $kLC^* \le kLY^*$ on the flight arcs, $kLC^*$ is on $A$ and has value $kL$, and $kLY^*$ has value $kL\,\rho_A(M)$,
an integer (the value of a flow is a sum of its entries). Add $p - kL\,\rho_A(M)$ units to $kLY^*$ along the path of
any chain. The result is a pair of integral flows of values $p$ and $kL$, that is a feasible plan of the class of
makespan at most $M$. $\square$

No rounding is involved: the plan of (b) is the fractional plan itself, with every entry multiplied by $kL$. The proof
does not use Lemma 3.1; with it (in the real form of §11), $\rho_A(M)$ is also the least real $p$ for which some real
passenger flow on $A$ of one unit meets the cut condition with $p$, and (b) says that some integral passenger flow on
$A$ of $kL$ units meets it with $kL\,\rho_A(M)$.

**Corollary 15.2 (a fractional gap is an integer counterexample).** Let $A \subseteq B$ be classes of rides and $M \ge
\Phi_0$ a level with $\rho_A(M) > \rho_B(M)$, and let $L$ be the integer of Proposition 15.1(b) for $B$. For $(t, p) =
(L,\ L\,\rho_B(M))$, and more generally for $t = kL$ and every integer $p$ with $kL\,\rho_B(M) \le p < kL\,\rho_A(M)$:
$1 \le p < t$, some feasible plan of class $B$ with $t$ passengers and $p$ planes has makespan at most $M$, and no
feasible plan of class $A$ has. Equivalently (Corollary 3.2) some passenger flow of $t$ units on $B$ satisfies (b) of
Lemma 3.1 with $p$, and none on $A$ does.

*Proof.* Proposition 15.1(b) for $B$ and (a) for $A$; $p \ge 1$ as $\rho_B(M) > 0$, and $p < kL\,\rho_A(M) \le t$.
$\square$

So, for a class $A$, the statement "for all integers $1 \le p \le t$ and every $M$, if a plan with $t$ passengers and
$p$ planes has makespan at most $M$, so has a plan of class $A$" implies its real version, $\rho_A(M) = \rho_{\rm
all}(M)$ for every $M$. The real version does not give the integer statement back by itself: at a given $(t, p)$ a
level with $\rho_A(M) \le p / t$ need not have a plan (Example 15.8). For the forward class the real version is what
Example 11.1 refutes.

### 15.2 Conjecture 2.1 and Question 3.4 are false as stated

**Proposition 15.3 (forward passengers do not suffice).** Let $n = 3$, $d = (1, 3, 5)$, $\bar d = (5, 6, 3)$, $d_c(1, 2)
= 2$, $d_c(2, 3) = 3$, $d_c(1, 3) = 5$: the line $C_I, 1, 2, 3, C_G$ with gaps 1, 2, 3, 3, a direct route of length 5
from $C_I$ to city 3 and one of length 5 from city 1 to $C_G$, every duration the length of a shortest route. The
instance satisfies (AΔ); no two cities have the same $d$ or the same $\bar d$; $1 \prec 3$ and $2 \prec 3$, while
city 1 dominates city 2 ($d_1 < d_2$ and $\bar d_1 < \bar d_2$). Let $t = 7$, $p = 5$ and $M = 14$.

* (a) Some feasible plan has makespan 14.
* (b) A feasible plan of makespan at most 14 with forward passengers (no leg carries a passenger between two cities
  unless it is forward) and $t'$ passengers has at least $3t'/4$ planes. So none exists with 7 passengers and 5
  planes.
* (c) On the instance of Example 11.1 ($d = (5, 9, 8)$, $\bar d = (9, 5, 2)$, $d_c = 4, 7, 3$), with $t = 23$, $p =
  17$ and $M = 22$: some feasible plan has makespan 22, and none of makespan at most 22 has forward passengers.

Hence, on both instances and for every cost vector, $F(M) < \infty = F_{\rm FW}(M)$: **Conjecture 2.1 is false as
stated**, already at costs 0 and without template order; so is Conjecture 2.4, whose plans carry passengers on forward
flights only, hence have forward passengers; and **the answer to Question 3.4 is no**: the passenger flow of the plan
of (a) satisfies (b) of Lemma 3.1 with $p = 5$, and no passenger flow of 7 units on the forward flights does
(Corollary 3.2).

*Proof.* (a) Two planes fly $C_I \to 1$ $[0, 1]$, $1 \to C_I$ $[1, 2]$, $C_I \to 1$ $[2, 3]$, $1 \to C_G$ $[3, 8]$,
$C_G \to 3$ $[8, 11]$, $3 \to C_G$ $[11, 14]$ (*type A*). One plane flies $C_I \to 2$ $[0, 3]$, $2 \to 1$ $[3, 5]$,
$1 \to 2$ $[5, 7]$, $2 \to 1$ $[7, 9]$, $1 \to C_G$ $[9, 14]$ (*type B*). Two planes fly $C_I \to 3$ $[0, 5]$, $3 \to
2$ $[5, 8]$, $2 \to C_G$ $[8, 14]$ (*type C*). Every leg lasts its duration and leaves where and after the previous
one arrived. The passengers:

* two ride $C_I \to 1$ $[0, 1]$ and $1 \to C_G$ $[3, 8]$ (the planes of type A);
* one rides $C_I \to 1$ $[2, 3]$ (type A), $1 \to 2$ $[5, 7]$ (type B) and $2 \to C_G$ $[8, 14]$ (type C);
* one rides $C_I \to 1$ $[2, 3]$ (type A) and $1 \to C_G$ $[9, 14]$ (type B);
* one rides $C_I \to 2$ $[0, 3]$ (type B) and $2 \to C_G$ $[8, 14]$ (type C);
* two ride $C_I \to 3$ $[0, 5]$ (type C) and $3 \to C_G$ $[11, 14]$ (type A).

Each of the nine flights named carries as many passengers as planes fly it (2, 2, 2, 1, 2, 1, 1, 2, 2), every
hand-over is in time (at 1: arrivals at 1 and 3, departures at 3, 5 and 9; at 2: arrivals at 3 and 7, departure at 8;
at 3: arrival at 5, departure at 11), and the seven journeys end in $C_G$ by 14. One ride is not forward: $1 \to 2$
$[5, 7]$, from city 1 to a city that it dominates.

(b) Take the four maps, given at $C_I, 1, 2, 3, C_G$,
$$G_1 = (5, 4, 2, 1, 4), \quad G_2 = (9, 9, 7, 4, 5), \quad G_3 = (9, 10, 8, 5, 5), \quad G_4 = (11, 12, 11, 11, 8).$$
The durations are 1, 3, 5 from $C_I$, then 2, 5, 3 between 1 and 2, 1 and 3, 2 and 3, then 5, 6, 3 to $C_G$; the
corresponding differences are $(1, 3, 4, 2, 3, 1, 0, 2, 3)$, $(0, 2, 5, 2, 5, 3, 4, 2, 1)$, $(1, 1, 4, 2, 5, 3, 5, 3,
0)$ and $(1, 0, 0, 1, 1, 0, 4, 3, 3)$ in absolute value, each within the duration: the four maps are fronts. Give each
flight arc the weight $1/4$ times the number of these four regions that it leaves. A route of a plane leaves each
region once, so it weighs at most 1.

The forward central flights are $1 \to 3$ and $2 \to 3$, so a forward chain follows $C_I\,x\,C_G$ ($x = 1, 2, 3$),
$C_I\,1\,3\,C_G$ or $C_I\,2\,3\,C_G$, routes that last 6, 9, 8, 9 and 9. It reaches $C_G$ by 14; so it leaves $C_I$
by 8, leaves city 1 by 9, city 2 by 8 (from 2 every forward route to $C_G$ lasts 6) and city 3 by 11, and it reaches
city 1 at 1, city 2 at 3, city 3 at 5 and $C_G$ at 6 at the earliest. It waits across a front $G$ iff it is on the
ground at some location $a$ over $[G(a), G(a) + 1]$. Hence it waits

* across $G_1$ iff it leaves $C_I$ at 6 or later, or is at 1 over $[4, 5]$ (it is not at 2 by 2, at 3 by 1 or in
  $C_G$ by 4);
* across $G_2$ iff it is at 2 over $[7, 8]$ (it has left $C_I$ by 9 and city 1 by 9, and is not at 3 by 4 or in
  $C_G$ by 5);
* across $G_3$ iff it is at 3 over $[5, 6]$, which means that it flies $C_I \to 3$ at 0 and leaves 3 at 6 or later
  (it has left $C_I$ by 9, city 1 by 10 and city 2 by 8, and is not in $C_G$ by 5);
* across $G_4$ iff it reaches $C_G$ by 8 (it has left $C_I$ by 11, city 1 by 12, city 2 by 11 and city 3 by 11).

It waits across at most one of them. If it waits across $G_1$: leaving $C_I$ at 6 or later, it reaches 1 at 7, 2 at
9, 3 at 11 and $C_G$ at 12 at the earliest; being at 1 over $[4, 5]$, it never lands at 2, and reaches 3 and $C_G$ at
10 at the earliest; in both cases it waits across none of $G_2$, $G_3$, $G_4$. If it is at 2 over $[7, 8]$, it
reaches 3 at 11 and $C_G$ at 14 at the earliest. If it is at 3 at 6, it reaches $C_G$ at 9 at the earliest. So every
forward chain leaves at least three of the four regions by a flight, and weighs at least $3/4$. For a plan with
forward passengers, with the flow $Y$ of its $p'$ routes and the flow $C$ of its $t'$ passengers' chains, which are
forward chains (§15.1): $3t'/4 \le \sum_a w(a)\,C(a) \le \sum_a w(a)\,Y(a) \le p'$. With $t' = 7$: $p' \ge 21/4 > 5$.

(c) The proof of Example 11.1(b) gives $3t'/4 \le p'$ for every pair of flows $(Y, C)$ with $C \le Y$ on the flight
arcs and $C$ of $t'$ units on forward flights, whatever $t'$: no plan with forward passengers has 23 passengers and 17
planes at $M = 22$, as $3 \cdot 23 > 4 \cdot 17$. A plan with all rides: six planes fly $C_I \to 1$ $[1, 6]$, $1 \to
C_I$ $[6, 11]$, $C_I \to 3$ $[11, 19]$, $3 \to C_G$ $[19, 21]$ (*type A*); six fly $C_I \to 2$ $[0, 9]$, $2 \to 1$
$[9, 13]$, $1 \to C_G$ $[13, 22]$ (*type B*); three fly $C_I \to 3$ $[0, 8]$, $3 \to 2$ $[8, 11]$, $2 \to 3$ $[11,
14]$, $3 \to 2$ $[14, 17]$, $2 \to C_G$ $[17, 22]$ (*type C*); two fly $C_I \to 3$ $[0, 8]$ and then shuttle $3 \to
C_G$ at 8, 12, 16 and 20, with $C_G \to 3$ at 10, 14 and 18 (*type D*). The passengers:

* six ride $C_I \to 1$ $[1, 6]$ (A) and $1 \to C_G$ $[13, 22]$ (B);
* three ride $C_I \to 2$ $[0, 9]$ (B) and $2 \to 3$ $[11, 14]$ (C), then $3 \to C_G$ $[16, 18]$ (D) for one of them
  and $[19, 21]$ (A) for the two others;
* three ride $C_I \to 2$ $[0, 9]$ (B) and $2 \to C_G$ $[17, 22]$ (C);
* five ride $C_I \to 3$ $[0, 8]$ (C and D), then $3 \to C_G$ $[8, 10]$ for two of them, $[12, 14]$ for two and $[16,
  18]$ for one (D);
* six ride $C_I \to 3$ $[11, 19]$ (A), then $3 \to C_G$ $[19, 21]$ (A) for four of them and $[20, 22]$ (D) for two.

The flights $C_I \to 1$ $[1, 6]$, $C_I \to 2$ $[0, 9]$, $C_I \to 3$ $[0, 8]$ and $[11, 19]$, $1 \to C_G$ $[13, 22]$,
$2 \to 3$ $[11, 14]$, $2 \to C_G$ $[17, 22]$ and $3 \to C_G$ at 8, 12, 16, 19, 20 are flown by 6, 6, 5, 6, 6, 3, 3,
2, 2, 2, 6, 2 planes and carry as many passengers; every passenger leaves a city no earlier than it arrived there;
the 23 journeys end in $C_G$ by 22. $\square$

The plan of (c) is the fractional plan of Example 11.1(a) made integral by Proposition 15.1: the linear program of
§11 with one unit of passengers has the value $17/23$, a solution with denominator 23, and 23 times this solution is
the plan above (`general_checks.py scale example` builds it this way, and simulates both plans as written here). The
three rides $2 \to 3$ go to a city that dominates city 2; the ride $1 \to 2$ of (a) goes to a city that city 1
dominates. *Computed besides* (CP-SAT, `scale example`): the least makespans with these $(t, p)$ are 14 and 22 for
all plans, 15 and 24 with forward passengers; every plan of (c) has a passenger on the flight $2 \to 3$; on the
instance of Example 11.1 the pairs $(27, 20)$, $(46, 34)$ and $(69, 51)$ behave as $(23, 17)$.

**Other instances (computed).** In each row, with $t$ passengers and $p$ planes: a plan of makespan $M$ exists (CP-SAT,
simulated; in the first five rows it is also the fractional plan of the least number of planes per passenger, exact,
times its denominator $t$; in the last two that denominator is $2t$), none has forward passengers (an exact bound
from weights on the flight arcs, `certify_bound`; and CP-SAT), one has no backward ride (Definition 15.4; CP-SAT),
and none avoids the ride of the last column (CP-SAT). The two values $\rho$ are exact (a fractional plan and weights,
in fractions). All instances satisfy (AΔ).

| Instance | Pairs of cities | $M$ | $(t, p)$ | $\rho_{\rm all}$, $\rho_{\rm fwd}$ | The ride that every plan has |
|---|---|---|---|---|---|
| $d = (1, 3, 5)$, $\bar d = (5, 6, 3)$, $d_c = 2, 5, 3$ (Proposition 15.3) | no ties; 1 dominates 2 | 14 | $(7, 5)$ | $5/7$, $3/4$ | $1 \to 2$, to a dominated city |
| $d = (5, 9, 8)$, $\bar d = (9, 5, 2)$, $d_c = 4, 7, 3$ (Example 11.1) | no ties; 3 dominates 2 | 22 | $(23, 17)$ | $17/23$, $3/4$ | $2 \to 3$, to a dominating city |
| $d = (2, 3, 3)$, $\bar d = (3, 2, 3)$, $d_c = 4, 1, 3$ | $\bar d_1 = \bar d_3$, $d_2 = d_3$ | 9 | $(9, 7)$ | $7/9$, $4/5$ | $1 \to 3$ ($\bar d$ equal, $d$ larger) |
| $d = (1, 4, 3, 6)$, $\bar d = (6, 9, 6, 3)$, $D$ as in the script | $\bar d_1 = \bar d_3$; 1 and 3 dominate 2 | 15 | $(7, 5)$ | $5/7$, $3/4$ | $1 \to 3$ ($\bar d$ equal, $d$ larger) |
| $d = (5, 8, 12, 11)$, $\bar d = (15, 13, 9, 6)$, $D$ as in the script | no ties; 4 dominates 3 | 29 | $(11, 9)$ | $9/11$, $5/6$ | $3 \to 4$, to a dominating city |
| $d = (5, 5, 1, 2)$, $\bar d = (1, 3, 6, 6)$, $D$ as in the script | $d_1 = d_2$, $\bar d_3 = \bar d_4$ | 14 | $(10, 7)$ | $7/10$, $5/7$ | $3 \to 4$ ($\bar d$ equal, $d$ larger) |
| $d = (3, 4, 6, 6)$, $\bar d = (11, 7, 5, 4)$, $D$ as in the script | $d_3 = d_4$; every other pair crossed | 26 | $(7, 4)$ | $4/7$, $11/19$ | $3 \to 4$ ($d$ equal, $\bar d$ smaller) |

($d_c$ is listed as $d_c(1, 2), d_c(1, 3), d_c(2, 3)$.) For the third and fourth rows the script also has fronts as in
Proposition 15.3(b) (five and four of them, every forward chain enumerated) and a plan written out.

**How small.** Seven passengers are the fewest found, with five planes when no two cities are tied (Proposition 15.3)
and with four on an instance with a tie (the last row, found by the runs of §15.5). `scale small` enumerates every
instance with three cities, a crossed pair and a pair that is not crossed, under (AΔ) with a symmetric table, once per
order of the cities (an instance and its time reversal are both listed only when they have the same cities): over hub
durations up to 6 without ties (44,461 instances), the least $t$ for which some level has a pair $(t, p)$ with
$\rho_{\rm all} \le p/t < \rho_{\rm fwd}$ and a plan (CP-SAT) is 7, on three instances, the first being that of
Proposition 15.3; over hub durations up to 4 with or without ties (7,363 instances), it is 9, on the third row above
and 17 other enumerated instances, all with ties, mirror images counted separately (without ties no gap there contains
a pair with $t \le 24$). This search sees only the counterexamples that the fractional relaxation sees. The integer
runs of §15.5, which compute the least makespans at every $(t, p)$ with $p \le 6$ and $t \le 3p$ (or $2p$), found
forward passengers missing the least makespan at the pairs $(7, 4)$, $(9, 4)$, $(7, 5)$, $(8, 5)$, $(9, 5)$ and $(11,
6)$ only: no counterexample with fewer than 7 passengers or fewer than 4 planes is known.

**Why the earlier runs missed it.** Not by their range: the pairs $(7, 4)$ and $(7, 5)$ lie inside the ranges of §2
($p \le 4$ with $t \le \min(8, 2p + 1)$ in the `random` runs, $p \le 5$ in the relay paper's study), and the instance
of the last row has four cities and hub durations up to 11. They missed it by sampling: in the integer runs of §15.5,
on instances drawn from the same kinds of families, forward passengers miss the least makespan at 5 of 131,998
(instance, $t$, $p$). The runs of §12 on the families where it occurs (`q34`, `pairs`) have $p \le 3$, where no
counterexample is known. The `lp` runs of §12 did see the gaps (four levels), and §11 misread them.

### 15.3 What changes in §§0–14

* **Conjecture 2.1** (§0, §2), **Conjecture 2.4** (§2) and **Question 3.4** (§3) are false as stated, on instances
  with a pair of cities that is not crossed. They are annotated where they are stated, in the summary of §0, in the
  open points of §9 and in §12. The pair $(t, p) = (7, 5)$ of Proposition 15.3 lies inside the tested range that §0
  gives for Conjecture 2.1 ($2 \le p \le 5$, $p < t \le 10$), as the counterexample to the relay paper's Conjecture
  6.1 lay inside its own: the range was sampled, on instances of other families, and mostly with $p \le 4$.
* **§11, "a proof of Question 3.4 has to use integrality"**, and item 3 of "the precise gap" in §12 ("arguments on
  real flows cannot work"): wrong, and corrected in place. By Corollary 15.2 the real version of a statement of this
  kind is a *necessary condition* for the integer one; Example 11.1 refutes the real version for the forward class,
  hence the integer one. In the other direction, the equality of the fractional values does not by itself give the
  integer statement, since the relaxation is not integral (Example 15.8); an argument on real flows that keeps
  integrality, as the replacement chain by chain of Corollary 14.4(a) does, gives both.
* **What stands.** Every result proved in §§1–14, under its hypotheses; the data of §§2 and 12 for the instances and
  the $(t, p)$ they tested; and everything said of pairwise crossed instances (§14), where a flight is forward iff it
  is not backward (Definition 15.4): there Conjecture 2.1, Conjecture 2.4 and Question 3.4 are open as before, outside
  the cases of Remark 2.5 and Corollary 14.4. The swaps of §10 were studied for forward chains; Propositions 10.4, 10.5
  and 10.7 stand as statements about forward swaps, on instances where a forward flow exists at the level considered.
  Swaps towards chains without backward ride were not studied.
* **The relay paper** called Conjecture 2.1 "the corrected conjecture"; its pointer now says that the open statement
  is Conjecture 15.5.
* No statement of the note, of the ledger or of the Lean development is concerned.

### 15.4 No backward ride

**Definition 15.4 (backward flights; the class NB).** A central flight $x \to y$ between two different cities is
*backward* if $d_y \le d_x$ and $\bar d_y \ge \bar d_x$: it lands no farther from $C_I$ and no closer to $C_G$ than it
took off. The flights that are *not backward* are those with $d_y > d_x$ or $\bar d_y < \bar d_x$, together with every
flight out of $C_I$ and into $C_G$; they form a class of rides (§15.1), written nb in the script, and $\rho_{\rm
nb}(M)$ is its least number of planes per passenger. NB is the class of plans with every word allowed whose
passengers ride no backward flight, in template order (FW with "not backward" in place of "forward").

A forward flight ($d_x < d_y$ and $\bar d_y < \bar d_x$) is not backward, and its reverse is backward. So:

* when every two cities are crossed, a central flight is forward or backward, and NB = FW;
* between two cities of which one is closer to both hubs (strictly), neither flight is forward and neither is
  backward: passengers of NB may ride both, towards the dominating city (as in Example 11.1) and towards the
  dominated one (as in Proposition 15.3);
* between two tied cities, with $d_x = d_y$ the flight towards the smaller $\bar d$ is not backward and its reverse
  is, with $\bar d_x = \bar d_y$ the flight towards the larger $d$ is not backward and its reverse is, and with both
  equal both flights are backward.

Time reversal (Remark 14.2, which applies to every instance: exchange the hubs, $d$ and $\bar d$, reverse every
flight) maps backward flights to backward flights: the reverse $y \to x$ of $x \to y$ is backward in the reversed
instance iff $\bar d_x \le \bar d_y$ and $d_x \ge d_y$. So the class is its own mirror image, as the forward class is.
Its two halves are not: "closer to $C_G$" ($\bar d_y < \bar d_x$) and "farther from $C_I$" ($d_y > d_x$) are exchanged,
and each alone fails, as does "never to a city that is no better on either side" (§15.5).

**Conjecture 15.5 (no backward ride).** Assume (AΔ) and $1 \le p \le t$. Then $F(M) = F_{\rm NB}(M)$ for every $M$.
Its *makespan form*, at costs 0 and without template order: with every flight between two different locations at
least 1 and $M \ge \Phi_0$, if a passenger flow satisfies (b) of Lemma 3.1, so does a passenger flow on the flights
that are not backward, at the same $M$; equivalently (Corollary 3.2), if some feasible plan has makespan at most $M$,
some feasible plan of makespan at most $M$ has no passenger on a backward flight.

On pairwise crossed instances Conjecture 15.5 is Conjecture 2.1, and its makespan form is Question 3.4. *Tested range*
(§15.5): the makespan form in its fractional version at every level down to $1/2$ plane per passenger on 59,180
instances with 2 to 6 cities, 300 of them with 7 or 8 (down to $1/3$ on 9,380 of them), symmetric and directed tables;
in its integer version at $p \le 6$ and $t \le 3p$ ($2p$ on the larger instances) on 4,548 instances, and at the $(t,
p)$ with $t \le 40$ where forward passengers fail in the relaxation; template order at $p \le 3$ on instances with two
or three cities; costs only at the front points of 79 instances where forward passengers fail, and where FW was tested
with costs (§§2, 5: as FW $\subseteq$ NB, $F \le F_{\rm NB} \le F_{\rm FW}$). Not tested: zero durations, more than
eight cities, costs in general.

**What is proved.** The makespan form holds when no two cities are crossed (Theorem 5.12 of the note gives a plan
without central flights), for $p = 1$ and for $t = p$ (Remark 2.5, with template order), and on pairwise crossed
instances with a tight table (Corollary 14.4), lines among them. It splits into two statements.

* *Fractional.* $\rho_{\rm nb}(M) = \rho_{\rm all}(M)$ for every $M \ge \Phi_0$. By Corollary 15.2 this is necessary:
  a level where it fails gives an integer counterexample.
* *Integer.* For integers $1 \le p \le t$, if an integral passenger flow of $t$ units satisfies (b) of Lemma 3.1 with
  $p$, so does an integral one on the flights that are not backward. Where the relaxation of the class is integral at
  $(t, p, M)$, meaning that $\rho_{\rm nb}(M) \le p/t$ gives a plan of the class with $t$ passengers and $p$ planes,
  this follows from the fractional statement. The relaxation is not always integral (Example 15.8); there the integer
  statement needs more than the equality of the two values (a proof of the fractional statement that replaces
  integral flows by integral flows, as Corollary 14.4(a) does on tight tables, would give it).

**Proposition 15.6 (the fractional statement in dual form).** Let $A$ be a class of rides and $M \ge \Phi_0$; fronts
are those of Definition 3.0 with $T(C_I) \ge 0$ and $T(C_G) \le M - 1$. Then
$$1 - \rho_A(M) \;=\; \max_{\mu}\ \min_{T}\ \mu\{\kappa : \kappa \text{ waits across } T\} \;=\; \min_{\nu}\
\max_{\kappa \text{ on } A}\ \nu\{T : \kappa \text{ waits across } T\},$$
where $\mu$ ranges over the probability distributions on the chains on $A$ and $\nu$ over those on the fronts.
Consequently the following are equivalent:

* (i) $\rho_A(M) = \rho_{\rm all}(M)$;
* (ii) for every probability distribution $\nu$ on the fronts, some chain on $A$ waits across fronts of total
  probability at least $1 - \rho_{\rm all}(M)$;
* (iii) for some probability distribution $\nu$ on the fronts, no chain at all waits across fronts of total
  probability more than $1 - \rho_A(M)$.

*Proof.* By Lemma 3.1 for real flows (§11), a real passenger flow $C$ of one unit is flown by a real plane flow of
value $p$ iff $W_C(T) \ge 1 - p$ at every front; so the least such $p$ is $1 - \min_T W_C(T)$ (the constant map $0$
is a front), and $1 - \rho_A(M)$ is the largest value of $\min_T W_C(T)$ over the flows $C$ of one unit on $A$. Such
a flow is a convex combination $\sum_\kappa \mu(\kappa)\,\kappa$ of chains on $A$ ($N_M$ has no cycle), and then
$W_C(T) = \mu\{\kappa : \kappa \text{ waits across } T\}$. This is the first equality. The second is the minimax
theorem (linear-programming duality) for the matrix with a row for each chain on $A$, a column for each front, and
the entry 1 where the chain waits across the front. (i) $\Leftrightarrow$ (ii): $\rho_A \ge \rho_{\rm all}$ always,
and $1 - \rho_A(M) \ge 1 - \rho_{\rm all}(M)$ says that the minimum over $\nu$ on the right is at least $1 -
\rho_{\rm all}(M)$. (i) $\Rightarrow$ (iii): take $\nu$ optimal for the class of all rides. (iii) $\Rightarrow$ (i):
with this $\nu$, $1 - \rho_{\rm all}(M) \le \max_\kappa \nu\{T : \kappa \text{ waits across } T\} \le 1 - \rho_A(M)$.
$\square$

In Example 11.1 the uniform distribution on the four fronts $F_1, \dots, F_4$ is a $\nu$ against which no forward
chain waits across more than $1/4$, while against every $\nu$ some chain waits across at least $1 - 17/23 = 6/23 >
1/4$; in Proposition 15.3(b) the same with $G_1, \dots, G_4$ and $2/7$.

*Relation to domination.* Three statements about a class $A$ at a level $M$, each implying the next:

* (D) every chain is dominated by a chain on $A$ (Definition 14.1);
* (D') for every distribution $\nu$ on the fronts, some chain on $A$ waits across as much of $\nu$ as any chain;
* (F) $\rho_A(M) = \rho_{\rm all}(M)$, that is (ii): against every $\nu$, some chain on $A$ waits across as much as
  all chains can guarantee against the worst distribution.

(D) and (D') are equivalent: given a chain $\kappa$, apply (D') to the uniform distribution on the fronts that
$\kappa$ waits across (if there is none, every chain dominates $\kappa$); some chain on $A$ waits across all of them.
Randomising does not help either: if a distribution $\mu'$ on the chains on $A$ has $\mu'\{\kappa' : \kappa' \text{
waits across } T\} \ge 1$ at every front that $\kappa$ waits across, every chain of its support dominates $\kappa$.
So comparing the classes one distribution of fronts at a time, or one chain at a time, is domination: Theorem 14.3
on tight tables, false on the two cities of Example 14.5. (F) asks less, and holds on that instance at every level
from 3 to 27 (computed in fractions, `scale example`: a forward fractional plan whose value is a lower bound for all
plans). In terms of flows, (D) replaces a real flow $C$ by a flow $C'$ on $A$ with
$W_{C'} \ge W_C$ at every front (Corollary 14.4(a)), while (F) asks only $\min_T W_{C'}(T) \ge \min_T W_C(T)$: the
replacement may lose waiting at the fronts where $C$ has some to spare, and it has to treat several chains of $C$
together, as the integer swaps of §10 had to.

**Remark 15.7 (the work bound holds for fractional plans; one plane).** Under (AΔ), $\rho_{\rm all}(M) \ge \Phi_0 /
\lfloor (M + \Phi_0)/2 \rfloor$. Indeed the proof of Proposition 3.7 of the note is linear in the flows: with its
potential $\psi$ ($0$ in $C_I$, $\min(d_x, \Phi_0)$ in $x$, $\Phi_0$ in $C_G$, which changes along every flight by at
most the duration), let $r(a) \ge 0$ be the rise of $\psi$ along the flight arc $a$. A chain rises by at least
$\Phi_0$ in all. A route of a plane rises by $R$ and falls by $B$ with $R - B = \Phi_0$ and $R + B \le M$, so $R \le
\lfloor (M + \Phi_0)/2 \rfloor$. For a fractional plan $(Y, C)$ with one unit of passengers, decomposed into chains
and routes, $\Phi_0 \le \sum_a r(a)\,C(a) \le \sum_a r(a)\,Y(a) \le \lfloor (M + \Phi_0)/2 \rfloor$ times the value of
$Y$. Hence a fractional plan with $t$ passengers and one plane needs $\lfloor (M + \Phi_0)/2 \rfloor \ge t\,\Phi_0$,
that is $M \ge (2t - 1)\Phi_0$, the makespan of the plan of Remark 2.5, which has no central flight. So with one
plane, and with $t = p$ (level $\Phi_0$), the least makespan is the least level of the relaxation, for all plans and
for every class of rides: one plane cannot relay with itself, and cutting it into fractions that relay with each other
does not help. The script checks the bound at every linear program of the runs of §15.5.

**Example 15.8 (the relaxation is not integral; computed).** Four cities at the points $(1, 3)$, $(1, 4)$, $(1, 6)$,
$(0, 7)$ of the plane, with the $L^1$ durations of `near` (§2) and $L = 10$: $d = (4, 5, 7, 7)$, $\bar d = (8, 7, 5,
3)$, $d_c$ the $L^1$ distance; (AΔ) holds, $1 \prec 2 \prec 3$, $1 \prec 4$, $2 \prec 4$, and cities 3 and 4 are tied
($d_3 = d_4$). At $M = 22$ all plans need exactly $2/3$ planes per passenger: a fractional plan with 3 passengers and
2 planes whose entries are halves of integers, exact, which doubled is a plan with 6 passengers and 4 planes
(simulated), and weights that give the bound $2/3$; at $M = 21$ they need $5/7$. But with 3 passengers and 2 planes no
plan has makespan 22 or 23: the least makespan is 24 (CP-SAT, and HiGHS on the same integer program), for all plans,
for class nb and with forward passengers alike. With 6 passengers and 4 planes it is 22; with 9 and 6 it is 24 again.
So the least makespan is not a function of $p / t$, and a level with $\rho_{\rm all}(M) \le p / t$ need not have a
plan: the integer statement of Conjecture 15.5 cannot be read off the equality of the fractional values. With one
plane this cannot happen (Remark 15.7); two planes suffice. The integer runs (`scale int`) of §15.5 met 10 such cases
among 135,106, on 8 instances, one of them pairwise crossed; at each of them class nb has the same least makespan as
all plans. The runs `scale nb` met 31 more levels with $\rho_{\rm all}(M) \le p / t$ and no plan, inside the gaps of
fwd.

### 15.5 Kill tests

These runs were made before any attempt at a proof, to kill Conjecture 15.5, its fractional half, or Conjecture 2.1 on
pairwise crossed instances. None did. They are computations on samples, not proofs. Commands are those of
`general_checks.py`, from `doc/theory/checks`, with their seeds; the families are those of §12 (`line`, `l1`,
`metric`, `tree`, `chord`, with `_total` for pairwise crossed instances), `any` (hub durations drawn independently
from 1 to $K$, a random table under (AΔ): two cities may have the same durations, and no pair need be crossed), and
each with the suffix `_dir`: a *directed* central table under (AΔ) (some flights $x \to y$ made longer, up to
$\min(d_x + d_y, \bar d_x + \bar d_y)$, then shortest routes through the cities). The linear programs are solved by
GLOP, the integer programs by CP-SAT with one worker (both of OR-Tools), on at most six processes; every plan is
decomposed and simulated, for a directed table by a simulator written for it and compared with `flowplan.simulate` on
symmetric ones. In every family but `any` each instance has a backward flight, so nb is a proper restriction. In the
`any` runs some instances have none, and there the test says nothing: 658 of the 5,000 of `any 5000 1506` (1,444 of
which have two cities), 167 of 1,000 and 269 of 2,000 in the two other runs with $K \ge 8$, 7 of the 3,000 of `any
3000 1527`, 52 of the 2,000 of `any_dir 2000 1528`, and 126 of the 800 of the integer run `any 800 1531`. Cities with
the same two durations, between which both flights are backward, occur only in the `any` runs: 382 of the 5,000
instances of the first, and 1,874 of the 3,000 of `any 3000 1527` ($K = 3$).

**Fractional** (`scale lp`). On each instance, at every level from $\Phi_0$ up to the first level where all plans need
at most $r$ planes per passenger ($r = 1/2$, or $1/3$ in the rows without `rmin`): $\rho_{\rm fwd}$, $\rho_{\rm nb}$
and $\rho_{\rm all}$. The class of all rides is solved on a model of its own, the two others on one model by changing
bounds. Two values within $10^{-7}$ are taken as equal; over all the runs the largest difference so discarded was $1.6
\cdot 10^{-15}$, and the smallest difference counted as a gap $9.4 \cdot 10^{-6}$ (of fwd). A level where nb needs
more than all would be scaled (Corollary 15.2) and confirmed by CP-SAT; there was none. On one instance in 20 each
level is also proved in fractions: a fractional plan of class nb whose value is an exact lower bound for all plans
(64,847 levels in the runs below). The work bound of Remark 15.7 held at every level, and no class needed fewer planes
per passenger than all plans.

| Run (`python3 general_checks.py scale lp ...`) | Instances | Pairwise crossed: instances / levels | fwd (= nb) above all there | The others: instances / levels | fwd above all: levels (instances) | nb above all | Levels proved in fractions |
|---|---|---|---|---|---|---|---|
| `line 3000 1501 5 3 6 8 rmin=1/2 out=gaps_line.json` | 3,000 | 3,000 / 73,758 | 0 | 0 / 0 | 0 (0) | 0 | 3,742 |
| `l1 6000 1502 5 3 6 7 rmin=1/2 out=gaps_l1.json` | 6,000 | 248 / 6,026 | 0 | 5,752 / 107,994 | 322 (147) | 0 | 5,690 |
| `metric 6000 1503 5 3 6 8 rmin=1/2 out=gaps_metric.json` | 6,000 | 277 / 6,393 | 0 | 5,723 / 87,521 | 65 (48) | 0 | 4,686 |
| `tree 5000 1504 5 3 6 6 rmin=1/2 out=gaps_tree.json` | 5,000 | 181 / 5,767 | 0 | 4,819 / 111,717 | 0 (0) | 0 | 6,310 |
| `chord 5000 1505 5 3 6 4 rmin=1/2 out=gaps_chord.json` | 5,000 | 1,634 / 43,998 | 0 | 3,366 / 70,530 | 176 (104) | 0 | 5,646 |
| `any 5000 1506 5 2 5 8 rmin=1/2 out=gaps_any.json` | 5,000 | 667 / 11,675 | 0 | 4,333 / 60,883 | 32 (19) | 0 | 3,574 |
| `metric_dir 2000 1507 5 3 5 8 rmin=1/2 out=gaps_metric_dir.json` | 2,000 | 126 / 2,880 | 0 | 1,874 / 29,770 | 6 (5) | 0 | 1,636 |
| `l1_dir 2000 1508 5 3 5 7 rmin=1/2 out=gaps_l1_dir.json` | 2,000 | 129 / 3,123 | 0 | 1,871 / 35,529 | 32 (20) | 0 | 1,906 |
| `chord_dir 2000 1509 5 3 5 4 rmin=1/2 out=gaps_chord_dir.json` | 2,000 | 764 / 18,518 | 0 | 1,236 / 22,564 | 24 (16) | 0 | 2,036 |
| `line_dir 1000 1510 5 3 5 8 rmin=1/2 out=gaps_line_dir.json` | 1,000 | 1,000 / 20,104 | 0 | 0 / 0 | 0 (0) | 0 | 962 |
| `l1_total 2000 1511 5 3 5 7 rmin=1/2 out=gaps_l1_total.json` | 2,000 | 2,000 / 49,930 | 0 | 0 / 0 | 0 (0) | 0 | 2,478 |
| `metric_total 2000 1512 5 3 5 8 rmin=1/2 out=gaps_metric_total.json` | 2,000 | 2,000 / 45,118 | 0 | 0 / 0 | 0 (0) | 0 | 2,260 |
| `chord_total 1500 1513 5 3 5 4 rmin=1/2 out=gaps_chord_total.json` | 1,500 | 1,500 / 37,306 | 0 | 0 / 0 | 0 (0) | 0 | 1,923 |
| `tree_total 1500 1514 5 3 5 6 rmin=1/2 out=gaps_tree_total.json` | 1,500 | 1,500 / 46,954 | 0 | 0 / 0 | 0 (0) | 0 | 2,489 |
| `l1 1000 1515 5 3 5 16 rmin=1/2 out=gaps_l1_big.json` | 1,000 | 154 / 5,592 | 0 | 846 / 23,098 | 116 (50) | 0 | 1,446 |
| `metric 1000 1516 5 3 5 20 rmin=1/2 out=gaps_metric_big.json` | 1,000 | 79 / 3,577 | 0 | 921 / 31,147 | 13 (7) | 0 | 1,696 |
| `chord 500 1517 5 3 4 10 rmin=1/2 out=gaps_chord_big.json` | 500 | 266 / 12,222 | 0 | 234 / 8,424 | 16 (7) | 0 | 1,057 |
| `any 1000 1518 5 2 5 16 rmin=1/2 out=gaps_any_big.json` | 1,000 | 188 / 6,138 | 0 | 812 / 21,080 | 6 (3) | 0 | 1,382 |
| `chord 120 1 5 3 4 6 five out=gaps_five_chord.json` | 120 | 55 / 3,527 | 0 | 65 / 2,825 | 11 (3) | 0 | 210 |
| `metric 120 2 5 3 4 6 five out=gaps_five_metric.json` | 120 | 10 / 314 | 0 | 110 / 2,834 | 3 (2) | 0 | 186 |
| `l1 120 3 5 3 4 6 five out=gaps_five_l1.json` | 120 | 10 / 418 | 0 | 110 / 4,078 | 10 (3) | 0 | 266 |
| `tree 120 4 5 3 4 6 five out=gaps_five_tree.json` | 120 | 8 / 536 | 0 | 112 / 4,980 | 0 (0) | 0 | 298 |
| `l1 1000 1521 5 3 5 6 out=gaps_l1_deep.json` | 1,000 | 62 / 2,754 | 0 | 938 / 32,906 | 72 (24) | 0 | 1,838 |
| `metric 1000 1522 5 3 5 8 out=gaps_metric_deep.json` | 1,000 | 60 / 2,708 | 0 | 940 / 29,420 | 35 (13) | 0 | 1,558 |
| `chord 800 1523 5 3 5 4 out=gaps_chord_deep.json` | 800 | 306 / 14,522 | 0 | 494 / 17,634 | 17 (9) | 0 | 1,696 |
| `tree 600 1524 5 3 5 5 out=gaps_tree_deep.json` | 600 | 33 / 1,717 | 0 | 567 / 21,879 | 0 (0) | 0 | 1,210 |
| `any 2000 1525 5 2 5 8 out=gaps_any_deep.json` | 2,000 | 260 / 8,688 | 0 | 1,740 / 47,436 | 30 (13) | 0 | 2,756 |
| `metric_dir 500 1526 5 3 5 8 out=gaps_metric_dir_deep.json` | 500 | 32 / 1,340 | 0 | 468 / 14,260 | 1 (1) | 0 | 721 |
| `any 3000 1527 5 3 6 3` | 3,000 | 4 / 68 | 0 | 2,996 / 35,972 | 3 (3) | 0 | 1,774 |
| `any_dir 2000 1528 5 3 5 6 rmin=1/2` | 2,000 | 48 / 674 | 0 | 1,952 / 21,348 | 2 (2) | 0 | 1,126 |
| `metric 200 1530 5 7 8 8 rmin=1/2` | 200 | 0 / 0 | 0 | 200 / 2,422 | 1 (1) | 0 | 136 |
| `chord 100 1529 5 7 8 3 rmin=1/2` | 100 | 16 / 588 | 0 | 84 / 2,148 | 8 (6) | 0 | 153 |

In all, 59,180 instances (distinct within each run) and 1,287,332 levels; 9,500 of the instances
have a directed table, 9,380 are taken down to $1/3$, and 300 have seven or eight cities (the last two rows):

* **nb needs more planes per passenger than all plans at no level**; on one instance in 20 this is proved in
  fractions at every level, 64,847 levels in all, with no failure;
* on the 16,617 pairwise crossed instances (436,933 levels), where nb = fwd, **fwd needs more at no level**;
* on the 42,563 others (850,399 levels), fwd needs more at 1,001 levels of 506 instances (none in the
  `tree` runs), 90 of these levels below $1/2$ plane per passenger.

On each of these 506 instances the script makes the largest gap exact: a fractional plan with all rides in
fractions, which multiplied by its denominator is a plan (simulated), and above its number of planes per passenger an
exact lower bound for forward passengers. So each is a counterexample to Conjecture 2.1 at the scaled $(t, p)$
(Corollary 15.2); on 135 of them (the first ten of each run with $t \le 60$) CP-SAT also finds no plan with forward
passengers there. The first 28 runs were first made before the review, with the three classes solved on one model;
repeated with the script as it is now, they give the same counts in every column, and the same instances and levels
where fwd needs more. The same linear programs solved by HiGHS on the first 1,000 instances of the second row give
the same counts (`scale lp l1 1000 1502 5 3 6 7 rmin=1/2` with and without `highs`: fwd needs more at 60 levels of 27
instances, nb at none, with both solvers).

*Five classes* (the four runs with `five`, 480 instances, levels down to $1/3$): besides fwd and nb, the central rides
$x \to y$ with $\bar d_y < \bar d_x$ only (goal), with $d_y > d_x$ only (away), and with $d_y < d_x$ or $\bar d_y <
\bar d_x$ (nondom: never to a city that is no better on either side). On the instances with a pair that is not
crossed: of 397 such instances and 14,717 levels, fwd needs more at 24 levels (8 instances), goal at 11 (4), away at
13 (4), nondom at 11 (4), nb at none. On the pairwise crossed ones no class needs more. So each half of "not backward"
fails alone, and so does nondom; the union of the two halves is the only one of the five that the runs do not kill.

**Integrality and the integer statement** (`scale int`). On each instance and for each $(t, p)$ with $p \le 6$ and $p
< t \le 3p$ (or $t \le 2p$ with `ratio=2`): the least level $M_f$ at which the relaxation has $p/t$ planes per
passenger, for all plans and for nb; then the least makespans by CP-SAT from $M_f$ up, for all plans and for class nb;
and whether forward passengers reach the least makespan. A pair $(kt, kp)$ is not solved when $(t, p)$ has a plan at
the same level ($k$ copies of it). The least margin $\rho(M_f - 1) - p/t$ over the runs was $9.4 \cdot 10^{-4}$, so no
level is decided by the tolerance.

| Run (`python3 general_checks.py scale int ...`) | Instances (pairwise crossed) | (instance, $t$, $p$) | Least makespan above $M_f$: all plans / class nb | Class nb misses the least makespan | Forward passengers miss it (on pairwise crossed instances) |
|---|---|---|---|---|---|
| `any 800 1531 5 2 4 6` | 800 (108) | 33,600 | 0 / 0 | 0 | 1 (0) |
| `chord 300 1532 5 3 4 3` | 300 (110) | 12,600 | 0 / 0 | 0 | 0 (0) |
| `l1 300 1533 5 3 4 5` | 300 (25) | 12,598 | 0 / 0 | 0 | 1 (0) |
| `metric 200 1534 5 3 4 6` | 200 (12) | 8,400 | 0 / 0 | 0 | 0 (0) |
| `line 150 1536 5 3 4 6` | 150 (150) | 6,300 | 0 / 0 | 0 | 0 (0) |
| `any 200 1544 5 3 5 3` | 200 (0) | 8,400 | 0 / 0 | 0 | 0 (0) |
| `l1 600 1538 5 4 6 7 ratio=2` | 600 (5) | 12,600 | 0 / 0 | 0 | 0 (0) |
| `metric 600 1539 5 4 6 8 ratio=2` | 600 (4) | 12,600 | 1 / 1 | 0 | 0 (0) |
| `chord 400 1540 5 4 6 4 ratio=2` | 400 (119) | 8,400 | 3 / 3 | 0 | 2 (0) |
| `any 400 1541 5 4 6 8 ratio=2` | 400 (2) | 8,400 | 0 / 0 | 0 | 1 (0) |
| `l1_dir 300 1542 5 4 5 7 ratio=2` | 300 (3) | 6,300 | 0 / 0 | 0 | 0 (0) |
| `file=gaps_l1.json 100 0 5 0 0 0 ratio=2` | 100 (0) | 2,100 | 6 / 6 | 0 | 7 (0) |
| `file=gaps_metric.json 48 0 5 0 0 0 ratio=2` | 48 (0) | 1,008 | 0 / 0 | 0 | 5 (0) |
| `any 150 1543 5 2 3 5 pmax=3 tmpl` | 150 (26) | 1,800 | 0 / 0 | 0 | 0 (0) |

(The two `file=` runs take the first instances of the files of the `l1` and `metric` runs above, where fwd fails in
the relaxation. In the third run 2 of the 12,600 cases were left out, a solve not finished in 120 seconds.) In all,
4,548 instances, 564 of them pairwise crossed, and 135,106 (instance, $t$, $p$):

* **class nb reaches the least makespan of all plans at every one**, and its least fractional level is that of all
  plans;
* the least makespan is above the least level of the relaxation at 10 of them, on 8 instances, by the same amount
  for all plans and for class nb: at $(3, 2)$ (two instances, Example 15.8 among them), $(4, 3)$ (three instances,
  one of them pairwise crossed: $d = (4, 6, 7, 9, 11, 14)$, $\bar d = (13, 11, 10, 9, 7, 4)$, a line with chords,
  levels 30 and 31), $(5, 4)$, $(9, 6)$ (twice) and $(11, 6)$ (twice). Everywhere else the relaxation is integral;
* forward passengers miss the least makespan at 17 of them: at $(7, 4)$, $(9, 4)$, $(8, 5)$, $(9, 5)$, at $(7, 5)$ (11
  times) and at $(11, 6)$ (twice); **never on a pairwise crossed instance, and never with $p \le 3$**. Twelve of the
  17 are on the instances of the two files; on the instances drawn from the families there are 5 in 131,998 cases.

**Integer, larger $(t, p)$, where forward passengers fail** (`scale nb file=gaps_....json 40 5`, once for each file
written with `out=` by the first 28 runs above). On every instance of these runs where fwd needs more planes per
passenger at some level, at each such level $M$ and for the two least $t$ and the largest $t \le 40$ with a $p$ such
that $\rho_{\rm all}(M) \le p/t < \rho_{\rm fwd}(M)$ (at most six pairs per instance): a plan with all rides, one of
class nb, one with forward passengers (CP-SAT).

On the 494 instances this makes 2,030 (instance, level, $t$, $p$); 41 of the instances have no pair with $t \le 40$
inside a gap and contribute none. At 31 of them no plan exists at all (the relaxation is not integral there, Example
15.8). At the 1,999 others a plan exists, **one of class nb exists at each**, and none has forward passengers (CP-SAT
at each, besides the bound of Corollary 15.2). The largest pair with a plan is $(40, 34)$; the least is $(7, 4)$, on
the last row of the table of §15.2 and on two other instances.

**Costs and template order.** `scale fronts` (two runs: `scale fronts file=gaps_l1.json 60 1551 5` and `scale fronts
file=gaps_metric.json 40 1552 5`) takes the six rows of the table of §15.2 with $t \le 12$ and the first instances of
the `l1` and `metric` files that have a pair $(t, p)$ with $t \le 12$ inside a gap of fwd (47 and 26 instances), each
with its least such pair and two random cost vectors (costs 0 to 9): 170 instances with costs, 818 front points of all
plans (flowplan's CP-SAT model). At each front point the least cost of class FW and of class NB (no backward ride,
template order; the layered model of the relay paper): FW has no plan at 170 of them (102 and 68 in the two runs) and
reaches $F$ at the 648 others; **NB reaches $F$ at all 818**. Template order at the least makespan, costs 0 (the last
run of the table above, with `tmpl`): class NB, in template order, reaches the least makespan of all plans at each of
the 1,800 cases ($p \le 3$, $t \le 3p$; 150 instances, 79 with two cities and 71 with three, 31 of them without a
backward flight).

**What the tests do not cover.** More than eight cities, and seven or eight beyond 300 instances; zero durations;
levels below $1/3$ plane per passenger (below $1/2$ in the larger runs); integer programs beyond $p = 6$ except inside
the gaps of fwd; costs and template order beyond the two runs above. The fractional test is exhaustive only on
instances with three cities: hub durations up to 4, and up to 6 without ties (§15.6: 7,363 and 44,461 enumerated
instances, 148,515 and 1,097,773 levels down to $1/3$, class nb above all plans at none).

### 15.6 Numerical checks

`general_checks.py scale ...` (commands from `doc/theory/checks`; `ortools` for the linear and integer programs):

| Run | Cases | Result |
|---|---|---|
| `python3 general_checks.py scale example` (without `ortools`: the first two items of each instance) | Proposition 15.3, the other rows of the table of §15.2, Example 14.5's instance, Example 15.8 | (AΔ); the plans written in §15.2 (and two more) simulated; the fronts of Proposition 15.3(b), of Example 11.1 and of two more instances against every forward chain (206, 511, 285 and 44 chains): each waits across at most one. With `ortools`: $\rho_{\rm all}$, $\rho_{\rm fwd}$ and $\rho_{\rm nb}$ exactly (a fractional plan and weights on the flight arcs, in fractions); the fractional plan times its denominator simulated; exact lower bounds above $\rho_{\rm all}$ for the classes goal and nondom on the instance of Proposition 15.3 ($3/4 > 5/7$) and for away on that of Example 11.1 ($3/4 > 17/23$); at each $(t, p)$ a plan, none with forward passengers, one of class nb; the least makespans; no plan without the ride named in the table; on Example 14.5's instance, in fractions, as many planes per passenger for forward passengers as for all plans at the levels 3 to 27; Example 15.8 as stated |
| `python3 general_checks.py scale example highs` (needs `highspy`, its own process) | Example 15.8 | no plan with 3 passengers and 2 planes at 22 and 23, one at 24 (HiGHS, simulated) |
| `python3 general_checks.py scale small 3 6 5 noties` | every instance with three cities, hub durations up to 6, no ties, a crossed pair and a pair that is not (44,461 instances; 1,097,773 levels down to $1/3$) | class nb needs more planes per passenger than all plans on none; 25 instances with a pair $(t, p)$, $t \le 24$, inside a gap of fwd; the least $t$ inside such a gap with a plan (CP-SAT, every pair of every gap) is 7, on three instances, the first that of Proposition 15.3 |
| `python3 general_checks.py scale small 3 4 5` | the same with hub durations up to 4, ties allowed (7,363 instances, 6,317 with ties; 148,515 levels down to $1/3$) | class nb needs more planes per passenger than all plans on none; without ties no pair $(t, p)$ with $t \le 24$ inside a gap of fwd; with ties the least $t$ inside a gap with a plan (CP-SAT, every pair of every gap) is 9, on 18 instances, the first that of the third row of the table of §15.2 |
| `scale lp`, `scale int`, `scale nb`, `scale fronts` | §15.5 | see the tables of §15.5 |

Not checked by the script: Proposition 15.1 and Corollary 15.2 beyond the instances where they are applied (every
scaled plan is simulated and every bound recomputed in fractions); Proposition 15.6 (it is linear-programming
duality; the linear program solved is the primal one, and its duals are the weights of the exact bounds).

### 15.7 Review of §15

**Independent adversarial review.** A reviewer who had not taken part in the work was given the paper, the script and
the outputs of the runs, asked to check every proof of §15 step by step and to probe the claims with code of its own.
It found no error in Proposition 15.1, Corollary 15.2, Proposition 15.3, Definition 15.4, Proposition 15.6, Remark
15.7 or Example 15.8 (as it then was), and none of its attempts killed Conjecture 15.5. With its own simulator it
checked the two plans of Proposition 15.3 from the text (routes, durations, loads of the nine and of the twelve
flights named, hand-overs), the differences of the four fronts, and every "iff" of the case analysis on each of the
206 forward chains (511 for Example 11.1's fronts). With its own linear programs (HiGHS, a model of its own, a plan
and a bound in fractions) it recomputed $\rho_{\rm all}$, $\rho_{\rm nb}$ and $\rho_{\rm fwd}$ on every row of the
table of §15.2, on Example 15.8, and at the 987 levels of the 494 instances where fwd needs more ($\rho_{\rm nb} =
\rho_{\rm all} < \rho_{\rm fwd}$ exactly at each); solved the game of Proposition 15.6 from both sides on two
instances (every chain against every front: $2/5$ for forward and all chains on Example 14.5's instance at $M = 8$,
where none of the 77 forward chains dominates the chain of the example; $1/4$ and $2/7$ on the instance of Proposition
15.3, 7,974 fronts); repeated two of the `five` runs with the classes solved in the other order (same counts); and
compared every number of the tables with the logs. Its own attempts on Conjecture 15.5, none of which succeeded: 1,248
instances with many cities of equal durations (18,560 levels), 922 directed tables (18,634 levels), every three-city
instance with hub durations up to 3 down to $1/3$ (4,444 instances, 69,780 levels), 485 mutations of the instances
where fwd fails (11,873 levels; fwd fails on 291 of them), 154 lines with chords and 7 or 8 cities (3,242 levels),
integer programs at small $(t, p)$ on 1,657 instances (4,971 cases; forward passengers miss the least makespan at $(7,
5)$ and $(9, 7)$ only), and 3,633 front points with costs, without template order, on 1,737 instances (a weak test:
forward passengers do not fail there either). Its findings, all taken into account:

1. *Error.* "FW has no plan at 170 front points, the least makespans": the two runs have 102 and 68 such points for
   106 and 64 instances with costs, so they are not one per instance. Reworded.
2. *Error.* "The instances above need $p \ge 5$" contradicted the row $(7, 4)$ of the same table, which lies inside the
   ranges of §2: the earlier runs missed the counterexamples by sampling, not by range. Rewritten, with the frequency
   that the integer runs give.
3. *Overclaim.* "An argument on real flows cannot be the whole proof" repeated, the other way round, the inference
   that §15 corrects in §11: Example 15.8 shows that the equality of the fractional values does not by itself give
   the integer statement, not that a proof on real flows cannot (Corollary 14.4(a) is one, and keeps integrality).
   Reworded in §15.3, §15.4 and in the list at the head of §15.
4. *Gap.* "A plan of the class" asked every ride to be in $A$, while "forward passengers" (the relay paper's
   Definition 0.3) restricts only the legs between two central cities; so $F_{\rm FW}(M) = \infty$ did not follow as
   written. A plan of the class is now one with no passenger on a central flight outside $A$, and the chains of Lemma
   3.2(a) of the note carry the argument (§15.1, Proposition 15.3).
5. *Claims that the script did not establish as worded.* "Each of the 494 instances is a counterexample at the scaled
   $(t, p)$" rested on floating-point values except on 123 of them; the script now makes each one exact (a fractional
   plan and a bound in fractions). "Each half of not backward fails alone, and so does nondom" rested on floating-point
   counts; the script now has exact bounds on the instances of Proposition 15.3 (goal and nondom need $3/4 > 5/7$) and
   of Example 11.1 (away needs $3/4 > 17/23$). The summary called "weaker than domination" proved; the strictness is
   a computation on Example 14.5's instance, now in fractions, and the summary says so.
6. *Numbers that could not be traced.* The smallest gap of fwd and the count of gap levels below $1/2$ are now
   printed by `scale lp`; "at one level below" and "with the triple pair" of Example 15.8 are now asserted; the result
   of the search with hub durations up to 4 was stated before its run was in the table; the table of §15.2 said that
   every listed plan was the scaled fractional plan, which is so for five rows of seven; "the least is $(7, 4)$, on
   the last row" (it is also on two other instances); "three instances" against "three (instance, level) pairs".
7. *Script.* `scale small` tried only the least pair of each gap, and skipped a gap whose least pair has no plan; it
   now tries every pair of every gap by increasing $t$. Both searches were repeated (the one without ties, up to 6,
   after the second round), with the same least $t$ on the same instances.
8. *Script.* The fractional kill test had no protection against a solve that would keep the previous basis: the
   classes were solved on one model by relaxing bounds, nothing checked that a smaller class is not below a larger
   one, and no exact certificate was taken. Now the class of all rides is solved on a model of its own, so that such a
   failure could only create a gap, never hide one; the order of the values is checked; and on one instance in 20
   every level is proved in fractions (a fractional plan of class nb whose value is an exact lower bound for all
   plans). Every `scale lp` run was repeated with these changes, with the same counts (§15.5).
9. *Script.* In `scale int` a solve for forward passengers or for template order that did not finish dropped the whole
   row, with the result for class nb already computed. The row is now kept, and the rows where a solve for all plans
   or for nb does not finish are printed. Of the runs of the table of §15.5, the first three and the five that
   follow the sixth were made before this change; one of them has rows left out (2 of 12,600, in the third), for
   which it is not known which solve did not finish.
10. *Partly vacuous cases.* In the run `any 5000 1506`, 658 instances have no backward flight (nb is the class of all
    rides) and 1,444 have two cities; cities with the same two durations occur only in the `any` family (382 of these
    5,000). §15.5 now says so, and has a run where most instances have such cities.
11. *Script.* Two results of `scale example` were printed and not asserted (the ride that every plan has; the least
    makespan of the triple pair of Example 15.8); they are asserted.
12. *Wording.* "Up to the order of the cities and time reversal": an instance and its time reversal are both
    enumerated when they have the same cities (44,461 enumerated instances without ties are 42,783 distinct ones; with
    ties, cities with the same two durations add duplicates: 7,363 enumerated are 6,432 distinct). Reworded.

*After the first round.* Example 15.8 was replaced by a smaller instance that the integer runs met: three passengers
and two planes on four cities, in place of five passengers and four planes on five cities ($d = (3, 5, 8, 9, 10)$,
$\bar d = (6, 6, 5, 4, 5)$, levels 17 and 19), which is the one the reviewer had verified in the first round and
which remains among the 10 cases of §15.5.

*Second round.* The same reviewer checked the revision. With its own linear program in fractions and its own integer
program (HiGHS without presolve) it verified the new Example 15.8: $5/7$ planes per passenger at 20 and 21, $2/3$ at 22
and 23, $3/5$ at 24, for all plans, nb and fwd alike; with $(3, 2)$ no plan at 20 to 23 and one at 24; with $(6, 4)$
one at 22; with $(9, 6)$ none before 24. It verified the same way four more of the cases where the least makespan is
above the least fractional level, among them the pairwise crossed one ($7/9$, $3/4$, $11/15$ at 29, 30, 31; with $(4,
3)$ no plan at 29 or 30 and one at 31; its table is tight on neither side). It compared every number of the integer
tables and of the search with hub durations up to 4 with the logs, replicated the run `any 3000 1527` with its own
linear program (same counts), checked every statement of the case analysis of Example 11.1(b) on each of its 511
forward chains, and read the changes of the script: a solve that kept a previous basis can now create a gap but not
hide one, and "in fractions" is justified (an exact plan of class nb whose value is an exact lower bound for all
plans). It found every finding of the first round addressed, with leftovers, now fixed: "both searches were repeated"
(one was); sentences that anticipated the repetition of the fractional runs, then still running, and a paragraph of
§15.5 that described the output of the script before its change (§15.5 is now written from the repeated runs, and the
two more runs it cited are in its table); "the runs of §15.5 met 10 such cases", where the runs `scale nb` met 31
more; "template order at $p \le 3$" without the size of the instances; the number of instances without a backward
flight, given for one `any` run only; the protection of finding 8, missing for the HiGHS backend; a label and a
strict comparison in the output of `scale lp`; "at $M = 21$ they need $5/7$", asserted as a lower bound only; and the
mirror images counted separately among the 18 instances of the search with ties.

*After the second round.* In the repeated runs one level of one instance (a line with five cities, at $M = 102$) was
at first not proved in fractions: the solver's fractional plan there has the denominator 34,404, above the bound
20,000 of the rounding. The rounding now tries a larger bound, the level is proved ($21/61$ planes per passenger for
nb and for all plans), and that run was repeated. The search without ties with hub durations up to 6 was repeated with
the script as it is now (§15.6): the same three instances, and class nb tested at each of its 1,097,773 levels.
