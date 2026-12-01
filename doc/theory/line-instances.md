# Line instances: the coverage bound, line templates, and harmful waiting

*Working paper.* The target was a theorem describing the Pareto front of *line instances*: the hubs at the two
ends of a segment, every city on it, every flight as long as the distance it covers. These are the collinear
limit of the benchmark suite's family "between the hubs", the hardest crossed case: every two cities are
crossed, (AΔ) holds, and (A1-NS) fails. The outcome is a sharp lower bound, an exact characterization of
the plans with exact cover, the least makespan as that of a template, and, for the costs, a reduction and an
obstruction.

1. **The coverage bound (Theorem A, proved).** On a line the time of a plane is $L$ plus twice the distance it
   flies backwards, and the planes together fly over every gap between two points backwards at least $t - p$
   times. The least cost of $p$ walks with this property and with every plane within the level is $E(M)$, a
   combinatorial quantity: a covering of the segment by *pieces* (backward sweeps), with a closed form for the
   cost of a plane. $E = R_{te}$ on every line instance (the relaxation of the flow paper that forgets when the
   passengers travel), and $E \le F$.
2. **Line templates (Theorem B, proved).** A covering whose pieces are ordered on every plane and matched city
   by city is flown, when its precedence graph has no cycle, by an earliest-start template, a feasible plan whose
   makespan is $L$ plus twice the largest backward distance along a chain of hand-overs. If no hand-over is *late*
   in a simple level test, the makespan is $L + 2\max_k B_k$, and when such a template has the least cost $E(M)$ it
   certifies $F(M) = E(M)$. Every plan whose planes cover every gap backwards exactly $t - p$ times is weakly
   dominated by a template of its own covering, which may wait (Corollary 3.2).
3. **Harmful waiting occurs on a line (Proposition C, proved by hand).** With $L = 12$, cities at 2, 3 and 5,
   $t = 5$ and $p = 3$, $E(28) = R_{te}(28) = 4(c_1 + c_2 + c_3)$ for every cost vector, but no feasible plan
   has makespan at most 29. So $F \ne R_{te}$ on lines, the least makespan is not always the balancing bound
   $L + 2K^*$, and the front is not read off the loads. Among the instances of an exhaustive search (§4) it has
   the fewest planes; none was found with two planes or with at most two cities.
4. **Exact cover at every makespan (Theorem 12.4, proved); the gap for the costs (Conjecture 12.7).** Conjecture D
   asks that every plan be weakly dominated by one whose planes cover every gap backwards exactly $t - p$ times,
   which would make the front the Pareto set of the line templates, the line form of Corollary 5.6 of the note. For
   the makespan it holds: the passengers are replaced by *greedy chains*, which only move forwards and never wait
   where a plane leaves forwards with a free seat, and a cut argument on a flow over time on the gaps (Hoffman's
   circulation theorem) flies exactly their crossings. So the least makespan of a line instance is that of a line
   template, Conjecture D holds when all costs are 0, and $F = F_E = E_{\rm tmpl} = E$ for one plane (Corollary
   12.6). The new plan's cost is not controlled: with costs, Conjecture D follows from flying the greedy chains of
   a least-cost plan at its cost (Conjecture 12.7), which holds on every least-cost plan tried but can fail for
   plans that are not of least cost (Example 12.8); the dual form of the proof meets an obstruction at a city dearer
   than its left neighbour and at least as dear as its right one (§12.5). A cost-free strengthening, that every plan
   is dominated by a plan with exact cover that lands at every city at most as often (Conjecture 13.1), holds on
   every plan tried and at every level searched to the end; with landing times it is false (Example 13.2). Its
   qualitative form, which keeps the set of cities a plan lands at, is proved (Corollary 13.4) and gives Conjecture D
   wherever some plan costs 0. $F = E$ at 4,276 of the 4,280 levels
   computed; harmful waiting is rare, needs at least three planes in the data, and none was found with two
   (Conjecture D2).

Nothing here is machine-checked. Definitions, lemmas and numbers of `doc/theory/exact-front.md` (revision 3)
are cited as "the note", those of `doc/theory/aligned-conjecture.md` as "the aligned paper", of
`doc/theory/flow-configurations.md` as "the flow paper" and of `doc/theory/relay-configurations.md` as "the
relay paper".

## 0. Statement and summary

The model is that of the note: instances (Definition 1.1), plans, feasibility, cost and makespan (Definition
1.2). $F(M)$ is the least cost of a feasible plan of makespan at most $M$ ($\infty$ if there is none), and
$R_{te}(M)$ the least cost of a connected flow configuration within $M$ (Definition 0.1 of the flow paper:
per plane a connected multiset of flights balanced from $C_I$ to $C_G$ of total duration at most $M$, and a
static passenger flow of $t$ units, at most as many passengers as planes on every flight). $R_{te} \le F$
(Lemma 0.2 of the flow paper).

**Definition 0.1 (line instance).** An integer $L \ge 2$ and positions $a_1, \dots, a_n$ ($n \ge 1$), pairwise distinct
integers with $0 < a_i < L$. $C_I$ is at 0 and $C_G$ at $L$; $d_i = a_i$, $\bar d_i = L - a_i$ and $d_c(i, j)
= |a_i - a_j|$ for $i \ne j$; the diagonal $d_c(i, i)$ is any natural number. Costs $c_i \in \mathbb N$, and
$1 \le p \le t$. $c(x)$ is the cost of the city at position $x$, with $c(0) = c(L) = 0$, and $c_{\min} = \min_i
c_i$.

Every pair of cities is crossed (Definition 1.8 of the note); (AΔ), hence (T), holds, and $(\Phi)$ of the flow
paper holds with $\Phi = L$; (A1-NS) fails for every pair, as $|a_i - a_j| < \min(a_i + a_j,\ 2L - a_i -
a_j)$. Repeated positions are discussed in §8.

**Definition 0.2 (points, gaps, pieces).** The *points* are $Q = \{0, L, a_1, \dots, a_n\}$, $0 = e_0 < e_1 <
\dots < e_m = L$. The *gaps* are the open intervals $(e_{j-1}, e_j)$, of lengths $\ell_j \ge 1$. A *piece* is a
pair $q = [u, v]$ of points with $u < v$, of length $|q| = v - u$, *bottom* $u$ and *top* $v$; it *covers* the
gaps inside $[u, v]$. Its kind is P if $u = 0 < v < L$, S if $0 < u < v = L$, I if $0 < u < v < L$, F if $q =
[0, L]$.

**Definition 0.3 (line configuration).** A *line configuration* $\Gamma$ gives every plane $k$ a finite
multiset $\Pi_k$ of pieces, such that every gap is covered by exactly $t - p$ of the pieces of $\Pi_1 + \dots +
\Pi_p$ (*exact cover*). The *load* of plane $k$ is $B_k = \sum_{q \in \Pi_k} |q|$, and its *cost* is
$$g(\Pi_k) = \sum_{[u, v] \in \Pi_k} \big(c(u) + c(v)\big) + c_{\min}\,\big(f_k + \max(0,\ f_k + 1 - i_k)\big),$$
with $f_k$ and $i_k$ the numbers of pieces of kind F and I in $\Pi_k$; $c(\Gamma) = \sum_k g(\Pi_k)$.

**Definition 0.4 (the values $E$ and $CR$).** $E(M)$ is the least $c(\Gamma)$ over the line configurations with
$L + 2B_k \le M$ for every $k$ ($\infty$ if there is none). $CR(M)$, the *coverage relaxation*, is the least
total landing cost of $p$ routes from $C_I$ to $C_G$ (lists of flights, Definition 1.2 of the note, item 2),
each of total duration at most $M$, that together fly over every gap backwards at least $t - p$ times.

**Theorem A (the coverage bound).** On every line instance, for every $M$,
$$CR(M) = E(M) = R_{te}(M) \le F(M).$$
In particular every feasible plan of makespan $M$ costs at least $E(M)$ and has makespan at least $L + 2K^*$,
where $K^*$ is the least $\max_k B_k$ of a line configuration (the *balancing bound*); $K^* \ge \lceil (t -
p)L/p \rceil$, so $L + 2K^*$ is at least the work bound $\lceil (2t - p)L/p \rceil$ of Proposition 3.7 of the
note.

**Definition 0.5 (schedules, levels, templates).** A *schedule* $\sigma$ of a line configuration gives every
plane an *order* of its pieces, $q_1, \dots, q_r$ with $\mathrm{bottom}(q_i) < \mathrm{top}(q_{i+1})$, and every
central point $x$ a bijection $\mu_x$ from the pieces with top $x$ to the pieces with bottom $x$ (as many by
exact cover). The plane's *walk* flies forward from 0 to the top of $q_1$, backward to its bottom, forward to the
top of $q_2$, and so on, and forward to $L$; a sweep from one hub to the other lands once, at a cheapest city.
The *level* of an event of plane $k$ is the backward distance it has flown before it: the *drop* at the top of
$q_i$ has level $|q_1| + \dots + |q_{i-1}|$, the *pick* at the bottom of $q_i$ has level $|q_1| + \dots +
|q_i|$. A *link* is a pair $(q, \mu_x(q))$; it is *late* if the level of the drop at the top of $q$ exceeds the
level of the pick at the bottom of $\mu_x(q)$. The *template* of $\sigma$ flies the walks, every forward sweep
carrying one passenger, the passenger left at the top of $q$ being taken at the bottom of $\mu_x(q)$, every leg
leaving as early as its plane and its passenger allow. $\mathrm{cost}(\sigma)$ is the landing cost of the walks
and $\tau(\sigma)$ the makespan of the template ($\infty$ if its precedence graph, Definition 4.1 of the relay
paper, has a cycle). $E_{\rm tmpl}(M)$ is the least $\mathrm{cost}(\sigma)$ with $\tau(\sigma) \le M$.

**Theorem B (line templates).** Let $\sigma$ be a schedule of a line configuration with loads $B_k$.

* (a) If $\tau(\sigma) < \infty$, the template is a feasible plan of cost $\mathrm{cost}(\sigma)$ and makespan
  $\tau(\sigma) = L + 2W$, where $W$ is the largest backward distance flown along a *chain of hand-overs* (not
  the passengers' chains of the aligned paper): a path that starts on a plane at time 0, follows it up to a drop,
  passes to the plane that picks the passenger dropped there, and so on, and ends at the end of a plane.
* (b) If no link is late, every plane flies its walk without waiting, $\tau(\sigma) = L + 2\max_k B_k$.
* (c) Hence $E(M) \le F(M) \le E_{\rm tmpl}(M)$; and $F(M) = E(M)$ as soon as some configuration $\Gamma$ with
  $c(\Gamma) = E(M)$ has a schedule $\sigma$ with $\mathrm{cost}(\sigma) = c(\Gamma)$ and $\tau(\sigma) \le M$ (a
  *certificate*), for instance one in the canonical orders of Lemma 1.4 with no late link, when $L + 2\max_k B_k
  \le M$.
* (d) A *chunk configuration* (Corollary 3.3) has a schedule in canonical orders without a late link; it is a
  certificate when its cost is $E(M)$. With a city at every integer point of $(0, L)$ the least makespan is $L +
  2\lceil (t - p)L/p \rceil$.

**Proposition C (harmful waiting on a line).** Take $L = 12$, cities at 2, 3 and 5, $t = 5$, $p = 3$, and any
costs. The only line configuration with loads at most 8 gives planes 1 and 2 the pieces $[2, 3]$ and $[5, 12]$
and plane 3 the pieces $[0, 2]$, $[0, 2]$, $[3, 5]$, $[3, 5]$; so $E(28) = R_{te}(28) = 4(c_1 + c_2 + c_3)$. No
feasible plan has makespan at most 29: $F(28) = F(29) = \infty$.

**Conjecture D (exact cover).** On every line instance with $p \le t$, every feasible plan of cost $C$ and
makespan $M$ is weakly dominated by a feasible plan whose planes fly over every gap backwards exactly $t - p$
times in total. Equivalently (Corollary 3.2), $F = E_{\rm tmpl}$: the front is the Pareto set of the points
$(\mathrm{cost}(\sigma), \tau(\sigma))$ of the schedules of line configurations.

**Conjecture D2 (two planes).** If $p \le 2$, $F = E$ on every line instance. As $E = R_{te}$ (Theorem A), this is
the line case of Conjecture 7.3 of the flow paper ($F = R_{te}$ for $p \le 2$). For $p = 1$ it is proved: $F =
R_{te}$ by Theorem 3.1 of the flow paper. For $p = 2$ it is proved when some optimal configuration has no relay
(Corollary 3.4).

**Theorem 12.4 (exact cover at every makespan).** On every line instance with $p \le t$, if some feasible plan has
makespan at most $M$, so does a feasible plan whose planes fly over every gap backwards exactly $t - p$ times.
Hence $F$, $F_E$ and $E_{\rm tmpl}$ are finite at the same levels: the least makespan of a line instance is the
least $\tau(\sigma)$ over the schedules of line configurations, and Conjecture D holds when every cost is 0. For
$p = 1$, $F = F_E = E_{\rm tmpl} = E$ (Corollary 12.6), so Conjectures D and D2 hold for one plane. With costs,
Conjecture D follows from Conjecture 12.7 (§12.5), which is open; it concerns plans of least cost, and can fail
for others (Example 12.8). It also follows from the cost-free Conjecture 13.1 (every plan is dominated by a plan with
exact cover that lands at every city at most as often), also open; with landing times it is false (Example 13.2).
Corollary 13.4 proves its qualitative form (a plan with exact cover and no larger makespan lands only at cities where
the given plan lands), hence Conjecture D at every level where some plan costs 0.

**Summary.**

| Result | Hypotheses | Status |
|---|---|---|
| Lemma 1.1: crossings and duration of a route on a line | line metric | proved |
| Lemma 1.2: the planes cover every gap backwards $t - p$ times | line metric | proved |
| Lemma 1.3: the landing cost of a route is at least $g$ of its pieces | costs $\ge 0$ | proved |
| Lemma 1.4: the canonical walk of a multiset of pieces costs exactly $g$ | — | proved |
| Lemma 2.1: trimming a covering to an exact cover | costs $\ge 0$ | proved |
| Theorem A: $CR = E = R_{te} \le F$ | line instance, $p \le t$, costs $\ge 0$ | proved |
| Lemma 3.1: a plan with exact cover can be normalized (same legs and times) so that hand-overs happen at turns, in time | line instance | proved |
| Theorem B: line templates, the level test, the certificate | line instance | proved |
| Corollary 3.2: plans with exact cover are dominated by templates ($F_E = E_{\rm tmpl}$) | line instance | proved |
| Corollary 3.3: chunk configurations; the work bound with a city at every point | line instance | proved |
| Corollary 3.4: visit configurations are role configurations; $F = E$ for $p \le 2$ without relays | line instance | proved (through Corollary 5.19 of the note, machine-checked) |
| Proposition C: $F(28) = \infty > E(28) = R_{te}(28)$ | the instance | proved (by hand; also enumeration and two solvers) |
| Example 4.3: the same with $n = 4$, $p = 5$ | the instance | proved (by hand; also enumeration and two solvers) |
| Example 4.4: $F(28) = 98 > 95 = E(28)$, both finite | the instance | CP-SAT only |
| $F = E$ | — | **false** (Proposition C, Examples 4.3, 4.4); holds at 4,276 of 4,280 computed levels |
| Conjecture D: $F = F_E$, the front is that of line templates | $p \le t$ | proved when all costs are 0 (Theorem 12.4), for $p = 1$ (Corollary 12.6) and at every level where some plan costs 0 (Corollary 13.4); **open with costs**, where it follows from Conjecture 12.7 and from Conjecture 13.1; holds at the 1,931 levels where $F_E$ was computed, at every level of the eight instances of the search (review, §11), at 4,785 levels of a third search (§5), and at 7,924 levels (some trivial, $F = 0$) of the third review, targeted at a dear city (§11) |
| Conjecture D2: $F = E$ for $p \le 2$ (the line case of Conjecture 7.3 of the flow paper) | $p \le 2$ | proved for $p = 1$ (Corollary 12.6; also the flow paper), and for $p = 2$ without relays (Corollary 3.4); open for $p = 2$ with relays; holds at 829 levels and on 2,775 instances at the balancing bound |
| Computing $E$ | — | strongly NP-hard (it contains $P \Vert C_{\max}$, §6); polynomial for fixed $n$ |
| Lemma 12.2: the plane flow of a plan, its chains, greedy chains | line instance | proved |
| Lemma 12.3: at least $t - p$ greedy chains wait across every front with $T(0) \ge 0$, $T(L) < M$ | line instance | proved |
| Theorem 12.4: exact cover at every makespan; $F$, $F_E$, $E_{\rm tmpl}$ finite at the same levels | line instance, $p \le t$ | proved |
| Example 12.5: the passengers' own chains (last crossings) can fail Lemma 12.3 | the instance | proved (by hand; also `exact`) |
| Corollary 12.6: $F = F_E = E_{\rm tmpl} = E$ for one plane | line instance, $p = 1$ | proved |
| Conjecture 12.7: the greedy chains of a least-cost plan are flown at its cost (implies Conjecture D) | $p \le t$ | **open**; holds on every least-cost plan tried (§9, §11, §12.5) |
| Example 12.8: the greedy chains of a plan that is not of least cost can cost more to fly | the instance | proved (by hand; also `exact`) |
| Conjecture 13.1: every plan is dominated by a plan with exact cover that lands at every city at most as often (implies Conjecture D for every cost vector) | $p \le t$ | **open**; holds on every plan tried and at every level searched to the end (§9, §11, §13.2); greedy chains do not realise it (Example 12.8) |
| Example 13.2: with landing times, Conjecture 13.1 is false | the instance | proved (by hand; also `landings`) |
| Proposition 13.3: a plane flow in the landing network whose forward crossings are exactly those of $t$ chains is a plan with exact cover and the same landings | line instance | proved |
| Corollary 13.4: a plan with exact cover and no larger makespan lands only at cities where the given plan lands; $F(M) = 0 \Rightarrow F_E(M) = E_{\rm tmpl}(M) = 0$ | line instance, $p \le t$ | proved (the plan also `landings`) |

## 1. Walks on a line

Throughout, a *route* is the list of the legs of a plane, as flights (Definition 1.2 of the note, item 2): it
starts in $C_I$ and ends in $C_G$, each flight leaving where the previous one arrived. Its *positions* are the
positions $y_0 = 0, y_1, \dots, y_r = L$ of its successive locations. A diagonal flight $i \to i$ repeats a
position; the other flights change it, by their duration.

**Lemma 1.1 (crossings and duration).** Let a route fly over gap $j$ forwards $f_j$ times and backwards $b_j$
times. Then $f_j = b_j + 1$, and the total duration of its flights is at least $L + 2B$, with $B = \sum_j b_j
\ell_j$, with equality if it has no diagonal flight.

*Proof.* A non-diagonal flight from $y$ to $y'$ lasts $|y' - y|$ and flies over exactly the gaps between $y$ and
$y'$, each once, in its direction. Going from position 0 to position $L$, the route crosses each gap once more
forwards than backwards. Its duration is the sum over the gaps of $(f_j + b_j)\ell_j = (2b_j + 1)\ell_j$, plus the
diagonal flights, which last at least 0. $\square$

**Lemma 1.2 (coverage).** In a feasible plan, and in a connected flow configuration, the planes fly over every
gap backwards at least $t - p$ times in total: $\sum_k b_j^{(k)} \ge t - p$ for every $j$.

*Proof.* Fix a gap $j$. *Plan.* The legs that carry a passenger form a route from $C_I$ to $C_G$ (Definition 1.2
of the note, item 3), so at least one of them flies over gap $j$ forwards. A leg carries at most one passenger,
so at least $t$ legs fly over gap $j$ forwards, and by Lemma 1.1 the planes do so $\sum_k (b_j^{(k)} + 1)$ times.
*Configuration.* Let $S$ be the set of locations at positions left of the gap. The passenger flow sends $t$
units from $C_I \in S$ to $C_G \notin S$, so the flights from $S$ to its complement, which are the flights over
gap $j$ forwards, carry at least $t$ units; they carry at most as many as the planes fly them, and the
multiset of plane $k$ is the multiset of a route (Euler, §1 of the flow paper), so Lemma 1.1 applies. $\square$

This is the work bound of the note (Proposition 3.7) applied gap by gap, with the potential equal to 1 right
of the gap and 0 left of it; summing over the gaps with weights $\ell_j$ gives back $s\,L \le p\,M$.

**The pieces of a route.** Delete the diagonal flights (the route keeps its other flights, and its landing cost
does not increase). A *turn* is an inner position $y_i$ with $y_{i-1} < y_i > y_{i+1}$ (a *maximum*) or $y_{i-1} >
y_i < y_{i+1}$ (a *minimum*). Between two consecutive turns, or a turn and an end, the route is a *sweep*, forward
or backward. The *pieces of the route* are its backward sweeps, $[\text{the minimum where it ends}, \text{the
maximum where it starts}]$; by Lemma 1.1, $b_j$ is the number of its pieces that cover gap $j$, and $B$ their total
length. A sweep from one hub to the other is a *crossing sweep*.

**Lemma 1.3 (the cost of a route).** Let costs be natural numbers. A route whose pieces form the multiset $\Pi$
lands at a total cost of at least $g(\Pi)$. More precisely: its turns at central points cost $\sum_{[u,v] \in \Pi}
(c(u) + c(v))$, and it has at least $f + \max(0, f + 1 - i)$ crossing sweeps, each with a landing that is not a
turn ($f$, $i$: its pieces of kind F and I).

*Proof.* Every maximum is the top of exactly one piece (the backward sweep that starts there) and every minimum
the bottom of exactly one piece; so the turns at central points are in bijection with the ends of the pieces at
central points, and each is a landing at its city. A crossing sweep has at least two flights (no flight joins
the hubs), so it lands at least once strictly inside, at a point that is not a turn; different sweeps share no
inner landing. Each costs at least $c_{\min}$.

*Counting the crossing sweeps.* A backward sweep is a crossing sweep iff its piece is F: $f$ of them. Let the
pieces be $q_1, \dots, q_r$ in the order of the route. The forward sweeps go from $u_0 = 0$ to $v_1$, from $u_1$
to $v_2$, ..., from $u_r$ to $v_{r+1} = L$ ($u_i$, $v_i$ the bottom and top of $q_i$); one is a crossing sweep iff
$u_{i-1} = 0$ and $v_i = L$. Among the $r + 1$ bottoms $u_0, \dots, u_r$, those equal to 0 are $u_0$ and the
bottoms of the pieces of kinds P and F: $1 + n_P + f$. Among the tops $v_1, \dots, v_{r+1}$, those equal to $L$
are $v_{r+1}$ and those of kinds S and F: $1 + n_S + f$. In $r + 1$ pairs $(u_{i-1}, v_i)$, at least $(1 + n_P +
f) + (1 + n_S + f) - (r + 1) = f + 1 - i$ pair a bottom 0 with a top $L$, since $r = n_P + n_S + i + f$. $\square$

**Lemma 1.4 (the canonical walk).** For every finite multiset $\Pi$ of pieces, the *canonical order* — the
pieces of kind P by increasing top; then the pieces of kinds I and F, the I by increasing bottom, an I first
and the F separated by I as long as there are I left; then the pieces of kind S by increasing bottom — is an
order (Definition 0.5). Its walk is a route whose pieces are $\Pi$, of duration $L + 2\sum_{q \in \Pi}|q|$ and
landing cost exactly $g(\Pi)$.

*Proof.* *Order.* Consecutive pieces $q, q'$ need $\mathrm{bottom}(q) < \mathrm{top}(q')$. After a piece of kind
P or F the bottom is 0, below every top. Before a piece of kind S or F the top is $L$, above every bottom. Two
consecutive pieces of kind I have bottoms $u \le u'$ and $u' < v'$. *Landings.* The walk turns exactly at the
ends of its pieces (each piece is one backward sweep, between two forward sweeps that rise), and lands once
more on each crossing sweep, at a cheapest city. *Crossing sweeps.* $f$ backward ones. A forward sweep is a
crossing sweep iff it leaves a bottom 0 (the start, or the end of a piece of kind P or F) for a top $L$ (a piece of
kind S or F, or the end). Write the middle part (kinds I and F) as a word. If it is empty, the only forward crossing
sweep goes from the last P (or the start) to the first S (or the end): one, and $f + 1 - i = 1$. If $i = 0 < f$, it
is $F^f$: the sweep into the first F, the $f - 1$ between two F, and the one after the last F: $f + 1$. If $1 \le i
\le f$, it is $I\,F\,I\,F \cdots I\,F\,F^{f - i}$: it begins with an I (whose top is central), every F after an I
is entered from a central bottom, and the crossing sweeps are the $f - i$ between two F and the one after the last
F: $f + 1 - i$. If $i \ge f + 1$, it is $I\,F\,I\,F \cdots I\,F\,I^{i - f}$: no F follows an F or ends the part,
so none. Sweeps between two P, or two S, or from a P into a middle part that begins with an I, join a central
point. So the walk has $f +
\max(0, f + 1 - i)$ crossing sweeps, the lower bound of Lemma 1.3, and costs $g(\Pi)$. *Duration.* Lemma 1.1.
$\square$

## 2. Trimming, and the proof of Theorem A

**Lemma 2.1 (trimming).** Let costs be natural numbers and $H = t - p \ge 0$. Let $\Pi_1, \dots, \Pi_p$ be finite
multisets of pieces that cover every gap at least $H$ times in total. Then there are multisets $\Pi'_k$ that cover
every gap exactly $H$ times, with $\sum_{q \in \Pi'_k}|q| \le \sum_{q \in \Pi_k}|q|$ and $g(\Pi'_k) \le
g(\Pi_k)$ for every $k$.

*Proof.* While some gap is covered more than $H$ times, take a maximal run $R = [\alpha, \beta]$ of consecutive
such gaps ($\alpha, \beta \in Q$).

*Case 1: a piece $q = [u', v'] \subseteq R$ exists.* Delete it from its multiset. The gaps it covers stay covered
at least $H$ times; the load drops. Its ends at central points no longer cost. If $q$ is of kind F, $f$ drops by
one and $f + \max(0, f + 1 - i)$ does not grow. If $q$ is of kind I, $\max(0, f + 1 - i)$ grows by at most one,
which costs at most $c_{\min}$, while $c(u') + c(v') \ge 2c_{\min}$ disappears. Kinds P and S leave the
crossing count unchanged. So the cost of that plane does not grow, and the others do not change.

*Case 2: no piece lies inside $R$.* Then $0 < \alpha$ and $\beta < L$: if $\alpha = 0$ and $\beta < L$, the
coverage drops at $\beta$, so some piece has top $\beta$, and its bottom is at least $0 = \alpha$, so it lies
inside $R$; symmetrically if $\beta = L$ and $\alpha > 0$; and if $R = [0, L]$ every piece lies inside. At
$\alpha$ the coverage rises, so some piece $q_1 = [\alpha, v_1]$ starts there, and at $\beta$ it drops, so some
piece $q_2 = [u_2, \beta]$ ends there; as neither lies inside $R$, $v_1 > \beta$ and $u_2 < \alpha$ (so $q_1 \ne
q_2$). Let $w \in \{\alpha, \beta\}$ have the smaller cost. If $w = \alpha$, replace $q_2$ by $[u_2, \alpha]$;
if $w = \beta$, replace $q_1$ by $[\beta, v_1]$. One piece loses $[\alpha, \beta]$, where the coverage exceeded
$H$; loads do not grow. The kinds are unchanged ($u_2 < \alpha < \beta < v_1$, all of $\alpha, \beta$ central),
so the crossing counts are too; the only end that moves goes from the dearer of $\alpha, \beta$ to the cheaper, so
the cost of its plane does not grow.

Each step lowers $\sum_j \ell_j \cdot (\text{coverage of gap } j)$ by at least the smallest gap length, so the
process ends, with every gap covered exactly $H$ times. $\square$

Case 2 is the heart of the bound: two planes that turn at $\alpha$ and at $\beta$ over a doubly covered stretch
can both turn at the cheaper of the two points, and neither flies further.

*Proof of Theorem A.* *$CR \le R_{te}$.* A connected flow configuration within $M$ gives every plane a multiset of
flights that is the multiset of a route of duration at most $M$ (Euler); by Lemma 1.2 the routes cover every gap
$t - p$ times, and their landing cost is the configuration's cost.

*$E \le CR$.* Take routes realising $CR(M)$. By Lemma 1.3 each costs at least $g$ of its pieces, which by Lemma
1.1 have total length $B_k \le (M - L)/2$ and cover every gap at least $t - p$ times in total. Lemma 2.1 turns them
into a line configuration with no larger loads and cost.

*$CR \le E$ and $R_{te} \le E$.* Take a configuration realising $E(M)$ and fly the canonical walks of Lemma 1.4:
routes of durations $L + 2B_k \le M$ and cost $c(\Gamma)$, covering every gap exactly $t - p$ times, so $CR(M)
\le E(M)$. For $R_{te}$, let the passenger flow be one unit on every forward flight of every walk. It is a flow:
at a central point $x$, the forward flights arriving are those of the walks' maxima at $x$ and of the crossing
sweeps landing at $x$, the forward flights leaving are those of the minima at $x$ and of the same crossing sweeps,
and the maxima at $x$ (the tops at $x$) are as many as the minima (the bottoms at $x$), since the coverage is $t -
p$ on both sides of $x$. At $C_I$ leave $p$ first flights plus one flight after each piece of bottom 0, that is
$p + (t - p) = t$ units, and no forward flight arrives there; symmetrically at $C_G$. Forward flights neither
arrive in $C_I$ nor leave $C_G$, so they are passenger arcs, and each carries at most as many units as planes
fly it.

*$R_{te} \le F$* is Lemma 0.2 of the flow paper. *Bounds.* A configuration has $\sum_k B_k = (t - p)L$, so $\max_k
B_k \ge \lceil (t - p)L/p\rceil$, and a plan of makespan $M$ needs $E(M) < \infty$. $\square$

*The price bound.* Proposition 3.8 of the note with the prices $\mu(a, b) = \sum$ of $\lambda_j$ over the gaps $j$
that the flight $a \to b$ crosses forwards, and the route bound $\rho(x) = \sum$ of $\lambda_j$ over the gaps left of
$x$, is the Lagrangian dual of the coverage constraints of $CR$: it gives $C \ge \sum_k \min_R \big(\mathrm{cost}(R) -
\sum_j \lambda_j f_j(R)\big) + t\sum_j\lambda_j$, the minimum over the routes $R$ of duration at most $M$. Every price
bound of Proposition 3.8, with any prices, is at most $R_{te}(M)$: its proof applies to a connected flow
configuration (the walk bound along an Euler route of each plane, flown without waiting; the route bound along the
$t$ paths of a decomposition of the passenger flow, the cycles having non-negative prices). So by Theorem A every
price bound on a line is at most $E(M)$.

## 3. Templates on a line

**Lemma 3.1 (hand-overs at turns).** Let a feasible plan on a line instance cover every gap backwards exactly
$t - p$ times in total. Then

* (a) every leg that flies over a gap forwards carries a passenger, and no leg that flies over a gap backwards
  does;
* (b) deleting the diagonal legs and then applying, from the given plan and while a stop brings and takes, the
  moves of the proof of Lemma 1.4 of the aligned paper (each removes a hand-off) give a feasible plan with the same
  other legs and the same times, hence no larger cost, the same makespan and the same coverage, in which no stop
  brings and takes; in it, a plane that lands at a central point $x$ while sweeping forwards keeps its passenger;
* (c) in that plan, for every central point $x$ and every $j$, the $j$-th departure from a minimum at $x$ (in time
  order) is no earlier than the $j$-th arrival at a maximum at $x$.

*Proof.* (a) Inside a gap, the planes fly over it forwards $p + (t - p) = t$ times (Lemma 1.1). Each passenger
flies over it forwards at least once, on distinct legs; so each forward crossing carries exactly one passenger, who
flies over the gap forwards exactly once and never backwards (that would need another forward crossing). Every
non-diagonal leg flies over a gap. (b) First delete the diagonal legs (§1 of the flow paper: a plane, and the
passenger it carries, wait instead; the other legs and their times are kept). Each move of the proof of Lemma 1.4 of
the aligned paper (shortcut, swap, exchange) keeps the legs and their times and removes a hand-off, so applying them
while a stop brings and takes ends in a normal leg system; as every leg now lasts at least 1, it has no
loop and is a feasible plan (the last part of the proof of Theorem 2.3 of the relay paper). It has the same legs, so
(a) holds for it. A plane sweeping forwards through $x$ arrives and leaves loaded by (a); if it dropped its
passenger it would also take one, which normality forbids. (c) Classify the stops at $x$ (a leg landing at $x$
and the next leg of its plane) by (a): at a maximum the leg in is loaded and the leg out empty, so its passenger is
handed off; at a minimum the leg in is empty and the leg out loaded, so its passenger was handed off to it; at a
forward pass the passenger stays on board (b); at a backward pass both legs are empty. So the hand-offs at $x$ go
from maxima to minima, and they form a bijection between the stops of these two kinds (every maximum hands off one
passenger, every minimum receives one, and a leg is the next leg of at most one leg). A passenger leaves $x$ no
earlier than it arrived. So for every time $\tau$, the minima left by $\tau$ received passengers from maxima reached
by $\tau$, distinct ones: there are at least as many of the latter. $\square$

*Proof of Theorem B.* (a) The configuration with its walks and journeys (each passenger rides a forward sweep
from 0, is left at its top $x$, rides the forward sweep that leaves the bottom $x$ of the matched piece, and so on;
positions increase along a journey, so it ends at $L$) is a relay configuration (Definition 4.1 of the relay paper),
and every flight of the walks lasts at least 1 (it joins two distinct points). By Proposition 4.2 of the relay paper its template is a feasible plan with the
landings of the walks, of makespan the heaviest path of the precedence graph. The flights of a path add up to its
forward and backward distances; along a path the position goes from 0 to $L$, passing from a leg arriving at $x$ to
a leg leaving $x$ at every hand-over, so forward minus backward is $L$ and the weight is $L + 2W$, $W$ the backward
distance, which is the sum of the level windows of the chain. (b) If no link is late, let every plane fly without
waiting: an event of level $h$ at position $x$ happens at time $x + 2h$, so every passenger is dropped at $x$ (level
$h$) no later than it is taken there (level $h' \ge h$), and the plan is feasible, with makespan $L + 2\max_k B_k$.
(c) $E \le F$ is Theorem A, $F \le E_{\rm tmpl}$ is (a). A certificate gives, by (a), a feasible plan of cost $c(\Gamma)
= E(M)$ and makespan $\tau(\sigma) \le M$; in canonical orders the cost is $c(\Gamma)$ by Lemma 1.4, and without a late
link $\tau(\sigma) = L + 2\max_k B_k$ by (b). (d) is Corollary 3.3. $\square$

The level test needs only the orders: at every central point, sort the levels of the drops and of the picks
there; some matching has no late link iff the $j$-th smallest drop level is at most the $j$-th smallest pick level
for every $j$, and then matching them in that order is one.

**Corollary 3.2 (plans with exact cover and templates).** Let $F_E(M)$ be the least cost of a feasible plan of
makespan at most $M$ that covers every gap backwards exactly $t - p$ times. Then $F_E = E_{\rm tmpl}$.

*Proof.* A template covers like its configuration, exactly, so $F_E \le E_{\rm tmpl}$. Conversely, put a plan of
$F_E(M)$ in the form of Lemma 3.1(b). Its pieces form a line configuration $\Gamma$; the orders of its pieces on
the planes are orders (each forward sweep rises); at every central $x$ match the $j$-th arrival at a maximum with
the $j$-th departure from a minimum. By Lemma 3.1(c) every passenger so matched is dropped before it is taken. The
template flies every sweep directly (or through one cheapest city), in exactly the flying time of the plan's sweep
with the same ends (line metric), and waits only when a precedence forces it; by induction along its precedence
graph (acyclic, as the plan's times satisfy all its precedences with durations at least 1), every event of the
template happens no later than the same event in the plan: $\tau(\sigma) \le M$. The template lands at the turns and once per crossing sweep, which the plan does too (Lemma
1.3), so $\mathrm{cost}(\sigma)$ is at most the plan's cost. $\square$

**Corollary 3.3 (chunk configurations).** Lay $t - p$ *laps*, each the segment flown from $L$ down to 0, end to end
on a *virtual walk* of length $(t - p)L$, and cut it at $p - 1$ places into consecutive *chunks*, plane $k$ taking
chunk $k$. If every cut falls on a point of $Q$, the chunks form a line configuration (inside a chunk, a lap
contributes one piece), and its canonical schedule, with the cut at a central $x$ between chunks $k$ and $k + 1$
matched as the last piece of $k$ (bottom $x$, pick at level $B_k$) and the first piece of $k + 1$ (top $x$, drop at
level 0), has no late link. So $F(M) \le c(\Gamma)$ for every chunk configuration with $L + 2\max B_k \le M$. With
a city at every integer point of $(0, L)$, the cuts at the multiples of $\lceil (t - p)L/p\rceil$ below $(t - p)L$
give loads at most
$\lceil (t - p)L/p\rceil$, and with Theorem A the least makespan is exactly $L + 2\lceil (t - p)L/p\rceil$.

*Proof.* A chunk is one piece if it lies in one lap, and otherwise a piece $[0, x]$, then full laps $[0, L]$, then
a piece $[y, L]$ (with $x$ or $y$ a hub when the cut falls at a lap's end); the canonical order is the virtual
order. The only links join the last piece of a chunk to the first piece of the next, at the cut, with levels $B_k$
and 0. $\square$

**Corollary 3.4 (visit configurations; two planes).** A line configuration without piece of kind I is a role
configuration of the note (Definition 5.1): plane $k$ drops off at the tops of its pieces of kind P, picks up at
the bottoms of its pieces of kind S, and crosses $2f_k + 1$ times at a cheapest city; its landings number $2t - p$,
its cost is $c(\Gamma)$ and its role loads are $\lambda_k = L + 2B_k$. Hence, if $p \le 2$ and some configuration
attaining $E(M)$ has no piece of kind I, then $F(M) = E(M)$.

*Proof.* At a central $x$, without pieces of kind I the tops at $x$ are those of pieces P and the bottoms those of
pieces S; exact cover makes them as many, which is the balance $\sum_k \mathrm{Dr}_k = \sum_k \mathrm{Pk}_k$. Every
layer of the cover is $[0, L]$ or $[0, x] + [x, L]$, so with $h$ cuts and $f$ pieces F, $h + f = t - p$ and the
landings number $2h + \sum_k (2f_k + 1) = 2t - p$. A drop-off at $x$ weighs $2x$, a pick-up $2(L - x)$, a crossing
$L$, so $\lambda_k = L + 2B_k$; the cost is $g$ with $i_k = 0$. For $p \le 2$, Corollary 5.19 of the note (machine-
checked) schedules every role configuration with $M_{\rm tmpl} = \max_k \lambda_k$, and Lemma 5.5 of the note makes
its template a feasible plan of cost $c(\Gamma)$. $\square$

So for two planes the only open configurations are those with relays (pieces of kind I), which are needed: Example
5.10 of the note is a two-plane line instance whose front point needs one (§7). Every instance of harmful waiting
found on lines (Proposition C, Examples 4.3, 4.4) has relays (and, by the second review's probe, so does every
configuration at the balancing level of the eight instances of §4); on 10,000 random visit configurations
(`templates`) none has a canonical template later than $L + 2\max_k B_k$, though 358 of them have a late link and
wait. (With random orders and matchings, visit configurations can be late: the canonical orders matter.)

The canonical schedule is not always free of late links (Example 7.1), and some configurations, even with no
plane turning twice at one point, have no plan at all within $L + 2\max_k B_k$ (Example 7.2, and Proposition C).

## 4. Harmful waiting

*Proof of Proposition C.* Points 0, 2, 3, 5, 12; gaps of lengths 2, 1, 2, 7; $t - p = 2$. Let a feasible plan have
makespan $M \le 29$. By Lemma 1.1 plane $k$ flies at least $12 + 2B_k \le 29$, so $B_k \le 8$; by Lemma 1.2 the
backward distances add up to at least $2 \cdot 12 = 24 = 3 \cdot 8$. So every $B_k = 8$, the cover is exact, and
every plane waits at most $M - 28 \le 1$ in all. Replace the plan by the plan of Lemma 3.1(b): it is feasible, of the
same makespan, and covers exactly, so all of this holds for it; the rest of the proof is about that plan.

*The configuration is forced.* The gap $(5, 12)$, of length 7, is covered twice, by pieces of length at most 8
that contain it: only $[5, 12]$ ($[3, 12]$ has length 9), on two different planes $A_1, A_2$ (two on one plane would
weigh 14). Each has one unit left, and the only piece of length 1 is $[2, 3]$; without it, the third plane $C$ would
carry $24 - 14 = 10 > 8$. So $A_1$ and $A_2$ fly $[2, 3]$ and $[5, 12]$, and $C$ covers $(0, 2)$ and $(3, 5)$ twice
and $(2, 3)$ not at all: $[0, 2], [0, 2], [3, 5], [3, 5]$. Then $E(28) = 2(c_1 + c_2 + c_3) + 2(c_1 + c_2 + c_3)$
(no crossing sweep is counted: $A_k$ has $f = 0$, $i = 1$; $C$ has $f = 0$, $i = 2$), and $R_{te}(28) = E(28)$ by
Theorem A.

*The orders are forced.* On $A_k$, $[5, 12]$ then $[2, 3]$ is not an order ($5 \not< 3$): $A_k$ flies $0 \to 3 \to
2 \to 12 \to 5 \to 12$ and leaves 2, a minimum, at time 4 plus its waiting, at most 5. On $C$, a piece $[3, 5]$
before a piece $[0, 2]$ is not an order ($3 \not< 2$): $C$ flies $0 \to 2 \to 0 \to 2 \to 0 \to 5 \to 3 \to 5 \to 3
\to 12$, and its maxima at 2 are reached at times 2 and 6 at the earliest.

*Contradiction.* By Lemma 3.1(c), the second departure from a minimum at 2 is no earlier than the second arrival at
a maximum at 2: but the two departures are by time 5 and the second arrival is at 6 or later. $\square$

At 30 a plan exists (with costs $(1, 2, 3)$, $F(30) = 11$, by CP-SAT and by HiGHS). The mechanism: the two planes $A_k$ must
take their passengers at 2 early, because they still have the long piece $[5, 12]$ to fly, and plane $C$ must drop
its passengers at 2 late, because its two pieces $[0, 2]$ come one after the other. The mirror image ($x \mapsto 12 -
x$: cities at 7, 9, 10) behaves the same way.

**Example 4.3 (four cities, five planes).** $L = 10$, cities at 3, 6, 7, 8, $t = 7$, $p = 5$. As in the proof
above, at $M \le 19$ every load is 4 and the cover is exact. The gap $(0, 3)$ is covered only by pieces $[0, 3]$,
on two planes, each with one more unit, $[6, 7]$ or $[7, 8]$, flown second. The gap $(3, 6)$ is covered twice by
$[3, 6]$ or $[3, 7]$, on two other planes, with at most one unit left. So the gap $(8, 10)$, which only pieces of
length at least 2 cover, is covered twice by the fifth plane, flying $[8, 10]$ twice; and a piece with top 8 is $[7,
8]$ ($[6, 8]$, of length 2, fits on no plane). There are six line
configurations with loads at most 4 (`line_checks.py harmful` lists them); in each, the plane with the two pieces
$[8, 10]$ leaves its first minimum at 8 at time $10 + 2$ plus at most one unit of waiting, while every piece with
top 8 is $[7, 8]$ flown after a piece of length 3, so the first arrival at a maximum at 8 is at time 14. Applied, as
in the proof of Proposition C, to the plan of Lemma 3.1(b), Lemma 3.1(c) gives $F(18) = F(19) = \infty$, while
$E(18) = R_{te}(18) < \infty$. This was the first instance found, in the
random study of §5 (costs $(11, 15, 2, 10)$: $E(18) = 94$, and the least makespan is 20, $F(20) = 74$).

**Example 4.4 (a gap at a finite level).** $L = 12$, cities at 7, 8, 9, 10, 11 with costs $(5, 12, 5, 3, 10)$, $t =
10$, $p = 6$. The least makespan is 28, the balancing bound, but $F(28) = F(29) = 98 > 95 = E(28) = E(29) =
R_{te}(28)$; at 30, $F = E = 58$ (CP-SAT for $F$, $F_E$ and $R_{te}$, the piece program for $E$; plans simulated).
The configuration of cost 95 has one late link and its canonical template ends at 30. So harmful waiting also
raises the cost of a point that exists, and $F_E(28) = 98 = F(28)$, as Conjecture D says.

*The search.* Every instance with $2 \le p \le 6$, $1 \le n \le 5$, $L$ and $t$ in the ranges of the table of §5
was solved at its balancing bound $L + 2K^*$ with costs 0 (CP-SAT). The least makespan exceeds the bound on 8 of
29,505 instances (§5): with $p = 3$, only $L = 12$, cities $\{2, 3, 5\}$ and its mirror, $t = 5$; with $p = 5$, six
instances with $L = 10$ and three or four cities. None with $p = 2$, none with $n \le 2$, none with $p = 4$ or $p = 6$
in the ranges searched.

## 5. The data

All solves are CP-SAT on one worker; every plan of the flow models is decomposed and simulated by
`flowplan.simulate`. $F$ is flowplan's model; $F_E$ the same model with the exact-cover constraint of Corollary
3.2; $R_{te}$ the model of the flow paper; $CR$ and $E$ as in Definition 0.4, $E$ also by the piece program of §6.

*Random study* (scratch scripts, not in the repository). 500 random line instances: $n$ from 2 to 5, $L \le 13$,
costs from 1 to 15, $p$ from 1 to 6, $t \le 12$; every level from the work bound to the level where $F$ reaches $(2t -
p)c_{\min}$: 1,789 levels, 888 front points.

* $CR = E = R_{te}$ at every level (as Theorem A says); the piece program agrees with the walk model.
* $F = F_E$ at all 1,789 levels (Conjecture D).
* $F = E$ at 1,787 levels; the other two are Example 4.3 ($M = 18, 19$).
* Certificate (Theorem B(c)): the configuration found by the piece program passes the level test in canonical
  order at 1,448 of the 1,452 levels where $E$ is finite; at two more its template, with waiting, ends within $M$;
  the last two are Example 4.3.

*More planes* (`front_search`, scratch). 400 instances with $3 \le p \le 6$, $n \le 5$, $L \le 12$, $t \le 12$, costs
0–12: 1,520 levels, $F = E$ at all but two, those of Example 4.4.

*Exact cover* (third revision, scratch, CP-SAT with 120 s per solve). 2,000 random line instances with $2 \le p \le
6$, $n \le 5$, $L \le 12$, $p < t \le 10$, costs drawn from $\{0, 0, 1, 2, 3, 5, 8, 12\}$ (zeros make excess cover
cheap), every level from the balancing bound $L + 2K^*$ to the cheapest point, the search being capped at 12 levels
above the bound: $F = F_E$ at all 4,785 levels; five instances were left out, a solve not finished.

*Two planes.* 400 instances with $p = 2$ ($n \le 5$, $L \le 12$, $t \le 8$, costs 0–12): $F = E$ at all 829 levels.
3,000 random two-plane configurations, every plane's touching pieces merged: all have a feasible plan of makespan
$L + 2\max_k B_k$ in which every plane flies exactly the multiset of flights of its canonical walk, in any order,
waiting allowed (an exact CP-SAT model); 197 fail the level test in canonical order, 49 fail it in every order and
need waiting. The zero-cost
searches below found no two-plane instance above the balancing bound. This is the evidence for Conjecture D2.

*Least makespan* (zero costs; `line_checks.py search`). Every instance of the following ranges, its balancing bound
$K^*$ by the piece program and $F$ at $L + 2K^*$:

| $p$ | ranges ($n$: $L \le$, $t \le$) | instances | least makespan above $L + 2K^*$ |
|---|---|---|---|
| 2 | 1: 12, 8; 2: 11, 7; 3: 10, 7; 4: 9, 6 | 2,775 | none |
| 3 | 1: 12, 9; 2: 14, 9; 3: 12, 8; 4: 11, 8; 5: 11, 7 | 9,213 | $L = 12$, cities $\{2, 3, 5\}$ and $\{7, 9, 10\}$, $t = 5$ (Proposition C) |
| 4 | 1: 12, 10; 2: 13, 10; 3: 11, 10; 4: 11, 9; 5: 10, 8 | 7,242 | none |
| 5 | 1: 10, 12; 2: 12, 11; 3: 11, 11; 4: 11, 10; 5: 10, 9 | 6,765 | six, all with $L = 10$: cities $\{2, 3, 7\}$, $\{3, 7, 8\}$, $\{2, 3, 4, 7\}$, $\{3, 6, 7, 8\}$ ($t = 7$), $\{2, 3, 5\}$, $\{5, 7, 8\}$ ($t = 8$) |
| 6 | 2: 11, 12; 3: 10, 12; 4: 10, 11 | 3,510 | none |

($t$ ranges over $p + 1, \dots$ the bound; cities over all subsets of $\{1, \dots, L - 1\}$ of the given size.)

*Shapes of the optimal configurations.* At the 888 front points of the random study, in the configuration found:
planes without piece (a single crossing) 549, one piece 1,622 (P 628, S 614, I 195, F 185), two pieces 995 (PS 365,
PP 202, SS 202, FS 64, FP 51, IS 37, IP 34, FF 31), three or more 422. 181 of the 888 configurations have a piece of
kind I (a relay), with at most three per plane. In plan terms, for a plan with exact cover (one is optimal at every
level where $F_E$ was computed; Corollary 3.2 and Lemma 3.1): every forward flight carries a passenger, no backward
flight does, and after the normalization of Lemma 3.1(b) passengers change planes only at turns, a plane drops at the
top of
every piece and picks at its bottom, and the relays are zigzags $C_I \to v_1 \to u_1 \to v_2 \to u_2 \to \cdots$
with $u_i < v_{i+1}$, the shuttles of the relay paper when they alternate between two cities.

*The shuttle family* (Example 5.4 of the relay paper) is a line instance: $L = 3k + 3$, cities at 1 and 4, costs
$(8, 4)$, $p = k + 1$, $t = 2k + 1$. Its configuration — one plane with $k$ pieces $[1, 4]$ (the shuttle), $k$ planes
with $[0, 1]$ and $[4, L]$ — has loads $3k$, cost $28k$ and no late link for every $k$ (drops at 1 at level 0 against
picks at levels $3, 6, \dots, 3k$; drops at 4 at levels $0, 3, \dots, 3k - 3$ against picks at level $3k$), so $F(9k +
3) \le 28k$ for every $k$ by Theorem B; the piece program gives $E(9k + 3) = 28k$ for $k \le 6$. Example 5.10 of
the note is the line instance $L = 4$, cities at 1 and 3: its point $(15, 8)$ is the configuration $\{[0, 1], [3,
4]\}$, $\{[1, 3]\}$, a split crossing.

## 6. Algorithm and complexity

*The piece program.* $E$ at level $K = \lfloor (M - L)/2 \rfloor$ is the integer program over the counts
$n_{k, q} \in \{0, \dots, t - p\}$ of every piece $q$ on every plane $k$: $\sum_{k, q \ni j} n_{k,q} = t - p$ for
every gap $j$, $\sum_q |q|\,n_{k, q} \le K$, and the cost $\sum_k \big(\sum_q (c(u_q) + c(v_q))n_{k,q} + c_{\min}(f_k +
z_k)\big)$ with $z_k \ge f_k + 1 - i_k$, $z_k \ge 0$. There are $\binom{n + 2}{2}$ pieces.

*A dynamic programme.* For one plane, let $G[b]$ be the least $g(\Pi)$ over the multisets of load at most $K$ whose
coverage vector (gap by gap) is $b \in \{0, \dots, t - p\}^{n+1}$. Then $E$ is the least $\sum_k G[b_k]$ over $b_1 +
\dots + b_p = (t - p, \dots, t - p)$, a dynamic programme over the planes on the partial sums, in $O(p\,S^2)$ steps
with $S = (t - p + 1)^{n + 1}$ states, polynomial in $t$, $p$ and $K$ for a fixed number of cities.

*Hardness.* With $t = p + 1$ and costs 0, $E(L + 2K) < \infty$ iff the gaps can be split into $p$ groups of total
length at most $K$ each (every piece is a run of consecutive gaps, and splitting a piece into its gaps changes no
load). This is $P \Vert C_{\max}$, strongly NP-hard when $p$ is part of the input (3-Partition): computing $E$, or
the balancing bound, has no pseudo-polynomial algorithm unless P = NP. Whether the same holds for $F$ on lines is
not settled here (Proposition C shows that $F$ can be above $E$; a reduction would need templates without late
links for the yes-instances).

*The certificate algorithm.* Solve the piece program; take the configuration found, its canonical orders and, at
every city, the matching of the drops and picks sorted by level; compute the earliest-start template (a longest-path
computation over its events). If it ends by $M$ (in particular if the level test passes), $F(M) = E(M)$ and the
template is an optimal plan (Theorem B(c)); otherwise $E(M)$ is only a lower bound. On the random study of §5 the canonical schedule certifies $F(M) = E(M)$ at 1,450 of the 1,452 levels
where $E$ is finite (1,448 by the level test alone), and fails only on Example 4.3, where $F > E$. When the level
test fails, other orders of the same cost may pass it (Example 7.1).

## 7. Tempting statements that are false

Each is refuted by an instance of this paper; "two solvers" means a CP-SAT solve and a HiGHS solve (without
presolve when HiGHS says infeasible) on the same model, "by hand" a proof in the text.

* *No harmful waiting on a line* ($F = R_{te}$, as Conjecture (C) of the flow paper hoped under (AΔ)): false,
  Proposition C (by hand, and two solvers); among the instances found it has the fewest planes ($p = 3$, $n = 3$,
  $L = 12$, $t = 5$).
* *The least makespan is the balancing bound $L + 2K^*$* (a scratch study of 29 November found it on 3,504 two-city
  line instances):
  false, Proposition C. It holds on every instance searched with at most two cities.
* *The front is the coverage relaxation* ($F = E = CR$): false at the least makespan (Proposition C) and at a level
  where both are finite (Example 4.4).
* *The canonical order is the best order*: false.

**Example 7.1.** $L = 9$, cities at 3, 5, 6, 7: planes $\{[5, 6]\}$, $\{[3, 9]\}$, $\{[0, 3], [0, 5], [6, 9]\}$. In
  canonical order the third plane drops at 5 at level 3, and the first picks there at level 1: a late link. Flying
  $[0, 5]$ before $[0, 3]$ costs the same and has no late link. (With waiting, the canonical template is still within
  $L + 2\max_k B_k$ here, as the first plane has slack.)

* *Every line configuration has a plan of makespan $L + 2\max_k B_k$*: false, even when no plane has a piece ending
  where another of its pieces begins.

**Example 7.2.** $L = 20$, cities at 4, 5, 6, 7, 10, 14, 15, one layer ($t = p + 1$, $p = 4$): planes $\{[0, 4], [5,
  6]\}$, $\{[6, 7], [10, 14]\}$, $\{[4, 5], [7, 10], [14, 15]\}$, $\{[15, 20]\}$, all of load 5. The orders are
  forced (a later piece must have its top above the earlier bottom). A template of makespan $30 = L + 2 \cdot 5$ cannot
  wait, so it has no late link; but the only drop at 6 is the first plane's, at level 4, and the only pick at 6 the
  second plane's, at level 1. So no schedule of this configuration has $\tau(\sigma) \le 30$. (Moreover no plan of
  makespan 30 flies these walks. Such a plan cannot wait: every leg leaves when the previous leg of its plane
  arrives. In the notation of the proof of Lemma 1.4 of the aligned paper, a stop $(\lambda, \mu)$ that brings and
  takes has $\mathrm{arr}(b) \le \mathrm{dep}(\mu) = \mathrm{arr}(\lambda) \le \mathrm{dep}(\nu)$, so the exchange,
  which needs $\mathrm{dep}(\nu) < \mathrm{arr}(b)$, never applies; the shortcut needs a passenger to land twice at
  $x$, impossible as positions rise along a passenger's legs (Lemma 3.1(a)); only swaps remain, which keep the
  succession, so Lemma 3.1(c) applies to the walks themselves. `ablate` checks the turn count for every order.)
  The chunk configuration $\{[0, 5]\}, \{[5, 10]\}, \{[10, 15]\}, \{[15, 20]\}$ has the same loads, no late link, and
  fewer cut points. (So the theorem cannot be "every configuration is schedulable"; a proof of Conjecture D has to
  choose the configuration.)

* *The level test decides the certificate*: false; on the random study two optimal configurations fail it in
  canonical order but their templates, which wait, end within $M$ (e.g. $L = 9$, cities 3, 4, 8 with costs $(13, 14,
  3)$, $t = 11$, $p = 5$, $M = 41$, $F = E = 51$: three planes drop off twice at 8, two planes pick up three times at 8
  and have slack 13).
* *The work bound $\lceil (2t - p)L/p\rceil$ is the least makespan*: false in general (with one city the planes can turn
  only there); with a city at every integer point the least makespan is $L + 2\lceil (t - p)L/p\rceil$, which can
  exceed the work bound by one (Corollary 3.3).
* *Visits suffice on lines* (role configurations, no relay): false; Example 5.10 of the note is the line instance $L =
  4$, cities at 1 and 3, and its front point $(15, 8)$ needs the split crossing $[1, 3]$ (no visit configuration
  reaches makespan 8: Theorem 5.12 of the note); the shuttle family (Example 5.4 of the relay paper) uses $k$ pieces
  $[1, 4]$ on one plane, a relay with $2k - 1$ central flights, and segments with fewer central flights do not reach
  its front for $k \le 8$ (the relay paper, CP-SAT).

## 8. Where the hypotheses are used

* **The line metric** ($d_i = a_i$, $\bar d_i = L - a_i$, $d_c(i, j) = |a_i - a_j|$): in Lemma 1.1 (a flight lasts the
  length it flies over), hence in Lemma 1.2, in the bound $L + 2B_k$, and in the levels of Theorem B (an event of
  level $h$ at $x$ happens at time $x + 2h$ without waiting). Without it the bound fails: with $L = 4$, a city at 2
  and $\bar d = 1$ instead of 2, one plane and one passenger reach $C_G$ at time 3, while $E(3) = \infty$
  (`line_checks.py ablate`).
* **Cities strictly between the hubs**: pieces have their ends in $[0, L]$ and routes stay there, which Lemma 1.1
  uses (a city beyond $C_G$ would let a plane overshoot $L$ and turn beyond it). **Distinct positions**: for
  simplicity. With several cities at one position, take the cheapest for $c(x)$; flights between them last 0,
  which Lemma 1.3 handles as landings and Theorem B never uses, but Lemma 3.1(b) and Corollary 3.2 then need the
  leg systems with zero-time loops of the aligned paper; this case is not checked.
* **Integer positions**: durations are natural numbers (Definition 1.1 of the note); the levels are $\lfloor (M -
  L)/2\rfloor$. (Lemma 2.1 would terminate with any positive gap lengths.)
* **$p \le t$**: in the exact covers ($H = t - p \ge 0$) and so in $E$; Lemma 1.2 holds for all $p$, $t$.
* **Costs $\ge 0$**: in Lemma 1.3 (deleting a landing never raises the cost; a crossing sweep's landing costs at least
  $c_{\min}$) and in Lemma 2.1 (a deleted piece of kind I frees $c(u') + c(v') \ge 2c_{\min} \ge c_{\min}$). With a
  city of cost $-1$ at 2 on $L = 4$ and $t = p = 1$, the route $0 \to 2 \to 0 \to 2 \to 4$ costs $-2 < E = -1$; with
  costs down to $-4$ the trimming raises the cost on most random families (`ablate`).
* **(AΔ), (T), (Φ)** are consequences of the line metric and are not used separately. **Positive durations** (every
  non-diagonal flight lasts at least 1) are used in Theorem B(a), through Proposition 4.2 of the relay paper, in
  Lemma 3.1(b) (no loop), and in Corollary 3.2 (the template's precedence graph has no cycle).
* **Proposition C** uses $p = 3$; nothing about it needs the costs.
* **Theorem 12.4** uses the line metric (a leg is the sequence of the gap crossings it flies over, each as long as
  its gap, and a flight joins any two adjacent points), $n \ge 1$ (two adjacent points are never both hubs),
  integer times (the gap network), and $p \le t$ (the case $T(0) < 0$, $T(L) \ge M$ of its proof); not the costs,
  which it does not control. The chains must be chosen: the passengers' own chains can fail Lemma 12.3 (Example
  12.5), and the greedy ones (Lemma 12.2(b)) never do.
* **Corollary 13.4** uses Theorem 12.4 on the instance reduced to the cities where the plan lands (which is again a
  line instance, $n \ge 1$ as no flight joins the hubs), $p \le t$, and that costs are natural numbers (a plan of
  cost 0 lands only at cities of cost 0). **Proposition 13.3** uses the line metric, the hub states (no flight joins
  the hubs) and that no landing follows a take-off at once (a leg is not empty).

## 9. Numerical checks

`doc/theory/checks/line_checks.py` re-checks every lemma and the two theorems on random cases, reproduces
Proposition C and the examples, and runs the ablations. It imports `flowplan.py` (its simulator, `_structure`,
`decompose`, and for HiGHS `min_cost`); its own CP-SAT models are $F$ and $F_E$ (flowplan's flow model, with the
exact-cover constraint as an option), $R_{te}$ and $CR$ (walks in the time-expanded network, with a static passenger
flow or with the coverage constraints), and the piece program of $E$, which the dynamic programme of §6 re-computes
on small instances. Every plan, of a model or a template, is simulated by `flowplan.simulate`. Commands from
`doc/theory/checks`:

| Run | Cases | Result |
|---|---|---|
| `python3 line_checks.py lemmas 20000 1` | 20,000 random routes on random line instances ($n \le 5$, $L \le 14$, costs 0–12; 42,961 pieces, 10,015 of kind I, 5,153 of kind F; 11,791 of the routes also with diagonal flights) and 20,000 random families of pieces with excess coverage ($p \le 5$, $t - p \le 4$) | Lemma 1.1 (crossings, duration, with diagonal flights the inequality), Lemma 1.3 (13,416 routes cost more than $g$ of their pieces, none less), Lemma 1.4 (the canonical walk flies the same pieces, costs exactly $g$, has the least number of crossing sweeps), Lemma 2.1 (73,145 deletions, 2,854 moves to the cheaper end; exact cover reached, no load and no plane's cost grows at any step; 16,695 families made strictly cheaper) |
| `python3 line_checks.py templates 10000 2` | 10,000 random line configurations ($p \le 6$, $1 \le t - p \le 5$; 8,882 with a central link), the same merged (6,781), 10,000 random visit configurations, without piece of kind I (9,639), the three again with random valid orders and a random matching, and 2,025 chunk configurations ($p \ge 2$; 1,890 with a central cut) | Theorem B: every template simulated by `flowplan.simulate`, with the walks' cost (the configuration's cost in canonical order) and makespan equal to the heaviest chain; without a late link it is $L + 2\max_k B_k$ (canonical: 8,733 random, 9,328 merged, 9,642 visit; random schedules: 5,842, 7,397, 6,924); with one it is at least that, and above it in canonical order on 87 random and 27 merged configurations and on no visit configuration, with random schedules on 484, 587 and 197; 1,732, 159 and 1,646 random schedules have a cyclic precedence graph, seen by the chain computation too, each with a late link; every chunk configuration has no late link for the matching of Corollary 3.3 and its template, simulated, ends at $L + 2\max_k B_k$; the 1,653 random configurations with one plane (and their merged and visit forms) have no late link in canonical order (Corollary 12.6) |
| `LINE_TL=300 python3 line_checks.py fronts 60 7 5 5 11 9 4` (needs `ortools`) | 60 random line instances ($p \le 5$, $n \le 5$, $L \le 11$, $t \le 9$, costs 0–12), every level from the work bound to the cheapest point; one instance ($p = 1$, $t = 4$, $L = 11$) left out, a solve not finished in 300 s | 142 levels (105 with a plan), 78 front points: $E = CR = R_{te} \le F$ at every level, $E$ equal to the dynamic programme on the 23 smallest instances, Lemma 1.2 on every plan of $F$; $F = E$ and $F = F_E$ at all 142 (105 of them finite); the certificate (template within $M$) at all 105 levels with $E$ finite, the level test alone at all 105 |
| `python3 line_checks.py harmful` (needs `ortools`) | Proposition C, Example 4.3 | every line configuration within the level enumerated (one, and six); every valid order of each fails the turn count of Lemma 3.1 at makespans $M$ and $M + 1$; for three random cost vectors each, $E(M) = R_{te}(M)$ finite, $F(M) = F(M + 1) = \infty$, least makespan $M + 2$ (CP-SAT) |
| `python3 line_checks.py highs` (needs `highspy`, its own process) | Proposition C, Example 4.3 | HiGHS: $F(28) = F(29) = \infty$, $F(30) = 11$; $F(18) = F(19) = \infty$, $F(20) = 19$ (costs $1, 2, \dots$); plans simulated |
| `python3 line_checks.py search 3 3 12 8 2` (needs `ortools`) | every instance with $p = 3$, three cities, $L \le 12$, $3 < t \le 8$: 2,475 | least makespan above $L + 2K^*$ on two: Proposition C and its mirror |
| `python3 line_checks.py search 2 3 10 7 2` (needs `ortools`) | every instance with $p = 2$, three cities, $L \le 10$, $2 < t \le 7$: 1,050 | none above $L + 2K^*$ |
| `python3 line_checks.py ablate 3000 1` | the hypotheses of §8 and Examples 7.1, 7.2 | the line metric: a plan below $E$; costs $\ge 0$: a plan below $E$, Lemma 2.1 itself fails (one plane, $H = 0$, two pieces $[0, 2]$ with $c(2) = -1$: $g = -3$ against $-1$), and a step of the trimming raises the cost on 2,121 of 3,000 families with negative costs; orders: on 51 random merged configurations the canonical order has a late link that another order of the same cost avoids (Example 7.1 is the one printed); Example 7.2: every valid order fails the turn count, the chunk configuration has no late link |
| `LINE_TL=300 python3 line_checks.py exact 240 7 5 5` (needs `ortools`) | Examples 12.5 and 12.8; 240 random line instances ($n \le 4$, $L \le 9$, $p \le 5$, $p \le t \le p + 3$, costs from $\{0, 1, 2, 3, 5, 8, 13\}$), one level $M$ between $L + 2K^*$ and $L + 2K^* + 6$, three plans there: the flight time maximised (random tie-breaks), a least-cost plan with the most flight time, and a plan of cost at most $F(M) + 13$ with the most flight time; 5 instances left out, a solve not finished in 300 s | Example 12.5: the chains of last crossings, $(0, 1, 6)$ and $(4, 9, 10)$, fail Lemma 12.3 on 9 fronts, among them $(4, 3, 6, 5)$, no plane flow flies them, and one greedy move gives the chains $(0, 1, 6)$, $(4, 5, 10)$, flown with exact cover; Example 12.8: plan of cost 1, its greedy chains flown at cost 2 at least, $F(11) = 0$; 705 plans simulated (187, 58 and 156 with excess cover); their chains checked (Lemma 12.2(a)), made greedy (874 moves) and checked for (G); Lemma 12.3 on every front of all 705 (exact minimum by a dynamic programme; the chains of last crossings fail it on 4 plans); Theorem 12.4: on all 705 plans a plane flow flies exactly the greedy chains, and the plan built from it, simulated by `flowplan.simulate`, has exact cover and makespan at most $M$ (the chains of last crossings are not flown on 4 plans); Conjecture 12.7: on all 77 least-cost plans with excess cover (58 of the second kind, 19 of the third kind whose cost is $F(M)$), a plan of the same cost flies exactly their greedy chains; on 1 of the 137 plans of cost above $F(M)$ with excess, flying them costs more, as in Example 12.8 ($L = 8$, cities 4, 6, 7 with costs 0, 1, 8, $t = 7$, $p = 5$, $M = 17$: 3 against 2, and $F(17) = 0$) |
| `LINE_TL=300 python3 line_checks.py landings 200 3 4 6` (needs `ortools`) | Examples 12.8 and 13.2; 200 random line instances ($n \le 4$, $L \le 8$, $p \le 4$, $p < t \le p + 3$), one level $M$ between $L + 2K^*$ and $L + 2K^* + 6$, two plans there: the flight time maximised (random tie-breaks), and few landings, weighted at random per city, with excess cover forced on a random gap (the best plan found within 20 units of CP-SAT's deterministic time); 11 plans not found in time; at the level of the 92 instances with $L \le 6$ and $p \le 3$, the adversarial search of §13.2 (at most 100 rounds, 60 units of deterministic time per solve) | Example 12.8: the plan lands at $(1, 1)$, $(2, 4)$, $(2, 8)$, $(2, 10)$; the plan of cost 0 of §13.2 has exact cover and lands within these events; no plan flies the greedy chains landing at city 1 at most once. Example 13.2: no plan with exact cover and makespan at most 17 lands only at the plan's (city, time) events; the plan of the text has exact cover and lands at every city at most as often. 293 plans with excess cover (152 and 141): on every one a plan with exact cover and makespan at most $M$ lands at every city at most as often (Conjecture 13.1), and the timed form held too; on 11 (0 and 11) no plan flies the greedy chains computed while landing at every city at most as often. Corollary 13.4: on all 293 the construction of Theorem 12.4 in the instance reduced to the plan's cities gives a plan with exact cover and makespan at most $M$, landing only at those cities, simulated by `flowplan.simulate`. The search ran to the end at 64 levels (737 exact plans found): every plan there is dominated city by city by one of them. It stopped early at 28 (7 after 100 rounds, 21 on a solve not finished) |

The random study, the searches and the two-plane and larger-$p$ front comparisons of §5 ran from scratch scripts
with the same models (not in the repository; `fronts` and `search` are their samples in the repository). The
two-plane timetables of §5 used an exact CP-SAT model of the plans that fly given multisets of flights (the `sf`
idea of the flow paper), also not in the repository.

Not checked separately: Lemma 1.2 on connected flow configurations (it is checked through $R_{te} = E$ in `fronts`);
Lemma 3.1(b) (the normal form is the aligned paper's, checked by `aligned_checks.py`); Corollary 3.2 is checked
through $F_E$ only where $F_E = F$. In `exact`, the plane flow of Theorem 12.4 is found by CP-SAT, not by the
circulation theorem, and the template that Corollary 3.2 makes of the plan built is not computed (Lemma 3.1(b) is
not implemented here); the third search of §5 and the 300 cost-optimal plans (60 with excess cover) of §12.5 ran
from scratch scripts with the same models. The scratch evidence of §13.1 and §13.2 (the local procedure, the 275
random plans) ran from scratch scripts with flowplan's model; only the `landings` row is in the repository.
Proposition 13.3 is not checked here (the landing network is not built; the fourth review checked it with its own,
§11), nor is the template of Corollary 13.4.

## 10. Lean plan

Nothing of this paper is formalised. What would carry over, and what is new:

* **Line networks.** A predicate `Network.IsLine N L a` (hub durations $a_i$ and $L - a_i$, central durations $|a_i -
  a_j|$ off the diagonal) next to `Network.ATri` (TriSegments.lean); (AΔ) follows by the triangle inequality of
  $|\cdot|$.
* **Lemma 1.2** is the work bound applied gap by gap, and the proof of `work_bound_div_of_routes` (WorkBound.lean)
  already contains it: for the gap $(e_{j-1}, e_j)$, $\varphi_i = [a_i \ge e_j]$ and $\Phi = 1$ satisfy
  `Network.IsPotential` on a line network (each inequality is $0 \le$ a duration, or $1 \le$ a duration between
  points on the two sides of the gap). `locPot_add_riseSum` gives every plane a rise of $1 +$ its fall, the fall
  counting the backward crossings of the gap, and `sum_paxLegs_le` with `sum_map_allLegs` gives $t \le \sum_k$ rises.
  So `Feasible.coverage : t ≤ p + ∑ k, fallSum (gapPot j) (P k)` is a short corollary, with no new machinery.
* **Lemma 1.1** sums the gap potentials: on a line network every leg's duration is $\sum_j \ell_j$ (its rise plus
  fall for gap $j$), the equality case of `Network.IsPotential.legRise_add_legFall_le`; with `add_durSum_le_endTime`
  (PlanBounds.lean) it gives $L + 2B_k \le$ the end time.
* **Lemmas 1.3, 1.4 and 2.1** are new combinatorics: the turns and sweeps of a list of positions (an inductive count
  of maxima, minima and crossing sweeps), the canonical order, and the trimming as an induction on $\sum_j \ell_j
  \cdot$ coverage over finite multisets of pieces (`Multiset (ℕ × ℕ)`). The cost $g$ is a closed formula. This is
  the bulk of Theorem A, perhaps 1,500 lines. $R_{te}$ is not in Lean (§10 of the flow paper), so the Lean statement
  would be `E ≤ F`: for every feasible plan, a line configuration with cost at most the plan's cost and loads at most
  $(M - L)/2$.
* **PriceBound.lean.** With the prices of §2, `Feasible.price_bound` gives the Lagrangian bound of $CR$; a
  certificate kind `line` could state a piece configuration and an exact dual, but $E$ itself has no polynomial dual
  (§6).
* **Theorem B** needs relay templates (Proposition 4.2 of the relay paper), which are not formalised. For the visit
  configurations (pieces of kinds P, S, F only, one cut point per layer) `Sched.exists_plan` and
  `Sched.tmplPlan_spec` (Template.lean) apply directly: a scheduled configuration with drop-offs, crossings and
  pick-ups; their template value is `Sched.tmpl`, and on a line `Sched.load` is $L + 2B_k$. Chunk configurations with
  a piece of kind I would need a template with one relay per plane, a modest extension of `tmplPlan`.
* **Lemma 3.1** reuses `LegSys.OK.exists_normal` (NormalForm.lean) for (b): its moves keep the legs and the times.
  (c) is a counting argument on the stops at one city.
* **Proposition C** in Lean: from a feasible plan of makespan at most 29, the coverage corollary for the four gaps and
  `Feasible.workBound`-style arithmetic give the loads and the exact cover; `LegSys.OK.exists_normal` (with the
  moves iterated from the plan, or by the extremal argument, as only the legs and times matter) gives the normal
  plan; the forced configuration is a finite case analysis on its pieces (decidable once the pieces of a route are
  defined); the orders and the turn count of Lemma 3.1(c) finish.
  Alternatively, a solver certificate (a dual of the time-expanded flow model at level 29) checked in Lean, as
  `price` certificates are, would prove $F(29) = \infty$ without the structure theory.

* **Theorem 12.4** needs a circulation theorem with lower bounds on a finite acyclic network (Hoffman's), or the
  max-flow min-cut theorem it follows from, which would have to be found in Mathlib or proved; Lemmas 12.2 and 12.3
  are finite counting arguments on a time-expanded network, of the same nature as `sum_paxLegs_le`. Corollary 13.4
  is then a short consequence (delete the cities the plan does not land at).

Order: the coverage corollary (small, and useful on its own as a sharper work bound for certificates on lines), then
Lemmas 1.1 and 1.3 and Theorem A, then Proposition C.

## 11. Review and open points

**Independent adversarial review.** A reviewer who had not taken part in the work checked every proof step by step
against the note, the aligned paper, the flow paper and the relay paper, re-ran the script's modes (every number of
the §9 table it re-ran reproduced), and attacked the statements with probes of its own: every route of tiny instances
enumerated (over 15,034 multisets of pieces the least route cost is exactly $g$, and $CR = E$ at 400 levels);
20,000 schedules with random valid orders and random matchings (every template feasible at the walks' cost, of
makespan $L + 2W$ by an independent longest path, $L + 2\max_k B_k$ without a late link; the 576 cyclic ones all
have a late link); 19,993 families trimmed with random choices at every step (89,303 steps, no violation, and no
plane's cost ever grew); Proposition C re-derived by its own enumeration; Conjecture D at every level of the eight
instances of the search with 22 cost vectors ($F = F_E$ everywhere, $F > E$ only at the two least levels); a two-plane
`fronts` run (96 instances, 191 levels, $F = E = F_E$ everywhere). It found no error that breaks a stated result. Its
findings, all taken into account:

1. *Lemma 3.1(c) applied to the wrong plan* (Proposition C, Example 4.3): (c) holds for the plan of Lemma 3.1(b),
   whose walks may differ from the given plan's. The proof now replaces the plan by that one first; the forcing
   arguments apply to it.
2. *Example 7.2*: the claim is now about the schedules of the configuration (a template of makespan 30 cannot wait);
   the stronger statement about plans flying these walks is justified (no exchange move applies without waiting).
3. *Overclaim*: "an exact characterization of the plans that reach the bound" became "of the plans with exact cover".
4. *Overclaim*: Conjecture D's evidence now states where $F_E$ was computed (1,931 levels and the review's runs).
5. *Conjecture D2* is proved for $p = 1$ (Theorem 3.1 of the flow paper with Theorem A) and is the line case of the
   flow paper's Conjecture 7.3; now said.
6. *The price bound*: "every price bound is at most $E$" needed the step through $R_{te}$ for arbitrary prices; added,
   and the formula rewritten.
7. *Corollary 3.2*: the template flies the plan's sweeps directly; the comparison of times is now argued (line
   metric, induction along the precedence graph).
8. *Notation*: $E_\sigma$ fixed a schedule in its name; now $E_{\rm tmpl}$.
9. *Lemma 3.1(b)*: deleting diagonal legs lowers the cost; "same cost" became "no larger cost".
10. *Lemma 1.4*: a sentence contradicted the count when the middle part begins with an F; corrected.
11. *Wording*: $n \ge 1$ in Definition 0.1; "every point" became "every gap"; "every flight of the walks lasts at least
    1" (diagonal flights may last 0); Lemma 2.1 terminates with any positive gap lengths, and it holds plane by plane
    (the reviewer's probe; the proof gives it), which is now its statement.
12. *Example 4.3* no longer leans on the enumeration: why $[6, 8]$ fits on no plane is said.
13. "Smallest instance found" became "fewest planes"; the two-plane timetables are described as flying the multisets
    of flights; the level-test example gives its costs; the open point on visit configurations cites Proposition 5.6
    of the flow paper.
14. *Script*: `templates` now also tests random valid orders with random matchings, and the cyclic case (Theorem B(a)
    for every schedule).
15. *Script*: the `fronts` summary counts the dynamic programme on finished instances and the finite levels apart.
16. *Script*: `ablate` says that a step of the trimming raises the cost, and adds a counterexample to Lemma 2.1 itself
    with a negative cost; the order ablation no longer says "need".
17. *Script*: `lemmas` now inserts diagonal flights (Lemma 1.1's inequality case, and their deletion); the docstrings
    cite Lemma 1.4 for the canonical walk; the README row cites Corollary 3.4.

**Second review.** A second reviewer checked the revised version, focusing on Lemma 3.1 and its uses, Corollaries
3.2 and 3.4, the status of Conjecture D2, the price bound and the per-plane form of Lemma 2.1, and found them correct.
It re-ran `templates 10000 2` and `lemmas 20000 1` (every number reproduced) and probed: on 20,000 random plans with
exact cover, not in normal form, 598 violate the turn count before the normalization of Lemma 3.1(b) and none after
it (87,605 swaps and 8,148 exchanges, the walks changing in 5,907 plans), and the template of Corollary 3.2 is never
cyclic, later or dearer than its plan; every configuration at the balancing level of the eight instances of §4 has a
relay; an independent dynamic programme gives $E(28) = 95$ for Example 4.4, where the cheapest configuration without
relay at that level costs 114. Its findings, all taken into account:

1. Example 7.2 cited "the second move" of the aligned paper's Lemma 1.4 in the notation of the note's summary of it;
   now in the aligned paper's notation (the exchange never applies without waiting, the shortcut never on a line), and
   Lemma 3.1(b) now says that the moves are iterated from the given plan, each removing a hand-off.
2. The turn count holds after the normalization of Lemma 3.1(b), not for every plan with exact cover (598 random
   counterexamples before it); the summary row, §5 and the script's docstring now say so.
3. "Every computed front is the front of the templates" claimed $F = F_E$ where $F_E$ was not computed; restricted.
4. Theorem B's template needs an acyclic precedence graph (introduction); Corollary 3.2's template may wait; a chunk
   configuration is a certificate only when its cost is $E(M)$; reworded.
5. §7 still said "the smallest instance found"; now "the fewest planes".
6. *Script*: `templates` drew $t = p$ in a sixth of the cases and counted configurations without link; now $t - p \ge
   1$, chunks with $p \ge 2$, and the counts of configurations with a central link are reported.
7. *Script*: random orders are drawn by a randomised search (the rejection sampler skipped 12% of the schedules),
   random orders and matchings are tested on merged and visit configurations too, and chunk configurations are checked
   with the cut matching of Corollary 3.3.
8. *Script*: the docstrings of `template` and `heaviest_chain` mention the matching parameter.
9. The Lean plan of Proposition C now includes the normalization; §8 lists Corollary 3.2 among the uses of positive
   durations; Theorem B's chains of hand-overs are distinguished from the passengers' chains of the aligned paper.

**Third review.** A reviewer who had not taken part checked §12 and every statement updated with it, re-ran `exact`
(8 instances) and `templates` (2,000 and 10,000 cases; the 1,653 configurations with one plane reproduced), and probed
with an implementation of its own (gap network, greedy chains with random move orders, an exact dynamic programme for
the least number of chains waiting across a front, its own max-flow circulation and plan checker). On 5,000 random
plans built without a solver (892 with diagonal legs, 1,478 with a passenger carried backwards, 217 with a passenger
taken out of $C_G$, $t = p$ and $n = 1$ included), Lemma 12.3 held on every front (7,236,660 fronts enumerated on
1,582 small cases) and the construction of Theorem 12.4 gave a plan with exact cover every time; on 15,000 chain
systems that are not necessarily greedy (the passengers' own chains and random perturbations of them and of greedy
chains), the front criterion and a max-flow agreed (186 infeasible); the ordering behind Corollary 12.6 held on
29,473 multisets of pieces; $F = F_E$ at 7,924 levels of 2,652 instances with one dear city (each from its least
makespan until $F = 0$ or 8 levels, so up to 2,652 of these levels are trivial, $F = F_E = 0$).
It found the proofs of Lemmas 12.2 and 12.3, Theorem 12.4, Corollary 12.6 and Example 12.5 correct, and:

1. *Conjecture 12.7 (then numbered 12.6; it and the corollary on one plane were swapped so that the numbers follow
   the text) was false as first stated, for every plan*: Example 12.8, and a second instance with $p = 3$ ($L =
   4$, cities 1 and 2 with costs 3 and 2, $t = 4$, $M = 10$: a plan of cost 15 whose greedy crossings cost 16 to
   fly). It is now stated for plans of least cost, which still implies Conjecture D and held on the 1,238 least-cost
   plans with excess cover of the review (369 instances); Example 12.8 is added and the introduction, §0, the table
   and the open points follow.
2. *Overclaim*: "the missing step is a timed trimming at a dear city". §12.5 now speaks of an observed obstruction,
   says that its relaxation drops the landing of a sweep between the hubs, and reports chains greedy at some gaps and
   lazy at the others that fail even the cost-free cut condition ($L = 6$, cities 2, 3, 4 with costs 0, 10, 1, $t =
   3$, $p = 1$, $M = 39$, the front $(9, 7, 6, 13, 11)$).
3. "A city dearer than both its neighbours" missed plateaus: now "dearer than its left neighbour and at least as dear
   as its right one" (the leftmost city of maximal cost).
4. *Evidence*: $F = F_E$ at 4,785 levels is evidence for Conjecture D, not for 12.7, and "450 plans, cost-optimal and
   not" was contradicted; the evidence paragraph is rewritten.
5. *Script*: the check of Conjecture 12.7 counted plans without excess cover (vacuous), ran only on cost-optimal plans
   and printed "every check holds" whatever it found; it now counts plans with excess, stops on a failure, and also
   runs plans of cost at most $F(M) + 13$, those of cost $F(M)$ counting as least-cost plans and the failures among
   the others being counted (Example 12.8 is checked).
6. *Script*: Lemma 12.3 was tested on 30 random fronts per plan, which never caught the chains of last crossings
   failing; it is now tested on every front, by a dynamic programme.
7. *Script*: `exact` never drew $t = p$ (it does now), and Example 12.5's chains, front and greedy chains were printed,
   not asserted (they are now).
8. The table row of Lemma 12.3 now states $T(0) \ge 0$ and $T(L) < M$ (for $T \equiv M$ no chain waits).
9. §8 said that the choice of greedy chains is necessary; Example 12.5 shows only that the passengers' own chains can
   fail (most chain systems that are not greedy pass), now said so.
10. The proof of Lemma 12.2(a) now mentions the waiting at $C_I$ before the first leg; the outline of §12.5 raises the
    potential of every node of the tail point on both headings; §5 says that its search was capped at 12 levels above
    the bound.

*Second round.* The same reviewer checked the fixes (and the dynamic programme `min_cut_value` against its own on
9,000 chain systems and against all fronts on 1,983) and found: Example 12.8 had been cited for the conflict of the
greedy and lazy steps, which it does not show (its greedy moves are on a gap whose right end is dearer, where the
outline prescribes the lazy step, and its passengers' own chains are flown at cost 0), now cited for what it shows;
its proof did not say why the second turn is at 1 (now: no forward crossing of $(0, 1)$ remains); the "4 of 405
near-optimal plans" were one plan counted under two cost vectors and two greedy orders (corrected); the record above
called "not greedy" chain systems that are not necessarily greedy, and its 7,924 levels include trivial ones (both
corrected); §9 and §12.5 disagreed on the scratch plans (now 300 cost-optimal plans, 60 with excess); strict wording
("dearer than its neighbours", "fails for others") remained in places (now the weak form, and "can fail"); `exact`
counted plans of the third kind whose cost is $F(M)$ among the plans that are not of least cost (now tested as
least-cost plans; the replay confirmed 77 and 137, and that the single failure, of cost 2 at a level where $F = 0$, is
not of least cost); the README still said "random fronts"; and Conjecture 12.7 left the choice of the greedy chain
system implicit (now "some greedy chain system", the form that the evidence tests).

**Fourth review.** A reviewer who had not taken part checked §13 and every statement updated with it. It re-ran
`landings` and `exact`; the output of `exact` was identical to the third revision's on the same seeds. It also probed
with an implementation of its own: a CP-SAT plan model and simulator, a landing network, the construction of
Corollary 13.4 with random greedy orders and its own max-flow, and an enumeration of one-plane walks. Its findings,
all addressed:

1. *Conjecture 13.1 as first stated, with landing times, was false.*
   * Example 13.2 is a one-plane counterexample. Among the one-plane walks without waiting (about 1.17 million with
     excess cover, enumerated without a solver), counterexamples start at $L = 4$ with $t = 3$, and at $L = 5$ with
     $t = 2$. There are none for $L \le 3$, nor for $L = 4$ with $t = 2$.
   * With three planes: $L = 4$, cities 1 and 2, $t = 4$, $p = 3$, $M = 10$.
     * Plane A waits, then flies $0 \to 1$ (3 to 4), $1 \to 2$ (5), $2 \to 4$ (5 to 7).
     * Plane B flies $0 \to 2$ (0 to 2), $2 \to 0$ (4), $0 \to 1$ (5), $1 \to 4$ (6 to 9).
     * Plane C flies $0 \to 2$ (0 to 2), $2 \to 4$ (4), $4 \to 1$ (7), $1 \to 4$ (10).
   * Hand proof: every plane flies backwards at most 3.
     * A piece $[2, 4]$ would turn at city 2 at a time from 6 to 8, where the plan does not land.
     * So one plane flies the piece $[1, 4]$ without waiting, turning at $(1, 7)$.
     * The piece $[0, 1]$ left for $(0, 1)$ is flown by another plane. It turns at city 1 at time 4 or 5, as $(1, 7)$ is
       taken. Its last sweep then lands at city 1 at time 6 or 7, or at city 2 at time 7 or 8. The only such event
       is $(1, 7)$.
   * With two planes (solvers only): $L = 4$, cities 1 and 2, $t = 4$, $p = 2$, $M = 14$.
     * Plane 1: $0 \to 1$ (1 to 2), $1 \to 0$ (3), $0 \to 1$ (3 to 4), $1 \to 2$ (5), $2 \to 4$ (5 to 7),
       $4 \to 1$ (8 to 11), $1 \to 4$ (14).
     * Plane 2: $0 \to 2$ (0 to 2), $2 \to 0$ (4), $0 \to 1$ (5), $1 \to 4$ (5 to 8), $4 \to 1$ (11),
       $1 \to 4$ (14).
   * The city-wise form held on each, and $F = F_E$ there for seven cost vectors.
   * Conjecture 13.1 is now the city-wise form, which still implies Conjecture D; the timed form is refuted by
     Example 13.2.
2. *The evidence was weak.* Its generators are not adversarial in time, and they missed these counterexamples.
   `landings` now also runs an adversarial search. The reviewer's own adversarial search held the city-wise form at
   431 (instance, level) pairs ($L \le 5$, $n \le 3$, $p \le 3$, $t = p + 1$ or $p + 2$), with 9 inconclusive.
3. *§13.1 had three problems.*
   * It cited Theorem 12.4 for exact plans of cost 0, but that plan may land at a dear city that it flies over; it now
     cites Corollary 13.4.
   * It claimed that an exchange proof must be global; it now says that this procedure stalls and that no local one
     is known.
   * It described the procedure too loosely; it is now spelled out.
4. *§13.4 and Corollary 13.4 were imprecise.*
   * §13.4 said that Theorem 12.4 keeps the set of cities; it does so on the reduced instance.
   * Corollary 13.4 omitted $p \le t$.
   * Its template is one of the reduced instance: a template of the given instance may land its hub-to-hub sweeps at
     a cheaper city outside $W$.
5. *Proposition 13.3 had two gaps.*
   * It allowed a take-off followed at once by a landing; this is now excluded.
   * It cited chain systems ($C \le Y$) where it needs the forward crossings to be exactly those of the chains.
6. *"No plan flies its greedy chains" was too broad.* It tested only the chains that `greedify` computes, and now
   says so.
7. *The paragraph on Conjecture D2* described the open case in undefined terms. It now repeats the statement of §0.
8. *`landings` had four problems.*
   * Instances were left out when the few-landings solve hit its wall-clock limit, which also made the counts depend
     on the machine. It now uses a deterministic limit, and keeps the flight-time plan.
   * The README listed Proposition 13.3 as checked. It is not, and neither is the template of Corollary 13.4; §9
     says so.
   * A counterexample was printed and the run went on. It now stops the run.
   * The plan of cost 0 of Example 12.8 was found but not checked. It is now checked.

The reviewer checked by hand:

* the proofs of Proposition 13.3 (the hand-over: conservation at the air nodes gives, at every point and time, at
  least as many forward crossings landed as taken off) and of Corollary 13.4;
* every claim about Example 12.8, including that every greedy chain system there has the same crossings.

It also checked numerically:

* on 308 plans (247 with excess cover), its own construction of Corollary 13.4 gave plans with exact cover, makespan
  at most $M$, landing only in $W$;
* on 77 random flows of its landing network, the first-in-first-out hand-over gave plans with exact cover.

**Open points.**

* **Conjecture D (exact cover) with costs**: every plan is weakly dominated by a plan whose planes cover every gap
  backwards exactly $t - p$ times; with Corollary 3.2 it makes the front the Pareto set of the line templates.
  Proved for the makespan (Theorem 12.4), hence for zero costs, and for one plane (Corollary 12.6). With costs it
  follows from Conjecture 12.7 (the greedy chains of a least-cost plan can be flown at its cost; not for other plans,
  Example 12.8). The dual form of Lemma 12.3 has a cost version at every gap, but greedy and lazy steps conflict at a
  city dearer than its left neighbour and at least as dear as its right one, and Example 12.8 shows that a proof must
  use the optimality of the plan (§12.5). Evidence: $F = F_E$ at every level computed (1,931 levels, Example 4.4, the
  4,785 levels of the third search of §5 and the 7,924 levels, some trivial, of the third review, targeted at a dear
  city), and Conjecture 12.7 on every least-cost plan tried. Fourth revision (§13): proved at every level where some
  plan costs 0 (Corollary 13.4); it also follows from the cost-free Conjecture 13.1 (city-wise domination), which
  holds on every plan tried and at every level searched to the end, while its timed form is false (Example 13.2). A
  local procedure stalls (§13.1), and the cut argument of §12 does not extend as it stands: counting the landings
  couples the planes and the passengers on the ground, a city's cap is a sum over the times, and the greedy chains
  do not respect it (Example 12.8, §13.3).
* **Conjecture D2 (two planes)**: $F = E$ for $p \le 2$. Proved for $p = 1$ (Corollary 12.6) and without relays
  (Corollary 3.4); open for $p = 2$ with relays. Theorem 12.4 makes the least makespan that of a template, but not
  that of a template without a late link: whether two planes reach the balancing bound $L + 2K^*$ is still open.
  The fourth revision did not change this (§13.4). Evidence: §5.
* **Visit configurations on lines**: whether every line configuration without relays has template value $L +
  2\max_k B_k$ for every $p$ (no harmful waiting without relays), as the 10,000 random cases of `templates` and the
  absence of relay-free examples suggest. It holds for $p \le 2$ (Corollary 3.4), and when every plane has at most
  one pick-up, or every plane at most one drop-off (Proposition 5.6 of the flow paper, under $(\Phi)$, which lines
  satisfy with $\Phi = L$); Example 5.20 of the note, where it fails, is not a line instance.
* **Complexity of $F$ on lines**: computing $E$ is strongly NP-hard (§6); whether computing the least makespan of a
  line instance is NP-hard is open (it is at least $L + 2K^*$, with equality when a certificate exists, and it is the
  least $\tau(\sigma)$ of a schedule of a line configuration by Theorem 12.4).
* **Repeated positions** (§8) and cities outside $[0, L]$ are not covered.
* **Machine-checked**: nothing; §10 is the plan. **Ledger**: no entry is changed by this paper. Candidates: Theorem A
  (the coverage bound, whose Lemma 1.2 is a short corollary of WorkBound.lean); Proposition C as the refutation of
  "no harmful waiting on lines".

## 12. Exact cover at every makespan

This section, added in the third revision, proves the part of Conjecture D that concerns the makespan: a
feasible plan of makespan $M$ can be replaced by one with exact cover and makespan at most $M$ (Theorem 12.4).
The new plan's cost is not controlled; §12.5 states what remains for the costs (Conjecture 12.7). The proof
forgets the landings: it works with the crossings of single gaps, as a flow over time on the line, and replaces
the passengers by *chains* that only move forwards.

### 12.1 The gap network

**Definition 12.1 (gap network, plane flows, chains).** Fix a line instance and $M \in \mathbb N$. The *gap
network* $N_M$ has the nodes $(x, \tau)$, $x \in Q$, $\tau \in \{0, \dots, M\}$, and the arcs

* *waiting arcs* $(x, \tau) \to (x, \tau + 1)$;
* *forward crossings* $(e_{j-1}, s) \to (e_j, s + \ell_j)$ and *backward crossings* $(e_j, s) \to (e_{j-1}, s +
  \ell_j)$, for every gap $j$ and every $s$ with $s + \ell_j \le M$.

Every arc goes forward in time, so $N_M$ has no cycle. A *plane flow* is an integral flow $Y$ of $p$ units from
$(0, 0)$ to $(L, M)$ in $N_M$; $Y(a)$ is its value on the arc $a$. A *chain* is a path in $N_M$ from $(0, 0)$ to
$(L, M)$ made of waiting arcs and forward crossings; it crosses every gap $j$ forwards once, leaving $e_{j-1}$ at a
time $s_j$, with $s_{j+1} \ge s_j + \ell_j$. A *chain system* for $Y$ is a family of $t$ chains with $C(a) \le
Y(a)$ on every forward crossing $a$, $C(a)$ the number of chains through $a$. A forward crossing has a *free
seat* if $C(a) < Y(a)$. A chain *waits at $x$ across $\tau$* if it uses the waiting arc $(x, \tau) \to (x, \tau +
1)$; $W_x(\tau)$ is the number of chains that do ($W_x(\tau) = 0$ if $\tau \notin \{0, \dots, M - 1\}$).

**Lemma 12.2 (the plane flow and the greedy chains of a plan).** Let a feasible plan have makespan at most $M$.

* (a) Its routes give a plane flow $Y$, and its passengers a chain system for $Y$: the chain of a passenger crosses
  every gap at the passenger's last forward crossing of it.
* (b) $Y$ has a chain system with the property
  **(G)** *if a forward crossing leaving $(x, s)$ has a free seat, then $W_x(s) = 0$*
  (*greedy chains*: no chain waits at a point that a plane leaves forwards with a free seat).

*Proof.* (a) A leg from position $y$ to position $y' \ne y$ leaving at $\sigma$ flies over the gaps between $y$ and
$y'$, each in its length (line metric): it is the sequence of the crossings of these gaps, the one that starts at
the point $z$ leaving $z$ at $\sigma + |z - y|$. A diagonal leg, the time before the first leg (at $C_I$, from 0),
between two legs and after the last leg (at $C_G$, until $M$) are waiting. So every route is a path from $(0, 0)$ to
$(L, M)$, and $Y(a)$ counts the legs that fly the crossing $a$. A passenger's legs form a route (item 3 of
Definition 1.2), so its position $\xi(\tau)$ is a continuous function of time. Let $[s_j, s_j + \ell_j]$ be its last
forward crossing of gap $j$; after it, $\xi \ge e_j$. The last crossings of gaps $j$ and $j + 1$ do not overlap in
time (the passenger would be at two places), and that of gap $j$ does not come after that of gap $j + 1$ (after the
latter $\xi \ge e_{j+1}$, beyond gap $j$), so $s_{j+1} \ge s_j + \ell_j$. The passenger's chain waits at 0 until
$s_1$, crosses gap 1, waits at $e_1$ until $s_2$, and so on, and waits at $L$ from $s_m + \ell_m \le M$ until $M$. A
leg carries at most one passenger, so distinct chains use distinct legs: $C(a) \le Y(a)$.

(b) Start from (a). While a forward crossing $a$ leaving $(x, s)$ has a free seat and a chain $\kappa$ waits at
$x$ across $s$, let $\kappa$ take $a$: it leaves $x$ at $s$ instead of its later time $s'$, reaches the next point
$x'$ at $s + \ell$ instead of $s' + \ell$, waits there until its old departure from $x'$ (no earlier than $s' +
\ell$), and is unchanged elsewhere. It is a chain; $a$ gains a chain and the crossing that $\kappa$ left loses one,
so $C \le Y$ still holds. The sum over the chains of their crossing times drops by $s' - s \ge 1$, so the process
ends, with (G). $\square$

The chains of (a) need not satisfy (G), and then the next lemma can fail for them (Example 12.5).

### 12.2 The cut condition

A map $T: Q \to \{-1, 0, \dots, M\}$ is a *front* if $T(e_j) \ge T(e_{j-1}) - \ell_j$ for every gap $j$ (it falls
at most as fast as a plane flies backwards); $U_T = \{(x, \tau) : \tau \le T(x)\}$ is the region under it, and
$W(T) = \sum_{x \in Q} W_x(T(x))$ counts the chains that wait across it.

**Lemma 12.3 (the cut condition).** Let a plane flow $Y$ have greedy chains, and let $T$ be a front with $T(0) \ge
0$ and $T(L) < M$. Then $W(T) \ge t - p$: at least $t - p$ chains wait across every such front.

*Proof.* An arc enters $U_T$ only if it is a forward crossing: a waiting arc cannot ($U_T$ contains, with a node,
every earlier node of its point), and a backward crossing from $(e_j, s)$, $s > T(e_j)$, to $(e_{j-1}, s + \ell_j)$
would need $s + \ell_j \le T(e_{j-1}) \le T(e_j) + \ell_j < s + \ell_j$. Every plane and every chain starts in
$U_T$ (at $(0, 0)$, $T(0) \ge 0$) and ends outside (at $(L, M)$, $T(L) < M$), so it leaves $U_T$ once more than it
enters it. A chain leaves by a forward crossing or by the waiting arc from $(x, T(x))$; summing over the chains,
$$\mathrm{net}_C(T) + W(T) = t, \qquad \mathrm{net}_C(T) = \sum_{a \text{ leaves } U_T} C(a) - \sum_{a \text{ enters
} U_T} C(a)$$
(sums over forward crossings). Summing over the $p$ paths of $Y$, which leave also by backward crossings and
waiting arcs, $\mathrm{net}_Y(T) \le p$, with $\mathrm{net}_Y$ defined like $\mathrm{net}_C$ with $Y$.

*Case 1: no forward crossing with a free seat enters $U_T$.* Then $C = Y$ on the crossings that enter and $C \le
Y$ on those that leave, so $\mathrm{net}_C(T) \le \mathrm{net}_Y(T) \le p$ and $W(T) \ge t - p$.

*Case 2: a forward crossing $a$ from $(e_{j-1}, s)$ to $(e_j, s + \ell_j)$ has a free seat and enters $U_T$:* $s >
T(e_{j-1})$ and $s + \ell_j \le T(e_j)$. Raise $T(e_{j-1})$ to $s$. It is still a front ($T(e_j) \ge s + \ell_j
\ge s - \ell_j$, and raising $T$ at $e_{j-1}$ only helps the condition of the gap on its left), $T(0) \ge 0$ and
$T(L)$ are kept ($e_{j-1} \ne L$), and $W$ changes only at $e_{j-1}$, from $W_{e_{j-1}}(T(e_{j-1})) \ge 0$ to
$W_{e_{j-1}}(s) = 0$ by (G). So $W$ does not grow. $\sum_x T(x)$ grows and is bounded, so after finitely many
raisings Case 1 applies, to a front whose $W$ is at most $W(T)$. $\square$

The raising is the only use of (G), and the timed counterpart of the static trimming (Lemma 2.1): a plane that
crosses a gap forwards with a free seat leaves a point where nobody waits, so the front can be pushed past that
crossing at no cost. Without (G) the front of Example 12.5 is a counterexample.

### 12.3 The theorem

**Theorem 12.4 (exact cover at every makespan).** Let a line instance with $p \le t$ have a feasible plan of
makespan at most $M$. Then it has a feasible plan of makespan at most $M$ whose planes fly over every gap backwards
exactly $t - p$ times, and whose forward crossings are those of greedy chains of the given plan. Hence:

* $F(M) < \infty \Rightarrow F_E(M) < \infty \Rightarrow E_{\rm tmpl}(M) < \infty$ (Corollary 3.2): the least makespan
  of a line instance is the least $\tau(\sigma)$ over the schedules $\sigma$ of line configurations, and it is the
  same for $F$, $F_E$ and $E_{\rm tmpl}$, whatever the costs;
* Conjecture D holds when every cost is 0 (then $F = F_E = E_{\rm tmpl}$).

*Proof.* Take the plane flow $Y$ of the plan and greedy chains (Lemma 12.2). In $N_M$ put the bounds: exactly $C(a)$
on every forward crossing $a$; $[0, \infty)$ on backward crossings and waiting arcs; and add an arc $(L, M) \to (0,
0)$ with exactly $p$. By Hoffman's circulation theorem (A. J. Hoffman, 1960; with integral bounds the circulation
can be taken integral), a circulation within these bounds exists iff, for every set $S$ of nodes, the lower bounds
of the arcs entering $S$ add up to at most the upper bounds of the arcs leaving $S$. This holds if a waiting arc or
a backward crossing leaves $S$. Otherwise the complement $U$ of $S$ contains, with $(x, \tau)$, every $(x, \tau')$
with $\tau' \le \tau$, and with $(e_{j-1}, \tau)$, $\tau \ge \ell_j$, the node $(e_j, \tau - \ell_j)$: $U = U_T$ for
a front $T$. The condition then reads
$$\mathrm{net}_C(T) \le p\,[T(0) \ge 0,\ T(L) < M] - p\,[T(0) < 0,\ T(L) \ge M].$$
The count of the proof of Lemma 12.3, for any front, gives $\mathrm{net}_C(T) + W(T) = t\,([T(0) \ge 0] - [T(L)
\ge M])$. So the condition holds when $T(0) < 0$ or $T(L) \ge M$ ($\mathrm{net}_C(T) \le 0$, or $\le -t \le -p$),
and in the remaining case it is Lemma 12.3.

Remove the return arc from the circulation: a flow $Y'$ of $p$ units from $(0, 0)$ to $(L, M)$, equal to $C$ on
every forward crossing. Split it into $p$ paths. Each path is a route whose legs are its crossings, each a flight
between two adjacent points of $Q$ (they are not both hubs, as $n \ge 1$, and the flight lasts the gap's length);
it leaves $C_I$ at time 0 or later and its last leg arrives in $C_G$, by $M$. On every forward crossing $a$ give
the $C(a)$ chains through $a$ to the $C(a)$ legs that fly it. A chain's legs leave every point no earlier than
the chain arrived there, so they form a route from $C_I$ at time 0 to $C_G$ for its passenger, and every leg
carries at most one passenger: the plan is feasible, of makespan at most $M$. Every chain crosses every gap
forwards once and every forward crossing carries a chain, so every gap is crossed forwards $t$ times by the planes,
hence backwards $t - p$ times (a route crosses a gap forwards once more than backwards). Corollary 3.2 gives a
schedule with $\tau(\sigma) \le M$. With zero costs every plan costs 0. $\square$

The plan built lands at every point it passes; Corollary 3.2 removes those landings, but the cost of its template
is that of its own walks, which the proof does not compare with the given plan's (§12.5).

**Example 12.5 (chains that are not greedy).** $L = 3$, cities at 1 and 2, $p = 1$, $t = 2$, $M = 11$. The plane
carries $\pi$ from 0 to 2 (times 0 to 2), flies back to 0 (4), carries $\rho$ to 1 (5), flies to 2 empty (6),
carries $\pi$ to 3 (7), flies back to 1 (9) and carries $\rho$ to 3 (11): it covers the gap $(1, 2)$ twice and the
others once ($t - p = 1$). The chains of Lemma 12.2(a) leave the points 0, 1, 2 at the times 0, 1, 6 ($\pi$) and 4,
9, 10 ($\rho$), and no plane flow flies exactly these crossings: the plane flies all of them in the order of their
times, so after the crossing of $(0, 1)$ at 4 it is at 1 at time 5, and its next forward crossing leaves 2 at 6,
which it cannot reach without crossing $(1, 2)$ forwards in between. Lemma 12.3 fails for them on the front $T = (4,
3, 6, 5)$ (at the points 0, 1, 2, 3), across which no chain waits: the plane leaves $U_T$ carrying $\rho$ (over $(0,
1)$ at 4), comes back into it on its empty crossing of $(1, 2)$ at 5, and leaves it again carrying $\pi$ (over $(2,
3)$ at 6). The greedy move puts $\rho$ on that empty crossing; the greedy chains (0, 1, 6) and (4, 5, 10) are flown
by the plane $0 \to 2$ ($\pi$), back to 0, $0 \to 2$ ($\rho$), $2 \to 3$ ($\pi$, 6 to 7), back to 2 (8), wait, $2
\to 3$ ($\rho$, 10 to 11), which covers every gap once.

### 12.4 One plane

**Corollary 12.6 (one plane).** For $p = 1$, $F = F_E = E_{\rm tmpl} = E$: Conjectures D and D2 hold.

*Proof.* In the canonical order of one plane's pieces (Lemma 1.4) every piece with top $x$ comes before every piece
with bottom $x$, for every central $x$: pieces of kind P come first and pieces of kind S last, and among the pieces
of kind I, sorted by bottom, $[u, x]$ has bottom $u < x$. Levels grow along the walk, so the level-sorted matching
has no late link, and by Theorem B(b) the canonical template of a configuration attaining $E(M)$ has makespan $L +
2B_1 \le M$ and cost $E(M)$. With Theorem A and Corollary 3.2, $E \le F \le F_E = E_{\rm tmpl} \le E$. $\square$

(The flow paper's Theorem 3.1 already gave $F = R_{te}$ for $p = 1$; this is the direct argument on a line.)

### 12.5 What remains for the costs

Theorem 12.4 is Conjecture D without the cost. Conjecture D is equivalent to $F(M) = F_E(M)$ at every level $M$ (a
plan of cost $C$ and makespan $M$ is then dominated by a plan of $F_E(M) \le C$), and the following strengthening
of Theorem 12.4 would give it:

**Conjecture 12.7 (greedy chains of a least-cost plan at no larger cost).** Let a feasible plan of a line instance
have makespan at most $M$ and the least cost $F(M)$ of that level. Then some feasible plan of cost $F(M)$ and
makespan at most $M$ has as forward crossings exactly those of some greedy chain system of it (Lemma 12.2(b)); in
particular
$F_E(M) = F(M)$.

The hypothesis that the plan has the least cost cannot be dropped:

**Example 12.8 (greedy chains dearer than their plan).** $L = 3$, cities at 1 and 2 with $c_1 = 1$, $c_2 = 0$, $p =
1$, $t = 2$, $M = 11$. The plane flies $0 \to 1 \to 0$ (times 0 to 2, landing at 1), carries $\pi$ from 0 to 2 (4),
flies back to 0 (6), carries $\rho$ from 0 to 3 (9, landing at 2), flies back to 2 (10) and carries $\pi$ to 3 (11):
cost 1, cover $(2, 1, 1)$. The greedy chains put $\pi$ on the empty crossing of $(0, 1)$ at 0 and then $\rho$ on the
crossing of $(0, 1)$ at 2; they leave the points 0, 1, 2 at the times 0, 3, 10 ($\pi$) and 2, 7, 8 ($\rho$), and
every greedy chain system of this plane flow has these crossings (those of $(1, 2)$ and $(2, 3)$ are forced by $C
\le Y$, and a chain on $(0, 1)$ at 6 would wait at 0 while an earlier crossing has a free seat). A plan with exactly
these forward crossings has one plane, which flies them in the order of their times: after $(0, 1)$ at 0 it must fly
back to 0 for $(0, 1)$ at 2, a turn at 1; after that no forward crossing of $(0, 1)$ remains, so the plane never
crosses $(0, 1)$ backwards again, and after $(1, 2)$ at 3 it must come back to 1 for $(1, 2)$ at 7, a second turn
at 1. So it costs at least 2 ($F(11) = 0$: the plane can land at city 2 only). The plan is not of least cost, and the
turn cost of every plane flow flying its greedy chains (2) exceeds that of the plan (1), so the relaxed statement
below also fails for it. Here the greedy moves are made on the gap $(0, 1)$, whose right end is the dearer: the
outline below prescribes the lazy step there, and its chains (here the passengers' own: no lazy or greedy move
applies) are flown at cost 0.

*Evidence for Conjecture 12.7.* On every least-cost plan with excess cover of `line_checks.py exact` (77 plans, §9,
chosen with as much excess as the least cost allows), some plan of the same cost flies exactly its greedy chains; so
did the 60 such plans of a scratch study and the 1,238 of the third review (369 instances, §11). Plans that are not
of least cost fail it now and then (Example 12.8; 1 of the 137 plans with excess cover of cost between $F(M) + 1$
and $F(M) + 13$ in `exact`, and one of about 123 near-optimal plans with excess in the third review, the second
instance of its first finding). Evidence for Conjecture D itself
is in §5 and §11.

*Where the proof stops* (an outline of an attempt, not a proof). Relax the cost of a plan to that of its turns (a
turn at $x$ costs $c(x)$; landings that are not turns are free, among them the landing, at least $c_{\min}$, of a
sweep between the hubs, which a template pays and which a proof would have to recover). The least relaxed cost of
flying given forward crossings is then a minimum-cost flow on the gap network with a heading (forwards or
backwards) on every plane and the forward crossings fixed. By LP duality, the relaxed cost of flying the greedy
chains would be at most the relaxed cost of the plan if every dual potential could be modified, without lowering
the dual objective, so that no crossing with a free seat has a higher potential at its head than at its tail; the
indicator of the region under a front is such a potential in the zero-cost case, and Lemma 12.3 does exactly this
for it. The raising step has a cost version: raising, at the tail point, the potential of every node up to the
crossing's time to that of the head (on the backward heading, to that value minus the tail's cost) keeps the
potential dual-feasible when the tail costs at least as much as the head, and does not lower the objective, by (G)
and a telescoping sum. Its mirror, lowering the potential at the head point from the crossing's arrival on, needs the
head to cost at least as much and chains that are *lazy* there (no chain waits at the head just before a crossing
with a free seat arrives). The chains can be chosen with (G) at the crossings of the gaps whose left end is at least
as dear as the right end and lazy at the crossings of the other gaps (each greedy or lazy move lowers the chains'
waiting time weighted by the cost of the point, or keeps it and lowers the sum of the crossing times), so every
crossing with a free seat can be treated by one of the two steps. But the two steps can undo each other at a city
dearer than its left neighbour and at least as dear as its right one, where arriving crossings call for the lazy
step and departing ones for the greedy one; every nonzero cost vector has such a city (the leftmost city of maximal
cost), since the hubs cost 0. The conflict is real: the third review found chains greedy at some gaps and lazy at the
others, as above, that no plane flow flies at all, around such a city (§11, its second finding). Example 12.8 shows
something else, that the greedy step fails when the head of the crossing is dearer, as the condition of the raising
step predicts, and that a proof of Conjecture 12.7 has to use the optimality of the plan, not only its feasibility.
The observed obstruction is a timed version of Case 2 of Lemma 2.1 (move a turn to the cheaper end of a doubly
covered gap without delaying a hand-over) at a city dearer than its left neighbour and at least as dear as its right
one.

## 13. The costs: what an attack on Conjecture 12.7 found

This section was added in the fourth revision. It records an attempt to prove Conjecture 12.7, and with it
Conjecture D with costs, which did not succeed. It found:

* a local procedure that stalls;
* a cost-free statement, much stronger than Conjecture D, that holds on every plan tried: city-wise domination,
  Conjecture 13.1;
* a counterexample to its timed form (Example 13.2);
* why the cut argument of §12 does not extend (Proposition 13.3);
* one more case of Conjecture D: the levels where some plan costs 0 (Corollary 13.4).

Proved here: Example 13.2, Proposition 13.3, Corollary 13.4, and the claims about Example 12.8. The rest is
evidence.

### 13.1 A local procedure stalls

A natural attack starts from a least-cost plan with excess cover. It removes an excess forward crossing together
with a backward crossing, keeping the chains, at no extra cost. One local form, tried in scratch runs, works on the
flow model of the planes. It repeats two steps:

* *Cancel a cycle.* The planes are a flow over time: legs, and waiting at the points. A cycle of its residual graph
  follows legs that have a free seat, against their direction, which takes one plane off them. It follows waiting at
  a point forwards in time, which adds one plane's waiting, or backwards in time, which removes one. It may also
  follow, against its direction, only the first part of a leg, up to a city the leg flies over: that part is
  removed, and the rest is flown by a plane that the cycle leaves waiting at that city. Cancelling such a cycle never
  raises the cost, never adds a landing, and shortens the planes' flights.
* *Re-route the passengers*, with the planes fixed, to their least flight time.

The scratch runs used least-cost plans with excess cover, chosen with the most or the least flight time, on random
instances with $n \le 4$, $L \le 8$, $p \le 4$. The runs were stopped before the end, so there is no denominator.
This procedure stalled before exact cover on 12 plans. All 12 have least cost 0, so they land only at cities of
cost 0, and Corollary 13.4 gives a plan with exact cover of cost 0 on each. The smallest are:

* $L = 3$, cities 1 and 2 of cost 0, $t = 4$, $p = 2$, $M = 11$;
* with one plane, $L = 6$, cities 1, 2, 3, 4 of costs 0, 0, 0, 1, $t = 2$, $p = 1$, $M = 23$.

So this local procedure stalls even where the costs play no role, and no local procedure is known that reaches
exact cover. Theorem 12.4 needed the global cut argument.

### 13.2 City-wise domination

**Conjecture 13.1 (city-wise domination).** Let a line instance have $p \le t$, and a feasible plan of makespan at
most $M$. Then some feasible plan of makespan at most $M$, whose planes fly over every gap backwards exactly $t - p$
times, lands at every central city at most as often as the given plan.

It needs no costs, and it implies Conjecture D for every cost vector at once: a plan that lands at every city at most
as often costs at most as much, whatever the costs (natural numbers). The *timed* form compares the landings at every
city at every time; it would be stronger still, but it is false.

**Example 13.2 (the landing times cannot be kept).** $L = 5$, cities at 1 and 2, $t = 2$, $p = 1$, $M = 17$ (the
least makespan is 15). The plane:

* carries $\pi$ from 0 to 2 (times 0 to 2), and flies back to 0 (4);
* carries $\rho$ to 1 (5), and flies empty to 2 (6);
* carries $\pi$ to 5 (9), and flies back to 1 (13);
* carries $\rho$ to 5 (17).

It lands at the cities at $(2, 2)$, $(1, 5)$, $(2, 6)$ and $(1, 13)$ (city, time). It covers the gaps $(0, 1)$,
$(1, 2)$, $(2, 5)$ backwards 1, 2 and 1 times ($t - p = 1$).

No plan with exact cover and makespan at most 17 lands only at these events, even ignoring how often.

*Proof.* Such a plan has one plane, of load 5. It flies 15, so it waits at most 2 in all. The gap $(2, 5)$ is covered
once, by a piece $[u, 5]$.

* If $u = 2$, the piece is the last one: a next piece would have its top above 2, so at 5, and would cover $(2, 5)$
  again. The plane turns at its bottom, 2, after flying 12, so at a time from 12 to 14. There is no landing event
  at city 2 then.
* If $u = 1$, a piece $[0, 1]$ covers $(0, 1)$. It comes before $[1, 5]$: after $[1, 5]$ a piece has its top above
  1 and would cover $(1, 2)$ again. So the plane flies $0 \to 1$ first and turns at 1 at a time from 1 to 3. There
  is no event at city 1 then.
* If $u = 0$, the piece $[0, 5]$ is the only one, and the plane flies $0 \to 5 \to 0 \to 5$. Each of these sweeps
  joins the hubs, so it lands at a city. The sweep back reaches city 2 at a time from 8 to 10, and city 1 from 9 to
  11. There is no event then.

$\square$

The city-wise form holds here: the plane flies $0 \to 2$ (0 to 2), back to 0 (3 to 5), $0 \to 1 \to 5$ (5 to 10),
back to 2 (13) and $2 \to 5$ (16). That is exact cover, with two landings at city 2 and one at city 1. The fourth
review found this example, and timed counterexamples with two and three planes, for instance $L = 4$, cities 1 and
2, $t = 4$, $p = 3$, $M = 10$, with a hand proof (§11). The one-plane ones are rare. For $L = 5$, cities 1 and 2, $M
= 17$, the review enumerated the one-plane walks with excess cover that fly without waiting: one of the 308 is a
counterexample.

*Evidence for Conjecture 13.1.* `line_checks.py landings` (§9) tests it in two ways.

* *On generated plans.* Plans with excess cover come from two generators: flight time maximised with random
  tie-breaks, and few landings, weighted at random per city, with excess forced on a random gap. It held on all
  293 of them. These generators are not adversarial in time: the timed form failed on none of them, though
  Example 13.2 refutes it. So this part is weak evidence.
* *By an adversarial search*, at the level of each instance with $L \le 6$ and $p \le 3$. The search looks for a
  plan that no exact plan found so far dominates city by city, then for an exact plan that dominates it. When no
  such plan is left, every plan of makespan at most $M$ is dominated by one of the exact plans found: the
  computation then checks Conjecture 13.1 at that level. It ran to the end at 64 levels, finding 737 exact
  plans in all, and stopped early at 28.

The fourth review's own search, built the same way, ran to the end at 431 (instance, level) pairs, with $L \le 5$,
$n \le 3$, $p \le 3$ and $t = p + 1$ or $p + 2$; 9 were inconclusive (§11). In scratch runs the city-wise form also
held on 275 more random plans. Conjecture D, which it implies, holds on the levels listed in §11.

*Greedy chains do not do it.* In Example 12.8 the plan lands at city 1 once, at time 1, and at city 2 three times.
A plan with exact cover of cost 0 lands within these events. It flies $0 \to 2$ (2 to 4), back to 0,
$0 \to 2 \to 3$ (6 to 9), back to 2 (10) and $2 \to 3$, landing at $(2, 4)$, $(2, 8)$ and $(2, 10)$. A plan that
flies the greedy chains turns twice at city 1 (Example 12.8), so it lands there twice, more often than the plan. So
a proof of Conjecture 13.1 by the method of §12 has to choose the chains with the landings in mind. In `landings`,
the greedy chains that its moves of Lemma 12.2(b) computed could not be flown within the plan's landings at every
city on 11 of the 293 plans.

### 13.3 Why the cut argument does not extend

To count the landings, a plane flow must remember whether a plane is on the ground or in the air.

**Proposition 13.3 (plans in the landing network).** Consider the *landing network* of a line instance within $M$.

* At every point and time it has a ground node, where planes wait, and air nodes for the planes in flight, heading
  forwards or backwards.
* A plane that has left $C_I$, or $C_G$, without landing since has its own air state, which cannot reach the other
  hub.
* Crossings join air nodes of the same heading. Landings join an air node to the ground node. Take-offs join the
  ground node to an air node, and a landing may not follow a take-off at the same node.

Let $Y$ be an integral flow of $p$ planes from $(C_I, 0)$ to $(C_G, M)$ in this network. Assume its forward
crossings, counted per gap and time, are exactly the crossings of $t$ chains (Definition 12.1; one plane per chain
crossing, no free seat). Then there is a feasible plan with exact cover and makespan at most $M$. Its routes are
the paths of a decomposition of $Y$, and it lands at every city at every time exactly as often as $Y$ does.

*Proof.* The legs are the maximal runs of crossings between a take-off and the next landing. Each is a flight: it
keeps its heading, it is not empty (no landing follows a take-off at once), and the hub states keep it from joining
the two hubs.

At a point $x$, let $A(\tau)$ count the forward crossings that arrive at $x$ by time $\tau$, and $D(\tau)$ those
that leave it by $\tau$. A crossing that passes through $x$ in the air arrives and leaves at the same time, so it adds
1 to both counts. The chains give $D \le A$. Hence, by every time, at least as many forward crossings have landed at
$x$ as have taken off from $x$ forwards.

So, from left to right, the passengers can be handed over on the ground first in, first out. A passenger on a
crossing that passes through $x$ in the air stays on board, and backward planes carry nobody. At every central
point, $A(M) = D(M) = t$, so every passenger that lands somewhere leaves again. Every forward crossing carries
exactly one passenger. So every gap is crossed forwards $t$ times, hence backwards $t - p$ times. $\square$

Conversely, every plan with exact cover gives such a flow (its forward crossings carry one passenger each, so they
are the crossings of its passengers' chains). So Conjecture 13.1 asks for a flow in the landing network whose
forward crossings are those of some chains, and whose landings at every city, summed over the times, are at most the
given plan's.

In §12 the forward crossings were fixed to greedy chains, and Hoffman's theorem decided the rest. Here three things
stand in the way:

* *The greedy chains do not work* (Example 12.8).
* *Free chains couple two inventories.* Leaving the chains free couples, at every point, the planes on the ground
  and the passengers on the ground. A forward take-off uses one of each; a backward one uses a plane only.
* *A city's cap is a sum.* The cap on a city adds up the landings at all times, so it is not the capacity of one arc.

Hoffman's theorem does not apply as it stands. This is the precise point where the proof stops. It needs a rule
choosing the chains from the plan's landings, or a cut condition for the coupled inventories under bundle caps.

### 13.4 What the cut argument does give: the cities

Theorem 12.4, applied to the instance reduced to the cities where a plan lands, keeps that set of cities. It does
not keep how often the plan lands at each.

**Corollary 13.4 (the cities of a plan).** Let a line instance have $p \le t$, and a feasible plan of makespan at
most $M$ that lands only at the central cities of a set $W$. Then:

* some feasible plan with exact cover and makespan at most $M$ lands only at cities of $W$;
* so does a template of a line configuration of the instance reduced to $W$, with $\tau(\sigma) \le M$;
* in particular, $F(M) = 0$ implies $F_E(M) = E_{\rm tmpl}(M) = 0$: Conjecture D holds at every level where some
  plan costs 0.

*Proof.*

* *$W$ is not empty*, as no flight joins the hubs.
* *Reduce.* Delete the other cities. The result is a line instance with the same hubs and the cities of $W$, and the
  plan is a feasible plan of it. Its legs join points of $W$ and the hubs, and their durations are still the
  distances.
* *Apply §12.* Theorem 12.4 gives a plan of the reduced instance with exact cover and makespan at most $M$. The
  proof of Corollary 3.2 makes a template of it, with $\tau(\sigma)$ at most that makespan. Both land at cities of
  $W$ only, and both are plans of the given instance.
* *Exact cover carries over.* A leg of the reduced instance that flies over one of its gaps flies over every gap of
  the given instance inside it. So exact cover in the reduced instance is exact cover in the given one, and the
  template's configuration is a line configuration of the given instance.
* *Cost 0.* If the plan costs 0, every city of $W$ costs 0, since costs are natural numbers. So the new plan costs
  0: $F_E(M) = 0$, and $E_{\rm tmpl}(M) = F_E(M) = 0$ by Corollary 3.2. (The template of the reduced instance costs 0
  too. As a template of the given instance its sweeps between the hubs may land at a cheaper city outside $W$.)

$\square$

So the qualitative form of Conjecture 13.1 holds: the set of cities is kept. Conjecture D with costs needs the
numbers of landings, which Conjecture 13.1 adds.

Conjecture D2 is not affected by this section. It is proved for one plane (Corollary 12.6), and for two planes when
some optimal configuration has no relay (Corollary 3.4); the case of two planes with relays is open.
