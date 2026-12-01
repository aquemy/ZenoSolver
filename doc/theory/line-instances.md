# Line instances: the coverage bound, line templates, and harmful waiting

*Working paper.* The target was a theorem describing the Pareto front of *line instances*: the hubs at the two
ends of a segment, every city on it, every flight as long as the distance it covers. These are the collinear
limit of the benchmark suite's family "between the hubs", the hardest crossed case: every two cities are
crossed, (AΔ) holds, and (A1-NS) fails. The outcome is a sharp lower bound, an exact characterization of
the plans with exact cover, and a precise gap.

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
4. **The gap (Conjecture D).** Wherever both were computed, $F$ equals the least cost of a plan that covers every
   gap backwards exactly $t - p$ times, so the front is that of the templates there (§5).
   Proving this domination is the missing step; it would make the front the Pareto set of the line templates, the
   line form of Corollary 5.6 of the note. $F = E$ at 4,276 of the 4,280 levels computed; harmful waiting is rare,
   needs at least three planes in the data, and none was found with two (Conjecture D2).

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
| Conjecture D: $F = F_E$, the front is that of line templates | $p \le t$ | **open**; holds at the 1,931 levels where $F_E$ was computed and at every level of the eight instances of the search (review, §11) |
| Conjecture D2: $F = E$ for $p \le 2$ (the line case of Conjecture 7.3 of the flow paper) | $p \le 2$ | proved for $p = 1$, and for $p = 2$ without relays (Corollary 3.4); open for $p = 2$ with relays; holds at 829 levels and on 2,775 instances at the balancing bound |
| Computing $E$ | — | strongly NP-hard (it contains $P \Vert C_{\max}$, §6); polynomial for fixed $n$ |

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
point. So the walk has $f
+ \max(0, f + 1 - i)$ crossing sweeps, the lower bound of Lemma 1.3, and costs $g(\Pi)$. *Duration.* Lemma 1.1.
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
every gap $j$, $\sum_q |q|\,n_{k, q} \le K$, and the cost $\sum_k \big(\sum_q (c(u_q) + c(v_q))n_{k,q} + c_{\min}(f_k
+ z_k)\big)$ with $z_k \ge f_k + 1 - i_k$, $z_k \ge 0$. There are $\binom{n + 2}{2}$ pieces.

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
| `python3 line_checks.py templates 10000 2` | 10,000 random line configurations ($p \le 6$, $1 \le t - p \le 5$; 8,882 with a central link), the same merged (6,781), 10,000 random visit configurations, without piece of kind I (9,639), the three again with random valid orders and a random matching, and 2,025 chunk configurations ($p \ge 2$; 1,890 with a central cut) | Theorem B: every template simulated by `flowplan.simulate`, with the walks' cost (the configuration's cost in canonical order) and makespan equal to the heaviest chain; without a late link it is $L + 2\max_k B_k$ (canonical: 8,733 random, 9,328 merged, 9,642 visit; random schedules: 5,842, 7,397, 6,924); with one it is at least that, and above it in canonical order on 87 random and 27 merged configurations and on no visit configuration, with random schedules on 484, 587 and 197; 1,732, 159 and 1,646 random schedules have a cyclic precedence graph, seen by the chain computation too, each with a late link; every chunk configuration has no late link for the matching of Corollary 3.3 and its template, simulated, ends at $L + 2\max_k B_k$ |
| `LINE_TL=300 python3 line_checks.py fronts 60 7 5 5 11 9 4` (needs `ortools`) | 60 random line instances ($p \le 5$, $n \le 5$, $L \le 11$, $t \le 9$, costs 0–12), every level from the work bound to the cheapest point; one instance ($p = 1$, $t = 4$, $L = 11$) left out, a solve not finished in 300 s | 142 levels (105 with a plan), 78 front points: $E = CR = R_{te} \le F$ at every level, $E$ equal to the dynamic programme on the 23 smallest instances, Lemma 1.2 on every plan of $F$; $F = E$ and $F = F_E$ at all 142 (105 of them finite); the certificate (template within $M$) at all 105 levels with $E$ finite, the level test alone at all 105 |
| `python3 line_checks.py harmful` (needs `ortools`) | Proposition C, Example 4.3 | every line configuration within the level enumerated (one, and six); every valid order of each fails the turn count of Lemma 3.1 at makespans $M$ and $M + 1$; for three random cost vectors each, $E(M) = R_{te}(M)$ finite, $F(M) = F(M + 1) = \infty$, least makespan $M + 2$ (CP-SAT) |
| `python3 line_checks.py highs` (needs `highspy`, its own process) | Proposition C, Example 4.3 | HiGHS: $F(28) = F(29) = \infty$, $F(30) = 11$; $F(18) = F(19) = \infty$, $F(20) = 19$ (costs $1, 2, \dots$); plans simulated |
| `python3 line_checks.py search 3 3 12 8 2` (needs `ortools`) | every instance with $p = 3$, three cities, $L \le 12$, $3 < t \le 8$: 2,475 | least makespan above $L + 2K^*$ on two: Proposition C and its mirror |
| `python3 line_checks.py search 2 3 10 7 2` (needs `ortools`) | every instance with $p = 2$, three cities, $L \le 10$, $2 < t \le 7$: 1,050 | none above $L + 2K^*$ |
| `python3 line_checks.py ablate 3000 1` | the hypotheses of §8 and Examples 7.1, 7.2 | the line metric: a plan below $E$; costs $\ge 0$: a plan below $E$, Lemma 2.1 itself fails (one plane, $H = 0$, two pieces $[0, 2]$ with $c(2) = -1$: $g = -3$ against $-1$), and a step of the trimming raises the cost on 2,121 of 3,000 families with negative costs; orders: on 51 random merged configurations the canonical order has a late link that another order of the same cost avoids (Example 7.1 is the one printed); Example 7.2: every valid order fails the turn count, the chunk configuration has no late link |

The random study, the searches and the two-plane and larger-$p$ front comparisons of §5 ran from scratch scripts
with the same models (not in the repository; `fronts` and `search` are their samples in the repository). The
two-plane timetables of §5 used an exact CP-SAT model of the plans that fly given multisets of flights (the `sf`
idea of the flow paper), also not in the repository.

Not checked separately: Lemma 1.2 on connected flow configurations (it is checked through $R_{te} = E$ in `fronts`);
Lemma 3.1(b) (the normal form is the aligned paper's, checked by `aligned_checks.py`); Corollary 3.2 is checked
through $F_E$ only where $F_E = F$.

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

**Open points.**

* **Conjecture D (exact cover)**: every plan is weakly dominated by a plan whose planes cover every gap backwards
  exactly $t - p$ times; with Corollary 3.2 it would make the front the Pareto set of the line templates. Lemma 2.1
  does this at the level of walks, without times: a proof needs a timed version, in which moving two turns to the
  cheaper end of a doubly covered stretch keeps every hand-over in time, or a different choice of configuration
  (Example 7.2 shows that the configuration must be chosen, not only scheduled). Evidence: $F = F_E$ at every level
  computed (1,931 levels, and Example 4.4).
* **Conjecture D2 (two planes)**: $F = E$ for $p \le 2$. Proved without relays (Corollary 3.4); open with relays.
  Evidence: §5.
* **Visit configurations on lines**: whether every line configuration without relays has template value $L +
  2\max_k B_k$ for every $p$ (no harmful waiting without relays), as the 10,000 random cases of `templates` and the
  absence of relay-free examples suggest. It holds for $p \le 2$ (Corollary 3.4), and when every plane has at most
  one pick-up, or every plane at most one drop-off (Proposition 5.6 of the flow paper, under $(\Phi)$, which lines
  satisfy with $\Phi = L$); Example 5.20 of the note, where it fails, is not a line instance.
* **Complexity of $F$ on lines**: computing $E$ is strongly NP-hard (§6); whether computing the least makespan of a
  line instance is NP-hard is open (it is at least $L + 2K^*$, with equality when a certificate exists).
* **Repeated positions** (§8) and cities outside $[0, L]$ are not covered.
* **Machine-checked**: nothing; §10 is the plan. **Ledger**: no entry is changed by this paper. Candidates: Theorem A
  (the coverage bound, whose Lemma 1.2 is a short corollary of WorkBound.lean); Proposition C as the refutation of
  "no harmful waiting on lines".
