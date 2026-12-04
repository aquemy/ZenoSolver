# Guarantees by $(n, p, t)$: what is exact and what is bracketed on every instance

*Working paper.* The note proves the exact Pareto front of MultiZenoTravel for symmetric instances, under (A1-NS), for
aligned instances under the hub triangles (T) (Theorem 5.12) and for one plane (Corollary 5.18). For an instance with a
crossed pair of cities the front is open: `doc/theory/general-crossed.md` records the conjectures made on it, three
of them refuted and one, its Conjecture 15.5, open. On 2 December 2026 it was decided to stop looking for that theorem and to state instead **guarantees that
depend on the numbers $n$ of cities, $p$ of planes and $t$ of passengers and hold for every instance** under (T),
crossed pairs included. This paper states them.

1. **The fastest makespan** (§2) lies in a bracket with closed-form ends, for every instance. The lower end is the
   larger of the work bound, with its rounding per plane, and of a new *segment bound*; the upper end is the least
   makespan of the plans that land in one city, which is a scheduling value $C^*$. The bracket closes when $p$ divides
   $t$, and when one city is closest to both hubs; its ratio is at most $(2\lceil t/p\rceil - 1)/(2t/p - 1) \le 3$.
2. **Exact cases for every instance** (§3): the whole front when $t = p$; the fastest point, cost included, when $p$
   divides $t$; the whole front when $p = 1$ (Corollary 5.18 of the note).
3. **The cheap end and the envelope** (§4). A plan that beats every plan without central flights lands in the two
   cities of a crossed pair and lands at least $2t - p + 1$ times. So the front is that of the plans without central
   flight below the cost $C_\times$ at which this becomes affordable, and so is the cheapest point unless two crossed
   cities both cost 0; and the whole front lies between two closed-form envelopes. With $p$ dividing $t$ the front
   between its two ends can still need central flights (Example 4.4).
4. **The table** of what is guaranteed for $(n, p, t)$ (§5), and what the solver `zeno` reports and certifies of it
   today (§6).
5. **The first rung, $t = p + 1$** (§7). With one more passenger than planes, a plan is $p$ routes and one *return
   thread* (and possibly closed walks of empty flights, which can be deleted): a sequence of empty flights from $C_G$ back to $C_I$, each leaving no later than the previous one arrives
   unless a plane waits there in between. This gives a third lower bound, the *return bound* $B$, a bottleneck over
   the routes from $C_G$ to $C_I$, valid for every $t > p$; it is the least makespan as soon as $p \ge n + 1$. For
   every $p$, under (AΔ), the front is the Pareto set of a finite list of *run configurations* with closed-form
   makespans (Theorem 7.7).

**Three statements are machine-checked since this paper was written**, and are results of the note: Proposition 2.1
is its Proposition 3.9, Theorem 3.1 its Theorem 5.21 and Theorem 3.2, makespan and cost, its Theorem 5.22
(`lean/ZenoFront/Bounds/Guarantees.lean`); the note states them as Lean proves them. **Nothing else here is
machine-checked.** §§1–4 prove statements on paper from machine-checked results of
`doc/theory/exact-front.md` (revision 3), cited as "the note"; each statement says which results it rests on and what
is new on paper. §7 uses the flow model of `doc/theory/general-crossed.md` ("the general paper"), which is not
machine-checked either. The computations of §9 check the statements on samples; they are not proofs, and no statement
below rests on one. `doc/theory/aligned-conjecture.md` is "the aligned paper", `doc/theory/flow-configurations.md`
"the flow paper".

## 0. Summary

Throughout, $1 \le p \le t$, $s = 2t - p$, $r = t - p$ (the number of *returns*), $w_x = d_x + \bar d_x$,
$\Phi_0 = \min_x w_x$, $F(M)$ is the least cost of a feasible plan of makespan at most $M$ and $F_{\rm NS}(M)$ that of
a plan without central flight (Definition 1.1).

| Result | Hypotheses | Status |
|---|---|---|
| Proposition 2.1: every plan has makespan at least $W^+ = \Phi_0 + 2\lceil r\Phi_0/p\rceil$ | (H), or (H) for the durations to $C_G$ | proved; Proposition 3.7(a), (b) of the note, a line of arithmetic |
| Lemma 2.3: a role configuration at one city is scheduled at its largest role load | any durations | proved; new (a sorted matching) |
| Lemma 2.4: the scheduling value $C^*(r, p; a, b)$: closed forms for $p \mid r$ and for $r < p$, bounds in general | — | proved; new |
| Proposition 2.5: (a) every plan has makespan at least $\Phi_0 + 2C^*(r, p; d_{\min}, \bar d_{\min})$; (b) the plans that land in one city $x$ have least makespan $w_x + 2C^*(r, p; d_x, \bar d_x)$ | (a) (H), or (H) for $C_G$; (b) any table | proved; new, from Lemma 3.3, Proposition 3.7(a) and Lemma 5.5 of the note |
| Theorem 2.6: the bracket of the fastest makespan; it closes when $p \mid t$ and when a city is closest to both hubs | (T) | proved |
| Corollary 2.7: ratio at most $(2\lceil t/p\rceil - 1)/(2t/p - 1)$, and its form in the asymmetry of the fastest city | (T) | proved; approached (Example 2.8) |
| Theorem 3.1: $t = p$: $F(M) = t \min\{c_x : w_x \le M\}$ | (H) | proved; Lemma 5.15(a) and Theorem 5.17(a) of the note |
| Theorem 3.2: $p \mid t$: the fastest point is $((2t - p)\,c_0,\ (2t/p - 1)\Phi_0)$ | (T), hub durations at least 1 | proved; the equality case of Proposition 3.7 |
| Theorem 4.1: $\min(F_{\rm NS}(M), C_\times) \le F(M) \le F_{\rm NS}(M)$ | (T) | proved; Theorems 5.3 and 5.12 and Lemmas 3.3, 5.5 of the note |
| Corollary 4.2: the cheapest point is that of the plans without central flight | $c_{\min} > 0$ and any table; or (T) and no two crossed cities both of cost 0 | proved |
| Proposition 4.3: $t\gamma_w(M) + r\gamma_e(M) \le F(M) \le s\gamma_1(M)$, and $F((2\lceil t/p\rceil - 1)M) \le (2 - p/t)F(M)$ | (T) | proved |
| Example 4.4: with $p \mid t$ the front between its two ends need not be that of the plans without central flight | five cities, (AΔ), $t = 4$, $p = 2$ | computed (the flow model); the plan by hand |
| Lemma 7.1: with $t = p + 1$, a plan is $p$ routes and one return thread, and closed walks of empty flights | flights at least 1 | proved (the flow model) |
| Theorem 7.2: every plan with $t > p$ has makespan at least the return bound $B$ | (T), flights at least 1 | proved |
| Proposition 7.3, Corollary 7.4: chain plans; $t = p + 1$ and $p \ge n + 1$: the least makespan is $B$ | (T), flights at least 1 | proved |
| Lemma 7.6: a plan with $t = p + 1$ gives one, with landings among its own, whose return thread visits every location once | flights at least 1 | proved |
| Theorem 7.7: for $t = p + 1$ every plan is weakly dominated by a run configuration; the front is the Pareto set of a finite list of configurations with closed-form makespans | (AΔ), flights at least 1 | proved; checked at the least makespan of 2,700 (instance, $p$) and on 1,440 fronts with costs (§9) |

## 1. Setting

The model is that of the note: instances (Definition 1.1), plans, feasibility, cost and makespan (Definition 1.2), the
assumptions (H), (AΔ), (A1-NS) (Definition 1.4), the hub triangles (T), crossed pairs and aligned instances
(Definition 1.8), segments and their types $A$, $\bar A$, $B$, $\bar B$ (§3), role and scheduled configurations, their
role loads $\lambda_k$, cost $c(S)$, size $|S|$ and template value $M_{\rm tmpl}(S)$ (Definitions 5.1, 5.2), and
template plans (Lemma 5.5). "(H) for the durations to $C_G$" is the second half of (T): $\bar d_j \le \bar d_i + d_c(i,
j)$ and $\bar d_i \le d_c(i, j) + \bar d_j$. A plan *lands in* a city if one of its legs does; a *central flight* is a
flight between two central cities, and a leg *is* one if it flies one.

**Definition 1.1 (levels).** $F(M)$ is the least cost of a feasible plan of makespan at most $M$, and $\infty$ if
there is none; $F$ does not increase with $M$, and the front is the set of the points $(F(M), M)$ with $F(M) < F(M -
1)$ (with $F(-1) = \infty$). $M^*$ is the least makespan of a feasible plan; the *fastest point* is $(F(M^*), M^*)$
and the *cheapest point* $(\min F, M_{\rm cheap})$, with $M_{\rm cheap}$ the least level where $F$ is least.
$F_{\rm NS}(M)$ is the least $c(S)$ over the valid scheduled configurations $S$ with $|S| = s$ and $M_{\rm tmpl}(S)
\le M$ ($\infty$ if none); $M^*_{\rm NS}$ and $M^{\rm NS}_{\rm cheap}$ are defined from it in the same way. Further,
$$\gamma_w(M) = \min\{c_x : d_x + \bar d_x \le M\},\qquad \gamma_e(M) = \min\{c_x : 2\min(d_x, \bar d_x) \le M\},$$
$\infty$ over no city; $d_{\min} = \min_x d_x$, $\bar d_{\min} = \min_x \bar d_x$ and $c_{\min} = \min_x c_x$.

$F_{\rm NS}$ reads the hub durations and the costs only. By Corollary 5.6 of the note it is the front of a central
table that satisfies (A1-NS), which `zeno` brackets, and certifies when its bounds close (Theorem 8.7 of the note).

**Results of the note that are used.** Each is machine-checked; the Lean names are those the note gives.

* (N1) *Counting* (Lemma 3.3 and its proof): in a feasible plan the planes leave $C_I$ at least $t$ times and arrive
  in $C_G$ at least $t$ times, and their numbers $h_k$ of segments satisfy $\sum_k h_k \ge s$
  (`Feasible.le_ciDepartures`, `Feasible.le_cgArrivals`, `Feasible.le_sum_hubArrivals`).
* (N2) *Work bound* (Proposition 3.7): for every potential $(\varphi, \Phi)$, $t\,\Phi \le p\lfloor (M + \Phi)/2
  \rfloor$, and $\Phi$ is at most the duration of every route from $C_I$ to $C_G$ (`Feasible.work_bound_div`,
  `Network.IsPotential.le_durSum`); with $\Phi = \Phi_0$, $\varphi_i = \min(d_i, \Phi_0)$ is a potential under (H) and
  $\varphi_i = \Phi_0 - \min(\bar d_i, \Phi_0)$ is one under (H) for the durations to $C_G$
  (`Network.ATriHub.isPotential`, `Network.ATriHubGoal.isPotential`).
* (N3) *Templates* (Lemma 5.5): for every central table, a valid scheduled configuration $S$ with $|S| = s$ is flown
  by a feasible plan without central flight, with the landings of $S$, cost $c(S)$ and makespan $M_{\rm tmpl}(S)$
  (`Sched.tmplPlan_spec`).
* (N4) *Schedulable domination* (Theorem 5.3 under (A1-NS); Theorem 5.12 under (T) for an aligned instance): every
  feasible plan of makespan $M$ gives a valid $S$ with $|S| = s$, $M_{\rm tmpl}(S) \le M$ and landings that form a
  sub-multiset of the plan's central landings (`schedulableDomination_all`, `schedulableDomination_aligned`).
* (N5) *Crossing bound* (Lemma 5.15(a)): under the first half of (H), a route from $C_I$ that arrives in $C_G$ lands
  in a city $y$ with $w_y$ at most the sum of the durations of its legs (`exists_cross_landing`).
* (N6) *Plain visits* (Theorem 5.17(a)): for every table and all durations, a partition of $s$ landings into $p$
  groups of odd sizes is flown by a feasible plan without central flight and without hand-over, of cost $c(X)$ and
  makespan $\max_k w(X_k)$ (`exists_noHandover_plan`).
* (N7) *One plane* (Corollary 5.18): under (H) and $p = 1$, the front is the set of the minimal points $(c(X), w(X))$
  over the multisets of $2t - 1$ landings (`minimal_achievable_iff_oddPoints_one_hub`).
* (N8) *Hub times* (in the proof of Theorem 5.12; the aligned paper, Lemma 2.1): under (T), a segment from a hub
  $h$ at $\sigma$ to a hub $h'$ at $\varphi$ has $\sigma + \mathrm{dur}(h, x) + \mathrm{dur}(x, h') \le \varphi$ for
  every city $x$ it lands in (`hub_times`, `LegSys.OK.seg_bound`).
* (N9) *Cost* (Proposition 3.6): every feasible plan costs at least $s\,c_{\min}$ (`Feasible.minOf_le_cost_emin`).

**Lemma 1.2 (plans without central flight).** For every central table, $F \le F_{\rm NS}$, and every feasible plan of
makespan at most $M$ without central flight gives a valid $S$ with $|S| = s$, $M_{\rm tmpl}(S) \le M$ and landings
among the plan's. So $F_{\rm NS}(M)$ is the least cost of a feasible plan of makespan at most $M$ without central
flight.

*Proof.* $F \le F_{\rm NS}$ by (N3). A plan without central flight flies hub flights only, so it is a feasible plan
of the network with the same hub durations and the central table $d'_c(i, j) = d_i + d_j$, which satisfies (A1-NS);
(N4) applies there, and a scheduled configuration reads the hub durations only. $\square$

*Rests on:* Lemma 5.5, Theorem 5.3. *New:* nothing but the remark that a plan without central flight does not see the
table (used in the note for Example 5.9).

**Lemma 1.3 (landings).** Let $p \le t$. A feasible plan has at least $s$ legs that land in central cities, and at
least $s + 1$ if one of its legs is a central flight.

*Proof.* The segments of the planes are pairwise disjoint sets of legs, and there are at least $s$ of them (N1). The
first leg of a segment leaves a hub; no flight joins two hubs or a hub to itself, so it lands in a central city. A
central flight is another leg of its segment, since it does not leave a hub, and it lands in a central city. $\square$

*Rests on:* Lemma 3.3. *New:* the count of a second landing.

**Lemma 1.4 (plans on cities without crossed pair).** Assume (T) and $p \le t$. If no two of the cities in which a
feasible plan of makespan at most $M$ lands are crossed, the plan gives a valid $S$ with $|S| = s$, $M_{\rm tmpl}(S)
\le M$ and landings among the plan's.

*Proof.* Let $A$ be the set of the cities in which the plan lands. A leg leaves a hub or a city in which its plane has
landed, as a route starts in $C_I$, and it arrives in a hub or in a city of $A$. So the plan is a feasible plan of the
instance restricted to the cities of $A$ (the same durations and costs), with the same legs. That instance satisfies
(T), which is a family of inequalities on pairs of cities, and it is aligned. (N4) gives $S$ there, and a scheduled
configuration on cities of $A$ is one of the instance, with the same cost and template value. $\square$

*Rests on:* Theorem 5.12. *New:* its use on the cities of the plan. In Lean, alignment enters the proof of Theorem
5.12 once, for the two cities of the hand-offs at the ends of a full path, which are cities in which the plan lands
(§10).

## 2. The fastest makespan

**Proposition 2.1 (work bound, rounded per plane).** Assume (H), or (H) for the durations to $C_G$. Every feasible
plan has makespan at least
$$W^+ = 2\Big\lceil \frac{t\,\Phi_0}{p}\Big\rceil - \Phi_0 = \Phi_0 + 2\Big\lceil \frac{r\,\Phi_0}{p}\Big\rceil .$$
$W^+$ is the bound $W = \lceil s\,\Phi_0/p\rceil$ of Proposition 3.7(b) of the note or one more.

*Proof.* By (N2), $t\,\Phi_0 \le p\lfloor (M + \Phi_0)/2\rfloor$, so the integer $\lfloor (M + \Phi_0)/2\rfloor$ is at
least $\lceil t\Phi_0/p\rceil$, and $M + \Phi_0 \ge 2\lceil t\Phi_0/p\rceil$. As $t = p + r$, $\lceil t\Phi_0/p\rceil =
\Phi_0 + \lceil r\Phi_0/p\rceil$. For every real $u$, $\lceil 2u\rceil \le 2\lceil u\rceil \le \lceil 2u\rceil + 1$,
and $W = \lceil 2t\Phi_0/p\rceil - \Phi_0$. $\square$

*Rests on:* Proposition 3.7(a) and (b). *New:* nothing; the note states the weaker $W$, which is what the certificate
kind `work` checks (Theorem 8.9 of the note). $W^+ = W + 1$ iff the fractional part of $t\Phi_0/p$ lies in $(0, 1/2]$.

**Definition 2.2 (the scheduling value).** For natural numbers $r \ge 0$, $p \ge 1$, $a$ and $b$,
$$C^*(r, p; a, b) = \min\Big\{\max_{1 \le k \le p}\,(a\,x_k + b\,y_k) \;:\; x, y \in \mathbb N^p,\ \sum_k x_k = \sum_k
y_k = r\Big\}.$$
It is the least makespan of a schedule of $r$ jobs of length $a$ and $r$ jobs of length $b$ on $p$ identical
machines; $C^*(r, p; a, b) = C^*(r, p; b, a)$. If $\sum_k x_k \ge r$ and $\sum_k y_k \ge r$, then $\max_k (a x_k + b
y_k) \ge C^*(r, p; a, b)$: lower some $x_k$ and $y_k$.

The jobs are the two halves of a return. A plane that carries a passenger from $C_I$ to $C_G$ through a city $x$ and
comes back for the next one flies $C_G \to x \to C_I$ empty, at the price $w_x$. With a hand-over at $x$ the two
halves go to two planes: the plane that drops a passenger in $x$ flies back $x \to C_I$ and pays $2d_x$ for a visit
from $C_I$, and the plane that picks it up flies $C_G \to x$ and pays $2\bar d_x$ for a visit from $C_G$.

**Lemma 2.3 (one city: no harmful waiting).** For all durations and every central table, a role configuration whose
landings all lie in one city $x$ is scheduled by a valid scheduled configuration $S$ with $M_{\rm tmpl}(S) = \max_k
\lambda_k$.

*Proof.* Write $a = d_x$, $b = \bar d_x$, $w = a + b$, let plane $k$ have $D_k$ drop-offs and $P_k$ pick-ups, $N =
\sum_k D_k = \sum_k P_k$, $\Lambda = \max_k \lambda_k$ and $\Lambda' = (\Lambda - w)/2$. Every plane has at least one
crossing, so $\lambda_k \ge w + 2aD_k$ and $\lambda_k \ge w + 2bP_k$: $aD_k \le \Lambda'$ and $bP_k \le \Lambda'$ for
every $k$. All the lists of $S$ are constant, so $S$ is determined by the matching of the pick-up slots $(v, l)$, $l <
P_v$, to the drop-off slots $(u, j)$, $j < D_u$, and the term of a link $(u, j;\, v, l)$ is
$$2aj + w + 2b(P_v - 1 - l) = w + 2\big(\sigma(u, j) + \Lambda' - e(v, l)\big),\qquad \sigma(u, j) = aj,\quad e(v, l) =
\Lambda' - b(P_v - 1 - l).$$
It is at most $\Lambda$ iff $\sigma(u, j) \le e(v, l)$. Match the drop-off slots in nondecreasing order of $\sigma$ to
the pick-up slots in nondecreasing order of $e$. If the $m$-th pair had $\sigma_{(m)} > e_{(m)}$, then for $\tau =
\sigma_{(m)}$ at least $N - m + 1$ slots would have $\sigma \ge \tau$ and at most $N - m$ would have $e \ge \tau$. So
it suffices that, for every real $\tau$,
$$\#\{(u, j) : \sigma(u, j) \ge \tau\} \;\le\; \#\{(v, l) : e(v, l) \ge \tau\}.$$
For $\tau \le 0$ the right side is $N$. For $\tau > \Lambda'$ the left side is 0, as $\sigma(u, j) \le a(D_u - 1) \le
\Lambda'$. Let $0 < \tau \le \Lambda'$. Plane $u$ has $\max(0, D_u - \lceil \tau/a\rceil)$ slots with $aj \ge \tau$
(none if $a = 0$), at most $D_u - \tau/a \le D_u(1 - \tau/\Lambda')$ when positive, because $1/a \ge D_u/\Lambda'$;
and $D_u(1 - \tau/\Lambda') \ge 0$. Plane $v$ has $\min(P_v, \lfloor (\Lambda' - \tau)/b\rfloor + 1)$ slots with $b(P_v
- 1 - l) \le \Lambda' - \tau$ (all of them if $b = 0$), and $\lfloor (\Lambda' - \tau)/b\rfloor + 1 \ge (\Lambda' -
\tau)/b \ge P_v(1 - \tau/\Lambda')$, because $1/b \ge P_v/\Lambda'$. Summing over the planes, the left side is at most
$N(1 - \tau/\Lambda')$ and the right side at least that. The matching is a bijection between slots of the same city,
so $S$ is valid, every link term is at most $\Lambda$, and $M_{\rm tmpl}(S) = \Lambda$ (Definition 5.2 of the note).
$\square$

*Rests on:* Definitions 5.1 and 5.2 of the note. *New:* the statement. With two cities and five planes it fails
(Example 5.20 of the note); with at most two planes it holds for all cities (Corollary 5.19).

**Lemma 2.4 (the scheduling value in closed form).** Let $\alpha = \min(a, b)$, $\beta = \max(a, b)$ and $w = a + b$.

* (a) $C^*(0, p; a, b) = 0$.
* (b) If $p$ divides $r$, $C^*(r, p; a, b) = (r/p)\,w$.
* (c) If $1 \le r < p$, $C^*(r, p; a, b) = \min\big(w,\ \max(\beta,\ \alpha\lceil r/(p - r)\rceil)\big)$.
* (d) In general
  $$\max\Big(\beta\Big\lceil\frac rp\Big\rceil,\ \Big\lceil\frac{r\,w}{p}\Big\rceil\Big) \;\le\; C^*(r, p; a, b) \;\le\;
  \min\Big(w\Big\lceil\frac rp\Big\rceil,\ \max\Big(\beta\Big\lceil\frac rp\Big\rceil,\ \Big\lfloor\frac{r\,w + (p -
  1)\alpha}{p}\Big\rfloor\Big)\Big).$$

*Proof.* (d) *Lower bound.* Some machine has at least $\lceil r/p\rceil$ of the $r$ jobs of length $\beta$, and the
loads, which are integers, add up to $r\,w$. *Upper bound.* Pairing a job of each length gives $r$ jobs of length $w$,
at most $\lceil r/p\rceil$ per machine. For the other term, place the jobs of length $\beta$ one at a time on a
machine that has the fewest of them, then the jobs of length $\alpha$ one at a time on a machine of least load. If a
machine of largest final load received no job of length $\alpha$, that load is at most $\beta\lceil r/p\rceil$.
Otherwise, when it received its last one, its load was the least, hence at most $(r\,w - \alpha)/p$, and it became at
most $(r\,w + (p - 1)\alpha)/p$, which is final. (a) is clear, and (b) follows from (d): both sides are $(r/p)\,w$.

(c) $C^* \ge \beta$ as $r \ge 1$, and $C^* \le w$ by pairing, as $r < p$. Let $\beta \le C < w$. Then $2\beta > C$
(if $\alpha < \beta$, as $2\beta > w$; if $\alpha = \beta$, as $w = 2\beta$), so a machine holds at most one job of
length $\beta$, and one that holds it holds no job of length $\alpha$, as $C - \beta < \alpha$. So the loads are at
most $C$ iff the $r$ jobs of length $\beta$ are on $r$ machines and the others hold the $r$ jobs of length $\alpha$:
iff $\alpha\lceil r/(p - r)\rceil \le C$. $\square$

*New:* all of it (elementary). For a symmetric city, $a = b$, $C^* = a\lceil 2r/p\rceil$ and $w + 2C^* = 2a\lceil
s/p\rceil$, the fastest makespan of Proposition 3.6 and Theorem 4.5 of the note. Beyond (b) and (c) no closed form is
claimed: $C^*$ depends on the arithmetic of $a$ and $b$ ($C^*(3, 2; 4, 6) = 16$, with the loads $a + 2b$ and $2a +
b$, strictly between the bounds 15 and 17 of (d)). The script computes it by a dynamic programme over the machines.

**Proposition 2.5 (the segment bound; plans that land in one city).** Let $p \le t$.

* (a) Assume (H), or (H) for the durations to $C_G$. Every feasible plan has makespan at least $\Phi_0 + 2C^*(r, p;
  d_{\min}, \bar d_{\min})$.
* (b) For every central table and every city $x$, the least makespan of the feasible plans that land in no other city
  than $x$ is
  $$M_x(t, p) = w_x + 2C^*(r, p; d_x, \bar d_x),$$
  and it is the makespan of a template plan with $s$ landings, all in $x$.

*Proof.* (a) Let plane $k$ have $A_k$, $\bar A_k$, $B_k$ and $\bar B_k$ segments of the four types. Its route goes
from $C_I$ to $C_G$, so $A_k = \bar A_k + 1$. A leg that leaves $C_I$ is the first leg of a segment of type $A$ or
$B$, and a leg that arrives in $C_G$ the last leg of a segment of type $A$ or $\bar B$; so plane $k$ leaves $C_I$
exactly $A_k + B_k$ times and arrives in $C_G$ exactly $A_k + \bar B_k$ times, and by (N1) $\sum_k (A_k + B_k) \ge t$
and $\sum_k (A_k + \bar B_k) \ge t$. With $x_k = \bar A_k + B_k$ and $y_k = \bar A_k + \bar B_k$ this reads $\sum_k x_k
\ge r$ and $\sum_k y_k \ge r$. A segment of type $A$ lasts at least $\Phi_0$ by (N2), and so does one of type $\bar
A$: along it the potential falls by $\Phi_0$, and it falls along a leg by at most the leg's duration. A segment of
type $B$ has a first leg $C_I \to i$ and a last leg $j \to C_I$, two different legs, so it lasts at least $2d_{\min}$;
one of type $\bar B$ lasts at least $2\bar d_{\min}$. The segments of plane $k$ are flown one after the other from
time 0, so
$$M \;\ge\; (2\bar A_k + 1)\Phi_0 + 2d_{\min}B_k + 2\bar d_{\min}\bar B_k \;\ge\; \Phi_0 + 2\big(d_{\min}x_k + \bar
d_{\min}y_k\big),$$
as $\Phi_0 \ge d_{\min} + \bar d_{\min}$. The largest of the $d_{\min}x_k + \bar d_{\min}y_k$ is at least $C^*(r, p;
d_{\min}, \bar d_{\min})$ (Definition 2.2).

(b) *At least.* In a plan that lands only in $x$, a segment of type $A$ or $\bar A$ has a first leg and a last leg
that last $d_x$ and $\bar d_x$, in some order, so it lasts at least $w_x$; one of type $B$ lasts at least $2d_x$ and
one of type $\bar B$ at least $2\bar d_x$. The count of (a) gives $M \ge w_x + 2\max_k(d_x x_k + \bar d_x y_k)$, with
no assumption on the table. *At most.* Let $(x_k, y_k)$ attain $C^*(r, p; d_x, \bar d_x)$ and $m_k = \min(x_k, y_k)$.
Give plane $k$ $2m_k + 1$ crossings, $x_k - m_k$ drop-offs and $y_k - m_k$ pick-ups, all at $x$. This is a role
configuration (as many drop-offs as pick-ups at $x$: $r - \sum_k m_k$) with $p + 2r = s$ landings and $\lambda_k = w_x
+ 2(d_x x_k + \bar d_x y_k)$. Lemma 2.3 schedules it at $\max_k \lambda_k$, and (N3) flies it. $\square$

*Rests on:* Lemma 3.3 (the two counts), Proposition 3.7(a) (a route between the hubs lasts at least $\Phi_0$), Lemma
5.5. *New:* the bound and the value. (a) is Lemma 3.5 of the note (the kind `relaxed`) with a weight per type of
segment; it does not need Theorem 5.12, and for a single city (b) gives the least makespan without it.

**Theorem 2.6 (the fastest makespan in a bracket).** Assume (T) and $1 \le p \le t$. Then
$$L \;:=\; \Phi_0 + 2\max\Big(\Big\lceil \frac{r\,\Phi_0}{p}\Big\rceil,\ C^*(r, p; d_{\min}, \bar d_{\min})\Big)
\;\le\; M^* \;\le\; M^*_{\rm NS} \;\le\; U \;:=\; \min_x M_x(t, p) \;\le\; \Big(2\Big\lceil \frac tp\Big\rceil -
1\Big)\Phi_0 .$$

* (a) If $p$ divides $t$, then $L = U$: $M^* = (2t/p - 1)\Phi_0$.
* (b) If some city $x$ is closest to both hubs, $d_x = d_{\min}$ and $\bar d_x = \bar d_{\min}$, then $L = U$: $M^* =
  w_x + 2C^*(r, p; d_x, \bar d_x)$. An instance without crossed pair has such a city.
* (c) In general $L = U$ iff some city $x$ has $(w_x - \Phi_0)/2 + C^*(r, p; d_x, \bar d_x) = \max(\lceil
  r\Phi_0/p\rceil,\ C^*(r, p; d_{\min}, \bar d_{\min}))$.
* (d) For a city $x_0$ with $w_{x_0} = \Phi_0$, $\alpha_0 = \min(d_{x_0}, \bar d_{x_0})$ and $\beta_0 = \max(d_{x_0},
  \bar d_{x_0})$: $U - L \le 2\max\big(\beta_0\lceil r/p\rceil - \lceil r\Phi_0/p\rceil,\ (1 - 1/p)\,\alpha_0\big)$.

*Proof.* $L \le M^*$ is Proposition 2.1 and Proposition 2.5(a). $M^* \le M^*_{\rm NS}$ as $F \le F_{\rm NS}$ (Lemma
1.2). The template of Proposition 2.5(b) is the template of a scheduled configuration with $s$ landings, so
$M^*_{\rm NS} \le M_x(t, p)$ for every $x$. For $x_0$, $C^* \le \Phi_0\lceil r/p\rceil$ by Lemma 2.4(d), and $\lceil
r/p\rceil = \lceil t/p\rceil - 1$. (a) $p$ divides $r$, so $L \ge \Phi_0 + 2r\Phi_0/p$ and, by Lemma 2.4(b),
$M_{x_0}(t, p) = \Phi_0 + 2(r/p)\Phi_0$. (b) For every city $y$, $w_y \ge d_{\min} + \bar d_{\min} = w_x$, so $\Phi_0
= w_x$ and $L \ge M_x(t, p) \ge U$. In an instance without crossed pair, take $x$ with the least $\bar d_x$ and, among
those, the least $d_x$. If some $y$ had $d_y < d_x$, then, $y$ and $x$ not being crossed, $\bar d_y \le \bar d_x$, so
$y$ has the least $\bar d$ too, against the choice of $x$. (c) restates $L = U$. (d) By Lemma 2.4(d), $C^*(r, p;
d_{x_0}, \bar d_{x_0}) \le \max(\beta_0\lceil r/p\rceil, \lfloor (r\Phi_0 + (p - 1)\alpha_0)/p\rfloor)$, and $\lfloor u
+ v\rfloor - \lceil u\rceil \le v$. $\square$

*Rests on:* Propositions 2.1, 2.5, Lemma 2.4, Lemma 1.2. For (b), Theorem 5.12 of the note is not needed.

So the fastest makespan is known exactly when $p \mid t$, whatever the cities, and when a city is closest to both
hubs, whatever $t$ and $p$; in the other cases $M^*_{\rm NS}$, which the solver computes, lies within the stated
width of $L$. By (c) and Lemma 2.4, with a symmetric fastest city ($d_{x_0} = \bar d_{x_0} = \Phi_0/2$) the bracket
closes when $p$ divides $2t$. Theorem 7.2 adds a third lower bound for $t > p$, the return bound $B$, which is not a
function of $(t, p)$.

**Corollary 2.7 (the ratio).** Assume (T) and $\Phi_0 > 0$, and let $\tau = t/p$ not be an integer, $k = \lfloor\tau\rfloor$, and
$\theta = \alpha_0/\Phi_0 \in [0, 1/2]$ for a city $x_0$ with $w_{x_0} = \Phi_0$ (its *asymmetry*: $\theta = 1/2$ iff
$d_{x_0} = \bar d_{x_0}$). Then
$$\frac{M^*_{\rm NS}}{M^*} \;\le\; \frac{U}{L} \;\le\; \frac{1 + 2\min\big(k,\ \max(k(1 - \theta),\ \tau - 1 +
\theta)\big)}{2\tau - 1} \;\le\; \frac{2k + 1}{2\tau - 1} \;<\; 3,$$
and for $1 < \tau < 2$
$$\frac{U}{L} \;\le\; \frac{1 + 2\min\big(1,\ \max(1 - \theta,\ \theta\lceil (\tau - 1)/(2 - \tau)\rceil)\big)}{2\tau -
1}.$$

*Proof.* $L \ge \Phi_0 + 2r\Phi_0/p = (2\tau - 1)\Phi_0$, and $U \le \Phi_0 + 2C^*(r, p; d_{x_0}, \bar d_{x_0})$ with
$\lceil r/p\rceil = k$, $r/p = \tau - 1$, $\beta_0 = (1 - \theta)\Phi_0$; Lemma 2.4(d) gives the first form and Lemma
2.4(c), with $r/(p - r) = (\tau - 1)/(2 - \tau)$, the second. $\square$

| $t/p$ | proved bound on $U/L$ | with $d_{x_0} = \bar d_{x_0}$ |
|---|---|---|
| an integer | 1 | 1 |
| $1 + 1/p$ ($t = p + 1$, $p \ge 2$) | $(3 - 2\theta)/(1 + 2/p)$ | $2p/(p + 2)$ |
| in $(1, 3/2]$ | $(3 - 2\theta)/(2\tau - 1)$ | $2/(2\tau - 1)$ |
| in $(3/2, 2)$ | $\le 3/(2\tau - 1) < 3/2$ | $3/(2\tau - 1)$ |
| in $(k, k + 1)$, $k \ge 2$ | $\le (2k + 1)/(2\tau - 1) < (2k + 1)/(2k - 1) \le 5/3$ | — |

**Example 2.8 (the bound 3 is approached, and the lower end is then the loose one).** Take the line with two cities
at 1 and $\Phi_0 - 1$: $d = (1, \Phi_0 - 1)$, $\bar d = (\Phi_0 - 1, 1)$, $d_c(1, 2) = \Phi_0 - 2$, $\Phi_0 \ge 4$,
and $t = p + 1$, $p \ge 3$. Then $L = \Phi_0 + 2\max(\lceil \Phi_0/p\rceil, 1)$ and $M^*_{\rm NS} = U = 3\Phi_0 - 2$:
$U$ by Lemma 2.4(c), $C^* = \beta_0 = \Phi_0 - 1$; and a scheduled configuration with $p + 2$ landings has a plane
with three crossings, of role load at least $3\Phi_0$, or one link, at a city $z$, whose pick-up and whose drop-off
give a role load of at least $\Phi_0 + 2\max(d_z, \bar d_z) = 3\Phi_0 - 2$. So $U/L \to 3$ as $p$ and $\Phi_0/p$
grow. The least makespan is $3\Phi_0
- 4$, the return bound of Theorem 7.2 on the route $C_G \to 2 \to 1 \to C_I$ (Corollary 7.4); for $\Phi_0 = 4$ and $p
= 2$ this is Example 5.10 of the note, with $M^* = 8$. So on this family the ratio is used up by the lower end $L$,
and for $\Phi_0 \ge 5$ neither end of Theorem 2.6 is the least makespan (for $\Phi_0 = 4$ and $p = 3$, $L = 8 =
M^*$).

## 3. Exact cases for every instance

**Theorem 3.1 ($t = p$: the whole front).** Assume (H). For every $t \ge p \ge 1$ and every $M$, $F(M) \ge
t\,\gamma_w(M)$. If $t = p$, then $F(M) = t\,\gamma_w(M)$: the front is the set of the minimal points among the $(t\,
c_x, w_x)$, every point is attained by planes that each carry one passenger through one city, and central flights do
not change it.

*Proof.* Let a feasible plan have makespan at most $M$. The legs that carry a passenger form, in some order, a route
from $C_I$ at time 0 whose last leg arrives in $C_G$ (Definition 1.2 of the note); its durations add up to at most
$M$, and by (N5) one of these legs lands in a city $y$ with $w_y \le M$. A leg carries at most one passenger, so these
are $t$ different legs, and the plan costs at least $t\,\gamma_w(M)$. If $t = p$ and $w_x \le M$, the partition of
$t$ landings at $x$ into $p$ groups of one is flown, by (N6), by a plan of cost $t\,c_x$ and makespan $w_x$. $\square$

*Rests on:* Lemma 5.15(a), Theorem 5.17(a). *New:* the statement; (T) and alignment are not needed, and $n$ plays no
role.

**Theorem 3.2 ($p$ divides $t$: the fastest point).** Assume (T), $d_x \ge 1$ and $\bar d_x \ge 1$ for every city,
and $t = qp$. The fastest point of the front is
$$\big((2t - p)\,c_0,\ (2q - 1)\Phi_0\big),\qquad c_0 = \min\{c_x : w_x = \Phi_0\}.$$

*Proof.* $M^* = (2q - 1)\Phi_0$ by Theorem 2.6(a). Take a feasible plan with this makespan and a potential $(\varphi,
\Phi_0)$, and let $R_k$ and $B_k$ be the rises and the falls of the legs of plane $k$, as in the proof of Proposition
3.7 of the note: $R_k = \Phi_0 + B_k$, $R_k + B_k \le M^*$ since a leg rises or falls by at most its duration, and
$\sum_k R_k \ge t\,\Phi_0$. So $R_k \le (M^* + \Phi_0)/2 = q\Phi_0$ for every $k$, with sum at least $pq\Phi_0$: every
$R_k = q\Phi_0$, every $B_k = (q - 1)\Phi_0$, and $R_k + B_k = M^*$. Hence every leg rises or falls by exactly its
duration, for each of the two potentials of (N2). A leg $C_I \to x$ lasts $d_x$ and rises by $\Phi_0 - \min(\bar d_x,
\Phi_0)$ for the second potential; as $d_x \ge 1$, this gives $\bar d_x < \Phi_0$ and $d_x + \bar d_x = \Phi_0$. A leg
$C_G \to x$ lasts $\bar d_x$ and falls by $\Phi_0 - \min(d_x, \Phi_0)$ for the first; as $\bar d_x \ge 1$, again $w_x
= \Phi_0$. So the first leg of every segment lands in a city with $w_x = \Phi_0$; these are at least $s$ different
legs (Lemma 1.3), and the plan costs at least $s\,c_0$. The plain visits of (N6) at a city with $w_x = \Phi_0$ and
$c_x = c_0$, $2q - 1$ per plane, cost $s\,c_0$ and end at $(2q - 1)\Phi_0$. $\square$

*Rests on:* Proposition 3.7 (its proof, read in the case of equality), Lemma 3.3, Theorem 5.17(a). *New:* the cost at
the fastest makespan. The hypothesis on the hub durations is used by this proof only: the reviewer has an argument
without it (§11), which is not included. When $p$ does not divide $t$ the cost at $M^*$ is not known in general, nor $M^*$ itself.

**Remark 3.3 (one plane).** For $p = 1$ and under (H), Corollary 5.18 of the note gives the whole front, crossed
pairs or not: the minimal points of $(c(X), w(X))$ over the multisets of $2t - 1$ landings. Theorems 3.1 and 3.2 agree
with it where they apply.

## 4. The cheap end and the envelope

**Theorem 4.1 (central flights pay only above $C_\times$).** Assume (T) and $p \le t$, and let
$$C_\times = (s - 1)\,c_{\min} + \min\{c_x + c_y : x, y \text{ crossed}\},$$
$\infty$ if no two cities are crossed. Then, for every $M$,
$$\min\big(F_{\rm NS}(M),\ C_\times\big) \;\le\; F(M) \;\le\; F_{\rm NS}(M).$$
So $F(M) = F_{\rm NS}(M)$ whenever $F_{\rm NS}(M) \le C_\times$; a feasible plan that costs less than every plan
without central flight of its makespan lands in the two cities of a crossed pair, at least $s + 1$ times in all, and
costs at least $C_\times$; and the two fronts have the same points of cost less than $C_\times$.

*Proof.* $F \le F_{\rm NS}$ by Lemma 1.2. Let a feasible plan have makespan at most $M$ and cost $C' < C_\times$. If
it has no central flight, $F_{\rm NS}(M) \le C'$ by Lemma 1.2. Otherwise at least $s + 1$ of its legs land in central
cities (Lemma 1.3). If it landed in two crossed cities $x$ and $y$, it would cost at least $c_x + c_y + (s -
1)c_{\min} \ge C_\times$. So no two of its cities are crossed, and Lemma 1.4 and (N3) give a plan without central
flight of makespan at most $M$ and cost at most $C'$: again $F_{\rm NS}(M) \le C'$. Hence $F(M) < C_\times$ implies
$F_{\rm NS}(M) \le F(M)$. For the fronts: if $(C, M)$ is a front point of one of the two functions and $C <
C_\times$, then $F(M) = F_{\rm NS}(M) = C$; if it is a point of $F$, $F_{\rm NS}(M - 1) \ge F(M - 1) > C$; if it is a
point of $F_{\rm NS}$, $F(M - 1) \ge \min(F_{\rm NS}(M - 1), C_\times) > C$. $\square$

*Rests on:* Theorem 5.12 (through Lemma 1.4), Theorem 5.3 and Lemma 5.5 (through Lemma 1.2), Lemma 3.3. *New:* the
statement. For an instance without crossed pair it is Corollary 5.13(b) of the note.

This is where $n$ enters: through the crossed pairs only, and through the cheapest of them. On the instance of
Example 5.10 of the note ($c = (6, 1)$, $t = 3$, $p = 2$, $s = 4$), $C_\times = 3 + 7 = 10$; the front is $(15, 8)$,
$(4, 10)$ and the front without central flight is $(4, 10)$.

**Corollary 4.2 (the cheapest point).** $\min F = s\,c_{\min}$ for every central table. Assume that $c_{\min} > 0$,
or (T) and that no two crossed cities both cost 0. Then $M_{\rm cheap} = M^{\rm NS}_{\rm cheap}$: the cheapest point
of the front is $(s\,c_{\min}, M^{\rm NS}_{\rm cheap})$, where $M^{\rm NS}_{\rm cheap}$ is the least $M_{\rm tmpl}(S)$
over the valid scheduled configurations with $s$ landings, all in cities of cost $c_{\min}$. If one city $z$ has that
cost, $M_{\rm cheap} = w_z + 2C^*(r, p; d_z, \bar d_z)$.

*Proof.* A plan costs at least $s\,c_{\min}$ (N9), and $s$ plain visits at a cheapest city cost that (N6). If
$c_{\min} > 0$, a plan of cost $s\,c_{\min}$ has exactly $s$ landings (Lemma 1.3), all in cities of cost $c_{\min}$,
and no central flight; Lemma 1.2 gives a scheduled configuration with its landings and a template value at most its
makespan. Under the other assumption, $c_x + c_y > c_{\min}$ for every crossed pair, so $C_\times > s\,c_{\min}$, and
by Theorem 4.1 $F(M) = s\,c_{\min}$ iff $F_{\rm NS}(M) = s\,c_{\min}$; a scheduled configuration of that cost has its
$s$ landings in cities of cost $c_{\min}$. For one city, Lemma 2.3 and Proposition 2.5(b). $\square$

When two crossed cities cost 0, the level $M_{\rm cheap}$ is the fastest makespan of the instance restricted to the
cities of cost 0, to which §2 applies.

**Proposition 4.3 (closed-form envelopes).** Assume (T) and $p \le t$, and let $\gamma_1(M) = \min\{c_x : M_x(t, p)
\le M\}$ and $\kappa = 2\lceil t/p\rceil - 1$. For every $M$,
$$t\,\gamma_w(M) + r\,\gamma_e(M) \;\le\; F(M) \;\le\; s\,\gamma_1(M),\qquad F(\kappa M) \;\le\; s\,\gamma_w(M) \;\le\;
\Big(2 - \frac pt\Big)\,F(M).$$

*Proof.* *Lower envelope.* As in Theorem 3.1, $t$ different legs land in cities with $w \le M$. At least $s$ legs land
in central cities (Lemma 1.3); each lies in a segment, which lasts at most $M$ and, by (N8), at least $2\min(d_z,
\bar d_z)$ for the city $z$ where the leg lands, so $c_z \ge \gamma_e(M)$; and $\gamma_w \ge \gamma_e$. *Upper
envelope.* The template of Proposition 2.5(b) at $x$ costs $s\,c_x$ and ends at $M_x(t, p)$. *Stretch.* $M_x(t, p) \le
\kappa\,w_x$ (Lemma 2.4(d)), so $\gamma_1(\kappa M) \le \gamma_w(M)$, and $F(M) \ge t\,\gamma_w(M)$. $\square$

*Rests on:* Lemma 5.15(a), the hub times of Theorem 5.12, Lemma 3.3, Lemma 5.5. *New:* the statement.

So the front of every instance lies in a band: stretching the makespan by $\kappa \le 2t/p + 1$ and the cost by less
than 2 turns any plan into visits of one city. Together, for every $M$:
$$\max\big(s\,c_{\min},\ t\,\gamma_w(M) + r\,\gamma_e(M),\ \min(F_{\rm NS}(M), C_\times)\big) \;\le\; F(M) \;\le\;
F_{\rm NS}(M) \;\le\; s\,\gamma_1(M),$$
with $F(M) = \infty$ for $M < L$ (Theorem 2.6) and, when $t > p$ and every flight lasts at least 1, for $M < B$
(Theorem 7.2), and $F(M) = F_{\rm NS}(M) = s\,c_{\min}$ for $M \ge M^{\rm NS}_{\rm cheap}$. The gap bounds of the note that hold under (T) (Lemma 3.5, the
price bound of Proposition 3.8) tighten the left side instance by instance; they are not closed forms.

**Example 4.4 ($p$ divides $t$, and central flights pay between the two ends).** Five cities, $d = (5, 3, 4, 1, 5)$,
$\bar d = (1, 5, 2, 3, 3)$, $c = (9, 0, 9, 9, 3)$, the central table
$$d_c = \begin{pmatrix} 0 & 4 & 1 & 4 & 2\\ 4 & 0 & 3 & 2 & 2\\ 1 & 3 & 0 & 3 & 1\\ 4 & 2 & 3 & 0 & 4\\ 2 & 2 & 1 & 4 &
0 \end{pmatrix},$$
which satisfies (AΔ), $t = 4$ and $p = 2$, so $s = 6$, $\Phi_0 = 4$ (city 4) and $C_\times = 3$ (cities 2 and 5 are
crossed). The front of all plans is $(54, 12)$, $(45, 14)$, $(36, 16)$, $(27, 18)$, $(18, 20)$, $(15, 22)$, $(0, 24)$,
and the front without central flight is the same without $(15, 22)$ (computed: the flow model, `guarantee_checks.py
examples`). The plan of cost 15 and makespan 22 lands seven times:

* plane 1: $C_I \to 2$ [0, 3] with passenger 1, left in 2; $2 \to C_I$ [3, 6]; $C_I \to 2$ [6, 9] with passenger 2,
  left in 2; $2 \to C_I$ [9, 12]; $C_I \to 4$ [12, 13] and $4 \to C_G$ [13, 16] with passenger 3; $C_G \to 5$ [16, 19];
  $5 \to C_G$ [19, 22] with passenger 4;
* plane 2: $C_I \to 5$ [0, 5] with passenger 4, left in 5; $5 \to 2$ [5, 7], empty; $2 \to C_G$ [7, 12] with passenger
  1; $C_G \to 2$ [12, 17]; $2 \to C_G$ [17, 22] with passenger 2.

Theorems 3.2 and 4.1 and Corollary 4.2 give the points $(54, 12)$ and $(0, 24)$ and nothing in between, and that is
all that can be said in general: in a cell where $p$ divides $t$ the front between its two ends need not be that of
the plans without central flight. On small instances this is rare (§9, `divisible`: the two fronts are the same on the 600 cases of 150 instances with at most four cities); the fractional
relaxation, which sees every multiple of $(t, p)$ at once, finds it on 3 of 200 instances (`divisiblelp`), as the
scaling principle of §15 of the general paper predicts. This instance was found that way.

## 5. What is guaranteed for $(n, p, t)$

Every row holds for every instance under its hypotheses, for every number $n$ of cities unless $n$ appears. "Exact"
means: equal to a closed form, to the front of the odd partitions (which Theorem 6.11 of the note computes with a
verified function), to the front $F_{\rm NS}$ of the scheduled configurations (which `zeno` brackets, and certifies
when its bounds close), or, in the last row, to the Pareto set of the run configurations. A bracket gives its two
ends. "Cheapest point exact" is under the hypothesis of Corollary 4.2: $c_{\min} > 0$, or no two crossed cities both
of cost 0. The rows that use $B$ need every flight between two different locations to last at least 1.

| Cell | Hypotheses | Guaranteed | Source |
|---|---|---|---|
| $p = 1$, any $t$ | (H) | whole front exact: minimal $(c(X), w(X))$ over the multisets of $2t - 1$ landings | Corollary 5.18 of the note (machine-checked) |
| $t = p$ | (H) | whole front exact: $F(M) = t\,\gamma_w(M)$, at most $n$ points | Theorem 3.1 |
| no crossed pair (always if $n = 1$), any $t \ge p$ | (T) | whole front exact: $F = F_{\rm NS}$ (Theorem 5.12 of the note, machine-checked); fastest makespan $w_x + 2C^*(r, p; d_x, \bar d_x)$ at the city closest to both hubs | Theorem 2.6(b) for the closed form |
| crossed pairs, $p \mid t$, $t \ge 2p$ | (T), hub durations $\ge 1$ | fastest point exact: $((2t - p)c_0, (2t/p - 1)\Phi_0)$; cheapest point exact; front exact below $C_\times$; elsewhere the envelope of §4, and central flights can pay there (Example 4.4) | Theorems 3.2, 4.1, Corollary 4.2, Proposition 4.3 |
| crossed pairs, $p \nmid t$ | (T) | fastest makespan in $[\max(L, B), M^*_{\rm NS}]$, with $M^*_{\rm NS}/L \le (2\lceil t/p\rceil - 1)/(2t/p - 1)$ and the forms of Corollary 2.7; exact if a city is closest to both hubs; cheapest point exact; front exact below $C_\times$; elsewhere the envelope | Theorems 2.6, 4.1, 7.2, Corollaries 2.7, 4.2 |
| $t = p + 1$, $p \ge n + 1$ | (T), flights $\ge 1$ | fastest makespan exact: the return bound $B$ | Corollary 7.4 |
| $t = p + 1$, any $p$ | (AΔ), flights $\ge 1$ | whole front exact: the Pareto set of the run configurations, a finite list with closed-form makespans; for $p \ge 2$, fastest makespan in $[\max(B, W^+), B_p]$, and equal to $B$ when a best return route has at most $p$ flights | Theorem 7.7, Theorem 7.2, Proposition 7.3 |

*What $n$ changes.* Nothing for $p = 1$, for $t = p$, or in the bounds $L$ and $U$ beyond the choice of the cities
that attain $\Phi_0$, $d_{\min}$, $\bar d_{\min}$ and $\min_x M_x$. Otherwise $n$ acts through the crossed pairs: with
none the front is exact; with some, the front is exact below $C_\times$, which only the cheapest crossed pair moves.
For $t = p + 1$ it acts through the return routes: they have at most $n + 1$ flights, so $n + 1$ planes always
suffice for the return bound to be exact, and their number, which grows like $n!$, is the size of the list of
Theorem 7.7.

*Where the bracket of the fastest makespan closes* (Theorem 2.6): for every instance when $p \mid t$; for every $(t,
p)$ when a city is closest to both hubs; otherwise when the arithmetic of Theorem 2.6(c) allows, for instance $p \mid
2t$ with a symmetric fastest city. Its worst ratio is 1 for $t/p$ an integer and less than $(2k + 1)/(2k - 1)$ for $k
< t/p < k + 1$: 3, 5/3, 7/5, … (Corollary 2.7), the first approached (Example 2.8).

## 6. What `zeno` reports and certifies today

Read from `src/zeno/` and from runs of the binary built from it (`zeno front -d FILE -n N -t T -p P --certificate
CERT`, then `zeno check CERT`). This section was first written for the solver at commit `99a93d3`. Four changes have
been made to the solver since, and the section now describes it with them:

- with one plane and a table that satisfies (H), `zeno front` returns the front of Corollary 5.18 of the note, exact,
  with a certificate of the kind `odd` under the assumption `H` (pull request #164; Theorem 8.11 of the note);
- with $t = p + 1$ and two planes or more, it builds the run configurations of §7, plans that may fly between central
  cities, and a certificate lists the central flights that its plans fly (#167; Theorem 8.12 of the note);
- the prices of the price bound come from a linear program, whose optimum is the best bound that prices give at the
  level (#171);
- that program is solved again on the instance's own central table for the gaps and the fastest point that the least
  table leaves open, and the certificate then lists the central flights that the bound relies on (the kind
  `price-central`; Theorem 8.13 of the note).

For a non-symmetric instance `zeno` prints achieved points, which are simulated plans, without central flight but for
the run configurations, and says which of them it certifies. For a table that satisfies (T) and has a crossed pair,
the bounds that count are lemma R (Lemma 3.5 of the note, kind `relaxed`), the work bound (`fastest work`, with $W =
\lceil s\Phi/p\rceil$) and the price bound, under the assumption `T` of the certificate (Theorems 8.9, 8.10 and 8.13
of the note): the kind `price` is verified on the least central table that (T) allows, and holds for every table under
(T); the kind `price-central` is verified on the central flights that the certificate lists, and holds for the tables
under (T) that agree with them, among which is the instance's. With one plane the kind `odd` certifies the whole
front. The bounds `roles`, `lagrangian`, `balanced` and `search` are computed and reported as needing (A1-NS), or (T)
and aligned durations.

**Example 6.1.** $d = (1, 3, 5)$, $\bar d = (5, 6, 3)$, $d_c(1, 2) = 2$, $d_c(1, 3) = 5$, $d_c(2, 3) = 3$ (the instance
of Proposition 15.3 of the general paper; (AΔ) holds; cities 1 and 3, and 2 and 3, are crossed), with $c = (9, 4, 1)$.
The true fronts are those of the flow model (`guarantee_checks.py examples`).

| $(t, p)$ | `zeno front` | True front | This paper |
|---|---|---|---|
| $(2, 2)$, $(3, 3)$ | $(18, 6)$, $(2, 8)$ and $(27, 6)$, $(3, 8)$: "the front is exact, assuming T"; `fastest work`, the gap by `price` with no price; certificate accepted | the same | Theorem 3.1 |
| $(4, 2)$ | $(54, 18)$, $(38, 20)$, $(22, 22)$, $(6, 24)$: exact, assuming T; `fastest work`, three gaps by `price`; certificate accepted | the same | Theorem 3.2 gives $(54, 18)$, Corollary 4.2 gives $(6, 24)$ |
| $(3, 2)$ | $(12, 16)$, $(4, 18)$: "a bracket"; fastest makespan not certified (no plan is faster than 12); the gap by `price`; no certificate | $(29, 15)$, $(12, 16)$, $(4, 18)$ | $L = 12$, $B = 14$, $M^*_{\rm NS} = 16$: $M^* \in [14, 16]$; $C_\times = 3 + 5 = 8$: Corollary 4.2 gives $(4, 18)$, and a plan of makespan below 18 costs at least 8; $(12, 16)$ is above $C_\times$; the run configurations (§7) give the three points |
| $(3, 1)$ | six points from $(45, 30)$ to $(5, 40)$: "a bracket", three of five gaps by `price`, two "closed by the roles bound, which needs (A1-NS), or (T) and aligned durations"; no certificate. `zeno front --no-handover` prints the same six points, "exact (Theorem 5.17)" | the same six points | Corollary 5.18 of the note |

The column `zeno front` is that of commit `99a93d3`. Today its first two rows are unchanged, and the last two read as
follows. For $(3, 2)$, `zeno front` prints the three points of the true front, the first one by a run configuration
whose second plane flies $C_I \to 3 \to 1 \to C_G$, and reports "the front is exact, assuming T": the fastest point
by `price-central`, on the listed central flight between cities 1 and 3, which lasts 5 (on the least table that (T)
allows it lasts 4, and the linear program finds no prices that rule out makespan 14); the two gaps by `price`; both checkers accept the certificate,
which states the front for the central tables under (T) in which that flight lasts 5. For $(3, 1)$, `zeno front`
prints the six points and reports "the front is exact, assuming H": `fastest odd` and five gaps `odd`; certificate
accepted.

**A sample** (`guarantee_checks.py solver`). `zeno front --threads 1 --refine-seconds 10` on 60 crossed instances
under (AΔ), 20 of each of the families `chord`, `map` and `l1` of §9, with 2 to 4 cities and costs from 1 to 9,
against the front of the flow model (for $p = 1$, against `zeno front --no-handover`, exact by Corollary 5.18 of the
note). The table is that of the solver as it is now; the counts of the first version of this section, at commit
`99a93d3`, are in brackets where they differ. `zeno` never calls exact a front that is not the true one. The
achieved points are the front of $F_{\rm NS}$ on every instance of every cell but those with $t = p + 1$, where the
run configurations add points: there they are the front of $F_{\rm NS}$ on 50 instances for $(3, 2)$ and 32 for
$(4, 3)$, and the true front on all 60. The counts of certified gaps depend on the time limit of the refinement.

| $(t, p)$ | "the front is exact" | fastest makespan certified | gaps certified | achieved points are the true front |
|---|---|---|---|---|
| $(2, 2)$ | 60 | 60 | 28 of 28 | 60 |
| $(3, 3)$ | 60 | 60 | 28 of 28 | 60 |
| $(4, 2)$ | 56 [52] | 60 | 114 of 121 [109] | 60 |
| $(6, 3)$ | 51 [49] | 60 | 114 of 129 [107] | 60 |
| $(3, 2)$ | 56 [46] | 60 [51] | 99 of 103 [87 of 94] | 60 [50] |
| $(4, 3)$ | 58 [30] | 60 [33] | 125 of 127 [84 of 95] | 60 [32] |
| $(5, 3)$ | 54 [50] | 58 [54] | 111 of 118 [110] | 58 |
| $(5, 2)$ | 47 [32] | 58 [46] | 156 of 196 [126] | 57 |
| $(2, 1)$ | 60 [50] | 60 | 86 of 86 [65] | 60 |
| $(3, 1)$ | 60 [43] | 60 | 144 of 144 [79] | 60 |

So, on this sample: with $t = p$ the front is certified on every instance; with $p \mid t$ the fastest makespan is
certified on every instance and the whole front on 107 of 120, and the achieved points are the true front on all 120
(the uncertified gaps are gaps of the true front that no price bound closes; this is not a rule, Example 4.4); with
$p = 1$ the points are the true front on all 120 and are certified on all 120; with $t = p + 1$ and $p \ge 2$ the
achieved points are the true front on all 120 and are certified on 114; with $t \ge p + 2$, $p \nmid t$, the achieved
points are not the front on 5 of 120, where central flights pay, and the front is certified on 101.

| Guarantee | Reported today | Certified today | What would need a change |
|---|---|---|---|
| $t = p$, whole front (Theorem 3.1) | yes | yes, when the price search succeeds: the price bound with all prices 0 is $p\,\gamma_w(M)$, the bound of Theorem 3.1 (`fastest work`, gaps `price`, assumption `T`) | nothing in the theory; a closed-form kind would make the certificate independent of the search |
| $p \mid t$, fastest makespan (Theorem 2.6(a)) | yes | yes: `fastest work` | — |
| $p \mid t$, cost at the fastest point (Theorem 3.2) | yes (the first achieved point) | only through the next gap, when prices are found | a gap kind for the equality case of the work bound |
| $p = 1$, whole front (Corollary 5.18 of the note) | yes: under (H), `zeno front` returns the front of Theorem 6.11 of the note (`solveFrontNH`) | yes: the kind `odd` for the fastest point and every gap, assumption `H` (Theorem 8.11 of the note) | — |
| per-plane rounding $W^+$ (Proposition 2.1) | no: the bound printed is $W$ | no (`work` checks $M_1 = W$) | $W^+$ in `workBound` and in the kind `work`; the Lean statement exists (`Feasible.work_bound_div`) |
| segment bound (Proposition 2.5(a)); fastest makespan when a city is closest to both hubs (Theorem 2.6(b)) | the achieved point is $M^*_{\rm NS}$; the bound is not computed | only through `price` or `price-central`, when the linear program finds prices | a `fastest` kind with the segment bound |
| cheapest point (Corollary 4.2), front below $C_\times$ (Theorem 4.1) | the achieved points; the bounds that would certify them are computed and reported as not applicable | no | accept `roles`, `lagrangian`, `balanced`, `search` under `T` for a gap whose left cost is at most $C_\times$ (Theorem 4.1): for such a gap they bound every plan. The gap before the cheapest point is of this kind only if the point before it costs at most $C_\times$; Corollary 4.2 alone certifies the level of the cheapest point, not the cost before it (in Example 4.4 the points $(18, 20)$ and $(0, 24)$ are not consecutive) |
| return bound $B$ for $t > p$ (Theorem 7.2), plans with central flights, the front for $t = p + 1$ (Theorem 7.7) | for $t = p + 1$ and $p \ge 2$: the run configurations are achieved points, each a simulated plan, so `zeno` prints the front of Theorem 7.7 where its enumeration finishes; $B$ is not computed. For $t \ge p + 2$: every achieved point is a plan without central flight, so for a crossed instance `zeno` prints the front of $F_{\rm NS}$, an upper envelope | for $t = p + 1$: when lemma R, the work bound and the price bound (`price`, `price-central`) close the fastest point and every gap; the certificate lists the central flights that its plans fly and those that its bounds rely on, and states the front for the tables that agree with them (Theorems 8.12 and 8.13 of the note). Theorem 7.7 is not used: no bound, no certificate | a `fastest` kind for $B$; chain plans as achieved points for $t \ge p + 2$; Theorem 7.7 in Lean, to certify the front of $t = p + 1$ where no bound closes it |

This paper did not change the solver; the four changes listed at the head of this section came after it.

## 7. The first rung: $t = p + 1$

In this section every flight between two different locations lasts at least 1 and flights $x \to x$ are ignored (they
can be deleted from every plan: §1 of the flow paper). (T) and (AΔ) are assumed where stated; under (AΔ) every flight
is a shortest route (the flow paper, Lemma 2.1).

The *time-expanded network* $N_M$ and the flow model are those of §3 of the general paper: nodes $(a, \tau)$, $0 \le
\tau \le M$, waiting arcs $(a, \tau) \to (a, \tau + 1)$ and flight arcs $(a, \tau) \to (b, \tau + \mathrm{dur}(a, b))$;
$N_M$ has no cycle. The feasible plans of makespan at most $M$ correspond to the pairs $(Y, C)$ of integral flows from
$(C_I, 0)$ to $(C_G, M)$, $Y$ of value $p$ (the planes) and $C$ of value $t$ (the passengers), with $C \le Y$ on every
flight arc: a pair of flows decomposes into $p$ routes and $t$ journeys, and the landings of the plan are those of
$Y$. (Here a passenger may ride any flight; the general paper restricts $C$ to the flights that neither arrive in $C_I$
nor leave $C_G$, which loses no plan and is not needed below.)

**Lemma 7.1 (the return thread).** Let $Y$ be an integral flow of value $p$ in $N_M$ and let $H(Y)$ be the graph on
the nodes of $N_M$ with the flight arcs and the waiting arcs on which $Y \ge 1$, and the reverse $(a, \tau + 1) \to
(a, \tau)$ of every waiting arc. Some $C$ makes $(Y, C)$ a plan with $p + 1$ passengers iff $H(Y)$ has a path from
$(C_G, M)$ to $(C_I, 0)$. More precisely, for a path $P$ without repeated node, $C = Y - \chi_P$ is such a flow, where
$\chi_P$ is $1$ on the flight and waiting arcs of $P$, $-1$ on the waiting arcs that $P$ uses in reverse and 0
elsewhere; and for every plan $(Y, C)$ with $t = p + r$, $Y - C$ is the sum of the $\chi$ of $r$ such paths and of
closed walks of $H(Y)$.

*Proof.* Let $P$ be such a path. $\chi_P$ has divergence $-1$ at $(C_I, 0)$, $+1$ at $(C_G, M)$ and 0 elsewhere, so
$C = Y - \chi_P$ is an integral flow of value $p + 1$. On a flight arc of $P$, $Y \ge 1$ and $C = Y - 1 \ge 0$; on
the other flight arcs $C = Y$; on a waiting arc $C$ is $Y - 1 \ge 0$, $Y + 1$ or $Y$. So $0 \le C$, and $C \le Y$ on
the flight arcs. Conversely, let $(Y, C)$ be a plan with $t = p + r$ and $E = Y - C$. $E \ge 0$ on the flight arcs;
where $E \ge 1$ on an arc, $Y \ge 1$. Read $E$ as a nonnegative flow on $H(Y)$: $E$ on the flight arcs and on the
waiting arcs where it is positive, $-E$ on the reverse of the waiting arcs where it is negative. It has $r$ units
from $(C_G, M)$ to $(C_I, 0)$, and a nonnegative integral flow decomposes into $r$ paths and closed walks. $\square$

A reversed waiting arc is a passenger who waits without a plane, and a flight arc of $P$ an empty flight. $P$ is a
sequence of flights, the first out of $C_G$ and the last into $C_I$, each leaving where the previous one arrives,
either no later than that arrival (a passenger left by the later flight's plane waits there for the earlier flight's
plane), or later, with planes on the ground there in between. This is the *return thread*: with $r = 1$ the backward
flow is one path, besides closed walks of empty flights and waits, which Lemma 7.6 removes, and the forward flow $C$
is $t$ journeys.

**Theorem 7.2 (the return bound).** Assume (T). On the locations, give the flights the weights
$$\omega(C_G \to y) = \Phi_0 + 2\bar d_y,\qquad \omega(y \to x) = d_y + d_c(y, x) + \bar d_x,\qquad \omega(y \to C_I)
= 2d_y + \Phi_0,$$
and let $B$ be the least, over the sequences $y_1, \dots, y_{m-1}$ of distinct cities ($m \ge 2$; the *return routes*
$C_G \to y_1 \to \dots \to y_{m-1} \to C_I$), of the largest weight of their $m$ flights. Every feasible plan with $t
> p$ has makespan at least $B$. Moreover $\Phi_0 + 2\max(d_{\min}, \bar d_{\min}) \le B \le \Phi_0 + 2\min_x \max(d_x,
\bar d_x) \le 3\Phi_0$.

*Proof.* The first and the last flights of a route give the lower bound on $B$, and the routes with $m = 2$ the upper
one; $\max(d_x, \bar d_x) \le \Phi_0$ for a city with $w_x = \Phi_0$. By Lemma 7.1 the plan has a return thread $P$.
A flight arc $(a, \tau) \to (b, \tau + \delta)$ of $P$ has $Y \ge 1$, so it lies on a path of $N_M$ from $(C_I, 0)$ to
$(C_G, M)$: $\tau$ is at least the duration $D(a)$ of a shortest route from $C_I$ to $a$, and $M - \tau - \delta$ at
least the duration $\bar D(b)$ of a shortest route from $b$ to $C_G$. Under (T), $D(C_G) = \bar D(C_I) = \Phi_0$ (N2),
and for a city $y$
$$D(y) \ge D'(y) := \min(d_y,\ \Phi_0 + \bar d_y),\qquad \bar D(y) \ge \bar D'(y) := \min(\bar d_y,\ \Phi_0 + d_y):$$
along flights between cities $d$ and $\bar d$ change by at most the duration, so the part of a route to $y$ after its
last hub lasts at least $d_y$ if that hub is $C_I$ and at least $\bar d_y$ if it is $C_G$, which the route does not
reach before $\Phi_0$. With $D'(C_G) = \bar D'(C_I) = \Phi_0$, every flight of $P$ has
$$\omega'(a \to b) := D'(a) + \mathrm{dur}(a, b) + \bar D'(b) \;\le\; M.$$
The flight arcs of $P$, in order, form a walk from $C_G$ to $C_I$ on the locations. Cutting it at its last visit of
$C_G$, at its first later visit of $C_I$, and at the two visits of a repeated city, leaves a return route whose
flights are flights of the walk. It remains to see that a return route whose flights all have $\omega' \le M$ has $M
\ge B$. Call a city $y$ *short through $C_G$* if $\Phi_0 + \bar d_y < d_y$, and *short through $C_I$* if $\Phi_0 +
d_y < \bar d_y$. If the route has a flight that leaves a city short through $C_G$, let $y \to b$ be the last one. If
$b = C_I$, then $\omega'(y \to C_I) = 2\Phi_0 + \bar d_y + d_y \ge 3\Phi_0 \ge B$. Otherwise $b$ is a city $x$, and
$\omega'(C_G \to x) = \Phi_0 + \bar d_x + \bar D'(x) \le \Phi_0 + \bar d_y + d_c(y, x) + \bar D'(x) = \omega'(y \to
x)$ by (T): replace the beginning of the route by the flight $C_G \to x$. Now no flight leaves a city short through
$C_G$. If a flight arrives in a city short through $C_I$, let $a \to x$ be the first one. If $a = C_G$, then
$\omega'(C_G \to x) = 2\Phi_0 + \bar d_x + d_x \ge 3\Phi_0 \ge B$. Otherwise $a$ is a city $y$ with $D'(y) = d_y$, and
$\omega'(y \to C_I) = 2d_y + \Phi_0 \le d_y + d_c(y, x) + \Phi_0 + d_x = \omega'(y \to x)$ by (T): replace the end of
the route by the flight $y \to C_I$. On the route obtained $\omega' = \omega$ on every flight, so its largest weight,
at most $M$, is at least $B$. $\square$

*Rests on:* Lemma 7.1; the flow model is not machine-checked. *New:* the bound. It does not depend on $t$ or $p$, it
holds for fractional plans too (the same proof on a real flow $Y - C \ne 0$), and it is a bottleneck shortest path on
$n + 2$ locations. Under (AΔ), $D = d$ and $\bar D = \bar d$, and the second half of the proof is not needed. For an
instance without crossed pair, $B = \Phi_0 + 2\max(d_{\min}, \bar d_{\min})$, the least makespan for $t = p + 1 \ge 3$
(Theorem 2.6(b), Lemma 2.4(c)).

**Proposition 7.3 (chain plans).** Assume (T). Let $y_1, \dots, y_{m-1}$ be distinct cities, $2 \le m \le p$, and
$z$, $z'$, $x$ cities. Some feasible plan with $p$ planes and $p + 1$ passengers has makespan
$$\max\Big(w_z + 2\bar d_{y_1},\ \max_{1 \le i \le m - 2}\omega(y_i \to y_{i+1}),\ 2d_{y_{m-1}} + w_{z'},\ w_x\Big)$$
(without $w_x$ if $m = p$) and cost $c_z + c_{z'} + 2\sum_{i < m} c_{y_i} + (p - m)\,c_x$; it lands $p + m$ times.
Hence $M^*(p + 1, p) \le B_p$ for $p \ge 2$, where $B_p$ is the least largest weight over the return routes with at
most $p$ flights.

*Proof.* Plane 1 flies $C_I \to z \to C_G$ with a passenger, $C_G \to y_1$ empty, and $y_1 \to C_G$ with the
passenger $\sigma_1$. Plane $i$, $2 \le i \le m - 1$, flies $C_I \to y_{i-1}$ with $\sigma_{i-1}$, whom it leaves
there, $y_{i-1} \to y_i$ empty, and $y_i \to C_G$ with $\sigma_i$. Plane $m$ flies $C_I \to y_{m-1}$ with
$\sigma_{m-1}$, whom it leaves there, $y_{m-1} \to C_I$ empty, and $C_I \to z' \to C_G$ with a passenger. The other
planes fly $C_I \to x \to C_G$ with a passenger. Every leg leaves as soon as its plane arrives, except a leg out of
$y_i$ with $\sigma_i$, which waits for $\sigma_i$. The passenger $\sigma_i$ is in $y_i$ at $d_{y_i}$, on the first leg
of plane $i + 1$. Plane $i$ is there at $d_{y_{i-1}} + d_c(y_{i-1}, y_i) \ge d_{y_i}$ by (T), for $i \ge 2$, and ends
at $\omega(y_{i-1} \to y_i)$. Plane 1 ends at $\max(w_z + 2\bar d_{y_1}, w_{y_1})$, and $w_{y_1} \le \omega(y_1 \to
y_2)$ by (T) if $m \ge 3$, $w_{y_1} \le \max(w_z + 2\bar d_{y_1}, 2d_{y_1} + w_{z'})$ if $m = 2$. The passengers
number $2 + (m - 1) + (p - m)$. $\square$

For $m = 2$ this is the template of one link at $y_1$; for $m \ge 3$ the planes $2, \dots, m - 1$ each fly one central
flight, empty. No passenger rides a central flight.

**Corollary 7.4 (enough planes: the least makespan).** Assume (T), $t = p + 1$ and $p \ge 2$. Then $B \le M^* \le
B_p$, and $M^* = B$ as soon as some return route of largest weight $B$ has at most $p$ flights; in particular when
$p \ge n + 1$.

*Proof.* Theorem 7.2, and Proposition 7.3 with $z = z' = x$ a city with $w_x = \Phi_0$; a return route has at most $n
+ 1$ flights. $\square$

So for many planes the relays cost nothing in planes: each flight of the best return route goes to a plane of its own.
On a line with $n$ cities at the points $a_1 < \dots < a_n$ of $[0, L]$, $\omega(y \to x) = L + 2\max(a_y - a_x, 0)$,
$\omega(C_G \to y) = L + 2(L - a_y)$ and $\omega(y \to C_I) = L + 2a_y$, so $B = L + 2g$ with $g$ the largest gap
between consecutive points of $0, a_1, \dots, a_n, L$. The instances of Proposition 1.2 of the general paper ($L = k(k
+ 2)$, $2k$ cities, $p = k + 2$, $t = k + 3$) have $g = k$ and least makespan $L + 2k = B$, although every route of
largest weight $B$ passes through the $2k$ cities and has $2k + 1$ flights, more than $p$: there one plane flies
several flights of the route (the segment through $2k$ cities of that proposition), which Corollary 7.4 does not
cover and Theorem 7.7 does.

**Definition 7.5 (run configurations).** A *run configuration* for $p$ planes and $p + 1$ passengers consists of

* a return route $C_G = y_0 \to y_1 \to \dots \to y_{m-1} \to y_m = C_I$ through distinct cities, $m \ge 2$, with its
  flights $e_i = (y_{i-1} \to y_i)$, of durations $\ell_i$;
* a partition of $\{1, \dots, m\}$ into at most $p$ lists, the *blocks*: a block lists the flights of the route that
  one plane flies, in the order in which it flies them;
* a city for each time a block goes from $C_I$ to $C_G$ (a *connection*), and a city for each plane without block.

The plane of a block $(i_1, \dots, i_j)$ flies from $C_I$ to the origin of $e_{i_1}$, then $e_{i_1}$, then to the
origin of $e_{i_2}$, and so on, and after $e_{i_j}$ to $C_G$; "to" is nothing if it is already there, the direct
flight if there is one, and $C_I \to z \to C_G$ through the connection's city $z$ otherwise. A plane without block
flies $C_I \to x \to C_G$. A *timetable* gives every flight $e_i$ a departure $\mathrm{dep}_i$ such that the legs of
every block follow one another from time 0, and
$$\mathrm{dep}_{i+1} \;\le\; \mathrm{dep}_i + \ell_i \qquad (1 \le i < m).$$
The *makespan* of the configuration is the least latest arrival over its timetables ($\infty$ if it has none), and its
*cost* that of the landings of its planes.

(If a block has $e_i$ and then $e_{i+1}$, the plane flies them one after the other and $\mathrm{dep}_{i+1} =
\mathrm{dep}_i + \ell_i$.) The timetables are the solutions of a system of difference constraints, so the makespan is the largest weight of a
path in a graph on the flights of the route: a maximum of finitely many sums of durations, a closed form for each
configuration. The chain plans are the configurations with blocks of one flight, where it is the formula of
Proposition 7.3. The plan of Example 5.10 of the note is the configuration with the route $C_G \to 2 \to 1 \to C_I$,
the blocks $(e_3, e_1)$ and $(e_2)$, and the connection through city 2: makespan $\max(2d_1 + w_2 + 2\bar d_2,\ d_2 +
d_c(2, 1) + \bar d_1) = 8$. For given $n$ and $p$ there are finitely many run configurations.

**Lemma 7.6 (a thread that visits every location once).** Let $(Y, C)$ be a plan of makespan at most $M$ with $p$
planes and $p + 1$ passengers. There are an integral flow $Y'$ of value $p$ in $N_M$, with $Y' \le Y$ on every flight
arc, and a path $P'$ of $H(Y')$ from $(C_G, M)$ to $(C_I, 0)$ whose nodes at each location are consecutive on $P'$. So
the flights of $P'$, in order, form a return route through distinct cities, and $(Y', Y' - \chi_{P'})$ is a plan of
makespan at most $M$ whose landings form a sub-multiset of those of $(Y, C)$.

*Proof.* Among the pairs $(Y', P')$ of an integral flow of value $p$ with $Y' \le Y$ on the flight arcs and a path of
$H(Y')$ from $(C_G, M)$ to $(C_I, 0)$ without repeated node, take one with the fewest flight arcs of $Y'$, counted
with $Y'$, and then the fewest flight arcs of $P'$; the pair of $Y$ and a thread of $(Y, C)$ is one (Lemma 7.1).
Suppose that $P'$ passes $(y, \tau_1)$ and later $(y, \tau_2)$, with a flight arc in the part $Q$ of $P'$ between
them. If $\tau_2 \le \tau_1$, replace $Q$ by the reversed waiting arcs from $(y, \tau_1)$ to $(y, \tau_2)$: a walk of
$H(Y')$ with fewer flight arcs, which contains a path, a contradiction. If $\tau_2 > \tau_1$, let $W$ be the path of
waiting arcs from $(y, \tau_1)$ to $(y, \tau_2)$ and $Y'' = Y' - \chi_Q + \chi_W$. $\chi_Q$ and $\chi_W$ have the same
divergence, so $Y''$ is an integral flow of value $p$. It is nonnegative: $Y' \ge 1$ on the flight arcs and on the
forward waiting arcs of $Q$, and the other terms add. On the flight arcs $Y'' \le Y'$, with fewer of them, as $Q$ has
one. Replacing $Q$ by $W$ in $P'$ gives a walk of $H(Y'')$: on an arc of $W$, $Y'' \ge Y' - 1 + 1$ if $Q$ uses it
forward, where $Y' \ge 1$, and $Y'' \ge Y' + 1$ otherwise; the other arcs of $P'$ are not arcs of $Q$, and $Y'' \ge
Y'$ on them. It contains a path: a contradiction. So the nodes of $P'$ at each location are consecutive. A location is
then left by at most one flight of $P'$, so the flights of $P'$ form a walk from $C_G$ to $C_I$ that repeats no
location. The last claim is Lemma 7.1, and the landings of the plan are those of $Y'$. $\square$

In the second case the planes of the loop stay on the ground: the loop's flights were empty, and, when the walk
obtained is a path $P''$, $C = Y' - \chi_{P'} = Y'' - \chi_{P''}$ is the same passenger flow, on fewer flights. The proof does not use the central table.

**Theorem 7.7 (run configurations give the front for $t = p + 1$).** Let $t = p + 1$.

* (a) A run configuration with a timetable is flown by a feasible plan with its landings, hence its cost, and the
  latest arrival of the timetable as makespan.
* (b) Assume (AΔ). Every feasible plan of makespan at most $M$ is weakly dominated by the plan of a run configuration
  that has a timetable of makespan at most $M$ and whose landings form a sub-multiset of the plan's.

So, under (AΔ), $F(M)$ is the least cost of a run configuration of makespan at most $M$: the front for $t = p + 1$ is
the Pareto set of a finite list of configurations with closed-form makespans, and $M^*$ is the least of these
makespans.

*Proof.* (a) The routes and the timetable give a plane flow $Y$ (a plane waits wherever it is early, and in $C_G$ at
the end). The path that waits back from $(C_G, M)$ to $(C_G, \mathrm{dep}_1)$, flies $e_1$, waits back in $y_1$ from
$\mathrm{dep}_1 + \ell_1$ to $\mathrm{dep}_2$, flies $e_2$, and so on, and waits back in $C_I$ to time 0, is a path of
$H(Y)$ without repeated node, the cities being distinct. Lemma 7.1 gives the passengers.

(b) By Lemma 7.6 we may take the plan's $Y$ and a thread $P$ whose nodes at each location are consecutive. The *runs*
of $P$ are its maximal sub-paths of flight arcs and forward waiting arcs, $R_1, \dots, R_q$ in the order of $P$, with
$R_i$ from $(u_i, \mathrm{dep}_i)$ to $(v_i, \mathrm{arr}_i)$. Each contains a flight arc: a run of forward waits alone would lie between two waits back at one location, and $P$
repeats no node; and $P$ neither begins nor ends with a forward arc, as no arc leaves $(C_G, M)$ or enters $(C_I,
0)$ forward, flights lasting at least 1. So $u_1
= C_G$, $v_q = C_I$, $v_i = u_{i+1}$, the locations $u_1, v_1, \dots, v_q$ are distinct, and consecutive runs are
separated by reversed waiting arcs: $\mathrm{dep}_{i+1} < \mathrm{arr}_i$.

*Step 1: each run on one plane.* The runs are disjoint paths on which $Y \ge 1$. Replace in $Y$ every run by one arc
from its first node to its last; the result is a flow of value $p$ on a graph without cycle, a sum of $p$ paths, and
putting the runs back gives $p$ routes each of which contains every run it meets.

*Step 2: direct flights.* Give every plane a new route. If its old route contains runs, it flies from $C_I$ to the
origin $u_i$ of the first of them and waits there; it flies the flight $u_i \to v_i$ so as to arrive at
$\mathrm{arr}_i$; it leaves at $\mathrm{arr}_i$ for the origin of its next run and waits there; and so on; after its
last run it flies to $C_G$. Here "flies from $a$ to $b$" is nothing if $a = b$, the direct flight if there is one, and
$a \to z \to b$ if $a$ and $b$ are the two hubs, through a city $z$ of a segment of the old route between these two
points that joins the two hubs. In the same way a run from $C_G$ to $C_I$, which is then the only run, is flown as
$C_G \to z \to C_I$ through a city $z$ of the run, arriving at $\mathrm{arr}_1$. A plane without run flies $C_I \to z
\to C_G$ through a city $z$ of a segment of type $A$ of its old route. *Times.* Under (AΔ) a direct flight is a
shortest route, and a segment between the two hubs that lands in $z$ lasts at least $d_z + \bar d_z$ (N8). So, along
its new route, the plane reaches every origin $u_i$ no later than on its old route, hence by $\mathrm{dep}_i$; its
flight $u_i \to v_i$ leaves no earlier than $\mathrm{dep}_i$, as the run lasted at least as long as the flight; and it
reaches $C_G$ by $M$. *Landings.* The landings of the new route are landings of different legs of the old one: the leg
by which the old route reached $u_i$, the last leg of $R_i$ that lands in $v_i$, and a leg that lands in $z$.
*Thread.* Let $Y'$ be the new plane flow. Follow the new flights of the runs in the order of $P$; from $(v_i,
\mathrm{arr}_i)$ wait back to the departure of the new flight of $R_{i+1}$ if it is no later than $\mathrm{arr}_i$, and
forward to it otherwise, on arcs where $Y' \ge 1$ since the plane of $R_{i+1}$ is at $u_{i+1}$ from
$\mathrm{dep}_{i+1} < \mathrm{arr}_i$ until that departure. This is a path of $H(Y')$ from $(C_G, M)$ to $(C_I, 0)$
whose nodes at each location are consecutive, and Lemma 7.1 makes $Y'$ a plan, of makespan at most $M$, with landings
among the old ones.

*Step 3: iterate.* If every new flight leaves earlier than the previous one arrives, the runs of the new thread are
the new flights, each one direct flight, or $C_G \to z \to C_I$ on one plane: the plan is that of the run
configuration on the route of these flights, with the blocks given by the planes and the departures as timetable.
Otherwise two consecutive new flights are in one run, the new thread has fewer runs than the old one, and Steps 1 and
2 are applied to it; its cities are among the old ones, so they stay distinct. The number of runs decreases, so this
stops. Inside a run $C_G \to z \to C_I$ the plane may wait in $z$; if it leaves $C_G$ later instead, it does not, and
the thread waits back in $C_G$ that much longer. $\square$

*Rests on:* the flow model, Lemmas 7.1 and 7.6, (N8). *New:* all of it. Like the rest of §7 it is proved on paper
only; the key step, Lemma 7.6, was found by the reviewer (§11).

**What is proved, and what is not.** For $t = p + 1$ under (AΔ) the front is that of the run configurations, and the
least makespan is their least makespan: $B$ when a best return route has at most $p$ flights (Corollary 7.4, under (T)
alone), and otherwise, for $p \ge 2$, a value in $[\max(B, W^+), B_p]$ (the segment bound is at most $B$ here) for which no
formula simpler than the list is known; for $p = 1$ it is $3\Phi_0$. The list is
finite but long: the return routes are the sequences of distinct cities, and the blocks the partitions of their
flights into ordered lists. Theorem 7.7 does not say that few flights per plane suffice: with $p \le n$ a plane may
fly several flights of the route, as in Example 5.10 of the note. Under (T) alone part (b) is not proved: a direct
flight need not be a shortest route.

**What the data say** (§9; computations on samples, with $n \le 4$; they check Theorem 7.7 and do not prove it).

* *Least makespans.* On 540 instances of nine families and $p = 1, \dots, 5$ (2,700 cases), the least makespan of the
  flow model is the least makespan of a run configuration at every case. It is $B$ at 1,836 of them (282, 483, 531 and
  540 of 540 for $p = 2, 3, 4, 5$) and above $B$ at the others, all with $p \le n$; it is below $B_p$, so that some
  plane flies several flights of the route, at 124; it is below the least makespan without central flight at 970.
* *Fronts with costs.* On 360 instances with costs from 0 to 9 and $p = 1, \dots, 4$ (1,440 fronts, 3,603 points),
  the front of all plans is the front of the run configurations at each; 420 of these fronts differ from the
  front without central flight.
* *Many planes, and the relaxation.* With $p = n + 1$, 10, 20 and 40 planes and $p + 1$ passengers the least makespan
  is $B$ on 180 instances (720 cases; Corollary 7.4, which this checks). The fractional relaxation of the general
  paper (§15) needs one plane per passenger at the level $B - 1$ and at most $m/(m + 1)$ at $B$, $m$ the number of
  flights of a best route, on each of them: the return bound is the level at which the relaxation first saves a
  plane. The scaling trap of §15 of the general paper concerns statements made for all $(t, p)$; Theorem 7.7 is
  stated for $t = p + 1$ only, and its large-$p$ end is Corollary 7.4. Example 4.4 is what the trap looks like in this
  paper: a regularity seen on small cases with $p \mid t$, and false.
* *Which central flights are used.* In a run configuration the central flights are the flights $y_{i-1} \to y_i$ of
  the route, flown empty from a city nearer $C_G$ along the route to the next one, and the direct flights by which a
  plane with several flights of the route joins them, which carry a passenger. In a chain plan no passenger rides a
  central flight.

**What $r = 2$ would add.** By Lemma 7.1 a plan with $t = p + 2$ is $p$ routes and two return threads (and closed
walks). (i) The return bound stays, and the work bound and the segment bound begin to bind: $2\lceil 2\Phi_0/p\rceil$
and $C^*(2, p; \cdot)$ in place of $2\lceil \Phi_0/p\rceil$ and $\max(d_{\min}, \bar d_{\min})$. (ii) The two threads
share the planes: a plane may fly flights of both, and the decomposition of $Y - C$ into two threads is not unique
(two threads that meet at a node can exchange their ends), so a canonical form has to choose one. (iii) The two
threads need not be two copies of the best thread for $r = 1$: in Example 15.8 of the general paper, $(t, p) = (3, 2)$
needs makespan 24 where $(6, 4)$, two returns on four planes, reaches 22. (iv) With two returns on two planes, $p$ divides $t$, and the threads
still need not be those of plans without central flight: in the plan of Example 4.4 one thread is $C_G \to 5 \to 2
\to C_I$, with the empty flight $5 \to 2$, and the other $C_G \to 2 \to C_I$. So the configurations for $r = 2$ are
pairs of return walks with a common assignment of their flights to the planes, and the first question is whether the
two walks can be taken through distinct cities and without common flight. Nothing is claimed for $r \ge 2$ beyond §§2–4
and Theorem 7.2.

## 8. Where the hypotheses are used

* **(H)**, the triangles through $C_I$: in (N2) for the potential $\min(d_i, \Phi_0)$, hence in Propositions 2.1 and
  2.5(a), and in (N5) (its first half), hence in Theorem 3.1 and in the lower envelope of Proposition 4.3. Either
  (H) or (H) for the durations to $C_G$ suffices for Propositions 2.1 and 2.5(a).
* **(T)**, both families: in Theorem 3.2, which needs the two potentials of (N2); in Lemma 1.4, through Theorem 5.12
  of the note, hence in Theorem 4.1 and in Corollary 4.2 when $c_{\min} = 0$; in (N8) for Proposition 4.3; in
  Theorem 7.2 (both halves, for the shortest routes), Proposition 7.3. Theorem 2.6 is stated under (T) for
  simplicity; its proof uses (H) or (H) for $C_G$ only.
* **No assumption on the table:** Lemma 1.2, Lemma 1.3, Lemma 2.3, Proposition 2.5(b), the upper ends $M^*_{\rm NS}$
  and $U$, the upper envelope $s\,\gamma_1$, and Corollary 4.2 when $c_{\min} > 0$.
* **Alignment** is never assumed. It is used inside Lemma 1.4, for the cities of one plan.
* **$p \le t$:** everywhere ($r \ge 0$; (N1); (N4)).
* **Hub durations at least 1:** Theorem 3.2 only (a city with $d_x = 0$ and $\bar d_x > \Phi_0$ is reached from $C_I$
  by a leg that is tight for both potentials).
* **Every flight at least 1, no flight $x \to x$:** §7, for the time-expanded network to have no cycle, and for a
  thread to begin and end with a wait back.
* **(AΔ):** Theorem 7.7(b) only (direct flights are shortest routes). Theorem 7.2, Proposition 7.3 and Corollary 7.4
  need (T); Lemmas 7.1 and 7.6 and Theorem 7.7(a) no assumption on the table.
* **Integrality of the durations and of the times** is used in the roundings of Proposition 2.1 and Lemma 2.4(d), and
  throughout §7, whose network has integer times and whose flows are integral.

## 9. Numerical checks

`doc/theory/checks/guarantee_checks.py` (usage in its docstring; from `doc/theory/checks`; `ortools` for all modes
but `sched`). The oracle is the flow model of `flowplan.py`, solved by CP-SAT with one worker; every plan it returns
is decomposed and simulated by `flowplan.simulate`. $F_{\rm NS}$ is the same model with no central flight. The
families are those of `general_checks.py` (crossed instances under (AΔ), every flight at least 1: `line`, `l1`,
`metric`, `tree`, `chord`, and `_total` for pairwise crossed instances), `map` (points of the plane, rounded
Euclidean distances closed by shortest paths, with a crossed pair), two families under (T) alone, which may be
aligned: `tight` (hub durations drawn independently, the least central table that (T) allows) and `loose` (the same
with a random excess on every central flight), and `hside` (the least table that (H) allows, which violates (T) in
general). Instances have 2 to 4 cities, 2 to 5 in `divisiblelp`. These are computations on samples: they check the
statements and prove none.

| Run (`python3 guarantee_checks.py …`) | Cases | Result |
|---|---|---|
| `sched` | $C^*(r, p; a, b)$ for $a, b \le 7$, $p \le 5$, $r \le 3p$: 3,150 cases, against a dynamic programme | Lemma 2.4(b), (c), (d) at each; $C^*$ is the lower bound of (d) on 2,731 and the upper bound on 2,528; $C^*(3, 2; 4, 6) = 16$, strictly between 15 and 17 |
| `onecity 40 7 3` | 1,600 random role configurations at one city ($d, \bar d \le 6$, $p \le 6$, up to 8 links); 960 (city, $t$, $p$) with $p \le 4$, $t \le 3p$ | each configuration scheduled by the sorted matching and its template simulated: the makespan is the largest role load (Lemma 2.3); the least makespan of the flow model is $w + 2C^*$ (no plan one below), and the template of an optimal configuration is simulated (Proposition 2.5(b)) |
| `fastest F 30 11 3`, F = `line`, `l1`, `metric`, `tree`, `chord`, `map`, `tight`, `loose` | 240 instances (47 with a city closest to both hubs, 26 aligned), $p \le 4$, $p \le t \le 3p$: 5,751 (instance, $t$, $p$), and 9 left out (a solve not finished in 120 s; their number depends on the load of the machine) | the search for $M^*$ starts at the bound $W$ of the note. $\max(L, B) \le M^* \le M^*_{\rm NS} \le U$ at each. $p \mid t$ (2,873 cases): $L = M^* = U$. A city closest to both hubs: segment bound $= M^* = U$. $p \nmid t$ (2,878 cases): the bracket $[\max(L, B), M^*_{\rm NS}]$ closes at 2,035; $M^* = \max(L, B)$ at 2,376; $M^* = M^*_{\rm NS}$ at 2,494; the largest lower bound is the work bound at 2,148, the segment bound at 1,035, the return bound at 930; $W^+ = W + 1$ at 1,284. Largest ratios for $1 < t/p < 2$ and for $2 < t/p < 3$: $M^*_{\rm NS}/\max(L, B)$ 1.400 and 1.278; $M^*/\max(L, B)$ 1.286 and 1.240; $M^*_{\rm NS}/M^*$ 1.400 and 1.182; $U/W^+$ 1.792 and 1.286 (proved bounds 3 and 5/3) |
| `exact F 30 12 3`, F = `chord`, `map`, `l1`, `tight`, `loose` | 150 instances with costs 0 to 9; $t = p \le 4$ at every crossing weight and one below: 2,712 levels; $(t, p) = (4, 2), (6, 2), (6, 3)$: 450 cases | $F(M) = t\,\gamma_w(M)$ at each level (Theorem 3.1); no plan below $(2q - 1)\Phi_0$ and $F = s\,c_0$ there, at each case (Theorem 3.2) |
| `envelope F 30 13 3`, F = `line`, `l1`, `metric`, `chord`, `map`, `tight`, `loose`; `envelope F 30 17 3 1`, F = `chord`, `map`, `tight` (costs 1 to 9) | 300 instances, $(t, p) = (2, 1), (3, 2), (4, 2), (4, 3), (5, 3), (5, 2)$: 1,800 cases, 9,718 levels from the least makespan to the cheapest point | $F \le F_{\rm NS}$ and Theorem 4.1 at every level: $F < F_{\rm NS}$ at 659 levels, each with $F \ge C_\times$, and $F = F_{\rm NS} \le C_\times$ at 3,709; the cheapest point is that of the plans without central flight at each of the 1,794 cases under the hypothesis of Corollary 4.2; Proposition 4.3: both envelopes at every level, and $s\,\gamma_1(\kappa M) \le (s/t)\,F(M)$ at 9,057 |
| `more F 30 18 3`, F = `line`, `l1`, `metric`, `tree`, `chord`, `map`; `more hside 40 18 3` | 2,160 chain plans on random routes, crossing cities and costs; 720 (instance, $t$, $p$) with one cheapest city; 40 tables that are least for (H), 29 of them violating (T): 585 levels with $t = p$ and 240 (instance, $t$, $p$) | Proposition 7.3: the cost and the makespan of each plan, simulated; Corollary 4.2: $M_{\rm cheap} = w_z + 2C^*$; under (H) alone: Theorem 3.1 at each level, and $L \le M^* \le M^*_{\rm NS} \le U$ with equality when $p \mid t$ |
| `divisible F 25 41 3`, F = `chord`, `tight`, `l1`, `map`, `metric`, `line` | 150 instances with costs 0 to 9, $(t, p) = (4, 2), (6, 3), (6, 2), (8, 4)$: 600 cases, 1,473 front points | the front of all plans is the front without central flight at each: Example 4.4 is not met at these sizes |
| `divisiblelp F 40 62`, F = `l1`, `tight`, `map`, `metric`, `chord` | 200 instances with 2 to 5 cities; 3,024 levels of the fractional relaxation with 2 and with 3 passengers per plane | cheaper with central flights at 10 levels of 3 instances (one each of `l1`, `tight`, `chord`); CP-SAT confirms each at an integer $(t, p)$ with $p \mid t$: $(6, 3)$, $(4, 2)$ (Example 4.4) and $(18, 9)$ |
| `rung F 60 14 3`, F = `line`, `l1`, `metric`, `tree`, `chord`, `map`, `l1_total`, `metric_total`, `chord_total` | 540 instances, $t = p + 1$, $p = 1, \dots, 5$: 2,700 cases | $B \le M^* \le B_p$; the chain plan of a best route with at most $p$ flights simulated; $M^* = B$ whenever a best route has at most $p$ flights (Corollary 7.4); $M^*$ is the least makespan of a run configuration at each of the 2,700 (Theorem 7.7); $M^* = B$ at 1,836, $B < M^* < B_p$ at 53, $M^* < B_p$ at 124, $M^*$ below the least makespan without central flight at 970 |
| `rungfronts F 40 15 3`, the same nine families | 360 instances with costs 0 to 9, $p = 1, \dots, 4$: 1,440 fronts, 3,603 points | the front of all plans is the front of the run configurations at each (Theorem 7.7); 420 of them differ from the front without central flight |
| `rungbig F 30 16 3`, F = `line`, `l1`, `metric`, `tree`, `chord`, `map` | 180 instances, $p = n + 1$, 10, 20 and 40, $t = p + 1$: 720 cases | no plan at $B - 1$ and one at $B$ at each (Corollary 7.4); the fractional relaxation needs one plane per passenger at $B - 1$ and at most $m/(m + 1)$ at $B$ on each instance |
| `examples` | Example 5.10 of the note; Examples 2.8, 4.4 and 6.1; the line of Proposition 1.2 of the general paper with $k = 2$ | as stated in the text; the plan of Example 4.4 is simulated |
| `solver ZENO chord,map,l1 20 31` (one process) | 60 instances, ten cells $(t, p)$ | the table of §6 |

(`line_total` is `line`: every two cities of a line are crossed. The last argument of a command is the number of
processes, which does not change its result.)

*What the checks rest on.* Every mode but `fastest` and `more hside` starts its search for the least makespan at the
bound $L$ of Theorem 2.6, so it rests on that bound; `fastest` and `more hside` start at the bound $W$ of the note and
so test $L$. The oracle restricts the passengers to the flights that neither arrive in $C_I$ nor leave $C_G$ (the model of
the general paper, which loses no plan), reads the central table as symmetric, and gives the return bound by
shortest routes, which is the closed form of Theorem 7.2 by the second half of its proof: the script does not test
that half, nor directed tables (the second reviewer did, §11). In `solver` the truth for $p = 1$ is `zeno front --no-handover`, the C++ counterpart of the verified
`solveFrontNH`, not the flow model. The families under (AΔ) have a crossed pair and no two cities with the same pair
$(d, \bar d)$; aligned instances and such ties occur in `tight`, `loose` and `hside` only.

*Not checked:* instances with more than four cities, except in `divisiblelp` and Example 4.4 (five); zero durations
(the flow model needs flights of at least 1); directed central tables; $F(\kappa M)$ itself in the stretch of
Proposition 4.3 (the script checks $s\,\gamma_1(\kappa M) \le (s/t)\,F(M)$, and $F \le s\,\gamma_1$ up to the cheapest
point); Lemma 7.6 and the steps of Theorem 7.7(b) as such (their conclusion is what the `rung` modes test).

## 10. Lean plan

The first, second and fifth rows are done (`lean/ZenoFront/Bounds/Guarantees.lean`: Proposition 3.9 and Theorems 5.21 and
5.22 of the note); `workBound` and the kind `work` still use $W$. Nothing else is formalised. The estimates were made
before any of it, for the development (`lean/ZenoFront/`) in which the results
(N1)–(N9) exist.

| Target | Needs | Effort |
|---|---|---|
| Proposition 2.1 ($W^+$) | `Feasible.work_bound_div` with the potentials of `Network.ATriHub.isPotential`; a ceiling lemma | half a day; then $W^+$ can replace $W$ in `workBound` and in the kind `work` (a change of Theorem 8.9, two days) |
| Theorem 3.1 ($t = p$) | per passenger, `exists_cross_landing` on its legs; the $t$ legs are distinct, so their costs add up to at most the plan's (as `sum_paxLegs_le` adds rises); the plan from `exists_noHandover_plan` | 3 to 4 days; the first target |
| Proposition 2.5(a) (segment bound), Lemma 2.4 | the four counts of segments of a route by induction on its legs, with the hub it is at; the duration of a segment by type; $C^*$ as a minimum over a finite set, and Lemma 2.4 | 1.5 weeks |
| Lemma 2.3 and Proposition 2.5(b) | a `Sched` at one city from the sorted matching; the counting inequality; `Sched.tmplPlan_spec` | 1 to 1.5 weeks |
| Theorem 3.2 | the equality case of `work_bound_div_of_routes`: equality in a sum of inequalities, leg by leg, for two potentials | 1 week |
| Lemma 1.4 and Theorem 4.1 | not a restriction of the network: in `schedulableDomination_aligned`, `Network.Aligned` is used once (`LegSys.OK.d_le_of_not_modeR`, Repair.lean), for the cities $u$, $v$ of two hand-offs of the leg system, which are cities of legs of the plan; so the hypothesis can be weakened to "no two cities in which a leg lands are crossed" along the six statements that carry it. Then Lemma 1.3 (one more landing in a segment with a central leg, from `PlaneFeasible.exists_segments_emin`) and the case split | 2 weeks |
| Proposition 4.3 | Theorem 3.1's count and `LegSys.OK.seg_bound` for every landing | 4 days, after Theorem 3.1 |
| §7 | the development has no flows. Lemma 7.1, Theorem 7.2 and Lemma 7.6 are statements about integral flows on the time-expanded network; they need that network, the correspondence between plans and pairs of flows, and the decomposition of a flow into paths, none of which exists in Lean. A route without flows: on a leg system (LegSystem.lean), the return thread as an alternating path of empty legs and of passengers' waits, by a counting argument on partial injections as in PartialInj.lean. The chain plans are explicit plans. Theorem 7.7 then needs the three steps of its proof on that thread | 4 to 6 weeks for Theorem 7.2 and Corollary 7.4; Theorem 7.7 is a project of its own (2 to 3 months), to be decided after the rest |

A certificate could then carry: a `fastest` kind for the segment bound and for $W^+$; the kinds `roles` to `search`
under `T` for the gaps at cost at most $C_\times$ (Theorem 4.1); a kind for $t = p$; and, with §7, a `fastest` kind
for the return bound. None of this is proposed here: the ledger (`claims.toml`), the note and the solver are
unchanged.

## 11. Review and open points

**Independent adversarial review, first round.** A reviewer who had not taken part in the work was given the paper
and the script, asked to check every proof step by step against the cited results of the note, to refute the
statements with code of its own, and to check that the script tests what the paper says. It found no false statement
among the numbered results of §§1–4 and §7 as they then stood, and it verified by hand each use of (N1)–(N9) within
its hypotheses (Lemma 5.15(a) on the legs of a passenger; the proof, not the statement, of Proposition 3.7 for
Theorem 3.2; Theorem 5.12 on the restriction of Lemma 1.4), with the edge cases $p = t$, $p = 1$, $n = 1$, ties, zero
durations, $c_{\min} = 0$ and directed tables. With its own code: Lemma 2.4 by brute force (784 cases, zeros included);
Lemma 2.3 by bipartite matching, independent of the script's schedule (492,372 configurations, 11,817 of them over
all matchings, $a, b$ from 0); Theorem 4.1, Lemma 1.3 and the lower envelope at 4,657 levels of 359 instances, 134
of them violating (AΔ) and 299 with $c_{\min} = 0$; Corollary 4.2 on 807 cases; Theorem 7.2 on 4,249 cases; what was
then Conjecture 7.7 on 35,226 least makespans and 2,210 fronts. Its findings, all taken into account:

1. *Error.* The summary table, the table of §5 and the introduction said "the cheapest point is exact" under (T)
   alone; Corollary 4.2 also needs that no two crossed cities both cost 0 (Example 5.10 of the note with $c = (0, 0)$
   has the front $\{(0, 8)\}$, against $\{(0, 10)\}$ without central flight). The hypothesis is now carried to the
   three places.
2. *Error.* §6 proposed to accept the kinds `roles` to `search` "for the gap before the cheapest point". A gap
   certificate bounds the cost of every faster plan by the cost of the point before, which Theorem 4.1 gives only
   when that cost is at most $C_\times$; Example 4.4 is a counterexample. The clause is removed and the row says so.
3. *A gap that closes.* §7 then ended with a conjecture: that the return walk of a plan can be taken through
   distinct cities, the open case being a loop of the thread that advances in time. The reviewer observed that the
   loop can be deleted by changing the plane flow, $Y' = Y - \chi_Q + \chi_W$, with the same passengers, and checked
   the surgery on 237 random loops. This is now Lemma 7.6, proved here, and the conjecture is Theorem 7.7.
4. *Gap.* The return bound was used in §4 and §5 without the hypotheses of Theorem 7.2, then (AΔ). The reviewer
   proved that under (T) the bound with shortest routes is the closed form, and computed it on 12,625 cases; the
   argument is now the second half of the proof of Theorem 7.2, which is stated under (T), and "every flight at
   least 1" is said where $B$ is used.
5. *Gap.* What was Proposition 7.6 spoke of the plan of a configuration on a walk, which its part (a) did not
   cover, and its third step was not exhaustive (the new thread was a walk; runs could vanish; two visits of a city
   could overlap). With Lemma 7.6 first, the thread is a path with one stretch at each location throughout, and the
   proof of Theorem 7.7(b) counts its runs.
6. *Error.* Example 2.8: "neither end is the least makespan" fails for $\Phi_0 = 4$, $p = 3$; now for $\Phi_0 \ge
   5$. $M^*_{\rm NS} = U$ was asserted without argument; one is given.
7. *Overclaim.* "Exact" in §5 was defined by closed forms and the note's verified algorithms, which do not compute
   $F_{\rm NS}$; and §1 said that `zeno` computes it. Both now say what holds: `zeno` brackets it and certifies it
   when its bounds close.
8. *Under-claim.* Theorem 3.2 needs "hub durations at least 1" in its proof only: the reviewer contracts the cities
   with $d = 0$ and $\bar d > \Phi_0$ (or the mirror) into their hub, and found no violation on 404 scaled cases. The
   theorem is left as it is, with a remark.
9. *Wording.* The conjecture had two readings (landings among the plan's, or a weak domination for one cost
   vector). Theorem 7.7 is in the first, stronger form.
10. *Script.* Every table drawn satisfied (T), so the statements under (H) alone were not tested (the reviewer
    tested them on 554 tables): the mode `more hside` does. The one-city form of Corollary 4.2 and Proposition 7.3
    beyond the fastest city and unit costs were not tested: the mode `more` does. Every mode but `fastest` starts its
    search at $L$; `fastest` leaves out the cases whose solve does not finish; `solver` compares `zeno` with `zeno`
    for $p = 1$; $F(\kappa M)$ is not computed: §9 now says each. A count quoted for Example 4.4 had no mode in the
    script and is removed. No error was found in `cstar`, `bottleneck`, `run_config`, `run_front`, `one_city_plan`.
11. *Wording.* "Three conjectures, each refuted" (one is open); "exactly when $p \ge n + 1$"; $\Phi_0 > 0$ in
    Corollary 2.7; integrality in §8; "is not" for "need not be" in Example 4.4. Corrected.

*Before the review.* The samples of §6 and of `divisible` suggested that central flights never pay when $p$ divides
$t$: the two fronts were the same on 720 cases. The fractional relaxation was run as a kill test, as §15 of the
general paper asks, found a gap on 3 of 200 instances, and CP-SAT confirmed each at an integer $(t, p)$: Example 4.4.
No statement was made from the samples.

**Second round.** A second reviewer, who had seen neither the first report nor the earlier text, was given §7 as
rewritten, with Lemma 7.6 named as the step to attack, and the four corrections of findings 1, 2, 6 and Example 4.4.
It found no error in Lemma 7.1, Theorem 7.2, Proposition 7.3, Corollary 7.4, Lemma 7.6 or Theorem 7.7, re-derived by
hand (the bound on the shortest routes under (T) and the order of the two replacements in Theorem 7.2; the three
sub-cases of $Y'' \ge 1$ on the wait $W$ in Lemma 7.6; the three uses of (AΔ) in Theorem 7.7(b), which needs no
symmetry of $d_c$), and no counterexample: with a flow model of its own for directed tables, the front of all plans
was that of the run configurations on 351 fronts of 117 instances under (AΔ), 104 of them with $d_c(i, j) \ne d_c(j,
i)$; on tables under (T) that violate (AΔ), where Theorem 7.7(b) is not claimed, the closed-form $B$ was a lower
bound at 680 cases, and the least makespan was that of the run configurations at all 510 with $p \le 3$. Its
findings, all taken into account: the closed walks of empty flights were dropped where Lemma 7.1 is paraphrased; the
remark after Lemma 7.6 held only when the walk is a path; $B_p$ is not defined for $p = 1$, and two brackets were
written with $W^+$ and with $L$; "each run contains a flight" needed two more facts, one of which is a use of
"flights at least 1" that §8 did not list; a block with two consecutive flights of the route was not explained in
Definition 7.5; open point 1 doubted directed tables without reason; and §9 did not say that the script's oracle
restricts the passengers' flights, reads the table as symmetric, and does not test the second half of the proof of
Theorem 7.2. It notes that $n = 5$ with $p \le n$ and $M^* > B$ is nearly untested (12 cases, 11 with $M^* = B$).

**Open points.**

1. Theorem 7.7(b) under (T) alone (no failure was found, §11); and all of §7 in Lean, where there is no flow model.
   The proofs of §7 do not use the symmetry of $d_c$.
2. The least makespan for $t = p + 1$ and $p \le n$ in closed form: it is the least run configuration, and no
   formula in $(d, \bar d, d_c, p)$ simpler than the list is known.
3. The cost at the fastest makespan when $p$ does not divide $t$, and the front between $C_\times$ and the fastest
   point: only the envelope of §4.
4. $r \ge 2$: the configurations (§7, last paragraph).
5. Whether the ratio of the bracket $[\max(L, B), M^*_{\rm NS}]$, with the return bound, stays below 3 by a constant:
   the largest ratios met in §9 are far below.
