# The aligned conjecture: a proof

*Working paper.* It proves the aligned conjecture (ledger slug `conj-aligned`) on paper. The proof is
complete as written: every step is proved below and none is marked **GAP**. §11 lists what an independent
adversarial review found and what remains open. The proof is now **machine-checked**: Lean proves Theorem
A (`schedulableDomination_aligned`) and Corollaries 7.1–7.3, with no lemma of this paper found false, and
the note states them as Theorem 5.12 and Corollary 5.13; the ledger entry is `math.machine-checked`. §10
is the plan that was followed, and its last paragraph lists where the Lean proof departs from it.
Corollary 7.4 is not formalised. Definitions, lemmas and numbers of `doc/theory/exact-front.md`
(revision 3) are cited as "the note".

## 0. Statement

The model is that of the note: instances (Definition 1.1), plans, feasibility, cost $C$ and makespan $M$
(Definition 1.2), the assumption (AΔ) (Definition 1.4), scheduled configurations $S$, their validity,
size $|S|$, cost $c(S)$ and template value $M_{\rm tmpl}(S)$ (Definition 5.2), and template plans (Lemma
5.5). $\mathrm{dur}(a, b)$ is the duration of the flight from $a$ to $b$.

**Definition 0.1 (hub triangles).** (T) is the conjunction, for all central cities $i, j$, of
$$d_j \le d_i + d_c(i, j),\qquad d_i \le d_c(i, j) + d_j,\qquad \bar d_j \le \bar d_i + d_c(i, j),\qquad
\bar d_i \le d_c(i, j) + \bar d_j.$$

(AΔ) implies (T): for $i \ne j$ these are (AΔ) for $(a, x, b) = (C_I, i, j)$, $(i, j, C_I)$, $(C_G, i,
j)$ and $(i, j, C_G)$, where $a \ne b$ and the three flights exist; for $i = j$ they hold because durations
are natural numbers. The first two are (H) of the note. (T) says nothing on the triangles between three
central cities, on $d_c(i, j) \le d_i + d_j$, or on the symmetry of $d_c$.

**Definition 0.2 (crossed pair, aligned).** Central cities $x, y$ are *crossed* if $d_x < d_y$ and $\bar
d_y < \bar d_x$. An instance is *aligned* if no ordered pair of cities is crossed, that is, if for all
central cities $x, y$
$$\bar d_x \le \bar d_y \quad\text{or}\quad d_y \le d_x. \tag{Al}$$

(Al) is the negation of "$d_x < d_y$ and $\bar d_y < \bar d_x$", and it is the only form used below. In
an aligned instance "$d_x \le d_y$ and $\bar d_x \le \bar d_y$" is a total preorder on the cities; the
proof does not need it, so ties ($d_x = d_y$ with $\bar d_x \ne \bar d_y$) play no role. Under (S), $\bar
d = d$ and every instance is aligned.

**Theorem A (schedulable domination, aligned instances).** Assume (T), which (AΔ) implies, an aligned
instance and $p \le t$. Every feasible plan with cost $C$ and makespan $M$ gives a valid scheduled
configuration $S$ with $|S| = 2t - p$, $c(S) \le C$ and $M_{\rm tmpl}(S) \le M$. Moreover the landings of
$S$ are paid by distinct landings of the plan in the same cities: there is an injection from the drop-off
slots, pick-up slots and crossings of $S$ into the legs of the plan that land in a central city, which
preserves the city.

This is Theorem 5.3 of the note with "(AΔ) and aligned" in place of (A1-NS). §7 states the consequences:
the template of $S$ is a feasible plan without central flights that weakly dominates the plan, and
Corollaries 5.4 and 5.6 of the note hold under (AΔ) and alignment. With a crossed pair the statement can
fail: it does on the instance of Example 5.10 of the note (Remark 4 of §7).

**Route of the proof.** Theorem 5.3 replaces every central leg by a hub detour, which (AΔ) forbids
unless the detour is no longer. Here the plan is not modified leg by leg. It is cut at the hubs into
*segments*, and only two facts about them are kept, both consequences of (T): a segment from a hub $h$ to
a hub $h'$ lasts at least $\mathrm{dur}(h, x) + \mathrm{dur}(x, h')$ for every city $x$ it lands in, and a
passenger who leaves $C_I$ at $\sigma$ and reaches $C_G$ at $\varphi$ has $\sigma + d_x + \bar d_x \le
\varphi$ for every city $x$ it passes (Lemma 2.1). The hub departures and hub arrivals of the plan are
then paired again, each pair being flown as one visit of one city. Three ingredients make this work:

1. a *normal form* (Lemma 1.4), reached by exchanging the futures of two planes that meet in a city and by
   exchanging passengers, in which no stop of a plane in a city is both the end of a passenger's ride on
   that plane and the beginning of one; it gives every hand-off two landings of its own in its city,
   which pay for a link;
2. on every chain of segments $B \to A \to \dots \to A \to \bar B$ linked by hand-offs, a *re-pairing*
   (Lemma 4.1) in one of two mirror forms: (R) keeps the drop-off and gives the pick-up the latest
   arrival in $C_G$ of the chain; (F) keeps the pick-up and gives the drop-off the earliest departure
   from $C_I$;
3. alignment, used once per chain: (R) needs $\bar d_u \le \bar d_v$ and (F) needs $d_v \le d_u$, where
   $u$ is the city of the first hand-off of the chain and $v$ that of its last one. By (Al) one of the
   two holds. Both fail exactly when $u, v$ are crossed, as in Example 5.10.

The normal form compares times at central cities. After it, the only times used are these hub times, and
the plan's segments with several landings are never split.

## 1. Leg systems and the normal form

Fix an instance and the numbers $p$ and $t$.

**Definition 1.1 (leg system).** A *leg system* consists of

1. a finite family of *legs*, each a flight (item 1 of Definition 1.2 of the note); two legs of the
   family may be equal as tuples;
2. a *succession*: an injective map $\mathrm{succ}$ from some of the legs to the legs such that
   $\mathrm{succ}(\ell)$ leaves the location where $\ell$ arrives, no earlier than $\ell$ arrives; exactly
   $p$ legs have no successor, and they arrive in $C_G$; exactly $p$ legs are the successor of no leg, and
   they leave $C_I$;
3. for every passenger a *chain*: a list of legs of the family, the first leaving $C_I$, each later one
   leaving where the previous one arrives and no earlier, all landing in central cities except the last,
   which arrives in $C_G$. No leg lies in two chains or twice in one chain.

$\mathrm{pred}$ is the inverse of $\mathrm{succ}$. A leg that arrives in a central city or in $C_I$ has a
successor, and a leg that leaves a central city or $C_G$ has a predecessor. The *cost* of the system is
the sum of the landing costs of its legs, and it is *within $M$* if every leg arrives by $M$.

*Routes and loops.* Following $\mathrm{succ}$ from a leg without predecessor gives a *route*, which ends
at a leg without successor; there are $p$ routes. As $\mathrm{succ}$ is injective, the other legs lie on
cycles of $\mathrm{succ}$, the *loops*. Around a loop, $\mathrm{dep}(\ell) \le \mathrm{arr}(\ell) \le
\mathrm{dep}(\mathrm{succ}\,\ell) \le \dots \le \mathrm{dep}(\ell)$, so all the legs of a loop depart and
arrive at one instant and last 0. If every duration is positive there is no loop.

**Lemma 1.2 (plans are leg systems).** A feasible plan with cost $C$ and makespan $M$ gives a leg system
with cost $C$, within $M$, whose legs are the legs of the plan, each taken with its plane and its position
on that plane.

*Proof.* Let $\mathrm{succ}$ send every leg to the next leg of its plane. Item 1 of Definition 1.2 gives
item 1. By item 2 of Definition 1.2 the legs of a plane form a non-empty route from $C_I$ whose last leg
arrives in $C_G$, which gives item 2, with the $p$ first legs and the $p$ last legs. Lemma 3.2(a) of the
note gives every passenger a chain of legs that carry it. Item 3 of Definition 1.2 orders the legs that
carry the passenger, each with its plane and position and each once, into a route; the chain is made of
consecutive entries of that route, so it is a list of legs with their planes and positions in which no leg
occurs twice, also when two of them are equal as tuples. A leg carries at most one passenger, so no leg
lies in two chains. The cost is $C$ by definition, and a leg arrives no later than the last leg
of its plane, by $M$. $\square$

**Definition 1.3 (stops, hand-offs, normal).** A *stop* is a leg $\lambda$ that lands in a central city
$x$, its *landing*, together with $\mu = \mathrm{succ}(\lambda)$, its *second leg*, which leaves $x$; the
stop is *at* $x$. Stops and legs landing in central cities correspond one to one. Two consecutive legs
$\ell, \ell'$ of a chain form a *junction*, at the city where $\ell$ lands. The junction is a *hand-off*
if $\ell' \ne \mathrm{succ}(\ell)$; then the stop with landing $\ell$ *brings*, and the stop with second
leg $\ell'$ (its landing is $\mathrm{pred}(\ell')$) *takes*. These are two different stops at the city of
the hand-off. A leg system is *normal* if no stop both brings and takes.

A leg lies once in at most one chain, so a junction is determined by its first leg and by its second leg.

**Lemma 1.4 (normal form).** For every leg system there is a normal leg system with the same legs, hence
with the same cost and the same arrival times. In a normal leg system:

* (a) a stop whose landing lies in a chain does not take, and a stop whose second leg lies in a chain
  does not bring;
* (b) the bringing stops and the taking stops of all the hand-offs are pairwise distinct.

*Proof.* Among the leg systems on the given legs, finitely many, take one with the fewest hand-offs.
Suppose a stop $(\lambda, \mu)$ at $x$ brings and takes: $\lambda$ lies in the chain of a passenger
$\pi'$, whose next leg $\nu$ is not $\mu$; and $\mu$ lies in the chain of a passenger $\pi$, whose
previous leg $b$ is not $\lambda$. The legs $\lambda, b$ land in $x$ and $\mu, \nu$ leave $x$, with
$\mathrm{arr}(\lambda) \le \mathrm{dep}(\mu)$ (succession), $\mathrm{arr}(\lambda) \le \mathrm{dep}(\nu)$
and $\mathrm{arr}(b) \le \mathrm{dep}(\mu)$ (chains). Each case gives a leg system on the same legs with
fewer hand-offs, a contradiction.

*Shortcut ($\pi = \pi'$).* The chain reads $(\dots, \lambda, \nu, \dots, b, \mu, \dots)$ or $(\dots, b,
\mu, \dots, \lambda, \nu, \dots)$ (possibly $\nu = b$ in the first, $\mu = \lambda$ in the second). In
the first, delete the legs from $\nu$ to $b$: $\mu$ leaves $x$ no earlier than $\lambda$ arrives, so it is
a chain. The junctions $(\lambda, \nu)$ and $(b, \mu)$, two different hand-offs, are gone, and the new
junction $(\lambda, \mu)$ is not a hand-off. In the second, delete the legs from $\mu$ to $\lambda$: times
do not decrease along a chain, so $\mathrm{arr}(b) \le \mathrm{dep}(\mu) \le \mathrm{arr}(\lambda) \le
\mathrm{dep}(\nu)$, and it is a chain. Two hand-offs are gone and one junction, $(b, \nu)$, is new.

*Swap ($\pi \ne \pi'$ and $\mathrm{arr}(b) \le \mathrm{dep}(\nu)$).* Give $\pi'$ its legs up to $\lambda$
followed by the legs of $\pi$ from $\mu$ on, and give $\pi$ its legs up to $b$ followed by the legs of
$\pi'$ from $\nu$ on. Both are chains, and no leg is used twice. The hand-offs $(\lambda, \nu)$ and $(b,
\mu)$ are replaced by the junctions $(\lambda, \mu)$, not a hand-off, and $(b, \nu)$; the others are
unchanged.

*Exchange ($\pi \ne \pi'$ and $\mathrm{dep}(\nu) < \mathrm{arr}(b)$).* Let $\tau = \mathrm{pred}(\nu)$, a
leg that lands in $x$, with $\tau \ne \lambda$ as $\mathrm{succ}(\lambda) = \mu \ne \nu$. Then
$\mathrm{arr}(\tau) \le \mathrm{dep}(\nu) < \mathrm{arr}(b) \le \mathrm{dep}(\mu)$. Set
$\mathrm{succ}(\lambda) = \nu$ and $\mathrm{succ}(\tau) = \mu$ and keep the rest. This is a succession:
the same legs have a successor and a predecessor, the map is injective, and both new pairs are in order
at $x$. The chains are kept. The junction $(\lambda, \nu)$ is no longer a hand-off. A junction changes
its status only if its first leg is $\lambda$ or $\tau$; a junction $(\tau, \ell')$ has $\ell' \ne \nu$,
because the leg before $\nu$ in its chain is $\lambda$, so it was a hand-off before.

So the system is normal. (a) Let the landing $\lambda$ of a stop $(\lambda, \mu)$ lie in a chain, with
next leg $\nu$ (it exists, as $\lambda$ does not arrive in $C_G$). If the stop takes, $\mu$ lies in a
chain and the leg before it is not $\lambda$, so $\nu \ne \mu$ and the stop also brings, which normality
excludes. The second claim is symmetric: if $\mu$ lies in a chain, with previous leg $b$, and the stop
brings, then $\lambda$ lies in a chain whose next leg is not $\mu$, so $b \ne \lambda$ and the stop
takes. (b) Different hand-offs have different first legs, hence different bringing stops, and different
second legs, hence different taking stops ($\mathrm{pred}$ is injective); a bringing stop is not a taking
stop by normality. $\square$

The exchange is the exchange of futures of Step 2 of Theorem 5.3, at a stop of a plan with central legs:
both planes are in $x$ at time $\mathrm{dep}(\nu)$. On one route it can close a loop, which then lasts
0; this is why leg systems have loops.

## 2. Hub times

**Segments.** A *segment* is a list of legs $\ell_0, \dots, \ell_r$ with $\ell_i =
\mathrm{succ}(\ell_{i-1})$, where $\ell_0$ leaves a hub, $\ell_r$ arrives in a hub and $\ell_0, \dots,
\ell_{r-1}$ land in central cities; $r \ge 1$ because no flight joins the hubs. Every leg that leaves a
hub is the first leg of exactly one segment, and every leg that arrives in a hub is the last leg of
exactly one: follow $\mathrm{succ}$ (or $\mathrm{pred}$) to the next hub; on a loop, the leg before a leg
that leaves a hub arrives in that hub. The segments partition the legs of the routes and of the loops that
pass through a hub; the legs of the other loops lie in no segment. As in §3 of the note, a segment has
type $A$ ($C_I$ to $C_G$), $\bar A$ ($C_G$ to $C_I$), $B$ ($C_I$ to $C_I$) or $\bar B$ ($C_G$ to $C_G$).
For a segment $\gamma$: its *start* $s(\gamma) = \ell_0$ and its *end* $e(\gamma) = \ell_r$,
$\sigma(\gamma) = \mathrm{dep}(\ell_0)$, $\varphi(\gamma) = \mathrm{arr}(\ell_r)$; its *stops* are the
stops $(\ell_{i-1}, \ell_i)$, $1 \le i \le r$, at least one; and $\gamma$ *lands in* the cities of its
stops.

**Lemma 2.1 (hub times).** Assume (T). Let $\ell_0, \dots, \ell_r$, $r \ge 1$, be legs such that $\ell_0$
leaves a hub $h$ at time $\sigma$, $\ell_r$ arrives in a hub $h'$ at time $\varphi$, and for $1 \le i \le r$
the leg $\ell_{i-1}$ lands in a central city $x_i$, which $\ell_i$ leaves no earlier. Then for every $i$
$$\sigma + \mathrm{dur}(h, x_i) + \mathrm{dur}(x_i, h') \le \varphi.$$
In particular:

* (a) a segment $\gamma$ from $h$ to $h'$ has $\sigma(\gamma) + \mathrm{dur}(h, x) + \mathrm{dur}(x, h')
  \le \varphi(\gamma)$ for every city $x$ it lands in;
* (b) a chain whose first leg leaves $C_I$ at $\sigma$ and whose last leg arrives in $C_G$ at $\varphi$
  has $\sigma + d_x + \bar d_x \le \varphi$ for every city $x$ it lands in.

*Proof.* $\mathrm{arr}(\ell_{i-1}) \ge \sigma + \mathrm{dur}(h, x_i)$, by induction on $i$: it is an
equality for $i = 1$, and $\mathrm{arr}(\ell_i) = \mathrm{dep}(\ell_i) + d_c(x_i, x_{i+1}) \ge
\mathrm{arr}(\ell_{i-1}) + d_c(x_i, x_{i+1}) \ge \sigma + \mathrm{dur}(h, x_i) + d_c(x_i, x_{i+1}) \ge
\sigma + \mathrm{dur}(h, x_{i+1})$, by the first or the third inequality of (T). $\mathrm{dep}(\ell_i) \le
\varphi - \mathrm{dur}(x_i, h')$, by downward induction on $i$: it is an equality for $i = r$, and
$\mathrm{dep}(\ell_{i-1}) = \mathrm{arr}(\ell_{i-1}) - d_c(x_{i-1}, x_i) \le \mathrm{dep}(\ell_i) -
d_c(x_{i-1}, x_i) \le \varphi - \mathrm{dur}(x_i, h') - d_c(x_{i-1}, x_i) \le \varphi -
\mathrm{dur}(x_{i-1}, h')$, by the second or the fourth inequality of (T). Then $\mathrm{arr}(\ell_{i-1})
\le \mathrm{dep}(\ell_i)$ gives the claim. The legs of a segment satisfy the hypothesis by the
succession, and those of a chain by its definition, with $h = C_I$ and $h' = C_G$. $\square$

## 3. Arrows and full paths

Fix a normal leg system. For a passenger $\pi$, let $\alpha_\pi$ and $\beta_\pi$ be the first and the
last leg of its chain. $\alpha_\pi$ leaves $C_I$, so it is the start of a segment $\gamma_\pi$;
$\beta_\pi$ arrives in $C_G$, so it is the end of a segment $\gamma'_\pi$. Draw an *arrow* $\gamma_\pi
\to \gamma'_\pi$.

**Lemma 3.1 (first and last hand-offs).** If $\gamma_\pi \ne \gamma'_\pi$, the chain of $\pi$ has a
hand-off. Its first hand-off is at a city $u(\pi)$ and its bringing stop is a stop of $\gamma_\pi$; its
last hand-off is at a city $v(\pi)$ and its taking stop is a stop of $\gamma'_\pi$. So $\gamma_\pi$ lands
in $u(\pi)$, $\gamma'_\pi$ lands in $v(\pi)$, and the chain lands in both.

*Proof.* If the chain has no hand-off, each of its legs is the successor of the previous one, and all but
the last land in central cities; from $\alpha_\pi = s(\gamma_\pi)$ on these are the legs of $\gamma_\pi$,
so $\beta_\pi = e(\gamma_\pi)$ and $\gamma'_\pi = \gamma_\pi$. Otherwise let $(\ell, \ell')$ be the first
hand-off. The legs of the chain up to $\ell$ follow one another by $\mathrm{succ}$ from $s(\gamma_\pi)$,
so they are legs of $\gamma_\pi$, and $\ell$ lands in a central city $u$: the stop with landing $\ell$ is
a stop of $\gamma_\pi$ at $u$. Let $(\ell, \ell')$ now be the last hand-off, at the city $v$ where $\ell$
lands. The legs of the chain from $\ell'$ on follow one another by $\mathrm{succ}$ up to $\beta_\pi =
e(\gamma'_\pi)$ and each leaves a central city, so they are legs of $\gamma'_\pi$, none of them its start;
hence $\mathrm{pred}(\ell')$ is a leg of $\gamma'_\pi$ and the taking stop $(\mathrm{pred}(\ell'),
\ell')$ is a stop of $\gamma'_\pi$ at $v$. $\square$

**Lemma 3.2 (full paths).** Every segment has at most one outgoing and at most one incoming arrow. A
segment with an outgoing arrow has type $A$ or $B$, and one with an incoming arrow has type $A$ or $\bar
B$. So the arrows form disjoint paths and cycles of segments (a cycle may be one arrow $\gamma \to
\gamma$). A *full path* is a path $\gamma_0 \to \gamma_1 \to \dots \to \gamma_{m+1}$, $m \ge 0$, with
$\gamma_0$ of type $B$ and $\gamma_{m+1}$ of type $\bar B$; then $\gamma_1, \dots, \gamma_m$ have type
$A$, and its *passengers* are $\pi_0, \dots, \pi_m$, with $\pi_i$ the passenger of the arrow $\gamma_i
\to \gamma_{i+1}$. If $\#A$ is the number of segments of type $A$ and $\Lambda$ the number of full paths,
$$t \le \#A + \Lambda.$$

*Proof.* The start of a segment lies in at most one chain, and it is the first leg of that chain only if
it leaves $C_I$; likewise for the end and $C_G$. A segment with both arrows leaves $C_I$ and arrives in
$C_G$. A cycle with $k$ arrows has $k$ segments, all of type $A$. A maximal path with $k \ge 1$ arrows
has $k - 1$ inner segments, of type $A$, a first segment of type $A$ or $B$ and a last one of type $A$ or
$\bar B$; so it has at least $k$ segments of type $A$, unless it is full, when it has $k - 1$. The arrows
are the passengers. $\square$

## 4. Re-pairing a full path

A *pair* $(s, e;\, x)$ consists of a leg $s$ that leaves a hub $h$, at time $\sigma$, a leg $e$ that
arrives in a hub $h'$, at time $\varphi$, and a central city $x$. Its type is that of a segment from $h$
to $h'$. It *can be flown* if $\sigma + \mathrm{dur}(h, x) + \mathrm{dur}(x, h') \le \varphi$: a plane
that leaves $h$ at $\sigma$ for $x$ can be in $h'$ at $\varphi$. In particular $\sigma \le \varphi$.

**Lemma 4.1 (re-pairing).** Assume (T). Let $\gamma_0 \to \dots \to \gamma_{m+1}$ be a full path with
passengers $\pi_0, \dots, \pi_m$. Write $s_i, e_i, \sigma_i, \varphi_i$ for the start, the end and the
hub times of $\gamma_i$; $u = u(\pi_0)$ and $v = v(\pi_m)$ (Lemma 3.1); and for $1 \le i \le m$ let $y_i$
be the city where $s_i$ lands and $z_i$ the city that $e_i$ leaves.

**(R)** If $\bar d_u \le \bar d_v$, choose $j' \in \{1, \dots, m+1\}$ with $\varphi_{j'}$ largest, and
take the pairs
$$(s_0, e_0;\, u),\qquad (s_{m+1}, e_{j'};\, u),\qquad (s_i, e_i;\, y_i)\ \ (1 \le i < j'),\qquad (s_i,
e_{i+1};\, y_i)\ \ (j' \le i \le m).$$

**(F)** If $d_v \le d_u$, choose $j \in \{0, \dots, m\}$ with $\sigma_j$ least, and take the pairs
$$(s_j, e_0;\, v),\qquad (s_{m+1}, e_{m+1};\, v),\qquad (s_{i-1}, e_i;\, z_i)\ \ (1 \le i \le j),\qquad
(s_i, e_i;\, z_i)\ \ (j < i \le m).$$

In both cases every start and every end of the segments of the path lies in exactly one pair; the first
pair has type $B$ (the *drop-off*), the second has type $\bar B$ (the *pick-up*), the $m$ others have type
$A$; every pair can be flown; and the drop-off $(s, e_0;\, x)$ and the pick-up $(s_{m+1}, e;\, x)$ are at
the same city $x$ and satisfy
$$\sigma(s) + d_x + \bar d_x \le \varphi(e). \tag{L}$$
In an aligned instance (R) or (F) applies.

*Proof.* The starts $s_0, \dots, s_m$ leave $C_I$ and $s_{m+1}$ leaves $C_G$; the end $e_0$ arrives in
$C_I$ and $e_1, \dots, e_{m+1}$ arrive in $C_G$. This gives the types, and each list uses every start and
every end once. By Lemma 3.1, $\gamma_0$ lands in $u$, $\gamma_{m+1}$ lands in $v$, the chain of $\pi_0$
lands in $u$ and the chain of $\pi_m$ lands in $v$. The chain of $\pi_i$ goes from $s_i$ to $e_{i+1}$; it
lands in $y_i$ (its first leg is $s_i$), and in $z_{i+1}$ when $i < m$ (its last leg $e_{i+1}$ leaves
$z_{i+1}$). $\gamma_i$ lands in $y_i$ and in $z_i$.

(R). $\sigma_0 + 2d_u \le \varphi_0$ by Lemma 2.1(a) for $\gamma_0$. $\sigma_{m+1} + 2\bar d_u \le
\sigma_{m+1} + 2\bar d_v \le \varphi_{m+1} \le \varphi_{j'}$, by the hypothesis of (R), Lemma 2.1(a) for
$\gamma_{m+1}$ and the choice of $j'$. For $1 \le i < j'$, $\sigma_i + d_{y_i} + \bar d_{y_i} \le
\varphi_i$ by Lemma 2.1(a) for $\gamma_i$. For $j' \le i \le m$, $\sigma_i + d_{y_i} + \bar d_{y_i} \le
\varphi_{i+1}$ by Lemma 2.1(b) for the chain of $\pi_i$. (L): $\sigma_0 + d_u + \bar d_u \le \varphi_1 \le
\varphi_{j'}$, by Lemma 2.1(b) for the chain of $\pi_0$ and the choice of $j'$.

(F). $\sigma_j + 2d_v \le \sigma_0 + 2d_u \le \varphi_0$, by the choice of $j$, the hypothesis of (F) and
Lemma 2.1(a) for $\gamma_0$. $\sigma_{m+1} + 2\bar d_v \le \varphi_{m+1}$ by Lemma 2.1(a) for
$\gamma_{m+1}$. For $1 \le i \le j$, $\sigma_{i-1} + d_{z_i} + \bar d_{z_i} \le \varphi_i$ by Lemma
2.1(b) for the chain of $\pi_{i-1}$. For $j < i \le m$, $\sigma_i + d_{z_i} + \bar d_{z_i} \le \varphi_i$
by Lemma 2.1(a) for $\gamma_i$. (L): $\sigma_j + d_v + \bar d_v \le \sigma_m + d_v + \bar d_v \le
\varphi_{m+1}$, by the choice of $j$ and Lemma 2.1(b) for the chain of $\pi_m$.

(Al) for $(x, y) = (u, v)$ reads "$\bar d_u \le \bar d_v$ or $d_v \le d_u$". $\square$

(R) and (F) are exchanged by reversing time and exchanging the two hubs. With $j' = m + 1$ or $j = 0$
they keep the segments of the path and only choose their cities. Otherwise they move the pick-up to the
end of another segment, or the drop-off to the start of another one, and the passengers' own hub times
give the pairs in between.

## 5. Paying the landings

**Lemma 5.1 (payment).** In a normal leg system, let (R) or (F) apply to every full path and choose one
of them for each. Assign stops as follows.

* (i) On a path treated by (R): the drop-off gets the bringing stop and the pick-up the taking stop of
  the first hand-off of $\pi_0$, both at $u$; the pair with start $s_i$, $1 \le i \le m$, gets the first
  stop of $\gamma_i$, at $y_i$.
* (ii) On a path treated by (F): the drop-off gets the bringing stop and the pick-up the taking stop of
  the last hand-off of $\pi_m$, both at $v$; the pair with end $e_i$, $1 \le i \le m$, gets the last stop
  of $\gamma_i$, at $z_i$.
* (iii) Every segment of type $A$ or $\bar A$ that is on no full path gets one of its stops that (i) and
  (ii) do not give to a drop-off or a pick-up. It has one.

Then every assigned stop is at the city of the pair (or lies in the segment) it is assigned to, and the
assigned stops are pairwise distinct.

*Proof.* The cities are those of Lemma 3.1 and of the definitions of $y_i$ and $z_i$. Call *link stops*
the stops given to drop-offs and pick-ups. They are the two stops of one hand-off per full path, and
different paths have different passengers, so by Lemma 1.4(b) the link stops are pairwise distinct. By
Lemma 3.1: on an (R) path the bringing link stop is a stop of $\gamma_0$ and its landing lies in the
chain of $\pi_0$, and the second leg of the taking link stop lies in the chain of $\pi_0$; on an (F) path
the taking link stop is a stop of $\gamma_{m+1}$ and its second leg lies in the chain of $\pi_m$, and the
landing of the bringing link stop lies in the chain of $\pi_m$.

*The stops of the inner segments.* The first stop of $\gamma_i$, $1 \le i \le m$, on an (R) path has the
landing $s_i = \alpha_{\pi_i}$, which lies in the chain of $\pi_i$. By Lemma 1.4(a) it does not take, so
it is no taking link stop. The landing of a bringing link stop lies in the chain of the passenger $\pi_0$
of an (R) path or of the passenger $\pi_m$ of an (F) path, and $\pi_i$ is neither: $i \ge 1$, its path is
treated by (R), and the passengers of different paths differ. So it is no link stop. In the same way the
last stop of $\gamma_i$, $1 \le i \le m$, on an (F) path has the second leg $e_i = \beta_{\pi_{i-1}}$,
which lies in the chain of $\pi_{i-1}$; it does not bring, and the second leg of a taking link stop lies
in the chain of the $\pi_0$ of an (R) path or of the $\pi_m$ of an (F) path, which $\pi_{i-1}$, with $i -
1 < m$ on an (F) path, is not. These stops lie in the inner segments of the full paths, one per segment,
so they are pairwise distinct, and distinct from the stops of (iii), which lie in other segments.

*(iii).* Let $\rho$ have type $A$ or $\bar A$ and be on no full path, and let a stop $\kappa$ of $\rho$
be a link stop. Suppose $\kappa$ takes. It is not the taking stop of an (F) path, which lies in a segment
of type $\bar B$. So its second leg $\ell'$ lies in the chain of the passenger $\pi_0$ of an (R) path and
follows the first hand-off of $\pi_0$. Follow that chain from $\ell'$ as long as each leg is the successor
of the previous one; these legs lie in $\rho$. If this reaches $\beta_{\pi_0}$, then $\beta_{\pi_0} =
e(\rho)$ and $\rho = \gamma_1$ is on the path, which is excluded. So it stops at a hand-off of $\pi_0$
later than the first, whose bringing stop $\kappa'$ is a stop of $\rho$. $\kappa'$ is no link stop: it
brings, so it does not take; and the bringing link stops belong to first hand-offs on (R) paths and to
hand-offs on (F) paths, while the path of $\pi_0$ is treated by (R) and this hand-off is not its first.
Suppose instead $\kappa$ brings. It is not the bringing stop of an (R) path, which lies in a segment of
type $B$. So its landing $\ell$ lies in the chain of the passenger $\pi_m$ of an (F) path and precedes
its last hand-off. Follow that chain backwards from $\ell$ as long as each leg is the successor of the
previous one; these legs lie in $\rho$. If this reaches $\alpha_{\pi_m}$, then $\alpha_{\pi_m} =
s(\rho)$ and $\rho = \gamma_m$ is on the path. So it stops at a hand-off $(\ell''', \ell'')$ of $\pi_m$
earlier than the last, with $\ell''$ in $\rho$; $\ell''$ leaves a central city, so
$\mathrm{pred}(\ell'')$ lies in $\rho$ and the taking stop $\kappa'$ of this hand-off is a stop of
$\rho$. It is no link stop, by the mirror argument. So $\rho$ has a stop that is no link stop: $\kappa'$,
or any of its stops if none is a link stop. Different segments have different stops. $\square$

Normality is what the payment needs: without it one stop can bring the passenger of a link and take the
passenger of another, and the two links then claim the same landing.

## 6. Proof of Theorem A

If $p = 0$, a feasible plan has no leg and $t = 0$; the empty configuration works. Let $p \ge 1$.

*Step 1: a normal leg system.* By Lemmas 1.2 and 1.4 the plan gives a normal leg system with cost $C$,
within $M$, whose legs are the legs of the plan.

*Step 2: the pairs.* By Lemma 4.1 and alignment, (R) or (F) applies to every full path; choose one and
take its pairs. For every segment $\gamma$ of type $A$ or $\bar A$ on no full path take the pair
$(s(\gamma), e(\gamma);\, x)$, where $x$ is the city of the stop that Lemma 5.1(iii) gives it; it can be
flown by Lemma 2.1(a). For every segment $\gamma$ of type $B$ or $\bar B$ on no full path take the *idle*
pair $(s(\gamma), e(\gamma))$, without a city. Every leg that leaves a hub and every leg that arrives in
a hub now lies in exactly one pair $\kappa$, with hub times $\sigma(\kappa) \le \varphi(\kappa)$: for a
pair with a city because it can be flown, for an idle pair because the legs of a segment follow one
another. The *weight* of a pair at $x$ is $2d_x$ for a drop-off, $2\bar d_x$ for a pick-up and $d_x + \bar
d_x$ for a pair of type $A$ or $\bar A$ (a *crossing*); an idle pair weighs 0. Every pair has
$\sigma(\kappa) + \text{its weight} \le \varphi(\kappa)$: this is what "can be flown" says. A *link* is
the drop-off and the pick-up of one full path: they are at the same city and satisfy (L).

*Step 3: planes and loops of pairs.* If the end of $\kappa$ has a successor, let
$\mathrm{next}(\kappa)$ be the pair whose start is that successor. It leaves the hub where $\kappa$
arrives, and $\varphi(\kappa) \le \sigma(\mathrm{next}\,\kappa)$. $\mathrm{next}$ is injective. The $p$
pairs whose start has no predecessor begin $p$ sequences $\kappa_1, \kappa_2, \dots$ under
$\mathrm{next}$, the *planes*, each ending at a pair whose end has no successor, which arrives in $C_G$.
Along a plane
$$0 \le \sigma(\kappa_1) \le \varphi(\kappa_1) \le \sigma(\kappa_2) \le \varphi(\kappa_2) \le \dots \le
M,$$
so the weights of the pairs before $\kappa_i$ sum to at most $\sigma(\kappa_i)$, those of the pairs after
it to at most $M - \varphi(\kappa_i)$, and all of them to at most $M$. The other pairs lie on cycles of
$\mathrm{next}$; around a cycle the same inequalities force $\sigma = \varphi$ for every pair, so these
*loop pairs* weigh 0. A plane starts in $C_I$ and ends in $C_G$, and each pair leaves the hub where the
previous one arrives, so its pairs of type $A$ number one more than those of type $\bar A$; around a
cycle they are equally many (the count of Lemma 3.1 of the note).

*Step 4: the configuration.* Number the planes $1, \dots, p$. For plane $k$: $\mathrm{Dr}_k$ lists the
cities of its drop-offs in the order of the plane, $\mathrm{Pk}_k$ those of its pick-ups in that order,
and $\mathrm{Cr}_k$ is the multiset of the cities of its crossings. The loop pairs go to plane 1: the
loop drop-offs at the head of $\mathrm{Dr}_1$, the loop pick-ups at the tail of $\mathrm{Pk}_1$, the loop
crossings into $\mathrm{Cr}_1$. $\mathrm{mate}$ sends every pick-up slot to the drop-off slot of its
link. Call this configuration $S^+$.

*Valid.* $|\mathrm{Cr}_k|$ is odd by Step 3. A pick-up and the drop-off of its link are at the same city;
$\mathrm{mate}$ is injective, and there are as many drop-offs as pick-ups, one of each per full path.

*Cost.* The slots and crossings of $S^+$ are the pairs with a city. Lemma 5.1 gives each of them a stop
at its city, that is, a leg of the plan landing there, and different pairs get different stops. So $c(S^+)
\le C$, by an injection into the landings of the plan that preserves the city.

*Role loads.* $\lambda_k$ is the sum of the weights of the pairs of plane $k$ (the loop pairs weigh 0), at
most $M$.

*Links.* Take the link of a drop-off $\kappa$, the $j$-th of plane $u$, and a pick-up $\kappa'$, the
$l$-th of plane $v$, at $x$. $\mathrm{Pre}_u(j)$ is the sum of the weights of the drop-offs listed before
$\kappa$: loop drop-offs, which weigh 0, and, if $\kappa$ is on a plane, drop-offs before it on that
plane. So $\mathrm{Pre}_u(j) \le \sigma(\kappa)$. Likewise $\mathrm{Suf}_v(l) \le M - \varphi(\kappa')$:
the pick-ups listed after $\kappa'$ are later on its plane or are loop pick-ups, and if $\kappa'$ is a
loop pair, $\varphi(\kappa') \le M$ because its end is a leg of the plan. By (L),
$$\mathrm{Pre}_u(j) + d_x + \bar d_x + \mathrm{Suf}_v(l) \le \sigma(\kappa) + d_x + \bar d_x + M -
\varphi(\kappa') \le M.$$
So $M_{\rm tmpl}(S^+) \le M$.

*Passengers.* Let $a_k = (|\mathrm{Cr}_k| - 1)/2$. By Step 3, $\mathrm{Cr}_k$ holds $a_k + 1$ pairs of
type $A$ and $a_k$ of type $\bar A$, the loop pairs included for plane 1. So $\sum_k (a_k + 1)$ is the
number of pairs of type $A$, which is $\#A$: Lemma 4.1 gives $m$ of them on a full path with $m$
segments of type $A$, and the other segments of type $A$ keep their pair. So $S^+$ has $\Lambda + \#A$
passengers in the sense of Definition 5.1 of the note, at least $t$ by Lemma 3.2.

*Step 5: shrinking.* This is Step 6 of the proof of Theorem 5.3. Let $D = \Lambda + \#A - t \ge 0$. If $D
\le \Lambda$, drop $D$ links. Otherwise drop every link and, on each plane, $2b_k$ of the $2a_k + 1$
crossings of $\mathrm{Cr}_k$, with $b_k \le a_k$ and $\sum_k b_k = \#A - t$; this is possible because
$\sum_k a_k = \#A - p \ge \#A - t$. The result $S$ has $t$ passengers, hence $2t - p$ landings, and is
valid; dropping links and crossings in the same orders raises neither the cost, nor a role load, nor a
$\mathrm{Pre}$, a $\mathrm{Suf}$ or a link term. The injection restricts to $S$. $\square$

The proof never uses a route of the planes as a list: only the succession, through $\mathrm{next}$. A
link may join two slots of one plane; Definition 5.2 allows it and nothing above excludes it.

## 7. Consequences

The corollaries assume (T). (AΔ) implies (T), so they hold with "(AΔ) and aligned" in place of the
hypothesis (A1-NS) of the note. They are stated under (T) because (AΔ) also constrains the hub
durations, through $\max(|d_i - d_j|, |\bar d_i - \bar d_j|) \le d_c(i, j) \le \min(d_i + d_j, \bar d_i +
\bar d_j)$: some aligned hub durations, such as $d = (1, 1)$, $\bar d = (1, 4)$, admit no central table
satisfying (AΔ), while all hub durations admit tables satisfying (T).

**Corollary 7.1 (Theorem 5.3 for aligned instances).** Assume (T), an aligned instance and $p \le t$.
Every feasible plan with cost $C$ and makespan $M$ is weakly dominated by a feasible plan without
central flights: the template of the configuration $S$ of Theorem A, of cost $c(S) \le C$ and makespan
$M_{\rm tmpl}(S) \le M$.

*Proof.* Theorem A gives $S$, and Lemma 5.5 of the note makes its template a feasible plan of the
network, flying hub flights only, with that cost and makespan. $\square$

**Corollary 7.2 (Corollary 5.4 for aligned instances).** Under the same hypotheses, every feasible plan
with cost $C$ and makespan $M$ gives a role configuration with $2t - p$ landings, cost at most $C$ and
every $\lambda_k \le M$.

*Proof.* The proof of Corollary 5.4 of the note, with Theorem A for Theorem 5.3: the role configuration
that $S$ schedules has cost $c(S)$, and every $\lambda_k$ is a term of the maximum $M_{\rm tmpl}(S)$.
$\square$

**Corollary 7.3 (Corollary 5.6 for aligned instances).** Under the same hypotheses, with $\mathcal K_S$
and $\mathcal K$ as in Corollary 5.6 of the note,
$$\mathcal F = \mathrm{Min}\,\mathcal K_S = \mathrm{Min}\,\mathcal K,$$
and a list is the Pareto front of the feasible plans iff it is the Pareto front of $\mathcal K_S$. In
particular the front does not depend on the central table, among those that satisfy (T): it is the front
of the clique instance without central flights (Definition 5.8 of the note) with the same hub durations.

*Proof.* The proof of Corollary 5.6 of the note uses (A1-NS) only through Theorem 5.3; Theorem A
replaces it. $\mathcal K_S$ depends on the hub durations and the costs only, and by Lemma 5.5 of the note
its points are points of plans that fly hub flights only; these are the plans of the clique instance
without central flights, each of which is a plan of the network. Lemma 1.7(a) of the note gives the last
claim. $\square$

The proof of Theorem 8.7 of the note uses (A1-NS) only to call Corollary 5.4 and Theorem 5.3. With
Corollary 7.2 and Theorem A in their place, the bounds `roles`, `lagrangian`, `balanced` and `search` of
certificate format v2 hold for an aligned instance and every central table that satisfies (T). The
checkers use this: a certificate may list `T+AL`, the Lean checker and `zeno check` test that its
durations are aligned, and `Cert2.check_sound_aligned` (Theorem 8.8 of the note) is the soundness of the
Lean checker for every central table that satisfies (T).

**Corollary 7.4 (simplification, positive hub durations).** Assume (T), an aligned instance, and $d_i
\ge 1$ and $\bar d_i \ge 1$ for every city. For a feasible plan with cost $C$ and makespan $M$, the pairs
of Step 2 of §6, each flown as a visit of its city, form a feasible plan without central flights, of
cost at most $C$ and makespan at most $M$. ($p \le t$ is not needed.)

*Proof.* A pair with a city has $\sigma + \mathrm{dur}(h, x) + \mathrm{dur}(x, h') \le \varphi$ with two
positive hub durations, so $\sigma < \varphi$. An idle pair is a segment, which contains a hub flight, so
$\sigma < \varphi$ too. Around a cycle of $\mathrm{next}$ every pair has $\sigma = \varphi$ (Step 3), so
there is no loop pair: every pair lies on a plane. Let plane $k$ fly, for each of its pairs with a city
$x$, in order, the leg $h \to x$ leaving at $\sigma$ and the leg $x \to h'$ arriving at $\varphi$; the
first arrives no later than the second leaves because the pair can be flown. For an idle pair, from $h$
to $h$, it waits in $h$. By Step 3 these legs form a route from $C_I$ at time 0, in which each pair
leaves the hub where the previous one arrives; it is non-empty, as the plane has a pair of type $A$, and
it ends in $C_G$, where the last pair of the plane arrives (if that pair is idle, the plane is already
there). Every leg arrives by $M$. The passenger of a link rides the first leg of its drop-off and the
second leg of its pick-up, which leaves no earlier than the first arrives, by (L); the passenger of a
pair of type $A$ rides its two legs. These are $\Lambda + \#A \ge t$ journeys from $C_I$ at time 0 to
$C_G$ on distinct legs (Step 4, *Passengers*); keep $t$ of them. The central landings are those of the
pairs with a city, paid by Lemma 5.1, so the cost is at most $C$. $\square$

With a zero hub duration the pairs can form loops, which are not plans; the template of $S$ is a plan in
every case.

**Remarks.**

1. *Weaker hypothesis.* Theorem A assumes (T), not (AΔ): the central table may be directed, may violate
   the triangle inequality between three central cities, and may have flights longer than both hub
   detours.
2. *Symmetric instances.* Under (S), every instance is aligned and (T) is (H), so Theorem A gives the
   conclusion of Theorem 5.3 under (S) and (H).
3. *The case (A1-NS)* of the note is not covered: (A1-NS) does not imply (T).
4. *Crossed pairs.* The proof uses alignment for one pair of cities per full path. On the instance of
   Example 5.10 ($d = (1, 3)$, $\bar d = (3, 1)$, $t = 3$, $p = 2$, a central flight of 2, which satisfies
   (AΔ)) the conclusion of Theorem A fails for the plan of makespan 8 given there: a valid $S$ with $2t -
   p = 4$ landings has one link and one crossing per plane, or no link and three crossings on a plane; a
   crossing weighs 4 in either city, a drop-off and a pick-up at one city weigh 2 and 6 in some order, so
   some $\lambda_k \ge 4 + 6 = 10$ in the first case and some $\lambda_k = 12$ in the second, and $M_{\rm
   tmpl}(S) \ge 10 > 8$. In the proof, the only full path of that plan has $u = 1$ and $v = 2$, with
   $\bar d_u > \bar d_v$ and $d_v > d_u$: neither (R) nor (F) applies. Theorem A holds, with the same
   proof, for every plan of any instance satisfying (T) that has a normal leg system in which (R) or (F)
   applies to every full path.

## 8. Where the hypotheses are used

* **(AΔ)** enters only through (T), and (T) only in Lemma 2.1: its first and third inequalities bound
  the arrival in a city by the direct flight from the first hub, its second and fourth bound the
  departure by the direct flight to the last hub. Every instance of (AΔ) that is used has the form
  $(C_I, i, j)$, $(i, j, C_I)$, $(C_G, i, j)$ or $(i, j, C_G)$ with $i \ne j$; its three flights exist in
  every network of Definition 1.1. For $i = j$ (a leg $i \to i$) nothing is assumed.
* **Alignment** enters only at the end of Lemma 4.1, in the form (Al) for the pair $(u, v)$ of a full
  path, to make (R) or (F) apply. (R) uses $\bar d_u \le \bar d_v$ once, to fly the pick-up at $u$; (F)
  uses $d_v \le d_u$ once, to fly the drop-off at $v$.
* **$p \le t$** enters only in the shrinking (Step 5), as in Theorem 5.3.
* **Normality** (Lemma 1.4) is used only in Lemma 5.1, for the cost.
* Nothing is assumed on the costs, on zero durations, or on the order of events beyond the routes and
  the chains.

## 9. Numerical checks

`doc/theory/checks/aligned_checks.py` runs the construction of §§1–6 on leg systems with central flights
and re-checks, on every one, each claim above: every move of Lemma 1.4 (it removes a hand-off and leaves
a leg system on the same legs), normality and items (a) and (b); Lemma 2.1(a) on every segment and (b) on
every chain; Lemma 3.1 for every passenger and the count of Lemma 3.2; the pairs of Lemma 4.1 (a
pairing, every pair flown, (L)); the stops of Lemma 5.1 (existence, city, distinctness); the planes and
loops of pairs of Step 3; the validity of $S^+$ and of $S$, the injection, $c(S) \le C$, $M_{\rm tmpl}(S)
\le M$ and $|S| = 2t - p$. The template of $S$ is then built and simulated by `flowplan.simulate`, which
shares no code with the construction, and must be a feasible plan of cost $c(S)$ and makespan $M_{\rm
tmpl}(S)$. With positive hub durations the plan of Corollary 7.4 is checked to have no loop of pairs and
is simulated as well.

*Inputs.* (1) `random`: a generator in which planes wander and passengers board whatever leaves (many
relays); a second one (30% of the draws) that draws routes first and finds chains by search, so that with
zero durations a passenger can be handed backwards along a route; and, for a part of both, a scrambled
succession (successors exchanged at random where the times allow), which gives leg systems with loops.
Instances are aligned with $n \le 4$, hub durations at most 8 and costs at most 9; the central table
satisfies (AΔ) (`atri`, `tight`) or only (T), directed, with flights of up to 13 (`hub`); the flights $i
\to i$ last at most 3; the zero probability is that of a hub duration 0 (the table may then have zero
flights); `big` draws up to 6 planes and 14 passengers instead of 4 and 8. (2) `flow`: plans of the flow
model of `flowplan.py` with random arc weights, negative on central flights; symmetric positive tables
without flights $i \to i$. (3) `tiny`: a small set of legs (one or two routes and up to two zero-time
closed walks, at most 10 legs) on an aligned instance with hub durations at most 2 satisfying (T), with
*every* succession and *every* family of at least $p$ disjoint chains on these legs (a random sample of
3,000 leg systems when a set has more).

| Run (commands from `doc/theory/checks`) | Leg systems | Result |
|---|---|---|
| `python3 aligned_checks.py random 50000 <seed> <table> <zero> [big]` for seeds 1 to 4, tables `atri`, `hub`, `tight`, zero probabilities 0, 0.3, 0.7, with and without `big` (72 runs) | 3,600,000 | every claim holds; 3,294,132 have central legs (30.9 million central legs); 4,574,159 full paths, 483,376 of them with $m \ge 1$ and 162,831 re-paired ($j' \ne m + 1$ or $j \ne 0$); (R) 2,290,093 and (F) 2,284,066 times; 7,646,450 moves of Lemma 1.4 (699,177 exchanges); 374,301 loops of legs in the inputs (371,429 after the normal form, 92,638 without a hub) and 281,908 loops of pairs; 3,600,000 templates and 1,699,666 plans of Corollary 7.4 simulated |
| `python3 aligned_checks.py flow 4000 <seed>` for seeds 101, 102 (needs `highspy`) | 8,000 | every claim holds; 2,437 plans have central legs; 3,469 full paths, 314 with $m \ge 1$, 89 re-paired |
| `python3 aligned_checks.py tiny 3000 <seed> 10 3000` for seeds 1 to 4 | 1,096,496 | every claim holds, on 12,000 sets of legs, 11,840 of them with all their leg systems; 907,303 loops of legs, 699,365 loops of pairs, 163,743 full paths (3,209 with $m = 1$, 1,563 re-paired) |
| `python3 aligned_checks.py ablate 5000 7` | 5,000 each | without the normal form 559 plans fail (a landing pays twice); with the identity pairing 27 fail (the link is late); with (R) on every path 166 fail and with (F) on every path 146 fail (a pair cannot be flown) |
| `python3 aligned_checks.py crossed 5000 8` | 5,000 | the construction stops on a crossed pair $u, v$ on 365 plans and succeeds on the others |
| `python3 aligned_checks.py ex510` | 1 | the construction stops: $u = 1$, $v = 2$ are crossed |

The ablations show that each ingredient is needed and that the checks can fail. These runs test the
proof. The statement itself is tested by experiment E11 of the repository, which compares the fronts with
and without central flights on 20,000 aligned instances and finds no difference. E11 trusts the verdicts
of HiGHS, and the review (§11) found that `flowplan.min_cost` can report "infeasible" for a feasible
model (HiGHS 1.16.0 with presolve; for instance $d = (2, 3, 6)$, $\bar d = (1, 5, 6)$, $c = (6, 6, 0)$, no
central flights, $t = 2$, $p = 1$, $M = 9$, where presolve `off` returns a plan of cost 18 that
`flowplan.simulate` accepts). This cannot affect the runs above, where an "infeasible" only skips a draw.
It did weaken E11 as first run. Since then `min_cost` answers "no plan" only when presolve on and off agree,
and E11 solves every instance a second time with CP-SAT and counts it only if the two solvers agree: the
re-run finds the same result, no counterexample on 20,000 aligned instances and no disagreement.

## 10. Lean plan

**Statement.**

```lean
/-- (Al): no pair of cities is crossed. -/
def Network.Aligned (N : Network n) : Prop := ∀ x y, N.dbar x ≤ N.dbar y ∨ N.d y ≤ N.d x

/-- (T): the triangles of (AΔ) through either hub. -/
def Network.ATriHub2 (N : Network n) : Prop :=
  N.ATriHub ∧ ∀ i j, N.dbar j ≤ N.dbar i + N.dc i j ∧ N.dbar i ≤ N.dc i j + N.dbar j

theorem Network.ATri.hub2 {N : Network n} (h : N.ATri) : N.ATriHub2

theorem schedulableDomination_aligned {N : Network n} (c : Fin n → ℕ) (hpt : p ≤ t)
    (hT : N.ATriHub2) (hAl : N.Aligned) {P : Plan n t p} (hP : Feasible N P) :
    ∃ S : Sched n p, S.Valid ∧ S.size = 2 * t - p ∧ S.cost c ≤ planCost c P ∧
      S.tmpl N.d N.dbar ≤ planMakespan P
```

**Reused as they are.** `schedulableDomination_all` (DominationAll.lean) takes `hA : N.A1NS` only for
`Feasible.split`; after it, it goes through `exists_rewired` (Rewire.lean) and `exists_sched_of`
(SchedBuild.lean). The aligned proof needs neither `Feasible.split` nor `exists_rewired`: it ends in
`exists_sched_of`, which takes the visits of every plane with `PlanesOK N M R` (the local facts `LocOK`,
the prefix bound `pre`, the suffix bound `suf`, `load`, `par`), the passengers' two flights `PaxEnds ℓα
ℓβ`, and `hord`: every passenger rides through one visit, or the visit of its first flight is left no
later than the visit of its second flight is entered. It returns `S` with `S.cost c` at most the landing
cost of the legs of `R` and `S.tmpl ≤ M`, and it does Step 5 (`exists_links`, the shrinking) itself. So
the new development has to deliver exactly:

* for every plane the list of its pairs with a city, each as a `Visit` of two hub legs: a drop-off
  leaves its city on arrival and a pick-up reaches its city as late as it can, so that (L) is `hord` for
  the linked passenger; idle pairs give no visit; the loop pairs are attached to one plane as
  `withLoops` does (drop-offs first, the rest last; they weigh 0), which is `planesOK_withLoops`'s
  argument (`PreOK.zero_append` and its mirror);
* `PlanesOK`, from Step 3 (`TChain.sum_w_le` is the model for the three sums);
* an injection of the $t$ passengers into the links and the pairs of type $A$ (per full path: $\pi_0$
  or $\pi_m$ to the link and the others to the pairs with their start or their end; per other path or
  cycle: every passenger to the pair of the segment of its first leg, or all to that of their last
  leg), which gives `ℓα`, `ℓβ`, `PaxEnds` and `hord`; Lemma 3.2's count is then not needed;
* the cost: the landing cost of the visits is at most `planCost c P`, from the injection of Lemma 5.1.

Also reused: `Feasible.exists_chains` and `ToGoal` (ConverseTri.lean) for the chains of Lemma 1.2;
`KLeg` (Visits.lean) with the key `Fin p × ℕ` (plane and position) to make the legs of a plan distinct;
`Network.ATri`, `Network.ATriHub`, `Network.ATri.hub` (TriSegments.lean); `segment_bound`
(TriSegments.lean) and `ToGoal.arr_add_d_le` (Bridge.lean) are the (S) cases of Lemma 2.1 and show its
induction; `Sched`, `Sched.Valid`, `Sched.tmpl` (SearchGap.lean); `Sched.exists_plan` (Template.lean) for
Corollary 7.1.

**New, in `lean/ZenoFront/`.**

| File | Content |
|---|---|
| `Aligned.lean` | `Network.Aligned`, `Network.ATriHub2`, `Network.ATri.hub2`, `Network.aligned_of_sym`, `aligned_iff_no_crossed` |
| `LegSystem.lean` | Definition 1.1 on keyed legs (`succ` as a partial injection on a `Finset`, the chains), cost, "within $M$", loops are instantaneous; `Feasible.toLegSystem` (Lemma 1.2) |
| `NormalForm.lean` | stops, junctions, hand-offs and their number; the three moves, each with "one hand-off fewer"; `LegSystem.exists_normal` by induction on that number (as `exists_rewired` does with `throughCount`); Lemma 1.4(a), (b) |
| `HubTimes.lean` | segments (start, end, hub times, stops), Lemma 2.1 |
| `FullPaths.lean` | arrows, Lemma 3.1, full paths and their passengers |
| `Repair.lean` | pairs, Lemma 4.1 (R) and (F), Lemma 5.1 |
| `AlignedDomination.lean` | Steps 2–4 of §6: `next`, planes and loops of pairs, the visits, `PlanesOK`, `hord`, the cost; `schedulableDomination_aligned` |

**Changed.** In NSFront.lean, `achievable_dominated_schedPoints`, `minimal_achievable_iff_schedPoints`,
`isParetoFront_achievable_iff_schedPoints`, `minimal_achievable_iff_configPoints`,
`Feasible.exists_roleConfig_of_domination` and `schedulableDomination_template` take `hA : N.A1NS` only to
call `schedulableDomination_all`. State each once under the hypothesis "every feasible plan of `N` gives
such an `S`" and instantiate it with (A1-NS) and with (T) and alignment. In CheckerV2.lean a certificate
lists the assumption `"A1-NS"`; alignment is a property of the hub durations, which the certificate
contains, so a checker can decide it and only (AΔ) of the central table remains an assumption
(`check_sound_A1NS` would get a companion; it has one, `Cert2.check_sound_aligned` in
CheckerAligned.lean, under (T), for the certificates that list `T+AL`). `Shuttle.net` (Counterexamples.lean) is not aligned, which
shows by `Shuttle.shuttle_misses` that alignment cannot be dropped.

**Two points for the statements.** Every bound is stated additively, $\sigma + w \le \varphi$, never as
$w \le \varphi - \sigma$: subtraction in `ℕ` truncates, and "can be flown" must imply $\sigma \le
\varphi$. `Feasible` gives a passenger's route as a permutation of the legs that carry it, as values
(`route.Perm (paxLegs P π)`); `Feasible.toLegSystem` has to lift it to the keyed legs, by a bijection
that the permutation provides, so that the chains are lists of distinct keyed legs even when two legs are
equal as values.

**Order and risk.** `HubTimes` and `Repair` are short inductions and case checks. The cost is in
`NormalForm` (moves on a succession and on chains, with the bookkeeping of junctions) and in
`AlignedDomination` (orbits of `next` as lists per plane). A succession as a partial injection turns the
exchange into the update of two values, where Rewire.lean needs three list surgeries (exchange, cut,
splice). The ledger entry `conj-aligned` can be closed when `schedulableDomination_aligned` and the
aligned forms of Corollary 5.6 are proved.

**As built.** The Lean proof is in `Aligned.lean`, `PartialInj.lean`, `LegSystem.lean`,
`NormalForm.lean`, `HubTimes.lean`, `FullPaths.lean`, `Repair.lean`, `Payment.lean`, `PairSched.lean`
and `AlignedDomination.lean`; the note gives its route (Theorem 5.12). It follows the plan, with these
differences.

* *Statement.* `schedulableDomination_aligned` has the shape that `schedulableDomination_all` has since
  the sub-multiset clause was added: no cost argument, `S.landings ≤ planLandings P`, and `∀ c, S.cost c
  ≤ planCost c P`.
* *Chains (§1).* The chains are a partial injection `cnext` of the legs with the first leg of every
  passenger, not one list per passenger; a leg of a chain without next leg arrives in $C_G$. So
  $\mathrm{next}$ may have pieces that no passenger rides. Lemma 1.4 then needs two moves, each the
  composition of a partial injection with a transposition: the swap, whenever $\mathrm{arr}(b) \le
  \mathrm{dep}(\nu)$, and the exchange otherwise, whether or not the two passengers are the same. The
  shortcut is the swap on one chain; the legs it deletes stay as a piece without passenger. Items (a)
  and (b) of Lemma 1.4 are used through one fact: no stop both brings and takes.
* *Tracks (§§2–3, §6).* Segments, chains, paths of arrows and planes of pairs are tracks of partial
  injections of a finite set (`PartialInj.lean`): lists for the paths of arrows and the planes, relations
  elsewhere. The loop pairs are handled by sums over the cycles, not as lists.
* *Lemma 3.2.* Its count is not used. Every passenger gets a link or a crossing directly
  (`LegSys.OK.exists_pax_pair`): off the full paths, the segment of its first leg if its arrows lead to a
  segment that starts in $C_G$, and the segment that its last leg ends otherwise.
* *Lemma 4.1.* (R) and (F) are both cycles of the *starts* of a full path, applied before
  $\mathrm{seg}$: $s_{j'} \to \dots \to s_{m+1} \to s_{j'}$ for (R) and $s_0 \to \dots \to s_j \to
  s_0$ for (F). The pairs are those of the lemma.
* *Lemma 5.1(iii).* The first stop of a segment off the full paths is a link stop only as the taking
  stop of an (R) path, so only that case of the argument is needed, and it gives the later bringing stop.
* *Steps 3–5.* They are proved on pairs alone (`PairSys`, `PairSched.lean`). A drop-off is flown early
  and every other pair late. `planesOK_withLoops` was generalised to `planesOK_withZero`, for visits
  that weigh nothing without being organised in closed chains.
* *Consequences.* The theorems of NSFront.lean are stated once under `SchedDominated`, the conclusion of
  Theorem 5.3, and instantiated with (A1-NS) and with (T) and alignment. `minimal_achievable_congr_aligned`
  states that the front does not depend on the central table. `Shuttle.net_not_aligned` and
  `Shuttle.not_schedDominated` formalise Remark 4 of §7. The checker of format v2 accepts the assumption
  `T+AL`, (T) for aligned durations, and tests the alignment (`Cert2.aligned_of_check`,
  `Cert2.check_sound_aligned`; Theorem 8.8 of the note).

## 11. Review and open points

**Independent adversarial review.** A reviewer who had not taken part in the proof was asked to break
it: to check every step of §§0–8 (quantifiers, zero durations, ties, self-links, loops, legs equal as
tuples, flights $i \to i$, $t = p$, planes without passengers, every use of (AΔ)), to compare the paper
with the checker, and to look for a counterexample with generators of its own. It found no false step
and no counterexample. Its findings, all taken into account in this version:

1. *A gap.* The simplification of §7 for positive durations was a remark without proof, and "no loop"
   was only justified for loops of legs, not for loops of pairs. It is now Corollary 7.4, with a proof,
   under positive hub durations only.
2. *Shrinking.* $a_k$ was defined on the planes' own pairs although plane 1 also receives the loop
   crossings; Step 4 now sets $a_k = (|\mathrm{Cr}_k| - 1)/2$.
3. *Statements.* "With a crossed pair the statement is false" became "can fail", with the enumeration
   for Example 5.10 (Remark 4); the summary of §0 no longer says that only hub times are used (Lemma 1.4
   compares times at cities); the corollaries are stated under (T), because (AΔ) excludes some aligned hub
   durations; Lemma 1.2 says how chains are read on legs with their planes and positions; "can be flown"
   and Lemma 2.1 are stated additively.
4. *Checker.* It now re-checks the leg system after every move, checks Lemma 1.4(a), (b), Lemma 3.1 for
   every passenger and the count of Lemma 3.2 explicitly, takes inputs with loops (`scramble`, `tiny`),
   and §9 records the command lines and seeds; the control rows were re-run with the final script.
5. *Evidence.* The false "infeasible" of `flowplan.min_cost` reported in §9.

The reviewer's own experiments, with scripts that are not in the repository, covered 1.44 million leg
systems from adversarial generators, 1.72 million from an exhaustive enumeration on small leg sets (the
model of the `tiny` mode), each move of Lemma 1.4 followed by a full check on 80,000 leg systems, and a
comparison of the exact fronts with and without central flights, with infeasibility cross-checked, on
7,400 aligned instances with the shortest tables that (T) allows, 4,000 of them with hub durations that no
(AΔ) table fits: no difference.

**Open points.**

* **Machine-checked.** Theorem A and Corollaries 7.1–7.3 are proved in Lean
  (`schedulableDomination_aligned`, `schedulableDomination_template_aligned`,
  `Feasible.exists_roleConfig_aligned`, `minimal_achievable_iff_schedPoints_aligned`,
  `minimal_achievable_iff_configPoints_aligned`, `isParetoFront_achievable_iff_schedPoints_aligned`),
  with no axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and `conj-aligned` is
  `math.machine-checked`. The remark on Theorem 8.7 after Corollary 7.3 is proved too, as
  `Cert2.check_sound_aligned` (Theorem 8.8 of the note). Corollary 7.4 (the simplification for positive
  hub durations) is not formalised.
* **No known gap.** No step of §§1–7 is marked **GAP**, and the formalisation found none: Lemma 1.4
  and Lemma 5.1, which carry the case analysis, are `LegSys.OK.exists_normal` and `LegSys.OK.pay_inj`.
* **Checkers.** Corollaries 7.2 and 7.3 make the bounds of certificate format v2 valid for aligned
  instances. The solver and both checkers use them: `zeno` certifies an aligned instance whose central
  table satisfies (T) and violates (A1-NS), its certificate lists `T+AL`, and the Lean checker and
  `zeno check` test the alignment and assume (T) (Theorem 8.8 of the note, `Cert2.check_sound_aligned`).
  Experiment E12 compares the fronts certified this way with the fronts of all plans.
* **E11's oracle.** Done: `flowplan.min_cost` accepts "infeasible" only when presolve on and off agree, and
  E11 was re-run with HiGHS and CP-SAT side by side (no counterexample, no disagreement, none unresolved).
