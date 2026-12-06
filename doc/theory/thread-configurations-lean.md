# Thread configurations in Lean: design and blueprint

*Plan of a formalisation.* The target is a proof, checked by the Lean kernel in `lean/ZenoFront`, of Theorem 3.2 and
Corollary 3.3 of `doc/theory/thread-configurations.md` ("the paper"): under (AΔ), for $p$ planes and $t = p + r$
passengers, the front is the Pareto set of the thread configurations. The case $r = 1$ is Theorem 7.7 of
`doc/theory/guarantees.md`.

**Machine-checked: Theorem 3.2(a), Theorem 3.2(b) and Corollary 3.3**, on the plans of the note, for every $p$
and $r$ (Stages 1 to 4, every node of §5 but L1). In the note they are Definition 5.23, Theorem 5.24 and
Corollary 5.25:

* `ThreadConfig.exists_plan`, `threadPoints_subset_achievable` (3.2(a), for every central table);
* `Feasible.exists_threadConfig`, `achievable_dominated_threadPoints` (3.2(b), under `Network.ATri` and
  `Network.Positive`);
* `minimal_achievable_iff_threadPoints`, `isParetoFront_achievable_iff_threadPoints`,
  `minimal_achievable_iff_threadMakespanPoints`, `achievable_le_iff_threadPoints` (Corollary 3.3);
* on the way, the counterparts on legs of Lemma 1.2(b), `Feasible.exists_threadSys`, and of Lemma 3.1,
  `ThreadSys.OK.exists_normal` and `ThreadSys.OK.flown_spec`;
* the examples `ThreadExamples.Shuttle` (Example 5.10 of the note, the point $(15, 8)$) and
  `ThreadExamples.TwoThreads` (Example 2.2 of the paper, the point $(15, 22)$), decided by the kernel.
* a check that the theorem is not vacuous (`Threads/NonVacuity.lean`): on the instance of Example 5.10, whose
  cities are crossed and whose plan flies a central flight, `Shuttle.exists_threadConfig`,
  `Shuttle.minimal_threadPoints` and `Shuttle.threadConfig_makespan`.

**Machine-checked since (2026-12-05), node L1 and the finiteness of the family:** the precedence graph and the
longest-walk formula for the makespan (`ThreadConfig.arcs`, `ThreadConfig.feasible_pot_iff`,
`ThreadConfig.Valid.exists_isTimetable_iff_noPosCycle`, `ThreadConfig.Valid.makespan_eq_makespanLP`,
`ThreadConfig.Valid.isGreatest_weight_of_makespan_eq`, on the generic file `Threads/LongestPath.lean`), a
computable list of the configurations and the computed front (`ThreadConfig.enum`,
`ThreadConfig.Valid.exists_mem_enum`, `threadFront`, `isParetoFront_achievable_threadFront`), and a front
evaluated by the kernel (`ThreadExamples.Shuttle.isParetoFront_one`). In the note: Definition 5.26, Theorems
5.27 and 5.28, Example 5.29. The parts of this document written before say "later" or "not planned" for them.

**Machine-checked since (2026-12-06), the counts of Corollary 3.3:** the number $\rho_n$ of routes, the number
of cuts of a list into blocks, the exact length of the list of the configurations and an explicit bound on it
(`ThreadConfig.length_routeLists`, `length_splits`, `ThreadConfig.length_enum`, `ThreadConfig.length_enum_le`,
`length_threadFront_le`, in `Threads/Count.lean`). In the note: Theorem 5.44 and Example 5.46. The precedence
graph is now proved once for the configurations on a network and on a flight graph
(`Threads/BlockSystem.lean`; Definition 5.40 and Theorem 5.41 of the note); the declarations of
`Threads/Precedence.lean` keep their names and statements.

**Flights of duration 0 (2026-12-05).** `Network.Positive` is weakened to `Network.ZeroAcyclic`: the flights of
duration 0 between two different locations form no closed walk (Theorem 5.30 of the note,
`Feasible.exists_threadConfig_of_zeroAcyclic` and the forms of the corollary with the same suffix). The field
`pos` of `ThreadSys.Base` now says that every live leg lasts at least 1 or climbs for a rank of the locations;
`ThreadSys.OK.exists_key` replaces "the time increases along `succ`". With a closed walk of flights of duration
0 the forward loop (S2) can detach a closed tour from a plane, and the statement is open there; an exhaustive
search of plans (`doc/theory/checks/zero_duration_search.py`) found no counterexample.

**What the proof uses of (AΔ) (2026-12-05).** `Network.ATri` enters through one lemma,
`Network.ATri.hop_add_le_endTime`. Its conclusion is now a hypothesis, `Network.WayShortest`: every route from
`a ≠ C_G` to `b ≠ C_I` lasts at least the way of a configuration (Theorem 5.32 of the note, the theorems with
the suffix `_of_wayShortest`). With a symmetric central table it is (AΔ) (`Network.WayShortest.aTri_of_symm`);
with a table that is not symmetric it is weaker and does not imply (T) (`ThreadExamples.AsymWays`). (T) alone
is not proved: step X1 would need that a route between two flown legs is no shorter than the direct flight. No
counterexample was found (the note gives the samples).

**Not machine-checked:** the flow lemmas of the paper as they are written, the counts of Corollary 3.3 (§4).
This document chooses the route, gives the statements that the Lean
files will prove and their order, and says what the kernel will and will not have checked at the end. Lean files
with `sorry` are not allowed in the repository, so the statements to come live here. §3 is the sketch of the proof
on legs that was written for this plan, before the Lean files. The Lean files now check that proof, and its full
text, step for step with the Lean declarations, is the proof of Theorem 5.24 in the note (steps A1 to A3 and B0 to
B7), which was reviewed against the Lean files; §3 was brought into agreement with it and says which step each
of its parts is.

## 0. Summary

* **Route.** Not the time-expanded network of the paper. The plan is kept as its legs, each with its plane and its
  position, and "the next leg of the plane" as a partial injection; a thread is a list of *stops* of planes (§3).
  Lean has this machinery already (`PartialInj.lean`, `LegSystem.lean`) and has no flows, and Mathlib has none
  either (§2.3).
* **What the kernel will have checked.** The statements of Theorem 3.2(a), Theorem 3.2(b) and Corollary 3.3, on the
  plans of the note (`Plan`, `Feasible`, `achievable`), for every $p$ and $r$ (also $r = 0$ and $r = 1$).
* **What it will not have checked.** The proofs of the paper as they are written: Lemma 1.2 and Lemma 3.1 are
  statements about integral flows, and Lean will prove their counterparts on legs (§4). The longest-path formula
  for the makespan and the counts of Corollary 3.3 are left as later nodes.
* **Hypotheses in Lean.** (b) and the corollary: `Network.ATri` and `Network.Positive`, every flight between two
  different locations lasting at least 1, as in the paper (§1). (a): none.
* **Found while designing** (§6): Step 2 of the paper replaces every run by one direct flight; this is not needed.
  (AΔ) is used for the ways of the planes between two flights of the routes, and nowhere else.
* **Size.** About 4,000 to 4,700 lines of Lean in a new directory `lean/ZenoFront/Threads/`, in four stages, each
  one or two pull requests (§5).

## 1. What is to be proved

The model is the one of the note: `Loc`, `Leg`, `Plan n t p`, `Network` (durations `d`, `dbar`, `dc`), `Flies`,
`Feasible`, `planCost`, `planMakespan`, `planLandings`, `achievable`, `Network.ATri` (the map is in
`lean/README.md`). The hub flights are symmetric in it ($C_I \to x$ and $x \to C_I$ last `d x`), the central table
`dc` is arbitrary, costs and times are natural numbers, and there is no flight between the two hubs.

```lean
/-- A thread configuration (Definition 2.1): the cities of the `r` return routes, the block of
every plane, the city of every connection. The flight `(k, i)` is the `i`-th of route `k`. -/
structure ThreadConfig (n p r : ℕ) where
  route : Fin r → List (Fin n)
  block : Fin p → List (Fin r × ℕ)
  via   : Fin p → ℕ → Fin n

structure ThreadConfig.Valid (K : ThreadConfig n p r) : Prop where
  route_ne_nil : ∀ k, K.route k ≠ []
  route_nodup  : ∀ k, (K.route k).Nodup
  blocks       : ((List.finRange p).flatMap K.block).Perm K.flights

/-- h(a, b): 0 if a = b, the direct flight if there is one, w_z otherwise (C_I to C_G). -/
def Network.hop (N : Network n) (z : Fin n) (a b : Loc n) : ℕ

structure ThreadConfig.IsTimetable (K) (N : Network n) (dep : Fin r × ℕ → ℕ) : Prop where
  block  : ∀ k, K.BlockOK N dep k .ci 0 0 (K.block k)
  thread : ∀ k i, i < (K.route k).length → dep (k, i + 1) ≤ dep (k, i) + K.len N (k, i)

def ThreadConfig.arrival (K) (N) (dep) : ℕ              -- the latest arrival in C_G
def ThreadConfig.landings (K) : Multiset (Fin n)        -- the central landings of the planes
def ThreadConfig.cost (K) (c : Fin n → ℕ) : ℕ := cost c K.landings
noncomputable def ThreadConfig.makespan (K) (N) : WithTop ℕ   -- least arrival over the timetables

def threadPoints (N) (c) (p r : ℕ) : Set (ℕ × ℕ) :=
  {x | ∃ K : ThreadConfig n p r, K.Valid ∧ ∃ dep, K.IsTimetable N dep ∧
    (K.cost c, K.arrival N dep) = x}
```

`BlockOK a τ j (f :: fs)` says `τ + N.hop (K.via k j) a (K.orig f) ≤ dep f` and `BlockOK (K.dest f) (dep f + K.len N f)
(j + 1) fs`: the two block inequalities of Definition 2.1. These definitions compile (they are the draft of
`Threads/Config.lean`); the route of a configuration is `C_G`, the cities of `route k`, `C_I`, so $m_k \ge 2$ is
`route k ≠ []`. A plane without block has `block k = []` and flies `C_I → via k 0 → C_G`.

The three theorems:

```lean
/-- Theorem 3.2(a). -/
theorem ThreadConfig.exists_plan {N : Network n} {K : ThreadConfig n p r} (hK : K.Valid)
    {dep : Fin r × ℕ → ℕ} (hdep : K.IsTimetable N dep) :
    ∃ P : Plan n (p + r) p, Feasible N P ∧ planLandings P = K.landings ∧
      planMakespan P = K.arrival N dep

/-- Theorem 3.2(b). -/
theorem Feasible.exists_threadConfig {N : Network n} (hA : N.ATri) (hpos : N.Positive)
    {P : Plan n (p + r) p} (hP : Feasible N P) :
    ∃ K : ThreadConfig n p r, K.Valid ∧ ∃ dep, K.IsTimetable N dep ∧
      K.arrival N dep ≤ planMakespan P ∧ K.landings ≤ planLandings P

/-- Corollary 3.3. -/
theorem minimal_achievable_iff_threadPoints {N : Network n} (hA : N.ATri) (hpos : N.Positive)
    (c : Fin n → ℕ) (x : ℕ × ℕ) :
    Minimal (· ∈ achievable N c (p + r) p) x ↔ Minimal (· ∈ threadPoints N c p r) x
```

with `isParetoFront_achievable_iff_threadPoints` as for the other fronts of the library, and the same two with the
points `(K.cost c, M)` for `K.makespan N = M` in place of `threadPoints` (the two sets have the same minimal
points, since the makespan is attained).

**Hypotheses, against the paper.**

| Paper | Lean |
|---|---|
| (AΔ) | `N.ATri` (TriSegments.lean). In (b) and the corollary only |
| every flight between two different locations lasts at least 1; flights $x \to x$ are ignored | `N.Positive` (Shortest.lean): every flight between two different locations lasts at least 1. The Lean network has flights `city x → city x`, of duration `dc x x` (0 in Example 5.10 of the note), and a plan may fly them: node P0 deletes the legs from a location to itself from the plan first, so the diagonal is not constrained. In (b) and the corollary only |
| $c \ge 0$ | costs are natural numbers |
| the hub flights are symmetric | built into `Network` |
| $1 \le p$, $r \ge 1$ | not needed: $r = 0$ gives the planes without block (Theorem 3.1 of the guarantees paper), and with $p = 0$ both sets are empty |
| the cities of a route are distinct | part of `Valid`; (a) does not use it |

## 2. The choice of a route

### 2.1 The two candidates

* **(A) Flows.** Build in Lean the time-expanded network $N_M$, integral flows on it, the correspondence between
  feasible plans and pairs of flows $(Y, C)$, and the decomposition of a flow into paths; then follow the paper.
* **(B) Legs.** State everything on the legs of the plan. Two variants were considered. *(B1), counting:* a thread
  as a list of empty legs, the packing condition as an inequality between numbers of legs and of planes on the
  ground. *(B2), tokens:* every leg keeps its identity, the planes are a partial injection "next leg", and a
  thread is a list of stops of planes, no stop used twice. (B2) is the one chosen; (B1) has the same
  difficulties as (A) (the surgery of Lemma 3.1 re-decomposes a flow) without its generality.

### 2.2 The three hard steps

| Step of the paper | (A) flows | (B2) tokens |
|---|---|---|
| **Lemma 3.1**: the surgery on a loop of a thread and the minimal counterexample | flows as functions on arcs, $\chi_Q$, $\chi_W$, divergences; the six arc cases of the packing condition; "a walk contains a path"; a minimum over pairs (flow, thread system) | a loop that goes back in time is removed by deleting stops from a list; a loop that goes forward is contracted stop by stop, each contraction changing "next leg" at two legs (§3.3). Packing is "no stop twice" and survives because lists only lose elements. Induction on (number of legs, number of stops) |
| **Step 1 of Theorem 3.2(b)**: $p$ paths that contain every run they meet | the decomposition of a flow of value $p$ on a graph with contracted runs, and the un-contraction | nothing to prove: a run is a sequence of consecutive legs of one plane by definition of a stop |
| **Step 2**: the times of the new routes and the injection of the landings; **Step 3**: iterate | "the old route" of a plane after two re-decompositions; an induction on the number of runs around Steps 1 and 2 | no new route is built. The legs of the planes stay; (AΔ) enters once, when the configuration is read: the way of a plane between two flights of the routes lasts at least the direct flight (a potential, §3.5). Step 3 is the forward contraction again |
| Theorem 3.2(a): the passengers | Lemma 1.2(a), then a decomposition of $C$ into $t$ paths, and the choice of a plane for every passenger on every arc, to produce a `Plan` with labelled legs | the passengers are the tracks of a partial injection on the *segments* of the planes (§3.6); `PartialInj.lean` gives the tracks as lists |
| Lemma 1.2(b): the threads of a plan | the plan as a pair of flows, then a decomposition of $Y - C$ | the tracks of one partial injection on the legs and a count of sources and sinks (§3.2) |

**Shorter.** (B2). (A) needs three pieces that do not exist and are each of the size of a file of the library: the
network and its flows (about 400 lines), path decompositions (600 to 1,000), and the correspondence with `Plan`
in both directions, with passengers' labels (800 or more), before the first line of the paper's proof. (B2) reuses
the tracks of a partial injection (`walk`, `OnTrack`, `Reach`, `source_eq_of_mem_walk`) and the chains of a plan
(`Feasible.exists_chain_idx`, `chainNext`).

**Safer.** They fail in different ways. (A) follows the paper line by line, so it would check the paper's proof,
but against a Lean flow model whose agreement with `Plan` is itself a large proof. (B2) proves the same theorems
about `Plan` directly, by an argument that is not the paper's: the kernel then vouches for the statements of
Theorem 3.2 and Corollary 3.3, and not for the flow lemmas as written. For the question "is the theorem true",
(B2) is the safer one: its end statement has no model in between. §4 lists what stays on paper.

### 2.3 What Mathlib has

Checked in the pinned Mathlib (v4.36.0) by search of the sources.

| Need | Mathlib | Used |
|---|---|---|
| flows, max-flow, decomposition of a flow into paths, Menger | none (`Combinatorics/Optimization` has no flow; no file mentions a flow decomposition) | not needed in (B2) |
| paths in a directed graph | `Quiver.Path`, `SimpleGraph.Walk` (undirected), `Digraph` (definition only) | no: the paths needed are tracks of a partial injection |
| partial injections | `PEquiv` (`Mathlib/Data/PEquiv.lean`), without tracks; the library adds them in `PartialInj.lean` | yes |
| chains in lists | `List.IsChain`, `List.Perm`, `List.Nodup` | yes |
| difference constraints, longest or shortest paths, Bellman–Ford | none | the makespan is defined as an infimum over timetables; the longest-path formula is a later node (L1) |
| minimal elements | `Minimal`, `IsCoinitialFor` | as in the other front theorems |

## 3. The proof on legs

This section is the sketch that the Lean files follow. The proof itself, with every step and its Lean
declarations, is the proof of Theorem 5.24 in the note; where the two differ, the note is right. The parts of
this section are the steps of the note as follows: §3.1 is B1; §3.2 is B0 and B2; §3.3 is B3; §3.4 is B4 and B5;
§3.5 is B6 and B7; §3.6 is A1 to A3. `doc/theory/thread-proof-for-paper.md` has the proof at two shorter lengths,
and §3.1 of the paper says how it corresponds to the flow proof.

### 3.1 Thread systems on legs

A *system* consists of finitely many legs (flights with a departure and an arrival), some of them *live*; a partial
injection `succ` on the live legs, *the next leg of the plane*; and $p$ live legs, the *starts*. It is *sound*
for a bound $M$ if every live leg is a flight that lasts at least 1 and arrives by $M$; `succ ℓ = o` implies that
$o$ leaves where $\ell$ arrives, no earlier; a live leg without next leg arrives in $C_G$; and the live legs
without previous leg are the starts, which are different and leave $C_I$. The time increases along `succ`, so
the live legs are the legs of $p$ routes from $C_I$ to $C_G$ (no closed part).

A *stop* is a live leg $\ell$ that has a next leg $o$: the plane arrives by $\ell$ at $\mathrm{arr}(\ell)$ and
leaves by $o$ at $\mathrm{dep}(o)$. A **step** from a stop $x$ (next leg $o$) to a stop $y$ is

* a *flight*: $y = o$. The thread flies the leg $o$, which is then empty;
* or a *wait back*: $y$ arrives where $o$ leaves, and $\mathrm{arr}(y) \le \mathrm{dep}(o)$. A passenger brought
  by $y$ waits for the plane of $x$.

A **thread** is a list of stops, each followed by a step, the first arriving in $C_G$ and the plane of the last
leaving from $C_I$. A **thread
system of size $r$** is $r$ threads such that **no stop occurs twice** in the $r$ lists together. Its *flown legs*
are the legs $o$ of its flight steps.

Compared with Definition 1.1 of the paper: a node of the time-expanded network is replaced by a stop, a forward
waiting arc by the wait of one plane at one stop, a reversed waiting arc by a wait back. "No stop twice" is
stronger than the packing condition (two planes on one arc are two stops), and it is what a plan gives (§3.2).

### 3.2 The threads of a plan (Lemma 1.2(b))

**Lemma T1.** If every flight between two different locations lasts at least 1, a feasible plan with $p$ planes
and $p + r$ passengers and no leg from a location to itself gives a sound system on its legs (all live, `succ` the
next leg in the plane's list, $M$ the makespan, the landings those of the plan) with a thread system of size $r$.
Every feasible plan gives one without such a leg, no later and with landings among its own (`Feasible.dropLoops`,
step B0 of the note).

*Proof.* Every passenger has a *chain*: legs that carry it, from $C_I$, each leaving the central city where the
previous one arrives, no earlier, the last arriving in $C_G$ (`Feasible.exists_chain_idx`); the chains do not meet.
Define a partial map $\psi$ on the legs: for a leg $\ell$ with next leg $o$, $\psi(\ell) = o$ if $o$ is in no
chain; $\psi(\ell)$ is the leg before $o$ in its chain if there is one; and $\psi(\ell)$ is undefined if $o$ is the
first leg of a chain or if $\ell$ has no next leg. $\psi$ is injective, and $\psi(\ell) = y$ is a step from $\ell$
to $y$. The last leg $z_\pi$ of the chain of a passenger $\pi$ has no preimage, so it starts a track of $\psi$,
which ends at a leg where $\psi$ is undefined: the last leg of a plane, or a leg whose next leg is the first leg
of a chain, hence a stop at $C_I$. The $p + r$ tracks from the $z_\pi$ do not meet and end at different legs, and
at most $p$ of them end at the last leg of a plane. So at least $r$ end at a stop at $C_I$; they start at $C_G$,
and they are threads without common stop. $\square$

### 3.3 The moves

Fix a sound system with a thread system, a bound $M$ on the arrivals of the live legs, and the multiset $\Lambda$
of the central landings of the live legs. Each move gives a sound system with a thread system of the same size,
arrivals at most $M$ and landings a sub-multiset of $\Lambda$.

* **(S1) Shortcut back.** A thread passes the stop $x$ (next leg $o$), then other stops, then a stop $y$ that
  arrives where $o$ leaves (which is where $x$ arrives), with $\mathrm{arr}(y) \le \mathrm{dep}(o)$. Delete the stops between them: $x \to y$ is
  a wait back. Nothing else changes.
* **(C) Contraction** of a step $x \to y$ of a thread, $o$ and $o'$ the next legs of $x$ and $y$. If the step is
  a flight ($y = o$): $y$ is no longer live, and the next leg of $x$ becomes $o'$. If it is a wait back: the next
  leg of $x$ becomes $o'$ and the next leg of $y$ becomes $o$ (the plane that brought the passenger leaves with
  it). In both cases $y$ leaves the thread. Every condition of soundness holds again except, possibly, at $x$,
  whose next leg may now leave from another place or too early; the step from $x$ to the stop after $y$ is the
  old step from $y$, since it only looks at $o'$.
* **(S2) Forward loop.** A thread passes $x$ and later $y$, which arrives where $x$ does, with $\mathrm{arr}(x)
  \le \mathrm{dep}(o')$, $o'$ the next leg of $y$. Contract the steps from $x$ up to $y$, one after the other. At
  the end the next leg of $x$ is $o'$: it leaves where $x$ arrives, no earlier, so the system is sound. The legs
  that the thread flew between $x$ and $y$ are gone, the planes of the loop have exchanged their ends, and no
  other thread has changed: its stops are none of those contracted, so their next legs are the same.
* **(D) Delay.** A thread flies the leg $b$ and then the leg $c$ of one plane, and $\mathrm{arr}(b) <
  \mathrm{dep}(c)$. Fly $b$ later, so as to arrive at $\mathrm{dep}(c)$. The stop $b$ is entered by a flight step,
  so no wait back looks at its arrival.

(S1) is the first case of Lemma 3.1 of the paper and (S2) its second case; Step 1 of Theorem 3.2(b) has no
counterpart; (D) does what Step 3 does, a thread that does not wait forward between two flights of its route (it
is also the remark at the end of the proof of Theorem 7.7 of the guarantees paper). In the note (S1), (S2) with
(C), and (D) are the moves (i), (ii), (iii) of step B3.

### 3.4 The normal form (Lemma 3.1)

**Lemma T2.** With flights that last at least 1, the moves stop. When none applies, for every thread: its flown
legs $f_1, \dots, f_q$ form a walk from $C_G$ to $C_I$ through distinct locations, and $\mathrm{dep}(f_{i+1}) \le
\mathrm{arr}(f_i)$.

*Proof.* (S1), applied when at least one stop lies between $x$ and $y$, keeps the legs and shortens a thread; (S2) loses legs or keeps them, and shortens a thread; (D)
keeps both and increases a departure, bounded by $M$. So (number of live legs, number of stops, $\sum (M -
\mathrm{dep})$) decreases in the lexicographic order. Suppose that no move applies and let $x$, $y$ be two stops
of a thread at one location, $x$ first, with next legs $o$, $o'$. (S2) does not apply: $\mathrm{dep}(o') <
\mathrm{arr}(x)$. If a stop lay between them, (S1) would not apply either: $\mathrm{arr}(y) > \mathrm{dep}(o) \ge
\mathrm{arr}(x) > \mathrm{dep}(o') \ge \mathrm{arr}(y)$. So $y$ follows $x$, and the step is a wait back (a flight
$y = o$ from the location to itself would give $\mathrm{arr}(x) \le \mathrm{dep}(y) < \mathrm{arr}(y) \le
\mathrm{dep}(o')$). Hence a location has at most two stops of the thread, consecutive, and two flown legs arrive
at different locations, none at $C_G$. Two consecutive flown legs $f$, $g$ are separated by one stop, and then
(D) gives $\mathrm{dep}(g) = \mathrm{arr}(f)$, or by two, and then $\mathrm{dep}(g) < \mathrm{arr}(f)$. $\square$

### 3.5 Reading the configuration (Theorem 3.2(b))

**Lemma T3.** Assume (AΔ). A sound system whose threads are as in Lemma T2 gives a valid thread configuration with
a timetable of latest arrival at most $M$ and landings a sub-multiset of $\Lambda$.

*Proof.* The routes are the walks of the flown legs: their inner locations are distinct cities, and there is at
least one since no flight joins the hubs. The block of a plane lists the flown legs on its route, in order, and
the departure of a flight is that of its leg; the thread inequalities are Lemma T2. Between two flown legs $f$,
$g$ of a plane (or before the first, or after the last) the plane flies a route $S$ from $a$ to $b$. If $a = b$
there is nothing to show. If there is a flight $a \to b$, $S$ lasts at least as long: under (AΔ), for a city $b$,
$x \mapsto \mathrm{dur}(x, b)$ (0 at $b$) decreases by at most the duration along every flight, and for a city
$a$ and $b = C_G$, $x \mapsto \mathrm{dur}(a, x)$ (0 at $a$) increases by at most it. Otherwise $a = C_I$, $b = C_G$, the first leg of $S$ lands in a city $z$, the rest lasts at least $\bar
d_z$, and $z$ is the city of the connection. So the departures are a timetable, and every plane is in $C_G$ by
$M$. The landings of the configuration are those of the flown legs, of a leg of every $S$ that ends in a city
other than its origin, and of the first leg of every $S$ from $C_I$ to $C_G$: different live legs. $\square$

Theorem 3.2(b) is Lemmas T1, T2, T3 in a row, with $M$ the makespan of the plan and $\Lambda$ its landings.

### 3.6 The plan of a configuration (Theorem 3.2(a))

The plane of a block flies its ways and its flights at the times of the timetable, each way as soon as it can.
Its legs are cut into *segments* by its flights: the way to the first flight, the ways between two flights, the
way to $C_G$. The flights are empty. A partial injection on the segments sends the segment that ends at the
origin of a flight $e^k_{i+1}$ to the segment that begins at the destination of $e^k_i$: the passenger who gets
off for $e^k_{i+1}$ is taken by the plane that lands with $e^k_i$, and $\mathrm{dep}^k_{i+1} \le \mathrm{dep}^k_i +
\ell^k_i$ says that it is there. The segments without preimage are the first segment of every plane ($p$) and the
segment after the last flight of every route ($r$): they are the $p + r$ passengers, each carried along its track,
which ends in $C_G$ (at the origin of a first flight, or at the end of a plane). A segment on no track (a closed
chain of segments, possible only with ways of duration 0) is flown empty. Neither (AΔ), nor the durations, nor the
distinct cities are used.

## 4. The statements of the paper and their Lean counterparts

| Paper | Lean node | What the kernel will have checked |
|---|---|---|
| Definition 1.1 (thread systems, packing) | `ThreadSys`, `ThreadSys.OK` | the definition on legs of §3.1, not the one on flows |
| Lemma 1.2(a) | inside T-a | only for the systems of configurations. The general statement "a thread system on legs gives passengers" is not planned; it is not used |
| Lemma 1.2(b); Lemma 7.1 of the guarantees paper, "only if" | T1 | the counterpart on legs |
| Definition 2.1 | `ThreadConfig`, `Valid`, `IsTimetable`, `arrival`, `makespan`, `landings` | the definition itself |
| "The makespan is a longest path" | L1 (later) | until then, only that the makespan is attained and that the pointwise minimum of two timetables is one |
| Lemma 3.1; Lemma 7.6 of the guarantees paper | T2 | the counterpart on legs: flown legs through distinct locations |
| Theorem 3.2(a); Theorem 7.7(a) | T-a | the statement |
| Theorem 3.2(b); Theorem 7.7(b) | T-b | the statement, with `N.Positive` |
| Corollary 3.3, "$F(M)$ is the least cost of a configuration of makespan at most $M$" | C | the statement, as an equality of minimal points and of Pareto fronts |
| Corollary 3.3, the counts ($\rho_n$, the number of lists) | none | not planned |
| Theorem 7.2 of the guarantees paper (return bound, under (T)) | none | not a consequence of Theorem 3.2 under (T); under (AΔ) it follows from T-b and is a possible later node |
| §§4 to 6 of the paper (data) | none | — |

## 5. Nodes, files, estimates, order

All files are new, in `lean/ZenoFront/Threads/`; `ZenoFront.lean` gets one import line per file and no other
existing Lean file changes. Lines are estimates of Lean with docstrings.

| Node | Statement | File | Depends on | Lines |
|---|---|---|---|---|
| D1 | `ThreadConfig`, `Valid`, `Network.hop`, `IsTimetable`, `arrival`, `landings`, `cost`, `threadPoints`, decidability for the examples | `Config.lean` | `Plan`, `Converse` | 200 |
| D2 | `makespan`: attained (`exists_isTimetable_arrival_eq`), `IsTimetable.min` (the minimum of two timetables), `makespan_le` | `Config.lean` | D1 | 150 |
| A1 | the legs of the plane of a block; `PlaneFeasible`; its landings and its end | `ConfigPlan.lean` | D1 | 350 |
| A2 | the partial injection on segments, its sources, the passenger of a segment | `ConfigPax.lean` | A1, `PartialInj` | 250 |
| A3 | every passenger's legs form a route from $C_I$ to $C_G$ | `ConfigPax.lean` | A2 | 300 |
| **T-a** | `ThreadConfig.exists_plan`, `threadPoints_subset_achievable` | `ConfigPax.lean` | A1, A3 | 60 |
| E1 | Example 5.10 of the note (makespan 8, $r = 1$) and Example 2.2 of the paper (point $(15, 22)$, $r = 2$) as valid configurations with timetables, by `decide` | `Examples.lean` | D1, T-a | 120 |
| S1 | `ThreadSys`, `Step`, `ThreadSys.OK` and the relaxed `OKExcept x`, the measure, landings and bound | `System.lean` | `PartialInj`, `Plan` | 250 |
| S2 | under `OK` and `N.Positive`: every live leg is on the track of a start; the track of a start is a route from $C_I$ to $C_G$ | `System.lean` | S1 | 150 |
| P1 | `Network.toward`: the potentials of §3.5, and "a route from $a$ to $b$ lasts at least the direct flight", "a route from $C_I$ to $C_G$ lasts at least $w_z$, $z$ its first landing" | `Shortest.lean` | `TriSegments` | 200 |
| **T1** | `Feasible.exists_threadSys` | `OfPlan.lean` | S1, P0, `LegSystem` | 350 |
| M1 | (S1) `shortcut` | `Moves.lean` | S1 | 120 |
| M2 | (C) `contract_flight`, `contract_back`: `OKExcept x` is kept | `Moves.lean` | S1 | 350 |
| M3 | (S2) `contract_loop`: induction on the stops of the loop | `Moves.lean` | M2 | 150 |
| M4 | (D) `delay` | `Moves.lean` | S1 | 150 |
| **T2** | `ThreadSys.OK.exists_normal` (well-founded induction) and the properties of the flown legs | `Normal.lean` | M1, M3, M4, S2 | 400 |
| X1 | one way of a plane: duration and landings (from P1) | `Extract.lean` | P1 | 150 |
| X2 | the configuration of a normal system: routes, blocks, `Valid` | `Extract.lean` | T2, S2 | 350 |
| X3 | its timetable, arrival and landings | `Extract.lean` | X1, X2 | 350 |
| **T-b** | `Feasible.exists_threadConfig`, `achievable_dominated_threadPoints` | `Front.lean` | T1, T2, X3 | 60 |
| **C** | `minimal_achievable_iff_threadPoints`, `isParetoFront_achievable_iff_threadPoints`, the forms with `makespan`, and $r = 1$ (Theorem 7.7) | `Front.lean` | T-a, T-b, D2 | 100 |
| N | the statements at the end of §5 of the note, ledger and blueprint entries, `lean/README.md` | — | C | — |
| L1 | done: the makespan is the largest weight of a walk of the precedence graph, and is computable | `LongestPath.lean`, `Precedence.lean` | D2 | 760 |
| F1 | done: a computable list of the configurations, and the computed front | `Finite.lean`, `FiniteExamples.lean` | L1, C | 500 |
| P0 | a feasible plan without leg from a location to itself, no later and with landings among the plan's | `OfPlan.lean` | `Plan` | 200 |

```mermaid
graph TD
  D1 --> D2
  D1 --> A1 --> A2 --> A3 --> Ta[T-a]
  A1 --> Ta
  D1 --> E1
  Ta --> E1
  S1 --> S2
  S1 --> T1
  S1 --> M1
  S1 --> M2 --> M3
  S1 --> M4
  M1 --> T2
  M3 --> T2
  M4 --> T2
  S2 --> T2
  P1 --> X1
  T2 --> X2
  S2 --> X2
  X1 --> X3
  X2 --> X3
  T1 --> Tb[T-b]
  T2 --> Tb
  X3 --> Tb
  Ta --> C
  Tb --> C
  D2 --> C
  C --> N
  D2 --> L1
  P0 --> T1
```

**Order and pull requests.** Each pull request builds with `lake build --wfail`, passes the axiom audit (`propext`,
`Classical.choice`, `Quot.sound` only) and has no `sorry`.

1. *Stage 1.* D1, D2, A1 to A3, T-a, E1: Theorem 3.2(a) is machine-checked. About 1,400 lines.
2. *Stage 2.* S1, S2, P1: the library for (b), with its own small lemmas as tests. About 600 lines.
3. *Stage 3.* T1, then M1 to M4 and T2: the counterparts of Lemma 1.2(b) and Lemma 3.1. About 1,500 lines. M2 is
   the node with the most cases; T2 the one with the most bookkeeping.
4. *Stage 4.* X1 to X3, T-b, C, then N. About 1,100 lines.

The risks, in order: X2 and X3 (indices of flights against positions in lists), M2 (every field of soundness, twice),
A3 (a permutation between the legs of a passenger in plane order and in track order).

## 6. What the design found

None of these is an error of the paper.

1. **Step 2 does more than is needed.** The paper replaces every run of a thread by one direct flight, which is
   where a new forward wait can appear and why Step 3 iterates around Steps 1 and 2. A run through distinct
   locations is already a sequence of flights of a return route, flown one after the other by one plane, once the
   plane does not wait inside it (move (D)). So (AΔ) is not used on the threads. It is used on the ways of the
   planes between two flights of the routes, to say that the direct flight, or $C_I \to z \to C_G$, is no longer
   than what the plane flew. The configurations obtained may have longer routes than the paper's; both are thread
   configurations.
2. **Packing by tokens.** On legs the threads of a plan have no common stop, which is stronger than the packing
   condition and is preserved by the moves for a trivial reason. The six arc cases of Lemma 3.1 have no
   counterpart.
3. **The diagonal.** The Lean network has flights $x \to x$, and Example 5.10 of the note gives them the duration
   0. A hypothesis "every flight lasts at least 1" on the diagonal too would exclude that instance, so (b) first
   deletes the legs from a location to itself (node P0); what "flights $x \to x$ are ignored" means in the paper.
4. **(a) needs no hypothesis** beyond validity and the timetable; it does not use that the cities of a route are
   distinct.

## 7. Rules for the Lean files

Module docstrings with main definitions and results; a docstring on every definition and main theorem; small
lemmas and a small API per notion; structures with named fields for the conclusions with several parts; no
non-terminal `simp`; no new name with an upper-case assumption suffix; helper lemmas `private` where no other file
needs them. The directory imports `Plan`, `Converse`, `Checker` (for `achievable`), `TriSegments`, `PartialInj`,
`LegSystem` and `NonSymmetric` (the append lemmas of routes); after the move of the library into directories only
these import lines change.

## 8. Review of the written proof on legs

The proof of Theorem 5.24 in the note (steps A1 to A3, B0 to B7) was reviewed once, by a reviewer who was given
that text and the Lean files only, and who had not taken part in either. The question was whether each step
follows and whether it says what the Lean declaration it cites says (hypotheses, quantifiers, indices).

**Verdict.** No error: every step follows and matches its declarations; the statements of Theorem 5.24 and
Corollary 5.25 say what `ThreadConfig.exists_plan`, `Feasible.exists_threadConfig` and the four theorems of
`Front.lean` prove, with the same hypotheses.

**Corrected in the text.**

1. "Where the hypotheses are used" said that flights of at least 1 are needed in steps B1, B3 and B5. The strict
   inequality $\mathrm{dep} < \mathrm{arr}$ is needed in B1 only (no closed chain of live legs); B3 (iii) and B5
   quote it, as Lean does, where $\le$ would do.
2. Step B5 said that the chain of inequalities for a flight step "is where a flight from a location to itself is
   excluded"; step B0 has removed those legs already. Reworded.
3. Step B3 (ii) split a contraction into "flight step" and "wait back", which the definition of a step does not
   make exclusive; the split is now on $y = o$ or $y \ne o$, as in `ThreadSys.contract`.
4. Two one-line arguments were missing: that the $p + r$ sources of step A2 are different
   (`ThreadConfig.Valid.srcSeg_injective`), and that the leg $c$ of a delay is not the delayed leg.
5. Step B7: the city of a connection is the first landing of the piece "if it has a leg and it lands in a city"
   (`firstCity`); the step uses the five properties of the flown legs, not normality. Step B4: "normal" does not
   include "sound" (`ThreadSys.Normal`). Step B5: the first bullet is conditional on a flown leg existing, which
   the second proves. Step B0 is named among the reasons why the landings decrease. Seven declarations without
   content were added to "Left to Lean".

**Not changed, because they are in a numbered statement or in Lean** (reported to the owner).

1. Definition 5.23 agrees with Lean for valid configurations, which are the only ones in $\mathcal T$. For an
   invalid one the two differ: the text counts the cities of the routes as landings, Lean
   (`ThreadConfig.blockLandings`) the destinations of the flights in the blocks; `ThreadConfig.len` gives the
   duration 0 to a flight that does not exist; a block is in Lean a list of pairs $(k, i)$, which validity
   forces to be flights of the routes; `Network.hop` is $w_z$ for every pair without flight.
2. Definition 5.23 does not say that the latest arrival is 0 for $p = 0$ (`Finset.sup`, the convention of the
   makespan of a plan). For $n = 0$ and $p \ge 1$ there is no configuration and no feasible plan.
3. The docstrings of `Threads/` number the results after the working paper (Definition 2.1, Theorem 3.2,
   Corollary 3.3), and the header of `Extract.lean` names `exists_route_of_flown` for `exists_route_of_nodup`.
4. The Lean line of Definition 1.2 of the note places `achievable` in `Checker.lean`; it is in `Model/Front.lean`.

**Not reviewed.** Lemma 3.2(a) and Lemma 1.7(a) of the note as written (their Lean counterparts say what steps
B2 and the corollary use), and the two shorter versions of `doc/theory/thread-proof-for-paper.md`.
