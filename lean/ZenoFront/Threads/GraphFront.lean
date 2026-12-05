/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.GraphExtract
public import ZenoFront.Threads.Front

/-!
# The front of a flight graph for `t = p + r` is that of its thread configurations

Theorem 4.2 and Corollary 4.3 of `doc/theory/general-graphs.md`, for `p` planes and `p + r`
passengers, on the plans of a flight graph (`GFeasible`, `gAchievable`). The graph may be
directed, lack any flight and have flights between the hubs; no triangle inequality is assumed.
The only hypothesis is on the flights of duration `0` between different locations: they form no
closed walk (`FlightGraph.ZeroAcyclic`), which holds when every flight between different
locations lasts at least `1` (`FlightGraph.Positive`).

## Main results

* `ZenoFront.GFeasible.exists_gThreadConfig`: **Theorem 4.2(b)**. Every feasible plan of the
  graph is weakly dominated by a thread configuration on the graph with a timetable, whose
  landings are among the plan's.
* `ZenoFront.minimal_gAchievable_iff_gThreadPoints`,
  `ZenoFront.isParetoFront_gAchievable_iff_gThreadPoints`,
  `ZenoFront.gAchievable_le_iff_gThreadPoints`: **Corollary 4.3**. The front is the Pareto set of
  the thread configurations on the graph.
* `ZenoFront.minimal_gAchievable_iff_gThreadMakespanPoints`: the same with the makespans of the
  configurations, the least arrivals over their timetables.
* The same results with the suffix `_of_positive`: under `FlightGraph.Positive`.
* `ZenoFront.minimal_achievable_iff_gThreadPoints`,
  `ZenoFront.isParetoFront_achievable_iff_gThreadPoints`: a network is a flight graph, so its
  front is that of the thread configurations on its flight graph, without triangle inequality.
-/

@[expose] public section

namespace ZenoFront

variable {n p r : ℕ} {U : FlightGraph n}

/-- **Theorem 4.2(b) of the graph paper (every plan of a flight graph is dominated by a thread
configuration on the graph).** If the flights of duration `0` between different locations form
no closed walk, every feasible plan of the flight graph with `p` planes and `p + r` passengers
gives a thread configuration that is valid on the graph, with a timetable whose planes are in
`C_G` by the makespan of the plan, and whose central landings form a sub-multiset of those of
the plan. The graph may be directed, lack any flight and have flights between the hubs. -/
theorem GFeasible.exists_gThreadConfig (hZ : U.ZeroAcyclic) {P : Plan n (p + r) p}
    (hP : GFeasible U P) :
    ∃ K : GThreadConfig n p r, K.Valid U ∧ ∃ dep, K.IsTimetable U dep ∧
      K.arrival U dep ≤ planMakespan P ∧ K.landings ≤ planLandings P := by
  obtain ⟨hP', hnl, hmk, hland⟩ := hP.dropLoops
  obtain ⟨S, hS, hSland⟩ := hP'.exists_threadSys hZ hnl
  obtain ⟨S', hS', hN, hland'⟩ := ThreadSys.OK.exists_normal _ _ _ S rfl rfl rfl hS
  obtain ⟨K, hK, dep, hdep, harr, hKland⟩ := hS'.exists_gThreadConfig (hS'.flown_spec hN)
  exact ⟨K, hK, dep, hdep, harr.trans hmk, hKland.trans (hland'.trans (hSland ▸ hland))⟩

/-- **Theorem 4.2(b) under (P).** If every flight between two different locations lasts at
least `1`, every feasible plan of the flight graph with `p` planes and `p + r` passengers gives
a valid thread configuration on the graph with a timetable, no later, whose central landings
form a sub-multiset of those of the plan. -/
theorem GFeasible.exists_gThreadConfig_of_positive (hpos : U.Positive) {P : Plan n (p + r) p}
    (hP : GFeasible U P) :
    ∃ K : GThreadConfig n p r, K.Valid U ∧ ∃ dep, K.IsTimetable U dep ∧
      K.arrival U dep ≤ planMakespan P ∧ K.landings ≤ planLandings P :=
  hP.exists_gThreadConfig hpos.zeroAcyclic

/-- **Theorem 4.2(b), on points.** The point of every feasible plan of the flight graph with
`p` planes and `p + r` passengers is weakly dominated by the point of a thread configuration on
the graph with a timetable. -/
theorem gAchievable_dominated_gThreadPoints (hZ : U.ZeroAcyclic) (c : Fin n → ℕ) :
    ∀ y ∈ gAchievable U c (p + r) p, ∃ x ∈ gThreadPoints U c p r, x ≤ y := by
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨K, hK, dep, hdep, harr, hland⟩ := hP.exists_gThreadConfig hZ
  exact ⟨_, ⟨K, hK, dep, hdep, rfl⟩,
    Prod.le_def.mpr ⟨cost_le_planCost_of_le_planLandings hland c, harr⟩⟩

/-- **Corollary 4.3 of the graph paper (the front of a flight graph for `t = p + r`).** If the
flights of duration `0` between different locations form no closed walk, the minimal (cost,
makespan) points of the feasible plans of the flight graph with `p` planes and `p + r`
passengers are the minimal points of the thread configurations on the graph with `r` routes. -/
theorem minimal_gAchievable_iff_gThreadPoints (hZ : U.ZeroAcyclic) (c : Fin n → ℕ) (x : ℕ × ℕ) :
    Minimal (· ∈ gAchievable U c (p + r) p) x ↔ Minimal (· ∈ gThreadPoints U c p r) x :=
  (minimal_iff_of_subset_of_dominated (gThreadPoints_subset_gAchievable U c)
    (gAchievable_dominated_gThreadPoints hZ c) x).symm

/-- **Corollary 4.3, Pareto-front form.** A list of points is the Pareto front of the feasible
plans of the flight graph with `p` planes and `p + r` passengers iff it is the Pareto front of
the thread configurations on the graph. -/
theorem isParetoFront_gAchievable_iff_gThreadPoints (hZ : U.ZeroAcyclic) (c : Fin n → ℕ)
    (F : List (ℕ × ℕ)) :
    IsParetoFront (gAchievable U c (p + r) p) F ↔ IsParetoFront (gThreadPoints U c p r) F :=
  (isParetoFront_iff_of_subset_of_dominated (gThreadPoints_subset_gAchievable U c)
    (gAchievable_dominated_gThreadPoints hZ c) F).symm

/-- **Corollary 4.3, as a function of the level.** Some feasible plan of the flight graph has
cost at most `C` and makespan at most `M` iff some thread configuration on the graph has cost at
most `C` and a timetable of latest arrival at most `M`. -/
theorem gAchievable_le_iff_gThreadPoints (hZ : U.ZeroAcyclic) (c : Fin n → ℕ) (y : ℕ × ℕ) :
    (∃ x ∈ gAchievable U c (p + r) p, x ≤ y) ↔ ∃ x ∈ gThreadPoints U c p r, x ≤ y :=
  ⟨fun ⟨x, hx, hxy⟩ =>
      let ⟨x', hx', hle⟩ := gAchievable_dominated_gThreadPoints hZ c x hx
      ⟨x', hx', hle.trans hxy⟩,
    fun ⟨x, hx, hxy⟩ => ⟨x, gThreadPoints_subset_gAchievable U c hx, hxy⟩⟩

/-- **Corollary 4.3 under (P).** -/
theorem minimal_gAchievable_iff_gThreadPoints_of_positive (hpos : U.Positive) (c : Fin n → ℕ)
    (x : ℕ × ℕ) :
    Minimal (· ∈ gAchievable U c (p + r) p) x ↔ Minimal (· ∈ gThreadPoints U c p r) x :=
  minimal_gAchievable_iff_gThreadPoints hpos.zeroAcyclic c x

/-- **Corollary 4.3 under (P), Pareto-front form.** -/
theorem isParetoFront_gAchievable_iff_gThreadPoints_of_positive (hpos : U.Positive)
    (c : Fin n → ℕ) (F : List (ℕ × ℕ)) :
    IsParetoFront (gAchievable U c (p + r) p) F ↔ IsParetoFront (gThreadPoints U c p r) F :=
  isParetoFront_gAchievable_iff_gThreadPoints hpos.zeroAcyclic c F

/-- The points (cost, makespan) of the valid thread configurations on a flight graph that have
a timetable. -/
def gThreadMakespanPoints (U : FlightGraph n) (c : Fin n → ℕ) (p r : ℕ) : Set (ℕ × ℕ) :=
  {x | ∃ K : GThreadConfig n p r, K.Valid U ∧ K.makespan U = (x.2 : WithTop ℕ) ∧ K.cost c = x.1}

theorem gThreadMakespanPoints_subset (U : FlightGraph n) (c : Fin n → ℕ) :
    gThreadMakespanPoints U c p r ⊆ gThreadPoints U c p r := by
  rintro ⟨C, M⟩ ⟨K, hK, hM, hC⟩
  obtain ⟨dep, hdep, harr⟩ := K.exists_isTimetable_of_makespan_eq hM
  exact ⟨K, hK, dep, hdep, by rw [hC, harr]⟩

theorem gThreadPoints_dominated (U : FlightGraph n) (c : Fin n → ℕ) :
    ∀ y ∈ gThreadPoints U c p r, ∃ x ∈ gThreadMakespanPoints U c p r, x ≤ y := by
  rintro _ ⟨K, hK, dep, hdep, rfl⟩
  have hle := hdep.makespan_le
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  refine ⟨(K.cost c, M), ⟨K, hK, hM.symm, rfl⟩, Prod.le_def.mpr ⟨le_rfl, ?_⟩⟩
  rw [← hM] at hle
  exact WithTop.coe_le_coe.mp hle

/-- **Corollary 4.3, with the makespans of the configurations.** The front of the flight graph
for `p` planes and `p + r` passengers is the set of the minimal points (cost, makespan) of the
valid thread configurations on the graph, the makespan of a configuration being the least
latest arrival over its timetables. -/
theorem minimal_gAchievable_iff_gThreadMakespanPoints (hZ : U.ZeroAcyclic) (c : Fin n → ℕ)
    (x : ℕ × ℕ) :
    Minimal (· ∈ gAchievable U c (p + r) p) x ↔ Minimal (· ∈ gThreadMakespanPoints U c p r) x :=
  (minimal_gAchievable_iff_gThreadPoints hZ c x).trans
    (minimal_iff_of_subset_of_dominated (gThreadMakespanPoints_subset U c)
      (gThreadPoints_dominated U c) x).symm

/-! ### Networks without triangle inequality -/

/-- **The front of a network without triangle inequality.** A network is a flight graph, so if
its flights of duration `0` between different locations form no closed walk, the minimal points
of its feasible plans with `p` planes and `p + r` passengers are the minimal points of the
thread configurations on its flight graph, whose ways are simple paths. Neither (AΔ) nor the
hub triangles (T) are assumed. This is not Theorem 5.24 of the note without (AΔ): the family is
`GThreadConfig`, in which a way is any simple path of the complete network and all its landings
are counted, not `ThreadConfig`, in which a way is a direct flight. -/
theorem minimal_achievable_iff_gThreadPoints {N : Network n} (hZ : N.ZeroAcyclic)
    (c : Fin n → ℕ) (x : ℕ × ℕ) :
    Minimal (· ∈ achievable N c (p + r) p) x ↔ Minimal (· ∈ gThreadPoints N.toGraph c p r) x := by
  rw [achievable_eq_gAchievable]
  exact minimal_gAchievable_iff_gThreadPoints (U := N.toGraph) hZ c x

/-- **The front of a network without triangle inequality, Pareto-front form.** -/
theorem isParetoFront_achievable_iff_gThreadPoints {N : Network n} (hZ : N.ZeroAcyclic)
    (c : Fin n → ℕ) (F : List (ℕ × ℕ)) :
    IsParetoFront (achievable N c (p + r) p) F ↔
      IsParetoFront (gThreadPoints N.toGraph c p r) F := by
  rw [achievable_eq_gAchievable]
  exact isParetoFront_gAchievable_iff_gThreadPoints (U := N.toGraph) hZ c F

end ZenoFront
