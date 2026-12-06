/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.Examples
public import ZenoFront.Examples.Shuttle

/-!
# The thread theorem on Example 5.10: a check that it is not vacuous

The instance of Example 5.10 of the note (`Shuttle.net`: `d = (1, 3)`, `d̄ = (3, 1)`, a central
flight of duration `2`, two planes and three passengers) has a crossed pair of cities
(`Shuttle.net_not_aligned`), satisfies (AΔ) (`Shuttle.net_ATri`) and has flights of duration at
least `1` between different locations. Its plan `Shuttle.plan` is feasible and flies the central
flight `2 → 1`, empty. So the hypotheses of Theorem 5.24(b) (thread paper: 3.2(b)) and of Corollary
5.25 (thread paper: 3.3) hold on a real plan with a central flight:

* `Shuttle.exists_threadConfig`: Theorem 5.24(b) (thread paper: 3.2(b)) applied to that plan gives a
  thread configuration with one route, a timetable of latest arrival at most `8` and cost at most
  `15`;
* `Shuttle.minimal_threadPoints`: the point `(15, 8)` of the front of all plans
  (`Shuttle.front_point`) is, by Corollary 5.25 (thread paper: 3.3), a minimal point of the thread
  configurations;
* `Shuttle.threadConfig`, with `Shuttle.threadConfig_valid`, `Shuttle.threadDep_isTimetable`,
  `Shuttle.threadConfig_arrival`, `Shuttle.threadConfig_cost`: a configuration with that point,
  decided by the kernel, and `Shuttle.threadConfig_makespan`: its makespan, the least latest
  arrival over all its timetables, is `8`.

The whole front of the instance is not computed here: only this point of it.
-/

@[expose] public section

namespace ZenoFront.Shuttle

/-- Every flight of Example 5.10 between two different locations lasts at least `1`. -/
theorem net_positive : net.Positive :=
  ThreadExamples.positive_of_forall_mem (by decide +kernel)

/-- **Theorem 5.24(b) (thread paper: 3.2(b)) on the plan of Example 5.10**, which flies a central
flight between two crossed cities: a valid thread configuration with one route and a timetable, in
`C_G` by `8`, of cost at most `15`. -/
theorem exists_threadConfig : ∃ K : ThreadConfig 2 2 1, K.Valid ∧ ∃ dep,
    K.IsTimetable net dep ∧ K.arrival net dep ≤ 8 ∧ K.cost c ≤ 15 := by
  obtain ⟨K, hK, dep, hdep, harr, hland⟩ :=
    Feasible.exists_threadConfig (p := 2) (r := 1) net_ATri net_positive
      (plan_feasible dc rfl)
  refine ⟨K, hK, dep, hdep, by rwa [plan_makespan] at harr, ?_⟩
  have := cost_le_planCost_of_le_planLandings hland c
  rwa [plan_cost] at this

/-- **Corollary 5.25 (thread paper: 3.3) on Example 5.10**: the point `(15, 8)` of the front of all
plans is a minimal point of the thread configurations with one route. -/
theorem minimal_threadPoints : Minimal (· ∈ threadPoints net c 2 1) ((15, 8) : ℕ × ℕ) :=
  (minimal_achievable_iff_threadPoints (p := 2) (r := 1) net_ATri net_positive c _).mp
    (front_point net_ATri.hub2 rfl)

/-- The configuration of the plan of Example 5.10: the route `C_G → 2 → 1 → C_I`, the blocks
`(e₃, e₁)` and `(e₂)`, and the connection of the first plane through city 2. -/
def threadConfig : ThreadConfig 2 2 1 where
  route := fun _ => [1, 0]
  block := ![[(0, 2), (0, 0)], [(0, 1)]]
  via := fun _ _ => 1

/-- The departures of its three flights. -/
def threadDep : Fin 1 × ℕ → ℕ := ThreadExamples.ofTable [[6, 3, 1]]

theorem threadConfig_valid : threadConfig.Valid := by decide

theorem threadDep_isTimetable : threadConfig.IsTimetable net threadDep := by decide +kernel

theorem threadConfig_arrival : threadConfig.arrival net threadDep = 8 := by decide +kernel

theorem threadConfig_cost : threadConfig.cost c = 15 := by decide +kernel

/-- **The makespan of the configuration of Example 5.10 is `8`**: its timetable arrives at `8`,
and no timetable of it arrives earlier, since `(15, 8)` is a point of the front. -/
theorem threadConfig_makespan : threadConfig.makespan net = (8 : ℕ) := by
  have hle := threadDep_isTimetable.makespan_le
  rw [threadConfig_arrival] at hle
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  obtain ⟨dep, hdep, harr⟩ := threadConfig.exists_isTimetable_of_makespan_eq hM.symm
  have hmem : ((15, M) : ℕ × ℕ) ∈ threadPoints net c 2 1 :=
    ⟨threadConfig, threadConfig_valid, dep, hdep, by rw [threadConfig_cost, harr]⟩
  rw [← hM] at hle ⊢
  have hM8 : M ≤ 8 := WithTop.coe_le_coe.mp hle
  have := minimal_threadPoints.2 hmem (Prod.mk_le_mk.mpr ⟨le_rfl, hM8⟩)
  have h8M : 8 ≤ M := (Prod.mk_le_mk.mp this).2
  obtain rfl : M = 8 := le_antisymm hM8 h8M
  rfl

end ZenoFront.Shuttle
