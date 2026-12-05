/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.GraphClique
public import ZenoFront.Threads.Examples
public import ZenoFront.Examples.Ex611

/-!
# Thread configurations on flight graphs: two instances checked by the kernel

* `GraphThreads.Path`: the path `C_I – a – b – C_G` of Example 5.9 of the note, on which the
  reduction of arXiv:2304.14659 fails. With two planes and three passengers the point `(8, 8)`
  is the point of a thread configuration on the path, with one return route `C_G → b → a → C_I`
  and ways of two and three flights; the hypothesis of the theorem on flight graphs holds, so
  the front of the path is that of its thread configurations.
* `GraphThreads.HubFlight`: Example 4.5 of `doc/theory/general-graphs.md`, a graph with a flight
  between the hubs. The return route is that single flight, without city, and the ways are the
  hub flight: the point `(0, 9)`.

## Main results

* `ZenoFront.GraphThreads.Path.mem_gThreadPoints`,
  `ZenoFront.GraphThreads.Path.minimal_gAchievable_iff`,
  `ZenoFront.GraphThreads.Path.exists_gThreadConfig`.
* `ZenoFront.GraphThreads.HubFlight.mem_gThreadPoints`,
  `ZenoFront.GraphThreads.HubFlight.minimal_gAchievable_iff`.
-/

@[expose] public section

namespace ZenoFront

namespace GraphThreads

/-- Positive durations from the finitely many flights of a flight graph. -/
theorem positive_of_forall_mem {n : ℕ} {U : FlightGraph n}
    (h : ∀ a ∈ allLocs n, ∀ b ∈ allLocs n, a ≠ b → ∀ u ∈ (U.dur a b).toList, 0 < u) :
    U.Positive :=
  fun a b hab τ hτ => h a (mem_allLocs a) b (mem_allLocs b) hab τ (by simp [hτ])

namespace Path

open Ex611

/-- The configuration on the path of Example 5.9: the route `C_G → b → a → C_I`; the first
plane flies `C_I a b`, the flight `b → a`, and `a b C_G`; the second flies `C_I a`, the flight
`a → C_I`, `C_I a b C_G`, the flight `C_G → b`, and `b C_G`. -/
def config : GThreadConfig 2 2 1 where
  route := fun _ => [1, 0]
  block := ![[(0, 1)], [(0, 2), (0, 0)]]
  way := ![![[.city 0, .city 1], [.city 1, .cg]] ∘ Fin.ofNat 2,
    ![[.city 0], [.city 0, .city 1, .cg], [.cg]] ∘ Fin.ofNat 3]

/-- The departures of the three flights. -/
def dep : Fin 1 × ℕ → ℕ := ThreadExamples.ofTable [[6, 3, 1]]

/-- Every flight of the path between two different locations lasts at least `1`. -/
theorem U_positive : U.Positive := positive_of_forall_mem (by decide +kernel)

theorem config_valid : config.Valid U := by decide +kernel

theorem dep_isTimetable : config.IsTimetable U dep := by decide +kernel

theorem arrival_eq : config.arrival U dep = 8 := by decide +kernel

theorem cost_eq : config.cost c = 8 := by decide +kernel

/-- The point `(8, 8)` of Example 5.9 is the point of a thread configuration on the path. -/
theorem mem_gThreadPoints : ((8, 8) : ℕ × ℕ) ∈ gThreadPoints U c 2 1 :=
  ⟨config, config_valid, dep, dep_isTimetable, by rw [cost_eq, arrival_eq]⟩

/-- The front of the path of Example 5.9 for two planes and three passengers is that of its
thread configurations with one route. -/
theorem minimal_gAchievable_iff (x : ℕ × ℕ) :
    Minimal (· ∈ gAchievable U c (2 + 1) 2) x ↔ Minimal (· ∈ gThreadPoints U c 2 1) x :=
  minimal_gAchievable_iff_gThreadPoints_of_positive U_positive c x

/-- The plan of Example 5.9, which flies a closed walk `C_G b C_G`, gives a thread
configuration on the path that ends by `8` and lands among its landings. -/
theorem exists_gThreadConfig :
    ∃ K : GThreadConfig 2 2 1, K.Valid U ∧ ∃ dep, K.IsTimetable U dep ∧
      K.arrival U dep ≤ 8 ∧ K.cost c ≤ 8 := by
  obtain ⟨K, hK, dep, hdep, harr, hland⟩ :=
    GFeasible.exists_gThreadConfig_of_positive (p := 2) (r := 1) U_positive plan_feasible
  exact ⟨K, hK, dep, hdep, plan_makespan ▸ harr,
    plan_cost ▸ cost_le_planCost_of_le_planLandings hland c⟩

end Path

namespace HubFlight

/-- The graph of Example 4.5 of the graph paper: one city, the flights `C_I – 1` and `1 – C_G`
of duration `1` and the flight `C_I – C_G` of duration `3`, in both directions. -/
def U : FlightGraph 1 :=
  ⟨fun x y =>
    if (x = .ci ∧ y = .cg) ∨ (x = .cg ∧ y = .ci) then some 3
    else if x = y then none
    else some 1⟩

/-- The landing cost of the city. -/
def c : Fin 1 → ℕ := ![4]

/-- The configuration whose return route is the flight `C_G → C_I` and whose two ways are the
flight `C_I → C_G`. -/
def config : GThreadConfig 1 1 1 where
  route := fun _ => []
  block := fun _ => [(0, 0)]
  way := fun _ _ => [.cg]

/-- The departure of the only flight. -/
def dep : Fin 1 × ℕ → ℕ := fun _ => 3

theorem U_positive : U.Positive := positive_of_forall_mem (by decide +kernel)

theorem config_valid : config.Valid U := by decide +kernel

theorem dep_isTimetable : config.IsTimetable U dep := by decide +kernel

theorem arrival_eq : config.arrival U dep = 9 := by decide +kernel

theorem cost_eq : config.cost c = 0 := by decide +kernel

/-- The point `(0, 9)` of Example 4.5: a return route without city. -/
theorem mem_gThreadPoints : ((0, 9) : ℕ × ℕ) ∈ gThreadPoints U c 1 1 :=
  ⟨config, config_valid, dep, dep_isTimetable, by rw [cost_eq, arrival_eq]⟩

/-- So it is the point of a feasible plan with one plane and two passengers. -/
theorem mem_gAchievable : ((0, 9) : ℕ × ℕ) ∈ gAchievable U c (1 + 1) 1 :=
  gThreadPoints_subset_gAchievable U c mem_gThreadPoints

/-- The front of the graph for one plane and two passengers is that of its thread
configurations with one route. -/
theorem minimal_gAchievable_iff (x : ℕ × ℕ) :
    Minimal (· ∈ gAchievable U c (1 + 1) 1) x ↔ Minimal (· ∈ gThreadPoints U c 1 1) x :=
  minimal_gAchievable_iff_gThreadPoints_of_positive U_positive c x

end HubFlight

end GraphThreads

end ZenoFront
