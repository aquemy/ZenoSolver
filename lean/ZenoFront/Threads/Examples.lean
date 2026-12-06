/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.Front
public import ZenoFront.Threads.Shortest
public import ZenoFront.Extensions.Graph

/-!
# Two thread configurations checked by the kernel

* `ZenoFront.ThreadExamples.Shuttle`: the plan of Example 5.10 of the note (`n = 2`, `p = 2`,
  `t = 3`) is the thread configuration with the route `C_G → 2 → 1 → C_I`, the blocks
  `(e₃, e₁)` and `(e₂)` and the connection through city 2; its point is `(15, 8)`.
* `ZenoFront.ThreadExamples.TwoThreads`: Example 2.2 of the thread paper (`n = 5`, `p = 2`,
  `t = 4`): the routes `C_G → 5 → 2 → C_I` and `C_G → 2 → C_I`, which share a city and a flight,
  on two planes that both fly flights of both routes; its point is `(15, 22)`.

In both, validity, the timetable, the cost and the latest arrival are decided by the kernel, and
Theorem 5.24(a) (thread paper: 3.2(a)) gives a feasible plan with that point. Both networks satisfy
(AΔ) and have flights of duration at least `1` between different locations, so Corollary 5.25
(thread paper: 3.3) applies to them. Cities are numbered from `0`.
-/

@[expose] public section

namespace ZenoFront.ThreadExamples

/-- A function on the flights from the table of its values, route by route. -/
def ofTable {r : ℕ} (T : List (List ℕ)) (f : Fin r × ℕ) : ℕ := (T.getD f.1.val []).getD f.2 0

/-- A function on `Fin n` from the list of its values. -/
def ofList {n : ℕ} (l : List ℕ) (i : Fin n) : ℕ := l.getD i.val 0

/-- (AΔ) from the finitely many triangles of a network. -/
theorem aTri_of_forall_mem {n : ℕ} {N : Network n}
    (h : ∀ a ∈ allLocs n, ∀ x ∈ allLocs n, ∀ b ∈ allLocs n, a ≠ b →
      ∀ u ∈ (N.duration a b).toList, ∀ v ∈ (N.duration a x).toList,
        ∀ w ∈ (N.duration x b).toList, u ≤ v + w) : N.ATri :=
  fun a x b hab τab τax τxb h₁ h₂ h₃ =>
    h a (mem_allLocs a) x (mem_allLocs x) b (mem_allLocs b) hab τab (by simp [h₁]) τax
      (by simp [h₂]) τxb (by simp [h₃])

/-- Positive durations from the finitely many flights of a network. -/
theorem positive_of_forall_mem {n : ℕ} {N : Network n}
    (h : ∀ a ∈ allLocs n, ∀ b ∈ allLocs n, a ≠ b → ∀ u ∈ (N.duration a b).toList, 0 < u) :
    N.Positive :=
  fun a b hab τ hτ => h a (mem_allLocs a) b (mem_allLocs b) hab τ (by simp [hτ])

namespace Shuttle

/-- The network of Example 5.10: `d = (1, 3)`, `d̄ = (3, 1)`, and the two central flights last
`2`. -/
def net : Network 2 := ⟨ofList [1, 3], ofList [3, 1], fun i j => if i = j then 0 else 2⟩

/-- The costs of Example 5.10. -/
def c : Fin 2 → ℕ := ofList [6, 1]

/-- The configuration: the route `C_G → 2 → 1 → C_I`, the blocks `(e₃, e₁)` and `(e₂)`, and the
connection of the first plane through city 2. -/
def config : ThreadConfig 2 2 1 where
  route := fun _ => [1, 0]
  block := ![[(0, 2), (0, 0)], [(0, 1)]]
  via := fun _ _ => 1

/-- The departures of the three flights. -/
def dep : Fin 1 × ℕ → ℕ := ofTable [[6, 3, 1]]

/-- The hypotheses of Theorem 5.24(b) (thread paper: 3.2(b)) hold on this network (its flights
`x → x` last `0`). -/
theorem net_aTri : net.ATri := aTri_of_forall_mem (by decide +kernel)

theorem net_positive : net.Positive := positive_of_forall_mem (by decide +kernel)

theorem config_valid : config.Valid := by decide

theorem dep_isTimetable : config.IsTimetable net dep := by decide

theorem arrival_eq : config.arrival net dep = 8 := by decide

theorem cost_eq : config.cost c = 15 := by decide

/-- The point `(15, 8)` of Example 5.10 is the point of a thread configuration, hence of a
feasible plan with two planes and three passengers. -/
theorem mem_achievable : (15, 8) ∈ achievable net c (2 + 1) 2 :=
  threadPoints_subset_achievable net c
    ⟨config, config_valid, dep, dep_isTimetable, by rw [cost_eq, arrival_eq]⟩

/-- Corollary 5.25 (thread paper: 3.3) applies to the instance of Example 5.10: its front for two
planes and three passengers is that of the thread configurations with one route. -/
theorem minimal_achievable_iff (x : ℕ × ℕ) :
    Minimal (· ∈ achievable net c (2 + 1) 2) x ↔ Minimal (· ∈ threadPoints net c 2 1) x :=
  minimal_achievable_iff_threadPoints net_aTri net_positive c x

end Shuttle

namespace TwoThreads

/-- The network of Example 2.2 (Example 4.4 of the guarantees paper). -/
def net : Network 5 :=
  ⟨ofList [5, 3, 4, 1, 5], ofList [1, 5, 2, 3, 3], fun i j =>
    ([[0, 4, 1, 4, 2], [4, 0, 3, 2, 2], [1, 3, 0, 3, 1], [4, 2, 3, 0, 4],
      [2, 2, 1, 4, 0]].getD i.val []).getD j.val 0⟩

/-- The costs of Example 2.2. -/
def c : Fin 5 → ℕ := ofList [9, 0, 9, 9, 3]

/-- The configuration: the routes `C_G → 5 → 2 → C_I` and `C_G → 2 → C_I`; the first plane flies
`2 → C_I` of the first route, `2 → C_I` of the second, and, after a connection through city 4,
`C_G → 5`; the second plane flies `5 → 2` and `C_G → 2`. -/
def config : ThreadConfig 5 2 2 where
  route := ![[4, 1], [1]]
  block := ![[(0, 2), (1, 1), (0, 0)], [(0, 1), (1, 0)]]
  via := fun _ _ => 3

/-- The departures of the five flights. -/
def dep : Fin 2 × ℕ → ℕ := ofTable [[16, 5, 3], [12, 9]]

/-- The hypotheses of Theorem 5.24(b) (thread paper: 3.2(b)) hold on this network. -/
theorem net_aTri : net.ATri := aTri_of_forall_mem (by decide +kernel)

theorem net_positive : net.Positive := positive_of_forall_mem (by decide +kernel)

theorem config_valid : config.Valid := by decide

theorem dep_isTimetable : config.IsTimetable net dep := by decide

theorem arrival_eq : config.arrival net dep = 22 := by decide

theorem cost_eq : config.cost c = 15 := by decide

/-- The point `(15, 22)` of Example 2.2 is the point of a thread configuration with two routes,
hence of a feasible plan with two planes and four passengers. -/
theorem mem_achievable : (15, 22) ∈ achievable net c (2 + 2) 2 :=
  threadPoints_subset_achievable net c
    ⟨config, config_valid, dep, dep_isTimetable, by rw [cost_eq, arrival_eq]⟩

/-- Corollary 5.25 (thread paper: 3.3) applies to the instance of Example 2.2 of the thread paper:
its front for two planes and four passengers is that of the thread
configurations with two routes. -/
theorem minimal_achievable_iff (x : ℕ × ℕ) :
    Minimal (· ∈ achievable net c (2 + 2) 2) x ↔ Minimal (· ∈ threadPoints net c 2 2) x :=
  minimal_achievable_iff_threadPoints net_aTri net_positive c x

end TwoThreads

end ZenoFront.ThreadExamples
