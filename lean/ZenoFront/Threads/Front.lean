/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Threads.ConfigPax
public import ZenoFront.Checker

/-!
# The front and the thread configurations

## Main results

* `ZenoFront.threadPoints_subset_achievable`: the point of a valid thread configuration with a
  timetable is the point of a feasible plan with `p` planes and `p + r` passengers
  (Theorem 3.2(a) of the thread paper), for every central table.
-/

@[expose] public section

namespace ZenoFront

variable {n p r : ℕ}

/-- **Theorem 3.2(a), on points.** Every point (cost, latest arrival) of a valid thread
configuration with a timetable is the point of a feasible plan with `p` planes and `p + r`
passengers. The central table is arbitrary. -/
theorem threadPoints_subset_achievable (N : Network n) (c : Fin n → ℕ) :
    threadPoints N c p r ⊆ achievable N c (p + r) p := by
  rintro _ ⟨K, hK, dep, hdep, rfl⟩
  obtain ⟨P, hP, hland, hmk⟩ := ThreadConfig.exists_plan hK hdep
  exact ⟨P, hP, by rw [planCost_eq_cost_planLandings, hland, hmk, ThreadConfig.cost]⟩

end ZenoFront
