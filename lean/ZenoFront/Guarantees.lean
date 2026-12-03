/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.NoHandover
public import ZenoFront.WorkBound
public import ZenoFront.Bridge

/-!
# Guarantees for every instance

Results that hold for every central table under the hub triangles, crossed pairs of cities
included (no symmetry, no alignment, no (A1-NS)). `w_x = d_x + d̄_x` is the crossing weight
(`Network.wcross`).

* **As many planes as passengers** (`minimal_achievable_iff_crossPoints_of_eq`). Under the hub
  triangles through `C_I` (H) and `t = p ≥ 1`, the front of all the feasible plans is the set of
  the minimal points among the `(t · c_x, w_x)`, `x` a central city. The lower side holds for every
  number of planes (`Feasible.exists_cross_city_mul_cost_le`): the legs of every passenger land in
  a city `y` with `w_y` at most the makespan (the crossing bound, `exists_cross_landing`), and the
  legs of different passengers are different legs. The upper side is the plan in which every plane
  carries one passenger through one city (`exists_plan_replicate`, from `exists_noHandover_plan`).
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p : ℕ}

/-! ### Plans that fly one city -/

/-- A route ends no later than a time by which all its legs have arrived. -/
theorem endTime_le_of_forall_arr_le {B : ℕ} : ∀ (legs : List (Leg n t)) (τ : ℕ), τ ≤ B →
    (∀ ℓ ∈ legs, ℓ.arr ≤ B) → endTime τ legs ≤ B
  | [], _, hτ, _ => hτ
  | ℓ :: rest, _, _, h =>
    endTime_le_of_forall_arr_le rest ℓ.arr (h ℓ List.mem_cons_self)
      fun m hm => h m (List.mem_cons_of_mem _ hm)

/-- Every leg of a feasible plan arrives by the makespan. -/
theorem Feasible.arr_le_planMakespan {N : Network n} {P : Plan n t p} (hP : Feasible N P)
    {ℓ : Leg n t} (h : ℓ ∈ allLegs P) : ℓ.arr ≤ planMakespan P := by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp h
  exact (arr_le_endTime (P k) .ci 0 (hP.planes k).route
    (fun m hm => ((hP.planes k).flies m hm).dep_le_arr) ℓ hk).trans (endTime_le_planMakespan P k)

/-- **Plain round trips at one city.** For every central table and all durations, with `p ≥ 1`
planes and `p · m = 2t − p` for an odd `m`, the plan in which every plane crosses city `x`
`m` times is feasible, costs `(2t − p) · c_x` and has makespan `m · w_x`. -/
theorem exists_plan_replicate (N : Network n) (c : Fin n → ℕ) (x : Fin n) {m : ℕ} (hm : Odd m)
    (hsize : p * m = 2 * t - p) (hp : 1 ≤ p) :
    ∃ P : Plan n t p, Feasible N P ∧ planCost c P = (2 * t - p) * c x ∧
      planMakespan P = m * N.wcross x := by
  set X : Groups n p := fun _ => Multiset.replicate m x with hX
  have hodd : ∀ k, Odd (X k).card := fun k => by simpa [hX] using hm
  have hs : size X = 2 * t - p := by simp [size, hX, hsize]
  obtain ⟨P, hP, -, hland, hmk⟩ := exists_noHandover_plan N hodd hs
  refine ⟨P, hP, ?_, ?_⟩
  · rw [planCost_eq_cost_planLandings, hland, ← totalCost_eq_cost_landings, ← hsize]
    simp [totalCost, cost, hX, Nat.mul_assoc]
  · rw [hmk]
    have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    simp [maxLoad, load, hX, Finset.sup_const hne]

/-! ### As many planes as passengers -/

/-- The legs that carry a passenger land in a city `y` with `w_y` at most the makespan, under the
hub triangles through `C_I`. -/
theorem Feasible.exists_pax_cross_landing {N : Network n} (hL : N.ATriHub) {P : Plan n t p}
    (hP : Feasible N P) (π : Fin t) :
    ∃ ℓ ∈ paxLegs P π, ∃ y, ℓ.dst = .city y ∧ N.wcross y ≤ planMakespan P := by
  obtain ⟨route, hperm, hr, hfin⟩ := hP.pax π
  have hne : route ≠ [] := isRoute_ne_nil_of_finalLoc_ne hfin (by simp)
  have hall : ∀ ℓ ∈ route, ℓ ∈ allLegs P := fun ℓ hℓ =>
    (mem_allLegs_of_mem_paxLegs (hperm.mem_iff.mp hℓ)).1
  have hf : ∀ ℓ ∈ route, Flies N ℓ := fun ℓ hℓ => hP.flies_of_mem_allLegs (hall ℓ hℓ)
  obtain ⟨m, hm, hdst⟩ := exists_mem_dst_finalLoc .ci route hne
  obtain ⟨y, hy, hw⟩ := exists_cross_landing hr hf (hL.hubLegs route) ⟨m, hm, hdst.trans hfin⟩
  obtain ⟨ℓ, hℓ, hℓdst⟩ := mem_routeLandings.mp hy
  refine ⟨ℓ, hperm.mem_iff.mp hℓ, y, hℓdst, hw.trans ?_⟩
  have h₁ := add_durSum_le_endTime route .ci 0 hr fun ℓ hℓ => (hf ℓ hℓ).dep_le_arr
  have h₂ := endTime_le_of_forall_arr_le route 0 (Nat.zero_le (planMakespan P))
    fun ℓ hℓ => hP.arr_le_planMakespan (hall ℓ hℓ)
  omega

/-- **The cost of `t` crossings.** Under the hub triangles through `C_I`, for every number of
planes and every central table, a feasible plan of `t ≥ 1` passengers costs at least `t · c_x` for
some city `x` with `w_x` at most its makespan: `F(M) ≥ t · min {c_x : w_x ≤ M}`. -/
theorem Feasible.exists_cross_city_mul_cost_le {N : Network n} (hL : N.ATriHub) (c : Fin n → ℕ)
    {P : Plan n t p} (hP : Feasible N P) (ht : 1 ≤ t) :
    ∃ x, N.wcross x ≤ planMakespan P ∧ t * c x ≤ planCost c P := by
  choose ℓ hℓ y hdst hw using hP.exists_pax_cross_landing hL
  have hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  obtain ⟨π₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun π => c (y π)) hne
  refine ⟨y π₀, hw π₀, ?_⟩
  have hone : ∀ π, c (y π₀) ≤ ((paxLegs P π).map (landCost c)).sum := fun π => by
    refine (hmin π (Finset.mem_univ π)).trans ?_
    have h₁ : landCost c (ℓ π) = c (y π) := by simp [landCost, hdst π]
    rw [← h₁]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (hℓ π))
  calc t * c (y π₀) = ∑ _π : Fin t, c (y π₀) := by simp
    _ ≤ ∑ π, ((paxLegs P π).map (landCost c)).sum := Finset.sum_le_sum fun π _ => hone π
    _ ≤ ((allLegs P).map (landCost c)).sum := sum_paxLegs_le _ _
    _ = planCost c P := sum_map_allLegs P _

/-- The points `(t · c_x, w_x)` of the central cities: `t` crossings of one city. -/
def crossPoints (N : Network n) (c : Fin n → ℕ) (t : ℕ) : Set (ℕ × ℕ) :=
  {x | ∃ i : Fin n, (t * c i, N.wcross i) = x}

/-- With as many planes as passengers, every point `(t · c_x, w_x)` is the point of a feasible
plan, for every central table and all durations. -/
theorem crossPoints_subset_achievable (N : Network n) (c : Fin n → ℕ) (ht : 1 ≤ t) :
    crossPoints N c t ⊆ achievable N c t t := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨P, hP, hc, hm⟩ := exists_plan_replicate (t := t) (p := t) N c i odd_one (by omega) ht
  refine ⟨P, hP, ?_⟩
  rw [hc, hm]
  congr 2 <;> omega

/-- Under the hub triangles through `C_I`, every feasible plan of `t ≥ 1` passengers is weakly
dominated by a point `(t · c_x, w_x)`, for every number of planes. -/
theorem achievable_dominated_crossPoints {N : Network n} (hL : N.ATriHub) (c : Fin n → ℕ)
    (ht : 1 ≤ t) : ∀ y ∈ achievable N c t p, ∃ x ∈ crossPoints N c t, x ≤ y := by
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨x, hw, hc⟩ := hP.exists_cross_city_mul_cost_le hL c ht
  exact ⟨_, ⟨x, rfl⟩, Prod.le_def.mpr ⟨hc, hw⟩⟩

/-- **The front with as many planes as passengers, under (H).** With `t = p ≥ 1` and the hub
triangles through `C_I` alone (whatever `d̄` and the central table, aligned or crossed), the front
of all the feasible plans is the set of the minimal points among the `(t · c_x, w_x)`. -/
theorem minimal_achievable_iff_crossPoints_of_eq {N : Network n} (hL : N.ATriHub) (c : Fin n → ℕ)
    (ht : 1 ≤ t) (x : ℕ × ℕ) :
    Minimal (· ∈ achievable N c t t) x ↔ Minimal (· ∈ crossPoints N c t) x :=
  (minimal_iff_of_subset_of_dominated (crossPoints_subset_achievable N c ht)
    (achievable_dominated_crossPoints hL c ht) x).symm

end ZenoFront
