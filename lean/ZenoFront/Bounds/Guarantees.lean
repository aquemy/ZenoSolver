/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.NoHandover.NoHandover
public import ZenoFront.Bounds.WorkBound
public import ZenoFront.Symmetric.Bridge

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
* **`p` divides `t`: the fastest point** (`fastest_point_of_dvd`). Under (T), with every hub
  duration at least `1` and `t = q · p`, `q, p ≥ 1`: the least makespan of a feasible plan is
  `(2q − 1) · Φ₀`, `Φ₀ = min_x w_x`, and the least cost of a plan with that makespan is
  `(2t − p) · c₀`, `c₀` the least cost of a city with `w_x = Φ₀`. The makespan
  (`fastest_makespan_of_dvd`) needs the hub triangles through one hub only and no condition on the
  durations: the work bound is `(2q − 1) · Φ₀` (`workBound_of_dvd`), and `2q − 1` crossings of a
  fastest city per plane reach it. The cost is the case of equality of the work bound
  (`Feasible.legRise_add_legFall_eq_of_makespan_le`): at that makespan every leg changes every
  potential by exactly its duration, so every leg that leaves a hub lands in a city with
  `w_x = Φ₀` (`Feasible.wcross_eq_of_src_isHub`), and there are at least `2t − p` such legs
  (`Feasible.le_sum_hubDepartures`).
* **The work bound rounded per plane** (`Feasible.workBoundPlus_le_makespan`). Under the hub
  triangles through either hub, every feasible plan has makespan at least
  `W⁺ = 2 ⌈t Φ₀ / p⌉ − Φ₀`, which is the work bound `W` of Proposition 3.7 or one more
  (`workBound_le_workBoundPlus`, `workBoundPlus_le_workBound_succ`).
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

/-- **Theorem 5.21(b), with the shape of the plan.** With as many planes as passengers, for every
central table and all durations, some feasible plan costs `t · c_x`, has makespan `w_x`, and every
plane of it carries one passenger through `x`: its legs are `C_I → x` from time `0` and `x → C_G`
on arrival, with the same passenger. -/
theorem exists_plan_cross_one (N : Network n) (c : Fin n → ℕ) (x : Fin n) (ht : 1 ≤ t) :
    ∃ P : Plan n t t, Feasible N P ∧ planCost c P = t * c x ∧ planMakespan P = N.wcross x ∧
      ∀ k, ∃ π : Fin t, P k = [⟨.ci, .city x, 0, N.d x, some π⟩,
        ⟨.city x, .cg, N.d x, N.d x + N.dbar x, some π⟩] := by
  set X : Groups n t := fun _ => {x} with hX
  have hodd : ∀ k, Odd (X k).card := fun k => by simp [hX]
  have hs : size X = 2 * t - t := by simp [size, hX]; omega
  obtain ⟨P, hP, -, hland, hmk, hshape⟩ := exists_noHandover_plan_crossings N hodd hs
  refine ⟨P, hP, ?_, ?_, fun k => ?_⟩
  · rw [planCost_eq_cost_planLandings, hland, ← totalCost_eq_cost_landings]
    simp [totalCost, cost, hX]
  · rw [hmk]
    have hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht⟩, Finset.mem_univ _⟩
    simp [maxLoad, load, hX, Finset.sup_const hne]
  · obtain ⟨L, ls, hL, -, hlen, hlt, hPk⟩ := hshape k
    obtain rfl : L = [x] := by
      have : (L : Multiset (Fin n)) = ↑[x] := by rw [hL]; rfl
      exact List.perm_singleton.mp (Multiset.coe_eq_coe.mp this)
    obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := List.length_eq_one_iff.mp (by simpa using hlen)
    have hl : l < t := hlt l (by simp)
    exact ⟨⟨l, hl⟩, by simp [hPk, tCrossLegs, pid, hl]⟩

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

/-! ### The work bound when `p` divides `t` -/

/-- When `p` divides `t`, the work bound is `(2q − 1) · min_i (d i + d̄ i)` with `q = t / p`. -/
theorem workBound_of_dvd (d dbar : Fin n → ℕ) (q : ℕ) (hp : 1 ≤ p) :
    workBound d dbar (q * p) p = (2 * q - 1) * minOf (fun i => d i + dbar i) := by
  unfold workBound
  generalize minOf (fun i => d i + dbar i) = Φ
  have e : (2 * (q * p) - p) * Φ = p * ((2 * q - 1) * Φ) := by
    have : 2 * (q * p) - p = p * (2 * q - 1) := by
      rw [Nat.mul_sub, Nat.mul_one]
      congr 1
      ring
    rw [this, Nat.mul_assoc]
  rw [e, Nat.add_sub_assoc hp, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
    Nat.add_zero]

/-- **The fastest makespan when `p` divides `t`: the lower side.** Under the hub triangles through
`C_I` or through `C_G`, with `t = q · p` and `p ≥ 1`, every feasible plan has makespan at least
`(2q − 1) · Φ₀`, `Φ₀ = min_x w_x`. -/
theorem Feasible.fastest_le_makespan_of_dvd {N : Network n} (h : N.ATriHub ∨ N.ATriHubGoal)
    {q : ℕ} (hp : 1 ≤ p) {P : Plan n (q * p) p} (hP : Feasible N P) :
    (2 * q - 1) * minOf N.wcross ≤ planMakespan P := by
  have := hP.workBound_le_makespan h
  rwa [workBound_of_dvd N.d N.dbar q hp] at this

/-- The least crossing weight is the weight of a city that minimises it. -/
theorem minOf_wcross_eq {N : Network n} {x₀ : Fin n} (hw : ∀ i, N.wcross x₀ ≤ N.wcross i) :
    minOf N.wcross = N.wcross x₀ := by
  refine le_antisymm (minOf_le _ x₀) ?_
  have h : 0 < n := Fin.pos x₀
  simp only [minOf, h, dite_true]
  exact (Finset.le_inf'_iff _ _).mpr fun i _ => hw i

/-- **The fastest makespan when `p` divides `t`.** Under the hub triangles through `C_I` or
through `C_G`, with `t = q · p`, `q ≥ 1`, `p ≥ 1` and `x₀` a city of least crossing weight: some
feasible plan has makespan `(2q − 1) · w_{x₀}` (and cost `(2t − p) · c_{x₀}`), and no feasible plan
is faster. -/
theorem fastest_makespan_of_dvd {N : Network n} (h : N.ATriHub ∨ N.ATriHubGoal) (c : Fin n → ℕ)
    {q : ℕ} (hq : 1 ≤ q) (hp : 1 ≤ p) {x₀ : Fin n} (hw : ∀ i, N.wcross x₀ ≤ N.wcross i) :
    ((2 * (q * p) - p) * c x₀, (2 * q - 1) * N.wcross x₀) ∈ achievable N c (q * p) p ∧
      ∀ y ∈ achievable N c (q * p) p, (2 * q - 1) * N.wcross x₀ ≤ y.2 := by
  constructor
  · have hodd : Odd (2 * q - 1) := ⟨q - 1, by omega⟩
    have hsize : p * (2 * q - 1) = 2 * (q * p) - p := by
      rw [Nat.mul_sub, Nat.mul_one]
      congr 1
      ring
    obtain ⟨P, hP, hc, hm⟩ := exists_plan_replicate N c x₀ hodd hsize hp
    exact ⟨P, hP, by rw [hc, hm]⟩
  · rintro _ ⟨P, hP, rfl⟩
    rw [← minOf_wcross_eq hw]
    exact hP.fastest_le_makespan_of_dvd h hp

/-! ### The case of equality of the work bound -/

/-- If the rises and the falls of a list of flights add up to its flight time, every leg changes
the potential by exactly its duration. -/
theorem Network.IsPotential.legRise_add_legFall_eq {N : Network n} {φ : Fin n → ℕ} {Φ : ℕ}
    (hφ : N.IsPotential φ Φ) : ∀ legs : List (Leg n t), (∀ ℓ ∈ legs, Flies N ℓ) →
    durSum legs ≤ riseSum φ Φ legs + fallSum φ Φ legs →
    ∀ ℓ ∈ legs, legRise φ Φ ℓ + legFall φ Φ ℓ = ℓ.arr - ℓ.dep
  | [], _, _ => by simp
  | ℓ :: rest, h, heq => by
    have hrest := hφ.riseSum_add_fallSum_le rest fun m hm => h m (List.mem_cons_of_mem _ hm)
    have h₁ := hφ.legRise_add_legFall_le (h ℓ List.mem_cons_self)
    simp only [riseSum, fallSum, durSum, List.map_cons, List.sum_cons] at heq hrest
    have ih := hφ.legRise_add_legFall_eq rest (fun m hm => h m (List.mem_cons_of_mem _ hm))
      (by simp only [riseSum, fallSum, durSum]; omega)
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · exact ih m hm

/-- The passengers need a total rise of `t · Φ`, which the planes provide. -/
theorem Feasible.mul_le_sum_riseSum {N : Network n} (φ : Fin n → ℕ) (Φ : ℕ) {P : Plan n t p}
    (hP : Feasible N P) : t * Φ ≤ ∑ k, riseSum φ Φ (P k) := by
  have hpaxΦ : ∀ π, Φ ≤ riseSum φ Φ (paxLegs P π) := by
    intro π
    obtain ⟨route, hperm, hr, hfin⟩ := hP.pax π
    have h := locPot_add_riseSum φ Φ route .ci 0 hr
    have e : riseSum φ Φ route = riseSum φ Φ (paxLegs P π) := (hperm.map _).sum_eq
    rw [hfin, e] at h
    simp only [locPot_ci, locPot_cg] at h
    omega
  calc t * Φ = ∑ _π : Fin t, Φ := by simp
    _ ≤ ∑ π, riseSum φ Φ (paxLegs P π) := Finset.sum_le_sum fun π _ => hpaxΦ π
    _ ≤ riseSum φ Φ (allLegs P) := sum_paxLegs_le _ _
    _ = ∑ k, riseSum φ Φ (P k) := sum_map_allLegs P _

/-- **The work bound, the case of equality.** Let `t = q · p` with `q ≥ 1`. In a feasible plan of
makespan at most `(2q − 1) · Φ`, for a potential `φ`, `Φ`, every leg changes the potential by
exactly its duration: every plane rises by `q · Φ` and falls by `(q − 1) · Φ`, which takes all of
its time. -/
theorem Feasible.legRise_add_legFall_eq_of_makespan_le {N : Network n} {φ : Fin n → ℕ} {Φ : ℕ}
    (hφ : N.IsPotential φ Φ) {q : ℕ} (hq : 1 ≤ q) {P : Plan n (q * p) p} (hP : Feasible N P)
    (hM : planMakespan P ≤ (2 * q - 1) * Φ) :
    ∀ k, ∀ ℓ ∈ P k, legRise φ Φ ℓ + legFall φ Φ ℓ = ℓ.arr - ℓ.dep := by
  have hM' : planMakespan P + Φ ≤ 2 * (q * Φ) := by
    have : (2 * q - 1) * Φ + Φ = 2 * (q * Φ) := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc]
      have : Φ ≤ 2 * (q * Φ) := by nlinarith
      omega
    omega
  have hplane : ∀ k, riseSum φ Φ (P k) = Φ + fallSum φ Φ (P k) ∧
      riseSum φ Φ (P k) + fallSum φ Φ (P k) ≤ durSum (P k) ∧
      durSum (P k) ≤ planMakespan P := fun k => by
    have h₀ := locPot_add_riseSum φ Φ (P k) .ci 0 (hP.planes k).route
    rw [(hP.planes k).ends] at h₀
    simp only [locPot_ci, locPot_cg, Nat.zero_add] at h₀
    exact ⟨h₀, hφ.riseSum_add_fallSum_le (P k) (hP.planes k).flies,
      (hP.planes k).durSum_le_planMakespan⟩
  have hle : ∀ k ∈ Finset.univ, riseSum φ Φ (P k) ≤ q * Φ := fun k _ => by
    obtain ⟨h₁, h₂, h₃⟩ := hplane k
    omega
  have hsum : ∑ k, riseSum φ Φ (P k) = ∑ _k : Fin p, q * Φ := by
    refine le_antisymm (Finset.sum_le_sum hle) ?_
    have := hP.mul_le_sum_riseSum φ Φ
    simpa [Nat.mul_comm q p, Nat.mul_assoc] using this
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  intro k
  obtain ⟨h₁, h₂, h₃⟩ := hplane k
  have h₄ := heq k (Finset.mem_univ k)
  exact hφ.legRise_add_legFall_eq (P k) (hP.planes k).flies (by omega)

/-- **Tight flights from a hub.** Under (T), with every hub duration at least `1`, `t = q · p`,
`q ≥ 1`, and `Φ` at most every crossing weight: in a feasible plan of makespan at most
`(2q − 1) · Φ`, every leg that leaves a hub lands in a city `x` with `w_x = Φ`. -/
theorem Feasible.wcross_eq_of_src_isHub {N : Network n} (hT : N.ATriHub2) (hd : ∀ i, 1 ≤ N.d i)
    (hdb : ∀ i, 1 ≤ N.dbar i) {Φ : ℕ} (hΦ : ∀ i, Φ ≤ N.wcross i) {q : ℕ} (hq : 1 ≤ q)
    {P : Plan n (q * p) p} (hP : Feasible N P) (hM : planMakespan P ≤ (2 * q - 1) * Φ) {k : Fin p}
    {ℓ : Leg n (q * p)} (hℓ : ℓ ∈ P k) (hs : ℓ.src.isHub = true) :
    ∃ x, ℓ.dst = .city x ∧ N.wcross x = Φ := by
  have h₁ := hP.legRise_add_legFall_eq_of_makespan_le (hT.hub.isPotential hΦ) hq hM k ℓ hℓ
  have h₂ := hP.legRise_add_legFall_eq_of_makespan_le (hT.goal.isPotential hΦ) hq hM k ℓ hℓ
  obtain ⟨τ, hdur, harr⟩ := (hP.planes k).flies ℓ hℓ
  obtain ⟨src, dst, dep, arr, pax⟩ := ℓ
  simp only at hdur harr hs
  simp only [legRise, legFall] at h₁ h₂
  cases src with
  | city i => simp at hs
  | ci =>
    cases dst with
    | ci => simp [Network.duration] at hdur
    | cg => simp [Network.duration] at hdur
    | city x =>
      simp only [Network.duration, Option.some.injEq] at hdur
      simp only [locPot_ci, locPot_city] at h₂
      have := hd x
      have := hΦ x
      refine ⟨x, rfl, ?_⟩
      simp only [Network.wcross] at this ⊢
      omega
  | cg =>
    cases dst with
    | ci => simp [Network.duration] at hdur
    | cg => simp [Network.duration] at hdur
    | city x =>
      simp only [Network.duration, Option.some.injEq] at hdur
      simp only [locPot_cg, locPot_city] at h₁
      have := hdb x
      have := hΦ x
      refine ⟨x, rfl, ?_⟩
      simp only [Network.wcross] at this ⊢
      omega

/-! ### Departures from the hubs -/

/-- Number of legs leaving a hub: the number of segments a route starts. -/
def hubDepartures (legs : List (Leg n t)) : ℕ := legs.countP fun ℓ => ℓ.src.isHub

/-- Along a route from `x`:
`#hub departures + [ends at a hub] = #hub arrivals + [starts at a hub]`. -/
theorem hubDepartures_add_final : ∀ (legs : List (Leg n t)) (x : Loc n) (τ : ℕ),
    IsRoute x τ legs →
    hubDepartures legs + (finalLoc x legs).isHub.toNat = hubArrivals legs + x.isHub.toNat
  | [], x, τ, _ => by simp [hubDepartures, hubArrivals]
  | ⟨src, dst, dep, arr, pax⟩ :: rest, x, τ, h => by
    obtain ⟨hsrc, -, hrest⟩ := h
    have ih := hubDepartures_add_final rest dst arr hrest
    simp only [hubDepartures, hubArrivals, List.countP_cons, finalLoc_cons] at ih ⊢
    subst hsrc
    cases src <;> cases dst <;> simp at ih ⊢ <;> omega

/-- A feasible plane leaves a hub as often as it arrives in one. -/
theorem PlaneFeasible.hubDepartures_eq {N : Network n} {legs : List (Leg n t)}
    (h : PlaneFeasible N legs) : hubDepartures legs = hubArrivals legs := by
  have := hubDepartures_add_final legs .ci 0 h.route
  simpa [h.ends] using this

/-- **Counting, for departures.** In a feasible plan at least `2t − p` legs leave a hub. -/
theorem Feasible.le_sum_hubDepartures {N : Network n} {P : Plan n t p} (hP : Feasible N P) :
    2 * t - p ≤ ∑ k, hubDepartures (P k) := by
  have h := hP.le_sum_hubArrivals
  have e : ∑ k, hubDepartures (P k) = ∑ k, hubArrivals (P k) :=
    Finset.sum_congr rfl fun k _ => (hP.planes k).hubDepartures_eq
  omega

/-- If every leg of a list that leaves a hub lands at a cost of at least `a`, the list costs at
least `a` per hub departure. -/
theorem hubDepartures_mul_le_landCostSum (c : Fin n → ℕ) (a : ℕ) : ∀ legs : List (Leg n t),
    (∀ ℓ ∈ legs, ℓ.src.isHub = true → a ≤ landCost c ℓ) →
    hubDepartures legs * a ≤ (legs.map (landCost c)).sum
  | [], _ => by simp [hubDepartures]
  | ℓ :: rest, h => by
    have ih := hubDepartures_mul_le_landCostSum c a rest
      fun m hm => h m (List.mem_cons_of_mem _ hm)
    have h₁ := h ℓ List.mem_cons_self
    simp only [hubDepartures, List.countP_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hs : ℓ.src.isHub = true
    · simp only [hs, ite_true, Nat.add_mul, Nat.one_mul]
      have := h₁ hs
      omega
    · simp only [hs, Bool.false_eq_true, ite_false, Nat.add_zero]
      omega

/-! ### The fastest point when `p` divides `t` -/

/-- **The cost at the fastest makespan.** Under (T), with every hub duration at least `1`,
`t = q · p`, `Φ` at most every crossing weight and `c₀` at most the cost of every city `x` with
`w_x = Φ`: a feasible plan of makespan at most `(2q − 1) · Φ` costs at least `(2t − p) · c₀`. -/
theorem Feasible.fastest_cost_of_dvd {N : Network n} (hT : N.ATriHub2) (hd : ∀ i, 1 ≤ N.d i)
    (hdb : ∀ i, 1 ≤ N.dbar i) (c : Fin n → ℕ) {Φ : ℕ} (hΦ : ∀ i, Φ ≤ N.wcross i) {c₀ : ℕ}
    (hc : ∀ i, N.wcross i = Φ → c₀ ≤ c i) {q : ℕ} {P : Plan n (q * p) p} (hP : Feasible N P)
    (hM : planMakespan P ≤ (2 * q - 1) * Φ) : (2 * (q * p) - p) * c₀ ≤ planCost c P := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hk : ∀ k, hubDepartures (P k) * c₀ ≤ ((P k).map (landCost c)).sum := fun k =>
    hubDepartures_mul_le_landCostSum c c₀ (P k) fun ℓ hℓ hs => by
      obtain ⟨x, hx, hwx⟩ := hP.wcross_eq_of_src_isHub hT hd hdb hΦ hq hM hℓ hs
      simpa [landCost, hx] using hc x hwx
  calc (2 * (q * p) - p) * c₀ ≤ (∑ k, hubDepartures (P k)) * c₀ :=
        Nat.mul_le_mul_right _ hP.le_sum_hubDepartures
    _ = ∑ k, hubDepartures (P k) * c₀ := Finset.sum_mul _ _ _
    _ ≤ planCost c P := Finset.sum_le_sum fun k _ => hk k

/-- **The fastest point when `p` divides `t`, under (T).** Let every hub duration be at least `1`,
`t = q · p` with `q ≥ 1` and `p ≥ 1`, `x₀` a city of least crossing weight, and of least cost among
those. Then `((2t − p) · c_{x₀}, (2q − 1) · w_{x₀})` is the point of a feasible plan, no feasible
plan is faster, and no feasible plan with that makespan is cheaper: it is the fastest point of the
front, for every central table that satisfies (T), aligned or crossed. -/
theorem fastest_point_of_dvd {N : Network n} (hT : N.ATriHub2) (hd : ∀ i, 1 ≤ N.d i)
    (hdb : ∀ i, 1 ≤ N.dbar i) (c : Fin n → ℕ) {q : ℕ} (hq : 1 ≤ q) (hp : 1 ≤ p) {x₀ : Fin n}
    (hw : ∀ i, N.wcross x₀ ≤ N.wcross i) (hc : ∀ i, N.wcross i = N.wcross x₀ → c x₀ ≤ c i) :
    ((2 * (q * p) - p) * c x₀, (2 * q - 1) * N.wcross x₀) ∈ achievable N c (q * p) p ∧
      (∀ y ∈ achievable N c (q * p) p, (2 * q - 1) * N.wcross x₀ ≤ y.2) ∧
      ∀ y ∈ achievable N c (q * p) p, y.2 = (2 * q - 1) * N.wcross x₀ →
        (2 * (q * p) - p) * c x₀ ≤ y.1 := by
  obtain ⟨h₁, h₂⟩ := fastest_makespan_of_dvd (.inl hT.hub) c hq hp hw
  refine ⟨h₁, h₂, ?_⟩
  rintro _ ⟨P, hP, rfl⟩ hy
  exact hP.fastest_cost_of_dvd hT hd hdb c hw hc (le_of_eq hy)

/-- The fastest point when `p` divides `t` is a point of the front. -/
theorem minimal_achievable_fastest_of_dvd {N : Network n} (hT : N.ATriHub2)
    (hd : ∀ i, 1 ≤ N.d i) (hdb : ∀ i, 1 ≤ N.dbar i) (c : Fin n → ℕ) {q : ℕ} (hq : 1 ≤ q)
    (hp : 1 ≤ p) {x₀ : Fin n} (hw : ∀ i, N.wcross x₀ ≤ N.wcross i)
    (hc : ∀ i, N.wcross i = N.wcross x₀ → c x₀ ≤ c i) :
    Minimal (· ∈ achievable N c (q * p) p)
      ((2 * (q * p) - p) * c x₀, (2 * q - 1) * N.wcross x₀) := by
  obtain ⟨h₁, h₂, h₃⟩ := fastest_point_of_dvd hT hd hdb c hq hp hw hc
  refine ⟨h₁, fun y hy hle => ?_⟩
  have hy2 : y.2 = (2 * q - 1) * N.wcross x₀ :=
    le_antisymm (Prod.le_def.mp hle).2 (h₂ y hy)
  exact Prod.le_def.mpr ⟨h₃ y hy hy2, h₂ y hy⟩

/-! ### The work bound rounded per plane -/

/-- `a ≤ ⌈a / p⌉ · p`, with `⌈a / p⌉` written `(a + p − 1) / p` in `ℕ`. -/
theorem le_ceil_div_mul (a : ℕ) (hp : 1 ≤ p) : a ≤ (a + p - 1) / p * p := by
  have h₁ := Nat.div_add_mod (a + p - 1) p
  have h₂ := Nat.mod_lt (a + p - 1) (show 0 < p from hp)
  rw [Nat.mul_comm]
  generalize p * ((a + p - 1) / p) = u at h₁ ⊢
  omega

/-- `⌈a / p⌉ · p < a + p`. -/
theorem ceil_div_mul_lt (a : ℕ) (hp : 1 ≤ p) : (a + p - 1) / p * p < a + p := by
  have := Nat.div_mul_le_self (a + p - 1) p
  omega

/-- The **work bound rounded per plane**: `W⁺ = 2 ⌈t · Φ / p⌉ − Φ` with
`Φ = min_i (d i + d̄ i)`. -/
def workBoundPlus (d dbar : Fin n → ℕ) (t p : ℕ) : ℕ :=
  2 * ((t * minOf (fun i => d i + dbar i) + p - 1) / p) - minOf (fun i => d i + dbar i)

/-- **The work bound rounded per plane.** Under the hub triangles through `C_I` or through `C_G`,
every feasible plan has makespan at least `W⁺ = 2 ⌈t · Φ₀ / p⌉ − Φ₀`, `Φ₀ = min_i (d i + d̄ i)`:
a plane rises by a whole number, at most `⌊(M + Φ₀) / 2⌋`. -/
theorem Feasible.workBoundPlus_le_makespan {N : Network n} (h : N.ATriHub ∨ N.ATriHubGoal)
    {P : Plan n t p} (hP : Feasible N P) : workBoundPlus N.d N.dbar t p ≤ planMakespan P := by
  have hΦ : ∀ i, minOf (fun i => N.d i + N.dbar i) ≤ N.d i + N.dbar i := minOf_le _
  have hdiv : t * minOf (fun i => N.d i + N.dbar i) ≤
      p * ((planMakespan P + minOf (fun i => N.d i + N.dbar i)) / 2) := by
    rcases h with h | h
    · exact hP.work_bound_div (h.isPotential hΦ)
    · exact hP.work_bound_div (h.isPotential hΦ)
  have hceil : (t * minOf (fun i => N.d i + N.dbar i) + p - 1) / p ≤
      (planMakespan P + minOf (fun i => N.d i + N.dbar i)) / 2 :=
    ceil_div_le_of_le_mul (by rwa [Nat.mul_comm p] at hdiv)
  unfold workBoundPlus
  omega

/-- `W ≤ W⁺`: the bound rounded per plane is at least the work bound of Proposition 3.7. -/
theorem workBound_le_workBoundPlus (d dbar : Fin n → ℕ) (t : ℕ) (hp : 1 ≤ p) :
    workBound d dbar t p ≤ workBoundPlus d dbar t p := by
  unfold workBound workBoundPlus
  generalize minOf (fun i => d i + dbar i) = Φ
  refine ceil_div_le_of_le_mul ?_
  have h₁ := le_ceil_div_mul (t * Φ) hp
  rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_assoc 2 t Φ, Nat.mul_assoc 2 _ p, Nat.mul_comm p Φ]
  omega

/-- `W⁺ ≤ W + 1`: the bound rounded per plane is the work bound or one more. -/
theorem workBoundPlus_le_workBound_succ (d dbar : Fin n → ℕ) (t : ℕ) (hp : 1 ≤ p) :
    workBoundPlus d dbar t p ≤ workBound d dbar t p + 1 := by
  unfold workBound workBoundPlus
  generalize minOf (fun i => d i + dbar i) = Φ
  have h₁ := ceil_div_mul_lt (t * Φ) hp
  have h₂ := le_ceil_div_mul ((2 * t - p) * Φ) hp
  generalize ((2 * t - p) * Φ + p - 1) / p = W at h₂ ⊢
  rw [Nat.sub_mul, Nat.mul_assoc 2 t Φ] at h₂
  generalize (t * Φ + p - 1) / p = u at h₁ ⊢
  have h₃ : 2 * u * p < (W + Φ + 2) * p := by
    have e₁ : 2 * u * p = 2 * (u * p) := Nat.mul_assoc 2 u p
    have e₂ : (W + Φ + 2) * p = W * p + p * Φ + 2 * p := by ring
    omega
  have := Nat.lt_of_mul_lt_mul_right h₃
  omega

end ZenoFront
