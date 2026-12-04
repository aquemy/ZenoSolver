/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Symmetric.PlanBounds
public import ZenoFront.Symmetric.Shrink

/-!
# Landings of a route, and assumption (A1)

The central landings of a list of legs and their cost, assumption (A1) of the note (§1.4), and
small lemmas on legs and counts shared by the converses: Theorem 4.4
(`Feasible.exists_admissible_hub`, `ConverseTri.lean`), which also covers (A1)
(`Network.A1.hub`), and Theorem 5.3 (`schedulableDomination_all`, `DominationAll.lean`).

## Main results

* `ZenoFront.Network.A1`: assumption (A1).
* `ZenoFront.routeLandings`, `ZenoFront.landCostSum_eq_cost`: the central landings of a route
  and their cost.
* `ZenoFront.planLandings`, `ZenoFront.planCost_eq_cost_planLandings`: the central landings of a
  plan, as a multiset of cities, and their cost.
* `ZenoFront.cost_le_planCost_of_le_planLandings`, `ZenoFront.count_le_of_le_planLandings`,
  `ZenoFront.sup_le_of_le_planLandings`: what a sub-multiset of the landings of a plan gives
  (Corollaries 4.9 and 5.11): every additive cost, quotas, max-type objectives.
* `ZenoFront.Feasible.flies_of_mem_allLegs`: every leg of a feasible plan is a flight.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p : ℕ}

/-- Assumption (A1): central flights are useless, `dc i j ≥ d i + d j` (under (S)). -/
def Network.A1 (N : Network n) : Prop := ∀ i j, N.d i + N.d j ≤ N.dc i j

/-! ### Landings -/

/-- The central landings of a list of legs. -/
def routeLandings : List (Leg n t) → Multiset (Fin n)
  | [] => 0
  | ℓ :: rest =>
    match ℓ.dst with
    | .city i => i ::ₘ routeLandings rest
    | _ => routeLandings rest

theorem landCostSum_eq_cost (c : Fin n → ℕ) : ∀ legs : List (Leg n t),
    landCostSum c legs = cost c (routeLandings legs)
  | [] => by simp [landCostSum, routeLandings]
  | ⟨src, dst, dep, arr, pax⟩ :: rest => by
    have ih := landCostSum_eq_cost c rest
    simp only [landCostSum, List.map_cons, List.sum_cons] at ih ⊢
    cases dst <;> simp [routeLandings, landCost, ih]

/-- The central landings of a plan: the cities its legs land in, with multiplicity. -/
def planLandings (P : Plan n t p) : Multiset (Fin n) := ∑ k, routeLandings (P k)

theorem mem_routeLandings {i : Fin n} : ∀ {legs : List (Leg n t)},
    i ∈ routeLandings legs ↔ ∃ ℓ ∈ legs, ℓ.dst = .city i
  | [] => by simp [routeLandings]
  | ⟨src, dst, dep, arr, pax⟩ :: rest => by
    have ih := mem_routeLandings (i := i) (legs := rest)
    cases dst <;> simp [routeLandings, ih, eq_comm]

/-- A city is a central landing of a plan iff some leg of the plan lands in it. -/
theorem mem_planLandings {P : Plan n t p} {i : Fin n} :
    i ∈ planLandings P ↔ ∃ k, ∃ ℓ ∈ P k, ℓ.dst = .city i := by
  simp [planLandings, Multiset.mem_sum, mem_routeLandings]

theorem count_routeLandings (i : Fin n) : ∀ legs : List (Leg n t),
    (routeLandings legs).count i = legs.countP fun ℓ => decide (ℓ.dst = .city i)
  | [] => by simp [routeLandings]
  | ⟨src, dst, dep, arr, pax⟩ :: rest => by
    have ih := count_routeLandings i rest
    cases dst <;> simp [routeLandings, ih, List.countP_cons, Multiset.count_cons, eq_comm]

/-- The number of copies of a city among the central landings of a plan is the number of legs
of the plan that land in it. -/
theorem count_planLandings (P : Plan n t p) (i : Fin n) :
    (planLandings P).count i = ∑ k, (P k).countP fun ℓ => decide (ℓ.dst = .city i) := by
  simp [planLandings, Multiset.count_sum', count_routeLandings]

/-- The cost of a plan is the cost of its central landings. -/
theorem planCost_eq_cost_planLandings (c : Fin n → ℕ) (P : Plan n t p) :
    planCost c P = cost c (planLandings P) :=
  calc planCost c P = ∑ k, landCostSum c (P k) := rfl
    _ = ∑ k, cost c (routeLandings (P k)) :=
        Finset.sum_congr rfl fun k _ => landCostSum_eq_cost c (P k)
    _ = cost c (planLandings P) := totalCost_eq_cost_landings c fun k => routeLandings (P k)

/-- Two plans with the same cost for every cost function have the same central landings. -/
theorem planLandings_eq_of_planCost_eq {q : ℕ} {P : Plan n t p} {P' : Plan n t q}
    (h : ∀ c : Fin n → ℕ, planCost c P' = planCost c P) : planLandings P' = planLandings P :=
  eq_of_forall_cost_eq fun c => by
    rw [← planCost_eq_cost_planLandings, ← planCost_eq_cost_planLandings]
    exact h c

/-! ### Landings taken among those of a plan (Corollaries 4.9 and 5.11)

`Y ≤ planLandings P` says that the multiset `Y` of cities uses every city at most as often as
the plan `P` lands there. The converses give such a `Y`, the landings of the object they build
(Theorem 4.4: `Feasible.exists_admissible_hub`; Theorem 5.3: `schedulableDomination_all`). The
same `Y` then improves on the plan for a family of objectives. -/

section Family

variable {Y : Multiset (Fin n)} {P : Plan n t p}

/-- **Every additive cost at once.** Landings taken among the central landings of a plan, each
city at most as often, cost at most the plan for every cost function. -/
theorem cost_le_planCost_of_le_planLandings (h : Y ≤ planLandings P) (c : Fin n → ℕ) :
    cost c Y ≤ planCost c P := by
  rw [planCost_eq_cost_planLandings]
  exact cost_mono c h

/-- Conversely, a multiset of cities that costs at most the plan for every cost function is a
sub-multiset of its central landings: the two statements are equivalent. -/
theorem le_planLandings_iff_forall_cost_le :
    Y ≤ planLandings P ↔ ∀ c : Fin n → ℕ, cost c Y ≤ planCost c P := by
  simp only [planCost_eq_cost_planLandings]
  exact le_iff_forall_cost_le

/-- **Quotas.** Landings taken among the central landings of a plan use every city at most as
often as the plan lands there. -/
theorem count_le_of_le_planLandings (h : Y ≤ planLandings P) (i : Fin n) :
    Y.count i ≤ (planLandings P).count i :=
  Multiset.count_le_of_le i h

/-- **Support.** Every city used by landings taken among the central landings of a plan is a
city the plan lands in. -/
theorem mem_planLandings_of_le (h : Y ≤ planLandings P) {i : Fin n} (hi : i ∈ Y) :
    i ∈ planLandings P :=
  Multiset.mem_of_le h hi

/-- **Max-type objectives.** For landings taken among the central landings of a plan, the
supremum of any weight of the cities is at most its supremum over the plan's landings. -/
theorem sup_le_of_le_planLandings {β : Type*} [SemilatticeSup β] [OrderBot β]
    (h : Y ≤ planLandings P) (w : Fin n → β) :
    (Y.map w).sup ≤ ((planLandings P).map w).sup :=
  sup_map_le_of_le w h

end Family

/-! ### Legs and counts -/

theorem Flies.dst_city_of_src_isHub {N : Network n} {ℓ : Leg n t} (h : Flies N ℓ)
    (hs : ℓ.src.isHub = true) : ∃ x, ℓ.dst = .city x := by
  obtain ⟨src, dst, dep, arr, pax⟩ := ℓ
  obtain ⟨τ, hdur, -⟩ := h
  simp only at hdur hs ⊢
  cases src <;> cases dst <;> simp_all [Network.duration]

theorem Feasible.flies_of_mem_allLegs {N : Network n} {P : Plan n t p} (hP : Feasible N P)
    {ℓ : Leg n t} (h : ℓ ∈ allLegs P) : Flies N ℓ := by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp h
  exact (hP.planes k).flies ℓ hk

/-- Distinct elements of `l` satisfying `q`, indexed by a set of passengers. -/
theorem card_le_countP_of_injective {α : Type*} [DecidableEq α] (S : Finset (Fin t))
    (l : List α) (q : α → Bool) (f : Fin t → α) (hf : Function.Injective f)
    (hmem : ∀ π ∈ S, f π ∈ l ∧ q (f π) = true) : S.card ≤ l.countP q := by
  calc S.card = (S.image f).card := (card_image_of_injective _ hf).symm
    _ ≤ (l.filter q).toFinset.card := by
        refine card_le_card fun x hx => ?_
        obtain ⟨π, hπ, rfl⟩ := mem_image.mp hx
        simpa [List.mem_toFinset, List.mem_filter] using hmem π hπ
    _ ≤ (l.filter q).length := List.toFinset_card_le _
    _ = l.countP q := List.countP_eq_length_filter.symm

/-- Choosing counts below `a` with a given total `μ ≤ Σ a`. -/
theorem exists_le_sum_eq (a : Fin p → ℕ) : ∀ μ : ℕ, μ ≤ ∑ k, a k →
    ∃ b : Fin p → ℕ, (∀ k, b k ≤ a k) ∧ ∑ k, b k = μ
  | 0, _ => ⟨0, fun _ => Nat.zero_le _, by simp⟩
  | μ + 1, h => by
    classical
    obtain ⟨b, hb, hsum⟩ := exists_le_sum_eq a μ (by omega)
    obtain ⟨k₀, hk₀⟩ : ∃ k, b k < a k := by
      by_contra hall
      push Not at hall
      have : ∑ k, a k ≤ ∑ k, b k := Finset.sum_le_sum fun k _ => hall k
      omega
    refine ⟨Function.update b k₀ (b k₀ + 1), fun k => ?_, ?_⟩
    · by_cases hk : k = k₀
      · subst hk; rw [Function.update_self]; omega
      · rw [Function.update_of_ne hk]; exact hb k
    · rw [Finset.sum_update_of_mem (Finset.mem_univ k₀), Finset.sdiff_singleton_eq_erase]
      have := Finset.add_sum_erase (univ : Finset (Fin p)) b (Finset.mem_univ k₀)
      omega

end ZenoFront
