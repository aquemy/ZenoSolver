/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Bounds.LandingBound

/-!
# Bounds on flight graphs: the cost floor, the fastest point (Proposition 8.16)

The price bound of Proposition 3.8, with the charges of Proposition 8.14, is proved for the plans
of a flight graph in `PriceBound.lean` and `LandingBound.lean` (`GFeasible.price_bound`,
`GFeasible.price_bound_landings_of_mem`). This file gives the bounds that a certificate of a
graph instance needs besides it, each as a case of the price bound.

* **The cost floor.** A walk bound that does not depend on the time (`FlightGraph.IsFreeWalkBound`:
  `V C_I ≤ 0` and `V b ≤ V a + w a b` along every flight) is a walk bound up to every level, so
  the price bound holds for every feasible plan, whatever its makespan
  (`GFeasible.price_floor_landings_of_mem`).
* **Shortest routes.** Numbers `D x` with `D C_I = 0` and `D b ≤ D a + δ` along every flight
  `a → b` of duration `δ` are at most the lengths of the shortest routes from `C_I`. With one
  plane or more, no plan is faster than `D C_G` (`GFeasible.dist_le_makespan`), and
  `t · D C_G ≤ p · M` (`GFeasible.carry_bound`): a passenger is carried for `D C_G` at least, and
  a plane flies for `M` at most. The graph may be directed.
* **The work bound.** A *potential* (`FlightGraph.IsPotential`) changes by at most the duration
  along every flight, **in both directions**: `ψ b ≤ ψ a + δ` and `ψ a ≤ ψ b + δ` for a flight
  `a → b`. Then `t · ψ C_G ≤ p · ⌊(M + ψ C_G) / 2⌋` (`GFeasible.work_bound_div`), the bound of
  Proposition 3.7(a). On a directed graph the lengths of the shortest routes from `C_I` satisfy
  the first inequality only; a potential is at most the length of the shortest route in the graph
  whose flights are flown both ways. A potential of a network is a potential of its flight graph
  (`Network.IsPotential.toGraph`).

No hypothesis is made on the graph: flights of duration `0`, a flight between the hubs and
one-way flights are allowed.

## Main results

* `ZenoFront.FlightGraph.IsFreeWalkBound`, `ZenoFront.FlightGraph.IsFreeWalkBound.isWalkBound`.
* `ZenoFront.GFeasible.price_floor`, `ZenoFront.GFeasible.price_floor_landings_of_mem`:
  **Proposition 8.16(a)**.
* `ZenoFront.FlightGraph.IsDistBound`, `ZenoFront.GFeasible.dist_le_makespan`,
  `ZenoFront.GFeasible.carry_bound`: **Proposition 8.16(b)**.
* `ZenoFront.FlightGraph.IsPotential`, `ZenoFront.GFeasible.work_bound_div`,
  `ZenoFront.GFeasible.work_bound`: **Proposition 8.16(c)**.
-/

@[expose] public section

namespace ZenoFront

open Finset

variable {n t p : ℕ}

/-! ### The cost floor -/

/-- **The cost floor with charges (Proposition 8.16(a)).** Let `V` be a walk bound without time
of `U` for the charged weights and `ρ` a route bound for the prices. Every feasible plan of `U`
whose landings are in the box `B`, **whatever its makespan**, satisfies
`p · v + t · ρ C_G − ∑ x, ch x · k x ≤ q · cost` for every `v ≤ V C_G`. -/
theorem GFeasible.price_floor_landings_of_mem {U : FlightGraph n} {c : Fin n → ℕ} {q : ℕ}
    {μ : Loc n → Loc n → ℕ} {ch : Fin n → ℤ} {V : Loc n → WithTop ℤ} {ρ : Loc n → ℤ}
    (hV : U.IsFreeWalkBound (landWeight c q μ ch) V) (hρ : U.IsRouteBound μ ρ) {v : ℤ}
    (hv : (v : WithTop ℤ) ≤ V .cg) {P : Plan n t p} (hP : GFeasible U P) {B : LandBox n}
    (hB : InBox B P) (hside : chargeSideOK B ch = true) :
    p * v + t * ρ .cg - ∑ x, ch x * (boxEnd B ch x : ℤ) ≤ q * planCost c P :=
  hP.price_bound_landings_of_mem (hV.isWalkBound (planMakespan P)) hρ hv le_rfl hB hside

/-- **The cost floor (Proposition 8.16(a), without charges).** Let `V` be a walk bound without
time of `U` for the weights `q · c(b) − μ a b` and `ρ` a route bound for the prices. Every
feasible plan of `U` satisfies `p · v + t · ρ C_G ≤ q · cost` for every `v ≤ V C_G`. -/
theorem GFeasible.price_floor {U : FlightGraph n} {c : Fin n → ℕ} {q : ℕ}
    {μ : Loc n → Loc n → ℕ} {V : Loc n → WithTop ℤ} {ρ : Loc n → ℤ}
    (hV : U.IsFreeWalkBound (priceWeight c q μ) V) (hρ : U.IsRouteBound μ ρ) {v : ℤ}
    (hv : (v : WithTop ℤ) ≤ V .cg) {P : Plan n t p} (hP : GFeasible U P) :
    p * v + t * ρ .cg ≤ q * planCost c P :=
  hP.price_bound (hV.isWalkBound (planMakespan P)) hρ hv le_rfl

/-! ### Shortest routes -/

/-- **Lower bounds on the lengths of the shortest routes from `C_I`**: `D C_I = 0` and
`D b ≤ D a + δ` along every flight `a → b` of duration `δ`. The lengths of the shortest routes
themselves are the largest such numbers. One inequality per flight: the graph may be directed. -/
structure FlightGraph.IsDistBound (U : FlightGraph n) (D : Loc n → ℕ) : Prop where
  start : D .ci = 0
  fly : ∀ a b δ, U.dur a b = some δ → D b ≤ D a + δ

/-- **No plan is faster than the shortest route (Proposition 8.16(b)).** With one plane or more,
every feasible plan of a flight graph has makespan at least `D C_G`. -/
theorem GFeasible.dist_le_makespan {U : FlightGraph n} {D : Loc n → ℕ} (hD : U.IsDistBound D)
    (hp : 0 < p) {P : Plan n t p} (hP : GFeasible U P) : D .cg ≤ planMakespan P := by
  by_contra hlt
  push Not at hlt
  -- `V τ x = 0` if `D x ≤ τ`, `⊤` otherwise, is a walk bound for the weights `0`.
  have hV : U.IsWalkBound (planMakespan P) (fun _ _ => 0)
      (fun τ x => if D x ≤ τ then (0 : WithTop ℤ) else ⊤) := by
    refine ⟨by simp [hD.start], fun τ x _ => ?_, fun a b δ τ hd _ => ?_⟩
    · by_cases h : D x ≤ τ
      · simp [h, Nat.le_succ_of_le h]
      · simp [h]
    · by_cases h : D a ≤ τ
      · have := hD.fly a b δ hd
        simp [h, show D b ≤ τ + δ by omega]
      · simp [h]
  exact hP.walkBound_ne_top hV hp le_rfl (by simp [not_le.mpr hlt])

/-- **Carrying the passengers (Proposition 8.16(b)).** Every feasible plan of a flight graph with
makespan `M` satisfies `t · D C_G ≤ p · M`: the legs that carry a passenger last `D C_G` at
least, and a plane flies for `M` at most. -/
theorem GFeasible.carry_bound {U : FlightGraph n} {D : Loc n → ℕ} (hD : U.IsDistBound D)
    {P : Plan n t p} (hP : GFeasible U P) : t * D .cg ≤ p * planMakespan P := by
  -- Prices: the durations. Walk bound: `V τ x = −τ`.
  set μ : Loc n → Loc n → ℕ := fun a b => (U.dur a b).getD 0 with hμ
  have hρ : U.IsRouteBound μ fun x => (D x : ℤ) := by
    refine ⟨by simp [hD.start], fun a b δ hd => ?_⟩
    have := hD.fly a b δ hd
    simp only [hμ, hd, Option.getD_some]
    exact_mod_cast this
  have hV : U.IsWalkBound (planMakespan P) (priceWeight (fun _ => 0) 0 μ)
      (fun τ _ => ((-(τ : ℤ) : ℤ) : WithTop ℤ)) := by
    rw [priceWeight_zero]
    refine ⟨by simp, fun τ x _ => ?_, fun a b δ τ hd _ => ?_⟩
    · exact WithTop.coe_le_coe.mpr (by push_cast; omega)
    · rw [← WithTop.coe_add]
      refine WithTop.coe_le_coe.mpr ?_
      simp only [hμ, hd, Option.getD_some]
      push_cast
      omega
  have h := hP.price_bound hV hρ (v := -(planMakespan P : ℤ)) le_rfl le_rfl
  have h' : (t : ℤ) * D .cg ≤ p * planMakespan P := by
    simp only [Nat.cast_zero, zero_mul] at h
    linarith
  exact_mod_cast h'

/-! ### The work bound -/

/-- A **potential** of a flight graph: `ψ C_I = 0`, and `ψ` changes by at most the duration along
every flight, in both directions. For a one-way flight `a → b` both inequalities are asked: the
proof charges a plane for the falls of its legs as well as for their rises. -/
structure FlightGraph.IsPotential (U : FlightGraph n) (ψ : Loc n → ℕ) : Prop where
  start : ψ .ci = 0
  fly : ∀ a b δ, U.dur a b = some δ → ψ b ≤ ψ a + δ ∧ ψ a ≤ ψ b + δ

/-- A potential is a lower bound on the lengths of the shortest routes. -/
theorem FlightGraph.IsPotential.isDistBound {U : FlightGraph n} {ψ : Loc n → ℕ}
    (h : U.IsPotential ψ) : U.IsDistBound ψ :=
  ⟨h.start, fun a b δ hd => (h.fly a b δ hd).1⟩

/-- **The work bound on a flight graph (Proposition 8.16(c)).** For every potential `ψ`, every
feasible plan with makespan `M` satisfies `t · ψ C_G ≤ p · ⌊(M + ψ C_G) / 2⌋`. It is the price
bound for the prices `μ a b = max(ψ b − ψ a, 0)`, the route bound `ψ` and the walk bound
`V τ x = −⌊(τ + ψ x) / 2⌋`. -/
theorem GFeasible.work_bound_div {U : FlightGraph n} {ψ : Loc n → ℕ} (hψ : U.IsPotential ψ)
    {P : Plan n t p} (hP : GFeasible U P) :
    t * ψ .cg ≤ p * ((planMakespan P + ψ .cg) / 2) := by
  set μ : Loc n → Loc n → ℕ := fun a b => ψ b - ψ a with hμ
  have hρ : U.IsRouteBound μ fun x => (ψ x : ℤ) := by
    refine ⟨by simp [hψ.start], fun a b δ _ => ?_⟩
    simp only [hμ]
    omega
  have hV : U.IsWalkBound (planMakespan P) (priceWeight (fun _ => 0) 0 μ)
      (fun τ x => ((-(((τ + ψ x) / 2 : ℕ) : ℤ) : ℤ) : WithTop ℤ)) := by
    rw [priceWeight_zero]
    refine ⟨by simp [hψ.start], fun τ x _ => ?_, fun a b δ τ hd _ => ?_⟩
    · exact WithTop.coe_le_coe.mpr (by omega)
    · rw [← WithTop.coe_add]
      refine WithTop.coe_le_coe.mpr ?_
      have := hψ.fly a b δ hd
      simp only [hμ]
      omega
  have h := hP.price_bound hV hρ (v := -(((planMakespan P + ψ .cg) / 2 : ℕ) : ℤ)) le_rfl le_rfl
  have h' : (t : ℤ) * ψ .cg ≤ p * (((planMakespan P + ψ .cg) / 2 : ℕ) : ℤ) := by
    simp only [Nat.cast_zero, zero_mul] at h
    linarith
  exact_mod_cast h'

/-- **The work bound on a flight graph**, without the rounding: `2 t · ψ C_G ≤ p · (M + ψ C_G)`. -/
theorem GFeasible.work_bound {U : FlightGraph n} {ψ : Loc n → ℕ} (hψ : U.IsPotential ψ)
    {P : Plan n t p} (hP : GFeasible U P) :
    2 * t * ψ .cg ≤ p * (planMakespan P + ψ .cg) := by
  have h := hP.work_bound_div hψ
  have h2 : p * (2 * ((planMakespan P + ψ .cg) / 2)) ≤ p * (planMakespan P + ψ .cg) :=
    Nat.mul_le_mul_left p (Nat.mul_div_le _ 2)
  nlinarith

/-- A potential of a network (Proposition 3.7) is a potential of its flight graph. -/
theorem Network.IsPotential.toGraph {N : Network n} {φ : Fin n → ℕ} {Φ : ℕ}
    (h : N.IsPotential φ Φ) : N.toGraph.IsPotential (locPot φ Φ) := by
  refine ⟨rfl, fun a b δ hd => ?_⟩
  cases a <;> cases b <;>
    simp only [Network.toGraph, Network.duration, Option.some.injEq, reduceCtorEq] at hd
  all_goals subst hd
  all_goals simp only [locPot_ci, locPot_city, locPot_cg]
  · exact ⟨by have := h.le_d ‹_›; omega, by omega⟩
  · exact ⟨by omega, by have := h.le_d ‹_›; omega⟩
  · exact ⟨(h.central _ _).2, (h.central _ _).1⟩
  · exact ⟨h.goal_le _, h.le_goal _⟩
  · exact ⟨h.le_goal _, h.goal_le _⟩

end ZenoFront
